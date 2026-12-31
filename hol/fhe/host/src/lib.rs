//! Trusted, measured FHE host capability for nfrun — DEPLOYMENT-FAITHFUL form.
//!
//! TRUST.md BOUNDARY — nothing here is proved. This is the runtime binding of the proved
//! `fheHost` lowering, executing the lowered circuit's gate semantics over real TFHE-rs
//! ciphertexts. That is a PIPELINE property, distinct from the compile-time lowering proof.
//!
//! Faithful runtime code path (what this delivers, vs the earlier demo form):
//!   (a) The runtime holds ONLY the public ServerKey (loaded via `nf_fhe_load_server_key`). There
//!       is NO ClientKey here and NO decrypt path — `reveal`/`decrypt` do not exist in this file.
//!   (b) Secrets ENTER pre-encrypted: `INPUT_SECRET` takes a slot index into a table of ciphertexts
//!       the key-holder produced and loaded via `nf_fhe_load_input`; no plaintext secret and no
//!       encryption happen here. Public constants still use keyless trivial encryption (CONST).
//!   (c) Secrets LEAVE as ciphertext: `REVEAL` serializes the result ciphertext into an export slot
//!       (drained out-of-band by `nf_fhe_take_output`); it never decrypts.
//!   (d) Decryption is performed ONLY by the separate key-holder side, which alone holds the
//!       ClientKey. In v1 that side is a clearly-marked single-machine TEST stand-in (see the
//!       faithful test); a productized key-holder tool is a roadmap follow-up. This file does not
//!       demonstrate a distributed deployment and ships no key-management tool.
//!
//! ABI (frc §10/§11 sign-off): the `@host` word capability 13 (op 64, h_word), one call = one op.
//! nfrt.c passes (r1, r2); the returned word is a handle, or for REVEAL an EXPORT-SLOT index. The
//! ServerKey / input ciphertexts / output ciphertexts move out-of-band through the load/take FFI
//! below (host-world setup/teardown, outside `run`, touching no machine memory) — so nfrt.c and the
//! in-band opcode set are unchanged and no proof is reopened.
//!   r1: bits 56-63 opcode | 48-55 width code | 40-47 binop/table | 0-31 handle a (or INPUT slot)
//!   r2: second handle / input-slot index; for SELECT = (then_handle<<32) | else_handle
//! width codes: 1=u8 2=u16 4=u32 8=u64.
//!
//! Faults and limits:
//! - A call that cannot be served returns ERR (u64::MAX) and sets a last-call fault flag read out
//!   of band via `nf_fhe_fault`. (REVEAL now returns an export-slot index, a small integer, never a
//!   plaintext, so the historical u64::MAX-vs-plaintext ambiguity is gone; the flag still reports a
//!   bad handle / unserved call.)
//! - Width casts are WIDEN-ONLY: narrowing a wider ciphertext faults rather than truncating.
//! - `OP_PBS` with sub != 0 is the deferred base-4 digit path and returns the same ERR.
//! - STATE (handles, inputs, outputs) and the tfhe thread-local ServerKey are thread-local: the
//!   capability is single-threaded — a call from another thread sees an empty, keyless state.

use std::cell::RefCell;
use tfhe::prelude::*;
use tfhe::safe_serialization::{safe_deserialize, safe_serialize};
use tfhe::{
    set_server_key, FheBool, FheUint16, FheUint32, FheUint64, FheUint8, ServerKey,
};

/// Upper bound on a single (de)serialized object, for tfhe's safe serialization.
const SER_LIMIT: u64 = 1 << 30;

#[derive(Clone)]
enum Ct {
    U8(FheUint8),
    U16(FheUint16),
    U32(FheUint32),
    U64(FheUint64),
    Bool(FheBool),
}

struct State {
    server_key_set: bool,
    inputs: Vec<Ct>,   // key-holder ciphertexts, loaded out-of-band, addressed by INPUT_SECRET slot
    handles: Vec<Ct>,  // the running region's ciphertext table
    outputs: Vec<Vec<u8>>, // serialized REVEAL exports, drained by nf_fhe_take_output
    last_fault: bool,
}

thread_local! {
    static STATE: RefCell<Option<State>> = const { RefCell::new(None) };
}

/// Returned to the VM when a call cannot be served (bad opcode, handle, width, slot, a Bool/arith
/// type clash, or no ServerKey loaded). frc's lowering never emits these.
const ERR: u64 = u64::MAX;

// opcodes
const OP_REGION_BEGIN: u64 = 0;
const OP_CONST: u64 = 1;
const OP_INPUT_SECRET: u64 = 2;
const OP_ADD: u64 = 3;
const OP_MULCONST: u64 = 4;
const OP_BIN: u64 = 5;
const OP_PBS: u64 = 6;
const OP_SELECT: u64 = 7;
const OP_REVEAL: u64 = 8;
const OP_REGION_END: u64 = 9;

fn ensure_init() {
    STATE.with(|s| {
        if s.borrow().is_none() {
            *s.borrow_mut() = Some(State {
                server_key_set: false,
                inputs: Vec::new(),
                handles: Vec::new(),
                outputs: Vec::new(),
                last_fault: false,
            });
        }
    });
}

// ---- width casts: WIDEN-ONLY (the cert-bound widening the lowered circuit carries) ----
fn as_u8(c: &Ct) -> Option<FheUint8> {
    match c {
        Ct::U8(v) => Some(v.clone()),
        _ => None,
    }
}
fn as_u16(c: &Ct) -> Option<FheUint16> {
    Some(match c {
        Ct::U8(v) => v.clone().cast_into(),
        Ct::U16(v) => v.clone(),
        _ => return None,
    })
}
fn as_u32(c: &Ct) -> Option<FheUint32> {
    Some(match c {
        Ct::U8(v) => v.clone().cast_into(),
        Ct::U16(v) => v.clone().cast_into(),
        Ct::U32(v) => v.clone(),
        _ => return None,
    })
}
fn as_u64(c: &Ct) -> Option<FheUint64> {
    Some(match c {
        Ct::U8(v) => v.clone().cast_into(),
        Ct::U16(v) => v.clone().cast_into(),
        Ct::U32(v) => v.clone().cast_into(),
        Ct::U64(v) => v.clone(),
        Ct::Bool(_) => return None,
    })
}

// op: 100=add 0=sub 1=mul 2=and 3=or 4=xor 5=shl 6=shr 7=ltu 8=eq
macro_rules! arith {
    ($op:expr, $x:expr, $y:expr, $wrap:path) => {
        match $op {
            100 => Some($wrap(&$x + &$y)),
            0 => Some($wrap(&$x - &$y)),
            1 => Some($wrap(&$x * &$y)),
            2 => Some($wrap(&$x & &$y)),
            3 => Some($wrap(&$x | &$y)),
            4 => Some($wrap(&$x ^ &$y)),
            5 => Some($wrap(&$x << &$y)),
            6 => Some($wrap(&$x >> &$y)),
            7 => Some(Ct::Bool($x.lt(&$y))),
            8 => Some(Ct::Bool($x.eq(&$y))),
            _ => None,
        }
    };
}

fn binop(op: u64, a: &Ct, b: &Ct, w: u64) -> Option<Ct> {
    match w {
        1 => {
            let (x, y) = (as_u8(a)?, as_u8(b)?);
            arith!(op, x, y, Ct::U8)
        }
        2 => {
            let (x, y) = (as_u16(a)?, as_u16(b)?);
            arith!(op, x, y, Ct::U16)
        }
        4 => {
            let (x, y) = (as_u32(a)?, as_u32(b)?);
            arith!(op, x, y, Ct::U32)
        }
        8 => {
            let (x, y) = (as_u64(a)?, as_u64(b)?);
            arith!(op, x, y, Ct::U64)
        }
        _ => None,
    }
}

fn mulconst(a: &Ct, k: u64, w: u64) -> Option<Ct> {
    Some(match w {
        1 => Ct::U8(&as_u8(a)? * (k as u8)),
        2 => Ct::U16(&as_u16(a)? * (k as u16)),
        4 => Ct::U32(&as_u32(a)? * (k as u32)),
        8 => Ct::U64(&as_u64(a)? * k),
        _ => return None,
    })
}

fn select(cond: &Ct, t: &Ct, e: &Ct, w: u64) -> Option<Ct> {
    let c = match cond {
        Ct::Bool(b) => b.clone(),
        _ => return None,
    };
    Some(match w {
        1 => Ct::U8(c.if_then_else(&as_u8(t)?, &as_u8(e)?)),
        2 => Ct::U16(c.if_then_else(&as_u16(t)?, &as_u16(e)?)),
        4 => Ct::U32(c.if_then_else(&as_u32(t)?, &as_u32(e)?)),
        8 => Ct::U64(c.if_then_else(&as_u64(t)?, &as_u64(e)?)),
        _ => return None,
    })
}

/// Public constant: keyless trivial encryption (no secret, no ClientKey). Needs the ServerKey
/// context to be set, which it is once `nf_fhe_load_server_key` has run.
fn const_trivial(v: u64, w: u64) -> Option<Ct> {
    Some(match w {
        1 => Ct::U8(FheUint8::try_encrypt_trivial(v as u8).ok()?),
        2 => Ct::U16(FheUint16::try_encrypt_trivial(v as u16).ok()?),
        4 => Ct::U32(FheUint32::try_encrypt_trivial(v as u32).ok()?),
        8 => Ct::U64(FheUint64::try_encrypt_trivial(v).ok()?),
        _ => return None,
    })
}

/// Deserialize a key-holder input ciphertext of the given width.
fn deser_input(width: u64, bytes: &[u8]) -> Option<Ct> {
    Some(match width {
        1 => Ct::U8(safe_deserialize(bytes, SER_LIMIT).ok()?),
        2 => Ct::U16(safe_deserialize(bytes, SER_LIMIT).ok()?),
        4 => Ct::U32(safe_deserialize(bytes, SER_LIMIT).ok()?),
        8 => Ct::U64(safe_deserialize(bytes, SER_LIMIT).ok()?),
        _ => return None,
    })
}

/// Serialize a result ciphertext for export to the key-holder (REVEAL).
fn ser_output(c: &Ct) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    let r = match c {
        Ct::U8(v) => safe_serialize(v, &mut out, SER_LIMIT),
        Ct::U16(v) => safe_serialize(v, &mut out, SER_LIMIT),
        Ct::U32(v) => safe_serialize(v, &mut out, SER_LIMIT),
        Ct::U64(v) => safe_serialize(v, &mut out, SER_LIMIT),
        Ct::Bool(v) => safe_serialize(v, &mut out, SER_LIMIT),
    };
    r.ok().map(|_| out)
}

/// Make a fresh, keyless region state.
#[no_mangle]
pub extern "C" fn nf_fhe_init() -> u64 {
    ensure_init();
    nf_fhe_reset()
}

/// Clear the running region (handles + exports); keep the loaded ServerKey and input table.
#[no_mangle]
pub extern "C" fn nf_fhe_reset() -> u64 {
    STATE.with(|s| {
        if let Some(st) = s.borrow_mut().as_mut() {
            st.handles.clear();
            st.outputs.clear();
            st.last_fault = false;
        }
    });
    0
}

/// Out-of-band: load the public ServerKey the key-holder produced, set it for this thread. The
/// ClientKey is NOT accepted here and has no FFI entry — the runtime never holds a decryption key.
///
/// # Safety
/// `ptr` must point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn nf_fhe_load_server_key(ptr: *const u8, len: usize) -> u64 {
    ensure_init();
    if ptr.is_null() {
        return ERR;
    }
    let bytes = std::slice::from_raw_parts(ptr, len);
    let sk: ServerKey = match safe_deserialize(bytes, SER_LIMIT) {
        Ok(k) => k,
        Err(_) => return ERR,
    };
    set_server_key(sk);
    STATE.with(|s| {
        if let Some(st) = s.borrow_mut().as_mut() {
            st.server_key_set = true;
        }
    });
    0
}

/// Out-of-band: load one key-holder input ciphertext of the given width code; returns its slot
/// index (the value INPUT_SECRET's r2 carries), or ERR.
///
/// # Safety
/// `ptr` must point to `len` readable bytes.
#[no_mangle]
pub unsafe extern "C" fn nf_fhe_load_input(width: u64, ptr: *const u8, len: usize) -> u64 {
    ensure_init();
    if ptr.is_null() {
        return ERR;
    }
    let bytes = std::slice::from_raw_parts(ptr, len);
    match deser_input(width, bytes) {
        Some(ct) => STATE.with(|s| {
            let mut b = s.borrow_mut();
            let st = b.as_mut().unwrap();
            st.inputs.push(ct);
            (st.inputs.len() - 1) as u64
        }),
        None => ERR,
    }
}

/// Out-of-band: copy an exported (REVEAL'd) ciphertext for the key-holder into the caller's buffer.
/// Returns the export's byte length (always, on a valid slot — compare it to `cap` to tell whether
/// the whole ciphertext was copied), or ERR for a bad slot. Copies min(len, cap) bytes.
///
/// # Safety
/// `out` must point to `cap` writable bytes.
#[no_mangle]
pub unsafe extern "C" fn nf_fhe_take_output(slot: u64, out: *mut u8, cap: usize) -> u64 {
    STATE.with(|s| {
        let b = s.borrow();
        let st = match b.as_ref() {
            Some(st) => st,
            None => return ERR,
        };
        let bytes = match st.outputs.get(slot as usize) {
            Some(v) => v,
            None => return ERR,
        };
        if !out.is_null() {
            let n = bytes.len().min(cap);
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), out, n);
        }
        bytes.len() as u64
    })
}

/// Out-of-band fault status of the most recent `nf_fhe_host` call: 1 if it could not be served.
#[no_mangle]
pub extern "C" fn nf_fhe_fault() -> u64 {
    STATE.with(|s| match s.borrow().as_ref() {
        Some(st) => st.last_fault as u64,
        None => 1,
    })
}

/// One lowered-circuit gate. Returns a handle, an export-slot index (REVEAL), or ERR.
#[no_mangle]
pub extern "C" fn nf_fhe_host(r1: u64, r2: u64) -> u64 {
    ensure_init();
    let op = (r1 >> 56) & 0xFF;
    let w = (r1 >> 48) & 0xFF;
    let sub = (r1 >> 40) & 0xFF;
    let a1 = r1 & 0xFFFF_FFFF;

    STATE.with(|s| {
        let mut borrow = s.borrow_mut();
        let st = match borrow.as_mut() {
            Some(st) => st,
            None => return ERR,
        };
        let h = |i: u64, st: &State| -> Option<Ct> { st.handles.get(i as usize).cloned() };

        // REVEAL: serialize the ciphertext out to an export slot; NO decrypt.
        if op == OP_REVEAL {
            return match h(a1, st) {
                Some(c) => match ser_output(&c) {
                    Some(bytes) => {
                        st.last_fault = false;
                        st.outputs.push(bytes);
                        (st.outputs.len() - 1) as u64
                    }
                    None => {
                        st.last_fault = true;
                        ERR
                    }
                },
                None => {
                    st.last_fault = true;
                    ERR
                }
            };
        }
        // Clear the handle table only when a region starts; REGION_END leaves handles in place (so
        // a REVEAL may follow it); they are cleared at the next REGION_BEGIN.
        if op == OP_REGION_BEGIN {
            st.last_fault = false;
            st.handles.clear();
            return 0;
        }
        if op == OP_REGION_END {
            st.last_fault = false;
            return 0;
        }

        let produced: Option<Ct> = match op {
            OP_CONST => const_trivial(r2, w),
            // Faithful INPUT_SECRET: r2 = slot into the key-holder input table (no encryption here).
            OP_INPUT_SECRET => st.inputs.get(r2 as usize).cloned(),
            OP_ADD => {
                let (a, b) = (h(a1, st), h(r2, st));
                match (a, b) {
                    (Some(a), Some(b)) => binop(100, &a, &b, w),
                    _ => None,
                }
            }
            OP_MULCONST => h(a1, st).and_then(|a| mulconst(&a, r2, w)),
            OP_BIN => {
                let (a, b) = (h(a1, st), h(r2, st));
                match (a, b) {
                    (Some(a), Some(b)) => binop(sub, &a, &b, w),
                    _ => None,
                }
            }
            OP_PBS => {
                if sub == 0 {
                    h(a1, st)
                } else {
                    None
                }
            }
            OP_SELECT => {
                let then_h = r2 >> 32;
                let else_h = r2 & 0xFFFF_FFFF;
                match (h(a1, st), h(then_h, st), h(else_h, st)) {
                    (Some(c), Some(t), Some(e)) => select(&c, &t, &e, w),
                    _ => None,
                }
            }
            _ => None,
        };

        match produced {
            Some(ct) => {
                st.last_fault = false;
                st.handles.push(ct);
                (st.handles.len() - 1) as u64
            }
            None => {
                st.last_fault = true;
                ERR
            }
        }
    })
}
