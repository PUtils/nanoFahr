//! Faithful end-to-end round-trip for the FHE host capability (src/lib.rs).
//!
//! This is a SINGLE-MACHINE TEST STAND-IN for the two-party deployment, not the
//! productized key-holder tool (that is a roadmap follow-up). It plays both sides in
//! one process to exercise the faithful code path:
//!
//!   * key-holder side  — holds the ClientKey, generates keys, encrypts the developer's
//!                        secret inputs, and later decrypts the exported ciphertexts. The
//!                        ClientKey is a LOCAL binding here; it is never handed to the FFI.
//!   * untrusted host   — receives only the public ServerKey and the input ciphertexts
//!                        through the out-of-band FFI, runs the lowered circuit over
//!                        ciphertext handles, and exports result ciphertexts. No ClientKey,
//!                        no decrypt path.
//!
//! The round-trip proves the plumbing: a secret encrypted by the key-holder is computed on
//! by the host without any decryption key present, and the result comes back correct only
//! once the key-holder decrypts it offline.

use tfhe::prelude::*;
use tfhe::safe_serialization::{safe_deserialize, safe_serialize};
use tfhe::{generate_keys, ConfigBuilder, ClientKey, FheBool, FheUint16, FheUint32, FheUint8};

use nf_fhe_host::{
    nf_fhe_fault, nf_fhe_host, nf_fhe_init, nf_fhe_load_input, nf_fhe_load_server_key,
    nf_fhe_take_output,
};

const SER_LIMIT: u64 = 1 << 30;

// opcodes / width codes / binops — same encoding nfrt.c passes in (r1, r2).
const CONST: u64 = 1;
const INPUT_SECRET: u64 = 2;
const ADD: u64 = 3;
const MULCONST: u64 = 4;
const BIN: u64 = 5;
const SELECT: u64 = 7;
const REVEAL: u64 = 8;
const W8: u64 = 1;
const W16: u64 = 2;
const W32: u64 = 4;
const B_MUL: u64 = 1;
const B_LTU: u64 = 7;
const ERR: u64 = u64::MAX;

/// r1 = op<<56 | width<<48 | sub<<40 | handle_a(32b)
fn op(o: u64, w: u64, sub: u64, a1: u64) -> u64 {
    (o << 56) | (w << 48) | (sub << 40) | (a1 & 0xFFFF_FFFF)
}

/// Host out-of-band: drain an exported ciphertext for a given export slot.
fn take(slot: u64) -> Vec<u8> {
    // null/0 first to learn the length, then copy exactly.
    let len = unsafe { nf_fhe_take_output(slot, std::ptr::null_mut(), 0) };
    assert_ne!(len, ERR, "take_output: bad export slot {slot}");
    let mut buf = vec![0u8; len as usize];
    let n = unsafe { nf_fhe_take_output(slot, buf.as_mut_ptr(), buf.len()) };
    assert_eq!(n, len, "take_output: short copy");
    buf
}

/// Key-holder offline decrypt of an exported ciphertext of a known width.
fn dec_u16(bytes: &[u8], ck: &ClientKey) -> u16 {
    let c: FheUint16 = safe_deserialize(bytes, SER_LIMIT).expect("deser u16");
    c.decrypt(ck)
}
fn dec_u32(bytes: &[u8], ck: &ClientKey) -> u32 {
    let c: FheUint32 = safe_deserialize(bytes, SER_LIMIT).expect("deser u32");
    c.decrypt(ck)
}
fn dec_u8(bytes: &[u8], ck: &ClientKey) -> u8 {
    let c: FheUint8 = safe_deserialize(bytes, SER_LIMIT).expect("deser u8");
    c.decrypt(ck)
}
fn dec_bool(bytes: &[u8], ck: &ClientKey) -> bool {
    let c: FheBool = safe_deserialize(bytes, SER_LIMIT).expect("deser bool");
    c.decrypt(ck)
}

#[test]
fn faithful_round_trip() {
    // ----- key-holder side (single-machine stand-in; ck never leaves this scope) -----
    let (ck, sk) = generate_keys(ConfigBuilder::default().build());
    let mut sk_bytes = Vec::new();
    safe_serialize(&sk, &mut sk_bytes, SER_LIMIT).expect("ser ServerKey");
    // The developer's secret inputs, encrypted by the key-holder. Hand-authored v1 manifest:
    //   slot 0 -> 50 (u8), slot 1 -> 37 (u8).
    let mut in0 = Vec::new();
    safe_serialize(&FheUint8::encrypt(50u8, &ck), &mut in0, SER_LIMIT).expect("ser in0");
    let mut in1 = Vec::new();
    safe_serialize(&FheUint8::encrypt(37u8, &ck), &mut in1, SER_LIMIT).expect("ser in1");
    println!("[stand-in key-holder] ServerKey serialized: {} bytes", sk_bytes.len());

    // ----- untrusted host side (only the public ServerKey + input ciphertexts) -----
    nf_fhe_init();
    assert_eq!(
        unsafe { nf_fhe_load_server_key(sk_bytes.as_ptr(), sk_bytes.len()) },
        0,
        "load_server_key failed"
    );
    let s0 = unsafe { nf_fhe_load_input(W8, in0.as_ptr(), in0.len()) };
    let s1 = unsafe { nf_fhe_load_input(W8, in1.as_ptr(), in1.len()) };
    assert_eq!((s0, s1), (0, 1), "input slots");

    // Same scenario the old C test drove, now sourced from pre-encrypted input slots:
    //   p = a*b (W16), s = p+7, d = s*2 (W32), lt = a<b (W8), sel = select(lt ? a : b) (W8)
    let a = nf_fhe_host(op(INPUT_SECRET, W8, 0, 0), s0);
    let b = nf_fhe_host(op(INPUT_SECRET, W8, 0, 0), s1);
    let p = nf_fhe_host(op(BIN, W16, B_MUL, a), b);
    let k = nf_fhe_host(op(CONST, W16, 0, 0), 7);
    let s = nf_fhe_host(op(ADD, W16, 0, p), k);
    let d = nf_fhe_host(op(MULCONST, W32, 0, s), 2);
    let lt = nf_fhe_host(op(BIN, W8, B_LTU, a), b);
    let sel = nf_fhe_host(op(SELECT, W8, 0, lt), (a << 32) | b);
    for (name, h) in [("a", a), ("b", b), ("p", p), ("k", k), ("s", s), ("d", d), ("lt", lt), ("sel", sel)] {
        assert_ne!(h, ERR, "op {name} faulted");
    }

    // REVEAL: serialize each result ciphertext out to an export slot (NO decrypt here).
    let ep = nf_fhe_host(op(REVEAL, 0, 0, p), 0);
    let ed = nf_fhe_host(op(REVEAL, 0, 0, d), 0);
    let elt = nf_fhe_host(op(REVEAL, 0, 0, lt), 0);
    let esel = nf_fhe_host(op(REVEAL, 0, 0, sel), 0);
    assert_eq!((ep, ed, elt, esel), (0, 1, 2, 3), "export slots");

    // Host drains the exported ciphertexts out of band.
    let (bp, bd, blt, bsel) = (take(ep), take(ed), take(elt), take(esel));
    println!(
        "[host] exported ciphertext sizes: p(u16)={} d(u32)={} lt(bool)={} sel(u8)={} bytes",
        bp.len(),
        bd.len(),
        blt.len(),
        bsel.len()
    );

    // ----- key-holder side: offline decrypt with the held ClientKey -----
    assert_eq!(dec_u16(&bp, &ck), 1850, "50*37");
    assert_eq!(dec_u32(&bd, &ck), 3714, "(50*37+7)*2");
    assert_eq!(dec_bool(&blt, &ck), false, "50<37");
    assert_eq!(dec_u8(&bsel, &ck), 37, "select(0 ? 50 : 37)");

    // widen-only: comparing the u16 product p at width W8 would narrow -> ERR, not truncate.
    let narrowed = nf_fhe_host(op(BIN, W8, B_LTU, p), b);
    assert_eq!(narrowed, ERR, "narrow-reject must ERR");
    assert_eq!(nf_fhe_fault(), 1, "narrow-reject sets fault");

    // a good REVEAL clears the fault, so ERR stays distinguishable from a real export slot.
    let _ = nf_fhe_host(op(REVEAL, 0, 0, p), 0);
    assert_eq!(nf_fhe_fault(), 0, "good reveal reports no fault");

    println!("faithful round-trip: ALL PASS");
}
