<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Backend W: NTL to WebAssembly</h1>

**Status: 2026-12-07. The translation is written and proved end to end against the WebAssembly semantics
([`hol/tr/wasm/wasmCoreScript.sml`](../../hol/tr/wasm/wasmCoreScript.sml)), with no cheats or oracles: `wasm_run_correct` in
[`wasmRunScript.sml`](../../hol/tr/wasm/wasmRunScript.sml) says that invoking the function with the control block's address runs
the machine as `run` does, for any program, any fuel and any choice of blocks. `wasm_module`
([`wasmEmitScript.sml`](../../hol/tr/wasm/wasmEmitScript.sml)) encodes the function as a binary module. The four benchmarks'
modules, evaluated in HOL and run under node with `web/`'s C VM as the hand-over, agree with `nfrun` on 310 runs each, and run 3 to
6 times faster than it. The binary encoder is not proved, and nothing outside HOL writes a module for a file yet.**

Backend B takes NTL ([translator.md](translator.md)) straight to Arm64, proved against the L3 model of Armv8. Backend W does the
same for WebAssembly, so that a web page runs a program as native code made for it, proved, instead of the tested C VM in `web/`.
The pinned CakeML has no WebAssembly target, so there is no model of WebAssembly to borrow as backend B borrows L3's: the
semantics is written here, and trusted, as the GPU backends' models of MSL, SPIR-V and WGSL are
([`hol/gpu/backend`](../../hol/gpu/README.md)).

## What is trusted

1. **`wasmCore` is WebAssembly, for the instructions it has.** It is a transcription of the reduction rules of the WebAssembly Core
   Specification, Release 2.0, chapter 4 (Execution): one HOL clause per rule, each with the rule it transcribes beside it as a
   comment, so it can be checked by reading the two side by side. Where it departs from the specification's form, it says so at
   the top of the file, with the reason the result is the same (below, "How the semantics is cut down").
2. **The engine runs the module by the specification.** A browser's WebAssembly engine, or wasmtime, stands where the CPU stands
   for backend B. Its bugs are below the line, as the CPU's are.
3. **The hand-over import does one machine step.** The code imports `step` and calls it with the control block's address for every
   instruction it does not translate. The run theorem assumes (`hf_ok`) that the call returns with the control block holding the
   state one `step` of the machine leaves and the host's state the world it leaves, keeps the memory's length, and keeps `Inv`,
   whatever else of memory the caller relies on, as backend B assumes of a call of `nf_pk_step` (`vm_call_ok`). What implements it is the web build's choice: `web/`'s tested C VM today, or the runner compiled by
   `pan_to_wasm` ([webassembly.md](webassembly.md), route (d)) once that is proved.
4. **The binary.** Until an encoder is proved against a decoder, as SPIR-V's is (`spv_enc_dec`), the encoding of the module is
   trusted too. The engine's validator checks it is a well-formed module, but not that it is this one.
5. **The page's script**, which instantiates the module, gives it the memory and the `step` import, and calls it, is trusted as
   `nfrt.c` is.

**Not trusted:** everything in `hol/tr/wasm` but `wasmCoreScript.sml` and `wasmEmitScript.sml` is proved from the first.

**Evidence for item 1.** [`hol/tr/wasm/test`](../../hol/tr/wasm/test) runs random modules of the subset under node (V8) and under
`wasmCore` evaluated in HOL, and compares the outcome: trap or result, the result, and the memory's first and last 128 bytes, where
the modules' loads and stores fall. The modules use every instruction of the subset, the host import included, with nested blocks,
`br_table`, bounded loops, and addresses at the end of memory so that some accesses trap. On 200 modules (`run.sh 7`, 69 of
them trapping) the two agree on every one.

## The subset

What the code needs, and nothing more, so the trusted part stays small (about 400 lines):

| Kind | Instructions |
|---|---|
| Values | `i32` and `i64`; no floats, vectors or references |
| Numeric | `t.const`; `add`, `sub`, `mul`, `div_u`, `div_s`, `rem_u`, `rem_s`, `and`, `or`, `xor`, `shl`, `shr_u`, `shr_s`; `eqz`, `eq`, `ne`, `lt_u`, `lt_s`, `gt_u`, `gt_s`, `le_u`, `le_s`, `ge_u`, `ge_s`; `extend8_s`, `extend16_s`, `i64.extend32_s`; `i32.wrap_i64`, `i64.extend_i32_u`, `i64.extend_i32_s` |
| Parametric | `drop`, `select` |
| Variable | `local.get`, `local.set`, `local.tee` |
| Memory | `t.load`, `t.loadN_sx`, `t.store`, `t.storeN`, on memory 0 |
| Control | `nop`, `unreachable`, `block`, `loop`, `if`, `br`, `br_if`, `br_table`, `call` of an import |

Block types have no parameters and at most one result. Floats are not in it: NTL's floats are handed over, as backend B hands them
over, and for the same reason. The machine's floats are `floatOps`, integer code proved against IEEE 754, and WebAssembly's
`f64.add` may give any NaN where `floatOps` gives the one canonical NaN (Release 2.0, "NaN Propagation"), so a translation would
need a canonicalising step after every operation that can make a NaN.

**How the semantics is cut down.**

- *One activation.* The module's only function is the one the host calls, and it calls only imports. There is one frame, held in the
  configuration, and no `frame` instruction: the rules for frames are then the identity.
- *The store* is memory 0's bytes and the host's own state, which is what a host function may change besides the store.
- *Host functions* are a parameter, a function from the import's index, the arguments, the memory and the host's state to an
  outcome: divergence, a trap, or results. The specification allows a set of outcomes; a theorem proved for every such function
  holds for the one a host picks.
- *Validation is not modelled.* A configuration validation would rule out has no step. The proofs show the code never reaches one.
  A module that fails validation is refused by the engine and runs not at all.
- *A function, not a relation.* For these instructions a configuration splits into an evaluation context and a redex in at most one
  way (the specification says so of its own example), so `red` finds the redex by recursion: past the values, into a label's body.
  A `br l` found `l` labels deep is reduced by the label it names, `B^l` of the specification, and a `trap` anywhere but alone
  reduces the whole sequence to `trap`, which is `E[trap] -> trap`.

**What the rules say that matters here.** Each is a place where a lowering must take care, and each is proved where it is used:

- `i64.div_s` traps on −2^63 / −1, where NTL gives −2^63. The code tests for a divisor of −1 and negates instead.
- `i64.rem_s` does not trap on −2^63 rem −1; it gives 0, as NTL does.
- Division and remainder by 0 trap. NTL's `NZero` comes first, so the code never divides by 0.
- Shifts take the amount modulo 64, as NTL's `alu_eval` does.
- A comparison gives an `i32` 0 or 1; `i64.extend_i32_u` makes it NTL's 64-bit 0 or 1.
- A load or store traps when `ea + N/8` passes the end of memory, where `ea` is the `i32` address plus the static offset, as a
  number. The code checks the VM address against the instance's size first, as NTL's `NCheck` does, so the engine's check never
  fails.

## The design

**Registers in locals.** r0 to r15 are `i64` locals 1 to 16, for the whole run; local 0 is the parameter, the control block's address.
The fuel is local 17, and two scratch locals follow. Engines allocate locals to registers. A hand-over writes them to the register
block in memory and reads them back.

| NTL | WebAssembly |
|---|---|
| `NLi`, `NSetReg` | `i64.const`, `local.set` |
| `NMov` | `local.get`, `local.set` |
| `NSel` | `local.get` the then and else registers, then the condition `i64.ne` 0, `select`, `local.set` |
| `NAlu` | `add`, `sub`, `mul`, `and`, `or`, `xor`, `shl`, `shr_u`, `shr_s`; `lt_u`, `eq`, `lt_s` then `i64.extend_i32_u`; `mulhu` from four 32 × 32-bit products. The checked `cadd`, `csub`, `cmul` are handed over |
| `NExt` | `i64.extend8_s`, `i64.extend16_s`, `i64.extend32_s`; `i32.wrap_i64` then `i64.extend_i32_u` |
| `NDivu`, `NRemu`, `NRems` | `div_u`, `rem_u`, `rem_s` |
| `NDivs` | `if` the divisor is −1, `0 − x`, else `div_s` |
| `NCharge c` | `fuel <u c`: hand over; else `fuel − c` |
| `NCheck b, imm, n` | `ea = rb + imm`; `ea >u mem_size − n`: hand over |
| `NLoad`, `NStore` | `i64.load`, `i64.load32_u`, `load16_u`, `load8_u` / `i64.store`, `store32`, `store16`, `store8` at the instance's base plus `ea` |
| `NFBin`, `NFCmp`, `NFUn`, `NHost`, `NHostIo` | handed over |
| `XGoto t` | nothing when block t is next; else `pc := t` and to the dispatch |
| `XBranch r, t1, t2` | `local.get r`, `br_if` to the dispatch with `pc := t1`; then as `XGoto t2` |
| `XJump r` | `r <u code_len`, else hand over; `pc := r`, to the dispatch |
| `XHalt`, `XTrap` | handed over |

The `mulhu` code is 52 instructions (38 steps) with two scratch locals. A `mul_wide_u` would make it one, but it is not in Release 2.0.

**Control flow: one loop around a `br_table` over nested blocks.** WebAssembly has no jump to an address. A `br` leaves an enclosing
`block` forwards, to its end, or goes back to the start of an enclosing `loop`, and nothing else. So the function is:

```wat
(loop $dispatch
  (block $hand
    (block $b_n-1 ... (block $b_1 (block $b_0
      (br_table $b_0 $b_1 ... $b_n-1 $hand (local.get $pc)))
      ;; block 0's code: falls into block 1's code, or sets $pc and does br $dispatch
    ) ;; block 1's code
    ...
  ) ;; the hand-over: write the registers back, call $step, read them, br $dispatch if still running, else return
)
```

A block's code sits just after the end of the `block` its `br_table` entry names, so entering it is a jump forwards, and leaving it
for any block is `br $dispatch`, backwards to the loop, then the table. Block k's code falls through into block k+1's, so a block
whose exit is its successor needs no branch at all. A pc that is no block's start is the table's default, the hand-over, which runs
that one instruction by `step` and dispatches again, as backend B's `jr` table does.

Why this shape, and not structured loops:

- **It takes any NTL.** NTL's control flow is any graph, `jr` included, and need not be reducible. The dispatch handles all of it with
  one construction. Structured loops (the Relooper, or the "stackifier" LLVM uses) need a reducible graph, and need either a proof
  of the structuring algorithm or a dispatch for what it cannot structure anyway.
- **It is the proof backend A already has.** Backend A is the same shape in Pancake, a `while` around a choice on the pc, proved with
  one invariant for the loop (`tr_body_correct`). Here the invariant is at the loop's head: the locals hold the machine's registers
  and fuel, `$pc` its pc. A block's theorem is backend B's `block_correct` with label depths for addresses.
- **Its cost is known and bounded.** A taken jump costs the engine a bounds check and an indirect branch through a table, as an
  interpreter's dispatch does, but only once per merged block, not once per instruction. Backend A's dispatch loop, with this cost,
  ran 1.4 to 3.1 times faster than `vm_fast` natively.
- **Structured loops can come later with the same NTL,** as for backend A, either proved or validated per program. The first step
  costs little: wrapping each block's code in a `loop` makes a jump from a block back to its own start, the inner loop of sieve and
  matmul, a direct `br`.

The table and its nesting grow with the program: the JS API limits a function's body to 7,654,321 bytes and its locals to 50,000
(WebAssembly JavaScript Interface, "Implementation-defined Limits"), and sets no limit on nesting or on a `br_table`'s length. A
program whose code would pass the first limit gets the hand-over alone, which runs every instruction by `step`, as backend B does
past 128 MB.

**Memory: one linear memory.** The module imports memory 0, the memory the `step` import works on. It holds the control block, the
register block and the instance's memory, where the host put them; their addresses are in the control block, read on entry:

| Offset | 8 bytes, little-endian |
|---|---|
| k + 0 | pc |
| k + 8 | fuel |
| k + 16 | status, 0 for `Running` |
| k + 24 | halt value |
| k + 32 | the register block's address |
| k + 40 | the instance's memory's address, its base |
| k + 48 | the instance's memory's size |

These are backend B's offsets, with addresses below 2^32. VM address `a` is linear address `base + a`. The run theorem assumes
that the instance's memory ends inside the linear memory, `base + mem_size <= |data|`, so with the bounds check passed, the engine's
own check passes too, and the address the `i32.add` makes does not wrap. The bounds limits, `mem_size − n` for n = 1, 2, 4, 8, are
`i64` locals computed on entry and after each hand-over, as backend B keeps them in x2 to x5. Engines check a WebAssembly access
with guard pages and no instruction; NTL's own check is still needed, since an access outside the instance must stop the program
with `MemFault` at that pc, not trap the module.

**The hand-over.** `nf_pk_step` becomes an import, `(import "nf" "step" (func (param i32)))`, called with k. The code writes r0 to
r15 to the register block and the pc and fuel to the control block, calls it, reads them all back, and goes on at the new pc if the
status is still 0, or returns. As in backend B, a check that fails in the middle of a merged block first gives back the fuel of the
instructions from that one on, so the hand-over sees the fuel `step` would, and the last instruction of the code, if it falls
through, is always handed over. In the semantics, the call is `Invoke` of a host function: its effect is the parameter `hf`, and
the run theorem's hypothesis on `hf` is item 3 above.

**The run theorem.** In the shape of `a64_run_correct`: invoking the function with k, from a memory whose control block holds a
machine state s, under any `hf` that does one `step` (`hf_ok`), `wnext` reaches the function's end, a configuration with no
instructions left and no step, with the control block holding `run` from s for s.fuel + 1 steps, and the host's world the one that
run leaves.

## The proof

In `hol/tr/wasm/`, with no cheats or oracles:

1. `wasmCoreScript.sml`, **trusted**: the semantics. `wstep` is one reduction step, `invoke` the configuration a call of the
   function starts from.
2. `wasmStepScript.sml`: `rnext`, a step of `red` that is not a trap, implies `wnext`. Its steps carry over to a sequence with more
   instructions after it (`red_app`, `rtc_app`) and into a label's body (`red_label`, `rtc_label`), the two contexts the code puts
   them in. `rrun` counts steps, so a run of straight-line code is computed by rewriting.
3. `wasmLowerScript.sml`: the locals (`lreg`, `regs_rel`), the code of each integer operation, and `int_op_correct`: from a
   configuration whose locals hold the VM's registers, an operation's code reduces to the code after it, with the locals holding
   the registers `nop_eval` gives, and the memory, the host's state and every other local as they were. It covers `NLi`, `NMov`,
   `NSetReg`, `NExt`, every `NAlu` but the checked three, and the four divisions once the divisor is not 0.

4. `wasmCtxScript.sml`: the labels around the code as a list of frames (`plug`), and the steps that enter and leave them; memory
   as bytes, read eight at a time (`mem_d`), and what a store changes and keeps.
5. `wasmInsScript.sml`: the code of each instruction the backend translates, with its zero test and bounds check, and
   `ins_correct`: the code ends at the code after it with the state the instruction leaves, or at the hand-over with the state it
   started from. Loads and stores are proved against the layout above (`wrel`), the bounds limits included.
6. `wasmBlockScript.sml`: the block at each pc, a path of up to `cov j` instructions charged at once, its exit, the dispatch, the
   nest of blocks and the hand-over's code; `block_correct`: a block runs at least one machine step, and ends at a block, or at the
   hand-over with the state `step` is to be given.
7. `wasmRunScript.sml`: the function, the control block (`cb`), the entry, the hand-over (`hand_correct`, under `hf_ok`), the loop
   (`loop_correct`, by induction on the fuel), and `wasm_run_correct`.
8. `wasmEmitScript.sml`, **trusted**: the binary format, chapter 5 of the specification, and `wasm_module cov p`, the module whose
   function is `wfunc p.code_len cov p`. It imports the hand-over as function 0, `nf.step`, and the memory as `nf.mem`, and exports
   the function as `run`.

**Evidence for the module.** [`hol/tr/wasm/test/emit.sh`](../../hol/tr/wasm/test/emit.sh) evaluates `wasm_module` in HOL for
sieve, matmul, fib and hash, with every block 32 instructions long at most, and runs each module under node, the hand-over being
`web/nf_vm.c`'s `nf_step` on the control block ([`wstep.c`](../../hol/tr/wasm/test/wstep.c)). At every fuel from 0 to 300, at
seven large ones, at the default and with too little memory allowed, the exit status and the output are `nfrun`'s. V8 accepts each
module, so each is well formed. At the default fuel:

| File | Module, bytes | `nfrun` | Module under node | `nf_step` alone under node |
|---|---|---|---|---|
| sieve | 2,635 | 0.76 s | 0.25 s | 3.92 s |
| matmul | 8,395 | 0.94 s | 0.15 s | 4.06 s |
| fib | 2,681 | 1.29 s | 0.27 s | 4.91 s |
| hash | 5,806 | 0.73 s | 0.18 s | 3.76 s |

Left: a proved encoder, against a decoder, as SPIR-V's is; a choice of blocks from the program's leaders, as backend B's `starts`,
instead of 32 everywhere; `nftr`'s counterpart writing a `.wasm` for a file; and the web page loading it.

## Open decisions

1. **One WebAssembly semantics or two.** Route (d) in [webassembly.md](webassembly.md) is proved against CakeML's big-step semantics
   from its `wasm` branch, in `hol/wasm`; this backend against `wasmCore`, which follows the specification's own rules. Two trusted
   semantics of the same language is one too many. Either `pan_to_wasm` moves to `wasmCore`, or a theorem shows the two agree on
   the instructions both use; the first is less work and leaves one thing to read against the specification.
2. **What implements `step` in a page:** `web/`'s tested C VM, or route (d)'s runner once proved. With the second, the hand-over
   is proved code too, and only `wasmCore`, the engine and the page's script remain trusted.
3. **Self-loops as `loop`.** Proposed above as the first optimisation; to be measured with a prototype before it is proved.
4. **`mul_wide_u`** (the "wide arithmetic" proposal) would make `mulhu` one instruction, once engines ship it and it is in a release
   of the specification.
