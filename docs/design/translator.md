<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> The translator</h1>

**Status: in progress. NTL and the per-instruction translation are proved (`translate_run` in
[`hol/tr/ntlScript.sml`](../../hol/tr/ntlScript.sml)) and so is block merging. Both backends are proved.

- **Backend A**, NTL to Pancake as a dispatch loop: `tr_body_vm_run` in
  [`hol/tr/pan/ntlPanRunScript.sml`](../../hol/tr/pan/ntlPanRunScript.sml) shows that the Pancake function and `vm.pnk`'s `vm_run`, from
  the same state with the same fuel, both return with the same world and memory representing the same machine, for any program and any
  fuel. Joined to CakeML's compiler theorem, that gives `tr_compiled_correct` in
  [`hol/tr/pan/compiled/trCompiledScript.sml`](../../hol/tr/pan/compiled/trCompiledScript.sml): a translated file's Arm64 machine code
  behaves as `nfrun` does on that file. Four files have been taken all the way, the benchmarks sieve, matmul, fib and hash
  ([`trFilesScript.sml`](../../hol/tr/pan/compiled/trFilesScript.sml)), 1.5 to 2.3 times faster than `nfrun`. Any other file goes
  through [`nftra.sh`](../../hol/tr/pan/nftra/nftra.sh), on Arm64, x86-64 or RV64: it compiles the file's translation in the logic
  and proves that code correct for that file. The proof does not depend on the target:
  `tr_file_correct_gen` holds for any 64-bit CakeML target whose configuration meets `tr_target_ok`, and each target adds only that
  check and its own compiler equations. The four benchmarks are also taken all the way for x86-64 (`*_compiled_correct_x64` in
  [`trFilesX64Script.sml`](../../hol/tr/pan/compiled/trFilesX64Script.sml)) and for RV64 (`*_compiled_correct_riscv` in
  [`trFilesRiscvScript.sml`](../../hol/tr/pan/compiled/trFilesRiscvScript.sml)). CakeML has no cv translation of its RISC-V backend,
  so [`backend_riscv_cvScript.sml`](../../hol/vm/compiled/backend_riscv_cvScript.sml) supplies one. The code matches `nfrun` on 311
  runs per benchmark on both: the x86-64 code under Rosetta 2 (`run_x64.sh`), and the RV64 code in an Alpine Linux guest under
  `qemu-system-riscv64` (`run_riscv.sh`). Silver, CakeML's ag32, cannot take Backend A, for two reasons. It is a 32-bit machine, and
  the route works in 64-bit words throughout: `tr_target_ok`, the `ntlPan*` theorems and `nfrun.pnk` itself. And CakeML's own theorem
  for its Pancake compiler (`pan_to_targetProof`) assumes the target is not ag32. Silver goes through Backend B instead, a direct
  translator, as the 32-bit targets do.
- **Backend B**, NTL straight to Arm64: its run theorem is against the ARMv8 model (`a64_run_correct` in
  [`hol/tr/a64/a64RunScript.sml`](../../hol/tr/a64/a64RunScript.sml)), and a proved program, `nftr`, writes its code out for a file
  (`hol/tr/a64/nftr/`). That code runs on an M1 Pro as the VM does, 12 to 27 times faster than `vm_fast`, through `nf_run_native` in
  the C API.

The decisions at the end are open.**

The prepared interpreter, `vm_prep` and `vm_fast`, runs at 2.2 to 3.2 ns a step: 11 to 75 times native C on the four workloads in
[speed.md](speed.md), and 1.8 to 2.4 times slower than Lua 5.5 (`bench/other/`). An interpreter cannot go much further. The translator
turns a `.nfb` file into native code ahead of time. Translating sieve and hash by hand to Pancake gave 1.2 to 5 times native.

This page proposes how to build it so that:

- it is proved, end to end, like `nfrun_compiled_correct`: no unproved code between the file and the machine;
- it runs wherever CakeML runs, the same answers everywhere;
- the backend can change, say to an ARM64 backend of our own, without touching the translator or its proof;
- later optimisations, each proved, can bring it close to native and in places past it.

Nothing a program can observe changes: the ISA, the `.nfb` format, fuel costs, traps and host calls are those of
[`machineScript.sml`](../../hol/machineScript.sml).

## The shape

```
.nfb ──translate──▶ NTL ──optimise (NTL to NTL)──▶ NTL ──backend──▶ Pancake ──CakeML──▶ x64, Arm64, RISC-V, …
       (proved once)         (each step proved                 └──────backend──▶ Arm64 directly (later)
                              or validated)
```

**NTL**, the nanoFahr translation layer, is ours: a small language with its semantics in HOL4. The translator targets NTL, never a
backend, so the translator and its proof are written once. A backend is a second, separate proof from NTL down. Optimisations are
NTL to NTL, so every backend gets them.

## What has to be preserved

What `run` exposes. The C API shows the whole state when a run stops (`nf_regs`, `nf_mem`, `nf_state`), so the translated code must end
in the same state, not only with the same status:

- the 16 registers, the memory bytes, the pc, the fuel left and the status;
- the host calls, in order, with the same arguments, and the world they leave;
- the trap, and where: a trapping instruction is charged its fuel and leaves the pc on itself; running out of fuel charges nothing and
  leaves the pc on the instruction that could not be paid for.

Four facts about the machine make translation possible at all:

1. **Code is not addressable.** No instruction can read or write it, so the code a run starts with is the code it ends with. A
   translation made before the run stays valid for all of it. (The C API lets the host change code between runs, through `nf_code`; a
   translated instance is translated again then, or is run by the interpreter.)
2. **Every instruction is 8 bytes and decoded alone.** Instruction i is whatever bytes 8i to 8i + 7 decode to, so the translator can
   decide each one statically, including those that are illegal or whose module is off.
3. **Every cost is known.** `opcode_cost` depends on the opcode only, so a block's total cost is a constant the translator computes.
4. **Control goes only where the code says, or to a register.** `jmp`, `bnz` and `jal` name their target; `jr` is the only jump to a
   computed pc.

## NTL

Close to the machine, so the translator's proof is short, but with the expensive parts made explicit so that optimisations can act on
them.

**State.** The machine's: 16 registers of 64 bits, the instance's memory bytes, the fuel, the status. NTL adds nothing a program could
see.

**Programs.** A set of blocks, each with a label. Block i starts at machine pc i. A block is straight-line code that ends with one
exit.

**Instructions inside a block:**

| NTL | What it does | Comes from |
|---|---|---|
| `charge n, pc` | if fuel < n, stop with `OutOfFuel` at `pc`; else fuel := fuel − n | every instruction's fuel check |
| `check a, len, pc` | if not `a + len <= mem_size`, stop with `Trapped MemFault` at `pc` | every load and store |
| `op r, f, x, y` | the ALU, extension, division and float operations, exactly as `exec` gives them | the arithmetic instructions |
| `div0 r, pc` | if register r is 0, stop with `Trapped DivZero` at `pc` | divisions |
| `load w, r, a` / `store w, r, a` | the access, already checked | loads and stores |
| `host cap` / `hostio cap` | the host call, with its checks as `exec` does them | `host`, `hostio` |

**Exits:** `goto L`, `branch r L1 L2`, `halt r`, `trap t`, `jump r` (`jr`: to the block for pc r if r < `code_len`, else a `BadPc` trap).

Because `charge` and `check` are instructions and not hidden inside each operation, they can be counted, merged, moved and removed by an
optimisation that proves it may.

## The translator: `.nfb` to NTL

Each instruction becomes a block of its own: `charge cost` first, then the instruction, then an exit to the next pc. That gives one
block per pc, which makes `jr` simple: every pc has a block to jump to. The proof is one lemma per instruction kind: an NTL block run
from a state matching a machine state ends matching the state after one `step`. Each is a short simulation lemma, against `exec`,
which is already the reference every other proof here is about.

**The theorem**, in the form `vm_run_implements_run` has:

    run_ntl (translate p) (SUC s.fuel) s w = run fo host (SUC s.fuel) p s w

That is, the whole final state and the world are equal, for every program, state, host and world. Everything after it is
optimisation and backends.

## Optimisations, NTL to NTL

They are not passes from NTL to NTL. Each is an analysis of the program and lemmas about `run` on it, in `hol/tr`, shared by the
backends; each backend lowers it to its own code, with a proof against those lemmas. The first ones:

1. **Merge blocks.** A block ending in `goto` to a block nothing else enters becomes one block. `jr` can enter any pc, so a pc is only
   merged into its predecessor when a `jr` cannot reach it: when no register value reaching any `jr` can be that pc. Without that
   analysis, merge only the pcs after a `jal`'s return address (those are where `jr` returns land).
2. **One charge per block.** Merged blocks charge their whole cost up front, when the fuel covers it. When it does not, the block runs
   the per-instruction version, so the run still stops at exactly the right instruction. A trap in the middle refunds the cost of the
   instructions after it, so the fuel left is what `step` would leave.
3. **Loop fuel.** For a loop with a trip count known on entry: one charge of trip count × body cost before the loop, with the same
   fallback.
4. **Bounds checks.** Remove a `check` that range analysis proves redundant: the address is in bounds for every value it can have. Hoist
   one out of a loop when the index range is known on entry. The trap stays where `exec` puts it.
5. **Registers in machine registers.** A matter for the backend, but NTL keeps each machine register a separate variable so that a
   backend can.

**Loops settled on entry** (`hol/tr/ntlLoopScript.sml`, items 3 and 4 for one kind of loop). The loops it takes are a
straight-line path ending in `bnz c` back to its first pc, where c is set by `ltu c, i, n`, i goes up once a trip by a register s,
n is never written, and the base of each load and store is either never written or goes up once a trip by a register of its own.
`guard_ok` says what a test on entry settles: when s is 1, i is below n and every access of the n − i trips is in memory
(`range_ok`, one test per access), every trip is in bounds, c is nonzero after each trip but the last and zero after it.
`guard_run` says that those n − i trips are then `run` for (n − i) × the trip's length steps, ending at the pc after the `bnz`. A
backend lowers this as one charge and one test per access before the loop, and none in it.

Two ways to make each one safe:

- **Proved once**: the optimisation's theorem covers every input.
- **Validated per program**: an unproved optimiser proposes, a proved checker accepts or rejects, and a rejected proposal falls back to
  the unoptimised NTL. Only the checker is proved. This is how larger optimisations, solver-driven ones included, can come in
  later without a proof each.

The observational-equivalence base is proved in [`ntlOptScript.sml`](../../hol/tr/ntlOptScript.sml). `nrun_cong` reduces any pass to
one step: block maps that step alike from every state run alike for every fuel. `peep_run` is a proved-once pass that replaces a
block's straight-line register operations (`NLi`, `NMov`, `NExt`, `NAlu`, `NSel`) by any sequence leaving the same register file, with
`prun` as that register effect and `peep_block` as the per-block side condition; fuel, bounds checks, zero checks, traps, loads,
stores, host calls and every exit are untouched. So a register superoptimiser ([`superoptScript.sml`](../../hol/opt/superoptScript.sml))
can feed the translator with no further proof. The higher-payoff passes above (one charge per block, loop fuel, redundant bounds
checks) change where a run stops when the fuel runs out or an access faults, so they are not observational equivalences on their own;
they are realised with a fallback at the backend, and their soundness reduces to `nrun_cong` together with a fuel-coverage side
condition.

The register superoptimiser is wired to the translator in [`ntlSuperoptScript.sml`](../../hol/tr/ntlSuperoptScript.sml). An
untrusted external search ([`bench/ntl_superopt.py`](../../bench/ntl_superopt.py)) extracts a contiguous straight-line run of pure
operations, finds a cheaper sequence with the same register file, and the kernel re-checks that register-file equality once per
rewrite (`prun P = prun P'`); `superopt_peep` turns the checked rewrite into a `peep_block` and `superopt_run` discharges the whole
block map through `peep_run`. What it optimises: contiguous runs of `NLi`/`NMov`/`NExt`/`NAlu`/`NSel`. What it leaves untouched:
memory (`NCheck`/`NLoad`/`NStore`), control, division and its zero check, float operations, host calls, traps and the fuel charge —
a run is split around each of these. The side condition is the **whole** register file, not the live-out set: a rewrite that
changes a scratch register (the `x + x = x << 1` strength reduction of `superoptScript.sml`, which leaves its shift amount behind) is
sound only under a liveness this layer does not have, and is not fed; `bequiv_all_prun` is the bridge that shows an all-register
superoptimiser equivalence is exactly the register-file equality `peep_block` needs. The worked rewrites are real translated
regions: matmul's entry run folds an accumulator to a constant (eleven operations to ten), and the mask set-up shared by sieve and
hash folds and drops a dead load (three to two).

One measured limit, stated plainly. With the per-instruction fuel charge (`NCharge`) that `translate` and block-merge emit, an
`NCharge` sits between every original instruction, and no instruction emits two adjacent pure operations, so the longest contiguous
pure run in a merged block is one — the pass is a sound no-op on that form. The straight-line pure regions that are worth rewriting
(measured: up to eleven operations in matmul, fourteen in hash) are contiguous only once the charge is hoisted to one per block,
which is optimisation 2 above. That hoist is not an observational equivalence (it moves where an out-of-fuel run stops), so it is
realised at the backend with the fallback, and the superoptimiser's cross-instruction wins land there, on the hoisted block body,
not on the charge-per-instruction NTL. The pass is off by default: the shipped `translate`/block-merge pipeline is unchanged, and
turning it on composes the checked rewrites above.

## Backends

**Backend A: NTL to Pancake.** First, because it is the cheapest to prove, and it is portable. CakeML's compiler theorem then takes
it to machine code for every CakeML target, as `nfrun_compiled_correct` does for the runner today. Pancake has no jump to a computed
place, so the shape of the code matters more than anything else. Two shapes, measured:

- **A dispatch loop.** One `while` over a `pc` local; a binary tree on the pc picks the block, and a block starts only where the
  code can arrive: a jump's target, a return address, or behind an instruction `vm_step` takes. Any other pc goes to `vm_step` until
  the machine comes to a start, so the proof asks nothing of the choice. Registers are locals, written back to
  `vm.pnk`'s control block only when an instruction the block does not translate is handed to `vm_step`, which also takes every trap
  and every block the fuel does not cover, at the instruction concerned. The program has one hand-over: such an instruction leaves the
  blocks' loop with its pc, and the hand-over stands behind that loop, inside an outer one that starts the blocks again. `tr_body_correct`
  proves it, with one invariant for both loops. `bench/ntl_proto.py` writes
  this shape from a `.nfb`, with blocks merged up to each jump and each jump target, and is checked against `vm_run` by `bench/check`.
- **Structured loops**, as `bench/translated.pnk` is written by hand: the program's loops as Pancake `while` loops, so a loop's jumps
  cost no dispatch. Faster, but finding the loops in arbitrary control flow, and proving that, is the hardest part.

Seconds, CPU time on a performance core of an M1 Pro. All but the Arm64 column: best of 3, load 3, 2026-11-28. The Arm64 column
(backend B's prototype, below): best of 5, load 6 to 9, 2026-11-30, where the same runs gave `vm_fast` 0.584, 0.667, 0.957, 0.579,
C 0.026, 0.009, 0.029, 0.052 and Lua 0.318, 0.371, 0.536, 0.244, within a twentieth of their columns. At load 13 to 28 the Arm64
figures were the same to the millisecond:

| Workload | `vm_fast` | Dispatch loop (prototype) | Lua 5.5 | Structured, by hand | Arm64 (prototype) | Native C |
|---|---|---|---|---|---|---|
| sieve | 0.555 | 0.399 | 0.302 | 0.132 | 0.045 | 0.025 |
| matmul | 0.647 | 0.264 | 0.351 | — | 0.025 | 0.009 |
| fib | 0.906 | 0.512 | 0.509 | — | 0.053 | 0.028 |
| hash | 0.543 | 0.177 | 0.224 | 0.061 | 0.052 | 0.049 |

The dispatch loop is 1.4 to 3.1 times faster than `vm_fast`, with exactly the machine's fuel (the prototype's step counts equal the
VM's), and faster than Lua on matmul and hash. Structured loops would take sieve and hash about three times further. So backend A
starts as the dispatch loop, and structured loops come later as a second backend shape, with the same NTL.

### Backend B: NTL to Arm64 directly

For the last factor towards C. The prototype, `bench/ntl_a64.py`, takes NTL's blocks to Arm64 assembly and runs 11 to 27 times
faster than `vm_fast` (measured in the same runs), 1.0 to 2.8 times native C, and 3.5 to 10 times the dispatch loop. Its step counts and answers equal the VM's, and so does the whole final state, including runs stopped out of fuel
at ten points in each workload, and six small programs in `bench/a64/` that stop on every kind of trap, compared at every fuel from 0
to 59 (`bench/run_a64.sh`).

NTL is the same, so neither the translator nor the optimisations change. Backend B is for Apple Silicon first, and the same code
runs on any Arm64 that keeps x18 free, as Linux and Windows do. **Intel Macs keep backend A.** Rosetta 2 runs x86-64 code on Apple
Silicon, not Arm64 code on Intel, so an Arm64 backend gives an Intel Mac nothing. There, CakeML compiles backend A's Pancake to
x86-64, as it does on every other CPU where backend B is missing.

**Registers.** Every VM register has a machine register for the whole run, so a block reads and writes no memory but the program's:

| What | Arm64 | Why there |
|---|---|---|
| r0 to r9 | x19 to x28 | callee-saved: they survive a call out |
| r10 to r15 | x9 to x14 | caller-saved: written back at every call out anyway |
| fuel | x15 | |
| control block k (vm.pnk's layout) | x0 | the argument, and the argument of a hand-over; kept on the stack across a call |
| memory base | x1 | |
| bounds limits for 1, 2, 4 and 8 bytes | x2 to x5 | max(mem_size − n + 1, 0), computed on entry and after each hand-over |
| scratch | x6, x16, x17 | never live across a block's exit |
| unused | x18 | reserved by Apple's ABI |
| frame | x29, x30, sp | AAPCS64 |

**Blocks.** Each NTL operation has a fixed lowering:

| NTL | Arm64 |
|---|---|
| `NCharge` of a block, cost c | `subs x15, x15, #c; b.lo` a path that adds c back and hands over at the block's first pc |
| `NCheck b, imm, n` | ea := rb + imm (no instruction when imm is 0); `cmp ea, lim_n; b.hs` a hand-over at this pc |
| `NLoad` / `NStore` | `ldrb`, `ldrh`, `ldr w`, `ldr x` / `strb`, `strh`, `str w`, `str x` at [x1, ea]: little-endian, and unaligned accesses are allowed for normal memory |
| `NLi` | `movz` or `movn`, then `movk` |
| `NAlu` | `add`, `sub`, `mul`, `and`, `orr`, `eor`, `umulh`; `lslv`, `lsrv`, `asrv`, which take the shift modulo 64 as `alu_eval` does; `cmp` and `cset` for `ltu`, `eq`, `slt`. The checked `cadd`, `csub` and `cmul` are handed over in the prototype; natively they are `adds`/`subs`/`smulh` with the overflow test and the tests for `undefined_word` |
| `NSel` | `cmp xB, #0` then `csel xA, xC, xD, ne`: two instructions and no branch |
| `NExt` | `sxtb`, `sxth`, `sxtw`, and a 32-bit `mov` for `zext32` |
| `NZero` | `cbz rc,` a hand-over at this pc |
| `NDivu`, `NDivs`, `NRemu`, `NRems` | `udiv`, `sdiv`, and `msub` for the remainders. Arm64 gives −2^63 for −2^63 / −1 and 0 for its remainder, as `exec` does |
| `NFBin`, `NFCmp`, `NFUn` | handed over (below) |
| `NHost`, `NHostIo` | handed over (below) |
| `XGoto t` | `b` to block t, or nothing when block t comes next |
| `XBranch r, t1, t2` | `cbnz r,` block t1, then block t2; right after the compare that set r, `b.lo`, `b.eq` or `b.lt` on its flags |
| `XJump r` (`jr`) | when the code has at most four `jal`, `cmp r, #ret; b.eq` the block at each return pc; then `cmp r, code_len; b.hs` a hand-over; then a table of every pc, 32-bit offsets: `adr`, `ldrsw`, `add`, `br` |
| `XHalt`, `XTrap` | handed over: they happen once a run |

A block starts where the dispatch loop's do, at pc 0, every jump target and every pc after a control transfer, but runs on through
every fall-through and every `jmp`, copying the code it reaches, until a conditional branch, a `jr`, a `jal`, an instruction it hands
over, a pc already on its way, or 32 instructions. Merging along any `goto`, not only to i + 1, is `mblock` going on at t
instead of i + 1, and `merge_step`'s proof with t for i + 1. A direct jump is a direct branch: there is no dispatch at all on any jump
whose target the code names. Only `jr` goes through the table, and only a pc that a block starts at has an entry of its own. Every
other entry is the hand-over, which runs that one instruction and then goes on through the table.

**Fuel.** One charge per merged block, optimisation 2 above. When the fuel does not cover the block, the hand-over runs its first
instruction alone, and every later pc it reaches is again a block or a hand-over, so the run stops at the instruction the machine
stops at. A check that fails in the middle of a block gives back the cost of the instructions from that one on, so the hand-over sees
the fuel `step` would, and charges and traps exactly as `step` does. Nothing in a block before its check or zero test has changed
anything that instruction reads. One case needs care: the last instruction of the code, if it falls through, must run and then trap
`BadPc` on itself, so it is always handed over, never run natively and then again.

**What limits it, and what could go.** Measured by leaving each out of the prototype in turn, which no longer keeps fuel or traps
(best of 5, load 13 to 22):

| Workload | Arm64 | without fuel charges | without bounds checks | without both | C |
|---|---|---|---|---|---|
| sieve | 0.047 | 0.042 | 0.049 | 0.041 | 0.027 |
| matmul | 0.025 | 0.019 | 0.019 | 0.019 | 0.009 |
| fib | 0.065 | 0.064 | 0.066 | 0.064 | 0.029 |
| hash | 0.051 | 0.051 | 0.052 | 0.051 | 0.051 |

(Measured before the `jr` change, which then took fib from 0.066 to 0.053.) So the fuel charges cost a fifth of matmul and a tenth of
sieve, the bounds checks a fifth of matmul, and neither anything on fib or hash. Hash already runs at C's speed: it is one chain of
multiplications, each waiting for the last. With both gone matmul is still twice C, and the rest of the gap is what C's compiler
does to whole loops: it vectorises matmul's inner loop with SIMD, unrolls it, and turns sieve's clearing loop into wide stores.
Fib's gap was the indirect branch of `jr`, which the return-address test above mostly closes; the rest is C's `bl`/`ret` and the
CPU's return predictor.

What could go, with fuel and traps exactly as they are:

1. **Loop fuel** (optimisation 3): one charge for a loop's whole trip count on entry, when the count is known there, and the blocks as
   now when the fuel does not cover it. Worth the fifth and the tenth above. Without a known count, unrolling k iterations with one
   charge for all k, and a refund on each early exit, which is a constant per exit, halves or quarters the charges.
2. **Bounds checks** (optimisation 4): one check of the range a loop's index sweeps, on entry, when it is known there, with the
   checked loop as the fallback. Within a block, accesses through the same base register can share one check of the widest offset,
   falling back to the block's checked version when it fails, so the trap is still at the access that faults. (Guard pages, as
   WebAssembly engines use, do not fit: an address here is any 64-bit value, not a 32-bit index.)
3. **Then the loop transformations C makes**: unrolling, and SIMD, once a loop has no charge or check inside. Only with those does
   matmul get near C. Each needs its proof, or validation per program as for NTL to NTL.
4. **Returns**: a `jal` lowered to `bl` and the `jr` that returns from it to `ret`, so the CPU's return stack predicts it, would need
   the translator to know which `jr` returns from which `jal`, an analysis of the program's own stack discipline.

Changing what a program can observe, by charging fuel per loop without the fallback, or masking addresses instead of trapping, would
gain more, but those are open decisions 3 and 4, not proposed here.

**Hand-over to the interpreter.** Anything unusual goes to vm.pnk's `vm_step`, the proved single step: the registers are written to the
instance's register block and the pc and fuel to its control block, `nf_pk_step(k)` runs one step, and the code reloads everything
and, if the status is still `Running`, goes to the block for the new pc through the table. Floats, host calls, `halt`, traps,
instructions that do not decode and blocks the fuel does not cover all go this way. That keeps every trap, every host call and the
float functions in the one place they are already proved, and makes backend B's own proof about integer code only. Floats stay there
for a second reason: the L3 model below has no floating point, and Arm64's hardware NaNs are not obviously the `floatops` the runtime
is proved with. Host calls can come inline later, as a direct call to `nf_vm.c`'s host shim with the checks in the block.

**Floats, later.** Three routes to floats in native code:

- (a) Extend the L3 model with floating point. That adds a specification of Arm's floats written here, which nothing has checked
  against Arm's own: the weakest ground.
- (b) Prove against Arm's own ASL, which the pinned HOL has for v8.6-A (`examples/l3-machine-code/arm8/asl-equiv`), floating point
  included. The machine's floats can match the hardware exactly. `floatOps` gives every NaN result as the one canonical NaN,
  0x7FF8000000000000 (`nan_out64`), and Arm64 in default-NaN mode (`FPCR.DN` set, round to nearest even, no flushing to zero) gives the
  same. The proof is then that ASL's `FPAdd`, `FPMul`, `FPDiv`, `FPSqrt` and the conversions, under that `FPCR`, are `floatSpec`'s
  operations. That is large, but it is against the authoritative specification.
- (c) Call the proved software floats, `float.pnk`'s functions, straight from the native code instead of through `vm_step`. That is
  no new semantics, the same trust as the hand-over, and much less of the cost of a hand-over.

Proposed: (c) first, then (b) if programs that use floats heavily need the hardware. None of the four workloads uses floats.

**Host calls, later.** `NHost` inline: the capability looked up in the instance's table at run time, then a direct AAPCS64 call to
`nf_vm.c`'s host shim, with x9 to x15 (r10 to r15 and the fuel) saved around it; x19 to x28 survive any call. `NHostIo` the same, with
its bounds, `io_cap` and output-length checks in the block before the call, in `exec`'s order. In the proof the call is one step
outside the model whose effect is `host.h_word` or `host.h_bytes`, as CakeML's `targetSem` treats a call to the FFI.

**Ahead of time, and signing.** The code is made before the program runs and linked like any other code, so none of macOS's rules for
code made at run time apply: no `MAP_JIT`, no `pthread_jit_write_protect_np`, no `com.apple.security.cs.allow-jit` entitlement, and no
page that is ever writable and executable. Code sits in `__TEXT`, read and execute only. The `jr` table holds offsets relative to
itself, so it needs no relocation or rebasing at load time and can sit in read-only memory too. The linker signs the result ad hoc, as
every Arm64 binary on macOS must be; a release is signed, hardened and notarised as usual. iOS, which allows no code made at run time
at all, works the same way. Code that arrives at run time stays on the interpreter. Neither PAC (no `arm64e` slice is needed) nor BTI
(macOS does not enforce it) constrains the code; on Linux with BTI on, each table entry would start with `bti j`.

**Linking with the C runtime.** `nftr` writes, per program, one function under the AAPCS64 calling convention, in an assembly file
linked with `hol/vm/rt/nf_vm.c` and the CakeML-compiled `api.S`. It runs on the control
block `nf_vm.c` lays out: pc at k, fuel at k + 8, status at k + 16, halt value at k + 24, and the register block, memory and memory
size it points to at k + 32, k + 40 and k + 48. It uses the C stack, 112 bytes of it (96 in the proved code), never CakeML's.
The host calls it through `nf_run_native(inst, fn)`, which takes the same `busy` guard as `nf_run`. Just before the function, `nftr`
puts the bytecode it was made from, the bytecode's length and modules, and the eight bytes `nftr-a64`. `nf_run_native` compares these
with the instance's. If they differ (fact 1 above: the host may change the code between runs), it runs `nf_run` instead. The proved function is position-independent, with no relocation at all: the
hand-over's address is passed in as a second argument, rather than reached by a branch the linker fixes up.

**How it is proved.** Two routes.

(a) **Once, against HOL4's ARMv8 model.** The pinned HOL has Anthony Fox's L3 model of Armv8-A in
`examples/l3-machine-code/arm8`: `arm8_state` with a flat byte memory, `NextStateARM8`, the model's own `Encode` and `Decode`,
`arm8_stepLib` to evaluate a step, `arm8_progLib` for Hoare triples of instructions, and `arm8_decompLib`. It covers the integer
instructions, loads and stores, branches and system registers. It has no floating point and no SIMD. CakeML's arm8 target is proved
against the same model (`arm8_encoder_correct : encoder_correct arm8_target`, in
`compiler/encoders/arm8/proofs/arm8_targetProofScript.sml`), so this is the model the runner's theorem already trusts. The same
directory also has the Arm ASL for v8.6-A in HOL (`asl-equiv/`), with instruction-by-instruction proofs that L3 agrees with it for
add and subtract, the logical operations, move-wide and immediate loads and stores, which narrows what is trusted of L3 for most of
what backend B uses. There are two ways to use the model:

- (a1) Lower NTL to CakeML's `asm` language and take `encoder_correct` as given. That reuses a proof, but `asm` has no multiply
  except `LongMul` (two instructions), no conditional set (so `ltu` becomes a branch), and only base-plus-offset addresses (so every
  access costs an extra add). Those are the instructions the hot loops above are made of.
- (a2) Define the backend as a HOL function from NTL blocks to the model's `instruction` datatype, encoded by the model's `Encode`,
  and prove one lemma for each lowering in the table above with `arm8_progLib`, then a block lemma and a run lemma, in the shape of
  `translate_step`, `merge_step` and `translate_run`. The state relation is the register table above, the control block's layout, and
  the instance's memory at x1. A call to the hand-over is a step outside the model, specified by what `vm_step` does, as CakeML's
  `targetSem` treats a call to the FFI: by an oracle that the call does what its theorem says.

(b) **Per program, by translation validation.** An unproved emitter writes the code; a checker, proved once, decodes it with the
model's `Decode` and accepts it only if each block is the expected code for its NTL block; only accepted code is linked. But a checker
that recognises the lowerings needs the same lemma per lowering that (a2) needs, so it saves no proof. A checker that does not
(symbolic execution with a solver, or `arm8_decompLib` run per program) moves trust into a large tool, or needs HOL at build time.

**Recommendation: (a2).** NTL is small and fixed, the lowering is a table of templates, and each template is a short lemma about a
few instructions: the shape that already worked for `translate_step`. The theorem covers every program, the emitter is that HOL
function itself, made into a program as `nftr` is, and nothing runs HOL when a file is translated. Its instructions are the ones the
prototype measured. Translation validation stays for later optimisations that a once-for-all proof would make costly, such as
registers across blocks or SIMD, as for NTL to NTL.

**The proof.** In `hol/tr/a64/`, ten theories, with no cheats or oracles:

1. `a64StepScript.sml`: what each instruction the backend uses does, as the L3 model has it. One lemma per instruction, with its
   register fields as variables other than 31: placed at the pc by the model's own `Encode`, `NextStateARM8` takes it to a named
   state. `arm8_stepLib` steps the instruction from its bits with the fields left symbolic, so a lemma is a few lines. Proved:
   `add`, `sub`, `mul`, `umulh`, `lslv`, `lsrv`, `asrv`, `udiv`, `sdiv`, `and`, `orr`, `eor`, `mov`, `cmp` (with the flags it sets),
   `cset`, `csel`, `msub`, `sxtb`, `sxth`, `sxtw`, `movz`, `movk`, `adr`, `ldrb` and `strb` at a base plus an index register,
   `ldrh`, `ldr w`, `ldr x`, `strh`, `str w` and `str x` there at any address, `ldrsw` there at an aligned address, `ldr x` and `str x`
   at a base plus an immediate, `add`, `sub` and `subs` of a 12-bit immediate, `add` and `sub` on the stack pointer, `tst` for the
   three alignment masks, and the branches `b`, `br`, `blr`, `ret`, `b.cond`, `cbz` and `cbnz`.
2. `a64LowerScript.sml`: the register map (`vreg`), the state relation, and `alu_code_correct` for `NAlu`: its code, run from a
   state holding the VM state, ends holding the state `nop_eval` gives, with the memory, the fuel and every register outside the map
   unchanged. It covers every operation the backend translates (all but the checked `cadd`, `csub` and `cmul`).
3. `a64DataScript.sml`: constants, moves and memory. A constant is `movz` and three `movk` into any register (`li_code_correct`);
   `NLi` and `NMov` are proved from it and from `mov`. An access computes its address into x16, the base register plus the offset,
   which goes through x17 as a constant, and then reads or writes at x16 plus x1, where the instance's memory starts (`a64_mem`).
   Proved, once the bounds check has passed: `NLoad` of 1 byte at any address, of 2, 4 and 8 bytes at an aligned host address, each
   ending with `load_le` of the instance's bytes; and `NStore` likewise, 1 byte at any address and 2, 4 and 8 at an aligned one,
   ending with `mem_write`. This theory builds in two to four minutes, most of it the 8-byte store; the others take seconds.
4. `a64CheckScript.sml`: the code that can leave a block early, and the exits that name their target. The state relation here is the
   whole one (`a64_rel`): registers, memory, the fuel in x15, the bounds limits in x2 to x5, and what a run never changes, such as
   the control block's address in x0, the hand-over's in x7, the stack pointer and x29. Each lemma says where the pc goes, by the
   condition `nop_eval` tests, and that the VM's state is in place on both ways, so a hand-over finds it:
   - `charge_correct`, for a charge of up to 4095: `subs`, then `b.lo` taken exactly when the fuel does not cover it. The fuel has
     been taken off by then, so a hand-over starts with an `add` that gives back the cost from its instruction on, and
     `refund_correct` says the fuel is then what the machine has there.
   - `guard_correct`: the address, one instruction for an offset between -4095 and 4095, then `cmp` with the width's limit and
     `b.hs`, then `tst` and `b.ne`. The code goes on exactly when the access is in bounds and aligned. `checked_load_correct` and
     `checked_store_correct` add the access, and say that a store changes no byte outside the instance's memory, which is what keeps
     the code itself as it was.
   - `zero_correct` for `NZero`, `goto_correct` for `XGoto` and `branch_correct` for `XBranch`.
5. `a64OpsScript.sml`: `ext_correct` for `NExt`, `div_correct` and `rem_correct` for the four divisions once the divisor is not
   zero, shorter constants, a compare with a constant and a branch, and `jump_correct` for the table: `adr`, `ldrsw`, `add`, `br`.
6. `a64InsScript.sml`: `ins_correct`, one lemma for every instruction the backend translates, less its charge and its exit. Its code
   ends either after itself, with the state `nops_eval` gives, or at its hand-over, with the state it started from. `ok_ins` says
   which instructions those are. `cadd`, `csub`, `cmul`, floats, host calls, `halt`, `trap`, a jump to outside the code and an
   instruction that would fall off the end of the code are handed over.
7. `a64BlockScript.sml`: the block for each pc, and `block_correct`. A block covers a path: an instruction, then the target of each
   exit that has only one, fall-through, `jmp` and `jal` alike, for as many instructions as a bound chosen per pc, at most 4095.
   From the block's start the processor reaches the code for the machine's new pc after at least one machine step, or a hand-over
   with the machine's state in place. The bounds, and the likely targets a `jr` compares with before it uses the table, are
   variables in the theorem, so whatever chooses them needs no proof.
8. `a64LoopScript.sml`: the structured-loop lowering, for a pc where a loop `ntlLoop` takes starts. `loop_at` recognises such a
   loop; the guard's code (`g_head`, `g_chk`, `g_fuel`, laid out by `lay`) and `lblock` — the block that runs the guarded loop,
   falling back to the ordinary block when a test fails — are defined. `fast_ins` is proved: one body instruction, with no fuel
   charge and no bounds check, simulates its native code and advances the pc by its length. The loop-level theorem for `lblock`, as
   on x86-64 below, is in progress, and `a64_run_correct` does not yet call `lblock`.
9. `a64MemScript.sml` and `a64RunScript.sml`: the whole function, `a64_words`, and the run theorem below.

**The run theorem.** `a64_words` is the function's code as 32-bit words: the shared code that enters, loads the registers, calls
`vm_step` and returns; then the `jr` table; then a block for every pc. `a64_run_correct` is about a call of it, with x0 the control
block, x1 the address of `vm_step`'s call, and the control block holding a machine state s, for any program and any fuel the control
block can hold, below 2^64. The processor, by the model's own `NextStateARM8`, reaches the return address. The control block then
holds the state of `run` from s for s.fuel + 1 steps, by when the machine has stopped (`termination`), and the host's world is the
one that run leaves. The stack pointer and x19 to x30 are as they were, and what else `vm_step` needs of memory (`Inv`) still holds.
`last_falls_off` and `falls_off_step` say what happens at the end of the code: the last instruction, when it would fall through, has
no code of its own but a hand-over, and the machine runs it once and traps `BadPc` on it.

What it assumes:

- `vm_call_ok`: a call of the address in x1, with the control block holding a running state, returns with it holding the state that
  one `step` leaves, and the world that step leaves. It keeps x19 to x29, the stack pointer, this function's stack and its code, as
  AAPCS64 asks. Whatever the host does in that call is a relation in the theorem, not steps of the model.
- `lay_ok`: the control block, the registers, the memory, 96 bytes of stack and the code do not overlap, they are aligned, and an
  instance's memory ends inside the address space. The code starts at least 128 MB below 2^55, and the hand-over and the return
  address are below it, which any user-space address is.
- `inv_ok`: what else `vm_step` needs of memory, the bytecode for one, lies outside what this function writes.
- `a64_ok`: the processor is in user mode, little-endian, with no exception pending, and the alignment check on loads and stores
  (`SCTLR_EL1.A`) off, as macOS and Linux run user programs. The stack alignment check and address tagging can be on or off, as the
  system has them.
- The status codes: 0 for `Running`, and not 0 for any other.

It says nothing of the vector registers, which the model does not have and the code does not use.

A direct branch reaches 128 MB, and a conditional one 1 MB. When the whole function is under 1 MB (`near`), a conditional branch
goes straight to a block: a `jnz` is `cbnz` to its target, a `jr` tries each return address with `cmp` and `b.eq` to its block, and
a `jnz` right after a compare of the register it tests (`ltu`, `eq`, `slt`) branches on the compare's flags. Otherwise a conditional
branch jumps over a `b`, which reaches 128 MB. A compare with a constant below 4096 is one `cmp`; a larger one goes through x16. A
program whose code would be 128 MB or more, or with a block of 1 MB or more, gets the shared code alone, which hands over every
instruction. It is then slower than the interpreter, but the theorem holds for it as well.

**The program that writes the code.** `nftr NAME < program.nfb > name.S` writes one function,
`void NAME(nf_state *k, void (*step)(nf_state *))`, as `.long` words, for `nf_run_native`, which passes `nf_pk_step` as `step`. It is
written as HOL functions and turned into a CakeML program:

- `a64EmitScript.sml` computes each instruction as a number, and proves the numbers are the model's `Encode` of the proved code's
  instructions.
- `nftr/a64NftrScript.sml` reads the file, chooses the blocks, lays them out and writes the text. `nftr_thm`: when it writes code, the
  file is one the machine's `parse` accepts, with no limits set and the float module allowed, the bytecode before the function is the
  file's, and the function's words are `a64_words` for that file's program, so `a64_run_correct` is about them. Blocks start at jump targets and after control transfers, and follow the program
  for up to 32 instructions. A `jr` tries the return addresses first when there are at most four.
- `nftr/nftrProgScript.sml` is the program. `nftr_semantics`: run on a file, it writes what the HOL function says. A file it cannot
  translate gets a message on standard error, and an `#error` line as its output, so that a build using it stops.
- `nftr/compiled/` compiles it to Arm64 in the logic, with CakeML's compiler (`nftr_compiled`), and joins all of it
  (`nftr_compiled_correct`). The binary, given a C identifier and a file the machine's `parse` accepts, writes that file's bytecode and
  then the words `a64_run_correct` is about, or stops early for lack of stack or heap. It refuses no such file. What is assumed is how
  the loader and CakeML's start-up code set up the machine, as in every CakeML end-to-end theorem. The assembler reading `.long` lines
  is trusted.

`NFTR=hol/tr/a64/nftr/compiled/nftr bench/run_a64.sh` checks and times its code. On an M1 Pro the six programs in `bench/a64/` leave
the VM's state at every fuel from 0 to 59, and the four workloads leave it at the end and at ten points out of fuel.
`bench/a64/run_native.c` does the same for a program that calls the host, with the host's calls compared, and for instances whose code
is not the code translated, with each of its bytes changed in turn. Seconds, best of 5, load 9, 2026-12-05, with the prototype run
just before for comparison:

| Workload | `vm_fast` | Arm64 (`nftr`) | Arm64 (prototype) | Native C | Times `vm_fast` | Times C |
|---|---|---|---|---|---|---|
| sieve | 0.592 | 0.044 | 0.045 | 0.026 | 13.5 | 1.7 |
| matmul | 0.673 | 0.025 | 0.025 | 0.009 | 27.1 | 2.8 |
| fib | 0.949 | 0.047 | 0.054 | 0.029 | 20.4 | 1.6 |
| hash | 0.587 | 0.051 | 0.051 | 0.051 | 11.5 | 1.0 |

The proved code is as fast as the prototype on sieve, matmul and hash, and faster on fib. Two measures brought it there: loads and stores proved at any address, so no alignment test (matmul and fib
had taken a third longer with it), and the direct conditional branches above (fib had taken 1.4 times as long without them).

An access whose offset is 0 checks and uses its base register itself; any other computes its address in x16 first.

A constant is built as the prototype builds it (`lis_code`): its background is all ones when more of its four 16-bit halves are all
ones than are zero, and 0 otherwise; `movn` or `movz` sets the first half that differs from the background, and `movk` each other
one. A constant equal to its background is one `movn` or `movz`.

**What the model and its library ask for that hardware does not.** `arm8_stepLib` gives its load and store theorems for aligned
addresses only, though the model itself faults on an unaligned access only when `SCTLR.A` is set, or for an atomic or ordered
access, as hardware does. A VM access can be at any address. So `a64StepScript.sml` evaluates the model's `Mem` and `write'Mem` for
an access at any address itself, with `SCTLR_EL1.A` off among the conditions (`a64_ok`), and the code has no alignment test. An
earlier version tested the address (`tst`, `b.ne`) and handed an unaligned access over to `vm_step`; on matmul and fib that test cost
a third of the time. `arm8_stepLib` also evaluates loads and stores with the stack alignment check off (`SCTLR_EL1.SA0`), and
branches with address tagging off (`TCR_EL1.TBI0` and `TBI1`), and systems run programs with both on. So `a64StepScript.sml`
evaluates those instructions from the model's definitions itself. The check is made only when the base is the stack pointer, which
it never is here. Tagging changes a branch's target only when its top byte or bit 55 is set, so each branch lemma asks for a target
below 2^55 (`low`). And the model has no floating point, so floats stay with `vm_step` until it has; translating them would mean
extending the model first.

What would remain trusted, beyond what TRUST.md trusts today: that L3's model is the M-series CPU for these instructions, and that a
call from the native code to the exported `nf_pk_step` does what `vm_step` does. That second assumption is the one TRUST.md already
makes for every call from C, since CakeML proves a program run from `main` and has no theorem for an exported function called from
outside. Writing the code as `.long` words of the model's `Encode`, rather than as assembly text, keeps the assembler out of it.

### Backend B on x86-64

Backend B's counterpart for x86-64, for Intel Macs and x86-64 Linux, which today have only backend A. The same NTL, the same
translator and optimisations, the same hand-over to `nf_pk_step`, and the same shape of proof, in `hol/tr/x64/`.

**The model.** HOL4's L3 model of x86-64, `examples/l3-machine-code/x64` in the pinned HOL: `x64_state` with a flat byte memory, as
`arm8_state` has, `x64_next` and `NextStateX64`, the model's own `encode` from an instruction to its bytes and `x64_decode` back, and
`x64_stepLib` to evaluate a step from the bytes. It covers the integer instructions, loads and stores at any address, branches, and
SSE. CakeML's x86-64 target is proved against the same model (`x64_encoder_correct`), so it is the model the runner's theorem already
trusts on x86-64. As for Arm64, the code is the model's `encode` of the proved instructions, written out as bytes, so the assembler is
not trusted.

**Registers.** x86-64 has sixteen general registers, so the VM's sixteen cannot all have one, as they do on Arm64. Ten do, and the
other six live in slots of the stack frame, which every arithmetic instruction can take as an operand:

| What | x86-64 | Why there |
|---|---|---|
| ten VM registers | rbx, rbp, r12 to r15, rsi, rdi, r8, r9 | chosen per program: the ones its code uses most |
| the other VM registers | `[rsp + 8j]`, slot j below 16 | an operand of `add`, `cmp`, `imul`, `mul` and `mov` as a register is |
| fuel | r10 | |
| memory base | r11 | an access is `[r11 + rax]` |
| scratch | rax, rcx, rdx | rax the result and the address; rcx a shift's count, as `cl`; rdx the high half of `mul`, and `div` |
| control block k, the hand-over's address, the bounds limits | the stack frame | the limits are compared as memory operands, `cmp rax, [rsp + d]` |

Which VM registers get machine registers is a variable of the theorem (`vloc`, any map from the sixteen to distinct places that
`vloc_ok` accepts), as the block bounds are for Arm64, so `nftr` chooses it per program with no proof. The benchmarks show why: fib's
hot registers are r10 to r15, sieve's and matmul's are low ones.

**Code.** Each NTL operation reads its operands through rax, rcx or rdx and writes its result from there: `mov rax, b; op rax, c;
mov a, rax`, where b, c and a are each a register or a slot. Shifts take their count in `cl`, which x86-64 takes modulo 64 as
`alu_eval` does. `mulhu` is `mul`, which leaves the high half in rdx. `ltu`, `eq` and `slt` are `cmp`, then `setb`, `sete` or
`setl` and a zero extension. A constant is one `mov` of a sign-extended 32-bit immediate: to a register in the 10-byte `movabs`
form, the one the model's `encode` picks, and to a slot in the 7-byte form. Shorter forms come later, each with its own lemma: the
operation in place when a is b and a register, and an operand straight from memory. Two things differ from Arm64:

- `idiv` faults on −2^63 / −1, where `exec` gives −2^63 and a remainder of 0, so the code tests the divisor for −1 first. A
  divisor of 0 is `NZero`'s, before.
- A conditional branch reaches ±2 GB, so every one goes straight to its block; there is no near and far code as on Arm64.

**Calling convention.** macOS and Linux both use the System V AMD64 convention: the function is
`void NAME(nf_state *k, void (*step)(nf_state *))`, with k in rdi and `step` in rsi; rbx, rbp, r12 to r15 and rsp are the caller's
and come back as they were; the stack is 16-byte aligned at every call. On entry the function pushes the six callee-saved registers,
makes its frame of 184 bytes (sixteen slots, k at 128, `step` at 136, the four limits at 144 to 168, and 8 bytes of padding) so
that rsp is 16-byte aligned at the call, and goes to the status check, as after a hand-over. Windows x64 passes its arguments in rcx and rdx and
also keeps rsi and rdi, so it needs its own entry and exit, later.

**Hand-over.** As on Arm64: the hand-over for an instruction gives back the fuel from that instruction on, writes the VM's registers
from their registers and slots to the register block (k + 32 points to it), the pc and the fuel to k and k + 8, puts k in rdi and
calls `step` from its slot, `mov rax, [rsp + 136]; call rax`. `nf_pk_step` keeps rbx, rbp and r12 to r15, but may change any VM register, so on
return the code reloads them all, and the fuel, from the block; if the status at k + 16 is not 0 (`Running`) it returns, and
otherwise it goes on through the `jr` table at the new pc. The assumption about the call is `vm_call_ok`'s, for this convention: called
with rdi the control block holding a running state and rsp aligned, it returns with the control block holding the state one `step`
leaves, the world that step leaves, rbx, rbp, r12 to r15 and rsp as they were, and the frame and the code unchanged.

**What carries over.** Unchanged: NTL, `translate` and block merging, the choice of blocks and of likely `jr` targets, and in `nftr`
the reading of the file, the choice of blocks and the CakeML program and its compiled theorem, with `.byte` lines for `.long` ones and
`nftr-x64` as the marker; `nf_run_native` and its check of the bytecode; `bench/run_a64.sh`'s checks; and `a64ChainLib`, which knows
nothing of the machine. The statements of `ins_correct`, `block_correct` and the run theorem are about `nop_eval` and `run` and stay
as they are, with x86-64's state relation for Arm64's. Each layer below them is written again for the new machine: Step, Ops (Lower
and the operation lemmas), Data and Check (loads, stores, the charge and the bounds check), Ins, Block, Mem and Run. Block and Run
count positions in bytes, since an instruction is 1 to 15 of them, and Emit writes bytes.

**The proof.** In `hol/tr/x64/`, proved, with no oracles:

1. `x64StepScript.sml`: what each instruction the integer operations use does, as the model has it, for every place `vloc` may
   choose: placed at rip by the model's `encode`, `NextStateX64` takes it to a named state. `mov` between rax, rcx or rdx and a
   register or a slot, `mov` of an immediate to either, `add`, `sub`, `and`, `or`, `xor`, `imul`, `cmp` and `mul` with a register or
   a slot as operand, `shl`, `shr` and `sar` by `cl`, `setb`, `sete` and `setl`, `movzx`, `movsx` and `movsxd`.
2. `x64OpsScript.sml`: the places (`vloc`, `vloc_ok`), the state relation (`x64_regs`), what the code keeps (`x64_keeps`: the
   stack pointer, every register outside the map but the scratch, and memory outside the slots), and for each straight-line
   operation, `NAlu` but the checked `cadd`, `csub` and `cmul`, `NMov`, `NLi` and `NExt`, its code and the lemma that the code, run
   from a state holding the VM state, ends holding the state `nop_eval` gives: `alu_code_correct`, `mov_code_correct`,
   `li_code_correct` and `ext_code_correct`.
3. `x64CheckScript.sml`: the charge and the refund of fuel, the bounds check against the limits in the frame, loads and stores of
   each width, and the branches.
4. `x64InsScript.sml`: `ins_correct`, one lemma for every translated instruction.
5. `x64BlockScript.sml`: `block_correct`, a block run from its pc to the code for another pc, after at least one step of `run`, or
   to the hand-over.
6. `x64LoopScript.sml`: `lblock_correct`, `block_correct` for `lblock`, the block at a pc where a loop `ntlLoop` takes starts. It
   begins with a guard that tests what `guard_ok` needs, about ten instructions per access, and takes the fuel for every trip with
   one `sub r10`; the trips then run with no charge and no check, and after the last a `jmp` goes to the block of the exit. When a
   test fails, the guard jumps to the block that would be there without it.
7. `x64MemScript.sml`: the shared code's instructions: loads and stores in the frame and the control block at any 32-bit
   displacement, `push`, `pop`, `lea` of rsp, `call rax`, `ret`, `jmp rax`, and the `lea`s of the `jr` table.
8. `x64RunScript.sml`: the shared code (entry, limits, status, reload, the table's jump, the hand-over and the exit), its layout,
   and `x64_run_correct`: a call of `x64_bytes gl vloc cov p`, by the System V convention, on a control block that holds any machine
   state, returns with it holding the state `run` stops in after `SUC fuel` steps, the world `run` leaves, rip the return address,
   rsp above it, and rbx, rbp and r12 to r15 as they were. It is for either kind of block (`gl`: with guarded loops, or plain blocks only, `x64_bytes_plain`), any program, fuel, choice of blocks (`cov`) and of places
   (`vloc` with `vloc_ok`); the one assumption is `vm_call_ok`. A program whose blocks would put a branch beyond ±2 GB gets the
   shared code alone, which runs every instruction by `step`.
9. `x64EmitScript.sml`: `x64_bytes_eval`, `x64_bytes` with the places of the blocks computed once, and `x64_vloc`, the first ten VM
   registers in the pool and the other six in slots, with `x64_vloc_ok`. `emit/x64EmitLib.sml` evaluates `x64_bytes T x64_vloc (K cov)`, with guarded loops,
   for a `.nfb` file in the logic and writes the bytes, so the bytes run are the right side of a theorem about `x64_bytes`.
9. `nftr/`: `nftr-x64 < program.nfb > program.bin`, the program that writes the bytes, as Arm64's `nftr` is made.
   `x64FbytesScript.sml` reads the file and lays out the blocks from its instructions; `f_bytes_thm` says they give `x64_bytes_plain`: nftr-x64 writes plain blocks only, and the guarded loops are
   `x64_bytes T`'s, from `emit/`.
   The model's `encode` works on 2- to 4-bit words, which CakeML's translator does not take, so `x64ZencScript.sml` writes each
   instruction the code uses as its bytes, from the register's number, the slot and the immediate's bytes, and proves each is the
   model's `encode` of it; `z_bytes_thm` says the result is `f_bytes` for `x64_vloc`. `x64NftrScript.sml`: `nftr_thm`, for a file
   the machine's `parse` accepts with no limits set and the float module allowed, the output is `x64_bytes_plain x64_vloc (K 32)` for the
   file's program, and `nftr_accepts`, every such file gets one. `x64NftrProgScript.sml` is the CakeML program and
   `nftr_semantics`; `compiled/` compiles it to Arm64 in the logic and gives `nftr_compiled_correct`: the binary, run on such a file,
   writes those bytes on standard output, or stops early for lack of stack or heap, with the same assumptions as Arm64's.

`CAKE=path/to/cake bench/run_x64.sh [COV]` emits the code for eight programs in `bench/a64/` (`mem`, `div`, `jrbad`, `jrmid`,
`end`, `loop`, `host`, and `lguard`, a loop the guard lets run and one whose guard falls back) with `cov` 32, links it with the VM built for x86-64 and the `nf_pk_step` CakeML compiles for x86-64, and
compares each against `nf_run_slow` at every fuel from 0 to 59 (`bench/x64/check.c`): status, pc, fuel, registers and memory. On an
M1 Pro under Rosetta 2 all eight agree at every fuel, 2026-12-12. Evaluating the bytes takes a few minutes a program, and up to about half an hour for matmul; the
encoder's definitions `e_*` and `Zsize_width` have to be in the compset, or evaluation leaves them unreduced and the terms grow
without bound. So does `chain_compute` (`x64EmitScript.sml`), `ntlLoop`'s `chain` with a case for its existential, with
`lp_ok`, `loop_at`, `lblock` and `blen` added again after it, since their equations in the compset hold the old one.

The script also emits the four workloads. Under Rosetta 2 they leave the VM's state, but their times say more about Rosetta than
about the code, so they are timed on x86-64 itself: `bench/x64/linux.sh DIR` builds the files `run_x64.sh` writes with the
machine's C compiler, runs the check above, and runs `bench/x64/bench_x64.c`, which is `bench_a64.c` for this code: each run checked
against `nf_run`'s whole final state, and again at ten amounts of fuel too small to finish. `bench/x64/kaggle/` runs it on a Kaggle
CPU machine through `hol-remote`, together with the same four workloads written in Python and Lua (`bench/interp/`, the same
loops over the same data, 64-bit arithmetic masked in Python and in a `uint64_t` in LuaJIT, each run's output checked against the
VM's), timed by `bench/interp/run.py` in the interpreter's CPU time. On an Intel Xeon at 2.20 GHz (4 cores, gcc 13.3), 2026-12-13,
with `x64_vloc` for every program and `cov` 32, all eight programs and all four workloads agree with the VM. Seconds, best of 5;
"without guards" is the code `block` gives with no guarded loops, timed in the same run:

| Workload | `vm_fast` | x86-64 | without guards | Native C | Times `vm_fast` | Times C |
|---|---|---|---|---|---|---|
| sieve | 1.530 | 0.151 | 0.148 | 0.040 | 10.1 | 3.8 |
| matmul | 1.931 | 0.081 | 0.119 | 0.021 | 23.9 | 3.8 |
| fib | 2.264 | 0.200 | 0.200 | 0.019 | 11.3 | 10.5 |
| hash | 1.349 | 0.119 | 0.104 | 0.059 | 11.3 | 2.0 |

Guarded loops make matmul's inner loops 1.47 times faster. Fib has no loop the guard takes. Sieve's guarded loop
gains nothing measurable. Hash's guarded inner loop is the unguarded one with the fuel and bounds tests taken out, and its 14% in
the table is where the code fell, not the guard. Timed again on the same machine, both versions placed at every even byte offset
from a 64-byte boundary (0 to 62), each runs at one of two speeds by its place: 0.093 s or 0.104 to 0.121 s. The guarded code is at
the fast one in 26 of the 32 places (median 0.094 s), the code without guards in 9 (median 0.120 s), and the best of each is the
same. In the table above the code without guards fell at a fast place and the guarded code at a slow one.

In the same run, CPython 3.13.18, Lua 5.4.6 and LuaJIT 2.1 (2.1.1703358377), with how many times faster the x86-64 code is:

| Workload | Python | Lua 5.4 | LuaJIT | Times faster than Python | Than Lua | Than LuaJIT |
|---|---|---|---|---|---|---|
| sieve | 8.052 | 0.642 | 0.098 | 53 | 4.3 | 0.65 |
| matmul | 11.525 | 1.196 | 0.086 | 142 | 14.8 | 1.06 |
| fib | 1.997 | 0.869 | 0.115 | 10.0 | 4.3 | 0.58 |
| hash | 12.753 | 0.614 | 0.064 | 107 | 5.2 | 0.54 |

LuaJIT's trace compiler is faster than the code on three of the four, and level on matmul: it charges no fuel and checks no bounds, and keeps a loop's values in
registers across its iterations.

**Places chosen per program.** `x64_vloc` puts VM registers 10 to 15 in slots, and fib's are r0, r1, r2, r8, r10 and r12 to r15. `vloc_by
fib_order` (`x64EmitScript.sml`, with `fib_vloc_ok`) puts all nine in the pool, and `emit.sh` with `VLOC` writes fib's code for it,
checked and timed in the same run as `fib*`: 0.189 s, against 0.200 s for `x64_vloc` (0.211 against 0.202 on 2026-12-08). It gains little: an operand in a slot is
an L1 load or store, which the Xeon overlaps with the rest. Fib's time most likely goes to its calls and returns: each `jal` is a
jump and each `jr r15` a jump through the `jr` table, an indirect branch whose target changes from call to call, which the CPU's
return-address predictor never sees, and each block charges fuel and goes through memory for the stack. Returns lowered to `call`
and `ret` are what fib needs. On x86-64 they cost more than on Arm64: `call` moves rsp, which the frame is addressed from, so the
frame is re-based on each one, and the machine's return stack is bounded, so a return that does not match its top goes through the
`jr` table as it does now.

## Where it runs

Ahead of time: no writable and executable memory at run time, which some platforms forbid.

- **The translator is a program**, proved: written as HOL4 functions, turned into a CakeML program by CakeML's translator, so its
  correctness theorem is about the binary that runs.
- **For a file**, `nftra.sh` writes a theory for it, in which the translation is evaluated and CakeML's compiler, run in the logic,
  compiles it with the runtime. So HOL runs once per file, where Backend B's `nftr` is itself a proved program and runs no HOL, and the
  theorem it gives is about the very bytes written out.
- **The end-to-end theorem**, `tr_compiled_correct`. The translated program, `tr_decls`, is `nfrun`'s with two functions replaced:
  `vm_prep` does nothing, and `vm_fast` calls the translated code. The loader, its checks and `@done` are `nfrun`'s own. The theorem is
  for every file and every block length, and has `nfrun_compiled_correct`'s hypotheses and conclusion: the same result, the same host
  calls, the same refusals, or an early stop for lack of stack or heap. It adds two hypotheses: `@file` gives the file that was translated,
  and CakeML's compiler, run in the logic on the translation, gives code.
- **Four files taken all the way**, the benchmarks in `bench/programs`. For each, CakeML's compiler, run in the logic, gives code for the
  translation, so the second hypothesis is met, and `sieve_compiled_correct`, `matmul_compiled_correct`, `fib_compiled_correct` and
  `hash_compiled_correct` are the theorem for those bytes, with one number for the heap each needs (`file_heaps`). A further file takes
  its bytes, a block length and a few lines: [`trFileLib`](../../hol/tr/pan/compiled/trFileLib.sml) compiles it, and `tr_file_correct`
  gives its theorem. [`run.sh`](../../hol/tr/pan/compiled/run.sh) links the code with the runner's C side and compares it with `nfrun`: the
  same output and exit status on 311 runs of each file, at every fuel from 0 to 300, at fuels across the run, and on a refusal.
  The translated program is built for its one file. Given another, it would load that file and then run the code of the first, which is
  outside the theorem, so a tool for backend A must put the file in the program, or check it, as `nf_run_native` checks
  backend B's code.
- **Any file**, with [`nftra.sh`](../../hol/tr/pan/nftra/nftra.sh):

  ```
  nftra.sh [-t arm8|x64|riscv] [-b BLOCK] [-o DIR] [-l] NAME FILE.nfb
  ```

  It writes `nftra<Name><Target>Script.sml` to `DIR`, which defines the file from its bytes, compiles `tr_decls BLOCK` for it with
  `trFileLib` (Arm64) or `trTargetFileLib` (x86-64, RV64), and saves `NAME_compiled_correct`, `NAME_compiled_correct_x64` or
  `NAME_compiled_correct_riscv`: the target's `tr_file_correct` with the compiler's result and `file_ok` put in
  ([`nftraLib`](../../hol/tr/pan/nftra/nftraLib.sml)), the same statement as the benchmarks' theorems, with no cheat or oracle. It
  writes the assembly of those bytes next to it, checks that the theory's copy of the file has the input's bytes, and with `-l` links
  the code with `nfrt.c`. A file the loader refuses (`file_ok`) stops it before the compile. Holmake runs in `DIR` against the
  built theories of `hol/tr/pan/compiled`, and does not rebuild them. [`same.sh`](../../hol/tr/pan/nftra/same.sh) compares the
  linked code with `nfrun` on the file, as `run.sh` does for the benchmarks, and
  [`same_riscv.sh`](../../hol/tr/pan/nftra/same_riscv.sh) does the same for RV64 code in the Alpine RISC-V guest of `run_riscv.sh`.
  It was run on `bench/a64/loop.nfahr`, `host.nfahr` and `div.nfahr`, three files outside the four. All nine theories build, each in
  about 3 minutes. On all 311 runs of each file, `nfrun` is matched by the Arm64 code, the x86-64 code under Rosetta 2 and the RV64
  code in the guest.
- **What it gives and what it costs.** CPU seconds for a whole run, best of 15, load 6 to 10, 2026-12-03; the machine code of the whole
  program, where `nfrun`'s, with its prepared interpreter, is 46,552 bytes; and the CPU time of evaluating the translation and compiling it
  in the logic:

  | File | Instructions | `nfrun` | Translated | Faster by | Machine code, bytes | Compile |
  |---|---|---|---|---|---|---|
  | sieve | 29 | 0.74 | 0.50 | 1.5 | 43,332 | 26 s |
  | matmul | 55 | 0.92 | 0.52 | 1.8 | 47,248 | 43 s |
  | fib | 25 | 1.27 | 0.80 | 1.6 | 43,804 | 24 s |
  | hash | 43 | 0.71 | 0.31 | 2.3 | 43,760 | 33 s |

  Each instruction is written at most once, in the block that covers it. While every pc had a block of its own, matmul gave 105,296 bytes
  and took 5 minutes 34, at the same speed.
- **Code that arrives at run time**, such as a plugin, still runs on the proved interpreter. A JIT would be a separate, larger proof.
- **Several instances.** `sys_run` interleaves single steps. A translated instance can run a schedule's steps only by running one step
  at a time, which is the interpreter's job; so `nf_sys_run` stays on `vm_step` until a schedule of whole slices is designed.

## Order of work

1. NTL's syntax and semantics, `ntlSem`.
2. `translate`, one block per instruction, and `translate_correct`.
3. Merging blocks (optimisations 1 and 2): without it the dispatch loop dispatches every instruction, and is no faster than
   `vm_fast`.
4. Backend A as the dispatch loop, `ntl_to_pan`, and its theorem against `panSem`.
5. The end-to-end theorem for a file, joined to CakeML's. Steps 1 to 5 are proved.
6. Benchmarks against the interpreter, Lua and C.
7. Structured loops, then optimisations 3 and 4, each with its theorem; benchmarks after each.
8. Backend B: the lowering as a HOL function, a lemma per lowering against the L3 ARMv8 model and the run theorem are done. So are
   `nftr`, the program that writes the code out, its end-to-end theorem, and `nf_run_native`, which runs the code from C.

Steps 1 to 5 give a proved translator 1.5 to 2.3 times faster than `nfrun`, where the prototype measured 1.4 to 3.1 times
`vm_fast`. The hand translation's speed needs structured loops.

## Open decisions

1. **NTL itself**: its name, its instructions, and whether it stays this close to the machine.
2. **What runs translated**: only files given to `nftr`, or also instances created through the C API, translated when `nf_run` is
   first called.
3. **Fuel granularity.** Everything above keeps exact fuel: a run stops at the same instruction as `run`. Charging whole blocks
   without the fallback would be faster but changes where a run stops. That is a semantic change, so it is not proposed.
4. **Bounds.** Everything above keeps the trap on an out-of-bounds access. Masking addresses into a power-of-two memory would be
   faster, but changes a trap into a wraparound, so it is not proposed either.
5. **Backend B's priority** against other work.
6. **Backend B's hand-over.** Whether floats and host calls stay with `vm_step`, as proposed, or come inline later, each with its
   own proof; and whether a translated instance whose code has changed falls back to `nf_run` silently, as proposed, or is refused.
