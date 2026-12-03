<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> The translator</h1>

**Status: in progress. NTL and the per-instruction translation are proved (`translate_run` in
[`hol/tr/ntlScript.sml`](../../hol/tr/ntlScript.sml)), and so is backend A's dispatch loop: `tr_body_vm_run` in
[`hol/tr/pan/ntlPanRunScript.sml`](../../hol/tr/pan/ntlPanRunScript.sml) shows that the Pancake function and `vm.pnk`'s `vm_run`, from
the same state with the same fuel, both return with the same world and memory representing the same machine, for any program and any
fuel, the code's last instruction included. Joined to CakeML's compiler theorem, that gives `tr_compiled_correct` in
[`hol/tr/pan/compiled/trCompiledScript.sml`](../../hol/tr/pan/compiled/trCompiledScript.sml): a translated file's Arm64 machine code
behaves as `nfrun` does on that file. Four files have been taken all the way, the benchmarks sieve, matmul, fib and hash:
[`trFilesScript.sml`](../../hol/tr/pan/compiled/trFilesScript.sml). The tool that writes and compiles the translation is not built yet. The decisions at the end are
open.**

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

Each is a function from NTL to NTL, with a theorem that the result runs exactly as its input does. The first ones:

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

Two ways to make each one safe:

- **Proved once**: the optimisation's theorem covers every input.
- **Validated per program**: an unproved optimiser proposes, a proved checker accepts or rejects, and a rejected proposal falls back to
  the unoptimised NTL. Only the checker is proved. This is how larger optimisations, solver-driven ones included, can come in
  later without a proof each.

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

Seconds, best of 3, CPU time on a performance core, load 3, 2026-11-28:

| Workload | `vm_fast` | Dispatch loop (prototype) | Lua 5.5 | Structured, by hand | Native C |
|---|---|---|---|---|---|
| sieve | 0.555 | 0.399 | 0.302 | 0.132 | 0.025 |
| matmul | 0.647 | 0.264 | 0.351 | — | 0.009 |
| fib | 0.906 | 0.512 | 0.509 | — | 0.028 |
| hash | 0.543 | 0.177 | 0.224 | 0.061 | 0.049 |

The dispatch loop is 1.4 to 3.1 times faster than `vm_fast`, with exactly the machine's fuel (the prototype's step counts equal the
VM's), and faster than Lua on matmul and hash. Structured loops would take sieve and hash about three times further. So backend A
starts as the dispatch loop, and structured loops come later as a second backend shape, with the same NTL.

**Backend B: NTL to Arm64 directly.** Later, for the last factor: VM registers in fixed machine registers, no CakeML calling convention,
SIMD where a proved rule allows. Its proof is against HOL4's ARMv8 model, or per program by translation validation. NTL is the same, so
neither the translator nor the optimisations change. Other CPUs keep backend A; nothing is lost where backend B is missing.

## Where it runs

Ahead of time: no writable and executable memory at run time, which some platforms forbid.

- **The translator is a program**, proved: written as HOL4 functions, turned into a CakeML program by CakeML's translator, so its
  correctness theorem is about the binary that runs.
- **For a file**, `nftr file.nfb` writes the Pancake, and CakeML's compiler (itself proved, and bootstrapped) compiles it with the
  runtime.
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
  outside the theorem, so `nftr` must put the file in the program, or check it.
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
8. Backend B, when the rest is done.

Steps 1 to 5 give a proved translator at the prototype's speed, 1.4 to 3.1 times `vm_fast`. The hand translation's speed needs
structured loops.

## Open decisions

1. **NTL itself**: its name, its instructions, and whether it stays this close to the machine.
2. **What runs translated**: only files given to `nftr`, or also instances created through the C API, translated when `nf_run` is
   first called.
3. **Fuel granularity.** Everything above keeps exact fuel: a run stops at the same instruction as `run`. Charging whole blocks
   without the fallback would be faster but changes where a run stops. That is a semantic change, so it is not proposed.
4. **Bounds.** Everything above keeps the trap on an out-of-bounds access. Masking addresses into a power-of-two memory would be
   faster, but changes a trap into a wraparound, so it is not proposed either.
5. **Backend B's priority** against other work.
