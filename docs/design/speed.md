<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Speed</h1>

Fahr compiles to nanoFahr bytecode, so the runtime's speed is Fahr's speed. That runtime was `vm.pnk`'s `vm_run`, proved in HOL4
and compiled by CakeML, and it was slow: about 50 ns a step, 400 to 1,400 times slower than C on the four workloads below. The runner
and the C API now run the prepared interpreter instead, about 20 times faster, with the same theorems. Almost none of
that is the machine's fault. Fuel on every instruction, `jr` to any instruction and a bounds check on every access all stay. The cost
is in how the step is written, and how CakeML compiles it.

Two steps take it most of the way, each proved equal to the machine, so neither can weaken a theorem:

1. **A prepared interpreter**, `hol/vm/fast.pnk`: decode the code once, then run from the table. Measured at **about 20 times
   faster** than `vm_run`, 2.0 to 2.9 ns a step. Proved (`vm_prep_correct`, `vm_fast_correct`), and what `nfrun` and `nf_run` run:
   `nfrun_compiled_correct` covers it.
2. **A translator** from `.nfb` to Pancake, carried to machine code by CakeML's compiler theorem. Measured by hand-translating two
   workloads: **about 100 to 200 times faster** than `vm_run`, 1.2 to 5 times from native C.

`bench/run.sh` reproduces the first table, `bench/bench_tr.c` the translated column, `bench/other/` the Lua and Python ones.

## Results

Seconds, on one Apple M1 Pro, 2026-11-26. Each time is the CPU time of the thread that ran it, asked onto a performance core, best of
5 (Python best of 3), because other work ran throughout: load average 14 to 22. CPU time has moved by a few percent between such runs,
wall-clock time by up to 3 times. The workloads are hand-written assembly in `bench/programs/`, and the same four written plainly in
Lua and Python in `bench/other/`; every run is checked against the C version's answer.

| Workload | Steps | `vm_run` | Prepared (`nf_run`) | Lua 5.5 | Python 3.15 | Translated by hand | Native C (clang -O2) |
|---|---|---|---|---|---|---|---|
| sieve, byte memory and branches | 261.6 M | 11.99 | 0.573 | 0.312 | 1.338 | 0.132 | 0.026 |
| matmul, 64-bit memory | 255.3 M | 11.63 | 0.650 | 0.363 | 1.232 | — | 0.009 |
| fib, calls and returns | 298.6 M | 14.66 | 0.932 | 0.527 | 0.810 | — | 0.028 |
| hash, string-like work | 236.3 M | 10.56 | 0.576 | 0.233 | 4.130 | 0.061 | 0.050 |

Per step: `vm_run` 45 to 49 ns, the prepared interpreter 2.2 to 3.1 ns, 16 to 21 times faster, and 11 to 74 times from native C.
Lua is 1.8 to 2.5 times faster than the prepared interpreter; Python is slower on three of the four and faster on fib. Fuel and
bounds checks are on in the three nanoFahr columns, and in neither Lua nor Python. The translated column is from 2026-11-23, under the
same conditions.

The runner, `build/nfrun`, the code `nfrun_compiled_correct` is about, runs the same interpreter: 0.75, 0.92, 1.26 and 0.71 seconds
for the four, whole process, loading included, not asked onto a performance core.

**What the proof costs.** The prepared interpreter reaches memory through `vm.pnk`'s own `fits`, `load_le` and `store_le`, so that
its proof reuses their call lemmas. Copies inlined into `fast.pnk` were about 15% faster; they would need their own proofs.

### Where `vm_run`'s time goes

A sampling profile of sieve, by function: `vm_step`'s own code 53%, `is_op` 12%, `is_alu` 7.5%, and the rest in `vm_run`, `next`,
`goto`, `reg` and `alu`. Reading the machine code CakeML produces:

- **Decoding every step.** Eight byte loads, then is_op, the module check and four field tests before any instruction runs.
- **Conditions as values.** `(op == 1) && (a <+ 16) && (b == 0)` becomes three comparisons, each turned into a 0 or 1 by a branch,
  then combined, then compared again. vm_step tests opcodes in a chain, so `bnz` runs most of the chain first.
- **Calls.** Every CakeML call checks the stack, allocates a frame, saves each live variable to the stack and sets up a handler: 20 to
  30 instructions before the callee starts. `reg`, `next` and `goto` are calls, so an `add` makes five.

Marking the small functions `inline`, which CakeML's Pancake compiler supports and the proofs would not notice, gains only 20%: 51 to
41 ns. The decode and the chain are most of it.

### What the prepared interpreter does instead

`vm_prep` decodes each instruction once into two words: a kind, the register fields already times 8, and the immediate already
sign-extended or the jump target. `vm_fast` keeps the pc and the fuel in locals, loads the two words, branches on the kind through a
tree of `else` chains, and does the instruction. It handles 26 instructions itself: `li`, `mov`, the twelve plain ALU operations, the
eight loads and stores, `jmp`, `bnz`, `jal` and `jr`. It takes a step only when the step cannot trap: fuel left, the access inside
memory, the target inside the code, and the pc after it inside the code, which `vm_prep` settles for constant targets and for the last
instruction. Every other step, a trap among them, goes to `vm_step`, unchanged and from exactly the machine's state.

Measured along the way, sieve, ns per step:

| Change | ns per step |
|---|---|
| `vm_run` | 50.7 |
| Prepared table, one loop with the `vm_step` call in it, matched kinds still testing every later kind | 5.2 |
| The loop in its own function, with no call, so nothing is spilled; `else` chains; one branch per memory width | 3.2 |
| Writing the pc and the fuel to the control block on every step as well | 3.1 (no change) |
| Kinds found by a balanced tree, each case ending in `continue` | 2.0 |

The last row is there for the proof: with the control block current after every step, the interpreter's state is the machine's at
every step, and the invariant is `rep`, the relation the rest of the proofs already use.

The retired C prepared interpreter was 1.6 to 2.4 ns a step under CompCert, so Pancake through CakeML now comes within about 1.2 times
of it for the same design.

### Further gains measured on the prepared interpreter

Variants of `fast.pnk`, each checked by both test suites (`compare.py` and `fast_diff.py`) and by a fuzzer seeded with fusable pairs
and aligned accesses. ns per step, CPU time, best of 5, interleaved with the baseline in the same round, load 7 to 13:

| Variant | sieve | matmul | fib | hash | Proof cost |
|---|---|---|---|---|---|
| Chain of kind tests (the first version) | 3.01 | 3.48 | 4.29 | 2.94 | — |
| **Balanced tree, each kind ending in `continue`** (adopted) | 1.95 | 2.26 | 2.85 | 2.17 | none |
| Tree, plus `ltu`+`bnz`, `eq`+`bnz` and `add`+`jmp` fused, plus one aligned 64-bit access | 1.53 | 2.10 | 2.46 | 1.80 | a two-step lemma; little endian assumed |
| The same with 64-byte entries holding absolute addresses | 1.49 | 1.69 | 2.17 | 1.58 | the table depends on where the registers are |
| That, with fuel checked once per straight-line run | 1.65 | 1.87 | 2.38 | 1.62 | (slower: dropped) |

- **The tree is most of it.** A chain tests up to eight kinds before the common ones; a tree with pivots chosen by how often each kind
  runs takes about three. Reordering the old chain by frequency helped matmul and hurt fib.
- **Fusion only pays once dispatch is cheap.** In the chain it made fib, matmul and hash slower. A fused entry runs only its first
  instruction when the fuel is 1, so fuel stays exact, and the second instruction keeps its own entry, so a jump can still land on it.
- **The aligned path** loads a 64-bit value with one word access when the address is aligned, instead of eight byte loads. Alone it is
  within noise. It needs the proof to assume a little-endian target: Pancake's byte order is a parameter, and today's proofs hold for
  either.
- **Fuel per block is not worth it here.** Checking the fuel once per straight-line run saves three instructions a step and costs a
  loop level.

What CakeML does with this code, from reading it: a comparison with a constant is three instructions (`mov`, `cmp`, `b.cc`, never `cmp
#imm` or `cbz`); jumps to jumps are not collapsed, which is why every kind ends in `continue`; stores and byte loads take no offset, so
`st (k + 8)` is an `add` and a store; and `*` always computes an unused `umulh`. Each is a peephole CakeML's backend could do, proved
once and paid back in every Pancake program. That is work on CakeML, not here.

### What a translator would gain

`bench/translated.pnk` is sieve and hash as a translator would write them: each register a local, each block charging its fuel on
entry and trapping when it runs out, each access checked against the memory size. The fuel it uses equals the VM's step count exactly.

| Workload | Translated, all checks | No fuel, no bounds checks | Native C |
|---|---|---|---|
| sieve | 0.132 | 0.062 | 0.026 |
| hash | 0.061 | 0.058 | 0.052 |

So CakeML compiles such code to within 1.2 to 5 times of clang, and the checks cost up to half on sieve, as they did in C. A real
translator also has to handle `jr` to any instruction, by a dispatch on the target for anything that is not a known entry, so fib and
other call-heavy code would do worse than these two.

## The three machine questions

These were settled on the retired Rocq and C VM (below), and the HOL4 measurements do not change them.

**Fuel per instruction: keep.** The prepared interpreter checks and charges fuel per instruction, and it costs little there. A
translator charges a block on entry; if the fuel will not cover the whole block, the block's first instruction goes to the interpreter
instead, so running out happens at exactly the same instruction with the same fuel left. The hand-translated code above does this.

**`jr` to any instruction: keep.** The interpreter's `jr` is a table lookup like any other. A translator gives fast entry points to
the program's start and the return of every `jal`, and any other target goes to the interpreter until it reaches one. A `.nfb` file
could later carry an untrusted list of extra targets; a wrong list would only cost speed, and it would be a format change, so it is
left open.

**Bounds checks: keep.** In the interpreter they are one or two comparisons in a step of about 40 instructions. In translated code
they cost up to half, which is the case for removing them by a proved analysis in the translator, never by guard pages.

## What the machine does need

Missing instructions, which matter more than anything above. Software floats cost at least 58 instructions per operation, `load32`
takes 10, and neither interpreter nor translator can recover that. [The instruction additions](instructions.md) cover what to add.

## The plan

Each stage is proved equal to running `vm_step` repeatedly, so none can weaken a theorem: every theorem about `run`, isolation and
non-interference included, carries over.

1. **Instruction additions:** decide them first, because every later proof has one case per instruction.
2. **The prepared interpreter, `vm_prep` and `vm_fast`.** Written in Pancake beside `vm.pnk`. The theorem: from a state `rep`
   relates to the machine, with the table `vm_prep` wrote, `vm_fast` returns the status of the state `run` stops in, and leaves memory
   representing it, exactly as `vm_run_implements_run` says of `vm_run`. Slow cases call `vm_step`, so they reuse its proof, and an
   instruction can start slow and gain a fast case later. Measured about 20 times faster; fusion and the aligned path would take it
   to about 30. Done: proved, in the runner (`nfrun.pnk`, with `nfrun_compiled_correct` redone) and in the C API's `nf_run`. Several
   instances need a version that stops after N steps.
3. **Translator:** `.nfb` to Pancake, written in HOL4, proved to simulate the machine, and joined to CakeML's compiler theorem, as
   `nfrun_compiled_correct` is today. A bug in unproved translator output is a sandbox escape, so it ships only proved. Measured by
   hand at 100 to 200 times faster than `vm_run`. Translating to a lower CakeML language than Pancake might do better, at more proof
   cost; not measured.

**Why ahead of time rather than a JIT.** The output is ordinary native code, so it needs no writable and executable memory at run
time, which some platforms forbid. Untrusted code that arrives at run time, such as a plugin, uses the interpreter. A JIT is not
ruled out, but it would be a separate, much larger proof.

## Not established

- **Other CPUs.** One M1 Pro, shared with other work while measuring.
- **Real programs.** Four integer loops by hand, no Fahr compiler output, no host calls in the hot path.
- **The translator's numbers** come from two programs translated by hand, with no `jr` dispatch.
- **"As fast as possible."** Nothing here proves that, and it cannot be proved about real hardware. What was measured is the distance
  from native C on these workloads.

## The retired Rocq and C VM

Before the HOL4 version, the VM was C, proved with VST and compiled by CompCert. Its measurements decided the three questions above.
Seconds, best of 3, on the same M1 Pro, at the tag `rocq-c-final`:

| Workload | `nf_step` | Prepared interpreter | Translated to C | Native C |
|---|---|---|---|---|
| sieve | 2.674 | 0.448 | 0.089 | 0.029 |
| matmul | 2.835 | 0.434 | 0.042 | 0.024 |
| fib | 3.709 | 0.718 | 0.119 | 0.036 |
| hash | 2.479 | 0.376 | 0.049 | 0.051 |

All under CompCert, fuel and bounds checks on but in the last column. Where its interpreter's time went, sieve, ns per step: `nf_step`
10.22; prepared once 2.06; jump targets and falling off the end settled while preparing 1.92; one comparison per bounds check 1.91;
fuel per block 1.73; `ltu`+`bnz`, `eq`+`bnz` and `add`+`jmp` fused 1.18. In translated code, turning off fuel saved up to 47% and
turning off bounds checks up to 52%; with neither it was 0.8 to 1.5 times native C from the same compiler. Reading a 64-bit value as
one access gained 9 to 13% under CompCert and nothing under clang, and stays out: unaligned, it is undefined behaviour in C.
