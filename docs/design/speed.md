<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Speed</h1>

The question was whether the machine has to change to get close to C: fuel on every
instruction, `jr` to any instruction, and a bounds check on every access. The measurements
say none of the three has to. The cost was in how the interpreter is built, and a translator
removes most of what is left. What the machine does need is more instructions.

Nothing here is proved or in `src/` yet. `bench/` is the experiment, and `bench/run.sh`
reproduces all of it.

## Results

Seconds, best of 3, on one Apple M1 Pro. The workloads are hand-written assembly, so real
compiler output may do worse. Each one is in `bench/programs/`.

| Workload | Now: `nf_step` | Prepared interpreter | Translated to C | Native C |
|---|---|---|---|---|
| sieve, byte memory and branches | 2.674 | 0.448 | 0.089 | 0.029 |
| matmul, 64-bit memory | 2.835 | 0.434 | 0.042 | 0.024 |
| fib, calls and returns | 3.709 | 0.718 | 0.119 | 0.036 |
| hash, string-like work | 2.479 | 0.376 | 0.049 | 0.051 |

These figures predate the integer additions, the cost table and the module gate. One later run, on the same
machine with native C at the same speed, had `nf_step` at 3.110, 3.589, 4.242 and 2.935, which is 14 to 27% slower.
Translated code had not moved, at 0.091, 0.042, 0.118 and 0.051. The causes have not been separated.

All four are built with CompCert. Fuel and bounds checks stay on in every column but the last.

- **Prepared interpreter:** 5.2 to 6.6x faster than today, and it stays in the C subset VST can
  reason about. It has the same instruction semantics as `nf_step`, so no theorem about the
  machine has to change.
- **Translated:** 30 to 67x faster than today, and 1.0 to 3.4x from native C built with the same
  compiler. Built with clang -O2, it is 1.0 to 2.2x from clang's native C.
- **Against clang's native C**, the best C available here, CompCert's translated code is 1.0 to
  4.7x slower, its prepared interpreter 8 to 48x and `nf_step` 51 to 315x.

**Once the interpreter is built this way, the compiler matters much less.** `nf_step` is about
2.2x slower under CompCert than clang. The prepared interpreter is about 1.4x slower.

### Where the interpreter's time went

| Change (each adds to the last), sieve under CompCert | ns per step |
|---|---|
| `nf_step` | 10.22 |
| Prepare the code once: no decoding, canonical check or calls per step | 2.06 |
| Settle jump targets and falling off the end while preparing | 1.92 |
| One comparison per bounds check | 1.91 |
| Charge fuel per block | 1.73 |
| Fuse `ltu`+`bnz`, `eq`+`bnz`, `add`+`jmp` | 1.18 |

The other workloads have a similar shape, and the first line is most of the gain. The
"fused" tier uses `goto`, which VST has no rule for. Rewritten without it, in `bench/plain.c`,
it takes 1.59 to 2.40 ns under CompCert and is the figure in the results table.

## The three machine questions

**Fuel per instruction: keep.** A block is charged once on entry. If the fuel will not cover
the whole block, the instruction takes one step of `nf_step` instead, so running out happens at
exactly the same instruction with exactly the same fuel left. A trap partway through a block
refunds the part that did not run. Coarser fuel in the machine would still need a check per
block, so it would save nothing over this. In translated code, fuel still costs up to 47% of
the time (below), which is a job for the translator: for example, checking once before a stretch
of forward blocks.

**`jr` to any instruction: keep.** The translator gives fast entry points to the program's start
and the return of every `jal`. Any other target leaves for `nf_step` until it reaches one, so it
stays correct and only that path is slow. Compiling every instruction as a possible entry costs
real time: fib 45% under CompCert, and sieve and matmul 1.7x and 2.3x under clang. So a `.nfb` file
could later carry an untrusted list of extra targets, for jump tables and function pointers. A
wrong list would only cost speed.

**Bounds checks: keep.** With the check precomputed, removing it entirely gains at most 1% in the
interpreter under CompCert, and up to 17% under clang. In translated code it gains up to 52%, which
looks like a case for guard pages. That would mean 32-bit addresses, a signal handler outside
anything VST or CompCert describes, and a guard-page sandbox that needs an MMU. Rejected: removing
checks has to come from a proved analysis in the translator, not from the operating system.

### What the guarantees cost in translated code

Seconds under CompCert. These are prices for comparison, not candidates.

| Workload | All on | No fuel | No bounds | Neither |
|---|---|---|---|---|
| sieve | 0.089 | 0.047 | 0.073 | 0.036 |
| matmul | 0.042 | 0.034 | 0.020 | 0.019 |
| fib | 0.119 | 0.082 | 0.085 | 0.054 |
| hash | 0.049 | 0.050 | 0.050 | 0.050 |

With neither, translated code is about as fast as native C from the same compiler, at 0.8 to
1.5x. That is the ceiling on this machine.

### Reading a 64-bit value in one access

Loading a 64-bit value as one machine access rather than eight gains 9 to 13% on matmul and fib
under CompCert, and nothing under clang. It is undefined behaviour in C when the address is not
aligned, and UBSan reports it, so it stays out of the design. Aligned accesses could get a fast
path later if the gain justifies the extra proof.

## What the machine does need

Missing instructions, which matter more than anything above. Software floats cost at least 58
instructions per operation, `load32` takes 10 and a translator cannot recover either.
[The instruction additions](instructions.md) cover what to add, with measurements.

## The plan

Each stage is useful on its own, and none can weaken a theorem, because each is proved to
equal running `nf_step` repeatedly.

1. **Instruction additions:** decide them first, because every later proof has one case per
   instruction.
2. **Proved `nf_prepare` and `nf_run`:** from `bench/tiers.c` and `bench/plain.c`. The theorem:
   `nf_run` reaches exactly the state of `nf_step` repeated until it stops. Slow cases call
   `nf_step`, so they reuse its proof, and new instructions can start as slow and gain a fast case
   later. The other `nf_step` theorems then carry over. This is 5 to 7x and it needs no new
   platform support. Multi-instance scheduling also needs a version that stops after N steps.
3. **Translator:** `.nfb` to Clight, written in Rocq and proved to simulate the machine, then
   CompCert's theorem to machine code. A bug in unproved translator output is a sandbox escape, as
   it is in `nf_run`, so it ships only proved. Until then, it is a measurement.

**Why ahead of time rather than a JIT.** The output is ordinary native code, so it needs no writable
and executable memory at run time, which some platforms forbid. Untrusted code that arrives at run
time, such as a plugin, uses the interpreter. A JIT is not ruled out, but it would be a separate,
much larger proof, and it was not measured here.

## Not established

- **Other CPUs.** One M1 Pro. A single-switch interpreter depends on the branch predictor, so
  weaker CPUs may do relatively worse.
- **Real programs.** Four integer loops by hand, with no Fahr compiler output and no host calls in
  the hot path.
- **Equivalence.** Differential tests only: 400,000 random programs for the interpreters and
  32,000 runs for the translator, under CompCert and clang, reaching every ending. 11 of 11 planted
  bugs were caught. This is evidence that the design is right. It is not a proof.
- **Proof effort.** Not estimated, and the translator is the large unknown.
- **"As fast as possible."** Nothing here proves that, and it cannot be proved about real
  hardware. What was measured is the distance from native C on these workloads.
