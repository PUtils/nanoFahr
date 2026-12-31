<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> The optimizer</h1>

**Status: design, with every pass measured on the prototype. Pass 6 is in the proved Arm64 code already; pass 1 is being proved.** The passes are for the native backends, Arm64
first. Their aim is to match clang -O3 on the workloads below and then beat it. They keep what a program can observe exactly as
[the translator](translator.md#what-has-to-be-preserved) does: the fuel left, every trap and where it happens, the registers, the
memory, the pc and the status, for every program and every amount of fuel.

## The idea: guarded regions

The checked code mirrors the machine instruction by instruction. Each merged block charges its fuel on entry, every access is
compared with the memory size, and the hand-over to `vm_step` keeps each stop exact. Most of the gap to C lies there (measured in
[the translator](translator.md#backend-b-ntl-to-arm64-directly): a fifth of matmul for the fuel, a fifth for the bounds), and the
rest is what C does to whole loops once nothing in them can stop.

A **guarded region** is code entered through a guard: a few tests on entry that settle, for every path the region can take, that
the fuel covers it, that no access faults and that the facts its code relies on hold. When the guard holds, the region cannot stop
part way, and running it is a function from the state on entry to the state on exit. Any code that computes that function exactly
may run it: with no charges, no checks, other instructions, other memory accesses in another order, other loops. When the guard
fails, the checked code runs, and stops where the machine stops. So the guard keeps the semantics, and inside it the compiler knows
more than C does about the same loop:

- the trip count, exactly, on entry;
- that no access traps, so loads may move and stores may be combined;
- that two ranges do not overlap, by a test rather than by a type rule, so a copy can be wide even where C could not know it;
- the range of a computed address, by a test on the values it is made of;
- the fuel each exit has used, as a closed form of the trips run.

The checked code is still there for every entry the guard does not take, the jr table and the return from a hand-over included.
That is also why no pass needs a semantics decision: the fuel stays per instruction, `jr` can still reach any pc and the bounds
checks still trap where `exec` puts them (the three settled answers in [speed.md](speed.md#the-three-machine-questions)).

## Measurements

The prototype is `bench/ntl_a64.py`, the measurement model of backend B, with each pass under `NTL_A64_OPT`. With no pass named, its
code is byte for byte what it was before. `bench/run_a64.sh` checks every run against the VM's whole final state, at full fuel and at
ten amounts of fuel that stop the run part way. `bench/opt/run.sh` checks the programs in `bench/opt/` at every fuel from 0 to 4000.
Those programs make each guard both hold and fail: a loop that runs off the end of memory, an overlapping copy, a histogram whose
counts lie partly outside memory, and loops with exits that start on an odd offset. Every configuration below passes both.

Three workloads are new, for what the first four do not cover. **copy** moves 64 KB a byte at a time, where C uses wide moves.
**hist** counts the bytes of a buffer through computed addresses. **sort** is an insertion sort: data-dependent branches, and an
inner loop that counts down and leaves early.

M1 Pro, macOS 26.3, Apple clang 21.0.0, 2026-12-29. CPU time on a performance core, best of 5 runs in each of 5 rounds, the
configurations interleaved round by round. Load averages were 9 to 17 throughout. Every number in the table is measured, and every
Arm64 number but the last row's is the prototype's. The last row is the shipped proved code, `nftr`, from the earlier run in
[the translator](translator.md#backend-b-ntl-to-arm64-directly), which covered the first four workloads only. It is level with the
prototype with no pass on sieve, matmul and hash, and with the prototype's `tracecall` on fib, because its blocks already run on
through `jal` (pass 6).

Seconds a run. Each Arm64 row turns on the passes named, in addition to those of the rows above it. The C rows are `bench/native.c`
compiled by Apple clang 21.0.0 with `-std=c11` and the flag shown.

| Code | sieve | matmul | fib | hash | copy | hist | sort |
|---|---|---|---|---|---|---|---|
| Arm64, prototype, no pass | 0.0440 | 0.0252 | 0.0532 | 0.0522 | 0.0196 | 0.0196 | 0.0101 |
| Arm64, prototype, `loop` | 0.0318 | 0.0129 | 0.0537 | 0.0512 | 0.0089 | 0.0196 | 0.0102 |
| Arm64, prototype, + `fast,widex` | 0.0277 | 0.0091 | 0.0550 | 0.0511 | 0.0006 | 0.0197 | 0.0103 |
| Arm64, prototype, + `bce` | 0.0238 | 0.0088 | 0.0535 | 0.0518 | 0.0006 | 0.0155 | 0.0103 |
| Arm64, prototype, + `range` | 0.0244 | 0.0090 | 0.0534 | 0.0512 | 0.0006 | 0.0061 | 0.0101 |
| Arm64, prototype, + `search` | 0.0256 | 0.0091 | 0.0535 | 0.0519 | 0.0006 | 0.0061 | 0.0065 |
| Arm64, prototype, + `tracecall` (all passes) | 0.0250 | 0.0087 | 0.0474 | 0.0519 | 0.0006 | 0.0060 | 0.0065 |
| C, clang `-O3` | 0.0258 | 0.0091 | 0.0277 | 0.0510 | 0.0005 | 0.0067 | 0.0037 |
| All passes ÷ clang `-O3` | 0.97 | 0.96 | **1.71** | 1.02 | **1.2** | 0.90 | **1.76** |
| Arm64, proved (`nftr`), earlier run | 0.044 | 0.025 | 0.047 | 0.051 | — | — | — |

With every pass, the prototype is level with clang -O3 on sieve, matmul and hash, and ahead on hist. It is still behind on three
workloads: **fib by 1.7 times, sort by 1.8 times**, and copy by a tenth of a millisecond (1.2 times, at the timer's resolution).

Clang's -O2 and -O3 differ by at most 1.5 ms on every workload here. Measured the same way, -O2 gives sieve 0.0262, matmul 0.0090,
fib 0.0292, hash 0.0513, copy 0.0006, hist 0.0068 and sort 0.0037. The ratios above are against -O3.

What the table shows, workload by workload:

- **matmul** reaches C with the guarded loop and its rounds (0.025 to 0.009 s, against 0.009). Its inner loop is then four loads and
  two stores every two trips, as clang's is. A C model of the next pass, unroll-and-jam, measures 0.0057 s against clang's own
  0.0089 s (below).
- **sieve** reaches C (0.044 to 0.025 s, against 0.026). The clearing loop is wide stores, and the scan's bounds check is gone by the
  facts on its edges.
- **copy** comes close to C (0.020 to 0.0006 s, against 0.0005): 16 bytes a load and a store, guarded by a test that the ranges do
  not overlap.
- **hist** beats C (0.020 to 0.006 s, against 0.0067). The counter address is a byte shifted by 3, so one test on entry covers every
  access.
- **hash** was already at C, and stays there. It is one chain of multiply and xor, each waiting for the last, in both.
- **sort** goes from 0.010 to 0.0065 s, and is still 1.8 times C's 0.0037. Its inner loop leaves early, and loops with exits take it;
  what is left is the outer loop, which runs its checked blocks.
- **fib** goes from 0.053 to 0.047 s, and is still 1.7 times C's 0.028. C's code makes half the calls: clang turns `fib(n - 2)` into
  a loop around `fib(n - 1)`. Nothing below does that (see the last section).

## The passes, ranked

Ranked by measured gain against what the proof needs. Each is its own PR when proved, with its row in the table above measured
on the proved code.

### 1. Guarded counted loops (`loop`)

A straight-line path from a block back to itself, ending `ltu c, i, n; bnz c`, where i goes up by s once a trip, s and n are never
written, and the base of each access is never written or goes up by a register of its own. The guard tests that i < n, that
T = ⌈(n − i) / s⌉ has no wrap, that the fuel covers T × the trip's cost, and that the first and last address of every access are in
bounds, with no wrap between them. Then the T trips run with no charge and no check. The guard's cost is about 20 instructions a loop
entry.

Gain: matmul 0.025 to 0.013 s, sieve 0.044 to 0.032, copy 0.020 to 0.009. Hist needs pass 4 first.

Status: in progress, the Arm64 lowering with its guard, on its own branch. It ranks first.

Proof: `hol/tr/ntlLoopScript.sml` already proves this for s = 1 (`guard_ok`, `guard_run`), and x86-64 lowers it (`lblock_correct`).
Every guarded loop in the seven workloads has s = 1 except sieve's marking loop, so the first step is the Arm64 lowering of the
`guard_run` there is: the port of `lblock` to `a64Block`'s charge and refund code. `guard_run` for any s is the same induction with T
in place of n − i (the s = 1 restriction is in `trips_test`), and comes after.

Semantics: the T trips are `run` for T × the trip's cost steps (`guard_run`), so the fuel, registers and memory are the machine's.
A guard that fails runs the checked block, which charges per block and traps as now.

### 2. Rounds in a guarded loop (`fast`, `widex`)

Inside the guarded loop, U trips run as one round: each access goes through a pointer set once a round, at an immediate offset; the
induction registers step once a round; `mul` then `add` is `madd` when the product is dead; a compare whose result no trip reads is
made once, after the last trip. Three rewrites need a test the guard adds:

- a step register is the constant every write of it sets, tested on entry;
- a store of a value the loop never writes, one width a trip, becomes 64-bit stores of the value repeated, through `stp`. No vector
  registers are needed: the same pass with `stp q` measured the same;
- a load and a later store of the same value, both one width a trip, become 16-byte moves when the guard has tested that the two
  ranges do not overlap.

The rounds run while more than U trips are left, and the last 1 to U trips run one by one. So the last trip is always a plain one, and
a register a round leaves otherwise, such as the value a wide copy moved, ends as the machine leaves it.

Gain, over pass 1: matmul 0.013 to 0.009 s, sieve 0.032 to 0.028, copy 0.009 to 0.0006.

Proof: per rewrite, proved once, as lemmas about NTL's effect on states that meet the guard. The unrolling is U trips = one round,
by induction on `guard_run`. `madd` and the dropped compare need a liveness fact on the trip, local to it. The wide store is a
byte-replication lemma about `mem_store`. The copy is a lemma that a load and a store to disjoint ranges commute. The Arm64 side needs
`ldp`, `stp`, `madd` and register-offset addressing proved in `a64Ins`, as the other instructions are. The alternative is translation
validation of each round against the trips' effect, by symbolic evaluation in the logic, as nftr already proves each program's code.
Rewrites a superoptimizer finds would then come in through the same validator (section 7).

### 3. Facts on direct edges (`bce`)

A forward analysis over the blocks' direct edges keeps two kinds of fact: registers with a known value, and pairs x <u y from a
`ltu` and the `bnz` it feeds. A block whose entering edges agree on facts gets a second copy that leaves out each bounds check those
facts settle. Every direct branch whose facts imply the copy's goes to the copy. The jr table, the return from a hand-over and every
other edge go to the checked block. Only a block whose facts are empty is entered from the jr table at its copy. The facts may
assume that memory is at least the file's `.mem` size: on entry and after every hand-over the code tests that, and otherwise
`vm_step` runs every instruction.

Gain: sieve 0.028 to 0.024 s, once pass 2 is in: its scan reads `mem[i]` with i < n = 65536. Hist 0.020 to 0.016. On its own, with no
loop pass, measured the same way (best of 5 runs in each of 3 rounds): sieve 0.043 to 0.033 s, copy 0.019 to 0.012, hist 0.019 to
0.016, the others unchanged. It is the largest gain that does not depend on pass 1.

Proof: validated per program. An untrusted analysis writes the facts at each block entry; a proved checker accepts them when each
edge's facts imply its target's, and each removed check is implied by its block's facts. That is the "validated per program" route
the translator already names. The checker is small: constants, `<u` and the meet. The copy is the checked block's code minus the
checks, so its proof is the block's proof under a precondition.

### 4. Value ranges in the guard (`range`)

Pass 1 asks that each base be a register the loop never writes or steps by a register. With ranges, a base the trip computes counts
too, when its range follows from what it is made of: a `load8` is 0 to 255, a shift by a constant (tested on entry) scales it, an
`and` with a constant bounds it. The guard then tests the range's top once, and the round addresses it as `[pointer, register]`.

Gain: hist 0.016 to 0.006 s, past C's 0.0067.

Proof: a range lemma for each operation, and `range_ok` extended to bases with a range. No new guard shape.

### 5. Loops with exits (`search`)

A cycle through a block, following `jmp`, where each `bnz` either goes on round the cycle or leaves it. One exit must bound the trips:
`bnz r` leaving when r is 0, with r going down by s, or `ltu c, i, n; bnz c` leaving when i ≥ n, with i going up by s. The guard
tests that the fuel covers the bound and one trip more, and that every access of every trip that can run is in bounds. An access
after the bounding test in a trip runs one trip fewer than one before it, which the bounds test takes into account. The trips then run
with no charge and no check, counted in a register. An exit after p instructions of trip k charges k × L + p, where L is the trip's
cost. That is exactly what the checked blocks would have charged.

A guard pays when the loop runs many trips each time it is entered. Sort's inner loop does. Sieve's scan for the next prime runs
about 10, and there the guard costs more than it saves. So each such loop keeps a count in the native frame of how often it has left
within 8 trips, less how often it has not; past 64 it runs its checked blocks from then on. A branch from inside the cycle to its own
head goes past the head's guard. The count chooses between two codes that both run the machine's steps, so it changes no outcome.

Gain: sort 0.010 to 0.0065 s. Sieve is 0.001 s slower with the pass on (0.024 to 0.026), and was 0.004 s slower before
the count.

Proof: a `guard_run` for cycles with exits: by induction on the trips, the state after k whole trips, and the exit taken at the first
trip whose test fails, with the fuel used as k × L + p. It is a generalisation of `guard_run`, not a new kind of argument.

### 6. Blocks through calls (`tracecall`)

A block runs on through a `jal`, setting the link register and going on in the callee, as it already runs on through `jmp`. One
charge covers the caller's code and the callee's first block.

Gain: fib 0.053 to 0.047 s. It is the only pass that changes fib.

Status: proved and shipped. `a64Block`'s `path` follows the `XGoto` of a `jal` as it does a `jmp`'s, and `block_correct` covers
it; `nftr`'s fib is 0.047 s.

Proof: merging along `jal` is merging along a `goto` with an `NSetReg` before it, so it is `merge_step` with the target for i + 1.

### 7. Superoptimisation

Whole-function sliding-window superoptimisation was evaluated on the measured gaps. On NTL as translated now, the longest run of pure
register operations between charges is one, and with the charges hoisted the bounded search removes four operations over the four
first workloads ([the translator](translator.md#optimisations-ntl-to-ntl)). The measured gaps are charges, checks, memory traffic
and calls, not instruction selection. Inside a guarded round, though, a window is free of charges and checks, and pass 2's rewrites
(`madd`, addressing, batched steps, wide stores and copies) are the kind a superoptimizer finds. So the place for it is there: an
untrusted search (bounded, or stochastic for windows longer than the exhaustive bound) proposes a cheaper round under the cost model's
weights, and the validator of pass 2 accepts or rejects it. It ranks after passes 1 to 5, because they make the windows it works on.

#### Search beyond one window

`hol/opt` searches every sequence up to a length K of two or three, so each window it rewrites is optimal up to K. A program
rewritten window by window can still end at a local minimum. The windows are small, a greedy rewrite in one window can rule out a
better one in the next, and the result depends on the order of the passes. Sliding the window by one instruction to the end, then
going over each function again, finds some of what one pass misses, but each step is still greedy.

The search is untrusted, whatever method it uses. Any method may propose a candidate, and a candidate is accepted only with a proved
equivalence: today `peep_run` in `hol/tr/ntlOptScript.sml` for a straight-line run of register operations, with `bequiv` proved for
that candidate by bit-blasting. None of the methods below adds to what is trusted. In order of fit:

1. **Simulated annealing, or MCMC.** As in STOKE, the search sometimes accepts a worse candidate, with a probability that falls over
   time. It reaches windows too large to enumerate, from 10 to 50 instructions or a small function. It fits best and comes first.
2. **Beam search over the sliding window.** Each window keeps its k best rewrites, not one, and the next window starts from each of
   them. It is cheap and deterministic.
3. **Random restarts** over seeds and pass orders, keeping the best result that passes the check.
4. **Genetic algorithms**, as in OpenTuner and Milepost, to tune the order and parameters of the passes offline against
   `bench/programs`; and genetic improvement of the code itself.
5. **Reinforcement learning**: learned policies for inlining and register allocation, as in MLGO, or for the order of the passes, as
   in CompilerGym. It comes last, because it needs a corpus to train on.

What these cost:

- A result of a stochastic search is labelled *equivalent*, not *locally optimal up to length K*. Only an exhaustive window keeps
  the optimality theorem.
- Builds stay reproducible: the seeds are fixed and the results cached, so the same source gives the same binary.
- The real limit is the checker. `peep_run` covers straight-line code over registers only. To search whole functions, with loads,
  stores and branches, needs a proved equivalence check on NTL for memory and control flow. That proof is what enables the rest.

### Evaluated, and not pursued

- **`bl` and `ret` for `jal` and `jr`**, so the return stack predicts returns: fib 0.054 to 0.056 s. The tests against the return
  pcs that the code already makes are predicted as well.
- **One check for the accesses through one base in a block**: no gain on fib, whose groups have two accesses, where one combined test
  costs as much as two.
- **Wider rounds** (U = 8): the same as U = 4 on every workload.

## What comes next, measured on models

- **Unroll-and-jam** for matmul: two trips of the k loop share each pass over C's row, so a pass loads and stores C[i][j] once for
  two products. A C model of the transformed loop, timed as above, gives 0.0057 s against 0.0089 for clang -O3's own code of the
  plain loop, with the same answer. In the backend it is a guarded nest: the guard of pass 1 for the outer loop, the inner trip count
  constant, and a test that the row written does not overlap the rows read. The products are added in another order, which is exact
  because addition modulo 2^64 is associative.
- **Fib's calls.** Clang's code makes half the calls by turning one recursive call into a loop. Here the frames are in the program's
  memory, which is part of the final state, and the fuel counts every step of every call. The same transformation would have to write
  every frame the calls would have written and charge every step, which needs the program's stack discipline proved, not just
  tested. That is the open part of the work.
- **Purity across calls and automatic parallelism.** A call to code that writes no memory and cannot trap could be moved or merged,
  and the deterministic threads could run independent trips at once. Neither is measured yet. Parallelism would also need a
  measure other than one thread's CPU time.

## Order of work

1. Pass 1 on Arm64 (in progress), with `guard_run` for any step. The x86-64 lowering already exists to follow.
2. Pass 2, rewrite by rewrite, wide stores and copies first, which are the largest.
3. Pass 4, which extends pass 1's guard.
4. Pass 3, the checker for facts on edges.
5. Pass 5. Pass 6 is done.
6. Unroll-and-jam, then the superoptimizer behind pass 2's validator.

Each pass is proved for Arm64 first, then x86-64, whose backend B lowers the same NTL lemmas.
