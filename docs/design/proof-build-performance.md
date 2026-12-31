<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Proof build performance</h1>

**Status: profile, 2026-12-26.** Where wall-clock goes in a `make proofs` build, and the levers that cut it without
changing a single proven statement. Every number here is an observed Holmake build time (`Theory "X" took Ns to build`,
the figure HOL4 prints as it exports each theory), harvested from recent whole-directory proof runs and de-duplicated by
taking the longest time seen for each theory. It is a sample of ~250 theories, not one clean-build stopwatch, and the
foundational HOL4 and CakeML ancestors underneath are not in it; so read the totals as "this much proof work was seen",
not "a clean build is exactly this long".

## Where the time is

| Directory | Build time (sum) | Theories | Share |
|---|---:|---:|---:|
| `hol/vm` | **40h 56m** | 89 | **83%** |
| `hol/tr/arm32` | 2h 10m | 10 | 4.4% |
| `hol/tr/ppc` | 45m | 8 | 1.5% |
| `hol/tr/thumb` | 40m | 17 | 1.4% |
| `hol/tr/ia32` | 36m | 11 | 1.2% |
| `hol/tr/pan/compiled` | 33m | 19 | 1.1% |
| `hol/tr/rv32` | 29m | 9 | 1.0% |
| `hol/vm/compiled` | 18m | 8 | 0.6% |
| everything else | ~1h 10m | ~80 | ~2% |
| **captured total** | **~49h** | **~250** | |

`hol/vm/compiled` reads as 18m here only because this sample caught it with ancestors prebuilt; a from-scratch run of
that one directory on a clean cloud CPU VM took **8h 46m** (31563 s), almost all of it in the CakeML backend evaluated in
the logic (`backend_riscv_cv` and the `nfrun*` chain). Treat `hol/vm/compiled` as a second heavy pole whenever it is built
cold.

**One directory, `hol/vm`, is the whole game.** Every other directory put together is under a sixth of it. A lever that
does not touch `hol/vm` cannot move the total much.

## The worst offenders, ranked

| Theory | Build time | Where | Shape |
|---|---:|---|---|
| `fastLoop` | **9h 00m** | `hol/vm` | one theory, 147-line script, almost all `simp`/`fs` |
| `fastPrep` | **4h 15m** | `hol/vm` | one theory, 72-line script, almost all `simp`/`rw` |
| `vmOpT65` | 1h 54m | `hol/vm` | one per-opcode correctness leaf |
| `arm32Check` | 1h 41m | `hol/tr/arm32` | backend check |
| `vmVecLoops` | 1h 09m | `hol/vm` | vector-loop leaf |
| `vmOpT64` | 1h 09m | `hol/vm` | per-opcode leaf |
| `vmOpT32`–`vmOpT40` | ~40–52m each | `hol/vm` | per-opcode leaves |
| `ppcEnc` | 36m | `hol/tr/ppc` | encoder |
| `funs` | 25m | `hol/vm` | shared base theory |
| `floatFuns` | 22m | `hol/vm` | shared base theory |
| `ppcNftrProg` | 21m | `hol/tr/ppc` | compiled-program leaf |
| `ia32Step` | 17m | `hol/tr/ia32` | step relation |
| `refProg` | 17m | `hol/ref` | reference program |

Two single theories, `fastLoop` and `fastPrep`, are **13h 15m between them** — over a quarter of all the proof time seen.
After them comes a long tail of per-opcode leaves.

### The `vmOpT*` family

`hol/vm` holds **61 `vmOpT<n>` theories**, one per opcode (plus `vmOpIll`), totalling **26h 15m**, mean 26m each, worst
(`vmOpT65`) 1h 54m. They are **mutually independent**: no `vmOpT<n>` names another in its `Ancestors`; they share only the
base below them and are recombined once, in `vmStepAll`, which lists all 61 as ancestors. So the family is a clean
fan-out — 61 independent proofs with a single join at the end — and today it is built one at a time.

### Ancestor recompilation vs leaf replay

A build splits into two costs:

- **Leaf replay** — running the proof of the theory that changed. This is the `took Ns` figure above and it is irreducible:
  the proof must run.
- **Ancestor cost** — everything the leaf's process must have in memory before it can start. Each theory is built in its own
  `buildheap` process, which starts from the directory's `HOLHEAP` and then *loads* every ancestor not already in that heap,
  re-running each ancestor's theory-construction ML from its `.uo`. In a from-scratch build each ancestor is also *proved*
  once; but its *load* is paid again by every sibling and descendant process.

`hol/vm`'s `HOLHEAP` today is CakeML's `misc/cakeml-heap`. That heap carries the CakeML ancestors (`panSem`, `panLang`,
`misc`) but **none of nanoFahr's own base** — `machine`, `arith`, `helpers`, `calls`, `funs`, `vmStep`, `vmHost`,
`vmHostIo`, `vmProg`, `vmOps`, `theorems`, `vmLoop`, `floatSpec`. That base is built once (about 45m, `funs` alone 25m) and
then **re-loaded from `.uo` by every one of the ~75 leaf processes in the directory** — all 61 `vmOpT*`, the `fast*` chain,
the `nfrun*`, `vmSys*`, `reverse*` and float leaves. Loading a dozen theories that include ones as large as `funs`, `vmStep`
and `vmProg` is not free; paid ~75 times over, it is a standing tax on every clean build and on every incremental rebuild of
a single leaf.

The exact per-process load cost is the one number this profile cannot read off the historical logs — HOL4's `took Ns`
is measured from theory creation to export and so *excludes* the ancestor load that happens before it. It has to be
measured with a stopwatch on a real build; the plan for that is under the heap lever below. Everything else here is
measured.

## The levers

### 1. A `hol/vm` base heap (ancestor caching within the directory)

Build the stable `hol/vm` base (`machine` … `vmProg`, `vmOps`, the float base) into a dumped holheap that *extends*
`cakeml-heap`, and point `hol/vm`'s `HOLHEAP` at it. Then every leaf process in the directory memory-maps the base image
instead of re-loading it from object files. HOL4's own trees do exactly this: the `l3-machine-code` step heaps
(`arm8-heap`, `x64-heap`, …) that the backend directories already use are heaps of exactly this kind, built one level up
and preloaded by the leaves. nanoFahr already relies on the mechanism everywhere *except* for its own `hol/vm` base.

What it saves: the base-load tax described above, once per leaf process, in both clean and incremental builds. With ~75
leaves in `hol/vm`, even a one-minute base load saved per process is over an hour off a clean build of the directory, and
the dev inner loop (rebuild one touched leaf) drops by the same per-process amount every time. It cannot reduce the
irreducible leaf-replay cost, so it does not touch the `fastLoop`/`fastPrep` poles.

Why it is safe for the proofs: the heap is **rebuilt from source on every clean build** — it is a dumped image of the same
freshly-proven base theories, not a stored result. The theorems and their oracle tags are produced by the same proofs in
the same order; the heap only changes *when* the base is loaded into a process, never *what* is in it. The leaf theories
exported, and their `DISK_THM` tag set, are byte-for-byte what they are today.

**Measurement plan (not yet run):** on a free cloud CPU VM (off the contended local prover, so it starves no critical-path
proof), build the base, then time one representative leaf — a small one such as `vmOpT2` and the worst, `vmOpT65` — built
(a) against `.uo` ancestors as today and (b) against the base heap. Report both wall-clocks and confirm the leaf's exported
`Theory.dat` and oracle-tag set are identical between the two. This is the before/after the proof-build audit needs before the heap
lands.

### 2. `-j` parallelism for the `vmOpT*` fan-out  — the largest wall-clock lever

The 61 `vmOpT*` leaves are independent and today serialize into 26h on one core. They are the textbook case for Holmake
`-j`: with the base already proven, `N` of them build at once and the directory's 26h of fan-out collapses toward
`26h / N` plus the `vmStepAll` join. The ceiling is not Holmake, it is **RAM** — the prover runs under a fixed memory
budget that fits only about one heavy job at a time beside the critical-path proofs. The heap lever above is the enabler here too: a
preloaded base means each parallel `vmOpT` process carries a smaller resident footprint (the base is shared, memory-mapped,
copy-on-write) and more of them fit under the budget. The realistic near-term win is bounded by memory, not by the proof:
on a runner with headroom for 3–4 concurrent `vmOpT` jobs the family drops from 26h to ~7–9h wall-clock; the
levers compound (heap shrinks footprint → more `-j` fits).

### 3. `cv_compute`/EVAL for `fastLoop` and `fastPrep`  — the two poles

`fastLoop` (9h) and `fastPrep` (4h15m) are tiny scripts — 147 and 72 lines — that spend hours almost entirely inside
`simp`/`fs`/`rw`. Hours of rewriting over a 72-line script is the signature of a `simp` call grinding a very large term by
term-rewriting where ground evaluation would be near-instant. Where the goal is computational — unfolding the prep/loop
step over concrete configurations — converting the heavy rewrite to `cv_compute` (or a `computeLib` EVAL conv) typically
turns hours into minutes, and it is tag-neutral: `cv_compute` produces an ordinary `DISK_THM`, the same proof term class
as the rewrite it replaces. These two theories sit in the core VM spec, so the actual rewrite surgery belongs with the
VM proof's maintainers, not with a build-tuning change; this profile's contribution is to point at them as *by far* the highest-
value proof-engineering targets (a 10× on these two alone would cut ~12h off the build) and to confirm the shape fits
`cv_compute`.

### 4. Splitting monster theories

The `vmOpT*` family shows the pattern already works: one giant step-correctness theory was split into 61 independent
per-opcode leaves, which is what makes lever 2 possible. `fastLoop` and `fastPrep` are the remaining monoliths; if the
`cv_compute` win in lever 3 is not enough, each could be split along the configurations/cases it ranges over into
independently-buildable leaves that then parallelize under `-j`. Splitting changes no statement — the combined theory is
recovered by a thin join theory, exactly as `vmStepAll` recombines the opcodes. Lower priority than lever 3, same target.

### 5. `-j` headroom by weight class

Not every theory needs a heavy heap. The RAM-heavy set — the ones that must run at `--heap-size=6000` — are the
CakeML-in-the-logic builds (`hol/vm/compiled`, the backend `cv` theories) and the `fast*` chain. The bulk of the `vmOpT*`
leaves and the smaller backend theories are light (`--heap-size=4000` or less). A build that sorts theories by weight and
raises `-j` only across the light ones — running several light leaves together while reserving the budget for one heavy
job — fits more parallelism under the same memory budget than a flat `-j` does. This is a scheduling change in the build driver,
not in any proof, and it layers on top of lever 2's footprint reduction.

## For the merge bar (a trust question, not a build change)

The bar rebuilds a PR from scratch to audit it, even when the PR touched one leaf — so a one-opcode change pays the full
`hol/vm` rebuild. A build that reused already-proven ancestor artifacts would rebuild only the changed leaf (the reason a
fresh leaf builds in minutes). **Whether the bar may accept such a build in place of from-scratch is the bar's call, not
this profile's**, because it is a trust question: could a cached ancestor hide an oracle tag? The mechanism to weigh:
HOL4 records each theory's oracle/`DISK_THM` tags in its `Theory.dat`, and tags propagate into every dependent theorem, so
a leaf built on a cached ancestor carries exactly the tags that ancestor was exported with — a cached build cannot
*drop* a tag that a from-scratch build would show. The evidence to demand before trusting it is the one in lever 1's
measurement plan: a leaf built on cache and the same leaf built from scratch export an identical theorem set with an
identical tag set. The safe shape is to keep from-scratch as the gate while using cached/parallel builds for dev and CI
throughput, and to revisit only if the gate itself becomes the bottleneck.

## Summary

- `hol/vm` is 83% of the build; nothing else is worth tuning until it is.
- Two theories, `fastLoop` and `fastPrep`, are 13h — attack them first, with `cv_compute` (lever 3). Highest value, belongs
  with the VM proof's maintainers.
- The 61 independent `vmOpT*` leaves (26h serial) are a parallelism problem, not a proof problem: a base heap (lever 1)
  shrinks each process's footprint so more fit under the RAM budget, and `-j` (lever 2) then collapses the fan-out.
- The base heap is tag-neutral and rebuilt from source every clean build; it needs one before/after measurement, to be run
  on an off-local CPU runner so it starves no critical-path proof.
- Accepting cached ancestors at the merge bar is a separate, larger throughput win and a trust decision for the bar.
