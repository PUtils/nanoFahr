# gpuVmm litmus fidelity cross-check

`gpuVmmTheory` transcribes the fragment of the Vulkan/SPIR-V memory model that
FahrGPU emits (storage-buffer and workgroup memory, relaxed atomics, the
workgroup acquire-release control barrier). Its litmus `EVAL` theorems fix what
the transcription accepts and forbids. This directory cross-checks those
verdicts against the authoritative Vulkan memory model, so the transcription is
validated, not just internally consistent. Two independent references are used:
the Khronos Vulkan-MemoryModel (Alloy), and Dat3M/Dartagnan's `vulkan.cat`
(SMT) — a separate encoding checked by a different engine. The Alloy check is
in `run.sh`; the Dat3M check is in `dat3m-run.sh` (see "Second reference: Dat3M"
below). Both run in CI.

Reference model: the Khronos Vulkan memory model
(`KhronosGroup/Vulkan-MemoryModel`, Alloy), run under Alloy Analyzer. Rather
than restate the executions, the cross-check reuses Khronos's *own* litmus
tests: the ones whose scenarios coincide with the `gpuVmm` executions are run
through the reference model and their allowed/forbidden (and racy/race-free)
verdicts compared to the `gpuVmm` theorems, test by test. The whole Khronos
litmus suite is run as well, to confirm the tool reproduces the model's
documented verdicts before any of its answers are trusted.

All `gpuVmm` tests use one workgroup, two invocations (0 and 1),
workgroup-memory words `x`,`y` (= `S 0 0`, `S 0 1` in `gpuVmm`), initial memory
zero. A barrier is
`OpControlBarrier(Workgroup, Workgroup, AcquireRelease | WorkgroupMemory)` in
dynamically-uniform control flow, which the Khronos tests write as
`cbar.scopewg`.

## gpuVmm executions and expected verdicts

| test | execution | gpuVmm theorem | verdict |
|------|-----------|----------------|---------|
| `mp_relaxed_stale` | P0: `W x=1` ‖ P1: `R x` (reads 0), relaxed, no barrier | `mp_relaxed_stale_allowed` / `mp_relaxed_is_race` | **allowed**, data race |
| `mp_barrier_stale` | P0: `W x=1; Barrier` ‖ P1: `Barrier; R x` (reads 0) | `mp_barrier_stale_forbidden` / `mp_barrier_race_free` | **forbidden**, race-free |
| `mp_barrier_fresh` | as above, `R x` reads 1 | `mp_barrier_fresh_allowed` / `mp_barrier_race_free` | **allowed**, race-free |
| `sb_relaxed` | P0: `W x=1; R y` ‖ P1: `W y=1; R x`, both read 0, relaxed | `sb_relaxed_allowed` | **allowed** |
| `corr_bad` | P0: `W x=1; W x=2` (mo) ‖ P1: `R x=2; R x=1` | `corr_bad_forbidden` | **forbidden** (coherence) |

The two message-passing-with-barrier tests are the load-bearing ones: they are
what the WorkgroupMemory barrier buys over the relaxed version, and what the
buffer ownership rule (G2b) must stand in for on storage-buffer words, which the
barrier's `WorkgroupMemory` scope does not cover.

## Second reference: Dat3M/Dartagnan (`vulkan.cat`)

The same five executions are cross-checked a second time against
[Dat3M/Dartagnan](https://github.com/hernanponcedeleon/Dat3M)'s `cat/vulkan.cat`
— an independent transcription of the Vulkan memory model, checked by an
SMT-based engine rather than Alloy. `dat3m-run.sh` runs our five executions
(`dat3m-tests/*.litmus`) under `vulkan.cat`; each is written so the
model-correct answer is `Result: PASS`, so a non-`PASS` is a disagreement with
the `gpuVmm` theorem. It then replays Dat3M's own KhronosGroup Vulkan suite (the
Khronos reference scenarios) against Dat3M's shipped expected results — the
trust-the-tool step, the Dat3M analogue of the Alloy whole-suite run.

Two notions do not map 1:1 and are not forced to:

- **Private vs non-private.** In the Vulkan model a plain access participates in
  inter-thread ordering only if it is *non-private*. Our barrier executions
  (`g2_mp_barrier_*`) therefore use `nonpriv` accesses, so the workgroup control
  barrier orders them, while the relaxed execution (`g2_mp_relaxed_stale`) uses
  plain private accesses, which is why the stale read stays allowed. This is the
  faithful encoding of what FahrGPU emits, not a tuning of the outcome.
- **Race vs reachability.** `dat3m-run.sh` checks the allowed/forbidden
  (reachability) verdict under `vulkan.cat`, matching `gpuVmm`'s
  `vmm_consistent`. The data-race classification (`gpuVmm`'s separate `drf` /
  `data_race`) is a distinct Dat3M property with its own expected set; it is not
  asserted here, exactly as `gpuVmm` keeps consistency and race-freedom
  separate.

## Files

- `run.sh` — reproduces *and checks* the cross-check. Takes the Alloy jar and a
  pinned Khronos checkout as inputs (`ALLOY_JAR`, `KHRONOS`); verifies the model
  files by content hash, builds the Khronos litmus generator and a
  minimally-patched command-line runner, runs the whole Khronos suite and our
  own tests through the model, and prints the mapped verdicts beside the
  `gpuVmm` theorems'. It exits non-zero if any verdict differs from its
  reference. Runs nothing from inside a download directory.
- `tests/` — our own litmus tests, in the Khronos Alloy litmus format, for
  scenarios the Khronos suite does not cover (`sb_relaxed.test`, store
  buffering). Each carries its expected verdict and is marked in its header as
  ours.
- `dat3m-run.sh` — the second, independent cross-check. Takes a built, pinned
  Dat3M checkout as input (`DAT3M`); runs our five executions under
  `vulkan.cat` and replays Dat3M's KhronosGroup Vulkan suite against its
  expected results. Exits non-zero on any disagreement. Runs nothing from
  inside a download directory.
- `dat3m-tests/` — our five `gpuVmm` executions in Dat3M's Vulkan litmus format
  (`g2_*.litmus`), each written so the model-correct answer is `PASS`.
- `RESULTS.md` — the recorded cross-checks: the Alloy whole-suite reproduction,
  the execution-by-execution comparison, the store-buffering reference test, the
  Dat3M second-engine check, and the CI jobs.
- `full-suite-results.tsv` — every Khronos litmus test's Alloy verdict against
  its shipped reference verdict.
- `PROVENANCE` — the Alloy jar, Khronos model and Dat3M: pinned versions/commits,
  licences, source URLs and sha256s, and how to obtain them. Nothing is
  committed here.

Both cross-checks run in CI (`.github/workflows/gpu-vmm-litmus.yml`, jobs
`alloy` and `dat3m`); either fails on any verdict change.

Neither reference tool nor model is vendored into this repository; obtain them
from the official sources in `PROVENANCE` at the pinned versions/commits to
re-run.
