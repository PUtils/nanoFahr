# gpuVmm litmus fidelity cross-check

`gpuVmmTheory` transcribes the fragment of the Vulkan/SPIR-V memory model that
FahrGPU emits (storage-buffer and workgroup memory, relaxed atomics, the
workgroup acquire-release control barrier). Its litmus `EVAL` theorems fix what
the transcription accepts and forbids. This directory cross-checks those
verdicts against the authoritative Vulkan memory model, so the transcription is
validated, not just internally consistent.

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
- `RESULTS.md` — the recorded cross-check: the whole-suite reproduction result,
  the execution-by-execution comparison, the store-buffering reference test,
  and the CI job.
- `full-suite-results.tsv` — every Khronos litmus test's model verdict against
  its shipped reference verdict.
- `PROVENANCE` — the Alloy jar and Khronos model: pinned versions, source URLs
  and sha256s, and how to obtain them. Neither download is committed here.

The cross-check runs in CI (`.github/workflows/gpu-vmm-litmus.yml`): it fetches
the pinned Alloy jar and Khronos commit, verifies their sha256, runs `run.sh`,
and fails on any verdict change.

The reference tool and model are **not** vendored into this repository; obtain
them from the official sources in `PROVENANCE` at the pinned versions to re-run.
