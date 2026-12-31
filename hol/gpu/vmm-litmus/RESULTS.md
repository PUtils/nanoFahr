# gpuVmm litmus fidelity cross-check — results

Reference model: the Khronos Vulkan memory model, Alloy
(`KhronosGroup/Vulkan-MemoryModel` at commit
`894ae9027ce8f66e40d5f79c3eb727e77955aef4`), executed with Alloy Analyzer
v6.2.0. Exact versions, source URLs and sha256s are in `PROVENANCE`; `run.sh`
reproduces everything below from those inputs.

A model verdict is read from the Alloy command the Khronos litmus generator
emits for each test: `SATISFIABLE` means an execution satisfying the stated
predicate exists (the outcome is **allowed**); `NOSOLUTION` means none does (the
outcome is **forbidden**). The predicates used here are `consistent[X]` (a
model-consistent execution), `consistent[X] && #dr=0` (consistent and
race-free) and `consistent[X] && #dr>0` (consistent and containing a data
race).

## 1. The reference model runs faithfully under the pinned tool

Every litmus test shipped in the Khronos model was regenerated and run through
Alloy v6.2.0, and its verdict diffed against the reference verdict committed
alongside it. All **90 command verdicts across 88 tests reproduce the upstream
reference exactly (90 pass, 0 fail)**. The full table is in
`full-suite-results.tsv`. This establishes that the toolchain executes the
authoritative model as its authors intend, so a verdict it reports on the
executions below is the Vulkan memory model's verdict, not an artefact of the
setup.

## 2. The gpuVmm executions match the reference model

Each `gpuVmm` litmus `EVAL` theorem fixes whether one execution is accepted
(`vmm_consistent`), forbidden (`~vmm_consistent`), racy (`data_race`) or
race-free (`drf`). Below, each is placed against the Khronos litmus test that
encodes the same scenario, and the reference model's verdict on that test is
compared to the theorem.

| gpuVmm execution | gpuVmm theorem(s) | Khronos test | model verdict | agree |
|---|---|---|---|---|
| `corr_bad` — `R x` sees `2` then `1` after `W x=1; W x=2` | `corr_bad_forbidden`: `~vmm_consistent` | `corr.test` | `NOSOLUTION consistent[X]` (forbidden) | ✓ |
| `mp_barrier_fresh` — `W x=1; Barrier ‖ Barrier; R x=1` | `mp_barrier_fresh_allowed` + `mp_barrier_race_free`: `vmm_consistent`, `drf` | `cbarinst.test` | `SATISFIABLE consistent && #dr=0` (allowed, race-free) | ✓ |
| `mp_barrier_stale` — same, `R x` reads stale `0` | `mp_barrier_stale_forbidden` + `mp_barrier_race_free`: `~vmm_consistent`, `drf` | `cbarinst.test` | `NOSOLUTION consistent && #dr>0` (no consistent racy execution) | ✓ |
| `mp_barrier_*` (memory-barrier form of the same) | as above | `fencefence.test` | `SATISFIABLE … #dr=0` + `NOSOLUTION … #dr>0` | ✓ |
| `mp_relaxed_stale` — `W x=1 ‖ R x` relaxed, reads stale `0` | `mp_relaxed_stale_allowed` + `mp_relaxed_is_race`: `vmm_consistent`, `data_race` | `races.test` | `SATISFIABLE consistent[X] && #dr>0` (a consistent racy execution exists) | ✓ |

`cbarinst.test` is the load-bearing case: `cbar.scopewg` is exactly the
`OpControlBarrier(Workgroup, Workgroup, AcquireRelease | WorkgroupMemory)` that
`gpuVmm`'s `EBarrier` models. The reference model forbids every consistent
execution with a race across it (`NOSOLUTION … #dr>0`) and admits the
race-free one (`SATISFIABLE … #dr=0`) — the same split as
`mp_barrier_stale_forbidden` / `mp_barrier_fresh_allowed` with
`mp_barrier_race_free`. `fencefence.test` shows the memory-barrier form
behaving identically. `noncohmp.test` (release/acquire message passing) gives
the same allowed/forbidden split through atomics rather than the barrier,
corroborating the synchronization mechanism.

## 3. Store buffering: our own reference test

`sb_relaxed` (store buffering: `W x=1; R y ‖ W y=1; R x`, both reading the
initial `0`) is `vmm_consistent` — allowed — because the fragment has no
sequentially-consistent fence. The Khronos suite carries no store-buffering
litmus test, so the scenario is encoded as *our own* test,
`tests/sb_relaxed.test`, written in the Khronos Alloy litmus format and run
through the **same** pinned model. The reference model's verdict is
`SATISFIABLE consistent[X]` — the SB outcome, both loads reading the initial
`0`, is admitted — which matches `sb_relaxed_allowed`. The test's header marks
it as ours, not a Khronos suite test. With it, every one of the five `gpuVmm`
executions now has a reference verdict; there is no longer an execution checked
only against a general model property.

## 4. Second reference: Dat3M/Dartagnan (`vulkan.cat`)

The five executions are cross-checked a second time against an *independent*
Vulkan memory model: Dat3M/Dartagnan's `cat/vulkan.cat` (release 4.5.0, commit
`0d56990`, MIT), a separate encoding checked by an SMT-based engine rather than
Alloy. `dat3m-run.sh` reproduces this; the five executions are encoded as our
own litmus tests under `dat3m-tests/` (Dat3M Vulkan litmus format), each written
so the model-correct answer is `Result: PASS`.

| gpuVmm execution | gpuVmm theorem | our Dat3M litmus | assertion | Dartagnan | agree |
|---|---|---|---|---|---|
| `corr_bad` | `corr_bad_forbidden` (`~vmm_consistent`) | `g2_corr_bad` | `~exists` bad coherence | PASS (forbidden) | ✓ |
| `mp_relaxed_stale` | `mp_relaxed_stale_allowed` (`vmm_consistent`) | `g2_mp_relaxed_stale` | `exists` stale read | PASS (allowed) | ✓ |
| `mp_barrier_stale` | `mp_barrier_stale_forbidden` (`~vmm_consistent`) | `g2_mp_barrier_stale` | `~exists` stale across barrier | PASS (forbidden) | ✓ |
| `mp_barrier_fresh` | `mp_barrier_fresh_allowed` (`vmm_consistent`) | `g2_mp_barrier_fresh` | `exists` fresh across barrier | PASS (allowed) | ✓ |
| `sb_relaxed` | `sb_relaxed_allowed` (`vmm_consistent`) | `g2_sb_relaxed` | `exists` SB outcome | PASS (allowed) | ✓ |

All five agree with the `gpuVmm` theorems — and with the Alloy verdicts in
sections 2–3. Before trusting these answers, `dat3m-run.sh` replays Dat3M's own
KhronosGroup Vulkan litmus suite (the Khronos reference scenarios) under
`vulkan.cat` and diffs each verdict against Dat3M's shipped expected results:
**86 of 86 reproduce the expected verdict, 0 mismatch** — the same trust-the-tool
step as the Alloy 90/90 in section 1. Two notions (private vs non-private
accesses; data race vs reachability) do not map 1:1 and are documented in the
README rather than forced.

## Verdict

Section 1 shows the Alloy tool runs the authoritative model faithfully. Section
2 shows four of the five `gpuVmm` executions — including both message-passing
cases across the workgroup control barrier, which are what the whole proof turns
on — agree with the Khronos Alloy model exactly. Section 3 adds the fifth, store
buffering, as our own reference test in the same model, also in agreement.
Section 4 re-checks all five against a second, independent engine (Dat3M
`vulkan.cat`), which agrees on every one and reproduces its own suite 86/86. On
this basis the `gpuVmm` transcription of the fragment is validated against the
Vulkan memory model across all five executions, under two independent references.

## Continuous integration

`.github/workflows/gpu-vmm-litmus.yml` runs both cross-checks on every change to
`hol/gpu/vmm-litmus/`, in two jobs:

- **alloy** — fetches the pinned Alloy jar and Khronos commit, verifies their
  sha256 (neither is vendored), and runs `run.sh`: it verifies the model files
  by content hash, then diffs every verdict — the whole Khronos suite against
  its shipped references, and our own tests against their embedded expectations.
- **dat3m** — clones Dat3M at the pinned commit, builds it with Maven (cached),
  and runs `dat3m-run.sh`: our five executions under `vulkan.cat` plus the
  86-test KhronosGroup replay against Dat3M's expected results.

Either job fails if any verdict changes. Neither tool is vendored into the
repository.
