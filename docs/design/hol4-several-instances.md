<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Several instances in the Pancake VM</h1>

**Status: decided 2026-11-16: several instances stay in the VM. Proved 2026-11-18** in [`vmSysScript.sml`](../../hol/vm/vmSysScript.sml), with the
frame in [`vmStepScript.sml`](../../hol/vm/vmStepScript.sml), and tested by `tests/system.py` through `hol/vm/test/sysharness.pnk`. Step 3 of "After the VM's
floats" in [hol4-rewrite.md](hol4-rewrite.md).

## What uses several instances today

| What | Uses it |
|---|---|
| The machine | `sys_step` and `sys_run` in [`machineScript.sml`](../../hol/machineScript.sml); `instance_frame` and `non_interference` in [`theoremsScript.sml`](../../hol/theoremsScript.sml). Both follow from `step` alone: the proof of `non_interference` uses only `sys_step_def` and `capability_safety` |
| The C VM | `nf_sys_step`, `nf_sys_run` and `nf_check_system` in `src/nf_vm.c`. Nine lines of loop; the proof is the frame rule. `System.v` gives `nf_step` only its own instance, and `SysRun.v` iterates that over the schedule with `iter_sepcon`. `c_non_interference` is then `non_interference` plus one rewrite |
| Tests | `tests/nf_sys_run.c` and `tests/system.py`: agreement with the reference, non-interference, and a control that the host channel exists |
| Tools | None. `tools/nfrun.c` runs one instance with `nf_step` |
| OpenDoctrines | **Nothing.** It does not embed nanoFahr at all yet: no `nf_vm.h`, no `nf_` call, no `.nfb`, anywhere outside build output |
| Plans | [simd-and-threads.md](simd-and-threads.md): threads are instances, level 0 being today's schedule on one thread and level 1 instances on separate cores. [speed.md](speed.md): scheduling wants a run that stops after N steps |

So the only users are the C layer's own tests. What is promised is the theorem: the README and TRUST.md list non-interference, and
hol4-rewrite.md lists the multi-instance `sys_step` among what has to be rewritten.

## Keep it in the VM, or leave scheduling to the embedder

**What has to be proved is the same either way.** `non_interference` is already proved about the machine. What the VM must add is
that running one instance's control block leaves every other instance's blocks as they were: a frame theorem for `vm_step`. Without it,
nothing says two instances in one Pancake memory stay apart, whoever chooses the order. With it, the schedule loop is a small induction.

`vm_step_ok` does not say this today. Its `M'` is existential, and the conclusion only says `rep` holds of it, so `vm_step` could, as
far as the theorem says, write anywhere outside that one instance. This is the gap, and it is the bulk of the work.

**If the embedder schedules,** it calls `vm_step` or `vm_run` per instance from C. Then what is proved stops at the frame theorem, and
that the C loop calls the right instance in the right order is trusted, as the host C is. It also needs Pancake to be called from C,
which is step 5's open gap; today the only way in is `main`.

**If the VM schedules,** a `vm_sys_run` in Pancake is proved against `sys_run`, and `non_interference` carries to the code as
`c_non_interference` does now. The extra cost over the frame theorem is perhaps 200 lines.

**Recommended: keep it in the VM,** as `vm_sys_run` over a schedule of instance numbers, the same contract as `nf_sys_run`. It costs
little beyond the frame theorem, which is needed anyway; it keeps the promise as it stands rather than moving part of it into trusted C;
and `tests/system.py` keeps a target. The frame theorem is also what level 1 of the threads design needs: instances on separate cores
are separate `vm_run` calls on disjoint blocks, and their steps commuting is that theorem plus `instance_frame`.

**Not recommended now: slices,** a schedule of (instance, n steps) pairs. Embedders will want them (speed.md), and a slice is
`sys_run` on `REPLICATE n i`, since a stopped instance's step changes nothing, so the statement would be easy. But nothing asks for it
yet. Add it when an embedder does.

## The Pancake side

### Layout

Each instance keeps the single-instance layout exactly: its own control block `k_i`, registers `r_i`, memory `m_i`, code `c_i` and host
block `h_i`, with `rep` and `layout` unchanged. The system adds one array:

| What | Where |
|---|---|
| The instances | `n` words from `ks`: word `i` is `k_i` |
| The schedule | `len` words from `sp`: instance numbers |

Instances may share code and the capability table, which `vm_step` only reads, as `nf_check_system` allows in C. Scratch buffers are
per instance at first; sharing them is possible later, since `rep` asks only that they be readable, but it adds a case to the frame
argument.

### The loop

```
fun vm_sys_run(1 ks, 1 n, 1 sp, 1 len) {
  var j = 0;
  while (j <+ len) {
    var i = lds 1 (sp + (j << 3));
    if (i >=+ n) { return 1; }
    var 1 z = vm_step(lds 1 (ks + (i << 3)));
    j = j + 1;
  }
  return 0;
}
```

Like `nf_sys_run`: 1 at the first entry naming a missing instance, with the steps before it done; 0 otherwise. `vm_step` takes `k` as
its only argument, so it needs no change.

### The statement

Two definitions, both over families indexed by instance number:

- `sys_rep ks n kf rf mf cf hf M dm be progs ss`: for every `i < n`, word `i` from `ks` is `kf i`, and `rep (kf i) (rf i) ... (progs i) (ss i)`.
- `sys_layout`: `layout` for every `i < n`; for `i <> j`, nothing `vm_step` writes for instance `i` is read for instance `j`; and the
  `ks` and schedule arrays are read by no instance and written by none.

Then:

```
vm_sys_run_correct:
  sys_rep ks n ... t.memory ... progs ss /\ sys_layout ... /\ the schedule array at sp holds sched /\ EVERY (\i. i < n) sched /\
  host_ok t.ffi.oracle /\ core_in t.code /\ float_in t.code /\ SUM (MAP (\i. step_clock (hf i) (progs i) + c) sched) <= t.clock ==>
  ?ck M'. evaluate (vm_sys_run_body, t) = (SOME (Return (ValWord 0w)),
                                         t with <| locals := FEMPTY; clock := ck; memory := M';
                                                   ffi := SND (sys_run fo ffi_hosts progs sched ss t.ffi) |>) /\
          sys_rep ks n ... M' ... progs (FST (sys_run fo ffi_hosts progs sched ss t.ffi))
```

The host's world is the FFI state, threaded through every instance's calls, as `sys_run` threads `w`. A non-interference corollary
follows as `c_non_interference` does: instance `i`'s `rep` and the FFI state are equal for two systems that agree on `i`, whose others
hold no capability.

### The proof

1. **`vm_step_frame`.** A new conjunct in `vm_step_ok`'s conclusion: `!a. ~(a IN wr k r m h p) ==> M' a = t.memory a`, where `wr` is
   what one step may write: the control block's words, the sixteen registers, the words holding the instance's memory bytes, and the
   scratch buffers' words. Code and the capability table are not in it. Every case proves it: `vmOpsLib`'s `vm_concl` and leaf tactic
   for the opcode theories, `vm_step_stopped`, `vm_step_no_fuel`, `vm_step_bad_pc`, the illegal bytes, `vmHost`, `vmHostIo` and the
   float calls. In each, `M'` is already an explicit chain of updates after evaluation, so the conjunct is the existing
   `APPLY_UPDATE_THM` and `stores_load` reasoning with `layout`'s apartness facts. `call_vm_step` and `loop_correct` carry it, which
   gives a frame for `vm_run` too.
2. **`rep_frame`.** `rep` reads `M` only at a set `rd k r m c h p`; two memories that agree there give the same `rep`. About 50 lines.
3. **The loop,** by induction on the schedule: for entry `i`, `call_vm_step` on instance `i`; for `j <> i`, `rep_frame` with
   `vm_step_frame` and `sys_layout`'s apartness keeps `rep` for `j`; `sys_step_def` and `APPLY_UPDATE_THM` match the machine. The shape
   of `loop_correct`.
4. **Joining.** `non_interference` for the Pancake, a few lines. Loading several files is not part of this: a test harness lays out
   instances itself, and a runner of several `.nfb` files waits for an embedder that wants one.

### Tests

`hol/vm/test`'s harness gains a mode that reads `tests/system.py`'s lines (a schedule, then instances) and calls `vm_sys_run`, so
`system.py --vm` runs against it. Part of step 4.

## Size and risks

**Size.** Roughly 500 to 800 lines, most of it the frame theorem: 200 to 400 lines changed across `vmOpsLib`, `vmStep`, `vmHost`,
`vmHostIo`, the float calls and `vmLoop`, then a rebuild of every opcode theory, a few hours. `rep_frame` about 50, `sys_layout` and the
loop about 200, the corollary 20, the harness 100.

**Risks.**

- **It touches the files the float work is changing** (`vmLoop`, `vmStepAll`, `vmOpT96` to `vmOpT108`, `vmFloatCalls`). It starts after
  that work is committed.
- **The leaf tactic may not close the frame conjunct uniformly.** Stores of 1 to 8 bytes go through `stores`, and `hostio`'s copies
  through loops; if their lemmas give `M'` only as "some memory where `rep` holds", they need frame forms first. Find out on `vmOpT35`
  (a 64-bit store) and `vmHostIo` before changing the rest.
- **Apartness by `byte_align`.** Memory bytes share words, so `wr` and `rd` are sets of aligned words, as `layout` already states them.
  Mixing byte and word addresses is where such proofs go wrong; keep to `layout`'s form.
- **Clock.** The bound is a sum over the schedule, not over fuel. Harmless, but the runner that calls `vm_sys_run` has to supply it, as
  `nfrunMain` does for `vm_run`.
- **No caller outside tests.** If no embedder ever uses several instances in one Pancake memory, this is proof for a promise nobody
  relies on. The frame theorem is still worth having for threads; only the loop and its harness would be wasted, about 300 lines.
