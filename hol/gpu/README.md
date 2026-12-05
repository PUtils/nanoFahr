<h1><img src="../../docs/logo/fahrgpu-mark.svg" alt="" height="32"> FahrGPU in HOL4</h1>

Step 1 of [graphics.md](../../docs/design/graphics.md): FahrGPU's definition, and schedule independence, the theorem the design stands on.
No cheat, oracle or axiom: all 550 theorems carry only HOL's disk tag. Builds in about 35 seconds. Separate from `hol/` and `hol/vm/`: it needs only HOL's `words` and `machine_ieee`.

| File | What it is |
|---|---|
| [`gpuMachineScript.sml`](gpuMachineScript.sml) | **The machine:** the execution model, the values and their exact arithmetic, the kernels, `dispatch`, and the loader's syntactic check |
| [`gpuSchedScript.sml`](gpuSchedScript.sml) | **Schedule independence:** interleavings, the write rules, and the proof |
| [`gpuChannelScript.sml`](gpuChannelScript.sml) | **The channel:** the kernel format and the six operations, as a sequential semantics over a byte memory and the GPU state |
| [`gpuSweepScript.sml`](gpuSweepScript.sml) | **The interpreter's schedule** (step 2), proved to be the fixed order |

## The machine

**The execution model is generic in what a thread is.** A thread is anything with a `next` saying what it does next: finish, a local
step, read a word, update a word by a function of its old value, or wait at a barrier. Stores are the constant function and atomics
(add, unsigned and signed min and max, and, or, xor) are the others; nothing returns an atomic's old value. A dispatch is n threads in
workgroups of `gs`, a barrier count for each, and a memory of buffer words `G h i` and workgroup words `S g i`. A thread at a barrier may
pass it when every thread of its workgroup has finished, passed it, or waits at it too. The **fixed order**, `fixed_run`, always steps
the lowest-numbered thread that can step, for as many steps as the threads' ranks allow.

**Values** are 32-bit words, read as i32, u32 or f32 by each operation: wrapping integers with WGSL's division and shifts; binary32
through `machine_ieee` with round to nearest even and subnormals, one canonical NaN, no fused multiply-add; float to integer truncating
and saturating.

**Kernels** are structured: `Skip`, `Set`, `Load`, `Store`, `Atomic`, `Barrier`, `Seq`, `If`, and `Loop r k body`, whose bound is the
dispatch's k-th. A thread runs a list of frames; out-of-range loads read 0 and stores do nothing, decided before memory is touched.
`trank` bounds a thread's remaining steps, and `dispatch` runs the fixed order for the sum of the ranks, so it needs no fuel.
`kernel_ok`, which the loader checks, puts barriers only in uniform control flow, as shader languages require.

## What is proved

`gpuSchedScript.sml`, for any `next`:

| Theorem | What it says |
|---|---|
| `enabled_persists`, `tstep_commute` | A thread's step never stops another from stepping, and steps whose accesses do not conflict commute |
| `complete_unique` | Under race freedom, every interleaving that cannot go on from a reachable state ends in the same state |
| `fixed_run_terminal`, `fixed_run_valid` | The fixed order is an interleaving, and with ranked threads it ends |
| `terminal_done` | When no thread can step every thread has finished: barriers never deadlock |
| `schedule_independence` | Together: the fixed order finishes every thread, no interleaving is longer than the ranks, and every interleaving that cannot go on ends in exactly the fixed order's state |
| `schedule_independence_turns` | The same for any list of turns, a thread that cannot step letting its turn pass |
| `rules_race_free` | The design's rules imply race freedom |

For kernels: `kstep_ranked` (every step lowers the rank, whatever a load reads) and `dispatch_schedule_independence`: for a dispatch
that keeps the rules (`dispatch_ok`), every interleaving, and every list of turns after which every thread has finished, leaves exactly
the buffers `dispatch` gives.

**The rules.** `race_free` is what the theorem needs: in no reachable state can two threads both step with conflicting accesses (same
word, not both reads, and not both updates that commute). `rules_hold` is the design's, stronger for buffers: a buffer word one thread
touches anywhere in the dispatch is updated by no other thread, unless both only update it with commuting functions. It is stronger
because a GPU's barrier orders only workgroup memory, which the interleaving model does not show. Both are predicates on runs, since
which words a thread touches can depend on the data.

`gpuChannelScript.sml`:

| Theorem | What it says |
|---|---|
| `chan_step_frame` | No operation changes the instance's memory size or a buffer's size, or removes a buffer or kernel, or takes buffers past the grant; only Download writes the instance's memory, and only inside its range |
| `chan_step_limits` | Nor past the grant's other limits: how many buffers, how many kernels, and the kernels' cells |
| `dec_enc_kernel`, `load_kernel_bytes` | A kernel the loader accepts reads back from its encoding, and LoadKernel of its bytes loads exactly it |

`gpuSweepScript.sml`, the schedule FahrGPU's interpreter will run:

| Theorem | What it says |
|---|---|
| `groups_fixed` | For any ranked threads that start uniformly: workgroup by workgroup, sweeping the threads in order, each passing the barrier it waits at and running alone until the next, ends in exactly the fixed order's state |
| `dispatch_sweep` | So every dispatch, racy ones included, is computed by that schedule |

The fixed order as written looks at every thread before every step; the sweep costs one step per step. The proof is that each step
the sweep takes is the lowest-numbered thread that can step (`fpath`): threads already visited wait at a barrier the visited thread
has not reached, and earlier workgroups have finished. It needs every thread to start the same way at barriers (`uniform_start`),
which kernels do, since all threads start at the body.

## What is not done


- **Weak memory.** The theorem is about interleavings. That the design's stronger buffer rule makes a kernel's result the same under
  SPIR-V's memory model is argued, not proved; the backends' proofs (step 5) assume it.
- **Checking the rules.** `dispatch_ok` is semantic. Nothing yet decides it from a kernel; a checker or the translator has to prove it.
- **The dispatch frame theorem**, that a dispatch changes only the buffers it names, which the two-machine proof needs.
- **Testing.** The arithmetic has been evaluated on a few values, not run against a conformance suite.
- **The GPU backends** (step 5) are in [`backend`](backend/README.md), proved against `dispatch`, floats included.
- **Binary32 on integers** (`gpuRound`, `gpuFloat`, `gpuFix`), which the interpreter and the GPU backends share, and when a GPU's own
  float instruction gives the same bits (`gpuHw`), are in [`float`](float).
- **The interpreter** (step 2) is in [`interp`](interp/README.md), proved against `dispatch`, floats and the loader included; what
  writes the buffer table, the bounds and the buffers is the channel's, step 3.

## Building

```bash
export HOLDIR=path/to/HOL
$HOLDIR/bin/Holmake -j1
```
