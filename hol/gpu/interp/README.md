# FahrGPU's interpreter in Pancake

Step 2 of [graphics.md](../../../docs/design/graphics.md): FahrGPU run on the CPU, in the schedule [`gpuSweep`](../README.md) proves is
the definition's fixed order. Compiled by CakeML's `cake`; a host with no GPU computes on it.

| File | What it is |
|---|---|
| [`gpu.pnk`](gpu.pnk) | The interpreter: the kernel as a tree of nodes, each thread's registers and frame stack, one thread step, and the sweep |
| [`gpuops.pnk`](gpuops.pnk) | The value operations: integers, with division by a shift-and-subtract loop; floats not yet, except negation and absolute value |
| [`gpuRepScript.sml`](gpuRepScript.sml) | How memory holds a dispatch, and `ops_ok`, what the proofs assume of the operations |
| [`gpuEvScript.sml`](gpuEvScript.sml) | **`ev_correct`:** the expression evaluator computes `eval`, by induction on the expression |
| [`gpuThrScript.sml`](gpuThrScript.sml) | What stores do to the representation: the kernel and the control block untouched, frames and registers by name, popping a frame |
| [`gpuStepScript.sml`](gpuStepScript.sml) | **`loc_correct`** (the cell of the word an access names, or 0) and **`step_correct`:** one thread step against `kstep` |
| [`gpuSegScript.sml`](gpuSegScript.sml) | **`seg_correct`:** `seg`, a thread run until it waits or finishes, against `tseg` |
| [`gpuGrpScript.sml`](gpuGrpScript.sml) | The workgroup in memory (`grp_at`, `glayout`), and **`visit_correct`:** one thread's turn against `tvisit` |
| [`gpuSwpScript.sml`](gpuSwpScript.sml) | **`sweep_correct`**, **`live_correct`** and **`start_correct`:** a sweep, the liveness test, and a workgroup's start |
| [`gpuSimScript.sml`](gpuSimScript.sml) | The thread-level runs (`tseg` ... `tgroups`) against `gpuSweep`'s schedule (`seg` ... `groups`), and **`dispatch_tgroups`** |
| [`gpuDispScript.sml`](gpuDispScript.sml) | The phase and group loops, and **`interp_dispatch`:** the interpreter against FahrGPU's `dispatch` |

## What is proved

**`interp_dispatch`:** started on memory that holds a dispatch (the control block, the kernel as a tree, every thread's registers,
frame stack and count, the buffers and the loop bounds, laid out apart: `dlayout`), with clock enough (`grclk`), `dispatch` returns,
and every word of every buffer the dispatch names holds what FahrGPU's `dispatch` gives for it. It assumes `ops_ok` of the value
operations and nothing else; there is no cheat, oracle or axiom.

It is built up loop by loop, each against a function on one thread or one workgroup:

- **`step_correct`:** one step against `kstep`, every case, out-of-range accesses included.
- **`seg_correct`**, **`visit_correct`**, **`sweep_correct`:** a thread run to its next barrier, one thread's turn, and a sweep, against
  `tseg`, `tvisit` and `tsweep`; each changes only its own thread's cells, the words it can name, and the six cells that say which
  thread is being run.
- **`live_correct`**, **`start_correct`**, **`phase_loop`**, **`group_loop`:** the liveness test, a workgroup's start (its memory 0, its
  threads at the body), the sweeps until no thread is live, and the workgroups in turn.
- **`dispatch_tgroups`** (`gpuSim`): those functions compute what `gpuSweep`'s `groups` does, and so FahrGPU's `dispatch`, with the
  fuel `dispatch` uses; and every workgroup has finished once its turn ends (from `groups_sim`), which is why the interpreter's loop
  until no thread is live stops where `phases` does.

The longer proofs were developed in HOL's proof manager and are replayed in the theory files step by step, so `gpuStep` takes several
minutes to build.

## Tested

[`test/run.sh`](test/run.sh) compiles both files for Arm64 and runs them on 15,000 random kernels and a few fixed ones (reductions
across barriers, workgroup memory read before it is written), against [`test/check.py`](test/check.py): the definition written out in
Python and run as written, stepping the lowest-numbered thread that can step, so independent of the sweep. The kernels use every integer
operation, aliased buffers, accesses out of range, loops with missing bounds, barriers inside ifs, and races. All agree.

Eleven bugs planted in the interpreter and the operations were all caught: a barrier not passed, a sequence run in the wrong order, the
local id given the workgroup's, workgroup memory not cleared, a missing loop bound read as 1, a loop one short, a load one past the end,
a signed comparison made unsigned, signed division rounding down, an atomic min done as max, and shifts taken modulo 64.

## Not done

- **The operations:** discharging `ops_ok`, the integer operations proved against `unop`, `binop` and `aop`.
- **Floats:** binary32 in software, proved against `machine_ieee`.
- **The loader,** which builds the tree and the layout from a kernel's words, and so meets `interp_dispatch`'s assumptions; and the
  channel.
- **The clock:** `grclk` is a function of the run, not a bound in closed form.

## Building

```bash
export HOLDIR=path/to/HOL CAKEMLDIR=path/to/cakeml
$HOLDIR/bin/Holmake -j1
```

Holmake does not see `gpu.pnk`: after editing it, `touch gpuProgScript.sml`.
