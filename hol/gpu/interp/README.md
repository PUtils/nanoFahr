# FahrGPU's interpreter in Pancake

Step 2 of [graphics.md](../../../docs/design/graphics.md): FahrGPU run on the CPU, in the schedule [`gpuSweep`](../README.md) proves is
the definition's fixed order. Compiled by CakeML's `cake`; a host with no GPU computes on it.

| File | What it is |
|---|---|
| [`gpu.pnk`](gpu.pnk) | The interpreter: the kernel as a tree of nodes, each thread's registers and frame stack, one thread step, and the sweep |
| [`gpuops.pnk`](gpuops.pnk) | The value operations: integers, with division by a shift-and-subtract loop, and binary32 floats in software on 64-bit words |
| [`gpuRepScript.sml`](gpuRepScript.sml) | How memory holds a dispatch, and `ops_ok`, what the proofs need of the operations |
| [`gpuRoundScript.sml`](gpuRoundScript.sml) | **`rnd_spec_round`:** rounding a value given as an integer, an exponent and whether bits were lost, to nearest even, against `machine_ieee` |
| [`gpuFloatScript.sml`](gpuFloatScript.sml) | Each float operation as a function on words (`fadd_w`, `fmul_w`, `fdiv_w`, `fsqrt_w`, `itof_w`, `ftoi_w`, `fkey`), proved equal to `machine_ieee`'s |
| [`gpuFopsScript.sml`](gpuFopsScript.sml) | `gpuops.pnk`'s float functions (`rnd`, `udiv64`, `fadd`, `fmul`, `fdiv`, `fsqrt`, `itof`, `ftoi`, `fkey`, `fcmp`) against those functions |
| [`gpuOpsScript.sml`](gpuOpsScript.sml) | **`ops_in_ok`:** `gpuops.pnk`'s `un`, `bin` and `atom` meet `ops_ok`, against `unop`, `binop` and `aop` |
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
and every word of every buffer the dispatch names holds what FahrGPU's `dispatch` gives for it. The code table holds `gpu.pnk` and
`gpuops.pnk`; the kernel may use every operation. There is no cheat, oracle or axiom.

It is built up loop by loop, each against a function on one thread or one workgroup:

- **`step_correct`:** one step against `kstep`, every case, out-of-range accesses included.
- **`seg_correct`**, **`visit_correct`**, **`sweep_correct`:** a thread run to its next barrier, one thread's turn, and a sweep, against
  `tseg`, `tvisit` and `tsweep`; each changes only its own thread's cells, the words it can name, and the six cells that say which
  thread is being run.
- **`live_correct`**, **`start_correct`**, **`phase_loop`**, **`group_loop`:** the liveness test, a workgroup's start (its memory 0, its
  threads at the body), the sweeps until no thread is live, and the workgroups in turn.
- **`ops_in_ok`** (`gpuOps`): `un`, `bin` and `atom` give what `unop`, `binop` and `aop` do, zero-extended, within `op_clock`, for
  every operation `gpuops.pnk` has. Division runs a 32-step restoring loop, proved one bit at a time (`udiv_loop`); signed division
  divides the magnitudes and fixes the sign, as `word_quot` and `word_rem` are defined. Float negation and absolute value flip or clear
  the sign bit, and a NaN is made canonical by its bits (`nan_bits`).
- **The floats** (`gpuRound`, `gpuFloat`, `gpuFops`): each rounded operation computes an integer, an exponent and whether bits below the
  integer were lost, exactly, and `rnd` rounds that to nearest even; `rnd_spec_round` proves the rounding against `machine_ieee`'s
  `float_round`, subnormals and overflow to infinity included. On words, `fadd_w`, `fmul_w`, `fdiv_w`, `fsqrt_w`, `itof_w` and `ftoi_w`
  are proved equal to `fp32_add`, `fp32_mul`, `fp32_div`, `fp32_sqrt`, `int_to_fp32` and `fp32_to_int` with NaNs made canonical, and the
  comparisons to the order of `fkey`. The Pancake functions are then proved to compute those: their loops (normalising a significand,
  counting its bits, 64-bit restoring division, and a square root found a bit at a time) by induction, the rest case by case.
- **`dispatch_tgroups`** (`gpuSim`): those functions compute what `gpuSweep`'s `groups` does, and so FahrGPU's `dispatch`, with the
  fuel `dispatch` uses; and every workgroup has finished once its turn ends (from `groups_sim`), which is why the interpreter's loop
  until no thread is live stops where `phases` does.

The longer proofs were developed in HOL's proof manager and are replayed in the theory files step by step, so `gpuStep` takes a few
minutes to build, and `gpuFops` about five.

## Tested

[`test/run.sh`](test/run.sh) compiles both files for Arm64 and runs them on 15,000 random kernels and a few fixed ones (reductions
across barriers, workgroup memory read before it is written), against [`test/check.py`](test/check.py): the definition written out in
Python and run as written, stepping the lowest-numbered thread that can step, so independent of the sweep. The kernels use every integer
operation, aliased buffers, accesses out of range, loops with missing bounds, barriers inside ifs, and races. All agree.

[`test/checkops.py`](test/checkops.py) runs `gpuops.pnk`'s float operations, compiled with
[`test/opsharness.pnk`](test/opsharness.pnk), against numpy's binary32 on random and edge values (zeros, subnormals, infinities, NaNs,
halfway cases), with no differences.

Eleven bugs planted in the interpreter and the operations were all caught: a barrier not passed, a sequence run in the wrong order, the
local id given the workgroup's, workgroup memory not cleared, a missing loop bound read as 1, a loop one short, a load one past the end,
a signed comparison made unsigned, signed division rounding down, an atomic min done as max, and shifts taken modulo 64.

## Not done

- **The loader,** which builds the tree and the layout from a kernel's words, and so meets `interp_dispatch`'s assumptions; and the
  channel.
- **The clock:** `grclk` is a function of the run, not a bound in closed form.

## Building

```bash
export HOLDIR=path/to/HOL CAKEMLDIR=path/to/cakeml
$HOLDIR/bin/Holmake -j1
```

Holmake does not see the `.pnk` files: after editing `gpu.pnk`, `touch gpuProgScript.sml`; after `gpuops.pnk`, `touch gpuOpsProgScript.sml`.
