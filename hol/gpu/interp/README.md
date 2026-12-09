<h1><img src="../../../docs/logo/fahrgpu-mark.svg" alt="" height="32"> FahrGPU's interpreter in Pancake</h1>

Step 2 of [graphics.md](../../../docs/design/graphics.md): FahrGPU run on the CPU, in the schedule [`gpuSweep`](../README.md) proves is
the definition's fixed order. Compiled by CakeML's `cake`; a host with no GPU computes on it.

| File | What it is |
|---|---|
| [`gpu.pnk`](gpu.pnk) | The interpreter: the kernel as a tree of nodes, each thread's registers and frame stack, one thread step, and the sweep |
| [`gpuload.pnk`](gpuload.pnk) | The loader: a kernel's words to the tree (`load`), and the control block and every thread's cells laid out (`prep`) |
| [`gpuops.pnk`](gpuops.pnk) | The value operations: integers, with division by a shift-and-subtract loop, and binary32 floats in software on 64-bit words |
| [`gpuRepScript.sml`](gpuRepScript.sml) | How memory holds a dispatch, and `ops_ok`, what the proofs need of the operations |
| [`gpuRoundScript.sml`](../float/gpuRoundScript.sml) | **`rnd_spec_round`:** rounding a value given as an integer, an exponent and whether bits were lost, to nearest even, against `machine_ieee` |
| [`gpuFloatScript.sml`](../float/gpuFloatScript.sml) | Each float operation as a function on words (`fadd_w`, `fmul_w`, `fdiv_w`, `fsqrt_w`, `itof_w`, `ftoi_w`, `fkey`), proved equal to `machine_ieee`'s |
| [`gpuFopsScript.sml`](gpuFopsScript.sml) | `gpuops.pnk`'s float functions (`rnd32`, `udiv64`, `fadd32`, `fmul32`, `fdiv32`, `fsqrt32`, `itof`, `ftoi32`, `fkey`, `fcmp32`) against those functions; named apart from the VM's double-precision ones, since the channel puts both in one program |
| [`gpuOpsScript.sml`](gpuOpsScript.sml) | **`ops_in_ok`:** `gpuops.pnk`'s `un`, `bin` and `atom` meet `ops_ok`, against `unop`, `binop` and `aop` |
| [`gpuEvScript.sml`](gpuEvScript.sml) | **`ev_correct`:** the expression evaluator computes `eval`, by induction on the expression |
| [`gpuThrScript.sml`](gpuThrScript.sml) | What stores do to the representation: the kernel and the control block untouched, frames and registers by name, popping a frame |
| [`gpuStepScript.sml`](gpuStepScript.sml) | **`loc_correct`** (the cell of the word an access names, or 0) and **`step_correct`:** one thread step against `kstep` |
| [`gpuSegScript.sml`](gpuSegScript.sml) | **`seg_correct`:** `seg`, a thread run until it waits or finishes, against `tseg` |
| [`gpuGrpScript.sml`](gpuGrpScript.sml) | The workgroup in memory (`grp_at`, `glayout`), and **`visit_correct`:** one thread's turn against `tvisit` |
| [`gpuSwpScript.sml`](gpuSwpScript.sml) | **`sweep_correct`**, **`live_correct`** and **`start_correct`:** a sweep, the liveness test, and a workgroup's start |
| [`gpuSimScript.sml`](gpuSimScript.sml) | The thread-level runs (`tseg` ... `tgroups`) against `gpuSweep`'s schedule (`seg` ... `groups`), and **`dispatch_tgroups`** |
| [`gpuDispScript.sml`](gpuDispScript.sml) | The phase and group loops, and **`interp_dispatch`:** the interpreter against FahrGPU's `dispatch` |
| [`gpuLoadScript.sml`](gpuLoadScript.sml) | The kernel format (`dkernel`), **`load_correct`** and **`prep_correct`** |
| [`gpuClockScript.sml`](gpuClockScript.sml) | **`grclk_dclk`:** the clock a dispatch takes, in closed form (`dclk`), and `interp_dispatch` and `loaded_dispatch` with it |
| [`gpuLayoutScript.sml`](gpuLayoutScript.sml) | The arena apart from the rest (`dgeom`), **`prep_layout`**, and **`loaded_dispatch`:** the loader with `interp_dispatch` |

## What is proved

**`interp_dispatch`:** started on memory that holds a dispatch (the control block, the kernel as a tree, every thread's registers,
frame stack and count, the buffers and the loop bounds, laid out apart: `dlayout`), with clock enough (`grclk`), `dispatch` returns,
and every word of every buffer the dispatch names holds what FahrGPU's `dispatch` gives for it; every other cell, outside the
threads' cells, the words a thread can name and the control cells dispatch and a visit write, is as it was. Nothing is asked of what
the workgroup memory holds beforehand (`gmem_at`: `mem_at` without it), since `start` zeroes it before any thread reads it. The code
table holds `gpu.pnk` and `gpuops.pnk`; the kernel may use every operation. There is no cheat, oracle or axiom.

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
  integer were lost, exactly, and `rnd32` rounds that to nearest even; `rnd_spec_round` proves the rounding against `machine_ieee`'s
  `float_round`, subnormals and overflow to infinity included. On words, `fadd_w`, `fmul_w`, `fdiv_w`, `fsqrt_w`, `itof_w` and `ftoi_w`
  are proved equal to `fp32_add`, `fp32_mul`, `fp32_div`, `fp32_sqrt`, `int_to_fp32` and `fp32_to_int` with NaNs made canonical, and the
  comparisons to the order of `fkey`. The Pancake functions are then proved to compute those: their loops (normalising a significand,
  counting its bits, 64-bit restoring division, and a square root found a bit at a time) by induction, the rest case by case.
- **`dispatch_tgroups`** (`gpuSim`): those functions compute what `gpuSweep`'s `groups` does, and so FahrGPU's `dispatch`, with the
  fuel `dispatch` uses; and every workgroup has finished once its turn ends (from `groups_sim`), which is why the interpreter's loop
  until no thread is live stops where `phases` does.

**`loaded_dispatch`** (`gpuLayout`) takes `interp_dispatch` from memory as the loader leaves it:

- **`load_correct`:** `load` on a kernel's words returns 1 if they are one kernel exactly (`dkernel`) and its nodes fit in the cells
  given, with the tree built at the block's ninth cell as `stmt_at` needs it, one more than the highest register named, and the frames
  a thread needs (`sdepth`); otherwise 0. It writes only the block, within a clock of four per word. `dexp_correct` and
  `dstmt_correct` prove the recursive decoders, by induction on the fuel.
- **`prep_correct`:** `prep` returns 1 and writes the control block's ten cells (`prep_mem`) if the workgroup size, the register
  count and the depth are below 2^24 and every thread's registers, frames and count, and the workgroup memory, fit in the arena;
  otherwise 0, writing nothing.
- **`prep_layout`:** those cells, in an arena apart from the control block, the loader's block, the buffer table, the bounds and the
  buffers (`dgeom`), give `dlayout` and `taddrs`: every thread's cells apart from each other's, from what a step only reads, and from
  every word a thread can name.
- **`loaded_dispatch`:** so a loaded and laid-out kernel, with the buffer table and the bounds in place (`gmem_at`, `bounds_at`), is run
  by `dispatch` as FahrGPU's `dispatch` says, and every cell outside the arena (`ac`), the control block (`kc`) and the named buffers'
  words (`wc`) is as it was (`frame_out` turns the interpreter's frame into those regions).

**`grclk_dclk`** (`gpuClock`): the clock `interp_dispatch` asks for, `grclk`, a function of the run, is at most `dclk`, one of the
kernel and the dispatch's shape:

```
dclk = ngroups * (wsize + gs * nr + 2 * gs + 4 + (kclk + 14 + gs * (2 * kclk + 62)) * (gs * srank body))
```

where `kclk` adds up the clock of every statement of the kernel (`sclock`), more than any one step takes, and `srank body` is the
rank every thread starts with, the bound on its steps the definition already uses. Every step lowers its thread's rank, every turn of
a thread that has not finished takes a step, and every sweep of a live workgroup so lowers the workgroup's rank: so each step, turn and
sweep is paid for by rank the threads start with. A thread only ever runs statements of the kernel (`tok`), which is what bounds a step.
`interp_dispatch_dclk` and `loaded_dispatch_dclk` are `interp_dispatch` and `loaded_dispatch` with `dclk` in place of `grclk`.

The longer proofs were developed in HOL's proof manager and are replayed in the theory files step by step, so `gpuStep` takes a few
minutes to build, `gpuFops` about five, and `gpuLoad` about twenty-five.

## Tested

[`test/run.sh`](test/run.sh) compiles both files for Arm64 and runs them on 15,000 random kernels and a few fixed ones (reductions
across barriers, workgroup memory read before it is written), against [`test/check.py`](test/check.py): the definition written out in
Python and run as written, stepping the lowest-numbered thread that can step, so independent of the sweep. The kernels use every integer
operation, aliased buffers, accesses out of range, loops with missing bounds, barriers inside ifs, and races. All agree.

[`test/checkops.py`](test/checkops.py) runs `gpuops.pnk`'s float operations, compiled with
[`test/opsharness.pnk`](test/opsharness.pnk), against numpy's binary32 on random and edge values (zeros, subnormals, infinities, NaNs,
halfway cases), with no differences.

[`test/checkload.py`](test/checkload.py) encodes kernels as words and runs `load`, `prep` and the interpreter on them, compiled
with [`test/harness_load.pnk`](test/harness_load.pnk), against `check.py`'s definition: 15,012 kernels over three seeds, some cut short
or run on, with a tag or an operation out of range, a barrier inside an if, or the node cells or the arena one cell short. Each is
refused exactly when it should be, and the rest give the definition's buffers.

Eleven bugs planted in the interpreter and the operations were all caught: a barrier not passed, a sequence run in the wrong order, the
local id given the workgroup's, workgroup memory not cleared, a missing loop bound read as 1, a loop one short, a load one past the end,
a signed comparison made unsigned, signed division rounding down, an atomic min done as max, and shifts taken modulo 64.

## Not done

- **The channel,** step 3: what writes the buffer table, the bounds and the buffers, and so meets `loaded_dispatch`'s `mem_at`,
  `bounds_at` and `dgeom`.

## Building

```bash
export HOLDIR=path/to/HOL CAKEMLDIR=path/to/cakeml
$HOLDIR/bin/Holmake -j1
```

Holmake does not see the `.pnk` files: after editing `gpu.pnk`, `touch gpuProgScript.sml`; after `gpuops.pnk`, `touch gpuOpsProgScript.sml`; after `gpuload.pnk`, `touch gpuLoadProgScript.sml`.
