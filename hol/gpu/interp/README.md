# FahrGPU's interpreter in Pancake

Step 2 of [graphics.md](../../../docs/design/graphics.md): FahrGPU run on the CPU, in the schedule [`gpuSweep`](../README.md) proves is
the definition's fixed order. Compiled by CakeML's `cake`; a host with no GPU computes on it.

| File | What it is |
|---|---|
| [`gpu.pnk`](gpu.pnk) | The interpreter: the kernel as a tree of nodes, each thread's registers and frame stack, one thread step, and the sweep |
| [`gpuops.pnk`](gpuops.pnk) | The value operations: integers, with division by a shift-and-subtract loop; floats not yet, except negation and absolute value |
| [`gpuRepScript.sml`](gpuRepScript.sml) | How memory holds a dispatch, and `ops_ok`, what the proofs assume of the operations |
| [`gpuEvScript.sml`](gpuEvScript.sml) | **`ev_correct`:** the expression evaluator computes `eval`, by induction on the expression |

## Tested

[`test/run.sh`](test/run.sh) compiles both files for Arm64 and runs them on 15,000 random kernels and a few fixed ones (reductions
across barriers, workgroup memory read before it is written), against [`test/check.py`](test/check.py): the definition written out in
Python and run as written, stepping the lowest-numbered thread that can step, so independent of the sweep. The kernels use every integer
operation, aliased buffers, accesses out of range, loops with missing bounds, barriers inside ifs, and races. All agree.

Eleven bugs planted in the interpreter and the operations were all caught: a barrier not passed, a sequence run in the wrong order, the
local id given the workgroup's, workgroup memory not cleared, a missing loop bound read as 1, a loop one short, a load one past the end,
a signed comparison made unsigned, signed division rounding down, an atomic min done as max, and shifts taken modulo 64.

## Not done

- **Proofs:** `loc`, `step` and the loops, against `kstep` and the sweep; and the operations, discharging `ops_ok`.
- **Floats:** binary32 in software, proved against `machine_ieee`.
- **The loader,** which builds the tree from a kernel's words, and the channel.

## Building

```bash
export HOLDIR=path/to/HOL CAKEMLDIR=path/to/cakeml
$HOLDIR/bin/Holmake -j1
```

Holmake does not see `gpu.pnk`: after editing it, `touch gpuProgScript.sml`.
