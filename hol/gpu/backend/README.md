# FahrGPU's GPU backends

Translations of FahrGPU's kernels, floats included, to SPIR-V, MSL, WGSL and HLSL, proved against [`dispatch`](../README.md). No cheats.
[graphics.md](../../../docs/design/graphics.md#running-it) has the design, [gpu-testing.md](../../../docs/design/gpu-testing.md#what-has-run)
what has run on which driver.

| File | What it is |
|---|---|
| [`gpuBackendScript.sml`](gpuBackendScript.sml) | **The standard**, for any target: `sim`, one thread simulating another, and `sim_dispatch`, which gives a target's finished runs `dispatch`'s buffers |
| [`gpuIsoScript.sml`](gpuIsoScript.sml), [`gpuSisoScript.sml`](gpuSisoScript.sml) | Two threads in step, without and with local steps between |
| [`gpuLirScript.sml`](gpuLirScript.sml), [`gpuLowerScript.sml`](gpuLowerScript.sml) | **The IR,** where what shader languages leave undefined is undefined, and the lowering to it, which writes out the guards and the float operations: `lower_correct`. It refuses no kernel: `lower_total` |
| [`gpuSoftScript.sml`](gpuSoftScript.sml) | **The float operations** as IR code on 32-bit integers, each proved to give `machine_ieee`'s bits: `soft_un_correct`, `soft_bin_correct`. For a target that may use its own float instructions, addition, subtraction and multiplication test the operands first: `hadd_run`, `hsub_run`, `hmul_run` |
| [`gpuPrologueScript.sml`](gpuPrologueScript.sml) | Zeroing workgroup memory behind a barrier makes undefined memory as good as zeroed: `prologue_runs` |
| [`gpuMslScript.sml`](gpuMslScript.sml), [`gpuMslProofScript.sml`](gpuMslProofScript.sml) | **MSL:** model, printer, `msl_correct` |
| [`gpuSpirvScript.sml`](gpuSpirvScript.sml), [`gpuSpirvProofScript.sml`](gpuSpirvProofScript.sml) | **SPIR-V:** model, module builder, `spirv_correct` |
| [`gpuSpirvBinScript.sml`](gpuSpirvBinScript.sml) | **SPIR-V's binary:** encoder and decoder, `spv_enc_dec`, and `spirv_bin_correct`, the theorem about the words |
| [`gpuTreeScript.sml`](gpuTreeScript.sml), [`gpuTreeProofScript.sml`](gpuTreeProofScript.sml) | **The structured shader** WGSL and HLSL share: model, translation, `tree_correct` |
| [`gpuWgslScript.sml`](gpuWgslScript.sml), [`gpuHlslScript.sml`](gpuHlslScript.sml) | The WGSL and HLSL printers |

`msl_correct`, `spirv_bin_correct` and `tree_correct` say the same: for a dispatch that keeps FahrGPU's rules, whatever the workgroup
memory holds at the start, no thread reaches a step the language leaves undefined, and every finished run leaves the buffers
`dispatch` gives. `tree_correct` also needs each bound buffer to have at most 2^30 words, and `spirv_bin_correct` the workgroup memory
and the workgroup size to add up to at most 2^32.

**Not proved:** that each model reads its language's specification rightly, that a language's memory model gives the results of
interleavings for dispatches that keep the rules, and the three text printers.

**Floats are integer code, but for SPIR-V's, HLSL's and MSL's addition, subtraction and multiplication.** The integer code means a GPU that flushes
subnormals, fuses `a * b + c`, divides inexactly or makes its own NaNs computes the same bits. The SPIR-V backend (`lower_kh T`) uses
OpFAdd, OpFSub and OpFMul where both operands' exponents keep the result normal; its model reads them as rounded to nearest even
there and undefined elsewhere ([`../float/gpuHwScript.sml`](../float/gpuHwScript.sml): `rte_add`, `rte_sub`, `rte_mul`), and the
module declares `RoundingModeRTE` and decorates them `NoContraction`, so it needs a device with `shaderRoundingModeRTEFloat32`. HLSL
(`lower_kh T` too) writes each into a `precise` float, which Direct3D rounds to nearest even; gpuTree's model reads it so, and
`tree_correct` holds for both lowerings. MSL (`lower_kh T` too) calls `fadd`, `fsub` and `fmul`, each a float operation between
`as_type` reinterpretations, under `#pragma METAL fp math_mode(safe)` and `fp contract(off)`. MSL lets a device round them to nearest
even or toward zero and gives no way to ask which, so gpuMsl's model reads them as rounded to nearest even, `msl_correct` holds for
both lowerings, and the host is to use the hardware's floats only on a device whose rounding probe (`test/metal_run.swift`) finds
nearest even, with the `lower_kh F` module elsewhere. WGSL (`lower_k`) stays integer code: its specification promises neither the
rounding nor unfused operations, and the WGSL printer refuses a kernel with a hardware float operation. The cost of each is in
[graphics.md](../../../docs/design/graphics.md#what-exactness-costs-on-a-gpu).

[`test`](test) runs code written by these definitions on real drivers: `check_gpu.py` on random kernels (`--floats` for float
operations in them, `--ops` for each float operation on edge values), `fahrdraw_gpu.py` on fahrdraw's. To build, as in [`hol/gpu`](../README.md#building).
