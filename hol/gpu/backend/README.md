# FahrGPU's GPU backends

Translations of FahrGPU's integer kernels to SPIR-V, MSL, WGSL and HLSL, proved against [`dispatch`](../README.md). No cheats.
[graphics.md](../../../docs/design/graphics.md#running-it) has the design, [gpu-testing.md](../../../docs/design/gpu-testing.md#what-has-run)
what has run on which driver.

| File | What it is |
|---|---|
| [`gpuBackendScript.sml`](gpuBackendScript.sml) | **The standard**, for any target: `sim`, one thread simulating another, and `sim_dispatch`, which gives a target's finished runs `dispatch`'s buffers |
| [`gpuIsoScript.sml`](gpuIsoScript.sml), [`gpuSisoScript.sml`](gpuSisoScript.sml) | Two threads in step, without and with local steps between |
| [`gpuLirScript.sml`](gpuLirScript.sml), [`gpuLowerScript.sml`](gpuLowerScript.sml) | **The IR,** where what shader languages leave undefined is undefined, and the lowering to it, which writes out the guards: `lower_correct` |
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
interleavings for dispatches that keep the rules, and the three text printers. Kernels with float operations are refused.

[`test`](test) runs code written by these definitions on real drivers: `check_gpu.py` on random kernels, `fahrdraw_gpu.py` on
fahrdraw's. To build, as in [`hol/gpu`](../README.md#building).
