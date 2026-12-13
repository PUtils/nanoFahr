# FahrGPU's host

The host code for each GPU API: it picks a device, turns a kernel into the API's code with the proved translations
([`../backend`](../backend)), binds the buffers, dispatches and reads the buffers back. It is not proved: what a dispatch through it
gives rests on the translations' proofs, each language's specification as its model reads it, and the vendor's compiler, driver and
GPU ([graphics.md](../../../docs/design/graphics.md#how-much-a-program-trusts-the-gpu)).

| File | What it is |
|---|---|
| [`fahrgpu_host.h`](fahrgpu_host.h) | The interface: `fg_open` picks the backend, `fg_dispatch` runs a kernel given as its words, `fg_dispatch_code` runs code already translated |
| [`host.c`](host.c) | The chooser, the translator's runs (`fgtr`, [`../backend/fgtr`](../backend/fgtr)) and the code kept between dispatches |
| [`metal.m`](metal.m) | Metal, MSL |
| [`vulkan.c`](vulkan.c) | Vulkan 1.1, SPIR-V |
| [`d3d12.cpp`](d3d12.cpp) | D3D12, HLSL through dxc, shader model 6.2 |
| [`test/host_run.c`](test/host_run.c) | A runner with `metal_run`'s job format, so the backend tests run through the host |

**The chooser** tries the platform's APIs in [graphics.md](../../../docs/design/graphics.md#running-it)'s order and takes the first that
opens with what its backend needs: Metal; D3D12, then Vulkan; Vulkan. If none does, `fg_open` returns NULL and the caller runs
FahrGPU's interpreter. `FAHRGPU_BACKEND` names the only one to try.

**Hardware floats.** Each backend says whether its code is to use the GPU's own float addition, subtraction and multiplication
where exact (`lower_kh T`) or the integer code (`lower_kh F`):

- **Metal** runs a rounding probe on each device and OS version once, and keeps the verdict in `~/Library/Caches/FahrGPU/rounding`
  (`FAHRGPU_CACHE` names another folder): the hardware's floats only where it finds rounding to nearest even (MSL 4.1, 8.2).
- **Vulkan** uses them where the device promises `shaderRoundingModeRTEFloat32`, and refuses a module that declares
  `RoundingModeRTE` on any other.
- **D3D12** uses them always: Direct3D rounds to nearest even.

`FAHRGPU_FLOATS=hw` or `int` forces either, for testing.

**A refusal changes nothing.** Any nonzero return leaves the buffers as they were, and the caller runs the dispatch on the
interpreter.

## Building and testing

```
make                      # test/host_run, with Metal and Vulkan on macOS, Vulkan elsewhere
```

On Windows, [`gpu-d3d12.yml`](../../../.github/workflows/gpu-d3d12.yml) builds it with `cl`. With the runner built, the backend tests
run through the host:

```
cd ../backend/test
python3 check_gpu.py --target metal --floats --count 60 --seed 7 --run '../../host/test/host_run metal'
python3 check_gpu.py --target spirv --ops --count 3000 --run '../../host/test/host_run vulkan'
python3 fahrdraw_gpu.py --target metal --run '../../host/test/host_run metal'
```

They pass on this Mac's GPU through Metal, on MoltenVK and lavapipe through Vulkan, and on WARP through D3D12. CI runs the
Vulkan backend on lavapipe on every change to `hol/gpu`, and the D3D12 backend on WARP when started.
