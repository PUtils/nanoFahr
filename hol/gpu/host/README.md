# FahrGPU's host

The host code for each GPU API: it picks a device, turns a kernel into the API's code with the proved translations
([`../backend`](../backend)), binds the buffers, dispatches and reads the buffers back. It is not proved: what a dispatch through it
gives rests on the translations' proofs, each language's specification as its model reads it, and the vendor's compiler, driver and
GPU ([graphics.md](../../../docs/design/graphics.md#how-much-a-program-trusts-the-gpu)).

| File | What it is |
|---|---|
| [`fahrgpu_host.h`](fahrgpu_host.h) | The interface: `fg_open` picks the backend, `fg_dispatch` runs a kernel given as its words, `fg_dispatch_code` runs code already translated |
| [`host.c`](host.c) | The chooser, the self-test, the kept verdicts, the translator's runs (`fgtr`) and the code kept between dispatches |
| [`fahrgpu_ffi.c`](fahrgpu_ffi.c) | The channel's two calls, `@fg_load` and `@fg_dispatch`, and the byte layout they share with `chan.pnk` |
| [`selftest.h`](selftest.h) | The self-test's cases with the definition's results, written by [`test/gen_selftest.py`](test/gen_selftest.py) |
| [`metal.m`](metal.m) | Metal, MSL |
| [`vulkan.c`](vulkan.c) | Vulkan 1.1, SPIR-V |
| [`d3d12.cpp`](d3d12.cpp) | D3D12, HLSL through dxc, shader model 6.2 |
| [`test/host_run.c`](test/host_run.c) | A runner with `metal_run`'s job format, so the backend tests run through the host |
| [`test/ffi_run.c`](test/ffi_run.c), [`test/ffi_check.py`](test/ffi_check.py) | The channel's calls, packed as `chan.pnk` packs them, against the definition |
| [`test/fgtr_stub.py`](test/fgtr_stub.py) | A stand-in for fgtr through the Python ports, for runs without a HOL build |

**The chooser** tries the platform's APIs in [graphics.md](../../../docs/design/graphics.md#running-it)'s order, Metal on macOS, D3D12
then Vulkan on Windows, Vulkan elsewhere, and takes the first that opens with what its backend needs and whose device passes the
self-test. If none does, `fg_open` returns NULL and the caller runs FahrGPU's interpreter. `FAHRGPU_BACKEND` names the only one to
try, Vulkan on macOS included.

**The self-test** runs [`selftest.h`](selftest.h)'s cases through the translator and the backend, word for word against the
definition's results. Its verdict is kept, in the user's cache folder (`FAHRGPU_CACHE` names another), for the backend, the device,
its driver or OS version, the floats chosen, and the host's and the translator's versions: a new one of any is tested again, and a
failure keeps the device off that backend until then. `FAHRGPU_SELFTEST=skip` skips it, for tests of a backend's dispatches alone.

**Limits.** A dispatch past what the device promises, in threads per workgroup, workgroups or workgroup memory, is refused
(`FG_TOO_LARGE`) before anything runs: past them an API's behaviour is undefined rather than an error. Metal's code is compiled as
MSL 4.0 with safe math, pinned rather than left to the OS's defaults.

**Robust buffer access (Vulkan).** The Vulkan backend turns on `robustBufferAccess`, and does not use a device that lacks it:
`fg_open` goes on to the next backend, and in the end the interpreter. Every access a kernel makes sits in a branch on its buffer's
bound, so the words never depend on it. It is for a driver that performs a guarded access the branch skips: SwiftShader does
(`backend/test/repro/swiftshader-guarded-load.spvasm`), and without robustness it can fault on the address, past the buffer, and
stop the process, which no self-test can fall back from. With it, such an access stays inside the buffer and its value is thrown
away. Metal has no such switch.

**Hardware floats.** Each backend says whether its code is to use the GPU's own float addition, subtraction and multiplication
where exact (`lower_kh T`) or the integer code (`lower_kh F`):

- **Metal** runs a rounding probe on each device and OS version once, and keeps its verdict with the others: the hardware's floats
  only where it finds rounding to nearest even (MSL 4.1, 8.2).
- **Vulkan** uses them where the device promises `shaderRoundingModeRTEFloat32`, and refuses a module that declares
  `RoundingModeRTE` on any other.
- **D3D12** uses them always: Direct3D rounds to nearest even.

`FAHRGPU_FLOATS=hw` or `int` forces either, for testing.

**A refusal changes nothing.** Any nonzero return leaves the buffers as they were, and the caller runs the dispatch on the
interpreter.

## Building and testing

```
make                      # test/host_run and test/ffi_run, with Metal and Vulkan on macOS, Vulkan elsewhere
```

On Windows, [`gpu-d3d12.yml`](../../../.github/workflows/gpu-d3d12.yml) builds it with `cl`. With the runner built, the backend tests
run through the host:

```
cd ../backend/test
python3 check_gpu.py --target metal --floats --count 60 --seed 7 --run '../../host/test/host_run metal'
python3 check_gpu.py --target spirv --ops --count 3000 --run '../../host/test/host_run vulkan'
python3 fahrdraw_gpu.py --target metal --run '../../host/test/host_run metal'
```

and the channel's calls through the host. fgtr itself is the HOL function `fgtr` (`../backend/fgtr`), translated to
CakeML with a proof that the program prints what the function returns, and compiled to Arm64 inside HOL:

```
cd ../backend/fgtr/compiled && Holmake fgtr && cd -
FAHRGPU_FGTR=$PWD/../backend/fgtr/compiled/fgtr python3 test/ffi_check.py --run 'test/ffi_run metal' --floats
```

`test/fgtr_stub.py` stands in for it where HOL is not built.

They pass on this Mac's GPU through Metal, on MoltenVK and lavapipe through Vulkan, and on WARP through D3D12. CI runs the
Vulkan backend on lavapipe on every change to `hol/gpu`, and the D3D12 backend on WARP when started.
