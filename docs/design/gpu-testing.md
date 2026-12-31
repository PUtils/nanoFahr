<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Testing FahrGPU on GPUs</h1>

**Status: kernels run on this Mac's drivers, floats included, [below](#what-has-run).** The rest is design: the probes, CI, phones,
the WebGPU page, and the self-test in the host. It belongs to step 5 of [graphics.md](graphics.md), the GPU backends. Steps 2 to 4 run
on the CPU and are covered by `hol/gpu/interp/test/run.sh` on any machine. Prices and quotas below were read from each provider's own
page on 2026-11-19, and change.

## What has run

Code written by the HOL definitions themselves, the proved lowering and each backend's printer or encoder, evaluated in HOL
(`hol/gpu/backend/test/holgen.py`). Each dispatch is compared word for word with FahrGPU's definition:

- **Integer kernels:** 300 random ones (`check_gpu.py --seed 7`).
- **Float operations:** a kernel for each of the 14, on every pair of edge values and 3,000 random pairs (`--ops --count 3000`), and 60
  random kernels with float operations among the integer ones (`--floats --count 60 --seed 7`). The expected values are numpy's.
- **fahrdraw's** two rendering kernels, on 40 random scenes and one of 320x200 (`fahrdraw_gpu.py`).
- **The wide set** (`check_gpu.py --wide`, `wide.py`): 47 kernels shaped as workloads are, past the one subgroup the random kernels
  fit in. Workgroups of 32 to 1024 threads; a reduction and a rotation with barriers inside loops, workgroup memory crossing
  subgroups; each of the 8 atomics contended by every thread on a workgroup word and on buffer words; 16 KiB of workgroup memory,
  the size every API promises; buffers of 2^17 and 2^22 words, read past their end; and 65,535 workgroups. The words due come from
  FahrGPU's interpreter, compiled by CakeML and proved against the definition, but for the 2^22-word buffers, which are past its
  harness's memory and whose threads share nothing, so each thread's words are worked out alone. A dispatch past the device's
  limits is refused, and only one past what every API promises (128 threads, 16 KiB) may be. Its SPIR-V and MSL are written by
  fgtr, the translator compiled from HOL.

**In CI, on every change to `hol/gpu`** (`.github/workflows/gpu-lavapipe-hol.yml`): all of these sets, as HOL printed them
(`test/spirv-modules.tar.gz`), run on lavapipe built from the Mesa release the RADV and ANV compile check uses, at two llvmpipe
vector widths. The words due come from FahrGPU's interpreter (`check_gpu.py --interp`), and the run fails if the Python port gives
other words. The HOL-printed WGSL (the integer, float-operation and float sets of `test/webgpu`) runs through both WGSL compilers
browsers ship, against the same interpreter (`.github/workflows/gpu-webgpu.yml`): naga (in wgpu-native) on lavapipe, and Dawn with
Tint on SwiftShader, in headless Chrome through the WebGPU page, and on lavapipe, in Node (`test/dawn_run.mjs`).

The SPIR-V modules and the HLSL and MSL kernels use the GPU's own float addition, subtraction and multiplication where their result
is exact ([graphics.md](graphics.md#what-exactness-costs-on-a-gpu)), and the integer code elsewhere. WGSL uses the integer code
throughout.

| Backend | Through | Integer kernels | Float operations | fahrdraw's kernels |
|---|---|---|---|---|
| SPIR-V | KosmicKrisp, Vulkan on Metal | Equal | Equal | Equal |
| SPIR-V | lavapipe, Vulkan on the CPU | Equal | Equal | Equal |
| SPIR-V | MoltenVK, Vulkan on Metal | Equal | Equal | Equal |
| MSL | Metal | Equal | Equal | Equal |
| WGSL | wgpu on Metal | Equal | Equal | Equal |
| WGSL | The WebGPU page in Chrome, on Metal | Equal | Equal | Not run |
| HLSL | glslang to SPIR-V, then KosmicKrisp | Equal | Equal | Equal |
| HLSL | glslang to SPIR-V, then lavapipe | Equal | Equal | Equal |
| HLSL | glslang to SPIR-V, then MoltenVK | Equal | Equal, with debug names stripped | Equal, with debug names stripped |
| HLSL | D3D12 on WARP, on a Windows runner | Equal (the 40 random kernels with floats) | Equal | Not run |

**The wide set** is equal through Metal (MSL 4.0, Apple M1 Pro, macOS 26.3), through MoltenVK on the same GPU, and on NVIDIA's T4
([below](#other-vendors)): 47 of 47 each, none refused. `test/vendor_mac.sh` runs on this Mac what `vendor_linux.sh` runs on Linux,
the wide set included, through Metal; every set is equal.

Every SPIR-V module also passes `spirv-val`. glslang keeps HLSL's `precise` as `NoContraction`, but declares no rounding mode, so
the HLSL rows above rest on the drivers rounding to nearest even by default, which all three do; Direct3D itself promises it. What testing found that the proofs do not cover:

- **The MSL printer declared no locals,** so no kernel with a local compiled. The theorem is about the program, not its text.
- **HLSL defines `%` only for operands of the same sign.** The printer now writes a remainder as `a - (a / b) * b`.
- **glslang 16 folds `asint` of a literal to a wrong constant.** The HLSL printer keeps `asint` in a function, away from literals.
- **MoltenVK computed one kernel wrong** in an earlier set of 300 (seed 1), and KosmicKrisp and lavapipe, given the same module, did not.
- **MoltenVK refused every float operation's kernel compiled from HLSL.** glslang names a buffer's type and the buffer alike, and the
  Metal code MoltenVK makes from that does not compile when two buffers share the type. Without the debug names
  (`spirv-opt --strip-debug`) the same modules run.
- **SwiftShader performs guarded loads the branch skips.** Every FahrGPU access sits in a branch on the buffer's bound. Given a
  load guarded so, at an index past the buffer (2^24 words or more), SwiftShader, as Chrome 158 (Subzero, Linux) and 159 (LLVM,
  macOS) ship it, loads from that address anyway, and the process faults (`test/repro/swiftshader-guarded-load.spvasm`, a valid
  module of two guarded accesses). Where the address is mapped it does not fault and the words are right: the lanes are masked,
  the load is not. With `robustBufferAccess` on (`vk_run`'s `FAHRGPU_ROBUST`) it runs right. The SwiftShader CI job runs the
  repro each time and says whether SwiftShader still faults; one of the Python port's random integer-only kernels with floats
  (seed 7, kernel 3) has such a load. A driver that faults stops the
  process rather than give wrong words, which a self-test cannot fall back from. Dawn, on SwiftShader, clamps indices itself
  and runs the WGSL suite right.
- **KosmicKrisp (Mesa 26.3.1) computes `(c - x) << 31` wrong.** One of the Python port's 500 integer kernels with seed 3 (kernel
  496) differs there alone: thread 1 stores 0x80000000 where 0 is due. Shrunk, it is four instructions,
  `OpISub %uint %c %x` and `OpShiftLeftLogical` of that by 31 (`test/repro/kosmickrisp-sub-shl31.spvasm`, `buf[i] = (1 - i) << 31`): every lane gets 0x80000000, where
  the odd ones are due 0. The module is valid and its meaning fixed: OpISub keeps the low 32 bits of the difference, and a shift
  by less than 32 is defined. lavapipe and MoltenVK compute it right, as KosmicKrisp does `(x - c) << 31`, `(c + x) << 31`,
  `(c - x) << 30` and `(c - x) & 1`. The cause is KosmicKrisp's translation to MSL (`MESA_KK_DEBUG=msl` shows it): Mesa's
  optimizer rewrites the expression as `(-x << 31) + 0x80000000`, and KosmicKrisp gives the negation, and from it the shift and
  the addition, MSL's signed `int`. Signed overflow is undefined in MSL, so Metal may take the addition never to overflow and
  return 0x80000000 in every lane. Reported as Mesa issue 17212; issue 17026 reports the same mistyping of the negation, with a fix not yet merged. It
  reaches no user: the host uses only the Metal backend on macOS (graphics.md), and the MSL printer does addition, subtraction,
  multiplication and shifts left in `uint`, reading a value as `int` only for `>>`, `/`, `%` and comparisons, which do not
  overflow (division of INT_MIN by -1 is excluded before it). So the backend is left as it is, and KosmicKrisp stays a test driver.

**D3D12.** `test/d3d12_run.cpp` runs the kernels through D3D12, and `.github/workflows/gpu-d3d12.yml`, started by hand, builds it on a
Windows runner, compiles the 40 random kernels in `test/hlsl` and the 14 float operations' in `test/hlsl/ops` with dxc, and runs them on WARP. All
are equal, the hardware float operations included.

### Other vendors

**What the SPIR-V modules ask of a driver.** A module with the GPU's own float operations relies on three things, and each holds on
every conformant Vulkan driver that accepts the module:

- **Subnormals do not matter.** The test before each operation keeps both operands and the exact result normal (`gpuHw`), so a
  driver that flushes subnormals computes the same bits.
- **No fusing.** Each operation's result is decorated NoContraction, so `a * b + c` is never made one fused multiply-add.
- **Rounding to nearest even.** The module declares the RoundingModeRTE execution mode for 32 bits, which Vulkan honours only on a
  device that promises `shaderRoundingModeRTEFloat32`. `test/vk_run.c` enables `VK_KHR_shader_float_controls`, prints the promise,
  and refuses such a module on a device without it rather than running it. lavapipe, KosmicKrisp and MoltenVK all promise it.

WGSL uses the integer code for every float operation. HLSL relies on Direct3D's rules instead: the three operations rounded to
nearest even, subnormals flushed (kept out by the same ranges), and `precise` against fusing.

**What the MSL kernels ask of a device.** MSL 4.1 lets a device flush subnormals (8.1), which the ranges keep out, and fusing and
unsafe float optimizations are turned off in the source, by `#pragma METAL fp math_mode(safe)` and `#pragma METAL fp contract(off)`
(1.6.3). The rounding cannot be pinned the same way: addition, subtraction and multiplication are correctly rounded (Table 8.2), but
to nearest even or toward zero, whichever the device supports (8.2), and Metal has no way to ask which. So `test/metal_run.swift`
first runs a probe, 13 additions, subtractions and multiplications printed as the kernels print them, on pairs whose results round
differently to nearest even and toward zero, ties among them, and refuses any kernel that calls `fadd`, `fsub` or `fmul` on a device
where a result differs from nearest even. This Mac's GPU (Apple M1 Pro) rounds to nearest even. The host is to run the same probe
before it uses an MSL module with the hardware's floats, and the integer-only module otherwise.

What the hardware's floats save on this GPU, against the integer code, both printed by HOL (`test/float_bench.py`: each of 32,768
threads runs one loop 5,000 times; both kernels of a loop give the same words; two runs):

| Loop | Hardware floats | Integer code | Faster |
|---|---|---|---|
| `a = a + y` | 2.4 to 3.4 ms | 7.9 to 8.7 ms | 2.3 to 3.6 times |
| `a = a * x` | 1.6 to 2.0 ms | 8.4 to 8.8 ms | 4.3 to 5.5 times |
| `a = a * x + y` | 3.2 to 3.8 ms | 14.1 to 14.9 ms | 3.7 to 4.7 times |
| `a = y / (a + y)` | 25.0 to 25.2 ms | 30.4 to 30.8 ms | 1.2 times |
| `a = sqrt(a + y)` | 20.7 to 20.9 ms | 25.4 to 26.4 ms | 1.2 to 1.3 times |

Division and square root stay integer code, so only their addition gains. fahrdraw's two kernels have no float operations and
do not change.

**NVIDIA on Kaggle.** Kaggle's GPU machines (two Tesla T4s, Ubuntu 24.04) carry NVIDIA's kernel driver (580.178.04) and CUDA,
but not its user-space graphics driver. `test/kaggle_nvidia.py` takes that driver from NVIDIA's installer of the same version,
extracted and not installed, points the Vulkan loader at it alone, and runs `vendor_linux.sh` on the T4. The device promises
`shaderRoundingModeRTEFloat32` and `spirv-val` refuses nothing. Everything is equal:

| Set | On the T4 |
|---|---|
| The float operations, the Python port's and HOL's | Equal |
| Random kernels with floats, the Python port's (200) and HOL's (60) | Equal |
| Integer kernels, HOL's (300) and the Python port's (1000, seed 7) | Equal |
| Every integer operation and atomic, on 3228 pairs each | Equal |
| fahrdraw, raster and tiled, 40 scenes each and the full scene | Equal; 0.78 ms and 0.24 ms per dispatch |
| The wide set, 47 kernels | Equal, none refused |

**NVIDIA's signed remainder.** Before the change below, one of the Python port's 1000 kernels differed on every run. Its only
signed operation was a remainder, 1 by -1, and the T4 gave 1. A test of every integer operation and atomic, on 3228 pairs each,
found OpSRem alone wrong: 1462 pairs differed, for example 3 by -2 gave 3, not 1. The other 26, OpSDiv, the arithmetic shift, the
signed comparisons and the signed atomics among them, were equal, and lavapipe and MoltenVK were equal on all 27. The module was
right: its integers are all of the type with signedness 0, which the SPIR-V specification allows as "signless", and OpSRem reads
its operands as signed whatever their type. NVIDIA's compiler (580) appears to take the signedness from the type. The backend
therefore never emits OpSRem: it computes the remainder as `a - (a / b) * b` with OpSDiv, OpIMul and OpISub, as the HLSL backend
does, and `gpuSpirvProof` proves the three instructions equal to FahrGPU's remainder. The table above is the T4 with that backend.

**What each vendor needs.** `test/vendor_bundle.sh` packs the SPIR-V that HOL printed and the tests on this Mac, and
`test/vendor_linux.sh` runs all of it on an x86-64 Linux machine with the vendor's Vulkan driver: `spirv-val`, the Python port's
kernels, the HOL-printed kernels and fahrdraw's two, each compared with the definition, with the device's float promises first. The
bundle carries FahrGPU's interpreter as x64 assembly from CakeML, for fahrdraw's check. On Kaggle's llvmpipe the whole run is equal,
with `spirv-val` refusing nothing. Of the rows below, only the D3D12 one on WARP has run; the prices are not read here and change.
NVIDIA's T4 has run on Kaggle instead ([above](#other-vendors)).

| Vendor | Machine | Driver | Run |
|---|---|---|---|
| NVIDIA | AWS EC2 `g4dn.xlarge` (Tesla T4), Ubuntu 24.04 | `nvidia-driver-580` (Vulkan included), not the CUDA-only packages | `vendor_linux.sh bundle.tar.gz` |
| AMD | AWS EC2 `g4ad.xlarge` (Radeon Pro V520), Ubuntu 24.04 | Mesa's radv, in `mesa-vulkan-drivers` | `vendor_linux.sh bundle.tar.gz` |
| Intel | Any machine with an Intel Xe or Arc GPU (a 12th-generation Core or later, or an Arc card), Ubuntu 24.04. No major cloud rents one | Mesa's anv, in `mesa-vulkan-drivers` | `vendor_linux.sh bundle.tar.gz` |
| D3D12, software | GitHub's `windows-latest` runner | WARP, in Windows | `.github/workflows/gpu-d3d12.yml`, started by hand |
| D3D12, hardware | AWS EC2 `g4dn.xlarge` or `g4ad.xlarge` with Windows Server 2022 | NVIDIA's or AMD's Windows driver | `test/d3d12_run.cpp` with the kernels in `test/hlsl`, as the workflow does |

## Conformance for v1

Each backend's correctness has two parts. Our side, the kernels FahrGPU emits, is proved against a model of each language's
specification. The other side, the vendor's driver and GPU honouring that specification, is evidence. For v1 that evidence is of
two kinds, kept apart here: **run by us**, where our kernels have run on the vendor's GPU and driver and every word equalled the
definition, and **by citation**, where no kernel of ours has run on that vendor and a third party's conformance record stands in.

**What the modules ask of a driver.** SPIR-V 1.3 with the `Shader` capability, the `Logical GLSL450` memory model and the
StorageBuffer storage class, in the Vulkan 1.1 environment; optionally `SPV_KHR_float_controls` with `RoundingModeRTE` for 32 bits,
which needs `shaderRoundingModeRTEFloat32` and is replaced by the integer-only module where a device lacks it. MSL 4.0 with
`math_mode(safe)` and `contract(off)`, and the hardware's float addition, subtraction and multiplication only where the device's
rounding probe finds nearest even. HLSL as Shader Model 6.2 through dxc. WGSL core, with no extensions and every float operation as
integer code. Every API's promised minimum limits hold: at most 128 threads in a workgroup, 16 KiB of workgroup memory and 65,535
workgroups, beyond which a dispatch is the device's to refuse, and the host refuses it before anything runs.

### Run by us

| Vendor | GPU | Driver | API | What ran | Result |
|---|---|---|---|---|---|
| NVIDIA | Tesla T4 | NVIDIA 580.178.04, Vulkan conformance 1.4.1.3 | Vulkan, SPIR-V | Every set of `vendor_linux.sh` and the wide set ([above](#other-vendors)) | Equal |
| Apple | M1 Pro, macOS 26.3 | Metal, MSL 4.0 | Metal, MSL | Every set of `vendor_mac.sh`, the wide set included | Equal |
| Apple | M1 Pro, macOS 26.3 | MoltenVK, KosmicKrisp | Vulkan, SPIR-V | The sets in the first table above, and the wide set through MoltenVK | Equal, but KosmicKrisp's `(c - x) << 31` (above) |
| Apple | M1 Pro, macOS 26.3 | wgpu; Chrome's WebGPU | WGSL | The sets in the first table above | Equal |

The software drivers (lavapipe, WARP) are in the first table above. They test our code, not a vendor's.

### Not run: conformance by citation

For these no FahrGPU kernel has run on the vendor's hardware, and no row here is a result of ours. What stands in for a run is an
argument: the SPIR-V the backend emits is proved correct against gpuSpirv's model of SPIR-V 1.3 in the Vulkan 1.1 environment,
down to its words (`spirv_bin_correct`), and the driver named passed Khronos's Vulkan conformance test suite (CTS) on the GPU
named. The records are for Vulkan 1.4, a superset of what the modules ask for, whose CTS tests everything they use. A record
covers one driver release on one GPU generation. Mesa's records name neither the Mesa release nor, in Intel's case, the GPU, and
Intel's name no driver version.

Two further columns are ours, and neither is a run. **RTE32** is whether drivers report `shaderRoundingModeRTEFloat32`, which a
conformance record does not say, from the reports in the Vulkan Hardware Database (vulkan.gpuinfo.org) as of December 2026; a
device without it is given the integer-only module, slower and with the same words. **The vendor's compiler** is whether that
driver's own shader compiler builds every SPIR-V module of the suite, the 423 that HOL printed (operations, float, integer,
fahrdraw and wide sets), as a compute pipeline at workgroups of 64 and the device's largest: Mesa's drm-shim stands in for the
kernel driver, so the compiler works as for that GPU and nothing runs (`gpu-drm-shim` in CI, `test/vk_compile.c`). It catches a
module the compiler refuses or crashes on; it cannot catch one it compiles wrongly. Every limit the modules rely on is the minimum
every Vulkan device promises.

A second build of the same Mesa has its assertions on and runs the compilers' own checkers on every module: NIR's validator after
each pass, ACO's IR and register-allocation validators, and Intel's back-end validation. In it all 423 build, with no checker
failing, on RADV's both back ends (ACO, and LLVM's AMDGPU) for the seven AMD generations, on ANV (brw) for the six Intel ones, and
on hasvk (elk) for Haswell and Broadwell. A checker catches a malformed program anywhere in the vendor's pipeline; a well-formed
but wrong instruction shows only when run, which none of this does.

| Vendor | Driver | Khronos record | GPU | Vulkan, CTS | RTE32 | The vendor's compiler | Status |
|---|---|---|---|---|---|---|---|
| AMD | Mesa RADV, Linux; Mesa release not given | Submission 987, 2026-05-23 | AMD Steam Machine (`RADV_NAVI33`) | 1.4, 1.4.5.3 | Yes: none of RADV's reports says no | Mesa 26.3.2 RADV builds all 423 on Navi 33, Navi 31, Navi 21, Navi 10, Vega 10, Polaris 10 and GFX1201 | Not run by us: conformant per Khronos, kernels proved against the specification |
| AMD | Mesa RADV, Linux; Mesa release not given | Submissions 888 and 887, 2025-01-10 | Radeon RX 7600 and 7600 XT (`RADV_NAVI33`), RX 7700 XT and 7800 XT (`RADV_NAVI32`) | 1.4, 1.4.0.0 | As above | As above | Not run by us: as above |
| Intel | Intel's own, Windows 11; version not given | Submission 1010, 2026-12-16 | Arc B390 and B370 (Core Ultra series 3), among others | 1.4, 1.4.3.3 | Yes: none of Intel's Windows reports says no | Not checked: Intel's Windows compiler does not run without its GPU | Not run by us: as above. Covers Vulkan on Windows, the second choice there after D3D12 |
| Intel | Mesa ANV, Linux | None found that names ANV or an Intel GPU: Intel's Linux submission 989 (2026-07-01, Ubuntu 24.04.3) names neither | | | Yes: none of ANV's reports says no | Mesa 26.3.2 ANV builds all 423 on Tiger Lake, Alder Lake, DG2 (Arc A), Meteor Lake, Lunar Lake and Battlemage | **Not certified.** Open |

### What citation does not cover

- **Bugs CTS misses.** CTS tests the specification with its own shaders, not ours. Our kernels are unlike most shaders: signed
  operations on signless integers, long chains of integer code and selects in place of float arithmetic, guards on every access.
  Both driver bugs found so far sat in that gap: NVIDIA's conformant 580 driver computes OpSRem wrongly for negative operands,
  and Mesa's KosmicKrisp mistranslates `(c - x) << 31` ([above](#other-vendors)); only running our kernels found them.
  So for AMD, Intel and WGSL off Apple, a vendor bug on our kernels stays possible, and the vendor's compiler column narrows it only
  to bugs that compile.
- **The wide set's shapes.** CTS exercises the features the wide set does, in general: atomics on buffers and workgroup memory,
  workgroup barriers and shared memory, workgroups up to the device's limits. That is evidence the driver honours them. It does not
  run our kernels' shapes through the vendor's compiler, barriers inside our loops, contended signless atomics across subgroups, and
  that is where both driver bugs found so far were: in the compiler, on code shaped as ours. So the wide set's question stays open
  for every vendor not run by us.
- **Other drivers and GPUs.** A record covers one driver release on one GPU generation, for Mesa an unnamed release. Users run
  other driver releases and GPUs.
- **RTE32 by report.** Whether a device has `shaderRoundingModeRTEFloat32` is read from users' reports, not from a record; the host
  asks each device, and gives the integer-only module to one without it.
- **Our own assumptions.** That each model reads its specification rightly, and that the language's memory model gives the results
  of interleavings for kernels that keep FahrGPU's rules, are not proved. They are the same for every vendor, and are tested by the
  runs above, on hardware and software drivers alike. The MSL, WGSL and HLSL printers are not proved either. The SPIR-V encoder is.

**What covers the rest.** A device uses a native backend only after it passes the host's self-test, on its own GPU and driver, and
again after any driver, OS, host or translator change: every float operation on edge values, random kernels, two reductions across
32 and 64 threads, a reduction and a rotation with barriers across the subgroups of 128-thread workgroups, and every atomic
contended in both memory spaces. A device that fails runs the interpreter. A self-test can only fall back from wrong words, not
from a driver that stops the process, so the Vulkan backend also turns on `robustBufferAccess` and uses no device without it: a
driver that performs a guarded access the branch skips (SwiftShader does, `test/repro/swiftshader-guarded-load.spvasm`) then reads
inside the buffer and throws the value away, rather than fault on an address past it. On SwiftShader the repro faulted in 18 of
40 runs without it and gave the right words in 40 of 40 through the host with it. Metal has no such switch. Citation changes none
of this: a cited vendor's devices are gated exactly as an untested vendor's are ([below](#which-backend-a-device-may-use)).

**AMD and Intel GPUs: what remains.** FahrGPU's kernels have not run on AMD or Intel hardware, and nothing here says they were
tested there. Mesa's compilers for both (RADV, ANV) build every emitted module on thirteen GPU generations, but their machine code
has never executed. Mesa's shared front end (SPIR-V to NIR and NIR's common passes) runs our kernels through lavapipe, Mesa's Vulkan
on the CPU, compared word for word with the definition; each vendor's own NIR lowering and back end (ACO and LLVM for AMD, brw and
elk for Intel) does not run there. Proprietary drivers (AMD's Windows driver, Intel's IGC) are not covered at all. A wrong-code bug
in any of these would show on the user's device as a self-test failure: the native backend is then not used there, and the
interpreter computes the result, correctly and more slowly. The self-test is a sample of kernel shapes, not a proof: a bug on a
shape it does not include can pass it, which is what audit mode is for.

## What is tested, and what is not

**Our side is proved, not tested per platform.** FahrGPU's interpreter is proved against the definition, and so are the translations
to SPIR-V, MSL, WGSL and HLSL, floats included, given each language's specification as its model reads it. Testing adds nothing to
those claims.

**Everything below that line is tested, and can only be sampled.** That is each backend's host code, the MSL, WGSL and HLSL printers,
whether each model reads its language's specification rightly, each vendor's driver and shader compiler, and the GPU. No one can
emulate a vendor's card, since the bugs are in its closed driver and hardware. So testing lowers the chance of a wrong result and never
removes it, which is why [the trust levels](graphics.md#how-much-a-program-trusts-the-gpu) keep a program's state off the GPU unless it
asks for the compute level.

**The oracle is the interpreter.** Every test runs a kernel on a backend and compares every word of every buffer it wrote, bit for
bit, with FahrGPU's interpreter running the same dispatch on the CPU. There is no tolerance: a difference of one bit fails.

## The suite

| Part | What it holds | What it catches |
|---|---|---|
| **Random kernels** | The generator behind `hol/gpu/interp/test/check.py`: structured kernels with loops, barriers, atomics and shared memory, on random buffers | A printer, shader compiler or driver that computes something else |
| **Fixed kernels** | `graphics.md`'s examples, a reduction, a prefix sum, a histogram, the rendering library's kernels once they exist | Real workloads, and the patterns games use |
| **Edge values** | Each operation on its corner cases: division by zero, `int_min / -1`, shifts of 32 or more, NaN, infinities, subnormals, float to integer out of range, loads and stores out of range | The rows of [the exactness table](graphics.md#what-exactness-costs-on-a-gpu) |
| **Probes** | One small kernel per exactness row, run first: does the device fuse `a * b + c`, flush subnormals, give approximate division or square root | Which emulation the translator must emit on this device, before anything else runs. Not needed while floats are integer code |
| **Frames** | Whole frames, compared by hash with the interpreter's | `present` and the pixel copy |

The probes are what the backend chooser runs at start. The rest is what a device's self-test, CI and the field run.

## Where it runs

### 1. This Mac, on every change

Apple's GPU through three backends, and a second Vulkan that is not Apple's:

| Backend | How | What it needs |
|---|---|---|
| Metal | Directly | Nothing: Xcode's command-line tools have it |
| Vulkan on Metal | MoltenVK, from LunarG's Vulkan SDK | Install the Vulkan SDK for macOS from vulkan.lunarg.com: free, no account |
| WebGPU | A local test page in Safari and in Chrome | Nothing: Safari on macOS 26 and Chrome since 113 have WebGPU on by default |
| Vulkan in software | SwiftShader, Google's Vulkan on the CPU, which builds on macOS with CMake | Nothing to sign up for. The test script builds it |

This tests every backend's code path except D3D, and Apple's driver for real. It does not test any other vendor.

### 2. CI, on every change

Once the repository is public, GitHub's standard runners are free without limit, so CI can run on every change. While it is
private, Actions draws from the account's included compute: $12 a month on GitHub Free, as Linux at $0.006 a minute and Windows at
$0.010. Either way the standard runners have no GPU, so CI runs the software GPUs only:

| Runner | What it runs | Rough cost a run |
|---|---|---|
| Linux | lavapipe (Mesa's Vulkan on the CPU) and SwiftShader | 10 minutes, $0.06 |
| Windows | WARP, the software D3D12 that ships with Windows, for the D3D12 backend, and D3D11 | 10 minutes, $0.10 |

Public, that is free on every push. While private, once a week is under $1 a month, and on every push it would use up the $12
quickly.

**What it needs:** nothing until there is a backend to test. Then add one workflow file. GitHub Actions is already on for the
repository, and with no payment method on file it stops at the $12 rather than charging.

### 3. Real phones, a few times a day

Firebase Test Lab's no-cost Spark plan gives 5 test runs a day on physical Android devices, and 10 on virtual ones. Physical phones
carry Qualcomm Adreno and Arm Mali GPUs, the two vendors this Mac and CI cannot reach. A run is a small Android app that runs the
suite through Vulkan, then through OpenGL ES 3.1, the fallback on older Android, and reports both.

Firebase Test Lab is being shut down on 2027-09-30, and Google points to its Developer Device Platform instead. So this tier is
short-lived, and its successor's free quota is not known yet.

**What it needs:** a Firebase project on the Spark plan, which needs a Google account and no payment method, and
the `gcloud` command-line tool, signed in. Each run is then one `gcloud firebase test android run` command.

### 4. Every device, in the field

This is the tier that reaches cards nobody here owns, and the only one that grows with use:

- **The self-test.** The first time a device uses a GPU backend, and after each driver update, the host runs the probes and a short
  part of the suite against the interpreter. It takes seconds and needs no network. A backend that disagrees is not used on that
  device.
- **Audit mode.** Later dispatches are rerun on the CPU at a sampled rate, and buffer hashes compared. A mismatch takes the backend
  off that device.
- **A public WebGPU test page.** Anyone who opens it runs the suite on their own GPU: WebGPU is on by default in Chrome on Windows,
  macOS and ChromeOS, on Android 12 and later with Qualcomm, Arm and Intel GPUs, on Linux with Intel and recent NVIDIA drivers, in
  Safari on macOS and iOS 26, and in Firefox on Windows and Apple Silicon. A visitor who agrees sends back the result, the GPU's name
  and the driver's version, and nothing else. It tests the WebGPU path only, as [below](#what-the-tiers-cover-and-what-they-do-not) says.

Reports from the page and from audit mode build the deny list: which backend not to use on which GPU and driver.

**What it needs:** a host for the page and a place to collect the reports. GitHub Pages works, and is free once the repository is public. Then share
the link with anyone willing to open it, and later make reporting part of programs that use FahrGPU, off unless the user agrees.

**The page.** `hol/gpu/backend/test/webgpu` holds it: `index.html` and `run.js`, and the suite, three files `check_gpu.py --suite`
writes from the WGSL that HOL printed (the 300 integer kernels with seed 7, the 14 float operations' kernels on every edge pair and
3,000 random ones, and the 60 kernels with floats). Each holds the kernels, their inputs and the words due. The page runs every
kernel on the browser's own device, compares every word, and counts the kernels that differ and those the browser refuses. It
sends nothing: at the end it shows a report, the counts with the first differences, the browser's name and version, and the GPU
adapter's vendor, architecture and description, which the visitor may copy and send. Served from this Mac (`python3 -m http.server`
in that folder), Chrome on Apple's GPU gives every word due, and a word changed on purpose in the suite shows as a difference.
It still needs a public host and a place for the reports.

### 5. Platforms without a GPU, in emulators

MS-DOS, Plan 9, TempleOS and most embedded systems run FahrGPU's interpreter and present to a framebuffer. They have no GPU, so
emulating them is faithful: what an emulator gets wrong is the CPU or the display device, which these platforms' ports must handle
anyway, not a vendor's closed driver.

| Platform | Emulator | What it checks |
|---|---|---|
| MS-DOS | DOSBox-X, and QEMU with a VESA BIOS | The interpreter on the port's compiler and C library, and `present` to a VESA framebuffer |
| Plan 9 | QEMU running 9front | `present` through `/dev/draw` |
| TempleOS | QEMU, which runs it | Presenting to its screen |
| Embedded boards | QEMU's Arm and RISC-V machines | The interpreter on each target, and the board's framebuffer where QEMU emulates one |

Each runs the frame tests and compares hashes with the interpreter on this Mac. All are free, run locally, and run headless in CI's
Linux runner.

**What it needs:** nothing until the ports exist. Then install QEMU and DOSBox-X with Homebrew.

## Which backend a device may use

A backend reaches a device's real driver only when something has tested that combination, so the host starts cautious:

- **WebGPU and the interpreter are on everywhere.** The interpreter is proved, and the WebGPU page tests the WebGPU path on real
  GPUs from every vendor.
- **A native backend is off for a vendor with no reports.** Vulkan, Metal, D3D12, D3D11 and OpenGL ES each start switched off on a
  GPU vendor nobody has tested them on. A device there uses WebGPU where it has it, and the interpreter otherwise.
- **It is switched on as reports arrive.** When enough self-test and audit reports for a backend on a vendor agree with the
  interpreter, the backend is allowed there, still subject to each device's own self-test. Apple through Metal is allowed from the
  start, since this Mac tests it.
- **A mismatch switches it off again,** for that GPU and driver, as the deny list says.

A user may switch a native backend on for their own device early, and their self-test still decides. The list of what is allowed,
and why, is published with the reports, so anyone can see what a device will use.

## Not used

- **Cloud GPU hosts** (AWS, Google Cloud, Azure): they need a remote machine to set up and pay for, which is not available here.
- **Colab:** its free T4 would need a Google account's notebook driven by hand. Kaggle's T4 is used instead
  ([above](#other-vendors)).
- **Emulating vendors:** there is no faithful emulator of any vendor's GPU. Mesa can run its real compilers for AMD, Intel, Qualcomm
  and Arm without the hardware (`drm-shim`), on Linux. That catches a kernel a vendor's compiler crashes on or refuses, but not a
  wrong result, so it is a possible addition to CI, not a replacement for real devices.

## What the tiers cover, and what they do not

CI and the WebGPU page together cover our own code everywhere and real GPUs through one path. They do not cover everything:

| | Our code | A vendor's real driver and GPU |
|---|---|---|
| **This Mac** | Every backend but D3D | Apple, through Metal, Vulkan on MoltenVK, and WebGPU |
| **CI** | Vulkan, D3D12 and D3D11, on software GPUs | None |
| **Kaggle** | The Vulkan backend | NVIDIA, a Tesla T4, with NVIDIA's own driver |
| **Phones** | The Vulkan and OpenGL ES backends | Qualcomm and Arm |
| **The WebGPU page** | The WebGPU backend | Every vendor, but only through the browser's own shader compiler, Tint in Chrome and Naga in Firefox, and the API the browser picks: D3D12 on Windows, Metal on Apple, Vulkan on Linux and Android |
| **Emulators** | The interpreter and `present` on each port | Nothing to cover: these platforms have no GPU |

What the page does not show: a result there says the WebGPU backend works on that GPU. It says nothing about our native backends on
the same card, which reach its driver by another route. WGSL also gives no control over subnormals, so the page's probe results do
not carry over to Vulkan or D3D12 there.

**The gaps, and what covers each:**

| Gap | Covered by |
|---|---|
| Native Vulkan on NVIDIA | Kaggle's T4, one GPU and one driver version |
| Native Vulkan, D3D12 and D3D11 on real NVIDIA, AMD and Intel GPUs | Only the self-test and audit mode, on users' devices, under [the rule above](#which-backend-a-device-may-use) |
| The speed of the native backends on those vendors, and so what exactness costs there | Nothing, until reports arrive |
| A driver update that brings a new bug | The self-test after each update, and audit mode |
| OpenGL ES on phones once Firebase Test Lab closes on 2027-09-30 | Its successor, if free, and otherwise the field |

So beyond Kaggle's T4, the first data on NVIDIA, AMD and Intel native backends comes from real users. That is safe: until it does, those devices run
WebGPU or the interpreter, a failure falls back, and a program at the proved or display level never rests on a GPU's answer. It is
not fast: what those native backends would gain is unmeasured until then.

## Order

1. With the first backend: the suite, the oracle comparison, the probes, and this Mac's four backends.
2. CI on every change, on lavapipe, SwiftShader and WARP, free once the repository is public. `.github/workflows/gpu-lavapipe.yml`
   runs the Python port's SPIR-V kernels on lavapipe on every change to `hol/gpu`; SwiftShader is not yet in it, and WARP is still
   started by hand.
3. The WebGPU test page and its reports. The page is in `test/webgpu`; the host and the reports are not.
4. The self-test and audit mode in the host, and the rule for which backend a device may use, with native backends off until reports
   arrive.
5. Phone runs, on Vulkan and OpenGL ES, while Firebase Test Lab lasts, or its successor if it is free.
6. The emulators, with each port: DOSBox-X and QEMU for MS-DOS, QEMU for 9front, TempleOS and the embedded boards.
