# Graphics and GPU compute

**Status: design, 2026-11-17. No code yet.** Comes after the first public Fahr and the HOL4 rewrite's compiler join; the ENOUGH! engine,
designed after that release, is its first large user.

## What is wanted

Fahr programs draw, and run their heavy code on the GPU, on every platform OpenDoctrines runs on: Linux, macOS, Windows, the Web, MS-DOS,
Plan 9 and later TempleOS, and on embedded systems where the VM runs. The same program gives the same frame and the same results
everywhere, and it is as fast as the hardware allows, since early Fahr will be slow on the CPU and games will make up for it by moving
work to the GPU.

## Where the proof stops

**We prove our side. Below it is the vendor's.** What a graphics or compute instruction means is a definition in HOL; our code is proved
against it; a GPU, driver or shader compiler that computes something else has a bug, and it is theirs. We do not try to prove a driver.

That puts one demand on the definition: it must leave nothing to the implementation, or a difference would be the specification's fault
and not the vendor's. GPU specifications let shader floats differ by several ULPs, contract `a * b + c` into one rounding, and choose
how to interpolate, filter and blend. So the definition fixes all of it:

| What | Defined as |
|---|---|
| Integers, `i32`/`u32`/`i64` | Wrapping, as the machine's words; division by zero and overflow as the machine defines them |
| Floats | IEEE 754 binary32 and binary64, round to nearest even, one canonical NaN, **no contraction**, and only the operations IEEE requires to be correctly rounded: add, subtract, multiply, divide, square root, conversions. No `sin`, `exp` or fast inverse square root as primitives; they are library code over those |
| Rasterization | Fixed-point vertex positions, integer edge functions, a stated fill rule and pixel centre |
| Interpolation, texture filtering, blending | Integer or fixed-point formulas, written out, with the rounding of each step stated |

A backend that cannot meet a row natively emulates it, as the VM's floats are software today.

## FahrGPU: GPU work as part of the machine

**FahrGPU is a module of the machine, as f64 is:** `NF_MODULE_GPU`, the next bit after F64 and Q64. A file declares that it needs it, a
host offers it or refuses the file with `BAD_MODULES`, and with the module off its opcodes trap as illegal. The loader and the isolation
theorems already handle modules this way, so nothing about them changes.

**A kernel is nanoFahr code.** The dispatch instruction names a function in the program's own code, a count N, and input and output
buffers in the instance's memory. Its meaning, in `machineScript.sml`: run that function N times, in order of index, each with its index
in a register and its own fuel, then continue. The kernel is ordinary bytecode in a subset:

- arithmetic, and floats when f64 is on;
- loads from its inputs and its own output slice, stores only to its own slice: invocation `i` owns bytes `[i * s, (i + 1) * s)` of the
  output, for a stride `s` the dispatch gives;
- bounded loops, by the fuel each invocation is given;
- no `host` or `hostio`, no nested dispatch, no jumps out of the function.

Breaking any of these traps the dispatch, with a new trap code.

**Why this gives every platform for free.** The slices are disjoint and an invocation reads nothing another writes, so running the N
invocations in order and running them all at once give the same memory. The machine's meaning is the sequential one, and the GPU may
compute the parallel one, which equals it. Then:

- **The fallback is the VM itself.** With no GPU, the VM runs the function N times with `step`, which it is already proved against. The
  new proof is the loop over N and the slice check, not a renderer. It runs wherever the VM runs, with nothing to port.
- **Isolation is the frame theorem.** A dispatch is a function of the instance's memory alone. The frame theorem being proved for
  several instances (step 3 of the HOL4 rewrite) already says a step touches only its own instance; compute needs no host capability.
- **A GPU is a faster backend.** The VM translates the kernel's bytecode into the chosen backend's shader language and runs it there.
  Where the GPU's answer differs from the machine's, the vendor has a bug.

**Fuel.** A dispatch costs its own instruction plus what its invocations use, at most N times the per-invocation fuel, so the
termination theorem still holds and the host's fuel bounds GPU work as it bounds everything else.

**Synchronous in meaning, asynchronous in running.** In the machine, a dispatch is finished when the next instruction runs. The VM may
let the GPU run in the background and block only when the program next reads or writes the output buffer, or calls a host. That keeps
the run deterministic without losing the GPU's pipelining.

**Embedded systems.**

| What the device has | What happens |
|---|---|
| No GPU, enough memory | The module is on and runs on the CPU: slow, same answers as a desktop GPU. `max_mem` and fuel bound the work |
| Too little room for the module | The host's VM is built without it and refuses files that declare it, as a build without f64 does today. A program that wants to run there checks which modules it was offered and takes a scalar path |
| A small GPU or DSP | Another translator backend, if someone writes one |

## Drawing

Pixels have to leave the machine, so drawing needs a host: a **display capability**, granted like any other, whose one call presents a
framebuffer region of the instance's memory. The rendering itself is FahrGPU kernels writing that framebuffer: rasterization, sampling
and blending are kernels with the exact rules above, run in compute shaders on a GPU (as Unreal 5 does for most of its geometry) and by
the VM elsewhere. The only platform code left trusted is copying finished pixels to the screen.

A command format for the rendering kernels, language-neutral so that ENOUGH!'s mix of languages in one game, through the web runtime, all
speak it, is a library over FahrGPU, not part of the machine. Buffers are the instance's own memory, shared with the backend, not copied.

## The backend chooser

The ANGLE approach: at start the VM probes the platform and picks the fastest backend that conforms, falling back in order. The choice
changes speed, never the result.

| Platform | Backends, fastest first |
|---|---|
| macOS, iOS | Metal |
| Windows | D3D12, Vulkan, then D3D11 |
| Linux, Android | Vulkan, then OpenGL ES 3.1 compute |
| Web | WebGPU, then WebGL 2 with the kernels in fragment shaders |
| Every platform, last | FahrGPU on the CPU, in the VM |
| MS-DOS, Plan 9, TempleOS, most embedded | FahrGPU on the CPU, to a VESA framebuffer, `/dev/draw`, TempleOS's screen or the device's display |

**The shaders are generated, not written.** One translator takes kernel bytecode to MSL, HLSL, SPIR-V, WGSL and GLSL, so the backends
differ only in spelling. It is ours, and the thing to prove after the module itself: that what it emits computes what the machine says
the kernel computes, given a shader compiler that does what its language's specification says.

## What is proved, and what is someone else's

| Claim | Who answers for it |
|---|---|
| What a dispatch and every kernel instruction mean | The machine's definition, in HOL |
| A program cannot reach outside its memory or grant through FahrGPU or the display | Proved: the module's slice check and the VM's frame theorem |
| The VM's CPU path computes the definition | Proved, as the rest of the VM |
| The translator's shaders compute the definition | Proved, given the shader language's own specification |
| The shader compiler, driver and GPU do what their specifications say | The vendor |
| The platform's pixel copy | A few trusted lines per port |

We still test the vendors' side, because a bug is ours to notice even when it is theirs to fix: a conformance suite of kernels and
frames run against the CPU path on every backend and GPU we can reach, and an optional audit mode that reruns a sample of dispatches on
the CPU and compares hashes, so a driver bug is a reported mismatch and not silent drift.

## Order

1. The definition: the dispatch instruction, the kernel subset, the slice rule, fuel, the float subset. Small, and it settles the rest.
2. FahrGPU in the machine and the Pancake VM, on the CPU, proved: every platform can compute, slowly.
3. The display capability and its pixel copy on each platform, and rendering kernels as a library: every platform draws, slowly.
4. The translator and the first GPU backend, WebGPU, which covers the Web and, through wgpu or Dawn, the three desktops at once.
5. The native backends and the chooser: Metal, D3D12, Vulkan, then the older fallbacks.

## Open

- **The rendering library's command set** waits for what ENOUGH! needs. It should start from the smallest set that covers 2D and
  stylized 3D, and grow.
- **The slice rule may be too strict** for some kernels: reductions and scatters want shared writes. Atomic integer adds, defined so
  that their order cannot be seen, are the likely first extension.
- **How far floats go.** The strict subset is exact on every GPU that is correct to IEEE; some older or mobile GPUs flush subnormals or
  are not correctly rounded in division and square root, and need emulation there, which is slow. Measure on real cards first.
- **Sharing the instance's memory with a GPU** has to keep the VM's isolation; [host-data.md](host-data.md) and
  [fahr-memory.md](fahr-memory.md) are where that is decided.
- **SIMD on the CPU** ([simd-and-threads.md](simd-and-threads.md)) speeds up FahrGPU's CPU path, which matters most where there is no GPU.
