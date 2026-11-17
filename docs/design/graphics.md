# Graphics and GPU compute: FahrGPU

**Status: design, 2026-11-17. No code yet.** Comes after the first public Fahr and the HOL4 rewrite's compiler join; the ENOUGH! engine,
designed after that release, is its first large user. Replaces an earlier version of this page that made GPU work a module of the
nanoFahr machine; why it changed is at the end.

## What is wanted

Fahr programs draw, and run their heavy code on the GPU, on every platform OpenDoctrines runs on: Linux, macOS, Windows, the Web, MS-DOS,
Plan 9 and later TempleOS, and on embedded systems where the VM runs. The same program gives the same frame and the same results
everywhere, and it is as fast as the hardware allows, since early Fahr will be slow on the CPU and games will make up for it by moving
work to the GPU.

## Where the proof stops

**We prove our side. Below it is the vendor's.** What a GPU instruction means is a definition in HOL; our code is proved against it; a
GPU, driver or shader compiler that computes something else has a bug, and it is theirs. We do not try to prove a driver.

That puts one demand on the definition: it must leave nothing to the implementation, or a difference would be the specification's fault
and not the vendor's. GPU specifications let shader floats differ by several ULPs, contract `a * b + c` into one rounding, and choose
how to interpolate, filter and blend. So the definition fixes all of it:

| What | Defined as |
|---|---|
| Integers, `i32` and `u32` | Wrapping; division by zero and the signed overflow case give defined results |
| Floats, `f32` | IEEE 754 binary32, round to nearest even, subnormals kept, one canonical NaN, **no contraction**, and only the operations IEEE requires to be correctly rounded: add, subtract, multiply, divide, square root, conversions. `sin`, `exp` and the like are library code over those |
| Rasterization, interpolation, filtering, blending | Library code over the above, with every rounding written out, so nothing is left to fixed-function hardware |

A backend that cannot meet a row natively emulates it.

## Two machines

FahrGPU is **a second machine**, not part of nanoFahr. A Fahr program is a nanoFahr program on the CPU that may hold a capability for a
FahrGPU instance; the two talk only through a channel. Each has its own specification, its own implementation, and its own proof, and the
system of the two is specified and proved as one.

```
 nanoFahr instance (CPU)                     FahrGPU instance
 ┌──────────────────────┐    the channel     ┌───────────────────────────┐
 │ registers, memory,   │ ── create, upload, │ buffers, kernels          │──▶ display
 │ capabilities         │    dispatch,  ──▶  │ run on a GPU backend, or  │
 │                      │ ◀── download ───── │ on the CPU by FahrGPU's   │
 └──────────────────────┘                    │ own interpreter           │
                                             └───────────────────────────┘
```

### The machine

FahrGPU's state is a set of **buffers**, each an array of 32-bit words of a size fixed when it is created, and its loaded **kernels**.
Everything about it is chosen to fit a GPU, where nanoFahr is chosen to fit a CPU:

- **32-bit.** Its values are `i32`, `u32` and `f32`, and `f16` later. 64-bit arithmetic is library code, as on real GPUs.
- **Structured.** Control flow is blocks, ifs and loops, as in WebAssembly and SPIR-V, never arbitrary jumps, checked when a kernel is
  loaded. Translating it to a shader language is then close to one construct for one.
- **Total.** Nothing traps. A load outside a buffer gives 0 and a store outside one is dropped; every operation has a defined result;
  every loop has a bound given when the kernel is dispatched. So a dispatch always finishes, needs no fuel, and has no "stopped
  partway" state to reproduce.
- **The GPU's execution model, in the definition.** A dispatch runs a grid of workgroups, each of threads with an index, sharing a
  workgroup memory, with barriers. Writes to a buffer by different threads must be to different words, or atomic; atomics are integer
  add, min, max, and, or, xor, whose final result does not depend on their order, and nothing reads a word another thread of the same
  dispatch writes, except through workgroup memory across a barrier. These rules are checked when the kernel is loaded where they can
  be, and otherwise make the kernel's result undefined only in the sense below.
- **No host.** A kernel calls nothing. Its only way out is a buffer the CPU side downloads, or one the display presents.

**The theorem that makes it a GPU machine: schedule independence.** The definition runs threads in one fixed order. Proved once, in HOL:
for a kernel that keeps the rules above, every interleaving of its threads that respects the barriers gives the same buffers as that
order. A real GPU's schedule is one of those interleavings, so any conformant GPU computes the definition's answer, whatever order it
runs threads in. A kernel that breaks the write rules is refused at load where it can be seen, and where it cannot, the specification
says its result is what the fixed order gives, and the GPU backend is not used for it until its translator can prove the kernel keeps
the rules.

### The channel

The nanoFahr program reaches its FahrGPU instance through one capability and a few operations, as host calls on that capability:

| Operation | Meaning |
|---|---|
| `create n` | A new buffer of `n` words, all zero; returns its handle |
| `upload b, off, a, len` | Copy `len` words from the program's memory at `a` into buffer `b` at `off` |
| `load kernel` | Check a kernel's bytes as above; returns its handle, or why it was refused |
| `dispatch k, grid, buffers, bounds` | Run kernel `k` over the grid, on the buffers named, with the loop bounds given |
| `download b, off, a, len` | Copy words from buffer `b` into the program's memory |
| `present b, w, h` | Show buffer `b` as a `w` by `h` image on the display the capability grants |

**Its meaning is sequential.** Operations take effect in the order the program makes them, and a download gives exactly what the
definition says is in the buffer at that point. The program cannot tell that the implementation queues uploads and dispatches and runs
them on the GPU in the background, blocking only at a download; so it gets the GPU's pipelining and a deterministic run.

**Limits.** Buffers count against a size the host grants with the capability, as `max_mem` limits the instance's memory, and a dispatch's
grid and bounds against another, so the host bounds GPU work as fuel bounds CPU work.

**The channel's proof** is the several-instance proof (step 3 of the HOL4 rewrite) with two kinds of machine: the system's state is the
nanoFahr instance, the FahrGPU instance and the queue between them, and its run is defined by interleaving their steps as above. The
nanoFahr VM's frame theorem says the CPU side touches only its own memory; FahrGPU's matching theorem says a dispatch touches only the
buffers it was given. Non-interference follows as it does for several nanoFahr instances: two programs each with their own FahrGPU
instance cannot affect each other through it.

## Running it

**FahrGPU's own interpreter.** Pancake, proved against FahrGPU's definition as the VM is against `step`, and the fallback everywhere. It
runs a workgroup's threads in SIMD lanes where the CPU has them, so it is faster than interpreting the same work as nanoFahr would be.
It is separate from the nanoFahr VM: a host that has no use for FahrGPU, or no room for it, leaves it out and does not grant the
capability.

**GPU backends,** picked the ANGLE way: at start the host probes the platform and uses the fastest backend that conforms, falling back in
order. The choice changes speed, never the result.

| Platform | Backends, fastest first |
|---|---|
| macOS, iOS | Metal |
| Windows | D3D12, Vulkan, then D3D11 |
| Linux, Android | Vulkan, then OpenGL ES 3.1 compute |
| Web | WebGPU |
| Every platform, last | FahrGPU's interpreter on the CPU |
| MS-DOS, Plan 9, TempleOS, most embedded | FahrGPU's interpreter, presenting to a VESA framebuffer, `/dev/draw`, TempleOS's screen or the device's display |

**One translator, proved to one target.** Kernels are translated to SPIR-V, the most precisely specified of the shader languages, and
that translation is proved: what it emits computes the definition, given SPIR-V's specification. Metal, D3D and WebGPU are reached
through existing cross-compilers (SPIRV-Cross, Naga), which, like the drivers, are below our side of the boundary.

**Drawing** is kernels writing a buffer that `present` shows: rasterization by tiles, sampling and blending, in a rendering library over
FahrGPU, with every rule exact. The library's command format is language-neutral, so that ENOUGH!'s mix of languages in one game, through
the web runtime, all speak it. Frames are presented from GPU buffers and never come back to the CPU.

## What is proved, and what is someone else's

| Claim | Who answers for it |
|---|---|
| What every FahrGPU instruction and channel operation means | The definitions, in HOL |
| Any conformant thread schedule gives the definition's result | Proved: schedule independence |
| A program cannot reach outside its memory, its buffers or its grant through FahrGPU | Proved: the two frame theorems and the channel |
| The nanoFahr side of the channel, and FahrGPU's interpreter, compute the definitions | Proved, in Pancake, as the VM is |
| The SPIR-V translator computes the definition | Proved, given SPIR-V's specification |
| SPIR-V cross-compilers, shader compilers, drivers and GPUs do what their specifications say | Their authors and the vendors |
| The platform's pixel copy and display timing | A few trusted lines per port |

We still test the vendors' side, because a bug is ours to notice even when it is theirs to fix: a conformance suite of kernels and
frames run against FahrGPU's interpreter on every backend and GPU we can reach, and an optional audit mode that reruns a sample of
dispatches on the CPU and compares hashes, so a driver bug is a reported mismatch and not silent drift.

## Order

1. **FahrGPU's definition** in HOL: buffers, the instruction set, the execution model and its rules, totality, the channel. Then
   schedule independence, which is the theorem the design stands on; if it does not go through, the rules change before anything else
   is built.
2. **The interpreter,** in Pancake, proved: every platform can compute on FahrGPU, slowly.
3. **The channel** in the nanoFahr VM and its proof as a two-machine system, after step 3 of the HOL4 rewrite, whose frame theorem and
   `sys_run` it builds on.
4. **`present`** and its pixel copy on each platform, and the rendering library: every platform draws.
5. **The SPIR-V translator** and the first backend, Vulkan, then WebGPU, Metal and D3D12 through the cross-compilers, and the chooser.
6. Compilers to FahrGPU from Fahr and the other languages ENOUGH! will mix.

## Problems still open

- **Proof size.** A second machine is a second specification, interpreter and proof. Being total, structured and without host calls
  or fuel, it should be much smaller than nanoFahr's, but it is a project of its own.
- **Round trips are slow.** Upload, dispatch and download cost latency; the design leans on programs keeping data on the GPU and batching
  dispatches, and on `present` from GPU buffers.
- **The CPU fallback is the same result, not the same speed.** A 1080p frame of real work in an interpreter takes seconds; platforms
  with no GPU need low resolutions, SIMD ([simd-and-threads.md](simd-and-threads.md)) and later a native translator.
- **Exactness gives up fixed-function hardware:** the rasterizer, texture units, transcendental units, tensor and ray-tracing cores. A
  declared fast-but-inexact path to them, for effects nothing reads back, may be wanted later; it would sit outside the guarantees.
- **Denormals and rounding on real GPUs.** Many flush subnormals by default; Vulkan keeps them only with a feature bit. Where a GPU is
  not exact, its backend emulates or is not chosen. Measure on real cards first.
- **Display timing** — vsync, pacing, input latency — is the host's. `present` returns; time reaches the program as host input, as now.
- **No WebGL 2 tier.** It has no compute; kernels in fragment shaders over textures would be slow and hard to keep exact. The Web goes
  from WebGPU straight to the interpreter in WebAssembly.
- **Timing between instances.** Results are isolated; GPU timing shared by several instances is a channel between them, as the CPU's
  timing already is. Non-interference is about values, and says so.

## Why not a module of nanoFahr

The earlier version made a kernel a nanoFahr function run N times by a dispatch instruction. It was simpler to state, but nanoFahr is
the wrong shape for a GPU: 64-bit registers and f64-only floats, where GPUs are 32-bit and WGSL and Metal have no `f64`; arbitrary
jumps, where shaders need structured control flow; traps and fuel that would have to be reproduced exactly from threads running in
parallel; kernels working in the instance's memory, which a GPU would have to copy every dispatch and the interpreter check on every
load and store; and one-slice-per-invocation writes, which do not fit rasterization. A machine of its own avoids each of those by
design, at the cost of being a second machine.
