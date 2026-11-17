# Graphics and GPU compute

**Status: design, 2026-11-17. No code yet.** Comes after the first public Fahr and the HOL4 rewrite's compiler join; the ENOUGH! engine,
designed after that release, is its first large user.

## What is wanted

Fahr programs draw, and run their heavy code on the GPU, on every platform OpenDoctrines runs on: Linux, macOS, Windows, the Web, MS-DOS,
Plan 9 and later TempleOS. The same program gives the same frame everywhere, and it is as fast as the hardware allows, since early Fahr
will be slow on the CPU and games will make up for it by moving work to the GPU.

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

## The layer

```
Fahr program ──commands──▶ validator (Pancake, proved) ──▶ backend chooser ──▶ one of the backends
     │                                                                           │
  its own memory, the capability it was granted                          the frame / the results
```

**Commands, not calls.** A program writes a command buffer in its own memory, a byte format, and hands it over with one host call on a
graphics capability, as `hostio` hands over bytes. The format is language-neutral, so that ENOUGH!'s mix of languages in one game, through
the web runtime, all speak it. Buffers it renders from or computes on are its own memory regions, shared with the host, not copied.

**The validator** is Pancake, proved like the VM: every index, size, buffer reference and shader it is given is within what the program
owns and was granted. **This is the isolation proof:** whatever the backend does, it never receives an access a program was not entitled
to. WebGPU's validation is the model.

**The backend chooser**, the ANGLE approach: at start it probes the platform and picks the fastest backend that conforms, falling back in
order. The choice changes speed, never the result.

| Platform | Backends, fastest first |
|---|---|
| macOS, iOS | Metal |
| Windows | D3D12, Vulkan, then D3D11 |
| Linux, Android | Vulkan, then OpenGL ES 3.1 compute |
| Web | WebGPU, then WebGL 2 with the raster in fragment shaders, then the reference renderer in WebAssembly |
| MS-DOS | The reference renderer to a VESA framebuffer |
| Plan 9 | The reference renderer to `/dev/draw` |
| TempleOS | The reference renderer to its 640×480 screen |
| Anything else | The reference renderer to whatever pixel copy the host offers |

**The shaders are generated, not written.** Each backend's code (MSL, HLSL, SPIR-V, WGSL, GLSL) is produced by one translator from the
same definition the reference renderer is proved against, so there is one source of meaning and the backends differ only in spelling.
The translator is ours, and is the next thing to prove after the validator: that what it emits computes the definition, given a shader
compiler that does what its language specification says.

## The two halves

**Drawing.** Command lists of triangles, sprites and blits with the exact rules above, rasterized in compute shaders on the GPU (as
Unreal 5 does for most of its geometry) and by the reference renderer elsewhere.

**Compute.** The larger half for speed: a Fahr program hands the GPU kernels over its own buffers, so physics, animation, AI and anything
data-parallel runs there. Kernels are written in a restricted Fahr subset (no pointers outside the buffers given, bounded loops), checked
by the validator and translated like the drawing shaders.

## The reference renderer

Software, in Pancake, proved equal to the definition, exactly as the VM is proved against `step`. It is what makes every platform
possible, it is the fallback when a GPU or driver misbehaves, and it is the oracle the GPU backends are tested against. The only
platform code left trusted is copying finished pixels to the screen.

## What is proved, and what is someone else's

| Claim | Who answers for it |
|---|---|
| What every graphics and compute command means | The definition, in HOL |
| A program cannot reach outside its memory or grant through graphics | Proved: the validator, and the VM's frame theorem |
| The reference renderer computes the definition | Proved |
| The translator's shaders compute the definition | Proved, given the shader language's own specification |
| The shader compiler, driver and GPU do what their specifications say | The vendor |
| The platform's pixel copy | A few trusted lines per port |

We still test the vendors' side, because a bug is ours to notice even when it is theirs to fix: a conformance suite of frames and kernels
run against the reference on every backend and GPU we can reach, and an optional audit mode that re-renders a sample of frames on the
CPU and compares hashes, so a driver bug is a reported mismatch and not silent drift.

## Order

1. The definition: command format, integer raster rules, the float subset. Small, and it settles everything below.
2. The reference renderer and the validator, in Pancake, proved. Reuses the VM's machinery.
3. The graphics capability in the machine and the VM, and its pixel copy on each platform: every platform draws, slowly.
4. The translator and the first GPU backend, WebGPU, which covers the Web and, through wgpu or Dawn, the three desktops at once.
5. The native backends and the chooser: Metal, D3D12, Vulkan, then the older fallbacks.
6. GPU compute kernels.

## Open

- **The command set** waits for what ENOUGH! needs. The definition should start from the smallest set that covers 2D and stylized 3D,
  and grow.
- **How far floats go.** The strict subset is exact on every GPU that is correct to IEEE; some older or mobile GPUs flush subnormals or
  are not correctly rounded in division and square root, and need emulation there, which is slow. Measure on real cards first.
- **Shared memory between the program and the GPU** has to keep the VM's isolation; [host-data.md](host-data.md) and
  [fahr-memory.md](fahr-memory.md) are where that is decided.
- **SIMD on the CPU** ([simd-and-threads.md](simd-and-threads.md)) speeds up the reference renderer, which matters for the platforms
  with no GPU.
