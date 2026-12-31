<h1><img src="../logo/fahrgpu-mark.svg" alt="" height="32"> Graphics and GPU compute: FahrGPU</h1>

**Status: design, 2026-11-17. Step 1 done: the definition and schedule independence are in [`hol/gpu`](../../hol/gpu/README.md).** Comes after the first public Fahr and the HOL4 rewrite's compiler join; the ENOUGH! engine,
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

### Writing a kernel

A kernel is written in the same style as Fahr and as [the prover](prover.md): braces, `;`, types before names, and `if`, `for`
and calls doing what a programmer expects. This is the text form of the kernel tree in
[`gpuMachineScript.sml`](../../hol/gpu/gpuMachineScript.sml), one construct for one, so what a reader sees is what the machine runs.
In a Fahr program it sits in a `lang fahrgpu` block ([roadmap](../roadmap.md)).

| Written as | In the definition | What it does |
|---|---|---|
| `kernel name(buf f32 src, buf u32 dst, bound n) { ... }` | `kernel` | Buffers are the dispatch's, in order; bounds are its loop bounds |
| `u32 x = e;` and `x = e;` | `Set r e` | A thread's own register, named |
| `f32 v = src[i];` | `Load r (Buf 0) i` | Out of range reads 0 |
| `dst[i] = v;` | `Store (Buf 1) i v` | Out of range does nothing |
| `atomic_add(dst[i], v);`, also `_umin`, `_umax`, `_smin`, `_smax`, `_and`, `_or`, `_xor` | `Atomic op sp i v` | Returns nothing |
| `shared u32 tile[64];` | `kernel.shared` | Workgroup memory, zero at the start of the dispatch |
| `barrier();` | `Barrier` | Waits for the threads of its workgroup that have not finished |
| `if (c) { ... } else { ... }` | `If c s1 s2` | `c` is true when not 0 |
| `for (u32 i = 0; i < n; i++) { ... }` | `Loop r k body` | `n` must be a `bound`: loops end because the dispatch says how often they run |
| `global_id`, `local_id`, `group_id`, `group_size`, `num_groups` | `GlobalId` ... | Which thread this is |
| `+ - * / % & \| ^ << >> == != < <=`, `as f32`, `as i32`, `as u32`, `sqrt` | `Bin`, `Un` | The operations above, exact; a word is `i32`, `u32` or `f32` as each operation reads it |

There is no `while`, no `return`, no call and no pointer. The loader refuses a `barrier()` inside an `if`. `read` and `edit` on a
buffer, as in Fahr, are the compiler's: they let it refuse a kernel that writes a buffer it promised only to read, and the machine
itself sees buffers in order.

**The write rules, shown.** One kernel per rule:

```
// Fine: each thread writes its own word.
kernel scale(buf f32 v, bound n) {
    if (global_id < n) {
        v[global_id] = v[global_id] * 2.0;
    }
}

// Fine: many threads update one word, but with atomic adds, which commute, so the order does not matter.
kernel histogram(buf u32 pixels, buf u32 counts) {
    atomic_add(counts[pixels[global_id] >> 24], 1);
}

// Breaks the rules: every thread stores to word 0, so the result is whichever thread wrote last. Not race-free, and
// the GPU backend is never used for it.
kernel last_one_wins(buf u32 out) {
    out[0] = global_id;
}

// Refused at load: a barrier inside an if, which shader languages leave undefined.
kernel refused(buf u32 out) {
    if (local_id == 0) {
        barrier();
    }
}
```

**The theorem that makes it a GPU machine: schedule independence.** The definition runs threads in one fixed order. Proved once, in HOL:
for a kernel that keeps the rules above, every interleaving of its threads that respects the barriers gives the same buffers as that
order. A real GPU's schedule is one of those interleavings, so any conformant GPU computes the definition's answer, whatever order it
runs threads in. A kernel that breaks the write rules is refused at load where it can be seen, and where it cannot, the specification
says its result is what the fixed order gives, and the GPU backend is not used for it until its translator can prove the kernel keeps
the rules.

Written in the prover's style, the theorem is `dispatch_schedule_independence` in
[`gpuSchedScript.sml`](../../hol/gpu/gpuSchedScript.sml):

```
theorem dispatch_schedule_independence(kernel k, buffers bufs, shape d, schedule sched)
    requires dispatch_ok(k, bufs, d)                    // the write rules hold, and the shape fits
    requires all_finished(run_with(sched, k, bufs, d))  // a GPU's order that ran every thread to the end
    ensures  buffers_after(run_with(sched, k, bufs, d)) == dispatch(k, bufs, d)
```

`dispatch` is the fixed order, so whatever order a GPU picks, it leaves the buffers `dispatch` gives. The same file proves that no
order runs longer than the threads' ranks, and that the fixed order itself always finishes every thread.

**What the proof made precise** (step 1, [`hol/gpu`](../../hol/gpu/README.md)):

- **Atomics return nothing.** An atomic that returned the old value would let a thread see the order atomics ran in. A counter that
  hands out slots is then library code over a prefix sum, not an atomic.
- **"Atomic" means updates that commute, one kind per word.** Two atomic adds to a word commute; an atomic min and an atomic max on the
  same word do not, and are a conflict. In the proof an update is any function of the old word, and the rule is that updates by
  different threads to one word commute; a store is the constant function, so two stores of the same value do not conflict either.
- **Two rules, of different strength.** The interleaving theorem needs only race freedom: in no reachable state can two threads both
  step with conflicting accesses. That allows communication through a buffer across a barrier, since threads on either side of one are
  never both able to step. The design's rule for buffers is stronger, no thread reads a buffer word another thread writes at all,
  because a GPU's workgroup barrier orders only workgroup memory and the interleaving model does not show a weaker memory. Both are
  defined; the design's implies race freedom, which is what schedule independence assumes.
- **Barriers wait only for threads that have not finished.** So nothing deadlocks: when no thread can step, every thread has finished,
  and the fixed order always ends. Shader languages instead make a barrier outside uniform control flow undefined, so the loader
  refuses a barrier inside an `if`; loops are uniform, their bounds being the dispatch's.
- **Integer division follows WGSL** (by zero, and `int_min / -1`, give the dividend; their remainders 0), shifts take the amount
  modulo 32, float to integer truncates and saturates with NaN giving 0, and workgroup memory starts at zero, so translation is one
  instruction for one.
- **The fixed order** is "step the lowest-numbered thread that can step": thread 0 runs to its barrier, then thread 1, and so on, and
  each workgroup finishes before the next starts. That this is so is now proved (step 2), and it is what makes the definition cheap to
  run: an interpreter sweeps, and never searches for the next thread.

### The channel

The nanoFahr program reaches its FahrGPU instance through one capability, and a few operations as host calls on it. In Fahr they
read as calls on the capability. [`gpuChannelScript.sml`](../../hol/gpu/gpuChannelScript.sml) defines six of them; `create_image`,
for [the display level](#how-much-a-program-trusts-the-gpu), is designed but not yet in the definition:

```
host gpu = 6;                                             // the capability, granted before the program starts

buffer b = gpu.create(n);                                 // n words, all zero
buffer i = gpu.create_image(width, height);               // a display buffer, for present only
gpu.upload(b, offset, data);                              // words from the program's memory into b
kernel k = gpu.load(scale);                               // checks the kernel; refused if it breaks a rule it can see
gpu.dispatch(k, groups, 64, [b], [n]);                    // groups workgroups of 64 threads, on [b], with bounds [n]
gpu.download(b, offset, data);                            // words from b into the program's memory
gpu.present(i, width, height);                            // shows a display buffer, one word per pixel
```

**A pixel is one word:** 8-bit sRGB red in the low byte, then green, blue and alpha, the byte order of a web canvas. `present` shows a
frame as opaque: red, green and blue as they are, alpha ignored. A platform whose screen wants another order swaps the bytes in its
pixel copy, so a kernel writes the same words everywhere.

Each call answers with a handle, `ok`, or why it was refused: no such buffer or kernel, no room in the grant, a range outside the
buffer or the program's memory, a kernel the loader rejects, too much work for the grant, or a shape that does not fit. A refused
call changes nothing. In Fahr that is a `match`:

```
match (gpu.load(scale)) {
    kernel k  => { gpu.dispatch(k, groups, 64, [b], [n]); }
    refused r => { print("kernel refused\n"); }
}
```

**Its meaning is sequential.** Operations take effect in the order the program makes them, and a download gives exactly what the
definition says is in the buffer at that point. The program cannot tell that the implementation queues uploads and dispatches and runs
them on the GPU in the background, blocking only at a download; so it gets the GPU's pipelining and a deterministic run.

**Limits.** The host grants with the capability a limit for each thing the GPU holds, each checked on its own, as `max_mem` limits the
instance's memory: the words of all buffers, how many buffers and how many kernels, the cells of the loaded kernels' trees, and the cells
of one dispatch's working space (every thread's registers and frames, and the workgroup memory). A dispatch's grid and bounds
count against one more, the work, so the host bounds GPU work as fuel bounds CPU work. Going over any of them is refused, so a finite
host can hold every GPU state a program reaches.

**The channel's proof** is the several-instance proof (step 3 of the HOL4 rewrite) with two kinds of machine: the system's state is the
nanoFahr instance, the FahrGPU instance and the queue between them, and its run is defined by interleaving their steps as above. The
nanoFahr VM's frame theorem says the CPU side touches only its own memory; FahrGPU's matching theorem says a dispatch touches only the
buffers it was given. Non-interference follows as it does for several nanoFahr instances: two programs each with their own FahrGPU
instance cannot affect each other through it.

## Examples, both machines

Each example is the two halves of one program: the kernel, which runs on FahrGPU, and the Fahr code around it, which runs on
nanoFahr and drives FahrGPU through the channel. The syntax is illustrative until Fahr's is settled; the constructs are the
definition's.

### Adding up a large array

The kernel adds the numbers of each workgroup in its workgroup memory and writes one partial sum per workgroup. The CPU adds the
partial sums.

```
lang fahrgpu {
    // One partial sum per workgroup of 256 threads. steps is log2(256) = 8, passed as a bound.
    kernel partial_sums(read buf u32 values, edit buf u32 sums, bound steps) {
        shared u32 tile[256];
        // u32 adds wrap, so the sums are exact while every value is below 2^24.
        tile[local_id] = values[global_id];        // out of range reads 0, so a short last group is fine
        barrier();
        for (u32 i = 0; i < steps; i++) {
            u32 stride = group_size >> (i + 1);
            if (local_id < stride) {
                tile[local_id] = tile[local_id] + tile[local_id + stride];
            }
            barrier();                              // outside the if: every thread of the group reaches it
        }
        if (local_id == 0) {
            sums[group_id] = tile[0];               // one word per workgroup: no two threads write the same word
        }
    }
}
```

Why it keeps the rules: between two barriers, thread `t` writes only `tile[t]`, and reads `tile[t + stride]` only from a thread that
is idle in that pass. Only thread 0 of each group writes `sums`, each to its own word.

```
host gpu = 6;
@G ((N + 255) / 256)                                // workgroups

u64 total(read u32[N] data) {
    buffer values = gpu.create(N);
    buffer sums = gpu.create(G);
    gpu.upload(values, 0, data);
    kernel k = gpu.load(partial_sums);
    gpu.dispatch(k, G, 256, [values, sums], [8]);

    u32[G] partial = 0;
    gpu.download(sums, 0, partial);                 // waits for the dispatch, then copies
    u64 t = 0;
    for (i64 g = 0; g < G; g++) {
        t = t + partial[g] as u64;
    }
    ret t;
}
```

Note what is not here: no fence, no event and no "wait for the GPU". The channel's meaning is sequential, so `download` sees the
dispatch before it, and the queue that makes it fast is invisible to the program.

### Drawing a gradient

The kernel fills an image, one thread per pixel. The CPU presents it. The frame never comes back to the CPU.

```
lang fahrgpu {
    // One word per pixel: 8 bits each of red, green, blue and alpha, red in the low byte.
    kernel gradient(edit buf u32 image, bound width, bound height) {
        u32 x = global_id % width;
        u32 y = global_id / width;
        if (y < height) {
            u32 red = x * 255 / width;
            u32 green = y * 255 / height;
            image[global_id] = red | (green << 8) | (128 << 16) | (255 << 24);
        }
    }
}
```

```
host gpu = 6;

void draw() {
    buffer image = gpu.create_image(W, H);         // a display buffer: shown, never downloaded
    kernel k = gpu.load(gradient);
    gpu.dispatch(k, (W * H + 63) / 64, 64, [image], [W, H]);
    gpu.present(image, W, H);
}
```

`width` and `height` are bounds although no loop uses them: bounds are how a dispatch passes numbers to a kernel. The result is the
same image on Metal, Vulkan, WebGPU and the interpreter on MS-DOS, since every operation in it is exact.

### What a reader can prove about them

In the prover's style, the claims these examples rest on read as contracts:

```
theorem total_is_the_sum(u32[N] data)
    requires forall num i where i < N: data[i] < 2^24     // so no partial sum wraps
    ensures  total(data) == sum(data)
{
    have partial[g] == sum(data[256 * g .. 256 * g + 256])    by partial_sums, dispatch_schedule_independence;
    ...
}

theorem gradient_is_the_same_everywhere(backend a, backend b)
    requires conformant(a) and conformant(b)
    ensures  frame(a, draw) == frame(b, draw)
{
    dispatch_schedule_independence(gradient, ...);   // both give dispatch's buffers
}
```

The second needs no reasoning about colours at all: it follows from schedule independence and exact arithmetic, which is the point of
the design.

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
| Windows | D3D12, then Vulkan |
| Linux, Android | Vulkan, then OpenGL ES 3.1 compute |
| Web | WebGPU |
| Every platform, last | FahrGPU's interpreter on the CPU |
| MS-DOS, Plan 9, TempleOS, most embedded | FahrGPU's interpreter, presenting to a VESA framebuffer, `/dev/draw`, TempleOS's screen or the device's display |

macOS has no Vulkan fallback through MoltenVK: where Metal is not used, the interpreter is. D3D11 is not a backend for now.

**How the host runs a dispatch** ([`hol/gpu/host`](../../hol/gpu/host)):

- **The level.** A host that has a backend, and a device that passes its self-test, grants the compute level; with neither, the
  proved level, where every dispatch runs on the interpreter. The display level waits for `create_image` in the definition. The
  level is not in the channel's definition, whose rules hold at every level; it only decides where a dispatch runs.
- **The hook.** The channel calls the host twice, after `chan_step`'s own checks: `@fg_load` with a kernel's words when it is
  loaded, and `@fg_dispatch` with the dispatch, its buffers copied once each into bytes the GPU block owns. The host may write only
  those bytes; the channel copies them back into the buffers the dispatch names, or, for a nonzero status, runs the dispatch on the
  interpreter. So whatever the host does, a program reaches only its own buffers.
- **Translation at the first dispatch.** A kernel's code depends on how many buffers a dispatch binds, so the host translates at the
  first dispatch, with fgtr, the proved lowering and printer compiled with CakeML, and keeps the code for the next.
- **The self-test** is a fixed suite of about fifty dispatches, every float operation on edge values and every atomic contended
  in both memory spaces among them, with the
  definition's results built in. It runs in seconds. A device that fails it does not use that backend until its driver or OS, the
  host or the translator changes, and the interpreter takes over.
- **Verdicts** are kept in the user's cache folder (`~/Library/Caches`, `$XDG_CACHE_HOME`, `%LOCALAPPDATA%`), keyed by the device,
  its driver or OS version, and the host's and the translator's versions.

**Each target is translated to directly, and proved.** SPIR-V, Metal's MSL, WebGPU's WGSL and D3D12's HLSL each have a translation of
their own, proved to compute the definition given the target's specification, so no cross-compiler (SPIRV-Cross, Naga) sits between.
What the targets have in common is proved once:

| Step | What it is | Proved |
|---|---|---|
| **The standard** (`gpuBackend`) | What every backend owes, with nothing of any platform in it: each thread does the reads, updates and barriers of FahrGPU's thread, in order. Schedule independence then gives every finished interleaving `dispatch`'s buffers | Once |
| **The lowering** (`gpuLower`) | From FahrGPU to an IR in which what the shader languages leave undefined is undefined. It writes out the guards below | Once |
| **The prologue** (`gpuPrologue`) | Workgroup memory holds anything at the start. Zeroing it and a barrier make that as good as zeroed memory | Once |
| **A target** (`gpuMsl`, `gpuSpirv`, `gpuTree`) | A model of the subset of the language that is emitted, and the translation from the IR to it | For each |

For each target the theorem is the same: whatever the workgroup memory holds at the start, no thread reaches a step the language
leaves undefined, and a finished dispatch leaves the buffers `dispatch` gives. WGSL and HLSL are one model, `gpuTree`, printed two
ways, since the structured code emitted means the same in both. SPIR-V is proved down to the words of the binary: what the encoder
writes decodes to the module the proof is about. MSL, WGSL and HLSL are printed as text, and the printers are read, not proved.

**Floats are integer code, except where SPIR-V and HLSL promise the result.** The lowering writes each float operation out on 32-bit integers
(`gpuSoft`), proved to give binary32's bits, so what a GPU does to floats cannot reach a result and no kernel is refused for its
floats. For SPIR-V and HLSL, addition, subtraction and multiplication use the GPU's own instruction when the operands' exponents keep
the result normal, and the integer code otherwise; the [next section](#what-exactness-costs-on-a-gpu) has why only there, and what
each costs.

**Drawing** is kernels writing a buffer that `present` shows: rasterization by tiles, sampling and blending, in a rendering library over
FahrGPU, with every rule exact. The library's command format is language-neutral, so that ENOUGH!'s mix of languages in one game, through
the web runtime, all speak it. Frames are presented from GPU buffers and never come back to the CPU.

## What exactness costs on a GPU

FahrGPU gives the same bits everywhere, and GPU APIs do not promise that. The SPIR-V and WGSL specifications allow division to be
2.5 ULP off and square root to be approximate, let subnormals be flushed to zero, let `a * b + c` be fused into one rounding, and leave
some integer cases undefined. So the translator writes out what the hardware does not guarantee. Each row is a cost a kernel pays on
a GPU and not in the definition. For the float rows, the column says what using the hardware's floats would take; outside SPIR-V's, HLSL's
and MSL's addition, subtraction and multiplication they are integer code instead:

| What FahrGPU defines | What a GPU may do instead | What the translator emits | Cost |
|---|---|---|---|
| `a * b + c` rounds twice | Fuse it into one rounding | Every float operation marked so that it is not fused: `NoContraction` in SPIR-V, `precise` in HLSL, fast math off in MSL. WGSL has no such mark | Small: the fused instruction is lost |
| Division and square root correctly rounded | Up to 2.5 ULP off, or approximate | The hardware result corrected by one step of exact arithmetic, or the operation in software on integers, as `float.pnk` does | The largest: several to tens of instructions per `/` and `sqrt` |
| Subnormals kept | Flush them to zero | The feature bit that keeps them (Vulkan's `shaderDenormPreserveFloat32`, D3D12's shader model 6.2 mode) where the device has it; otherwise those operations emulated | None with the bit; large without it |
| One canonical NaN | Any NaN, with any payload | A check after float operations whose bits can be seen: a store, a conversion, a bit operation. Not after every operation, since a comparison cannot tell NaNs apart | A compare and a select per visible result |
| A load outside a buffer reads 0, a store outside does nothing | Undefined, or whatever robust buffer access gives, which is not always 0 | A bounds check on every buffer and workgroup access the translator cannot prove in range | A compare and a select per access, often removed by proof |
| Division by zero and `int_min / -1` give the dividend | Undefined in SPIR-V | A guard on each integer division | A compare and a select |
| Shifts take the amount modulo 32 | Undefined for 32 or more | The amount masked with `& 31` | One instruction |
| Float to integer truncates and saturates, NaN gives 0 | Undefined when out of range | A clamp before the conversion | A few instructions |

The integer rows are a compare or a mask, cheap on a GPU, whose cost is memory and not arithmetic. The floats are the real cost. On an
M1 Pro through Metal, a loop of one or two float operations, 65,536 threads of 10,000 passes each, took this many times as long as the
same loop on the hardware's floats, over two runs:

| Loop | Times as long |
|---|---|
| `a = a + y` | 9 to 10 |
| `a = a * x` | 7 to 10 |
| `a = a * x + y` | 19 to 21 |
| `a = y / (a + y)` | 20 to 32 |
| `a = sqrt(a + y)` | 21 to 30 |

That is 10 to 24 billion operations a second on that GPU: enough for a kernel with some float work in it, not for one that is all
floats. The hardware's loops, with Metal's default fast math, gave other bits
than binary32's in every case but the first.

**The hardware's floats where they are exact.** The SPIR-V backend uses OpFAdd, OpFSub and OpFMul when both operands' exponent fields
are in a range that keeps every result normal (25 to 252 for addition and subtraction, with a nonzero result, and 64 to 189 for
multiplication), and the integer code otherwise. Its model reads the Vulkan specification as promising, with the `RoundingModeRTE`
execution mode and `NoContraction`, the result rounded to nearest even when the operands and the result are normal, and leaves every
other case undefined (`gpuHw`'s `rte`); `gpuHw` proves the ranges keep the instruction inside that promise and equal to the integer
code's result, so `spirv_correct` holds as before. It needs the device's `shaderRoundingModeRTEFloat32`, which every Vulkan driver
tested here has; the host is to use the integer-only module on a device without it. The HLSL backend does the same, each operation
a `precise` float between `asfloat` and `asuint`: Direct3D requires the three within 0.5 ULP, that is rounded to nearest even, and
flushes subnormals, which the ranges keep out, and `precise` forbids fusing. Against the integer code, on this Mac's GPU, for SPIR-V:

| Loop | KosmicKrisp | MoltenVK |
|---|---|---|
| `a = a + y` | 4 to 5 times faster | 2 times faster |
| `a = a * x` | 5 times faster | 2 times faster |
| `a = a * x + y` | 7 times faster | 2 times faster |
| `a = y / (a + y)`, `a = sqrt(a + y)` | 1.2 to 1.3 times faster | 1.2 times faster |

Division and square root stay integer code, so only their addition gains. Operands outside the ranges cost what the integer code
does. A prototype on Metal (fast and fused math off, `precise::sqrt`) gave the same bits for all five operations.

The MSL backend does the same with `fadd`, `fsub` and `fmul`, each a float operation between `as_type` reinterpretations, under
`#pragma METAL fp math_mode(safe)` and `#pragma METAL fp contract(off)`. MSL promises the three correctly rounded, but to nearest even
or toward zero at the device's choice, with no way to ask which (MSL 4.1, 8.2), so gpuMsl's model reads them as rounded to nearest
even, and the host uses them only on a device whose rounding probe finds it, the integer code elsewhere
([gpu-testing.md](gpu-testing.md#what-has-run)). Against the integer code, both printed by HOL, on this Mac's
GPU (Apple M1 Pro) through Metal, two runs of 5,000 iterations in 32,768 threads:

| Loop | Through Metal |
|---|---|
| `a = a + y` | 2.3 to 3.6 times faster |
| `a = a * x` | 4.3 to 5.5 times faster |
| `a = a * x + y` | 3.7 to 4.7 times faster |
| `a = y / (a + y)`, `a = sqrt(a + y)` | 1.2 to 1.3 times faster |

`test/float_bench.py` runs these loops. WGSL stays integer code, because its specification promises less:

| Target | Add, subtract, multiply | Divide, square root |
|---|---|---|
| SPIR-V for Vulkan | **Used:** nearest even with `RoundingModeRTE`, which a device may lack, and `NoContraction` against fusing | Not exact: 2.5 ULP for division |
| HLSL on D3D | **Used:** nearest even, in the D3D11.3 functional specification (3.1), with subnormals flushed, and `precise` against fusing | Not exact |
| WGSL | Rounded up or down, and an implementation may fuse, with no way to forbid it (WGSL 15.7) | Not exact |
| MSL | **Used:** correctly rounded, to nearest even or toward zero at the device's choice (MSL 4.1, 8.2), so only where a probe finds nearest even; `math_mode(safe)` and `fp contract(off)` against fusing | Correctly rounded with fast math off, in the same rounding mode |

The exactness is not optional: a backend that skipped any row
would give a different frame on a different card, which is what the design exists to rule out.

## How much a program trusts the GPU

Our side is proved, but a GPU is the vendor's. Whether a given card, with a given driver, computes FahrGPU's definition for every
kernel cannot be proved here, and testing only samples it. So the design does not rely on it where it matters. **The host grants
the FahrGPU capability at one of three levels, and the program and its trust report can see which:**

| Level | What runs on a GPU | What a wrong card can cause | What it rests on |
|---|---|---|---|
| **Proved** | Nothing: every dispatch runs on FahrGPU's interpreter, on the CPU | Nothing | Our proofs, and the CPU, as the rest of nanoFahr does |
| **Display** | Dispatches that write only display buffers | A wrong pixel on screen. Nothing reaches the program's state | The vendor, for pixels only |
| **Compute** | Every dispatch the backend can run | Wrong values in the program's memory | The vendor, for every result downloaded |

**Isolation does not depend on the level.** At every level a kernel writes only its own buffers, and the program reaches them only
through the channel, so a wrong card cannot make a program reach outside its memory, its buffers or its grant. That is our side's
theorem, whatever the GPU does. A driver's own memory-safety bugs are below the line, as the OS's are for the CPU.

**What makes display safe is a flow rule, checked by the channel.** A buffer is created as a data buffer, `gpu.create(n)`, or as a
display buffer, `gpu.create_image(w, h)`. At the display level:

- `present` shows a display buffer, and `download` refuses one. Nothing a GPU wrote into it ever returns to the program.
- A kernel that reads a display buffer may write only display buffers, so a value from the GPU cannot be laundered into a data
  buffer by a second kernel.
- A dispatch that writes only display buffers runs on the GPU. Any other dispatch runs on the interpreter, so every data buffer, and
  so every `download`, holds exactly what the definition says.

The theorem this needs is the same shape as `run_host_independent`: **a program's own state does not depend on what is in its display
buffers.** It is stated over the channel's definition, so it holds whatever the GPU wrote there, and it belongs to step 3.

**A game, for example,** runs at the display level: its frames are drawn by kernels on the GPU at full speed, while its logic, physics
and saved files come only from the proved path. A program that downloads GPU results asks for the compute level, and its trust
report names the vendor's driver and GPU as something it rests on, as [prover.md](prover.md) has every result say what it rests on.

**The cost:** computing at the proved or display level runs at the interpreter's speed. For large jobs that is slow, but it is
exact and it can be relied on. Hiding the vendor's part behind "it was tested" is the alternative this design refuses.

## Testing across APIs and cards

[gpu-testing.md](gpu-testing.md) is the plan: the suite, where it runs with only this Mac, and what each place needs.

Our side is proved and not tested per platform: each translation computes the definition, given its language's specification. What is
tested is everything below that line, where bugs are the vendors' but ours to notice. Testing can only sample it, which is why the
[levels above](#how-much-a-program-trusts-the-gpu) keep a program's state off the GPU unless it asks.

**Each backend, yes. Each version, no.** A backend is FahrGPU's host code for one API: Vulkan, Metal, D3D12, D3D11, OpenGL ES 3.1
compute and WebGPU, as in the table above. Each has its own buffer, dispatch and present code, and its own shader language, so each is
tested. Versions are not: every backend names one minimum version and the
features it needs, and the host probes for them at start. A device or driver that lacks one is not used for that backend, so there is
no matrix of versions to test, only "has what we need" or "falls back".

**Every device tests itself.** Nobody can emulate a vendor's card: the bugs are in its closed driver, its shader compiler and its
hardware, and no public emulator reproduces them. So the device that runs the program is the one that is tested:

- **A self-test on first use.** The first time a device uses a GPU backend, and again after a driver update, the host runs a short
  conformance suite on it and compares every result, bit for bit, with the definition's. It takes seconds and needs no network. A
  backend that disagrees is not used on that device, which falls back to the next backend or the interpreter.
- **Audit mode.** Later dispatches are rerun on the CPU at a sampled rate, and their buffers' hashes compared, so a bug the self-test
  missed is a reported mismatch, not silent drift. A mismatch takes that backend off the device, as the self-test does.

Both are sampling, not proof. At the compute level they lower the chance of a wrong result, and the trust report still names the
vendor. At the display level they keep wrong pixels rare. They are never what a program's state rests on.

**What can be tested without owning other cards:**

| Where | What it covers | Cost |
|---|---|---|
| This Mac's GPU, through Metal, Vulkan through MoltenVK, and WebGPU in Safari and Chrome | Apple's GPU, through three backends | Free |
| SwiftShader and lavapipe, Vulkan in software, on macOS or Linux | The Vulkan backend and the translator's output, end to end, on a second Vulkan independent of Apple's | Free |
| WARP, Microsoft's software D3D12, on a Windows machine or a free GitHub Actions Windows runner | The D3D12 backend's code path | Free for public repositories |
| A public WebGPU test page, opened in any browser | Whatever GPU the visitor has, phones included: Qualcomm and Arm through Chrome on Android, NVIDIA, AMD and Intel on desktops | Free; results are reported only if the visitor agrees |
| Firebase Test Lab's free tier | A few real Android phones a day, so Qualcomm's and Arm's GPUs | Free within its daily quota |
| Free notebook GPUs, Google Colab and Kaggle | An NVIDIA card. Kaggle's T4 runs Vulkan with NVIDIA's driver taken from its installer (gpu-testing.md) | Free within their quotas |

The software GPUs test our code, not any vendor's. The WebGPU page and Firebase reach real other vendors without a host to run. Until
one of them runs on an NVIDIA or AMD card, how often those fall back, and so how fast FahrGPU really is on them, stays unmeasured.
Correctness does not wait on it.

## What is proved, and what is someone else's

| Claim | Who answers for it |
|---|---|
| What every FahrGPU instruction and channel operation means | The definitions, in HOL |
| Any conformant thread schedule gives the definition's result | Proved: schedule independence |
| A program cannot reach outside its memory, its buffers or its grant through FahrGPU | Proved: the two frame theorems and the channel |
| The nanoFahr side of the channel, and FahrGPU's interpreter, compute the definitions | Proved, in Pancake, as the VM is |
| The translations to SPIR-V, MSL, WGSL and HLSL compute the definition | Proved, floats included, given each language's specification as its model reads it |
| The MSL, WGSL and HLSL printers write the program the proof is about | Read and tested. SPIR-V's encoder is proved |
| For dispatches that keep the rules, a language's memory model gives the results of interleavings | Assumed, from each specification |
| A Metal device rounds float addition, subtraction and multiplication to nearest even; a Vulkan device has `shaderRoundingModeRTEFloat32` when it says so | The device, as the host measures it: Metal's rounding probe (the MSL specification also allows rounding toward zero), Vulkan's feature report. A device without it gets integer-only floats |
| Shader compilers, drivers and GPUs do what their specifications say, on FahrGPU's kernels | Their authors and the vendors. Conformance (Khronos's CTS, cited per driver and GPU in [gpu-testing.md](gpu-testing.md#conformance-for-v1)) is evidence a driver implements its specification, not that it runs our kernels rightly: conformant drivers have computed them wrongly. A device uses a native backend only after its self-test passes, and otherwise runs the proved interpreter |
| A program's own state does not depend on its display buffers | To prove, with the channel (step 3) |
| The host's dispatch code (binding, fences and copies around a dispatch) and the platform's pixel copy and display timing | Trusted host code, a few lines per port |

We still test the vendors' side, because a bug is ours to notice even when it is theirs to fix, as
[Testing across APIs and cards](#testing-across-apis-and-cards) describes.

## Order

1. **FahrGPU's definition** in HOL: buffers, the instruction set, the execution model and its rules, totality, the channel. Then
   schedule independence, which is the theorem the design stands on; if it does not go through, the rules change before anything else
   is built. **Done** ([`hol/gpu`](../../hol/gpu/README.md)): it went through without weakening the rules, with the precisions above.
2. **The interpreter,** in Pancake, proved: every platform can compute on FahrGPU, slowly. **Done**
   ([`hol/gpu/interp`](../../hol/gpu/interp/README.md)): its schedule is proved to be the fixed order
   ([`gpuSweep`](../../hol/gpu/README.md)): workgroup by workgroup, a sweep over the threads in order, each passing its barrier and
   running alone to the next, for every dispatch, racy ones included. The interpreter runs that schedule and is proved to compute
   FahrGPU's `dispatch` (`interp_dispatch`), with every value operation proved too, the floats as binary32 in software on 64-bit
   words, proved against `machine_ieee`. The loader builds the tree from a kernel's words, refusing any that are not one kernel the
   format allows, and lays out the dispatch, each thread's registers and frame stack sized from the kernel (the highest register
   named, and the nesting depth), so the format needs no new fields; that composed with the interpreter is proved too
   (`loaded_dispatch`), given the buffer table, the bounds and the buffers apart from the rest, which the channel writes. It agrees
   with the definition, run in Python, on 15,000 random kernels and 15,000 more through the loader, and its floats with numpy's
   binary32.
3. **The channel** in the nanoFahr VM, with the three trust levels and display buffers, and its proof as a two-machine system, after step 3 of the HOL4 rewrite, whose frame theorem and
   `sys_run` it builds on.
4. **`present`** and its pixel copy on each platform, and the rendering library: every platform draws.
5. **The GPU backends.** The translations to SPIR-V, MSL, WGSL and HLSL are **done and proved**, floats included
   ([`hol/gpu/backend`](../../hol/gpu/backend)), and run on the drivers in [gpu-testing.md](gpu-testing.md). SPIR-V, HLSL and
   MSL use the hardware's addition, subtraction and multiplication where they are exact, MSL only where a device's rounding probe
   finds nearest even. The host code for Metal, Vulkan and D3D12, the chooser, the self-test and the host's side of the channel's
   calls are written ([`hol/gpu/host`](../../hol/gpu/host)) and run every kernel set through each. Left: fgtr built, the
   channel's side of the calls, the WebGPU host in the web runtime, and OpenGL ES.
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
