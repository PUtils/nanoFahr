# FahrGPU in HOL4

Step 1 of [graphics.md](../../docs/design/graphics.md): FahrGPU's definition, and schedule independence, the theorem the design stands on.
No cheat, oracle or axiom. Separate from `hol/` and `hol/vm/`: it needs only HOL's `words` and `machine_ieee`.

| File | What it is |
|---|---|
| [`gpuMachineScript.sml`](gpuMachineScript.sml) | **The machine:** the execution model, the values and their exact arithmetic, the kernels, `dispatch`, and the loader's syntactic check |
| [`gpuSchedScript.sml`](gpuSchedScript.sml) | **Schedule independence:** interleavings, the write rules, and the proof |
| [`gpuChannelScript.sml`](gpuChannelScript.sml) | **The channel:** the kernel format and the six operations, as a sequential semantics over a byte memory and the GPU state |

## The machine

**The execution model is generic in what a thread is.** A thread is anything with a `next` saying what it does next: finish, a local
step, read a word, update a word by a function of its old value, or wait at a barrier. Stores are the constant function and atomics
(add, unsigned and signed min and max, and, or, xor) are the others; nothing returns an atomic's old value. A dispatch is n threads in
workgroups of `gs`, a barrier count for each, and a memory of buffer words `G h i` and workgroup words `S g i`. A thread at a barrier may
pass it when every thread of its workgroup has finished, passed it, or waits at it too. The **fixed order**, `fixed_run`, always steps
the lowest-numbered thread that can step, for as many steps as the threads' ranks allow.

**Values** are 32-bit words, read as i32, u32 or f32 by each operation: wrapping integers with WGSL's division and shifts; binary32
through `machine_ieee` with round to nearest even and subnormals, one canonical NaN, no fused multiply-add; float to integer truncating
and saturating.

**Kernels** are structured: `Skip`, `Set`, `Load`, `Store`, `Atomic`, `Barrier`, `Seq`, `If`, and `Loop r k body`, whose bound is the
dispatch's k-th. A thread runs a list of frames; out-of-range loads read 0 and stores do nothing, decided before memory is touched.
`trank` bounds a thread's remaining steps, and `dispatch` runs the fixed order for the sum of the ranks, so it needs no fuel.
`kernel_ok`, which the loader checks, puts barriers only in uniform control flow, as shader languages require.

## What is proved

`gpuSchedScript.sml`, for any `next`:

| Theorem | What it says |
|---|---|
| `enabled_persists`, `tstep_commute` | A thread's step never stops another from stepping, and steps whose accesses do not conflict commute |
| `complete_unique` | Under race freedom, every interleaving that cannot go on from a reachable state ends in the same state |
| `fixed_run_terminal`, `fixed_run_valid` | The fixed order is an interleaving, and with ranked threads it ends |
| `terminal_done` | When no thread can step every thread has finished: barriers never deadlock |
| `schedule_independence` | Together: the fixed order finishes every thread, no interleaving is longer than the ranks, and every interleaving that cannot go on ends in exactly the fixed order's state |
| `schedule_independence_turns` | The same for any list of turns, a thread that cannot step letting its turn pass |
| `rules_race_free` | The design's rules imply race freedom |

For kernels: `kstep_ranked` (every step lowers the rank, whatever a load reads) and `dispatch_schedule_independence`: for a dispatch
that keeps the rules (`dispatch_ok`), every interleaving, and every list of turns after which every thread has finished, leaves exactly
the buffers `dispatch` gives.

**The rules.** `race_free` is what the theorem needs: in no reachable state can two threads both step with conflicting accesses (same
word, not both reads, and not both updates that commute). `rules_hold` is the design's, stronger for buffers: a buffer word one thread
touches anywhere in the dispatch is updated by no other thread, unless both only update it with commuting functions. It is stronger
because a GPU's barrier orders only workgroup memory, which the interleaving model does not show. Both are predicates on runs, since
which words a thread touches can depend on the data.

`gpuChannelScript.sml`:

| Theorem | What it says |
|---|---|
| `chan_step_frame` | No operation changes the instance's memory size or a buffer's size, or removes a buffer or kernel, or takes buffers past the grant; only Download writes the instance's memory, and only inside its range |
| `dec_enc_kernel`, `load_kernel_bytes` | A kernel the loader accepts reads back from its encoding, and LoadKernel of its bytes loads exactly it |

## What is not done

- **`gpuChannelScript.sml` is not yet built in full.** Its definitions and `chan_step_frame` were checked in the REPL; the kernel-format
  round trip (`dec_enc_exp` onwards) was written while the machine was out of memory and has not yet built.

- **Weak memory.** The theorem is about interleavings. That the design's stronger buffer rule makes a kernel's result the same under
  SPIR-V's memory model is argued, not proved; it belongs to the translator's proof (step 5).
- **Checking the rules.** `dispatch_ok` is semantic. Nothing yet decides it from a kernel; a checker or the translator has to prove it.
- **The dispatch frame theorem**, that a dispatch changes only the buffers it names, which the two-machine proof needs.
- **Testing.** The arithmetic has been evaluated on a few values, not run against a conformance suite.

## Building

```bash
export HOLDIR=path/to/HOL
$HOLDIR/bin/Holmake -j1
```
