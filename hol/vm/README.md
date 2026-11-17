# The VM in Pancake

The implementation of [the machine](../machineScript.sml), written in Pancake and proved, step by step, to do what `step` says. Compiled
by CakeML's verified compiler, it replaces `src/nf_vm.c`. The approach was tried first in [`../trial`](../trial/README.md).

## Layout

A running instance lives in Pancake memory; the only local is `k`, the address of a control block:

| What | Where |
|---|---|
| pc, fuel, status, the halt value | words at `k`, `k + 8`, `k + 16`, `k + 24` |
| where the rest is, and its sizes | words at `k + 32` to `k + 72`: `r`, `m`, `mem_size`, `c`, `code_len`, the modules |
| The 16 registers | 16 words from address `r` |
| The instance's memory | `mem_size` bytes from address `m`, read and written with `ld8` and `st8` |
| The code | `8 * code_len` bytes from address `c` |

A byte of the instance's memory at address `k` is the byte Pancake's `mem_load_byte` gives at `m + k`. Nothing else is assumed about how
Pancake stores words, so the proofs hold whatever its byte order. `rep` and `layout` in [`vmStepScript.sml`](vmStepScript.sml) say this
exactly, and are the definitions to read first when judging these proofs.

## What is proved

**`vm_run_implements_run`** in [`vmStepAllScript.sml`](vmStepAllScript.sml): from Pancake memory representing a running machine, with
enough clock, `vm_run` returns the status of the machine `run` stops in, and leaves memory representing that machine and the world as
`run` leaves it, for every program, with the machine's float functions those of [`floatSpec`](../floatSpecScript.sml) (`ieee_ops`:
IEEE 754 binary64 and binary32, round to nearest even, one canonical NaN). No cheat, oracle or axiom.

It is built from one theorem per case, each the loop body against `step`:

| Theory | What it proves |
|---|---|
| [`vmStep`](vmStepScript.sml) | The stopped machine, no fuel, and a pc outside the code |
| `vmOpT0` to `vmOpT108` | Each of the 53 opcodes, every trap included, and bytes 0 and 103 |
| `vmOpIll8` to `vmOpIll109` | The six ranges of bytes no instruction has, which trap as illegal |
| [`vmStepAll`](vmStepAllScript.sml) | `vm_step_correct`: every byte is one of those cases (`byte_split`, checked for all 256), so one step is always right |
| [`vmLoop`](vmLoopScript.sml) | `vm_run_correct`: from correct steps, the loop is right, by induction on `run` |

Below them, [`helpersScript.sml`](helpersScript.sml), [`funsScript.sml`](funsScript.sml) and [`callsScript.sml`](callsScript.sml) prove
each function of `vm.pnk` from exactly the locals a call gives it, and [`arithScript.sml`](arithScript.sml) the arithmetic about words
alone: `mulhu` through four 32-bit products, checked arithmetic through HOL's overflow theorems, `cmul` through 128-bit words, signed and
unsigned division through the shift-and-subtract loop.

Floats are software, in [`float.pnk`](float.pnk). [`floatOpsScript.sml`](../floatOpsScript.sml) gives each routine a mirror on words
and proves it equal to `ieee_ops` (or, for comparison and float-to-int, to the machine's own definitions);
[`floatPanScript.sml`](floatPanScript.sml) proves each Pancake body computes its mirror, the division and square-root loops by
induction; [`vmFloatCallsScript.sml`](vmFloatCallsScript.sml) proves `fop`, the entry point `vm_step` calls, and `vmOpT96` to
`vmOpT108` join it to `step`.

Tested: [`test/`](test) runs `vm.pnk` on the conformance vectors through a small harness. It agrees with the Rocq machine on all 10,077
vectors it covers; those with host calls, floats or memory above 4 MiB are left out. Eight bugs planted in it: seven were caught, and the
eighth, a carry in the divider, was never needed and is gone.

**The runner and the loader.** `main` in `nfrun.pnk` reads the arguments, the allow list and the file through foreign calls, parses
and loads the file, grants its capabilities and runs it. **`main_correct`** in [`nfrunMainScript.sml`](nfrunMainScript.sml): from any
start with enough memory and clock, main calls `@done` with what `nfrun_out` gives, which is `run` on `loaded_prog` and
`loaded_state` for an accepted, granted file. **`main_safe`** in [`nfrunSafeScript.sml`](nfrunSafeScript.sml) joins that to
`file_safety` in [`endToEndScript.sml`](../endToEndScript.sml): what main reports is a rejection, a refused grant, or the end of a run
that holds only allowed capabilities, never writes outside its memory, has stopped, and, holding no capability, is the same under any host.

## What is not proved yet

- **The compiled code.** The theorems are about Pancake's semantics. They are not yet joined to CakeML's compiler correctness theorem,
  which would carry them to the machine code ([plan](../../docs/design/hol4-compiled-code.md)).
- **Several instances.** Main runs one instance; nothing covers instances side by side. Until both are done, `src/nf_vm.c` is still the
  VM that runs.

## Building

```bash
export HOLDIR=path/to/HOL CAKEMLDIR=path/to/cakeml
$HOLDIR/bin/Holmake -j2
```

About 70 theories, a few hours in all. On a 16 GB machine use `-j2`: memory, not CPU, is the limit. **Holmake does not see
`vm.pnk`:** after editing it, `touch vmProgScript.sml`, or the proofs are checked against the old code.
