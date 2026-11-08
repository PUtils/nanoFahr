# The VM in Pancake

The implementation of [the machine](../machineScript.sml), written in Pancake and proved, step by step, to do what `step` says. Compiled
by CakeML's verified compiler, it replaces `src/nf_vm.c`. The approach was tried first in [`../trial`](../trial/README.md).

## Layout

A running instance lives in Pancake memory and locals:

| What | Where |
|---|---|
| The 16 registers | 16 words from address `r` |
| The instance's memory | `mem_size` bytes from address `m`, read and written with `ld8` and `st8` |
| The code | `8 * code_len` bytes from address `c` |
| The granted capabilities | a sorted list of 32-bit words from address `caps` |
| pc, fuel, status, the halt value | locals of the main loop |

A byte of the instance's memory at address `k` is the byte Pancake's `mem_load_byte` gives at `m + k`. Nothing else is assumed about how
Pancake stores words, so the proofs hold whatever its byte order.

## Status

[`vm.pnk`](vm.pnk) has every instruction except the float arithmetic and conversions and the host calls, which set status 3 for now:
fetch and decode, `li`, `mov`, extension, the ALU with checked arithmetic and `mulhu`, division in software, loads and stores of every
width, jumps, `jal`, `jr` and halting, with every trap.

Proved so far, each function's body run from exactly the locals a call gives it ([`helpersScript.sml`](helpersScript.sml)), against
what [`machineScript.sml`](../machineScript.sml) says:

| Function | Theorem | Proved equal to |
|---|---|---|
| `sext8`, `sext16`, `sext32` | `sext*_correct` | `ext_eval` |
| `fits` | `fits_correct` | the bounds test, on numbers that do not wrap |
| `mulhu` | `mulhu_correct` | `alu_eval Mulhu`, the high half of the 128-bit product |
| `cadd`, `csub` | `cadd_correct`, `csub_correct` | `alu_eval Cadd`, `alu_eval Csub`, Undefined included |
| `load_le` | `load_le_correct` | the machine's `load_le`, for 1, 2, 4 and 8 readable bytes |
| `store_le` | `store_le_correct` | the stores, byte by byte, low byte first |
| `udiv` | `udiv_correct` | `//` and `word_mod`, in exactly 64 clock ticks |

The arithmetic behind them is in [`arithScript.sml`](arithScript.sml), about words alone: `mulhu` through four 32-bit products, checked
arithmetic through HOL's overflow theorems, `cmul` through 128-bit words (`cmul_spec`), and the division round (`udiv_round`). Still to
prove: `cmul` (it calls `mulhu`, so it needs the call rule), `goto`, `next`, `reg`, `alu`, `is_alu`, and `vm_step` against `step`.

Tested: [`test/`](test) runs it on the conformance vectors through a small harness, a Pancake main loop that asks C for each vector and
has C print the final state. It agrees with the Rocq machine on all 10,077 vectors it covers; those with host calls, floats or memory
above 4 MiB are left out. Eight bugs planted in it: seven were caught. The eighth removed a carry from the divider, and could not be
caught because the carry was never needed: before each round the remainder is at most the dividend shifted right by one place, so below
2^63. The carry is gone. That search also showed the vectors never tested `divu` and `remu` on edge values, which `tests/conformance.py`
now does, for every implementation.

## What is to be proved

The representation relation `rep` says that Pancake's memory and locals hold a machine `state` and `prog`. For each instruction family,
the theorem is that one pass of the loop body, from a state `rep` relates to a running machine state, ends in a state related to what
`step` gives. The loop then follows from those by induction on `run`, as in the trial. Joined to `file_safety`, it covers the code that
runs.

## Order

1. Fetch: eight byte loads from the code, assembled little-endian into the instruction word.
2. Decode, mirroring `decode`, opcode by opcode.
3. The integer instructions without memory: `li`, `mov`, extension, the ALU, checked arithmetic.
4. Division and `mulhu`, in software, since Pancake has neither: a shift-and-subtract loop and four 32-bit products.
5. Loads and stores of 1, 2, 4 and 8 bytes, byte by byte, so no alignment is assumed.
6. Jumps, `jal`, `jr` and halting.
7. Host calls, through Pancake's foreign calls. What the host does is the trusted boundary, as it is now.
8. Floats, in software, proved against `binary_ieee`. CakeML v3479 cannot run float arithmetic on Arm64 anyway.
9. The loop, several instances, and the loader.
