# Backend MIPS64: NTL to 64-bit MIPS directly

A backend for the translator in [translator.md](translator.md). It takes NTL's blocks to MIPS64 machine code, big-endian, under
the n64 calling convention. CakeML has a MIPS64 target, but backend A assumes a little-endian machine at its entry (the runner
reads the bytes the host gives it as words), so MIPS64 gets a direct backend instead, as RV32 did. NTL itself does not change.

It follows backend RV32 (`hol/tr/rv32`, [translator-rv32.md](translator-rv32.md)) layer for layer: the lowering is a HOL function
to instructions, there is one lemma per lowering, then a block lemma and a run theorem, an `nftr` tool and its compiled-correctness
theorem. It differs from RV32 in three ways:

- MIPS64's registers are 64 bits wide, as NTL's are, so each VM register is one machine register, and all sixteen fit: nothing is
  spilled.
- Memory is big-endian, and NTL's is little-endian (below).
- Every branch and jump has a delay slot. The backend fills each with a `nop`.

## The machine it is proved against

**Model.** The theorem is against HOL4's L3 MIPS model (`examples/l3-machine-code/mips` in the pinned HOL), the same model
CakeML's mips target is proved against. `NextStateMIPS` steps it, and `mips_stepLib` gives the step theorem for an instruction from
its encoding. Address translation in the model is the identity.

**The state the step lemmas ask for** (`m64_ok`), as CakeML's `mips_ok` does:

- big-endian memory (`CP0.Config.BE`), not reversed (`~CP0.Status.RE`);
- no exception pending or signalled;
- no branch pending (`BranchDelay = NONE`, `BranchTo = NONE`) between the backend's own steps: a branch and its delay slot are
  one step of the lemmas, two of the model;
- the pc a multiple of 4.

`CP0.Count` moves on every step; nothing reads it.

**Byte order.** The model fetches instructions and loads words most significant byte first. So:

- the code's words are placed big-endian (`word_at`);
- the control block's words are the C runtime's own: it writes them natively, and the code reads and writes them with `ld` and
  `sd`, so both sides agree whatever the byte order;
- NTL's memory is little-endian, so `NLoad` and `NStore` go a byte at a time: `lbu`, then shifts and `or`s, for a load; `dsrl`s and
  `sb`, for a store. Byte accesses mean nothing about alignment, which NTL does not ask for anyway.

A later step can load a whole word with `ld` (or `ldl`/`ldr` when it is not aligned) and swap its bytes in registers. The byte
sequence is what is proved first.

## Registers

The function is called from C under n64. $0 is zero, $29 the stack, $28 the global pointer, and $26 and $27 the kernel's; none of
them is touched. That leaves 27:

| What | MIPS64 | Why there |
|---|---|---|
| r0 to r7 | s0 to s7 ($16 to $23) | callee-saved: saved on entry, restored on return |
| r8 | s8 ($30) | callee-saved |
| r9 to r15 | v0, v1, a4 to a7, t0 ($2, $3, $8 to $12) | caller-saved: written to the register block before any call anyway |
| control block k | a0 ($4) | the argument |
| memory base | a1 ($5) | |
| fuel | a2 ($6) | the whole 64 bits |
| memory size | a3 ($7) | the bounds check compares with it |
| scratch | at, t1 to t3, t8, t9 ($1, $13 to $15, $24, $25) | never live across an operation |
| return address | ra ($31) | saved on entry; `jal` to the shim writes it |

## The lowering

- `li`: `lui` and `ori` (or one `addiu`/`ori` when the value fits), sign-extended by `lui`'s own sign extension.
- `mov`: `or a, b, $0`. `ext`: `sll a, b, 0` sign-extends 32 bits; `dsll32`/`dsra32` pairs or `dsll`/`dsra` by 56 and 48 the
  others; `zext32` is `dsll32` then `dsrl32`.
- `add`, `sub`, `and`, `or`, `xor`, `ltu`, `slt`: `daddu`, `dsubu`, `and`, `or`, `xor`, `sltu`, `slt`. `eq`: `xor` then
  `sltiu 1`.
- `shl`, `shr`, `sra`: `dsllv`, `dsrlv`, `dsrav`, which take the amount mod 64, as NTL does.
- `mul`, `mulhu`: `dmultu`, then `mflo` or `mfhi`.
- `divu`, `remu`, `divs`, `rems`: a branch to the stop on a zero divisor, then `ddivu`/`ddiv` and `mflo`/`mfhi`. For `divs` and
  `rems` the model's result for the most negative value divided by -1 is checked against NTL's (`i2w` of the truncated quotient):
  if they differ, that case goes to the stop as well, as RV32's `div` does.
- `sel a b c d`: `or t, d, $0`, `movn t, c, b`, `or a, t, $0`. It has no branch, and every source is read before `a` is written,
  so `a` may be any of `b`, `c` and `d`.
- Loads and stores: as RV32, the address and its bounds check in scratch registers, then the byte sequence above.
- Branches: `bne`/`beq` with a `nop` in the delay slot; `jr` through the jump table with `jr t` and a `nop`.

**What runs natively, and the hand-over.** A block runs its instruction natively when `nat_ok` takes it: `li`, `mov`, `ext`,
the alu operations above, `sel`, loads and stores whose bounds check passes, `jmp`, `bnz`, `jal`, and `jr` to a pc of the code.
`nat_ok` is a whitelist that ends in `_ => F`, so anything else hands over: division, `cadd`, `csub`, `cmul`, floats, host calls,
halts, an access out of bounds, a `jr` out of the code, a block whose fuel check fails, and any instruction added to the machine
later. A hand-over is one step of the C runtime's `vm_step`, as on PowerPC: the block puts its pc in a scratch register and jumps
to the shared code, which writes the pc, the fuel and r0 to r15 to the control block, calls `vm_step` with the control block, then
reloads them, leaves if the status is not running, and otherwise jumps to the block of the new pc through the table. Because the
whitelist names only what is native, a new instruction needs no case of its own here. The run theorem assumes `vm_call_ok`: that
such a call runs one machine step on the control block under n64.

The driver's parse keeps `allow_modules := 1w`, so a program that asks for a module the backend has not been checked against is
refused before translation.

## Layers

`m64Step` (one lemma per instruction, through `mips_stepLib`), `m64Ops` (the operations as instruction lists, each against
`alu_eval` and friends), `m64Data` (the control block and the register map), `m64Ins` (one lemma per NTL instruction), `m64Block`
(exits, jump table, `block_correct`), `m64Run` (the function, the control block and `m64_run_correct`), `m64Emit` (the image in the
translator's operations), then `nftr` (`nftr-m64`, `nftr_thm`, the program translated and compiled, `nftr_compiled_correct`).
