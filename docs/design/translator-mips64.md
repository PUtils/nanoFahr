# Backend MIPS64: NTL to 64-bit MIPS directly

A backend for the translator in [translator.md](translator.md). It takes NTL's blocks to MIPS64 machine code, big-endian, under
the n64 calling convention. CakeML has a MIPS64 target, but backend A assumes a little-endian machine at its entry (the runner
reads the bytes the host gives it as words), so MIPS64 gets a direct backend instead, as RV32 did. NTL itself does not change.

It follows backend RV32 (`hol/tr/rv32`, [translator-rv32.md](translator-rv32.md)) layer for layer: the lowering is a HOL function
to instructions, there is one lemma per lowering, then a block lemma and a run theorem, an `nftr` tool and its compiled-correctness
theorem. It differs from RV32 in three ways:

- MIPS64's registers are 64 bits wide, as NTL's are, so each VM register is one machine register, and all sixteen fit: none
  lives in memory between native blocks.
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
- NTL's memory is little-endian, so the load and store sequences in `m64Data` go a byte at a time: `lbu`, then shifts and `or`s, for
  a load; `dsrl`s and `sb`, for a store. Byte accesses ask nothing about alignment, which NTL does not ask for either.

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
| memory size | a3 ($7) | for the bounds check, once loads and stores are native |
| scratch | at, t1 to t3, t8, t9 ($1, $13 to $15, $24, $25) | never live across an operation; t9 carries the pc to the shared code |
| return address | ra ($31) | saved on entry; the call of `vm_step` writes it |

## The lowering

What runs natively:

- `li`: `lui` and `ori`, sign-extended by `lui`'s own sign extension.
- `mov`: `daddiu a, b, 0`. `ext`: `sll a, b, 0` sign-extends 32 bits; `dsll32` then `dsra32` by 24 and 16 sign-extend 8 and 16;
  `zext32` is `dsll32` then `dsrl32`.
- `add`, `sub`, `and`, `or`, `xor`, `ltu`, `slt`: `daddu`, `dsubu`, `and`, `or`, `xor`, `sltu`, `slt`. `eq`: `xor` then
  `sltiu 1`.
- `shl`, `shr`, `sra`: `dsllv`, `dsrlv`, `dsrav`, which take the amount mod 64, as NTL does.
- `mul`, `mulhu`: `dmultu`, then `mflo` or `mfhi`.
- `sel a b c d`: d to a scratch register, `movn` of c into it when b is not zero, then the scratch register to a. It has no branch,
  and every source is read before `a` is written, so `a` may be any of `b`, `c` and `d`.
- `jmp` and `jal`: `beq` of a register with itself, and a `nop`.

A block starts with the fuel check, runs the instruction, and branches to the next block.

**The hand-over.** `nat_ok` is a whitelist of the above that ends in `_ => F`. Anything else hands over: loads, stores, `bnz`, `jr`,
division, `cadd`, `csub`, `cmul`, floats, host calls, halts, a block whose fuel check fails, and any instruction added to the machine
later. It is the set backend PPC takes. A hand-over is one step of the C runtime's `vm_step`: the block puts its pc in t9 and
branches to the shared code, which writes the pc, the fuel and r0 to r15 to the control block, calls `vm_step`, then reloads them,
leaves if the status is not running, and otherwise jumps to the block of the new pc through the table. The run theorem assumes
`vm_call_ok`: that such a call runs one machine step on the control block under n64.

**What that costs.** A hand-over writes and reads back every VM register, so code made mostly of loads, stores and conditional
branches gains little or nothing. Taking those four natively is the next step. `m64Data` already holds the byte sequences and their
lemmas (`load_correct`, `store_correct`); what is missing is the bounds check, the conditional branch and the indirect jump in a
block, and a `block_correct` in which a block may write memory.

**How long the code may be.** A branch reaches 32768 instructions either way, and the theorem asks for the whole function to be under
16384. For a longer program `m64_words` is the shared code with no blocks, so every step is a hand-over: still correct, never faster.

## The function

It is called with the control block in a0, `vm_step` in a1 and its own address in t9, as n64 calls do. Its frame is 112 bytes:
s0 to s7, s8 and ra, then the addresses of the control block, `vm_step` and the function. The shared code is the first 92 words
(enter, the status check, the reload, the dispatch, the hand-over and the return); then the table, one word per pc, each the
distance of its block; then the blocks.

`m64_run_correct`: called on a control block that holds any machine state, for any program, the function returns with the control
block holding the state `run` stops in, the world `run` leaves, and the caller's registers and stack pointer as they were.

## The program that writes the code

`nftr-mips64 NAME < program.nfb > name.S` (`nftr/`) writes the assembly of the function. Every file that parses is taken. The driver's
parse keeps `allow_modules := 1w`, so a program that asks for a module the backend has not been checked against is refused.

The words of the code go out as `.long`, which a big-endian assembler places as `word_at` asks. Before the function come the file's
bytecode, its length, its modules and the mark `nftr-m64`. The runtime compares the bytecode and the mark byte for byte, so those are
written as bytes; it reads the length and the modules as native 64-bit words, so those are `.quad`.

`nftr_thm`: the words are `m64_words` of the program the machine loads from the file. `nftr_semantics`: run on a file, the CakeML
program writes what the HOL function says. `compiled/` compiles it to Arm64 in the logic, and `nftr_compiled_correct` joins them.

**Running it.** `bench/run_mips64.sh` writes the code for the eight programs of `bench/a64/` with `nftr-mips64`, and for a ninth,
`long`, which it generates: 1,602 instructions, too long for the blocks' branches, so its code is the shared code alone and every
step is handed over. Each `.S` goes through a MIPS64 assembler to check that it assembles: clang when it has a mips64 target, else
`zig cc -target mips64-linux-gnuabi64` (`MIPS_CC` names another). The code then runs big-endian in Unicorn (QEMU's CPU), as a 5Kc
(MIPS64) and as a MIPS64R2-generic, from the program's start with every fuel from 0 to 59. It is called as n64 calls a function:
the control block in a0, the step's address in a1, its own address in t9. `vm_step` is the VM's own: where the code calls the
step's address, the harness copies the control block, the register block and the memory to a native instance, runs `nf_step` on
it, copies them back, and overwrites every register n64 lets a call change (at, v0, v1, a0 to a7, t0 to t3, t8, t9, hi and lo).
The control block's words are written and read most significant byte first. The whole final state (pc, fuel, status, halt value,
registers, memory and the host's calls) is compared with `nf_run_slow`, and the code must return to ra with s0 to s8, gp and sp as
they were. All agree on both CPUs. A run is not a proof: the check is that the emitted words, the emulator and the theorem's
assumptions about the call fit together.

Not done: the code has not run on MIPS64 hardware, and the C runtime (`hol/vm/rt/nf_vm.c`) accepts only the Arm64 mark, so it does
not call these functions yet.

## Layers

`m64Step` (one lemma per instruction, through `mips_stepLib`), `m64Ops` (the operations as instruction lists, each against
`alu_eval` and friends), `m64Data` (the registers and memory, loads and stores), `m64Ins` (the body of each NTL instruction),
`m64Block` (branches and the fuel check), `m64Code` (the whitelist, the stub and `block_correct`), `m64Run` (the function, the
control block and `m64_run_correct`), `m64Emit` (the image in the translator's operations), then `nftr/` and `nftr/compiled/`.
