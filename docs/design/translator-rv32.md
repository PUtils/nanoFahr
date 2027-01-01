# Backend RV32: NTL to 32-bit RISC-V directly

A third backend for the translator in [translator.md](translator.md). It takes NTL's blocks to RV32IM machine code, for the
32-bit RISC-V core of OpenDoctrines' FreeRTOS build (`freertos/`, `BOARD=riscv32-virt`: RV32IMAC, `-mabi=ilp32`, QEMU's `virt`
machine, RAM at 0x80000000). CakeML targets only 64-bit RISC-V, so backend A cannot reach this core, and it needs its own backend.

It follows backend B (`hol/tr/a64`) layer for layer: the lowering is a HOL function to instructions, there is one lemma per lowering,
then a block lemma and a run theorem. It differs from B in two ways. NTL's registers are 64 bits wide and the core's are 32, so each
VM register is a pair of machine registers. And no interpreter runs on the board to hand over to (below). NTL itself does not change.

## The machine it is proved against

**Model.** The theorem is against HOL4's L3 RISC-V model (`examples/l3-machine-code/riscv` in the pinned HOL), the same model
CakeML's riscv target is proved against. With `mcpuid.ArchBase = 0` (`in32BitMode`) it decodes RV32: the RV64-only instructions are
illegal, and so are shifts by 32 or more. It is still a 64-bit machine, though:

- Registers, the pc and addresses stay 64 bits wide, and results are not cut to 32 bits.
- On the low 32 bits it agrees with RV32 for these, whatever the upper bits hold:
  - `add`, `sub`, `addi`, `and`, `or`, `xor`, `andi`, `ori`, `xori`, `sll`, `slli`, `mul`, `lui`;
  - the compares, the branches, `srl`, `sra`, `srli`, `srai`, `mulh`, `mulhu`, `mulhsu` and `divu`;
  - the loads, and what a store writes.
- `div`, `rem` and `remu` divide whole 64-bit registers, and test all 64 bits for zero.
- A load, a store or a `jalr` adds 64-bit registers to form its address, and memory is indexed by 64-bit addresses.
- The pc does not wrap at 2^32.

The model's program-logic library is written for RV64: `riscv_progLib` fixes `ArchBase = 2`. `riscv_stepLib` derives step theorems
for any `ArchBase`, so the step theorems here are its own, with `ArchBase = 0`.

**Canonical form.** A 64-bit value is canonical when it is the sign extension of its low 32 bits. The relation between an RV32 state
and a model state (`rv32_rel`) asks:

- the model's pc is the canonical form of the RV32 pc;
- RV32 address a is the model's byte at the canonical form of a;
- each register holds its RV32 value in its low 32 bits.

A register only has to be canonical where the model reads its upper bits: as an address, or as an operand of `div`, `rem` or
`remu`. The backend arranges that as follows:

- `srai rd, rs, 0` makes a register canonical, and `srli rd, rs, 0` zero-extends it (for `remu`). On an RV32 core both are moves,
  so they cost an instruction and change nothing. On the model they set the upper bits. Divisions are rare and slow, and the move
  goes only before them.
- The board's RAM, at 0x80000000, has canonical addresses 0xFFFFFFFF80000000 and up. An access address is formed in a scratch
  register, which `srai t, t, 0` makes canonical right before the access: one instruction per access, and no argument about where
  the base came from.
- Base plus offset stays canonical when the sum does not cross 2^31 (`nov`), and it does not when both ends of the access lie in
  RAM. The bounds check has shown that before the access.
- The pc moves in steps of 4 inside the code, which lies in RAM, so it stays canonical.
- `jalr` jumps only to targets formed the same way: the table base plus an entry.

**The trusted part.** RV32 itself is written out in `rv32SpecScript.sml`, from the unprivileged specification (version 20191213,
chapters 2 and 7). It covers only the instructions the backend emits: the state, the encoding and `rv32_exec`, under 300 lines.
`rv32L3Script.sml` proves, instruction by instruction, that on a state in `rv32_rel`, L3's `NextRISCV` in 32-bit mode and
`rv32_exec` agree: the result is again in `rv32_rel`, and canonical where it must be. The backend's own lemmas are about
`rv32_exec`, and the run theorem is carried to L3 through these. What is trusted is therefore L3, as for every other backend, and
the short specification that L3 is checked against. No argument outside HOL is needed.

`rv32_exec` gives `NONE` for a transfer to an address that is not a multiple of 4, and for a load or store that is not naturally
aligned. The specification lets an execution environment trap on either, and the backend emits neither. Compressed instructions are
never emitted, so an RV32IMAC core runs the code as an RV32IM core would.

## Registers

The function is called from C under the ILP32 calling convention. x0 is zero, sp the stack, and gp and tp belong to the C runtime
and are never touched. That leaves 28 registers:

| What | RV32 | Why there |
|---|---|---|
| r0 to r5, each as (low, high) | s0, s1, s2 to s11 (x8, x9, x18 to x27) | callee-saved: they survive a call to the host shim |
| r6, r7 | a4 to a7 (x14 to x17) | caller-saved: written to the register block before any call anyway |
| r8 to r15 | the register block in memory | there are not 32 registers for 16 pairs |
| control block k | a0 (x10) | the argument |
| memory base | a1 (x11) | |
| fuel, low 32 bits | a2 (x12) | the high 32 bits stay in the control block |
| memory size | a3 (x13) | the bounds check compares with it |
| operand pairs for r8 to r15 | t3, t4 and t5, t6 (x28 to x31) | a spilled operand is loaded here and a spilled result is built here |
| scratch | ra, t0, t1, t2 (x1, x5 to x7) | never live across an operation; ra is saved on entry |

r0 to r7 are the eight resident registers to begin with, since a host call reads r1 to r5 and writes r0 and r1. A later step can
choose the eight per program, by how often each is used. The lowering takes any pairs, and the choice is a parameter of the
theorem, as B's block bounds are.

## 64-bit values in 32-bit registers

A VM value v lives as `lo = (31 >< 0) v` and `hi = (63 >< 32) v`. In the register block, register j is the 8 bytes at
`regs + 8j`, little-endian, so `lo` is at `+8j` and `hi` at `+8j+4`, and the block is laid out as vm.pnk lays it out.

Each operation is a fixed sequence on pairs. Two VM registers are either the same pair or disjoint pairs, so the only aliasing is a
destination equal to a source, and every sequence below reads a source before it writes the destination half that could alias it.
S1 to S4 are the scratch registers.

| NTL | RV32 | Instructions |
|---|---|---|
| `add` | `add S2, al, bl; sltu S1, S2, bl; add dh, ah, bh; add dh, dh, S1; mv dl, S2` | 5 |
| `sub` | `sltu S1, al, bl; sub dl, al, bl; sub dh, ah, bh; sub dh, dh, S1` | 4 |
| `and`, `or`, `xor` | the operation on each half | 2 |
| `mul` | `mul S1, al, bh; mul S2, ah, bl; add S1, S1, S2; mulhu S2, al, bl; add S1, S1, S2; mul dl, al, bl; mv dh, S1` | 7 |
| `shl`, `shr`, `sra` | both halves shifted by `b mod 32`, the bits crossing between halves by `srli 1` then a shift by `~b`, which is 31 − b mod 32 and avoids a shift by 32; then a mask from bit 5 of b (`slli 26; srai 31`) picks the halves for a shift of 32 or more without a branch | 14 |
| `ltu`, `slt` | `sltu` / `slt` of the high halves, `sltu` of the low halves, equality of the high halves, combined; `dh` := 0 | 7 |
| `eq` | `xor` each half, `or`, `seqz`; `dh` := 0 | 5 |
| `mulhu` | the four 32 × 32 products by columns: bits 32 to 63 (the high word of `al·bl`, the low words of `al·bh` and `ah·bl`) summed in S1 with `sltu` counting the carries in S3; bits 64 to 95 (the high words of `al·bh` and `ah·bl`, the low word of `ah·bh`, the carries) in S1 with its carries in S3; then the high word of `ah·bh` added to S3; `mv dl, S1; mv dh, S3` | 23 |
| `flt`, `fle`, `feq` | on the bits, as `fcmp_eval` is. `flt`: each operand's key, `h xor ((h >>s 31) >>u 1)` on the high half and `l xor (h >>s 31)` on the low, compared as a signed 64-bit pair; and the operands not both zeros (`(ah << 1) \| al \| (bh << 1) \| bl ≠ 0`). `fle`: not `flt` with the operands swapped, under the same zero test. `feq`: the halves equal, or both zeros. Then 0 if either is a NaN: the high half less its sign, plus 1 if the low half is not 0, above `0x7FF00000`. The result is built in S3 and written last, so `d` may be `a` or `b`; `dh` := 0 | 40, 41, 29 |
| `ftoi` | on the bits, as `f_to_long` is. The mantissa with its leading 1 at bit 63 (`(ah << 11) \| (al >> 21) \| 0x80000000`, `al << 11`) shifted right by `1086 − e` as `shr` does, which truncates for every exponent in range; then negated if the sign is set (`xor` with the sign mask, plus 1 with the carry); then 0 for `e < 1023`, and the nearest of `INT_MAX` and `INT_MIN` for `e ≥ 1086`. A NaN's exponent is taken as 0 first, so a NaN gives 0. `d` is written only once `a` has been read in full, so `d` may be `a` | 57 |
| `cadd`, `csub`, `cmul` | the operation, then the overflow and `undefined_word` tests on the pairs | later |
| `NLi` | `lui` and `addi` for the low half; `srai dh, dl, 31` | 2 or 3 |
| `NMov` | two `mv` | 2 |
| `NExt` | `slli` and `srai` by 24 or 16 for `sext8` and `sext16`, `mv` for `sext32`, then `srai dh, dl, 31`; `mv` and `dh` := 0 for `zext32` | 2 or 3 |
| `NDivu`, `NRemu`, `NDivs`, `NRems` | `divu` / `remu` when both high halves are 0 (canonicalised first); otherwise a shift-and-subtract loop of 64 rounds; for the signed ones, magnitudes and the sign fixed after | later |

A spilled operand is first loaded with two `lw` into its operand pair, and a spilled destination is stored with two `sw`. Their
addresses are `k`'s register block, which is word-aligned.

**Addresses.** `exec` forms `r b + sw2sw imm` in 64 bits and checks `ea + n <= mem_size`. Here that is the 64-bit `add` above,
with the immediate as a pair, then a branch on the high half to the trap, then `lo` against `mem_size - n`, from a3. The access
is at `a1 + lo`. NTL allows any alignment, while RV32 cores may trap on a misaligned access, and the specification says nothing about
one (`NONE`). So an access of 2, 4 or 8 bytes tests its alignment: an aligned one is `lh`/`lw`, and the rest are bytes put together.
For 8 bytes, that is two `lw`.

**Fuel.** NTL's fuel is a number below 2^64, and here it is a pair: the low word in a2, the high word in the control block. A block's
charge c is `sltiu S1, a2, c` and, when a2 covers it, `addi a2, a2, -c`. When it does not and the high word is not 0, the code
borrows 2^32 from the high word first. When the pair does not cover c, the code goes to the block's slow path, which runs the block's
instructions one at a time (below) and stops out of fuel exactly where `step` does.

## Calling convention

`nftr-rv32` writes one function per program:

```c
void NAME(nf_state *k);
```

It is called from C on the board, with k in a0. The function:

- saves ra and s0 to s11 in a 64-byte frame, which keeps the 16-byte stack alignment ILP32 asks for;
- loads the pairs, the memory base and size, and the fuel's low word from the control block;
- runs;
- writes all of them back and returns.

The control block keeps vm.pnk's layout, so the same C header describes it on both. Every field is an 8-byte little-endian slot:

| Field | Offset |
|---|---|
| pc | k + 0 |
| fuel | k + 8 |
| status | k + 16 |
| halt value | k + 24 |
| register block | k + 32 |
| memory | k + 40 |
| memory size | k + 48 |

On ILP32 a pointer is the low word of its slot, and the high word is 0.

Host calls are planned, not taken yet: `ok_ins` has no case for them, so `nftr-rv32` refuses a program that makes one. The plan:
a host call is a call to a C shim, `nf_host32(k, cap)` with k in a0 and the capability in a1. The resident registers are first
written to the register block, where the shim finds r1 to r5. After the call, r0 (and r1 for `hostio`) are loaded again. s0 to s11
survive the call, and r6, r7, k and the fuel are reloaded from the block. Everything a host is refused for (the capability, the
bounds, `io_cap`) is checked in the code before the call, in `exec`'s order. In the proof the call is one step outside the model,
whose effect is `host.h_word` or `host.h_bytes`, as CakeML's `targetSem` treats a call to the FFI.

## No interpreter on the board, so no `nf_pk_step`

Backends A and B hand anything unusual to `nf_pk_step`, vm.pnk's proved `vm_step`, compiled by CakeML. That cannot be done here:

- vm.pnk is Pancake over 64-bit words, and CakeML has no RV32 target.
- OpenDoctrines' FreeRTOS build runs no VM today.

So on this board the translated code is the whole VM. Every case B hands over is either handled natively or, for now, refused at
translation:

| Case | B | RV32 |
|---|---|---|
| a block the fuel does not cover | hand over at its first pc | that pc's single-instruction block, charged 1 instruction at a time |
| `jr` to a pc that starts no block | hand over, then the table | every pc has a block: the table has an entry of its own for each, and the code grows by the single-instruction blocks |
| `halt`, `trap`, `MemFault`, `BadPc`, `Illegal` | hand over | write the status, the pc and the registers to the control block and return |
| the last instruction falling through | hand over | refused for RV32: `ok_ins` takes an instruction that goes on to the next only when there is a next |
| host calls | hand over | refused for RV32 today; the shim above is the plan |
| `cadd`, `csub`, `cmul` | hand over | refused for RV32 today; the plan is native code with the tests in the table above |
| `divu`, `remu`, `divs`, `rems` | native (B) | refused for RV32 today; the plan is the code in the table above. With no division taken, `DivZero` cannot arise |
| `flt`, `fle`, `feq` | native (B) | native, as above (`fcmp_correct`) |
| `ftoi` | native (B) | native, as above (`ftoi_correct`) |
| the other float instructions | hand over | not translated yet: a program with one is refused for RV32, until route (b) below covers it |

The run theorem therefore has no hand-over hypothesis like B's `vm_call_ok`, and, while host calls are refused, no hypothesis about
a shim either. For floats, the routes are:

- (a) `float.pnk`'s software floats compiled for RV32. That needs a CakeML RV32 target, or Pancake's floats lowered to NTL.
- (b) The float operations written as RV32 code in this backend, each proved against the VM's own definition, as the integer
  operations are.

Route (b) is the one taken. The comparisons and `ftoi` need no float functions (`fcmp_eval` and `f_to_long` are integer work on the bits) and come
first; the conversions, `fmul`, `fadd`, `fsub`, and then `fdiv` and `fsqrt` follow. The later ones need more scratch space than the
four scratch registers: for them the frame will grow from 64 to 192 bytes, with 16 spill slots at `sp + 64`.

**Running it.** `bench/run_rv32.sh` writes the code with `nftr-rv32` for `bench/rv32/`'s `alu`, `mem`, `ctrl`, `jrbad`, `fcmp` and `ftoi`, and for
`bench/a64/sel.nfahr` with 8 bytes of memory, which between them use every instruction `ok_ins` takes and end in each way the code
can: a halt, `MemFault`, `BadPc` from a `jr`, and the fuel running out. It runs each in Unicorn (QEMU's
CPU), as a generic RV32 and as a SiFive E31 (RV32IMAC), from the program's start with every fuel from 0 to 59, called as ILP32
calls a function with the control block in a0. The whole final state (pc, fuel, status, halt value, registers and memory) is
compared with `nf_run_slow`, the halt value only when the status is halted: `cb` constrains that slot only then, and after a trap
or with the fuel out the code does leave other values in it. The code must return to ra with sp, gp, tp and s0 to s11 as they
were. All agree. The other seven
programs of `bench/a64/` use divisions, `cadd` or host calls, and `bench/rv32/end.nfahr` falls through past its last
instruction: the script checks that `nftr-rv32` refuses each of them.
A run is not a proof: the check is that the emitted words, the emulator and the theorem's assumptions about the call fit together.
The code has not run on RV32 hardware.

## The proof

In `hol/tr/rv32/`, B's layers:

1. `rv32SpecScript.sml`: RV32IM as above. `rv32_enc`, `rv32_exec`, `rv32_step`.
2. `rv32L3Script.sml`: `rv32_rel`, and one theorem per instruction, `rv32_l3_*`, for every instruction `rv32Spec` has but
   `auipc`: the register and immediate arithmetic, logic and compares, the shifts, `mul`, `mulhu`, `lui`, the five loads, the three
   stores, the six branches, `jal` and `jalr`. Each also says every register but rd keeps all 64 bits, and that a load or `srai`
   leaves rd canonical. `rv32_relc` adds a set of registers known to be canonical; `l3_ok` is the side condition of a step (a
   canonical base, an address or target that does not cross 2^31), and `rv32_l3_run` carries any run of steps that meet it,
   `rv32_cstep`, to L3, the set updated at each step.
3. `rv32OpsScript.sml`: the pair relation, `rv32_seq` for straight-line code, and one lemma per operation on any pairs that satisfy
   the aliasing rule: the code ends with the pair holding `alu_eval f` of the pairs' values, with the scratch registers changed and
   nothing else.
4. `rv32DataScript.sml`: `lseq`, a straight-line run with L3's side conditions checked at each step, and `lseq_run`, which makes it
   steps of `rv32_cstep` over code in a region that no store writes; the operations' code meets the side conditions anywhere
   (`lseq_simple`). Then the instance's memory from a1 (`rv32_mem`), and the aligned accesses: `load_correct` and `store_correct`
   for each width, against `load_le` and `mem_write`. The address is the base's low half plus the offset plus a1, made canonical by
   `srai`; 8 bytes are two words, the second at offset 4, which the memory's place below or above 2^31 keeps from crossing it. An
   access at any other address is bytes: `load_ub_correct` and `store_ub_correct`, against the same `load_le` and `mem_write`.
   And the spills: `spill_ld_correct` and `spill_st_correct` move VM register j between a pair and its slot in the register
   block, whose address is the word at k + 32 (`blk`). Constants need nothing more: `NLi`'s immediate is a word32, which `li_code`
   covers.
5. `rv32CheckScript.sml`: the code that can leave a block. A test that leaves branches over a `jal` (`skip_jal`), since a branch
   reaches only 4 KiB. Code with internal branches runs by `xrun`, which fetches each instruction by its address and checks L3's side
   conditions; `xrun_crun` makes the run `rv32_cstep` steps. The pc's side conditions come from `side`: code and targets on one
   side of 2^31. `charge_correct` is the fuel pair: `sltiu` on a2, a borrow of 2^32 from the high word at k + 12 when a2 is short,
   and the exit when the pair does not cover the charge. `bounds_correct` takes the address as a pair: it leaves when the high word
   is not 0, or when the low word is above a3 less the width. `zero_correct`, `goto_correct` and `branch_correct` are the zero test
   and the exits on a pair.
6. `rv32InsScript.sml`: where the VM's state lives (`vrel`): VM registers 0 to 7 in the pairs `vp j`, 8 to 15 in their slots of
   the register block, the instance's memory at a1, its size in a3, the fuel pair, and the control block, the register block, the
   instance's memory and the code apart. An operation reads a spilled source into t3, t4 or t5, t6 first, and builds a spilled
   result in t3, t4, then stores it (`alu_ins`, `un_ins`, `li_ins`). `alu_ins_correct`, `mov_ins_correct`, `ext_ins_correct` and
   `li_ins_correct`: from a state in `vrel`, the code ends in `vrel` with the register set as `nop_eval` sets it;
   `setreg_ins_correct` is Jal's `NSetReg`. `sel_ins_correct` is `NSel`, without a branch: the condition's
   halves or'ed and turned into a mask of all ones or all zeros in s4 (`mask_code`), then each half of the result is the else
   value's with the bits where the then value differs flipped under the mask (`sel_code`). Each half of the result is written only
   after the same half of both values is read, so the destination may be any of the sources; the loads of spilled values leave s4
   as it is. A load or a store builds its address in t5, t6 (`acc_pre`), checks it with
   `bounds_code`, whose two exits both go to the instruction's hand-over, and then goes a byte at a time.
   `load_ins_correct` and `store_ins_correct` are stated over runs of the machine (`crun`), for code in a `zone` (aligned, on one
   side of 2^31, clear of 0x7FFFFFFC): in bounds, the run ends after the code in `vrel` for the state `nop_eval` gives; out of
   bounds, it ends at the hand-over in `vrel` for the state as it was. The store runs as if everything outside the instance's
   memory were code, so its frame comes from `lseq_out`. `charge_ins_correct` is `NCharge`: with fuel, the run ends after the
   charge in `vrel` with the fuel less the cost; without, at the jal's target with the state as it was. `ins_correct` puts them
   together as B does: for every instruction `ok_ins` takes, with its hand-over g instructions on (`jd` gives the jal offsets,
   g < 2^18), the run either ends after the code with the state `nops_eval` gives, or at the hand-over with the state as it was.
   `ok_ins` takes what B takes less the divisions and the checked cadd, csub and cmul: until they have code, a program with
   one of them is refused for RV32. The hand-over is where the block's stop code for that instruction starts. Loads and stores
   need a memory of at least 8 bytes, so that the bounds check's subtraction cannot wrap.
7. `rv32BlockScript.sml`: a block for each pc, of one instruction. Every instruction costs 1, so the block's charge is exact:
   a pc the fuel does not cover is `OutOfFuel` there, as `nstep` has it, and no smaller block is needed. The code is one image of
   `jal`-reachable words (`img_ok`: under 2^18 instructions, on one side of 2^31, clear of 0x7FFFFFFC), instruction h at
   `at base h`, and a piece of it at h is `sub_at`. Block i (`block_code`) is the charge of 1, the body, then two stops: out of
   fuel and memory fault, the second g instructions from the instruction's code, its hand-over. The body (`body`) is `ins_code`
   and the exit (`exit_code`); a pc with no instruction is the `Illegal` stop. A stop (`stop_code`) puts the status's number
   (`st_num`, as vm.pnk's `stat_code`) in s1 and the pc in s2, and jumps to L, where the code that leaves starts; `halt` first puts
   the value's halves in t3, t4 (`pick`). The exits:
   - `XGoto t`: a jal to block t. `ok_ins` takes a jump only when its target is inside the code, so it needs no stop;
   - `XBranch`: the register's halves or'ed into s1, then a jal on each side (`branch_code`);
   - `XJump` (`jr_code`): the register's halves in t3, t4, the pc in s2, and a jal to the jump table at J (`jump_code`). The table
     tests the high word and the low word against the code's length, and leaves with the `BadPc` stop's number when either
     fails; else a `jal` that links gives the table's own address (there is no `auipc` in `rv32Spec`), and a `jalr` into a row of
     one `jal` per pc reaches that pc's block. The code does not depend on where it is loaded;
   - `XHalt` and `XTrap`: their stops.
   `laid` says every block, the table and L lie in the image. `block_correct`: for a program `prog_ok` takes, from `vrel` at the
   block of a running s, the run ends in `arrive` for s', where s' is `nstep`'s: at the block of s'.pc in `vrel`, running, or at
   L in `vrel` with s1, s2 (and t3, t4 for a halt) holding the stop. The world is unchanged, since `ok_ins` takes no host call.
8. `rv32RunScript.sml`: the whole function. The image (`rv32_img`) is the shared code, 101 instructions, then the jump table at
   101 and the blocks from `rloc` on. The function is called with the control block's address k in a0 and returns to ra. 0 makes
   a frame of 64 bytes below sp and saves ra and s0 to s11 in it. 15 leaves at once, at 84, when the status is not `Running`. 18
   loads the memory's base and size, the fuel's low word, the resident pairs and the pc's two words. 40 sends a pc outside the
   code to 48, which is the `BadPc` stop for that pc (it costs 1, or is `OutOfFuel` at 59); a pc inside goes through the table to
   its block. 62 is L: it writes the pc, the status, the halt value, the fuel's low word and the pairs back to the control block.
   84 restores the saved registers and sp, and returns. sp is made canonical on the way in and out, since the blocks do not keep
   track of it. The control block (`cb`) is vm.pnk's layout: pc, fuel, status and halt value as 64-bit slots of two words, then
   the register block's and the memory's addresses and the memory's size; the register block holds the 16 VM registers as
   pairs. `lay_ok` says where things are: k, the register block, the memory, the frame and the code are aligned, on one side of
   2^31, and pairwise apart. `rv32_run_correct`: for a program `prog_ok` takes and a layout `lay_ok` accepts, called with k in a0
   and an aligned ra, the run of the machine returns to ra with the control block holding `run` for one step more than the fuel,
   the world unchanged, sp, ra, s0 to s11, gp and tp as they were, and nothing written outside the control block, the register
   block, the memory and the frame (`own`).
9. `rv32EmitScript.sml`: the image for a program to compute. B writes every piece of its code again over numbers, since its
   encoder is L3's, over bit strings. Here the encoding and the code are words of at most 32 bits, which CakeML's translator
   takes as they are, so only the definitions with bit fields, `sw2sw` or negation are restated in the operations it takes
   (`rv32_enc_ml`, `li32_code_ml`, `li_code_ml`, `charge_code_ml`, `bounds_code_ml`, `enter_code_ml`). `f_img` is `rv32_img` with
   the program's instructions given by a function, as a writer reads them from the file: `f_img_thm`, for a program `prog_ok`
   takes, since its exits only go to pcs in the code.
10. `nftr/`: `nftr-rv32 NAME < program.nfb > name.S` writes one function, as B's `nftr` does, for a function to load on an RV32
    board. It reads the file as `nftr` does, and refuses a program `rv32_run_correct` is not about: one with an instruction the
    backend does not take yet, a memory under 8 bytes, or code of 2^18 instructions or more. The resident pairs are `std_vp`: s0 and
    s1, a4 and a5, a6 and a7, then s2 to s11 in pairs (`std_vp_ok`). Before the function it puts the bytecode, its length and modules, and
    the eight bytes `nftr-r32`.
    - `nftr/rv32NftrScript.sml`: `nftr_thm`, when it writes code, the code is the file's bytecode and then the words of
      `rv32_img std_vp` for the program the machine's parse gives, a program `prog_ok` takes, under 2^32 instructions, and with an
      image under 2^18 words: what `rv32_run_correct` asks of it.
    - `nftr/rv32NftrProgScript.sml` is the program, with the functions of the backend translated by CakeML's translator as
      `rv32Emit` gives them. `nftr_semantics`: run on a file, it writes what the HOL function says.
    - `nftr/compiled/` compiles it to Arm64, the host it runs on, in the logic, and joins all of it (`nftr_compiled_correct`).

**First milestone:** this page, `rv32SpecScript`, the L3 cross-check for the integer instructions, and the integer operations
proved: `add`, `sub`, `mul`, `and`, `or`, `xor`, `shl`, `shr`, `sra`, `ltu`, `eq`, `slt`, `NLi`, `NMov` and `NExt`, with no cheats or
oracles. `mulhu` (`mulhu_correct`) followed, then `flt`, `fle` and `feq` (`fcmp_correct`) and `ftoi` (`ftoi_correct`); the other float operations, the
checked operations and the divisions come next.
