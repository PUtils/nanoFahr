<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> The translator on ARMv6K</h1>

**Status: started. The integer operations, moves, extensions and constants, the whole state relation, the fuel charge, the bounds check, the alignment test, loads and stores, the exits `XGoto`, `XBranch` and `XJump`, one lemma for every instruction the backend translates
(`ins_correct`), the block lemma (`block_correct`), the run theorem for the whole function (`arm32_run_correct`) and its words as plain numbers
(`arm32_nums_thm`) are proved against HOL4's L3 model of ARM,
configured as ARMv6K and as ARMv7-A in ARM mode ([`hol/tr/arm32/`](../../hol/tr/arm32/)). `nftr-arm32`, a CakeML program, writes that
code for a `.nfb` file (`nftr_thm`, `nftr_semantics`), and the code runs as the VM does on an emulated ARM1176 and Cortex-A15
(`bench/run_arm32.sh`). The rest of the backend is planned below. The decisions at the end are open.**

Backend B ([translator.md](translator.md)) takes NTL straight to Arm64 and proves the code against the L3 ARMv8 model. This page is the
same backend for 32-bit ARM, so that the processors OpenDoctrines ships on all get translated code with a proof. The one in view is the
Nintendo 3DS's ARM11 MPCore, an ARMv6K processor. CakeML's ARM target is stated for ARMv7, and the code here must use only what ARMv6K
has.

## What changes from Arm64

NTL, the translation from `.nfb` to NTL and block merging are the same: they know nothing of the processor. What changes is what the
processor has.

| | Arm64 (backend B) | ARMv6K, ARM mode |
|---|---|---|
| General registers | 31 of 64 bits | 13 of 32 bits, plus sp, lr and pc |
| A VM register (64 bits) | one machine register | two words, in memory |
| Divide | `udiv`, `sdiv` | none |
| Wide constants | `movz`, `movn`, `movk` | an 8-bit value rotated by an even amount; no `movw`/`movt` (ARMv6T2) |
| Conditional execution | branches, `csel`, `cset` | any instruction, on the flags |
| Branch reach | 128 MB, conditional 1 MB | 32 MB, conditional too |
| Compare and branch on zero | `cbz`, `cbnz` | `cmp` or `orrs`, then a conditional `b` |
| Shift by a register | modulo 64 | by the register's low byte, 32 to 255 giving 0 (or the sign) |
| Floats | none in the model | VFPv2 on the 3DS, in the model; still handed over |

Every instruction the code uses is one the model decodes and runs with its architecture set to ARMv6K. That is how "only what ARMv6K
has" is checked: an instruction ARMv6K lacks gives no step theorem under that setting, so no lemma about it can be proved.

The same code serves ARMv7-A, which runs ARM-mode ARMv6K code unchanged: ARMv7 Linux and Android, RISC OS, the PlayStation Vita. So
each step lemma is proved for both architecture settings, ARMv6K and ARMv7-A, and the theorem holds on either. For the instructions
used here the two settings agree; `ldrh`, `ldr`, `strh` and `str` have steps only at aligned addresses under both (see below).
The code's runs are checked on the 3DS (ARMv6K) and on an ARMv7-A machine or under `qemu-arm` with an ARMv7-A CPU (`-cpu cortex-a15`).

## Registers

Sixteen VM registers of 64 bits are 32 words, and ARM mode has 13 general registers to give. So the VM's registers stay where `vm.pnk`
keeps them, in the instance's register block, and each operation loads what it reads and stores what it writes. VM register j is the
two words at `regs + 8j` (low) and `regs + 8j + 4` (high), little-endian, which are the bytes `nf_vm.c` and `vm_step` see as one
`uint64_t`. Both words move with one `ldrd` or `strd` (ARMv5TE): the offset, at most 120, fits its 8-bit immediate, and the block is
word-aligned, which is all ARMv6 and ARMv7 ask of `ldrd`.

| What | ARM | Why there |
|---|---|---|
| first operand, result | r0 (low), r1 (high) | caller-saved; free across a hand-over |
| second operand | r2 (low), r3 (high) | |
| scratch, addresses | r12 | |
| VM register block | r4 | callee-saved: kept across a hand-over |
| instance memory base | r5 | |
| fuel | r6 (low), r7 (high) | the fuel is a 64-bit count |
| bounds limits for 1, 2, 4 and 8 bytes | r8, r10, r11, lr | max(mem_size − n + 1, 0), as one word: memory is under 4 GB |
| unused | r9 | AAPCS's platform register; saved and never written |
| stack | sp | the saved registers, the control block's address and the hand-over's |

Because registers live in memory, a hand-over writes nothing but the fuel and the pc, and reloads nothing but the fuel: r4 to r11 and lr
survive a call. Keeping some VM registers in machine registers across a block is an optimisation for later, with registers chosen per
block (a loop's counter and its addresses) and written back at the block's exits.

## Operations

An operation loads its operands with `ldrd` into r0:r1 and r2:r3, computes into r0:r1, and stores r0:r1 with `strd`. Each line below
is the computing part. `Add`, `Sub`, `Mul`, `Shl`, `Shr`, `Sra`, `And`, `Or`, `Xor`, `Ltu`, `Slt` and `Eq` are proved (`alu_code_correct` in
`hol/tr/arm32/arm32OpsScript.sml`), and so are `NMov`, `NExt` and `NLi` (`mov_correct`, `ext_code_correct`, `li_correct`); `Mulhu`
is to come, and is handed over until then.

| NTL | ARM |
|---|---|
| `NAlu Add` | `adds r0, r0, r2; adc r1, r1, r3` |
| `NAlu Sub` | `subs r0, r0, r2; sbc r1, r1, r3` |
| `NAlu And`, `Or`, `Xor` | `and`, `orr`, `eor` on each half |
| `NAlu Mul` | `mul r3, r0, r3; mla r3, r1, r2, r3; umull r0, r1, r0, r2; add r1, r1, r3`: the low 64 bits of the product |
| `NAlu Ltu` | `cmp r0, r2; sbcs r12, r1, r3; mov r0, #0; movlo r0, #1; mov r1, #0` |
| `NAlu Slt` | the same with `movlt` |
| `NAlu Eq` | `cmp r0, r2; cmpeq r1, r3; mov r0, #0; moveq r0, #1; mov r1, #0` |
| `NAlu Shl`, `Shr`, `Sra` | `and r2, r2, #63`, `32 − n` and `n − 32` into r12 and r3, then four instructions with shifts by a register (below) |
| `NAlu Mulhu` | handed over at first; natively four `umull`/`umlal` and the carries |
| `NAlu Cadd`, `Csub`, `Cmul` | handed over, as on Arm64 |
| `NExt` | `sxtb`, `sxth` (ARMv6) then `asr r1, r0, #31`; `Sext32` is the `asr` alone; `Zext32` is `mov r1, #0` |
| `NMov` | the two loads and the two stores |
| `NSel a b c d` | `ldrd r0, [b]; orrs r0, r0, r1; ldrd r0, [c]; ldrdeq r0, [d]; strd r0, [a]`: no branch, and every load before the store, so a may be b, c or d (`sel_correct`) |
| `NLi` | the low word as `mov` of its low byte and three `orr` of the others, each a rotated 8-bit immediate; the high word `asr r1, r0, #31`; then `strd`. Shorter forms for small constants can come later |
| `NZero`, `NDivu`, `NDivs`, `NRemu`, `NRems` | handed over: ARMv6K has no divide |

A shift by a register uses the register's low byte, and a left or right shift by 32 to 255 gives 0. That makes a 64-bit shift by n,
0 ≤ n < 64, straight-line code: for `Shl`, `lsl r1, r1, r2; orr r1, r1, r0, lsl r3; orr r1, r1, r0, lsr r12; lsl r0, r0, r2`,
and `Shr` the mirror image. When n < 32, `n − 32` is negative and its low byte at least 224, so its shift gives 0; when n > 32 the
same holds of `32 − n`, and at n = 32 both pieces are the same word. `Sra` computes the low word as `Shr` does from the first
piece and, when n ≥ 32 (`subs r3, r2, #32` leaves N clear), replaces it with `movpl r0, r1, asr r3`, since an arithmetic shift by
32 or more gives the sign, not 0; the high word is `asr r1, r1, r2`.

## Fuel, checks and exits

- **Charge** of a block, cost c: `subs r6, r6, #c; sbcs r7, r7, #0; blo` the block's refund and hand-over; the refund is
  `adds r6, r6, #c; adc r7, r7, #0`. Both are proved for c < 256 (`charge_correct`, `charge_done`, `refund_correct` in
  `hol/tr/arm32/arm32CheckScript.sml`, with the whole state relation `arm32_rel`); a larger cost goes through r12.
- **Check** of `b + imm`, n bytes: `ldrd` of b, the offset built in r2 (`mov` and three `orr`) with its sign in r3 (`asr #31`), the
  address into r12 (low) and r3 (high) with `adds` and `adc`, then `cmp r3, #0; cmpeq r12, lim_n; bhs` the hand-over at this pc. When
  the high word is not 0, `cmp` leaves the carry set and `cmpeq` does not run, so the branch is taken. Proved for all four widths
  (`check_correct`): the code keeps the state relation, memory and fuel, leaves the address in r12, and branches exactly when
  `b + imm + n` passes the end of memory.
- **Load and store** at `r5 + r12`: `ldrb`, `ldrh`, `ldr` and `ldrd r0, r1, [r5, r12]` into r0:r1, then `strd` into the register
  block (with `mov r1, #0` for the narrow ones); `strb`, `strh`, `str` and `strd` from the pair `ldrd` took from the block. The model
  gives `ldrh`, `ldr`, `ldrd`, `strh`, `str` and `strd` a step only at an aligned address, under ARMv6K and ARMv7-A alike, whatever
  `SCTLR.U` says. So an access of n > 1 bytes first tests the address, `tst r12, #n-1; bne` the hand-over (`align_code`), and the
  memory base r5 is 8-aligned; the hand-over's step serves unaligned accesses. One instruction does the whole store, so no
  instruction is fetched from memory the store has just written. `load_correct` and `store_correct` in
  `hol/tr/arm32/arm32MemScript.sml` take the state relation to the one NTL's `NLoad` and `NStore` leave, for every width; a store
  writes the instance's bytes and leaves the rest of memory alone.
- **`XGoto`** is `b`, or nothing when the target comes next. **`XBranch r`** is `ldrd` of both halves, `orrs r0, r0, r1`, `bne` and
  `b`; right after a compare that set r, a conditional branch on the compare's flags.
- **`XJump r`** (`jr`): the target's two words, `code_len` into r12 a byte at a time (`mov` and three `orr`), `cmp r1, #0;
  cmpeq r0, r12; bhs` the hand-over, then `add r12, pc, r0, lsl #2; bx r12` into a table of `b` instructions, one per pc. Reading
  pc in ARM mode gives the instruction's address plus 8, and `bx` comes between, so the table starts right after the `bx` with no
  padding. The L3 step library does not step `add pc, ...`, hence `bx`; the table's addresses are word
  aligned, so `bx` stays in ARM mode. The table needs no relocation, so the code is position-independent. `goto_correct`,
  `branch_correct` and `jump_correct` are in `hol/tr/arm32/arm32ExitScript.sml`.
- **`XHalt`, `XTrap`**: handed over.

`ins_correct` in `hol/tr/arm32/arm32InsScript.sml` is backend B's lemma of the same name: from a state in `arm32_rel` at an
instruction's code, the code ends after itself in the state the instruction's operations leave, or at the hand-over in the state it
started from. An access's code is the bounds check, the alignment test and the access, both tests branching to the hand-over. What
the code may write is the instance's memory and the register block (`out`); every other byte, the code among them, is left alone.
The lemma assumes the memory base 8-aligned. `Jal` is translated when the return pc is below 2^31, so that `NLi`'s sign extension
gives it.

`block_correct` in `hol/tr/arm32/arm32BlockScript.sml` is backend B's block lemma. The block at pc i charges a path of up to 255
instructions at once (the charge's immediate is 8 bits), i and then the target of every exit with only one, and ends with a hand-over
per instruction: the refund of the fuel from that instruction on, the pc into r0 (`mov` and three `orr`), and `b` to the shared
code's call of `step`. A `jr` within the code goes to the shared table with its pc in r0. From the block of the state's pc, the
machine reaches the code of another pc after at least one step, or a hand-over, for any choice of path lengths. The first version
has no compare-and-branch fusion and no likely targets for `jr`.

A conditional branch reaches as far as `b`, 32 MB either way, so unlike on Arm64 no code size changes the shape of a branch. The
proofs place every position below 2^22 words (16 MB), where any branch reaches any other; a program whose code would be larger gets
the shared code alone, which hands over every instruction.

## Calling convention and the hand-over

The function `nftr` writes for a program is, in C, `void NAME(nf_state *k, void (*step)(nf_state *))` (`nf_native_fn` in `nf_vm.h`), under AAPCS in ARM mode: k
arrives in r0 and `step` in r1. It runs on the control block `nf_vm.c` lays out, whose fields are 64-bit whatever the host: pc at
k, fuel at k + 8, status at k + 16, and the register block, the memory and the memory size at k + 32, k + 40 and k + 48 (low words, on
a 32-bit host).

- **Entry**: 48 bytes of stack, k and `step` at sp and sp + 4, and r4 to r8, r10, r11 and lr above them, so sp stays 8-byte aligned as
  AAPCS asks at a call; r9 is never touched. Then the status test, and the reload: r4, r5, the fuel into r6:r7, and the four limits
  from the memory size; then the dispatch, which goes to the block for the pc through the table, or to the hand-over when the pc is
  not below the code's length.
- **Hand-over**: the pc from r0 into k (high word 0), r6:r7 into k + 8, then `mov r0, r12; mov r1, #0; ldr r12, [sp, #4]; blx r12`.
  A pc the dispatch could not place is already at k and only the fuel is stored. The step
  `nf_vm.c` passes is `nf_pk_step(uint64_t k)` cast to that type; on a 32-bit host its argument takes r0 and r1, so r1 is cleared and
  the call is right for either signature. `blx` with a register switches to Thumb when `step`'s address has bit 0 set, so `step` may be
  compiled either way, and returns to ARM through `bx lr`. On return, reload the fuel and the limits, and if the status at k + 16 is
  `Running` (0), go to the block for the pc at k through the table.
- **Exit**: when the status is not `Running`, the caller's registers back from the stack, sp up by 48, and `bx lr`, which returns to
  ARM or Thumb callers alike.

`arm32_run_correct` in `hol/tr/arm32/arm32RunScript.sml` is backend B's run theorem. A call of `arm32_words cov p`, with a control
block at k that holds any machine state, returns with the control block holding the state the machine stops in after its fuel, the
world that run leaves, and the caller's pc, sp, r9 and r4 to r8, r10, r11 back. It holds for any program, fuel and choice of path
lengths, and assumes `vm_call_ok`, `lay_ok` (alignment and no overlap between the control block, the register block, the memory, the
48 bytes of stack and the code) and `inv_ok`. The code is 53 words of shared code, the 9-word dispatch, the table, then the blocks.
A program whose last instruction runs off the end of its code hands that instruction over, and the machine traps `BadPc` on it
(`last_falls_off`, `falls_off_step`).

`arm32_nums_thm` in `hol/tr/arm32/arm32EmitScript.sml` gives the same words as numbers: `arm32_words cov p = MAP n2w (arm32_nums cov
p)`, where `arm32_nums` builds each instruction's encoding with plain arithmetic, so it evaluates without the model's encoder. Each
piece of code has its number function and a lemma that the numbers are the model's encodings.

**The program that writes the code.** `nftr-arm32 NAME < program.nfb > name.S` writes one ARM-mode function, as backend B's `nftr`
does: the bytecode, its length, its modules and the mark `nftr-a32`, then the function's words. It is in `hol/tr/arm32/nftr/`:

- `arm32NftrScript.sml` chooses the blocks (where they start and how far they run, as backend B chooses them), lays them out, reads
  the file and writes the text. `f_nums_thm`: its numbers, computed from the decoded instructions and a vector of block starts, are
  `arm32_nums`. `nftr_thm`: when it writes code, the file's bytecode comes first, and the words after the label are `arm32_words
  cov p` for the program the machine's `parse` loads from the file, for some `cov`.
- `arm32NftrProgScript.sml` is the program. `nftr_semantics`: run on a file, it writes what the HOL function says.
- `compiled/` compiles it to Arm64 in the logic with CakeML's compiler, so it runs on the machine that builds the code
  (`arm32NftrCompiledScript.sml` joins the two theorems, as backend B's `nftrCompiled` does).

**Running it.** `bench/run_arm32.sh` writes the code for the eight programs of `bench/a64/`, `sel.nfahr` among them, with `nftr-arm32` and runs each in Unicorn
(QEMU's CPU), as an ARM1176 (ARMv6K) and as a Cortex-A15 (ARMv7-A), in user mode, from the program's start with every fuel from 0 to
59. `vm_step` is the VM's own: where the code calls the step's address, the harness copies the control block, the register block and
the memory to a native instance, runs `nf_step` on it, copies them back, and overwrites r0 to r3 and r12 as a call may. The whole
final state (pc, fuel, status, halt value, registers, memory and the host's calls) is compared with `nf_run_slow`, and the code must
return with sp, r9, r4 to r8, r10 and r11 as they were. All agree. A run is not a proof: the check is that the emitted bytes, the
emulator and the theorem's assumptions about the call fit together. A real 32-bit `vm_step` does not exist yet: `vm.pnk` is
written for 64-bit words, so CakeML's 32-bit ARM target cannot compile it as it is.

The proof's assumption about the call is backend B's `vm_call_ok`, in AAPCS's terms: a call of the address on the stack, with r0 the
control block holding a running state, returns with it holding the state that one `step` leaves, and the world that step leaves; it
keeps r4 to r11, sp, this function's stack and its code. Which `nf_pk_step` the 3DS links is a separate question. CakeML's ARM
encoder uses no instruction ARMv6K lacks for integer code, but its theorem is stated for ARMv7-R, so on the 3DS the step is trusted
until that is checked or the theorem restated for ARMv6K.

## The proof

The model is Anthony Fox's L3 ARM in `examples/l3-machine-code/arm` of the pinned HOL4: `arm_state` with a byte memory and banked
registers, `NextStateARM`, the encoder `arm$encode`, and `arm_stepLib`, which evaluates an instruction's step from its bits under a
configuration string. Every lemma here is evaluated twice, under `"v6K,le,arm"` and `"v7,le,arm"` (ARMv6K or ARMv7-A, little-endian,
ARM mode), and the two results must agree.
The state condition `arm32_ok` adds user mode, no exception pending and the pc word-aligned.

The layers follow backend B's, in `hol/tr/arm32/`:

1. `arm32StepScript.sml`: one lemma per instruction the code uses, placed at the pc by the model's `encode` and with its register
   fields as variables (but never the pc): `NextStateARM` takes it to a named state.
2. `arm32OpsScript.sml`: where the VM's registers are (`regs_at`: the 16 pairs of words at r4), the code of each integer operation, and
   `alu_code_correct`: run from a state holding the VM state, an operation's code ends holding the state `nop_eval` gives, with the
   memory outside the register block, sp, the fuel and the limits unchanged.
3. Then constants, moves and extensions; the charge, the check, the accesses and the exits; one lemma per NTL instruction
   (`ins_correct`); the block lemma; the run theorem; the encoder as numbers; and `nftr` for ARM. These have backend B's statements with
   ARM's code.

### What carries over from backend B

- **Unchanged**: NTL and `translate_run`, block merging and its theorem, the choice of where blocks start and how far they run, and
  the shape of the run theorem and of its assumptions (`vm_call_ok`, `lay_ok`, `inv_ok`).
- **Same statement, new proof**: everything that names an instruction: step lemmas, the lowering of each NTL operation, the charge, the
  check and the exits, and the encoder. The block and run layers in `hol/tr/a64/` mix the induction over a block, which is
  processor-independent, with Arm64's branch ranges and code layout. Once that induction is stated over an abstract next-state relation
  and a lemma per operation, both backends, and one for x86-64, can share it; until then the ARM layers are written alongside, in the
  same shape, so that the split can be made with both in view.
- **New on ARM**: the register block as the home of the VM's registers, which removes the register write-back from the hand-over and
  makes every operation's lemma about memory; 64-bit values as pairs, so every arithmetic lemma is about carries between words; and
  conditional execution, so a step lemma has two cases, the condition holding or not.

## Open decisions

1. **Unaligned accesses.** Handed over after a `tst` of the address, as proposed above, which needs nothing of `SCTLR`; or accesses
   made of bytes, which never hand over but cost more on every access.
2. **The hand-over's step on the 3DS**: CakeML's ARM output, once checked for ARMv6K, or the C runtime's, trusted.
3. **Division**: handed over, as proposed, or a proved software division in the block.
4. **Registers across a block**: after the first measurements.
