# Backend P: NTL to 32-bit PowerPC

Backend P translates NTL straight to 32-bit PowerPC for the Wii, whose processor, Broadway, is a PowerPC 750CL. It follows backend B
(NTL to Arm64, `hol/tr/a64`, described in `translator.md`): the same NTL, the same blocks, the same hand-over for what it does not do
natively, and a proof against a model of the processor. Neither CakeML nor L3 has a PowerPC target, so the model is HOL4's older one,
`examples/machine-code/instruction-set-models/ppc`. The HOL theories are in `hol/tr/ppc`.

Two things make this backend unlike B. The machine's registers are 64-bit and Broadway's are 32-bit, so every NTL register is a pair of
general registers and every integer operation is a short sequence. And the model is small, has bugs, and specifies fewer instructions
than the processor has, so the code is written in the instructions it gets right.

## The model

The model is Myreen's, written for the decompiler work in `examples/machine-code`. It has a decoder from 32-bit words, written from the
manual's bit patterns, and a semantics in a state monad.

**State.** A triple `(ppc_reg -> word32) # (ppc_bit -> bool option) # (word32 -> word8 option)`:

- registers: the 32 general registers `PPC_IR 0..31`, the link register, the count register and the pc;
- status bits: the carry `PPC_CARRY` (XER[CA]) and the four bits of CR0 (`PPC_CR0 0..3`: LT, GT, EQ, SO). There is no CR1 to CR7, no
  XER[SO] or XER[OV], no MSR and no special-purpose register but LR and CTR;
- memory: a partial byte map. An address that maps to `NONE` is not in the model, and any access to it has no next state.

A status bit can be `NONE`: unknown. Reading an unknown bit has no next state either. So an instruction the model leaves a bit unknown
after can only be followed by code that does not read it.

`PPC_NEXT : ppc_state -> ppc_state option` is one step: it fetches four bytes at the pc, decodes them, and runs the instruction. It has
no next state when the pc is not a multiple of 4, any of the four bytes is outside the model, the word does not decode, or the
instruction fails.

**Endianness.** Big-endian throughout. A 2- or 4-byte load assembles its bytes most significant first (`bytes2word [x3; x2; x1; x0]`,
`x0` at the address), a store writes the reversed `word2bytes`, and the fetch reads the word at the pc with its first byte as the
most significant. This is Broadway's order (the 750CL has no little-endian mode that the Wii uses).

**Alignment.** A 2-byte access must be at an even address and a 4-byte one at a multiple of 4, or the instruction has no next state.
Broadway itself allows most unaligned integer accesses; the model is stricter, which is safe but means an access at an address not
known to be aligned must be made of byte accesses.

**Instructions.** The abstract syntax has 82 instructions. Those the model gives a semantics:

| Kind | Instructions |
|---|---|
| add, subtract | `add`, `addi`, `addis`, `adde`, `addze`, `subfc`, `subfe`, `subfic` |
| multiply, divide | `mullw`, `mulli`, `divwu` |
| logical | `and.`, `andc`, `andi.`, `andis.`, `or`, `orc`, `ori`, `oris`, `xor`, `xori`, `xoris`, `nand`, `nor`, `eqv`, `extsb`, `extsh` |
| shift | `slw`, `srw`, `sraw`, `srawi` |
| compare | `cmpw`, `cmpwi`, `cmplw`, `cmplwi`, `cror` (CR0 bits only) |
| load, store | `lbz`, `lhz`, `lha`, `lwz` and their indexed forms; `stb`, `sth`, `stw` and their indexed forms |
| branch | `b`, `bl`, `bc` (on a CR0 bit), `blr`, `bctr`, `bctrl` |
| special registers | `mflr`, `mtlr`, `mtctr`, `mr` |

Given no semantics (any of them has no next state): `divw`, `rlwinm`, `mfcrbit`, and every floating-point instruction. Not in the
syntax at all: `mulhw`, `mulhwu`, `addc`, `addic`, `subf`, `neg`, `cntlzw`, `rlwimi`, `mfcr`, the byte-reversed loads and stores
`lwbrx`, `lhbrx`, `stwbrx`, `sthbrx`, and the update forms (`lwzu`, `stwu`).

**Where the model is wrong, or weaker than the processor.**

1. *Shift directions are swapped.* The model gives `srw` an arithmetic shift (`x >> n`) and `sraw` and `srawi` a logical one
   (`x >>> n`). In HOL4 `>>` is `word_asr` and `>>>` is `word_lsr`, and the model's x86 sibling uses them that way round. The
   architecture is the reverse: `srw` is logical and `sraw` arithmetic. Reported upstream as
   [HOL issue 2258](https://github.com/HOL-Theorem-Prover/HOL/issues/2258).
2. *`lha` does not sign-extend.* It loads as `lhz` does.
3. *`bc` ignores the count register.* Branch-on-condition reads BO bits 4 and 3 only; with BO bit 2 clear, the processor decrements
   CTR and tests it, and the model does not. Correct for BO = 4 (branch if false), 12 (branch if true) and 20 (always), the only ones
   the backend uses.
4. *Carry is not set where the processor sets it.* `subfc`, `subfic`, `sraw` and `srawi` set CA on the processor; the model makes it
   unknown. Only `adde` and `subfe` set it to a known value, and both read it first. So from any state the model can reach, CA is
   unknown or set by `adde`/`subfe` from an earlier known CA: in practice it cannot be used. CR0's SO bit is likewise always unknown.
   These are weaker, not wrong: the model allows fewer runs than the processor.
5. *The `BI` field is cut to 2 bits*, so `bc` on CR1 to CR7 decodes as a branch on CR0. The backend only branches on CR0.
6. `divwu` by zero gives `n2w (x DIV 0)`, which HOL leaves unspecified; the processor's result is undefined too. The backend never
   divides by zero.

**What backend P proves against.** `hol/tr/ppc/model` is a copy of the model's semantic theories (`ppc_coretypes`, `ppc_ast`,
`ppc_seq_monad`, `ppc_opsem`, `ppc_decoder`, `ppc_`) with item 1 corrected: three lines of `ppc_opsemScript.sml`, marked with a comment citing
[HOL issue 2258](https://github.com/HOL-Theorem-Prover/HOL/issues/2258). Its README lists them,
and `diff -r` against HOL's directory shows nothing else. That correction is the only change, and it is part of what is trusted. There
are **no extensions**: every instruction the backend uses is one the model specifies, and items 2 to 6 are avoided rather than fixed.
The rest of what is trusted is the model itself (its decoder patterns and its semantics for the instructions in the tables below)
and the claim that it describes Broadway for those instructions.

**Is it enough for NTL's integer operations?** Yes, all of them but `mulhu` and division, without extensions, at some cost in
instructions:

- Without `addc` and `subfc`'s carry, a 64-bit add or subtract computes the carry from the low words with logical operations.
- Without `mfcr` or `cntlzw`, comparisons give 0 or 1 by computing the borrow's top bit and spreading it with `srawi`, with no branch.
- Without `rlwinm` there is no shift by a constant but `srawi`; `slw`, `srw` and `sraw` take their amount from a register, and the
  6-bit amount they use (0 to 63, giving 0 or the sign from 32 up) is what makes the 64-bit shifts short.
- Without `mulhwu`, a 64-bit multiply needs the high half of a 32 × 32 product from four 16-bit products, and `mulhu` sixteen.
- Without `divw`, and with no 64-bit divide on any 32-bit PowerPC, division is a loop.

**Extensions worth proposing**, each a few lines in `ppc_opsem` and one pattern in the decoder, each checked against the 750CL manual,
none used yet:

| Extension | Gain |
|---|---|
| `addc`, and CA from `subfc`/`subfic` | 64-bit add and subtract in 2 instructions instead of 9 |
| `mulhwu` | 64-bit multiply in 7 instructions instead of about 30; `mulhu` natively |
| `lwbrx`, `stwbrx`, `lhbrx`, `sthbrx` | little-endian loads and stores in 1 or 2 instructions instead of a byte loop |
| `rlwinm` | shifts and masks by constants |
| `cntlzw` | `eq` in 3 instructions |

## Registers

NTL has 16 registers of 64 bits; Broadway has 32 general registers of 32. The SysV PowerPC ABI (and the EABI devkitPPC uses on the
Wii) reserves r1 (the stack), r2 and r13 (small-data anchors). A pair is written hi:lo below, hi the most significant word.

The VM's registers stay in their block in memory, the one the control block points to: register j is a native big-endian 64-bit
word, hi at r + 8j and lo at r + 8j + 4, which is how the C side (`nf_state`) already reads it on a big-endian host. A block loads
the registers its instruction reads into staging pairs, computes in scratch registers, and stores the one it writes: two `lwz` per
read, two `stw` per write. Keeping some of them in registers is a later choice per program; the operation lemmas are stated for any
registers, so nothing in them depends on it.

| What | PowerPC | |
|---|---|---|
| control block k | r31 | from r3 on entry |
| the register block | r30 | from k + 36, the low word of its address at k + 32 |
| `vm_step` | r29 | from r4 on entry |
| fuel | r27:r28 | |
| the table of blocks | r26 | the address of the body's word 3, from `bl` and `mflr` |
| staging b, c and the destination a | r14:r15, r16:r17, r18:r19 | |
| scratch t0 to t4 | r20 to r24 | |
| reserved | r1, r2, r13 | ABI |

Every register the body uses is callee-saved, so they survive the call of `vm_step`, and the prologue saves them for the caller. r0 is
not used: in `addi` and as an address base it reads as 0.

**Fuel.** The machine's fuel, all 64 bits, is in r27:r28. A block's first six instructions compare it with the block's cost and
subtract it, or hand the instruction over when it does not cover it. The shared code loads it from k + 8 before the first block and
stores it back at a hand-over, so the hand-over sees the machine's fuel exactly.

**Bounds.** Loads and stores of the VM's memory are handed over for now. When they are native: memory is under 2^31 bytes on the
Wii (24 MiB of MEM1, 64 MiB of MEM2), so an effective address is in bounds only if its high word is 0: `cmpwi` on it, then `cmplw`
of the low word against the size less the width.

## The ABI, and 64-bit values in register pairs

The native function is `void fn(nf_state *k, void (*step)(nf_state *))`, called by the C runtime under the SysV PowerPC ABI:

- arguments in r3 to r10, so k in r3 and the hand-over in r4; return value in r3 (and r3:r4 for a 64-bit one, high word in r3);
- r14 to r31 and CR2 to CR4 callee-saved, so the function saves what it uses of them in its frame; r0, r3 to r12, CTR, XER and CR0,
  CR1, CR5 to CR7 caller-saved;
- LR saved by the callee in the caller's frame, at 4(r1); a frame starts with the back chain, made by `stwu r1, -n(r1)`, and the stack
  is 8-byte aligned on the EABI (16 on SysV);
- a 64-bit argument takes an aligned pair, r3:r4, r5:r6, r7:r8 or r9:r10, high word in the lower-numbered register.

The backend's pairs follow the last rule: hi in the lower-numbered register, as the C compiler would place a `uint64_t`. A call to the
hand-over is an ordinary call through CTR (`mtctr`, `bctrl`), with k in r3.

The model has no `stwu` and no `mfcr`/`mtcrf`, so the prologue and epilogue (frame, saving LR and r14 to r31) are outside what is
proved, as is the call itself: the proof is about the function's body from the state the prologue makes, and the call is a step
outside the model, as in backend B.

The prologue is `mflr r0; stwu r1,-80(r1); stw r0,84(r1); stmw r14,8(r1)`, and the epilogue `lmw r14,8(r1); lwz r0,84(r1); mtlr r0;
addi r1,r1,80; blr`. The frame keeps r14 to r31 at 8 to 79, and LR in the caller's frame. Neither touches r3 or r4, so the body starts
with k and the hand-over where the caller put them, and it leaves by a branch to the word after it, the epilogue's first.

## Endianness

NTL's memory is little-endian: `load_le` and `mem_write` in `hol/machineScript.sml` put the least significant byte at the lowest
address. Broadway and the model are big-endian. So `NLoad` and `NStore` cannot be one `lwz` or `stw`: in the model's instructions a
little-endian access is made of `lbz`/`stb` and shifts, which also takes care of the model's alignment rule. A 64-bit load is eight
`lbz` and the shifts and ors to place them; `lwbrx`/`stwbrx` (an extension, above) would make it two instructions.

Everything else is order-free: the operations work on register values, and an NTL register in memory is stored the host's way, which
only the backend's own code and the C side read.

**The VM on a big-endian host.** The hand-over runs the VM's step on the same host, so the VM must be right big-endian too:

- `web/nf_vm.c`, the VM in C, is order-free. Memory is read and written a byte at a time, least significant first (`nf_load`,
  `nf_store`); instructions are decoded from bytes; registers and the state are native integers; the float operations reinterpret a
  `uint64_t` as a `double` through a union of the same width, which does not depend on the order. It runs big-endian unchanged.
- `hol/vm/rt/nf_vm.c`, the C side of the CakeML-compiled VM (`nf_pk_step` and the rest), is not. It writes the control block's words
  (the pointers and sizes at k + 32 to k + 112) and the capability table with `put64`, least significant byte first, and `vm.pnk`
  reads them with `lds`, a native word load. On a big-endian target those disagree. `nf_sys_run`'s table of control blocks is the same.
  `@host` and `@hostio`'s scratch buffers are fine: `vm.pnk` writes and reads them with `store_le`/`load_le`, as `get64`/`put64` do.
  The fix is to write those words natively (`memcpy` of a `uint64_t`), and keep `get64`/`put64` for the buffers.

On the Wii the second point does not arise yet, because `nf_pk_step` does not exist there: it is Pancake compiled by CakeML, and
CakeML has no PowerPC target. That is the hand-over's real problem, below.

## The hand-over

In backend B, what the native code does not do (floats, host calls, `halt`, traps, a block the fuel does not cover) goes to
`nf_pk_step`, the proved single step, through the instance's control block. On the Wii there is no `nf_pk_step`, and the Pancake VM
is 64-bit throughout (`hol/vm`), so even a CakeML PowerPC target would need a 32-bit VM. The routes:

- (a) The C VM's step, `web/nf_vm.c`, compiled for Broadway. It runs big-endian (above). It is not proved, so it becomes trusted.
- (b) Do natively what can be: `halt` and every trap are writes of the status, the pc and the halt value to the control block and a
  return, proved like any other block; a block the fuel does not cover is the same, with `OutOfFuel`. Host calls are calls into the
  C host, trusted in every backend. That leaves floats, and division and `mulhu` until they are native.
- (c) For floats, the same choice as backend B's: call proved software floats, once there is a 32-bit build of them, or the C VM's
  float functions meanwhile.

Proposed: (b), with (a) for floats, division and `mulhu` at first, so that the trusted step on the Wii is only the arithmetic the
model cannot express. The control block and register block are the same as on Arm64 (`nf_state`), written natively.
The control block keeps its layout: pc at k, fuel at k + 8, status at k + 16 (0 is `Running`), halt value at k + 24, and the register
block, memory and memory size at k + 32, k + 40 and k + 48, each a 64-bit word. Big-endian, a 64-bit word's low half is the second
word, so the 32-bit pointers the code loads are at k + 36, k + 44 and k + 52, and the high halves must be 0.

## The body

`ppc_words p` is the body of the function for program p, in 32-bit words:

| Words | What |
|---|---|
| 0 to 3 | k and `vm_step` to r31 and r29; `bl` to word 3 and `mflr`, for r26 |
| 4 to 9 | out, by a branch to the word after the body, when the status at k + 16 is not 0 (`Running`) |
| 10 to 20 | the register block and the fuel from the control block, and the pc; a pc in the code goes on to 21, any other to 33 |
| 21 to 27 | the table entry for the pc, an offset from word 3, to CTR, and `bctr` to the pc's block |
| 28 to 32 | the hand-over: the pc in t0 and the fuel to k and k + 8 |
| 33 to 36 | the call of `vm_step` with k in r3, through CTR; then back to 4 |
| 37 on | the table, a word for each pc; then the block of each pc |

A pc's block does its instruction natively when it can: `li`, `mov`, the extensions, the integer operations in the table below,
`sel`, `jmp`, `jal`, `bnz` and `jr`. `bnz` ors the register's two words, compares with 0 and branches to the block of the next
pc or of its target. `jr` checks that the register holds a pc of the code (high word 0, low word below the code's length) and
branches to the jump at 21, which finds that pc's block in the table; when it does not, the block gives back the fuel it took and
hands the instruction over, and `vm_step` traps it. Any other instruction, and any instruction the fuel does not cover, goes to the hand-over. A block's branches reach 2^23
words. A program whose body would be longer gets the shared code alone, with no pc in the code, so
every instruction is handed over.

`ppc_run_correct` (`ppcRunTheory`): from word 0 with k in r3 and `vm_step` in r4, on a control block that holds a machine state and
memory laid out as `lay_ok` says (the body, the control block, the register block and the VM's memory apart and inside the address
space), the model's steps, with the calls of `vm_step` between them, reach the word after the body. The control block then holds
the state `run` stops in with fuel + 1 steps, the world is the one that run leaves, the body is unchanged, and r1, r2 and r13 are as
they were. It holds for every program and every fuel. The status codes are hol/vm's (`st_code`, those of `web/nf_vm.h`), so
the facts the loop needs of them, 0 for `Running` and not 0 otherwise, are proved (`st_code_ok`). The one assumption is `vm_call_ok`: a call of `vm_step` runs one machine step
on the control block, returns to LR, keeps what the ABI says a callee keeps, and leaves the body alone. The steps between are
`PPC_NEXT`'s, and a call is a step of its own (`sys`), as in backend B.

## Layers

As in `hol/tr/a64`:

| Theory | What it is | Status |
|---|---|---|
| `model/` | the model's semantic theories, shift directions corrected | done |
| `ppcEnc` | `enc`, the encoding of each instruction used, and `dec_ok_thms`: the model's decoder gives each one back, for any registers and immediates | done |
| `ppcStep` | `alu`: what each register-to-register instruction computes; `exec_alu` (the model's semantics agrees), `step_alu` (`PPC_NEXT` runs one from its encoding), `nexts_alus` (a list of them, placed one after another) | done |
| `ppcOps` | the code of each integer operation on register pairs, and its lemma | done |
| `ppcSl` | `run_sl`: straight-line code with `lwz` and `stw`, as a function, and `nexts_sl`: `PPC_NEXT` runs it from its encoding | done |
| `ppcBlock` | the register plan, the register block (`regs_in`), the fuel check, an instruction's body on the in-memory registers | done |
| `ppcCode` | `block`: the code for a pc, the fuel check, the body and a hand-over stub; `block_correct`, its run | done |
| `ppcRun` | `ppc_words`: the body of the function for a program; `ppc_run_correct`, a run of it for any program and fuel | done |
| `ppcEmit` | `ppc_bytes`: the function's bytes, each word big-endian: the prologue, `ppc_words`, the epilogue | done |
| `nftr/` | `nftr-ppc`: `ppcFbytes` (the bytes from the file's instructions, where blocks start computed once; `f_bytes_thm`), `ppcNftr` (`nftr_thm`, `nftr_accepts`), `ppcNftrProg` (the CakeML program and `nftr_semantics`), `compiled/` (`nftr_compiled_correct`: the program compiled to Arm64 in the logic writes `ppc_bytes`) | done |

## The integer operations

Every operation reads its sources' pairs, computes in scratch registers, and writes the destination last, hi then lo, from scratch
only. So it is right whether or not the destination is one of the sources, and its lemma needs only that the scratch registers are
distinct from each other and from the registers named, and that the destination's halves differ. The lemma says the destination pair
gets what `alu_eval` (or `ext_eval`) gives, and every register but the destination and the scratch keeps its value. None branches and
none reads CR0 or CA, so the model's unknown bits do not matter. With `nexts_alus`, `PPC_NEXT` runs each one from its encoding.

| NTL | Instructions | How |
|---|---|---|
| `li` | 3 | `lis`, `ori` for the low word; `li` 0 or −1 for the high |
| `mov` | 4 | |
| `add` | 9 | carry = top bit of `(b && c) \|\| ((b \|\| c) && ~(b + c))` on the low words, as 0 or −1 by `srawi 31`, subtracted from the high sum |
| `sub` | 9 | borrow = top bit of `(~b && c) \|\| (~(b ?? c) && (b − c))`, added to the high difference |
| `and`, `or`, `xor` | 4 | one per word |
| `ltu` | 16 | the borrow out of the 64-bit subtraction |
| `slt` | 21 | the top bit of `d ?? ((b ?? c) && (d ?? b))`, d the high word of b − c |
| `eq` | 10 | `x \|\| −x` has its top bit set unless x = 0 |
| `shl`, `shr` | 10 | each word shifted by n, by 32 − n and by n − 32 (as n xor 32), or-ed: the 6-bit shifts give 0 where a part does not apply |
| `sra` | 14 | as `shr`, with the sign part masked off below 32 |
| `sext8`, `sext16`, `sext32` | 4 | `extsb`/`extsh`/`mr`, then `srawi 31` for the high word |
| `zext32` | 3 | |
| `sel` | 10 | t0 = −1 when b ≠ 0, else 0, as in `eq`; then `(c && t0) \|\| (d && ~t0)` on each word, d loaded into the destination pair first |
| `mul` | handed over | natively ~30 instructions in the model's set, 7 with `mulhwu` |
| `mulhu`, `divu`, `remu`, `divs`, `rems` | handed over | no 64-bit multiply-high or divide on a 32-bit PowerPC |
| `cadd`, `csub`, `cmul` | handed over | as in backend B |

The lemmas are `add_ok` and the rest in `ppcOpsTheory`, and `codes_ok` says each code is made of instructions the model decodes and
`ppcStep` covers. They are proved by running the code one instruction at a time on symbolic registers, each value worked out from
the registers before it, and bit-blasting the 64-bit identity; `add` goes through its carry as the comparison `bl + cl <+ bl`
(`carry_w`, `pair_add`), which the bit-blaster takes much faster than the carry written out. None uses a cheat or an oracle.

`dec_ok_thms` are proved the same way for every instruction: the decoder is a trie over the word's bits, and the proof walks it on
`enc`'s output, splitting on a field bit only where a branch of the trie tests one.
