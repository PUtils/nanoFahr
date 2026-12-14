# NTL to IA-32

NTL (docs/design/translator.md) translated straight to 32-bit x86 machine code, proved against HOL4's IA-32 model, for the 32-bit x86
builds OpenDoctrines ships: Windows x86 (MSVC), Linux i686, Android x86 (NDK clang) and DOS (DJGPP, `i586-pc-msdosdjgpp`). CakeML
has no 32-bit x86 target, so backend A (Pancake through CakeML) cannot reach these machines, and this backend is direct, in the shape
of backend B (`hol/tr/a64/`). It lives in `hol/tr/ia32/`.

Every instruction the code uses is one the Intel 80386 has. DOS builds are for the i586, which has no `cmov`, and the code needs none.

## The model

`examples/machine-code/instruction-set-models/x86` in the pinned HOL: Magnus Myreen's IA-32 model, written before L3 and used for his
decompiler and the verified Lisp of 2009. It is small: about 1,100 lines of definitions over five theories.

**State.** A tuple `(r, eip, eflags, m, i)`:

- `r : Xreg -> word32`, the eight registers EAX, ECX, EDX, EBX, ESP, EBP, ESI and EDI.
- `eip : word32`.
- `eflags : Xeflags -> bool option` for CF, PF, AF, ZF, SF and OF. `NONE` is a flag the last instruction left undefined; an
  instruction that reads a `NONE` flag fails.
- `m : word32 -> (word8 # x86_permission set) option`, a flat 32-bit byte memory, partial, with read, write and execute permission
  per byte. A read of a byte that is not there or not readable, a write of one not writable, and the fetch of an instruction byte
  not readable and executable all fail. There are no segments, no paging and no alignment check; 32-bit accesses are four byte
  accesses, little-endian.
- `i`, an instruction cache with the same type as memory. `X86_NEXT_REL` lets any step first refill or drop any of its bytes
  (`X86_ICACHE`), so code that writes over itself is modelled as the hardware allows. A fetch reads the cache before memory.

**Step.** `X86_NEXT s` reads 20 bytes at eip, decodes them with `x86_decode` (a table of about 100 encodings, matched bit by bit),
checks that the instruction's own bytes are there, and runs it with `x86_execute`, a monad in which any failure makes the whole step
`NONE`. There is no exception model: a divide error, a missing byte or an undefined flag read is a step that does not exist. Prefixes:
`lock` and the two branch hints, nothing else.

**Instructions.** All on 32-bit operands, with a register, an immediate or a memory operand `[base + scale * index + disp]`:

| Kind | Instructions |
|---|---|
| Arithmetic and logic | `add`, `adc`, `sub`, `sbb`, `and`, `or`, `xor`, `cmp`, `test`; `inc`, `dec`, `not`, `neg` |
| Shifts | `shl`, `shr`, `sar` by 1 or by an 8-bit immediate |
| Multiply and divide | `mul r/m32` (EDX:EAX := EAX * src, unsigned), `div r/m32` (unsigned, EDX:EAX by src; fails when the quotient does not fit or src is 0) |
| Moves | `mov` (register, memory, immediate), `cmov` on E, NE, S, NS, A, NA, B, NB, `lea`, `xchg`, `xadd`, `cmpxchg` |
| Bytes | `mov r/m8, r8`, `mov r/m8, imm8`, `movzx r32, r/m8`, `cmp` on bytes, `dec r/m8` |
| Stack | `push`, `pop`, `pushad`, `popad` |
| Control | `jmp` (relative, register, memory), `jcc` on E, NE, S, NS, A, NA, B, NB, `call` (relative, register, memory), `ret`, `ret imm16`, `loop`, `loope`, `loopne` |

**Flags.** `add`, `sub`, `cmp` set all of CF, OF, ZF, SF and PF; the logic operations and `test` set ZF, SF and PF and clear CF and OF.
`adc` and `sbb` set CF, ZF, SF and PF exactly and leave OF undefined. `inc`, `dec` and `neg` leave CF or OF undefined, `neg` both.
Shifts, `mul` and `div` leave every flag undefined. AF is never defined. Undefined is a safe over-approximation of the hardware: a
proof cannot use a flag the model does not pin down.

**What it does not have.** 16-bit operands (the `66` prefix), so no 16-bit load or store; `imul` and `idiv`; `cdq`; `movsx` and
`movzx` from 16 bits; `setcc`; the signed conditions L, GE, LE, G and O, NO, P, NP, in `jcc` and `cmov`; shifts by CL; `shld`,
`shrd`, `rol`, `ror`, `rcl`, `rcr`; `bt`, `bsf`, `bsr`; string instructions; `enter`, `leave`; x87, MMX and SSE.

**What it gets wrong.** Three places where the model is not the hardware, none of which this backend uses:

1. The 8-bit registers 4 to 7, AH, CH, DH and BH, are read from the wrong registers (`read_reg_byte` takes encoding 4 from EDX's
   second byte, where the hardware has EAX's), and an 8-bit register as destination fails. The code reads and writes only AL, CL,
   DL and BL as bytes, and only through `mov` to memory and `movzx`.
2. A shift by an immediate is by the immediate sign-extended to 32 bits, not masked to 5 bits as the hardware does. They agree for
   counts 1 to 31, the only ones the code uses.
3. `div` asserts that the quotient fits, which is the hardware's divide error, but the model has no exception for it; the code only
   divides when the quotient fits.

**Is it enough for NTL's integer operations?** Yes, without changing the model. NTL's values are 64-bit, so every operation works on
two halves; each NTL integer operation is a short sequence of 32-bit instructions the model has:

| NTL | IA-32, on the two halves |
|---|---|
| `add`, `sub` | `add` then `adc`; `sub` then `sbb` |
| `and`, `or`, `xor` | the same, on each half |
| `mul` (low 64 bits) | three `mul`: the low halves' full product, and the two cross products' low halves added to its high half |
| `mulhu` | four `mul`, with `add` and `adc` gathering the carries of the middle column |
| `ltu` | `cmp` on the low halves, `sbb` on the high ones: CF is the 64-bit borrow; then `sbb eax, eax` and `and eax, 1` |
| `slt` | as `ltu`, with the sign bits of both high halves flipped first by `xor` with 0x80000000 |
| `eq` | `xor` each half, `or` the two, then `cmp eax, 1` (CF exactly when it was 0), `sbb`, `and` |
| `sel` | `or` of the condition's halves, `cmp eax, 1` and `sbb eax, eax`: all ones when it is 0; then each half of the result is `c ^ ((c ^ d) & eax)`. The model has no `cmov` |
| `shl`, `shr`, `sra` by a register | the count's six low bits, tested one by one with `test` and `je`: a step of 32 moves one half into the other, a step of 16, 8, 4, 2 or 1 is a double shift by an immediate, `shl`, `shr` and `or` (`sar` for the high half of `sra`) |
| `sext8`, `sext16` | `shl` by 24 or 16, `sar` back, and the high half `sar` by 31 |
| `sext32`, `zext32` | the high half is the low half `sar` 31, or 0 |
| `li` | `mov` of the immediate to EAX and a store, then the same for its sign extension's high half |
| `mov` | two loads, two stores |
| `divu`, `remu` | when the divisor's high half is 0: two `div`, the high half then the low half with the first remainder in EDX, which cannot overflow; otherwise handed over |
| `divs`, `rems`, `cadd`, `csub`, `cmul` | handed over, as backend B hands over the checked operations |
| `load`, `store` 1 and 4 bytes | `movzx` and `mov` |
| `load`, `store` 2 bytes | two byte accesses, `shl`, `or`, `shr`: the model has no 16-bit access |
| `load`, `store` 8 bytes | two 4-byte accesses |
| comparisons for branches | `cmp` and `jcc` on E, NE, A, NA, B, NB, after `sbb` for the 64-bit ones |

The shifts are the costly line: about 40 instructions for a shift by a register, where hardware with `shld`, `shrd` and a shift by CL
needs about 8. The signed division costs a hand-over.

**Extensions, if they are wanted later.** None is made now. Each would be part of what is trusted, so the list is kept to what buys
speed on the four workloads, each a line in the decoder's table and a clause in `x86_exec`, checked against the Intel manual:

1. `D3 /4`, `D3 /5`, `D3 /7`: `shl`, `shr`, `sar` by CL, with the count masked to 5 bits; and `0F A5`, `0F AD`: `shld`, `shrd` by CL.
   Shifts by a register become 8 instructions instead of 40.
2. `0F AF /r`: `imul r32, r/m32`, low half only, flags undefined. `mul` becomes 5 instructions instead of 9.
3. `0F 9x /0`: `setcc` on B, E and L, writing a whole byte register 0 to 3, with the 8-bit register fix above.

## Registers

IA-32 has eight registers, ESP among them, and a VM register is 64 bits. Sixteen VM registers need 32 halves, so they cannot live in
machine registers. They live where the C runtime already keeps them: the instance's register block, 16 little-endian 64-bit words,
whose address the control block holds at k + 32. Each operation loads its operands' halves, computes, and stores its result's halves.
So a hand-over has nothing to write back, and nothing to reload after.

| What | IA-32 | Why there |
|---|---|---|
| r0 to r15 | `[ebp + 8a]` low half, `[ebp + 8a + 4]` high half | an 8-bit displacement reaches all 128 bytes |
| register block | EBP | callee-saved |
| control block k | EDI | callee-saved; the pc at `[edi]`, the fuel at `[edi + 8]`, the status at `[edi + 16]` |
| instance memory | ESI | callee-saved; an access is `[esi + eax]` |
| scratch | EAX, EDX, ECX, EBX | EDX:EAX for `mul` and `div`; EBX callee-saved, so saved on entry |
| stack | ESP | the C stack: the four callee-saved registers, the hand-over's address, the bounds limit |

The fuel stays in the control block, 64 bits: a charge is `sub dword [edi + 8], c` then `sbb dword [edi + 12], 0`, and CF set is
the fuel not covering it. The bounds limit for each width is computed on entry, as backend B's are, and kept on the stack.

Later, when it pays: the operands a block uses most can be kept in registers across the block, written back at its exits. That needs
the block's proof to track which halves are where; the first version keeps none.

## The calling convention

The function is `void NAME(nf_state *k, void (*step)(nf_state *))` under cdecl, which Windows (MSVC's `__cdecl`), the System V i386
ABI (Linux, Android) and DJGPP agree on:

- Arguments on the stack, right to left: on entry `[esp]` is the return address, `[esp + 4]` is k, `[esp + 8]` is step.
- EBX, ESI, EDI and EBP are callee-saved; EAX, ECX and EDX are not. The direction flag is clear on entry and exit; the code never sets
  it.
- The return value, none here, would be in EAX. The caller removes the arguments.
- Stack alignment: System V i386 as GCC and clang use it on Linux and Android asks for 16 bytes at a call, Windows and DJGPP for 4.
  The code keeps 16 at its call of step, which serves all.

Entry: `push ebp; push ebx; push esi; push edi`, load k into EDI, `[edi + 32]` into EBP and `[edi + 40]` into ESI, compute the limits,
then go to the block for the pc. Exit: `pop` the four, `ret`.

**The control block on a 32-bit host.** `nf_vm.c` writes every field with `put64`, pointers included, so the layout is the same as on
a 64-bit host: the pointer in the low half, 0 in the high half. The fields are pc at k, fuel at k + 8, status at k + 16 (0 while
running), the halt value at k + 24, and the register block, memory and memory size at k + 32, k + 40 and k + 48. The code reads the
low halves of the three pointer and size words, and both halves of fuel.

## 64-bit values

In memory, in the register block, always (above). Within one operation they are in register pairs: EDX:EAX for the first operand
and the result, ECX:EBX or a memory operand for the second. The model's two-operand instructions take a memory source, so the second
operand mostly needs no load: `add eax, [ebp + 8c]` then `adc edx, [ebp + 8c + 4]`.

The address of an access is 64 bits, the base register plus the sign-extended offset. On a 32-bit host the instance's memory is
smaller than 4 GB, so an access is in bounds only if the address's high half is 0 and its low half is at most the limit for its
width. The check is `add`, `adc` of the two halves, `jne` to the hand-over on the high half, `cmp` and `ja` on the low.

## The hand-over

As backend B's: the pc and fuel are written to the control block, step is called on k, and if the status at `[edi + 16]` is still
`Running`, the code goes to the block for the new pc through the `jr` table. The registers are already in the register block.

The call is `push 0; push edi; call [esp + n]; add esp, 8`. The `push 0` is there because `nf_run_native` passes `nf_pk_step`, whose
C type is `void nf_pk_step(uint64_t k)`, as a `void (*)(nf_state *)`. On a 64-bit host both put k in the same register. Under
cdecl a `uint64_t` takes two stack words and a pointer one, so a callee that reads 64 bits would read whatever is above the pointer.
Pushing a zero high half makes the call right for either type.

**What the hand-over calls on these machines.** `nf_pk_step` is vm.pnk's `vm_step` compiled by CakeML, and CakeML has no 32-bit x86
target, so on these machines there is no proved single step to hand over to. The backend's theorem is about the code given a step
that does what `vm_step` does, as backend B's is, and holds whatever implements it. On a 32-bit x86 build, what implements it is the
open question the backend leaves:

- (a) A C step, compiled by the platform's compiler: trusted, as the C runtime around it already is.
- (b) A step that this backend itself proves, for the cases the native code hands over that need no float or host function: halt,
  traps, out of fuel, the last instruction falling off the end, `divs`, `rems` and the checked operations. That leaves floats and host
  calls, which on these machines go to C in any case: the host shim is C, and there is no CakeML-compiled `float.pnk` here.

Proposed: (a) to start, so that the four workloads run, then (b), so that only floats and host calls rely on C.

## The proof

In `hol/tr/ia32/`, in backend B's layers, after `ia32ModelScript.sml`, which loads the model:

1. `ia32InsScript.sml`: the instructions the code uses, their bytes, and an abstract state of what the code works on: the eight
   registers, eip, the flags and the 32 words of the register block at EBP. `aexec` is one instruction on it, `arun` a run of code,
   fetched by eip's offset from the code's start.
2. `ia32StepScript.sml`: `ins_step`, for every instruction of the table, with every operand the code can give it: from a model state
   whose bytes at eip are the instruction's and whose block at EBP is readable and writable, `X86_NEXT` gives the state `aexec` gives,
   and leaves the rest of memory as it was.
3. `ia32RunScript.sml`: `run_correct`: when the code's bytes are in memory and `arun` runs n instructions of it, n steps of
   `X86_NEXT` from the matching model state end in the matching state.
4. `ia32OpsScript.sml`: for every NTL integer operation of the table, its code and `op_correct`: run from an abstract state whose
   register block holds the VM's registers, the code ends after its last byte with the block holding `nop_eval`'s registers, and
   EBP, ESI, EDI and ESP as they were. The straight-line operations are run instruction by instruction and closed by the
   bit-blaster. `mul` and `mulhu` first turn each 32-bit `mul` into a 64-bit product of zero-extended halves, which is then left as a
   variable. For `mul` the 64-bit product is split into its partial products. For `mulhu` the high 64 bits of the 128-bit product
   are proved, on numbers, to be the high halves' product plus the high halves of the two cross products plus the carry out of the
   middle column, so that no 128-bit word appears. Each partial product carries the bound that its high half is below 0xFFFFFFFF,
   which is why the `adc` of a carry into it cannot wrap. A shift by a register is the ladder
   of six stages, each a `test` and a `je` over a step: each step is proved once, and the ladder is the composition of the steps
   taken, which is the shift by the count's six low bits. This is the first milestone.
5. `ia32DataScript.sml` and `ia32CheckScript.sml`: loads and stores of the instance once checked, the fuel charge and its refund,
   and the bounds check, on the abstract state.
6. `ia32BlockScript.sml`: the block of each pc and `block_correct`: from a block, with the VM's state where `ia_rel` says, the code
   runs one NTL step and arrives at the next pc's block, or at the hand-over with the pc in EAX.
7. `ia32FuncScript.sml`: the shared code around the blocks: res, the `jr` table, the hand-over and its call.
8. `ia32MainScript.sml`: the whole function, `fcode p`, entry, body and leave code, and the table after it. `ia32_run_correct`: a
   call of the function from a state where the control block at k says the VM's state, with the frame and the table where the
   layout puts them, ends where `run` with the fuel the VM had ends, returned to the caller with ESP 4 above and EBX, ESI, EDI and
   EBP as they were. The step is a hypothesis, `vm_call_ok`, as in backend B: whatever the call of step does, it does what one
   `step` does to the control block and the instance and keeps the frame. The run is a sequence of `X86_NEXT` steps and steps of
   the host, each the call of step.

9. `ia32EmitScript.sml`: `ia32_image p`, the function's bytes and then the `jr` table's words, which is what `ia32_run_correct`
   asks to be in memory from the function's start. `ia32_image_eval` is the same with the blocks' offsets computed once.
   `emit/ia32EmitLib.sml` evaluates it in the logic for a .nfb file: the bytes it writes are the right side of a theorem
   `ia32_image (loaded_prog f im) = [...]`, where `parse` accepts f as im. It takes from seconds to about a minute for each file of
   `bench/programs`.
10. `nftr/`: `nftr-ia32 < program.nfb > program.bin`, a CakeML program that writes the same bytes, as backend B's `nftr` writes its
   code. `ia32NftrScript.sml` is the HOL function: it decodes the file, lays out the blocks with their offsets computed once, and
   writes the image. `f_image_thm`: from the decoded instructions it gives `ia32_image p`. `nftr_thm`: when it writes, the machine's
   `parse` accepts the file, and the bytes written are `ia32_image (loaded_prog f im)`; `nftr_accepts`: it writes for every file
   `parse` accepts. `ia32NftrProgScript.sml` translates it into CakeML (`nftr_semantics`: run on standard input, it writes what the
   HOL function says, or an error on standard error), and `compiled/` compiles it to Arm64 in the logic with CakeML's compiler
   (`nftr_compiled`). `nftr_compiled_correct` joins them: the Arm64 machine code, given on standard input a file `parse` accepts,
   terminates (or stops early for lack of stack or heap) with standard output holding exactly the bytes `ia32_run_correct` asks to be
   in memory. What is assumed is how the loader and CakeML's start-up code set up the machine, as in every CakeML end-to-end theorem.

## Running it

`bench/ia32/run.sh` writes the code for `bench/a64`'s tests and `bench/programs` (with `nftr-ia32` when `NFTR` names it, otherwise with the evaluation in the logic) and runs it in a qemu-system-i386 guest. The guest,
`bench/ia32/guest.c`, is a freestanding multiboot kernel. It calls the image's start with a control block, registers and memory laid
out as `nf_vm.c` lays them out, and a step that sends the state to the host over the serial line. On the host, `bench/ia32/run.c`
does each step with `nf_step`, which is `vm.pnk`'s step: the step that `ia32_run_correct` takes as given. When the function returns,
the host compares the whole final state with `nf_run_slow` on the same file and fuel: pc, fuel, status, halt value, registers and
memory. A changed immediate in an image makes the comparison fail.

Every program matches at every fuel from 0 to 59. Each of `bench/programs` also matches at a fuel of 10^9, enough to finish:

| Program | Ends | Hand-overs in the full run |
|---|---|---|
| mem, div, jrbad, end | MemFault, DivZero, BadPc, BadPc | 5 at fuel 59 |
| jrmid, loop, host | halted | 5, 6, 5 at fuel 59 |
| sel | halted | 1 at fuel 59 |
| fib | halted, 9227465 | 1 |
| sieve | halted, 6542 | 1 |
| hash | halted | 1 |
| matmul | halted, 1084258 | 1 |

In the tests the hand-overs are the instructions the backend leaves to the step: divisions, host calls, the trap or halt that ends
the run. In the four workloads the only hand-over is the final halt: everything else runs as the backend's own code.

What the run theorem will ask of the processor, beyond what the model states: the code's bytes are in memory readable and executable
and are never written, and the instruction cache agrees with memory on them when the function is called. Then `X86_NEXT_REL` from any
state of the run fetches the code itself, whatever the cache does, and the run is the one `X86_NEXT` gives.
