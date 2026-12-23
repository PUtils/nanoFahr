# Backend T: NTL to Thumb, for microcontrollers

**Proved and built.** Every operation the backend lowers is proved against HOL4's L3 model of ARMv6-M (`hol/tr/thumb/`), up to
`nftr_compiled_correct` for the `nftr-thumb` program, which CakeML compiles to Arm64 in the logic. The Thumb code runs as the VM does on
an emulated Cortex-M0 (below); it has not been run on a chip. The decisions at the end are future choices.

Backend B ([translator.md](translator.md)) takes NTL straight to Arm64 and is proved against the L3 ARMv8 model. Backend T does
the same for the Cortex-M processors that small spacecraft fly. CakeML has no backend for them: its 32-bit Arm backend writes
ARM-mode (A32) code, and a Cortex-M runs only Thumb. So nothing CakeML compiles runs there, and a proved translator for these chips
has to be a direct one.

The model is `examples/l3-machine-code/m0` in HOL4: ARMv6-M, the Thumb subset of the Cortex-M0 and M0+. A Cortex-M3 or M4 runs
every ARMv6-M instruction with the same result, so code proved against this model runs on:

| Board (OpenDoctrines' FreeRTOS build) | Core | Flash | RAM |
|---|---|---|---|
| `stm32f405` | Cortex-M4F (ARMv7E-M) | 1 MB | 128 KB SRAM (+64 KB CCM, unused) |
| `mps2-an385` | Cortex-M3 (ARMv7-M) | 4 MB | 4 MB |
| any Cortex-M0/M0+ part | ARMv6-M | 16 KB to 256 KB typically | 4 KB to 32 KB typically |

OpenDoctrines builds no Cortex-M0 board today. The third row is what the same code would run on, not a board in the build.

Nothing a program can observe changes: NTL, `.nfb`, fuel, traps and host calls are those of
[`machineScript.sml`](../../hol/machineScript.sml).

## Whether the VM runs there at all

**It does not, and this is a blocker for backend B's design of the hand-over.** Backend B hands what it does not do natively to
`nf_pk_step`, one step of `vm.pnk`, which CakeML compiles. On a Cortex-M:

1. **CakeML cannot compile `vm.pnk` for the chip.** Its Arm targets are `arm7` (A32 code, ARMv7-A) and `arm8`. A Cortex-M faults on
   the first A32 instruction.
2. **The runtime would not fit if it could.** `nf_init` reserves at least 1 MiB of CakeML heap and a 64 MiB stack. The STM32F405
   has 128 KB of RAM.
3. **`vm.pnk` assumes 64-bit words.** Pancake's word is the target's, so on a 32-bit target its register and memory layout would
   all change.

So there is no `nf_pk_step` on a microcontroller, and backend T cannot hand over to the VM. Instead it hands over to
nothing: **backend T translates every instruction itself**, except the ones below, and its run theorem covers the whole run.

| What | Backend B | Backend T |
|---|---|---|
| integer, memory, control flow | native | native, proved |
| fuel out, traps, `halt` | hand-over to `nf_pk_step` | native: the code writes the stop into the control block and returns, proved |
| checked `cadd`, `csub`, `cmul` | hand-over | native, proved (later than the rest) |
| `host`, `hostio` | hand-over | an exit to a host step in C, the one trusted piece (below) |
| floats (the `f64` module) | hand-over | **not offered:** an instance on the chip is created without `NF_MODULE_F64`, so a float opcode traps `Illegal`, as the machine already defines |

Leaving `f64` off is a choice the machine already allows (`module_on` in `machineScript.sml`), so it changes no semantics. It does
mean a program that needs floats cannot run on the chip. A proved Thumb soft-float is the way to offer them later; it is large
(the float functions of `floatSpecScript.sml` as Thumb code, with their proofs), and the FPU of the Cortex-M4F does not help, being
single precision only.

**The host step.** A host call is outside any machine model: it is the C function the embedder registered. Backend T's code, at a
`host` or `hostio`, writes the pc and the fuel back and returns `NF_EXIT_HOST`. A short C function does what `nop_eval` does for
`NHost` and `NHostIo` (the capability test, the bounds and size tests for `hostio`, the call, the result registers) and re-enters the
code at the next pc. That function is trusted, as `ffihost` and `ffihostio` in `nf_vm.c` are today, and is checked against
`nf_run` on the desktop by the differential tests. The capability and bounds tests could later move into Thumb, proved, leaving only
the call itself trusted.

## Register assignment

ARMv6-M has eight low registers (r0 to r7), which every data instruction can use, and five high ones (r8 to r12), which only `mov`,
`add` and `cmp` can reach. NTL's sixteen 64-bit registers are 32 words, so they cannot live in machine registers as they do in
backend B. They live in memory, in the instance's register file, and each operation loads its operands and stores its result.

| What | Thumb | Why there |
|---|---|---|
| operand x, low and high word | r0, r1 | AAPCS passes a 64-bit argument in r0:r1, so a helper takes them where they are |
| operand y, low and high word | r2, r3 | the second 64-bit argument, r2:r3 |
| scratch | r4, r5, r12 | never live across an operation |
| fuel, low word | r6 | `subs r6, #c` charges a block in one instruction |
| VM register file | r7 | 16 registers × 8 bytes = 128 bytes: every word is `ldr rt, [r7, #imm5×4]`, offsets 0 to 124, exactly |
| instance memory base | r8 | |
| fuel, high word | r9 | read only when the low word borrows |
| instance memory size | r10 | the bounds check |
| control block | r11 | written at a stop |
| stack | sp | AAPCS; the code pushes r4 to r11 and lr on entry: 36 bytes |

**A 64-bit NTL value is two words, low word first:** VM register j's low word is at `r7 + 8j`, its high word at `r7 + 8j + 4`. That
is the byte layout of a little-endian `uint64_t`, so the C API's `nf_regs` pointer reads the same registers without conversion.

Fuel is the 64-bit value r9:r6. A block charges with `subs r6, r6, #c`; only when it borrows does the code look at r9, decrement it,
or stop out of fuel when it is 0. Fuel stays exact, as in backend B.

## The calling convention

The translated code is one function per program, called by AAPCS:

```c
uint32_t nf_thumb_run(nf_thumb_block *k);   /* returns NF_EXIT_STOP or NF_EXIT_HOST */
```

`k` holds the `nf_state` (pc, fuel, status, halt code: four `uint64_t`), the register file, and the instance's memory base and
size. On entry the code saves r4 to r11 and lr, loads r6 to r11 from `k`, and goes to the block for `k->pc` through the jump table.
On exit it stores the fuel and pc back, sets the status for a stop, restores the saved registers and returns.

The helpers that are too long to inline at each use (the divisions, and later `mulhu`) are proved Thumb functions
shared by the whole program. They take x in r0:r1 and y in r2:r3 and return in r0:r1, AAPCS's convention for 64-bit values, and
use only r0 to r5 and r12. They are never C functions: the run theorem is about Thumb code alone.

## The operations

Each NTL operation has a fixed lowering, as in backend B. Every one starts with loads from r7 and ends with stores to it:

| NTL | Thumb, between the loads and the stores |
|---|---|
| `NMov a b` | (two loads, two stores) |
| `NLi a imm` | the low word by `movs`, `lsls`, `adds` (up to 7 instructions, or one `ldr` from a literal), the high word `asrs r1, r0, #31` |
| `add`, `sub` | `adds`/`adcs`, `subs`/`sbcs` |
| `and`, `or`, `xor` | `ands`, `orrs`, `eors`, each twice |
| `ltu` | `subs`, `sbcs`, then the carry into a 0 or 1: `movs r0, #0; adcs r0, r0; movs r1, #1; eors r0, r1` |
| `slt` | `ltu` after flipping both sign bits |
| `eq` | `eors`, `eors`, `orrs`, then `rsbs r1, r0, #0` sets the carry exactly when the result is 0 |
| `shl`, `shr` | four register shifts and two `orrs`, with no branch: a Thumb shift by 32 to 255 gives 0, so the shift by n − 32 or 32 − n that does not apply comes out 0 by itself |
| `sra` | as `shr`, with no branch; an arithmetic shift by 32 or more gives the sign, not 0, so the term for n ≥ 32 is masked off when n < 32 |
| `mul` | three `muls` and a 32×32→64 product by 16-bit halves (ARMv6-M has no `umull`), inline: 24 instructions |
| `mulhu` | inline for now: four 32×32→64 products (22 instructions each, operands reloaded from r7), partial sums kept in r5 and r12; 112 instructions. A shared helper would save the space |
| `cadd`, `csub` | branch-free, 33 instructions: the sum, whether x or y is 2^63 (the test of `eq`, kept in r12) and the overflow bit, then a mask from them that gives 2^63 |
| `cmul` | branch-free, inline, 200 instructions: `mulhu`, then the high half corrected for signed operands (minus y when x < 0, minus x when y < 0); whether it is the sign extension of the low product goes to r12, then `mul`, then a mask that gives 2^63 on overflow or when x or y is 2^63 |
| `NExt` | `sxtb`, `sxth`, then `asrs r1, r0, #31`; `movs r1, #0` for `zext32` |
| `sel` | branch-free: `orrs` of the condition's two words, `rsbs` (the carry set exactly when they are 0) and `sbcs r2, r2` give all ones when the condition holds and 0 when not; each word of the result is d ^ ((c ^ d) & r2) |
| `NCheck`, `NLoad`, `NStore` | the check is branch-free: the base register's two words, the offset as a constant, then 15 instructions: the 64-bit sum of the base register and the offset, the carry of adding the width, and a compare against r10, gathered into one word that `rsbs` turns into the carry, set exactly when the access is in bounds. The access computes r4 = r8 + the low word of the base + the offset, then goes byte by byte (`ldrb`/`strb`, offsets 0 to 7 from r4): ARMv6-M faults on an unaligned `ldr` or `ldrh`, and a VM address can be any address |
| `NZero`, divisions | the zero test inline, the division a helper (shift and subtract, 64 rounds) |
| `XGoto`, `XBranch` | `b`, `bne`/`beq` within ±256 bytes, `b` within ±2 KB, else `bl` used as a long jump |
| `XJump` (`jr`) | a branch-free test that the register is a pc (its high word 0, its low word below `code_len`) into the carry, `bcc` to the stop; then `add pc` into a table of 8-byte entries, one per pc: `ldr r1, [pc, #0]`, `add pc, r1` and the target's distance. ARMv6-M has no `mov rd, pc` (nor does the model), so the entries carry their targets themselves, and the code does not depend on where it is loaded |

## Memory budget

**Code goes in flash, data in RAM.** `nftr` translates ahead of time on the host, so the Thumb code and its jump table are `const`
and run from flash; the chip never sees the `.nfb` file.

Code size, in bytes, against the 8 bytes an instruction takes in `.nfb`:

| | Thumb bytes |
|---|---|
| `mov`, an extension | 8 to 10 |
| `add`, `sub`, `and`, `or`, `xor` | 16 |
| `ltu`, `slt`, `eq` | 22 to 28 |
| `shl`, `shr`, `sra` | 30 to 40 |
| `mul` | 48, and the register-file loads and stores |
| `mulhu` | 224, plus the stores (inline; as a helper, 10 at each use) |
| `cmul` | 400 (inline; as a helper, 10 at each use) |
| divisions | 10 at each use, and the helper once (about 60 to 150 each) |
| load, store | 14 to 20 at each use, through a helper per width |
| a block's fuel charge | 4, or 12 when the low word borrows |
| `jr` table | 8 per pc, once per program |

So a program takes about 2 to 3 times its `.nfb` size in flash, plus under 1 KB of helpers. On the STM32F405, the game leaves about
900 KB of flash: room for programs of a few tens of thousands of instructions.

RAM, per instance:

| | Bytes |
|---|---|
| control block (`nf_state`, memory base and size) | 40 |
| register file | 128 |
| the instance's memory | `mem_size` |
| `hostio` buffers | `2 × io_cap`, only if the instance has `hostio` |
| stack, while running | 36 saved, plus at most 16 in a helper |

On the STM32F405 the game takes about 68 KB of the 128 KB, which leaves about 60 KB for every instance's memory together. A
Cortex-M0 part with 8 KB of RAM can still run an instance with a few KB of memory. Nothing is allocated at run time; the
embedder places the control block and the memory, as FreeRTOS applications place everything statically.

## Proof structure

The theories follow backend B's in `hol/tr/a64/`, with nothing imported from them, since every one of B's layers names the ARMv8
state:

| Backend B | Backend T | Contents |
|---|---|---|
| `a64Step` | `thumbStep` | one lemma per Thumb instruction the backend uses, from `m0_stepLib` |
| `a64Lower` | `thumbLower`, `thumbArith`, `thumbCmp`, `thumbShift`, `thumbMul`, `thumbChecked`, `thumbCmul`, `thumbAlu` | where the VM's state lives (`thumb_regs`), the code of each integer operation, and its lemma |
| `a64Data`, `a64Check`, `a64Ops` | `thumbData`, `thumbJump`, `thumbOps` | constants, memory and checks; `jr`; divisions |
| `a64Ins`, `a64Block` | `thumbExit`, `thumbBlock` | far jumps, the hand-over and the fuel charge; one lemma for every operation, and blocks |
| `a64Emit`, `a64Run` | `thumbRun`, `thumbStack`, `thumbCall`, `thumbEmit` | runs of blocks, the shared code and the call, the bytes |
| `nftr/` | `nftr/` | the program that writes the code out, proved |

The first step, proved, is the integer operations: `mov`, the extensions and every `NAlu` operation.
`thumbLower` holds the register file and the code; `thumbArith`, `thumbCmp`, `thumbShift`, `thumbMul`, `thumbChecked` and
`thumbCmul` prove each operation on `tsem`'s abstract state; `thumbAlu` gathers them. `alu_thumb_correct` takes the `NAlu` ones to the model (`mov` and
the extensions are proved on the abstract state, and `truns_correct` takes them there the same way): from a state where the
register file at r7 holds the VM's registers, the code runs, one `NextStateM0` step per instruction, to a state where the register
file holds `set_r s a (alu_eval f (s.regs b) (s.regs c))`, the pc is after the code, r6, r7, r8 to r11, the stack pointers and the
link register are as they were, and no byte of memory outside the register file has changed. The step theorems come from
`m0_stepLib`, with no oracle and no cheat.

The second step, proved, is constants and memory (`thumbData`). `mem_ok` relates the instance's memory to the chip's: r10 holds
its size, the byte at r8 + k is the VM's byte k for every k below it, and none of those bytes is in the register file. `li_correct`
puts a constant in a register; `load_correct` reads 1, 2, 4 or 8 bytes in bounds into a register, changing only the register file;
`store_correct` writes them, and the state after it is `mem_ok` for the VM's memory after `mem_write`, with the register file
unchanged and no byte outside the instance's memory changed. A store needs the instance's memory apart from the code
(`mem_apart`). `check_block` leaves the carry equal to `in_bounds`, with memory and the VM's registers unchanged.

The third, proved, is `jr` (`thumbJump`). `jr_block`: when the register is below `code_len`, the code and the table entry run
to the entry's target; else the `bcc` goes to the stop. `table_at` says what the table holds, and the table is on a word.

The fourth, proved, is the exits (`thumbExit`). A far jump loads its distance in seven instructions and adds the pc, so it reaches
anywhere and does not depend on where the code is loaded. A hand-over puts the pc in r0 and jumps to the shared exit. The fuel
charge subtracts from r6, borrows from r9 when the low word runs out, and hands over, with the fuel as it was, when there is not
enough.

The fifth, proved, is blocks (`thumbBlock`). The block at a pc charges one unit, runs the operation and jumps to the next block;
a load or a store first tests its bounds, and a `bcc` takes a failed test to the charge's own hand-over, before anything has
changed. `trel` is the relation: the register file at r7, `mem_ok`, the fuel in r9:r6. `tsafe` keeps the code and the 512 bytes
after it apart from the register file and the instance's memory, so a store never writes code. `block_correct`: from a block's
start with `trel`, the block either runs one VM step and arrives at the next pc's block with `trel` again, or reaches the exit with
the pc in r0 and the VM's state as it was. `li`, `mov`, the extensions, every `NAlu` operation, loads, stores, `jmp`, `bnz` `jal` and `sel`
run natively (`bnz` tests the register for zero into the carry and a `bcs` picks one of two far jumps). `jr` is the test and the
charge of a load's block, then the index again into r0 and the jump into the table, whose distance is loaded by the long form so
that the block's length does not depend on where the table is; `jr_tab` says the table holds every block's distance and is apart
from the register file and the instance's memory, and `tab_keep` that a block's writes leave it so. Every other operation hands
over.

The sixth, proved, is runs of blocks (`thumbRun`). `blen` is a block's length, which depends only on the program and the pc
(`tblock_len`), so the layout can be computed before the code is placed. `tlay` says where everything is: the block of every pc at
`base + 2 * loc pc`, each apart from the register file and the instance's memory, and the table. `blocks_run`: from the start of any
pc's block with `trel`, the blocks run, each one VM step, until one reaches the exit with the pc in r0 and the VM's state as it
is after those steps; every block costs one unit of fuel, so the run ends.

The seventh, proved, is the shared code and the call (`thumbStack`, `thumbCall`). The code starts with 54 halfwords that every
program shares: the entry pushes r4 to r7 and lr, then r8 to r11 through the low registers; the loads put the control block's
fuel, memory base and size in r6, r8, r9 and r10 and point r7 at the register file; the dispatch tests the pc against `code_len`
and jumps through the table; the exit stores the pc and the fuel back; the leave pops everything and returns. A halfword of padding
puts the table, at halfword 54, on a word. `kcb` says what the control block at k holds for a VM state, and `call_lay` where the
code, the control block, the instance's memory and the 36 bytes of stack are, apart from each other. `thumb_call_correct`: called
by AAPCS with k in r0, the code runs the VM some number of steps, as `run` does, and returns to lr with the stack pointer, lr and
r4 to r11 as they were and the control block holding the VM's state after those steps; it writes only the register file, the
instance's memory, the control block's first 16 bytes and the 36 bytes below the stack pointer.

The eighth, proved, is the bytes (`thumbEmit`). `thumb_bytes p` is the shared code, the table (one 8-byte entry per pc, each the
distance to its block) and the blocks, little-endian; `tloc` puts each block after the ones before it. `thumb_lay`: the bytes at
`base`, with the code and 512 bytes after it apart from the control block, the instance's memory and the stack (`img_ok`), give
`call_lay`, so `thumb_call_correct` applies to them.

The ninth, proved, is the program that writes the code (`nftr/`). `nftr-thumb < program.nfb > program.bin` writes the bytes of
`thumb_bytes` for the program in the file, or says on standard error why the file cannot be translated. `thumbFbytesScript.sml`
computes the bytes from a fetch function and the program's length (`f_bytes_thm`: with the machine's `fetch`, they are
`thumb_bytes`) and reads the file as backend B does. `thumbNftrScript.sml` is the HOL function: `nftr_thm` says the bytes it writes
are `thumb_bytes` of the program the machine loads from the file. `thumbNftrProgScript.sml` is the CakeML program, and
`nftr_semantics` says that run on a file it writes what the HOL function says. `compiled/` compiles it to Arm64 in the logic with
CakeML's compiler, so it runs on the machine that builds the code, and `nftr_compiled_correct` joins the two theorems.

The model is run little-endian (`AIRCR.ENDIANNESS` false), in thread mode, with no exception pending, as a FreeRTOS task runs.

**Running it.** `bench/run_thumb.sh` writes the code for the eight programs of `bench/a64/`, `sel.nfahr` among them, with
`nftr-thumb` and runs each in Unicorn (QEMU's CPU) as a Cortex-M0 (ARMv6-M), in thread mode, from the program's start with every
fuel from 0 to 59. The code is called as `thumb_call_correct` has it, by AAPCS with the control block in r0; when it returns, the
operation it left is one step of the VM (`nf_step` on a native instance holding the same state), and the code is called again until
the VM stops. The whole final state (pc, fuel, status, halt value, registers, memory and the host's calls) is compared with
`nf_run_slow`, and after each call the code must have returned to lr with sp, lr and r4 to r11 as they were and written nothing but
the control block's first 16 bytes, the register file, the instance's memory and the 36 bytes below sp. All agree. A run is not a
proof: the check is that the emitted bytes, the emulator and the theorem's assumptions about the call fit together.

## Open decisions

1. **Floats on the chip:** off, as built, or a proved soft-float later.
2. **The host step:** trusted C, as built, or the tests in Thumb first.
3. **Where translation happens:** only ahead of time on the host, as built, or also on the chip (the translator would then have
   to run there, which needs a proved Thumb translator, or a CakeML one, which cannot be had).
4. **Fast aligned accesses:** byte by byte always, as built, or a test for an aligned address and `ldr`/`str` when it is, which
   is faster on the M3 and M4 but adds code.
