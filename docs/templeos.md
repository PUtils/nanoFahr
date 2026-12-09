<h1><img src="logo/nanofahr-mark.svg" alt="" height="32"> TempleOS</h1>

**Status: 2026-12-06. The VM runs in TempleOS V5.03 under QEMU. The four benchmarks end there exactly as on macOS: the same halt
value, so the same exit status as `nfrun`, and the same pc, registers and memory as the C VM. All 20,571 conformance vectors end in the
same state as the C VM's. Tested, not proved.**

TempleOS has no C compiler, only HolyC, and CakeML has no backend that emits HolyC, so neither the proved runner nor the C VM can be
built for it. What runs is the C VM of [web/](../web/README.md), translated into HolyC by a script.

## What is here

| File | What it is |
|---|---|
| `templeos/c2hc.py` | The translator: `web/nf_vm.h`, `web/nf_vm.c`, `tools/nf_file.h` and `tools/nf_file.c` into HolyC |
| `templeos/NfVm.HC` | What it writes: the VM and the `.nfb` parser. Generated, committed, and checked to be in step |
| `templeos/NfFloat.HC` | By hand: what the C takes from its compiler, the float arithmetic and conversions, in SSE2 |
| `templeos/NfRun.HC` | By hand: `nfrun`, the host's side, which reads a file and prints to the screen and the serial port |
| `templeos/NfVec.HC` | By hand: the conformance harness of `web/test/vectors.c`, for testing |
| `templeos/tos.sh` | A TempleOS machine under QEMU without a window: a disk in, the serial port out, keys typed through the monitor |
| `templeos/test.sh` | Runs it all in TempleOS and compares with macOS |

## Using it

Put `NfFloat.HC`, `NfVm.HC`, `NfRun.HC` and a `.nfb` file on a disk TempleOS can read, then at its prompt:

```
#include "NfFloat"
#include "NfVm"
#include "NfRun"
NfRun("FIB.NFB");
```

`NfRun` loads the file as `nfrun` does, with its limits, and prints how it ended:

```
FIB.NFB: halted, value 9227465, exit status 201; 298607031 steps in … ms
```

`NfRun("HELLO.NFB", 1 << 1)` allows capability 1, as `nfrun --allow 1`. Capability 1 writes to the screen and the serial port;
capability 2 reads, and as there is no standard input, reads nothing. The return value is what `nfrun` would exit with.

## Hand port or translation

**Translation.** The C VM was written for VST to reason about: no side effects inside expressions, each memory access in a statement
of its own, no ternaries, no loop but `while`. That subset is small enough for a translator to cover completely and to refuse
anything outside it, naming the line. A change to the C then either comes through or stops the test: `templeos/test.sh` begins with
`c2hc.py --check`, which fails when `NfVm.HC` is not what the C translates to today.

A hand port would be 1,500 lines kept in step by reading, and the ways HolyC differs from C are exactly the kind a reader misses,
because the code still looks right:

| | C | HolyC | What the translator does |
|---|---|---|---|
| Precedence | `&` `^` `\|` below `+` and comparisons; `<<` below `*` | `&` `^` `\|` above `+`; `<<` above `*` | Parenthesises every operand that is itself an operator expression |
| Signedness | By the operands' common type after promotion; a shift by its left operand | Unsigned if either operand is unsigned, for compares, division and shifts | Casts operands to `I64` or `U64` where the two could differ |
| Width | `uint32_t` arithmetic wraps at 32 bits; narrow types are truncated | Computes in 64 bits; narrow locals live in 64-bit registers | Masks narrowing conversions; refuses 32-bit unsigned arithmetic whose wrap could be seen |
| Casts | Convert | Reinterpret the bits: `x(F64)` is not a conversion | Integer to double and double to float become calls |
| Floats | SSE2 on x86-64: rounds once | The x87 at 64-bit precision: rounds twice | Every `+ - * /` on doubles, and `sqrt`, is an SSE2 call |
| Scope | Block scope | None: a local belongs to the function | Declares every local once at the top; an initialiser becomes an assignment |
| Types | `typedef`, `enum`, `float` | None of them | Classes, `#define`s, function pointer types written out, a float kept as its bits |
| `$` | A character | Starts a DolDoc command in a source file | Doubled in comments |

So only the parts with nothing to share with the C are by hand: the host's side, which reads files and writes to the screen and
serial port, and the floats.

**Floats.** TempleOS leaves the x87 at 64-bit precision, where a double's sum is rounded to 64 bits and again to 53: twice, and in
rare cases to a different double from IEEE 754's. The machine's floats are IEEE 754's, so `NfFloat.HC` does each operation with the
one SSE2 instruction a C compiler would emit. TempleOS never enables SSE (CR4.OSFXSR is clear), and setting it for good would change
what the scheduler saves for every task, whose save areas hold no valid MXCSR. So each call sets it, loads the default MXCSR, runs its
instruction and puts CR4 back, with interrupts off throughout. That is possible because everything in TempleOS runs in ring 0.
HolyC has no 32-bit float, so a float is its bits in a `U32`, converted by `CVTSD2SS` and `CVTSS2SD`.

## Results

`templeos/test.sh` builds a 128 MB FAT32 disk on the host, boots TempleOS V5.03 from its live CD under QEMU (TCG, as TempleOS is
x86-64 and the host is Apple silicon), answers its two questions, mounts the disk, and includes a script that compiles the four
HolyC files and runs everything, writing each result to the serial port.

| Benchmark | Steps | Halt value | Exit status, nfrun on macOS | Exit status, TempleOS | Time in TempleOS |
|---|---|---|---|---|---|
| sieve | 261,563,205 | 6542 | 142 | 142 | 447 s |
| matmul | 255,275,182 | 1084258 | 98 | 98 | 319 s |
| fib | 298,607,031 | 9227465 | 201 | 201 | 393 s |
| hash | 236,333,030 | 5007957860701976973 | 141 | 141 | 209 s |

For each, the line TempleOS prints, the status, halt value, pc, the sixteen registers and an FNV-1a hash of memory, is the line
`web/test/files.c` prints running the C VM on macOS, byte for byte. Then all 20,571 conformance vectors of `tests/conformance.py`, as
`hol/vm/test/compare.py` chooses them, end in TempleOS in the same state as on macOS: status, halt value, pc, fuel, host calls,
registers and memory. They include every opcode, every way a program ends, and the float edge cases: zeros, subnormals, infinities,
NaNs and values that round, so they exercise `NfFloat.HC`; they take 60 s in TempleOS. `web/test/run.sh` checks the C VM against the HOL4 reference on the same vectors.

About 0.9 to 1.7 µs a step, on an emulated x86-64; the same C VM natively on the host takes about 7 ns. Nothing of that is TempleOS's:
TCG translates each x86-64 instruction, and HolyC's compiler does little optimising. On a real x86-64 machine, or under KVM, it
would be far faster; TempleOS itself was not timed there.

Running it:

```bash
make tools
```

```bash
templeos/test.sh
```

`NF_TOS_ISO` names the TempleOS ISO, by default `~/TempleOS-VM/TempleOS.ISO`. It is TempleOS V5.03 from templeos.org, and is not in
this repository. `templeos/test.sh bench` or `templeos/test.sh vectors` runs one half. `NF_TOS_VNC=1` also serves the guest's screen over VNC at
`127.0.0.1:5901`, for watching it in Screen Sharing; QEMU's own window on macOS stalls the guest. microFahr's `host/templeos/`
runs its programs, windows included, on this VM.

What it took to drive, each found by running it: an `#include` in a file resolves against the shell's directory, not a `Cd` earlier in
the same file, so the script names `C:/`; a `$` in a comment or a character constant ends the file's parse somewhere else; QEMU's
monitor socket, polled every two seconds, stopped accepting connections, so the monitor is a pair of named pipes; and the live CD
mounts a disk made by macOS's `diskutil` as `C:` once `Mount` has probed for it. Each answer waits for the screen to hold still, but on a loaded host the boot can pause long
enough to look finished, so the guest then says over the serial port that `C:` is there, and the boot is tried again if it does
not.

## Later: the x86-64 translated code

The translator's backends write native code for a program ([translator.md](design/translator.md)); an x86-64 backend is in progress.
TempleOS is x86-64, runs everything in ring 0, maps memory one to one and marks none of it non-executable, so such code can run
there. What loading it would take:

1. **A loader of our own.** TempleOS's `Load` reads only its own `.BIN` format, which its compiler writes. The backend's output
   would come as a flat, position-independent block of code, with the bytecode and the mark that `nf_run_native` checks before it
   (`made_from` in `hol/vm/rt/nf_vm.c`). HolyC reads the file into memory from `MAlloc`, compares the bytecode with the instance's,
   and calls it. No relocation is needed if the code addresses only through its arguments and RIP.
2. **A call across conventions.** HolyC passes arguments on the stack and the callee pops them; the code would expect the System V
   convention, arguments in RDI and RSI, a 16-byte aligned stack, and RSI and RDI free to clobber, which HolyC keeps its locals in. A
   few instructions of assembly in a HolyC `asm` block bridge the two each way: into the translated function, and back out of it
   for its hand-over to the interpreter.
3. **The hand-over.** On Arm64 the code gives anything unusual to `vm.pnk`'s `vm_step`, the proved step, through its control block.
   There is no CakeML code here, so the hand-over would be `NfVm.HC`'s `nf_step`, and the HolyC side must lay out the control block,
   registers and memory exactly as `vm.pnk` does, copying the pc, fuel and registers into an `nf_state` and back around each step.
   The proof would then rest on `nf_step` agreeing with `step`, which is tested here, not proved.
4. **Floats.** If the backend emits SSE2 for floats, the code must run with CR4.OSFXSR set, and for a whole run, not one
   instruction: interrupts cannot stay off that long. That means setting it for good, and first giving every task's save area a valid
   MXCSR (it is copied from one made at boot, `init_fpu_mmx`), on every core that runs the code. Handing floats to `nf_step`, as a
   first backend may, avoids all of it.
5. **No protection.** In ring 0 a fault in the code is a fault in the kernel, and a write outside the instance's memory can reach
   anything. On Arm64 that is the proof's to rule out, and it would be here too; nothing else stands behind it.

The rest, a native function taking the state and the step, is what the backend already produces for Arm64.
