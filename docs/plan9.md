<h1><img src="logo/nanofahr-mark.svg" alt="" height="32"> nanoFahr on Plan 9</h1>

**The VM and `nfrun`, built by 9front's own compilers.** [plan9/](../plan9/mkfile) builds `nfrun` with `6c` for amd64 and `7c` for
arm64, using `mk` and Plan 9's libc. Its VM is the C VM a web page runs, [web/nf_vm.c](../web/README.md), and its loader is
`web/nfweb.c`. Both are compiled as they are, and neither is proved. The proved runner, `build/nfrun`, is Arm64 code from CakeML in
the GNU assembler's syntax, which Plan 9's tools do not read. [The last section](#proved-native-code-on-plan-9) says what running
proved code on Plan 9 would take.

On 9front-11952, for both amd64 and arm64, `nfrun` ends each of the four benchmarks in the same state as the native build of the same
C on macOS: halt value, pc, every register, and a hash of all of memory, after the same number of steps as the proved VM. The VM also
gives the same final state on the conformance vectors, `sel` included, that `web/test/run.sh` checks against the HOL4 reference; with
`NFHOL_REF` set, `plan9/test/run.py` checks the native build against that reference too. [design/c-vm-conformance.md](design/c-vm-conformance.md)
says what is tested and what is proved for this runner, which is not the proved CakeML one.

## Native Plan 9 C, not APE

APE, Plan 9's POSIX environment, would let the runner keep `stdio` and `exit`. Native Plan 9 C is the better fit here:

- **The shared C needs no POSIX.** `nf_vm.c`, `nfweb.c` and `nf_file.c` include `<stdint.h>`, and `nfweb.c` `<stdlib.h>` for
  `malloc`. They call nothing else from a C library: the web build has no C library at all. Two one-line headers in
  `plan9/include` cover them.
- **The runner is the only platform code, and it is small.** It opens a file, reads it, writes bytes to fd 1, reads from fd 0, and
  exits. Plan 9's libc does all of that directly, as `open`, `readn`, `write` and `exits`. Under APE the same calls would go
  through `stdio`, which buffers fd 1. The runner would then need to flush it after every hostio, as `hol/vm/rt/nfrt.c` does.
- **Exit status.** A Plan 9 exit status is a string, so a native `nfrun` returns the whole 64-bit halt value. APE's `exit` takes
  an `int`, so it would pass on at most 32 bits.
- **Floating point is set up in one place.** See [below](#floating-point).
- **It is a native program.** It is built with `mk` and `mkone`, installs into `/$objtype/bin`, and needs nothing beyond 9front's
  base system. The OpenDoctrines Plan 9 edition is built the same way.

The shared C has no `#ifdef` for Plan 9. The only one it had before, `__wasm__` in `nfweb.c`, already chose between the web
page's memory and `malloc`.

## The files

| File | What it is |
|---|---|
| `plan9/mkfile` | `mk` builds `$O.out` for `$objtype`, `mk install` installs it as `/$objtype/bin/nfrun`, and `mk vectors` builds the test harness |
| `plan9/include/nf9.h` | The C99 names the shared C uses, in terms of `<u.h>` and `<libc.h>`: `uint64_t` is `u64int`, `size_t` is `ulong`, and so on |
| `plan9/include/stdint.h`, `stdlib.h` | One line each: `#include "nf9.h"` |
| `plan9/nfrun.c` | The runner: `nfrt.c`'s command line and capabilities, as the three functions `nfweb.c` imports from its page |
| `plan9/nf_sqrt9.c` | The square root instruction, as libc's `sqrt` |
| `plan9/test/vectors.c` | `web/test/vectors.c` in Plan 9 C, for the conformance vectors (test code only) |
| `plan9/test/run.py` | Boots a 9front image in QEMU, builds there, runs the benchmarks and vectors, and compares them with the native build |

`6c` and `7c` compile the shared C with no changes and no errors. They give three warnings that a value is set and not used: the
unused `ctx` parameters of `nfweb.c`'s two host functions, and `op` in `nf_vm.c`'s `nf_cost`.

## Building and running it

On 9front, in a checkout's `plan9/` directory:

```
mk                      # 6.out on amd64, 7.out on arm64
mk install              # /$objtype/bin/nfrun
```

Every 9front install has every compiler, so `objtype=arm64 mk` on amd64 compiles with `7c`. It links only once the arm64 libraries are
built (`cd /sys/src && objtype=arm64 mk install`): the release image carries the libraries of its own architecture only.

The command line is the same as `build/nfrun`'s:

```
nfrun [--allow CAP]... [--fuel N] [--max-mem BYTES] [--max-io BYTES] [--stats] file.nfb
```

It offers the same two capabilities: 1 writes the input bytes to fd 1, and 2 reads up to the output limit from fd 0. It has the same
limits: 64 MiB for the file and for memory, 64 KiB of I/O, and 10^9 fuel. The exit status follows Plan 9's convention:

| Ending | Status | Unix `nfrun` |
|---|---|---|
| halted with 0 | empty, so success | 0 |
| halted with any other value | the value in decimal, all 64 bits | the value modulo 256 |
| a trap, or out of fuel | `stopped`, and a message on fd 2 | 126 |
| a file it refuses | `refused`, and why | 125 |
| more memory than the process can have | `memory` | 3 |
| a bad command line, or no file | `usage`, `open` | 2 |

`--stats` prints two lines on fd 2. The first is the line `web/test/files.c` prints for a file: how the run ended, the pc, the host
calls, the 16 registers and an FNV-1a hash of memory. The second gives the steps taken and the time. `malloc` takes a `ulong`, which is
32 bits on amd64 and arm64, so an instance that asks for 4 GiB or more is reported as not fitting.

## Floating point

`nf_vm.h` requires IEEE 754's default environment while the VM runs (rule 7): round to nearest, no flush to zero, and no traps. A
Plan 9 process need not start in that environment: on amd64, 9front starts a process with the invalid-operation, divide-by-zero and
overflow traps enabled (`getfcr` gives `0x680`). A program's `0.0 / 0.0`, which the machine defines as a NaN, would then kill `nfrun`
with a note. (Under QEMU's TCG the division gives a NaN anyway, because TCG does not raise SSE exceptions.) On arm64, a process
starts with no trap enabled. `nfrun.c` therefore calls `setfcr` before anything else, to clear every trap enable and select round to
nearest. `plan9/test/vectors.c` does the same.

`nf_sqrt9.c` calls libc's `sqrt`. On amd64 and arm64, 9front implements it in assembly as a single `SQRTSD` or `FSQRTD`, IEEE 754's
correctly rounded square root, as `fsqrt` requires. (The portable C `sqrt` in `libc/port` is used only on architectures without one.)
Neither compiler fuses a multiply and an add: `7c` knows `FMADDD` only as an opcode name and never emits it, and `6c` targets SSE2,
which has no fused multiply-add. So nothing like `-ffp-contract=off` is needed.

## Tests

`plan9/test/run.py` does the whole check from a Unix host with QEMU:

```bash
plan9/test/run.py --arch arm64 --image 9front-11952.arm64.qcow2
```

```bash
plan9/test/run.py --arch amd64 --image 9front-11952.amd64.qcow2
```

The images are 9front's ready-installed QEMU disks from <https://9front.org/iso/>, unpacked. The script never writes to them: QEMU
runs on an overlay in `build/plan9/`. On the host it builds the references with `cc`: `nfas` for the benchmarks, then
`web/test/files.c` and `web/test/vectors.c`. It then boots the image with its console on the serial line the script holds, and logs
in as glenda. It fetches the sources over QEMU's user network from a web server the script runs on 127.0.0.1, then runs `mk` and
`mk vectors`. Results come back to the same server as HTTP POSTs.

Booting each image:

- **amd64** boots the disk as it is. Its `plan9.ini` already sets `console=0`, and the default boot answer is its hjfs file system.
- **arm64** is meant to boot through U-Boot. The script takes the kernel, `9qemu.u`, out of the image's FAT partition, and QEMU loads it
  directly, with `plan9.ini` at the address `boot.scr` would put it. That `plan9.ini` adds `*maxmem=0x80000000`, the top of 1 GiB of RAM
  (RAM starts at 1 GiB). The kernel drives only virtio 1.0 devices, so the disk and network are `-non-transitional`. It looks for PCI
  at the low ECAM window, hence `highmem-ecam=off`.

### Results

9front-11952 in QEMU 10 on an Apple Silicon Mac, 2026-12-06. arm64 ran under HVF, so at native speed. amd64 ran under TCG, which
emulates x86-64 instruction by instruction and is many times slower. The end state is `--stats`' first line; "same" means it is
byte for byte the line `web/test/files.c` prints when built with clang on macOS. The steps also equal those `bench/bench.c` counts
on the proved VM.

| Program | Steps | Halt value (exit status) | End state, amd64 | End state, arm64 | arm64 s | amd64 s (TCG) | macOS s, clang -O2 |
|---|---|---|---|---|---|---|---|
| sieve | 261,563,205 | 6542 | same | same | 6.3 to 43 | 740 | 2.50 |
| matmul | 255,275,182 | 1084258 | same | same | 10.0 to 24 | 343 | 2.03 |
| fib | 298,607,031 | 9227465 | same | same | 8.5 to 16.5 | 387 | 2.19 |
| hash | 236,333,030 | 5007957860701976973 | same | same | 6.0 to 9.0 | 202 | 1.66 |

The conformance vectors: 20,571, those of `hol/vm/test/compare.py` with at most 4 MiB of memory. On both architectures, every
final state is the native build's, so the output files are identical (SHA-1 `c639a9e2...`). This covers every opcode, the float
module included, with the `setfcr` above.

The arm64 times are the range over three runs, while other virtual machines shared the host. They show the order of magnitude, not
a measurement. That order is about 3 to 10 times the same C built with clang: `6c` and `7c` do little optimisation, and `nf_step`
decodes each instruction afresh. The proved VM's prepared interpreter and the translated code are faster again ([README.md](../README.md)). For
speed on Plan 9, the route is the proved native code below, not a better C compiler.

## Proved native code on Plan 9

Proved code for Plan 9 means code that a proof covers, running in a Plan 9 process. There are two routes, and both reuse the proofs.
What changes is how the bytes reach the linker, and the call boundary.

**The bytes are not the problem.** Both proved routes already end as numbers, not as assembly text a tool interprets:

- `nftr` (backend B) writes each function as `.long` words, and `nftr_thm` is about exactly those words. 7a takes the same numbers
  as `WORD $0x...` lines inside a `TEXT` symbol. A Plan 9 output mode for `nftr` would change only the text around the words: the
  symbol line, `WORD` for `.long`, and the bytecode, length and `nftr-a64` tag before it as `DATA`/`GLOBL`, or as more `WORD`s in
  the same `TEXT`. The numbers would not change, so `a64_run_correct` would still be about them.
- CakeML's output (`build/nf_vm_pk.S`, backend A and the proved VM) is likewise mostly data: the compiled code and its bitmaps as
  `.quad` lines. Around them sits about 150 lines of hand-written GNU assembly from CakeML's export: `cml_main`, the FFI trampolines
  (`cake_ffihost` and the rest), the heap and stack pointers, and the `makesym` macros. That preamble would need a Plan 9 version in
  6a or 7a, and the `.quad` lines would become `DATA` statements or `WORD` lists, mechanically. The preamble is outside CakeML's
  proof on every platform. It is in the trusted base, as it is now.

**The call boundary is the real work.** Plan 9's C compilers use their own calling convention, not the System V or AAPCS64 one the
proved code and its glue assume:

- **Arguments.** `6c` and `7c` pass the first argument in a register (`BP` on amd64, `R0` on arm64) and the rest on the stack.
  `nf_run_native` calls the translated function with `k` and `step` in `x0` and `x1`, and `nf_vm.c`'s calls into CakeML code pass
  several words. Each entry point needs a small adapter that moves the arguments where the proved code expects them.
- **Saved registers.** Plan 9 C saves no registers across a call: the caller keeps what it needs. Backend B relies on `x19` to `x28`
  surviving a call to `step` or to a host shim. A shim compiled by `7c` may overwrite them. So every call from proved code out to C
  needs an adapter that saves them, or the shims are written in assembly. Calls into proved code are safe the other way round: the
  proved code may overwrite what it likes, because Plan 9 C expects that.
- **Registers the C code relies on.** On arm64, `7c` addresses globals from `R28`, the static base (`REGSB`), and allocates `extern
  register` variables from `R27` down (`REGEXT`). C code expects `R28` to be the same after any call. Backend B's register map uses
  `x28`, so the adapter must restore `R28` before it returns to C or calls into C. On macOS, `x18` plays this part, and the code
  already leaves it alone. On amd64, `6c` has no static base, but allocates `extern register` variables from `R15` down. nanoFahr's
  C declares none, so only the argument register and the stack matter there.
- **The theorem's frame.** `a64_run_correct` assumes a layout (`lay_ok`) and an entry state, not a calling convention. An adapter
  that sets up that entry state from a Plan 9 call keeps the theorem as it is. The adapter is new trusted code, about the size of
  `nf_run_native`'s glue today.

**Where code lives.** All the code is made ahead of time and linked into the binary's text segment, so Plan 9 needs no memory that
is both writable and executable. The `jr` tables of backend B hold offsets relative to themselves, so they need no relocation. That
matters, because Plan 9's linkers would not relocate words they only see as data. CakeML's export reserves a code buffer it can
write to. It is unused when nothing is compiled at run time, so the Plan 9 version of the preamble can leave it out.

**Per architecture:** arm64 has backend B and the Arm64 CakeML output today, so it needs only the adapters, the `nftr` output mode
and the preamble. amd64 has no proved x86-64 code yet. CakeML compiles backend A's Pancake to x86-64, and that output needs the same
two steps, in 6a syntax and with amd64's convention. An x86-64 backend B would arrive in the same position as the Arm64 one.
