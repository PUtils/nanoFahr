# Platforms

What builds and runs off macOS on Apple Silicon. Each guest built the source of `main` (49a555e), with the fixes below. Assembly came
from `cake` v3479 on the Mac: `--target=arm8` for Arm64 guests, `--target=x64` for x86-64. 32-bit and big-endian guests ran
only the portable C VM in `web/` and `nfas`. Backend B's code came from `nftr`. Each guest
then ran `hol/vm/test/run.sh`'s steps without `cake`, plus `web/test/run.sh`'s native steps and the four benchmarks. On guests with no
x86-64 reference binary, the HOL4 reference's answers were recorded on the Mac and replayed for the same inputs.

| Guest | CPU | Proved VM (vectors, files, system, C API) | Compiled runner (`nfrun_compiled.S`) | C VM (`web/`) | Benchmarks | Backend B (`nf_run_native`) |
|---|---|---|---|---|---|---|
| macOS 26.3, Apple clang | Arm64 | pass | pass | pass | pass | pass |
| Debian 12, gcc 12.2, glibc | Arm64 (native) | pass | pass | pass | pass, same step counts as macOS | pass (check, run_native, bench) |
| Alpine 3.25, gcc 15.2, musl | x86-64 (emulated, 4 GB) | pass, against the reference built for x86-64 | n/a (Arm64 code) | pass | pass, same step counts as macOS | n/a |
| Alpine 3.25, gcc 15.2, musl | x86, 32-bit (emulated) | n/a (cake writes 64-bit code only) | n/a | pass | n/a | n/a |
| Alpine 3.25, gcc 15.2, musl | armv7, 32-bit (emulated) | n/a (cake writes 64-bit code only) | n/a | pass | n/a | n/a |
| FreeBSD 14.5 | Arm64 | not run: the VM panics at boot | | | | |
| Windows 11 | Arm64 | not run | | | | |
| Alpine 3.25, gcc 15.2, musl | s390x, 64-bit big-endian (emulated) | n/a (cake has no s390x target) | n/a | pass | n/a | n/a |

## Fixed

- Tests link `basis_ffi.c` with `-lm`, and `web/test/run.sh` links the native C VM with `-lm`. Off macOS, libm is a separate library.
- The bench drivers and `web/test/vectors.c` define `_DEFAULT_SOURCE`. Without it, glibc hides `clock_gettime` and `MAP_ANON` under
  `-std=c11`.
- `nf_vm.c` defines `cml_clear`. cake's x86-64 code for the C API calls it, and cake's Arm64 code does not.

## Open

1. CakeML's `basis_ffi.c` uses `struct timeval` without including `sys/time.h`. glibc and macOS include it through other headers, musl
   does not. Built here with `-include sys/time.h`; the fix belongs upstream.
2. `hol/vm/test/run.sh` builds the reference with `cc -arch x86_64`, which is a macOS-only flag. An Arm64 Linux host has no way to run
   the x86-64 reference, and cake's Arm64 backend cannot do the reference's floats.
3. The FreeBSD 14.5 arm64 VM panics in `msdosfs` (`vm_fault failed`) while it reads its cloud-init seed disk, before the network comes
   up. Its loader ignores console input. Detaching the seed disk from the VM should let it boot.
4. Not yet run: Windows 11 arm64. The VM has Python 3.12 but no C compiler: clang, gcc and cl are all missing.
5. The reference built from cake's x64 output asks `basis_ffi.c` for its default 1 GB heap and 1 GB stack. A guest with 2 GB of memory
   fails every check against it with `malloc: Out of memory`; with 4 GB they pass. Smaller hosts can set `CML_HEAP_SIZE` and
   `CML_STACK_SIZE` for the reference.
