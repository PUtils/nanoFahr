<h1><img src="../../docs/logo/nanofahr-mark.svg" alt="" height="32"> The VM in Pancake</h1>

The implementation of [the machine](../machineScript.sml), written in Pancake and proved, step by step, to do what `step` says. Compiled
by CakeML's verified compiler, it replaced the C VM, `src/nf_vm.c` at the tag `rocq-c-final`. The approach was tried first in [`../trial`](../trial/README.md).

## Layout

A running instance lives in Pancake memory; the only local is `k`, the address of a control block:

| What | Where |
|---|---|
| pc, fuel, status, the halt value | words at `k`, `k + 8`, `k + 16`, `k + 24` |
| where the rest is, and its sizes | words at `k + 32` to `k + 72`: `r`, `m`, `mem_size`, `c`, `code_len`, the modules |
| The 16 registers | 16 words from address `r` |
| The instance's memory | `mem_size` bytes from address `m`, read and written with `ld8` and `st8` |
| The code | `8 * code_len` bytes from address `c` |

A byte of the instance's memory at address `k` is the byte Pancake's `mem_load_byte` gives at `m + k`. Nothing else is assumed about how
Pancake stores words, so the proofs hold whatever its byte order. `rep` and `layout` in [`vmStepScript.sml`](vmStepScript.sml) say this
exactly, and are the definitions to read first when judging these proofs.

## What is proved

**`vm_run_implements_run`** in [`vmStepAllScript.sml`](vmStepAllScript.sml): from Pancake memory representing a running machine, with
enough clock, `vm_run` returns the status of the machine `run` stops in, and leaves memory representing that machine and the world as
`run` leaves it, for every program, with the machine's float functions those of [`floatSpec`](../floatSpecScript.sml) (`ieee_ops`:
IEEE 754 binary64 and binary32, round to nearest even, one canonical NaN). No cheat, oracle or axiom.

It also gives a frame: `vm_run` writes only the words `wr` names, which are the control block, the registers, the instance's memory and
the two scratch buffers. Everything else in memory comes out as it went in.

**`vm_sys_run_correct`** in [`vmSysScript.sml`](vmSysScript.sml): several instances in one Pancake memory, run by `vm_sys_run` in
[`sys.pnk`](sys.pnk) over a schedule of instance numbers, end exactly as the machine's `sys_run` says, with the host's world threaded
through every instance's calls. `sys_layout` is the assumption to read: each instance laid out as one alone, no instance writing a word
another reads (instances may share code or a capability table), and the arrays naming the instances and the schedule written by none.
`vm_sys_non_interference` carries `non_interference` to the Pancake: if no other instance holds a capability, instance `i` ends in the
same machine state, and the world the same, whatever the others hold.

It is built from one theorem per case, each the loop body against `step`:

| Theory | What it proves |
|---|---|
| [`vmStep`](vmStepScript.sml) | The stopped machine, no fuel, and a pc outside the code |
| `vmOpT0` to `vmOpT108` | Each of the 54 opcodes, every trap included, and bytes 0 and 103 |
| `vmOpIll8` to `vmOpIll109` | The six ranges of bytes no instruction has, which trap as illegal |
| [`vmStepAll`](vmStepAllScript.sml) | `vm_step_correct`: every byte is one of those cases (`byte_split`, checked for all 256), so one step is always right |
| [`vmLoop`](vmLoopScript.sml) | `vm_run_correct`: from correct steps, the loop is right, by induction on `run` |
| [`vmSys`](vmSysScript.sml) | `rep_frame`, then `vm_sys_run_correct` by induction on the schedule: one instance's step leaves every other's `rep` |
| [`fastPrepRun`](fastPrepRunScript.sml) | `vm_prep_correct`: `fast.pnk`'s `vm_prep` writes `prep_entry`'s two words for every instruction, keeping `rep` and every word outside the table |
| [`fastVm`](fastVmScript.sml) | `vm_fast_correct`: from that table `vm_fast` ends as `vm_run` does, with the same status, memory and world (through `fastSpec`, `fastPrep`, `fastLoop` and `fastRun`) |
| [`fastGo`](fastGoScript.sml) | `call_vm_prep` and `call_vm_fast`: the two as calls, with ticks left over for what follows |

Below them, [`helpersScript.sml`](helpersScript.sml), [`funsScript.sml`](funsScript.sml) and [`callsScript.sml`](callsScript.sml) prove
each function of `vm.pnk` from exactly the locals a call gives it, and [`arithScript.sml`](arithScript.sml) the arithmetic about words
alone: `mulhu` through four 32-bit products, checked arithmetic through HOL's overflow theorems, `cmul` through 128-bit words, signed and
unsigned division through the shift-and-subtract loop.

Floats are software, in [`float.pnk`](float.pnk). [`floatOpsScript.sml`](../floatOpsScript.sml) gives each routine a mirror on words
and proves it equal to `ieee_ops` (or, for comparison and float-to-int, to the machine's own definitions);
[`floatPanScript.sml`](floatPanScript.sml) proves each Pancake body computes its mirror, the division and square-root loops by
induction; [`vmFloatCallsScript.sml`](vmFloatCallsScript.sml) proves `fop`, the entry point `vm_step` calls, and `vmOpT96` to
`vmOpT108` join it to `step`.

Tested, by [`test/run.sh`](test/run.sh), on code compiled by `cake` for Arm64:

- **The VM** ([`compare.py`](test/compare.py)) runs `vm.pnk` and `float.pnk` on the conformance vectors through a small harness. It
  agrees with the Rocq machine's recorded answers on all 20,571 vectors with memory a buffer can hold, floats and host calls included; the 160 asking for
  4 GiB or more are left out. It also agrees with the HOL4 reference on 1,211 vectors for `sel`, which the Rocq machine never had. Eight bugs planted in it: seven were caught, and the eighth, a carry in the divider, was never needed and
  is gone.
- **The runner** ([`files.py`](test/files.py)) runs all of `nfrun.pnk`, the loader included, on 12,037 whole files: `tests/file.py`'s
  hostile and valid files, and files made from the conformance programs, whose data fills part of memory. On each, what main hands
  `@done`, the final registers and the memory agree with the C loader and `nf_step`. Every refusal and every ending occurs. Three bugs
  planted in the loader (a grant bound, the magic number, the data copied short) were all caught.
- **Several instances** ([`sysharness.pnk`](test/sysharness.pnk), [`sys_ffi.c`](test/sys_ffi.c)) runs `vm_sys_run` under
  [`tests/system.py`](../../tests/system.py), laying each system out as `sys_layout` asks. It agrees with `sys_step` on 400 systems of up
  to four instances sharing one world, and passes the non-interference check and its control, as the C VM does. Five bugs planted were
  all caught: entries skipped, the wrong instance stepped, the schedule cut short, instances sharing registers, and a store writing one
  byte past an instance's memory. The last passes `compare.py`, where nothing lies after memory, and only this test sees it.

## The compiled code

**`nfrun_compiled_correct`** in [`compiled/nfrunCompiledScript.sml`](compiled/nfrunCompiledScript.sml) carries `main_correct` to
machine code. The runner (`vm.pnk`, `float.pnk`, `fast.pnk` and `nfrun.pnk`; `main` runs a file by `vm_prep` then `vm_fast`) is
compiled to Arm64 by evaluating CakeML's backend in the logic
([`nfrunCompileScript.sml`](compiled/nfrunCompileScript.sml)). Started in a machine state that the loader and CakeML's start-up code
have set up, those bytes do one of two things:

- they behave as `main` does;
- or they stop early for lack of stack or heap.

[`arm8BackendScript.sml`](compiled/arm8BackendScript.sml) proves CakeML's Arm64-specialised backend equal to its backend, which
CakeML does not do for a Pancake program. The heap's alignment, and that it holds only words, are proved from the machine layout. What
stays a hypothesis is listed in
[hol4-compiled-code.md](../../docs/design/hol4-compiled-code.md).

The compile writes `compiled/nfrun_compiled.S`. `test/run.sh` builds a binary from it and runs `files.py` on the same 12,037 files,
and it agrees with the C loader and VM on all of them.

## The C side

[`rt/`](rt) holds the C each program needs. Neither file is proved; both move bytes and decide nothing the machine decides.

- **[`nfrt.c`](rt/nfrt.c)** is the runner's: the command line, reading the file, the two hosts, and exiting. Linked with
  `compiled/nfrun_compiled.S`, it is `build/nfrun`, and `test/run.sh` runs `tests/asm.py` on it.
- **[`nf_vm.c`](rt/nf_vm.c) and [`nf_vm.h`](rt/nf_vm.h)** are the C API, over [`api.pnk`](api.pnk)'s exported entry points to
  `vm_step`, `vm_prep` and `vm_fast` (for `nf_run`), `vm_run` (for `nf_run_slow`) and `vm_sys_run`. The VM reaches only its own memory, so `nf_new` lays each instance out there, apart from every
  other, and gives the caller pointers to fill in. `test/run.sh` runs every conformance vector and `tests/system.py` through it, and
  [`api_test.c`](test/api_test.c) shows each rule of the header. CakeML proves nothing about calling an exported function from C, so
  the API has the Pancake theorems and not the machine-code one: [TRUST.md](../../TRUST.md) says what that leaves.

## Threads

[`rt/nf_threads.c`](rt/nf_threads.c) and [`rt/nf_threads.h`](rt/nf_threads.h), built by `make threads` into
`build/threads/libnfthreads.a`, run the threads of [`../threadsScript.sml`](../threadsScript.sml) on real cores. Every instruction a
thread runs is the proved VM, `vm.pnk` and `fast.pnk`, with the entry points in [`threads_api.pnk`](threads_api.pnk). The thread
operations are not in the VM:

- **Stopping at an operation.** Each thread's copy of its code has the byte that names the instruction set to 0 at every thread
  operation, so the VM stops there with `Illegal`, the pc on the operation and its fuel paid, as `step` says. The runtime does the
  operation as `op_eff` says and puts the thread back to running, or, if the operation must wait, gives the fuel back and tries again
  later. So waiting never happens inside the VM, and a thread that waits spends no fuel.
- **One VM copy per core.** CakeML's entry code lets one call in at a time, with one stack. So the library holds eight copies of the
  compiled VM, their symbols renamed `vm0_` to `vm7_` ([`test/threads_build.sh`](test/threads_build.sh)), each with its own heap and
  stack, and a core only ever enters its own. `vm_prep` runs on the thread's own core, before its first `vm_fast`.
- **Hosts.** Each thread has its own host context. A child's is made from its parent's by the embedder's split function, as the
  model's `wsplit`, and nothing else is shared, which is what `kahn_determinism` needs.

What this leaves unproved is in [TRUST.md](../../TRUST.md#what-threads-have-and-do-not-have). [`tests/threads.py`](../../tests/threads.py)
runs ten directed systems and 400 random ones, each under eight schedules: one instruction at a time in four random orders, and whole
runs on 1, 2, 4 and 8 cores. Every system must end the same way under all eight. As a control, the same systems with one world
shared by every thread must not all agree, or the test could pass without the schedule ever changing anything.

## Building

```bash
export HOLDIR=path/to/HOL CAKEMLDIR=path/to/cakeml
$HOLDIR/bin/Holmake -j2
```

About 70 theories, a few hours in all. The compiled code is built apart, in `compiled/`, after the rest: `cd compiled &&
$HOLDIR/bin/Holmake`. That takes about 5 minutes. On a 16 GB machine use `-j2`: memory, not CPU, is the limit. **Holmake does not see
`vm.pnk`:** after editing it, `touch vmProgScript.sml`, or the proofs are checked against the old code.
