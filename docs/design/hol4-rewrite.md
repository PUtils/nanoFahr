<h1><img src="../logo/nanofahr-mark.svg" alt="" height="32"> Rewriting nanoFahr in HOL4</h1>

**Status: decided 2026-11-06. The machine is written in HOL4 and agrees with the Rocq one on every integer conformance vector; see [hol/](../../hol/README.md).** nanoFahr is rewritten in HOL4, with the VM in Pancake compiled by CakeML. It replaces the
Rocq and C version in this repository, which is then retired.

## Why

**Licensing.** The C VM is built with CompCert, whose licence limits use of the compiler for commercial gain, and a commercial ENOUGH! ships
this VM. HOL4 and CakeML are BSD 3-clause. A rewrite, rather than a port, keeps the new code's origin plain: written for HOL4, not translated
from the Rocq files.

**One prover.** MicroFahr's compiler is proved in HOL4. With the machine in Rocq, its theorem would target a copy of `Machine.v` and `Step.v`
that no theorem ties to the original. With the machine in HOL4, the compiler's theorem is about the real machine.

**No float axioms.** `FloatSpec.v` rests on CompCert's floats and their axioms. HOL4's `binary_ieee` defines IEEE 754 with none.

## Decided

| | |
|---|---|
| Specification and proofs | HOL4, written fresh |
| The VM | Pancake, compiled by CakeML's verified compiler |
| Instructions and `.nfb` | Unchanged, so `mfc`, `nfas` and existing files keep working |
| Where | Here, replacing `theories/` and `src/` |
| The Rocq and C version | Retired once the new one works: archived under a tag, not kept as an oracle |

## What has to be rewritten

Everything the README and TRUST.md promise, in this order:

1. **The machine:** state, decoding, `step`, `run`, the multi-instance `sys_step`, and the float operations as a parameter, as now.
2. **The theorems:** isolation, non-interference, determinism, ending by fuel, the encoding being unambiguous, and what `Assumptions.v` and
   `Invariants.v` hold. These are restated in HOL4 and proved again, not translated.
3. **The file format:** `.nfb` parsing and loading, with what `File.v` says, and that a loaded file meets the machine's assumptions.
4. **The VM in Pancake,** with a proof that it implements `step`, as VST proves `nf_step` against `Step.step` today. This replaces 64 C
   functions and the loader.
5. **The host boundary:** host calls go through CakeML's FFI to C. That C is trusted, as the C hosts are now.
6. **Tests:** the conformance, system and file vectors, run against the new VM. Until the old one is retired, they also compare the two.
7. **Retiring the old version:** tag it, remove `theories/`, `src/`, VST and CompCert from the build, and update the README and TRUST.md.

## After the VM's floats: what is left before retiring

Planned 2026-11-16, when the Pancake VM was proved to implement `run` for every program, floats included, at `ieee_ops`. Each step says
what exists, what is missing, and what it waits on.

1. **The compiled code.** Done 2026-11-18, as [hol4-compiled-code.md](hol4-compiled-code.md) describes:
   `nfrun_compiled_correct` in `hol/vm/compiled/nfrunCompiledScript.sml`. The runner is compiled to Arm64 in the logic. Machine code
   started from that compiled runner behaves as `main` does, or stops early for lack of stack or heap. CakeML's
   `pan_to_target_compile_semantics` is used for this step, with its code side conditions discharged. Its start state meets
   `main_correct`'s hypotheses. What stays a hypothesis:
   - the machine layout, which every CakeML end-to-end theorem keeps;
   - two facts about the heap;
   - the C side's contract;
   - that the file fits.
2. **Joining `file_safety`.** Done 2026-11-17: `main_safe` in `hol/vm/nfrunSafeScript.sml` says what main reports is a rejection, a
   refused grant, or the end of a run of `loaded_prog` from `loaded_state` that `file_safety` holds of, with no oracle or axiom.
3. **Several instances.** Done 2026-11-18, as [hol4-several-instances.md](hol4-several-instances.md) designs it: `vm_step` and
   `vm_run` carry a frame, `vm_sys_run` in `hol/vm/sys.pnk` is proved against `sys_run` (`vm_sys_run_correct`), and
   `vm_sys_non_interference` carries `non_interference` to the Pancake. `hol/vm/test/run.sh` runs `tests/system.py` against it.
4. **Tests against the new VM.** Done 2026-11-17, and for several instances 2026-11-18: `hol/vm/test/run.sh` runs the compiled VM on all 20,571
   conformance vectors a buffer can hold, floats and host calls included, against the Rocq machine, and the compiled runner on 12,037
   whole files against the C loader and VM, and `tests/system.py` against `vm_sys_run`.
5. **Retiring.** Done 2026-11-18. The Rocq and C version is the tag `rocq-c-final`; `theories/`, `src/`, `ref/`, `bench/`, `ci/`
   and the C tests are gone, and the README and TRUST.md describe the HOL4 proofs and their assumptions. The tests compare with the
   Rocq and C oracles' answers, recorded once in `tests/golden` before they were removed. `nfas` keeps its own unverified copy of
   `parse` in `tools/nf_file.c`. The C API is `hol/vm/rt/nf_vm.h`, over Pancake's exported functions: proved at Pancake's level, but
   CakeML has no theorem for calling an exported function from C.

## Open, and to find out early

- **Proving Pancake code.** Tried on one instruction, `add`, in [`hol/trial`](../../hol/trial/README.md): proved both ways against
  Pancake's semantics in about 100 lines, with no oracle, and seven planted bugs each caught. Then a main loop over two instructions
  with fuel, following `Step.v`: one iteration and the whole loop proved against `step` and `run`, eight distinct planted bugs caught.
  Straight-line code works by symbolic evaluation, and the loop by induction on `run`.
- **What Pancake lacks,** found by the trial: division, the high half of a multiply, floats, and being called from C. Division and `mulhu`
  become software; **floats are software, proved against `binary_ieee`** (decided 2026-11-06), not a trusted call to C; and the VM's loop has
  to be the Pancake program, reaching hosts through its foreign calls. A later CakeML may add some of these; the pin is v3479.
- **Platforms.** CakeML targets x86-64, Arm64, RISC-V, MIPS and Silver. OpenDoctrines also runs on the web and on 32-bit Arm. A target
  without a CakeML backend needs another way, and is that platform's limit, as the roadmap already accepts.
- **Speed.** Pancake ran an earlier benchmark at 5.7 ns per step, against 3.3 for CompCert on a different machine. The native translator
  in the roadmap matters more than either.
- **Licences of what is shipped.** HOL4 and CakeML are BSD 3-clause, so binaries reproduce their notice. Poly/ML, which runs HOL4, is LGPL
  2.1, but it is a tool and nothing of it is shipped. Subdirectories of HOL4 and CakeML have not been audited for third-party files.
