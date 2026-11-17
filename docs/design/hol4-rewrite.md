# Rewriting nanoFahr in HOL4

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

1. **The compiled code.** Every VM theorem is about Pancake's semantics. CakeML's `pan_to_target_compile_semantics`
   (`pancake/proofs/pan_to_targetProofScript.sml`) carries a program's `semantics_decls s «main»` to the machine code, given that
   compilation succeeds, `pancake_good_code`, distinct names and parameters, the target's configuration lemmas, and the starting memory
   and registers. Missing: `main_correct` restated as `semantics_decls` (it is about `evaluate (main_body, t)`), the code side conditions
   discharged by evaluation on the whole program (`vm.pnk`, `float.pnk`, the runner), and the start state that theorem assumes shown to
   meet `main_correct`'s hypotheses. Independent of the rest; the largest step.
2. **Joining `file_safety`.** `main_correct` says main hands `@done` what `nfrun_out` gives, and `nfrun_out` is `run` on `loaded_prog`
   and `loaded_state`; `file_safety` in `endToEndScript.sml` is about that same run. Missing: one theorem saying the outcome main reports
   is that of a run `file_safety` holds of. Small, after the float work is committed.
3. **Several instances.** The machine has `sys_step` and `sys_run`, and the C VM `nf_sys_step` and `nf_sys_run`, proved in `System.v` and
   `SysRun.v` with `c_non_interference`. The Pancake VM runs one instance. Missing: deciding whether the rewrite keeps several instances
   in one VM or leaves scheduling to the embedder, then the Pancake loop and its proof against `sys_run`. A design question first.
4. **Tests against the new VM.** `hol/vm/test` runs `vm.pnk` on 10,077 conformance vectors, leaving out host calls, floats and memory
   above 4 MiB; floats are tested by a random comparison with the reference, not by the vectors. Missing: the float and host-call vectors,
   the system and file vectors, and memory above 4 MiB, through a harness that runs the compiled runner. Needs the float work committed.
5. **Retiring.** Tag the Rocq and C version; remove `theories/`, `src/`, the C tests, VST and CompCert from the build; rewrite the README
   and TRUST.md around the HOL4 proofs and their assumptions. Also missing: the C API that `nf_vm.h` gives embedders (OpenDoctrines among
   them), which a Pancake program called through `main` does not offer. Being called from C is one of the gaps the trial found. Last.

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
