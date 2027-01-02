<!-- The source of TRUST.md. tools/trust.py writes TRUST.md from it and docs/trust/theorems.txt: each {{thm T.n}}, {{theory T}} and
     {{checked}} becomes what the built theories say, so a claim cannot cite a theorem that is not proved and checked. -->
<h1><img src="docs/logo/nanofahr-mark.svg" alt="" height="32"> What you are trusting</h1>

Read this before relying on nanoFahr. A proof is only as strong as the gap between what it talks about and what actually runs.

## Established

Every theorem below is checked by HOL4, with no cheat, oracle or axiom: `hol/checksScript.sml`, `hol/vm/vmSysScript.sml` and
`hol/vm/compiled/nfrunCompiledScript.sml` each fail the build if one appears. {{checked}}

| Claim | Evidence |
|---|---|
| The theorems in the README hold of the machine defined in `hol/machineScript.sml`, for any host and any float functions | {{theory theorems}}, {{theory isolation}}, {{theory encoding}}. A wrong float result is a wrong number in a register, never an escape |
| The machine's float functions are IEEE 754, with one canonical NaN | {{theory floatSpec}}, from HOL4's `binary_ieee`, which has no axioms |
| A file the loader accepts runs safely: only allowed capabilities, no write outside its block, and it stops within its fuel | {{thm endToEnd.file_safety}} |
| `vm_step` and `vm_run` in `hol/vm/vm.pnk` implement `step` and `run` under Pancake's semantics, floats included, and write only the instance's own words. Programs that use the v128 module are outside this: `layout` and the runner's theorems assume it off, which a host gets by leaving bit 4 out of `allow_modules`, so that the loader rejects such files | {{thm vmStepAll.vm_step_correct}}, {{thm vmStepAll.vm_run_implements_run}}. The floats are integer code in `float.pnk`, proved against `ieee_ops` |
| `vm_sys_run` implements `sys_run`, and `non_interference` holds of it | {{thm vmSys.vm_sys_run_correct}}, {{thm vmSys.vm_sys_non_interference}}, for instances laid out as `sys_layout` says |
| The runner, `hol/vm/nfrun.pnk`, loads a file as `fileScript.sml` says and runs it on the VM | {{thm nfrunMain.main_correct}} and {{thm nfrunSafe.main_safe}} |
| The runner's Arm64 machine code behaves as its `main`, or stops early for lack of stack or heap | {{thm nfrunCompiled.nfrun_compiled_correct}}. The bytes are computed in the logic by CakeML's backend, and CakeML's compiler correctness carries the Pancake semantics to them. The register allocation is found outside the logic and checked inside it, so it is not trusted |

## What the runner's theorem assumes

These are hypotheses of {{thm nfrunCompiled.nfrun_compiled_correct}}. [hol4-compiled-code.md](docs/design/hol4-compiled-code.md) gives them in full.

- **The machine layout** that the loader and CakeML's start-up code set up: the registers bounding the heap, the stack limits, and the
  code installed where the theorem says. Every CakeML end-to-end theorem keeps these. That the heap's base is 8-byte aligned, and
  that every heap address holds a word, are proved from them, not assumed.
- **The C side's contract.** `hol/vm/rt/nfrt.c` must fill the buffers of @args, @allow and @file as their lengths say, and the hosts
  must answer as `host_ok` says. It is about 180 lines that move bytes and decide nothing, and it is not proved.
- **That the file fits in the heap**, with the table `vm_prep` writes, 16 bytes an instruction. `main` checks this and refuses with
  status 2 when it does not, but the theorem assumes it.

## What the C API has, and does not have

`build/libnfvm.a` is `vm.pnk`, `float.pnk`, `vec.pnk`, `sys.pnk` and `fast.pnk` with the entry points in `hol/vm/api.pnk`, and
`hol/vm/rt/nf_vm.c`. `nf_run` calls `fast.pnk`'s `vm_prep` then `vm_fast`; `nf_run_slow` calls `vm_run`. `nf_vm.c` accepts the
v128 module (bit 4), and `vec.pnk` is compiled into the shipped bytes, but the Pancake theorems below assume bit 4 off (through
`layout`), so they are no evidence for a program that uses the v128 module: such a run is tested (`tests/simd.py`), not proved.

- **Proved:** what `vm_step`, `vm_run` and `vm_sys_run` do under Pancake's semantics, as above. For `nf_run`: `vm_prep_correct`
  (`hol/vm/fastPrepRunScript.sml`), that `vm_prep` writes the table and keeps `rep`, and `vm_fast_correct` (`fastVmScript.sml`),
  that from that table `vm_fast` ends as `vm_run` does; `call_vm_prep` and `call_vm_fast` (`fastGoScript.sml`) are the two as
  calls, one after the other. They need the table apart from every word the VM reads (`tbl_ok`).
- **Not proved:** that `nf_vm.c` puts the table where `tbl_ok` asks. It does so by construction, after the instance's memory, and the
  tests run every conformance vector through `nf_run`.
- **Proved in the logic, each resting on a named re-entry hypothesis:** that they keep doing it when C calls them. `api.pnk` compiled
  in the logic (`hol/capi`) gives a from-C theorem per entry — `nf_pk_step_from_c`, `nf_pk_run_from_c`, `nf_pk_run_slow_from_c` and
  `nf_pk_sys_run_from_c` — that re-entering the export at its compiled address realises the entry's VM effect (`vm_step` /
  `vm_prep`+`vm_fast` / `vm_run` / `vm_sys_run`), restores the callee-saved registers and the stack pointer, and keeps the CakeML
  memory invariant; and `nf_pk_step_drives_run`, that a sequence of such calls realises `run`. The entry's Pancake theorem above is
  the evidence that the source computes that effect, not a discharge of the re-entry hypothesis.
- **Assumed — two hypotheses, and only two:** `cake_enter_ok` (the single-instance entries) and `cake_sys_enter_ok` (the system
  entry), each that the emitted C-entry trampoline re-enters the export under the C ABI and returns as one VM step leaves it. CakeML
  v3479 proves its compiler correct for a program run from `main` and has no theorem for an exported function called from C, so these
  stay assumed — visible named antecedents on every from-C theorem — until that re-entry metatheory exists, which it does not yet.
  Two points about these hypotheses are settled only at that discharge: a trivial memory invariant would satisfy them vacuously, so
  the discharge fixes a concrete invariant and establishes it at start-up; and the trampoline's register-save area just below the
  stack pointer must lie apart from the control block, the instance memory and the CakeML heap.
- **Required of the caller, a different thing from the two hypotheses:** the from-C theorems also carry `lay_ok` (the function region
  and its table apart from the VM's state); a re-entry capability (between calls the caller re-establishes an entry state — for a
  sequence of steps by a path that leaves memory unchanged, for a sequence of distinct bound calls by writing a fresh pc, fuel and
  status into the control-block head); and `inv_cb_apart` (the memory invariant does not read the 56-byte control block, so a head
  write preserves it — the concrete invariant of the discharge satisfies it, since `lay_ok` keeps the control block apart from the
  code and heap). These are what a correct embedding must do, stated as visible antecedents; a caller that breaks one is owed
  nothing. They are caller obligations, not trusted assumptions, and are not among the two counted above.
- **Ships the proved bytes:** `build/libnfvm.a` is linked from the in-logic `api_compiled.S`, the bytes `api_from_word_0` is
  about, so the from-C theorems are about the bytes that ship. `check-pk` is a structural cross-check against the `cake` binary's
  compile of the same sources on the exported entry surface — the four `cdecl(nf_pk_*)` trampolines, byte-identical, and the
  exported symbol table, name, position and length, identical. Function bodies may differ: the two compiles allocate registers by
  different passes that reach different, equally valid colourings.
- **Not proved:** that `nf_vm.c` lays instances out as `rep` and `sys_layout` ask. It does so by construction, one block per instance
  allocated in the VM's own memory, and the tests run every conformance vector and `tests/system.py` through it.
- **`nf_run_native`** runs Arm64 code `nftr` wrote. `nftr_compiled_correct` (`hol/tr/a64/nftr/compiled/nftrCompiledScript.sml`) says
  the `nftr` binary writes the code that `a64_run_correct` (`hol/tr/a64/a64RunScript.sml`) is about, which does what `run` does under
  HOL4's L3 model of ARMv8. `a64_run_correct` assumes what `nf_vm.c` does by construction, where things lie in memory, and that
  calling `nf_pk_step` does one `step`. It also assumes the processor's alignment check on loads and stores (`SCTLR_EL1.A`) is off,
  as macOS and Linux run user programs: with it on, a load or store at an address that is not a multiple of its width would fault
  where the theorem says it reads or writes memory. **Not proved:** the check in `nf_vm.c` that the instance's code is the code
  translated, and that the processor is as L3 models it.
- **Assumed:** that a host function does not call the API (it is refused if it does), keeps no pointer to its buffers, and writes no
  more than its output limit.

## What threads have, and do not have

`build/threads/libnfthreads.a` runs instances as threads on separate cores, with channels, shared blocks and hand-over
(`hol/vm/rt/nf_threads.h`, [simd-and-threads.md](docs/design/simd-and-threads.md#what-is-built)).

- **Proved,** in `hol/threadsScript.sml`, of threads built on `step`: steps of different threads commute (`tstep_commute`), so every
  schedule that reaches an ending reaches the same one, deadlocks included (`kahn_determinism`). A shared block nobody holds, whose
  name no thread can still make, is never held again (`unheld_stays_unheld_run`), so the last holder may free it. A handed-over block
  reads as the Undefined word to its sender (`move_poisons`, `move_reads_undefined`). A thread that does no thread operation steps as
  the machine does (`tstep_plain`).
- **Assumed:** that compiled sequential code on disjoint memory runs correctly on separate cores. Neither CakeML nor CompCert has a
  notion of threads, so no theorem covers it. It is what every C program with threads and no shared data relies on. Each core runs
  its own copy of the compiled VM, on its own threads' memory, and enters no other copy.
- **Not proved:** `nf_threads.c`, about 900 lines that do the thread operations as `op_eff` says: channels, counts, the refcount
  of a shared block, and which thread runs next. `tests/threads.py` checks it, as `hol/vm/README.md` says: the same ending under eight
  schedules for 400 random systems, and the expected results for ten directed ones. The C API's gaps above apply to it too.
- **Hosts.** Each thread's host answers from that thread's own world, split from its parent's. A host that shares state between
  threads is a channel `kahn_determinism` does not cover, as for `non_interference`.

## What a web page has, and does not have

A web page can run the proved runner. `hol/wasm` compiles `nfrun.pnk`, with the VM and the prepared interpreter, to WebAssembly in
the logic, with `pan_to_wasm`, and writes the result as `hol/wasm/runner/nfrun.wasm`, 20 KB. microFahr's `mfc --target web` uses
it, in a web worker by default or through JavaScript Promise Integration. [webassembly.md](docs/design/webassembly.md) says how it
was built.

- **Proved:** `nfrun_file_correct`, in `hol/wasm/runner/nfrunWasmScript.sml`: the bytes of `nfrun.wasm`, for every size of memory
  from 0 to 65,535 pages and with any custom sections after them, decode to a module whose exported `main` does what `main_correct`
  says of `nfrun.pnk`. So `nfrun_out_safe` holds of a page's runner as of the native one. It rests on `compile_prog_correct`,
  `pan_to_wasm`'s theorem, and on the same hypotheses about the host as `nfrun_compiled_correct`.
- **Tested:** `hol/wasm/test/semantics.py` runs the WebAssembly semantics and node's engine, which is Chrome's, on 6,000 random
  programs, and they agree; `hol/wasm/test/run.sh` runs `nfrun.wasm` under node on 12,037 whole files, against the HOL4 reference,
  and every answer agrees. microFahr's `tests/web.py` runs pages of each mode in Chrome.
- **Trusted:** that `hol/wasm`'s semantics, from CakeML's `wasm` branch with the corrections its README lists, is WebAssembly's on
  the instructions the runner uses; that `dec_module` reads the binary format as a browser does; and the browser's engine. The
  page's script, the host, is trusted as `nfrt.c` is. The browser's own sandbox is around all of it.

`make web` still builds `build/web/nfweb.wasm` from `web/`: the C VM of the retired Rocq version, `web/nf_vm.c`, with
`web/nfweb.c`, `nfrun.pnk`'s `main` written again in C. A page built with `mfc --web c` runs it.

- **Proved:** nothing about that code. VST once proved `nf_step` against the Rocq model, at `rocq-c-final`, and that model and proof
  are retired.
- **Tested:** `web/test/run.sh` runs the 20,571 conformance vectors through `nf_vm.c` natively, and compiled to WebAssembly under
  node, against the HOL4 reference and against the proved Pancake VM; and 12,037 whole files through `nfweb.c` natively, and through
  `build/web/nfweb.wasm` itself under node, against the HOL4 reference. Every answer agreed.
- **Trusted:** the C, clang's compile of it to WebAssembly, and the browser's WebAssembly engine.

| Component | Why it matters |
|---|---|
| HOL4's kernel | It checks every proof here. The proofs of `hol/`'s own theories (all but `checks`), and of CakeML's Pancake semantics and parser, are also checked by CakeML's proved article reader, from HOL's three axioms: [certificates.md](docs/design/certificates.md). Those of `hol/vm` and `hol/ref` are not |
| CakeML's semantics of Pancake and its model of Arm64 | The compiler's theorem, and so the runner's, is relative to them |
| CakeML's assembly printer and start-up code (`export_arm8`) | They turn the bytes into `nfrun_compiled.S`, as in all of CakeML |
| The system assembler and linker | They turn the assembly into a binary |
| `hol/vm/rt/nfrt.c`, `nf_vm.c` and your host functions | The C side, as above |
| `hol/wasm`'s WebAssembly semantics and decoder, and the browser's engine | What a proved web page runs on, as above. Tested against Chrome's engine |
| `web/`, clang's WebAssembly backend | A page built with `mfc --web c`. Tested, not proved |
| The CPU and OS | Below the line this project draws |

## Evidence, not proof

| Claim | Evidence | Gap |
|---|---|---|
| The compiled VM, runner and API agree with the retired Rocq specification and C loader | `hol/vm/test/run.sh`: 20,571 conformance vectors, 12,037 whole files, 400 systems, through the test harnesses and through the C API | Only the inputs tried. The oracle is the HOL4 reference in `hol/ref`, the specification translated to CakeML by a proof-producing translator; the harness around it is not proved. Its answers are checked against the Rocq and C ones, recorded once (`tests/golden.py`) |
| The WebAssembly VM agrees with the machine | `web/test/run.sh`: the same 20,571 vectors and 12,037 files, natively and under node | Only the inputs tried, and only node's engine and Chrome's; other browsers are not run |
| The tests notice bugs | Bugs planted in the VM, the loader and the multi-instance layer were caught, as `hol/vm/README.md` lists | Only those bugs |
| The proofs use the rules they claim | Bugs planted in `machineScript.sml` and `fileScript.sml` each broke a theorem, as `hol/README.md` lists | Only those rules |
| The assembler encodes what it should | `tests/asm.py`, against an encoder written apart from it, with what it writes run by the compiled runner | It is not proved and does not need to be: a bug makes a wrong program, not an escape |

## Not established

- **Timing and speculation.** The theorems describe what instructions do, not how long they take or what the CPU does speculatively.
  Spectre-style attacks and timing channels are outside them, so two instances in one process could still leak secrets to each other.
  Separate processes are the mitigation today.
- **Host functions.** A capability is exactly as safe as the function behind it, and this is the likeliest place for a future CVE: a
  byte call can carry anything a plugin wants into a parser or a file path. The theorems show a program reaches only what it was
  granted, not that what you granted is safe. Instances sharing capabilities can communicate through the host, and `non_interference`
  does not apply to them. It also fixes the schedule, so a scheduler that reacts to one instance while running another is outside it.
- **Whether the specification says what was meant.** Nothing proves the rules are the right rules. Agreement with the independent Rocq
  specification and C VM, while they existed, is a check on this, not a proof of it.
- **Resource use by the VM itself.** Fuel charges every instruction 1, so it bounds steps, not wall-clock time, and instructions that
  do very different amounts of work cost the same, including `fsqrt` and `fdiv` against `add`. Host calls are not bounded by it.
  `hostio` costs one unit of fuel for up to `2 * io_cap` bytes of copying, so keep `io_cap` small until
  [instruction costs](docs/design/instructions.md#fuel-costs) arrive. Running out of CakeML's stack or heap stops the runner early,
  which the theorem allows: it is a stop, not an escape.
- **Other targets.** The compiled code and its theorem are for Arm64. CakeML has backends for x86-64, RISC-V, MIPS and Silver, but
  nothing here is compiled or proved for them, and there is none for WebAssembly or 32-bit Arm. WebAssembly has the tested C VM
  above instead.
- **GPU results.** FahrGPU has no GPU backend yet, but when it does, nothing here will prove that a vendor's driver, shader compiler
  and GPU compute FahrGPU's definition, and testing only samples it. So the design grants FahrGPU at one of three levels
  ([graphics.md](docs/design/graphics.md#how-much-a-program-trusts-the-gpu)). At the proved level nothing runs on a GPU. At the
  display level a GPU only fills buffers that are shown and never come back to the program. At the compute level a program's
  results rest on the vendor, and its trust report says so. Isolation holds at every level.
- **Homomorphic execution and its decrypter.** A `crypt {}` protected region lowers its secret operations to an FHE circuit and
  runs holding ciphertext handles in place of values. That the lowered circuit computes the program, is oblivious, and keeps its
  noise under the decryption threshold with a bounded run-failure probability is proved in `hol/fhe/`; three things around it are
  not. The LWE/RLWE parameters are assumed secure — an estimate from the lattice estimator, not a theorem. TFHE-rs is assumed to
  implement its operations as the host's plaintext model specifies. And the single small decrypter that turns a ciphertext back
  into plaintext is protected by `reverse{}`'s techniques ([reverse.md](docs/design/reverse.md)) — a key provider, progressive
  decryption from genuine state, a licence token — which is hardening, not a proof. FHE confines the attack surface to that one
  component: everything around it holds only ciphertexts, with no key to trace and no plaintext to dump, so the whole is as strong
  as the decrypter and no stronger.

{{statements}}
