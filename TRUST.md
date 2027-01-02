<h1><img src="docs/logo/nanofahr-mark.svg" alt="" height="32"> What you are trusting</h1>

Read this before relying on nanoFahr. A proof is only as strong as the gap between what it talks about and what actually runs.

## Established

Every theorem below is checked by HOL4, with no cheat, oracle or axiom: `hol/checksScript.sml`, `hol/vm/vmSysScript.sml` and
`hol/vm/compiled/nfrunCompiledScript.sml` each fail the build if one appears. This file is generated (`make trust`) from the built theories: 1461 theorems in 97 theories of `hol/`, none resting on an oracle or an axiom, and each theorem named below is there, at the line linked.

| Claim | Evidence |
|---|---|
| The theorems in the README hold of the machine defined in `hol/machineScript.sml`, for any host and any float functions | [`hol/theoremsScript.sml`](hol/theoremsScript.sml) (29 theorems), [`hol/isolationScript.sml`](hol/isolationScript.sml) (31 theorems), [`hol/encodingScript.sml`](hol/encodingScript.sml) (9 theorems). A wrong float result is a wrong number in a register, never an escape |
| The machine's float functions are IEEE 754, with one canonical NaN | [`hol/floatSpecScript.sml`](hol/floatSpecScript.sml) (13 theorems), from HOL4's `binary_ieee`, which has no axioms |
| A file the loader accepts runs safely: only allowed capabilities, no write outside its block, and it stops within its fuel | [`file_safety`](hol/endToEndScript.sml#L23) |
| `vm_step` and `vm_run` in `hol/vm/vm.pnk` implement `step` and `run` under Pancake's semantics, floats included, and write only the instance's own words. Programs that use the v128 module are outside this: `layout` and the runner's theorems assume it off, which a host gets by leaving bit 4 out of `allow_modules`, so that the loader rejects such files | [`vm_step_correct`](hol/vm/vmStepAllScript.sml#L45), [`vm_run_implements_run`](hol/vm/vmStepAllScript.sml#L63). The floats are integer code in `float.pnk`, proved against `ieee_ops` |
| `vm_sys_run` implements `sys_run`, and `non_interference` holds of it | [`vm_sys_run_correct`](hol/vm/vmSysScript.sml#L152), [`vm_sys_non_interference`](hol/vm/vmSysScript.sml#L176), for instances laid out as `sys_layout` says |
| The runner, `hol/vm/nfrun.pnk`, loads a file as `fileScript.sml` says and runs it on the VM | [`main_correct`](hol/vm/nfrunMainScript.sml#L1349) and [`main_safe`](hol/vm/nfrunSafeScript.sml#L37) |
| The runner's Arm64 machine code behaves as its `main`, or stops early for lack of stack or heap | [`nfrun_compiled_correct`](hol/vm/compiled/nfrunCompiledScript.sml#L155). The bytes are computed in the logic by CakeML's backend, and CakeML's compiler correctness carries the Pancake semantics to them. The register allocation is found outside the logic and checked inside it, so it is not trusted |

## What the runner's theorem assumes

These are hypotheses of [`nfrun_compiled_correct`](hol/vm/compiled/nfrunCompiledScript.sml#L155). [hol4-compiled-code.md](docs/design/hol4-compiled-code.md) gives them in full.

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

## The statements

Each theorem cited above, as HOL4 prints it from the built theory: what is claimed, word for word, and the definitions of this repository its statement uses, which are what a reader must read to know what it means.

<details><summary><code>file_safety</code>, in <code>hol/endToEndScript.sml</code></summary>

```
parse l f = Accepted i /\ grant_ok allow f i ==>
(!c. (loaded_prog f i).granted c ==> allowed allow c) /\
(!n x.
   (loaded_prog f i).mem_size <= x ==>
   (FST (run fo host n (loaded_prog f i) (loaded_state f i fuel) w)).mem x =
   0w) /\
(FST (run fo host (SUC fuel) (loaded_prog f i) (loaded_state f i fuel) w)).
stat <> Running /\
((!c. ~(loaded_prog f i).granted c) ==>
 !n. run fo h1 n (loaded_prog f i) (loaded_state f i fuel) w =
     run fo h2 n (loaded_prog f i) (loaded_state f i fuel) w)
```

Its statement uses [`loaded_state`](hol/fileScript.sml#L140), [`loaded_prog`](hol/fileScript.sml#L134), [`run`](hol/machineScript.sml#L417), [`allowed`](hol/fileScript.sml#L119), [`grant_ok`](hol/fileScript.sml#L125), [`parse`](hol/fileScript.sml#L84).

</details>

<details><summary><code>vm_step_correct</code>, in <code>hol/vm/vmStepAllScript.sml</code></summary>

```
vm_step_ok ieee_ops (:'ffi)
```

Its statement uses [`ieee_ops`](hol/floatSpecScript.sml#L35), [`vm_step_ok`](hol/vm/vmLoopScript.sml#L18).

</details>

<details><summary><code>vm_run_implements_run</code>, in <code>hol/vm/vmStepAllScript.sml</code></summary>

```
rep k r m c h t.memory t.memaddrs t.be p s /\
layout k r m c h t.memaddrs p /\ s.stat = Running /\ core_in t.code /\
float_in t.code /\ t.locals = fmupdate «k» (ValWord k) FEMPTY /\
host_ok t.ffi.oracle /\ (step_clock h p + 3) * (s.fuel + 1) <= t.clock ==>
?ck M'.
  evaluate (vm_run_body,t) =
  (SOME
     (Return
        (ValWord
           (stat_code
              (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat))),
   t with
   <|locals := FEMPTY; clock := ck; memory := M';
     ffi := SND (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)|>) /\
  frame k r m h p M' t.memory /\
  rep k r m c h M' t.memaddrs t.be p
    (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)) /\
  (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat <> Running
```

Its statement uses [`ffi_hosts`](hol/vm/vmStepScript.sml#L126), [`ieee_ops`](hol/floatSpecScript.sml#L35), [`run`](hol/machineScript.sml#L417), [`rep`](hol/vm/vmStepScript.sml#L26), [`frame`](hol/vm/vmStepScript.sml#L86), [`stat_code`](hol/vm/vmStepScript.sml#L11), [`vm_run_body`](hol/vm/vmProgScript.sml), [`step_clock`](hol/vm/vmLoopScript.sml#L11), [`host_ok`](hol/vm/vmStepScript.sml#L141), [`float_in`](hol/vm/vmFloatProgScript.sml#L15), [`core_in`](hol/vm/vmProgScript.sml#L16), [`layout`](hol/vm/vmStepScript.sml#L58).

</details>

<details><summary><code>vm_sys_run_correct</code>, in <code>hol/vm/vmSysScript.sml</code></summary>

```
sys_rep ks n kf rf mf cf hf t.memory t.memaddrs t.be progs ss /\
sys_layout ks n kf rf mf cf hf t.memaddrs progs sp (LENGTH sched) /\
sched_at t.memory sp sched /\ EVERY (\i. i < n) sched /\ core_in t.code /\
float_in t.code /\ host_ok t.ffi.oracle /\
FLOOKUP t.locals «ks» = SOME (ValWord ks) /\
FLOOKUP t.locals «n» = SOME (ValWord (n2w n)) /\
FLOOKUP t.locals «sp» = SOME (ValWord sp) /\
FLOOKUP t.locals «len» = SOME (ValWord (n2w (LENGTH sched))) /\
FLOOKUP t.locals «j» = NONE /\
SUM (MAP (\i. step_clock (hf i) (progs i) + 3) sched) <= t.clock ==>
?ck M'.
  evaluate (vm_sys_run_body,t) =
  (SOME (Return (ValWord 0w)),
   t with
   <|locals := FEMPTY; clock := ck; memory := M';
     ffi := SND (sys_run ieee_ops ffi_hosts progs sched ss t.ffi)|>) /\
  (!a. ~sys_wr n kf rf mf hf progs a ==> M' a = t.memory a) /\
  sys_rep ks n kf rf mf cf hf M' t.memaddrs t.be progs
    (FST (sys_run ieee_ops ffi_hosts progs sched ss t.ffi))
```

Its statement uses [`ffi_hosts`](hol/vm/vmStepScript.sml#L126), [`ieee_ops`](hol/floatSpecScript.sml#L35), [`sys_run`](hol/machineScript.sml#L429), [`sys_rep`](hol/vm/vmSysScript.sml#L45), [`sys_wr`](hol/vm/vmSysScript.sml#L51), [`vm_sys_run_body`](hol/vm/vmSysProgScript.sml), [`step_clock`](hol/vm/vmLoopScript.sml#L11), [`host_ok`](hol/vm/vmStepScript.sml#L141), [`float_in`](hol/vm/vmFloatProgScript.sml#L15), [`core_in`](hol/vm/vmProgScript.sml#L16), [`sched_at`](hol/vm/vmSysScript.sml#L68), [`sys_layout`](hol/vm/vmSysScript.sml#L57).

</details>

<details><summary><code>vm_sys_non_interference</code>, in <code>hol/vm/vmSysScript.sml</code></summary>

```
sys_rep ks n kf rf mf cf hf t1.memory t1.memaddrs t1.be progs1 ss1 /\
sys_rep ks n kf rf mf cf hf t2.memory t2.memaddrs t2.be progs2 ss2 /\
sys_layout ks n kf rf mf cf hf t1.memaddrs progs1 sp (LENGTH sched) /\
sys_layout ks n kf rf mf cf hf t2.memaddrs progs2 sp (LENGTH sched) /\
sched_at t1.memory sp sched /\ sched_at t2.memory sp sched /\
EVERY (\i. i < n) sched /\ core_in t1.code /\ float_in t1.code /\
core_in t2.code /\ float_in t2.code /\ host_ok t1.ffi.oracle /\
t2.ffi = t1.ffi /\ t1.locals = t2.locals /\
FLOOKUP t1.locals «ks» = SOME (ValWord ks) /\
FLOOKUP t1.locals «n» = SOME (ValWord (n2w n)) /\
FLOOKUP t1.locals «sp» = SOME (ValWord sp) /\
FLOOKUP t1.locals «len» = SOME (ValWord (n2w (LENGTH sched))) /\
FLOOKUP t1.locals «j» = NONE /\
SUM (MAP (\i. step_clock (hf i) (progs1 i) + 3) sched) <= t1.clock /\
SUM (MAP (\i. step_clock (hf i) (progs2 i) + 3) sched) <= t2.clock /\
i < n /\ progs1 i = progs2 i /\ ss1 i = ss2 i /\
(!j c. j <> i ==> ~(progs1 j).granted c) /\
(!j c. j <> i ==> ~(progs2 j).granted c) ==>
?ck1 M1 ck2 M2 s w.
  evaluate (vm_sys_run_body,t1) =
  (SOME (Return (ValWord 0w)),
   t1 with <|locals := FEMPTY; clock := ck1; memory := M1; ffi := w|>) /\
  evaluate (vm_sys_run_body,t2) =
  (SOME (Return (ValWord 0w)),
   t2 with <|locals := FEMPTY; clock := ck2; memory := M2; ffi := w|>) /\
  rep (kf i) (rf i) (mf i) (cf i) (hf i) M1 t1.memaddrs t1.be (progs1 i) s /\
  rep (kf i) (rf i) (mf i) (cf i) (hf i) M2 t2.memaddrs t2.be (progs1 i) s
```

Its statement uses [`rep`](hol/vm/vmStepScript.sml#L26), [`vm_sys_run_body`](hol/vm/vmSysProgScript.sml), [`step_clock`](hol/vm/vmLoopScript.sml#L11), [`host_ok`](hol/vm/vmStepScript.sml#L141), [`float_in`](hol/vm/vmFloatProgScript.sml#L15), [`core_in`](hol/vm/vmProgScript.sml#L16), [`sched_at`](hol/vm/vmSysScript.sml#L68), [`sys_layout`](hol/vm/vmSysScript.sml#L57), [`sys_rep`](hol/vm/vmSysScript.sml#L45).

</details>

<details><summary><code>main_correct</code>, in <code>hol/vm/nfrunMainScript.sml</code></summary>

```
t.locals = FEMPTY /\ aligned 3 t.base_addr /\
t.top_addr = t.base_addr + n2w (8 * nw) /\
w2n t.base_addr + 8 * nw < 18446744073709551616 /\
(!y. y < 8 * nw /\ y MOD 8 = 0 ==> t.base_addr + n2w y IN t.memaddrs) /\
(!x. x IN t.memaddrs ==> ?w. t.memory x = Word w) /\ (t.be <=> F) /\
core_in t.code /\ float_in t.code /\ fast_in t.code /\ nfrun_in t.code /\
host_ok t.ffi.oracle /\ LENGTH ab = 64 /\ fills t.ffi.oracle «args» ab /\
fills t.ffi.oracle «allow» allow /\ fills t.ffi.oracle «file» fb /\
le64 ab 48 = LENGTH fb /\ le64 ab 56 = LENGTH allow /\
LENGTH allow < 2 ** 56 /\ LENGTH fb < 2 ** 56 /\
320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) <= 8 * nw /\
3 * LENGTH fb + 100 <= t.clock /\
(!i. parse (args_lims ab) fb = Accepted i ==>
     i.i_io_cap < 2 ** 32 /\ i.i_mem_size < 2 ** 56 /\
     320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) +
     8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) +
     8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) +
     16 * i.i_code_len <= 8 * nw /\
     (312 + i.i_cap_count + 3 * i.i_io_cap) * (le64 ab 0 + 1) +
     2 * i.i_cap_count + i.i_mem_size + 3 * i.i_code_len + 3 * LENGTH fb +
     210 <= t.clock) ==>
?ffi0 t'.
  ffi0.oracle = t.ffi.oracle /\
  evaluate (main_body,t) =
  (FST (main_end (nfrun_out ieee_ops ab allow fb ffi0)),t') /\
  t'.ffi = SND (main_end (nfrun_out ieee_ops ab allow fb ffi0))
```

Its statement uses [`ieee_ops`](hol/floatSpecScript.sml#L35), [`nfrun_out`](hol/vm/nfrunMainScript.sml#L1132), [`main_end`](hol/vm/nfrunMainScript.sml#L710), [`main_body`](hol/vm/nfrunProgScript.sml), [`le64`](hol/fileScript.sml#L47), [`args_lims`](hol/vm/nfrunMainScript.sml#L1127), [`parse`](hol/fileScript.sml#L84), [`fills`](hol/vm/nfrunMainScript.sml#L167), [`host_ok`](hol/vm/vmStepScript.sml#L141), [`nfrun_in`](hol/vm/nfrunProgScript.sml#L15), [`fast_in`](hol/vm/fastProgScript.sml#L15), [`float_in`](hol/vm/vmFloatProgScript.sml#L15), [`core_in`](hol/vm/vmProgScript.sml#L16).

</details>

<details><summary><code>main_safe</code>, in <code>hol/vm/nfrunSafeScript.sml</code></summary>

```
t.locals = FEMPTY /\ aligned 3 t.base_addr /\
t.top_addr = t.base_addr + n2w (8 * nw) /\
w2n t.base_addr + 8 * nw < 18446744073709551616 /\
(!y. y < 8 * nw /\ y MOD 8 = 0 ==> t.base_addr + n2w y IN t.memaddrs) /\
(!x. x IN t.memaddrs ==> ?w. t.memory x = Word w) /\ (t.be <=> F) /\
core_in t.code /\ float_in t.code /\ fast_in t.code /\ nfrun_in t.code /\
host_ok t.ffi.oracle /\ LENGTH ab = 64 /\ fills t.ffi.oracle «args» ab /\
fills t.ffi.oracle «allow» allow /\ fills t.ffi.oracle «file» fb /\
le64 ab 48 = LENGTH fb /\ le64 ab 56 = LENGTH allow /\
LENGTH allow < 2 ** 56 /\ LENGTH fb < 2 ** 56 /\
320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) <= 8 * nw /\
3 * LENGTH fb + 100 <= t.clock /\
(!i. parse (args_lims ab) fb = Accepted i ==>
     i.i_io_cap < 2 ** 32 /\ i.i_mem_size < 2 ** 56 /\
     320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) +
     8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) +
     8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) +
     16 * i.i_code_len <= 8 * nw /\
     (312 + i.i_cap_count + 3 * i.i_io_cap) * (le64 ab 0 + 1) +
     2 * i.i_cap_count + i.i_mem_size + 3 * i.i_code_len + 3 * LENGTH fb +
     210 <= t.clock) ==>
?ffi0 out ffi' t'.
  ffi0.oracle = t.ffi.oracle /\
  nfrun_out ieee_ops ab allow fb ffi0 = (out,ffi') /\
  evaluate (main_body,t) = (FST (main_end (out,ffi')),t') /\
  t'.ffi = SND (main_end (out,ffi')) /\
  ((?e. parse (args_lims ab) fb = Rejected e /\
        out = (1w,n2w (err_num e),0w,0w) /\ ffi' = ffi0) \/
   (?i. parse (args_lims ab) fb = Accepted i /\ ~grant_ok allow fb i /\
        out = (1w,8w,0w,0w) /\ ffi' = ffi0) \/
   ?i s.
     parse (args_lims ab) fb = Accepted i /\ grant_ok allow fb i /\
     run ieee_ops ffi_hosts (SUC (le64 ab 0)) (loaded_prog fb i)
       (loaded_state fb i (le64 ab 0)) ffi0 = (s,ffi') /\ out = run_out s /\
     s.stat <> Running /\
     (!c. (loaded_prog fb i).granted c ==> allowed allow c) /\
     (!x. (loaded_prog fb i).mem_size <= x ==> s.mem x = 0w) /\
     ((!c. ~(loaded_prog fb i).granted c) ==>
      !h. run ieee_ops h (SUC (le64 ab 0)) (loaded_prog fb i)
            (loaded_state fb i (le64 ab 0)) ffi0 = (s,ffi')))
```

Its statement uses [`le64`](hol/fileScript.sml#L47), [`loaded_state`](hol/fileScript.sml#L140), [`loaded_prog`](hol/fileScript.sml#L134), [`ieee_ops`](hol/floatSpecScript.sml#L35), [`run`](hol/machineScript.sml#L417), [`allowed`](hol/fileScript.sml#L119), [`run_out`](hol/vm/nfrunMainScript.sml#L477), [`ffi_hosts`](hol/vm/vmStepScript.sml#L126), [`grant_ok`](hol/fileScript.sml#L125), [`args_lims`](hol/vm/nfrunMainScript.sml#L1127), [`parse`](hol/fileScript.sml#L84), [`err_num`](hol/vm/nfrunFunsScript.sml#L393), [`main_end`](hol/vm/nfrunMainScript.sml#L710), [`main_body`](hol/vm/nfrunProgScript.sml), [`nfrun_out`](hol/vm/nfrunMainScript.sml#L1132), [`fills`](hol/vm/nfrunMainScript.sml#L167), [`host_ok`](hol/vm/vmStepScript.sml#L141), [`nfrun_in`](hol/vm/nfrunProgScript.sml#L15), [`fast_in`](hol/vm/fastProgScript.sml#L15), [`float_in`](hol/vm/vmFloatProgScript.sml#L15), [`core_in`](hol/vm/vmProgScript.sml#L16).

</details>

<details><summary><code>nfrun_compiled_correct</code>, in <code>hol/vm/compiled/nfrunCompiledScript.sml</code></summary>

```
is_arm8_machine_config mc ==>
?c'.
  FST (compile_prog_max nfrun_config mc nfrun_decls) =
  SOME (nfrun_bytes,nfrun_bitmaps,c') /\
  !ms s nw ab allow fb cbspace data_sp.
    s.code = FEMPTY /\ s.locals = FEMPTY /\ s.globals = FEMPTY /\
    s.eshapes = FEMPTY /\ 0w <+ mc.target.get_reg ms mc.len_reg /\
    mc.target.get_reg ms mc.len_reg <+ mc.target.get_reg ms mc.ptr2_reg /\
    s.base_addr = mc.target.get_reg ms mc.len_reg /\
    nw = w2n (mc.target.get_reg ms mc.ptr2_reg + -1w * s.base_addr) DIV 8 /\
    s.top_addr = s.base_addr + bytes_in_word * n2w nw /\
    s.memaddrs = addresses s.base_addr nw /\
    aligned 4
      (mc.target.get_reg ms mc.ptr2_reg +
       -1w * mc.target.get_reg ms mc.len_reg) /\
    mc.target.get_reg ms mc.len_reg + bytes_in_word * n2w max_stack_alloc <=+
    mc.target.get_reg ms mc.ptr2_reg /\
    mc.target.get_reg ms mc.ptr2_reg <=+
    mc.target.get_reg ms mc.len2_reg - bytes_in_word * n2w max_stack_alloc /\
    w2n
      (mc.target.get_reg ms mc.ptr2_reg +
       -1w * mc.target.get_reg ms mc.len_reg) <=
    w2n bytes_in_word * (2 * max_heap_limit (:64) nfrun_config.data_conf - 1) /\
    ~s.be /\
    pan_installed nfrun_bytes cbspace nfrun_bitmaps data_sp
      c'.lab_conf.ffi_names (heap_regs nfrun_config.stack_conf.reg_names) mc
      c'.lab_conf.shmem_extra ms (wlab_wloc o s.memory) s.memaddrs
      s.sh_memaddrs /\ host_ok s.ffi.oracle /\ LENGTH ab = 64 /\
    fills s.ffi.oracle «args» ab /\ fills s.ffi.oracle «allow» allow /\
    fills s.ffi.oracle «file» fb /\ le64 ab 48 = LENGTH fb /\
    le64 ab 56 = LENGTH allow /\ LENGTH allow < 2 ** 56 /\
    LENGTH fb < 2 ** 56 /\
    320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) <=
    8 * nw /\
    (!i. parse (args_lims ab) fb = Accepted i ==>
         i.i_io_cap < 2 ** 32 /\ i.i_mem_size < 2 ** 56 /\
         320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) +
         8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) +
         8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) +
         16 * i.i_code_len <= 8 * nw) ==>
    ?ffi0.
      ffi0.oracle = s.ffi.oracle /\
      machine_sem mc s.ffi ms SUBSET
      extend_with_resource_limit'
        (option_lt (SND (compile_prog_max nfrun_config mc nfrun_decls))
           (SOME (FST (read_limits mc.target.config nfrun_config mc ms))))
        {nfrun_behaviour ab allow fb ffi0}
```

Its statement uses [`nfrun_behaviour`](hol/vm/compiled/nfrunCompiledScript.sml#L19), [`nfrun_config`](hol/vm/compiled/nfrunCompiledScript.sml#L14), [`nfrun_decls`](hol/vm/compiled/nfrunCodeScript.sml#L19), [`args_lims`](hol/vm/nfrunMainScript.sml#L1127), [`parse`](hol/fileScript.sml#L84), [`le64`](hol/fileScript.sml#L47), [`fills`](hol/vm/nfrunMainScript.sml#L167), [`host_ok`](hol/vm/vmStepScript.sml#L141), [`nfrun_bitmaps`](hol/vm/compiled/nfrunCompileScript.sml), [`nfrun_bytes`](hol/vm/compiled/nfrunCompileScript.sml).

</details>
