# Discharging the C API's re-entry hypotheses

**Status: scoping, 2026-12-27. Nothing here changes a theorem statement, a hypothesis or `TRUST.md`; the choices D1 to D5 at the
end are open.**

The from-C theorems in [`hol/capi/capiScript.sml`](../../hol/capi/capiScript.sml) hold modulo two hypotheses, stated in
[`hol/tr/a64/a64CakeScript.sml`](../../hol/tr/a64/a64CakeScript.sml) and `capiScript.sml`:

- `cake_enter_ok ext sc cx p base ws cml_inv entry eff`, for the three single-instance entries (`nf_pk_step`, `nf_pk_run`,
  `nf_pk_run_slow`), over the control block `cb`;
- `cake_sys_enter_ok ... entry eff`, for `nf_pk_sys_run`, over the system of instances `sys_cb`.

Both say: from a C-ABI entry state at the export's compiled address (`x0`.. as arguments, `SP_EL0`, a low aligned return address in
`x30`, `a64_ok`), with the VM state represented in memory and `cml_inv` holding, some run of `sys ext` reaches the return address
with the represented state advanced by `eff`, the world advanced by `eff`, `x19`–`x29` and `SP` kept, `cml_inv` kept, and the
96 bytes at `cx_sp` and the region at `base` unchanged. This page scopes proving them: milestone 7 of
[`hol4-call-from-c.md`](hol4-call-from-c.md), after which the from-C theorems hold with no trusted hypothesis.

## What the hypotheses rest on today

The compiled image is CakeML's Pancake backend applied to `api.pnk`. Its parts, as CakeML v3479 builds them:

| Part | Where it comes from | Logical model |
|---|---|---|
| The four export bodies and everything they call | `api_from_word_0`: `api_bytes`, `api_syms`, by evaluation in `apiCompile` | the backend correctness theorem, for a run from `main` |
| `main`, run once by `nf_init` through `cml_main` | the same bytes | `pan_to_target_compile_semantics` covers it, start = `main` |
| Per export, the stub `name: _ldrel x10, name_jmp; b cake_enter; name_jmp: b label` | `export_funcs` in `export_arm8Script.sml`, assembly text | none |
| `cake_enter`: push `x19`–`x30` (12 × 32 bytes below `SP`), check and clear `can_enter`, load `x28`/`x25`/`x27` from `ret_base`/`ret_stack`/`ret_stackend`, `x30` := `cake_return`, `br x10` | `entry_point_code`, assembly text | none |
| `cml_return` / `cake_return`: save `x28`/`x25`/`x27`, set `can_enter`, pop `x19`–`x30`, `ret` | the same | none |
| `cake_ffi*` stubs into C | `ffi_asm`, assembly text | `ffi_interfer` in the target semantics |

`pan_to_target_compile_semantics` (`pancake/proofs/pan_to_targetProofScript.sml`, line 1285) is

> `machine_sem mc ffi ms ⊆ extend_with_resource_limit' (stack bound) {semantics_decls s «main» pan_code}`

for a machine `pan_installed` at the start of the image. Three things in that statement are why it does not give the hypotheses,
even before the trampoline:

1. **It is whole-program.** `start = «main»` is a premise. No CakeML theorem, at any layer, is about entering an exported function:
   no proof script in the pinned tree's backend or Pancake proofs mentions exported functions. The exported set is read only by the exporter.
2. **It is observational.** Its conclusion is about behaviours, the FFI trace and termination, not the final memory. The
   hypotheses conclude `cb sc cx p (FST (eff s w)) ms'.MEM`, a fact about memory after the return. That fact lives in the per-layer
   simulation relations (`pan_installed` ties Pancake memory to machine memory over `memaddrs`), which the top-level theorem
   projects away.
3. **It allows a resource-limit exit.** A run may stop early when CakeML's stack runs out. The hypotheses assert the return.

## What must be proved

Four pieces, each with a statement that can be written now.

### T. The trampoline, over the ARMv8 model

Give the stub, `cake_enter` and `cake_return` a logical referent: word lists `enter_code`, `return_code`, `stub_code name off`,
and step theorems over `a64_next` in the style of `a64RunScript`'s `enter_correct` / `leave_correct`, using `a64ChainLib`:

- `stub_enter_correct`: from `a64_ok ms`, `PC` = the stub, the code at the image, `can_enter` = 1 in memory, the 384 bytes below
  `SP` apart from the image's data, a run of `a64_next` reaches `PC` = the export's label with `x19`–`x30` at `SP − 384`,
  `can_enter` = 0, `x28`/`x25`/`x27` = the saved words, `x30` = the return path, the argument registers unchanged.
- `return_correct`: the converse, from the return path to `PC` = the saved `x30`, with `x19`–`x29`, `SP` restored and
  `can_enter` = 1.

`_ldrel` is `adrp`+`add`, so the theorems are relative to the image base, which the bytes fix only at link time. This is the
cheap, self-contained piece; it uses CakeML nothing. It is only worth something if the shipped trampoline is these words, which
means emitting them in the logic rather than as CakeML's assembly text (D3).

### C. Re-entry of CakeML-compiled code

The long pole. A theorem of this shape, call it `pan_to_target_reenter`:

> If machine state `ms` is `resumable` for Pancake state `s` (the image installed, the CakeML registers `x28`/`x25`/`x27` holding
> the saved stack words, the memory relation over `memaddrs`, the CakeML stack at its post-`main` depth), and `PC` = the
> compiled label of exported function `f`, its arguments in `r0`–`r3`, the link register = the return path, then either the
> Pancake call `evaluate (Call f args, s)` fails, or a run of the target semantics, with FFI calls answered as `ffi_interfer`
> answers them, reaches the return path with `ms'` `resumable` for the Pancake state after the call; or it exceeds the stack
> bound.

Proving it means, for each pass from Pancake to target, exposing the per-call simulation the pass proof already has inside, and
proving that its state relation is re-established at a call from an arbitrary related state and survives the return. The passes
and the size of their existing proofs in the pinned tree:

| Layer | Proof script | Lines |
|---|---|---:|
| Pancake passes: `pan_simp`, `pan_globals`, `pan_structs`, `pan_to_crep` | `pan_*ProofScript` | 11 400 |
| `crep_inline`, `crep_to_loop`, `crep_arith` | | 8 050 |
| `loop_call`, `loop_live`, `loop_to_word` | | 3 900 |
| `word_to_word`, `word_alloc` | | 14 100 |
| `word_to_stack` | | 12 800 |
| `stack_alloc`, `stack_remove`, `stack_names`, `stack_rawcall`, `stack_to_lab` | | 17 900 |
| `lab_to_target` | | 11 400 |
| `pan_to_target` (the composition) | | 2 600 |

About 82 000 lines are in the chain. The new work does not redo them, but it reaches into every one: the per-call lemmas carry
side conditions (the stack frame's handler, bitmaps, `stack_size`, `clock`, the installed-code invariants) that the whole-program
wrapper discharges once, at `main`, and that re-entry must discharge at each call from a state described only by `resumable`.

Two problems in C are not bookkeeping:

- **The return address is foreign.** `cake_enter` sets `x30` := `cake_return`, an address outside the compiled code. In
  `stackLang` and `labLang` a return goes to a `Loc`, a code label; a word that is no label makes the semantics fail, and
  `lab_to_target` relates `Loc`s to addresses through the label map only. So as emitted, the export's final return has no source
  meaning. One way through, if the trampoline is ours (D3): set `x30` to CakeML's own halt label inside the image instead. The
  export then returns to a real `Loc` that halts, `lab_to_target` already maps halt to `cake_exit`, and with `ret` on that is
  `b cml_return`, which saves `x28`/`x25`/`x27` and falls into `cake_return`, exactly the path `main` already takes. This
  needs checking against the halt label's own expectations of the stack before it is relied on.
- **The relation must be built from the machine.** At a C entry there is a machine state and `cml_inv`, nothing else. Every
  layer's source state has to exist. The usual answer is to define the invariant existentially, `resumable_mem M = ∃s. ...`, so
  that `cml_inv` is chosen as that predicate; it constrains memory only, which suffices because the three registers CakeML needs
  are reloaded from memory by `cake_enter`.

### F. The FFI and the world

The hypotheses step the host by `ext`, a free parameter; CakeML steps it by `mc.ffi_interfer` against an oracle in `'ffi
ffi_state`. The hypotheses are existential in the run, so extra `ext` transitions do no harm, but `ext` must contain the host's
answer to each `cake_ffi*` call, and the world `'w` must be the oracle state the Pancake theorems (`vm_step_correct` and the rest)
are about. That is a host contract, the analog of the WebAssembly route's `host_ok`: a premise on `ext` of the discharge theorem,
in the category of `lay_ok`, not a trusted hypothesis (D1).

### R. Resource bound and start-up

- **Stack.** `compile_prog_max` returns `stack_max`. Evaluated for `api_decls` (by `cv`, as `apiCompile` already evaluates the
  compile), and compared with the 64 MiB `nf_init` gives CakeML's stack, it rules the resource-limit exit out, provided every
  entry's stack use is bounded, which holds if the VM loops are `While` and not recursion; to be checked per entry.
- **Start-up.** `cml_inv` must hold after `nf_init`. That is `pan_to_target_reenter`'s counterpart for `main` from the start
  state: `main` returns with `ms` `resumable`. It is the same infrastructure as C, applied once.

### The two instantiations

With C, F and R, each hypothesis is one composition: T's two theorems around C at the export's label, with `eff` from the entry's
Pancake theorem (`vm_step_correct`; `vm_prep_correct` and `vm_fast_correct`; `vm_run_implements_run`; `vm_sys_run_correct`), and
the memory facts moved from Pancake memory to `cb` / `sys_cb` on machine memory. `cake_sys_enter_ok` differs from
`cake_enter_ok` only in that last step (`sys_rep` to `sys_cb`, the schedule to `sched_cb`) and in the word `nf_pk_sys_run` writes
before `ks`; once the single-instance case is done it is a small increment.

## Findings about the statements as they stand

These are observations, not proposed wording.

1. **Vacuity.** `cml_inv` is a parameter, so `cake_enter_ok` holds trivially with `cml_inv = (λM. F)`. A discharge is meaningful
   only as: some concrete `cml_inv₀` makes the hypothesis true **and** start-up establishes `cml_inv₀`. The closing theorem should
   say both.
2. **`nf_pk_run` and `base`.** The comment above `nf_pk_run_from_c` says the caller instantiates `base := pt`, the table
   `vm_prep` rewrites, as "the allowed-change region". The conclusion keeps the region at `base` unchanged, so with that
   instantiation the hypothesis is false whenever the table's contents change. The from-C theorem is not wrong, it is conditional;
   but a discharge must instantiate `base` with a region the call keeps (the code, as `vm_call_ok` does) and leave the table among
   the writable memory. The comment reads the other way.
3. **The stack below `SP`.** `cake_enter` writes the 384 bytes below `SP_EL0`. Neither hypothesis has a premise keeping that
   region apart from the control block, the instance's memory or CakeML's heap, and `lay_ok` constrains only the 96 bytes above.
   A state where they overlap falsifies the hypothesis. A discharge can absorb this by putting the address fact inside `cml_inv₀`
   (it mentions only addresses fixed at instantiation), or it can be stated as a caller obligation next to `lay_ok`.
4. **The frame is permissive.** Everything outside `cb`, the 96 bytes and `base` may change. That makes the discharge easier, but
   the theorems say nothing about the rest of C's memory. CakeML writes only its heap, its stack and the 384 bytes, so a tighter
   frame is provable if wanted.
5. **`ext`.** As noted under F, the hypotheses are quantified over every `ext`, and no `ext` without the host's transitions makes
   them true. A discharge is conditional on a host contract.

## Two routes

**Route A: CakeML re-entry metatheory.** T, C, F, R as above, on the pinned CakeML, with C as new lemmas at every layer. It keeps
the compiled image what it is, CakeML's optimised code, and the statements' `api_syms`. Its risks are C's: the foreign return, the
existential relation through seventeen passes, and coupling to v3479 internals, which a CakeML upgrade breaks. The lemmas live
either in a CakeML fork pinned with the repository or upstream (D4).

**Route B: a direct proved Pancake-to-Arm64 compiler with re-entry built in.** The WebAssembly route proves re-entry directly:
`module_reenter` holds from any state whose bytes are `bytes_rel` to a Pancake memory, because `pan_to_wasm` is one pass with one
relation. `hol/wasm` is about 3 500 lines with the WebAssembly semantics included. A `pan_to_a64` built the same way, on the
`hol/tr/a64` infrastructure (`a64ChainLib`, the `enter`/`leave` frame proofs, 13 000 lines already proved), would prove
`cake_enter_ok`'s shape for its own image as a construction, not a discharge of CakeML metatheory, and would make T its own
prologue. The costs: the C API would no longer be CakeML's code, so `api_syms`, the statements' address terms and `TRUST.md`
change; and the code would not have CakeML's register allocation, so `nf_pk_run`'s speed must be measured before it is chosen.

## Milestones

1. **M1: the trampoline (T).** In-logic `enter_code`, `return_code`, `stub_code`, with `stub_enter_correct` and `return_correct`
   over `a64_next`. Self-contained, no CakeML internals; needed by Route A and, as D3, by the shipped-bytes check. The smallest first
   milestone.
2. **M2: the feasibility spike.** The riskiest piece of Route A, bottom up: `lab_to_target` and `stack_to_lab` re-entry at an
   exported label with the link register = the halt label. If the halt-label return works there, the foreign-return problem is
   solved; if not, Route A needs a semantic extension of `stackLang`/`labLang`, and Route B becomes the better bet. The A-or-B
   decision (D2) is made on this spike's result.
3. **M3: Route A's remaining layers**, `word_to_stack` and `stack_alloc` first (frames, bitmaps, the GC that Pancake does not
   use but the backend still carries), then the word, loop, crep and Pancake passes, each a re-entry lemma composed into
   `pan_to_target_reenter`.
4. **M4: F and R.** The host contract, the oracle-to-world link, `stack_max` evaluated and bounded, start-up establishes
   `cml_inv₀`.
5. **M5: the instantiations.** `cake_enter_ok` at each of the three cb entries, then `cake_sys_enter_ok`, as theorems with
   `cml_inv₀` and the host contract, closing with the non-vacuity theorem.

## Effort

Estimates for one person fluent in HOL4 and this repository, learning CakeML's backend internals on the way. Proof-check time is
extra: the backend theories are heavy and their builds go to the remote checker.

| Milestone | New HOL | Time | Risk |
|---|---:|---|---|
| M1 trampoline | 600–1 000 lines | 1–2 weeks | low |
| M2 spike (lab, stack_to_lab) | 1 500–3 000 | 3–5 weeks | high: decides the route |
| M3 remaining layers | 4 000–9 000 | 3–5 months | high |
| M4 FFI, stack bound, start-up | 1 000–2 000 | 3–5 weeks | medium |
| M5 instantiations, both hypotheses | 800–1 500 | 2–3 weeks | low once C exists |
| **Route A total** | **8 000–16 000** | **6–10 months** | |
| Route B instead of M2–M3 | 6 000–10 000 | 3–5 months | medium, plus a speed question |

Route A's range is wide because no one has yet proved re-entry through this backend; M2 exists to narrow it.

## Choices

- **D1. What "discharged" means.** The closing theorem: a concrete `cml_inv₀` for which both hypotheses hold, under a host
  contract on `ext` and, if not absorbed into `cml_inv₀`, the stack-below-`SP` layout fact; together with start-up establishing
  `cml_inv₀`. Proposed: the host contract and the layout fact as caller obligations, alongside `lay_ok`.
- **D2. Route A or Route B**, decided after M2.
- **D3. The trampoline in the logic.** Emit the stub, `cake_enter` and `cake_return` as encoded words from the logic rather than
  CakeML's assembly text, and, for the foreign-return problem, have `cake_enter` return through CakeML's halt label. This departs
  from what the upstream exporter emits.
- **D4. Where Route A's lemmas live**: a CakeML fork pinned with the repository, or upstream.
- **D5. The `nf_pk_run` comment** (finding 2): which instantiation of `base` is meant.
