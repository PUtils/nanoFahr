# Discharging the C API's re-entry hypotheses

**Status: scoping, 2026-12-27. Nothing here changes a theorem statement, a hypothesis or `TRUST.md`; the choices D1 to D4 at the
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

`pan_to_target_compile_semantics` (`pancake/proofs/pan_to_targetProofScript.sml`, line 1257) is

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

Give the stub, `cake_enter` and `cake_return` a logical referent: word lists, and step theorems over `a64_next` in the style of
`a64RunScript`'s `enter_correct` / `leave_correct`. M1 does this in
[`hol/tr/a64/a64TrampScript.sml`](../../hol/tr/a64/a64TrampScript.sml):

- `stub_code l b` (`adr x10, label; b cake_enter`), `enter_code d e r` (`push_code ++ guard_code d e r`) and `return_code d`,
  instruction lists for the model's encoder, with the offsets `l`, `b`, `d`, `e`, `r` as parameters, fixed when the image is laid
  out;
- `enter_correct`: from `a64_ok ms` at the stub, the stub and `enter_code` in memory, `can_enter` armed, the frame below `SP` and
  the block `rb` apart from the code and from each other, a run of `a64_next` reaches the export's label with `x19`–`x30` in the
  frame, `can_enter` cleared, `x28`/`x25`/`x27` loaded from `rb + 8`, `+ 16`, `+ 24`, `x30` = the return path, `x0`–`x3`
  unchanged, and memory changed only in the frame and `rb`'s first word;
- `return_correct`: from the return path, the saved `x30` reached with `x19`–`x30` restored from the frame, `SP` back, the base
  registers saved in `rb` and `can_enter` set, memory changed only in `rb`'s 32 bytes.

The words differ from the exporter's text in three ways the compiled body does not see: one 96-byte frame, a word a register,
instead of twelve 32-byte pushes (so `cake_enter` writes 96 bytes below `SP`, not 384); the four words `can_enter`, `ret_base`,
`ret_stack`, `ret_stackend` as one block reached by one `adr`, instead of four `adrp`/`add` pairs; and the return path as a
parameter, so that it can be `_Halt0` (see C). `adr` reaches 1 MiB, so the block sits within 1 MiB of the trampoline;
`adrp`/`add` would lift that, at the cost of two more step lemmas. The pieces use CakeML nothing. They are only worth something
if the shipped trampoline is these words, which means emitting them from the logic rather than CakeML's assembly text (D3).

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
| Pancake passes: `pan_simp`, `pan_globals`, `pan_structs`, `pan_to_crep` | `pan_*ProofScript` | 11 350 |
| `crep_inline`, `crep_to_loop`, `crep_arith` | | 8 080 |
| `loop_call`, `loop_live`, `loop_to_word` | | 3 890 |
| `word_to_word`, `word_alloc` | | 13 970 |
| `word_to_stack` | | 12 410 |
| `stack_alloc`, `stack_remove`, `stack_names`, `stack_rawcall`, `stack_to_lab` | | 17 590 |
| `lab_to_target` | | 11 300 |
| `pan_to_target` (the composition) | | 2 510 |

About 81 000 lines are in the chain. The new work does not redo them, but it reaches into every one: the per-call lemmas carry
side conditions (the stack frame's handler, bitmaps, `stack_size`, `clock`, the installed-code invariants) that the whole-program
wrapper discharges once, at `main`, and that re-entry must discharge at each call from a state described only by `resumable`.

Two problems in C are not bookkeeping:

- **The return address is foreign.** `cake_enter` sets `x30` := `cake_return`, an address outside the compiled code. In
  `stackLang` and `labLang` a return goes to a `Loc`, a code label; a word that is no label makes the semantics fail, and
  `lab_to_target` relates `Loc`s to addresses through the label map only. So as emitted, the export's final return has no source
  meaning. One way through, if the trampoline is ours (D3): set `x30` to CakeML's own halt label inside the image instead. The
  export then returns to a real `Loc` that halts, `lab_to_target` already maps halt to `cake_exit`, and with `ret` on that is
  `b cml_return`, which saves `x28`/`x25`/`x27` and falls into `cake_return`, exactly the path `main` already takes. It is
  also how `main` itself is called: `stack_remove`'s start stub ends `init_code` with `LocValue 0 1 0` and tail-calls `main`
  (`Call NONE (INL start) NONE`), so `main` returns to `Loc 1 0`, the `_Halt0` stub (`halt_inst 0w`: `x0` := 0, `Halt`), which
  `labSem` ends as `Halt Success` and `lab_to_target` turns into the jump to `halt_pc`. An export entered with `x30` =
  `_Halt0`'s address is in the situation `main` is in, with one difference: `_Halt0` sets `x0` to 0, so the export's return
  value is lost, which `api.pnk` already accepts (each entry answers in memory). What M2 must still show is that the stack
  layer's state at the call (the stack, its bitmaps, the three registers `k`, `k+1`, `k+2`, which `arm8_names` maps to `x25`,
  `x27`, `x28`) is the state after `main` returned, not the state after `init_code`.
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

### What the lower layers already give

Read against the pinned tree, the passes nearest the machine are less whole-program than the top-level theorem:

- `lab_to_target`'s `compile_correct` holds from **any** `labSem` state `state_rel`-related to a machine state, not only an initial
  one: `evaluate s1 = (res, s2) ∧ res ≠ Error ∧ state_rel (mc_conf, code2, labs, p) s1 t1 ms1 ⇒ ∃k ms2. evaluate mc_conf s1.ffi
  (s1.clock + k) ms1 = (res, ms2, s2.ffi)`.
- `stack_to_lab`'s `flatten_call_correct` is a tail call `Call NONE (INL start) NONE` to **any** label `start`, from any
  `state_rel`-related state, ending either in `Halt` or in a `Result (Loc n 0)` whose label `n` halts with 0. That is the export
  call with `x30` = `_Halt0` (`n` = 1), as the layer already states it. `flatten_semantics` likewise takes `start` as a parameter.
- Every Pancake-side pass has a `state_rel_imp_semantics` from a related state with a `start`.

What they do not give is the state at the end. `compile_correct` concludes the result and the FFI state, not `ms2`'s memory;
`flatten_call_correct` concludes `t2.ffi = s2.ffi`, not memory. The per-instruction proofs carry `state_rel` through every step,
so the final relation is there inside the inductions, but the statements drop it at the terminal cases (`Halt`, `Result`). So C
splits into two kinds of work:

- **Strengthening terminal cases**: restate each layer's top call lemma to keep `state_rel` (or the memory part of it) at
  `Halt` / `Result`. The inductions pass the new conjunct through unchanged in every recursive case; only the terminal cases need
  new proof. This edits CakeML proof scripts, so it needs D4.
- **Building the relation at entry**: `state_rel` at the call, from `cml_inv₀` and the trampoline's registers, as above.

A closer reading of the two lowest layers, done as the first part of M2, sharpens this:

- **`stack_to_lab` needs no edit.** Under `flatten_call_correct` sits `flatten_correct` (line 1207), the general lemma over any
  `stackSem` program. Its conclusion keeps `state_rel s2 t2` in every non-halting case. That includes `Result (Loc n1 n2)`, where it
  also gives `t2.pc` = the label's address. An export entered with the return label set to `_Halt0` is exactly that case. So the
  re-entry lemma at this layer is a new wrapper: `flatten_correct` for the call, then the two `_Halt0` instructions. Neither
  instruction touches memory. Estimate: 200–400 new lines, with no change to the existing proof.
- **`lab_to_target` needs one new conjunct.** In `compile_correct`'s `Halt` case (line 9282) the proof already derives `s1 = s2`,
  and it has `target_state_rel mc_conf.target t1 ms2` with the PC at `halt_pc`. The statement already binds a `t2` it never uses.
  The change is to add `res = Halt Success ⇒ target_state_rel mc_conf.target t2 ms2 ∧ t2.mem = …`. The `Halt` case proves it from
  facts it already has. The other nine cases pass it through their induction hypothesis at their 21 witness sites. Every other
  terminal result (time-out, FFI outcome, resource limit) makes the conjunct vacuous. Estimate: 100–300 changed lines in one
  theorem of an 11 300-line file. This edits CakeML, so it needs D4, or a copy of the theorem kept in this tree.

So of M2's two halves, strengthening the terminal cases is small. The large and uncertain half is building `state_rel` at entry.
At `lab_to_target` that relation is mostly static configuration that held at start-up and still holds (`mc_conf`, the code bytes,
`labs`, the FFI and cache-flush clauses). Only the register and memory parts of `target_state_rel` are fresh at a re-entry. The
layers above `stack_to_lab` (`word_to_stack`, `stack_alloc` with its GC invariant, `word_alloc`) are where the real cost sits.
They are M3, not M2.

This is the reason M2 starts at `lab_to_target` and `stack_to_lab`: if strengthening their terminal cases is local, as the
statements suggest, the same shape repeats up the chain and Route A's estimate moves to the low end of its range.

## Findings about the statements as they stand

These are observations, not proposed wording.

1. **Vacuity.** `cml_inv` is a parameter, so `cake_enter_ok` holds trivially with `cml_inv = (λM. F)`. A discharge is meaningful
   only as: some concrete `cml_inv₀` makes the hypothesis true **and** start-up establishes `cml_inv₀`. The closing theorem should
   say both.
2. **`nf_pk_run` and `base`.** Settled. `base` is the compiled function region the call leaves unchanged, the same as for the other
   entries. The dispatch table `vm_prep` rewrites at `pt` is writable memory, apart from the VM state, not `base`. The comment above
   `nf_pk_run_from_c` that said `base := pt` was wrong and is corrected. No statement changes.
3. **The stack below `SP`.** `cake_enter` writes the 384 bytes below `SP_EL0` (96 with the M1 trampoline). Neither hypothesis has a premise keeping that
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

## What "discharged" would say (draft for D1)

A draft of the closing statements, in the repository's notation. It adds theorems and changes none: `cake_enter_ok`,
`cake_sys_enter_ok` and the from-C theorems stay as they are, and the closing theorems prove the hypotheses at one concrete
invariant.

**The layout `L`.** One record fixed when `nf_init` runs: the image base `code_base` (the compiled bytes, `api_bytes`, at
`code_base`), the trampoline base `tb` and its words (`enter_code`, `return_code`, a `stub_code` per export, from
`hol/tr/a64/a64TrampScript.sml`), the re-entry block `rb` (`can_enter`, `ret_base`, `ret_stack`, `ret_stackend`), CakeML's heap
`[hp, hp + hn)` and stack `[sp0, sp0 + sn)`, and the bound `stack_max` from `compile_prog_max`. `layout_ok L` says these are aligned,
low and pairwise apart, that the trampoline's offsets reach (`adr`, `b`, `cbz`), and `stack_max ≤ sn`.

**The invariant `cml_inv₀ L`**, a predicate on memory only:

```
cml_inv₀ L M ⇔
  code_at M code_base api_bytes ∧ tramp_at M L ∧            (the image and the trampoline in place)
  mem_dword M L.rb ≠ 0w ∧                                    (can_enter armed)
  ∃s. resumable L s M                                         (some Pancake state of api.pnk, after main, that M represents)
```

where `resumable L s M` is C's relation at rest: the Pancake memory `s.memory` over `s.memaddrs` is the heap's bytes, and the saved
words at `rb + 8`, `rb + 16`, `rb + 24` are the base registers CakeML's code expects for `s`, with the CakeML stack at its depth
after `main`. It mentions no register: the trampoline reloads the three it needs from `rb`.

**The caller obligations**, next to `lay_ok`, not trusted:

- `in_heap L cx p`: the control block, its registers and its memory are inside the Pancake memory (`nf_vm.c` allocates them there);
- `c_stack_ok L sp`: the 96 bytes below the C stack pointer are apart from the image, the trampoline, `rb` and the heap;
- `host_ok ext L fo host`: from a machine state at a `cake_ffi*` stub, with its arguments, `ext` reaches the state CakeML's
  `ffi_interfer` gives, with the world advanced as the Pancake theorems' oracle advances it.

**The closing theorems:**

```
capi_reentry_discharged:
  layout_ok L ∧ host_ok ext L fo host ∧ in_heap L cx p ∧ lay_ok cx p code_base ws ∧ ws = api_words ∧
  c_stack_ok L cx.cx_sp ⇒
    cake_enter_ok ext sc cx p code_base ws (cml_inv₀ L) (entry L "nf_pk_step") (machine$step fo host p) ∧
    cake_enter_ok ext sc cx p code_base ws (cml_inv₀ L) (entry L "nf_pk_run_slow") (λs w. machine$run fo host (SUC s.fuel) p s w) ∧
    cake_enter_ok ext sc cx p code_base ws (cml_inv₀ L) (entry L "nf_pk_run") (λs w. machine$run fo host (SUC s.fuel) p s w)

capi_sys_reentry_discharged:
  layout_ok L ∧ host_ok ext L fo host ∧ (∀i. i < n ⇒ in_heap L (cxf i) (pf i) ∧ lay_ok (cxf i) (pf i) code_base ws) ∧
  ws = api_words ∧ c_stack_ok L cx_sp ∧ <ks, the schedule and the word before ks in the heap> ⇒
    cake_sys_enter_ok ext sc ks n cxf pf sched sp cx_sp code_base ws (cml_inv₀ L) (entry L "nf_pk_sys_run")
      (λss w. machine$sys_run fo host pf sched ss w)

capi_start_establishes:
  layout_ok L ∧ host_ok ext L fo host ∧ nf_init_state L ms ⇒
    ∃ms'. RTC (sys ext) (ms, w) (ms', w') ∧ ms'.PC = ms.REG 30w ∧ cml_inv₀ L ms'.MEM
```

`entry L nm` is the stub's address for `nm`, so `base` is the image, kept by every call (finding 2); the table `nf_pk_run` writes is
heap memory, which the hypothesis lets change. `nf_init_state L ms` is the machine at `cml_main`'s call from `nf_init`: the image and
trampoline loaded, `rb` as the exporter's data section starts it, the heap and stack registers as `nf_init` sets them.
`capi_start_establishes` is what rules out the vacuous instance: `cml_inv₀ L` holds of a state the real start-up reaches.

Two consequences of this draft that need a decision with it:

- `entry L nm` is the **stub**, not the body's position in `api_bytes`: C calls the stub. The from-C theorems take
  `code_base + n2w (api_entry nm)`, the body. Either the from-C theorems are restated at the stub address, or the closing theorem
  takes the stub and a lemma equates the two uses; the second leaves today's statements as they are.
- `in_heap` and `c_stack_ok` are new caller obligations. `nf_vm.c` already meets the first; the second is a fact about the C
  stack at each call, which the C side does not check today.

## Choices

- **D1. What "discharged" means.** The draft above: `cml_inv₀ L`, the three caller obligations `in_heap`, `c_stack_ok` and
  `host_ok` next to `lay_ok`, the two closing theorems, and `capi_start_establishes` against vacuity; with the stub-or-body choice
  for `entry`.
- **D2. Route A or Route B**, decided after M2.
- **D3. The trampoline in the logic.** Emit the stub, `cake_enter` and `cake_return` as encoded words from the logic rather than
  CakeML's assembly text, and, for the foreign-return problem, have `cake_enter` return through CakeML's halt label. This departs
  from what the upstream exporter emits.
- **D4. Where Route A's lemmas live**: a CakeML fork pinned with the repository, or upstream.
