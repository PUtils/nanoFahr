# Calling the VM from C: the from-C theorem

`nfrun_compiled_correct` proves the compiled library correct for one whole-program
run started at `main`. The C API (`hol/vm/api.pnk`, driven by `rt/nf_vm.c`) does
more than one run: after `main` returns, C calls the exported symbols

| export            | body calls                    | proved Pancake theorem             |
|-------------------|-------------------------------|------------------------------------|
| `nf_pk_step`      | `vm_step(k)`                  | `vm_step_correct`                  |
| `nf_pk_run`       | `vm_prep(k,pt)`, `vm_fast(k,pt)` | `vm_prep_correct`, `vm_fast_correct` |
| `nf_pk_run_slow`  | `vm_run(k)`                   | `vm_run` implements `run`          |
| `nf_pk_sys_run`   | `vm_sys_run(ks,n,sp,len)`     | `vm_sys_run_correct`               |

repeatedly, on control blocks that `nf_vm.c` lays out in the program's memory.
CakeML v3479 proves its compiler correct for a program run from `main` and has no
theorem for an exported function re-entered from C across the emitted
`cake_enter`/`cake_return` trampoline. That is gap (A) below; a second gap (B) is
that the shipped library is not yet built from the proved bytes. Both are what the
TRUST.md C-API bullet records in prose; this note names them precisely and states
the v1 target.

## v1 target: two explicit hypotheses, not a discharge

The v1 target is to reduce the prose caveat to two explicit, auditable
hypotheses — `cake_enter_ok` for the single-instance entries and
`cake_sys_enter_ok` for the system entry — each stating that re-entering the
export from C realises its VM operation under the C-ABI. Both are assumed, never
an axiom and never a silent assumption: each stays a visible named hypothesis on
the from-C theorems that rest on it and is written out in TRUST.md. Discharging
them is research-level (see below) and is not v1.

Two preconditions on the *caller* ride alongside the two hypotheses, and they are a
different category. The control-block layout (`lay_ok`: the function region and
table disjoint from the VM's state); a re-entry capability (from any post-call
state still holding a running instance, the caller can reach an entry state for it
— for a sequence of steps on one instance by a memory-preserving, register-only
path, for a sequence of distinct bound calls by writing a fresh entry pc, fuel and
status into the control-block head); and `inv_cb_apart` (the memory invariant does
not read the 56-byte control block, so writing the head preserves it — the concrete
invariant of the discharge meets it because `lay_ok` keeps the control block apart
from the code and heap) are obligations on the embedder's C program — what a
well-behaved caller must do — not
facts about the compiled artifact that are assumed. They are explicit named
antecedents of the same visible kind, and a caller that violates one (laying the
block over VM memory, corrupting memory between calls) is correctly owed no
guarantee. So the *two* in "two hypotheses" counts the trusted facts only,
`cake_enter_ok` and `cake_sys_enter_ok`; the caller obligations are stated on the
theorems and documented separately, never folded into the count.

`cake_enter_ok` is modelled on `vm_call_ok` (`hol/tr/a64/a64RunScript.sml`), the
predicate the native translator already assumes for a call OUT to an exported
symbol. Both directions — native→export and C→export — say the same thing: from a
call whose control block holds a running state `s`, the processor reaches the
return with the block holding the state one VM step leaves and the world that step
leaves; `x19`–`x29` and the stack pointer are kept; the function's stack, code and
the instance's memory invariant survive; nothing outside the frame, the instance
and the heap is touched. One predicate therefore serves both, and the native
call-out assumption is a consequence of the from-C one. `nf_pk_sys_run` acts on a
*system* of instances (`sys_rep`), not a single control block, so it rests on a
second hypothesis of the same shape, `cake_sys_enter_ok`, stated separately over
the system representation rather than folded into `cake_enter_ok`.

### The statement, in shape

Over the ARMv8 model (`a64_ok`, `NextStateARM8`, the `sys` step relation), from a
C-ABI entry state — arguments in the ABI argument registers, `SP`/`x29` set, a
return address in `x30`, the mode flags as on entry — and a CakeML-state invariant
`cml_inv` on memory:

- the machine reaches the return address with the control block advanced by
  exactly the entry's VM effect (`vm_step` / `vm_prep`+`vm_fast` / `vm_run` /
  `vm_sys_run`);
- `x19`–`x29` and `SP` are restored, `cml_inv` is preserved;
- only the frame, the addressed instance and the heap change.

The single modelling risk is stating `cml_inv` faithfully. `vm_call_ok` already
strikes the balance to reuse: a concrete frame (the control-block representation
`cb`, `a64_ok`, the register and stack-pointer constraints) plus one abstract
memory invariant `Inv`. Too abstract and the hypothesis reduces nothing; too
concrete and it couples to v3479 backend internals and goes brittle. The concrete
frame + single `Inv` is the intended middle.

### Shipping the proved bytes (gap B)

Gap (A) is the re-entry metatheory — the behaviour of the trampoline that both
`cake_enter_ok` and `cake_sys_enter_ok` assume — discharged only by the research
in milestone 7. There is a second, narrower gap, and it is v1 work, not research:
the shipped embeddable library must be built from the proved bytes.

The in-logic compile emits the export **bodies** (`api_bytes`), their positions
(`api_syms`: name, position, length) and the `cake_enter`/`cake_return` trampolines
that enter them. The shipped library (`make lib` → `libnfvm.a`) ships the proved
bytes: it is linked from `api_compiled.S`, the bytes `api_from_word_0` is about, so a
C caller enters the proved bytes and `cake_enter_ok` has its referent in the in-logic
artifact. (The `nfrun` runner links its own proved `nfrun_compiled.S`; its compile is
unchanged.)

**No garbage collector.** `nf_vm.c` and `nfrt.c` have no collector and no collector
callback: they provide the CakeML memory region as one bump-allocated block
(`cml_heap` … `cml_stack`) and never reclaim it. The in-logic compile sets the data
configuration's `gc_kind` to `None` — the configuration the standalone `cake` binary
also uses for this program — so the emitted code carries no allocation-check or
collector sequences, matching the runtime.

**The cross-check, and why bodies may differ.** `check-pk` cross-checks
`api_compiled.S` against `nf_vm_pk.S` — the same sources compiled by the standalone
`cake` binary — on the exported entry surface: the four `cdecl(nf_pk_*)` trampolines
are byte-identical, and the exported functions carry identical name, order, position
and length in the symbol table. Function bodies may differ. Register allocation runs
a different allocator for each — an out-of-logic oracle whose colouring is checked for
validity when `api_compiled.S` is built, and the compiler's own pass for
`nf_vm_pk.S` — and the two produce different but equally valid colourings, so the
instruction bytes inside a body can diverge while both stay correct compilations of
the same source. The shipped bytes are the proved `api_from_word_0` bytes regardless;
the cross-check confirms the entry surface the from-C theorems rest on.

Only when both the from-C theorems (milestones 1–6) and (B) land are the proved bytes
the shipped bytes, modulo exactly the two hypotheses (A), `cake_enter_ok` and
`cake_sys_enter_ok`.

## Milestones

1. Compile `api.pnk` in the logic, reusing the `nfrunCompile` pipeline
   (`panCompileLib` / `arm8Backend`): the theorems `api_pan_to_word` and
   `api_from_word_0`, the latter carrying `api_bytes` (the code) and `api_syms`
   (the export symbol table — name, position, length) as constants. This gives an
   in-logic object to attach the from-C theorems to and the export positions to
   ground them at. A foot-of-file `Tag.dest_tag` guard holds these theorems to
   `DISK_THM` alone, the same bar as every checked proof. Heavier than the runner
   (full `vm`/`float`/`fast`/`sys` plus the four export functions); see the memory
   and time notes in `docs/design/hol4-compiled-code.md`.
2. State `cake_enter_ok` (single instance, `cb`) and `cake_sys_enter_ok` (the
   system, `sys_rep`), both modelled on `vm_call_ok`.
3. Four per-entry from-C theorems, each conditional on the matching re-entry
   hypothesis and exposing its conclusion with that entry's concrete VM effect
   (`vm_step` / run / run / `vm_sys_run`), its address grounded at the `api_syms`
   position. The entry's proved Pancake theorem is the evidence that the compiled
   source computes that effect, cited in TRUST.md — not a discharge of the from-C
   theorem (that is gap A).
4. Compose across a call sequence (`nf_pk_step_drives_run`): under the re-entry
   caller obligation (an explicit antecedent, not a trusted hypothesis), `k`
   re-entered `nf_pk_step` calls realise `run k`, preserving `cb` and `cml_inv`
   throughout, for every caller meeting the obligation. The initial run from `main`
   establishes `cml_inv`; each C entry preserves it. This is the content of "they
   keep doing it when C calls them". A companion, `nf_pk_run_drives_calls`, covers a
   sequence of *distinct* bound calls on one instance — each writing a fresh entry
   pc, fuel and status into the control-block head, then re-entering the run export —
   under the same trusted hypothesis plus `lay_ok`, `inv_cb_apart` and a
   reset-reentry obligation; the reset preserves `cb` (`reset_cb`) and `cml_inv`
   (`inv_cb_apart`).
5. `cake_enter_ok ⇒ vm_call_ok`, retiring the native translator's call-out
   assumption against the same predicate.
6. Replace the TRUST.md C-API prose with the two trusted statements
   (`cake_enter_ok`, `cake_sys_enter_ok`), listed separately from the caller
   obligations (`lay_ok`, the re-entry capability) with the categorical distinction
   stated; regenerate `TRUST.md` from `TRUST.in.md`.
6b. **Ship the proved bytes (gap B, v1-required).** Emit the export trampolines in
   the logic (`cv_exp` real, added so `nfrunCompile` is unchanged) and build
   `libnfvm.a` from the in-logic `api_compiled.S` rather than the standalone
   `cake`-binary `nf_vm_pk.S`. Its own PR, parallel to the theorem work; until it
   lands the proved `api_bytes` are not the shipped C-callable bytes.
7. **Research, not v1.** Discharge `cake_enter_ok`: the metatheory of CakeML
   exported functions against the C ABI (a verified model of the emitted
   `cake_enter`/`cake_return` trampoline, and an export calling-convention theorem
   feeding the backend's whole-program result). Left assumed and flagged until
   this exists.

## Done, for v1

Milestones 1–6 and 6b: an in-logic compile of `api.pnk`, two precise trusted
hypotheses (`cake_enter_ok`, `cake_sys_enter_ok`), four conditional from-C
theorems, a composition theorem that holds for every caller meeting the re-entry
obligation, unification of the single-instance hypothesis with `vm_call_ok`, a
TRUST.md that shows both statements and the caller obligations in place of a
paragraph, and a shipped library built from the proved bytes. The trusted surface
is reduced and auditable — two hypotheses, with `lay_ok` and the re-entry
capability carried separately as caller obligations; gap (A) — both re-entry
hypotheses — stays assumed and flagged, and milestone 7 (discharging it) remains
open.
