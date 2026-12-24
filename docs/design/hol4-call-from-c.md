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
`cake_enter`/`cake_return` trampoline. That is the one gap the TRUST.md C-API
bullet records in prose; this note names it precisely and states the v1 target.

## v1 target: an explicit hypothesis, not a discharge

The v1 target is to reduce the prose caveat to a single explicit, auditable
hypothesis `cake_enter_ok`, and to carry each entry's already-proved Pancake
theorem across the call under it. `cake_enter_ok` is assumed, never an axiom and
never a silent assumption: it stays a visible named hypothesis on every from-C
theorem statement and is written out in TRUST.md. Discharging it is research-level
(see below) and is not v1.

`cake_enter_ok` is modelled on `vm_call_ok` (`hol/tr/a64/a64RunScript.sml`), the
predicate the native translator already assumes for a call OUT to an exported
symbol. Both directions — native→export and C→export — say the same thing: from a
call whose control block holds a running state `s`, the processor reaches the
return with the block holding the state one VM step leaves and the world that step
leaves; `x19`–`x29` and the stack pointer are kept; the function's stack, code and
the instance's memory invariant survive; nothing outside the frame, the instance
and the heap is touched. One predicate therefore serves both, and the native
call-out assumption is a consequence of the from-C one.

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

## Milestones

1. Compile `api.pnk` in the logic, reusing the `nfrunCompile` pipeline
   (`panCompileLib` / `arm8Backend`): `api_bytes`, `api_compile`, and
   `api_main_reports_base`. This gives an in-logic object to attach the from-C
   theorems to. Heavier than the runner (full `vm`/`float`/`fast`/`sys` plus the
   four export functions); see the memory and time notes in
   `docs/design/hol4-compiled-code.md`.
2. State `cake_enter_ok`, modelled on `vm_call_ok`.
3. Four per-entry from-C theorems, each chaining `cake_enter_ok` to the entry's
   proved Pancake theorem. Mechanical once 2 is in place.
4. Compose across a call sequence: the initial run from `main` establishes
   `cml_inv`; each C entry preserves it. This is the content of "they keep doing
   it when C calls them".
5. `cake_enter_ok ⇒ vm_call_ok`, retiring the native translator's call-out
   assumption against the same predicate.
6. Replace the TRUST.md C-API prose with the explicit `cake_enter_ok` statement;
   regenerate `TRUST.md` from `TRUST.in.md`.
7. **Research, not v1.** Discharge `cake_enter_ok`: the metatheory of CakeML
   exported functions against the C ABI (a verified model of the emitted
   `cake_enter`/`cake_return` trampoline, and an export calling-convention theorem
   feeding the backend's whole-program result). Left assumed and flagged until
   this exists.

## Done, for v1

Milestones 1–6: an in-logic compile of `api.pnk`, a precise `cake_enter_ok`, four
conditional from-C theorems, the init/preserve composition, unification with
`vm_call_ok`, and a TRUST.md that shows the statement in place of a paragraph. The
trusted surface is reduced and auditable; `cake_enter_ok` stays assumed and
flagged, and milestone 7 remains open.
