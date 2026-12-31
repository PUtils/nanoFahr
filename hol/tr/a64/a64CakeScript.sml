(* The from-C assumption for the CakeML-compiled C API (hol/vm/api.pnk, compiled by
   apiCompile). vm_call_ok (a64Run) is what every backend assumes of a native call
   OUT to the step: a call of the address in cx_stp runs one machine step on the
   control block. cake_enter_ok is the dual, for a C call IN: rt/nf_vm.c calls a
   CakeML-exported entry (nf_pk_step and the rest), whose compiled machine code
   begins at `entry` and reaches the body through CakeML's own cake_enter/cake_return
   trampoline. The whole body runs inside that one C call -- for the run entries the
   entire run happens before the return, not a loop of C re-entries.

   It is cake_enter_ok that the from-C theorems carry as their one named hypothesis,
   and that TRUST.md records. Discharging it -- the metatheory of CakeML's exported
   functions against the C ABI, for the actual compiled bytes -- is later research
   (see docs/design/hol4-call-from-c.md); until then it stays assumed, never an axiom
   and never silent.

   ONE schema, four instantiations. The statement is vm_call_ok's, with two
   parameters where vm_call_ok is fixed, which are the point:
   - `entry`, the exported function's compiled address (its position in api_bytes,
     from apiCompile's symbol table), not cx_stp. vm_call_ok is the special case
     entry = cx.cx_stp with eff = step (see cake_enter_ok_vm_call_ok), so cake_enter_ok
     at the compiled nf_pk_step address discharges the backend's assumption.
   - `eff`, the body's effect on the control-block state and the world, given by the
     entry's already-proved Pancake theorem: step (nf_pk_step), vm_prep;vm_fast as a
     whole run (nf_pk_run), vm_run (nf_pk_run_slow), vm_sys_run (nf_pk_sys_run). The
     run entries run to completion inside the one call, so eff is the whole run, not a
     step.
   - the invariant kept is `cml_inv`, the CakeML run-time's state (its heap, stack,
     refs, FFI and the registers its calling convention reserves). It is abstract
     here, exactly as Inv is in vm_call_ok, in BOTH hypothesis and conclusion so it
     chains across a call sequence. It is NOT pinned to a concrete CakeML-v3479 state
     predicate: that coupling is the discharge (P7), not v1. TRUST.md says in prose
     what cml_inv is meant to capture, so abstract is not the same as an axiom.

   The C-ABI entry state is otherwise vm_call_ok's: the control-block handle in x0
   (= cx_k, as nf_vm.c passes it), the stack pointer in SP_EL0, and a return address
   in x30, aligned and low. The frame kept (x19-x29, SP, this function's stack and the
   instance's code) is vm_call_ok's unchanged. *)
Theory a64Cake
Ancestors
  a64Run
Libs
  wordsLib blastLib a64ChainLib

Definition cake_enter_ok_def:
  cake_enter_ok ext sc cx p base ws cml_inv entry eff <=>
    !ms s (w : 'w).
      cb sc cx p s ms.MEM /\ s.stat = Running /\ cml_inv ms.MEM /\ a64_ok ms /\ ms.PC = entry /\
      ms.REG 0w = cx.cx_k /\ ms.SP_EL0 = cx.cx_sp /\ aligned 2 (ms.REG 30w) /\ low (ms.REG 30w) ==>
      ?ms'. RTC (sys ext) (ms, w) (ms', SND (eff s w)) /\ a64_ok ms' /\ ms'.PC = ms.REG 30w /\
            ms'.SP_EL0 = ms.SP_EL0 /\ (!j. 19 <= j /\ j < 30 ==> ms'.REG (n2w j) = ms.REG (n2w j)) /\
            cb sc cx p (FST (eff s w)) ms'.MEM /\ cml_inv ms'.MEM /\
            !z. in_rng cx.cx_sp 96 z \/ in_rng base (4 * LENGTH ws) z ==> ms'.MEM z = ms.MEM z
End

(* vm_call_ok is cake_enter_ok at the compiled step entry, with the one-step effect:
   the same statement, entry = cx.cx_stp and eff = step fo host p, the invariant read
   as Inv. So discharging cake_enter_ok for the compiled nf_pk_step retires the a64
   backend's vm_call_ok assumption. Both unfold to the identical statement. *)
Theorem cake_enter_ok_vm_call_ok:
  cake_enter_ok ext sc cx p base ws Inv cx.cx_stp (step fo host p) ==>
  vm_call_ok ext sc fo host cx p base ws Inv
Proof
  simp[cake_enter_ok_def, vm_call_ok_def]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored
   theory. cake_enter_ok_def is a definition (no tag); this gate holds the proven
   lemma to DISK_THM alone, the same bar as every checked proof. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("cake_enter_ok_vm_call_ok", cake_enter_ok_vm_call_ok)];
