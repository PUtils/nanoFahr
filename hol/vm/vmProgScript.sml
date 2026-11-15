(* vm.pnk, the VM without the f64 module: each function a constant holding its body, and core_code their code-table entries. core_in
   says a code table holds them: the proofs of vm_step and vm_run assume only that, so they hold whatever else the program has, such as
   float.pnk or a main. Holmake does not see vm.pnk: touch this file after editing it. *)
Theory vmProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble vmParseLib

val code = define_code "vm.pnk";

Definition core_code_def:
  core_code = ^code
End

Definition core_in_def:
  core_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP core_code n = SOME e ==> FLOOKUP c n = SOME e
End

(* Each function of vm.pnk, as a table holding core_code gives it. *)
Theorem core_flookup:
  core_in c /\ ALOOKUP core_code n = SOME e ==> FLOOKUP c n = SOME e
Proof
  rw[core_in_def]
QED
