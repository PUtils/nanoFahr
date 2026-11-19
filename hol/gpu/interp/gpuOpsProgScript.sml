(* gpuops.pnk, FahrGPU's value operations: each function a constant holding its body, ops_code their code-table entries, and ops_in
   saying a code table holds them. Holmake does not see gpuops.pnk: touch this file after editing it. *)
Theory gpuOpsProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble gpuParseLib

val code = define_code "gpuops.pnk";

Definition ops_code_def:
  ops_code = ^code
End

Definition ops_in_def:
  ops_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP ops_code n = SOME e ==> FLOOKUP c n = SOME e
End
