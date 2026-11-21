(* gpuload.pnk, FahrGPU's loader: each function a constant holding its body, load_code their code-table entries, and load_in saying a
   code table holds them. Holmake does not see gpuload.pnk: touch this file after editing it. *)
Theory gpuLoadProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble gpuParseLib

val code = define_code "gpuload.pnk";

Definition load_code_def:
  load_code = ^code
End

Definition load_in_def:
  load_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP load_code n = SOME e ==> FLOOKUP c n = SOME e
End
