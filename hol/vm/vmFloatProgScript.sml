(* float.pnk, the f64 module: each function a constant holding its body, float_code their entries, and float_in that a table holds them.
   Holmake does not see float.pnk: touch this file after editing it. *)
Theory vmFloatProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble vmParseLib

val code = define_code "float.pnk";

Definition float_code_def:
  float_code = ^code
End

Definition float_in_def:
  float_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP float_code n = SOME e ==> FLOOKUP c n = SOME e
End
