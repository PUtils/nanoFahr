(* vec.pnk, the v128 module: each function a constant holding its body, vec_code their entries, and vec_in that a table holds them.
   Holmake does not see vec.pnk: touch this file after editing it. *)
Theory vmVecProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble vmParseLib

val code = define_code "vec.pnk";

Definition vec_code_def:
  vec_code = ^code
End

Definition vec_in_def:
  vec_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP vec_code n = SOME e ==> FLOOKUP c n = SOME e
End
