(* fast.pnk, the prepared interpreter: each function a constant holding its body, as vmProg does for vm.pnk, and fast_in saying a code
   table holds them. Holmake does not see fast.pnk: touch this file after editing it. *)
Theory fastProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble vmParseLib

val code = define_code "fast.pnk";

Definition fast_code_def:
  fast_code = ^code
End

Definition fast_in_def:
  fast_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP fast_code n = SOME e ==> FLOOKUP c n = SOME e
End
