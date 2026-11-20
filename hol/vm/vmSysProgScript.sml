(* sys.pnk, the schedule loop over several instances: its function a constant holding its body, sys_code its entry, and sys_in that a
   table holds it. Holmake does not see sys.pnk: touch this file after editing it. *)
Theory vmSysProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble vmParseLib

val code = define_code "sys.pnk";

Definition sys_code_def:
  sys_code = ^code
End

Definition sys_in_def:
  sys_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP sys_code n = SOME e ==> FLOOKUP c n = SOME e
End
