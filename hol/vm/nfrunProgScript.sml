(* nfrun.pnk, the whole program around the VM: main and the loader's functions, each a constant holding its body, and nfrun_code their
   code-table entries. Holmake does not see nfrun.pnk: touch this file after editing it. *)
Theory nfrunProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble nfrunParseLib

val code = define_code_top "nfrun.pnk";

Definition nfrun_code_def:
  nfrun_code = ^code
End

Definition nfrun_in_def:
  nfrun_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP nfrun_code n = SOME e ==> FLOOKUP c n = SOME e
End

(* TOPADDR was read as TopAddr: main reads it, and no variable of that name is left. *)
val _ = let val b = rhs (concl (DB.fetch "-" "main_body_def"))
            fun has t = can (find_term (aconv t)) b
        in if has “panLang$TopAddr : 64 panLang$exp” andalso not (has “«TOPADDR»”) then ()
           else raise Fail "nfrun.pnk: TOPADDR was not replaced" end;
