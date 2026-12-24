(* api.pnk, the C API around the VM: main and the four exported entries
   (nf_pk_step, nf_pk_run, nf_pk_run_slow, nf_pk_sys_run), each a constant
   holding its body, and api_code their code-table entries. Holmake does not see
   api.pnk: touch this file after editing it.

   Mirrors nfrunProg. The export markers on the four nf_pk_* entries are not kept
   in the code table (which holds name, params, body, return); apiCode re-adds
   them when it builds the declarations, since the from-C theorem is about the
   exported functions. *)
Theory apiProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble nfrunParseLib

val code = define_code_top "api.pnk";

Definition api_code_def:
  api_code = ^code
End

Definition api_in_def:
  api_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP api_code n = SOME e ==> FLOOKUP c n = SOME e
End
