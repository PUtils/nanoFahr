(* chan.pnk, the channel's body: each function a constant holding its body, chan_code their code-table entries, and chan_in saying a
   code table holds them. Holmake does not see chan.pnk: touch this file after editing it. *)
Theory chanProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble gpuParseLib

val code = define_code "chan.pnk";

Definition chan_code_def:
  chan_code = ^code
End

Definition chan_in_def:
  chan_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP chan_code n = SOME e ==> FLOOKUP c n = SOME e
End
