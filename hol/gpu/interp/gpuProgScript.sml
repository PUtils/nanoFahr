(* gpu.pnk, FahrGPU's interpreter: each function a constant holding its body, and gpu_code their code-table entries. gpu_in says a
   code table holds them; the proofs assume only that, and ops_ok for the value operations of gpuops.pnk. Holmake does not see gpu.pnk:
   touch this file after editing it. *)
Theory gpuProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble gpuParseLib

val code = define_code "gpu.pnk";

Definition gpu_code_def:
  gpu_code = ^code
End

Definition gpu_in_def:
  gpu_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP gpu_code n = SOME e ==> FLOOKUP c n = SOME e
End
