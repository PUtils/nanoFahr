(* gpurun.pnk, the GPU runner: its functions constants holding their bodies, gpu_run_code their entries, and gpu_run_in that a table
   holds them. Holmake does not see gpurun.pnk: touch this file after editing it. *)
Theory vmGpuProg
Ancestors
  panSem panLang panPtreeConversion
Libs
  preamble vmParseLib

val code = define_code "gpurun.pnk";

Definition gpu_run_code_def:
  gpu_run_code = ^code
End

Definition gpu_run_in_def:
  gpu_run_in (c : mlstring |-> (varname # shape) list # 64 panLang$prog # shape) <=>
    !n e. ALOOKUP gpu_run_code n = SOME e ==> FLOOKUP c n = SOME e
End
