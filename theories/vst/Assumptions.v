(* What the C proofs rest on. tests/check_c_axioms.py fails if anything but VST's known
   foundations appears here, including an Admitted proof. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahr.vst.Verif NanoFahr.vst.LoadOk NanoFahr.vst.SysRun.
Require NanoFahr.vst.FileLoad.

Print Assumptions all_functions_correct.
Print Assumptions NanoFahr.vst.FileLoad.all_file_functions_correct.
Print Assumptions loaded_prog_ok.
Print Assumptions loaded_code_vals.
Print Assumptions c_non_interference.
