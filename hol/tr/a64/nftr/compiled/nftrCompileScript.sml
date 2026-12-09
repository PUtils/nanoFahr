(* nftr compiled to Arm64 in the logic: the bytes of nftr.S are computed by CakeML's compiler inside HOL4. *)
Theory nftrCompile
Ancestors
  nftrProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

Theorem nftr_compiled =
  eval_cake_compile_arm8 "" nftr_prog_def "nftr.S";
