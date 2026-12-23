(* fgtr compiled to Arm64 in the logic: the bytes of fgtr.S are computed by CakeML's compiler inside HOL4. *)
Theory fgtrCompile
Ancestors
  fgtrProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

Theorem fgtr_compiled =
  eval_cake_compile_arm8 "" fgtr_prog_def "fgtr.S";
