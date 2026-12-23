(* nftr-rv32 compiled to Arm64, the host it runs on, in the logic: the bytes of nftr-rv32.S are computed by CakeML's compiler inside HOL4. *)
Theory rv32NftrCompile
Ancestors
  rv32NftrProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

Theorem nftr_compiled =
  eval_cake_compile_arm8 "" nftr_prog_def "nftr-rv32.S";
