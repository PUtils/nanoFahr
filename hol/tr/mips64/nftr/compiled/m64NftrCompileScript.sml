(* nftr-mips64 compiled to Arm64, the host it runs on, in the logic: the bytes of nftr-mips64.S are computed by CakeML's compiler inside HOL4. *)
Theory m64NftrCompile
Ancestors
  m64NftrProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

Theorem nftr_compiled =
  eval_cake_compile_arm8 "" nftr_prog_def "nftr-mips64.S";
