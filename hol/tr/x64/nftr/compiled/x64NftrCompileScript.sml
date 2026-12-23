(* nftr-x64 compiled to Arm64 in the logic: the bytes of nftr-x64.S are computed by CakeML's compiler inside HOL4. The program runs
   on an Arm64 host and writes x86-64 code. *)
Theory x64NftrCompile
Ancestors
  x64NftrProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

Theorem nftr_compiled =
  eval_cake_compile_arm8 "" nftr_prog_def "nftr-x64.S";
