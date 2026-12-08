(* nftr-arm32 compiled to Arm64 in the logic: the bytes of nftr-arm32.S are computed by CakeML's compiler inside HOL4. The program
   runs on an Arm64 host and writes 32-bit ARM code. *)
Theory arm32NftrCompile
Ancestors
  arm32NftrProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

Theorem nftr_compiled =
  eval_cake_compile_arm8 "" nftr_prog_def "nftr-arm32.S";
