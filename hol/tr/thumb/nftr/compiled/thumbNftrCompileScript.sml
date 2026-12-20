(* nftr-thumb compiled to Arm64 in the logic: the bytes of nftr-thumb.S are computed by CakeML's compiler inside HOL4. The program runs
   on an Arm64 host and writes Thumb code. *)
Theory thumbNftrCompile
Ancestors
  thumbNftrProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

Theorem nftr_compiled =
  eval_cake_compile_arm8 "" nftr_prog_def "nftr-thumb.S";
