(* CakeML's OpenTheory article reader, compiled to Arm64 in the logic, as $(CAKEMLDIR)/examples/opentheory/compilation does for
   x64: the bytes of reader.S are computed by CakeML's compiler inside HOL4, so its correctness theorem carries the reader's
   soundness, reader_sound, to them. *)
Theory readerCompileArm8
Ancestors
  readerProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

Theorem reader_compiled =
  eval_cake_compile_arm8 "" reader_prog_def "reader.S";
