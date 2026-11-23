(* CakeML's OpenTheory article reader, compiled to Arm64 in the logic, as $(CAKEMLDIR)/examples/opentheory/compilation does for
   x64: the bytes of reader.S are computed by CakeML's compiler inside HOL4, so its correctness theorem carries the reader's
   soundness, reader_sound, to them. The program is readerStreamProg's, which reads an article named on the command line a line
   at a time; reader_semantics there says it does what reader_main says, as the original's does. *)
Theory readerCompileArm8
Ancestors
  readerStreamProg arm8_config
Libs
  preamble eval_cake_compile_arm8Lib

Theorem reader_compiled =
  eval_cake_compile_arm8 "" reader_prog_def "reader.S";
