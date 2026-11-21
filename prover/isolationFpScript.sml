(* hol/isolationScript.sml, written in the surface language: isolation.fp is the source, and this script only hands it to the
   elaborator, then renders it as ../build/prover/isolation.html. isolationFpCheckScript.sml compares what it proves with the
   original. *)
Theory isolationFp
Ancestors
  machine theorems encoding
Libs
  fpElab fpRender

val results = fpElab.load_file "isolation.fp";
val _ = fpRender.write "isolation.fp" results "../build/prover/isolation.html";
