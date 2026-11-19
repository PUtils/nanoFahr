(* hol/isolationScript.sml, written in the surface language: isolation.fp is the source, and this script only hands it to the
   elaborator. isolationFpCheckScript.sml compares what it proves with the original. *)
Theory isolationFp
Ancestors
  machine theorems encoding
Libs
  fpElab

val _ = fpElab.load_file "isolation.fp";
