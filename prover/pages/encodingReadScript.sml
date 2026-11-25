(* hol/encodingScript.sml read goal by goal, in a build process of its own. Written by gen.py. *)
Theory encodingRead
Ancestors
  encoding
Libs
  fpScript wordsLib

val _ = fpScript.write "../../hol/encodingScript.sml" "encoding" "../../build/prover/hol/encodingScript.html";
