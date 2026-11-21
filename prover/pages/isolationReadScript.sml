(* hol/isolationScript.sml read goal by goal, in a build process of its own. Written by gen.py. *)
Theory isolationRead
Ancestors
  isolation
Libs
  fpScript wordsLib

val _ = fpScript.write "../../hol/isolationScript.sml" "isolation" "../../build/prover/hol/isolationScript.html";
