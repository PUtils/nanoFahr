(* hol/theoremsScript.sml read goal by goal, in a build process of its own. Written by gen.py. *)
Theory theoremsRead
Ancestors
  theorems
Libs
  fpScript wordsLib

val _ = fpScript.write "../../hol/theoremsScript.sml" "theorems" "../../build/prover/hol/theoremsScript.html";
