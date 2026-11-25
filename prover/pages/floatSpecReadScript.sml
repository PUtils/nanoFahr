(* hol/floatSpecScript.sml read goal by goal, in a build process of its own. Written by gen.py. *)
Theory floatSpecRead
Ancestors
  floatSpec
Libs
  fpScript wordsLib blastLib

val _ = fpScript.write "../../hol/floatSpecScript.sml" "floatSpec" "../../build/prover/hol/floatSpecScript.html";
