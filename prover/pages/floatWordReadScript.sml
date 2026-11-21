(* hol/floatWordScript.sml read goal by goal, in a build process of its own. Written by gen.py. *)
Theory floatWordRead
Ancestors
  floatWord
Libs
  fpScript wordsLib realLib intLib blastLib

val _ = fpScript.write "../../hol/floatWordScript.sml" "floatWord" "../../build/prover/hol/floatWordScript.html";
