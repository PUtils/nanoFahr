(* hol/floatRoundScript.sml read goal by goal, in a build process of its own. Written by gen.py. *)
Theory floatRoundRead
Ancestors
  floatRound
Libs
  fpScript wordsLib realLib intLib

val _ = fpScript.write "../../hol/floatRoundScript.sml" "floatRound" "../../build/prover/hol/floatRoundScript.html";
