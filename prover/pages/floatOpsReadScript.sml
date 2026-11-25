(* hol/floatOpsScript.sml read goal by goal, in a build process of its own. Written by gen.py. *)
Theory floatOpsRead
Ancestors
  floatOps
Libs
  fpScript wordsLib realLib intLib blastLib

val _ = fpScript.write "../../hol/floatOpsScript.sml" "floatOps" "../../build/prover/hol/floatOpsScript.html";
