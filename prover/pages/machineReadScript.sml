(* hol/machineScript.sml read goal by goal, in a build process of its own. Written by gen.py. *)
Theory machineRead
Ancestors
  machine
Libs
  fpScript wordsLib intLib

val _ = fpScript.write "../../hol/machineScript.sml" "machine" "../../build/prover/hol/machineScript.html";
