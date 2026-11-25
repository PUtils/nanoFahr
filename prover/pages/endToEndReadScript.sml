(* hol/endToEndScript.sml read goal by goal, in a build process of its own. Written by gen.py. *)
Theory endToEndRead
Ancestors
  endToEnd
Libs
  fpScript

val _ = fpScript.write "../../hol/endToEndScript.sml" "endToEnd" "../../build/prover/hol/endToEndScript.html";
