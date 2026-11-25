(* hol/fileScript.sml read goal by goal, in a build process of its own. Written by gen.py. *)
Theory fileRead
Ancestors
  file
Libs
  fpScript wordsLib

val _ = fpScript.write "../../hol/fileScript.sml" "file" "../../build/prover/hol/fileScript.html";
