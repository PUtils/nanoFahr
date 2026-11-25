(* hol/isolationScript.sml, as HOL4 wrote it, rendered goal by goal: each proof replayed step by step from the built theory, and
   written to ../build/prover/isolationScript.html. Compare isolation.html, the same theorems in the surface language. *)
Theory isolationPage
Ancestors
  isolation
Libs
  fpScript wordsLib

val _ = fpScript.write "../hol/isolationScript.sml" "isolation" "../build/prover/isolationScript.html";
