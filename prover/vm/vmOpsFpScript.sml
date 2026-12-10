(* What the per-instruction ports share, written in the surface language: ../ops/vmOps.fp is the source, and this script hands
   it to the elaborator, then renders it as ../../build/prover/vmOps.html. The original has no theory of these: they are
   hol/vm/vmOpsLib.sml's local lemmas and what its tactics do, stated once here. vmOpsFpCheckScript.sml checks that none rests
   on an oracle or an axiom. *)
Theory vmOpsFp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp
Libs
  fpElab fpRender

val results = fpElab.load_file "../ops/vmOps.fp";
val _ = fpRender.write "../ops/vmOps.fp" results "../../build/prover/vmOps.html";
