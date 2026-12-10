(* hol/vm/vmOpIllScript.sml, every byte decode does not know, written in the surface language: ../ops/vmOpIll.fp is the source, rendered as
   ../../build/prover/vmOpIll.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpIllFp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpIll.fp";
val _ = fpRender.write "../ops/vmOpIll.fp" results "../../build/prover/vmOpIll.html";
