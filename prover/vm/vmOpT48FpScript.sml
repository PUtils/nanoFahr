(* hol/vm/vmOpT48Script.sml, opcode 48, written in the surface language: ../ops/vmOpT48.fp is the source, rendered as
   ../../build/prover/vmOpT48.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT48Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT48.fp";
val _ = fpRender.write "../ops/vmOpT48.fp" results "../../build/prover/vmOpT48.html";
