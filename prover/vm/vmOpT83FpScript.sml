(* hol/vm/vmOpT83Script.sml, opcode 83, written in the surface language: ../ops/vmOpT83.fp is the source, rendered as
   ../../build/prover/vmOpT83.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT83Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT83.fp";
val _ = fpRender.write "../ops/vmOpT83.fp" results "../../build/prover/vmOpT83.html";
