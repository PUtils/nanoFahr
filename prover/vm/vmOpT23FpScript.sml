(* hol/vm/vmOpT23Script.sml, opcode 23, written in the surface language: ../ops/vmOpT23.fp is the source, rendered as
   ../../build/prover/vmOpT23.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT23Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT23.fp";
val _ = fpRender.write "../ops/vmOpT23.fp" results "../../build/prover/vmOpT23.html";
