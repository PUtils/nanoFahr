(* hol/vm/vmOpT3Script.sml, opcode 3, written in the surface language: ../ops/vmOpT3.fp is the source, rendered as
   ../../build/prover/vmOpT3.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT3Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT3.fp";
val _ = fpRender.write "../ops/vmOpT3.fp" results "../../build/prover/vmOpT3.html";
