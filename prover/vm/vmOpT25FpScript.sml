(* hol/vm/vmOpT25Script.sml, opcode 25, written in the surface language: ../ops/vmOpT25.fp is the source, rendered as
   ../../build/prover/vmOpT25.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT25Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT25.fp";
val _ = fpRender.write "../ops/vmOpT25.fp" results "../../build/prover/vmOpT25.html";
