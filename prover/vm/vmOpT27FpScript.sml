(* hol/vm/vmOpT27Script.sml, opcode 27, written in the surface language: ../ops/vmOpT27.fp is the source, rendered as
   ../../build/prover/vmOpT27.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT27Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT27.fp";
val _ = fpRender.write "../ops/vmOpT27.fp" results "../../build/prover/vmOpT27.html";
