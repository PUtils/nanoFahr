(* hol/vm/vmOpT24Script.sml, opcode 24, written in the surface language: ../ops/vmOpT24.fp is the source, rendered as
   ../../build/prover/vmOpT24.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT24Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT24.fp";
val _ = fpRender.write "../ops/vmOpT24.fp" results "../../build/prover/vmOpT24.html";
