(* hol/vm/vmOpT30Script.sml, opcode 30, written in the surface language: ../ops/vmOpT30.fp is the source, rendered as
   ../../build/prover/vmOpT30.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT30Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT30.fp";
val _ = fpRender.write "../ops/vmOpT30.fp" results "../../build/prover/vmOpT30.html";
