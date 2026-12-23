(* hol/vm/vmOpT29Script.sml, opcode 29, written in the surface language: ../ops/vmOpT29.fp is the source, rendered as
   ../../build/prover/vmOpT29.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT29Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT29.fp";
val _ = fpRender.write "../ops/vmOpT29.fp" results "../../build/prover/vmOpT29.html";
