(* hol/vm/vmOpT35Script.sml, opcode 35, written in the surface language: ../ops/vmOpT35.fp is the source, rendered as
   ../../build/prover/vmOpT35.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT35Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT35.fp";
val _ = fpRender.write "../ops/vmOpT35.fp" results "../../build/prover/vmOpT35.html";
