(* hol/vm/vmOpT98Script.sml, opcode 98, written in the surface language: ../ops/vmOpT98.fp is the source, rendered as
   ../../build/prover/vmOpT98.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT98Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT98.fp";
val _ = fpRender.write "../ops/vmOpT98.fp" results "../../build/prover/vmOpT98.html";
