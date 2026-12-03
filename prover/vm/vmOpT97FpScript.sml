(* hol/vm/vmOpT97Script.sml, opcode 97, written in the surface language: ../ops/vmOpT97.fp is the source, rendered as
   ../../build/prover/vmOpT97.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT97Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT97.fp";
val _ = fpRender.write "../ops/vmOpT97.fp" results "../../build/prover/vmOpT97.html";
