(* hol/vm/vmOpT99Script.sml, opcode 99, written in the surface language: ../ops/vmOpT99.fp is the source, rendered as
   ../../build/prover/vmOpT99.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT99Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT99.fp";
val _ = fpRender.write "../ops/vmOpT99.fp" results "../../build/prover/vmOpT99.html";
