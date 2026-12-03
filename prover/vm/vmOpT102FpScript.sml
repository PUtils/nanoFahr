(* hol/vm/vmOpT102Script.sml, opcode 102, written in the surface language: ../ops/vmOpT102.fp is the source, rendered as
   ../../build/prover/vmOpT102.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT102Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT102.fp";
val _ = fpRender.write "../ops/vmOpT102.fp" results "../../build/prover/vmOpT102.html";
