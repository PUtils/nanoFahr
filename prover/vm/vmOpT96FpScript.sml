(* hol/vm/vmOpT96Script.sml, opcode 96, written in the surface language: ../ops/vmOpT96.fp is the source, rendered as
   ../../build/prover/vmOpT96.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT96Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT96.fp";
val _ = fpRender.write "../ops/vmOpT96.fp" results "../../build/prover/vmOpT96.html";
