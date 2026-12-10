(* hol/vm/vmOpT104Script.sml, opcode 104, written in the surface language: ../ops/vmOpT104.fp is the source, rendered as
   ../../build/prover/vmOpT104.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT104Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT104.fp";
val _ = fpRender.write "../ops/vmOpT104.fp" results "../../build/prover/vmOpT104.html";
