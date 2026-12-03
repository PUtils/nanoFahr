(* hol/vm/vmOpT105Script.sml, opcode 105, written in the surface language: ../ops/vmOpT105.fp is the source, rendered as
   ../../build/prover/vmOpT105.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT105Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT105.fp";
val _ = fpRender.write "../ops/vmOpT105.fp" results "../../build/prover/vmOpT105.html";
