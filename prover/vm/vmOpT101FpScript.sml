(* hol/vm/vmOpT101Script.sml, opcode 101, written in the surface language: ../ops/vmOpT101.fp is the source, rendered as
   ../../build/prover/vmOpT101.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT101Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT101.fp";
val _ = fpRender.write "../ops/vmOpT101.fp" results "../../build/prover/vmOpT101.html";
