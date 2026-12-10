(* hol/vm/vmOpT108Script.sml, opcode 108, written in the surface language: ../ops/vmOpT108.fp is the source, rendered as
   ../../build/prover/vmOpT108.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT108Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT108.fp";
val _ = fpRender.write "../ops/vmOpT108.fp" results "../../build/prover/vmOpT108.html";
