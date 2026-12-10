(* hol/vm/vmOpT100Script.sml, opcode 100, written in the surface language: ../ops/vmOpT100.fp is the source, rendered as
   ../../build/prover/vmOpT100.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT100Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT100.fp";
val _ = fpRender.write "../ops/vmOpT100.fp" results "../../build/prover/vmOpT100.html";
