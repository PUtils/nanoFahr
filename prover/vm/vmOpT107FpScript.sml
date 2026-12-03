(* hol/vm/vmOpT107Script.sml, opcode 107, written in the surface language: ../ops/vmOpT107.fp is the source, rendered as
   ../../build/prover/vmOpT107.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT107Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT107.fp";
val _ = fpRender.write "../ops/vmOpT107.fp" results "../../build/prover/vmOpT107.html";
