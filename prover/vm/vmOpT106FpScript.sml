(* hol/vm/vmOpT106Script.sml, opcode 106, written in the surface language: ../ops/vmOpT106.fp is the source, rendered as
   ../../build/prover/vmOpT106.html. Its VM run is vmFloatRunLib's run_float. *)
Theory vmOpT106Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp vmFloatProg vmFloatCalls floatSpec
Libs
  fpElab fpRender vmFloatRunLib

val results = fpElab.load_file "../ops/vmOpT106.fp";
val _ = fpRender.write "../ops/vmOpT106.fp" results "../../build/prover/vmOpT106.html";
