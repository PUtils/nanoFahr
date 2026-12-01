(* hol/vm/vmOpT19Script.sml, opcode 19, written in the surface language: ../ops/vmOpT19.fp is the source, rendered as
   ../../build/prover/vmOpT19.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT19Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT19.fp";
val _ = fpRender.write "../ops/vmOpT19.fp" results "../../build/prover/vmOpT19.html";
