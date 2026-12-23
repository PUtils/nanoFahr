(* hol/vm/vmOpT4Script.sml, opcode 4, written in the surface language: ../ops/vmOpT4.fp is the source, rendered as
   ../../build/prover/vmOpT4.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT4Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT4.fp";
val _ = fpRender.write "../ops/vmOpT4.fp" results "../../build/prover/vmOpT4.html";
