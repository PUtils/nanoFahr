(* hol/vm/vmOpT17Script.sml, opcode 17, written in the surface language: ../ops/vmOpT17.fp is the source, rendered as
   ../../build/prover/vmOpT17.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT17Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT17.fp";
val _ = fpRender.write "../ops/vmOpT17.fp" results "../../build/prover/vmOpT17.html";
