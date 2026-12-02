(* hol/vm/vmOpT38Script.sml, opcode 38, written in the surface language: ../ops/vmOpT38.fp is the source, rendered as
   ../../build/prover/vmOpT38.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT38Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT38.fp";
val _ = fpRender.write "../ops/vmOpT38.fp" results "../../build/prover/vmOpT38.html";
