(* hol/vm/vmOpT18Script.sml, opcode 18, written in the surface language: ../ops/vmOpT18.fp is the source, rendered as
   ../../build/prover/vmOpT18.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT18Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT18.fp";
val _ = fpRender.write "../ops/vmOpT18.fp" results "../../build/prover/vmOpT18.html";
