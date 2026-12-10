(* hol/vm/vmOpT16Script.sml, opcode 16, written in the surface language: ../ops/vmOpT16.fp is the source, rendered as
   ../../build/prover/vmOpT16.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT16Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT16.fp";
val _ = fpRender.write "../ops/vmOpT16.fp" results "../../build/prover/vmOpT16.html";
