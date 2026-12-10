(* hol/vm/vmOpT21Script.sml, opcode 21, written in the surface language: ../ops/vmOpT21.fp is the source, rendered as
   ../../build/prover/vmOpT21.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT21Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT21.fp";
val _ = fpRender.write "../ops/vmOpT21.fp" results "../../build/prover/vmOpT21.html";
