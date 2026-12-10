(* hol/vm/vmOpT82Script.sml, opcode 82, written in the surface language: ../ops/vmOpT82.fp is the source, rendered as
   ../../build/prover/vmOpT82.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT82Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT82.fp";
val _ = fpRender.write "../ops/vmOpT82.fp" results "../../build/prover/vmOpT82.html";
