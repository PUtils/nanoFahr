(* hol/vm/vmOpT22Script.sml, opcode 22, written in the surface language: ../ops/vmOpT22.fp is the source, rendered as
   ../../build/prover/vmOpT22.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT22Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT22.fp";
val _ = fpRender.write "../ops/vmOpT22.fp" results "../../build/prover/vmOpT22.html";
