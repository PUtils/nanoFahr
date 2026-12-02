(* hol/vm/vmOpT32Script.sml, opcode 32, written in the surface language: ../ops/vmOpT32.fp is the source, rendered as
   ../../build/prover/vmOpT32.html. Its VM run is vmOpsRunLib's run_op. *)
Theory vmOpT32Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStepFp vmOpsFp
Libs
  fpElab fpRender vmOpsRunLib

val results = fpElab.load_file "../ops/vmOpT32.fp";
val _ = fpRender.write "../ops/vmOpT32.fp" results "../../build/prover/vmOpT32.html";
