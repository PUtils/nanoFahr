(* hol/vm/vmOpT64Script.sml, opcode 64, written in the surface language: ../ops/vmOpT64.fp is the source, rendered as
   ../../build/prover/vmOpT64.html. Its VM run is vmHostRunLib's run_host. *)
Theory vmOpT64Fp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs hostFuns vmStepFp vmOpsFp vmHostFp vmHostIoFp vmHostOpsFp
Libs
  fpElab fpRender vmHostRunLib

val results = fpElab.load_file "../ops/vmOpT64.fp";
val _ = fpRender.write "../ops/vmOpT64.fp" results "../../build/prover/vmOpT64.html";
