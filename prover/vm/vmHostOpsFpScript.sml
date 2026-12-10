(* What the two host calls' ports share, written in the surface language: ../ops/vmHostOps.fp is the source, and this script hands it
   to the elaborator, then renders it as ../../build/prover/vmHostOps.html. The original has no theory of these: they are
   hol/vm/vmHostLib.sml's local lemmas and what its tactics do, stated once here. vmHostOpsFpCheckScript.sml checks that none rests
   on an oracle or an axiom. One theorem is proved here: vm_step's body with the byte call after its checks folded to vmHostIo's
   hostio_seg, as hol/vm/vmOpT65Script.sml folds it, so that opcode 65's run stops there. *)
Theory vmHostOpsFp
Ancestors
  panSem panLang vmProg machine arith helpers calls funs hostFuns vmStepFp vmOpsFp vmHostFp vmHostIoFp
Libs
  fpElab fpRender

val vm_step_body_seg = save_thm ("vm_step_body_seg", REWRITE_RULE [GSYM vmHostIoFpTheory.hostio_seg_def] vmProgTheory.vm_step_body_def);

val results = fpElab.load_file "../ops/vmHostOps.fp";
val _ = fpRender.write "../ops/vmHostOps.fp" results "../../build/prover/vmHostOps.html";
