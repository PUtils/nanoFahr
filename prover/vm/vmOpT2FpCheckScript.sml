(* Fails the build unless vmOpT2.fp states exactly what hol/vm/vmOpT2Script.sml states, with no oracle or axiom. *)
Theory vmOpT2FpCheck
Ancestors
  vmOpT2 vmOpT2Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT2", new = "vmOpT2Fp", renames = [("vmOpT2Fp", "vmOpT2"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT2.fp", source = "vmOpT2Script.sml"};
