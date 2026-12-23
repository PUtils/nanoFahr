(* Fails the build unless vmOpT3.fp states exactly what hol/vm/vmOpT3Script.sml states, with no oracle or axiom. *)
Theory vmOpT3FpCheck
Ancestors
  vmOpT3 vmOpT3Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT3", new = "vmOpT3Fp", renames = [("vmOpT3Fp", "vmOpT3"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT3.fp", source = "vmOpT3Script.sml"};
