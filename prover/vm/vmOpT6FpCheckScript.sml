(* Fails the build unless vmOpT6.fp states exactly what hol/vm/vmOpT6Script.sml states, with no oracle or axiom. *)
Theory vmOpT6FpCheck
Ancestors
  vmOpT6 vmOpT6Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT6", new = "vmOpT6Fp", renames = [("vmOpT6Fp", "vmOpT6"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT6.fp", source = "vmOpT6Script.sml"};
