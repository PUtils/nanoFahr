(* Fails the build unless vmOpT5.fp states exactly what hol/vm/vmOpT5Script.sml states, with no oracle or axiom. *)
Theory vmOpT5FpCheck
Ancestors
  vmOpT5 vmOpT5Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT5", new = "vmOpT5Fp", renames = [("vmOpT5Fp", "vmOpT5"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT5.fp", source = "vmOpT5Script.sml"};
