(* Fails the build unless vmOpT104.fp states exactly what hol/vm/vmOpT104Script.sml states, with no oracle or axiom. *)
Theory vmOpT104FpCheck
Ancestors
  vmOpT104 vmOpT104Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT104", new = "vmOpT104Fp", renames = [("vmOpT104Fp", "vmOpT104"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT104.fp", source = "vmOpT104Script.sml"};
