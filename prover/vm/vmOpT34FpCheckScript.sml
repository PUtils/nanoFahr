(* Fails the build unless vmOpT34.fp states exactly what hol/vm/vmOpT34Script.sml states, with no oracle or axiom. *)
Theory vmOpT34FpCheck
Ancestors
  vmOpT34 vmOpT34Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT34", new = "vmOpT34Fp", renames = [("vmOpT34Fp", "vmOpT34"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT34.fp", source = "vmOpT34Script.sml"};
