(* Fails the build unless vmOpT31.fp states exactly what hol/vm/vmOpT31Script.sml states, with no oracle or axiom. *)
Theory vmOpT31FpCheck
Ancestors
  vmOpT31 vmOpT31Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT31", new = "vmOpT31Fp", renames = [("vmOpT31Fp", "vmOpT31"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT31.fp", source = "vmOpT31Script.sml"};
