(* Fails the build unless vmOpT83.fp states exactly what hol/vm/vmOpT83Script.sml states, with no oracle or axiom. *)
Theory vmOpT83FpCheck
Ancestors
  vmOpT83 vmOpT83Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT83", new = "vmOpT83Fp", renames = [("vmOpT83Fp", "vmOpT83"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT83.fp", source = "vmOpT83Script.sml"};
