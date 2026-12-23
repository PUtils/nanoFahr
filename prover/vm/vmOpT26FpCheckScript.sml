(* Fails the build unless vmOpT26.fp states exactly what hol/vm/vmOpT26Script.sml states, with no oracle or axiom. *)
Theory vmOpT26FpCheck
Ancestors
  vmOpT26 vmOpT26Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT26", new = "vmOpT26Fp", renames = [("vmOpT26Fp", "vmOpT26"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT26.fp", source = "vmOpT26Script.sml"};
