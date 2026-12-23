(* Fails the build unless vmOpT8.fp states exactly what hol/vm/vmOpT8Script.sml states, with no oracle or axiom. *)
Theory vmOpT8FpCheck
Ancestors
  vmOpT8 vmOpT8Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT8", new = "vmOpT8Fp", renames = [("vmOpT8Fp", "vmOpT8"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT8.fp", source = "vmOpT8Script.sml"};
