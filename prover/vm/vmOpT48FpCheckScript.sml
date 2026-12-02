(* Fails the build unless vmOpT48.fp states exactly what hol/vm/vmOpT48Script.sml states, with no oracle or axiom. *)
Theory vmOpT48FpCheck
Ancestors
  vmOpT48 vmOpT48Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT48", new = "vmOpT48Fp", renames = [("vmOpT48Fp", "vmOpT48"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT48.fp", source = "vmOpT48Script.sml"};
