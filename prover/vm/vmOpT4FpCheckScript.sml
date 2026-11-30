(* Fails the build unless vmOpT4.fp states exactly what hol/vm/vmOpT4Script.sml states, with no oracle or axiom. *)
Theory vmOpT4FpCheck
Ancestors
  vmOpT4 vmOpT4Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT4", new = "vmOpT4Fp", renames = [("vmOpT4Fp", "vmOpT4"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT4.fp", source = "vmOpT4Script.sml"};
