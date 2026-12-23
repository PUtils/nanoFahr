(* Fails the build unless vmOpT38.fp states exactly what hol/vm/vmOpT38Script.sml states, with no oracle or axiom. *)
Theory vmOpT38FpCheck
Ancestors
  vmOpT38 vmOpT38Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT38", new = "vmOpT38Fp", renames = [("vmOpT38Fp", "vmOpT38"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT38.fp", source = "vmOpT38Script.sml"};
