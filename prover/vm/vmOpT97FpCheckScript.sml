(* Fails the build unless vmOpT97.fp states exactly what hol/vm/vmOpT97Script.sml states, with no oracle or axiom. *)
Theory vmOpT97FpCheck
Ancestors
  vmOpT97 vmOpT97Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT97", new = "vmOpT97Fp", renames = [("vmOpT97Fp", "vmOpT97"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT97.fp", source = "vmOpT97Script.sml"};
