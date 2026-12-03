(* Fails the build unless vmOpT98.fp states exactly what hol/vm/vmOpT98Script.sml states, with no oracle or axiom. *)
Theory vmOpT98FpCheck
Ancestors
  vmOpT98 vmOpT98Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT98", new = "vmOpT98Fp", renames = [("vmOpT98Fp", "vmOpT98"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT98.fp", source = "vmOpT98Script.sml"};
