(* Fails the build unless vmOpT108.fp states exactly what hol/vm/vmOpT108Script.sml states, with no oracle or axiom. *)
Theory vmOpT108FpCheck
Ancestors
  vmOpT108 vmOpT108Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT108", new = "vmOpT108Fp", renames = [("vmOpT108Fp", "vmOpT108"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT108.fp", source = "vmOpT108Script.sml"};
