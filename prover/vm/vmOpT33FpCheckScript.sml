(* Fails the build unless vmOpT33.fp states exactly what hol/vm/vmOpT33Script.sml states, with no oracle or axiom. *)
Theory vmOpT33FpCheck
Ancestors
  vmOpT33 vmOpT33Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT33", new = "vmOpT33Fp", renames = [("vmOpT33Fp", "vmOpT33"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT33.fp", source = "vmOpT33Script.sml"};
