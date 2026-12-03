(* Fails the build unless vmOpT99.fp states exactly what hol/vm/vmOpT99Script.sml states, with no oracle or axiom. *)
Theory vmOpT99FpCheck
Ancestors
  vmOpT99 vmOpT99Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT99", new = "vmOpT99Fp", renames = [("vmOpT99Fp", "vmOpT99"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT99.fp", source = "vmOpT99Script.sml"};
