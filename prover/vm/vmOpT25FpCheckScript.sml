(* Fails the build unless vmOpT25.fp states exactly what hol/vm/vmOpT25Script.sml states, with no oracle or axiom. *)
Theory vmOpT25FpCheck
Ancestors
  vmOpT25 vmOpT25Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT25", new = "vmOpT25Fp", renames = [("vmOpT25Fp", "vmOpT25"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT25.fp", source = "vmOpT25Script.sml"};
