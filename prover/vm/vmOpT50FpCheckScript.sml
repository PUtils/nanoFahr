(* Fails the build unless vmOpT50.fp states exactly what hol/vm/vmOpT50Script.sml states, with no oracle or axiom. *)
Theory vmOpT50FpCheck
Ancestors
  vmOpT50 vmOpT50Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT50", new = "vmOpT50Fp", renames = [("vmOpT50Fp", "vmOpT50"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT50.fp", source = "vmOpT50Script.sml"};
