(* Fails the build unless vmOpT20.fp states exactly what hol/vm/vmOpT20Script.sml states, with no oracle or axiom. *)
Theory vmOpT20FpCheck
Ancestors
  vmOpT20 vmOpT20Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT20", new = "vmOpT20Fp", renames = [("vmOpT20Fp", "vmOpT20"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT20.fp", source = "vmOpT20Script.sml"};
