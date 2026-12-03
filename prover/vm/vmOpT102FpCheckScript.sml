(* Fails the build unless vmOpT102.fp states exactly what hol/vm/vmOpT102Script.sml states, with no oracle or axiom. *)
Theory vmOpT102FpCheck
Ancestors
  vmOpT102 vmOpT102Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT102", new = "vmOpT102Fp", renames = [("vmOpT102Fp", "vmOpT102"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT102.fp", source = "vmOpT102Script.sml"};
