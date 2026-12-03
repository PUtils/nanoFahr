(* Fails the build unless vmOpT105.fp states exactly what hol/vm/vmOpT105Script.sml states, with no oracle or axiom. *)
Theory vmOpT105FpCheck
Ancestors
  vmOpT105 vmOpT105Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT105", new = "vmOpT105Fp", renames = [("vmOpT105Fp", "vmOpT105"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT105.fp", source = "vmOpT105Script.sml"};
