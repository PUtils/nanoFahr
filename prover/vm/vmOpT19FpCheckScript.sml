(* Fails the build unless vmOpT19.fp states exactly what hol/vm/vmOpT19Script.sml states, with no oracle or axiom. *)
Theory vmOpT19FpCheck
Ancestors
  vmOpT19 vmOpT19Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT19", new = "vmOpT19Fp", renames = [("vmOpT19Fp", "vmOpT19"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT19.fp", source = "vmOpT19Script.sml"};
