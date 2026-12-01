(* Fails the build unless vmOpT22.fp states exactly what hol/vm/vmOpT22Script.sml states, with no oracle or axiom. *)
Theory vmOpT22FpCheck
Ancestors
  vmOpT22 vmOpT22Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT22", new = "vmOpT22Fp", renames = [("vmOpT22Fp", "vmOpT22"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep")],
                          file = "vmOpT22.fp", source = "vmOpT22Script.sml"};
