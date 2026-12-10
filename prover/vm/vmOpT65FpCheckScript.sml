(* Fails the build unless vmOpT65.fp states exactly what hol/vm/vmOpT65Script.sml states, with no oracle or axiom. *)
Theory vmOpT65FpCheck
Ancestors
  vmOpT65 vmOpT65Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT65", new = "vmOpT65Fp", renames = [("vmOpT65Fp", "vmOpT65"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep"), ("vmHostFp", "vmHost"), ("vmHostIoFp", "vmHostIo"), ("vmHostOpsFp", "vmHostOps")],
                          file = "vmOpT65.fp", source = "vmOpT65Script.sml"};
