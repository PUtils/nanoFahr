(* Fails the build unless vmOpT64.fp states exactly what hol/vm/vmOpT64Script.sml states, with no oracle or axiom. *)
Theory vmOpT64FpCheck
Ancestors
  vmOpT64 vmOpT64Fp
Libs
  fpCheckLib

val _ = fpCheckLib.check {old = "vmOpT64", new = "vmOpT64Fp", renames = [("vmOpT64Fp", "vmOpT64"), ("vmOpsFp", "vmOps"), ("vmStepFp", "vmStep"), ("vmHostFp", "vmHost"), ("vmHostIoFp", "vmHostIo"), ("vmHostOpsFp", "vmHostOps")],
                          file = "vmOpT64.fp", source = "vmOpT64Script.sml"};
