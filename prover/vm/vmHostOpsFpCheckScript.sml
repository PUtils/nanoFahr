(* Fails the build if any theorem of vmHostOps.fp rests on an oracle or an axiom. It has no original to compare with. *)
Theory vmHostOpsFpCheck
Ancestors
  vmHostOpsFp
Libs
  fpCheckLib

val _ = fpCheckLib.untainted {new = "vmHostOpsFp", file = "vmHostOps.fp"};
