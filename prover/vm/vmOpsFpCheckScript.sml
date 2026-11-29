(* Fails the build if any theorem of vmOps.fp rests on an oracle or an axiom. It has no original to compare with. *)
Theory vmOpsFpCheck
Ancestors
  vmOpsFp
Libs
  fpCheckLib

val _ = fpCheckLib.untainted {new = "vmOpsFp", file = "vmOps.fp"};
