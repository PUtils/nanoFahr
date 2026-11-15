(* What the VM implements so far: everything but the float instructions. Its own theory, so that implementing them changes nothing the
   other opcodes' proofs load. *)
Theory vmImpl
Ancestors
  machine

Definition implemented_def:
  implemented (FBin _ _ _ _) = F /\ implemented (FCmp _ _ _ _) = F /\ implemented (FUn _ _ _) = F /\ implemented _ = T
End
