(* Stage 5 of docs/design/homomorphic.md: the noise plan.

   Every lattice ciphertext here carries a small random error. Each operation grows that error; a programmable bootstrap (and the
   bitwise ALU gate, which is realised by one) resets it. When the error passes a threshold the ciphertext decrypts wrongly, which is
   both a correctness fault and -- against an attacker who owns the machine and chooses inputs -- a security one (IND-CPA-D). So a
   compiled protected region must carry a plan that keeps every ciphertext's error under the threshold at every bootstrap input and at
   every output, and must bound how many bootstraps the whole run performs, since the run's decryption-failure probability is at most
   that count times the per-bootstrap failure probability.

   This theory is the worst-case (deterministic) form of that plan, over the stage-1 circuit (fheCircuit). It does not model the
   randomness: it carries, for each handle, a deterministic upper bound on the ciphertext's noise, grown by the operation and reset by
   a bootstrap, exactly as fheCircuit's gate_bound carries a deterministic upper bound on the plaintext value. That the real
   T-uniform noise stays under this worst-case recurrence is the cryptographic assumption recorded in TRUST.md, in the same way the
   LWE hardness is; the variance-model form, which proves a tail bound instead and needs probability in HOL4, is decision 2.

   The three deliverables of the stage:
     - the model:            ngate / nstep / nrun, the noise recurrence (fresh input, additive linear growth, scalar scaling, reset).
     - the parameter check:  noise_plan_ok, decidable: every handle's noise lands under the threshold, and the bootstrap count is
                             within the static budget the loop bounds give.
     - the run's failure bound: run_fail = pbs_count * pfail, bounded by budget * pfail.

   noise_plan_sound ties them: a checked plan keeps every handle under the threshold (so no decryption failure in the model, at any
   bootstrap input or output), and its run-failure bound is at most budget * pfail. *)

Theory fheNoise
Ancestors
  fheCircuit words arithmetic list
Libs
  wordsLib

(* ---- Parameters ---- *)

(* The compile-time parameters a plan is checked against. fresh: the noise of a freshly encrypted input, and of a bootstrap's
   output. thr: the decryption/bootstrap-input threshold the noise must stay strictly below. pfail: the per-bootstrap decryption-
   failure probability, carried as data (TFHE-rs targets 2^-128). budget: the static bound on the number of bootstraps a run
   performs, computed from the loop bounds -- per-iteration bootstraps times the loop's proved decreasing bound. *)
Datatype:
  nparams = <| fresh : num ; thr : num ; pfail : num ; budget : num |>
End

(* ---- The noise model ---- *)

(* The noise a gate's output carries, from the noise of the handles it reads (a num per earlier handle, indexed as fheCircuit
   indexes its env). A public constant is a trivial, noiseless ciphertext. An encrypted input is fresh. A linear combination adds
   its operands' noise; a public-constant multiply scales by the constant. A programmable bootstrap, and the bitwise ALU gate it
   backs, reset to fresh. An oblivious select is a CMux: worst case, the sum of its three operands' noise. *)
Definition ngate_def:
  ngate (p:nparams) (nenv:num list) g =
    case g of
    | GInput k b      => p.fresh
    | GConst c        => 0
    | GAdd a b        => EL a nenv + EL b nenv
    | GMulConst c a   => w2n c * EL a nenv
    | GPbs f a ob     => p.fresh
    | GSelect c a b   => EL a nenv + EL b nenv + EL c nenv
    | GBin g a b ob   => p.fresh
End

Definition nstep_def:
  nstep p (nenv:num list) g = nenv ++ [ngate p nenv g]
End

Definition nrun_def:
  nrun p (nenv:num list) [] = nenv /\
  nrun p (nenv:num list) (g::gs) = nrun p (nstep p nenv g) gs
End

(* ---- The parameter check ---- *)

(* A gate is acceptable when its handle references are in range and the noise it produces lands strictly below the threshold. The
   threshold check at the gate that produces a handle is exactly "the noise is under the threshold" for that handle; applied to every
   gate it covers every bootstrap input and every output, which are all handles. *)
Definition nok_gate_def:
  nok_gate (p:nparams) (nenv:num list) g =
    ((case g of
      | GInput k b      => T
      | GConst c        => T
      | GAdd a b        => a < LENGTH nenv /\ b < LENGTH nenv
      | GMulConst c a   => a < LENGTH nenv
      | GPbs f a ob     => a < LENGTH nenv
      | GSelect c a b   => a < LENGTH nenv /\ b < LENGTH nenv /\ c < LENGTH nenv
      | GBin g a b ob   => a < LENGTH nenv /\ b < LENGTH nenv) /\
     ngate p nenv g < p.thr)
End

Definition nplan_ok_def:
  nplan_ok p (nenv:num list) [] = T /\
  nplan_ok p (nenv:num list) (g::gs) = (nok_gate p nenv g /\ nplan_ok p (nstep p nenv g) gs)
End

(* ---- The bootstrap count and the run's failure bound ---- *)

(* A bootstrap is a programmable bootstrap or the bitwise ALU gate that one backs; these are the operations that reset noise and so
   carry a decryption-failure probability. *)
Definition is_boot_def:
  is_boot g = case g of
              | GPbs f a ob => T
              | GBin h a b ob => T
              | _ => F
End

Definition pbs_count_def:
  pbs_count prog = LENGTH (FILTER is_boot prog)
End

(* The run's decryption-failure bound: the bootstrap count times the per-bootstrap failure probability, a union bound over the
   bootstraps the run performs. The count is static and bounded by the budget the loop bounds give. *)
Definition run_fail_def:
  run_fail (p:nparams) prog = pbs_count prog * p.pfail
End

(* The whole-plan check: the noise stays under the threshold throughout, and the bootstrap count is within the budget. *)
Definition noise_plan_ok_def:
  noise_plan_ok p prog = (nplan_ok p [] prog /\ pbs_count prog <= p.budget)
End

(* ---- The threshold invariant ---- *)

Definition ninv_def:
  ninv (p:nparams) (nenv:num list) = EVERY (\x. x < p.thr) nenv
End

(* Each accepted gate appends a handle whose noise is under the threshold; the earlier handles are under it by the invariant. *)
Theorem nstep_preserves_ninv:
  !p nenv g. ninv p nenv /\ nok_gate p nenv g ==> ninv p (nstep p nenv g)
Proof
  rpt strip_tac
  \\ fs [nstep_def, ninv_def, EVERY_APPEND, nok_gate_def]
QED

Theorem nrun_preserves_ninv:
  !prog p nenv. ninv p nenv /\ nplan_ok p nenv prog ==> ninv p (nrun p nenv prog)
Proof
  Induct \\ rw [nrun_def, nplan_ok_def]
  \\ metis_tac [nstep_preserves_ninv]
QED

(* ---- The bootstrap count is bounded by the program length (and so by any loop-derived budget) ---- *)

Theorem pbs_count_le:
  !prog. pbs_count prog <= LENGTH prog
Proof
  Induct \\ fs [pbs_count_def]
  \\ Cases_on ‘is_boot h’ \\ fs []
QED

(* ---- noise_plan_sound ---- *)

(* A checked noise plan keeps every handle's noise strictly below the threshold -- so, in the model, every bootstrap input and every
   output decrypts correctly -- and bounds the run's decryption-failure probability by budget * pfail, the budget being the static
   bootstrap count the loop bounds supply. *)
Theorem noise_plan_sound:
  !p prog.
    noise_plan_ok p prog ==>
    EVERY (\x. x < p.thr) (nrun p [] prog) /\
    run_fail p prog <= p.budget * p.pfail
Proof
  rw [noise_plan_ok_def]
  >- (‘ninv p (nrun p [] prog)’ by
        (irule nrun_preserves_ninv \\ fs [ninv_def])
      \\ fs [ninv_def])
  \\ rw [run_fail_def]
  \\ irule LESS_MONO_MULT \\ fs []
QED
