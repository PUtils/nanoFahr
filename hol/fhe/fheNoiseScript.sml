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
     - the parameter check:  noise_plan_ok, decidable: every handle's noise lands under the threshold, the blind-rotate count is
                             within the cost budget, and the decryptable-output count is within the failure budget.
     - the run's failure bound: run_fail = decryptable_count * pfail, bounded by out_budget * pfail.

   The cost/failure budget split (br_budget vs out_budget, decryptable_count vs blind_rotate_count) is stage 8's lever 3,
   decision 7: a multi-value PBS shares one blind-rotate across k tables, so it is one blind-rotate (cost) but k decryptable
   outputs (failure). The functional lowering of a multi-value PBS to k GPbs gates, and the counter facts (its outputs count k,
   its blind-rotates count 1), are in fheMvpbs.

   noise_plan_sound ties them: a checked plan keeps every handle under the threshold (so no decryption failure in the model, at any
   bootstrap input or output), its run-failure bound is at most out_budget * pfail, and its blind-rotate cost is within br_budget. *)

Theory fheNoise
Ancestors
  fheCircuit words arithmetic list
Libs
  wordsLib

(* ---- Parameters ---- *)

(* The compile-time parameters a plan is checked against. fresh: the noise of a freshly encrypted input, and of a bootstrap's
   output. thr: the decryption/bootstrap-input threshold the noise must stay strictly below. pfail: the per-OUTPUT decryption-
   failure probability, carried as data (TFHE-rs targets 2^-128); for a multi-value PBS (lever 3, decision 7) this is pfail' >=
   the single-PBS pfail, since a shared blind-rotate with a common factor and a larger plaintext modulus can raise the per-output
   failure, and the model never assumes the single-PBS value. The budget is split (decision 7): br_budget bounds the blind-rotate
   count -- the cost/speed metric, a multi-value PBS being one blind-rotate -- and out_budget bounds the decryptable-output count
   -- the failure metric, a multi-value PBS being k, one per table. Both are computed from the loop bounds (per-iteration count
   times the loop's proved decreasing bound). The run's failure bound sums over every decryptable output, so a multi-value PBS
   cuts cost but not the failure budget: against an attacker who owns the machine, every output is an independent IND-CPA-D
   opportunity. *)
Datatype:
  nparams = <| fresh : num ; thr : num ; pfail : num ; br_budget : num ; out_budget : num |>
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

(* The bootstrap count of a cons: one more when the head is a bootstrap. *)
Theorem pbs_count_cons:
  !g gs. pbs_count (g::gs) = (if is_boot g then 1 else 0) + pbs_count gs
Proof
  rw [pbs_count_def] \\ Cases_on ‘is_boot g’ \\ fs []
QED

(* The number of decryptable outputs: every bootstrap gate produces one output ciphertext, and a multi-value PBS is modelled as
   k consecutive GPbs gates on one input (fheMvpbs), so this counts all k of its outputs. It is the FAILURE metric -- every
   output is a value the machine's owner can decrypt, hence an independent decryption-failure opportunity (IND-CPA-D). *)
Definition decryptable_count_def:
  decryptable_count prog = pbs_count prog
End

(* The blind-rotate count: the COST/speed metric. A programmable bootstrap's expensive part is its blind-rotate; a multi-value
   PBS shares one blind-rotate across several tables on the same input (emitted as consecutive GPbs gates reading the same
   handle), so they count as one. br_count_aux folds the gate list carrying the input handle of the blind-rotate in progress: a
   GPbs on that same handle adds nothing, any other bootstrap (a GBin, or a GPbs on a new handle) starts a new blind-rotate, and
   a non-bootstrap gate ends the run in progress. *)
Definition br_count_aux_def:
  br_count_aux prev [] = 0 /\
  br_count_aux prev (g::gs) =
    case g of
    | GPbs f a ob => (if prev = SOME a then 0 else 1) + br_count_aux (SOME a) gs
    | _ => (if is_boot g then 1 else 0) + br_count_aux NONE gs
End

Definition blind_rotate_count_def:
  blind_rotate_count prog = br_count_aux NONE prog
End

(* The run's decryption-failure bound: one per decryptable output times the per-output failure probability, a union bound over
   every output the run produces (each decryptable by the machine's owner). A multi-value PBS does not shrink it. *)
Definition run_fail_def:
  run_fail (p:nparams) prog = decryptable_count prog * p.pfail
End

(* The whole-plan check: the noise stays under the threshold throughout, the blind-rotate count is within the cost budget, and
   the decryptable-output count is within the failure budget. *)
Definition noise_plan_ok_def:
  noise_plan_ok p prog =
    (nplan_ok p [] prog /\ blind_rotate_count prog <= p.br_budget /\ decryptable_count prog <= p.out_budget)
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
   output decrypts correctly -- bounds the run's decryption-failure probability by out_budget * pfail (a union bound over every
   decryptable output, the out_budget being the static output count the loop bounds supply), and keeps the blind-rotate cost within
   br_budget. The two budgets are independent: a multi-value PBS lowers the blind-rotate count but not the output count. *)
Theorem noise_plan_sound:
  !p prog.
    noise_plan_ok p prog ==>
    EVERY (\x. x < p.thr) (nrun p [] prog) /\
    run_fail p prog <= p.out_budget * p.pfail /\
    blind_rotate_count prog <= p.br_budget
Proof
  rw [noise_plan_ok_def]
  >- (‘ninv p (nrun p [] prog)’ by
        (irule nrun_preserves_ninv \\ fs [ninv_def])
      \\ fs [ninv_def])
  >- (fs [run_fail_def, decryptable_count_def] \\ irule LESS_MONO_MULT \\ fs [])
  \\ fs []
QED
