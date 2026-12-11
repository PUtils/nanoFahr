(* Stage 8 of docs/design/homomorphic.md (SPEED), lever 3: multi-value PBS.

   A programmable bootstrap's expensive part is its blind-rotate. A multi-value PBS runs several lookup tables through ONE
   blind-rotate on the same input, producing several outputs at roughly one bootstrap's cost -- the lever that computes many
   digit-products (or many opcode results, for the universal machine) per bootstrap, against the 1772-PBS multiply cliff.

   Per the settled decision 7, this is a conservative extension of the scalar circuit with NO datatype change: a multi-value PBS
   of k tables on handle a is modelled as k consecutive GPbs gates reading a. Functional correctness is then immediate (each is
   an ordinary lookup), and the only genuinely new content is the noise/cost accounting, which the owner settled:

     - the COST metric is the blind-rotate count (fheNoise.blind_rotate_count): a multi-value PBS is ONE blind-rotate, because
       its k GPbs gates read the same handle consecutively (mvpbs_blind_rotate).
     - the FAILURE metric is the decryptable-output count (fheNoise.decryptable_count): a multi-value PBS is k outputs, one per
       table, each an independent IND-CPA-D opportunity for the machine's owner (mvpbs_decryptable). The run's failure bound
       (fheNoise.run_fail) sums over all of them, so multi-value PBS cuts cost but not the failure budget.

   Proved here:
     - mvpbs_run: running a multi-value PBS applies each table to the SAME input value, appending one handle per table -- the
       functional correctness. Each table sees FST (EL a env), undisturbed by the earlier outputs (they are appended past a).
     - mvpbs_decryptable / mvpbs_blind_rotate: the two counts, k and 1.
     - br_count_aux_le / blind_rotate_count_le: fusing blind-rotates never raises the count above the output count (cost <= outputs).
     - mvpbs_oblivious: the op-trace of a circuit with a multi-value PBS is a function of the public program only. *)

Theory fheMvpbs
Ancestors
  fheNoise fheHost fheCircuit words arithmetic list rich_list
Libs
  wordsLib

(* ---- A multi-value PBS as k lookups on one input handle ---- *)

Definition mvpbs_def:
  mvpbs a tbls obs = MAP2 (\f ob. GPbs f a ob) tbls obs
End

Theorem mvpbs_cons:
  !a f fs ob obs. mvpbs a (f::fs) (ob::obs) = GPbs f a ob :: mvpbs a fs obs
Proof
  rw [mvpbs_def]
QED

(* ---- Functional correctness: each table is applied to the same input value ---- *)

Theorem mvpbs_run:
  !tbls obs a inp env.
    LENGTH tbls = LENGTH obs /\ a < LENGTH env ==>
    run inp env (mvpbs a tbls obs) =
    env ++ MAP2 (\f ob. (f (FST (EL a env)), ob)) tbls obs
Proof
  Induct
  >- (Cases_on ‘obs’ \\ rw [mvpbs_def, fheCircuitTheory.run_def])
  \\ Cases_on ‘obs’
  \\ rw [mvpbs_cons, fheCircuitTheory.run_def, fheCircuitTheory.step_def,
         fheCircuitTheory.gate_val_def, fheCircuitTheory.gate_bound_def]
  \\ simp [rich_listTheory.EL_APPEND1]
QED

(* ---- The two counts: k decryptable outputs, one blind-rotate ---- *)

Theorem mvpbs_decryptable:
  !tbls obs a. LENGTH tbls = LENGTH obs ==> decryptable_count (mvpbs a tbls obs) = LENGTH tbls
Proof
  Induct
  >- (Cases_on ‘obs’
      \\ rw [mvpbs_def, fheNoiseTheory.decryptable_count_def, fheNoiseTheory.pbs_count_def])
  \\ Cases_on ‘obs’ \\ rw []
  \\ rw [mvpbs_cons, fheNoiseTheory.decryptable_count_def,
         fheNoiseTheory.pbs_count_cons, fheNoiseTheory.is_boot_def]
  \\ first_x_assum (qspecl_then [‘t’, ‘a’] mp_tac)
  \\ fs [fheNoiseTheory.decryptable_count_def]
QED

(* A multi-value PBS's k GPbs gates read the same handle, so after the first the blind-rotate in progress is never new. *)
Theorem br_count_aux_mvpbs_same:
  !tbls obs a. LENGTH tbls = LENGTH obs ==> br_count_aux (SOME a) (mvpbs a tbls obs) = 0
Proof
  Induct
  >- (Cases_on ‘obs’ \\ rw [mvpbs_def, fheNoiseTheory.br_count_aux_def])
  \\ Cases_on ‘obs’ \\ rw []
  \\ rw [mvpbs_cons, fheNoiseTheory.br_count_aux_def]
  \\ first_x_assum (qspecl_then [‘t’, ‘a’] mp_tac) \\ fs []
QED

Theorem mvpbs_blind_rotate:
  !tbls obs a f ob.
    LENGTH tbls = LENGTH obs ==> blind_rotate_count (mvpbs a (f::tbls) (ob::obs)) = 1
Proof
  rw [fheNoiseTheory.blind_rotate_count_def, mvpbs_cons, fheNoiseTheory.br_count_aux_def]
  \\ ‘br_count_aux (SOME a) (mvpbs a tbls obs) = 0’ by (irule br_count_aux_mvpbs_same \\ fs [])
  \\ fs []
QED

(* ---- Fusing blind-rotates never raises the count above the output count: cost <= outputs ---- *)

Theorem br_count_aux_le:
  !prog prev. br_count_aux prev prog <= pbs_count prog
Proof
  Induct
  >- rw [fheNoiseTheory.br_count_aux_def, fheNoiseTheory.pbs_count_def]
  \\ Cases_on ‘h’
  \\ rw [fheNoiseTheory.br_count_aux_def, fheNoiseTheory.pbs_count_cons, fheNoiseTheory.is_boot_def]
  \\ metis_tac [arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.LESS_EQ_ADD]
QED

Theorem blind_rotate_count_le:
  !prog. blind_rotate_count prog <= decryptable_count prog
Proof
  rw [fheNoiseTheory.blind_rotate_count_def, fheNoiseTheory.decryptable_count_def]
  \\ irule br_count_aux_le
QED

(* ---- Obliviousness preserved ---- *)

Theorem mvpbs_oblivious:
  !prog a tbls obs inp1 env1 inp2 env2.
    run_trace inp1 env1 (prog ++ mvpbs a tbls obs) =
    run_trace inp2 env2 (prog ++ mvpbs a tbls obs)
Proof
  rw [fheHostTheory.run_trace_const]
QED
