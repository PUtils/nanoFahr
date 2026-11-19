(* The schedule FahrGPU's interpreter runs, proved to be the definition's fixed order.

   The fixed order steps the lowest-numbered thread that can step, which as written means looking at every thread before every step.
   The interpreter does the same thing far more cheaply: workgroup by workgroup, it sweeps the workgroup's threads in order, and each
   thread passes the barrier it waits at, if any, and runs on its own until it waits at the next one or finishes. When every thread of
   the workgroup has finished, the next workgroup starts.

   groups_fixed proves this is exactly the fixed order, step for step, for any threads and any start whose threads all begin the same
   way at barriers; dispatch_sweep gives it for kernels. It holds for every dispatch, racy ones included, since the interpreter is what
   computes a kernel's result when nothing proves the kernel keeps the rules. *)
Theory gpuSweep
Ancestors
  gpuMachine gpuSched list rich_list arithmetic
Libs
  wordsLib

(* ---- The interpreter's schedule ---- *)

(* Run thread t alone until it waits at a barrier or finishes, for at most k steps. *)
Definition seg_def:
  seg next t 0 s = s /\
  seg next t (SUC k) s =
    case next (s.ls t) of
      ADone => s
    | ABar x => s
    | _ => seg next t k (tstep next t s)
End

(* A thread's turn in a sweep: pass the barrier it waits at, then run to the next one. *)
Definition visit_def:
  visit next k t s =
    case next (s.ls t) of
      ADone => s
    | ABar x => seg next t k (tstep next t s)
    | _ => seg next t k s
End

(* One sweep: threads t, t + 1, ..., t + j - 1, in order. *)
Definition sweep_def:
  sweep next k t 0 s = s /\
  sweep next k t (SUC j) s = sweep next k (t + 1) j (visit next k t s)
End

Definition group_done_def:
  group_done next gs g s <=> !j. j < gs ==> next (s.ls (g * gs + j)) = ADone
End

(* Sweep workgroup g until every thread of it has finished, for at most p sweeps. *)
Definition phases_def:
  phases next k gs g 0 s = s /\
  phases next k gs g (SUC p) s =
    if group_done next gs g s then s else phases next k gs g p (sweep next k (g * gs) gs s)
End

(* Workgroups g, g + 1, ..., g + m - 1, in order. *)
Definition groups_def:
  groups next k gs g 0 s = s /\
  groups next k gs g (SUC m) s = groups next k gs (g + 1) m (phases next k gs g k s)
End

(* ---- Paths of the fixed order ---- *)

(* A list of threads each of which is the one the fixed order steps. *)
Definition fpath_def:
  fpath next n gs s [] = T /\
  fpath next n gs s (t :: r) =
    (first_from (enabled next n gs s) 0 n = SOME t /\ fpath next n gs (tstep next t s) r)
End

Theorem fpath_append:
  !s l1 l2. fpath next n gs s (l1 ++ l2) <=> fpath next n gs s l1 /\ fpath next n gs (exec next s l1) l2
Proof
  Induct_on `l1` >> rw[fpath_def, exec_def] >> metis_tac[]
QED

Theorem fpath_funpow:
  !sched s. fpath next n gs s sched ==> exec next s sched = FUNPOW (fixed_step next n gs) (LENGTH sched) s
Proof
  Induct >> rw[fpath_def, exec_def, FUNPOW] >> rw[fixed_step_def]
QED

Theorem fpath_valid:
  !sched s. fpath next n gs s sched ==> valid next n gs s sched
Proof
  Induct >> rw[fpath_def, valid_def] >> drule first_from_some >> rw[]
QED

Theorem first_from_lowest:
  !k i. P t /\ i <= t /\ t < i + k /\ (!u. i <= u /\ u < t ==> ~P u) ==> first_from P i k = SOME t
Proof
  Induct >> rw[first_from_def]
  >- (CCONTR_TAC >> `i < t` by decide_tac >> metis_tac[LESS_EQ_REFL])
  >> (first_x_assum irule >> rw[] >> Cases_on `i = t` >> fs[])
QED

Theorem exec_other:
  !sched s. EVERY (\t. t <> u) sched ==> (exec next s sched).ls u = s.ls u /\ (exec next s sched).nb u = s.nb u
Proof
  Induct >> rw[exec_def] >> metis_tac[tstep_other]
QED

(* ---- Ranks ---- *)

Theorem rank_le_sum:
  !n t. t < n ==> rank (s.ls t) <= rank_sum rank n s
Proof
  Induct >> rw[rank_sum_def, GENLIST, SUM_SNOC] >> Cases_on `t = n` >> fs[] >>
  first_x_assum (qspec_then `t` mp_tac) >> rw[rank_sum_def]
QED

Theorem rank_zero:
  ranked next rank /\ rank x = 0 ==> next x = ADone
Proof
  rw[ranked_def] >> first_x_assum (qspec_then `x` mp_tac) >> Cases_on `next x` >> rw[] >> metis_tac[]
QED

Theorem fpath_rank:
  ranked next rank /\ fpath next n gs s sched ==>
  LENGTH sched + rank_sum rank n (exec next s sched) <= rank_sum rank n s
Proof
  metis_tac[fpath_valid, valid_length]
QED

(* ---- Workgroups ---- *)

Theorem in_group:
  0 < gs ==> (u DIV gs = g <=> g * gs <= u /\ u < g * gs + gs)
Proof
  strip_tac >> eq_tac
  >- (rw[] >> qspec_then `gs` mp_tac DIVISION >> simp[] >> disch_then (qspec_then `u` mp_tac) >> rw[] >>
      `u MOD gs < gs` by rw[MOD_LESS] >> decide_tac) >>
  rw[] >> irule DIV_UNIQUE >> qexists_tac `u - g * gs` >> decide_tac
QED

(* ---- The invariant of a sweep ----

   During a sweep of workgroup g, every earlier workgroup has finished. Threads of g not yet visited this sweep have finished or have
   passed q barriers, and all of them wait at a barrier or none do (b). Threads already visited have finished or wait at a barrier,
   having passed bq q b: one more than q if the sweep passed one. The thread being visited has passed bq q b too. *)
Definition bq_def:
  bq q b = if b then q + 1 else q : num
End

Definition arrived_def:
  arrived next s q b u <=> next (s.ls u) = ADone \/ (is_bar (next (s.ls u)) /\ s.nb u = bq q b)
End

Definition waiting_def:
  waiting next s q b u <=> next (s.ls u) = ADone \/ (s.nb u = q /\ (is_bar (next (s.ls u)) <=> b))
End

Definition sweep_inv_def:
  sweep_inv next n gs g c q b s <=>
    0 < gs /\ g * gs + gs <= n /\ g * gs <= c /\ c <= g * gs + gs /\
    (!u. u < g * gs ==> next (s.ls u) = ADone) /\
    (!u. g * gs <= u /\ u < c ==> arrived next s q b u) /\
    (!u. c <= u /\ u < g * gs + gs ==> waiting next s q b u)
End

Definition run_inv_def:
  run_inv next n gs g c q b s <=>
    0 < gs /\ g * gs + gs <= n /\ g * gs <= c /\ c < g * gs + gs /\
    (!u. u < g * gs ==> next (s.ls u) = ADone) /\
    (!u. g * gs <= u /\ u < c ==> arrived next s q b u) /\
    s.nb c = bq q b /\
    (!u. c < u /\ u < g * gs + gs ==> waiting next s q b u)
End

(* A visited thread waiting at its barrier cannot pass while c, of the same workgroup, has not reached it. *)
Theorem blocked:
  u < n /\ c < n /\ u DIV gs = c DIV gs /\ next (s.ls c) <> ADone /\
  is_bar (next (s.ls u)) /\ s.nb u = bq q b /\
  ((s.nb c = q /\ (is_bar (next (s.ls c)) <=> b)) \/ (s.nb c = bq q b /\ ~is_bar (next (s.ls c)))) ==>
  ~enabled next n gs s u
Proof
  Cases_on `b` >> rpt strip_tac >> fs[bq_def, enabled_def] >> Cases_on `next (s.ls u)` >> fs[is_bar_def] >>
  fs[can_pass_def] >> first_x_assum (qspec_then `c` mp_tac) >> simp[]
QED

Theorem done_not_enabled:
  next (s.ls u) = ADone ==> ~enabled next n gs s u
Proof
  rw[enabled_def]
QED

(* Under either invariant, no thread below c can step. *)
Theorem below_disabled:
  !gs g n c next s q b. 0 < gs /\ g * gs + gs <= n /\ g * gs <= c /\ c < g * gs + gs /\ next (s.ls c) <> ADone /\
  (!u. u < g * gs ==> next (s.ls u) = ADone) /\
  (!u. g * gs <= u /\ u < c ==> arrived next s q b u) /\
  ((s.nb c = q /\ (is_bar (next (s.ls c)) <=> b)) \/ (s.nb c = bq q b /\ ~is_bar (next (s.ls c)))) ==>
  !u. u < c ==> ~enabled next n gs s u
Proof
  rpt strip_tac >>
  (Cases_on `u < g * gs` >- metis_tac[done_not_enabled] >>
   `g * gs <= u /\ u < g * gs + gs` by fs[NOT_LESS] >>
   `arrived next s q b u` by metis_tac[] >> fs[arrived_def] >- metis_tac[done_not_enabled] >>
   `u DIV gs = g /\ c DIV gs = g` by simp[in_group] >>
   `u < n /\ c < n` by fs[] >> metis_tac[blocked])
QED

(* The thread a sweep visits can step, when it has not finished. *)
Theorem visited_enabled:
  sweep_inv next n gs g c q b s /\ c < g * gs + gs /\ next (s.ls c) <> ADone ==> enabled next n gs s c
Proof
  strip_tac >> fs[sweep_inv_def] >> `waiting next s q b c` by fs[] >> fs[waiting_def] >>
  simp[enabled_def] >> `c < n` by decide_tac >> simp[] >>
  Cases_on `next (s.ls c)` >> fs[is_bar_def] >> simp[can_pass_def] >> rpt strip_tac >>
  `c DIV gs = g` by simp[in_group] >> `u DIV gs = g` by fs[] >>
  `g * gs <= u /\ u < g * gs + gs` by (qpat_x_assum `u DIV gs = g` mp_tac >> simp[in_group]) >>
  Cases_on `u < c`
  >- (qpat_x_assum `!u. g * gs <= u /\ u < c ==> _` (qspec_then `u` mp_tac) >>
      simp[arrived_def, bq_def] >> strip_tac >> simp[]) >>
  qpat_x_assum `!u. c <= u /\ _ ==> _` (qspec_then `u` mp_tac) >> simp[] >> strip_tac >> simp[]
QED

Theorem visit_first:
  sweep_inv next n gs g c q b s /\ c < g * gs + gs /\ next (s.ls c) <> ADone ==>
  first_from (enabled next n gs s) 0 n = SOME c
Proof
  strip_tac >> irule first_from_lowest >> rpt conj_tac
  >- metis_tac[visited_enabled]
  >- (`waiting next s q b c` by fs[sweep_inv_def] >> fs[waiting_def] >> rpt strip_tac >> fs[] >>
      qspecl_then [`gs`, `g`, `n`, `c`, `next`, `s`, `q`, `b`] mp_tac below_disabled >> impl_tac
      >- fs[sweep_inv_def] >>
      disch_then (qspec_then `u` mp_tac) >> simp[])
  >- fs[sweep_inv_def]
  >> simp[]
QED

Theorem run_first:
  run_inv next n gs g c q b s /\ next (s.ls c) <> ADone /\ ~is_bar (next (s.ls c)) ==>
  first_from (enabled next n gs s) 0 n = SOME c
Proof
  strip_tac >> irule first_from_lowest >> rpt conj_tac
  >- (fs[run_inv_def] >> rw[enabled_def] >> Cases_on `next (s.ls c)` >> fs[is_bar_def] >> decide_tac)
  >- (rpt strip_tac >>
      qspecl_then [`gs`, `g`, `n`, `c`, `next`, `s`, `q`, `b`] mp_tac below_disabled >> impl_tac
      >- fs[run_inv_def] >>
      disch_then (qspec_then `u` mp_tac) >> simp[])
  >- fs[run_inv_def]
  >> simp[]
QED

(* ---- A thread on its own ---- *)

Theorem run_inv_tstep:
  run_inv next n gs g c q b s /\ ~is_bar (next (s.ls c)) ==> run_inv next n gs g c q b (tstep next c s)
Proof
  rw[run_inv_def, arrived_def, waiting_def] >>
  TRY (`u <> c` by decide_tac >> metis_tac[tstep_other]) >>
  rw[tstep_def] >> Cases_on `next (s.ls c)` >> fs[is_bar_def]
QED

Theorem seg_sim:
  !k s. run_inv next n gs g c q b s ==>
    ?sched. fpath next n gs s sched /\ seg next c k s = exec next s sched /\ EVERY (\t. t = c) sched /\
            run_inv next n gs g c q b (seg next c k s) /\
            (ranked next rank /\ rank (s.ls c) <= k ==>
             next ((seg next c k s).ls c) = ADone \/ is_bar (next ((seg next c k s).ls c)))
Proof
  Induct >> rpt strip_tac
  >- (qexists_tac `[]` >> rw[seg_def, fpath_def, exec_def] >> metis_tac[rank_zero]) >>
  Cases_on `next (s.ls c) = ADone \/ is_bar (next (s.ls c))`
  >- (qexists_tac `[]` >> fs[] >> rw[seg_def, fpath_def, exec_def] >> Cases_on `next (s.ls c)` >> fs[is_bar_def]) >>
  fs[] >>
  `seg next c (SUC k) s = seg next c k (tstep next c s)`
    by (rw[seg_def] >> Cases_on `next (s.ls c)` >> fs[is_bar_def]) >>
  `run_inv next n gs g c q b (tstep next c s)` by metis_tac[run_inv_tstep] >>
  first_x_assum drule >> strip_tac >> qexists_tac `c :: sched` >>
  rw[fpath_def, exec_def]
  >- metis_tac[run_first]
  >- metis_tac[] >>
  qsuff_tac `rank ((tstep next c s).ls c) <= k` >- metis_tac[] >>
  qpat_x_assum `ranked _ _` mp_tac >> simp[ranked_def] >> disch_then (qspec_then `s.ls c` mp_tac) >>
  rw[tstep_def] >> Cases_on `next (s.ls c)` >> fs[is_bar_def] >> rw[combinTheory.APPLY_UPDATE_THM] >>
  TRY (first_x_assum (qspec_then `s.m a` assume_tac)) >> decide_tac
QED

(* ---- A visit, a sweep, a workgroup ---- *)

(* Leaving a thread once it waits or has finished: it has arrived, and the sweep goes on to the next. *)
Theorem run_to_sweep:
  run_inv next n gs g c q b s /\ (next (s.ls c) = ADone \/ is_bar (next (s.ls c))) ==>
  sweep_inv next n gs g (c + 1) q b s
Proof
  rw[run_inv_def, sweep_inv_def] >> rpt strip_tac >> TRY decide_tac >>
  TRY (Cases_on `u = c` >- fs[arrived_def] >> `u < c` by decide_tac >> metis_tac[]) >>
  `c < u` by decide_tac >> metis_tac[]
QED

(* Starting a thread's turn: only its own state has changed, and it has passed bq q b. *)
Theorem sweep_to_run:
  sweep_inv next n gs g c q b s /\ c < g * gs + gs /\ (!u. u <> c ==> s'.ls u = s.ls u /\ s'.nb u = s.nb u) /\
  s'.nb c = bq q b ==> run_inv next n gs g c q b s'
Proof
  rw[sweep_inv_def, run_inv_def] >> `u <> c` by decide_tac >> res_tac >> fs[arrived_def, waiting_def]
QED

Theorem seg_end:
  run_inv next n gs g c q b s /\ ranked next rank /\ rank (s.ls c) <= k ==>
  ?sched. fpath next n gs s sched /\ seg next c k s = exec next s sched /\ EVERY (\t. t = c) sched /\
          sweep_inv next n gs g (c + 1) q b (seg next c k s) /\
          (next ((seg next c k s).ls c) = ADone \/ is_bar (next ((seg next c k s).ls c)))
Proof
  strip_tac >> qspecl_then [`k`, `s`] mp_tac seg_sim >> impl_tac >- fs[] >> strip_tac >>
  `next ((seg next c k s).ls c) = ADone \/ is_bar (next ((seg next c k s).ls c))` by metis_tac[] >>
  qexists_tac `sched` >> rpt conj_tac >> TRY (fs[] >> NO_TAC) >> irule run_to_sweep >> fs[]
QED

Theorem visit_sim:
  sweep_inv next n gs g c q b s /\ c < g * gs + gs /\ ranked next rank /\ rank (s.ls c) <= k ==>
  ?sched. fpath next n gs s sched /\ visit next k c s = exec next s sched /\ EVERY (\t. t = c) sched /\
          sweep_inv next n gs g (c + 1) q b (visit next k c s) /\
          (next (s.ls c) <> ADone ==> sched <> [])
Proof
  strip_tac >> `waiting next s q b c` by fs[sweep_inv_def] >>
  Cases_on `next (s.ls c) = ADone`
  >- (qexists_tac `[]` >> rw[visit_def, fpath_def, exec_def] >> fs[sweep_inv_def] >> rw[] >>
      Cases_on `u = c` >- fs[arrived_def] >> `u < c` by decide_tac >> metis_tac[]) >>
  `first_from (enabled next n gs s) 0 n = SOME c` by metis_tac[visit_first] >>
  Cases_on `is_bar (next (s.ls c))`
  >- (* It waits at a barrier: it passes it, then runs. *)
     (`b /\ s.nb c = q` by fs[waiting_def] >>
      `visit next k c s = seg next c k (tstep next c s)`
        by (rw[visit_def] >> Cases_on `next (s.ls c)` >> fs[is_bar_def]) >>
      `run_inv next n gs g c q b (tstep next c s)`
        by (irule sweep_to_run >> simp[] >> conj_tac
            >- (Cases_on `next (s.ls c)` >> fs[is_bar_def, tstep_def, combinTheory.APPLY_UPDATE_THM, bq_def]) >>
            qexists_tac `s` >> rw[] >> metis_tac[tstep_other]) >>
      `rank ((tstep next c s).ls c) <= k`
        by (qpat_x_assum `ranked _ _` mp_tac >> simp[ranked_def] >> disch_then (qspec_then `s.ls c` mp_tac) >>
            Cases_on `next (s.ls c)` >> fs[is_bar_def, tstep_def, combinTheory.APPLY_UPDATE_THM]) >>
      drule_all seg_end >> strip_tac >> qexists_tac `c :: sched` >> fs[fpath_def, exec_def] >> rfs[]) >>
  (* It does not: it runs. *)
  `~b /\ s.nb c = q` by fs[waiting_def] >>
  `visit next k c s = seg next c k s` by (rw[visit_def] >> Cases_on `next (s.ls c)` >> fs[is_bar_def]) >>
  `run_inv next n gs g c q b s` by (irule sweep_to_run >> fs[bq_def] >> qexists_tac `s` >> simp[]) >>
  drule_all seg_end >> strip_tac >> qexists_tac `sched` >> rfs[] >> rpt strip_tac >> fs[exec_def] >> rfs[]
QED

Theorem sweep_sim:
  !j c s. sweep_inv next n gs g c q b s /\ c + j = g * gs + gs /\ ranked next rank /\ rank_sum rank n s <= k ==>
    ?sched. fpath next n gs s sched /\ sweep next k c j s = exec next s sched /\
            EVERY (\t. g * gs <= t /\ t < g * gs + gs) sched /\
            sweep_inv next n gs g (g * gs + gs) q b (sweep next k c j s) /\
            ((?u. c <= u /\ u < g * gs + gs /\ next (s.ls u) <> ADone) ==> sched <> [])
Proof
  Induct >> rpt strip_tac
  >- (qexists_tac `[]` >> fs[sweep_def, fpath_def, exec_def] >> rw[] >> fs[] >>
      Cases_on `gs + g * gs <= u` >> fs[]) >>
  `c < g * gs + gs /\ g * gs <= c /\ g * gs + gs <= n` by fs[sweep_inv_def] >>
  `rank (s.ls c) <= k` by metis_tac[rank_le_sum, LESS_EQ_TRANS, LESS_LESS_EQ_TRANS] >>
  drule_all visit_sim >> strip_tac >>
  `rank_sum rank n (visit next k c s) <= k` by metis_tac[fpath_rank, LESS_EQ_TRANS, LESS_EQ_ADD, ADD_COMM] >>
  first_x_assum (qspecl_then [`c + 1`, `visit next k c s`] mp_tac) >> impl_tac >- fs[] >> strip_tac >>
  qpat_x_assum `visit _ _ _ _ = exec _ _ _` (assume_tac o GSYM) >>
  qexists_tac `sched ++ sched'` >> rw[sweep_def, fpath_append, exec_append, EVERY_APPEND] >> fs[] >>
  TRY (fs[EVERY_MEM] >> rw[] >> res_tac >> fs[] >> NO_TAC)
  >- metis_tac[] >>
  (* Progress: some thread from c on has not finished. If it is not c, the visit left it alone. *)
  `visit next k c s = s` by fs[exec_def] >> `u <> c` by (CCONTR_TAC >> fs[]) >>
  qpat_x_assum `(?u. _) ==> _` irule >> qexists_tac `u` >> fs[]
QED

Theorem sweep_restart:
  sweep_inv next n gs g (g * gs + gs) q b s ==> sweep_inv next n gs g (g * gs) (bq q b) T s
Proof
  rw[sweep_inv_def, arrived_def, waiting_def] >> res_tac >> fs[]
QED

Theorem phases_sim:
  !p q b s. sweep_inv next n gs g (g * gs) q b s /\ ranked next rank /\ rank_sum rank n s <= k /\ rank_sum rank n s <= p ==>
    ?sched. fpath next n gs s sched /\ phases next k gs g p s = exec next s sched /\
            EVERY (\t. g * gs <= t /\ t < g * gs + gs) sched /\
            group_done next gs g (phases next k gs g p s)
Proof
  Induct >> rpt strip_tac
  >- (qexists_tac `[]` >> rw[phases_def, fpath_def, exec_def, group_done_def] >>
      `j + g * gs < n` by fs[sweep_inv_def] >>
      `rank (s.ls (j + g * gs)) <= rank_sum rank n s` by metis_tac[rank_le_sum] >>
      `rank (s.ls (j + g * gs)) = 0` by decide_tac >> metis_tac[rank_zero]) >>
  Cases_on `group_done next gs g s` >- (qexists_tac `[]` >> rw[phases_def, fpath_def, exec_def]) >>
  `phases next k gs g (SUC p) s = phases next k gs g p (sweep next k (g * gs) gs s)` by rw[phases_def] >>
  pop_assum SUBST1_TAC >>
  qspecl_then [`gs`, `g * gs`, `s`] mp_tac sweep_sim >> simp[] >> strip_tac >>
  (* A sweep of a workgroup with a thread not finished takes a step, so lowers the ranks. *)
  `sched <> []` by (qpat_x_assum `(?u. _) ==> _` irule >> fs[group_done_def] >> qexists_tac `g * gs + j` >> fs[]) >>
  `LENGTH sched + rank_sum rank n (sweep next k (g * gs) gs s) <= rank_sum rank n s` by metis_tac[fpath_rank] >>
  `0 < LENGTH sched` by (Cases_on `sched` >> fs[]) >>
  `sweep_inv next n gs g (g * gs) (bq q b) T (sweep next k (g * gs) gs s)`
    by (irule sweep_restart >> `g * gs + gs = gs + g * gs` by decide_tac >> pop_assum SUBST1_TAC >>
        first_assum ACCEPT_TAC) >>
  first_x_assum (qspecl_then [`bq q b`, `T`, `sweep next k (g * gs) gs s`] mp_tac) >> impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >>
  strip_tac >> qexists_tac `sched ++ sched'` >> rw[fpath_append, exec_append, EVERY_APPEND] >> rfs[]
QED

(* Every thread starts with no barrier passed, and either all of them wait at a barrier at the start or none does. *)
Definition uniform_start_def:
  uniform_start next n s0 <=>
    (!t. s0.nb t = 0) /\ (!u v. u < n /\ v < n ==> (is_bar (next (s0.ls u)) <=> is_bar (next (s0.ls v))))
End

Theorem groups_sim:
  !m g s. 0 < gs /\ g + m = ng /\ ng * gs <= n /\ uniform_start next n s0 /\ ranked next rank /\ rank_sum rank n s <= k /\
          (!u. u < g * gs ==> next (s.ls u) = ADone) /\
          (!u. g * gs <= u ==> s.ls u = s0.ls u /\ s.nb u = s0.nb u) ==>
    ?sched. fpath next n gs s sched /\ groups next k gs g m s = exec next s sched /\
            !u. u < ng * gs ==> next ((groups next k gs g m s).ls u) = ADone
Proof
  Induct >> rpt strip_tac >- (qexists_tac `[]` >> rw[groups_def, fpath_def, exec_def] >> rfs[]) >>
  `g * gs + gs <= n` by (`g * gs + gs = (g + 1) * gs` by simp[RIGHT_ADD_DISTRIB] >> pop_assum SUBST1_TAC >>
                         irule LESS_EQ_TRANS >> qexists_tac `ng * gs` >> fs[]) >>
  (* Workgroup g starts as the dispatch did, so its sweeps begin uniformly. *)
  `sweep_inv next n gs g (g * gs) 0 (is_bar (next (s0.ls (g * gs)))) s`
    by (simp[sweep_inv_def, waiting_def] >> rpt strip_tac >>
        `u < n /\ g * gs < n` by decide_tac >> fs[uniform_start_def] >> metis_tac[]) >>
  qspecl_then [`k`, `0`, `is_bar (next (s0.ls (g * gs)))`, `s`] mp_tac phases_sim >> impl_tac >- fs[] >> strip_tac >>
  qabbrev_tac `s1 = phases next k gs g k s` >>
  (* Its sweeps step only its own threads, so later workgroups are still as the dispatch started them. *)
  `!u. g * gs + gs <= u ==> s1.ls u = s.ls u /\ s1.nb u = s.nb u`
    by (rpt gen_tac >> strip_tac >>
        `EVERY (\t. t <> u) sched` by (fs[EVERY_MEM] >> CCONTR_TAC >> fs[] >> res_tac >> decide_tac) >>
        metis_tac[exec_other]) >>
  `rank_sum rank n s1 <= k` by metis_tac[fpath_rank, LESS_EQ_TRANS, LESS_EQ_ADD, ADD_COMM] >>
  first_x_assum (qspecl_then [`g + 1`, `s1`] mp_tac) >> impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- decide_tac
      >- (rw[RIGHT_ADD_DISTRIB] >> Cases_on `u < g * gs`
          >- (`EVERY (\t. t <> u) sched` by (fs[EVERY_MEM] >> CCONTR_TAC >> fs[] >> res_tac >> decide_tac) >>
              metis_tac[exec_other]) >>
          qpat_x_assum `group_done _ _ _ _` mp_tac >> rw[group_done_def] >>
          first_x_assum (qspec_then `u - g * gs` mp_tac) >> simp[]) >>
      rw[RIGHT_ADD_DISTRIB] >> metis_tac[]) >>
  strip_tac >> qexists_tac `sched ++ sched'` >> rw[groups_def, fpath_append, exec_append] >> rfs[]
QED

Theorem funpow_terminal:
  !j s. terminal next n gs s ==> FUNPOW (fixed_step next n gs) j s = s
Proof
  Induct >> rw[FUNPOW] >> qspecl_then [`s`] strip_assume_tac (Q.GENL [`s`] fixed_step_cases) >>
  fs[terminal_def] >> metis_tac[]
QED

(* ---- The interpreter's schedule is the fixed order ---- *)

(* For threads whose steps are ranked and which start uniformly: sweeping workgroup by workgroup, with enough fuel for the ranks, ends in
   exactly the state the fixed order does, memory and every thread included. *)
Theorem groups_fixed:
  ranked next rank /\ 0 < gs /\ n = ng * gs /\ uniform_start next n s0 /\ rank_sum rank n s0 <= k ==>
  groups next k gs 0 ng s0 = fixed_run next n gs k s0
Proof
  strip_tac >> qpat_x_assum `n = _` (assume_tac o SYM) >>
  qspecl_then [`ng`, `0`, `s0`] mp_tac groups_sim >> impl_tac >- fs[] >> strip_tac >> fs[] >>
  (* The sweep ends with every thread finished, so nothing can step, and so does the fixed order. *)
  `terminal next n gs (groups next k gs 0 ng s0)`
    by (simp[terminal_def] >> gen_tac >> Cases_on `t < n` >- metis_tac[done_not_enabled] >> fs[enabled_def]) >>
  `terminal next n gs (fixed_run next n gs k s0)` by metis_tac[fixed_run_terminal] >>
  (* The sweep is the fixed order run for some number of steps; from a terminal state more steps change nothing. *)
  drule fpath_funpow >> strip_tac >>
  qpat_x_assum `groups _ _ _ _ _ _ = exec _ _ _` SUBST_ALL_TAC >>
  qpat_x_assum `exec _ _ _ = _` SUBST_ALL_TAC >>
  RULE_ASSUM_TAC (REWRITE_RULE [fixed_run_def]) >> REWRITE_TAC [fixed_run_def] >>
  Cases_on `LENGTH sched <= k`
  >- (`k = (k - LENGTH sched) + LENGTH sched` by decide_tac >> pop_assum SUBST1_TAC >>
      REWRITE_TAC [FUNPOW_ADD] >> metis_tac[funpow_terminal]) >>
  `LENGTH sched = (LENGTH sched - k) + k` by decide_tac >> pop_assum SUBST1_TAC >>
  REWRITE_TAC [FUNPOW_ADD] >> metis_tac[funpow_terminal]
QED

Theorem groups_zero:
  !m g s. groups next k 0 g m s = s
Proof
  Induct >> rw[groups_def] >> Cases_on `k` >> rw[phases_def, group_done_def]
QED

Theorem fixed_run_zero:
  !j s. fixed_run next 0 gs j s = s
Proof
  Induct >> fs[fixed_run_def, FUNPOW, fixed_step_def, first_from_def]
QED

(* ---- For kernels ---- *)

Theorem is_bar_kstep:
  is_bar (kstep env th) <=> ?c. th.cont = Run Barrier :: c
Proof
  rw[kstep_def] >> Cases_on `th.cont` >> fs[is_bar_def] >> Cases_on `h` >> fs[is_bar_def]
  >- (Cases_on `s` >> fs[is_bar_def] >> rpt CASE_TAC >> fs[is_bar_def]) >>
  rw[is_bar_def]
QED

(* The interpreter's schedule computes every dispatch: workgroup by workgroup, each swept until it finishes. *)
Theorem dispatch_sweep:
  env = denv k bufs handles bounds ngroups gs ==>
  dispatch k bufs handles bounds ngroups gs =
    write_back (groups (kstep env) (dispatch_fuel env k) gs 0 ngroups (init_sys k bufs)).m bufs
Proof
  rw[dispatch_def] >> Cases_on `gs = 0` >- rw[groups_zero, fixed_run_zero] >>
  qabbrev_tac `env = denv k bufs handles bounds ngroups gs` >>
  `groups (kstep env) (dispatch_fuel env k) gs 0 ngroups (init_sys k bufs) =
   fixed_run (kstep env) (gs * ngroups) gs (dispatch_fuel env k) (init_sys k bufs)`
    by (irule groups_fixed >> rpt conj_tac
        >- decide_tac
        >- simp[]
        >- (qexists_tac `trank env` >> simp[kstep_ranked, init_rank] >>
            simp[dispatch_fuel_def, Abbr `env`, denv_def]) >>
        simp[uniform_start_def, init_sys_def, init_thread_def, is_bar_kstep]) >>
  simp[]
QED
