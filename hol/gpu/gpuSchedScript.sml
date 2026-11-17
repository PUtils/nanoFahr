(* Schedule independence: for a dispatch that keeps the write rules, every interleaving of its threads' steps that respects the
   barriers ends with the same memory as the fixed order (docs/design/graphics.md).

   An interleaving is a list of thread numbers, each of which can step when its turn comes: it has not finished and is not held at a
   barrier. That is every order a GPU can run the threads in, at the granularity of one load, store or atomic. The proof is generic in
   what a thread is: it holds for any `next`, and so for every kernel. *)
Theory gpuSched
Ancestors
  gpuMachine list rich_list arithmetic combin
Libs
  wordsLib

(* ---- Interleavings ---- *)

(* sched is an interleaving from s: every thread in it can step when its turn comes. *)
Definition valid_def:
  valid next n gs s [] = T /\
  valid next n gs s (t :: sched) = (enabled next n gs s t /\ valid next n gs (tstep next t s) sched)
End

Definition exec_def:
  exec next s [] = s /\
  exec next s (t :: sched) = exec next (tstep next t s) sched
End

(* Nothing can step: every interleaving that cannot go on ends here. *)
Definition terminal_def:
  terminal next n gs s <=> !t. ~enabled next n gs s t
End

Definition reach_def:
  reach next n gs s0 s <=> ?sched. valid next n gs s0 sched /\ s = exec next s0 sched
End

(* ---- The write rules ---- *)

(* The word an action reads or updates, with the update's function. *)
Definition acc_def:
  acc (ARead a k) = SOME (a, NONE) /\
  acc (AUpdate a f x) = SOME (a, SOME f) /\
  acc _ = NONE
End

(* Two threads' next actions conflict if they touch the same word and are not both reads, or both updates that commute. Two stores of
   different values conflict; two atomic adds do not; an atomic min and an atomic max do. *)
Definition conflict_def:
  conflict x y <=>
    ?a p q. acc x = SOME (a, p) /\ acc y = SOME (a, q) /\
            ~(p = NONE /\ q = NONE) /\
            ~(?f g. p = SOME f /\ q = SOME g /\ f o g = g o f)
End

(* Race freedom, the rule the proof needs: in no state the dispatch can reach can two threads both step with conflicting actions.
   Threads of one workgroup on either side of a barrier are never both able to step, so this allows communication across a barrier. *)
Definition race_free_def:
  race_free next n gs s0 <=>
    !s t u. reach next n gs s0 s /\ t <> u /\ enabled next n gs s t /\ enabled next n gs s u ==>
            ~conflict (next (s.ls t)) (next (s.ls u))
End

Definition is_global_def:
  is_global (G h i) = T /\ is_global (S g i) = F
End

(* The design's rules, stronger than race freedom for buffer words. A buffer word one thread touches in any state of the dispatch is
   updated by no other thread in any state, unless both only update it and the updates commute; so no thread reads what another writes
   to a buffer, even across a barrier. A workgroup word is race free: threads communicate through it, across barriers. Buffers are kept
   to the stronger rule because a GPU's barrier orders only workgroup memory, which this interleaving model does not show. *)
Definition rules_hold_def:
  rules_hold next n gs s0 <=>
    (!s s' t u a p q.
       reach next n gs s0 s /\ reach next n gs s0 s' /\ t <> u /\ t < n /\ u < n /\ is_global a /\
       acc (next (s.ls t)) = SOME (a, p) /\ acc (next (s'.ls u)) = SOME (a, SOME q) ==>
       ?f. p = SOME f /\ f o q = q o f) /\
    (!s t u. reach next n gs s0 s /\ t <> u /\ enabled next n gs s t /\ enabled next n gs s u /\
             (?g i p. acc (next (s.ls t)) = SOME (S g i, p)) ==>
             ~conflict (next (s.ls t)) (next (s.ls u)))
End

Theorem rules_race_free:
  rules_hold next n gs s0 ==> race_free next n gs s0
Proof
  rw[rules_hold_def, race_free_def] >> strip_tac >>
  `t < n /\ u < n` by fs[enabled_def] >>
  fs[conflict_def] >> Cases_on `is_global a`
  >- (Cases_on `q`
      >- (Cases_on `p` >> fs[] >> last_x_assum (qspecl_then [`s`, `s`, `u`, `t`, `a`, `NONE`, `x`] mp_tac) >> simp[])
      >> last_x_assum (qspecl_then [`s`, `s`, `t`, `u`, `a`, `p`, `x`] mp_tac) >> simp[] >> metis_tac[]) >>
  `?g i. a = S g i` by (Cases_on `a` >> fs[is_global_def]) >>
  first_x_assum (qspecl_then [`s`, `t`, `u`] mp_tac) >> simp[conflict_def] >> metis_tac[]
QED

(* ---- Interleavings compose ---- *)

Theorem valid_append:
  !s l1 l2. valid next n gs s (l1 ++ l2) <=> valid next n gs s l1 /\ valid next n gs (exec next s l1) l2
Proof
  Induct_on `l1` >> rw[valid_def, exec_def] >> metis_tac[]
QED

Theorem exec_append:
  !s l1 l2. exec next s (l1 ++ l2) = exec next (exec next s l1) l2
Proof
  Induct_on `l1` >> rw[exec_def]
QED

Theorem reach_refl:
  reach next n gs s s
Proof
  rw[reach_def] >> qexists_tac `[]` >> rw[valid_def, exec_def]
QED

Theorem reach_step:
  reach next n gs s0 s /\ enabled next n gs s t ==> reach next n gs s0 (tstep next t s)
Proof
  rw[reach_def] >> qexists_tac `sched ++ [t]` >> rw[valid_append, exec_append, valid_def, exec_def]
QED

Theorem reach_trans:
  reach next n gs s0 s /\ reach next n gs s s' ==> reach next n gs s0 s'
Proof
  rw[reach_def] >> qexists_tac `sched ++ sched'` >> rw[valid_append, exec_append]
QED

(* ---- One thread's step never stops another's ---- *)

Theorem tstep_other:
  t <> u ==> (tstep next u s).ls t = s.ls t /\ (tstep next u s).nb t = s.nb t
Proof
  rw[tstep_def] >> Cases_on `next (s.ls u)` >> rw[combinTheory.APPLY_UPDATE_THM]
QED

Theorem tstep_nb_mono:
  s.nb v <= (tstep next u s).nb v
Proof
  rw[tstep_def] >> Cases_on `next (s.ls u)` >> rw[combinTheory.APPLY_UPDATE_THM]
QED

Theorem can_pass_persists:
  can_pass next n gs s t /\ enabled next n gs s u /\ t <> u ==> can_pass next n gs (tstep next u s) t
Proof
  rw[can_pass_def] >> rename1 `v DIV gs = t DIV gs` >>
  `(tstep next u s).nb t = s.nb t` by rw[tstep_other] >> simp[] >>
  Cases_on `v = u`
  >- (qpat_x_assum `v = u` SUBST_ALL_TAC >> first_x_assum (qspec_then `u` mp_tac) >> simp[] >> strip_tac
      >- fs[enabled_def]
      >- (`s.nb u <= (tstep next u s).nb u` by rw[tstep_nb_mono] >> simp[])
      >> Cases_on `next (s.ls u)` >> fs[is_bar_def] >> rw[tstep_def, combinTheory.APPLY_UPDATE_THM]) >>
  `(tstep next u s).ls v = s.ls v /\ (tstep next u s).nb v = s.nb v` by rw[tstep_other] >> simp[]
QED

Theorem enabled_persists:
  enabled next n gs s t /\ enabled next n gs s u /\ t <> u ==> enabled next n gs (tstep next u s) t
Proof
  strip_tac >> `(tstep next u s).ls t = s.ls t` by rw[tstep_other] >>
  `t < n` by fs[enabled_def] >> simp[enabled_def] >>
  Cases_on `next (s.ls t)` >> fs[enabled_def] >> irule can_pass_persists >> fs[enabled_def]
QED

(* ---- Steps that do not conflict commute ---- *)

Theorem acc_none_cases:
  acc x = NONE <=> (x = ADone \/ (?y. x = ALocal y) \/ (?y. x = ABar y))
Proof
  Cases_on `x` >> rw[acc_def]
QED

Theorem tstep_commute:
  t <> u /\ ~conflict (next (s.ls t)) (next (s.ls u)) ==>
  tstep next t (tstep next u s) = tstep next u (tstep next t s)
Proof
  rw[] >> `!s'. (tstep next u s').ls t = s'.ls t /\ (tstep next t s').ls u = s'.ls u` by rw[tstep_other] >>
  simp[tstep_def] >>
  Cases_on `next (s.ls t)` >> Cases_on `next (s.ls u)` >> fs[conflict_def, acc_def] >>
  simp[tstep_def, gpuMachineTheory.sys_component_equality] >>
  rw[FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw[] >> fs[FUN_EQ_THM] >> metis_tac[]
QED

(* ---- Every complete interleaving ends in the same state ---- *)

Theorem terminal_mem:
  !sched s. valid next n gs s sched /\ terminal next n gs (exec next s sched) /\ enabled next n gs s t ==> MEM t sched
Proof
  Induct >> rw[valid_def, exec_def] >- metis_tac[terminal_def] >>
  Cases_on `h = t` >> rw[] >> first_x_assum irule >> metis_tac[enabled_persists]
QED

(* A step of t later in an interleaving can be moved to its front. *)
Theorem move_to_front:
  !l1 s. race_free next n gs s0 /\ reach next n gs s0 s /\ enabled next n gs s t /\ ~MEM t l1 /\
         valid next n gs s (l1 ++ t :: l2) ==>
         valid next n gs (tstep next t s) (l1 ++ l2) /\
         exec next (tstep next t s) (l1 ++ l2) = exec next s (l1 ++ t :: l2)
Proof
  Induct >- rw[valid_def, exec_def] >>
  rpt gen_tac >> strip_tac >> fs[valid_def, exec_def] >>
  `enabled next n gs (tstep next h s) t` by metis_tac[enabled_persists] >>
  `reach next n gs s0 (tstep next h s)` by metis_tac[reach_step] >>
  first_x_assum (qspec_then `tstep next h s` mp_tac) >> simp[] >> strip_tac >>
  `tstep next t (tstep next h s) = tstep next h (tstep next t s)`
    by (irule tstep_commute >> fs[race_free_def] >> metis_tac[]) >>
  fs[] >> metis_tac[enabled_persists]
QED

Theorem complete_unique:
  !sched s sched'. race_free next n gs s0 /\ reach next n gs s0 s /\
    valid next n gs s sched /\ terminal next n gs (exec next s sched) /\
    valid next n gs s sched' /\ terminal next n gs (exec next s sched') ==>
    exec next s sched = exec next s sched'
Proof
  Induct
  >- (rw[valid_def, exec_def] >> Cases_on `sched'` >> fs[valid_def, exec_def, terminal_def] >> metis_tac[]) >>
  rw[valid_def, exec_def] >>
  `MEM h sched'` by metis_tac[terminal_mem] >>
  `?l1 l2. sched' = l1 ++ h :: l2 /\ ~MEM h l1`
    by (drule (iffLR MEM_SPLIT_APPEND_first) >> rw[] >> metis_tac[APPEND_ASSOC, APPEND]) >>
  rw[] >> drule_all move_to_front >> strip_tac >>
  `exec next s (l1 ++ h :: l2) = exec next (tstep next h s) (l1 ++ l2)` by fs[] >> fs[] >>
  first_x_assum irule >> simp[] >> metis_tac[reach_step]
QED

(* ---- The fixed order is an interleaving, and finishes ---- *)

Theorem first_from_some:
  !k i t. first_from P i k = SOME t ==> P t /\ i <= t /\ t < i + k
Proof
  Induct >> rw[first_from_def] >> res_tac >> fs[]
QED

Theorem first_from_none:
  !k i. first_from P i k = NONE ==> !t. i <= t /\ t < i + k ==> ~P t
Proof
  Induct >> rw[first_from_def] >> Cases_on `t = i` >> fs[] >>
  first_x_assum drule >> rw[]
QED

Theorem fixed_step_cases:
  (terminal next n gs s /\ fixed_step next n gs s = s) \/
  (?t. enabled next n gs s t /\ fixed_step next n gs s = tstep next t s)
Proof
  rw[fixed_step_def] >> Cases_on `first_from (enabled next n gs s) 0 n` >> simp[]
  >- (disj1_tac >> rw[terminal_def] >> drule first_from_none >> rw[] >>
      Cases_on `t < n` >> fs[enabled_def]) >>
  disj2_tac >> drule first_from_some >> rw[] >> metis_tac[]
QED

Theorem fixed_run_valid:
  !k s. ?sched. valid next n gs s sched /\ fixed_run next n gs k s = exec next s sched
Proof
  Induct >> rw[fixed_run_def, FUNPOW]
  >- (qexists_tac `[]` >> rw[valid_def, exec_def]) >>
  qspecl_then [`s`] strip_assume_tac (Q.GENL [`s`] fixed_step_cases) >> fs[fixed_run_def] >>
  first_x_assum (qspec_then `tstep next t s` strip_assume_tac) >>
  qexists_tac `t :: sched` >> rw[valid_def, exec_def]
QED

(* Ranks: every step of a thread lowers its rank, so the sum of the ranks bounds every interleaving. *)
Definition ranked_def:
  ranked next (rank : 'a -> num) <=>
    !x. (!y. next x = ALocal y ==> rank y < rank x) /\
        (!a k v. next x = ARead a k ==> rank (k v) < rank x) /\
        (!a f y. next x = AUpdate a f y ==> rank y < rank x) /\
        (!y. next x = ABar y ==> rank y < rank x)
End

Definition rank_sum_def:
  rank_sum (rank : 'a -> num) n s = SUM (GENLIST (\t. rank (s.ls t)) n)
End

Theorem sum_genlist_less:
  !n f g t. t < n /\ g t < f t /\ (!u. u <> t ==> g u = f u) ==> SUM (GENLIST g n) < SUM (GENLIST f n)
Proof
  Induct >> rw[GENLIST, SUM_SNOC] >> Cases_on `t = n` >> fs[]
  >- (`GENLIST g n = GENLIST f n` by (rw[GENLIST_FUN_EQ]) >> fs[]) >>
  `t < n` by fs[] >> first_x_assum drule_all >> rw[]
QED

Theorem rank_sum_step:
  ranked next rank /\ enabled next n gs s t ==> rank_sum rank n (tstep next t s) < rank_sum rank n s
Proof
  rw[rank_sum_def] >> irule sum_genlist_less >> fs[enabled_def] >> qexists_tac `t` >>
  simp[tstep_other] >> fs[ranked_def, tstep_def] >>
  Cases_on `next (s.ls t)` >> fs[combinTheory.APPLY_UPDATE_THM]
QED

Theorem valid_length:
  !sched s. ranked next rank /\ valid next n gs s sched ==>
            LENGTH sched + rank_sum rank n (exec next s sched) <= rank_sum rank n s
Proof
  Induct >> rw[valid_def, exec_def] >> first_x_assum drule_all >>
  `rank_sum rank n (tstep next h s) < rank_sum rank n s` by metis_tac[rank_sum_step] >> fs[]
QED

Theorem fixed_run_terminal:
  !k s. ranked next rank /\ rank_sum rank n s <= k ==> terminal next n gs (fixed_run next n gs k s)
Proof
  Induct >> rw[fixed_run_def, FUNPOW]
  >- (rw[terminal_def] >> CCONTR_TAC >> fs[] >> drule_all rank_sum_step >> fs[]) >>
  qspecl_then [`s`] strip_assume_tac (Q.GENL [`s`] fixed_step_cases) >> fs[]
  >- (`!j s. terminal next n gs s ==> FUNPOW (fixed_step next n gs) j s = s`
        by (Induct >> rw[FUNPOW] >> qspecl_then [`s'`] strip_assume_tac (Q.GENL [`s`] fixed_step_cases) >>
            fs[terminal_def] >> metis_tac[]) >> fs[]) >>
  fs[GSYM fixed_run_def] >> first_x_assum irule >> drule_all rank_sum_step >> fs[]
QED

(* ---- Nothing deadlocks ---- *)

(* A barrier waits only for threads that have not finished, so when nothing can step every thread has finished: the thread waiting at
   the earliest barrier of its workgroup could always pass it. *)
Theorem terminal_done:
  terminal next n gs s /\ t < n ==> next (s.ls t) = ADone
Proof
  rw[terminal_def] >> CCONTR_TAC >> fs[] >>
  `!u. u < n /\ next (s.ls u) <> ADone ==> is_bar (next (s.ls u))`
    by (rw[] >> first_x_assum (qspec_then `u` mp_tac) >> rw[enabled_def] >>
        Cases_on `next (s.ls u)` >> fs[is_bar_def]) >>
  `?u. u < n /\ u DIV gs = t DIV gs /\ next (s.ls u) <> ADone /\
       !v. v < n /\ v DIV gs = t DIV gs /\ next (s.ls v) <> ADone ==> s.nb u <= s.nb v`
    by (qspec_then `\k. ?u. u < n /\ u DIV gs = t DIV gs /\ next (s.ls u) <> ADone /\ s.nb u = k` mp_tac
          arithmeticTheory.WOP >> simp[] >> impl_tac >- metis_tac[] >> metis_tac[NOT_LESS_EQUAL]) >>
  `is_bar (next (s.ls u))` by metis_tac[] >>
  qpat_x_assum `!t. ~enabled _ _ _ _ _` (qspec_then `u` mp_tac) >> simp[enabled_def] >>
  Cases_on `next (s.ls u)` >> fs[is_bar_def] >> simp[can_pass_def] >> qx_gen_tac `v` >> strip_tac >>
  Cases_on `next (s.ls v) = ADone` >> simp[] >>
  `s.nb u <= s.nb v /\ is_bar (next (s.ls v))` by metis_tac[] >> fs[LESS_OR_EQ] >> metis_tac[]
QED

(* ---- Schedule independence ---- *)

(* For any threads whose steps are ranked, and any start that keeps the rules: the fixed order run for the rank_sum rank is an
   interleaving that ends with every thread finished; every interleaving is no longer than that; and every interleaving that cannot go
   on ends in exactly the fixed order's state, its memory included. *)
Theorem schedule_independence:
  ranked next rank /\ race_free next n gs s0 /\ rank_sum rank n s0 <= k ==>
  (!t. t < n ==> next ((fixed_run next n gs k s0).ls t) = ADone) /\
  (!sched. valid next n gs s0 sched ==> LENGTH sched <= rank_sum rank n s0) /\
  (!sched. valid next n gs s0 sched /\ terminal next n gs (exec next s0 sched) ==>
           exec next s0 sched = fixed_run next n gs k s0)
Proof
  strip_tac >> `terminal next n gs (fixed_run next n gs k s0)` by metis_tac[fixed_run_terminal] >>
  rpt conj_tac
  >- metis_tac[terminal_done]
  >- (rw[] >> drule_all valid_length >> fs[]) >>
  rw[] >> qspecl_then [`k`, `s0`] strip_assume_tac fixed_run_valid >> fs[] >>
  irule complete_unique >> qexistsl_tac [`gs`, `n`, `s0`] >> rw[reach_refl]
QED

(* An interleaving may also be read as any list of turns, a thread that cannot step letting its turn pass: each such list does what
   the interleaving of its effective turns does. *)
Definition sched_run_def:
  sched_run next n gs s [] = s /\
  sched_run next n gs s (t :: sched) =
    sched_run next n gs (if enabled next n gs s t then tstep next t s else s) sched
End

Theorem sched_run_valid:
  !sched s. ?sched'. valid next n gs s sched' /\ sched_run next n gs s sched = exec next s sched'
Proof
  Induct >> rw[sched_run_def]
  >- (qexists_tac `[]` >> rw[valid_def, exec_def]) >>
  first_x_assum (qspec_then `tstep next h s` strip_assume_tac) >>
  qexists_tac `h :: sched'` >> rw[valid_def, exec_def]
QED

(* The same theorem with turns: any list of turns after which every thread has finished leaves the fixed order's memory. *)
Theorem schedule_independence_turns:
  ranked next rank /\ race_free next n gs s0 /\ rank_sum rank n s0 <= k /\
  (!t. t < n ==> next ((sched_run next n gs s0 sched).ls t) = ADone) ==>
  (sched_run next n gs s0 sched).m = (fixed_run next n gs k s0).m
Proof
  rw[] >> qspecl_then [`sched`, `s0`] strip_assume_tac sched_run_valid >> fs[] >>
  `terminal next n gs (exec next s0 sched')` by (rw[terminal_def, enabled_def] >> Cases_on `t < n` >> fs[]) >>
  metis_tac[schedule_independence]
QED

(* ---- Kernels ---- *)

(* Every step of a kernel's thread lowers its rank, a load's whatever value it reads. *)
Theorem kstep_ranked:
  ranked (kstep env) (trank env)
Proof
  simp[ranked_def] >> gen_tac >> Cases_on `x.cont` >> simp[kstep_def] >>
  Cases_on `h` >> simp[]
  >- (Cases_on `s` >> simp[] >> rpt CASE_TAC >> rw[trank_def, setreg_def, frank_def, srank_def]) >>
  rw[trank_def, setreg_def, frank_def, srank_def] >> fs[gpuMachineTheory.thread_accfupds, frank_def] >>
  `n1 - n0 = (n1 - (n0 + 1)) + 1` by decide_tac >> pop_assum SUBST1_TAC >> simp[LEFT_ADD_DISTRIB]
QED

Theorem sum_genlist_const[local]:
  !n. SUM (GENLIST (\t. c) n) = n * (c:num)
Proof
  Induct >> rw[GENLIST, SUM_SNOC, MULT_CLAUSES]
QED

Theorem init_rank:
  rank_sum (trank env) n (init_sys k bufs) = n * srank env k.body
Proof
  rw[rank_sum_def, init_sys_def, init_thread_def, trank_def, frank_def, sum_genlist_const]
QED

(* The design's rules for one dispatch of a kernel: what rules_hold says, on every run of that dispatch. They are semantic, about the
   words threads touch, which can depend on the data; the loader checks the syntactic rule, kernel_ok, and a translator to the GPU has
   to prove this one before a GPU runs the kernel. *)
Definition dispatch_ok_def:
  dispatch_ok k bufs handles bounds ngroups gs <=>
    rules_hold (kstep (denv k bufs handles bounds ngroups gs)) (ngroups * gs) gs (init_sys k bufs)
End

(* Schedule independence for kernels. For a dispatch that keeps the rules: no interleaving is longer than the dispatch's fuel; the fixed
   order leaves every thread finished; and every interleaving that cannot go on, and every list of turns after which every thread has
   finished, leaves exactly the buffers the definition gives. *)
Theorem dispatch_schedule_independence:
  dispatch_ok k bufs handles bounds ngroups gs /\ env = denv k bufs handles bounds ngroups gs /\ n = ngroups * gs ==>
  (!sched. valid (kstep env) n gs (init_sys k bufs) sched ==> LENGTH sched <= dispatch_fuel env k) /\
  (!t. t < n ==> kstep env ((fixed_run (kstep env) n gs (dispatch_fuel env k) (init_sys k bufs)).ls t) = ADone) /\
  (!sched. valid (kstep env) n gs (init_sys k bufs) sched /\
           terminal (kstep env) n gs (exec (kstep env) (init_sys k bufs) sched) ==>
           write_back (exec (kstep env) (init_sys k bufs) sched).m bufs = dispatch k bufs handles bounds ngroups gs) /\
  (!sched. (!t. t < n ==> kstep env ((sched_run (kstep env) n gs (init_sys k bufs) sched).ls t) = ADone) ==>
           write_back (sched_run (kstep env) n gs (init_sys k bufs) sched).m bufs = dispatch k bufs handles bounds ngroups gs)
Proof
  rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  qabbrev_tac `env = denv k bufs handles bounds ngroups gs` >>
  `race_free (kstep env) (ngroups * gs) gs (init_sys k bufs)` by fs[dispatch_ok_def, rules_race_free] >>
  `ranked (kstep env) (trank env)` by rw[kstep_ranked] >>
  `rank_sum (trank env) (ngroups * gs) (init_sys k bufs) <= dispatch_fuel env k`
    by rw[init_rank, dispatch_fuel_def, Abbr `env`, denv_def] >>
  `dispatch k bufs handles bounds ngroups gs =
     write_back (fixed_run (kstep env) (ngroups * gs) gs (dispatch_fuel env k) (init_sys k bufs)).m bufs`
    by simp[dispatch_def, Abbr `env`] >> pop_assum SUBST1_TAC >>
  drule_all schedule_independence >> strip_tac >> rpt conj_tac
  >- metis_tac[LESS_EQ_TRANS]
  >- simp[]
  >- (rw[] >> metis_tac[]) >>
  rw[] >> AP_THM_TAC >> AP_TERM_TAC >> irule schedule_independence_turns >> fs[] >> metis_tac[]
QED
