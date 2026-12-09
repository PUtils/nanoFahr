(* Targets in step with stutters (docs/design/graphics.md, "Backends"): a language whose code is not the IR's tree, construct for
   construct, but takes the IR's memory steps one for one, with any number of its own local steps around them, and lets the IR take
   any number of local steps before each. SPIR-V's control-flow graph is such a target. Like gpuIso, but the target's local steps are
   stutters and the middle's local steps are run as needed. *)
Theory gpuSiso
Ancestors
  gpuMachine gpuSched gpuBackend gpuIso relation combin
Libs
  wordsLib

Overload mloc = ``\(next : 'a -> 'a act) x y. RTC (\x y. next x = ALocal y) x y``

(* tn takes mn's reads, updates and barriers one for one; its local steps are stutters, and mn runs local steps before each. *)
Definition siso_def:
  siso mn tn (Q : num -> 't -> 'm -> bool) <=>
    !t a c. Q t a c ==>
      (!a'. tn a = ALocal a' ==> Q t a' c) /\
      (tn a = ADone ==> ?c1. mloc mn c c1 /\ mn c1 = ADone /\ Q t a c1) /\
      (!l k. tn a = ARead l k ==> ?c1 k'. mloc mn c c1 /\ mn c1 = ARead l k' /\ !v. Q t (k v) (k' v)) /\
      (!l f a'. tn a = AUpdate l f a' ==> ?c1 c'. mloc mn c c1 /\ mn c1 = AUpdate l f c' /\ Q t a' c') /\
      (!a'. tn a = ABar a' ==> ?c1 c'. mloc mn c c1 /\ mn c1 = ABar c' /\ Q t a' c')
End

val sim_at = qpat_assum `sim sn mn R` (fn th => mp_tac (Q.SPECL [`t`, `c1`, `b`] (REWRITE_RULE [sim_def] th)));
val rc1 = qpat_assum `!t x y b. _` (fn th => qpat_assum `mloc mn c c1` (fn m => qpat_assum `R t c b` (fn r =>
            assume_tac (MATCH_MP th (CONJ m r)))));

Theorem sim_siso:
  sim sn mn R /\ siso mn tn Q ==> sim sn tn (\t a b. ?c. Q t a c /\ R t c b)
Proof
  rw[] >> drule sim_local >> strip_tac >> simp[sim_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `siso _ _ _` (fn th => mp_tac (Q.SPECL [`t`, `a`, `c`] (REWRITE_RULE [siso_def] th))) >>
  asm_rewrite_tac[] >> strip_tac >>
  `settled sn b` by (qpat_assum `sim sn mn R` (fn th => mp_tac (Q.SPECL [`t`, `c`, `b`] (REWRITE_RULE [sim_def] th))) >> simp[]) >>
  asm_rewrite_tac[] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (qpat_x_assum `tn a = ADone ==> _` drule >> strip_tac >> rc1 >> sim_at >> asm_rewrite_tac[] >> simp[])
  >- (qexists_tac `c` >> simp[])
  >- (qpat_x_assum `!l k. tn a = ARead l k ==> _` drule >> strip_tac >> rc1 >> sim_at >> asm_rewrite_tac[] >> strip_tac >>
      qpat_x_assum `!l' k. ARead _ _ = ARead l' k ==> _` (qspecl_then [`l`, `k'`] mp_tac) >> simp[] >> strip_tac >>
      qexists_tac `k''` >> rw[] >> first_x_assum (qspec_then `v` strip_assume_tac) >> qexists_tac `b'` >> simp[] >> metis_tac[])
  >- (qpat_x_assum `!l f a'. tn a = AUpdate l f a' ==> _` drule >> strip_tac >> rc1 >> sim_at >> asm_rewrite_tac[] >> strip_tac >>
      qpat_x_assum `!l' f' a''. AUpdate _ _ _ = AUpdate _ _ _ ==> _` (qspecl_then [`l`, `f`, `c'`] mp_tac) >> simp[] >>
      strip_tac >> metis_tac[])
  >> qpat_x_assum `!a'. tn a = ABar a' ==> _` drule >> strip_tac >> rc1 >> sim_at >> asm_rewrite_tac[] >> strip_tac >>
  qpat_x_assum `!a''. ABar _ = ABar _ ==> _` (qspec_then `c'` mp_tac) >> simp[] >> strip_tac >> metis_tac[]
QED

(* In a run, a thread of the middle is kept up with its target thread: when the target's next step is not local, the middle's is
   the same step. *)
Definition sjoin_def:
  sjoin mn tn Q t a c <=>
    (?a'. tn a = ALocal a' /\ Q t a c) \/
    (tn a = ADone /\ mn c = ADone /\ Q t a c) \/
    (?l k k'. tn a = ARead l k /\ mn c = ARead l k' /\ !v. Q t (k v) (k' v)) \/
    (?l f a' c'. tn a = AUpdate l f a' /\ mn c = AUpdate l f c' /\ Q t a' c') \/
    (?a' c'. tn a = ABar a' /\ mn c = ABar c' /\ Q t a' c')
End

Theorem siso_join:
  siso mn tn Q /\ Q t a c ==> ?c1. mloc mn c c1 /\ sjoin mn tn Q t a c1
Proof
  rw[siso_def] >> first_x_assum drule >> strip_tac >> Cases_on `tn a` >> fs[sjoin_def]
  >- metis_tac[]
  >- (qexists_tac `c` >> simp[RTC_REFL])
  >- metis_tac[]
  >- metis_tac[]
  >> metis_tac[]
QED

(* Threads joined: the same barrier and done status. *)
Theorem sjoin_status:
  sjoin mn tn Q t a c ==>
  (tn a = ADone ==> mn c = ADone) /\ (is_bar (tn a) ==> is_bar (mn c)) /\
  ((!x. tn a <> ALocal x) ==> (mn c = ADone <=> tn a = ADone) /\ (is_bar (mn c) <=> is_bar (tn a)))
Proof
  rw[sjoin_def] >> gvs[is_bar_def]
QED

(* Moving one middle thread along its local steps is a valid run of the middle. *)
Theorem sjoin_catch_up:
  mloc mn c c1 /\ sa.ls t = c /\ t < n ==>
  ?l. valid mn n gs sa l /\ exec mn sa l = sa with ls := (t =+ c1) sa.ls
Proof
  rw[] >> drule local_run >> simp[]
QED

Definition sjrel_def:
  sjrel mn tn Q n (ta : 't sys) (sa : 'm sys) <=>
    (!t. t < n ==> sjoin mn tn Q t (ta.ls t) (sa.ls t)) /\ ta.nb = sa.nb /\ ta.m = sa.m
End

Theorem sjrel_can_pass:
  sjrel mn tn Q n ta sa /\ can_pass tn n gs ta t ==> can_pass mn n gs sa t
Proof
  rw[sjrel_def, can_pass_def] >>
  `sjoin mn tn Q u (ta.ls u) (sa.ls u)` by fs[] >> drule sjoin_status >> strip_tac >>
  qpat_x_assum `!u. u < n /\ _ ==> _` (qspec_then `u` mp_tac) >> simp[] >> rw[] >> fs[]
QED

(* One step of the target, matched by a run of the middle. *)
Theorem siso_step:
  siso mn tn Q /\ sjrel mn tn Q n ta sa /\ enabled tn n gs ta t ==>
  ?l. valid mn n gs sa l /\ sjrel mn tn Q n (tstep tn t ta) (exec mn sa l)
Proof
  rpt strip_tac >>
  `t < n` by fs[enabled_def] >>
  `sjoin mn tn Q t (ta.ls t) (sa.ls t)` by fs[sjrel_def] >>
  (* the matched step of the middle, if any, then catching up to the target thread's new state *)
  `?l0 c. valid mn n gs sa l0 /\ (exec mn sa l0).ls = (t =+ c) sa.ls /\ Q t ((tstep tn t ta).ls t) c /\
          (exec mn sa l0).nb = (tstep tn t ta).nb /\ (exec mn sa l0).m = (tstep tn t ta).m`
    by (qpat_x_assum `sjoin _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [sjoin_def])
        >- (qexistsl_tac [`[]`, `sa.ls t`] >> simp[valid_def, exec_def, tstep_def, APPLY_UPDATE_ID] >>
            fs[sjrel_def] >> qpat_x_assum `siso _ _ _` (fn th => mp_tac (REWRITE_RULE [siso_def] th)) >>
            disch_then drule >> simp[])
        >- fs[enabled_def]
        >- (qexistsl_tac [`[t]`, `k' (sa.m l)`] >> fs[valid_def, exec_def, tstep_def, enabled_def, sjrel_def] >>
            simp[APPLY_UPDATE_THM])
        >- (qexistsl_tac [`[t]`, `c'`] >> fs[valid_def, exec_def, tstep_def, enabled_def, sjrel_def] >>
            simp[APPLY_UPDATE_THM])
        >> qexistsl_tac [`[t]`, `c'`] >> fs[valid_def, exec_def, tstep_def, sjrel_def] >> simp[APPLY_UPDATE_THM] >>
        qpat_x_assum `enabled _ _ _ _ _` mp_tac >> simp[enabled_def] >> strip_tac >>
        irule sjrel_can_pass >> simp[sjrel_def] >> metis_tac[]) >>
  `?c1. mloc mn c c1 /\ sjoin mn tn Q t ((tstep tn t ta).ls t) c1` by (irule siso_join >> simp[]) >>
  `?l1. valid mn n gs (exec mn sa l0) l1 /\
        exec mn (exec mn sa l0) l1 = (exec mn sa l0) with ls := (t =+ c1) (exec mn sa l0).ls`
    by (irule sjoin_catch_up >> simp[APPLY_UPDATE_THM]) >>
  qexists_tac `l0 ++ l1` >> simp[valid_append, exec_append] >>
  fs[sjrel_def, APPLY_UPDATE_THM] >> rw[]
  >- first_assum ACCEPT_TAC >>
  `(tstep tn t ta).ls t' = ta.ls t'` by (simp[tstep_def] >> CASE_TAC >> simp[APPLY_UPDATE_THM]) >> simp[]
QED

Theorem siso_runs:
  !sched ta sa.
    siso mn tn Q /\ sjrel mn tn Q n ta sa /\ valid tn n gs ta sched ==>
    ?l. valid mn n gs sa l /\ sjrel mn tn Q n (exec tn ta sched) (exec mn sa l)
Proof
  Induct >- (rw[valid_def, exec_def] >> qexists_tac `[]` >> simp[valid_def, exec_def]) >>
  rw[valid_def, exec_def] >> drule_all siso_step >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `l ++ l'` >> simp[valid_append, exec_append]
QED

(* Moving the first n middle threads along their local steps, each to its own state. *)
Theorem catch_up_all:
  !m sa. m <= n /\ (!t. t < m ==> mloc mn (sa.ls t) (f t)) ==>
         ?l. valid mn n gs sa l /\ exec mn sa l = sa with ls := (\t. if t < m then f t else sa.ls t)
Proof
  Induct
  >- (rw[] >> qexists_tac `[]` >> simp[valid_def, exec_def, sys_component_equality] >> simp[FUN_EQ_THM]) >>
  rw[] >> first_x_assum (qspec_then `sa` mp_tac) >> simp[] >> strip_tac >>
  `?l1. valid mn n gs (exec mn sa l) l1 /\
        exec mn (exec mn sa l) l1 = (exec mn sa l) with ls := (m =+ f m) (exec mn sa l).ls`
    by (irule sjoin_catch_up >> simp[]) >>
  qexists_tac `l ++ l1` >> simp[valid_append, exec_append] >>
  simp[sys_component_equality, FUN_EQ_THM, APPLY_UPDATE_THM] >> rw[] >> fs[]
QED

(* Related starting states can be joined first. *)
Theorem siso_start:
  siso mn tn Q /\ (!t. t < n ==> Q t (ta.ls t) (sa.ls t)) /\ ta.nb = sa.nb /\ ta.m = sa.m ==>
  ?l. valid mn n gs sa l /\ sjrel mn tn Q n ta (exec mn sa l)
Proof
  rw[] >>
  `?f. !t. t < n ==> mloc mn (sa.ls t) (f t) /\ sjoin mn tn Q t (ta.ls t) (f t)`
    by (simp[GSYM SKOLEM_THM] >> rw[] >> Cases_on `t < n` >> simp[] >> irule siso_join >> simp[]) >>
  `?l. valid mn n gs sa l /\ exec mn sa l = sa with ls := (\t. if t < n then f t else sa.ls t)`
    by (irule catch_up_all >> simp[]) >>
  qexists_tac `l` >> fs[sjrel_def]
QED

Theorem siso_terminal:
  sjrel mn tn Q n ta sa /\ terminal tn n gs ta ==> terminal mn n gs sa
Proof
  rw[terminal_def] >> strip_tac >> `t < n` by fs[enabled_def] >>
  `!u. u < n ==> (!x. tn (ta.ls u) <> ALocal x) /\
                 (mn (sa.ls u) = ADone <=> tn (ta.ls u) = ADone) /\ (is_bar (mn (sa.ls u)) <=> is_bar (tn (ta.ls u)))`
    by (gen_tac >> strip_tac >> `sjoin mn tn Q u (ta.ls u) (sa.ls u)` by fs[sjrel_def] >>
        qpat_assum `!x. ~enabled tn n gs ta x` (qspec_then `u` assume_tac) >>
        Cases_on `tn (ta.ls u)` >> fs[enabled_def] >> fs[sjoin_def, is_bar_def]) >>
  qpat_x_assum `enabled mn n gs sa t` mp_tac >>
  qpat_assum `!u. u < n ==> _` (qspec_then `t` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  simp[enabled_def] >> Cases_on `tn (ta.ls t)` >> Cases_on `mn (sa.ls t)` >> gvs[is_bar_def] >>
  qpat_x_assum `!x. ~enabled tn n gs ta x` (qspec_then `t` mp_tac) >> simp[enabled_def, can_pass_def] >> rw[] >>
  qexists_tac `u` >> qpat_x_assum `sjrel _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [sjrel_def]) >> gvs[] >>
  qpat_x_assum `!u. u < n ==> _` (qspec_then `u` mp_tac) >> simp[]
QED

(* ---- A siso from a relation at boundaries ----

   B relates the target and the middle only at chosen points; between them the target runs its own local steps, which are
   deterministic, so a target thread on its way to a related point is related too. *)
Definition qof_def:
  qof mn tn B (t : num) a c <=> ?a1 c1. mloc tn a a1 /\ mloc mn c c1 /\ B t a1 c1
End

Theorem mloc_first:
  mloc tn a a1 /\ tn a = ALocal a' /\ a <> a1 ==> mloc tn a' a1
Proof
  simp[Once RTC_CASES1] >> rw[] >> fs[]
QED

Theorem mloc_settled:
  mloc tn a a1 /\ (!x. tn a <> ALocal x) ==> a1 = a
Proof
  simp[Once RTC_CASES1] >> rw[] >> fs[]
QED

Theorem siso_intro:
  (!t a c. B t a c ==>
     (!a'. tn a = ALocal a' ==> ?a2 c2. mloc tn a' a2 /\ mloc mn c c2 /\ B t a2 c2) /\
     (tn a = ADone ==> ?c1. mloc mn c c1 /\ mn c1 = ADone /\ B t a c1) /\
     (!l k. tn a = ARead l k ==> ?c1 k'. mloc mn c c1 /\ mn c1 = ARead l k' /\ !v. qof mn tn B t (k v) (k' v)) /\
     (!l f a'. tn a = AUpdate l f a' ==> ?c1 c'. mloc mn c c1 /\ mn c1 = AUpdate l f c' /\ qof mn tn B t a' c') /\
     (!a'. tn a = ABar a' ==> ?c1 c'. mloc mn c c1 /\ mn c1 = ABar c' /\ qof mn tn B t a' c')) ==>
  siso mn tn (qof mn tn B)
Proof
  strip_tac >> simp[siso_def, qof_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `?x. tn a = ALocal x`
  >- (fs[] >> rw[] >> Cases_on `a = a1`
      >- (gvs[] >> first_x_assum drule >> strip_tac >> first_x_assum drule >> strip_tac >>
          qexistsl_tac [`a2`, `c2`] >> simp[] >> metis_tac[RTC_TRANS])
      >> qexistsl_tac [`a1`, `c1`] >> simp[] >> irule mloc_first >> simp[] >> metis_tac[]) >>
  `a1 = a` by (irule mloc_settled >> qexists_tac `tn` >> fs[]) >> gvs[] >>
  first_x_assum drule >> strip_tac >> rpt conj_tac >> rpt gen_tac >> strip_tac >> fs[]
  >- (qexists_tac `c1'` >> conj_tac >- metis_tac[RTC_TRANS] >> simp[] >> qexistsl_tac [`a`, `c1'`] >> simp[RTC_REFL])
  >- (fs[qof_def] >> qexistsl_tac [`c1'`, `k'`] >> simp[] >> metis_tac[RTC_TRANS])
  >- (fs[qof_def] >> qexistsl_tac [`c1'`, `c'`] >> simp[] >> metis_tac[RTC_TRANS])
  >> fs[qof_def] >> qexistsl_tac [`c1'`, `c'`] >> simp[] >> metis_tac[RTC_TRANS]
QED
