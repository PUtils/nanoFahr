(* The backend standard: what every GPU backend proves, and the one lemma that turns a thread-by-thread proof into it
   (docs/design/graphics.md, "Backends").

   A backend's target is a thread model in FahrGPU's own execution model: a type of thread state and a `next` saying what a thread
   does next, run as interleavings with the same barriers and the same memory of buffer and workgroup words. The lowered IR is one,
   and each shader language's model is one. A target simulates FahrGPU when each of its threads does, alone: the same reads, updates
   and barriers in the same order, with any number of local steps between them. That is `sim`. `sim_runs` lifts it to whole
   interleavings, and `sim_dispatch` then gives every finished run of the target the buffers `dispatch` gives, by schedule
   independence. Nothing here depends on a kernel: it is proved once for every backend. *)
Theory gpuBackend
Ancestors
  gpuMachine gpuSched list rich_list arithmetic combin relation
Libs
  wordsLib

(* ---- One thread simulating another ---- *)

(* A thread is settled when its next step is not a local one: it is about to touch memory, wait at a barrier, or has finished. *)
Definition settled_def:
  settled next a <=> !b. next a <> ALocal b
End

(* b is where a gets to by its local steps alone, and settled. *)
Definition norm_def:
  norm next a b <=> RTC (\x y. next x = ALocal y) a b /\ settled next b
End

(* Target thread a, number t, is simulated by source thread b, which is settled: when a finishes, so has b; a local step of a is
   matched by nothing; a read, an update or a barrier of a is matched by the same one of b, after which b runs its local steps until
   it is settled again. Updates match with the same function, so a store stores the same value and an atomic is the same atomic. *)
Definition sim_def:
  sim sn tn (R : num -> 't -> 's -> bool) <=>
    !t a b. R t a b ==>
      settled sn b /\
      (tn a = ADone ==> sn b = ADone) /\
      (!a'. tn a = ALocal a' ==> R t a' b) /\
      (!l k. tn a = ARead l k ==> ?k'. sn b = ARead l k' /\ !v. ?b'. norm sn (k' v) b' /\ R t (k v) b') /\
      (!l f a'. tn a = AUpdate l f a' ==> ?b0 b'. sn b = AUpdate l f b0 /\ norm sn b0 b' /\ R t a' b') /\
      (!a'. tn a = ABar a' ==> ?b0 b'. sn b = ABar b0 /\ norm sn b0 b' /\ R t a' b')
End

(* Two dispatches in progress are related when every thread is, and the barrier counts and the memory are the same. *)
Definition srel_def:
  srel R n (ta : 't sys) (sa : 's sys) <=>
    (!t. t < n ==> R t (ta.ls t) (sa.ls t)) /\ ta.nb = sa.nb /\ ta.m = sa.m
End

(* ---- Local steps are always an interleaving ---- *)

Theorem local_run:
  !x y. RTC (\x y. sn x = ALocal y) x y ==>
        !s. s.ls t = x /\ t < n ==>
            ?l. valid sn n gs s l /\ exec sn s l = s with ls := (t =+ y) s.ls
Proof
  ho_match_mp_tac RTC_INDUCT >> rw[]
  >- (qexists_tac `[]` >> rw[valid_def, exec_def, sys_component_equality, FUN_EQ_THM, APPLY_UPDATE_THM] >> rw[]) >>
  `enabled sn n gs s t` by simp[enabled_def] >>
  `tstep sn t s = s with ls := (t =+ x') s.ls` by simp[tstep_def] >>
  first_x_assum (qspec_then `s with ls := (t =+ x') s.ls` mp_tac) >> simp[APPLY_UPDATE_THM] >> strip_tac >>
  qexists_tac `t :: l` >> simp[valid_def, exec_def] >>
  simp[sys_component_equality, FUN_EQ_THM, APPLY_UPDATE_THM]
QED

(* Every thread below m run by its local steps to b. *)
Theorem local_runs:
  !m. m <= n /\ (!t. t < n ==> RTC (\x y. sn x = ALocal y) (s.ls t) (b t)) ==>
      ?l. valid sn n gs s l /\ exec sn s l = s with ls := (\t. if t < m then b t else s.ls t)
Proof
  Induct >> rw[]
  >- (qexists_tac `[]` >> rw[valid_def, exec_def, sys_component_equality, FUN_EQ_THM]) >>
  `?l. valid sn n gs s l /\ exec sn s l = s with ls := (\t. if t < m then b t else s.ls t)` by (first_x_assum irule >> simp[]) >>
  qabbrev_tac `s1 = s with ls := (\t. if t < m then b t else s.ls t)` >>
  `?l'. valid sn n gs s1 l' /\ exec sn s1 l' = s1 with ls := (m =+ b m) s1.ls`
    by (irule local_run >> simp[Abbr `s1`]) >>
  qexists_tac `l ++ l'` >> simp[valid_append, exec_append] >>
  simp[Abbr `s1`, sys_component_equality, FUN_EQ_THM, APPLY_UPDATE_THM] >> rw[] >> fs[]
QED

(* ---- A related step ---- *)

Theorem sim_can_pass:
  sim sn tn R /\ srel R n ta sa /\ can_pass tn n gs ta t ==> can_pass sn n gs sa t
Proof
  rw[can_pass_def, srel_def] >> first_x_assum drule_all >> strip_tac >>
  `R u (ta.ls u) (sa.ls u)` by fs[] >> fs[sim_def] >> first_x_assum drule >> strip_tac >> fs[]
  >- metis_tac[]
  >> Cases_on `tn (ta.ls u)` >> fs[is_bar_def] >> metis_tac[is_bar_def]
QED

Theorem norm_run:
  !sn x y s t n gs. norm sn x y /\ s.ls t = x /\ t < n ==>
                    ?l. valid sn n gs s l /\ exec sn s l = s with ls := (t =+ y) s.ls
Proof
  rw[norm_def] >> irule local_run >> simp[] >> metis_tac[]
QED

Theorem sim_step:
  sim sn tn R /\ srel R n ta sa /\ enabled tn n gs ta t ==>
  ?l. valid sn n gs sa l /\ srel R n (tstep tn t ta) (exec sn sa l)
Proof
  strip_tac >> `t < n` by fs[enabled_def] >>
  `R t (ta.ls t) (sa.ls t)` by fs[srel_def] >>
  `ta.m = sa.m /\ ta.nb = sa.nb` by fs[srel_def] >>
  qpat_x_assum `sim _ _ _` (fn th => assume_tac th >> mp_tac (REWRITE_RULE [sim_def] th)) >>
  disch_then drule >> strip_tac >>
  Cases_on `tn (ta.ls t)` >> fs[enabled_def]
  >- (qexists_tac `[]` >> simp[valid_def, exec_def, tstep_def] >>
      fs[srel_def, APPLY_UPDATE_THM] >> rw[] >> rw[])
  >- (qpat_x_assum `!v. _` (qspec_then `sa.m a` strip_assume_tac) >>
      `enabled sn n gs sa t` by simp[enabled_def] >>
      `(tstep sn t sa).ls t = k' (sa.m a)` by simp[tstep_def, APPLY_UPDATE_THM] >>
      qspecl_then [`sn`, `k' (sa.m a)`, `b'`, `tstep sn t sa`, `t`, `n`, `gs`] mp_tac norm_run >> simp[] >> strip_tac >>
      qexists_tac `t :: l` >> simp[valid_def, exec_def] >>
      simp[srel_def, tstep_def, APPLY_UPDATE_THM] >> rw[] >> fs[srel_def])
  >- (`enabled sn n gs sa t` by simp[enabled_def] >>
      `(tstep sn t sa).ls t = b0` by simp[tstep_def, APPLY_UPDATE_THM] >>
      qspecl_then [`sn`, `b0`, `b'`, `tstep sn t sa`, `t`, `n`, `gs`] mp_tac norm_run >> simp[] >> strip_tac >>
      qexists_tac `t :: l` >> simp[valid_def, exec_def] >>
      simp[srel_def, tstep_def, APPLY_UPDATE_THM] >> rw[] >> fs[srel_def])
  >> `can_pass sn n gs sa t` by metis_tac[sim_can_pass] >>
  `enabled sn n gs sa t` by simp[enabled_def] >>
  `(tstep sn t sa).ls t = b0` by simp[tstep_def, APPLY_UPDATE_THM] >>
  qspecl_then [`sn`, `b0`, `b'`, `tstep sn t sa`, `t`, `n`, `gs`] mp_tac norm_run >> simp[] >> strip_tac >>
  qexists_tac `t :: l` >> simp[valid_def, exec_def] >>
  simp[srel_def, tstep_def, APPLY_UPDATE_THM] >> rw[] >> fs[srel_def]
QED

(* ---- Whole interleavings ---- *)

(* Every interleaving of the target is matched by one of the source, ending related. *)
Theorem sim_runs:
  !sched ta sa. sim sn tn R /\ srel R n ta sa /\ valid tn n gs ta sched ==>
                ?l. valid sn n gs sa l /\ srel R n (exec tn ta sched) (exec sn sa l)
Proof
  Induct >> rw[valid_def, exec_def]
  >- (qexists_tac `[]` >> rw[valid_def, exec_def]) >>
  drule_all sim_step >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `l ++ l'` >> simp[valid_append, exec_append]
QED

Theorem sim_status:
  sim sn tn R /\ R t a b /\ (!x. tn a <> ALocal x) /\ (!l k. tn a <> ARead l k) /\ (!l f x. tn a <> AUpdate l f x) ==>
  (tn a = ADone /\ sn b = ADone) \/ (?x y. tn a = ABar x /\ sn b = ABar y)
Proof
  rw[sim_def] >> first_x_assum drule >> strip_tac >> Cases_on `tn a` >> fs[] >> metis_tac[]
QED

(* When the target cannot go on, neither can the source. *)
Theorem sim_terminal:
  sim sn tn R /\ srel R n ta sa /\ terminal tn n gs ta ==> terminal sn n gs sa
Proof
  rw[terminal_def] >> fs[srel_def] >>
  sg `!u. u < n ==> (tn (ta.ls u) = ADone /\ sn (sa.ls u) = ADone) \/
                    (?x y. tn (ta.ls u) = ABar x /\ sn (sa.ls u) = ABar y)`
  >- (rpt strip_tac >> irule sim_status >>
      `~enabled tn n gs ta u` by simp[] >> rpt strip_tac >> fs[enabled_def] >> metis_tac[]) >>
  CCONTR_TAC >> fs[] >> `t < n` by fs[enabled_def] >>
  first_assum drule >> strip_tac >- fs[enabled_def] >>
  `~enabled tn n gs ta t` by simp[] >> fs[enabled_def, can_pass_def] >>
  qpat_x_assum `~(case tn (ta.ls t) of _ => _)` mp_tac >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!u. u < n /\ u DIV gs = t DIV gs ==> _` (qspec_then `u` mp_tac) >>
  qpat_x_assum `!u. u < n ==> _ \/ _` (qspec_then `u` mp_tac) >> simp[] >> rw[] >> fs[is_bar_def]
QED

(* And when the source has finished every thread, so has the target. *)
Theorem sim_done:
  sim sn tn R /\ srel R n ta sa /\ terminal tn n gs ta /\ (!t. t < n ==> sn (sa.ls t) = ADone) ==>
  !t. t < n ==> tn (ta.ls t) = ADone
Proof
  rw[] >> CCONTR_TAC >>
  `R t (ta.ls t) (sa.ls t)` by fs[srel_def] >>
  `~enabled tn n gs ta t` by fs[terminal_def] >>
  fs[sim_def] >> first_x_assum drule >> strip_tac >>
  Cases_on `tn (ta.ls t)` >> fs[enabled_def] >> res_tac >> fs[]
QED

(* A finished run of the target, from threads each related to a source thread once that has run its local steps, is matched by a
   finished run of the source. *)
Theorem sim_terminal_run:
  sim sn tn R /\ (!t. t < n ==> norm sn (s0.ls t) (b t) /\ R t (ti t) (b t)) /\
  valid tn n gs (s0 with ls := ti) sched /\ terminal tn n gs (exec tn (s0 with ls := ti) sched) ==>
  ?l. valid sn n gs s0 l /\ terminal sn n gs (exec sn s0 l) /\ srel R n (exec tn (s0 with ls := ti) sched) (exec sn s0 l)
Proof
  strip_tac >>
  `?l. valid sn n gs s0 l /\ exec sn s0 l = s0 with ls := (\t. if t < n then b t else s0.ls t)`
    by (irule local_runs >> fs[norm_def]) >>
  `srel R n (s0 with ls := ti) (exec sn s0 l)` by simp[srel_def] >>
  qpat_x_assum `exec sn s0 l = _` kall_tac >>
  drule_all sim_runs >> strip_tac >>
  drule_all sim_terminal >> strip_tac >>
  qexists_tac `l ++ l'` >> rewrite_tac[valid_append, exec_append] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem choose_fn:
  (!t. t < n ==> ?b. P t b) ==> ?f. !t. t < n ==> P t (f t)
Proof
  strip_tac >> qexists_tac `\t. @b. P t b` >> rw[] >> SELECT_ELIM_TAC >> rw[]
QED

(* ---- The standard's theorem, for any target that simulates FahrGPU ---- *)

(* A target that simulates FahrGPU's threads, started with each thread related to a kernel's first thread state once that has run its
   local steps, the barrier counts 0 and the memory the dispatch's: for a dispatch that keeps the rules, every interleaving of the
   target that cannot go on has finished every thread and leaves exactly the buffers dispatch gives. *)
Theorem sim_dispatch:
  dispatch_ok k bufs handles bounds ngroups gs /\ env = denv k bufs handles bounds ngroups gs /\ n = ngroups * gs /\
  sim (kstep env) tn R /\
  (!t. t < n ==> ?b. norm (kstep env) (init_thread k t) b /\ R t (ti t) b) /\
  ta0 = <| ls := ti ; nb := K 0 ; m := buf_mem bufs |> /\
  valid tn n gs ta0 sched /\ terminal tn n gs (exec tn ta0 sched) ==>
  (!t. t < n ==> tn ((exec tn ta0 sched).ls t) = ADone) /\
  write_back (exec tn ta0 sched).m bufs = dispatch k bufs handles bounds ngroups gs
Proof
  strip_tac >>
  `?f. !t. t < n ==> norm (kstep env) (init_thread k t) (f t) /\ R t (ti t) (f t)`
    by (qexists_tac `\t. @b. norm (kstep env) (init_thread k t) b /\ R t (ti t) b` >> rw[] >> SELECT_ELIM_TAC >> rw[]) >>
  `ta0 = init_sys k bufs with ls := ti` by rw[init_sys_def, sys_component_equality] >>
  qpat_x_assum `ta0 = init_sys _ _ with ls := _` SUBST_ALL_TAC >>
  `(init_sys k bufs).ls = init_thread k` by simp[init_sys_def] >>
  `?l. valid (kstep env) n gs (init_sys k bufs) l /\ terminal (kstep env) n gs (exec (kstep env) (init_sys k bufs) l) /\
       srel R n (exec tn (init_sys k bufs with ls := ti) sched) (exec (kstep env) (init_sys k bufs) l)`
    by (irule sim_terminal_run >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qexists_tac `f` >>
        qpat_assum `(init_sys _ _).ls = _` (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC) >>
  qspecl_then [`k`, `bufs`, `handles`, `bounds`, `ngroups`, `gs`, `env`, `n`] mp_tac
    (Q.GENL [`k`, `bufs`, `handles`, `bounds`, `ngroups`, `gs`, `env`, `n`] dispatch_schedule_independence) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `srel _ _ _ _` (strip_assume_tac o REWRITE_RULE [srel_def]) >>
  conj_tac
  >- (qspecl_then [`tn`, `exec tn (init_sys k bufs with ls := ti) sched`, `kstep env`,
                   `exec (kstep env) (init_sys k bufs) l`, `n`, `gs`, `R`] mp_tac
        (GEN_ALL (INST_TYPE [alpha |-> mk_vartype "'z", beta |-> mk_vartype "'y"] sim_done)) >>
      impl_tac
      >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >> irule terminal_done >>
          qexistsl_tac [`gs`, `n`] >> asm_rewrite_tac[]) >>
      disch_then ACCEPT_TAC) >>
  qpat_x_assum `!sched. valid _ _ _ _ sched /\ terminal _ _ _ _ ==> _` (qspec_then `l` mp_tac) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (SUBST1_TAC o SYM) >> asm_rewrite_tac[]
QED

(* ---- Composing simulations ---- *)

(* A related pair stays related while the middle thread runs local steps: they are stutters. *)
Theorem sim_local:
  sim sn tn R ==> !x y. RTC (\x y. tn x = ALocal y) x y ==> !b. R t x b ==> R t y b
Proof
  strip_tac >> ho_match_mp_tac RTC_INDUCT >> rw[] >> fs[sim_def] >> metis_tac[]
QED

(* FahrGPU to the IR and the IR to a language compose: so each language's proof is only against the IR. *)
Theorem sim_trans:
  sim sn mn R1 /\ sim mn tn R2 ==> sim sn tn (\t a b. ?c. R2 t a c /\ R1 t c b)
Proof
  rw[] >> drule sim_local >> strip_tac >>
  simp[sim_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `sim mn tn R2` (fn th => mp_tac (REWRITE_RULE [sim_def] th)) >>
  disch_then drule >> strip_tac >>
  qpat_assum `sim sn mn R1` (fn th => mp_tac (REWRITE_RULE [sim_def] th)) >>
  disch_then drule >> strip_tac >> asm_rewrite_tac[] >>
  qpat_assum `sim sn mn R1` (assume_tac o MATCH_MP sim_local) >>
  rpt conj_tac >> rpt gen_tac >> strip_tac
  >- metis_tac[]
  >- metis_tac[]
  >- (`?k'. mn c = ARead l k' /\ !v. ?b'. norm mn (k' v) b' /\ R2 t (k v) b'` by metis_tac[] >>
      `?k''. sn b = ARead l k'' /\ !v. ?b'. norm sn (k'' v) b' /\ R1 t (k' v) b'` by metis_tac[] >>
      qexists_tac `k''` >> rw[] >> fs[norm_def] >> metis_tac[])
  >- (`?b0 b'. mn c = AUpdate l f b0 /\ norm mn b0 b' /\ R2 t a' b'` by metis_tac[] >>
      `?b1 b''. sn b = AUpdate l f b1 /\ norm sn b1 b'' /\ R1 t b0 b''` by metis_tac[] >>
      qexistsl_tac [`b1`, `b''`] >> fs[norm_def] >> metis_tac[])
  >> `?b0 b'. mn c = ABar b0 /\ norm mn b0 b' /\ R2 t a' b'` by metis_tac[] >>
  `?b1 b''. sn b = ABar b1 /\ norm sn b1 b'' /\ R1 t b0 b''` by metis_tac[] >>
  qexistsl_tac [`b1`, `b''`] >> fs[norm_def] >> metis_tac[]
QED

(* ---- Lockstep with stutters ---- *)

(* Local steps of a ranked thread end, and where they end is one state. *)
Theorem norm_exists:
  ranked next rank ==> !x. ?y. norm next x y
Proof
  strip_tac >> completeInduct_on `rank x` >> rw[] >>
  Cases_on `?y. next x = ALocal y`
  >- (fs[] >> `rank y < rank x` by fs[ranked_def] >>
      first_x_assum (qspec_then `rank y` mp_tac) >> asm_rewrite_tac[] >>
      disch_then (qspecl_then [`rank`, `y`] mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
      qexists_tac `y'` >> fs[norm_def] >> irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> TRY (qexists_tac `y`) >> simp[])
  >> qexists_tac `x` >> fs[norm_def, settled_def, RTC_REFL]
QED

Theorem norm_det:
  !x y. RTC (\x y. next x = ALocal y) x y ==> !z. RTC (\x y. next x = ALocal y) x z /\ settled next y /\ settled next z ==> y = z
Proof
  ho_match_mp_tac RTC_INDUCT >> rw[]
  >- (qpat_x_assum `RTC _ x z` mp_tac >> simp[Once RTC_CASES1] >> rw[] >> fs[settled_def])
  >> qpat_x_assum `RTC _ x z` mp_tac >> simp[Once RTC_CASES1] >> rw[] >> fs[settled_def] >> metis_tac[]
QED

(* A step of the source that is local lands where its local steps would anyway. *)
Theorem norm_local:
  norm next x y /\ next x = ALocal x' ==> norm next x' y
Proof
  rw[norm_def] >> qpat_x_assum `RTC _ x y` mp_tac >> simp[Once RTC_CASES1] >> rw[] >> fs[settled_def] >> metis_tac[]
QED

(* The usual shape of a proof: target thread a and a source thread b0, settled or not, step together, each local step of the target
   matched by a local step of the source or by nothing, and every other step matched by the same one once the source has run its local
   steps. *)
Definition lsim_def:
  lsim sn tn (C : num -> 't -> 's -> bool) <=>
    !t a b0. C t a b0 ==>
      (tn a = ADone ==> ?b. norm sn b0 b /\ sn b = ADone) /\
      (!a'. tn a = ALocal a' ==> C t a' b0 \/ ?b0'. sn b0 = ALocal b0' /\ C t a' b0') /\
      (!l k. tn a = ARead l k ==> ?b k'. norm sn b0 b /\ sn b = ARead l k' /\ !v. C t (k v) (k' v)) /\
      (!l f a'. tn a = AUpdate l f a' ==> ?b b1. norm sn b0 b /\ sn b = AUpdate l f b1 /\ C t a' b1) /\
      (!a'. tn a = ABar a' ==> ?b b1. norm sn b0 b /\ sn b = ABar b1 /\ C t a' b1)
End

(* Two norms of one state are one state; used to line up the source's settled states. *)
val uniq_tac = qpat_x_assum `!x y z. norm sn x y /\ norm sn x z ==> y = z` (fn u =>
  qpat_assum `norm sn b0 b` (fn h => qpat_assum `norm sn b0 b'` (fn h2 =>
    assume_tac (MATCH_MP u (CONJ h h2)) >> assume_tac u)));
val upd_tac = uniq_tac >> qpat_x_assum `b = b'` SUBST_ALL_TAC >>
  qpat_x_assum `!x. ?y. norm sn x y` (qspec_then `b1` strip_assume_tac) >>
  qexistsl_tac [`b1`, `y`] >> asm_rewrite_tac[] >> qexists_tac `b1` >> asm_rewrite_tac[];

Theorem lsim_sim:
  ranked sn rank /\ lsim sn tn C ==> sim sn tn (\t a b. ?b0. C t a b0 /\ norm sn b0 b)
Proof
  strip_tac >> drule norm_exists >> strip_tac >>
  `!x y z. norm sn x y /\ norm sn x z ==> y = z` by (rw[norm_def] >> metis_tac[norm_det]) >>
  simp[sim_def] >> rpt gen_tac >> strip_tac >>
  `settled sn b` by fs[norm_def] >> simp[] >>
  qpat_assum `lsim _ _ _` (fn th => mp_tac (REWRITE_RULE [lsim_def] th)) >>
  disch_then drule >> strip_tac >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (qpat_x_assum `tn a = ADone ==> _` (drule_then strip_assume_tac) >> uniq_tac >> fs[])
  >- (qpat_x_assum `!a'. tn a = ALocal a' ==> _` (drule_then strip_assume_tac)
      >- (qexists_tac `b0` >> asm_rewrite_tac[])
      >> qexists_tac `b0'` >> asm_rewrite_tac[] >> irule norm_local >> qexists_tac `b0` >> asm_rewrite_tac[])
  >- (qpat_x_assum `!l k. tn a = ARead l k ==> _` (drule_then strip_assume_tac) >> uniq_tac >> fs[] >>
      rw[] >> qpat_x_assum `!x. ?y. norm sn x y` (qspec_then `k' v` strip_assume_tac) >>
      qexists_tac `y` >> asm_rewrite_tac[] >> qexists_tac `k' v` >> asm_rewrite_tac[])
  >- (qpat_x_assum `!l f a'. tn a = AUpdate l f a' ==> _` (drule_then strip_assume_tac) >> upd_tac)
  >> qpat_x_assum `!a'. tn a = ABar a' ==> _` (drule_then strip_assume_tac) >> upd_tac
QED

(* One of six things happens at every related pair: a stutter, a matched local step, a matched read, update or barrier, or both
   finished. When one does at every pair, lsim holds. *)
Definition lmatch_def:
  lmatch sn tn C (t:num) a b0 <=>
     (?a'. tn a = ALocal a' /\ C t a' b0) \/
     (?a' b0'. tn a = ALocal a' /\ sn b0 = ALocal b0' /\ C t a' b0') \/
     (?l k k'. tn a = ARead l k /\ sn b0 = ARead l k' /\ !v. C t (k v) (k' v)) \/
     (?l f a' b1. tn a = AUpdate l f a' /\ sn b0 = AUpdate l f b1 /\ C t a' b1) \/
     (?a' b1. tn a = ABar a' /\ sn b0 = ABar b1 /\ C t a' b1) \/
     (tn a = ADone /\ sn b0 = ADone)
End

Theorem lsim_intro:
  (!t a b0. C t a b0 ==> lmatch sn tn C t a b0) ==> lsim sn tn C
Proof
  rw[lsim_def] >> first_x_assum drule >> rw[lmatch_def] >> fs[] >>
  `!x. (!y. sn x <> ALocal y) ==> norm sn x x` by rw[norm_def, settled_def] >>
  metis_tac[act_distinct, act_11]
QED

Theorem lmatch_stutter:
  tn a = ALocal a' /\ C t a' b0 ==> lmatch sn tn C t a b0
Proof
  rw[lmatch_def]
QED

Theorem lmatch_local:
  tn a = ALocal a' /\ sn b0 = ALocal b0' /\ C t a' b0' ==> lmatch sn tn C t a b0
Proof
  rw[lmatch_def]
QED

Theorem lmatch_read:
  tn a = ARead l k /\ sn b0 = ARead l k' /\ (!v. C t (k v) (k' v)) ==> lmatch sn tn C t a b0
Proof
  rw[lmatch_def]
QED

Theorem lmatch_update:
  tn a = AUpdate l f a' /\ sn b0 = AUpdate l f b1 /\ C t a' b1 ==> lmatch sn tn C t a b0
Proof
  rw[lmatch_def]
QED

Theorem lmatch_bar:
  tn a = ABar a' /\ sn b0 = ABar b1 /\ C t a' b1 ==> lmatch sn tn C t a b0
Proof
  rw[lmatch_def]
QED

Theorem lmatch_done:
  tn a = ADone /\ sn b0 = ADone ==> lmatch sn tn C t a b0
Proof
  rw[lmatch_def]
QED

(* Every state a target reaches is related to one the source reaches. *)
Theorem sim_reach:
  sim sn tn R /\ srel R n ta sa /\ valid tn n gs ta sched ==>
  !t. t < n ==> ?b. R t ((exec tn ta sched).ls t) b
Proof
  rw[] >> drule_all sim_runs >> rw[srel_def] >> metis_tac[]
QED
