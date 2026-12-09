(* Lockstep targets (docs/design/graphics.md, "Backends"): a language whose constructs are the IR's, one for one, takes the IR's steps
   one for one, and so simulates whatever the IR simulates. *)
Theory gpuIso
Ancestors
  gpuMachine gpuSched gpuBackend
Libs
  wordsLib

(* tn takes the steps of mn one for one: a language whose constructs are the IR's, one for one, is such a target. Unlike sim, the
   middle thread need not be settled. *)
Definition iso_def:
  iso mn tn (Q : num -> 't -> 'm -> bool) <=>
    !t a c. Q t a c ==>
      (tn a = ADone ==> mn c = ADone) /\
      (!a'. tn a = ALocal a' ==> ?c'. mn c = ALocal c' /\ Q t a' c') /\
      (!l k. tn a = ARead l k ==> ?k'. mn c = ARead l k' /\ !v. Q t (k v) (k' v)) /\
      (!l f a'. tn a = AUpdate l f a' ==> ?c'. mn c = AUpdate l f c' /\ Q t a' c') /\
      (!a'. tn a = ABar a' ==> ?c'. mn c = ABar c' /\ Q t a' c')
End

Theorem sim_iso:
  sim sn mn R /\ iso mn tn Q ==> sim sn tn (\t a b. ?c. Q t a c /\ R t c b)
Proof
  rw[sim_def] >>
  qpat_assum `iso _ _ _` (fn th => mp_tac (Q.SPECL [`t`, `a`, `c`] (REWRITE_RULE [iso_def] th))) >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  qpat_assum `!t a b. R t a b ==> _` (qspecl_then [`t`, `c`, `b`] mp_tac) >> asm_rewrite_tac[] >> rpt strip_tac >>
  res_tac >> metis_tac[]
QED


(* A lockstep target runs the same schedule as the middle, from related states, to related states. *)
Theorem iso_steps:
  iso mn tn Q /\ (!t. t < n ==> Q t (ta.ls t) (sa.ls t)) /\ ta.nb = sa.nb /\ ta.m = sa.m /\ t < n ==>
  (mn (sa.ls t) = ADone <=> tn (ta.ls t) = ADone) /\ (is_bar (mn (sa.ls t)) <=> is_bar (tn (ta.ls t)))
Proof
  strip_tac >> `Q t (ta.ls t) (sa.ls t)` by res_tac >>
  qpat_x_assum `iso _ _ _` (fn th => mp_tac (Q.SPECL [`t`, `ta.ls t`, `sa.ls t`] (REWRITE_RULE [iso_def] th))) >>
  asm_rewrite_tac[] >> strip_tac >> Cases_on `tn (ta.ls t)` >> res_tac >> gvs[is_bar_def]
QED

Theorem iso_runs:
  !sched ta sa.
    iso mn tn Q /\ (!t. t < n ==> Q t (ta.ls t) (sa.ls t)) /\ ta.nb = sa.nb /\ ta.m = sa.m /\
    valid tn n gs ta sched ==>
    valid mn n gs sa sched /\ (!t. t < n ==> Q t ((exec tn ta sched).ls t) ((exec mn sa sched).ls t)) /\
    (exec tn ta sched).nb = (exec mn sa sched).nb /\ (exec tn ta sched).m = (exec mn sa sched).m
Proof
  Induct >- rw[valid_def, exec_def] >>
  rpt gen_tac >> strip_tac >> qpat_x_assum `valid _ _ _ _ (_ :: _)` (strip_assume_tac o REWRITE_RULE [valid_def]) >>
  `h < n` by fs[enabled_def] >>
  `(mn (sa.ls h) = ADone <=> tn (ta.ls h) = ADone) /\ (is_bar (mn (sa.ls h)) <=> is_bar (tn (ta.ls h)))`
    by (irule iso_steps >> metis_tac[]) >>
  `enabled mn n gs sa h`
    by (fs[enabled_def, can_pass_def] >> Cases_on `tn (ta.ls h)` >> gvs[is_bar_def] >>
        TRY (Cases_on `mn (sa.ls h)` >> gvs[is_bar_def] >> NO_TAC) >>
        Cases_on `mn (sa.ls h)` >> gvs[is_bar_def] >> rpt strip_tac >> res_tac >>
        `(mn (sa.ls u) = ADone <=> tn (ta.ls u) = ADone) /\ (is_bar (mn (sa.ls u)) <=> is_bar (tn (ta.ls u)))`
          by (irule iso_steps >> metis_tac[]) >> fs[]) >>
  `(!t. t < n ==> Q t ((tstep tn h ta).ls t) ((tstep mn h sa).ls t)) /\ (tstep tn h ta).nb = (tstep mn h sa).nb /\
   (tstep tn h ta).m = (tstep mn h sa).m`
    by (`Q h (ta.ls h) (sa.ls h)` by res_tac >>
        qpat_x_assum `iso _ _ _` (fn th => assume_tac th >>
          mp_tac (Q.SPECL [`h`, `ta.ls h`, `sa.ls h`] (REWRITE_RULE [iso_def] th))) >>
        asm_rewrite_tac[] >> strip_tac >>
        Cases_on `tn (ta.ls h)` >> fs[enabled_def] >> res_tac >>
        rw[tstep_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> fs[]) >>
  first_x_assum (qspecl_then [`tstep tn h ta`, `tstep mn h sa`] mp_tac) >> impl_tac >- simp[] >>
  strip_tac >> simp[valid_def, exec_def]
QED

Theorem iso_terminal:
  iso mn tn Q /\ (!t. t < n ==> Q t (ta.ls t) (sa.ls t)) /\ ta.nb = sa.nb /\ ta.m = sa.m /\ terminal tn n gs ta ==>
  terminal mn n gs sa
Proof
  rw[terminal_def] >> first_x_assum (qspec_then `t` mp_tac) >> Cases_on `t < n` >> fs[enabled_def] >>
  `(mn (sa.ls t) = ADone <=> tn (ta.ls t) = ADone) /\ (is_bar (mn (sa.ls t)) <=> is_bar (tn (ta.ls t)))`
    by (irule iso_steps >> metis_tac[]) >>
  Cases_on `tn (ta.ls t)` >> Cases_on `mn (sa.ls t)` >> gvs[is_bar_def, can_pass_def] >>
  strip_tac >> qexists_tac `u` >>
  `(mn (sa.ls u) = ADone <=> tn (ta.ls u) = ADone) /\ (is_bar (mn (sa.ls u)) <=> is_bar (tn (ta.ls u)))`
    by (irule iso_steps >> metis_tac[]) >> asm_rewrite_tac[]
QED
