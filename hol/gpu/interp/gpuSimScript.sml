(* What the interpreter computes, thread by thread (tseg, tvisit, tsweep, and here tphases and tgroups), is what gpuSweep's
   schedule computes on the whole dispatch (seg, visit, sweep, phases and groups), given enough fuel. *)
Theory gpuSim
Ancestors
  gpuMachine gpuSched gpuSweep gpuStep gpuSeg gpuGrp gpuSwp
Libs
  preamble

Theorem kstep_done:
  kstep env th = ADone <=> th.cont = []
Proof
  simp[kstep_def] >> Cases_on `th.cont` >> simp[] >> Cases_on `h` >> simp[]
  >- (Cases_on `s` >> simp[] >> rpt CASE_TAC >> simp[]) >> rw[]
QED

open proofManagerLib;

val rank0 = store_thm ("rank0", ``trank env th = 0 ==> after (kstep env th) m = NONE``,
  strip_tac >> `kstep env th = ADone` by metis_tac[rank_zero, kstep_ranked] >> simp[after_def]);
val tseg_fuel = store_thm ("tseg_fuel", ``!n th m. trank env th <= n ==> tseg env (SUC n) th m = tseg env n th m``,
  Induct >> rpt strip_tac
  >- (`trank env th = 0` by decide_tac >> simp[tseg_def, rank0]) >>
  ONCE_REWRITE_TAC [tseg_def] >> CASE_TAC >> simp[] >> PairCases_on `x` >> simp[] >>
  first_x_assum irule >> imp_res_tac after_rank >> decide_tac);
val tseg_fuel_le = store_thm ("tseg_fuel_le", ``!d n th m. trank env th <= n ==> tseg env (n + d) th m = tseg env n th m``,
  Induct >> rpt strip_tac >- simp[] >> `n + SUC d = SUC (n + d)` by decide_tac >>
  `trank env th <= n + d` by decide_tac >> asm_rewrite_tac[] >> simp[tseg_fuel]);
val tseg_rank = store_thm ("tseg_rank", ``!n th m. trank env (FST (tseg env n th m)) <= trank env th /\ (FST (tseg env n th m)).tid = th.tid``,
  Induct >> rw[tseg_def] >> CASE_TAC >> simp[] >> PairCases_on `x` >> simp[] >>
  imp_res_tac after_rank >> imp_res_tac after_tid >> first_x_assum (qspecl_then [`x0`, `x1`] strip_assume_tac) >> fs[]);
val kstep_mem = store_thm ("kstep_mem", ``after (kstep env th) m = SOME (th', m') ==> !g i. g <> th.tid DIV env.gs ==> m' (S g i) = m (S g i)``,
  simp[kstep_def] >> Cases_on `th.cont` >> simp[after_def] >> Cases_on `h` >> simp[]
  >- (Cases_on `s` >> simp[] >> rpt CASE_TAC >> simp[after_def] >> rw[] >>
      Cases_on `s'` >> fs[resolve_def] >> rw[combinTheory.APPLY_UPDATE_THM]) >>
  rw[after_def]);
val seg_tseg = store_thm ("seg_tseg", ``!n s. (seg (kstep env) t n s).ls = (t =+ FST (tseg env n (s.ls t) s.m)) s.ls /\
                             (seg (kstep env) t n s).m = SND (tseg env n (s.ls t) s.m)``,
  Induct >- simp[seg_def, tseg_def, combinTheory.APPLY_UPDATE_ID] >>
  rpt gen_tac >> simp[seg_def, tseg_def] >> Cases_on `kstep env (s.ls t)` >>
  simp[after_def, combinTheory.APPLY_UPDATE_ID, tstep_def, combinTheory.UPDATE_EQ]);
val tseg_done = store_thm ("tseg_done", ``kstep env th = ADone ==> tseg env n th m = (th, m)``,
  Cases_on `n` >> simp[tseg_def, after_def]);
val tvisit_tseg = store_thm ("tvisit_tseg", ``trank env th <= k ==>
    tvisit env (k + d) th m = case kstep env th of ABar x => tseg env k x m | _ => tseg env k th m``,
  strip_tac >> assume_tac (kstep_ranked |> REWRITE_RULE [ranked_def] |> Q.SPEC `th`) >>
  simp[tvisit_def] >> Cases_on `kstep env th` >> fs[after_def, tseg_done] >>
  TRY (`d + k = k + d` by decide_tac >> pop_assum SUBST1_TAC >> irule tseg_fuel_le >> decide_tac >> NO_TAC) >>
  (Cases_on `k` >- (`trank env th = 0` by decide_tac >> `kstep env th = ADone` by metis_tac[rank_zero, kstep_ranked] >> fs[]) >>
   simp[tseg_def, after_def] >>
   qmatch_goalsub_abbrev_tac `tseg env N X Y = tseg env n X Y` >>
   `N = n + SUC d` by simp[Abbr `N`] >> pop_assum SUBST1_TAC >> irule tseg_fuel_le >>
   fs[Abbr `X`] >> TRY (qpat_x_assum `!v. _` (qspec_then `Y a` assume_tac)) >> decide_tac));
val visit_tvisit = store_thm ("visit_tvisit", ``trank env (s.ls t) <= k /\ k <= n ==>
    (visit (kstep env) k t s).ls = (t =+ FST (tvisit env n (s.ls t) s.m)) s.ls /\
    (visit (kstep env) k t s).m = SND (tvisit env n (s.ls t) s.m)``,
  strip_tac >> `?d. n = k + d` by (qexists_tac `n - k` >> decide_tac) >> pop_assum SUBST1_TAC >>
  drule tvisit_tseg >> disch_then (fn th => REWRITE_TAC [th]) >>
  simp[visit_def] >> Cases_on `kstep env (s.ls t)` >>
  simp[seg_tseg, tstep_def, combinTheory.UPDATE_EQ, combinTheory.APPLY_UPDATE_ID, tseg_done]);
val kbar = store_thm ("kbar", ``kstep env th = ABar x ==> x.tid = th.tid``,
  simp[kstep_def] >> Cases_on `th.cont` >> simp[] >> Cases_on `h` >> simp[]
  >- (Cases_on `s` >> simp[] >> rpt CASE_TAC >> simp[] >> rw[] >> simp[]) >> rw[] >> simp[]);
val tseg_mem = store_thm ("tseg_mem", ``!n th m g i. g <> th.tid DIV env.gs ==> SND (tseg env n th m) (S g i) = m (S g i)``,
  Induct >> rw[tseg_def] >> CASE_TAC >> simp[] >> PairCases_on `x` >> simp[] >>
  imp_res_tac after_tid >> imp_res_tac kstep_mem >> fs[]);
val tseg_gen = store_thm ("tseg_gen", ``trank env X <= trank env th /\ X.tid = th.tid /\ (!g i. g <> th.tid DIV env.gs ==> Y (S g i) = m (S g i)) ==>
    trank env (FST (tseg env n X Y)) <= trank env th /\ (FST (tseg env n X Y)).tid = th.tid /\
    !g i. g <> th.tid DIV env.gs ==> SND (tseg env n X Y) (S g i) = m (S g i)``,
  strip_tac >> qspecl_then [`n`, `X`, `Y`] strip_assume_tac tseg_rank >> rpt conj_tac >- decide_tac >- fs[] >>
  rpt strip_tac >> `g <> X.tid DIV env.gs` by fs[] >> drule tseg_mem >> simp[]);
val tvisit_inv = store_thm ("tvisit_inv", ``trank env (FST (tvisit env n th m)) <= trank env th /\ (FST (tvisit env n th m)).tid = th.tid /\
    !g i. g <> th.tid DIV env.gs ==> SND (tvisit env n th m) (S g i) = m (S g i)``,
  assume_tac (kstep_ranked |> REWRITE_RULE [ranked_def] |> Q.SPEC `th`) >>
  simp[tvisit_def] >> Cases_on `kstep env th` >> fs[after_def] >> irule tseg_gen >>
  imp_res_tac kbar >> simp[] >| [
    `after (kstep env th) m = SOME (a, m)` by simp[after_def] >> imp_res_tac after_tid,
    `after (kstep env th) m = SOME (f (m a), m)` by simp[after_def] >> imp_res_tac after_tid >> simp[] >>
      first_x_assum (qspec_then `m a` assume_tac) >> decide_tac,
    `after (kstep env th) m = SOME (a0, (a =+ f (m a)) m)` by simp[after_def] >> imp_res_tac after_tid >>
      imp_res_tac kstep_mem >> simp[]]);
val done_glive = store_thm ("done_glive", ``group_done (kstep env) env.gs g s <=> ~glive env g s.ls env.gs``,
  simp[group_done_def, glive_def, kstep_done] >> metis_tac[]);
val tsweep_inv = store_thm ("tsweep_inv", ``!i j ls m. (!u. trank env (ls u) <= k /\ (ls u).tid = u) ==>
    !u. trank env (FST (tsweep env n g j i ls m) u) <= k /\ (FST (tsweep env n g j i ls m) u).tid = u``,
  Induct >> simp[tsweep_def] >> rpt gen_tac >> strip_tac >> first_x_assum irule >>
  rw[combinTheory.APPLY_UPDATE_THM] >>
  qspecl_then [`n`, `ls (g * env.gs + j)`, `m`] strip_assume_tac (Q.GENL [`n`, `th`, `m`] tvisit_inv) >>
  first_x_assum (qspec_then `g * env.gs + j` strip_assume_tac) >> fs[] >> metis_tac[LESS_EQ_TRANS]);
val sweep_tsweep = store_thm ("sweep_tsweep", ``!i j s. (!u. trank env (s.ls u) <= k) /\ k <= n ==>
    (sweep (kstep env) k (g * env.gs + j) i s).ls = FST (tsweep env n g j i s.ls s.m) /\
    (sweep (kstep env) k (g * env.gs + j) i s).m = SND (tsweep env n g j i s.ls s.m)``,
  Induct >- simp[sweep_def, tsweep_def] >> rewrite_tac[sweep_def, tsweep_def] >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`t` |-> `g * env.gs + j`] visit_tvisit) >> (impl_tac >- simp[]) >> strip_tac >>
  qabbrev_tac `s' = visit (kstep env) k (g * env.gs + j) s` >>
  first_x_assum (qspecl_then [`j + 1`, `s'`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[combinTheory.APPLY_UPDATE_THM] >> rw[] >>
               qspecl_then [`n`, `s.ls (g * env.gs + j)`, `s.m`] strip_assume_tac (Q.GENL [`n`, `th`, `m`] tvisit_inv) >>
               qpat_x_assum `!u. trank env (s.ls u) <= k` (qspec_then `g * env.gs + j` assume_tac) >> fs[]) >>
  rewrite_tac[ADD_ASSOC] >> asm_rewrite_tac[]);
val tphases_def = Define `
  (tphases env n g 0 ls m = (ls, m)) /\
  (tphases env n g (SUC p) ls m =
     if glive env g ls env.gs then tphases env n g p (FST (tsweep env n g 0 env.gs ls m)) (SND (tsweep env n g 0 env.gs ls m))
     else (ls, m))`;
val tgroups_def = Define `
  (tgroups env n p g 0 ls m = (ls, m)) /\
  (tgroups env n p g (SUC r) ls m = tgroups env n p (g + 1) r (FST (tphases env n g p ls m)) (SND (tphases env n g p ls m)))`;
val tphases_inv = store_thm ("tphases_inv", ``!p ls m. (!u. trank env (ls u) <= k /\ (ls u).tid = u) ==>
    !u. trank env (FST (tphases env n g p ls m) u) <= k /\ (FST (tphases env n g p ls m) u).tid = u``,
  Induct >> simp[tphases_def] >> rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[] >>
  first_x_assum (qspecl_then [`FST (tsweep env n g 0 env.gs ls m)`, `SND (tsweep env n g 0 env.gs ls m)`] mp_tac) >>
  (impl_tac >- (irule tsweep_inv >> simp[])) >> simp[]);
val phases_tphases = store_thm ("phases_tphases", ``!p s. (!u. trank env (s.ls u) <= k /\ (s.ls u).tid = u) /\ k <= n ==>
    (phases (kstep env) k env.gs g p s).ls = FST (tphases env n g p s.ls s.m) /\
    (phases (kstep env) k env.gs g p s).m = SND (tphases env n g p s.ls s.m)``,
  Induct >> simp[phases_def, tphases_def, done_glive] >> rpt gen_tac >> strip_tac >>
  Cases_on `glive env g s.ls env.gs` >> simp[] >>
  mp_tac (Q.SPECL [`env.gs`, `0`, `s`] sweep_tsweep) >> (impl_tac >- simp[]) >> rewrite_tac[ADD_0] >> strip_tac >>
  first_x_assum (qspec_then `sweep (kstep env) k (g * env.gs) env.gs s` mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac >> TRY (irule tsweep_inv >> simp[] >> NO_TAC) >> simp[])) >> simp[]);
val tgroups_inv = store_thm ("tgroups_inv", ``!r g ls m. (!u. trank env (ls u) <= k /\ (ls u).tid = u) ==>
    !u. trank env (FST (tgroups env n k g r ls m) u) <= k /\ (FST (tgroups env n k g r ls m) u).tid = u``,
  Induct >> simp[tgroups_def] >> rpt gen_tac >> strip_tac >> first_x_assum irule >> irule tphases_inv >> simp[]);
val groups_tgroups = store_thm ("groups_tgroups", ``!r g s. (!u. trank env (s.ls u) <= k /\ (s.ls u).tid = u) /\ k <= n ==>
    (groups (kstep env) k env.gs g r s).ls = FST (tgroups env n k g r s.ls s.m) /\
    (groups (kstep env) k env.gs g r s).m = SND (tgroups env n k g r s.ls s.m)``,
  Induct >> simp[groups_def, tgroups_def] >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`k`, `s`] phases_tphases) >> (impl_tac >- simp[]) >> strip_tac >>
  first_x_assum (qspecl_then [`g + 1`, `phases (kstep env) k env.gs g k s`] mp_tac) >>
  (impl_tac >- (asm_rewrite_tac[] >> rpt conj_tac >> TRY (irule tphases_inv >> simp[] >> NO_TAC) >> simp[])) >> simp[]);
val tsweep_local = store_thm ("tsweep_local", ``!i j ls m. (!u. (ls u).tid = u) /\ 0 < env.gs /\ j + i <= env.gs ==>
    (!u. (FST (tsweep env n g j i ls m) u).tid = u) /\
    (!u. u < g * env.gs \/ g * env.gs + env.gs <= u ==> FST (tsweep env n g j i ls m) u = ls u) /\
    (!g' x. g' <> g ==> SND (tsweep env n g j i ls m) (S g' x) = m (S g' x))``,
  Induct >> simp[tsweep_def] >> rpt gen_tac >> strip_tac >>
  qspecl_then [`n`, `ls (g * env.gs + j)`, `m`] strip_assume_tac (Q.GENL [`n`, `th`, `m`] tvisit_inv) >>
  `(g * env.gs + j) DIV env.gs = g` by (irule DIV_UNIQUE >> qexists_tac `j` >> simp[]) >>
  first_x_assum (qspecl_then [`j + 1`, `(g * env.gs + j =+ FST (tvisit env n (ls (g * env.gs + j)) m)) ls`,
                              `SND (tvisit env n (ls (g * env.gs + j)) m)`] mp_tac) >>
  impl_tac >- (rw[combinTheory.APPLY_UPDATE_THM] >> fs[]) >>
  strip_tac >> rpt conj_tac >> rpt strip_tac >> fs[combinTheory.APPLY_UPDATE_THM] >> rfs[]);
val tphases_local = store_thm ("tphases_local", ``!p ls m. (!u. (ls u).tid = u) /\ 0 < env.gs ==>
    (!u. (FST (tphases env n g p ls m) u).tid = u) /\
    (!u. u < g * env.gs \/ g * env.gs + env.gs <= u ==> FST (tphases env n g p ls m) u = ls u) /\
    (!g' x. g' <> g ==> SND (tphases env n g p ls m) (S g' x) = m (S g' x))``,
  Induct >> simp[tphases_def] >> rpt gen_tac >> strip_tac >> IF_CASES_TAC >> simp[] >>
  mp_tac (Q.SPECL [`env.gs`, `0`, `ls`, `m`] tsweep_local) >> (impl_tac >- simp[]) >> strip_tac >>
  first_x_assum (qspecl_then [`FST (tsweep env n g 0 env.gs ls m)`, `SND (tsweep env n g 0 env.gs ls m)`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >> rpt conj_tac >> rpt strip_tac >> res_tac >> fs[]);
val tgroups_add = store_thm ("tgroups_add", ``!r1 g ls m r2. tgroups env n p g (r1 + r2) ls m =
    tgroups env n p (g + r1) r2 (FST (tgroups env n p g r1 ls m)) (SND (tgroups env n p g r1 ls m))``,
  Induct >- simp[tgroups_def] >> rpt gen_tac >> `SUC r1 + r2 = SUC (r1 + r2)` by decide_tac >>
  asm_rewrite_tac[tgroups_def] >> `g + SUC r1 = g + 1 + r1` by decide_tac >> asm_rewrite_tac[] >>
  first_x_assum (fn ih => rewrite_tac [ih]));
val tgroups_snoc = store_thm ("tgroups_snoc", ``tgroups env n p g (SUC r) ls m =
    tphases env n (g + r) p (FST (tgroups env n p g r ls m)) (SND (tgroups env n p g r ls m))``,
  rewrite_tac[ADD1, tgroups_add] >> rewrite_tac[ONE, tgroups_def] >> simp[]);
val tgroups_local = store_thm ("tgroups_local", ``!r g ls m. (!u. (ls u).tid = u) /\ 0 < env.gs ==>
    (!u. (FST (tgroups env n p g r ls m) u).tid = u) /\
    (!u. u < g * env.gs \/ (g + r) * env.gs <= u ==> FST (tgroups env n p g r ls m) u = ls u) /\
    (!g' x. g' < g \/ g + r <= g' ==> SND (tgroups env n p g r ls m) (S g' x) = m (S g' x))``,
  Induct >> simp[tgroups_def] >> rpt gen_tac >> strip_tac >>
  mp_tac (Q.SPECL [`p`, `ls`, `m`] tphases_local) >> (impl_tac >- simp[]) >> strip_tac >>
  first_x_assum (qspecl_then [`g + 1`, `FST (tphases env n g p ls m)`, `SND (tphases env n g p ls m)`] mp_tac) >>
  (impl_tac >- simp[]) >> strip_tac >> rpt conj_tac >> rpt strip_tac >> simp[] >>
  `(g + 1 + r) * env.gs <= u /\ g * env.gs + env.gs <= u` by fs[ADD1, LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >>
  res_tac >> simp[]);
val init_ok = store_thm ("init_ok", ``0 < ngroups /\ 0 < gs /\ env = denv kern bufs handles bounds ngroups gs ==>
    !u. trank env (init_thread kern u) <= dispatch_fuel env kern /\ (init_thread kern u).tid = u``,
  rw[init_thread_def, trank_def, frank_def, dispatch_fuel_def] >> simp[denv_def] >>
  `1 <= ngroups * gs` by (Cases_on `ngroups` >> Cases_on `gs` >> fs[MULT_CLAUSES]) >>
  `1 * srank (denv kern bufs handles bounds ngroups gs) kern.body <= ngroups * gs * srank (denv kern bufs handles bounds ngroups gs) kern.body`
    by (irule LESS_MONO_MULT >> simp[]) >> fs[]);
val all_done = store_thm ("all_done", ``0 < ngroups /\ 0 < gs /\ env = denv kern bufs handles bounds ngroups gs ==>
    !u. u < ngroups * gs ==>
        kstep env ((groups (kstep env) (dispatch_fuel env kern) gs 0 ngroups (init_sys kern bufs)).ls u) = ADone``,
  strip_tac >>
  qspecl_then [`ngroups`, `0`, `init_sys kern bufs`] mp_tac
    (Q.INST [`next` |-> `kstep env`, `rank` |-> `trank env`, `k` |-> `dispatch_fuel env kern`, `ng` |-> `ngroups`,
             `n` |-> `ngroups * gs`, `s0` |-> `init_sys kern bufs`] (INST_TYPE [alpha |-> ``:thread``] groups_sim)) >>
  impl_tac >- (simp[kstep_ranked, init_rank] >> rpt conj_tac
               >- simp[uniform_start_def, init_sys_def, init_thread_def, is_bar_kstep]
               >> simp[dispatch_fuel_def, denv_def]) >>
  strip_tac >> simp[]);
val _ = g `0 < ngroups /\ 0 < gs /\ env = denv kern bufs handles bounds ngroups gs ==>
   dispatch kern bufs handles bounds ngroups gs =
     write_back (SND (tgroups env (dispatch_fuel env kern + 1) (dispatch_fuel env kern) 0 ngroups (init_thread kern) (buf_mem bufs))) bufs /\
   !g. g < ngroups ==>
       ~glive env g (FST (tgroups env (dispatch_fuel env kern + 1) (dispatch_fuel env kern) 0 (SUC g) (init_thread kern) (buf_mem bufs))) env.gs`;
val _ = e (strip_tac >> mp_tac init_ok >> (impl_tac >- simp[]) >> strip_tac);
val _ = e (mp_tac all_done >> (impl_tac >- simp[]) >> strip_tac);
val _ = e (`env.gs = gs` by simp[denv_def] >>
   `dispatch kern bufs handles bounds ngroups gs = write_back (groups (kstep env) (dispatch_fuel env kern) gs 0 ngroups (init_sys kern bufs)).m bufs`
     by (irule dispatch_sweep >> first_assum ACCEPT_TAC) >>
   qpat_x_assum `env = _` kall_tac >> qabbrev_tac `fk = dispatch_fuel env kern` >>
   mp_tac (Q.SPECL [`ngroups`, `0`, `init_sys kern bufs`] (Q.INST [`k` |-> `fk`, `n` |-> `fk + 1`] groups_tgroups)) >>
   (impl_tac >- simp[init_sys_def]) >> simp[init_sys_def] >> strip_tac);
val _ = e (rpt strip_tac >> simp[glive_def] >> rpt strip_tac >>
   qabbrev_tac `A = tgroups env (fk + 1) fk 0 (SUC g) (init_thread kern) (buf_mem bufs)`);
val _ = e (sg `!u. (FST A u).tid = u`);
val _ = e (mp_tac (Q.SPECL [`SUC g`, `0`, `init_thread kern`, `buf_mem bufs`] (Q.INST [`n` |-> `(fk:num) + 1`, `p` |-> `fk:num`] tgroups_local)));
val _ = e ((impl_tac >- simp[init_thread_def]) >> strip_tac >> qunabbrev_tac `A` >> asm_rewrite_tac[]);
val _ = e (fs[glive_def]);
val _ = e (sg `g * gs + j' < SUC g * gs /\ SUC g * gs <= ngroups * gs`);
val _ = e (simp[MULT_CLAUSES]);
val _ = e (sg `FST (tgroups env (fk + 1) fk 0 ngroups (init_thread kern) (buf_mem bufs)) (g * gs + j') = FST A (g * gs + j')`);
val _ = e (`ngroups = SUC g + (ngroups - SUC g)` by decide_tac >> pop_assum (fn th => once_rewrite_tac [th]) >>
   rewrite_tac[tgroups_add] >> simp[]);
val _ = e (qspecl_then [`ngroups - SUC g`, `SUC g`, `FST A`, `SND A`] mp_tac (Q.INST [`n` |-> `(fk:num) + 1`, `p` |-> `fk:num`] tgroups_local) >>
   (impl_tac >- simp[]) >> strip_tac >> qpat_x_assum `!u. u < _ \/ _ ==> _` irule >> simp[]);
val _ = e (`(FST A (g * gs + j')).cont <> []` by (qpat_x_assum `(FST A _).cont <> []` mp_tac >> simp[]) >>
   `g * gs + j' < gs * ngroups` by (`g * gs + j' < ngroups * gs` by decide_tac >> `ngroups * gs = gs * ngroups` by MATCH_ACCEPT_TAC MULT_COMM >> fs[]) >>
   qpat_x_assum `!u. u < _ ==> kstep env _ = ADone` drule >>
   rewrite_tac[init_sys_def] >> qpat_x_assum `(groups _ _ _ _ _ _).ls = _` (fn th => rewrite_tac [th]) >>
   qpat_x_assum `FST (tgroups _ _ _ _ _ _ _) _ = _` (fn th => rewrite_tac [th]) >> simp[kstep_done]);
val dispatch_tgroups = save_thm ("dispatch_tgroups", top_thm ());
val _ = drop ();
