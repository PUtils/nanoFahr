(* The structured shader against the IR (docs/design/graphics.md, "Backends").

   iso_correct: a target whose threads take the steps of the IR's, with gpuPrologue's zeroing and barrier in front, is correct. The
   structured shader is one (tree_iso), which gives tree_correct, for the integer code (lower_kh F, WGSL's and
   HLSL's) and the hardware's float operations (lower_kh T, HLSL's): whatever the workgroup memory holds at the start, no thread reaches
   an undefined step, and a finished dispatch writes back what FahrGPU's dispatch does. *)
Theory gpuTreeProof
Ancestors
  gpuMachine gpuSched gpuBackend gpuLir gpuLower gpuPrologue gpuIso gpuMslProof gpuSpirvProof gpuTree words list arithmetic combin
Libs
  wordsLib

(* ---- Any target in step with the IR behind its prologue ---- *)

Theorem iso_correct:
  lower_kh hw k (LENGTH handles) = SOME lk /\ env = denv k bufs handles bounds ngroups gs /\ fits_ir env /\
  dispatch_ok k bufs handles bounds ngroups gs /\ n = ngroups * gs /\
  iso (pnext (lstep (lenv_of env)) k.shared gs) tn Q /\
  (!t. t < n ==> Q t (tl0 t) (PZero t (t MOD gs) (linit lk t))) /\
  (!t a p. Q t a p /\ bad a ==> ?c. p = PBody c /\ c.ub) /\
  (!h i. md (G h i) = buf_mem bufs (G h i)) /\ (!g i. k.shared <= i ==> md (S g i) = 0w) /\
  ta0 = <| ls := tl0 ; nb := K 0 ; m := md |> /\
  valid tn n gs ta0 sched ==>
  (!t. t < n ==> ~bad ((exec tn ta0 sched).ls t)) /\
  (terminal tn n gs (exec tn ta0 sched) ==>
   write_back (exec tn ta0 sched).m bufs = dispatch k bufs handles bounds ngroups gs)
Proof
  strip_tac >>
  qabbrev_tac `ienv = lenv_of env` >> qabbrev_tac `pn = pnext (lstep ienv) k.shared gs` >>
  `env.handles = handles /\ env.wsize = k.shared /\ env.gs = gs` by simp[denv_def] >>
  `0 < gs` by (qpat_x_assum `fits_ir _` mp_tac >> simp[fits_ir_def]) >>
  `ienv.lwsize = k.shared /\ ienv.lgs = gs` by simp[Abbr `ienv`, lenv_of_def] >>
  qabbrev_tac `sa0 = <| ls := (\t. PZero t (t MOD gs) (linit lk t)) ; nb := K 0 ; m := md |>` >>
  sg `valid pn n gs sa0 sched /\ (!t. t < n ==> Q t ((exec tn ta0 sched).ls t) ((exec pn sa0 sched).ls t)) /\
      (exec tn ta0 sched).nb = (exec pn sa0 sched).nb /\ (exec tn ta0 sched).m = (exec pn sa0 sched).m`
  >- (irule iso_runs >> simp[Abbr `sa0`]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `iv = \t (c : lthread). c.ltid = t` >>
  qabbrev_tac `st0 = <| ls := linit lk ; nb := K 0 ; m := buf_mem bufs |>` >>
  sg `prel (lstep ienv) iv k.shared gs n (linit lk) sa0 st0`
  >- (simp[Abbr `sa0`, Abbr `st0`] >> irule prologue_init >> rw[Abbr `iv`, linit_def, buf_mem_def] >> Cases_on `l` >> fs[]) >>
  sg `local_ok (lstep ienv) iv k.shared gs` >- (simp[Abbr `iv`] >> irule lstep_local_ok >> simp[]) >>
  sg `?l. valid (lstep ienv) n gs st0 l /\
          prel (lstep ienv) iv k.shared gs n (linit lk) (exec pn sa0 sched) (exec (lstep ienv) st0 l)`
  >- (qunabbrev_tac `pn` >> irule prologue_runs >> simp[] >> simp[Abbr `iv`, linit_def]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `R = \t a b. ?b0. lrel (sregs k.body + 1) env t a b0 /\ norm (kstep env) b0 b` >>
  sg `sim (kstep env) (lstep ienv) R`
  >- (simp[Abbr `R`, Abbr `ienv`] >> irule gpuSpirvProofTheory.lower_sim >> qpat_x_assum `fits_ir _` mp_tac >>
      asm_rewrite_tac[]) >>
  sg `!x. ?y. norm (kstep env) x y`
  >- (irule norm_exists >> qexists_tac `trank env` >> rewrite_tac[kstep_ranked]) >>
  sg `!t. ?b. norm (kstep env) (init_thread k t) b /\ R t (linit lk t) b`
  >- (gen_tac >> qpat_assum `!x. ?y. _` (qspec_then `init_thread k t` strip_assume_tac) >>
      qexists_tac `y` >> simp[Abbr `R`] >> qexists_tac `init_thread k t` >> simp[] >>
      qpat_assum `env = _` (fn th => rewrite_tac[GSYM th]) >> asm_rewrite_tac[] >> irule lower_init_h >>
      qpat_assum `env = _` (fn th => rewrite_tac[GSYM th]) >> asm_rewrite_tac[] >> fs[markerTheory.Abbrev_def] >> metis_tac[]) >>
  conj_tac
  >- ((* no thread reaches an undefined step *)
      gen_tac >> strip_tac >> strip_tac >>
      qabbrev_tac `x = (exec pn sa0 sched).ls t` >>
      `?c. x = PBody c /\ c.ub` by metis_tac[] >>
      `(exec (lstep ienv) st0 l).ls t = c`
        by (qpat_x_assum `prel _ _ _ _ _ _ (exec pn sa0 sched) _` (mp_tac o CONJUNCT1 o REWRITE_RULE [prel_def]) >>
            disch_then (qspec_then `t` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
            qpat_x_assum `Abbrev (x = _)` (mp_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >> rpt strip_tac >> gvs[]) >>
      `srel R n st0 <| ls := (\t. @b. norm (kstep env) (init_thread k t) b /\ R t (linit lk t) b) ; nb := K 0 ;
                       m := buf_mem bufs |>`
        by (rw[srel_def, Abbr `st0`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
      qpat_assum `sim _ _ R` (fn th1 => qpat_assum `srel R n st0 _` (fn th2 =>
        qpat_assum `valid (lstep ienv) n gs st0 l` (fn th3 => mp_tac (MATCH_MP sim_reach (LIST_CONJ [th1, th2, th3]))))) >>
      disch_then (qspec_then `t` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      simp[Abbr `R`, lrel_def] >> rpt strip_tac >> gvs[]) >>
  (* a finished dispatch *)
  strip_tac >>
  sg `terminal pn n gs (exec pn sa0 sched)`
  >- (qpat_assum `iso pn tn Q` (fn a => qpat_assum `!t. t < n ==> Q t ((exec tn ta0 sched).ls t) _` (fn b =>
        qpat_assum `(exec tn ta0 sched).nb = _` (fn c => qpat_assum `(exec tn ta0 sched).m = _` (fn d =>
        qpat_assum `terminal tn n gs _` (fn e => ACCEPT_TAC (MATCH_MP iso_terminal (LIST_CONJ [a, b, c, d, e])))))))) >>
  qpat_assum `Abbrev (pn = _)` (fn ab => qpat_assum `prel _ _ _ _ _ _ (exec pn sa0 sched) _` (fn a =>
    qpat_assum `terminal pn _ _ _` (fn b =>
      strip_assume_tac (MATCH_MP prologue_terminal (CONJ a (CONV_RULE (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV
        (REWR_CONV (REWRITE_RULE [markerTheory.Abbrev_def] ab)))))) b)))))) >>
  qspecl_then [`lstep ienv`, `linit lk`, `st0`, `l`, `ngroups`, `n`, `k`, `handles`, `gs`, `env`, `bufs`, `bounds`, `R`]
    mp_tac (GEN_ALL (INST_TYPE [alpha |-> ``:lthread``] sim_dispatch)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `st0`]) >> strip_tac >>
  qpat_x_assum `write_back _ _ = dispatch _ _ _ _ _ _` (SUBST1_TAC o SYM) >> irule gpuMslProofTheory.write_back_G >>
  qpat_x_assum `prel _ _ _ _ _ _ (exec pn sa0 sched) _` (mp_tac o REWRITE_RULE [prel_def]) >> simp[]
QED

(* ---- Folding keeps an expression's value, undefined or not ---- *)

Theorem fold_leval:
  !e. leval ienv l (fold e) = leval ienv l e
Proof
  Induct >> rw[fold_def] >> TRY (rpt CASE_TAC >> gvs[leval_def] >> NO_TAC) >>
  rpt (qpat_x_assum `leval _ _ (fold _) = _` (assume_tac o SYM)) >> simp[leval_def] >>
  rpt CASE_TAC >> gvs[leval_def]
QED

Theorem fold_lenok:
  !e. lenok hw nh e ==> lenok hw nh (fold e)
Proof
  Induct >> rw[fold_def, lenok_def] >> fs[] >> rpt CASE_TAC >> gvs[lenok_def]
QED

(* ---- Expressions ---- *)

(* What the dispatch binds, as the shader sees it. *)
Definition tenv_of_def:
  tenv_of (ienv : lenv) nh =
    <| thandles := ienv.lhandles ;
       tinfo := (\i. if i = 0 then n2w ienv.lgs else if i = 1 then n2w ienv.lngroups else
                     if i < 2 + nh then ienv.llens (i - 2) else ienv.lbounds (i - (2 + nh))) ;
       tlens := (\b. w2n (ienv.llens b)) ;
       tgs := ienv.lgs |>
End

Theorem tree_e_correct:
  !e. lenok hw nh e /\ a.tv = l.vars /\ a.ttid = l.ltid ==> teval (tenv_of ienv nh) a (tree_e nh e) = leval ienv l e
Proof
  Induct
  >- rw[tree_e_def, teval_def, leval_def]
  >- rw[tree_e_def, teval_def, leval_def]
  >- rw[tree_e_def, teval_def, leval_def, tenv_of_def]
  >- rw[tree_e_def, teval_def, leval_def, tenv_of_def]
  >- rw[tree_e_def, teval_def, leval_def, tenv_of_def]
  >- rw[tree_e_def, teval_def, leval_def, tenv_of_def]
  >- rw[tree_e_def, teval_def, leval_def, tenv_of_def]
  >- rw[tree_e_def, teval_def, leval_def, tenv_of_def, lenok_def]
  >- (rw[lenok_def] >> fs[] >> rename1 `LUn op e` >> Cases_on `op` >> simp[tree_e_def, teval_def, leval_def] >>
      Cases_on `leval ienv l e` >> simp[topv_def, lun_def])
  >- (rw[lenok_def] >> fs[] >> rename1 `LBin op e e'` >> Cases_on `op` >> fs[] >> simp[tree_e_def, tree_bin_def, teval_def, leval_def] >>
      Cases_on `leval ienv l e` >> simp[] >> Cases_on `leval ienv l e'` >> simp[] >>
      simp[lbin_def, topv_def, tsopv_def, tcmpv_def, tscmpv_def, tfopv_def, b2w_def])
  >> rw[lenok_def] >> fs[] >>
  qabbrev_tac `m = case e of LConst w => TLit (if w <> 0w then -1w else 0w)
                           | _ => TBin TMinus (TLit 0w) (TCmp TNe (tree_e nh e) (TLit 0w))` >>
  `teval (tenv_of ienv nh) a m = OPTION_MAP (\w. if w <> 0w then -1w else 0w) (leval ienv l e)`
    by (Cases_on `?w. e = LConst w`
        >- (fs[] >> simp[Abbr `m`, teval_def, leval_def]) >>
        `m = TBin TMinus (TLit 0w) (TCmp TNe (tree_e nh e) (TLit 0w))` by (Cases_on `e` >> fs[Abbr `m`]) >>
        simp[teval_def] >> Cases_on `leval ienv l e` >> simp[topv_def, tcmpv_def] >> rw[]) >>
  simp[tree_e_def, teval_def, leval_def] >>
  Cases_on `leval ienv l e` >> simp[] >> Cases_on `leval ienv l e'` >> simp[] >> Cases_on `leval ienv l e''` >> simp[topv_def] >>
  rw[]
QED

(* ---- Threads ---- *)

Definition tfr_def:
  tfr nh (LRun s) = TRun (tree_s nh s) /\
  tfr nh (LIter v n s) = TTest v n (tree_s nh s) /\
  tfr nh (LNext v n s) = TIncr v n (tree_s nh s)
End

Definition trel_def:
  (trel hw nh t (a : tthread) (PZero u z (c : lthread)) <=>
     u = t /\ c.ltid = t /\ ~c.ub /\ a.tcont = TZero z :: MAP (tfr nh) c.lcont /\ a.tv = c.vars /\ a.ttid = c.ltid /\ ~a.tub /\
     EVERY (frok hw nh) c.lcont) /\
  (trel hw nh t a (PBody c) <=>
     a.tcont = MAP (tfr nh) c.lcont /\ a.tv = c.vars /\ a.ttid = c.ltid /\ a.tub = c.ub /\ EVERY (frok hw nh) c.lcont)
End

Theorem tres_lres:
  a.ttid = l.ltid ==> tres (tenv_of ienv nh) ienv.lwsize a (tree_p sp) i = lres ienv l sp i
Proof
  Cases_on `sp` >> rw[tres_def, lres_def, tree_p_def, tenv_of_def]
QED

Theorem known_leval:
  known e = SOME b /\ lenok hw nh e /\ (!b. b < nh ==> w2n (ienv.llens b) <= 1073741824) ==>
  ?v. leval ienv l e = SOME v /\ ((v <> 0w) = b)
Proof
  Cases_on `e` >> simp[known_def, leval_def] >> rename1 `LBin op e1 e2` >>
  Cases_on `op` >> simp[known_def] >> Cases_on `e1` >> simp[known_def] >> Cases_on `e2` >> simp[known_def] >>
  rw[lenok_def] >> first_x_assum drule >> simp[leval_def, lbin_def, b2w_def] >> fs[WORD_LO] >> rw[]
QED

Theorem tree_body_iso:
  (!b. b < nh ==> w2n (ienv.llens b) <= 1073741824) ==>
  iso (lstep ienv) (treestep (tenv_of ienv nh) ienv.lwsize) (\t a c. trel hw nh t a (PBody c))
Proof
  strip_tac >> rw[iso_def, trel_def] >>
  `!e. lenok hw nh e ==> teval (tenv_of ienv nh) a (tree_e nh (fold e)) = leval ienv c e`
     by (rpt strip_tac >> simp[Once (GSYM fold_leval)] >> irule tree_e_correct >> simp[] >> qexists_tac `hw` >> simp[fold_lenok]) >>
  `!e b. lenok hw nh e /\ known (fold e) = SOME b ==> ?v. leval ienv c e = SOME v /\ ((v <> 0w) = b)`
     by (rpt strip_tac >> once_rewrite_tac[GSYM fold_leval] >> irule known_leval >> metis_tac[fold_lenok]) >>
  `!sp i. tres (tenv_of ienv nh) ienv.lwsize a (tree_p sp) i = lres ienv c sp i`
     by (rpt strip_tac >> irule tres_lres >> asm_rewrite_tac[]) >>
  Cases_on `c.ub` >> gvs[treestep_def, lstep_def] >>
  Cases_on `c.lcont` >> gvs[] >> Cases_on `h` >> gvs[tfr_def, frok_def] >>
  TRY (rename1 `LRun s :: _` >> Cases_on `s`) >> gvs[tree_s_def, slenok_def] >>
  TRY (rename1 `known (fold e)` >> Cases_on `known (fold e)` >> gvs[] >>
       TRY (rename1 `known (fold e) = SOME b` >> first_x_assum (qspecl_then [`e`, `b`] mp_tac) >> simp[] >> strip_tac >>
            Cases_on `b` >> gvs[])) >>
  gvs[AllCaseEqs(), tsetv_def, setvar_def, lub_def, tbad_def, tfr_def, frok_def] >> gvs[tree_s_def, slenok_def] >> rw[] >> gvs[]
QED

Theorem tree_iso:
  (!b. b < nh ==> w2n (ienv.llens b) <= 1073741824) ==>
  iso (pnext (lstep ienv) ienv.lwsize ienv.lgs) (treestep (tenv_of ienv nh) ienv.lwsize) (trel hw nh)
Proof
  strip_tac >> drule tree_body_iso >> disch_then (qspec_then `hw` strip_assume_tac) >> simp[iso_def] >> rpt gen_tac >> Cases_on `c`
  >- (simp[trel_def] >> strip_tac >> rename1 `TZero z :: _` >>
      `(tenv_of ienv nh).tgs = ienv.lgs` by simp[tenv_of_def] >>
      Cases_on `z < ienv.lwsize` >> simp[treestep_def, pnext_def, trel_def]) >>
  strip_tac >> qpat_x_assum `iso _ _ _` (mp_tac o SIMP_RULE std_ss [iso_def]) >> disch_then drule >> strip_tac >>
  simp[pnext_def] >> rpt conj_tac >> rpt strip_tac >> res_tac >> simp[amap_def]
QED

Theorem tree_correct:
  lower_kh hw k (LENGTH handles) = SOME lk /\ env = denv k bufs handles bounds ngroups gs /\ fits_ir env /\
  dispatch_ok k bufs handles bounds ngroups gs /\ n = ngroups * gs /\
  (!b. b < LENGTH handles ==> env.sizes (EL b handles) <= 1073741824) /\
  te = tenv_of (lenv_of env) (LENGTH handles) /\ tk = tree_k lk (LENGTH handles) /\
  (!h i. md (G h i) = buf_mem bufs (G h i)) /\ (!g i. k.shared <= i ==> md (S g i) = 0w) /\
  ta0 = <| ls := tinit tk te ; nb := K 0 ; m := md |> /\
  valid (treestep te k.shared) n gs ta0 sched ==>
  (!t. t < n ==> ~((exec (treestep te k.shared) ta0 sched).ls t).tub) /\
  (terminal (treestep te k.shared) n gs (exec (treestep te k.shared) ta0 sched) ==>
   write_back (exec (treestep te k.shared) ta0 sched).m bufs = dispatch k bufs handles bounds ngroups gs)
Proof
  strip_tac >>
  `(lenv_of env).lwsize = k.shared /\ (lenv_of env).lgs = gs /\ env.handles = handles` by simp[lenv_of_def, denv_def] >>
  `!b. b < LENGTH handles ==> w2n ((lenv_of env).llens b) <= 1073741824`
    by (rpt strip_tac >> first_x_assum drule >> simp[lenv_of_def] >> strip_tac >> irule LESS_EQ_TRANS >>
        qexists_tac `env.sizes (EL b handles)` >> simp[] >> irule MOD_LESS_EQ >> simp[]) >>
  `slenok hw (LENGTH handles) lk.lbody`
    by (qpat_x_assum `lower_kh _ _ _ = _` mp_tac >> simp[lower_kh_def, LET_THM] >> strip_tac >> gvs[] >> metis_tac[lower_s_lenok]) >>
  `iso (pnext (lstep (lenv_of env)) k.shared gs) (treestep te k.shared) (trel hw (LENGTH handles))` by metis_tac[tree_iso] >>
  qspecl_then [`tinit tk te`, `treestep te k.shared`, `\a. a.tub`, `trel hw (LENGTH handles)`] mp_tac
    (Q.GENL [`tl0`, `tn`, `bad`, `Q`] (INST_TYPE [alpha |-> ``:tthread``] (SPEC_ALL iso_correct))) >>
  BETA_TAC >> impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (rpt strip_tac >> qpat_x_assum `te = _` SUBST1_TAC >> qpat_x_assum `tk = _` SUBST1_TAC >>
          simp[trel_def, tinit_def, linit_def, tenv_of_def, tree_k_def, tfr_def, frok_def])
      >> rpt gen_tac >> Cases_on `p` >> simp[trel_def] >> metis_tac[]) >>
  disch_then ACCEPT_TAC
QED
