(* The MSL backend against the IR (docs/design/graphics.md, "Backends").

   msl_s maps each IR construct to one MSL construct, so an MSL thread takes its IR thread's steps one for one (msl_iso). In front of
   the body, an MSL thread zeroes its stride of the threadgroup array and waits at a barrier, which is the prologue of gpuPrologue
   (mzero_iso). With lower_correct, prologue_runs and sim_dispatch these give msl_correct: whatever the threadgroup memory holds at
   the start, no MSL thread reaches an undefined step, and a finished dispatch writes back what FahrGPU's dispatch does,
   for the integer code (lower_kh F) and for the GPU's own float add, sub and mul where exact (lower_kh T). What this rests on below
   the line is the reading of MSL in gpuMsl, with the device rounding to nearest even for lower_kh T. *)
Theory gpuMslProof
Ancestors
  gpuMachine gpuSched gpuBackend gpuLir gpuSoft gpuLower gpuPrologue gpuIso gpuMsl words list arithmetic combin
Libs
  wordsLib

(* What the dispatch binds, as MSL sees it: the info buffer holds the lengths of the nh buffers, then the bounds. *)
Definition menv_of_def:
  menv_of (ienv : lenv) nh =
    <| mhandles := ienv.lhandles ;
       minfo := (\i. if i < nh then ienv.llens i else ienv.lbounds (i - nh)) ;
       mlens := (\b. w2n (ienv.llens b)) ;
       mgs := ienv.lgs ; mngroups := ienv.lngroups |>
End

(* An IR expression reads only the lengths of bound buffers, and uses the float instructions only for a target trusted with them (hw).
   MSL takes every one (lenok T); gpuTreeProof's WGSL takes them only with hw. *)
Definition lenok_def:
  (lenok hw nh (LLen b) <=> b < nh) /\
  (lenok hw nh (LUn op e) <=> lenok hw nh e) /\
  (lenok hw nh (LBin op a b) <=> (hw \/ op <> LFAdd /\ op <> LFSub /\ op <> LFMul) /\ lenok hw nh a /\ lenok hw nh b) /\
  (lenok hw nh (LSel c a b) <=> lenok hw nh c /\ lenok hw nh a /\ lenok hw nh b) /\
  (lenok hw nh _ <=> T)
End

Definition slenok_def:
  (slenok hw nh (LSet v e) <=> lenok hw nh e) /\
  (slenok hw nh (LLoad v p e) <=> lenok hw nh e) /\
  (slenok hw nh (LStore p e1 e2) <=> lenok hw nh e1 /\ lenok hw nh e2) /\
  (slenok hw nh (LAtomic op p e1 e2) <=> lenok hw nh e1 /\ lenok hw nh e2) /\
  (slenok hw nh (LSeq s1 s2) <=> slenok hw nh s1 /\ slenok hw nh s2) /\
  (slenok hw nh (LIf e s1 s2) <=> lenok hw nh e /\ slenok hw nh s1 /\ slenok hw nh s2) /\
  (slenok hw nh (LFor v e s) <=> lenok hw nh e /\ slenok hw nh s) /\
  (slenok hw nh _ <=> T)
End

Definition frok_def:
  (frok hw nh (LRun s) <=> slenok hw nh s) /\
  (frok hw nh (LIter v n s) <=> slenok hw nh s) /\
  (frok hw nh (LNext v n s) <=> slenok hw nh s)
End

Definition mfr_def:
  mfr nh (LRun s) = MRun (msl_s nh s) /\
  mfr nh (LIter v n s) = MTest v n (msl_s nh s) /\
  mfr nh (LNext v n s) = MIncr v n (msl_s nh s)
End

(* An MSL thread past its prologue and an IR thread, in step. *)
Definition mrel_def:
  mrel nh (m : mthread) (l : lthread) <=>
    m.mcont = MAP (mfr nh) l.lcont /\ m.mv = l.vars /\ m.mtid = l.ltid /\ m.mub = l.ub /\ EVERY (frok T nh) l.lcont
End

Theorem msl_e_correct:
  !e. lenok T nh e /\ m.mv = l.vars /\ m.mtid = l.ltid ==> meval (menv_of ienv nh) m (msl_e nh e) = leval ienv l e
Proof
  Induct >> rw[lenok_def] >> TRY (Cases_on `l0`) >> TRY (Cases_on `l1`) >>
  rw[msl_e_def, meval_def, leval_def] >> rfs[] >>
  rw[menv_of_def, mbuiltin_def, lun_def] >>
  TRY (Cases_on `leval ienv l e` >> simp[]) >>
  TRY (Cases_on `leval ienv l e'` >> simp[]) >>
  TRY (Cases_on `leval ienv l e''` >> simp[]) >>
  rw[lbin_def, mopv_def, msopv_def, mcmpv_def, mscmpv_def, mfopv_def, b2w_def, lun_def]
QED

Theorem lenok_T:
  !e. lenok hw nh e ==> lenok T nh e
Proof
  Induct >> rw[lenok_def]
QED

Theorem slenok_T:
  !s. slenok hw nh s ==> slenok T nh s
Proof
  Induct >> rw[slenok_def] >> metis_tac[lenok_T]
QED

Theorem mres_lres:
  m.mtid = l.ltid ==> mres (menv_of ienv nh) ienv.lwsize m (msl_p sp) i = lres ienv l sp i
Proof
  Cases_on `sp` >> rw[mres_def, lres_def, msl_p_def, menv_of_def]
QED

(* The IR's step and MSL's, related. *)
Theorem msl_iso:
  iso (lstep ienv) (mstep (menv_of ienv nh) ienv.lwsize) (\t m l. mrel nh m l)
Proof
  rw[iso_def, mrel_def] >>
  `!e. lenok T nh e ==> meval (menv_of ienv nh) m (msl_e nh e) = leval ienv l e`
     by (rpt strip_tac >> irule msl_e_correct >> asm_rewrite_tac[]) >>
  `!sp i. mres (menv_of ienv nh) ienv.lwsize m (msl_p sp) i = lres ienv l sp i`
     by (rpt strip_tac >> irule mres_lres >> asm_rewrite_tac[]) >>
  Cases_on `l.ub` >> gvs[mstep_def, lstep_def] >>
  Cases_on `l.lcont` >> gvs[] >> Cases_on `h` >> gvs[mfr_def, frok_def] >>
  TRY (rename1 `LRun s :: _` >> Cases_on `s`) >> gvs[msl_s_def, slenok_def] >>
  gvs[AllCaseEqs(), msetv_def, setvar_def, lub_def, mfr_def, frok_def] >> gvs[msl_s_def, slenok_def] >> rw[] >> gvs[]
QED

(* ---- The prologue ---- *)

Definition nozero_def:
  nozero (c : mframe list) <=> EVERY (\f. !z. f <> MZero z) c
End

(* A full MSL thread and the prologue of gpuPrologue around the MSL thread without its prologue. *)
Definition mpro_def:
  mpro (t : num) (m : mthread) (p : mthread pth) <=>
    (?z c. m.mcont = MZero z :: c /\ p = PZero t z (m with mcont := c) /\ m.mtid = t /\ ~m.mub /\ nozero c) \/
    (p = PBody m /\ nozero m.mcont)
End

Theorem mstep_nozero:
  nozero m.mcont ==>
  (!x. mstep env tg m = ALocal x ==> nozero x.mcont) /\
  (!l k. mstep env tg m = ARead l k ==> !v. nozero (k v).mcont) /\
  (!l f x. mstep env tg m = AUpdate l f x ==> nozero x.mcont) /\
  (!x. mstep env tg m = ABar x ==> nozero x.mcont)
Proof
  rw[nozero_def] >> Cases_on `m.mub` >> fs[mstep_def] >> Cases_on `m.mcont` >> fs[] >>
  Cases_on `h` >> fs[] >> TRY (Cases_on `m'`) >> gvs[AllCaseEqs(), msetv_def]
QED

Theorem mzero_iso:
  iso (pnext (mstep env tg) tg env.mgs) (mstep env tg) mpro
Proof
  rw[iso_def, mpro_def] >>
  TRY (gvs[mstep_def, pnext_def, amap_def] >> Cases_on `z < tg` >> gvs[] >> NO_TAC) >>
  drule mstep_nozero >> strip_tac >> gvs[pnext_def, amap_def] >> metis_tac[]
QED

(* ---- From the lowering ---- *)

Theorem lower_sim:
  fits_ir env ==>
  sim (kstep env) (lstep (lenv_of env)) (\t a b. ?b0. lrel cb env t a b0 /\ norm (kstep env) b0 b)
Proof
  strip_tac >> qspecl_then [`lstep (lenv_of env)`, `kstep env`, `trank env`, `lrel cb env`] mp_tac (GEN_ALL lsim_sim) >>
  impl_tac >- (conj_tac >- simp[kstep_ranked] >> irule lower_lsim >> simp[]) >> simp[]
QED

Theorem nseq_slenok[simp]:
  slenok hw nh (nseq a b) <=> slenok hw nh a /\ slenok hw nh b
Proof
  Cases_on `a` >> Cases_on `b` >> rw[nseq_def, slenok_def]
QED

Theorem slenok_roots[local]:
  !n. slenok hw nh (roots n t s) <=> (n = 0 \/ slenok hw nh (root t)) /\ slenok hw nh s
Proof
  Induct >> rw[roots_def, slenok_def] >> metis_tac[]
QED

val block_defs = [slenok_def, lenok_def, slenok_roots, hadd_b_def, hsub_b_def, hmul_b_def, erng_def, infq_def, eqc_def, lo16_def, hi16_def, key_def, fsgn_b_def, fsqrt_b_def, ftoi_b_def,
                  itof_b_def, fadd_b_def, fsub_b_def, fmul_b_def, fdiv_b_def, fcmp_b_def, rnd_b_def, mags_def, mulm_def, divm_def,
                  digit_def, sqrtm_def, root_def, addm_def, unpack_def, unfin_def, norm_def, nst_def];

Theorem soft_slenok:
  (soft_un op = SOME blk ==> slenok hw nh (blk t)) /\ (soft_bin hw bop = SOME blk ==> slenok hw nh (blk t))
Proof
  conj_tac >- (Cases_on `op` >> rw[soft_un_def] >> simp block_defs) >>
  Cases_on `bop` >> Cases_on `hw` >> rw[soft_bin_def] >> simp block_defs
QED

Theorem lower_e_lenok:
  !e t p x t1. lower_e hw rb cb t e = SOME (p, x, t1) ==> slenok hw nh p /\ lenok hw nh x
Proof
  Induct >> simp[lower_e_def, AllCaseEqs()] >> rpt gen_tac >> strip_tac >> gvs[slenok_def, lenok_def] >> res_tac >> simp[] >>
  TRY (metis_tac[soft_slenok]) >>
  TRY (Cases_on `u`) >> TRY (Cases_on `b`) >> gvs[lower_un_def, lower_bin_def, soft_un_def, soft_bin_def, scase_def, eq0_def, lenok_def]
QED

Theorem lower_e2_lenok:
  lower_e2 hw rb cb e1 e2 = SOME (p, x, v) ==> slenok hw nh p /\ lenok hw nh x /\ lenok hw nh v
Proof
  rw[lower_e2_def, AllCaseEqs()] >> imp_res_tac lower_e_lenok >> simp[]
QED

Theorem lower_s_lenok:
  !s d ls. lower_s hw rb cb nh ws d s = SOME ls ==> slenok hw nh ls
Proof
  `!sp lsp x. lspace_of nh sp = SOME lsp /\ lenok hw nh x ==> lenok hw nh (inside ws lsp x)`
    by (Cases >> rw[lspace_of_def, inside_def, len_of_def, lenok_def] >> simp[lenok_def, len_of_def]) >>
  Induct >> simp[lower_s_def, AllCaseEqs()] >> rpt strip_tac >> gvs[slenok_def, lenok_def] >>
  metis_tac[lower_e_lenok, lower_e2_lenok]
QED

(* ---- What an MSL thread past its prologue may touch ---- *)

Theorem mstep_tid:
  (mstep env tg m = ALocal x ==> x.mtid = m.mtid) /\
  (mstep env tg m = ARead l k ==> !v. (k v).mtid = m.mtid) /\
  (mstep env tg m = AUpdate l f x ==> x.mtid = m.mtid) /\
  (mstep env tg m = ABar x ==> x.mtid = m.mtid)
Proof
  rpt conj_tac >> rpt strip_tac >> gvs[mstep_def, AllCaseEqs(), msetv_def]
QED

Theorem mres_S[local]:
  mres env tg m p i = SOME (S g j) ==> g = m.mtid DIV env.mgs /\ j < tg
Proof
  Cases_on `p` >> rw[mres_def]
QED

Theorem msl_local_ok:
  local_ok (mstep env tg) (\t a. a.mtid = t /\ nozero a.mcont) tg env.mgs
Proof
  rw[local_ok_def] >> imp_res_tac mstep_tid >> imp_res_tac mstep_nozero >> simp[] >>
  gvs[mstep_def, AllCaseEqs()] >> imp_res_tac mres_S >> simp[]
QED

(* ---- The MSL backend's correctness ---- *)

Definition msl_k_def:
  msl_k (lk : lkernel) nh = <| mbufs := nh ; mtg := lk.lshared ; mbody := msl_s nh lk.lbody |>
End

(* An MSL thread past its prologue, at the start of its body. *)
Definition mbody_def:
  mbody mk t = <| mcont := [MRun mk.mbody] ; mv := K 0w ; mtid := t ; mub := F |>
End

Theorem write_back_G:
  (!h i. m1 (G h i) = m2 (G h i)) ==> write_back m1 bufs = write_back m2 bufs
Proof
  rw[write_back_def] >> fs[]
QED

Theorem msl_correct:
  lower_kh hw k (LENGTH handles) = SOME lk /\ env = denv k bufs handles bounds ngroups gs /\ fits_ir env /\
  dispatch_ok k bufs handles bounds ngroups gs /\ n = ngroups * gs /\
  me = menv_of (lenv_of env) (LENGTH handles) /\ mk = msl_k lk (LENGTH handles) /\
  (!h i. md (G h i) = buf_mem bufs (G h i)) /\ (!g i. k.shared <= i ==> md (S g i) = 0w) /\
  ta0 = <| ls := minit mk me ; nb := K 0 ; m := md |> /\
  valid (mstep me k.shared) n gs ta0 sched ==>
  (!t. t < n ==> ~((exec (mstep me k.shared) ta0 sched).ls t).mub) /\
  (terminal (mstep me k.shared) n gs (exec (mstep me k.shared) ta0 sched) ==>
   write_back (exec (mstep me k.shared) ta0 sched).m bufs = dispatch k bufs handles bounds ngroups gs)
Proof
  strip_tac >>
  qabbrev_tac `nh = LENGTH handles` >> qabbrev_tac `ws = k.shared` >>
  qabbrev_tac `ms = mstep me ws` >> qabbrev_tac `pn = pnext ms ws gs` >>
  `env.handles = handles /\ env.wsize = ws /\ env.gs = gs` by simp[denv_def, Abbr `ws`] >>
  `0 < gs` by (qpat_x_assum `fits_ir _` mp_tac >> simp[fits_ir_def]) >>
  `me.mgs = gs /\ (lenv_of env).lwsize = ws` by simp[menv_of_def, lenv_of_def] >>
  `lk.lshared = ws /\ ?rb cb. lower_s hw rb cb nh ws 0 k.body = SOME lk.lbody`
    by (qpat_x_assum `lower_kh _ _ _ = _` mp_tac >> simp[lower_kh_def, LET_THM, Abbr `ws`, Abbr `nh`] >> strip_tac >> gvs[] >>
        metis_tac[]) >>
  (* the full threads, and the prologue around the threads past it *)
  qabbrev_tac `sw0 = <| ls := (\t. PZero t (t MOD gs) (mbody mk t)) ; nb := K 0 ; m := md |>` >>
  `iso (pnext (mstep me ws) ws me.mgs) (mstep me ws) mpro` by rewrite_tac[mzero_iso] >>
  `iso pn ms mpro` by (qpat_x_assum `iso _ _ mpro` mp_tac >> asm_rewrite_tac[] >> simp[Abbr `pn`, Abbr `ms`]) >>
  `!t. t < n ==> mpro t (ta0.ls t) (sw0.ls t)` by rw[Abbr `sw0`, mpro_def, minit_def, mbody_def, msl_k_def, nozero_def] >>
  `valid pn n gs sw0 sched /\ (!t. t < n ==> mpro t ((exec ms ta0 sched).ls t) ((exec pn sw0 sched).ls t)) /\
   (exec ms ta0 sched).nb = (exec pn sw0 sched).nb /\ (exec ms ta0 sched).m = (exec pn sw0 sched).m`
    by (irule iso_runs >> simp[Abbr `sw0`] >> metis_tac[]) >>
  (* the prologue gone *)
  qabbrev_tac `iv = \t (a : mthread). a.mtid = t /\ nozero a.mcont` >>
  qabbrev_tac `st0 = <| ls := mbody mk ; nb := K 0 ; m := buf_mem bufs |>` >>
  `prel ms iv ws gs n (mbody mk) sw0 st0`
    by (simp[Abbr `sw0`, Abbr `st0`] >> irule prologue_init >>
        rw[Abbr `iv`, mbody_def, nozero_def, buf_mem_def] >> Cases_on `l` >> fs[]) >>
  `local_ok ms iv ws gs`
    by (`local_ok (mstep me ws) (\t a. a.mtid = t /\ nozero a.mcont) ws me.mgs` by rewrite_tac[msl_local_ok] >>
        rfs[Abbr `ms`, Abbr `iv`]) >>
  `?l. valid ms n gs st0 l /\ prel ms iv ws gs n (mbody mk) (exec pn sw0 sched) (exec ms st0 l)`
    by (qpat_x_assum `Abbrev (pn = _)` (fn th => assume_tac th >> SUBST_ALL_TAC (REWRITE_RULE [markerTheory.Abbrev_def] th)) >>
        irule prologue_runs >> asm_rewrite_tac[] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
        TRY (qexists_tac `ngroups` >> simp[] >> NO_TAC) >> rw[Abbr `iv`, mbody_def, nozero_def]) >>
  (* the threads past the prologue against FahrGPU *)
  qabbrev_tac `R = \t a b. ?b0. lrel (sregs k.body + 1) env t a b0 /\ norm (kstep env) b0 b` >>
  `sim (kstep env) (lstep (lenv_of env)) R`
    by (simp[Abbr `R`] >> irule lower_sim >> qpat_x_assum `fits_ir _` mp_tac >> asm_rewrite_tac[]) >>
  `iso (lstep (lenv_of env)) (mstep (menv_of (lenv_of env) nh) (lenv_of env).lwsize) (\t m l. mrel nh m l)`
    by rewrite_tac[msl_iso] >>
  `iso (lstep (lenv_of env)) ms (\t m l. mrel nh m l)`
    by (qpat_x_assum `iso (lstep _) _ _` mp_tac >> asm_rewrite_tac[] >> simp[Abbr `ms`]) >>
  qabbrev_tac `R' = \t a b. ?c. mrel nh a c /\ R t c b` >>
  `sim (kstep env) ms R'`
    by (qpat_assum `sim _ (lstep _) R` (fn th1 => qpat_assum `iso (lstep _) ms _` (fn th2 =>
          mp_tac (MATCH_MP sim_iso (CONJ th1 th2)))) >> simp[Abbr `R'`]) >>
  `!x. ?y. norm (kstep env) x y` by (irule norm_exists >> qexists_tac `trank env` >> rewrite_tac[kstep_ranked]) >>
  `!t. ?b. norm (kstep env) (init_thread k t) b /\ R' t (mbody mk t) b`
    by (gen_tac >> qpat_assum `!x. ?y. _` (qspec_then `init_thread k t` strip_assume_tac) >>
        qexists_tac `y` >> asm_rewrite_tac[] >> simp[Abbr `R'`, Abbr `R`] >> qexists_tac `linit lk t` >>
        rw[mrel_def, mbody_def, msl_k_def, linit_def, mfr_def, frok_def]
        >- (qpat_assum `lower_s _ _ _ _ _ _ _ = _` assume_tac >> drule lower_s_lenok >> metis_tac[slenok_T]) >>
        qexists_tac `init_thread k t` >> qpat_x_assum `env = _` (assume_tac o SYM) >> asm_rewrite_tac[] >>
        `lrel (sregs k.body + 1) env t (linit lk t) (init_thread k t)` by (irule lower_init_h >> simp[Abbr `nh`] >> metis_tac[]) >>
        fs[linit_def]) >>
  conj_tac
  >- ((* no thread reaches an undefined step *)
      rpt strip_tac >> first_x_assum drule >> rewrite_tac[mpro_def] >> strip_tac >> fs[] >>
      `srel R' n st0 <| ls := (\t. @b. norm (kstep env) (init_thread k t) b /\ R' t (mbody mk t) b) ;
                        nb := K 0 ; m := buf_mem bufs |>`
        by (rw[srel_def, Abbr `st0`] >> SELECT_ELIM_TAC >> metis_tac[]) >>
      qpat_assum `sim _ ms R'` (fn th1 => qpat_assum `srel R' n st0 _` (fn th2 => qpat_assum `valid ms n gs st0 l` (fn th3 =>
        mp_tac (MATCH_MP sim_reach (LIST_CONJ [th1, th2, th3]))))) >>
      disch_then (qspec_then `t` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      qpat_x_assum `prel _ _ _ _ _ _ _ (exec _ _ _)` (strip_assume_tac o REWRITE_RULE [prel_def]) >>
      qpat_x_assum `!t. t < n ==> (?z. _) \/ _` (qspec_then `t` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      strip_tac >> qpat_x_assum `(exec pn sw0 sched).ls t = PBody _` (fn th => fs[th]) >>
      qpat_x_assum `R' _ _ _` mp_tac >> qunabbrev_tac `R'` >> qunabbrev_tac `R` >> BETA_TAC >> strip_tac >>
      fs[mrel_def, lrel_def] >> qpat_x_assum `a = _` SUBST_ALL_TAC >> fs[]) >>
  (* a finished dispatch *)
  strip_tac >>
  `terminal pn n gs (exec pn sw0 sched)`
    by (qpat_assum `iso pn ms mpro` (fn a => qpat_assum `!t. t < n ==> mpro t ((exec ms ta0 sched).ls t) _` (fn b =>
          qpat_assum `(exec ms ta0 sched).nb = _` (fn c => qpat_assum `(exec ms ta0 sched).m = _` (fn d =>
          qpat_assum `terminal ms n gs _` (fn e => ACCEPT_TAC (MATCH_MP iso_terminal (LIST_CONJ [a, b, c, d, e])))))))) >>
  qpat_assum `Abbrev (pn = _)` (fn ab => qpat_assum `prel _ _ _ _ _ _ (exec _ _ _) _` (fn a => qpat_assum `terminal pn _ _ _` (fn b =>
    strip_assume_tac (MATCH_MP prologue_terminal (CONJ a (CONV_RULE (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV
      (REWR_CONV (REWRITE_RULE [markerTheory.Abbrev_def] ab)))))) b)))))) >>
  qspecl_then [`ms`, `mbody mk`, `st0`, `l`, `ngroups`, `n`, `k`, `handles`, `gs`, `env`, `bufs`, `bounds`, `R'`]
    mp_tac (GEN_ALL (INST_TYPE [alpha |-> ``:mthread``] sim_dispatch)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[Abbr `st0`]) >>
  strip_tac >> qpat_x_assum `write_back _ _ = dispatch _ _ _ _ _ _` (SUBST1_TAC o SYM) >> irule write_back_G >>
  qpat_x_assum `prel _ _ _ _ _ _ (exec _ _ _) _` (mp_tac o REWRITE_RULE [prel_def]) >> simp[]
QED
