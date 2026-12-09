(* Workgroup memory that starts undefined (docs/design/graphics.md, "What exactness costs on a GPU").

   FahrGPU's workgroup memory starts at 0; MSL's threadgroup memory, and SPIR-V's Workgroup variables without an initializer, start
   undefined. So a backend for them begins every thread with a prologue: thread t stores 0 to words t mod gs, t mod gs + gs, ... of
   its workgroup's memory, below its size ws, then waits at a barrier. `prologue_runs` says that is enough: whatever the workgroup words
   hold at the start, every interleaving of threads that run the prologue and then a thread model tn is matched by an interleaving of
   tn alone from memory whose workgroup words are 0, the buffers equal throughout; and when the first cannot go on, neither can the
   second. It needs only that tn's threads touch workgroup words of their own workgroup below ws, which `kstep_local` gives for
   anything that simulates FahrGPU. *)
Theory gpuPrologue
Ancestors
  gpuMachine gpuSched gpuBackend list arithmetic combin
Libs
  wordsLib

(* A thread in its prologue, PZero t z a (thread t, next word z, then a), or past it. *)
Datatype: pth = PZero num num 'a | PBody 'a
End

Definition amap_def:
  amap f ADone = ADone /\
  amap f (ALocal x) = ALocal (f x) /\
  amap f (ARead l k) = ARead l (f o k) /\
  amap f (AUpdate l g x) = AUpdate l g (f x) /\
  amap f (ABar x) = ABar (f x)
End

Definition pnext_def:
  pnext tn ws gs (PZero t z a) =
    (if z < ws then AUpdate (S (t DIV gs) z) (K 0w) (PZero t (z + gs) a) else ABar (PBody a)) /\
  pnext tn ws gs (PBody a) = amap PBody (tn a)
End

Definition is_body_def:
  is_body (PBody a) = T /\ is_body (PZero t z a) = F
End

(* Word i of workgroup g has been zeroed by the thread whose stride it is in. *)
Definition zeroed_def:
  zeroed n gs (sw : 'a pth sys) g i <=>
    ?t z a. t < n /\ t DIV gs = g /\ sw.ls t = PZero t z a /\ i MOD gs = t MOD gs /\ i < z
End

(* A run with the prologue and one without, related. iv t a says what tn's thread t may touch. *)
Definition prel_def:
  prel tn iv ws gs n ti (sw : 'a pth sys) (st : 'a sys) <=>
    (!t. t < n ==>
       (?z. sw.ls t = PZero t z (ti t) /\ st.ls t = ti t /\ sw.nb t = 0 /\ st.nb t = 0 /\ z MOD gs = t MOD gs) \/
       (?a. sw.ls t = PBody a /\ st.ls t = a /\ sw.nb t = st.nb t + 1 /\ iv t a)) /\
    (!h i. sw.m (G h i) = st.m (G h i)) /\
    (!g i. ws <= i ==> sw.m (S g i) = st.m (S g i)) /\
    (!g. (?t. t < n /\ t DIV gs = g /\ is_body (sw.ls t)) ==>
         (!i. i < ws ==> sw.m (S g i) = st.m (S g i)) /\
         (!u z a. u < n /\ u DIV gs = g /\ sw.ls u = PZero u z a ==> ws <= z)) /\
    (!g. (!t. t < n /\ t DIV gs = g ==> ~is_body (sw.ls t)) ==>
         !i. i < ws ==> st.m (S g i) = 0w /\ (zeroed n gs sw g i ==> sw.m (S g i) = 0w))
End

(* What tn's threads may do: iv holds of every thread at the start and after every step, and a thread it holds of touches only its own
   workgroup's words below ws. *)
Definition local_ok_def:
  local_ok tn iv ws gs <=>
    !t a. iv t a ==>
      (!x. tn a = ALocal x ==> iv t x) /\
      (!l k. tn a = ARead l k ==> !v. iv t (k v)) /\
      (!l f x. tn a = AUpdate l f x ==> iv t x) /\
      (!x. tn a = ABar x ==> iv t x) /\
      (!g i k. tn a = ARead (S g i) k ==> g = t DIV gs /\ i < ws) /\
      (!g i f x. tn a = AUpdate (S g i) f x ==> g = t DIV gs /\ i < ws)
End

(* Inside a stride of gs from z, z is the only word in z's stride. *)
Theorem mult_eq[local]:
  !p q (gs:num). 0 < gs /\ p * gs < q * gs + gs /\ q * gs <= p * gs ==> p = q
Proof
  rpt strip_tac >> `p * gs < (q + 1) * gs` by (rewrite_tac[RIGHT_ADD_DISTRIB, MULT_LEFT_1] >> first_assum ACCEPT_TAC) >>
  `p < q + 1 /\ q <= p` by fs[LT_MULT_RCANCEL, LE_MULT_RCANCEL] >> decide_tac
QED

Theorem stride_eq[local]:
  0 < gs /\ z <= i /\ i < z + gs /\ i MOD gs = z MOD gs ==> i = z
Proof
  strip_tac >>
  `i = i DIV gs * gs + i MOD gs /\ z = z DIV gs * gs + z MOD gs` by metis_tac[DIVISION] >>
  (`i DIV gs = z DIV gs` suffices_by metis_tac[]) >>
  irule mult_eq >> qexists_tac `gs` >> simp[] >> irule DIV_LE_MONOTONE >> simp[]
QED

(* A thread of the prologue stores 0 to its next word: its workgroup has no thread past the prologue, since one would mean every
   prologue thread of the workgroup had finished its stores. *)
Theorem prologue_zero[local]:
  0 < gs /\ prel tn iv ws gs n ti sw st /\ t < n /\ sw.ls t = PZero t z (ti t) /\ z < ws ==>
  prel tn iv ws gs n ti (tstep (pnext tn ws gs) t sw) st
Proof
  strip_tac >> simp[tstep_def, pnext_def] >>
  `!u. u < n /\ u DIV gs = t DIV gs ==> ~is_body (sw.ls u)`
    by (CCONTR_TAC >> fs[prel_def] >>
        qpat_x_assum `!g. (?t. _) ==> _` (qspec_then `t DIV gs` mp_tac) >>
        impl_tac >- (qexists_tac `u` >> asm_rewrite_tac[]) >>
        strip_tac >> first_x_assum (qspecl_then [`t`, `z`, `ti t`] mp_tac) >> asm_rewrite_tac[] >> decide_tac) >>
  `z MOD gs = t MOD gs`
    by (qpat_assum `prel _ _ _ _ _ _ _ _` (fn th => qspec_then `t` mp_tac (CONJUNCT1 (REWRITE_RULE [prel_def] th))) >>
        asm_rewrite_tac[] >> rw[] >> fs[]) >>
  rewrite_tac[prel_def] >> qpat_assum `prel _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [prel_def]) >>
  simp[combinTheory.APPLY_UPDATE_THM] >> rpt conj_tac
  >- ((* the threads *)
      rpt strip_tac >> Cases_on `t = t'` >> asm_rewrite_tac[]
      >- (qpat_x_assum `t = t'` SUBST_ALL_TAC >>
          qpat_assum `!t. t < n ==> (?z. _) \/ _` (qspec_then `t'` mp_tac) >>
          impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> fs[] >> simp[ADD_MODULUS_LEFT])
      >> qpat_assum `!t. t < n ==> (?z. _) \/ _` (qspec_then `t'` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> asm_rewrite_tac[] >> simp[])
  >- ((* workgroups with a thread past the prologue: not t's *)
      rpt gen_tac >> strip_tac >> `t' <> t` by (CCONTR_TAC >> fs[is_body_def]) >> fs[] >>
      `g <> t DIV gs` by (strip_tac >> res_tac >> fs[]) >>
      qpat_x_assum `!g. (?t. _) ==> _` (qspec_then `g` mp_tac) >>
      impl_tac >- (qexists_tac `t'` >> asm_rewrite_tac[]) >> strip_tac >>
      rw[] >> res_tac >> fs[])
  >> (* workgroups without: the word stored is zeroed now *)
  rpt gen_tac >> strip_tac >>
  `!u. u < n /\ u DIV gs = g ==> ~is_body (sw.ls u)`
    by (rpt strip_tac >> Cases_on `t = u`
        >- (qpat_x_assum `t = u` SUBST_ALL_TAC >> qpat_x_assum `is_body _` mp_tac >> asm_rewrite_tac[is_body_def])
        >> qpat_x_assum `!t'. t' < n /\ t' DIV gs = g ==> _` (qspec_then `u` mp_tac) >> asm_rewrite_tac[]) >>
  qpat_x_assum `!g. (!t. _) ==> _` (qspec_then `g` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  gen_tac >> strip_tac >> conj_tac >- (res_tac >> asm_rewrite_tac[]) >>
  rewrite_tac[zeroed_def] >> simp[combinTheory.APPLY_UPDATE_THM] >> strip_tac >>
  `zeroed n gs sw g i \/ (t DIV gs = g /\ z = i)` suffices_by (rw[] >> res_tac >> fs[]) >>
  Cases_on `t = t'`
  >- (qpat_x_assum `t = t'` (SUBST_ALL_TAC o SYM) >> fs[] >> Cases_on `i < z`
      >- (disj1_tac >> rewrite_tac[zeroed_def] >> qexistsl_tac [`t`, `z`, `ti t`] >> asm_rewrite_tac[])
      >> disj2_tac >> irule (GSYM stride_eq) >> conj_tac >- decide_tac >>
      qexists_tac `gs` >> asm_rewrite_tac[] >> rpt conj_tac >> TRY decide_tac)
  >> disj1_tac >> rewrite_tac[zeroed_def] >> qexistsl_tac [`t'`, `z'`, `a`] >> rfs[] >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >> asm_rewrite_tac[]
QED

(* A thread of the prologue passes its barrier: every prologue thread of its workgroup has finished its stores, so every word below ws
   of the workgroup has been zeroed, and is the word of the run without the prologue. *)
Theorem prologue_pass[local]:
  0 < gs /\ n = ng * gs /\ prel tn iv ws gs n ti sw st /\ (!t. t < n ==> iv t (ti t)) /\ t < n /\
  sw.ls t = PZero t z (ti t) /\ ws <= z /\ can_pass (pnext tn ws gs) n gs sw t ==>
  prel tn iv ws gs n ti (tstep (pnext tn ws gs) t sw) st
Proof
  strip_tac >> `~(z < ws)` by decide_tac >> simp[tstep_def, pnext_def] >>
  qpat_assum `prel _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [prel_def]) >>
  `sw.nb t = 0 /\ st.nb t = 0 /\ st.ls t = ti t`
    by (qpat_assum `!t. t < n ==> (?z. _) \/ _` (qspec_then `t` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
        strip_tac >> fs[]) >>
  `!u z' a. u < n /\ u DIV gs = t DIV gs /\ sw.ls u = PZero u z' a ==> ws <= z'`
    by (rpt strip_tac >>
        `sw.nb u = 0` by (qpat_assum `!t. t < n ==> (?z. _) \/ _` (qspec_then `u` mp_tac) >>
                          impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> fs[]) >>
        qpat_x_assum `can_pass _ _ _ _ _` (mp_tac o REWRITE_RULE [can_pass_def]) >>
        disch_then (qspec_then `u` mp_tac) >> asm_rewrite_tac[pnext_def] >>
        Cases_on `z' < ws` >> asm_rewrite_tac[is_bar_def] >> simp[is_bar_def]) >>
  `!i. i < ws ==> sw.m (S (t DIV gs) i) = st.m (S (t DIV gs) i)`
    by (gen_tac >> strip_tac >> Cases_on `?u. u < n /\ u DIV gs = t DIV gs /\ is_body (sw.ls u)`
        >- (qpat_x_assum `!g. (?t. _) ==> _` (qspec_then `t DIV gs` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
            strip_tac >> res_tac) >>
        qpat_x_assum `!g. (!t. _) ==> _` (qspec_then `t DIV gs` mp_tac) >> impl_tac >- metis_tac[] >>
        disch_then (qspec_then `i` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
        `zeroed (ng * gs) gs sw (t DIV gs) i` suffices_by (strip_tac >> res_tac >> asm_rewrite_tac[]) >>
        rewrite_tac[zeroed_def] >> qabbrev_tac `u = t DIV gs * gs + i MOD gs` >> `i MOD gs < gs` by simp[] >>
        `t DIV gs < ng` by (`t < ng * gs` by metis_tac[] >> fs[DIV_LT_X]) >>
        `(t DIV gs + 1) * gs <= ng * gs` by fs[LE_MULT_RCANCEL] >>
        `u < ng * gs` by (qpat_x_assum `(_ + 1) * _ <= _` mp_tac >> rewrite_tac[RIGHT_ADD_DISTRIB, MULT_LEFT_1] >>
                          simp[Abbr `u`]) >>
        `u DIV gs = t DIV gs /\ u MOD gs = i MOD gs` by simp[Abbr `u`, DIV_MULT, MOD_MULT] >>
        `u < n` by (qpat_assum `n = _` (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC) >>
        qpat_assum `!t. t < n ==> (?z. _) \/ _` (qspec_then `u` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
        strip_tac
        >- (qexistsl_tac [`u`, `z'`, `ti u`] >> asm_rewrite_tac[] >> (`ws <= z'` suffices_by (strip_tac >> decide_tac)) >>
            qpat_assum `!u z a. u < n /\ u DIV gs = t DIV gs /\ sw.ls u = PZero u z a ==> ws <= z` irule >>
            qexistsl_tac [`ti u`, `u`] >> asm_rewrite_tac[]) >>
        (`F` suffices_by rewrite_tac[]) >> qpat_x_assum `~?u. _` mp_tac >> rewrite_tac[] >>
        qexists_tac `u` >> asm_rewrite_tac[is_body_def]) >>
  qpat_assum `n = _` (fn th => rewrite_tac[ONCE_REWRITE_RULE [MULT_COMM] (GSYM th)]) >>
  rewrite_tac[prel_def] >> simp[combinTheory.APPLY_UPDATE_THM] >> rpt conj_tac
  >- ((* the threads *)
      rpt strip_tac >> `t' < n` by (qpat_assum `n = _` (fn th => rewrite_tac[th]) >> fs[]) >>
      Cases_on `t = t'` >> asm_rewrite_tac[]
      >- (qpat_x_assum `t = t'` SUBST_ALL_TAC >> asm_simp_tac (srw_ss()) [] >> res_tac) >>
      qpat_assum `!t. t < n ==> (?z. _) \/ _` (qspec_then `t'` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      strip_tac >> asm_rewrite_tac[] >> simp[])
  >- ((* workgroups with a thread past the prologue *)
      rpt gen_tac >> strip_tac >> `t' < n` by (qpat_assum `n = _` (fn th => rewrite_tac[th]) >> fs[]) >>
      Cases_on `g = t DIV gs`
      >- (qpat_x_assum `g = _` SUBST_ALL_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
          rpt strip_tac >> `u < n` by (qpat_assum `n = _` (fn th => rewrite_tac[th]) >> fs[]) >>
          Cases_on `t = u` >> fs[] >> res_tac) >>
      `t' <> t` by (strip_tac >> fs[]) >> fs[] >>
      qpat_x_assum `!g. (?t. _) ==> _` (qspec_then `g` mp_tac) >>
      impl_tac >- (qexists_tac `t'` >> asm_rewrite_tac[]) >> strip_tac >> conj_tac >- first_assum ACCEPT_TAC >>
      rpt strip_tac >> `u < n` by (qpat_assum `n = _` (fn th => rewrite_tac[th]) >> fs[]) >>
      Cases_on `t = u` >> fs[] >> res_tac)
  >> (* workgroups without: not t's *)
  rpt gen_tac >> strip_tac >>
  `t < gs * ng` by (qpat_assum `n = _` (fn th => fs[th])) >>
  `g <> t DIV gs` by (strip_tac >> qpat_x_assum `!t'. _ ==> ~is_body _` (qspec_then `t` mp_tac) >>
                      asm_rewrite_tac[is_body_def]) >>
  `!u. u < n /\ u DIV gs = g ==> ~is_body (sw.ls u)`
    by (rpt strip_tac >> `u < gs * ng` by (qpat_assum `n = _` (fn th => fs[th])) >>
        `t <> u` by (strip_tac >> fs[]) >>
        qpat_x_assum `!t'. t' < gs * ng /\ t' DIV gs = g ==> _` (qspec_then `u` mp_tac) >> asm_rewrite_tac[]) >>
  qpat_x_assum `!g. (!t. _) ==> _` (qspec_then `g` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  gen_tac >> strip_tac >> conj_tac >- (res_tac >> asm_rewrite_tac[]) >>
  rewrite_tac[zeroed_def] >> simp[combinTheory.APPLY_UPDATE_THM] >> strip_tac >>
  `zeroed n gs sw g i` suffices_by (strip_tac >> res_tac >> asm_rewrite_tac[]) >>
  rewrite_tac[zeroed_def] >> qexistsl_tac [`t'`, `z'`, `a`] >>
  `t' < n` by (qpat_assum `n = _` (fn th => rewrite_tac[th]) >> fs[]) >>
  `t <> t'` by (strip_tac >> fs[]) >> fs[]
QED

(* A thread past the prologue steps in both runs at once: only its own state, its barrier count and its own workgroup's words below ws
   (or a buffer word) change, the same way in both. *)
Theorem prel_frame[local]:
  !a x sw' st'.
    prel (tn : 'a -> 'a act) iv ws gs n ti sw st /\ t < n /\ sw.ls t = PBody a /\ iv t x /\
    sw'.ls = (t =+ PBody x) sw.ls /\ st'.ls = (t =+ x) st.ls /\
    sw'.nb t = st'.nb t + 1 /\ (!u. u <> t ==> sw'.nb u = sw.nb u /\ st'.nb u = st.nb u) /\
    (!h i. sw'.m (G h i) = st'.m (G h i)) /\
    (!i. i < ws ==> sw'.m (S (t DIV gs) i) = st'.m (S (t DIV gs) i)) /\
    (!g i. ws <= i ==> sw'.m (S g i) = st'.m (S g i)) /\
    (!g i. g <> t DIV gs ==> sw'.m (S g i) = sw.m (S g i) /\ st'.m (S g i) = st.m (S g i)) ==>
    prel tn iv ws gs n ti sw' st'
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `prel _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [prel_def]) >>
  rewrite_tac[prel_def] >> asm_rewrite_tac[combinTheory.APPLY_UPDATE_THM] >> rpt conj_tac
  >- ((* the threads *)
      rpt strip_tac >> Cases_on `t = t'` >> asm_rewrite_tac[]
      >- (qpat_x_assum `t = t'` (SUBST_ALL_TAC o SYM) >> simp[]) >>
      `sw'.nb t' = sw.nb t' /\ st'.nb t' = st.nb t'` by (first_x_assum irule >> simp[]) >> asm_rewrite_tac[] >>
      qpat_assum `!t. t < n ==> (?z. _) \/ _` (qspec_then `t'` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      strip_tac >> asm_rewrite_tac[] >> simp[])
  >- ((* workgroups with a thread past the prologue *)
      rpt gen_tac >> strip_tac >> Cases_on `g = t DIV gs`
      >- (qpat_x_assum `g = _` SUBST_ALL_TAC >> conj_tac >- first_assum ACCEPT_TAC >> rpt gen_tac >> strip_tac >>
          Cases_on `t = u` >- (qpat_x_assum `(if _ then _ else _) = _` mp_tac >> asm_rewrite_tac[] >> simp[]) >>
          qpat_x_assum `(if _ then _ else _) = _` mp_tac >> asm_rewrite_tac[] >> strip_tac >>
          qpat_x_assum `!g. (?t. _) ==> _` (qspec_then `t DIV gs` mp_tac) >>
          impl_tac >- (qexists_tac `t` >> asm_rewrite_tac[is_body_def]) >> strip_tac >> res_tac) >>
      `t <> t'` by (strip_tac >> qpat_x_assum `t = t'` SUBST_ALL_TAC >> qpat_x_assum `g <> _` mp_tac >> asm_rewrite_tac[]) >>
      qpat_x_assum `is_body _` mp_tac >> asm_rewrite_tac[] >> strip_tac >>
      qpat_x_assum `!g. (?t. _) ==> _` (qspec_then `g` mp_tac) >>
      impl_tac >- (qexists_tac `t'` >> asm_rewrite_tac[]) >> strip_tac >> conj_tac
      >- (rpt strip_tac >>
          `sw'.m (S g i) = sw.m (S g i) /\ st'.m (S g i) = st.m (S g i)`
            by (qpat_x_assum `!g i. g <> t DIV gs ==> _` (qspecl_then [`g`, `i`] mp_tac) >> asm_rewrite_tac[]) >>
          asm_rewrite_tac[] >> res_tac) >>
      rpt gen_tac >> strip_tac >>
      `t <> u` by (strip_tac >> qpat_x_assum `t = u` SUBST_ALL_TAC >> qpat_x_assum `g <> _` mp_tac >> asm_rewrite_tac[]) >>
      qpat_x_assum `(if _ then _ else _) = _` mp_tac >> asm_rewrite_tac[] >> strip_tac >> res_tac)
  >> (* workgroups without: not t's *)
  rpt gen_tac >> strip_tac >>
  `g <> t DIV gs` by (strip_tac >> qpat_x_assum `!t'. _ ==> ~is_body _` (qspec_then `t` mp_tac) >>
                      asm_rewrite_tac[is_body_def]) >>
  `!u. u < n /\ u DIV gs = g ==> ~is_body (sw.ls u)`
    by (rpt strip_tac >>
        `t <> u` by (strip_tac >> qpat_x_assum `t = u` SUBST_ALL_TAC >> qpat_x_assum `g <> _` mp_tac >> asm_rewrite_tac[]) >>
        qpat_x_assum `!t'. t' < n /\ t' DIV gs = g ==> _` (qspec_then `u` mp_tac) >> asm_rewrite_tac[]) >>
  qpat_x_assum `!g. (!t. _) ==> _` (qspec_then `g` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  gen_tac >> strip_tac >>
  `sw'.m (S g i) = sw.m (S g i) /\ st'.m (S g i) = st.m (S g i)`
    by (qpat_x_assum `!g i. g <> t DIV gs ==> _` (qspecl_then [`g`, `i`] mp_tac) >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >> conj_tac >- res_tac >>
  rewrite_tac[zeroed_def] >> asm_rewrite_tac[combinTheory.APPLY_UPDATE_THM] >> strip_tac >>
  `zeroed n gs sw g i` suffices_by (strip_tac >> res_tac) >>
  rewrite_tac[zeroed_def] >> qexistsl_tac [`t'`, `z`, `a'`] >>
  `t <> t'` by (strip_tac >> qpat_x_assum `t = t'` SUBST_ALL_TAC >> qpat_x_assum `g <> _` mp_tac >> asm_rewrite_tac[]) >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >> asm_rewrite_tac[]
QED

(* The step of prologue_body as an instance of prel_frame. *)
val frame_tac = fn x =>
  qmatch_goalsub_abbrev_tac `prel _ _ _ _ _ _ SW ST` >>
  qspecl_then [`a'`, x, `SW`, `ST`] mp_tac prel_frame >>
  impl_tac >- (simp[Abbr `SW`, Abbr `ST`, combinTheory.APPLY_UPDATE_THM] >> rpt strip_tac >> rw[] >> res_tac >> fs[]) >>
  simp[];

(* A step of a thread past the prologue is a step of the same thread without the prologue. *)
Theorem prologue_body[local]:
  local_ok tn iv ws gs /\ 0 < gs /\ prel tn iv ws gs n ti sw st /\ t < n /\ sw.ls t = PBody a /\
  enabled (pnext tn ws gs) n gs sw t ==>
  enabled tn n gs st t /\ prel tn iv ws gs n ti (tstep (pnext tn ws gs) t sw) (tstep tn t st)
Proof
  strip_tac >> qpat_assum `prel _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [prel_def]) >>
  qpat_assum `!t. t < n ==> (?z. _) \/ _` (qspec_then `t` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac
  >- (qpat_x_assum `sw.ls t = PBody a` mp_tac >> asm_rewrite_tac[] >> simp[]) >>
  `enabled tn n gs st t`
    by (qpat_assum `enabled _ _ _ _ _` mp_tac >> asm_rewrite_tac[enabled_def, pnext_def] >> Cases_on `tn a'` >>
        asm_rewrite_tac[amap_def] >> simp[] >>
        TRY (qpat_x_assum `enabled (pnext _ _ _) _ _ _ _` mp_tac >>
             asm_rewrite_tac[enabled_def, pnext_def, amap_def] >> simp[] >> NO_TAC) >>
        qpat_x_assum `enabled (pnext _ _ _) _ _ _ _` mp_tac >> asm_rewrite_tac[enabled_def, pnext_def, amap_def] >>
        simp[can_pass_def] >> rpt strip_tac >> first_x_assum (qspec_then `u` mp_tac) >> asm_rewrite_tac[] >>
        qpat_assum `!t. t < n ==> (?z. _) \/ _` (qspec_then `u` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
        strip_tac >> asm_rewrite_tac[pnext_def]
        >- rw[is_bar_def] >>
        rename1 `st.ls u = b` >> Cases_on `tn b` >> simp[amap_def, is_bar_def]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `!l. (?h i. l = G h i) \/ (?i. i < ws /\ l = S (t DIV gs) i) ==> sw.m l = st.m l`
    by (rpt strip_tac >> asm_rewrite_tac[] >>
        qpat_x_assum `!g. (?t. _) ==> _` (qspec_then `t DIV gs` mp_tac) >>
        impl_tac >- (qexists_tac `t` >> asm_rewrite_tac[is_body_def]) >> strip_tac >> res_tac) >>
  qpat_assum `local_ok _ _ _ _` (mp_tac o REWRITE_RULE [local_ok_def]) >>
  disch_then (qspecl_then [`t`, `a'`] mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  Cases_on `tn a'`
  >- (qpat_x_assum `enabled tn _ _ _ _` mp_tac >> asm_rewrite_tac[enabled_def] >> simp[])
  >- (rename1 `tn a' = ALocal x` >> simp[tstep_def, pnext_def, amap_def] >> frame_tac `x`)
  >- (rename1 `tn a' = ARead l k` >> simp[tstep_def, pnext_def, amap_def] >>
      `sw.m l = st.m l`
        by (qpat_x_assum `!l. (?h i. _) \/ _ ==> _` irule >> Cases_on `l` >> fs[] >> res_tac >> fs[]) >>
      asm_rewrite_tac[] >> frame_tac `k (st.m l)`)
  >- (rename1 `tn a' = AUpdate l f x` >> simp[tstep_def, pnext_def, amap_def] >>
      `sw.m l = st.m l`
        by (qpat_x_assum `!l. (?h i. _) \/ _ ==> _` irule >> Cases_on `l` >> fs[] >> res_tac >> fs[]) >>
      frame_tac `x`)
  >> rename1 `tn a' = ABar x` >> simp[tstep_def, pnext_def, amap_def] >> frame_tac `x`
QED

Theorem prologue_step:
  local_ok tn iv ws gs /\ 0 < gs /\ n = ng * gs /\ prel tn iv ws gs n ti sw st /\ (!t. t < n ==> iv t (ti t)) /\
  enabled (pnext tn ws gs) n gs sw t ==>
  ?l. valid tn n gs st l /\ prel tn iv ws gs n ti (tstep (pnext tn ws gs) t sw) (exec tn st l)
Proof
  strip_tac >> `t < n` by fs[enabled_def] >>
  qpat_assum `prel _ _ _ _ _ _ _ _` (fn th => qspec_then `t` mp_tac (CONJUNCT1 (REWRITE_RULE [prel_def] th))) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac
  >- (qexists_tac `[]` >> rewrite_tac[valid_def, exec_def] >> Cases_on `z < ws`
      >- (irule prologue_zero >> asm_rewrite_tac[] >> qexists_tac `z` >> asm_rewrite_tac[]) >>
      irule prologue_pass >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (qexists_tac `ng` >> first_assum ACCEPT_TAC)
      >- (qexists_tac `z` >> asm_rewrite_tac[] >> decide_tac)
      >> qpat_x_assum `enabled _ _ _ _ _` mp_tac >> asm_rewrite_tac[enabled_def, pnext_def] >> simp[])
  >> qexists_tac `[t]` >> rewrite_tac[valid_def, exec_def] >>
  drule_all prologue_body >> strip_tac >> asm_rewrite_tac[]
QED

Theorem prologue_runs:
  !sched sw st.
    local_ok tn iv ws gs /\ 0 < gs /\ n = ng * gs /\ prel tn iv ws gs n ti sw st /\ (!t. t < n ==> iv t (ti t)) /\
    valid (pnext tn ws gs) n gs sw sched ==>
    ?l. valid tn n gs st l /\ prel tn iv ws gs n ti (exec (pnext tn ws gs) sw sched) (exec tn st l)
Proof
  Induct
  >- (rpt strip_tac >> qexists_tac `[]` >> rewrite_tac[valid_def, exec_def] >> first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `valid _ _ _ _ (_ :: _)` (strip_assume_tac o REWRITE_RULE [valid_def]) >>
  `?l. valid tn n gs st l /\ prel tn iv ws gs n ti (tstep (pnext tn ws gs) h sw) (exec tn st l)`
    by (irule prologue_step >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qexists_tac `ng` >> first_assum ACCEPT_TAC) >>
  first_x_assum (qspecl_then [`tstep (pnext tn ws gs) h sw`, `exec tn st l`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qexists_tac `l ++ l'` >> rewrite_tac[valid_append, exec_append, exec_def] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem prologue_terminal:
  prel tn iv ws gs n ti sw st /\ terminal (pnext tn ws gs) n gs sw ==>
  terminal tn n gs st /\ !t. t < n ==> ?a. sw.ls t = PBody a /\ st.ls t = a /\ tn a = ADone
Proof
  strip_tac >>
  `!t. t < n ==> pnext tn ws gs (sw.ls t) = ADone` by metis_tac[terminal_done] >>
  `!t. t < n ==> ?a. sw.ls t = PBody a /\ st.ls t = a /\ tn a = ADone`
    by (rpt strip_tac >> `pnext tn ws gs (sw.ls t) = ADone` by res_tac >>
        qpat_assum `prel _ _ _ _ _ _ _ _` (fn th => qspec_then `t` mp_tac (CONJUNCT1 (REWRITE_RULE [prel_def] th))) >>
        asm_rewrite_tac[] >> strip_tac >> fs[pnext_def]
        >- (qpat_x_assum `(if _ then _ else _) = ADone` mp_tac >> rw[])
        >> Cases_on `tn a` >> fs[amap_def]) >>
  asm_rewrite_tac[] >> rw[terminal_def, enabled_def] >> Cases_on `t < n` >> simp[] >> res_tac >> simp[]
QED

(* At the start: the prologue's threads at their first word, from any memory that is the clean one outside the workgroup words. *)
Theorem prologue_init:
  (!t. t < n ==> iv t (ti t)) /\ (!l. (!g i. l <> S g i) ==> md l = mc l) /\ (!g i. mc (S g i) = 0w) /\
  (!g i. ws <= i ==> md (S g i) = 0w) /\ 0 < gs ==>
  prel tn iv ws gs n ti <| ls := (\t. PZero t (t MOD gs) (ti t)) ; nb := K 0 ; m := md |> <| ls := ti ; nb := K 0 ; m := mc |>
Proof
  rw[prel_def, is_body_def, zeroed_def] >> fs[MOD_MOD] >>
  `!i. i MOD gs < i \/ i MOD gs = i` by (rw[] >> `i MOD gs <= i` by simp[MOD_LESS_EQ] >> simp[]) >>
  rw[] >> CCONTR_TAC >> fs[] >>
  `i MOD gs = t MOD gs` by fs[] >> `t MOD gs <= i` by metis_tac[MOD_LESS_EQ] >> fs[]
QED

(* ---- What FahrGPU's threads touch ---- *)

Theorem kstep_tid:
  (kstep env th = ALocal x ==> x.tid = th.tid) /\
  (kstep env th = ARead l k ==> !v. (k v).tid = th.tid) /\
  (kstep env th = AUpdate l f x ==> x.tid = th.tid) /\
  (kstep env th = ABar x ==> x.tid = th.tid)
Proof
  rpt conj_tac >> rpt strip_tac >> gvs[kstep_def, AllCaseEqs(), setreg_def]
QED

Theorem resolve_S[local]:
  resolve env th sp j = SOME (S g i) ==> g = th.tid DIV env.gs /\ i < env.wsize
Proof
  Cases_on `sp` >> rw[resolve_def]
QED

Theorem kstep_local:
  (kstep env th = ARead (S g i) k ==> g = th.tid DIV env.gs /\ i < env.wsize) /\
  (kstep env th = AUpdate (S g i) f x ==> g = th.tid DIV env.gs /\ i < env.wsize)
Proof
  rpt conj_tac >> rpt strip_tac >> gvs[kstep_def, AllCaseEqs()] >> imp_res_tac resolve_S
QED
