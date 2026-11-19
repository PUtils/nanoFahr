(* gpuops.pnk's float functions proved: rnd, the rounder every float operation ends in, gives rnd_w. Its two loops are proved by
   induction: the first shifts q up until bit 62 is set when no bits were lost, the second counts q's bits (LOG2). The rest is
   straight-line code, proved by turning each word into the number it holds. *)
Theory gpuFops
Ancestors
  panSem panLang gpuMachine gpuOpsProg gpuRound gpuFloat
Libs
  preamble wordsLib gpuTacsLib blastLib proofManagerLib

val ss = [panSemTheory.eval_def, set_var_def, word_add_n2w] @ run_ss; val _ = ();
fun whiles tm = find_terms (fn t => is_comb t andalso length (snd (strip_comb t)) = 2 andalso (fst (dest_const (fst (strip_comb t))) = "While" handle _ => false)) tm;
val [w2, w1] = whiles (rhs (concl rnd_body_def));
val log2_prop = prove(``0 < n ==> 2 ** LOG2 n <= n /\ n < 2 ** SUC (LOG2 n)``,
  rewrite_tac[bitTheory.LOG2_def] >> metis_tac[logrootTheory.LOG2_PROPERTY]);
val log2_mult = prove(``0 < n ==> LOG2 (n * 2 ** m) = LOG2 n + m``,
  rewrite_tac[bitTheory.LOG2_def] >> metis_tac[logrootTheory.LOG2_MULT_EXP]);
val _ = g `!n (t : (64, 'ffi) panSem$state) Q E. LOG2 Q + n = 62 /\ 0 < Q /\ n <= E /\ E < 2 ** 64 /\
    FLOOKUP t.locals «qq» = SOME (ValWord (n2w Q)) /\ FLOOKUP t.locals «ee» = SOME (ValWord (n2w E)) /\ n <= t.clock ==>
    ?L. evaluate (^w1, t) = (NONE, t with <|locals := L; clock := t.clock - n|>) /\
        FLOOKUP L «qq» = SOME (ValWord (n2w (Q * 2 ** n))) /\ FLOOKUP L «ee» = SOME (ValWord (n2w (E - n))) /\
        FLOOKUP L «sg» = FLOOKUP t.locals «sg» /\ FLOOKUP L «zs» = FLOOKUP t.locals «zs» /\ FLOOKUP L «sk» = FLOOKUP t.locals «sk»`;
val _ = e (Induct >> rpt strip_tac >> drule log2_prop >> strip_tac);
val _ = e (`LOG2 Q = 62` by decide_tac >> `2 ** 62 <= Q /\ Q < 2 ** 64` by (fs[] >> irule LESS_TRANS >> qexists_tac `2 ** 63` >> simp[]) >>
   `~((n2w Q : word64) <+ 0x4000000000000000w)` by (rfs[word_lo_n2w] >> fs[]) >>
   simp[Once evaluate_def] >> fs ss >> qexists_tac `t.locals` >> simp[state_component_equality]);
val _ = e (`Q < 2 ** 62` by (irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** SUC (LOG2 Q)` >> asm_rewrite_tac[] >> asm_simp_tac arith_ss [EXP_BASE_LE_MONO]) >>
   `(n2w Q : word64) <+ 0x4000000000000000w` by (rfs[word_lo_n2w] >> fs[]) >>
   `t.clock <> 0` by decide_tac);
val _ = e (`(n2w E : word64) + -1w = n2w (E - 1)` by (rewrite_tac[GSYM word_sub_def] >> qspecl_then [`E`, `1`] mp_tac (INST_TYPE [alpha |-> ``:64``] n2w_sub) >> impl_tac >- decide_tac >> disch_then (fn th => rewrite_tac[th])));
val _ = e (`(n2w Q : word64) << 1 = n2w (Q * 2)` by simp[WORD_MUL_LSL, word_mul_n2w]);
val _ = e (qpat_x_assum `!t'. _` (fn ih => simp[Once evaluate_def] >> simp (dec_clock_def :: ss) >> assume_tac ih));
val _ = e (qmatch_goalsub_abbrev_tac `evaluate (_, ts)` >>
   first_x_assum (qspecl_then [`ts`, `Q * 2`, `E - 1`] mp_tac));
val _ = e (impl_tac >- (simp[Abbr `ts`, FLOOKUP_UPDATE] >> rpt conj_tac >> TRY decide_tac >> TRY (fs[] >> NO_TAC) >>
     `LOG2 (2 * Q) = LOG2 Q + 1` by (`2 * Q = Q * 2 ** 1` by simp[] >> pop_assum SUBST1_TAC >> irule log2_mult >> decide_tac) >>
     decide_tac));
val _ = e (strip_tac >> qexists_tac `L` >> fs[Abbr `ts`, FLOOKUP_UPDATE] >>
   `Q * 2 * 2 ** n = Q * 2 ** SUC n /\ E - 1 - n = E - SUC n /\ t.clock - 1 - n = t.clock - SUC n` by simp[EXP] >>
   fs[] >> simp[state_component_equality]);
val norm_loop = save_thm ("norm_loop", top_thm ());
val _ = drop ();
val log2_unique = prove(``2 ** m <= n /\ n < 2 ** SUC m ==> bit$LOG2 n = m``,
  rewrite_tac[bitTheory.LOG2_def] >> metis_tac[logrootTheory.LOG_UNIQUE]);
val lsr_n2w = prove(``X < 2 ** 64 ==> (n2w X : word64) >>> i = n2w (X DIV 2 ** i)``,
  strip_tac >> simp_tac std_ss [GSYM w2n_11, w2n_lsr, w2n_n2w] >> `X DIV 2 ** i <= X` by simp[DIV_LESS_EQ] >>
  fs[] >> `X DIV 2 ** i < 18446744073709551616` by decide_tac >> simp[LESS_MOD]);
val _ = g `!n (t : (64, 'ffi) panSem$state) N P. LOG2 N = n /\ 0 < N /\ N < 2 ** 64 /\ P + n < 2 ** 64 /\
    FLOOKUP t.locals «tt» = SOME (ValWord (n2w N)) /\ FLOOKUP t.locals «p» = SOME (ValWord (n2w P)) /\ n <= t.clock ==>
    ?L. evaluate (^w2, t) = (NONE, t with <|locals := L; clock := t.clock - n|>) /\
        FLOOKUP L «p» = SOME (ValWord (n2w (P + n))) /\
        FLOOKUP L «qq» = FLOOKUP t.locals «qq» /\ FLOOKUP L «ee» = FLOOKUP t.locals «ee» /\
        FLOOKUP L «sg» = FLOOKUP t.locals «sg» /\ FLOOKUP L «zs» = FLOOKUP t.locals «zs» /\ FLOOKUP L «sk» = FLOOKUP t.locals «sk»`;
val _ = e (Induct >> rpt strip_tac >> `2 ** LOG2 N <= N /\ N < 2 ** SUC (LOG2 N)` by (irule log2_prop >> first_assum ACCEPT_TAC));
val _ = e (`N < 2` by rfs[] >> `(n2w N : word64) <+ 2w` by (rfs[word_lo_n2w] >> fs[]) >>
   simp[Once evaluate_def] >> fs ss >> qexists_tac `t.locals` >> simp[state_component_equality]);
val _ = e (`2n <= 2 ** LOG2 N` by (qpat_assum `_ = SUC n` (fn th => rewrite_tac[th, arithmeticTheory.EXP]) >> `0 < 2n ** n` by simp[] >> decide_tac));
val _ = e (`2 <= N` by decide_tac);
val _ = e (`~((n2w N : word64) <+ 2w)` by (rfs[word_lo_n2w] >> fs[]));
val _ = e (`t.clock <> 0` by decide_tac);
val _ = e (`(n2w N : word64) >>> 1 = n2w (N DIV 2)` by (qspecl_then [`N`, `1`] mp_tac (Q.GENL [`X`, `i`] lsr_n2w) >> impl_tac >- first_assum ACCEPT_TAC >> rewrite_tac[EXP_1]));
val _ = e (qpat_x_assum `!t'. _` (fn ih => simp[Once evaluate_def] >> simp (dec_clock_def :: ss) >> assume_tac ih));
val _ = e (qmatch_goalsub_abbrev_tac `evaluate (_, ts)` >> first_x_assum (qspecl_then [`ts`, `N DIV 2`, `P + 1`] mp_tac) >>
   impl_tac);
val _ = e (simp[Abbr `ts`, FLOOKUP_UPDATE] >> rpt conj_tac >> TRY decide_tac >> TRY (fs[] >> NO_TAC) >>
   TRY (simp[X_LT_DIV] >> NO_TAC) >> TRY (irule LESS_EQ_LESS_TRANS >> qexists_tac `N` >> simp[DIV_LESS_EQ] >> NO_TAC) >>
   irule log2_unique >> simp[X_LE_DIV, DIV_LT_X] >>
   qpat_x_assum `_ = SUC n` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
   qpat_x_assum `2n ** _ <= N` mp_tac >> qpat_x_assum `N < 2n ** _` mp_tac >> rewrite_tac[arithmeticTheory.EXP] >> decide_tac);
val _ = e (strip_tac >> qexists_tac `L` >> fs[Abbr `ts`, FLOOKUP_UPDATE] >>
   `P + 1 + n = P + SUC n /\ t.clock - 1 - n = t.clock - SUC n` by simp[] >> fs[] >> simp[state_component_equality]);
val log2_loop = save_thm ("log2_loop", top_thm ());
val _ = drop ();
val decp = find_term (fn t => (let val (f, args) = strip_comb t in fst (dest_const f) = "Dec" andalso length args = 4 andalso
                                   Term.compare (hd args, ``«p»``) = EQUAL end) handle _ => false) (rhs (concl rnd_body_def));
val rnd_fin_def = Define `rnd_fin q1 sk e1 =
    let u = MAX (e1 + LOG2 q1 - 23) 363 in
    let sh = u - e1 in
    if 64 <= sh then 0 else
    let r = q1 DIV 2 ** sh in
    let rm = q1 MOD 2 ** sh in
    let half = 2 ** (sh - 1) in
    let r1 = r + (if half < rm \/ (rm = half /\ (sk \/ ODD r)) then 1 else 0) in
      MIN ((u - 363) * 2 ** 23 + r1) 0x7F800000`;
val neg_n2w = prove(``Y <= X ==> (n2w X : word64) + -n2w Y = n2w (X - Y)``,
  strip_tac >> rewrite_tac[GSYM word_sub_def] >> irule (GSYM n2w_sub) >> first_assum ACCEPT_TAC);
val _ = g `FLOOKUP t.locals «qq» = SOME (ValWord (n2w Q)) /\ FLOOKUP t.locals «ee» = SOME (ValWord (n2w E)) /\
   FLOOKUP t.locals «sg» = SOME (ValWord (w2w (sg : word32))) /\ FLOOKUP t.locals «zs» = SOME (ValWord (w2w (zs : word32))) /\
   FLOOKUP t.locals «sk» = SOME (ValWord skw) /\
   0 < Q /\ Q < 2 ** 63 /\ 24 <= LOG2 Q /\ E < 2 ** 32 /\ 63 <= t.clock ==>
   ?L ck. t.clock - 63 <= ck /\ ck <= t.clock /\
     evaluate (^decp, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (let b = rnd_fin Q (skw <> 0w) E in if b = 0 then zs else sg || n2w b)))),
        t with <|locals := L; clock := ck|>)`;
val _ = e (strip_tac >> `2 ** LOG2 Q <= Q /\ Q < 2 ** SUC (LOG2 Q)` by (irule log2_prop >> first_assum ACCEPT_TAC) >>
   `LOG2 Q < 63` by (`2n ** LOG2 Q < 2 ** 63` by decide_tac >> fs[EXP_BASE_LT_MONO]) >>
   simp ss);
val _ = e (qmatch_goalsub_abbrev_tac `evaluate (_, ts)` >>
   qspecl_then [`LOG2 Q`, `ts`, `Q`, `0`] mp_tac log2_loop >>
   impl_tac >- (simp[Abbr `ts`, FLOOKUP_UPDATE] >> fs[]) >>
   strip_tac >> pop_assum mp_tac >> simp[Abbr `ts`, FLOOKUP_UPDATE] >> rpt strip_tac >> simp ss);
val sub23 = prove(``23 <= E + P ==> (n2w (E + (P + 18446744073709551593)) : word64) = n2w (E + P - 23)``,
  strip_tac >> `E + (P + 18446744073709551593) = (E + P - 23) + 18446744073709551616` by decide_tac >>
  pop_assum SUBST1_TAC >> simp_tac (srw_ss()) [GSYM word_add_n2w]);
val _ = e (`23 <= E + LOG2 Q` by decide_tac >> drule sub23 >> disch_then (fn th => rewrite_tac[th]) >>
   qabbrev_tac `U0 = E + LOG2 Q - 23` >> `U0 < 2 ** 33` by (qunabbrev_tac `U0` >> fs[]) >>
   `(n2w U0 : word64) <+ 363w <=> U0 < 363` by (rewrite_tac[word_lo_n2w] >> fs[]) >> pop_assum (fn th => rewrite_tac[th, gpuTacsLib.flag]));
val _ = e (qabbrev_tac `U = MAX U0 363` >> sg `evaluate (if U0 < 363 then Seq (Annot «location» «(71:14 71:20)») (Assign Local «u» (Const 363w))
                         else Seq (Annot «location» «(UNKNOWN UNKNOWN)») Skip, t with <|locals := L⟨«u» ↦ ValWord (n2w U0)⟩; clock := t.clock − LOG2 Q|>) =
     (NONE, t with <|locals := L⟨«u» ↦ ValWord (n2w U)⟩; clock := t.clock − LOG2 Q|>)`);
val _ = e (Cases_on `U0 < 363` >> asm_rewrite_tac[] >> simp ss >> simp[Abbr `U`, MAX_DEF, state_component_equality]);
val _ = e (pop_assum (fn th => rewrite_tac[th]) >> simp ss);
val sub_n2w = prove(``Y <= r ==> -1w * n2w Y + n2w r = (n2w (r - Y) : word64)``,
  strip_tac >> `n2w r = n2w (r - Y) + (n2w Y : word64)` by simp[word_add_n2w] >> pop_assum SUBST1_TAC >>
  simp_tac (srw_ss()) [WORD_ADD_ASSOC]);
val _ = e (`E < U /\ U < 2 ** 33` by (simp[Abbr `U`, Abbr `U0`, MAX_DEF] >> rw[] >> fs[]) >>
   `-1w * n2w E + n2w U = (n2w (U - E) : word64)` by (irule sub_n2w >> decide_tac) >> pop_assum (fn th => rewrite_tac[th]) >>
   qabbrev_tac `SH = U - E` >> `(n2w SH : word64) <+ 64w <=> SH < 64` by (rewrite_tac[word_lo_n2w] >> fs[Abbr `SH`]) >>
   pop_assum (fn th => rewrite_tac[th, gpuTacsLib.flag]) >>
   `rnd_fin Q (skw <> 0w) E = if 64 <= SH then 0 else
      let r = Q DIV 2 ** SH in let rm = Q MOD 2 ** SH in let half = 2 ** (SH - 1) in
      let r1 = r + (if half < rm \/ (rm = half /\ (skw <> 0w \/ ODD r)) then 1 else 0) in
        MIN ((U - 363) * 2 ** 23 + r1) 0x7F800000` by (simp_tac std_ss [rnd_fin_def, LET_THM] >> fs[Abbr `SH`, Abbr `U`, Abbr `U0`]) >>
   pop_assum (fn th => rewrite_tac[th]) >> Cases_on `SH < 64` >> asm_rewrite_tac[] >> simp ss);
val _ = e (`1 <= SH` by (qunabbrev_tac `SH` >> qpat_x_assum `E < U` mp_tac >> qunabbrev_tac `U` >> qunabbrev_tac `U0` >> rewrite_tac[MAX_DEF] >> rw[] >> decide_tac));
val _ = e (`Q < 2 ** 64` by (irule LESS_TRANS >> qexists_tac `2 ** 63` >> simp[]));
val _ = e (`(n2w SH : word64) + -1w = n2w (SH - 1)` by (irule neg_n2w >> first_assum ACCEPT_TAC));
val _ = e (`w2n (n2w (SH - 1) : word64) = SH - 1` by (simp[] >> fs[Abbr `SH`]));
val shl1 = prove(``(1w : word64) << n = n2w (2 ** n)``, simp_tac std_ss [WORD_MUL_LSL, word_mul_n2w]);
val mask_n2w = prove(``(n2w (2 ** n) : word64) + -1w = n2w (2 ** n - 1)``, irule neg_n2w >> simp[]);
val _ = e (rewrite_tac[shl1, mask_n2w, WORD_AND_EXP_SUB1] >> qpat_x_assum `n2w SH + -1w = _` (fn th => rewrite_tac[th]) >>
   qpat_x_assum `w2n _ = _` (fn th => rewrite_tac[th]) >>
   `(n2w Q : word64) >>> SH = n2w (Q DIV 2 ** SH)` by (irule lsr_n2w >> first_assum ACCEPT_TAC) >> pop_assum (fn th => rewrite_tac[th]));
val and1 = prove(``((n2w n : word64) && 1w = 0w) <=> ~ODD n``,
  rewrite_tac[REWRITE_RULE [EXP_1, DECIDE ``2 - 1 = 1n``] (INST_TYPE [alpha |-> ``:64``] (Q.SPECL [`1`, `n`] WORD_AND_EXP_SUB1))] >>
  `n MOD 2 < 2` by simp[] >> simp[ODD_EVEN, EVEN_MOD2] >> rw[]);
val _ = e (`~(SH - 1 >= 64)` by decide_tac >> `2n ** SH <= 2 ** 63` by (qpat_x_assum `SH < 64` mp_tac >> simp_tac arith_ss [EXP_BASE_LE_MONO]) >>
   `Q MOD 2 ** SH < 2 ** SH /\ 2 ** (SH - 1) < 2n ** SH /\ Q DIV 2 ** SH <= Q` by simp[DIV_LESS_EQ] >>
   `((n2w (2 ** (SH - 1)) : word64) <+ n2w (Q MOD 2 ** SH) <=> 2 ** (SH - 1) < Q MOD 2 ** SH) /\
    ((n2w (Q MOD 2 ** SH) : word64) = n2w (2 ** (SH - 1)) <=> Q MOD 2 ** SH = 2 ** (SH - 1))` by
      (`Q MOD 2 ** SH < 18446744073709551616 /\ 2n ** (SH - 1) < 18446744073709551616` by
          (qpat_x_assum `2n ** SH <= 2 ** 63` mp_tac >> qpat_x_assum `Q MOD _ < _` mp_tac >> qpat_x_assum `2n ** (SH - 1) < _` mp_tac >>
           rewrite_tac[EVAL ``2n ** 63``] >> qabbrev_tac `PS = 2n ** SH` >> qabbrev_tac `HF = 2n ** (SH - 1)` >>
           qabbrev_tac `RM = Q MOD PS` >> rpt (pop_assum kall_tac) >> decide_tac) >>
       qpat_x_assum `Q MOD _ < 18446744073709551616` mp_tac >> qpat_x_assum `2n ** (SH - 1) < 18446744073709551616` mp_tac >> rewrite_tac[word_lo_n2w, n2w_11, EVAL ``dimword (:64)``] >> rpt strip_tac >>
       asm_simp_tac std_ss [LESS_MOD]) >>
   asm_rewrite_tac[] >> simp (and1 :: gpuTacsLib.flag :: ss));
val flag_ops = prove(``((if a then 1w else 0w) || (if b then 1w else 0w) : word64) = (if a \/ b then 1w else 0w) /\
                          ((if a then 1w else 0w) && (if b then 1w else 0w) : word64) = (if a /\ b then 1w else 0w) /\
                          ((1w && n2w n : word64) <> 0w <=> ODD n)``,
  rpt conj_tac >- (rw[] >> fs[]) >- (rw[] >> fs[]) >> once_rewrite_tac[WORD_AND_COMM] >> rewrite_tac[and1]);
val _ = e (simp (flag_ops :: gpuTacsLib.flag :: ss));
val _ = e (qabbrev_tac `up = (2 ** (SH - 1) < Q MOD 2 ** SH \/ Q MOD 2 ** SH = 2 ** (SH - 1) /\ (skw = 0w ==> ODD (Q DIV 2 ** SH)))` >>
   `(Q MOD 2 ** SH = 2 ** (SH - 1) /\ (skw = 0w ==> ODD (Q DIV 2 ** SH)) \/ 2 ** (SH - 1) < Q MOD 2 ** SH) <=> up` by
      (qunabbrev_tac `up` >> EQ_TAC >> rpt strip_tac >> asm_rewrite_tac[]) >>
   pop_assum (fn th => rewrite_tac[th]) >> qabbrev_tac `R = Q DIV 2 ** SH` >>
   Cases_on `up` >> asm_rewrite_tac[] >> simp (flag_ops :: gpuTacsLib.flag :: ss));
val bits_n2w = prove(``363 <= U ==> (n2w R1 : word64) + n2w (U + 18446744073709551253) << 23 = n2w ((U - 363) * 8388608 + R1)``,
  strip_tac >> `U + 18446744073709551253 = (U - 363) + 18446744073709551616` by decide_tac >> pop_assum SUBST1_TAC >>
  `(n2w (U - 363 + 18446744073709551616) : word64) = n2w (U - 363)` by simp_tac (srw_ss()) [GSYM word_add_n2w] >>
  pop_assum SUBST1_TAC >> simp_tac std_ss [WORD_MUL_LSL, word_mul_n2w, word_add_n2w] >> simp[]);
val w2w_or = prove(``b < 2 ** 32 ==> (w2w ((sg : word32) || n2w b) : word64) = w2w sg || n2w b``,
  strip_tac >> `(n2w b : word64) = w2w (n2w b : word32)` by fs[w2w_def] >> pop_assum SUBST1_TAC >> rewrite_tac[WORD_w2w_OVER_BITWISE]);
val fin_tac =
  `363 <= U` by (qunabbrev_tac `U` >> rewrite_tac[MAX_DEF] >> rw[]) >>
  rewrite_tac[MATCH_MP bits_n2w (ASSUME ``363n <= U``)] >>
  qmatch_goalsub_abbrev_tac `n2w ((U - 363) * 8388608 + R1) : word64` >>
  `R1 <= Q + 1` by (qunabbrev_tac `R1` >> qunabbrev_tac `R` >> `Q DIV 2 ** SH <= Q` by simp[DIV_LESS_EQ] >> decide_tac) >>
  qabbrev_tac `B = (U - 363) * 8388608 + R1` >>
  `B < 18446744073709551616` by (qunabbrev_tac `B` >> `U - 363 < 2 ** 33` by decide_tac >>
     `(U - 363) * 8388608 < 2 ** 33 * 8388608` by simp[] >> fs[]) >>
  `((n2w B : word64) = 0w <=> B = 0) /\ ((n2w B : word64) <+ 0x7F800000w <=> B < 2139095040)` by
     (rewrite_tac[word_lo_n2w, n2w_11, EVAL ``dimword (:64)``] >> asm_simp_tac std_ss [LESS_MOD]) >>
  asm_rewrite_tac[] >> simp (flag_ops :: gpuTacsLib.flag :: ss) >>
  Cases_on `B = 0` >| [asm_rewrite_tac[] >> simp ss, asm_rewrite_tac[] >> simp ss >> Cases_on `B < 2139095040` >> asm_rewrite_tac[] >> simp ss];
val _ = e fin_tac;
val close_tac =
  TRY (qpat_x_assum `T <=> _` kall_tac) >> TRY (qpat_x_assum `F <=> _` kall_tac) >>
  simp[state_component_equality] >>
  `B = (U - 363) * 8388608 + R1` by (qunabbrev_tac `B` >> rewrite_tac[]) >>
  qpat_x_assum `Abbrev (R1 = _)` (fn th => assume_tac (REWRITE_RULE [markerTheory.Abbrev_def] th)) >>
  qpat_x_assum `R1 = _` SUBST_ALL_TAC >> pop_assum SUBST_ALL_TAC >>
  rewrite_tac[MIN_DEF] >> rpt (qpat_x_assum `Abbrev _` kall_tac) >> rw[] >> fs[] >>
  qmatch_goalsub_abbrev_tac `w2w (sg || n2w X)` >>
  `X < 2 ** 32` by (fs[markerTheory.Abbrev_def] >> rw[] >> fs[]) >>
  pop_assum (fn th => rewrite_tac[MATCH_MP w2w_or th]) >> rewrite_tac[Once WORD_OR_COMM] >> qunabbrev_tac `X` >> EVAL_TAC;
val _ = e close_tac;
val _ = e close_tac;
val _ = e close_tac;
val _ = e fin_tac;
val _ = e close_tac;
val _ = e close_tac;
val _ = e close_tac;
val _ = e close_tac;
val _ = e (simp[state_component_equality] >> decide_tac);
val rnd_tail = save_thm ("rnd_tail", top_thm ());
val _ = drop ();
val rnd_spec_fin = prove(``rnd_spec q sk e = let k = (if sk then 0 else 62 - LOG2 q) in rnd_fin (q * 2 ** k) sk (e - k)``,
  simp_tac std_ss [rnd_spec_def, rnd_fin_def, LET_THM]);
val _ = g `t.locals = FEMPTY |+ («sg», ValWord (w2w (sg : word32))) |+ («zs», ValWord (w2w (zs : word32))) |+ («q», ValWord (n2w q)) |+
               («sk», ValWord skw) |+ («e», ValWord (n2w e)) /\
   0 < q /\ q < 2 ** 63 /\ (skw <> 0w ==> 2 ** 25 <= q) /\ 62 <= e /\ e < 2 ** 32 /\ 130 <= t.clock ==>
   ?L ck. t.clock - 130 <= ck /\ ck <= t.clock /\
     evaluate (rnd_body, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (rnd_w sg zs q (skw <> 0w) e)))), t with <|locals := L; clock := ck|>)`;
val _ = e (strip_tac >> qspecl_then [`q`, `skw <> 0w`, `e`] mp_tac (Q.GENL [`q`, `sk`, `e`] norm_ok) >>
   impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp_tac std_ss [LET_THM] >> strip_tac >>
   rewrite_tac[rnd_w_def, rnd_spec_fin] >> simp_tac std_ss [LET_THM] >>
   rewrite_tac[rnd_body_def] >> Q.ABBREV_TAC `D = ^decp` >> simp (gpuTacsLib.flag :: ss) >> Cases_on `skw = 0w` >> asm_rewrite_tac[] >> simp ss);
val _ = e (`2 ** LOG2 q <= q /\ q < 2 ** SUC (LOG2 q)` by (irule log2_prop >> first_assum ACCEPT_TAC) >>
   `LOG2 q < 63` by (`2n ** LOG2 q < 2 ** 63` by (irule LESS_EQ_LESS_TRANS >> qexists_tac `q` >> conj_tac >> first_assum ACCEPT_TAC) >>
                     fs[EXP_BASE_LT_MONO]) >>
   `e < 18446744073709551616` by (irule LESS_TRANS >> qexists_tac `2 ** 32` >> conj_tac >- first_assum ACCEPT_TAC >> EVAL_TAC) >>
   qmatch_goalsub_abbrev_tac `evaluate (_, ts)` >> qspecl_then [`62 - LOG2 q`, `ts`, `q`, `e`] mp_tac norm_loop >>
   impl_tac >- (simp[Abbr `ts`, FLOOKUP_UPDATE] >> qpat_x_assum `LOG2 q < 63` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
   strip_tac >> asm_rewrite_tac[] >> simp_tac std_ss [] >> qunabbrev_tac `D` >>
   qmatch_goalsub_abbrev_tac `evaluate (_, ts2)` >>
   qspecl_then [`ts2`, `q * 2 ** (62 - LOG2 q)`, `e - (62 - LOG2 q)`, `sg`, `zs`, `0w`] mp_tac
     (Q.GENL [`t`, `Q`, `E`, `sg`, `zs`, `skw`] rnd_tail));
val _ = e impl_tac;
val _ = e (fs[Abbr `ts2`, Abbr `ts`, FLOOKUP_UPDATE]);
val _ = e (strip_tac >> asm_rewrite_tac[] >> simp_tac std_ss [LET_THM] >> simp[Abbr `ts2`, Abbr `ts`, state_component_equality]);
val _ = e (rpt (qpat_x_assum `evaluate _ = _` kall_tac) >> rpt (qpat_x_assum `FLOOKUP _ _ = _` kall_tac) >>
   qpat_x_assum `t.locals = _` kall_tac >> rpt (qpat_x_assum `Abbrev _` kall_tac) >> fs[]);
val _ = e (qunabbrev_tac `D` >> qmatch_goalsub_abbrev_tac `evaluate (_, ts2)` >>
   qspecl_then [`ts2`, `q`, `e`, `sg`, `zs`, `skw`] mp_tac (Q.GENL [`t`, `Q`, `E`, `sg`, `zs`, `skw`] rnd_tail) >>
   impl_tac >- (qpat_x_assum `24 <= _` mp_tac >> asm_rewrite_tac[EXP, MULT_RIGHT_1] >> strip_tac >>
                simp[Abbr `ts2`, FLOOKUP_UPDATE] >> fs[]) >>
   strip_tac >> asm_rewrite_tac[] >> simp_tac std_ss [LET_THM] >> simp[Abbr `ts2`, state_component_equality] >>
   rpt (qpat_x_assum `evaluate _ = _` kall_tac) >> rpt (qpat_x_assum `FLOOKUP _ _ = _` kall_tac) >>
   qpat_x_assum `t.locals = _` kall_tac >> fs[]);
val rnd_correct = save_thm ("rnd_correct", top_thm ());
val _ = drop ();
