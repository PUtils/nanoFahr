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
val [w2, w1] = whiles (rhs (concl rnd32_body_def));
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
                                   Term.compare (hd args, ``«p»``) = EQUAL end) handle _ => false) (rhs (concl rnd32_body_def));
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
     evaluate (rnd32_body, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (rnd_w sg zs q (skw <> 0w) e)))), t with <|locals := L; clock := ck|>)`;
val _ = e (strip_tac >> qspecl_then [`q`, `skw <> 0w`, `e`] mp_tac (Q.GENL [`q`, `sk`, `e`] norm_ok) >>
   impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp_tac std_ss [LET_THM] >> strip_tac >>
   rewrite_tac[rnd_w_def, rnd_spec_fin] >> simp_tac std_ss [LET_THM] >>
   rewrite_tac[rnd32_body_def] >> Q.ABBREV_TAC `D = ^decp` >> simp (gpuTacsLib.flag :: ss) >> Cases_on `skw = 0w` >> asm_rewrite_tac[] >> simp ss);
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

(* ---- udiv64: restoring division, as udiv32 in gpuOps but over 64 bits ---- *)

Theorem or_low:
  ((w : word64) << 1) || (v && 1w) = (w << 1) + (v && 1w)
Proof
  blastLib.BBLAST_TAC
QED

Theorem and_one:
  (n2w n : word64) && 1w = n2w (n MOD 2)
Proof
  ACCEPT_TAC (REWRITE_RULE [EXP_1, DECIDE ``2 - 1 = 1n``] (INST_TYPE [alpha |-> ``:64``] (Q.SPECL [`1`, `n`] WORD_AND_EXP_SUB1)))
QED

Theorem shift_in:
  X < 2 ** 64 ==>
  ((n2w R : word64) << 1) || ((n2w X >>> i) && 1w) = n2w (2 * R + X DIV 2 ** i MOD 2)
Proof
  strip_tac >> rewrite_tac[or_low] >> drule lsr_n2w >> disch_then (fn th => rewrite_tac [th]) >>
  rewrite_tac[and_one, WORD_MUL_LSL, word_mul_n2w, word_add_n2w] >> simp[]
QED

Theorem bit_clear:
  (n2w D << SUC i) && ((1w : word64) << i) = 0w
Proof
  rw[fcpTheory.CART_EQ, word_and_def, word_lsl_def, fcpTheory.FCP_BETA, word_0] >> CCONTR_TAC >> fs[] >>
  qpat_x_assum `1w ' _` mp_tac >> qabbrev_tac `j = i' - i` >> `j < 64 /\ 0 < j` by simp[Abbr `j`] >>
  simp[word_index, bitTheory.BIT_def, bitTheory.BITS_THM] >> Cases_on `j` >> fs[EXP] >>
  `1 < 2 * 2 ** n` by (`0 < 2 ** n` by simp[] >> decide_tac) >> simp[LESS_DIV_EQ_ZERO]
QED

Theorem or_bit:
  (n2w (D * 2 ** SUC i) : word64) || (1w << i) = n2w (D * 2 ** SUC i + 2 ** i)
Proof
  `(n2w (D * 2 ** SUC i) : word64) = n2w D << SUC i` by simp[WORD_MUL_LSL, word_mul_n2w] >>
  `(1w : word64) << i = n2w (2 ** i)` by simp[WORD_MUL_LSL, word_mul_n2w] >>
  metis_tac[WORD_ADD_OR, word_add_n2w, bit_clear]
QED

Theorem div_step:
  0 < y ==>
  let r = 2 * (n DIV 2 MOD y) + n MOD 2 in
  n MOD y = (if y <= r then r - y else r) /\ n DIV y = 2 * (n DIV 2 DIV y) + (if y <= r then 1 else 0)
Proof
  strip_tac >> simp_tac std_ss [LET_THM] >> qabbrev_tac `m = n DIV 2` >> qabbrev_tac `b = n MOD 2` >>
  `n = 2 * m + b /\ b < 2` by (simp[Abbr `m`, Abbr `b`] >> metis_tac[DIVISION, MULT_COMM, ADD_COMM, DECIDE ``0 < 2n``]) >>
  `m = m DIV y * y + m MOD y /\ m MOD y < y` by metis_tac[DIVISION] >>
  qabbrev_tac `d = m DIV y` >> qabbrev_tac `c = m MOD y` >>
  `n = (2 * d + (if y <= 2 * c + b then 1 else 0)) * y + (if y <= 2 * c + b then 2 * c + b - y else 2 * c + b)`
    by (rw[] >> decide_tac) >>
  pop_assum (fn th => once_rewrite_tac [th]) >> conj_tac >| [irule MOD_MULT, irule DIV_MULT] >> rw[] >> decide_tac
QED

Theorem dbl:
  (2 * d + 0n) * 2 ** i = d * 2 ** SUC i /\ (2 * d + 1n) * 2 ** i = d * 2 ** SUC i + 2 ** i
Proof
  simp_tac std_ss [EXP, RIGHT_ADD_DISTRIB, MULT_ASSOC] >> metis_tac[MULT_COMM, MULT_ASSOC]
QED

val ss = [panSemTheory.eval_def, mem_load_def, set_var_def, word_add_n2w] @ run_ss;
val udiv_while = find_term (fn t => is_comb t andalso (fst (dest_const (fst (strip_comb t))) = "While" handle _ => false))
                           (rhs (concl udiv64_body_def));

(* The loop: i bits to go, the quotient and remainder of the bits above them so far. *)
val _ = g `!i (t : (64, 'ffi) panSem$state).
    i <= 64 /\ X < 2 ** 64 /\ 0 < Y /\ Y < 2 ** 32 /\
    FLOOKUP t.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP t.locals «x» = SOME (ValWord (n2w X)) /\
    FLOOKUP t.locals «y» = SOME (ValWord (n2w Y)) /\
    FLOOKUP t.locals «q» = SOME (ValWord (n2w (X DIV 2 ** i DIV Y * 2 ** i))) /\
    FLOOKUP t.locals «rem» = SOME (ValWord (n2w (X DIV 2 ** i MOD Y))) /\ i <= t.clock ==>
    ?L. evaluate (^udiv_while, t) = (NONE, t with <|locals := L; clock := t.clock - i|>) /\
        FLOOKUP L «q» = SOME (ValWord (n2w (X DIV Y))) /\ FLOOKUP L «rem» = SOME (ValWord (n2w (X MOD Y)))`;
val _ = e (Induct >> rpt strip_tac);
val _ = e (simp[Once evaluate_def] >> fs ss >> qexists_tac `t.locals` >> fs[] >> simp[state_component_equality]);
val _ = e (`(n2w (SUC i) : word64) <> 0w /\ t.clock <> 0` by simp[]);
val _ = e (`(n2w (SUC i) : word64) - 1w = n2w i /\ w2n (n2w i : word64) = i` by (simp[ADD1, GSYM word_add_n2w])>>
   qabbrev_tac `wq : word64 = n2w (X DIV 2 ** SUC i DIV Y * 2 ** SUC i)` >>
   qabbrev_tac `wr : word64 = n2w (X DIV 2 ** SUC i MOD Y)` >> qabbrev_tac `wx : word64 = n2w X` >>
   qabbrev_tac `wy : word64 = n2w Y` >> qabbrev_tac `wi : word64 = n2w (SUC i)`);
val _ = e (`wi + -1w = n2w i` by (simp[Abbr `wi`, ADD1, GSYM word_add_n2w]) >>
   qpat_x_assum `!t'. _` (fn ih => simp[Once evaluate_def] >> simp (dec_clock_def :: ss) >> assume_tac ih));
val _ = e (`wr << 1 || 1w && wx >>> i = n2w (2 * (X DIV 2 ** SUC i MOD Y) + X DIV 2 ** i MOD 2)`
     by (simp_tac std_ss [Abbr `wr`, Abbr `wx`] >> once_rewrite_tac [WORD_AND_COMM] >> irule shift_in >>
         qpat_x_assum `X < 2 ** 64` mp_tac >> simp[]) >>
   pop_assum (fn th => rewrite_tac [th]) >>
   `X DIV 2 ** i DIV 2 = X DIV 2 ** SUC i` by simp[EXP, DIV_DIV_DIV_MULT]);
val _ = e (mp_tac (Q.SPECL [`Y`, `X DIV 2 ** i`] (Q.GENL [`y`, `n`] div_step)) >> impl_tac >- simp[] >>
   asm_rewrite_tac [] >> simp_tac std_ss [LET_THM] >> strip_tac >>
   qabbrev_tac `r = 2 * (X DIV 2 ** SUC i MOD Y) + X DIV 2 ** i MOD 2` >>
   `X DIV 2 ** SUC i MOD Y < Y /\ X DIV 2 ** i MOD 2 < 2` by simp[] >>
   `r < 2 * Y` by simp[Abbr `r`] >>
   `(n2w r <+ wy <=> r < Y)` by (simp[Abbr `wy`, word_lo_n2w] >> qpat_x_assum `Y < 2 ** 32` mp_tac >> simp[]));
val qv_tac = fn neg =>
  `X DIV 2 ** i DIV Y * 2 ** i = X DIV 2 ** SUC i DIV Y * 2 ** SUC i + (if Y <= r then 2 ** i else 0)`
     by (qpat_x_assum `X DIV 2 ** i DIV Y = _` (fn th => rewrite_tac [th]) >>
         qpat_assum (if neg then `~(Y <= r)` else `Y <= r`) (fn th => rewrite_tac [th]) >>
         rewrite_tac [dbl] >> rewrite_tac [ADD_0]);
val _ = e (Cases_on `r < Y` >| [`~(Y <= r)` by decide_tac >> qv_tac true, `Y <= r` by decide_tac >> qv_tac false]);
val _ = e (qpat_x_assum `!t'. _` (fn ih => simp (dec_clock_def :: ss) >> assume_tac ih));
val close_tac =
  qmatch_goalsub_abbrev_tac `evaluate (_, ts)` >>
  qpat_x_assum `!t'. _` (qspec_then `ts` mp_tac) >>
  impl_tac >- simp[Abbr `ts`, FLOOKUP_UPDATE, Abbr `wq`, Abbr `wx`, Abbr `wy`] >>
  strip_tac >> qexists_tac `L` >> fs[Abbr `ts`, FLOOKUP_UPDATE] >> simp[state_component_equality];
val _ = e close_tac;
val _ = e (`-1w * wy + n2w r = n2w (r - Y)` by (simp_tac std_ss [Abbr `wy`] >> irule sub_n2w >> decide_tac));
val _ = e (`wq || 1w << i = n2w (X DIV 2 ** SUC i DIV Y * 2 ** SUC i + 2 ** i)` by simp_tac std_ss [Abbr `wq`, or_bit]);
val _ = e (qpat_x_assum `!t'. _` (fn ih => simp (dec_clock_def :: ss) >> assume_tac ih));
val _ = e close_tac;
val udiv64_loop = save_thm ("udiv64_loop", top_thm ());
val _ = drop ();

Theorem udiv64_correct:
  t.locals = FEMPTY |+ («x», ValWord (n2w X)) |+ («y», ValWord (n2w Y)) /\
  X < 2 ** 64 /\ 0 < Y /\ Y < 2 ** 32 /\ 64 <= t.clock ==>
  ?L. evaluate (udiv64_body, (t : (64, 'ffi) panSem$state)) =
      (SOME (Return (ValWord (n2w (X DIV Y)))), t with <|locals := L; clock := t.clock - 64|>)
Proof
  strip_tac >> simp ([udiv64_body_def] @ ss) >> qmatch_goalsub_abbrev_tac `evaluate (_, ts)` >>
  qspecl_then [`64`, `ts`] mp_tac (Q.INST [`X` |-> `X`, `Y` |-> `Y`] udiv64_loop) >>
  impl_tac >- (simp[Abbr `ts`, FLOOKUP_UPDATE] >> qpat_x_assum `X < 2 ** 64` mp_tac >> simp[LESS_DIV_EQ_ZERO]) >>
  strip_tac >> simp[Abbr `ts`] >> fs[FLOOKUP_UPDATE] >> simp (ss @ [empty_locals_def]) >> simp[state_component_equality]
QED

(* ---- Calls ---- *)

Theorem fops_lookup:
  ops_in c ==>
  FLOOKUP c «rnd32» = SOME ([(«sg», One); («zs», One); («q», One); («sk», One); («e», One)], rnd32_body, One) /\
  FLOOKUP c «udiv64» = SOME ([(«x», One); («y», One)], udiv64_body, One) /\
  FLOOKUP c «fmul32» = SOME ([(«x», One); («y», One)], fmul32_body, One) /\
  FLOOKUP c «fdiv32» = SOME ([(«x», One); («y», One)], fdiv32_body, One) /\
  FLOOKUP c «fadd32» = SOME ([(«x», One); («y», One)], fadd32_body, One) /\
  FLOOKUP c «fsqrt32» = SOME ([(«x», One)], fsqrt32_body, One) /\
  FLOOKUP c «itof» = SOME ([(«x», One); («uns», One)], itof_body, One) /\
  FLOOKUP c «ftoi32» = SOME ([(«x», One); («uns», One)], ftoi32_body, One) /\
  FLOOKUP c «fkey» = SOME ([(«x», One)], fkey_body, One) /\
  FLOOKUP c «fcmp32» = SOME ([(«op», One); («x», One); («y», One)], fcmp32_body, One)
Proof
  rw[ops_in_def] >> first_x_assum irule >> simp[ops_code_def]
QED

(* A call of a function whose body returns v using the clock down to ck (as in gpuOps). *)
Theorem fcall_fn:
  FLOOKUP t.code f = SOME (ps, body, One) /\ OPT_MMAP (eval t) es = SOME args /\
  ALL_DISTINCT (MAP FST ps) /\ LIST_REL (\p a. SND p = shape_of a) ps args /\ t.clock <> 0 /\
  (?L. evaluate (body, dec_clock t with locals := FEMPTY |++ ZIP (MAP FST ps, args)) =
         (SOME (Return (ValWord v)), (dec_clock t with locals := FEMPTY |++ ZIP (MAP FST ps, args)) with <|locals := L; clock := ck|>)) /\
  ck < t.clock ==>
  evaluate (DecCall rt One f es p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord v) (t with clock := ck)))
Proof
  rpt strip_tac >> simp[Once evaluate_def, lookup_code_def, shape_of_def] >>
  fs[fix_clock_def, dec_clock_def, shape_of_def] >>
  `t with <|locals := t.locals; clock := ck|> = t with clock := ck` by simp[state_component_equality] >> simp[]
QED

Theorem call_rnd:
  ops_in t.code /\ eval t e1 = SOME (ValWord (w2w (sg : word32))) /\ eval t e2 = SOME (ValWord (w2w (zs : word32))) /\
  eval t e3 = SOME (ValWord (n2w q)) /\ eval t e4 = SOME (ValWord skw) /\ eval t e5 = SOME (ValWord (n2w e)) /\
  0 < q /\ q < 2 ** 63 /\ (skw <> 0w ==> 2 ** 25 <= q) /\ 62 <= e /\ e < 2 ** 32 /\ 131 <= t.clock ==>
  ?ck. t.clock - 131 <= ck /\ ck < t.clock /\
    evaluate (DecCall rt One «rnd32» [e1; e2; e3; e4; e5] p1, (t : (64, 'ffi) panSem$state)) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (w2w (rnd_w sg zs q (skw <> 0w) e))) (t with clock := ck)))
Proof
  strip_tac >> drule fops_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («sg», ValWord (w2w sg)) |+ («zs», ValWord (w2w zs)) |+ («q», ValWord (n2w q)) |+
                («sk», ValWord skw) |+ («e», ValWord (n2w e))`, `sg`, `zs`, `q`, `skw`, `e`] mp_tac
    (Q.GENL [`t`, `sg`, `zs`, `q`, `skw`, `e`] rnd_correct) >>
  impl_tac >- (simp[dec_clock_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >>
  strip_tac >> qexists_tac `ck` >> fs[dec_clock_def] >> irule fcall_fn >>
  simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >> qexists_tac `L` >> simp[state_component_equality]
QED

Theorem call_udiv64:
  ops_in t.code /\ eval t e1 = SOME (ValWord (n2w X)) /\ eval t e2 = SOME (ValWord (n2w Y)) /\
  X < 2 ** 64 /\ 0 < Y /\ Y < 2 ** 32 /\ 65 <= t.clock ==>
  evaluate (DecCall rt One «udiv64» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (n2w (X DIV Y))) (t with clock := t.clock - 65)))
Proof
  strip_tac >> drule fops_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («x», ValWord (n2w X)) |+ («y», ValWord (n2w Y))`, `X`, `Y`] mp_tac
    (Q.GENL [`t`, `X`, `Y`] udiv64_correct) >>
  impl_tac >- simp[dec_clock_def] >>
  strip_tac >> irule fcall_fn >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
  fs[dec_clock_def] >> qexists_tac `L` >> simp[state_component_equality]
QED

(* ---- fmul ---- *)

val zx_bits = prove(``((0x7FFFFFFFw && w2w (a:word32) : word64) = w2w (0x7FFFFFFFw && a)) /\
   ((0x7F800000w <+ (w2w (a:word32) : word64)) <=> 0x7F800000w <+ a) /\
   (((w2w (a:word32) : word64) = 0x7F800000w) <=> a = 0x7F800000w) /\
   (((w2w (a:word32) : word64) = 0w) <=> a = 0w) /\
   ((0x80000000w && (w2w (a:word32) ?? w2w (b:word32)) : word64) = w2w (0x80000000w && (a ?? b))) /\
   ((w2w (a:word32) || 0x7F800000w : word64) = w2w (a || 0x7F800000w)) /\
   ((0x7F800000w || w2w (a:word32) : word64) = w2w (a || 0x7F800000w))``, rpt conj_tac >> BBLAST_TAC);
val lsr_w2w = prove(``(w2w (x:word32) : word64) >>> n = n2w (w2n x DIV 2 ** n)``,
  rewrite_tac[w2w_def] >> irule lsr_n2w >> assume_tac (INST_TYPE [alpha |-> ``:32``] w2n_lt) >> pop_assum (qspec_then `x` mp_tac) >> simp[]);
val and_mask = prove(``(n2w (2 ** k - 1) && n2w a : word64) = n2w (a MOD 2 ** k)``,
  once_rewrite_tac[WORD_AND_COMM] >> rewrite_tac[WORD_AND_EXP_SUB1]);
val fields64 = prove(``((255w && ((w2w (x:word32) : word64) >>> 23)) = n2w (fexp x)) /\ ((8388607w && w2w x : word64) = n2w (ffrac x))``,
  rewrite_tac[lsr_w2w, fexp_def, ffrac_def] >> conj_tac >-
    (qspecl_then [`8`, `w2n x DIV 2 ** 23`] mp_tac (Q.GENL [`k`, `a`] and_mask) >> simp[]) >>
  qspecl_then [`23`, `w2n x`] mp_tac (Q.GENL [`k`, `a`] and_mask) >> simp[w2w_def]);
val or_top = prove(``a < 2 ** 23 ==> (8388608w || n2w a : word64) = n2w (2 ** 23 + a)``,
  strip_tac >> rewrite_tac[GSYM word_add_n2w] >>
  `(n2w a : word64) = 8388607w && n2w a` by (qspecl_then [`23`, `a`] mp_tac (Q.GENL [`k`, `a`] and_mask) >> simp[]) >>
  pop_assum SUBST1_TAC >> simp_tac std_ss [EVAL ``(n2w (2 ** 23) : word64)``] >> BBLAST_TAC);
val fexp_w0 = prove(``((n2w (fexp x) : word64) = 0w) <=> fexp x = 0``,
  `fexp x < 18446744073709551616` by (mp_tac (Q.SPEC `x` (GEN_ALL fexp_lt)) >> simp[]) >> simp[]);
val or_ffrac = prove(``(n2w (ffrac x) || 0x800000w : word64) = n2w (2 ** 23 + ffrac x)``,
  once_rewrite_tac[WORD_OR_COMM] >> irule or_top >> rewrite_tac[fexp_lt]);
val fin_facts = prove(``~(0x7F800000w <+ 0x7FFFFFFFw && x) /\ ~(0x7FFFFFFFw && x = 0x7F800000w) /\ ~(0x7FFFFFFFw && x = 0w) ==>
     0 < mant x /\ mant x < 2 ** 24 /\ 1 <= eexp x /\ eexp x <= 254``,
  once_rewrite_tac[WORD_AND_COMM] >> rewrite_tac[mag_cases] >> strip_tac >>
  `fexp x < 256` by rewrite_tac[fexp_lt] >> `fexp x < 255` by (Cases_on `ffrac x = 0` >> fs[] >> decide_tac) >>
  drule eexp_range >> strip_tac >> `mant x <> 0` by asm_rewrite_tac[mant_zero] >> rewrite_tac[mant_lt] >> decide_tac);
val ss = [panSemTheory.eval_def, set_var_def, word_add_n2w] @ run_ss;
val _ = g `t.locals = FEMPTY |+ («x», ValWord (w2w (x : word32))) |+ («y», ValWord (w2w (y : word32))) /\ ops_in t.code /\ 140 <= t.clock ==>
   ?L ck. t.clock - 140 <= ck /\ ck <= t.clock /\
     evaluate (fmul32_body, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (fmul_w x y)))), t with <|locals := L; clock := ck|>)`;
val _ = e (strip_tac >> simp_tac std_ss [fmul_w_def, LET_THM] >> rewrite_tac[fmul32_body_def] >>
   rpt (CHANGED_TAC (simp ([gpuTacsLib.flag, flag_ops, zx_bits, fields64, fexp_w0, or_ffrac] @ ss)) ORELSE IF_CASES_TAC));
val triv_tac = qexists_tac `FEMPTY` >> qexists_tac `t.clock` >> simp[state_component_equality] >> NO_TAC;
fun fin_of v = qspec_then v mp_tac (Q.GEN `x` fin_facts) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac;
val prod_tac =
  `0 < mant x * mant y /\ mant x * mant y < 2 ** 63` by
     (rewrite_tac[ZERO_LESS_MULT] >> conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      irule LESS_EQ_LESS_TRANS >> qexists_tac `2 ** 24 * 2 ** 24` >> conj_tac >- EVAL_TAC >> irule LESS_MONO_MULT2 >> decide_tac);
fun mant_rw v =
  TRY (qpat_assum `fexp ^v = 0` (fn th => `ffrac ^v = mant ^v` by simp[mant_def, th]) >> pop_assum (fn th => rewrite_tac[th])) >>
  TRY (qpat_assum `fexp ^v <> 0` (fn th => `2 ** 23 + ffrac ^v = mant ^v /\ fexp ^v = eexp ^v` by simp[mant_def, eexp_def, th]) >>
       pop_assum (fn th => rewrite_tac[th]));
val rnd_leaf_tac =
  RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM]) >> rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  fin_of `x` >> fin_of `y` >> prod_tac >> mant_rw ``x:word32`` >> mant_rw ``y:word32`` >>
  qmatch_goalsub_abbrev_tac `evaluate (DecCall _ _ _ _ pp, ts)` >>
  qspecl_then [`ts`, `Var Local «sg»`, `Var Local «sg»`, `Panop Mul [Var Local «ma»; Var Local «mb»]`, `Const 0w`,
               `Op Add [Var Local «ea»; Var Local «eb»; Const 212w]`,
               `0x80000000w && (x ?? y)`, `0x80000000w && (x ?? y)`, `mant x * mant y`, `0w`, `eexp x + (eexp y + 212)`, `«res»`, `pp`]
    mp_tac (Q.GENL [`t`, `e1`, `e2`, `e3`, `e4`, `e5`, `sg`, `zs`, `q`, `skw`, `e`, `rt`, `p1`] call_rnd) >>
  impl_tac >- (simp ([Abbr `ts`, FLOOKUP_UPDATE, word_mul_n2w] @ ss) >> fs[eexp_def, word_add_n2w] >> decide_tac) >>
  strip_tac >> asm_rewrite_tac[] >> qunabbrev_tac `pp` >> simp ([empty_locals_def] @ ss) >>
  simp[state_component_equality] >> qunabbrev_tac `ts` >> fs[];
val _ = e (FIRST [triv_tac, triv_tac]);
val _ = e (FIRST [triv_tac]);
val _ = e triv_tac;
val _ = e triv_tac;
val _ = e rnd_leaf_tac;
val _ = e rnd_leaf_tac;
val _ = e rnd_leaf_tac;
val _ = e rnd_leaf_tac;
val fmul_correct = save_thm ("fmul_correct", top_thm ());
val _ = drop ();

(* ---- fdiv: both significands normalised by shl_loop, the quotient from udiv64, then rnd ---- *)

val _ = g `!n (t : (64, 'ffi) panSem$state) M Kv. LOG2 M + n = 23 /\ 0 < M /\ n <= Kv /\ Kv < 2 ** 64 /\ m <> k /\
    FLOOKUP t.locals m = SOME (ValWord (n2w M)) /\ FLOOKUP t.locals k = SOME (ValWord (n2w Kv)) /\ n <= t.clock ==>
    ?L. evaluate (While (Cmp Lower (Var Local m) (Const 0x800000w))
           (Seq (Seq (Annot a1 l1) (Assign Local m (Shift Lsl (Var Local m) (Const 1w))))
                (Seq (Annot a2 l2) (Assign Local k (Op Sub [Var Local k; Const 1w])))), t) =
          (NONE, t with <|locals := L; clock := t.clock - n|>) /\
        FLOOKUP L m = SOME (ValWord (n2w (M * 2 ** n))) /\ FLOOKUP L k = SOME (ValWord (n2w (Kv - n))) /\
        !v. v <> m /\ v <> k ==> FLOOKUP L v = FLOOKUP t.locals v`;
val _ = e (Induct >> rpt strip_tac >> drule log2_prop >> strip_tac);
val _ = e (`LOG2 M = 23` by decide_tac >> `2 ** 23 <= M /\ M < 2 ** 64` by (fs[] >> irule LESS_TRANS >> qexists_tac `2 ** 24` >> simp[]) >>
   `~((n2w M : word64) <+ 0x800000w)` by (rfs[word_lo_n2w] >> fs[]) >>
   simp[Once evaluate_def] >> fs ss >> qexists_tac `t.locals` >> simp[state_component_equality]);
val _ = e (`M < 2 ** 23` by (irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** SUC (LOG2 M)` >> asm_rewrite_tac[] >> asm_simp_tac arith_ss [EXP_BASE_LE_MONO]) >>
   `(n2w M : word64) <+ 0x800000w` by (rfs[word_lo_n2w] >> fs[]) >>
   `t.clock <> 0` by decide_tac);
val _ = e (`(n2w Kv : word64) + -1w = n2w (Kv - 1)` by (rewrite_tac[GSYM word_sub_def] >> qspecl_then [`Kv`, `1`] mp_tac (INST_TYPE [alpha |-> ``:64``] n2w_sub) >> impl_tac >- decide_tac >> disch_then (fn th => rewrite_tac[th])));
val _ = e (`(n2w M : word64) << 1 = n2w (M * 2)` by simp[WORD_MUL_LSL, word_mul_n2w]);
val _ = e (qpat_x_assum `!t'. _` (fn ih => simp[Once evaluate_def] >> qpat_assum `m <> k` (fn th => simp (th :: GSYM th :: dec_clock_def :: ss)) >> assume_tac ih));
val _ = e (qmatch_goalsub_abbrev_tac `evaluate (_, ts)` >>
   first_x_assum (qspecl_then [`ts`, `M * 2`, `Kv - 1`] mp_tac));
val _ = e (impl_tac >- (simp[Abbr `ts`, FLOOKUP_UPDATE] >> rpt conj_tac >> TRY decide_tac >> TRY (fs[] >> NO_TAC) >>
     `LOG2 (2 * M) = LOG2 M + 1` by (`2 * M = M * 2 ** 1` by simp[] >> pop_assum SUBST1_TAC >> irule log2_mult >> decide_tac) >>
     decide_tac));
val _ = e (strip_tac >> qexists_tac `L` >> fs[Abbr `ts`, FLOOKUP_UPDATE] >>
   `M * 2 * 2 ** n = M * 2 ** SUC n /\ Kv - 1 - n = Kv - SUC n /\ t.clock - 1 - n = t.clock - SUC n` by simp[EXP] >>
   fs[] >> simp[state_component_equality]);
val shl_loop = save_thm ("shl_loop", top_thm ());
val _ = drop ();

val triv_tac = qexists_tac `FEMPTY` >> qexists_tac `t.clock` >> simp[state_component_equality] >> NO_TAC;
fun fin_of v = qspec_then v mp_tac (Q.GEN `x` fin_facts) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac;
val prod_tac =
  `0 < mant x * mant y /\ mant x * mant y < 2 ** 63` by
     (rewrite_tac[ZERO_LESS_MULT] >> conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      irule LESS_EQ_LESS_TRANS >> qexists_tac `2 ** 24 * 2 ** 24` >> conj_tac >- EVAL_TAC >> irule LESS_MONO_MULT2 >> decide_tac);
fun mant_rw v =
  TRY (qpat_assum `fexp ^v = 0` (fn th => `ffrac ^v = mant ^v` by simp[mant_def, th]) >> pop_assum (fn th => rewrite_tac[th])) >>
  TRY (qpat_assum `fexp ^v <> 0` (fn th => `2 ** 23 + ffrac ^v = mant ^v /\ fexp ^v = eexp ^v` by simp[mant_def, eexp_def, th]) >>
       pop_assum (fn th => rewrite_tac[th]));

fun is_ev_while t = (let val (f, args) = strip_comb t in fst (dest_const f) = "evaluate" andalso
                      fst (dest_const (fst (strip_comb (fst (pairSyntax.dest_pair (hd args)))))) = "While" end) handle _ => false;
fun closed_in w t = List.all (fn v => op_mem aconv v (free_vars w)) (free_vars t);
val shl_pat = (lhs o hd o strip_conj o snd o strip_exists o snd o dest_imp o snd o strip_forall o concl) shl_loop;
fun loop_tac nq mq kq (g as (asl, w)) =
  let val tm = hd (filter (closed_in w) (find_terms is_ev_while w))
      val (s1, _) = match_term (rator (rand (rator (rator (rator shl_pat))))) (rator tm) handle _ =>
                    match_term (fst (pairSyntax.dest_pair (rand shl_pat))) (fst (pairSyntax.dest_pair (rand tm)))
      val st = snd (pairSyntax.dest_pair (rand tm))
      val th = INST s1 (SPEC_ALL shl_loop)
  in (qspecl_then [nq, `^st`, mq, kq] mp_tac (GENL [``n:num``, ``t : (64, 'ffi) panSem$state``, ``M:num``, ``Kv:num``] th)) g end;
val nsh_facts = prove(``0 < m /\ m < 2 ** 24 ==> LOG2 m + nsh m = 23 /\ nsh m <= 23 /\ 2 ** 23 <= m * 2 ** nsh m /\ m * 2 ** nsh m < 2 ** 24``,
  strip_tac >> drule_all nsh_ok >> strip_tac >> asm_rewrite_tac[] >>
  `2 ** LOG2 m <= m /\ m < 2 ** SUC (LOG2 m)` by (irule log2_prop >> first_assum ACCEPT_TAC) >>
  `LOG2 m < 24` by (`2n ** LOG2 m < 2 ** 24` by decide_tac >> fs[EXP_BASE_LT_MONO]) >> rewrite_tac[nsh_def] >> decide_tac);
fun nsh_of v = qspec_then v mp_tac (Q.GEN `m` nsh_facts) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac;
fun lp_tac nq mq kq =
  loop_tac nq mq kq >>
  impl_tac >- (ASSUM_LIST (fn ths => simp (filter (is_forall o concl) ths @ [FLOOKUP_UPDATE])) >> fs[eexp_def] >> decide_tac) >>
  strip_tac >> asm_rewrite_tac[] >> ASSUM_LIST (fn ths => simp (filter (is_forall o concl) ths @ ss));
val udiv_call_tac =
  qmatch_goalsub_abbrev_tac `(«n», ValWord (n2w NX))` >>
  qmatch_goalsub_abbrev_tac `evaluate (DecCall «qd» One «udiv64» _ pq, ts)` >>
  qspecl_then [`ts`, `Var Local «n»`, `Var Local «mb»`, `NX`, `B`, `«qd»`, `pq`] mp_tac
    (Q.GENL [`t`, `e1`, `e2`, `X`, `Y`, `rt`, `p1`] call_udiv64) >>
  impl_tac >- (fs[Abbr `ts`, FLOOKUP_UPDATE, eval_def] >> fs[Abbr `NX`]) >>
  disch_then (fn th => rewrite_tac[th]) >> qunabbrev_tac `pq` >> qunabbrev_tac `ts` >>
  ASSUM_LIST (fn ths => simp (filter (is_forall o concl) ths @ [WORD_MUL_LSL, word_mul_n2w] @ ss));
val rem_ne = prove(``NX < 2 ** 64 /\ 0 < B ==> ((NX MOD 18446744073709551616 <> B * (NX DIV B) MOD 18446744073709551616) <=> NX MOD B <> 0)``,
  strip_tac >> once_rewrite_tac[MULT_COMM] >> `NX = NX DIV B * B + NX MOD B` by metis_tac[DIVISION] >>
  qabbrev_tac `D = NX DIV B * B` >> qabbrev_tac `R = NX MOD B` >>
  `NX MOD 18446744073709551616 = NX /\ D MOD 18446744073709551616 = D` by (conj_tac >> irule LESS_MOD >> fs[]) >>
  asm_rewrite_tac[] >> decide_tac);
val dp_tac =
  qspecl_then [`mant x`, `eexp x`, `mant y`, `eexp y`] mp_tac (Q.GENL [`mx`, `ex`, `my`, `ey`] div_parts_ok) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `div_parts _ _ _ _ = _` (fn th => rewrite_tac[th]) >> simp_tac std_ss [] >>
  qpat_assum `Abbrev (A = _)` (fn a => qpat_assum `Abbrev (B = _)` (fn b =>
     qpat_x_assum `div_parts _ _ _ _ = _` (mp_tac o REWRITE_RULE (map (GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) [a, b]) o
                                           SIMP_RULE std_ss [div_parts_def, LET_THM]))) >>
  asm_rewrite_tac[] >> strip_tac >>
  `q = NX DIV B /\ (sk <=> NX MOD B <> 0)` by (qunabbrev_tac `NX` >> fs[]);
val wsub = prove(``QQ <= PP ==> (n2w PP + -1w * n2w QQ : word64) = n2w (PP - QQ)``,
  strip_tac >> once_rewrite_tac[WORD_ADD_COMM] >> irule sub_n2w >> first_assum ACCEPT_TAC);
val neg1 = prove(``1 <= R ==> (n2w R + -1w : word64) = n2w (R - 1)``, strip_tac >> irule neg_n2w >> first_assum ACCEPT_TAC);
val exp_tac =
  qmatch_goalsub_abbrev_tac `n2w PP + -1w * n2w QQ` >>
  `QQ <= PP` by (qunabbrev_tac `PP` >> qunabbrev_tac `QQ` >> decide_tac) >>
  qpat_x_assum `QQ <= PP` (fn th => rewrite_tac[MATCH_MP wsub th]) >>
  TRY (`1 <= PP - QQ` by (qunabbrev_tac `PP` >> qunabbrev_tac `QQ` >> decide_tac) >>
       qpat_x_assum `1 <= _` (fn th => rewrite_tac[MATCH_MP neg1 th])) >>
  AP_TERM_TAC >> qunabbrev_tac `PP` >> qunabbrev_tac `QQ` >> qpat_x_assum `_ = e` (SUBST1_TAC o SYM) >> decide_tac;
val wsubc = prove(``QQ <= PP + CC ==> (n2w PP + -1w * n2w QQ + n2w CC : word64) = n2w (PP + CC - QQ)``,
  strip_tac >> rewrite_tac[GSYM WORD_ADD_ASSOC] >> CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV WORD_ADD_COMM))) >>
  rewrite_tac[WORD_ADD_ASSOC, word_add_n2w] >> irule wsub >> first_assum ACCEPT_TAC);
val wfix_tac =
  qmatch_goalsub_abbrev_tac `n2w PP + -1w * n2w QQ + n2w CC = n2w RR` >>
  `QQ <= PP + CC` by (map_every qunabbrev_tac [`PP`, `QQ`, `CC`] >> decide_tac) >>
  qpat_x_assum `QQ <= _` (fn th => rewrite_tac[MATCH_MP wsubc th]) >> AP_TERM_TAC >>
  map_every qunabbrev_tac [`PP`, `QQ`, `CC`, `RR`] >> decide_tac;
val fdiv_leaf_tac =
  RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM]) >> rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  fin_of `x` >> fin_of `y` >> mant_rw ``x:word32`` >> mant_rw ``y:word32`` >>
  nsh_of `mant x` >> nsh_of `mant y` >> lp_tac `nsh (mant x)` `mant x` `eexp x + 64` >> lp_tac `nsh (mant y)` `mant y` `eexp y + 64` >>
  qabbrev_tac `A = mant x * 2 ** nsh (mant x)` >> qabbrev_tac `B = mant y * 2 ** nsh (mant y)` >>
  `((n2w A : word64) <+ n2w B <=> A < B)` by (rewrite_tac[word_lo_n2w] >> fs[]) >> pop_assum (fn th => rewrite_tac[th, gpuTacsLib.flag]) >>
  Cases_on `A < B` >> asm_rewrite_tac[] >> simp ([WORD_MUL_LSL, word_mul_n2w] @ ss) >>
  udiv_call_tac >>
  `NX < 2 ** 64 /\ 0 < B` by fs[Abbr `NX`] >> drule_all rem_ne >> disch_then (fn th => rewrite_tac[th, gpuTacsLib.flag]) >>
  Cases_on `NX MOD B <> 0` >> asm_rewrite_tac[] >> simp ss >>
  dp_tac >>
  qmatch_goalsub_abbrev_tac `evaluate (DecCall «res» One «rnd32» _ pp, ts)` >>
  qspecl_then [`ts`, `Var Local «sg»`, `Var Local «sg»`, `Var Local «qd»`, `Var Local «sk»`,
               `Op Sub [Op Add [Var Local «ka»; Const 473w]; Var Local «kb»]`,
               `0x80000000w && (x ?? y)`, `0x80000000w && (x ?? y)`, `q`, `if NX MOD B <> 0 then 1w else 0w`, `e`, `«res»`, `pp`]
    mp_tac (Q.GENL [`t`, `e1`, `e2`, `e3`, `e4`, `e5`, `sg`, `zs`, `q`, `skw`, `e`, `rt`, `p1`] call_rnd) >>
  impl_tac >- (fs[Abbr `ts`, FLOOKUP_UPDATE, eval_def] >> simp ss >> exp_tac) >>
  strip_tac >> asm_rewrite_tac[] >> qunabbrev_tac `pp` >> simp ([empty_locals_def] @ ss) >>
  simp[state_component_equality] >> qunabbrev_tac `ts` >> fs[] >> rw[] >> fs[] >>
  ASSUM_LIST (fn ths => fs (filter (is_forall o concl) ths @ [FLOOKUP_UPDATE])) >> TRY wfix_tac;

val _ = g `t.locals = FEMPTY |+ («x», ValWord (w2w (x : word32))) |+ («y», ValWord (w2w (y : word32))) /\ ops_in t.code /\ 300 <= t.clock ==>
   ?L ck. t.clock - 300 <= ck /\ ck <= t.clock /\
     evaluate (fdiv32_body, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (fdiv_w x y)))), t with <|locals := L; clock := ck|>)`;
val _ = e (strip_tac >> simp_tac std_ss [fdiv_w_def, LET_THM] >> rewrite_tac[fdiv32_body_def] >>
   rpt (CHANGED_TAC (simp ([gpuTacsLib.flag, flag_ops, zx_bits, fields64, fexp_w0, or_ffrac] @ ss)) ORELSE IF_CASES_TAC) >> TRY triv_tac >> fdiv_leaf_tac);
val fdiv_correct = save_thm ("fdiv_correct", top_thm ());
val _ = drop ();

(* ---- fadd: the tail from aa on proved once over numbers, then the eight cases of which operand is larger and which are subnormal ---- *)

val deca = find_term (fn t => (let val (f, args) = strip_comb t in fst (dest_const f) = "Dec" andalso length args = 4 andalso
                                   Term.compare (hd args, ``«aa»``) = EQUAL end) handle _ => false) (rhs (concl fadd32_body_def));
val zx2 = prove(``((w2w (a:word32) ?? w2w (b:word32) : word64) && 0x80000000w = 0w <=> (word_msb a <=> word_msb b)) /\
   ((w2w (a:word32) : word64) && 0x80000000w = w2w (a && 0x80000000w)) /\
   ((w2w (x:word32) : word64) && w2w (y:word32) && 0x80000000w = w2w (x && y && 0x80000000w))``, rpt conj_tac >> BBLAST_TAC);
val zx3 = prove(``((0x80000000w && (w2w (a:word32) ?? w2w (b:word32)) : word64) = 0w <=> (word_msb a <=> word_msb b)) /\
   ((w2w (x:word32) : word64) && w2w (0x80000000w && (y:word32)) = w2w (0x80000000w && x && y)) /\
   ((0x80000000w && w2w (a:word32) : word64) = w2w (0x80000000w && a))``, rpt conj_tac >> BBLAST_TAC);
val n2w0 = prove(``X < 2 ** 64 ==> (((n2w X : word64) = 0w) <=> X = 0)``, strip_tac >> fs[]);
val add_le = prove(``MB <= MA * 2 ** (EA - EB) /\ (39 <= EA - EB ==> 2 ** 23 <= MA) ==>
   274877906944 * MB DIV 2 ** (EA - EB) <= 274877906944 * MA /\
   (274877906944 * MB MOD 2 ** (EA - EB) <> 0 ==> 274877906944 * MB DIV 2 ** (EA - EB) + 1 <= 274877906944 * MA) /\
   (64 <= EA - EB ==> 1 <= 274877906944 * MA)``,
  strip_tac >> qabbrev_tac `D = EA - EB` >> `0 < 2n ** D` by simp[] >>
  `274877906944 * MB <= 274877906944 * MA * 2 ** D` by (rewrite_tac[GSYM MULT_ASSOC] >> simp[]) >>
  qabbrev_tac `BB = 274877906944 * MB` >> qabbrev_tac `AA = 274877906944 * MA` >> qabbrev_tac `P = 2n ** D` >>
  `BB = BB DIV P * P + BB MOD P /\ BB MOD P < P` by metis_tac[DIVISION] >>
  qabbrev_tac `BQ = BB DIV P` >> qabbrev_tac `R = BB MOD P` >> rpt conj_tac
  >- (CCONTR_TAC >> `AA + 1 <= BQ` by decide_tac >>
      `(AA + 1) * P <= BQ * P` by (irule LESS_MONO_MULT >> first_assum ACCEPT_TAC) >>
      pop_assum (assume_tac o REWRITE_RULE [RIGHT_ADD_DISTRIB, MULT_LEFT_1]) >> decide_tac)
  >- (strip_tac >> CCONTR_TAC >> `AA <= BQ` by decide_tac >>
      `AA * P <= BQ * P` by (irule LESS_MONO_MULT >> first_assum ACCEPT_TAC) >> decide_tac) >>
  strip_tac >> `2 ** 23 <= MA` by (first_x_assum irule >> decide_tac) >> `0 < MA` by (irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** 23` >> conj_tac >- simp[] >> first_assum ACCEPT_TAC) >> qunabbrev_tac `AA` >> decide_tac);
fun call_tac2 lems extra dtac (g as (asl, w)) =
  let val th0 = tryfind (fn tm => tryfind (gpuTacsLib.inst_call asl extra tm) lems) (find_terms gpuTacsLib.is_dc w)
      val th = INST [``sg:word32`` |-> ``0x80000000w && (aw:word32)``, ``zs:word32`` |-> ``0w:word32``, ``e:num`` |-> ``(EA:num) + 324``] th0
  in (mp_tac th >> impl_tac >- dtac >> disch_then (fn th0 =>
        REPEAT_TCL CHOOSE_THEN (fn th =>
          let val cs = CONJUNCTS th
              val eqn = last cs
              val side = map (SIMP_RULE (srw_ss()) []) (List.take (cs, length cs - 1))
          in map_every assume_tac side >> once_rewrite_tac [eqn] end) th0)) g end;
val _ = g `FLOOKUP t.locals «ma» = SOME (ValWord (n2w MA)) /\ FLOOKUP t.locals «ea» = SOME (ValWord (n2w EA)) /\
   FLOOKUP t.locals «mb» = SOME (ValWord (n2w MB)) /\ FLOOKUP t.locals «eb» = SOME (ValWord (n2w EB)) /\
   FLOOKUP t.locals «a» = SOME (ValWord (w2w (aw : word32))) /\ FLOOKUP t.locals «b» = SOME (ValWord (w2w (bw : word32))) /\
   FLOOKUP t.locals «x» = SOME (ValWord (w2w (x : word32))) /\ FLOOKUP t.locals «y» = SOME (ValWord (w2w (y : word32))) /\
   ops_in t.code /\ MA < 2 ** 24 /\ MB < 2 ** 24 /\ EB <= EA /\ EA <= 254 /\ MB <= MA * 2 ** (EA - EB) /\
   (39 <= EA - EB ==> 2 ** 23 <= MA) /\ 132 <= t.clock ==>
   ?L ck. t.clock - 132 <= ck /\ ck <= t.clock /\
     evaluate (^deca, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (let (q, sk) = add_parts MA EA MB EB (word_msb aw <> word_msb bw) in
          if q = 0 then x && y && 0x80000000w else rnd_w (aw && 0x80000000w) 0w q sk (EA + 324))))),
        t with <|locals := L; clock := ck|>)`;
val _ = e (strip_tac >> simp_tac std_ss [add_parts_def, LET_THM] >>
   `274877906944 * MA < 2 ** 62 /\ 274877906944 * MB < 2 ** 62` by (qpat_x_assum `MA < _` mp_tac >> qpat_x_assum `MB < _` mp_tac >> simp[]) >>
   `274877906944 * MA < 2 ** 64 /\ 274877906944 * MB < 2 ** 64` by fs[] >>
   `274877906944 * MA < 18446744073709551616 /\ 274877906944 * MB < 18446744073709551616` by fs[] >>
   drule_all add_le >> strip_tac >>
   `274877906944 * MA + 274877906944 * MB DIV 2 ** (EA - EB) < 18446744073709551616` by
      (`274877906944 * MB DIV 2 ** (EA - EB) <= 274877906944 * MB` by simp[DIV_LESS_EQ] >> fs[]) >>
   qspecl_then [`MA`, `MB`, `EA`, `EB`, `word_msb aw <> word_msb bw`, `FST (add_parts MA EA MB EB (word_msb aw <> word_msb bw))`,
                `SND (add_parts MA EA MB EB (word_msb aw <> word_msb bw))`] mp_tac
     (Q.GENL [`ma`, `mb`, `ea`, `eb`, `diff`, `q`, `sk`] add_val) >>
   impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rewrite_tac[pairTheory.PAIR]) >> strip_tac >>
   qpat_x_assum `_ < 2 ** 63` (assume_tac o SIMP_RULE std_ss [add_parts_def, LET_THM]) >>
   qpat_x_assum `SND _ ==> _` (assume_tac o SIMP_RULE std_ss [add_parts_def, LET_THM]) >>
   `(n2w EA : word64) + -1w * n2w EB = n2w (EA - EB)` by (irule wsub >> first_assum ACCEPT_TAC) >>
   `((n2w (EA - EB) : word64) <+ 64w <=> EA - EB < 64) /\ (EA - EB) MOD 18446744073709551616 = EA - EB` by
      (rewrite_tac[word_lo_n2w] >> `EA - EB < 18446744073709551616` by decide_tac >> simp[]) >>
   `!k. 274877906944 * MB DIV 2 ** k < 2 ** 64 /\ 274877906944 * MB MOD 2 ** k < 2 ** 64` by
      (gen_tac >> `274877906944 * MB DIV 2 ** k <= 274877906944 * MB /\ 274877906944 * MB MOD 2 ** k <= 274877906944 * MB` by
         simp[DIV_LESS_EQ, MOD_LESS_EQ] >> decide_tac) >>
   rpt (CHANGED_TAC (ASSUM_LIST (fn ths => simp ([WORD_MUL_LSL, word_mul_n2w, gpuTacsLib.flag, flag_ops, zx2, zx3, shl1, mask_n2w,
          WORD_AND_EXP_SUB1, lsr_n2w, wsub, neg1, n2w0, LESS_MOD] @ filter (fn th => not (is_forall (concl th)) orelse
             (is_forall (concl th) andalso not (is_imp (snd (strip_forall (concl th)))))) ths @ ss))) ORELSE IF_CASES_TAC) >>
   TRY (simp[state_component_equality] >> fs[] >> NO_TAC) >> fs[] >> call_tac2 [call_rnd] [] (simp (zx3 :: word_add_n2w :: run_ss) >> fs[] >> rpt conj_tac >> TRY decide_tac >> NO_TAC) >> simp ss >>
   simp[state_component_equality] >> fs[]);
val fadd_tail = save_thm ("fadd_tail", top_thm ());
val _ = drop ();
val zx4 = prove(``(((w2w (a:word32) : word64) <+ w2w (b:word32)) <=> a <+ b) /\ (((w2w (a:word32) : word64) = w2w (b:word32)) <=> a = b) /\
                  ((w2w (a:word32) : word64) <> w2w (b:word32) <=> a <> b)``, rpt conj_tac >> BBLAST_TAC);
val fexp_fin = prove(``~(0x7F800000w <+ 0x7FFFFFFFw && x) /\ ~(0x7FFFFFFFw && x = 0x7F800000w) ==> fexp x < 255 /\ mant x < 2 ** 24 /\ eexp x <= 254``,
  once_rewrite_tac[WORD_AND_COMM] >> rewrite_tac[mag_cases] >> strip_tac >>
  `fexp x < 256` by rewrite_tac[fexp_lt] >> `fexp x < 255` by (Cases_on `ffrac x = 0` >> fs[] >> decide_tac) >>
  drule eexp_range >> strip_tac >> asm_rewrite_tac[mant_lt]);
fun fin2 v = qspec_then v mp_tac (Q.GEN `x` fexp_fin) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac;
fun ord_try a b =
  `fexp ^b * 2 ** 23 + ffrac ^b <= fexp ^a * 2 ** 23 + ffrac ^a` by
     (rewrite_tac[GSYM mag_le] >> once_rewrite_tac[WORD_AND_COMM] >> metis_tac[WORD_LOWER_ANTISYM]) >>
  qspecl_then [`^a`, `^b`] mp_tac (Q.GENL [`x`, `y`] mag_order) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `39 <= eexp ^a - eexp ^b ==> 2 ** 23 <= mant ^a` by (rewrite_tac[mant_def, eexp_def] >> rw[]) >>
  qmatch_goalsub_abbrev_tac `evaluate (D, ts)` >>
  qspecl_then [`ts`, `mant ^a`, `eexp ^a`, `mant ^b`, `eexp ^b`, `^a`, `^b`, `x`, `y`] mp_tac
    (Q.GENL [`t`, `MA`, `EA`, `MB`, `EB`, `aw`, `bw`, `x`, `y`] fadd_tail) >>
  qunabbrev_tac `D` >>
  impl_tac >- (simp[Abbr `ts`, FLOOKUP_UPDATE] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[mant_def, eexp_def]) >>
  strip_tac >> asm_rewrite_tac[] >> simp ss >> simp[state_component_equality] >> qunabbrev_tac `ts` >> fs[];
val fadd_leaf_tac =
  RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM]) >> rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  fin2 `x` >> fin2 `y` >> FIRST [ord_try ``y:word32`` ``x:word32``, ord_try ``x:word32`` ``y:word32``];
val _ = g `t.locals = FEMPTY |+ («x», ValWord (w2w (x : word32))) |+ («y», ValWord (w2w (y : word32))) /\ ops_in t.code /\ 140 <= t.clock ==>
   ?L ck. t.clock - 140 <= ck /\ ck <= t.clock /\
     evaluate (fadd32_body, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (fadd_w x y)))), t with <|locals := L; clock := ck|>)`;
val _ = e (strip_tac >> simp_tac std_ss [fadd_w_def, LET_THM] >> rewrite_tac[fadd32_body_def] >> Q.ABBREV_TAC `D = ^deca` >>
   rpt (CHANGED_TAC (simp ([gpuTacsLib.flag, flag_ops, zx_bits, zx4, fields64, fexp_w0, or_ffrac] @ ss)) ORELSE IF_CASES_TAC) >>
   TRY triv_tac >> fadd_leaf_tac);
val fadd_correct = save_thm ("fadd_correct", top_thm ());
val _ = drop ();

(* ---- fsqrt: normalised by shl_loop, the root found a bit at a time by root_loop, then rnd ---- *)

val root_step = prove(``ROOT 2 n = 2 * ROOT 2 (n DIV 4) + (if (2 * ROOT 2 (n DIV 4) + 1) ** 2 <= n then 1 else 0)``,
  `ROOT 2 n ** 2 <= n /\ n < SUC (ROOT 2 n) ** 2` by (irule logrootTheory.ROOT >> decide_tac) >>
  `ROOT 2 n DIV 2 = ROOT 2 (n DIV 4)` by (mp_tac (Q.SPECL [`2`, `n`, `2`] logrootTheory.ROOT_DIV) >> simp[]) >>
  pop_assum (SUBST1_TAC o SYM) >> qabbrev_tac `R = ROOT 2 n` >>
  `R = 2 * (R DIV 2) + R MOD 2 /\ R MOD 2 < 2` by (simp[] >> metis_tac[DIVISION, MULT_COMM, DECIDE ``0 < 2n``]) >>
  qabbrev_tac `R0 = R DIV 2` >> `R MOD 2 = 0 \/ R MOD 2 = 1` by decide_tac
  >- (`R = 2 * R0` by decide_tac >> `~((2 * R0 + 1) ** 2 <= n)` by (fs[ADD1] >> decide_tac) >> simp[]) >>
  `R = 2 * R0 + 1` by decide_tac >> fs[]);
val _ = g `ROOT 2 (MM DIV 4 ** i) * 2 ** i = ROOT 2 (MM DIV 4 ** SUC i) * 2 ** SUC i +
    (if (ROOT 2 (MM DIV 4 ** SUC i) * 2 ** SUC i + 2 ** i) * (ROOT 2 (MM DIV 4 ** SUC i) * 2 ** SUC i + 2 ** i) <= MM then 2 ** i else 0)`;
val _ = e (qspec_then `MM DIV 4 ** i` mp_tac (Q.GEN `n` root_step));
val _ = e (`MM DIV 4 ** i DIV 4 = MM DIV 4 ** SUC i` by simp[EXP, DIV_DIV_DIV_MULT]);
val _ = e (pop_assum SUBST1_TAC >> qabbrev_tac `R0 = ROOT 2 (MM DIV 4 ** SUC i)` >> disch_then SUBST1_TAC);
val _ = e (`R0 * 2 ** SUC i + 2 ** i = (2 * R0 + 1) * 2 ** i` by simp_tac std_ss [EXP, RIGHT_ADD_DISTRIB, MULT_LEFT_1, AC MULT_ASSOC MULT_COMM]);
val _ = e (pop_assum SUBST1_TAC);
val _ = e (`4n ** i = 2 ** i * 2 ** i` by (rewrite_tac[GSYM EXP_BASE_MULT] >> simp[]));
val _ = e (`(2 * R0 + 1) * 2 ** i * ((2 * R0 + 1) * 2 ** i) = (2 * R0 + 1) ** 2 * 4 ** i` by
     (pop_assum SUBST1_TAC >> simp_tac std_ss [EXP_2, AC MULT_ASSOC MULT_COMM]));
val _ = e (pop_assum SUBST1_TAC >> `0 < 4n ** i` by simp[]);
val _ = e (`(2 * R0 + 1) ** 2 * 4 ** i <= MM <=> (2 * R0 + 1) ** 2 <= MM DIV 4 ** i` by simp[X_LE_DIV]);
val _ = e (pop_assum SUBST1_TAC >> rw[] >> simp_tac std_ss [EXP, LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB, MULT_LEFT_1, AC MULT_ASSOC MULT_COMM]);
val rstep = top_thm ();
val _ = drop ();
val rbound = prove(``MM < 2 ** 56 /\ i < 28 ==> ROOT 2 (MM DIV 4 ** SUC i) * 2 ** SUC i + 2 ** i < 2 ** 29``,
  strip_tac >> `ROOT 2 MM DIV 2 ** SUC i = ROOT 2 (MM DIV 4 ** SUC i)` by
     (`(2n ** SUC i) ** 2 = 4 ** SUC i` by
         (rewrite_tac[GSYM EXP_EXP_MULT] >> `4n = 2 ** 2` by simp[] >> pop_assum SUBST1_TAC >>
          rewrite_tac[GSYM EXP_EXP_MULT] >> AP_TERM_TAC >> decide_tac) >>
      mp_tac (Q.SPECL [`2`, `MM`, `2 ** SUC i`] logrootTheory.ROOT_DIV) >> asm_rewrite_tac[] >> simp[]) >>
  pop_assum (SUBST1_TAC o SYM) >>
  `ROOT 2 MM ** 2 <= MM /\ MM < SUC (ROOT 2 MM) ** 2` by (irule logrootTheory.ROOT >> decide_tac) >>
  `ROOT 2 MM < 2 ** 28` by (CCONTR_TAC >> `2 ** 28 <= ROOT 2 MM` by decide_tac >>
      `(2n ** 28) ** 2 <= ROOT 2 MM ** 2` by (rewrite_tac[EXP_2] >> irule LESS_MONO_MULT2 >> decide_tac) >>
      `(2n ** 28) ** 2 <= MM` by (irule LESS_EQ_TRANS >> qexists_tac `ROOT 2 MM ** 2` >> conj_tac >> first_assum ACCEPT_TAC) >>
      qpat_x_assum `MM < 2 ** 56` mp_tac >> pop_assum mp_tac >> rpt (pop_assum kall_tac) >> simp_tac arith_ss []) >>
  `ROOT 2 MM DIV 2 ** SUC i * 2 ** SUC i <= ROOT 2 MM` by (`0 < 2n ** SUC i` by simp[] >> drule DIVISION >>
     disch_then (qspec_then `ROOT 2 MM` (CONJUNCTS_THEN assume_tac)) >> decide_tac) >>
  `2n ** i <= 2 ** 27` by simp[] >>
  qpat_x_assum `2n ** i <= _` mp_tac >> qpat_x_assum `_ <= ROOT 2 MM` mp_tac >> qpat_x_assum `ROOT 2 MM < _` mp_tac >>
  rpt (pop_assum kall_tac) >> rewrite_tac[EVAL ``2n ** 27``, EVAL ``2n ** 28``, EVAL ``2n ** 29``] >>
  qabbrev_tac `A = ROOT 2 MM DIV 2 ** SUC i * 2 ** SUC i` >> qabbrev_tac `Z = 2n ** i` >> qabbrev_tac `SQ = ROOT 2 MM` >> decide_tac);
val ss = [panSemTheory.eval_def, set_var_def, word_add_n2w] @ run_ss;
val [rw_, _] = find_terms (fn t => is_comb t andalso length (snd (strip_comb t)) = 2 andalso (fst (dest_const (fst (strip_comb t))) = "While" handle _ => false)) (rhs (concl fsqrt32_body_def));
val _ = g `!i (t : (64, 'ffi) panSem$state). i <= 28 /\ MM < 2 ** 56 /\
    FLOOKUP t.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP t.locals «mm» = SOME (ValWord (n2w MM)) /\
    (?w. FLOOKUP t.locals «tr» = SOME (ValWord w)) /\
    FLOOKUP t.locals «r» = SOME (ValWord (n2w (ROOT 2 (MM DIV 4 ** i) * 2 ** i))) /\ i <= t.clock ==>
    ?L. evaluate (^rw_, t) = (NONE, t with <|locals := L; clock := t.clock - i|>) /\
        FLOOKUP L «r» = SOME (ValWord (n2w (ROOT 2 MM))) /\ !v. v <> «i» /\ v <> «r» /\ v <> «tr» ==> FLOOKUP L v = FLOOKUP t.locals v`;
val _ = e (Induct >> rpt strip_tac);
val _ = e (simp[Once evaluate_def] >> fs ss >> qexists_tac `t.locals` >> fs[state_component_equality]);
val _ = e (`i < 28 /\ (n2w (SUC i) : word64) <> 0w /\ t.clock <> 0` by (rpt conj_tac >> TRY decide_tac >> simp[]) >>
   qabbrev_tac `R0 = ROOT 2 (MM DIV 4 ** SUC i)` >> qabbrev_tac `T0 = R0 * 2 ** SUC i + 2 ** i` >>
   `T0 < 2 ** 29` by (qunabbrev_tac `T0` >> qunabbrev_tac `R0` >> irule rbound >> decide_tac) >>
   `T0 * T0 < 2 ** 64` by (`T0 * T0 <= 2 ** 29 * 2 ** 29` by (irule LESS_MONO_MULT2 >> decide_tac) >> pop_assum mp_tac >> rpt (pop_assum kall_tac) >> simp_tac arith_ss []) >>
   qabbrev_tac `wi : word64 = n2w (SUC i)` >> `wi + -1w = n2w i` by (qunabbrev_tac `wi` >> simp[ADD1, GSYM word_add_n2w]) >>
   qabbrev_tac `rv : word64 = n2w (R0 * 2 ** SUC i)` >> `rv || 1w << i = n2w T0` by (qunabbrev_tac `rv` >> qunabbrev_tac `T0` >> rewrite_tac[or_bit]) >>
   qabbrev_tac `mv : word64 = n2w MM` >> `((mv <+ n2w (T0 ** 2)) <=> MM < T0 * T0)` by (qunabbrev_tac `mv` >> rewrite_tac[word_lo_n2w, EXP_2] >> fs[]) >>
   `w2n (n2w i : word64) = i` by simp[] >> `~(i >= 64)` by decide_tac);
val _ = e (qpat_x_assum `!t'. _` (fn ih => simp[Once evaluate_def] >> simp (dec_clock_def :: word_mul_n2w :: gpuTacsLib.flag :: ss) >> assume_tac ih));
val _ = e (pop_assum mp_tac >> pop_assum mp_tac >> rpt strip_tac >> qpat_x_assum `(mv <+ _) <=> _` (fn th => rewrite_tac[th]) >>
   `ROOT 2 (MM DIV 4 ** i) * 2 ** i = if T0 * T0 <= MM then T0 else R0 * 2 ** SUC i` by
      (qunabbrev_tac `T0` >> qunabbrev_tac `R0` >> CONV_TAC (LAND_CONV (REWR_CONV rstep)) >> rw[]) >>
   Cases_on `T0 * T0 <= MM` >> fs[NOT_LESS] >> simp ss);
val root_close = qmatch_goalsub_abbrev_tac `evaluate (_, ts)` >> first_x_assum (qspec_then `ts` mp_tac) >>
   impl_tac >- (simp[Abbr `ts`, FLOOKUP_UPDATE] >> fs[]) >>
   strip_tac >> qexists_tac `L` >> fs[Abbr `ts`, FLOOKUP_UPDATE] >>
   `t.clock - 1 - i = t.clock - SUC i` by decide_tac >> fs[] >> simp[state_component_equality];
val _ = e root_close;
val _ = e root_close;
val root_loop = save_thm ("root_loop", top_thm ());
val _ = drop ();
val deck = find_term (fn t => (let val (f, args) = strip_comb t in fst (dest_const f) = "Dec" andalso length args = 4 andalso
                                   Term.compare (hd args, ``«k»``) = EQUAL end) handle _ => false) (rhs (concl fsqrt32_body_def));
val root0 = prove(``MM < 2 ** 56 ==> ROOT 2 (MM DIV 4 ** 28) * 2 ** 28 = 0``,
  strip_tac >> `MM DIV 4 ** 28 = 0` by (irule LESS_DIV_EQ_ZERO >> fs[]) >> simp[] >> EVAL_TAC);
val _ = g `FLOOKUP t.locals «m» = SOME (ValWord (n2w M)) /\ FLOOKUP t.locals «ex» = SOME (ValWord (n2w EX)) /\
   ops_in t.code /\ 0 < M /\ M < 2 ** 24 /\ 1 <= EX /\ EX <= 254 /\ 200 <= t.clock ==>
   ?L ck. t.clock - 200 <= ck /\ ck <= t.clock /\
     evaluate (^deck, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w ((λ(r,sk,e). rnd_w 0w 0w r sk e) (sqrt_parts M EX))))), t with <|locals := L; clock := ck|>)`;
val _ = e (strip_tac >> qspecl_then [`M`, `EX`] mp_tac (Q.GENL [`m`, `ex`] sqrt_parts_ok) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
   strip_tac >> asm_rewrite_tac[] >> simp_tac std_ss [] >>
   qpat_x_assum `sqrt_parts _ _ = _` (mp_tac o SIMP_RULE std_ss [sqrt_parts_def, LET_THM]) >> strip_tac >>
   nsh_of `M` >> simp ss);
val _ = e (lp_tac `nsh M` `M` `EX + 200`);
fun has_ev t = can (find_term (fn x => (fst (dest_const (fst (strip_comb x))) = "evaluate") handle _ => false)) t;
fun asms_simp extra = ASSUM_LIST (fn ths => simp (filter (fn th => not (is_forall (concl th)) andalso not (has_ev (concl th)) andalso
                                                         not (markerSyntax.is_abbrev (concl th))) ths @ extra));
val root_tac =
  qmatch_goalsub_abbrev_tac `(«mm», ValWord (n2w MMV))` >> qmatch_goalsub_abbrev_tac `evaluate (While _ _, ts)` >>
  `MMV < 2 ** 56` by (qunabbrev_tac `MMV` >> qpat_x_assum `M * 2 ** nsh M < _` mp_tac >> rpt (pop_assum kall_tac) >> simp[]) >>
  qspecl_then [`28`, `ts`] mp_tac (Q.INST [`MM` |-> `MMV`] root_loop) >>
  impl_tac >- (qpat_assum `MMV < _` (fn th => rewrite_tac[MATCH_MP root0 th]) >>
               ASSUM_LIST (fn ths => simp (filter (is_forall o concl) ths @ [Abbr `ts`, FLOOKUP_UPDATE]))) >>
  strip_tac >> asm_rewrite_tac[] >> qunabbrev_tac `ts` >>
  ASSUM_LIST (fn ths => simp (filter (is_forall o concl) ths @ [word_mul_n2w, gpuTacsLib.flag] @ ss));
val sk_tac =
  `ROOT 2 MMV ** 2 <= MMV /\ MMV < SUC (ROOT 2 MMV) ** 2` by (irule logrootTheory.ROOT >> decide_tac) >>
  `ROOT 2 MMV ** 2 MOD 18446744073709551616 = ROOT 2 MMV ** 2 /\ MMV MOD 18446744073709551616 = MMV` by
     (qpat_x_assum `MMV < 2 ** 56` mp_tac >> qpat_x_assum `ROOT 2 MMV ** 2 <= _` mp_tac >> rpt (pop_assum kall_tac) >>
      rewrite_tac[EVAL ``2n ** 56``] >> qabbrev_tac `QQ = ROOT 2 MMV ** 2` >> rpt strip_tac >> irule LESS_MOD >> decide_tac) >>
  pop_assum (fn a => pop_assum (fn b => rewrite_tac[a, b])) >>
  qunabbrev_tac `MMV` >> fs[] >> IF_CASES_TAC >> simp ss;
val sqrt_e_tac =
  TRY (`1 <= EX + 200 - nsh M` by decide_tac >> qpat_x_assum `1 <= EX + 200 - _` (fn th => rewrite_tac[MATCH_MP neg1 th])) >>
  qmatch_goalsub_abbrev_tac `n2w AA >>> 1` >> `AA < 2 ** 64` by (qunabbrev_tac `AA` >> rewrite_tac[EVAL ``2n ** 64``] >> decide_tac) >>
  qpat_x_assum `AA < _` (fn th => rewrite_tac[MATCH_MP lsr_n2w th, word_add_n2w]) >> AP_TERM_TAC >> qunabbrev_tac `AA` >>
  qpat_x_assum `_ + 322 = e` (fn th => rewrite_tac[GSYM th]) >> simp[];
val sqrt_eb_tac =
  qpat_x_assum `_ + 322 = e` (fn th => rewrite_tac[GSYM th]) >> qmatch_goalsub_abbrev_tac `XX DIV 2 + 322` >>
  `XX DIV 2 <= XX` by simp[DIV_LESS_EQ] >> qunabbrev_tac `XX` >> decide_tac;
fun rnd_dbg0 (g as (asl, w)) =
  let val th0 = tryfind (fn tm => gpuTacsLib.inst_call asl [] tm call_rnd) (find_terms gpuTacsLib.is_dc w)
      val th = INST [``sg:word32`` |-> ``0w:word32``, ``zs:word32`` |-> ``0w:word32``] th0
  in (mp_tac th >> impl_tac >> simp (word_add_n2w :: run_ss) >> fs[] >> rpt conj_tac >> TRY decide_tac) g end;
fun call_sqrt (g as (asl, w)) =
  let val th0 = tryfind (fn tm => gpuTacsLib.inst_call asl [] tm call_rnd) (find_terms gpuTacsLib.is_dc w)
      val th = INST [``sg:word32`` |-> ``0w:word32``, ``zs:word32`` |-> ``0w:word32``] th0
  in (mp_tac th >> impl_tac >- (simp (word_add_n2w :: run_ss) >> fs[] >> rpt conj_tac >> TRY decide_tac >>
                                FIRST [sqrt_e_tac, sqrt_eb_tac]) >>
      disch_then (fn th0 => REPEAT_TCL CHOOSE_THEN (fn th =>
          let val cs = CONJUNCTS th in map_every assume_tac (List.take (cs, length cs - 1)) >> once_rewrite_tac [last cs] end) th0)) g end;
val sqrt_fin_tac = call_sqrt >> simp ss >> simp[state_component_equality] >> fs[];
val _ = e (Cases_on `ODD (EX + 200 - nsh M)` >> asms_simp ([flag_ops, gpuTacsLib.flag, WORD_MUL_LSL, word_mul_n2w] @ ss) >>
   root_tac >> sk_tac >> sqrt_fin_tac);
val fsqrt_tail = save_thm ("fsqrt_tail", top_thm ());
val _ = drop ();
val zx5 = prove(``((0x80000000w && (w2w (a:word32)) : word64) = 0w <=> ~word_msb a)``, BBLAST_TAC);
val sqrt_leaf_tac =
  RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM]) >> rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  fin_of `x` >> qmatch_goalsub_abbrev_tac `evaluate (D, ts)` >>
  qspecl_then [`ts`, `mant x`, `eexp x`] mp_tac (Q.GENL [`t`, `M`, `EX`] fsqrt_tail) >> qunabbrev_tac `D` >>
  impl_tac >- (simp[Abbr `ts`, FLOOKUP_UPDATE] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[mant_def, eexp_def]) >>
  strip_tac >> asm_rewrite_tac[] >> simp ss >> simp[state_component_equality] >> qunabbrev_tac `ts` >> fs[];
val _ = g `t.locals = FEMPTY |+ («x», ValWord (w2w (x : word32))) /\ ops_in t.code /\ 210 <= t.clock ==>
   ?L ck. t.clock - 210 <= ck /\ ck <= t.clock /\
     evaluate (fsqrt32_body, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (fsqrt_w x)))), t with <|locals := L; clock := ck|>)`;
val _ = e (strip_tac >> simp_tac std_ss [fsqrt_w_def, LET_THM] >> rewrite_tac[fsqrt32_body_def] >> Q.ABBREV_TAC `D = ^deck` >>
   rpt (CHANGED_TAC (simp ([gpuTacsLib.flag, flag_ops, zx_bits, zx5, fields64, fexp_w0, or_ffrac] @ ss)) ORELSE IF_CASES_TAC) >>
   TRY triv_tac >> sqrt_leaf_tac);
val fsqrt_pan = save_thm ("fsqrt_pan", top_thm ());
val _ = drop ();

(* ---- itof, fkey, fcmp and ftoi ---- *)

val zx6 = prove(``((0w - w2w (x:word32)) && 0xFFFFFFFFw : word64) = w2w (-x) /\
   (((w2w (x:word32) : word64) && 0x80000000w) = 0w <=> ~word_msb x) /\ ((0x80000000w && (w2w (x:word32) : word64)) = 0w <=> ~word_msb x) /\
   ((0xFFFFFFFFw && (-1w * w2w (x:word32)) : word64) = w2w (-x))``, rpt conj_tac >> BBLAST_TAC);
val w2w_shl = prove(``((w2w (v:word32) : word64) << 31) = n2w (w2n v * 2 ** 31)``,
  simp_tac std_ss [WORD_MUL_LSL, w2w_def, word_mul_n2w] >> simp[]);
val wconst = prove(``(w2w (0x80000000w : word32) : word64) = 0x80000000w /\ (w2w (0w : word32) : word64) = 0w``, EVAL_TAC);
val w2n_facts = prove(``(x:word32) <> 0w ==> 0 < w2n x /\ 0 < w2n (-1w * x) /\ w2n x < 4294967296 /\ w2n (-1w * x) < 4294967296``,
  strip_tac >> `-1w * x <> 0w` by (pop_assum mp_tac >> BBLAST_TAC) >>
  `w2n x <> 0 /\ w2n (-1w * x) <> 0` by fs[w2n_eq_0] >>
  `w2n x < dimword (:32) /\ w2n (-1w * x) < dimword (:32)` by rewrite_tac[w2n_lt] >>
  RULE_ASSUM_TAC (REWRITE_RULE [EVAL ``dimword (:32)``]) >> decide_tac);
fun call_itof_dbg (g as (asl, w)) =
  let val th0 = tryfind (fn tm => gpuTacsLib.inst_call asl [w2w_shl] tm call_rnd) (find_terms gpuTacsLib.is_dc w)
      val th = INST [``sg:word32`` |-> ``if (uw:word64) = 0w /\ word_msb (x:word32) then 0x80000000w else 0w:word32``, ``zs:word32`` |-> ``0w:word32``] th0
  in (mp_tac th >> impl_tac >> simp (w2w_shl :: run_ss) >> fs[] >> rpt conj_tac >> TRY decide_tac >> TRY (fs[COND_RAND, wconst] >> NO_TAC)) g end;
fun call_itof (g as (asl, w)) =
  let val th0 = tryfind (fn tm => gpuTacsLib.inst_call asl [w2w_shl] tm call_rnd) (find_terms gpuTacsLib.is_dc w)
      val th = INST [``sg:word32`` |-> ``if (uw:word64) = 0w /\ word_msb (x:word32) then 0x80000000w else 0w:word32``, ``zs:word32`` |-> ``0w:word32``] th0
  in (mp_tac th >> impl_tac >- (simp (w2w_shl :: run_ss) >> fs[] >> rpt conj_tac >> TRY decide_tac >> fs[COND_RAND, wconst]) >>
      disch_then (fn th0 => REPEAT_TCL CHOOSE_THEN (fn th =>
          let val cs = CONJUNCTS th in map_every assume_tac (List.take (cs, length cs - 1)) >> once_rewrite_tac [last cs] end) th0)) g end;
val _ = g `t.locals = FEMPTY |+ («x», ValWord (w2w (x : word32))) |+ («uns», ValWord uw) /\ ops_in t.code /\ 140 <= t.clock ==>
   ?L ck. t.clock - 140 <= ck /\ ck <= t.clock /\
     evaluate (itof_body, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (itof_w x (uw <> 0w))))), t with <|locals := L; clock := ck|>)`;
val _ = e (strip_tac >> simp_tac std_ss [itof_w_def, LET_THM] >> rewrite_tac[itof_body_def] >>
   rpt (CHANGED_TAC (simp ([gpuTacsLib.flag, flag_ops, zx_bits, zx4, zx6, w2w_shl] @ ss)) ORELSE IF_CASES_TAC) >>
   TRY triv_tac >>
   drule w2n_facts >> strip_tac >>
   call_itof >> simp ss >> simp[state_component_equality] >> fs[]);
val itof_pan = save_thm ("itof_pan", top_thm ());
val _ = drop ();
val fkey_bound = prove(``-2147483648 < fkey x /\ fkey x < 2147483648``,
  rewrite_tac[fkey_def, mag_def, GSYM mag_bits] >>
  `w2n (x && 0x7FFFFFFFw) < 2147483648` by (`w2n (x && 0x7FFFFFFFw) <= w2n (0x7FFFFFFFw : word32)` by
       (rewrite_tac[GSYM WORD_LS] >> BBLAST_TAC) >> fs[]) >> rw[] >> fs[] >> intLib.ARITH_TAC);
val fkey_w = prove(``(if word_msb x then 0w - (0x7FFFFFFFw && w2w x) else w2w x : word64) = i2w (fkey x)``,
  rewrite_tac[fkey_def, mag_def, GSYM mag_bits] >> Cases_on `word_msb x` >> asm_rewrite_tac[] >>
  rewrite_tac[GSYM integer_wordTheory.MULT_MINUS_ONE, integer_wordTheory.i2w_pos] >>
  `(0x7FFFFFFFw && w2w x : word64) = n2w (w2n (x && 0x7FFFFFFFw))` by (rewrite_tac[GSYM w2w_def] >> pop_assum mp_tac >> BBLAST_TAC) >>
  TRY (`x && 0x7FFFFFFFw = x` by (pop_assum mp_tac >> pop_assum mp_tac >> BBLAST_TAC)) >> fs[w2w_def]);
val i2w_cmp = prove(``-2147483648 < a /\ a < 2147483648 /\ -2147483648 < b /\ b < 2147483648 ==>
    ((i2w a : word64) = i2w b <=> a = b) /\ ((i2w a : word64) < i2w b <=> a < b) /\ ((i2w a : word64) <= i2w b <=> a <= b)``,
  strip_tac >> `w2i (i2w a : word64) = a /\ w2i (i2w b : word64) = b` by
     (conj_tac >> irule integer_wordTheory.w2i_i2w >> simp[] >> intLib.ARITH_TAC) >>
  rewrite_tac[integer_wordTheory.WORD_LTi, integer_wordTheory.WORD_LEi] >> asm_rewrite_tac[] >>
  metis_tac[]);
val nanw = prove(``(0x7F800000w <+ 0x7FFFFFFFw && x <=> fp32_isNan x)``,
  once_rewrite_tac[WORD_AND_COMM] >> rewrite_tac[mag_cases, nan_bits2]);
val fkey_correct = prove(``t.locals = FEMPTY |+ («x», ValWord (w2w (x : word32))) ==>
   evaluate (fkey_body, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord (i2w (fkey x)))), t with locals := FEMPTY)``,
  strip_tac >> simp ([fkey_body_def, empty_locals_def, gpuTacsLib.flag, zx6] @ ss) >> rewrite_tac[GSYM fkey_w] >>
  IF_CASES_TAC >> simp ss);
val call_fkey = prove(``ops_in t.code /\ eval t e = SOME (ValWord (w2w (x : word32))) /\ 1 <= t.clock ==>
  evaluate (DecCall rt One «fkey» [e] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (i2w (fkey x))) (t with clock := t.clock - 1)))``,
  strip_tac >> irule fcall_fn >> drule fops_lookup >> strip_tac >>
  simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >> qexists_tac `FEMPTY` >>
  qmatch_goalsub_abbrev_tac `evaluate (fkey_body, ts)` >>
  `ts.locals = FEMPTY |+ («x», ValWord (w2w x))` by simp[Abbr `ts`] >>
  drule fkey_correct >> simp[Abbr `ts`, state_component_equality]);
val _ = g `t.locals = FEMPTY |+ («op», ValWord opw) |+ («x», ValWord (w2w (x : word32))) |+ («y», ValWord (w2w (y : word32))) /\
   ops_in t.code /\ 3 <= t.clock ==>
   ?L ck. t.clock - 3 <= ck /\ ck <= t.clock /\
     evaluate (fcmp32_body, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (b2w (if opw = 0w then fp32_equal x y else if opw = 1w then fp32_lessThan x y
                                         else fp32_lessEqual x y))))), t with <|locals := L; clock := ck|>)`;
val _ = e (strip_tac >> rewrite_tac[fcmp32_body_def] >> assume_tac (Q.INST [`x` |-> `x`] fkey_bound) >>
   assume_tac (Q.INST [`x` |-> `y`] fkey_bound) >>
   simp ([gpuTacsLib.flag, flag_ops, zx_bits, nanw] @ ss) >> IF_CASES_TAC);
val _ = e (simp ([empty_locals_def] @ ss) >> qexists_tac `FEMPTY` >> simp[state_component_equality]);
val _ = e (`~fp32_equal x y /\ ~fp32_lessThan x y /\ ~fp32_lessEqual x y` by metis_tac[fcmp_correct]);
val _ = e (rw[b2w_def]);
val _ = e (simp ss);
val _ = e (call_tac [call_fkey] []);
fun call_tac2 lems extra dtac (g as (asl, w)) =
  let val th = tryfind (fn tm => tryfind (gpuTacsLib.inst_call asl extra tm) lems) (find_terms gpuTacsLib.is_dc w)
  in (mp_tac th >> impl_tac >- dtac >> disch_then (fn th0 =>
        REPEAT_TCL CHOOSE_THEN (fn th =>
          let val cs = CONJUNCTS th
          in map_every assume_tac (List.take (cs, length cs - 1)) >> once_rewrite_tac [last cs] end) th0)) g end;
val call_fkey' = INST [``x:word32`` |-> ``xk:word32``] call_fkey;
val _ = e (simp ss >> call_tac2 [call_fkey'] [] (fs run_ss) >> simp ([empty_locals_def] @ ss));
val _ = e (`~fp32_isNan x /\ ~fp32_isNan y` by fs[] >> qspecl_then [`x`, `y`] mp_tac (Q.GENL [`x`, `y`] (cj 2 fcmp_correct)) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
   qspecl_then [`fkey x`, `fkey y`] mp_tac (Q.GENL [`a`, `b`] i2w_cmp) >> impl_tac >- fs[] >> strip_tac >>
   qspecl_then [`fkey y`, `fkey x`] mp_tac (Q.GENL [`a`, `b`] i2w_cmp) >> impl_tac >- fs[] >> strip_tac >>
   rpt (CHANGED_TAC (simp (gpuTacsLib.flag :: empty_locals_def :: ss)) ORELSE IF_CASES_TAC) >>
   qexists_tac `FEMPTY` >> simp[state_component_equality] >> fs[b2w_def] >> rw[] >> fs[] >>
   metis_tac[integerTheory.INT_NOT_LE, integerTheory.INT_NOT_LT]);
val fcmp_pan = save_thm ("fcmp_pan", top_thm ());
val _ = drop ();
val decmag = find_term (fn t => (let val (f, args) = strip_comb t in fst (dest_const f) = "Dec" andalso length args = 4 andalso
                                   Term.compare (hd args, ``«mag»``) = EQUAL end) handle _ => false) (rhs (concl ftoi32_body_def));
fun has_ev t = can (find_term (fn x => (fst (dest_const (fst (strip_comb x))) = "evaluate") handle _ => false)) t;
fun asms_simp extra = ASSUM_LIST (fn ths => simp (filter (fn th => not (is_forall (concl th)) andalso not (has_ev (concl th)) andalso
                                                         not (markerSyntax.is_abbrev (concl th))) ths @ extra));
val lo_n2w = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> ((n2w a : word64) <+ n2w b <=> a < b)``, rw[word_lo_n2w] >> fs[]);
val sub150 = prove(``150 <= EX /\ EX < 300 ==> (EX + 18446744073709551466) MOD 18446744073709551616 = EX - 150``,
  strip_tac >> `EX + 18446744073709551466 = (EX - 150) + 18446744073709551616` by decide_tac >> pop_assum SUBST1_TAC >>
  `EX - 150 < 18446744073709551616` by decide_tac >>
  metis_tac[ADD_MODULUS, LESS_MOD, DECIDE ``0 < 18446744073709551616n``]);
val shl_ok = prove(``150 <= EX /\ EX < 190 /\ (M:num) < 2 ** 24 ==> M * 2 ** (EX - 150) < 2 ** 64``,
  strip_tac >> `2n ** (EX - 150) <= 2 ** 39` by (irule EXP_BASE_LEQ_MONO_IMP >> fs[]) >>
  `M <= 2 ** 24` by (irule LESS_IMP_LESS_OR_EQ >> first_assum ACCEPT_TAC) >>
  `M * 2 ** (EX - 150) <= 2 ** 24 * 2 ** 39` by metis_tac[LESS_MONO_MULT2] >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >> simp_tac arith_ss []);
val negw = prove(``A < 2 ** 32 ==> (0xFFFFFFFFw && -1w * n2w A : word64) = w2w (n2w ((4294967296 - A) MOD 4294967296) : word32)``,
  strip_tac >> `(n2w ((4294967296 - A) MOD 4294967296) : word32) = -n2w A` by
     (rewrite_tac[word_2comp_n2w] >> fs[] >> Cases_on `A = 0` >> fs[]) >> pop_assum SUBST1_TAC >>
  `(n2w A : word64) = w2w (n2w A : word32)` by (simp[w2w_n2w] >> fs[bitTheory.BITS_ZERO3]) >> pop_assum SUBST1_TAC >>
  qabbrev_tac `a32 = (n2w A : word32)` >> rpt (pop_assum kall_tac) >> BBLAST_TAC);
val div_small = prove(``M < 18446744073709551616 ==> M DIV 2 ** k < 2 ** 64 /\ M DIV 2 ** k < 18446744073709551616``,
  strip_tac >> `M DIV 2 ** k <= M` by simp[DIV_LESS_EQ] >> simp[] >> decide_tac);
val div_zero = prove(``(M:num) < 2 ** 24 /\ 64 <= KK ==> M DIV 2 ** KK = 0``,
  strip_tac >> irule LESS_DIV_EQ_ZERO >> irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** 24` >> conj_tac >- first_assum ACCEPT_TAC >>
  irule EXP_BASE_LEQ_MONO_IMP >> decide_tac);
val w2w_small = prove(``X < 2 ** 32 ==> (w2w (n2w X : word32) : word64) = n2w X``, strip_tac >> simp[w2w_n2w] >> fs[bitTheory.BITS_ZERO3]);
val _ = g `FLOOKUP t.locals «m» = SOME (ValWord (n2w M)) /\ FLOOKUP t.locals «ex» = SOME (ValWord (n2w EX)) /\
   FLOOKUP t.locals «neg» = SOME (ValWord nw) /\ FLOOKUP t.locals «uns» = SOME (ValWord uw) /\
   M < 2 ** 24 /\ 1 <= EX /\ EX <= 255 ==>
   ?L. evaluate (^decmag, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (let big = (190 <= EX) in let mg = tval M EX in
          if uw = 0w then
            (if nw <> 0w then (if big \/ 2 ** 31 <= mg then (0x80000000w : word32) else -n2w mg)
             else (if big \/ 2 ** 31 <= mg then 0x7FFFFFFFw else n2w mg))
          else (if nw <> 0w then 0w else if big \/ 2 ** 32 <= mg then 0xFFFFFFFFw else n2w mg) : word32)))),
        t with locals := L)`;
val _ = e (strip_tac >> simp_tac std_ss [LET_THM, tval_def] >>
   `((n2w EX : word64) <+ 190w <=> EX < 190) /\ ((n2w EX : word64) <+ 150w <=> EX < 150) /\ M < 18446744073709551616` by
      (rpt conj_tac >> TRY (irule lo_n2w) >> fs[]) >>
   rpt (CHANGED_TAC (asms_simp ([gpuTacsLib.flag, flag_ops, WORD_MUL_LSL, word_mul_n2w, sub150, shl_ok, lo_n2w, negw, lsr_n2w, sub_n2w, w2w_small, div_small, div_zero, LESS_MOD] @ ss)) ORELSE IF_CASES_TAC) >>
   TRY (simp[state_component_equality] >> NO_TAC));
val ftoi_tail = save_thm ("ftoi_tail", top_thm ());
val _ = drop ();
val zx7 = prove(``(((w2w (0x80000000w && (a:word32)) : word64) = 0w) <=> ~word_msb a)``, BBLAST_TAC);
val ftoi_leaf_tac =
  RULE_ASSUM_TAC (REWRITE_RULE [DE_MORGAN_THM]) >> rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  `mant x < 2 ** 24 /\ 1 <= eexp x /\ eexp x <= 255` by
     (`fexp x < 256` by rewrite_tac[fexp_lt] >> rewrite_tac[mant_lt, eexp_def] >> rw[] >> decide_tac) >>
  qmatch_goalsub_abbrev_tac `evaluate (D, ts)` >>
  qspecl_then [`ts`, `mant x`, `eexp x`, `w2w (0x80000000w && x)`, `uw`] mp_tac (Q.GENL [`t`, `M`, `EX`, `nw`, `uw`] ftoi_tail) >>
  qunabbrev_tac `D` >>
  impl_tac >- (simp[Abbr `ts`, FLOOKUP_UPDATE, zx3] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[mant_def, eexp_def]) >>
  strip_tac >> asm_rewrite_tac[] >> simp (zx7 :: ss) >> simp[state_component_equality] >> qunabbrev_tac `ts` >> fs[zx7] >>
  TRY (EVAL_TAC >> NO_TAC) >> TRY (AP_TERM_TAC >> rewrite_tac[word_2comp_n2w] >> fs[] >> Cases_on `tval (mant x) (eexp x) = 0` >> fs[]);
val _ = g `t.locals = FEMPTY |+ («x», ValWord (w2w (x : word32))) |+ («uns», ValWord uw) ==>
   ?L. evaluate (ftoi32_body, (t : (64, 'ffi) panSem$state)) =
       (SOME (Return (ValWord (w2w (ftoi_w x (uw <> 0w) : word32)))), t with locals := L)`;
val _ = e (strip_tac >> simp_tac std_ss [ftoi_w_def, LET_THM] >> rewrite_tac[ftoi32_body_def] >> Q.ABBREV_TAC `D = ^decmag` >>
   rpt (CHANGED_TAC (simp ([gpuTacsLib.flag, flag_ops, zx_bits, nanw, fields64, fexp_w0, or_ffrac] @ ss)) ORELSE IF_CASES_TAC) >>
   TRY (qexists_tac `FEMPTY` >> simp[state_component_equality] >> NO_TAC) >> ftoi_leaf_tac);
val ftoi_pan = save_thm ("ftoi_pan", top_thm ());
val _ = drop ();

(* ---- Calls of the float functions ---- *)

fun call_body_tac body locs =
  strip_tac >> drule fops_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := ^locs`] mp_tac (Q.GEN `t` body) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> TRY (qexists_tac `ck`) >> fs[dec_clock_def] >> irule fcall_fn >>
  simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >> qexists_tac `L` >> simp[state_component_equality];
fun bin_locs () = ``FEMPTY |+ («x», ValWord (w2w (x:word32) : word64)) |+ («y», ValWord (w2w (y:word32) : word64))``;

Theorem call_fmul:
  ops_in t.code /\ eval t e1 = SOME (ValWord (w2w (x : word32))) /\ eval t e2 = SOME (ValWord (w2w (y : word32))) /\ 141 <= t.clock ==>
  ?ck. t.clock - 141 <= ck /\ ck < t.clock /\
    evaluate (DecCall rt One «fmul32» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (w2w (fmul_w x y))) (t with clock := ck)))
Proof
  call_body_tac fmul_correct (bin_locs ())
QED

Theorem call_fdiv:
  ops_in t.code /\ eval t e1 = SOME (ValWord (w2w (x : word32))) /\ eval t e2 = SOME (ValWord (w2w (y : word32))) /\ 301 <= t.clock ==>
  ?ck. t.clock - 301 <= ck /\ ck < t.clock /\
    evaluate (DecCall rt One «fdiv32» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (w2w (fdiv_w x y))) (t with clock := ck)))
Proof
  call_body_tac fdiv_correct (bin_locs ())
QED

Theorem call_fadd:
  ops_in t.code /\ eval t e1 = SOME (ValWord (w2w (x : word32))) /\ eval t e2 = SOME (ValWord (w2w (y : word32))) /\ 141 <= t.clock ==>
  ?ck. t.clock - 141 <= ck /\ ck < t.clock /\
    evaluate (DecCall rt One «fadd32» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (w2w (fadd_w x y))) (t with clock := ck)))
Proof
  call_body_tac fadd_correct (bin_locs ())
QED

Theorem call_fsqrt:
  ops_in t.code /\ eval t e1 = SOME (ValWord (w2w (x : word32))) /\ 211 <= t.clock ==>
  ?ck. t.clock - 211 <= ck /\ ck < t.clock /\
    evaluate (DecCall rt One «fsqrt32» [e1] p1, (t : (64, 'ffi) panSem$state)) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (w2w (fsqrt_w x))) (t with clock := ck)))
Proof
  call_body_tac fsqrt_pan ``FEMPTY |+ («x», ValWord (w2w (x:word32) : word64))``
QED

Theorem call_itof:
  ops_in t.code /\ eval t e1 = SOME (ValWord (w2w (x : word32))) /\ eval t e2 = SOME (ValWord uw) /\ 141 <= t.clock ==>
  ?ck. t.clock - 141 <= ck /\ ck < t.clock /\
    evaluate (DecCall rt One «itof» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (w2w (itof_w x (uw <> 0w)))) (t with clock := ck)))
Proof
  call_body_tac itof_pan ``FEMPTY |+ («x», ValWord (w2w (x:word32) : word64)) |+ («uns», ValWord (uw : word64))``
QED

Theorem call_ftoi:
  ops_in t.code /\ eval t e1 = SOME (ValWord (w2w (x : word32))) /\ eval t e2 = SOME (ValWord uw) /\ 1 <= t.clock ==>
  ?ck. t.clock - 1 <= ck /\ ck < t.clock /\
    evaluate (DecCall rt One «ftoi32» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (w2w (ftoi_w x (uw <> 0w) : word32))) (t with clock := ck)))
Proof
  strip_tac >> drule fops_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («x», ValWord (w2w x)) |+ («uns», ValWord uw)`] mp_tac (Q.GEN `t` ftoi_pan) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> qexists_tac `t.clock - 1` >> fs[dec_clock_def] >> irule fcall_fn >>
  simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >> qexists_tac `L` >> simp[state_component_equality]
QED

Theorem call_fcmp:
  ops_in t.code /\ eval t e1 = SOME (ValWord opw) /\ eval t e2 = SOME (ValWord (w2w (x : word32))) /\
  eval t e3 = SOME (ValWord (w2w (y : word32))) /\ 4 <= t.clock ==>
  ?ck. t.clock - 4 <= ck /\ ck < t.clock /\
    evaluate (DecCall rt One «fcmp32» [e1; e2; e3] p1, (t : (64, 'ffi) panSem$state)) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (w2w (b2w (if opw = 0w then fp32_equal x y else if opw = 1w then fp32_lessThan x y
                                                      else fp32_lessEqual x y)))) (t with clock := ck)))
Proof
  call_body_tac fcmp_pan ``FEMPTY |+ («op», ValWord (opw : word64)) |+ («x», ValWord (w2w (x:word32) : word64)) |+ («y», ValWord (w2w (y:word32) : word64))``
QED
