(* fast.pnk's vm_prep against the machine: from a state rep relates to the machine, it writes prep_entry's two words for every
   instruction into the table at pt, leaving every other word as it was, so rep still holds and tbl holds, as vm_fast_correct needs. *)
Theory fastPrepRun
Ancestors
  panSem panLang vmProg vmFloatProg fastProg machine arith helpers calls funs vmStep vmSys fastSpec fastPrep fastLoop
Libs
  preamble wordsLib blastLib vmTacsLib vmOpsLib vmLookupLib

val prep_hyp = ``(t : (64, 'ffi) panSem$state).locals = FEMPTY |+ («ia», ValWord (c + n2w (8 * i))) |+ («i», ValWord (n2w i)) |+
      («clen», ValWord (n2w p.code_len)) |+ («e», ValWord e) /\ core_in t.code /\ t.clock <> 0 /\
  (!j. j < 8 ==> mem_load_byte t.memory t.memaddrs t.be (c + n2w (8 * i) + n2w j) = SOME (p.code_byte (8 * i + j))) /\
  e IN t.memaddrs /\ e + 8w IN t.memaddrs /\ i < p.code_len /\ p.code_len < 2 ** 64``;

val prep_concl = ``evaluate (prep_one_body, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord 0w)),
      t with <| locals := FEMPTY; clock := t.clock - 1;
                memory := ((e + 8w) =+ Word (SND (prep_entry p i))) ((e =+ Word (FST (prep_entry p i))) t.memory) |>)``;

val prep_thms = map (fn n => DB.fetch "fastPrep" ("prep_one_op" ^ Int.toString n))
  [2, 3, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 48, 49, 50, 51];

val byte_eq = prove(``w2n (b : word8) = n ==> b = n2w n``, rw[] >> simp[]);

val ptac = fn th => irule th >> fs[] >> TRY (qexists_tac `c` >> fs[]);

(* prep_one for any byte: one of the opcodes with an entry, or the slow case. *)
val prep_one_all = save_thm ("prep_one_all", prove (``^prep_hyp ==> ^prep_concl``,
  strip_tac >> Cases_on `MEM (w2n (p.code_byte (8 * i))) fast_ops`
  >- (pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [fast_ops_def]) >> imp_res_tac byte_eq >>
      FIRST (map (fn th => ptac th >> NO_TAC) prep_thms))
  >> ptac prep_one_slow));

val lookup_prep_one = save_thm ("lookup_prep_one", lookup_from fast_in_def fast_code_def "prep_one");

(* A call of prep_one: two clock ticks, the two words written. *)
val cpo_goal = ``fast_in (t : (64, 'ffi) panSem$state).code /\ core_in t.code /\ 2 <= t.clock /\
  OPT_MMAP (eval t) es = SOME [ValWord (c + n2w (8 * i)); ValWord (n2w i); ValWord (n2w p.code_len); ValWord e] /\
  (!j. j < 8 ==> mem_load_byte t.memory t.memaddrs t.be (c + n2w (8 * i) + n2w j) = SOME (p.code_byte (8 * i + j))) /\
  e IN t.memaddrs /\ e + 8w IN t.memaddrs /\ i < p.code_len /\ p.code_len < 2 ** 64 ==>
  evaluate (DecCall rt One «prep_one» es p1, t) =
    (\(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w)
         (t with <| clock := t.clock - 2;
                    memory := ((e + 8w) =+ Word (SND (prep_entry p i))) ((e =+ Word (FST (prep_entry p i))) t.memory) |>)))``;
val cpo_tac = rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («ia», ValWord (c + n2w (8 * i))) |+ («i», ValWord (n2w i)) |+
                            («clen», ValWord (n2w p.code_len)) |+ («e», ValWord e)`] prep_one_all) >>
  impl_tac >- fs[dec_clock_def] >> simp[dec_clock_def] >> strip_tac >>
  irule EQ_TRANS >> irule_at Any deccall_word >> simp[lookup_prep_one, dec_clock_def] >>
  `!X Y. t with <|locals := t.locals; memory := X; clock := Y|> = t with <|memory := X; clock := Y|>`
     by simp[panSemTheory.state_component_equality] >> simp[];
val call_prep_one = save_thm ("call_prep_one", prove (cpo_goal, cpo_tac));

val shl3 = prove(``((n2w (i:num) : word64) << 3) = n2w (8 * i)``, rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]);
val shl4 = prove(``((n2w (i:num) : word64) << 4) = n2w (16 * i)``, rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]);

(* Table words of different instructions never coincide. *)
val tw_ne = prove(``16 * n < 2 ** 64 /\ i < n /\ j < n ==>
   (pt + n2w (16 * j) = pt + n2w (16 * i) <=> j = i) /\ (pt + n2w (16 * j) <> (pt + n2w (16 * i) + 8w : word64)) /\
   (pt + n2w (16 * j) + 8w = pt + n2w (16 * i) + 8w <=> j = i)``,
  strip_tac >> `16 * i < 2 ** 64 /\ 16 * j < 2 ** 64 /\ 16 * i + 8 < 2 ** 64` by decide_tac >>
  rewrite_tac[WORD_EQ_ADD_LCANCEL, WORD_EQ_ADD_RCANCEL, GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  `16 * j < 18446744073709551616 /\ 16 * i < 18446744073709551616 /\ 16 * i + 8 < 18446744073709551616` by fs[] >>
  simp[n2w_11, LESS_MOD] >> rpt conj_tac >> TRY (eq_tac >> rw[]) >> TRY decide_tac >> intLib.ARITH_TAC);

val tw2 = prove(``16 * n < 2 ** 64 /\ i < n /\ j < n ==>
   ((pt + n2w (16 * i) + 8w = pt + n2w (16 * j) : word64) <=> F) /\ ((pt + n2w (16 * i) = pt + n2w (16 * j) : word64) <=> i = j) /\
   ((pt + n2w (16 * i) + 8w = pt + n2w (16 * j) + 8w : word64) <=> i = j) /\ ((pt + n2w (16 * i) = pt + n2w (16 * j) + 8w : word64) <=> F)``,
  strip_tac >> mp_tac (Q.INST [`i` |-> `i`, `j` |-> `j`] tw_ne) >> mp_tac (Q.INST [`i` |-> `j`, `j` |-> `i`] tw_ne) >>
  asm_rewrite_tac[] >> metis_tac[]);

val mlb_upd = prove(``byte_align x <> a ==> mem_load_byte ((a =+ v) M) dm be x = mem_load_byte M dm be x``,
  rw[mem_load_byte_def, APPLY_UPDATE_THM]);

(* Plain rewriting: the word simplifier's own normal form would undo GSYM WORD_ADD_ASSOC and loop. *)
val addj = prove(``c + n2w j + n2w (8 * i) = c + n2w (8 * i + j) : word64``,
  rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> AP_TERM_TAC >> AP_TERM_TAC >> simp_tac arith_ss []);

val seqA = prove(``evaluate (Seq (Annot a b) q, s) = evaluate (q, (s : (64, 'ffi) panSem$state))``,
  simp[Once evaluate_def, evaluate_def]);

val res_var_other = prove(``x <> y ==> FLOOKUP (res_var l (x, v)) y = FLOOKUP l y``,
  Cases_on `v` >> rw[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]);

val is_con = fn c => fn t => (fst (dest_const (fst (strip_comb t))) = c) handle _ => false;
val WP = find_term (is_con "While") (rhs (concl vm_prep_body_def));
val DCargs = snd (strip_comb (find_term (is_con "DecCall") WP));
val ESarg = el 4 DCargs;
val CONTP = el 5 DCargs;
val p1w = valOf (List.find (fn v => fst (dest_var v) = "p1") (free_vars (concl call_prep_one)));
val esw = valOf (List.find (fn v => fst (dest_var v) = "es") (free_vars (concl call_prep_one)));
val CPI = Q.INST [`t` |-> `dec_clock t`, `rt` |-> `«z»`, `e` |-> `pt + n2w (16 * i)`] (INST [p1w |-> CONTP, esw |-> ESarg] call_prep_one);

(* The loop, by induction on the instructions left: entries below i are written, and it writes the rest, changing no other word.
   It needs only that the code bytes stay readable and the table is addressable and apart from them, not rep itself. *)
val goalP = ``!d i (t : (64, 'ffi) panSem$state). d = p.code_len - i /\ i <= p.code_len /\
  FLOOKUP t.locals «c» = SOME (ValWord c) /\ FLOOKUP t.locals «clen» = SOME (ValWord (n2w p.code_len)) /\
  FLOOKUP t.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP t.locals «pt» = SOME (ValWord pt) /\ 16 * p.code_len < 2 ** 64 /\
  (!i'. i' < p.code_len ==> pt + n2w (16 * i') IN t.memaddrs /\ pt + n2w (16 * i') + 8w IN t.memaddrs) /\
  (!i' j. i' < p.code_len /\ j < 8 * p.code_len ==>
          byte_align (c + n2w j) <> pt + n2w (16 * i') /\ byte_align (c + n2w j) <> pt + n2w (16 * i') + 8w) /\
  (!j. j < 8 * p.code_len ==> mem_load_byte t.memory t.memaddrs t.be (c + n2w j) = SOME (p.code_byte j)) /\
  core_in t.code /\ fast_in t.code /\
  (!j. j < i ==> t.memory (pt + n2w (16 * j)) = Word (FST (prep_entry p j)) /\
                 t.memory (pt + n2w (16 * j) + 8w) = Word (SND (prep_entry p j))) /\
  3 * d <= t.clock ==>
  ?M' ck lc. evaluate (^WP, t) = (NONE, t with <|locals := lc; memory := M'; clock := ck|>) /\ tbl pt p M' /\
    (!a. (!j. j < p.code_len ==> a <> pt + n2w (16 * j) /\ a <> pt + n2w (16 * j) + 8w) ==> M' a = t.memory a) /\
    ck <= t.clock``;

val ftac = simp_tac (srw_ss()) [res_var_other, FLOOKUP_UPDATE, word_add_n2w] >> TRY (FIRST_ASSUM ACCEPT_TAC);

val tacP = Induct >> rpt strip_tac >>
  `p.code_len < 2 ** 64 /\ i < 2 ** 64` by fs[] >>
  `((n2w i : word64) <+ n2w p.code_len) <=> i < p.code_len` by (rewrite_tac[word_lo_n2w] >> fs[]) >>
  ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, asmTheory.word_cmp_def]
  >- (`i = p.code_len` by decide_tac >> simp[] >> qexistsl_tac [`t.memory`, `t.clock`, `t.locals`] >>
      simp[panSemTheory.state_component_equality, tbl_def] >> fs[]) >>
  `i < p.code_len /\ t.clock <> 0` by decide_tac >> asm_rewrite_tac[] >>
  `pt + n2w (16 * i) IN t.memaddrs /\ pt + n2w (16 * i) + 8w IN t.memaddrs` by metis_tac[] >>
  mp_tac CPI >> impl_tac
  >- (rewrite_tac[dec_clock_def] >>
      simp_tac (srw_ss()) [OPT_MMAP_def, eval_def, wordLangTheory.word_op_def, wordLangTheory.word_sh_def] >>
      asm_simp_tac (srw_ss()) [shl3, shl4] >> rpt conj_tac
      >- (qpat_x_assum `3 * SUC d <= _` mp_tac >> simp_tac arith_ss [])
      >- (rpt strip_tac >> qpat_x_assum `!j. j < 8 * p.code_len ==> _` (qspec_then `8 * i + j` mp_tac) >>
          impl_tac >- (qpat_x_assum `i < p.code_len` mp_tac >> qpat_x_assum `j < 8` mp_tac >> simp_tac arith_ss []) >>
          rewrite_tac[addj])
      >> qpat_x_assum `p.code_len < 2 ** 64` mp_tac >> simp_tac arith_ss []) >>
  disch_then (fn th => rewrite_tac[seqA, th]) >>
  simp_tac (srw_ss()) (dec_clock_def :: run_ss) >>
  qpat_assum `FLOOKUP t.locals «i» = _` (fn th => simp_tac (srw_ss()) (th :: shape_of_def :: run_ss)) >>
  qmatch_goalsub_abbrev_tac `evaluate (While _ _, tt)` >>
  first_x_assum (qspecl_then [`i + 1`, `tt`] mp_tac) >> impl_tac
  >- (unabbrev_all_tac >> simp_tac (srw_ss()) [] >> rpt conj_tac >| [
        qpat_x_assum `SUC d = _` mp_tac >> simp_tac arith_ss [],
        qpat_x_assum `i < p.code_len` mp_tac >> simp_tac arith_ss [],
        ftac, ftac, ftac, ftac,
        qpat_x_assum `16 * p.code_len < _` mp_tac >> simp_tac (srw_ss()) [],
        FIRST_ASSUM ACCEPT_TAC,
        FIRST_ASSUM ACCEPT_TAC,
        qx_gen_tac `j` >> strip_tac >>
          qpat_assum `!i' j. _ ==> byte_align _ <> _ /\ _` (qspecl_then [`i`, `j`] mp_tac) >>
          impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
          strip_tac >> asm_simp_tac bool_ss [mlb_upd],
        FIRST_ASSUM ACCEPT_TAC,
        FIRST_ASSUM ACCEPT_TAC,
        qx_gen_tac `j` >> strip_tac >>
          `j < p.code_len` by (qpat_x_assum `i < p.code_len` mp_tac >> qpat_x_assum `j < i + 1` mp_tac >> simp_tac arith_ss []) >>
          `16 * p.code_len < 2 ** 64` by FIRST_ASSUM ACCEPT_TAC >>
          mp_tac (Q.INST [`n` |-> `p.code_len`] tw2) >> impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> strip_tac >>
          asm_rewrite_tac[APPLY_UPDATE_THM] >> Cases_on `i = j` >- asm_rewrite_tac[] >> asm_rewrite_tac[] >>
          `j < i` by (qpat_x_assum `j < i + 1` mp_tac >> qpat_x_assum `i <> j` mp_tac >> simp_tac arith_ss []) >>
          qpat_x_assum `!j. j < i ==> _` (qspec_then `j` mp_tac) >> asm_rewrite_tac[],
        qpat_x_assum `3 * SUC d <= _` mp_tac >> simp_tac arith_ss []]) >>
  disch_then (qx_choosel_then [`M2`, `ck2`, `lc2`] strip_assume_tac) >> qexistsl_tac [`M2`, `ck2`, `lc2`] >>
  simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >>
  conj_tac >- (qunabbrev_tac `tt` >> simp_tac (srw_ss()) [panSemTheory.state_component_equality]) >>
  conj_tac >- (qx_gen_tac `a` >> strip_tac >>
     qpat_x_assum `!a. (!j. _) ==> M2 a = _` (qspec_then `a` mp_tac) >> impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
     disch_then SUBST1_TAC >> qunabbrev_tac `tt` >> simp_tac (srw_ss()) [] >>
     qpat_x_assum `!j. j < p.code_len ==> a <> _ /\ _` (qspec_then `i` mp_tac) >> impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
     strip_tac >> `pt + n2w (16 * i) <> a /\ pt + n2w (16 * i) + 8w <> a` by (conj_tac >> CCONTR_TAC >> fs[]) >>
     asm_rewrite_tac[APPLY_UPDATE_THM]) >>
  qpat_x_assum `ck2 <= _` mp_tac >> qunabbrev_tac `tt` >> simp_tac (srw_ss()) [] >> simp_tac arith_ss [];
val prep_loop = save_thm ("prep_loop", prove (goalP, tacP));

(* vm_prep, from a state rep relates to the machine: the table written, rep kept, every word outside the table as it was. *)
val goalR = ``rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
  tbl_ok k r m c h pt t.memaddrs p /\ core_in t.code /\ fast_in t.code /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt) /\ 3 * p.code_len <= t.clock ==>
  ?M' ck. evaluate (vm_prep_body, t) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
    tbl pt p M' /\ rep k r m c h M' t.memaddrs t.be p s /\
    (!a. (!j. j < p.code_len ==> a <> pt + n2w (16 * j) /\ a <> pt + n2w (16 * j) + 8w) ==> M' a = t.memory a) /\ ck <= t.clock``;

val gtac = FIRST [FIRST_ASSUM ACCEPT_TAC, simp_tac arith_ss [] >> NO_TAC,
   (qx_gen_tac `i'` >> strip_tac >> qpat_assum `!i. i < p.code_len ==> _` (qspec_then `i'` mp_tac) >>
    impl_tac >- FIRST_ASSUM ACCEPT_TAC >> strip_tac >> conj_tac >> FIRST_ASSUM ACCEPT_TAC),
   (rpt gen_tac >> strip_tac >> qpat_assum `!i. i < p.code_len ==> _` (qspec_then `i'` mp_tac) >>
    impl_tac >- FIRST_ASSUM ACCEPT_TAC >> rewrite_tac[rd_def] >> strip_tac >> metis_tac[]),
   (qpat_assum `rep _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [rep_def]) >> FIRST_ASSUM ACCEPT_TAC)];

val tacR = strip_tac >>
  `k + 56w IN t.memaddrs /\ k + 64w IN t.memaddrs` by
     (qpat_assum `layout _ _ _ _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [layout_def, ctrl_def]) >> asm_rewrite_tac[]) >>
  `t.memory (k + 56w) = Word c /\ t.memory (k + 64w) = Word (n2w p.code_len)` by
     (qpat_assum `rep _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [rep_def]) >> asm_rewrite_tac[]) >>
  rewrite_tac[vm_prep_body_def] >> asm_simp_tac (srw_ss()) (mem_ss @ run_ss) >> simp (mem_ss @ run_ss) >>
  qmatch_goalsub_abbrev_tac `evaluate (While _ _, tt)` >>
  mp_tac (Q.SPECL [`p.code_len`, `0`, `tt`] prep_loop) >> impl_tac
  >- (qpat_assum `tbl_ok _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [tbl_ok_def]) >>
      qunabbrev_tac `tt` >> simp_tac (srw_ss()) [FLOOKUP_UPDATE] >> rpt conj_tac >> TRY gtac >>
      qpat_x_assum `16 * p.code_len < _` mp_tac >> simp_tac (srw_ss()) []) >>
  disch_then (qx_choosel_then [`M2`, `ck2`, `lc2`] strip_assume_tac) >> asm_rewrite_tac[] >>
  qunabbrev_tac `tt` >> simp_tac (srw_ss()) [] >> qexistsl_tac [`M2`, `ck2`] >>
  simp_tac (srw_ss()) [panSemTheory.state_component_equality] >>
  qpat_assum `tbl_ok _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [tbl_ok_def]) >> rpt conj_tac >| [
    FIRST_ASSUM ACCEPT_TAC,
    irule rep_frame >> qexists_tac `t.memory` >> asm_rewrite_tac[] >>
      qx_gen_tac `a` >> strip_tac >> qpat_assum `!a. _ ==> M2 a = _` (qspec_then `a` mp_tac) >>
      impl_tac >- (qx_gen_tac `j` >> strip_tac >> qpat_assum `!i. i < p.code_len ==> _` (qspec_then `j` mp_tac) >>
                   impl_tac >- FIRST_ASSUM ACCEPT_TAC >> strip_tac >> conj_tac >> CCONTR_TAC >> fs[]) >>
      simp_tac (srw_ss()) [],
    qx_gen_tac `a` >> strip_tac >> qpat_assum `!a. _ ==> M2 a = _` (qspec_then `a` mp_tac) >>
      impl_tac >- FIRST_ASSUM ACCEPT_TAC >> simp_tac (srw_ss()) [],
    qpat_x_assum `ck2 <= _` mp_tac >> simp_tac (srw_ss()) []];
val vm_prep_correct = save_thm ("vm_prep_correct", prove (goalR, tacR));
