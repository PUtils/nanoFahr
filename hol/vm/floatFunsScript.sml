(* float.pnk's functions, each shown to compute its mirror in floatOps: the leaves top, shr_jam, mant and expo, rnd, and the calls
   between them. *)
Theory floatFuns
Ancestors
  panSem panLang vmFloatProg floatWord floatOps calls
Libs
  preamble wordsLib vmTacsLib vmLookupLib

Theorem flag[local]:
  ((if c then 1w else 0w) = (0w : word64) <=> ~c) /\ ((if c then 1w else 0w) <> (0w : word64) <=> c)
Proof
  rw[]
QED

(* Split on the smallest condition left in the goal, so that each split simplifies every condition built on it. *)
fun small_if_tac (g as (asl, w)) =
  let val conds = map (fn t => #1 (dest_cond t)) (find_terms is_cond w)
      val conds = filter (fn c => null (free_vars c) orelse List.all (fn v => op_mem aconv v (free_varsl (w :: asl))) (free_vars c)) conds
      val c = case conds of [] => raise ERR "small_if_tac" "no conditions"
                | (c0 :: cs) => foldl (fn (c, b) => if term_size c < term_size b then c else b) c0 cs
  in ASM_CASES_TAC c g end;
fun split_tac defs = rpt (CHANGED_TAC (simp (flag :: defs @ run_ss)) ORELSE (small_if_tac >> simp (flag :: defs @ run_ss)));

(* Path-wise evaluation: evaluate_def without its If clause, so that simp stops at the next If to run, which if_tac opens. Opening
   every If at once, as run_ss does, gives a term that doubles with each one. *)
val has_con = fn c => fn th => (let val l = lhs (concl (SPEC_ALL th))
                          in can (find_term (fn t => is_const t andalso fst (dest_const t) = c)) l end) handle _ => false;
val ev_noif = LIST_CONJ (filter (fn th => not (has_con "While" th orelse has_con "DecCall" th orelse has_con "If" th)) (CONJUNCTS evaluate_def));
val if_clause = hd (filter (has_con "If") (CONJUNCTS evaluate_def));
val run_ss_p = ev_noif :: tl run_ss;
val if_tac = CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV (SPEC_ALL if_clause)));
fun prun_tac lems defs = rpt (CHANGED_TAC (simp (flag :: defs @ run_ss_p)) ORELSE call_tac lems (flag :: defs) ORELSE
                              (small_if_tac >> simp (flag :: defs @ run_ss_p)) ORELSE CHANGED_TAC if_tac);

val lookup_top = save_thm ("lookup_top", lookup_from float_in_def float_code_def "top");
val lookup_shr_jam = save_thm ("lookup_shr_jam", lookup_from float_in_def float_code_def "shr_jam");
val lookup_mant = save_thm ("lookup_mant", lookup_from float_in_def float_code_def "mant");
val lookup_expo = save_thm ("lookup_expo", lookup_from float_in_def float_code_def "expo");
val lookup_rnd = save_thm ("lookup_rnd", lookup_from float_in_def float_code_def "rnd");

Theorem top_correct:
  t.locals = FEMPTY |+ («x», ValWord x) ==>
  evaluate (top_body, t) = (SOME (Return (ValWord (top_w x))), t with locals := FEMPTY)
Proof
  rw[top_body_def] >> rewrite_tac[top_w_def, LET_THM] >> BETA_TAC >> split_tac [] >> simp[panSemTheory.state_component_equality]
QED

Theorem shr_jam_correct:
  t.locals = FEMPTY |+ («v», ValWord v) |+ («d», ValWord d) ==>
  evaluate (shr_jam_body, t) = (SOME (Return (ValWord (shr_jam_w v d))), t with locals := FEMPTY)
Proof
  rw[shr_jam_body_def] >> rewrite_tac[shr_jam_w_def] >> split_tac [WORD_LS, WORD_LO] >> fs[panSemTheory.state_component_equality]
QED

Theorem mant_correct:
  t.locals = FEMPTY |+ («x», ValWord x) ==>
  evaluate (mant_body, t) = (SOME (Return (ValWord (mant_w x))), t with locals := FEMPTY)
Proof
  rw[mant_body_def] >> rewrite_tac[mant_w_def] >> split_tac [] >> fs[panSemTheory.state_component_equality]
QED

Theorem expo_correct:
  t.locals = FEMPTY |+ («x», ValWord x) ==>
  evaluate (expo_body, t) = (SOME (Return (ValWord (expo_w x))), t with locals := FEMPTY)
Proof
  rw[expo_body_def] >> rewrite_tac[expo_w_def] >> split_tac [] >> fs[panSemTheory.state_component_equality]
QED

fun pcall_tac lk helper = rpt strip_tac >> irule deccall_pure >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >>
  drule_then (fn th => rewrite_tac[th]) lk >> simp[FUPDATE_LIST_THM] >> irule EQ_TRANS >> irule_at Any helper >> simp[dec_clock_def] >>
  metis_tac[];

Theorem call_top:
  float_in t.code /\ t.clock <> 0 /\ eval t e = SOME (ValWord x) ==>
  evaluate (DecCall rt One «top» [e] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (top_w x)) (t with clock := t.clock - 1)))
Proof
  pcall_tac lookup_top top_correct
QED

Theorem call_shr_jam:
  float_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord v) /\ eval t e2 = SOME (ValWord d) ==>
  evaluate (DecCall rt One «shr_jam» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (shr_jam_w v d)) (t with clock := t.clock - 1)))
Proof
  pcall_tac lookup_shr_jam shr_jam_correct
QED

Theorem call_mant:
  float_in t.code /\ t.clock <> 0 /\ eval t e = SOME (ValWord x) ==>
  evaluate (DecCall rt One «mant» [e] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (mant_w x)) (t with clock := t.clock - 1)))
Proof
  pcall_tac lookup_mant mant_correct
QED

Theorem call_expo:
  float_in t.code /\ t.clock <> 0 /\ eval t e = SOME (ValWord x) ==>
  evaluate (DecCall rt One «expo» [e] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt))) (evaluate (p1, set_var rt (ValWord (expo_w x)) (t with clock := t.clock - 1)))
Proof
  pcall_tac lookup_expo expo_correct
QED

(* rnd's half, (1 << sh) >>> 1, is the mirror's 1 << (sh - 1) wherever it is used, and unlike it never shifts by 64 or more. *)
Theorem half_eq:
  (sh : word64) <+ 64w ==> (1w << w2n sh) >>> 1 = (1w : word64) << w2n (sh - 1w)
Proof
  Cases_on `sh` >> rename1 `n < dimword _` >> strip_tac >> `n < 64` by (fs[dimword_64] >> rfs[WORD_LO]) >>
  Cases_on `n = 0` >- (rpt BasicProvers.VAR_EQ_TAC >> EVAL_TAC) >>
  `(1w : word64) << n = n2w (2 ** n)` by (irule wl_pow >> first_assum ACCEPT_TAC) >>
  `w2n (n2w n : word64) = n` by (rewrite_tac[w2n_n2w] >> irule arithmeticTheory.LESS_MOD >> simp_tac (srw_ss()) [] >> decide_tac) >>
  `(n2w n : word64) - 1w = n2w (n - 1)` by (irule wl_sub >> simp_tac (srw_ss()) [] >> decide_tac) >>
  `w2n (n2w (n - 1) : word64) = n - 1` by (rewrite_tac[w2n_n2w] >> irule arithmeticTheory.LESS_MOD >> simp_tac (srw_ss()) [] >> decide_tac) >>
  `(1w : word64) << (n - 1) = n2w (2 ** (n - 1))` by (irule wl_pow >> decide_tac) >>
  asm_rewrite_tac[] >> `(n2w (2 ** n) : word64) >>> 1 = n2w (2 ** n DIV 2 ** 1)` by
    (irule wl_lsr >> simp_tac (srw_ss()) [arithmeticTheory.EXP_BASE_LT_MONO] >> decide_tac) >>
  pop_assum SUBST1_TAC >> AP_TERM_TAC >> `n = (n - 1) + 1` by decide_tac >> pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  rewrite_tac[arithmeticTheory.EXP_ADD] >> simp_tac (srw_ss()) [arithmeticTheory.MULT_DIV]
QED

(* rnd, for the two formats it is called with. *)
fun rnd_tac TW = rpt strip_tac >> rewrite_tac[rnd_body_def] >> qabbrev_tac `RW = rnd_w s j yb ^(fst TW) ^(snd TW)` >>
  Cases_on `^(fst TW) + 4096w <=+ yb + top_w j` >> fs[LET_THM] >> prun_tac [call_top] [WORD_NOT_LOWER, WORD_NOT_LOWER_EQUAL, half_eq] >>
  TRY (fs[WORD_NOT_LOWER, WORD_NOT_LOWER_EQUAL] >> NO_TAC) >>
  qunabbrev_tac `RW` >> simp[rnd_w_def, LET_THM, WORD_NOT_LOWER, WORD_NOT_LOWER_EQUAL] >> split_tac [WORD_NOT_LOWER, WORD_NOT_LOWER_EQUAL] >>
  TRY (fs[WORD_LS, WORD_LO] >> NO_TAC) >> TRY (fs[WORD_LS, WORD_LO] >> decide_tac);

Theorem rnd_correct_64:
  float_in t.code /\ t.clock <> 0 /\
  t.locals = FEMPTY |+ («s», ValWord s) |+ («j», ValWord j) |+ («yb», ValWord yb) |+ («t», ValWord 52w) |+ («w», ValWord 11w) ==>
  evaluate (rnd_body, t) = (SOME (Return (ValWord (rnd_w s j yb 52w 11w))), t with <| locals := FEMPTY; clock := t.clock - 1 |>)
Proof
  rnd_tac (``52w : word64``, ``11w : word64``)
QED

Theorem rnd_correct_32:
  float_in t.code /\ t.clock <> 0 /\
  t.locals = FEMPTY |+ («s», ValWord s) |+ («j», ValWord j) |+ («yb», ValWord yb) |+ («t», ValWord 23w) |+ («w», ValWord 8w) ==>
  evaluate (rnd_body, t) = (SOME (Return (ValWord (rnd_w s j yb 23w 8w))), t with <| locals := FEMPTY; clock := t.clock - 1 |>)
Proof
  rnd_tac (``23w : word64``, ``8w : word64``)
QED

Theorem call_rnd_64:
  float_in t.code /\ 2 <= t.clock /\ eval t e1 = SOME (ValWord s) /\ eval t e2 = SOME (ValWord j) /\ eval t e3 = SOME (ValWord yb) /\
  eval t e4 = SOME (ValWord 52w) /\ eval t e5 = SOME (ValWord 11w) ==>
  evaluate (DecCall rt One «rnd» [e1; e2; e3; e4; e5] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (rnd_w s j yb 52w 11w)) (t with clock := t.clock - 2)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («s», ValWord s) |+ («j», ValWord j) |+ («yb», ValWord yb) |+
                           («t», ValWord 52w) |+ («w», ValWord 11w)`] rnd_correct_64) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_rnd >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

Theorem call_rnd_32:
  float_in t.code /\ 2 <= t.clock /\ eval t e1 = SOME (ValWord s) /\ eval t e2 = SOME (ValWord j) /\ eval t e3 = SOME (ValWord yb) /\
  eval t e4 = SOME (ValWord 23w) /\ eval t e5 = SOME (ValWord 8w) ==>
  evaluate (DecCall rt One «rnd» [e1; e2; e3; e4; e5] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (rnd_w s j yb 23w 8w)) (t with clock := t.clock - 2)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («s», ValWord s) |+ («j», ValWord j) |+ («yb», ValWord yb) |+
                           («t», ValWord 23w) |+ («w», ValWord 8w)`] rnd_correct_32) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_rnd >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED
