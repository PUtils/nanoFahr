(* gpuops.pnk's value operations proved: un, bin and atom give what unop, binop and aop do, for every operation gpuops.pnk has, which
   is ops_ok. The integer division is a loop over the dividend's bits, proved by restoring division one bit at a time. *)
Theory gpuOps
Ancestors
  panSem panLang gpuMachine gpuRep gpuOpsProg gpuFloat gpuFops
Libs
  preamble wordsLib gpuTacsLib blastLib proofManagerLib

(* ---- Arithmetic ---- *)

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

Theorem lsr_n2w:
  X < 2 ** 64 ==> (n2w X : word64) >>> i = n2w (X DIV 2 ** i)
Proof
  strip_tac >> simp_tac std_ss [GSYM w2n_11, w2n_lsr, w2n_n2w] >> `X DIV 2 ** i <= X` by simp[DIV_LESS_EQ] >>
  fs[] >> `X DIV 2 ** i < 18446744073709551616` by decide_tac >> simp[LESS_MOD]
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

Theorem sub_n2w:
  Y <= r ==> -1w * n2w Y + n2w r = (n2w (r - Y) : word64)
Proof
  strip_tac >> `n2w r = n2w (r - Y) + (n2w Y : word64)` by simp[word_add_n2w] >> pop_assum SUBST1_TAC >>
  simp_tac (srw_ss()) [WORD_ADD_ASSOC]
QED

Theorem dbl:
  (2 * d + 0n) * 2 ** i = d * 2 ** SUC i /\ (2 * d + 1n) * 2 ** i = d * 2 ** SUC i + 2 ** i
Proof
  simp_tac std_ss [EXP, RIGHT_ADD_DISTRIB, MULT_ASSOC] >> metis_tac[MULT_COMM, MULT_ASSOC]
QED

(* ---- udiv32 ---- *)

val ss = [panSemTheory.eval_def, mem_load_def, set_var_def, word_add_n2w] @ run_ss;
val udiv_while = find_term (fn t => is_comb t andalso (fst (dest_const (fst (strip_comb t))) = "While" handle _ => false))
                           (rhs (concl udiv32_body_def));

(* The loop: i bits to go, the quotient and remainder of the bits above them so far. *)
val _ = g `!i (t : (64, 'ffi) panSem$state).
    i <= 32 /\ X < 2 ** 32 /\ 0 < Y /\ Y < 2 ** 32 /\
    FLOOKUP t.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP t.locals «x» = SOME (ValWord (n2w X)) /\
    FLOOKUP t.locals «y» = SOME (ValWord (n2w Y)) /\
    FLOOKUP t.locals «q» = SOME (ValWord (n2w (X DIV 2 ** i DIV Y * 2 ** i))) /\
    FLOOKUP t.locals «rem» = SOME (ValWord (n2w (X DIV 2 ** i MOD Y))) /\ i <= t.clock ==>
    ?L. evaluate (^udiv_while, t) = (NONE, t with <|locals := L; clock := t.clock - i|>) /\
        FLOOKUP L «q» = SOME (ValWord (n2w (X DIV Y))) /\ FLOOKUP L «rem» = SOME (ValWord (n2w (X MOD Y))) /\
        FLOOKUP L «want_rem» = FLOOKUP t.locals «want_rem»`;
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
         qpat_x_assum `X < 2 ** 32` mp_tac >> simp[]) >>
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
val udiv_loop = save_thm ("udiv_loop", top_thm ());
val _ = drop ();

(* udiv32: the quotient, or the remainder if want_rem is not 0, in 32 turns of the loop. *)
Theorem udiv32_correct:
  t.locals = FEMPTY |+ («x», ValWord (n2w X)) |+ («y», ValWord (n2w Y)) |+ («want_rem», ValWord w) /\
  X < 2 ** 32 /\ 0 < Y /\ Y < 2 ** 32 /\ 32 <= t.clock ==>
  ?L. evaluate (udiv32_body, (t : (64, 'ffi) panSem$state)) =
      (SOME (Return (ValWord (n2w (if w <> 0w then X MOD Y else X DIV Y)))), t with <|locals := L; clock := t.clock - 32|>)
Proof
  strip_tac >> simp ([udiv32_body_def] @ ss) >> qmatch_goalsub_abbrev_tac `evaluate (_, ts)` >>
  qspecl_then [`32`, `ts`] mp_tac (Q.INST [`X` |-> `X`, `Y` |-> `Y`] udiv_loop) >>
  impl_tac >- (simp[Abbr `ts`, FLOOKUP_UPDATE] >> qpat_x_assum `X < 2 ** 32` mp_tac >> simp[LESS_DIV_EQ_ZERO]) >>
  strip_tac >> simp[Abbr `ts`] >>
  fs[FLOOKUP_UPDATE] >> Cases_on `w = 0w` >> simp (ss @ [empty_locals_def]) >> simp[state_component_equality]
QED

(* ---- Floats: negation and absolute value change the sign bit; a NaN has every exponent bit and some significand bit ---- *)

Theorem fneg_bits:
  fp32_negate x = x ?? 0x80000000w
Proof
  simp[machine_ieeeTheory.fp32_negate_def, machine_ieeeTheory.fp32_to_float_def, machine_ieeeTheory.float_to_fp32_def,
       binary_ieeeTheory.float_negate_def] >> BBLAST_TAC
QED

Theorem fabs_bits:
  fp32_abs x = x && 0x7FFFFFFFw
Proof
  simp[machine_ieeeTheory.fp32_abs_def, machine_ieeeTheory.fp32_to_float_def, machine_ieeeTheory.float_to_fp32_def,
       binary_ieeeTheory.float_abs_def] >> BBLAST_TAC
QED

Theorem nan_bits:
  fp32_isNan x <=> 0x7F800000w <+ (x && 0x7FFFFFFFw)
Proof
  simp[machine_ieeeTheory.fp32_isNan_def, machine_ieeeTheory.fp32_to_float_def, binary_ieeeTheory.float_is_nan_def,
       binary_ieeeTheory.float_value_def] >> rw[] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem canon_bits:
  (if (0x7F800000w : word64) <+ (w2w (u : word32) && 0x7FFFFFFFw) then 0x7FC00000w else w2w u) = (w2w (canon32 u) : word64)
Proof
  simp[canon32_def, nan_bits] >> rw[] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

(* ---- Calls ---- *)

Theorem ops_lookup:
  ops_in c ==>
  FLOOKUP c «sx» = SOME ([(«x», One)], sx_body, One) /\
  FLOOKUP c «udiv32» = SOME ([(«x», One); («y», One); («want_rem», One)], udiv32_body, One) /\
  FLOOKUP c «sdiv32» = SOME ([(«x», One); («y», One); («want_rem», One)], sdiv32_body, One) /\
  FLOOKUP c «canon» = SOME ([(«x», One)], canon_body, One) /\
  FLOOKUP c «un» = SOME ([(«op», One); («x», One)], un_body, One) /\
  FLOOKUP c «bin» = SOME ([(«op», One); («x», One); («y», One)], bin_body, One) /\
  FLOOKUP c «atom» = SOME ([(«op», One); («v», One); («x», One)], atom_body, One)
Proof
  rw[ops_in_def] >> first_x_assum irule >> simp[ops_code_def]
QED

(* A call of a function whose body returns v using the clock down to ck. *)
Theorem call_fn:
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

(* ---- sx and canon ---- *)

Theorem sx_correct:
  t.locals = FEMPTY |+ («x», ValWord (w2w (a : word32))) ==>
  evaluate (sx_body, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord (sw2sw a))), t with locals := FEMPTY)
Proof
  strip_tac >> simp ([sx_body_def, empty_locals_def, gpuTacsLib.flag] @ ss) >> IF_CASES_TAC >> simp ss >>
  pop_assum mp_tac >> BBLAST_TAC
QED

Theorem canon_correct:
  t.locals = FEMPTY |+ («x», ValWord (w2w (u : word32))) ==>
  evaluate (canon_body, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord (w2w (canon32 u)))), t with locals := FEMPTY)
Proof
  strip_tac >> rewrite_tac [GSYM canon_bits] >> simp ([canon_body_def, empty_locals_def, gpuTacsLib.flag] @ ss) >>
  IF_CASES_TAC >> simp ss
QED

Theorem call_sx:
  ops_in t.code /\ eval t e = SOME (ValWord (w2w (a : word32))) /\ 1 <= t.clock ==>
  evaluate (DecCall rt One «sx» [e] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (sw2sw a)) (t with clock := t.clock - 1)))
Proof
  strip_tac >> irule call_fn >> drule ops_lookup >> strip_tac >>
  simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >> qexists_tac `FEMPTY` >>
  qmatch_goalsub_abbrev_tac `evaluate (sx_body, ts)` >>
  `ts.locals = FEMPTY |+ («x», ValWord (w2w a))` by simp[Abbr `ts`] >>
  drule sx_correct >> simp[Abbr `ts`, state_component_equality]
QED

Theorem call_canon:
  ops_in t.code /\ eval t e = SOME (ValWord (w2w (u : word32))) /\ 1 <= t.clock ==>
  evaluate (DecCall rt One «canon» [e] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (w2w (canon32 u))) (t with clock := t.clock - 1)))
Proof
  strip_tac >> irule call_fn >> drule ops_lookup >> strip_tac >>
  simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >> qexists_tac `FEMPTY` >>
  qmatch_goalsub_abbrev_tac `evaluate (canon_body, ts)` >>
  `ts.locals = FEMPTY |+ («x», ValWord (w2w u))` by simp[Abbr `ts`] >>
  drule canon_correct >> simp[Abbr `ts`, state_component_equality]
QED

Theorem udiv_w2w:
  q <> 0w ==>
  (n2w (if w <> 0w then w2n (p : word32) MOD w2n q else w2n p DIV w2n q) : word64) =
  (w2w (if w <> 0w then word_mod p q else p // q) : word64)
Proof
  rw[word_mod_def, word_div_def, w2w_def] >> `w2n p < 4294967296` by metis_tac[w2n_lt, dimword_32] >>
  `0 < w2n q` by (Cases_on `q` >> fs[]) >>
  `w2n p MOD w2n q < 4294967296 /\ w2n p DIV w2n q < 4294967296` by
    (conj_tac >| [irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n p` >> simp[MOD_LESS_EQ],
                  irule LESS_EQ_LESS_TRANS >> qexists_tac `w2n p` >> simp[DIV_LESS_EQ]]) >>
  simp[]
QED

Theorem call_udiv32:
  ops_in t.code /\ eval t e1 = SOME (ValWord (w2w (p : word32))) /\ eval t e2 = SOME (ValWord (w2w q)) /\
  eval t e3 = SOME (ValWord w) /\ q <> 0w /\ 33 <= t.clock ==>
  evaluate (DecCall rt One «udiv32» [e1; e2; e3] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (w2w (if w <> 0w then word_mod p q else p // q))) (t with clock := t.clock - 33)))
Proof
  strip_tac >> irule call_fn >> drule ops_lookup >> strip_tac >>
  simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («x», ValWord (w2w p)) |+ («y», ValWord (w2w q)) |+ («want_rem», ValWord w)`,
               `w2n p`, `w2n q`, `w`] mp_tac (Q.GENL [`t`, `X`, `Y`, `w`] udiv32_correct) >>
  impl_tac >- (simp[dec_clock_def, w2w_def] >> rpt conj_tac >> TRY (Cases_on `q` >> fs[] >> NO_TAC) >>
               metis_tac[w2n_lt, dimword_32, EVAL ``2n ** 32``]) >>
  strip_tac >> fs[dec_clock_def, udiv_w2w] >> qexists_tac `L` >> simp[state_component_equality]
QED

(* ---- sdiv32 ---- *)

Theorem msb64:
  ((0x80000000w && (w2w (a : word32) : word64)) = 0w <=> ~word_msb a) /\
  ((0x80000000w && (w2w a ?? w2w (b : word32) : word64)) = 0w <=> (word_msb a <=> word_msb b))
Proof
  BBLAST_TAC
QED

Theorem neg64:
  (0xFFFFFFFFw && -1w * w2w (a : word32) : word64) = w2w (-a)
Proof
  BBLAST_TAC
QED

(* sdiv32: signed division and remainder as word_quot and word_rem, through udiv32 on the magnitudes. *)
Theorem sdiv32_correct:
  t.locals = FEMPTY |+ («x», ValWord (w2w (a : word32))) |+ («y», ValWord (w2w (b : word32))) |+ («want_rem», ValWord w) /\
  b <> 0w /\ ops_in t.code /\ 33 <= t.clock ==>
  ?L. evaluate (sdiv32_body, (t : (64, 'ffi) panSem$state)) =
      (SOME (Return (ValWord (w2w (if w <> 0w then word_rem a b else word_quot a b)))),
       t with <|locals := L; clock := t.clock - 33|>)
Proof
  strip_tac >> Cases_on `word_msb a` >> Cases_on `word_msb b` >> Cases_on `w = 0w` >>
  simp ([sdiv32_body_def, gpuTacsLib.flag, msb64, neg64] @ ss) >>
  call_tac [call_udiv32] [msb64, neg64, gpuTacsLib.flag] >>
  simp ([msb64, neg64, gpuTacsLib.flag, empty_locals_def] @ ss) >>
  qexists_tac `FEMPTY` >> simp[word_quot_def, word_rem_def, state_component_equality]
QED

Theorem call_sdiv32:
  ops_in t.code /\ eval t e1 = SOME (ValWord (w2w (a : word32))) /\ eval t e2 = SOME (ValWord (w2w b)) /\
  eval t e3 = SOME (ValWord w) /\ b <> 0w /\ 34 <= t.clock ==>
  evaluate (DecCall rt One «sdiv32» [e1; e2; e3] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (w2w (if w <> 0w then word_rem a b else word_quot a b))) (t with clock := t.clock - 34)))
Proof
  strip_tac >> irule call_fn >> drule ops_lookup >> strip_tac >>
  simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («x», ValWord (w2w a)) |+ («y», ValWord (w2w b)) |+ («want_rem», ValWord w)`,
               `a`, `b`, `w`] mp_tac (Q.GENL [`t`, `a`, `b`, `w`] sdiv32_correct) >>
  impl_tac >- simp[dec_clock_def] >>
  strip_tac >> fs[dec_clock_def] >> qexists_tac `L` >> simp[state_component_equality]
QED

(* ---- un ---- *)

Theorem w2w_bits:
  ((w2w (x : word32) ?? 0x80000000w : word64) = w2w (x ?? 0x80000000w)) /\
  ((w2w (x : word32) && 0x7FFFFFFFw : word64) = w2w (x && 0x7FFFFFFFw)) /\
  ((w2w (x : word32) ?? 0xFFFFFFFFw : word64) = w2w (~x))
Proof
  BBLAST_TAC
QED

Theorem un_correct:
  t.locals = FEMPTY |+ («op», ValWord (n2w (unop2num op))) |+ («x», ValWord (w2w (x : word32))) /\
  un_impl op /\ ops_in t.code /\ 300 <= t.clock ==>
  ?L ck. t.clock - 300 <= ck /\ ck <= t.clock /\
         evaluate (un_body, (t : (64, 'ffi) panSem$state)) =
           (SOME (Return (ValWord (w2w (unop op x)))), t with <|locals := L; clock := ck|>)
Proof
  strip_tac >> Cases_on `op` >> fs[un_impl_def] >> simp ([un_body_def, gpuTacsLib.flag, empty_locals_def, w2w_bits] @ ss) >>
  TRY (call_tac [call_canon, call_fsqrt, call_ftoi, call_itof] [w2w_bits] >> simp ([empty_locals_def] @ ss)) >>
  qexists_tac `FEMPTY` >> simp[unop_def, neg64, fneg_bits, fabs_bits, state_component_equality, gpuFloatTheory.fsqrt_correct,
                               gpuFloatTheory.ftoi_correct, gpuFloatTheory.itof_correct] >> fs[]
QED

(* ---- Integer operations on zero-extended values ---- *)

Theorem w2w_cmp:
  ((w2w (a : word32) <+ (w2w b : word64)) <=> a <+ b) /\ ((w2w (a : word32) <=+ (w2w b : word64)) <=> a <=+ b) /\
  (((sw2sw (a : word32) : word64) < sw2sw b) <=> a < b) /\ (((sw2sw (a : word32) : word64) <= sw2sw b) <=> a <= b) /\
  (((w2w (a : word32) : word64) = w2w b) <=> a = b)
Proof
  BBLAST_TAC
QED

Theorem w2w_logic:
  ((w2w (a : word32) && w2w b : word64) = w2w (a && b)) /\ ((w2w (a : word32) || w2w b : word64) = w2w (a || b)) /\
  ((w2w (a : word32) ?? w2w b : word64) = w2w (a ?? b)) /\
  ((0xFFFFFFFFw && (w2w (a : word32) + w2w b) : word64) = w2w (a + b)) /\
  ((0xFFFFFFFFw && (w2w (a : word32) + -1w * w2w b) : word64) = w2w (a - b))
Proof
  BBLAST_TAC
QED

(* ---- atom ---- *)

Theorem atom_correct:
  t.locals = FEMPTY |+ («op», ValWord (n2w (aop2num op))) |+ («v», ValWord (w2w (v : word32))) |+ («x», ValWord (w2w (x : word32))) /\
  ops_in t.code /\ 2 <= t.clock ==>
  ?L ck. t.clock - 2 <= ck /\ ck <= t.clock /\
         evaluate (atom_body, (t : (64, 'ffi) panSem$state)) =
           (SOME (Return (ValWord (w2w (aop op v x)))), t with <|locals := L; clock := ck|>)
Proof
  strip_tac >> Cases_on `op` >>
  run_tac [call_sx] [atom_body_def, gpuTacsLib.flag, empty_locals_def, w2w_logic, w2w_cmp] >>
  qexists_tac `FEMPTY` >> simp[aop_def, state_component_equality]
QED

(* ---- bin ---- *)

Theorem w2w_const:
  (((w2w (a : word32) : word64) = 0w) <=> a = 0w) /\ (((w2w (a : word32) : word64) = 0x80000000w) <=> a = 0x80000000w) /\
  (((w2w (a : word32) : word64) = 0xFFFFFFFFw) <=> a = -1w)
Proof
  BBLAST_TAC
QED

Theorem flag2:
  ((if a then 1w else 0w) || (if b then 1w else 0w) : word64) = (if a \/ b then 1w else 0w) /\
  ((if a then 1w else 0w) && (if b then 1w else 0w) : word64) = (if a /\ b then 1w else 0w)
Proof
  rw[] >> fs[]
QED

Theorem and_mask:
  (0xFFFFFFFFw && n2w k : word64) = n2w (k MOD 4294967296)
Proof
  mp_tac (INST_TYPE [alpha |-> ``:64``] (Q.SPECL [`32`, `k`] WORD_AND_EXP_SUB1)) >> simp_tac std_ss [] >>
  metis_tac [WORD_AND_COMM]
QED

Theorem w2w_mul:
  (0xFFFFFFFFw && w2w (a : word32) * w2w (b : word32) : word64) = w2w (a * b)
Proof
  simp_tac std_ss [w2w_def, word_mul_n2w, and_mask, word_mul_def, w2n_n2w, dimword_32] >>
  `w2n a < 4294967296 /\ w2n b < 4294967296` by metis_tac[w2n_lt, dimword_32, EVAL ``2n ** 32``] >>
  `w2n a < dimword (:64) /\ w2n b < dimword (:64)` by simp[] >> simp[]
QED

Theorem sh_amt:
  w2n ((31w : word32) && y) < 32 /\ ~(w2n ((31w : word32) && y) >= 64)
Proof
  `(31w && y) <=+ (31w : word32)` by BBLAST_TAC >> fs[WORD_LS]
QED

Theorem w2w_shift:
  (0xFFFFFFFFw && (w2w (a : word32) << n) : word64) = w2w (a << n) /\ ((w2w (a : word32) : word64) >>> n = w2w (a >>> n)) /\
  (n < 32 ==> (0xFFFFFFFFw && (sw2sw (a : word32) >> n) : word64) = w2w (a >> n))
Proof
  rpt conj_tac >- srw_tac[WORD_BIT_EQ_ss][]
  >- (simp[fcpTheory.CART_EQ, word_lsr_def, wordsTheory.w2w, fcpTheory.FCP_BETA] >> rw[] >> eq_tac >> rw[] >>
      rfs[fcpTheory.FCP_BETA, wordsTheory.w2w] >> rfs[fcpTheory.FCP_BETA, wordsTheory.w2w] >> decide_tac) >>
  srw_tac[WORD_BIT_EQ_ss][]
QED

Theorem and_31:
  (31w && (w2w (y : word32)) : word64) = w2w (31w && y)
Proof
  BBLAST_TAC
QED

val fcalls = map (INST [``x:word32`` |-> ``xa:word32``, ``y:word32`` |-> ``ya:word32``]) [call_fadd, call_fmul, call_fdiv, call_fcmp];
val bin_ss = [bin_body_def, gpuTacsLib.flag, flag2, empty_locals_def, w2w_logic, w2w_cmp, w2w_const, w2w_mul, sh_amt, w2w_shift,
              and_31, w2n_w2w];

Theorem bin_correct:
  t.locals = FEMPTY |+ («op», ValWord (n2w (binop2num op))) |+ («x», ValWord (w2w (x : word32))) |+ («y», ValWord (w2w (y : word32))) /\
  bin_impl op /\ ops_in t.code /\ 400 <= t.clock ==>
  ?L ck. t.clock - 400 <= ck /\ ck <= t.clock /\
         evaluate (bin_body, (t : (64, 'ffi) panSem$state)) =
           (SOME (Return (ValWord (w2w (binop op x y)))), t with <|locals := L; clock := ck|>)
Proof
  strip_tac >> Cases_on `op` >> fs[bin_impl_def] >> run_tac ([call_sx, call_udiv32, call_sdiv32] @ fcalls) (w2w_bits :: bin_ss) >>
  TRY (RULE_ASSUM_TAC (SIMP_RULE bool_ss [DE_MORGAN_THM]) >> rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
       run_tac ([call_sx, call_udiv32, call_sdiv32] @ fcalls) (w2w_bits :: bin_ss)) >>
  qexists_tac `FEMPTY` >> simp[state_component_equality] >>
  rw[binop_def, udiv_def, sdiv_def, urem_def, srem_def, int_min_def, b2w_def, gpuFloatTheory.fadd_w_correct, gpuFloatTheory.fmul_w_correct,
     gpuFloatTheory.fdiv_w_correct, gpuFloatTheory.fsub_add] >> fs[GSYM WORD_NOT_LOWER, GSYM WORD_NOT_LESS, b2w_def]
QED

(* ---- ops_ok ---- *)

(* gpuops.pnk's un, bin and atom are what the interpreter's proofs assume of the value operations. *)
Theorem ops_in_ok:
  ops_in code ==> ops_ok code (:'ffi)
Proof
  rw[ops_ok_def] >> drule ops_lookup >> strip_tac
  >- (qspecl_then [`dec_clock t with locals := FEMPTY |+ («op», ValWord (n2w (unop2num op))) |+ («x», ValWord (w2w x))`]
        mp_tac (Q.GEN `t` un_correct) >>
      impl_tac >- fs[dec_clock_def, op_clock_def] >> strip_tac >> qexists_tac `ck` >> fs[dec_clock_def, op_clock_def] >>
      irule call_fn >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
      qexists_tac `L` >> simp[state_component_equality])
  >- (qspecl_then [`dec_clock t with locals := FEMPTY |+ («op», ValWord (n2w (binop2num op))) |+ («x», ValWord (w2w x))
                                                       |+ («y», ValWord (w2w y))`]
        mp_tac (Q.GEN `t` bin_correct) >>
      impl_tac >- fs[dec_clock_def, op_clock_def] >> strip_tac >> qexists_tac `ck` >> fs[dec_clock_def, op_clock_def] >>
      irule call_fn >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
      qexists_tac `L` >> simp[state_component_equality]) >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («op», ValWord (n2w (aop2num op))) |+ («v», ValWord (w2w v))
                                                   |+ («x», ValWord (w2w x))`]
    mp_tac (Q.GEN `t` atom_correct) >>
  impl_tac >- fs[dec_clock_def, op_clock_def] >> strip_tac >> qexists_tac `ck` >> fs[dec_clock_def, op_clock_def] >>
  irule call_fn >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
  qexists_tac `L` >> simp[state_component_equality]
QED
