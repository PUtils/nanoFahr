(* What a GPU's own float instructions may be trusted with: binary32 addition, subtraction and multiplication rounded to nearest
   even, on normal operands with a normal result. rte f x y is that: f's result when the operands and the result are normal, and
   undefined otherwise. A target whose specification promises rounding to nearest even there (SPIR-V with the RoundingModeRTE
   execution mode) has its instructions read as rte; outside it a GPU may flush, lose the sign of a zero or assume no infinity, so
   the model leaves it undefined.

   hadd_ok, hsub_ok and hmul_ok are what the lowering tests before it uses an instruction: both exponents in a range where every
   result is normal, and for addition and subtraction an operand pair whose result is not zero. Under them rte gives the bits of
   the definition (rte_add, rte_sub, rte_mul). *)
Theory gpuHw
Ancestors
  machine_ieee binary_ieee arithmetic words bit logroot gpuMachine gpuRound gpuFloat
Libs
  wordsLib blastLib

Definition fnormal_def:
  fnormal (w:word32) <=> 0 < fexp w /\ fexp w < 255
End

Definition rte_def:
  rte f (x:word32) (y:word32) =
    let r : word32 = f roundTiesToEven x y in if fnormal x /\ fnormal y /\ fnormal r then SOME r else NONE
End

Definition hadd_ok_def:
  hadd_ok x y <=> 25 <= fexp x /\ fexp x < 253 /\ 25 <= fexp y /\ fexp y < 253 /\ x ?? y <> 0x80000000w
End

Definition hsub_ok_def:
  hsub_ok x y <=> 25 <= fexp x /\ fexp x < 253 /\ 25 <= fexp y /\ fexp y < 253 /\ x <> y
End

Definition hmul_ok_def:
  hmul_ok x y <=> 64 <= fexp x /\ fexp x < 190 /\ 64 <= fexp y /\ fexp y < 190
End

(* Powers of literals worked out, then linear arithmetic. *)
val pow_conv = DEPTH_CONV reduceLib.EXP_CONV;
val num_tac = RULE_ASSUM_TAC (CONV_RULE pow_conv) >> CONV_TAC pow_conv >> decide_tac;

(* ---- The rounder gives a normal result when the value's leading bit is in the normal range ---- *)

Theorem div_bounds[local]:
  2 ** P <= q1 /\ q1 < 2 ** (P + 1) /\ 23 <= P ==> 2 ** 23 <= q1 DIV 2 ** (P - 23) /\ q1 DIV 2 ** (P - 23) < 2 ** 24
Proof
  strip_tac >> `0 < 2n ** (P - 23)` by simp[] >>
  `2n ** 23 * 2 ** (P - 23) = 2 ** P /\ 2n ** 24 * 2 ** (P - 23) = 2 ** (P + 1)`
     by (rewrite_tac[GSYM EXP_ADD] >> conj_tac >> AP_TERM_TAC >> decide_tac) >>
  asm_simp_tac std_ss [X_LE_DIV, DIV_LT_X]
QED

Theorem rnd_normal:
  2 ** p <= q /\ q < 2 ** (p + 1) /\ p <= 62 /\ (sk ==> 24 <= p) /\ 62 <= e /\ 386 <= e + p /\ e + p <= 638 ==>
  2 ** 23 <= rnd_spec q sk e /\ rnd_spec q sk e < 255 * 2 ** 23
Proof
  strip_tac >>
  `0 < q` by (`0 < 2n ** p` by simp[] >> decide_tac) >>
  `LOG2 q = p` by (irule bitTheory.LOG2_UNIQUE >> asm_rewrite_tac[ADD1]) >>
  rewrite_tac[rnd_spec_def] >> simp_tac std_ss [LET_THM] >> asm_rewrite_tac[] >> Cases_on `sk` >> asm_rewrite_tac[]
  >- (rewrite_tac[EXP, MULT_RIGHT_1, SUB_0] >> asm_rewrite_tac[] >>
      `MAX (e + p - 23) 363 = e + p - 23 /\ e + p - 23 - e = p - 23 /\ ~(64 <= p - 23)` by (rewrite_tac[MAX_DEF] >> RES_TAC >> decide_tac) >>
      asm_rewrite_tac[] >> qmatch_goalsub_abbrev_tac `q DIV 2 ** (p - 23) + c` >> `c <= 1` by rw[Abbr `c`] >>
      mp_tac (Q.INST [`P` |-> `p`, `q1` |-> `q`] div_bounds) >> RES_TAC >> asm_rewrite_tac[] >> strip_tac >>
      qabbrev_tac `r = q DIV 2 ** (p - 23)` >> RULE_ASSUM_TAC (CONV_RULE pow_conv) >>
      `24 <= p` by fs[] >> `8388608 <= r /\ r < 16777216` by (first_x_assum irule >> decide_tac) >> rw[MIN_DEF] >> decide_tac) >>
  `2n ** 62 <= q * 2 ** (62 - p) /\ q * 2 ** (62 - p) < 2 ** (62 + 1)`
     by (`2n ** 62 = 2 ** p * 2 ** (62 - p) /\ 2n ** (62 + 1) = 2 ** (p + 1) * 2 ** (62 - p)`
           by (rewrite_tac[GSYM EXP_ADD] >> conj_tac >> AP_TERM_TAC >> decide_tac) >>
         `0 < 2n ** (62 - p)` by simp[] >> asm_rewrite_tac[LE_MULT_RCANCEL, LT_MULT_RCANCEL]) >>
  `LOG2 (q * 2 ** (62 - p)) = 62` by (irule bitTheory.LOG2_UNIQUE >> asm_rewrite_tac[ADD1]) >> asm_rewrite_tac[] >>
  `MAX (e - (62 - p) + 62 - 23) 363 = e + p - 23 /\ e + p - 23 - (e - (62 - p)) = 39` by (rewrite_tac[MAX_DEF] >> decide_tac) >>
  asm_rewrite_tac[] >>
  qabbrev_tac `q1 = q * 2 ** (62 - p)` >> qmatch_goalsub_abbrev_tac `q1 DIV 2 ** 39 + c` >> `c <= 1` by rw[Abbr `c`] >>
  mp_tac (Q.INST [`P` |-> `62`] div_bounds) >> asm_rewrite_tac[EVAL ``62n - 23``, EVAL ``23n <= 62``] >> strip_tac >>
  qabbrev_tac `r = q1 DIV 2 ** 39` >> rewrite_tac[EVAL ``64n <= 39``] >> RULE_ASSUM_TAC (CONV_RULE pow_conv) >> CONV_TAC pow_conv >>
  rw[MIN_DEF] >> decide_tac
QED

(* ---- From the rounder's result to the word ---- *)

Theorem fexp_bits[local]:
  b < 255 * 2 ** 23 ==> fexp (n2w (if s then 2 ** 31 + b else b) : word32) = b DIV 2 ** 23
Proof
  strip_tac >> rewrite_tac[fexp_def, w2n_n2w, dimword_32] >> CONV_TAC pow_conv >> RULE_ASSUM_TAC (CONV_RULE pow_conv) >>
  `b DIV 8388608 < 255` by simp[DIV_LT_X] >>
  `b MOD 4294967296 = b /\ (2147483648 + b) MOD 4294967296 = 2147483648 + b` by (conj_tac >> irule LESS_MOD >> decide_tac) >>
  `(2147483648 + b) DIV 8388608 = 256 + b DIV 8388608`
     by (`2147483648 + b = 256 * 8388608 + b` by decide_tac >> pop_assum SUBST1_TAC >> simp[ADD_DIV_ADD_DIV]) >>
  `(256 + b DIV 8388608) MOD 256 = b DIV 8388608 /\ b DIV 8388608 MOD 256 = b DIV 8388608`
     by (conj_tac >> TRY (once_rewrite_tac[ADD_COMM] >> rewrite_tac[ADD_MODULUS_LEFT] >> simp[]) >> irule LESS_MOD >> decide_tac) >>
  Cases_on `s` >> asm_rewrite_tac[]
QED

Theorem canon_fin[local]:
  fexp (canon32 r) < 255 ==> canon32 r = r
Proof
  rw[canon32_def] >> pop_assum mp_tac >> EVAL_TAC
QED

(* A rounded value between 2^23 and 255 * 2^23, as a word, is normal. *)
Theorem rnd_word[local]:
  2 ** 23 <= b /\ b < 255 * 2 ** 23 ==> 0 < b DIV 2 ** 23 /\ b DIV 2 ** 23 < 255
Proof
  strip_tac >> `0 < 2n ** 23` by simp[] >> asm_simp_tac std_ss [X_LT_DIV, DIV_LT_X] >>
  RULE_ASSUM_TAC (CONV_RULE pow_conv) >> CONV_TAC pow_conv >> decide_tac
QED

(* ---- Multiplication ---- *)

Theorem rte_mul:
  hmul_ok x y ==> rte fp32_mul x y = SOME (canon32 (fp32_mul roundTiesToEven x y))
Proof
  rw[hmul_ok_def] >>
  `ffrac x < 2 ** 23 /\ ffrac y < 2 ** 23` by metis_tac[fexp_lt] >>
  `mant x = 2 ** 23 + ffrac x /\ mant y = 2 ** 23 + ffrac y /\ eexp x = fexp x /\ eexp y = fexp y` by rw[mant_def, eexp_def] >>
  `fexp x < 255 /\ fexp y < 255 /\ mant x <> 0 /\ mant y <> 0` by (asm_rewrite_tac[] >> decide_tac) >>
  `2 ** 23 <= mant x /\ mant x < 2 ** 24 /\ 2 ** 23 <= mant y /\ mant y < 2 ** 24`
    by (asm_rewrite_tac[] >> RULE_ASSUM_TAC (CONV_RULE pow_conv) >> CONV_TAC pow_conv >> decide_tac) >>
  qspecl_then [`x`, `y`] mp_tac (Q.GENL [`x`, `y`] mulD) >> impl_tac >- asm_rewrite_tac[] >>
  simp_tac std_ss [LET_THM, rnd_w_ok] >>
  qabbrev_tac `r = fp32_mul roundTiesToEven x y` >> qabbrev_tac `q = mant x * mant y` >>
  qabbrev_tac `b = rnd_spec q F (eexp x + eexp y + 212)` >> disch_then assume_tac >>
  `2 ** 46 <= q /\ q < 2 ** 48`
    by (qunabbrev_tac `q` >> conj_tac >-
          (`2n ** 46 = 2 ** 23 * 2 ** 23` by simp[] >> pop_assum SUBST1_TAC >> irule LESS_MONO_MULT2 >> asm_rewrite_tac[]) >>
        irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** 24 * mant y` >> `0 < mant y` by decide_tac >>
        asm_rewrite_tac[LT_MULT_RCANCEL] >> `2n ** 48 = 2 ** 24 * 2 ** 24` by simp[] >> pop_assum SUBST1_TAC >>
        rewrite_tac[LE_MULT_LCANCEL] >> decide_tac) >>
  `0 < q` by (`0 < 2n ** 46` by simp[] >> decide_tac) >>
  qspec_then `q` mp_tac logrootTheory.LOG2_PROPERTY >> asm_rewrite_tac[] >> strip_tac >>
  RULE_ASSUM_TAC (REWRITE_RULE [GSYM bitTheory.LOG2_def]) >>
  `2n ** 46 < 2 ** SUC (LOG2 q) /\ 2n ** LOG2 q < 2 ** 48`
    by (conj_tac >> irule LESS_EQ_LESS_TRANS >> qexists_tac `q` >> asm_rewrite_tac[]) >>
  `46 < SUC (LOG2 q) /\ LOG2 q < 48` by fs[EXP_BASE_LT_MONO] >>
  qspecl_then [`LOG2 q`, `q`, `F`, `eexp x + eexp y + 212`] mp_tac (Q.GENL [`p`, `q`, `sk`, `e`] rnd_normal) >>
  impl_tac >- (asm_rewrite_tac[GSYM ADD1] >> decide_tac) >> strip_tac >>
  `2 ** 23 <= b /\ b < 255 * 2 ** 23` by (qunabbrev_tac `b` >> conj_tac >> first_assum ACCEPT_TAC) >>
  `b <> 0` by (RULE_ASSUM_TAC (CONV_RULE pow_conv) >> decide_tac) >>
  qpat_x_assum `canon32 r = _` mp_tac >> asm_rewrite_tac[] >> disch_then assume_tac >>
  `fexp (canon32 r) = b DIV 2 ** 23`
    by (asm_rewrite_tac[] >> CONV_TAC pow_conv >> irule (CONV_RULE pow_conv fexp_bits) >>
        RULE_ASSUM_TAC (CONV_RULE pow_conv) >> first_assum ACCEPT_TAC) >>
  `0 < b DIV 2 ** 23 /\ b DIV 2 ** 23 < 255` by (irule rnd_word >> asm_rewrite_tac[]) >>
  `canon32 r = r` by (irule canon_fin >> asm_rewrite_tac[]) >>
  qpat_x_assum `canon32 r = n2w _` (SUBST1_TAC o SYM) >> asm_rewrite_tac[] >>
  `fnormal r /\ fnormal x /\ fnormal y` by (rewrite_tac[fnormal_def] >> fs[] >> decide_tac) >>
  rewrite_tac[rte_def] >> simp_tac std_ss [LET_THM] >> qunabbrev_tac `r` >> asm_rewrite_tac[]
QED

(* ---- Addition: the aligned sum add_parts gives keeps its leading bit in the normal range ---- *)

Theorem add_near_parts[local]:
  dd <= 38 /\ 2 ** 23 <= ma /\ ma < 2 ** 24 /\ mb < 2 ** 24 /\ mb <= ma * 2 ** dd /\ (dd = 0 ==> ma <> mb) ==>
  (mb * 2 ** 38) MOD 2 ** dd = 0 /\ (mb * 2 ** 38) DIV 2 ** dd = mb * 2 ** (38 - dd) /\
  2 ** (38 - dd) <= ma * 2 ** 38 - mb * 2 ** (38 - dd) /\ ma * 2 ** 38 - mb * 2 ** (38 - dd) <= ma * 2 ** 38
Proof
  strip_tac >> `0 < 2n ** dd /\ 0 < 2n ** (38 - dd)` by simp[] >>
  `mb * 2 ** 38 = (mb * 2 ** (38 - dd)) * 2 ** dd /\ ma * 2 ** 38 = (ma * 2 ** dd) * 2 ** (38 - dd)`
    by (rewrite_tac[GSYM MULT_ASSOC, GSYM EXP_ADD] >> `38 - dd + dd = 38 /\ dd + (38 - dd) = 38` by decide_tac >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >> asm_simp_tac std_ss [MOD_EQ_0, MULT_DIV] >>
  `ma * 2 ** dd * 2 ** (38 - dd) - mb * 2 ** (38 - dd) = (ma * 2 ** dd - mb) * 2 ** (38 - dd)` by rewrite_tac[RIGHT_SUB_DISTRIB] >>
  asm_rewrite_tac[] >>
  `mb < ma * 2 ** dd` by (Cases_on `dd = 0` >- (fs[] >> decide_tac) >>
     `ma * 2 <= ma * 2 ** dd` by (rewrite_tac[LE_MULT_LCANCEL] >> disj2_tac >> `2n ** 1 <= 2 ** dd` by simp[] >> fs[]) >>
     RULE_ASSUM_TAC (CONV_RULE pow_conv) >> decide_tac) >>
  `1 * 2 ** (38 - dd) <= (ma * 2 ** dd - mb) * 2 ** (38 - dd)` by (asm_rewrite_tac[LE_MULT_RCANCEL] >> decide_tac) >> fs[]
QED

Theorem add_sum[local]:
  (2 ** 23 <= ma /\ ma < 2 ** 24 /\ mb < 2 ** 24 /\ eb <= ea /\ mb <= ma * 2 ** (ea - eb) /\ 25 <= eb /\ ea <= 252) /\
  add_parts ma ea mb eb F = (q, sk) ==>
  0 < q /\ q < 2 ** 63 /\ (sk ==> 2 ** 24 <= q) /\ 2 ** (62 - ea) <= q
Proof
  rewrite_tac[add_parts_def] >> simp_tac std_ss [LET_THM, pairTheory.PAIR_EQ] >> strip_tac >>
  qpat_x_assum `_ = q` (SUBST_ALL_TAC o SYM) >> qpat_x_assum `_ = sk` kall_tac >>
  qabbrev_tac `bs = if ea < eb + 64 then mb * 274877906944 DIV 2 ** (ea - eb) else 0` >>
  `bs <= mb * 274877906944` by (qunabbrev_tac `bs` >> rw[] >> irule DIV_LESS_EQ >> simp[]) >>
  `2n ** (62 - ea) <= 2 ** 37` by simp[] >>
  `8388608 * 274877906944 <= ma * 274877906944 /\ ma * 274877906944 < 16777216 * 274877906944 /\
   mb * 274877906944 < 16777216 * 274877906944`
    by (asm_rewrite_tac[LE_MULT_RCANCEL, LT_MULT_RCANCEL] >> RULE_ASSUM_TAC (CONV_RULE pow_conv) >> decide_tac) >>
  RULE_ASSUM_TAC (CONV_RULE (pow_conv THENC numLib.REDUCE_CONV)) >> CONV_TAC pow_conv >> rpt strip_tac >> decide_tac
QED

Theorem add_near[local]:
  (2 ** 23 <= ma /\ ma < 2 ** 24 /\ mb < 2 ** 24 /\ eb <= ea /\ mb <= ma * 2 ** (ea - eb) /\ 25 <= eb /\ ea <= 252) /\
  ea - eb <= 38 /\ (ea = eb ==> ma <> mb) /\ add_parts ma ea mb eb T = (q, sk) ==>
  0 < q /\ q < 2 ** 63 /\ (sk ==> 2 ** 24 <= q) /\ 2 ** (62 - ea) <= q
Proof
  rewrite_tac[add_parts_def] >> simp_tac std_ss [LET_THM, pairTheory.PAIR_EQ] >> strip_tac >>
  qpat_x_assum `_ = q` (SUBST_ALL_TAC o SYM) >> qpat_x_assum `_ = sk` (SUBST_ALL_TAC o SYM) >>
  qspecl_then [`ea - eb`, `ma`, `mb`] mp_tac (Q.GENL [`dd`, `ma`, `mb`] add_near_parts) >>
  impl_tac >- (CONV_TAC pow_conv >> RULE_ASSUM_TAC (CONV_RULE pow_conv) >> rpt conj_tac >> TRY decide_tac >>
               TRY (first_assum ACCEPT_TAC) >> strip_tac >> `ea = eb` by decide_tac >> res_tac) >>
  CONV_TAC pow_conv >> strip_tac >>
  `ea < eb + 64` by decide_tac >> asm_rewrite_tac[] >>
  `2n ** (62 - ea) <= 2 ** (38 - (ea - eb))` by simp[] >>
  `ma * 274877906944 < 4611686018427387904` by (RULE_ASSUM_TAC (CONV_RULE pow_conv) >> decide_tac) >>
  `0 < 2n ** (38 - (ea - eb))` by simp[] >>
  RULE_ASSUM_TAC (CONV_RULE pow_conv) >> CONV_TAC pow_conv >>
  qabbrev_tac `X = mb * 2 ** (38 - (ea - eb))` >> qabbrev_tac `P = 2n ** (38 - (ea - eb))` >>
  qabbrev_tac `Q = 2n ** (62 - ea)` >> qabbrev_tac `A = ma * 274877906944` >> decide_tac
QED

Theorem add_far[local]:
  (2 ** 23 <= ma /\ ma < 2 ** 24 /\ mb < 2 ** 24 /\ eb <= ea /\ mb <= ma * 2 ** (ea - eb) /\ 25 <= eb /\ ea <= 252) /\
  39 <= ea - eb /\ add_parts ma ea mb eb T = (q, sk) ==>
  0 < q /\ q < 2 ** 63 /\ (sk ==> 2 ** 24 <= q) /\ 2 ** (62 - ea) <= q
Proof
  rewrite_tac[add_parts_def] >> simp_tac std_ss [LET_THM, pairTheory.PAIR_EQ] >> strip_tac >>
  qpat_x_assum `_ = q` (SUBST_ALL_TAC o SYM) >> qpat_x_assum `_ = sk` (SUBST_ALL_TAC o SYM) >>
  `2n ** (62 - ea) <= 2 ** 37` by simp[] >>
  qabbrev_tac `bs = if ea < eb + 64 then mb * 274877906944 DIV 2 ** (ea - eb) else 0` >>
  `bs < 8388608` by (qunabbrev_tac `bs` >> rw[] >> `0 < 2n ** (ea - eb)` by simp[] >> asm_simp_tac std_ss [DIV_LT_X] >>
       `2n ** 39 <= 2 ** (ea - eb)` by simp[] >> `8388608 * 2n ** 39 <= 8388608 * 2 ** (ea - eb)` by asm_rewrite_tac[LE_MULT_LCANCEL] >>
       RULE_ASSUM_TAC (CONV_RULE pow_conv) >> decide_tac) >>
  RULE_ASSUM_TAC (CONV_RULE pow_conv) >> CONV_TAC pow_conv >>
  qabbrev_tac `c = if (if ea < eb + 64 then mb * 274877906944 MOD 2 ** (ea - eb) <> 0 else mb <> 0) then 1 else 0` >>
  `c <= 1` by rw[Abbr `c`] >> qabbrev_tac `Q = 2n ** (62 - ea)` >> rpt strip_tac >> decide_tac
QED

Theorem add_q[local]:
  (2 ** 23 <= ma /\ ma < 2 ** 24 /\ mb < 2 ** 24 /\ eb <= ea /\ mb <= ma * 2 ** (ea - eb) /\ 25 <= eb /\ ea <= 252) /\
  (ea = eb /\ ma = mb ==> ~diff) /\ add_parts ma ea mb eb diff = (q, sk) ==>
  0 < q /\ q < 2 ** 63 /\ (sk ==> 2 ** 24 <= q) /\ 2 ** (62 - ea) <= q
Proof
  strip_tac >> Cases_on `diff` >- (Cases_on `ea - eb <= 38`
     >- (mp_tac add_near >> impl_tac >> asm_rewrite_tac[] >> rpt strip_tac >> fs[])
     >> mp_tac add_far >> impl_tac >> asm_rewrite_tac[] >> decide_tac) >> mp_tac add_sum >> impl_tac >> asm_rewrite_tac[]
QED

Theorem neg_bits[local]:
  (a && 0x7FFFFFFFw = b && 0x7FFFFFFFw : word32) /\ (word_msb a <> word_msb b) ==> a ?? b = 0x80000000w
Proof
  BBLAST_TAC
QED

(* a the operand of the larger magnitude, b the other. *)
Theorem add_ab[local]:
  25 <= fexp a /\ fexp a < 253 /\ 25 <= fexp b /\ fexp b < 253 /\ a ?? b <> 0x80000000w /\
  fexp b * 2 ** 23 + ffrac b <= fexp a * 2 ** 23 + ffrac a /\
  add_parts (mant a) (eexp a) (mant b) (eexp b) (word_msb a <> word_msb b) = (q, sk) ==>
  q <> 0 /\ 2 ** 23 <= rnd_spec q sk (eexp a + 324) /\ rnd_spec q sk (eexp a + 324) < 255 * 2 ** 23
Proof
  strip_tac >>
  `ffrac a < 2 ** 23 /\ ffrac b < 2 ** 23` by metis_tac[fexp_lt] >>
  `fexp a < 255 /\ fexp b < 255` by decide_tac >>
  qspecl_then [`a`, `b`] mp_tac (Q.GENL [`x`, `y`] mag_order) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  `eexp a = fexp a /\ eexp b = fexp b` by rw[eexp_def] >>
  `mant a = 2 ** 23 + ffrac a /\ mant b = 2 ** 23 + ffrac b` by rw[mant_def] >>
  `2 ** 23 <= mant a /\ mant a < 2 ** 24 /\ 2 ** 23 <= mant b /\ mant b < 2 ** 24`
    by (asm_rewrite_tac[] >> RULE_ASSUM_TAC (CONV_RULE pow_conv) >> CONV_TAC pow_conv >> decide_tac) >>
  `eexp a = eexp b /\ mant a = mant b ==> ~(word_msb a <> word_msb b)`
    by (rpt strip_tac >> `fexp a = fexp b /\ ffrac a = ffrac b` by fs[] >>
        `a && 0x7FFFFFFFw = b && 0x7FFFFFFFw` by asm_rewrite_tac[GSYM w2n_11, mag_bits] >> metis_tac[neg_bits]) >>
  qspecl_then [`mant a`, `eexp a`, `mant b`, `eexp b`, `word_msb a <> word_msb b`, `q`, `sk`] mp_tac
    (Q.GENL [`ma`, `ea`, `mb`, `eb`, `diff`, `q`, `sk`] add_q) >>
  impl_tac >- (asm_rewrite_tac[] >> decide_tac) >> strip_tac >>
  `q <> 0` by decide_tac >> asm_rewrite_tac[] >>
  qspec_then `q` mp_tac logrootTheory.LOG2_PROPERTY >> asm_rewrite_tac[] >> strip_tac >>
  RULE_ASSUM_TAC (REWRITE_RULE [GSYM bitTheory.LOG2_def]) >>
  `2n ** (62 - eexp a) < 2 ** SUC (LOG2 q) /\ 2n ** LOG2 q < 2 ** 63 /\ (sk ==> 2n ** 24 < 2 ** SUC (LOG2 q))`
    by (rpt conj_tac >> TRY strip_tac >> irule LESS_EQ_LESS_TRANS >> qexists_tac `q` >> asm_rewrite_tac[] >> RES_TAC) >>
  `62 - eexp a < SUC (LOG2 q) /\ LOG2 q < 63 /\ (sk ==> 24 < SUC (LOG2 q))` by fs[EXP_BASE_LT_MONO] >>
  qspecl_then [`LOG2 q`, `q`, `sk`, `eexp a + 324`] mp_tac (Q.GENL [`p`, `q`, `sk`, `e`] rnd_normal) >>
  impl_tac >- (asm_rewrite_tac[GSYM ADD1] >> rpt strip_tac >> RES_TAC >> decide_tac) >>
  qpat_x_assum `eexp a = fexp a` (fn th => rewrite_tac[th])
QED

Theorem sgn_and[local]:
  (a && 0x80000000w : word32) = if word_msb a then 0x80000000w else 0w
Proof
  Cases_on `word_msb a` >> pop_assum mp_tac >> BBLAST_TAC
QED

Theorem add_fin[local]:
  canon32 r = (if q = 0 then z else rnd_w (a && 0x80000000w) 0w q sk e) /\ q <> 0 /\
  2 ** 23 <= rnd_spec q sk e /\ rnd_spec q sk e < 255 * 2 ** 23 ==> canon32 r = r /\ fnormal r
Proof
  strip_tac >> assume_tac (Q.INST [`a` |-> `a`] sgn_and) >>
  qpat_x_assum `canon32 r = _` mp_tac >> asm_rewrite_tac[rnd_w_pos] >> simp_tac std_ss [LET_THM] >>
  `rnd_spec q sk e <> 0` by (RULE_ASSUM_TAC (CONV_RULE pow_conv) >> decide_tac) >> asm_rewrite_tac[] >> disch_then assume_tac >>
  `fexp (canon32 r) = rnd_spec q sk e DIV 2 ** 23`
    by (asm_rewrite_tac[] >> CONV_TAC pow_conv >> irule (CONV_RULE pow_conv fexp_bits) >>
        RULE_ASSUM_TAC (CONV_RULE pow_conv) >> first_assum ACCEPT_TAC) >>
  `0 < rnd_spec q sk e DIV 2 ** 23 /\ rnd_spec q sk e DIV 2 ** 23 < 255` by (irule rnd_word >> asm_rewrite_tac[]) >>
  `canon32 r = r` by (irule canon_fin >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[fnormal_def] >> qpat_x_assum `canon32 r = r` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >> asm_rewrite_tac[]
QED

Theorem rte_add:
  hadd_ok x y ==> rte fp32_add x y = SOME (canon32 (fp32_add roundTiesToEven x y))
Proof
  rw[hadd_ok_def] >> `fexp x < 255 /\ fexp y < 255` by decide_tac >>
  qspecl_then [`x`, `y`] mp_tac (Q.GENL [`x`, `y`] addF) >> impl_tac >- asm_rewrite_tac[] >>
  simp_tac std_ss [LET_THM] >> qabbrev_tac `r = fp32_add roundTiesToEven x y` >> disch_then assume_tac >>
  `canon32 r = r /\ fnormal r` suffices_by
     (strip_tac >> asm_rewrite_tac[rte_def] >> simp_tac std_ss [LET_THM] >> qunabbrev_tac `r` >>
      `fnormal x /\ fnormal y` by (rewrite_tac[fnormal_def] >> decide_tac) >> fs[]) >>
  Cases_on `x && 0x7FFFFFFFw <+ y && 0x7FFFFFFFw` >> qpat_x_assum `canon32 r = _` mp_tac >> asm_rewrite_tac[]
  >- (`fexp x * 2 ** 23 + ffrac x <= fexp y * 2 ** 23 + ffrac y`
        by (qpat_x_assum `_ <+ _` mp_tac >> rewrite_tac[WORD_LO, mag_bits] >> decide_tac) >>
      `y ?? x <> 0x80000000w` by metis_tac[WORD_XOR_COMM] >>
      Cases_on `add_parts (mant y) (eexp y) (mant x) (eexp x) (word_msb y <> word_msb x)` >> rename1 `_ = (q, sk)` >>
      simp_tac std_ss [] >> disch_then assume_tac >>
      qspecl_then [`y`, `x`, `q`, `sk`] mp_tac (Q.GENL [`a`, `b`, `q`, `sk`] add_ab) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      mp_tac (Q.INST [`a` |-> `y`, `z` |-> `x && y && 0x80000000w`, `e` |-> `eexp y + 324`] add_fin) >> asm_rewrite_tac[]) >>
  `fexp y * 2 ** 23 + ffrac y <= fexp x * 2 ** 23 + ffrac x` by (qpat_x_assum `~(_ <+ _)` mp_tac >> rewrite_tac[mag_le]) >>
  Cases_on `add_parts (mant x) (eexp x) (mant y) (eexp y) (word_msb x <> word_msb y)` >> rename1 `_ = (q, sk)` >>
  simp_tac std_ss [] >> disch_then assume_tac >>
  qspecl_then [`x`, `y`, `q`, `sk`] mp_tac (Q.GENL [`a`, `b`, `q`, `sk`] add_ab) >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac (Q.INST [`a` |-> `x`, `z` |-> `x && y && 0x80000000w`, `e` |-> `eexp x + 324`] add_fin) >> asm_rewrite_tac[]
QED

(* ---- Subtraction: addition of the negation ---- *)

Theorem fexp_neg:
  fexp (y ?? 0x80000000w) = fexp y
Proof
  `(y ?? 0x80000000w) && 0x7FFFFFFFw = y && 0x7FFFFFFFw : word32` by BBLAST_TAC >>
  `fexp (y ?? 0x80000000w) * 2 ** 23 + ffrac (y ?? 0x80000000w) = fexp y * 2 ** 23 + ffrac y` by metis_tac[mag_bits] >>
  `ffrac (y ?? 0x80000000w) < 2 ** 23 /\ ffrac y < 2 ** 23` by metis_tac[fexp_lt] >>
  metis_tac[DIV_MULT, MULT_COMM]
QED

Theorem rte_sub:
  hsub_ok x y ==> rte fp32_sub x y = SOME (canon32 (fp32_sub roundTiesToEven x y))
Proof
  rw[hsub_ok_def] >>
  `hadd_ok x (y ?? 0x80000000w)` by (rw[hadd_ok_def, fexp_neg] >> strip_tac >> `x = y` by (pop_assum mp_tac >> BBLAST_TAC) >> fs[]) >>
  drule rte_add >> rewrite_tac[rte_def] >> simp_tac std_ss [LET_THM] >>
  rw[] >> `canon32 (fp32_sub roundTiesToEven x y) = fp32_add roundTiesToEven x (y ?? 0x80000000w)` by rw[fsub_add] >>
  `canon32 (fp32_sub roundTiesToEven x y) = fp32_sub roundTiesToEven x y` by (irule canon_fin >> fs[fnormal_def]) >>
  fs[fnormal_def] >> metis_tac[]
QED
