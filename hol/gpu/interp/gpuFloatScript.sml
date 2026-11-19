(* binary32 in software, operation by operation: a float word's fields and value in the scale gpuRound rounds in, and each operation
   gpuops.pnk computes, proved against machine_ieee. *)
Theory gpuFloat
Ancestors
  machine_ieee binary_ieee real arithmetic words bit integer integer_word intreal logroot gpuRound gpuMachine
Libs
  wordsLib realLib blastLib RealField proofManagerLib

Definition fexp_def: fexp (w:word32) = (w2n w DIV 2 ** 23) MOD 256
End
Definition ffrac_def: ffrac (w:word32) = w2n w MOD 2 ** 23
End
Definition mant_def: mant w = if fexp w = 0 then ffrac w else 2 ** 23 + ffrac w
End
Definition eexp_def: eexp w = if fexp w = 0 then 1 else fexp w
End
g `fp32_to_float w = <| Sign := (if word_msb w then 1w else 0w); Exponent := n2w (fexp w); Significand := n2w (ffrac w) |>`;
e (rewrite_tac[fp32_to_float_def, fexp_def, ffrac_def] >> simp_tac (srw_ss()) [binary_ieeeTheory.float_component_equality] >>
   Cases_on `w` >> simp_tac (srw_ss()) [word_extract_n2w, bitTheory.BITS_THM, word_msb_n2w]);
e (`n MOD 4294967296 = n` by (irule LESS_MOD >> fs[]) >> pop_assum (fn th => rewrite_tac[th]) >>
   simp_tac std_ss [bitTheory.BIT_def, bitTheory.BITS_THM] >>
   `n DIV 2147483648 MOD 2 < 2` by simp[] >> `n DIV 2147483648 MOD 2 = 0 \/ n DIV 2147483648 MOD 2 = 1` by decide_tac >>
   asm_rewrite_tac[] >> EVAL_TAC);
val fp32_fields_w = save_thm ("fp32_fields_w", top_thm ());
val _ = drop ();
Theorem sgn_word2:
  ((if s then 1w else 0w : word1) = 0w \/ (if s then 1w else 0w : word1) = 1w) /\
  ((if (if s then 1w else 0w : word1) = 1w then -1 else 1r) = if s then -1 else 1)
Proof
  Cases_on `s` >> EVAL_TAC
QED
Theorem fexp_lt: fexp w < 256 /\ ffrac w < 2 ** 23
Proof
  simp[fexp_def, ffrac_def]
QED
g `fexp w < 255 ==> float_value (fp32_to_float w) =
     Float ((if word_msb w then -1 else 1) * (&(mant w) * (2 pow (eexp w + 362) / 2 pow 512)))`;
e (strip_tac >> rewrite_tac[fp32_fields_w, float_value_def] >>
   `(n2w (fexp w) : word8) <> UINT_MAXw` by (irule e_not_max >> first_assum ACCEPT_TAC) >>
   rewrite_tac[binary_ieeeTheory.float_accfupds, combinTheory.K_THM] >> pop_assum (fn th => rewrite_tac[th]) >>
   qspecl_then [`if word_msb w then 1w else 0w`, `fexp w`, `ffrac w`] mp_tac (Q.GENL [`s`, `E`, `f`] fp32_value) >>
   impl_tac >- (rewrite_tac[sgn_word2, fexp_lt] >> first_assum ACCEPT_TAC) >>
   disch_then (fn th => rewrite_tac[th, sgn_word2]));
e (rpt AP_TERM_TAC >> rewrite_tac[mant_def, eexp_def] >> Cases_on `fexp w = 0` >> asm_rewrite_tac[real_div, REAL_MUL_ASSOC, EVAL ``1n + 362``]);
val fp32_unpack = save_thm ("fp32_unpack", top_thm ());
val _ = drop ();
Theorem round_snd:
  SND (float_round_with_flags m t r) = float_round m t r
Proof
  rewrite_tac[float_round_with_flags_def] >> simp_tac std_ss [LET_THM]
QED
Theorem zero_bits:
  float_to_fp32 (float_minus_zero (:23 # 8)) = 0x80000000w /\ float_to_fp32 (float_plus_zero (:23 # 8)) = 0w
Proof
  simp[float_minus_zero_def, float_plus_zero_def, float_negate_def, float_to_fp32_def] >> EVAL_TAC
QED
Theorem mant_lt: mant w < 2 ** 24
Proof
  rw[mant_def] >> mp_tac (cj 2 fexp_lt) >> simp[]
QED
Theorem sgn_mul:
  (if a then -1 else 1r) * (if b then -1 else 1) = if a <> b then -1 else 1
Proof
  Cases_on `a` >> Cases_on `b` >> simp[]
QED
Theorem sgnw_ne:
  ((if a then 1w else 0w : word1) <> if b then 1w else 0w) <=> (a <> b)
Proof
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC
QED
Theorem pow_mul_scale:
  2 pow (a + 362) / 2 pow 512 * (2 pow (b + 362) / 2 pow 512) = 2 pow (a + b + 212) / 2r pow 512
Proof
  `2r pow 362 * 2 pow 362 = 2 pow 212 * 2 pow 512` by (rewrite_tac[GSYM REAL_POW_ADD] >> simp_tac arith_ss []) >>
  `2r pow 512 <> 0` by simp_tac std_ss [POW_NZ, REAL_ARITH ``2r <> 0``] >>
  rewrite_tac[REAL_POW_ADD] >> qabbrev_tac `D = 2r pow 512` >> qabbrev_tac `C = 2r pow 362` >> qabbrev_tac `F2 = 2r pow 212` >>
  qpat_x_assum `C * C = _` mp_tac >> qpat_x_assum `D <> 0` mp_tac >> RealField.REAL_FIELD_TAC
QED
Theorem mul_vals:
  ((if a then -1 else 1) * (&m * (2 pow (x + 362) / 2 pow 512))) * ((if b then -1 else 1) * (&n * (2 pow (y + 362) / 2 pow 512))) =
  (if a <> b then -1 else 1) * ((&(m * n) + 0) * (2 pow (x + y + 212) / 2r pow 512))
Proof
  rewrite_tac[GSYM pow_mul_scale, GSYM sgn_mul, REAL_ADD_RID, GSYM REAL_OF_NUM_MUL] >> REAL_ARITH_TAC
QED
g `fexp x < 255 /\ fexp y < 255 /\ mant x <> 0 /\ mant y <> 0 ==>
   fp32_mul roundTiesToEven x y =
     let b = rnd_spec (mant x * mant y) F (eexp x + eexp y + 212) in
     let sb = (word_msb x <> word_msb y) in
     if b = 0 then (if sb then 0x80000000w else 0w) else n2w (if sb then 2 ** 31 + b else b)`;
e (strip_tac >> rewrite_tac[fp32_mul_def, float_mul_def] >>
   qspec_then `x` mp_tac (Q.GEN `w` fp32_unpack) >> impl_tac >- first_assum ACCEPT_TAC >> disch_then (fn th => rewrite_tac[th]) >>
   qspec_then `y` mp_tac (Q.GEN `w` fp32_unpack) >> impl_tac >- first_assum ACCEPT_TAC >> disch_then (fn th => rewrite_tac[th]) >>
   qabbrev_tac `rx = (if word_msb x then -1 else 1) * (&mant x * (2 pow (eexp x + 362) / 2r pow 512))` >>
   qabbrev_tac `ry = (if word_msb y then -1 else 1) * (&mant y * (2 pow (eexp y + 362) / 2r pow 512))` >>
   simp_tac (srw_ss()) [round_snd, LET_THM, fp32_fields_w]);
e (qunabbrev_tac `rx` >> qunabbrev_tac `ry` >> rewrite_tac[sgnw_ne, mul_vals] >>
   qspecl_then [`mant x * mant y`, `F`, `eexp x + eexp y + 212`, `0`, `word_msb x <> word_msb y`, `word_msb x <> word_msb y`]
     mp_tac (Q.GENL [`q`, `sk`, `e`, `d`, `s`, `toneg`] rnd_spec_round) >>
   impl_tac >- (`mant x <= 2 ** 24 /\ mant y <= 2 ** 24` by metis_tac[mant_lt, LESS_IMP_LESS_OR_EQ] >>
                `mant x * mant y <= 2 ** 24 * 2 ** 24` by (irule LESS_MONO_MULT2 >> conj_tac >> first_assum ACCEPT_TAC) >>
                `0 < mant x * mant y` by (rewrite_tac[ZERO_LESS_MULT] >> decide_tac) >>
                rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp_tac (srw_ss()) [] >> NO_TAC) >>
                pop_assum kall_tac >> pop_assum mp_tac >> EVAL_TAC >> decide_tac));

e (disch_then (fn th => rewrite_tac[th]) >> rw[zero_bits, float_to_fp32_fp32_to_float] >> EVAL_TAC);
val fmul_math = save_thm ("fmul_math", top_thm ());
val _ = drop ();

Theorem mod_split[local]:
  b < k /\ 0 < m ==> (a * k + b) MOD (m * k) = (a MOD m) * k + b
Proof
  strip_tac >> irule MOD_UNIQUE >> qexists_tac `a DIV m` >>
  `a = a DIV m * m + a MOD m /\ a MOD m < m` by metis_tac[DIVISION] >>
  `a MOD m * k + b < m * k` by (`a MOD m + 1 <= m` by decide_tac >>
      `(a MOD m + 1) * k <= m * k` by metis_tac[LESS_MONO_MULT] >> pop_assum mp_tac >> rewrite_tac[RIGHT_ADD_DISTRIB, MULT_LEFT_1] >> qabbrev_tac `X = a MOD m * k` >> qabbrev_tac `Y = m * k` >> decide_tac) >>
  conj_tac >- (qpat_x_assum `a = _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
               rewrite_tac[RIGHT_ADD_DISTRIB, MULT_ASSOC] >> decide_tac) >>
  first_assum ACCEPT_TAC
QED
Theorem mag_bits:
  w2n (x && 0x7FFFFFFFw : word32) = fexp x * 2 ** 23 + ffrac x
Proof
  rewrite_tac[fexp_def, ffrac_def] >> Cases_on `x` >>
  `0x7FFFFFFFw : word32 = n2w (2 ** 31 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  rewrite_tac[WORD_AND_EXP_SUB1] >> simp_tac (srw_ss()) [] >>
  `n MOD 4294967296 = n` by (irule LESS_MOD >> fs[]) >> pop_assum SUBST1_TAC >>
  `n MOD 2147483648 < 4294967296` by (`n MOD 2147483648 < 2147483648` by simp[] >> decide_tac) >>
  asm_simp_tac std_ss [LESS_MOD] >>
  `n = n DIV 8388608 * 8388608 + n MOD 8388608 /\ n MOD 8388608 < 8388608` by metis_tac[DIVISION, DECIDE ``0 < 8388608n``] >>
  qpat_x_assum `n = _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  `2147483648 = 256 * 8388608n` by simp[] >> pop_assum SUBST1_TAC >>
  irule mod_split >> simp[]
QED

(* ---- Special values, from the magnitude bits ---- *)

Theorem mag_cases:
  (0x7F800000w <+ (x && 0x7FFFFFFFw : word32) <=> fexp x = 255 /\ ffrac x <> 0) /\
  ((x && 0x7FFFFFFFw : word32) = 0x7F800000w <=> fexp x = 255 /\ ffrac x = 0) /\
  ((x && 0x7FFFFFFFw : word32) = 0w <=> fexp x = 0 /\ ffrac x = 0) /\
  ((x && 0x7FFFFFFFw : word32) <+ 0x7F800000w <=> fexp x < 255)
Proof
  `fexp x < 256 /\ ffrac x < 8388608` by (mp_tac (Q.SPEC `x` (GEN_ALL fexp_lt)) >> simp_tac arith_ss []) >>
  rewrite_tac[WORD_LO, GSYM w2n_11, mag_bits, EVAL ``w2n (0x7F800000w : word32)``, EVAL ``w2n (0w : word32)``] >>
  simp_tac arith_ss [] >> rpt (pop_assum mp_tac) >> intLib.ARITH_TAC
QED

Theorem fv_special:
  fexp w = 255 ==> float_value (fp32_to_float w) = if ffrac w = 0 then Infinity else NaN
Proof
  strip_tac >> rewrite_tac[fp32_fields_w, float_value_def, binary_ieeeTheory.float_accfupds, combinTheory.K_THM] >>
  `ffrac w < 8388608` by (mp_tac (Q.SPEC `w` (GEN_ALL fexp_lt)) >> simp_tac arith_ss []) >>
  `(n2w (ffrac w) : 23 word) = 0w <=> ffrac w = 0` by (pop_assum mp_tac >> simp_tac (srw_ss()) []) >>
  asm_rewrite_tac[] >> EVAL_TAC
QED

Theorem nan_bits2:
  fp32_isNan w <=> fexp w = 255 /\ ffrac w <> 0
Proof
  rewrite_tac[fp32_isNan_def, combinTheory.o_THM, float_is_nan_def] >>
  `fexp w < 255 \/ fexp w = 255` by (mp_tac (Q.SPEC `w` (GEN_ALL fexp_lt)) >> simp_tac arith_ss []) >-
    (drule fp32_unpack >> disch_then (fn th => rewrite_tac[th]) >> simp_tac (srw_ss()) [] >> decide_tac) >>
  drule fv_special >> disch_then (fn th => rewrite_tac[th]) >> Cases_on `ffrac w = 0` >> asm_rewrite_tac[] >> simp_tac (srw_ss()) []
QED

Theorem canon_nan:
  float_is_nan f ==> canon32 (float_to_fp32 f) = 0x7FC00000w
Proof
  rewrite_tac[canon32_def, fp32_isNan] >> simp_tac std_ss []
QED

Theorem canon_id:
  ~fp32_isNan r ==> canon32 r = r
Proof
  rw[canon32_def]
QED

Theorem rnd_spec_le:
  rnd_spec q sk e <= 2139095040
Proof
  rewrite_tac[rnd_spec_def, LET_DEF] >> BETA_TAC >> COND_CASES_TAC >> rewrite_tac[MIN_LE, LESS_EQ_REFL, ZERO_LESS_EQ]
QED

Theorem or_sign:
  b < 2 ** 31 ==> (0x80000000w || n2w b : word32) = n2w (2 ** 31 + b) /\ (0w || n2w b : word32) = n2w b
Proof
  strip_tac >> rewrite_tac[WORD_OR_CLAUSES] >>
  `~word_msb (n2w b : word32)` by (simp_tac (srw_ss()) [word_msb_n2w, bitTheory.BIT_def, bitTheory.BITS_THM] >>
      `b DIV 2147483648 = 0` by (irule LESS_DIV_EQ_ZERO >> fs[]) >> asm_rewrite_tac[] >> EVAL_TAC) >>
  `0x80000000w || n2w b = 0x80000000w + (n2w b : word32)` by (pop_assum mp_tac >> BBLAST_TAC) >>
  pop_assum SUBST1_TAC >> rewrite_tac[word_add_n2w] >> EVAL_TAC
QED

Theorem rnd_not_nan:
  b <= 2139095040 ==> ~fp32_isNan (n2w b) /\ ~fp32_isNan (n2w (2 ** 31 + b))
Proof
  rewrite_tac[nan_bits2, fexp_def, ffrac_def] >> strip_tac >> simp_tac (srw_ss()) [] >>
  `b < 4294967296 /\ 2147483648 + b < 4294967296` by decide_tac >> asm_simp_tac std_ss [LESS_MOD] >>
  `b = b DIV 8388608 * 8388608 + b MOD 8388608 /\ b MOD 8388608 < 8388608` by metis_tac[DIVISION, DECIDE ``0 < 8388608n``] >>
  qabbrev_tac `D = b DIV 8388608` >> qabbrev_tac `R = b MOD 8388608` >>
  `D <= 255` by decide_tac >>
  `(2147483648 + b) DIV 8388608 = 256 + D /\ (2147483648 + b) MOD 8388608 = R` by
     (conj_tac >| [irule DIV_UNIQUE >> qexists_tac `R`, irule MOD_UNIQUE >> qexists_tac `256 + D`] >> decide_tac) >>
  `D MOD 256 = D /\ (256 + D) MOD 256 = D` by (conj_tac >| [irule LESS_MOD, irule MOD_UNIQUE >> qexists_tac `1`] >> decide_tac) >>
  asm_rewrite_tac[] >> decide_tac
QED

Theorem zero_not_nan:
  ~fp32_isNan (0x80000000w : word32) /\ ~fp32_isNan (0w : word32)
Proof
  rewrite_tac[nan_bits2, fexp_def, ffrac_def] >> EVAL_TAC
QED

Theorem inf_w:
  float_to_fp32 (float_plus_infinity (:23 # 8)) = 0x7F800000w /\ float_to_fp32 (float_minus_infinity (:23 # 8)) = 0xFF800000w
Proof
  simp[float_plus_infinity_def, float_minus_infinity_def, float_negate_def, float_to_fp32_def] >> EVAL_TAC
QED

Theorem sign_bits:
  ((x ?? y) && 0x80000000w : word32) = (if word_msb x <> word_msb y then 0x80000000w else 0w) /\
  (0x80000000w || 0x7F800000w : word32) = 0xFF800000w /\ (0w || 0x7F800000w : word32) = 0x7F800000w
Proof
  conj_tac >- (Cases_on `word_msb x <=> word_msb y` >> asm_rewrite_tac[] >> pop_assum mp_tac >> BBLAST_TAC) >> EVAL_TAC
QED

Theorem mant_zero:
  mant w = 0 <=> fexp w = 0 /\ ffrac w = 0
Proof
  rw[mant_def]
QED

Theorem val_zero:
  ((if b then -1 else 1) * (&m * (2 pow k / 2 pow 512)) = 0r) <=> m = 0
Proof
  `2 pow k / 2r pow 512 <> 0` by (simp_tac std_ss [real_div, REAL_ENTIRE, POW_NZ, REAL_INV_EQ_0, REAL_ARITH ``2r <> 0``]) >>
  Cases_on `b` >> asm_simp_tac std_ss [REAL_ENTIRE, REAL_ARITH ``-1r <> 0 /\ 1r <> 0``, REAL_OF_NUM_EQ]
QED

Theorem sgnw_eq:
  ((if a then 1w else 0w : word1) = if b then 1w else 0w) <=> (a = b)
Proof
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC
QED

Theorem mant_nz:
  fexp w <> 0 ==> mant w <> 0
Proof
  rw[mant_def]
QED

Theorem fin_or_255:
  fexp w < 255 \/ fexp w = 255
Proof
  mp_tac (Q.SPEC `w` (GEN_ALL fexp_lt)) >> simp_tac arith_ss []
QED

(* ---- Multiplication ---- *)

Definition rnd_w_def:
  rnd_w (sg:word32) (zs:word32) q sk e = let b = rnd_spec q sk e in if b = 0 then zs else sg || n2w b
End

Definition fmul_w_def:
  fmul_w (x:word32) y =
    let ax = x && 0x7FFFFFFFw in let ay = y && 0x7FFFFFFFw in
    if 0x7F800000w <+ ax \/ 0x7F800000w <+ ay then 0x7FC00000w else
    let sg = (x ?? y) && 0x80000000w in
    if ax = 0x7F800000w \/ ay = 0x7F800000w then (if ax = 0w \/ ay = 0w then 0x7FC00000w else sg || 0x7F800000w)
    else if ax = 0w \/ ay = 0w then sg
    else rnd_w sg sg (mant x * mant y) F (eexp x + eexp y + 212)
End

val fv_tac = fn v =>
  (qspec_then v mp_tac (Q.GEN `w` fp32_unpack) >> impl_tac >- first_assum ACCEPT_TAC >> disch_then (fn th => rewrite_tac[th])) ORELSE
  (qspec_then v mp_tac (Q.GEN `w` fv_special) >> impl_tac >- first_assum ACCEPT_TAC >> disch_then (fn th => rewrite_tac[th]));

val absv_tac =
  qabbrev_tac `rx = (if word_msb x then -1 else 1) * (&mant x * (2 pow (eexp x + 362) / 2r pow 512))` >>
  qabbrev_tac `ry = (if word_msb y then -1 else 1) * (&mant y * (2 pow (eexp y + 362) / 2r pow 512))` >>
  `(rx = 0 <=> mant x = 0) /\ (ry = 0 <=> mant y = 0)` by (qunabbrev_tac `rx` >> qunabbrev_tac `ry` >> rewrite_tac[val_zero]);

Theorem mulA:
  (fexp x = 255 /\ ffrac x <> 0) \/ (fexp y = 255 /\ ffrac y <> 0) ==> canon32 (fp32_mul roundTiesToEven x y) = 0x7FC00000w
Proof
  rewrite_tac[fp32_mul_def, float_mul_def] >> strip_tac >>
  `fexp x < 255 \/ fexp x = 255` by rewrite_tac[fin_or_255] >> `fexp y < 255 \/ fexp y = 255` by rewrite_tac[fin_or_255] >>
  TRY (`F` suffices_by rewrite_tac[] >> decide_tac) >>
  fv_tac `x` >> fv_tac `y` >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) []) >>
  irule canon_nan >> rewrite_tac[some_nan_properties]
QED

Theorem mulB:
  ~(fexp x = 255 /\ ffrac x <> 0) /\ ~(fexp y = 255 /\ ffrac y <> 0) /\ ((fexp x = 255 /\ ffrac x = 0) \/ (fexp y = 255 /\ ffrac y = 0)) ==>
  canon32 (fp32_mul roundTiesToEven x y) =
    if mant x = 0 \/ mant y = 0 then 0x7FC00000w else if word_msb x <> word_msb y then 0xFF800000w else 0x7F800000w
Proof
  rewrite_tac[fp32_mul_def, float_mul_def] >> strip_tac >>
  `fexp x < 255 \/ fexp x = 255` by rewrite_tac[fin_or_255] >> `fexp y < 255 \/ fexp y = 255` by rewrite_tac[fin_or_255] >>
  TRY (`F` suffices_by rewrite_tac[] >> decide_tac) >>
  fv_tac `x` >> fv_tac `y` >> absv_tac >> rewrite_tac[fp32_fields_w, binary_ieeeTheory.float_accfupds, combinTheory.K_THM, sgnw_ne] >>
  `fexp x <> 0 ==> mant x <> 0` by rw[mant_def] >> `fexp y <> 0 ==> mant y <> 0` by rw[mant_def] >>
  asm_simp_tac (srw_ss()) [sgnw_eq] >> rw[] >> fs[sgnw_eq] >> TRY (irule canon_nan >> rewrite_tac[some_nan_properties] >> NO_TAC) >>
  rewrite_tac[inf_w] >> EVAL_TAC >> rewrite_tac[float_tests]
QED

Theorem mulC:
  fexp x < 255 /\ fexp y < 255 /\ (mant x = 0 \/ mant y = 0) ==>
  canon32 (fp32_mul roundTiesToEven x y) = if word_msb x <> word_msb y then 0x80000000w else 0w
Proof
  rewrite_tac[fp32_mul_def, float_mul_def] >> strip_tac >> fv_tac `x` >> fv_tac `y` >> absv_tac >>
  rewrite_tac[fp32_fields_w, binary_ieeeTheory.float_accfupds, combinTheory.K_THM, sgnw_ne] >>
  `rx * ry = 0` by (rewrite_tac[REAL_ENTIRE] >> metis_tac[]) >>
  simp_tac (srw_ss()) [round_snd] >> pop_assum (fn th => rewrite_tac[th]) >>
  `2 * abs 0r <= ulp (:23 # 8)` by simp_tac (srw_ss()) [ulp_positive] >>
  Cases_on `word_msb x <=> word_msb y` >> asm_rewrite_tac[] >>
  FIRST (map (fn t => drule t >> disch_then (fn th => rewrite_tac[th, zero_bits]) >> irule canon_id >> rewrite_tac[zero_not_nan])
           [round_roundTiesToEven_is_plus_zero, round_roundTiesToEven_is_minus_zero])
QED

Theorem rnd_w_ok:
  rnd_w (if s then 0x80000000w else 0w) (if s then 0x80000000w else 0w) q sk e =
  let b = rnd_spec q sk e in if b = 0 then (if s then 0x80000000w else 0w) else n2w (if s then 2 ** 31 + b else b)
Proof
  rewrite_tac[rnd_w_def] >> simp_tac std_ss [LET_THM] >>
  `rnd_spec q sk e < 2 ** 31` by (mp_tac rnd_spec_le >> simp_tac arith_ss []) >>
  drule or_sign >> rewrite_tac[EVAL ``2n ** 31``] >> strip_tac >>
  Cases_on `rnd_spec q sk e = 0` >> asm_rewrite_tac[] >> Cases_on `s` >> asm_rewrite_tac[]
QED

Theorem rnd_w_not_nan:
  ~fp32_isNan (rnd_w (if s then 0x80000000w else 0w) (if s then 0x80000000w else 0w) q sk e)
Proof
  rewrite_tac[rnd_w_ok] >> simp_tac std_ss [LET_THM] >> rw[zero_not_nan] >>
  mp_tac (MATCH_MP rnd_not_nan rnd_spec_le) >> rewrite_tac[EVAL ``2n ** 31``] >> metis_tac[ADD_COMM]
QED

Theorem mulD:
  fexp x < 255 /\ fexp y < 255 /\ mant x <> 0 /\ mant y <> 0 ==>
  canon32 (fp32_mul roundTiesToEven x y) =
    let sg = (if word_msb x <> word_msb y then 0x80000000w else 0w) in rnd_w sg sg (mant x * mant y) F (eexp x + eexp y + 212)
Proof
  strip_tac >> simp_tac std_ss [LET_THM] >> irule EQ_TRANS >>
  qexists_tac `canon32 (rnd_w (if word_msb x <> word_msb y then 0x80000000w else 0w) (if word_msb x <> word_msb y then 0x80000000w else 0w)
     (mant x * mant y) F (eexp x + eexp y + 212))` >>
  reverse conj_tac >- (irule canon_id >> rewrite_tac[rnd_w_not_nan]) >>
  AP_TERM_TAC >> rewrite_tac[rnd_w_ok] >> mp_tac fmul_math >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => rewrite_tac[th]) >> simp_tac std_ss [LET_THM]
QED

Theorem fmul_w_correct:
  fmul_w x y = canon32 (fp32_mul roundTiesToEven x y)
Proof
  rewrite_tac[fmul_w_def] >> simp_tac std_ss [LET_THM] >> rewrite_tac[mag_cases, cj 1 sign_bits] >>
  Cases_on `fexp x = 255 /\ ffrac x <> 0 \/ fexp y = 255 /\ ffrac y <> 0` >- (asm_rewrite_tac[] >> metis_tac[mulA]) >>
  asm_rewrite_tac[] >> pop_assum (strip_assume_tac o REWRITE_RULE [cj 2 (SPEC_ALL DE_MORGAN_THM)]) >>
  Cases_on `fexp x = 255 /\ ffrac x = 0 \/ fexp y = 255 /\ ffrac y = 0` >-
    (asm_rewrite_tac[] >> mp_tac mulB >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[]) >>
     disch_then (fn th => rewrite_tac[th, mant_zero]) >> Cases_on `word_msb x <=> word_msb y` >> asm_rewrite_tac[sign_bits]) >>
  asm_rewrite_tac[] >> `fexp x < 255 /\ fexp y < 255` by metis_tac[fin_or_255] >>
  Cases_on `fexp x = 0 /\ ffrac x = 0 \/ fexp y = 0 /\ ffrac y = 0` >- (asm_rewrite_tac[] >> metis_tac[mulC, mant_zero]) >>
  asm_rewrite_tac[] >> `mant x <> 0 /\ mant y <> 0` by fs[mant_zero] >>
  mp_tac mulD >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => rewrite_tac[th]) >> simp_tac std_ss [LET_THM]
QED

(* ---- Division ---- *)

Theorem div_val:
  ma = mx * 2 ** ta /\ ka + ta = ex + 64 /\ mb = my * 2 ** tb /\ kb + tb = ey + 64 /\
  ma * 2 ** 39 = qd * mb + rm /\ 0 < mb /\ E + kb = ka + 473 ==>
  (&mx * (2 pow (ex + 362) / 2 pow 512)) / (&my * (2 pow (ey + 362) / 2 pow 512)) =
  (&qd + &rm / &mb) * (2 pow E / 2r pow 512)
Proof
  strip_tac >>
  `&ma * 2 pow (ka + 362) = &mx * 2 pow (ex + 362) * 2r pow 64 /\ &mb * 2 pow (kb + 362) = &my * 2 pow (ey + 362) * 2r pow 64` by
     (qpat_x_assum `ma = _` SUBST1_TAC >> qpat_x_assum `mb = _` SUBST1_TAC >>
      rewrite_tac[GSYM REAL_OF_NUM_MUL, REAL_OF_NUM_POW, GSYM REAL_MUL_ASSOC, GSYM REAL_POW_ADD] >>
      rewrite_tac[REAL_OF_NUM_MUL, REAL_OF_NUM_EQ, GSYM EXP_ADD] >> conj_tac >> AP_TERM_TAC >> AP_TERM_TAC >> decide_tac) >>
  `&ma * 2 pow 39 = &qd * &mb + &rm : real` by (rewrite_tac[REAL_OF_NUM_POW, REAL_OF_NUM_MUL, REAL_OF_NUM_ADD] >> asm_rewrite_tac[]) >>
  `2 pow ka * 2 pow 512 = 2 pow E * 2 pow kb * 2r pow 39` by (rewrite_tac[GSYM REAL_POW_ADD] >> AP_TERM_TAC >> decide_tac) >>
  `&mb <> 0 : real /\ 2 pow 512 <> 0 : real /\ 2 pow 64 <> 0 : real /\ 2 pow 39 <> 0 : real /\ 2 pow kb <> 0 : real /\
   2 pow 362 <> 0 : real` by (simp_tac std_ss [POW_NZ, REAL_ARITH ``2r <> 0``, REAL_OF_NUM_EQ] >> decide_tac) >>
  `&my <> 0 : real` by (strip_tac >> qpat_x_assum `0 < mb` mp_tac >> qpat_x_assum `mb = _` SUBST1_TAC >> fs[]) >>
  rpt (qpat_x_assum `_ = _ : num` kall_tac) >> qpat_x_assum `0 < mb` kall_tac >> rewrite_tac[REAL_POW_ADD] >>
  RULE_ASSUM_TAC (REWRITE_RULE [REAL_POW_ADD]) >>
  qabbrev_tac `pP = 2r pow ex` >> qabbrev_tac `pQ = 2r pow ey` >> qabbrev_tac `kA = 2r pow ka` >> qabbrev_tac `kB = 2r pow kb` >>
  qabbrev_tac `cC = 2r pow 362` >> qabbrev_tac `dD = 2r pow 512` >> qabbrev_tac `sS = 2r pow 64` >> qabbrev_tac `tT = 2r pow 39` >>
  qabbrev_tac `gG = 2r pow E` >> rpt (qpat_x_assum `Abbrev _` kall_tac) >>
  rpt (pop_assum mp_tac) >> RealField.REAL_FIELD_TAC
QED

Definition nsh_def:
  nsh m = 23 - LOG2 m
End

Theorem nsh_ok:
  0 < m /\ m < 2 ** 24 ==> 2 ** 23 <= m * 2 ** nsh m /\ m * 2 ** nsh m < 2 ** 24 /\ nsh m <= 23
Proof
  strip_tac >> rewrite_tac[nsh_def] >>
  `2 ** LOG2 m <= m /\ m < 2 ** SUC (LOG2 m)` by (rewrite_tac[bitTheory.LOG2_def] >> metis_tac[logrootTheory.LOG2_PROPERTY]) >>
  qabbrev_tac `L = LOG2 m` >>
  `L < 24` by (`2n ** L < 2 ** 24` by metis_tac[LESS_EQ_LESS_TRANS] >> fs[EXP_BASE_LT_MONO]) >>
  `2n ** 23 = 2 ** L * 2 ** (23 - L) /\ 2n ** 24 = 2 ** SUC L * 2 ** (23 - L)` by
     (rewrite_tac[GSYM EXP_ADD] >> conj_tac >> AP_TERM_TAC >> decide_tac) >>
  asm_rewrite_tac[] >> `0 < 2n ** (23 - L)` by simp[] >>
  rpt conj_tac >> TRY decide_tac >> simp_tac arith_ss [LE_MULT_RCANCEL, LT_MULT_RCANCEL] >> asm_rewrite_tac[]
QED

Theorem sgn_div:
  b <> 0 ==> ((if s then -1 else 1r) * a) / ((if t then -1 else 1) * b) = (if s <> t then -1 else 1) * (a / b)
Proof
  strip_tac >> Cases_on `s` >> Cases_on `t` >> simp[real_div, REAL_INV_NEG, REAL_NEG_LMUL, REAL_NEG_RMUL] >> REAL_ARITH_TAC
QED

Definition div_parts_def:
  div_parts mx ex my ey =
    let ma0 = mx * 2 ** nsh mx in let ka0 = ex + 64 - nsh mx in
    let mb = my * 2 ** nsh my in let kb = ey + 64 - nsh my in
    let ma = (if ma0 < mb then 2 * ma0 else ma0) in let ka = (if ma0 < mb then ka0 - 1 else ka0) in
    let n = ma * 2 ** 39 in (n DIV mb, n MOD mb <> 0, ka + 473 - kb)
End

(* Developed in the proof manager and replayed. *)
val _ = g `0 < mx /\ mx < 2 ** 24 /\ 0 < my /\ my < 2 ** 24 /\ 1 <= ex /\ ex <= 254 /\ 1 <= ey /\ ey <= 254 ==>
  ?q sk e rm mb. div_parts mx ex my ey = (q, sk, e) /\
    (&mx * (2 pow (ex + 362) / 2 pow 512)) / (&my * (2 pow (ey + 362) / 2 pow 512)) = (&q + &rm / &mb) * (2 pow e / 2r pow 512) /\
    0 < q /\ q < 2 ** 63 /\ (sk ==> 2 ** 25 <= q) /\ 62 <= e /\ rm < mb /\ 0 < mb /\ (sk <=> rm <> 0)`;
val _ = e (strip_tac >> rewrite_tac[div_parts_def] >> simp_tac std_ss [LET_THM]);
val _ = e (qspec_then `mx` mp_tac (Q.GEN `m` nsh_ok) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qspec_then `my` mp_tac (Q.GEN `m` nsh_ok) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac);
val _ = e (RULE_ASSUM_TAC (REWRITE_RULE [EVAL ``2n ** 23``, EVAL ``2n ** 24``]) >> qabbrev_tac `ma0 = mx * 2 ** nsh mx` >> qabbrev_tac `mb = my * 2 ** nsh my` >> `0 < mb` by decide_tac);
val _ = e (sg `?ma ta ka. ma = mx * 2 ** ta /\ ka + ta = ex + 64 /\ mb <= ma /\ ma < 2 * mb /\ 41 <= ka /\
      (if ma0 < mb then 2 * ma0 else ma0) = ma /\ (if ma0 < mb then ex + 64 - nsh mx - 1 else ex + 64 - nsh mx) = ka`);
val _ = e (Cases_on `ma0 < mb` >| [MAP_EVERY qexists_tac [`2 * ma0`, `nsh mx + 1`, `ex + 64 - nsh mx - 1`],
                              MAP_EVERY qexists_tac [`ma0`, `nsh mx`, `ex + 64 - nsh mx`]] >>
      asm_rewrite_tac[] >> RULE_ASSUM_TAC (REWRITE_RULE [EVAL ``2n ** 23``, EVAL ``2n ** 24``]) >>
      rpt conj_tac >> TRY decide_tac >> fs[markerTheory.Abbrev_def, EXP_ADD]);
val _ = e (pop_assum strip_assume_tac >> qpat_x_assum `(if _ then 2 * _ else _) = _` (fn th => rewrite_tac[th]) >>
   qpat_x_assum `(if _ then _ - 1 else _) = _` (fn th => rewrite_tac[th]) >>
   qexists_tac `ma * 549755813888 MOD mb` >> qexists_tac `mb` >> rewrite_tac[]);
val _ = e (`549755813888 <= ma * 549755813888 DIV mb /\ ma * 549755813888 DIV mb < 1099511627776` by
     (qpat_assum `0 < mb` (fn th => rewrite_tac[MATCH_MP X_LE_DIV th, MATCH_MP DIV_LT_X th]) >> decide_tac) >>
   `ma * 549755813888 = (ma * 549755813888 DIV mb) * mb + ma * 549755813888 MOD mb /\ ma * 549755813888 MOD mb < mb` by
     metis_tac[DIVISION] >>
   rpt conj_tac >> TRY decide_tac);
val _ = e (mp_tac (REWRITE_RULE [EVAL ``2n ** 39``] (Q.INST [`qd` |-> `ma * 549755813888 DIV mb`, `rm` |-> `ma * 549755813888 MOD mb`,
     `tb` |-> `nsh my`, `kb` |-> `ey + 64 - nsh my`, `E` |-> `ka + 473 - (ey + 64 - nsh my)`] div_val)) >>
   impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac >> TRY (qunabbrev_tac `mb` >> rewrite_tac[]) >>
                qpat_x_assum `ma * _ = _ * mb + _` (fn th => rewrite_tac[Once MULT_COMM] >> ACCEPT_TAC th)) >>
   rewrite_tac[]);

val div_parts_ok = save_thm ("div_parts_ok", top_thm ());
val _ = drop ();

Definition fdiv_w_def:
  fdiv_w (x:word32) y =
    let ax = x && 0x7FFFFFFFw in let ay = y && 0x7FFFFFFFw in
    if 0x7F800000w <+ ax \/ 0x7F800000w <+ ay then 0x7FC00000w else
    let sg = (x ?? y) && 0x80000000w in
    if ax = 0x7F800000w then (if ay = 0x7F800000w then 0x7FC00000w else sg || 0x7F800000w)
    else if ay = 0x7F800000w then sg
    else if ay = 0w then (if ax = 0w then 0x7FC00000w else sg || 0x7F800000w)
    else if ax = 0w then sg
    else let (q, sk, e) = div_parts (mant x) (eexp x) (mant y) (eexp y) in rnd_w sg sg q sk e
End

val div_tac =
  rewrite_tac[fp32_div_def, float_div_def] >> strip_tac >>
  `fexp x < 255 \/ fexp x = 255` by rewrite_tac[fin_or_255] >> `fexp y < 255 \/ fexp y = 255` by rewrite_tac[fin_or_255] >>
  TRY (`F` suffices_by rewrite_tac[] >> decide_tac) >>
  fv_tac `x` >> fv_tac `y` >> absv_tac >> rewrite_tac[fp32_fields_w, binary_ieeeTheory.float_accfupds, combinTheory.K_THM, sgnw_ne] >>
  assume_tac (Q.SPEC `x` (GEN_ALL mant_nz)) >> assume_tac (Q.SPEC `y` (GEN_ALL mant_nz)) >>
  asm_simp_tac (srw_ss()) [sgnw_eq] >> rw[] >> fs[sgnw_eq] >> TRY (irule canon_nan >> rewrite_tac[some_nan_properties] >> NO_TAC) >>
  rewrite_tac[inf_w, zero_bits] >> EVAL_TAC >> rewrite_tac[float_tests];

Theorem divA:
  (fexp x = 255 /\ ffrac x <> 0) \/ (fexp y = 255 /\ ffrac y <> 0) ==> canon32 (fp32_div roundTiesToEven x y) = 0x7FC00000w
Proof
  div_tac
QED

Theorem divB:
  ~(fexp x = 255 /\ ffrac x <> 0) /\ ~(fexp y = 255 /\ ffrac y <> 0) /\ fexp x = 255 ==>
  canon32 (fp32_div roundTiesToEven x y) =
    if fexp y = 255 then 0x7FC00000w else if word_msb x <> word_msb y then 0xFF800000w else 0x7F800000w
Proof
  div_tac
QED

Theorem divC:
  ~(fexp y = 255 /\ ffrac y <> 0) /\ fexp x < 255 /\ fexp y = 255 ==>
  canon32 (fp32_div roundTiesToEven x y) = if word_msb x <> word_msb y then 0x80000000w else 0w
Proof
  div_tac
QED

Theorem divE:
  fexp x < 255 /\ fexp y < 255 /\ mant y = 0 ==>
  canon32 (fp32_div roundTiesToEven x y) =
    if mant x = 0 then 0x7FC00000w else if word_msb x <> word_msb y then 0xFF800000w else 0x7F800000w
Proof
  div_tac
QED

Theorem divF:
  fexp x < 255 /\ fexp y < 255 /\ mant y <> 0 /\ mant x = 0 ==>
  canon32 (fp32_div roundTiesToEven x y) = if word_msb x <> word_msb y then 0x80000000w else 0w
Proof
  rewrite_tac[fp32_div_def, float_div_def] >> strip_tac >> fv_tac `x` >> fv_tac `y` >> absv_tac >>
  rewrite_tac[fp32_fields_w, binary_ieeeTheory.float_accfupds, combinTheory.K_THM, sgnw_ne] >>
  `rx / ry = 0` by (`rx = 0` by metis_tac[] >> asm_rewrite_tac[real_div, REAL_MUL_LZERO]) >>
  asm_simp_tac (srw_ss()) [round_snd] >> pop_assum (fn th => rewrite_tac[th]) >>
  `2 * abs 0r <= ulp (:23 # 8)` by simp_tac (srw_ss()) [ulp_positive] >>
  Cases_on `word_msb x <=> word_msb y` >> asm_rewrite_tac[] >>
  FIRST (map (fn t => drule t >> disch_then (fn th => rewrite_tac[th, zero_bits]) >> irule canon_id >> rewrite_tac[zero_not_nan])
           [round_roundTiesToEven_is_plus_zero, round_roundTiesToEven_is_minus_zero])
QED

Theorem eexp_range:
  fexp w < 255 ==> 1 <= eexp w /\ eexp w <= 254
Proof
  rw[eexp_def]
QED

Theorem divD:
  fexp x < 255 /\ fexp y < 255 /\ mant x <> 0 /\ mant y <> 0 ==>
  canon32 (fp32_div roundTiesToEven x y) =
    let sg = (if word_msb x <> word_msb y then 0x80000000w else 0w) in
    let (q, sk, e) = div_parts (mant x) (eexp x) (mant y) (eexp y) in rnd_w sg sg q sk e
Proof
  strip_tac >>
  mp_tac (Q.INST [`mx` |-> `mant x`, `ex` |-> `eexp x`, `my` |-> `mant y`, `ey` |-> `eexp y`] div_parts_ok) >>
  impl_tac >- (rewrite_tac[mant_lt] >> metis_tac[eexp_range, NOT_ZERO_LT_ZERO]) >> strip_tac >>
  qpat_x_assum `div_parts _ _ _ _ = _` (fn th => rewrite_tac[th]) >> simp_tac std_ss [LET_THM] >> irule EQ_TRANS >>
  qexists_tac `canon32 (rnd_w (if word_msb x <> word_msb y then 0x80000000w else 0w) (if word_msb x <> word_msb y then 0x80000000w else 0w) q sk e)` >>
  reverse conj_tac >- (irule canon_id >> rewrite_tac[rnd_w_not_nan]) >> AP_TERM_TAC >> rewrite_tac[rnd_w_ok] >>
  rewrite_tac[fp32_div_def, float_div_def] >> fv_tac `x` >> fv_tac `y` >> absv_tac >>
  rewrite_tac[fp32_fields_w, binary_ieeeTheory.float_accfupds, combinTheory.K_THM, sgnw_ne] >>
  `ry <> 0` by metis_tac[] >> asm_simp_tac (srw_ss()) [round_snd] >>
  `rx / ry = (if word_msb x <> word_msb y then -1 else 1) * ((&q + &rm / &mb) * (2 pow e / 2r pow 512))` by
     (qunabbrev_tac `rx` >> qunabbrev_tac `ry` >> `&mant y * (2 pow (eexp y + 362) / 2r pow 512) <> 0` by metis_tac[val_zero, REAL_MUL_LID] >>
      drule sgn_div >> disch_then (fn th => rewrite_tac[th]) >> asm_rewrite_tac[]) >>
  pop_assum (fn th => rewrite_tac[th]) >>
  qspecl_then [`q`, `sk`, `e`, `&rm / &mb`, `word_msb x <> word_msb y`, `word_msb x <> word_msb y`]
     mp_tac (Q.GENL [`q`, `sk`, `e`, `d`, `s`, `toneg`] rnd_spec_round) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     `0 < &mb : real` by simp[] >> simp[REAL_LE_DIV, REAL_LT_LDIV_EQ, real_div, REAL_ENTIRE, REAL_INV_EQ_0] >> fs[]) >>
  disch_then (fn th => rewrite_tac[th]) >> rw[zero_bits, float_to_fp32_fp32_to_float] >> EVAL_TAC
QED

Theorem fdiv_w_correct:
  fdiv_w x y = canon32 (fp32_div roundTiesToEven x y)
Proof
  rewrite_tac[fdiv_w_def] >> simp_tac std_ss [LET_THM] >> rewrite_tac[mag_cases, cj 1 sign_bits] >>
  Cases_on `fexp x = 255 /\ ffrac x <> 0 \/ fexp y = 255 /\ ffrac y <> 0` >- (asm_rewrite_tac[] >> metis_tac[divA]) >>
  asm_rewrite_tac[] >> pop_assum (strip_assume_tac o REWRITE_RULE [cj 2 (SPEC_ALL DE_MORGAN_THM)]) >>
  Cases_on `fexp x = 255 /\ ffrac x = 0` >-
    (asm_rewrite_tac[] >> mp_tac divB >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[]) >>
     disch_then (fn th => rewrite_tac[th]) >> `fexp y = 255 /\ ffrac y = 0 <=> fexp y = 255` by metis_tac[] >>
     pop_assum (fn th => rewrite_tac[th]) >> Cases_on `word_msb x <=> word_msb y` >> asm_rewrite_tac[sign_bits]) >>
  asm_rewrite_tac[] >> `fexp x < 255` by metis_tac[fin_or_255] >>
  Cases_on `fexp y = 255 /\ ffrac y = 0` >- (asm_rewrite_tac[] >> irule (GSYM divC) >> fs[]) >>
  asm_rewrite_tac[] >> `fexp y < 255` by metis_tac[fin_or_255] >>
  Cases_on `fexp y = 0 /\ ffrac y = 0` >-
    (asm_rewrite_tac[] >> mp_tac divE >> impl_tac >- fs[mant_zero] >> disch_then (fn th => rewrite_tac[th, mant_zero]) >>
     Cases_on `word_msb x <=> word_msb y` >> asm_rewrite_tac[sign_bits]) >>
  asm_rewrite_tac[] >>
  Cases_on `fexp x = 0 /\ ffrac x = 0` >- (asm_rewrite_tac[] >> irule (GSYM divF) >> fs[mant_zero]) >>
  asm_rewrite_tac[] >> `mant x <> 0 /\ mant y <> 0` by fs[mant_zero] >>
  mp_tac divD >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => rewrite_tac[th]) >> simp_tac std_ss [LET_THM]
QED

(* ---- Addition ---- *)

Theorem mag_le:
  ~((x && 0x7FFFFFFFw : word32) <+ (y && 0x7FFFFFFFw)) <=> fexp y * 2 ** 23 + ffrac y <= fexp x * 2 ** 23 + ffrac x
Proof
  rewrite_tac[WORD_LO, mag_bits, NOT_LESS]
QED

Theorem two_le_exp[local]:
  1 <= d ==> 2n <= 2 ** d /\ (m:num) * 2 <= m * 2 ** d
Proof
  strip_tac >> `2n ** 1 <= 2 ** d` by simp[] >> fs[LE_MULT_LCANCEL]
QED

Theorem mag_order:
  fexp x < 255 /\ fexp y < 255 /\ fexp y * 2 ** 23 + ffrac y <= fexp x * 2 ** 23 + ffrac x ==>
  eexp y <= eexp x /\ mant y <= mant x * 2 ** (eexp x - eexp y)
Proof
  strip_tac >> `ffrac x < 8388608 /\ ffrac y < 8388608` by (mp_tac (Q.SPEC `x` (GEN_ALL fexp_lt)) >>
     mp_tac (Q.SPEC `y` (GEN_ALL fexp_lt)) >> simp_tac arith_ss []) >>
  RULE_ASSUM_TAC (REWRITE_RULE [EVAL ``2n ** 23``]) >>
  `fexp y <= fexp x` by decide_tac >>
  rewrite_tac[eexp_def, mant_def, EVAL ``2n ** 23``] >> Cases_on `fexp y = fexp x` >-
    (`ffrac y <= ffrac x` by decide_tac >> asm_rewrite_tac[SUB_EQUAL_0, EXP, MULT_RIGHT_1] >> Cases_on `fexp x = 0` >> asm_rewrite_tac[LESS_EQ_REFL] >> decide_tac) >>
  `fexp y < fexp x /\ fexp x <> 0` by decide_tac >> asm_rewrite_tac[] >> Cases_on `fexp y = 0` >> asm_rewrite_tac[] >-
    (conj_tac >- decide_tac >>
     `(8388608 + ffrac x) * 1 <= (8388608 + ffrac x) * 2 ** (fexp x - 1)` by (rewrite_tac[LE_MULT_LCANCEL] >> simp_tac arith_ss []) >>
     pop_assum mp_tac >> qabbrev_tac `P = (8388608 + ffrac x) * 2 ** (fexp x - 1)` >> decide_tac) >>
  `1 <= fexp x - fexp y` by decide_tac >> drule two_le_exp >> disch_then (qspec_then `8388608 + ffrac x` strip_assume_tac) >>
  pop_assum mp_tac >> qabbrev_tac `P = (8388608 + ffrac x) * 2 ** (fexp x - fexp y)` >> decide_tac
QED

Definition add_parts_def:
  add_parts ma ea mb eb diff =
    let aa = ma * 2 ** 38 in let bb = mb * 2 ** 38 in let dd = ea - eb in
    let bs = (if dd < 64 then bb DIV 2 ** dd else 0) in
    let sk = (if dd < 64 then bb MOD 2 ** dd <> 0 else bb <> 0) in
    ((if diff then aa - bs - (if sk then 1 else 0) else aa + bs), sk)
End

(* Shifting bb right by dd: the bits kept, and a remainder below 1 that is not 0 just when a bit was lost. *)
Theorem shift_split:
  bb < 2 ** 62 ==>
  ?bs dl. bs = (if dd < 64 then bb DIV 2 ** dd else 0) /\ &bb / 2 pow dd = &bs + dl /\ 0 <= dl /\ dl < 1 /\
          ((if dd < 64 then bb MOD 2 ** dd <> 0 else bb <> 0) <=> dl <> 0) /\ bs * 2 ** dd <= bb
Proof
  strip_tac >> `0 < 2n ** dd /\ 0 < 2r pow dd` by simp[] >> Cases_on `dd < 64` >> asm_rewrite_tac[] >| [
    qexists_tac `bb DIV 2 ** dd` >> qexists_tac `&(bb MOD 2 ** dd) / 2 pow dd` >> rewrite_tac[] >>
    `bb = bb DIV 2 ** dd * 2 ** dd + bb MOD 2 ** dd /\ bb MOD 2 ** dd < 2 ** dd` by metis_tac[DIVISION] >>
    rpt conj_tac >| [
      qpat_x_assum `bb = _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
      rewrite_tac[GSYM REAL_ADD, GSYM REAL_MUL, REAL_OF_NUM_POW, real_div, REAL_ADD_RDISTRIB] >>
      `2r pow dd <> 0` by simp[] >> simp[REAL_MUL_RINV, GSYM REAL_MUL_ASSOC],
      simp[REAL_LE_DIV],
      simp[REAL_LT_LDIV_EQ, REAL_OF_NUM_POW],
      simp[REAL_DIV_ZERO, real_div, REAL_ENTIRE, REAL_INV_EQ_0, REAL_OF_NUM_EQ],
      qpat_x_assum `bb = _` (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >> decide_tac],
    qexists_tac `0` >> qexists_tac `&bb / 2 pow dd` >> rewrite_tac[REAL_ADD_LID, MULT_CLAUSES, ZERO_LESS_EQ] >>
    `2n ** 62 < 2 ** dd` by simp[] >>
    rpt conj_tac >| [simp[REAL_LE_DIV], simp[REAL_LT_LDIV_EQ, REAL_OF_NUM_POW] >> decide_tac,
                     simp[real_div, REAL_ENTIRE, REAL_INV_EQ_0, REAL_OF_NUM_EQ]]]
QED

Theorem field3:
  (p:real) <> 0 /\ d <> 0 ==> m * (a * (b * c) / d) = m * a / p * (b * c * p / d)
Proof
  RealField.REAL_FIELD_TAC
QED

(* Developed in the proof manager and replayed. *)
val _ = g `ma < 2 ** 24 /\ mb < 2 ** 24 /\ eb <= ea /\ mb <= ma * 2 ** (ea - eb) /\ (39 <= ea - eb ==> 2 ** 23 <= ma) /\
  add_parts ma ea mb eb diff = (q, sk) ==>
  ?d. 0 <= d /\ d < 1 /\ (sk <=> d <> 0) /\ q < 2 ** 63 /\ (sk ==> 2 ** 25 <= q) /\
      &ma * (2 pow (ea + 362) / 2 pow 512) + (if diff then -1 else 1) * (&mb * (2 pow (eb + 362) / 2 pow 512)) =
      (&q + d) * (2 pow (ea + 324) / 2r pow 512)`;
val _ = e (strip_tac >> qpat_x_assum `add_parts _ _ _ _ _ = _` mp_tac >> rewrite_tac[add_parts_def, LET_DEF] >> BETA_TAC >>
   qabbrev_tac `dd = ea - eb` >> qabbrev_tac `bb = mb * 2 ** 38` >> qabbrev_tac `aa = ma * 2 ** 38` >>
   `bb < 2 ** 62 /\ aa < 2 ** 62` by (qunabbrev_tac `bb` >> qunabbrev_tac `aa` >> rpt (qpat_x_assum `_ < 2 ** 24` mp_tac) >> simp_tac arith_ss []) >>
   qspec_then `dd` mp_tac (Q.GEN `dd` (UNDISCH shift_split)) >> strip_tac >>
   qpat_x_assum `bs = _` (fn th => rewrite_tac[GSYM th] >> assume_tac th) >>
   qabbrev_tac `skc = if dd < 64 then bb MOD 2 ** dd <> 0 else bb <> 0` >>
   rewrite_tac[pairTheory.PAIR_EQ] >> strip_tac >> qpat_x_assum `skc <=> sk` (SUBST_ALL_TAC o SYM));
val _ = e (qabbrev_tac `gG = 2 pow (ea + 324) / 2r pow 512` >>
   `&ma * (2 pow (ea + 362) / 2 pow 512) = &aa * gG` by
      (qunabbrev_tac `aa` >> qunabbrev_tac `gG` >> `ea + 362 = 38 + (ea + 324)` by decide_tac >> pop_assum SUBST1_TAC >>
       rewrite_tac[REAL_POW_ADD, GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW, real_div, REAL_MUL_ASSOC]) >>
   sg `&mb * (2 pow (eb + 362) / 2 pow 512) = &bb / 2 pow dd * gG`);
val _ = e (
      qunabbrev_tac `bb` >> qunabbrev_tac `gG` >> `ea + 324 = (eb + 324) + dd /\ eb + 362 = 38 + (eb + 324)` by (qunabbrev_tac `dd` >> decide_tac) >>
       qpat_x_assum `ea + 324 = _` (fn th => rewrite_tac[th]) >> qpat_x_assum `eb + 362 = _` (fn th => rewrite_tac[th]) >>
       rewrite_tac[REAL_POW_ADD, GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW] >> irule field3 >> simp[]);
val _ = e (rpt (qpat_x_assum `&_ * (2 pow _ / _) = _` (fn th => rewrite_tac[th])) >> qpat_x_assum `&bb / _ = _` (fn th => rewrite_tac[th] >> assume_tac th));
val _ = e (sg `skc ==> 39 <= dd`);
val _ = e (strip_tac >> CCONTR_TAC >> `dd <= 38 /\ dd < 64` by decide_tac >>
   qpat_x_assum `skc` mp_tac >> qunabbrev_tac `skc` >> qpat_assum `dd < 64` (fn th => rewrite_tac[th]) >>
   `bb = (mb * 2 ** (38 - dd)) * 2 ** dd` by (qunabbrev_tac `bb` >> rewrite_tac[GSYM MULT_ASSOC, GSYM EXP_ADD] >> AP_TERM_TAC >> AP_TERM_TAC >> decide_tac) >>
   pop_assum SUBST1_TAC >> simp[MOD_EQ_0]);
val _ = e (sg `bb <= aa * 2 ** dd`);
val _ = e (qunabbrev_tac `bb` >> qunabbrev_tac `aa` >>
      `ma * 2 ** 38 * 2 ** dd = (ma * 2 ** dd) * 2 ** 38` by simp_tac arith_ss []);
val _ = e (pop_assum SUBST1_TAC >> irule LESS_MONO_MULT >> first_assum ACCEPT_TAC);
val _ = e (`bs <= aa` by (`bs * 2 ** dd <= aa * 2 ** dd` suffices_by rewrite_tac[LE_MULT_RCANCEL, EXP_EQ_0, DECIDE ``2n <> 0``] >> decide_tac));
val _ = e (sg `skc ==> 2 ** 61 <= aa /\ bs < 2 ** 23`);
val _ = e (strip_tac >> `39 <= dd` by res_tac >> `2 ** 23 <= ma` by res_tac);
val _ = e (conj_tac >- (qunabbrev_tac `aa` >> `2n ** 61 = 2 ** 23 * 2 ** 38` by EVAL_TAC >> pop_assum SUBST1_TAC >>
                irule LESS_MONO_MULT >> first_assum ACCEPT_TAC));
val _ = e (`bs * 2 ** 39 <= bs * 2 ** dd` by (rewrite_tac[LE_MULT_LCANCEL] >> disj2_tac >> rewrite_tac[MATCH_MP EXP_BASE_LE_MONO (DECIDE ``1n < 2``)] >> first_assum ACCEPT_TAC));
val _ = e (`bs * 2 ** 39 < 2 ** 62` by decide_tac >> pop_assum mp_tac >> rewrite_tac[EVAL ``2n ** 39``, EVAL ``2n ** 62``, EVAL ``2n ** 23``] >> decide_tac);
val _ = e (`&bs + dl <= &aa` by (qpat_x_assum `&bb / _ = _` (SUBST1_TAC o SYM) >> `0 < 2r pow dd` by simp_tac std_ss [REAL_POW_LT, REAL_ARITH ``0r < 2``] >>
      pop_assum (fn th => rewrite_tac[MATCH_MP REAL_LE_LDIV_EQ th]) >> rewrite_tac[REAL_OF_NUM_POW, REAL_OF_NUM_MUL, REAL_OF_NUM_LE] >>
      first_assum ACCEPT_TAC));
val _ = e (qpat_x_assum `_ = q` (SUBST_ALL_TAC o SYM) >> Cases_on `diff` >> rewrite_tac[]);
val _ = e (Cases_on `skc` >> rewrite_tac[]);
val _ = e (`dl <> 0` by metis_tac[] >> `&bs < (&aa:real)` by (qpat_x_assum `&bs + dl <= _` mp_tac >> qpat_x_assum `0 <= dl` mp_tac >> pop_assum mp_tac >> REAL_ARITH_TAC) >>
     `bs + 1 <= aa` by (pop_assum mp_tac >> rewrite_tac[REAL_OF_NUM_LT] >> decide_tac));
val _ = e (`&(aa - bs - 1) = &aa - &bs - 1r` by (`aa = (aa - bs - 1) + bs + 1` by decide_tac >>
          pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >> rewrite_tac[GSYM REAL_ADD] >> REAL_ARITH_TAC));
val _ = e (`2 ** 61 <= aa /\ bs < 2 ** 23` by metis_tac[] >> qexists_tac `1 - dl`);
val _ = e (rpt conj_tac >| [
     qpat_x_assum `dl < 1` mp_tac >> REAL_ARITH_TAC,
     qpat_x_assum `dl <> 0` mp_tac >> qpat_x_assum `0 <= dl` mp_tac >> REAL_ARITH_TAC,
     qpat_x_assum `dl < 1` mp_tac >> REAL_ARITH_TAC,
     qpat_x_assum `aa < _` mp_tac >> rewrite_tac[EVAL ``2n ** 62``, EVAL ``2n ** 63``] >> decide_tac,
     qpat_x_assum `2 ** 61 <= aa` mp_tac >> qpat_x_assum `bs < 2 ** 23` mp_tac >> rewrite_tac[EVAL ``2n ** 61``, EVAL ``2n ** 23``, EVAL ``2n ** 25``] >> decide_tac,
     qpat_x_assum `&(aa - bs - 1) = _` (fn th => rewrite_tac[th]) >> REAL_ARITH_TAC]);
val _ = e (`dl = 0` by metis_tac[] >> `&(aa - bs) = &aa - &bs : real` by (`aa = (aa - bs) + bs` by decide_tac >>
      pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >> rewrite_tac[GSYM REAL_ADD] >> REAL_ARITH_TAC) >>
   qexists_tac `0` >> qpat_x_assum `dl = 0` (fn th => rewrite_tac[th]) >> rewrite_tac[REAL_LE_REFL, REAL_LT_01, SUB_0] >>
   qpat_x_assum `&(aa - bs) = _` (fn th => rewrite_tac[th]) >>
   conj_tac >- (qpat_x_assum `aa < _` mp_tac >> rewrite_tac[EVAL ``2n ** 62``, EVAL ``2n ** 63``] >> decide_tac) >> REAL_ARITH_TAC);
val _ = e (qexists_tac `dl` >> rpt conj_tac >| [
     first_assum ACCEPT_TAC, first_assum ACCEPT_TAC, first_assum ACCEPT_TAC,
     qpat_x_assum `aa < _` mp_tac >> qpat_x_assum `bs <= aa` mp_tac >> rewrite_tac[EVAL ``2n ** 62``, EVAL ``2n ** 63``] >> decide_tac,
     strip_tac >> `2 ** 61 <= aa` by metis_tac[] >> pop_assum mp_tac >> rewrite_tac[EVAL ``2n ** 61``, EVAL ``2n ** 25``] >> decide_tac,
     rewrite_tac[GSYM REAL_ADD] >> REAL_ARITH_TAC]);

val add_val = save_thm ("add_val", top_thm ());
val _ = drop ();

Theorem rnd_w_pos:
  rnd_w (if s then 0x80000000w else 0w) 0w q sk e =
  let b = rnd_spec q sk e in if b = 0 then 0w else n2w (if s then 2 ** 31 + b else b)
Proof
  rewrite_tac[rnd_w_def] >> simp_tac std_ss [LET_THM] >>
  `rnd_spec q sk e < 2 ** 31` by (mp_tac rnd_spec_le >> simp_tac arith_ss []) >>
  drule or_sign >> rewrite_tac[EVAL ``2n ** 31``] >> strip_tac >>
  Cases_on `rnd_spec q sk e = 0` >> asm_rewrite_tac[] >> Cases_on `s` >> asm_rewrite_tac[]
QED

Theorem rnd_w_pos_not_nan:
  ~fp32_isNan (rnd_w (if s then 0x80000000w else 0w) 0w q sk e)
Proof
  rewrite_tac[rnd_w_pos] >> simp_tac std_ss [LET_THM] >> rw[zero_not_nan] >>
  mp_tac (MATCH_MP rnd_not_nan rnd_spec_le) >> rewrite_tac[EVAL ``2n ** 31``] >> metis_tac[ADD_COMM]
QED

Theorem sgn_add:
  (if a then -1 else 1r) * x + (if b then -1 else 1) * y = (if a then -1 else 1) * (x + (if a <> b then -1 else 1) * y)
Proof
  Cases_on `a` >> Cases_on `b` >> simp[] >> REAL_ARITH_TAC
QED

Theorem add_parts_zero:
  (add_parts 0 ea 0 eb diff = (q, sk) ==> q = 0 /\ ~sk) /\
  (add_parts ma ea mb eb F = (0, sk) ==> ma = 0)
Proof
  rewrite_tac[add_parts_def, LET_DEF] >> BETA_TAC >> rewrite_tac[MULT_CLAUSES, ZERO_DIV, ZERO_MOD, pairTheory.PAIR_EQ] >>
  `!n. 0 < 2n ** n` by simp[] >> rw[ZERO_DIV, ZERO_MOD] >> fs[]
QED

(* Developed in the proof manager and replayed. *)
val _ = g `fexp a < 255 /\ fexp b < 255 /\ fexp b * 2 ** 23 + ffrac b <= fexp a * 2 ** 23 + ffrac a /\
  add_parts (mant a) (eexp a) (mant b) (eexp b) (word_msb a <> word_msb b) = (q, sk) ==>
  float_to_fp32 (float_round roundTiesToEven ((mant a = 0 /\ mant b = 0 /\ word_msb a = word_msb b) /\ word_msb a)
     ((if word_msb a then -1 else 1) * (&mant a * (2 pow (eexp a + 362) / 2 pow 512)) +
      (if word_msb b then -1 else 1) * (&mant b * (2 pow (eexp b + 362) / 2 pow 512)))) =
  if q = 0 then (if word_msb a /\ word_msb b then 0x80000000w else 0w)
  else rnd_w (if word_msb a then 0x80000000w else 0w) 0w q sk (eexp a + 324)`;
val _ = e (strip_tac >> qspecl_then [`a`, `b`] mp_tac (Q.GENL [`x`, `y`] mag_order) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
   `39 <= eexp a - eexp b ==> 2 ** 23 <= mant a` by (rewrite_tac[mant_def, eexp_def] >> rw[]) >>
   qspecl_then [`mant a`, `mant b`, `eexp a`, `eexp b`, `word_msb a <> word_msb b`, `q`, `sk`] mp_tac
     (Q.GENL [`ma`, `mb`, `ea`, `eb`, `diff`, `q`, `sk`] add_val) >>
   impl_tac >- (rewrite_tac[mant_lt] >> rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
   rewrite_tac[sgn_add] >> pop_assum (fn th => rewrite_tac[th]));
val _ = e (Cases_on `q = 0` >> pop_assum (fn th => assume_tac th >> rewrite_tac[th]));
(* zero sum *)
val _ = e (`~sk` by (strip_tac >> res_tac >> qpat_x_assum `2 ** 25 <= q` mp_tac >> qpat_x_assum `q = 0` SUBST1_TAC >> EVAL_TAC) >>
   `d = 0` by metis_tac[] >>
   qpat_x_assum `d = 0` (fn th => rewrite_tac[th]) >> rewrite_tac[REAL_ADD_RID, REAL_MUL_LZERO, REAL_MUL_RZERO]);
val _ = e (sg `((mant a = 0 /\ mant b = 0 /\ (word_msb a <=> word_msb b)) /\ word_msb a) <=> word_msb a /\ word_msb b`);
val _ = e (eq_tac >- metis_tac[] >> strip_tac >> `word_msb a <=> word_msb b` by metis_tac[] >> asm_rewrite_tac[]);
val _ = e (`add_parts (mant a) (eexp a) (mant b) (eexp b) F = (0, sk)` by
     (qpat_x_assum `add_parts _ _ _ _ _ = _` mp_tac >> qpat_x_assum `q = 0` SUBST1_TAC >>
      qpat_x_assum `word_msb a <=> word_msb b` (fn th => rewrite_tac[th])) >>
   `mant a = 0` by metis_tac[add_parts_zero] >> asm_rewrite_tac[] >>
   qpat_x_assum `mant b <= _` mp_tac >> asm_rewrite_tac[MULT_CLAUSES] >> decide_tac);
val _ = e (pop_assum (fn th => rewrite_tac[th]) >> `2 * abs 0r <= ulp (:23 # 8)` by simp_tac (srw_ss()) [ulp_positive] >>
   Cases_on `word_msb a /\ word_msb b` >> asm_rewrite_tac[] >>
   FIRST (map (fn t => drule t >> disch_then (fn th => rewrite_tac[th, zero_bits]) >> NO_TAC)
           [round_roundTiesToEven_is_plus_zero, round_roundTiesToEven_is_minus_zero]));
val _ = e (`~(mant a = 0 /\ mant b = 0)` by (strip_tac >> qpat_x_assum `add_parts _ _ _ _ _ = _` mp_tac >> asm_rewrite_tac[] >>
      strip_tac >> drule (cj 1 add_parts_zero) >> asm_rewrite_tac[]) >>
   `((mant a = 0 /\ mant b = 0 /\ (word_msb a <=> word_msb b)) /\ word_msb a) <=> F` by metis_tac[] >>
   pop_assum (fn th => rewrite_tac[th]) >>
   qspecl_then [`q`, `sk`, `eexp a + 324`, `d`, `word_msb a`, `F`] mp_tac (Q.GENL [`q`, `sk`, `e`, `d`, `s`, `toneg`] rnd_spec_round) >>
   impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >>
   disch_then (fn th => rewrite_tac[th]) >> rewrite_tac[rnd_w_pos] >> simp_tac std_ss [LET_THM] >>
   rw[zero_bits, float_to_fp32_fp32_to_float]);

val addD = save_thm ("addD", top_thm ());
val _ = drop ();

Definition fadd_w_def:
  fadd_w (x:word32) y =
    let ax = x && 0x7FFFFFFFw in let ay = y && 0x7FFFFFFFw in
    if 0x7F800000w <+ ax \/ 0x7F800000w <+ ay then 0x7FC00000w
    else if ax = 0x7F800000w then (if ay = 0x7F800000w /\ x <> y then 0x7FC00000w else x)
    else if ay = 0x7F800000w then y
    else
      let a = (if ax <+ ay then y else x) in let b = (if ax <+ ay then x else y) in
      let (q, sk) = add_parts (mant a) (eexp a) (mant b) (eexp b) (word_msb a <> word_msb b) in
      if q = 0 then x && y && 0x80000000w else rnd_w (a && 0x80000000w) 0w q sk (eexp a + 324)
End

Theorem sign_bits2:
  ((x && 0x80000000w : word32) = if word_msb x then 0x80000000w else 0w) /\
  ((x && y && 0x80000000w : word32) = if word_msb x /\ word_msb y then 0x80000000w else 0w)
Proof
  conj_tac >| [Cases_on `word_msb x`, Cases_on `word_msb x /\ word_msb y`] >> asm_rewrite_tac[] >>
  pop_assum mp_tac >> BBLAST_TAC
QED

Theorem inf_eq:
  fexp x = 255 /\ ffrac x = 0 /\ fexp y = 255 /\ ffrac y = 0 ==> (x = y <=> word_msb x = word_msb y)
Proof
  strip_tac >> once_rewrite_tac[GSYM fp32_to_float_11] >> rewrite_tac[fp32_fields_w] >>
  asm_rewrite_tac[binary_ieeeTheory.float_component_equality, binary_ieeeTheory.float_accfupds, combinTheory.K_THM, sgnw_eq]
QED

Theorem inf_canon:
  fexp x = 255 /\ ffrac x = 0 ==> canon32 x = x
Proof
  strip_tac >> irule canon_id >> rewrite_tac[nan_bits2] >> asm_rewrite_tac[]
QED

val add_tac =
  rewrite_tac[fp32_add_def, float_add_def] >> strip_tac >>
  `fexp x < 255 \/ fexp x = 255` by rewrite_tac[fin_or_255] >> `fexp y < 255 \/ fexp y = 255` by rewrite_tac[fin_or_255] >>
  TRY (`F` suffices_by rewrite_tac[] >> decide_tac) >>
  fv_tac `x` >> fv_tac `y` >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
  rpt (BasicProvers.TOP_CASE_TAC >> simp_tac (srw_ss()) []) >>
  TRY (irule canon_nan >> rewrite_tac[some_nan_properties] >> NO_TAC);

Theorem addA:
  (fexp x = 255 /\ ffrac x <> 0) \/ (fexp y = 255 /\ ffrac y <> 0) ==> canon32 (fp32_add roundTiesToEven x y) = 0x7FC00000w
Proof
  add_tac
QED

Theorem addB:
  fexp x = 255 /\ ffrac x = 0 /\ ~(fexp y = 255 /\ ffrac y <> 0) ==>
  canon32 (fp32_add roundTiesToEven x y) = if fexp y = 255 /\ word_msb x <> word_msb y then 0x7FC00000w else x
Proof
  add_tac >> rewrite_tac[float_to_fp32_fp32_to_float] >>
  RULE_ASSUM_TAC (REWRITE_RULE [fp32_fields_w, binary_ieeeTheory.float_accfupds, combinTheory.K_THM, sgnw_eq]) >>
  TRY (`ffrac y = 0` by metis_tac[]) >> fs[] >>
  TRY (irule canon_nan >> rewrite_tac[some_nan_properties] >> NO_TAC) >> irule inf_canon >> asm_rewrite_tac[]
QED

Theorem addC:
  fexp x < 255 /\ fexp y = 255 /\ ffrac y = 0 ==> canon32 (fp32_add roundTiesToEven x y) = y
Proof
  add_tac >> rewrite_tac[float_to_fp32_fp32_to_float] >> irule inf_canon >> asm_rewrite_tac[]
QED

Theorem sign_field:
  (fp32_to_float w).Sign = (if word_msb w then 1w else 0w) /\
  ((if word_msb w then 1w else 0w : word1) = 1w <=> word_msb w)
Proof
  rewrite_tac[fp32_fields_w] >> simp_tac (srw_ss()) [] >> Cases_on `word_msb w` >> asm_rewrite_tac[] >> EVAL_TAC
QED

(* Developed in the proof manager and replayed. *)
val _ = g `fexp x < 255 /\ fexp y < 255 ==>
  canon32 (fp32_add roundTiesToEven x y) =
    let ax = x && 0x7FFFFFFFw in let ay = y && 0x7FFFFFFFw in
    let a = (if ax <+ ay then y else x) in let b = (if ax <+ ay then x else y) in
    let (q, sk) = add_parts (mant a) (eexp a) (mant b) (eexp b) (word_msb a <> word_msb b) in
    if q = 0 then x && y && 0x80000000w else rnd_w (a && 0x80000000w) 0w q sk (eexp a + 324)`;
val _ = e (strip_tac >> CONV_TAC (RAND_CONV (SIMP_CONV std_ss [LET_THM])) >> rewrite_tac[sign_bits2] >>
   rewrite_tac[fp32_add_def, float_add_def] >> fv_tac `x` >> fv_tac `y` >> absv_tac >>
   CONV_TAC (LAND_CONV (SIMP_CONV (srw_ss()) [round_snd])) >> rewrite_tac[sign_field, sgnw_eq] >>
   `!c. (if c then word_msb x else F) <=> c /\ word_msb x` by rw[] >> pop_assum (fn th => rewrite_tac[th]) >>
   qpat_x_assum `rx = 0 <=> _` (fn th => rewrite_tac[th]) >> qpat_x_assum `ry = 0 <=> _` (fn th => rewrite_tac[th]) >> qunabbrev_tac `rx` >> qunabbrev_tac `ry`);
val _ = e (Cases_on `x && 0x7FFFFFFFw <+ y && 0x7FFFFFFFw` >> pop_assum (fn th => assume_tac th >> rewrite_tac[th]));
(* swapped: a = y *)
val _ = e (`fexp x * 2 ** 23 + ffrac x <= fexp y * 2 ** 23 + ffrac y` by
       (qpat_x_assum `_ <+ _` mp_tac >> rewrite_tac[WORD_LO, mag_bits] >> decide_tac) >>
   Cases_on `add_parts (mant y) (eexp y) (mant x) (eexp x) (word_msb y <> word_msb x)` >>
   rename1 `_ = (q, sk)` >> pop_assum (fn th => assume_tac th >> rewrite_tac[th]) >> simp_tac std_ss [] >>
   mp_tac (Q.INST [`a` |-> `y`, `b` |-> `x`] addD) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_tac >>
   `((mant x = 0 /\ mant y = 0 /\ (word_msb x <=> word_msb y)) /\ word_msb y) <=>
    ((mant y = 0 /\ mant x = 0 /\ (word_msb y <=> word_msb x)) /\ word_msb y)` by metis_tac[] >>
   pop_assum (fn th => rewrite_tac[th]) >> once_rewrite_tac[REAL_ADD_COMM] >> pop_assum (fn th => rewrite_tac[th]) >>
   `(word_msb y /\ word_msb x) <=> (word_msb x /\ word_msb y)` by metis_tac[] >> pop_assum (fn th => rewrite_tac[th]) >>
   Cases_on `q = 0` >> pop_assum (fn th => rewrite_tac[th]) >| [rw[] >> irule canon_id >> rewrite_tac[zero_not_nan], irule canon_id >> rewrite_tac[rnd_w_pos_not_nan]]);
val _ = e (`fexp y * 2 ** 23 + ffrac y <= fexp x * 2 ** 23 + ffrac x` by
       (qpat_x_assum `~(_ <+ _)` mp_tac >> rewrite_tac[WORD_LO, mag_bits] >> decide_tac) >>
   Cases_on `add_parts (mant x) (eexp x) (mant y) (eexp y) (word_msb x <> word_msb y)` >>
   rename1 `_ = (q, sk)` >> pop_assum (fn th => assume_tac th >> rewrite_tac[th]) >> simp_tac std_ss [] >>
   mp_tac (Q.INST [`a` |-> `x`, `b` |-> `y`] addD) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_tac >>
   `((mant x = 0 /\ mant y = 0 /\ (word_msb x <=> word_msb y)) /\ word_msb y) <=>
    ((mant x = 0 /\ mant y = 0 /\ (word_msb x <=> word_msb y)) /\ word_msb x)` by metis_tac[] >>
   pop_assum (fn th => rewrite_tac[th]) >> pop_assum (fn th => rewrite_tac[th]) >>
   Cases_on `q = 0` >> pop_assum (fn th => rewrite_tac[th]) >| [rw[] >> irule canon_id >> rewrite_tac[zero_not_nan], irule canon_id >> rewrite_tac[rnd_w_pos_not_nan]]);

val addF = save_thm ("addF", top_thm ());
val _ = drop ();


Theorem fadd_w_correct:
  fadd_w x y = canon32 (fp32_add roundTiesToEven x y)
Proof
  rewrite_tac[fadd_w_def] >> CONV_TAC (LAND_CONV (SIMP_CONV std_ss [LET_THM])) >> rewrite_tac[mag_cases] >>
  Cases_on `fexp x = 255 /\ ffrac x <> 0 \/ fexp y = 255 /\ ffrac y <> 0` >- (asm_rewrite_tac[] >> metis_tac[addA]) >>
  asm_rewrite_tac[] >> pop_assum (strip_assume_tac o REWRITE_RULE [cj 2 (SPEC_ALL DE_MORGAN_THM)]) >>
  Cases_on `fexp x = 255 /\ ffrac x = 0` >-
    (asm_rewrite_tac[] >> mp_tac addB >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[]) >>
     disch_then (fn th => rewrite_tac[th]) >>
     Cases_on `fexp y = 255` >> asm_rewrite_tac[] >- (`ffrac y = 0` by metis_tac[] >> metis_tac[inf_eq]) >>
     rw[]) >>
  asm_rewrite_tac[] >> `fexp x < 255` by metis_tac[fin_or_255] >>
  Cases_on `fexp y = 255 /\ ffrac y = 0` >- (asm_rewrite_tac[] >> irule (GSYM addC) >> fs[]) >>
  asm_rewrite_tac[] >> `fexp y < 255` by metis_tac[fin_or_255] >>
  mp_tac addF >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then (fn th => rewrite_tac[th]) >>
  simp_tac std_ss [LET_THM]
QED

(* ---- Subtraction: addition of the negation ---- *)

Theorem fp32_to_float_neg:
  fp32_to_float (y ?? 0x80000000w) = float_negate (fp32_to_float y)
Proof
  rewrite_tac[fp32_to_float_def, float_negate_def] >> simp_tac (srw_ss()) [binary_ieeeTheory.float_component_equality] >>
  BBLAST_TAC
QED

Theorem float_value_negate:
  float_value (float_negate f) =
    case float_value f of Float r => Float (-r) | Infinity => Infinity | NaN => NaN
Proof
  rewrite_tac[float_value_def, float_negate_def] >> simp_tac (srw_ss()) [] >> rw[] >>
  simp[float_to_real_negate |> REWRITE_RULE [float_negate_def]]
QED

Theorem fsub_add:
  canon32 (fp32_sub roundTiesToEven x y) = canon32 (fp32_add roundTiesToEven x (y ?? 0x80000000w))
Proof
  rewrite_tac[fp32_sub_def, fp32_add_def, fp32_to_float_neg, float_sub_def, float_add_def, float_value_negate] >>
  `!a b : word1. (a = ~b) <=> a <> b` by BBLAST_TAC >>
  Cases_on `float_value (fp32_to_float x)` >> Cases_on `float_value (fp32_to_float y)` >>
  asm_simp_tac (srw_ss()) [float_negate_def, REAL_NEG_EQ0, real_sub] >> rw[] >>
  TRY (irule EQ_TRANS >> qexists_tac `0x7FC00000w` >> conj_tac >> TRY (irule canon_nan) >> TRY (irule (GSYM canon_nan)) >>
       rewrite_tac[some_nan_properties] >> NO_TAC) >> fs[]
QED

(* ---- Comparisons ---- *)

Definition mag_def: mag w = fexp w * 2 ** 23 + ffrac w
End

Theorem mag_strict:
  fexp x < 255 /\ fexp y < 255 /\ mag y < mag x ==> mant y * 2 ** eexp y < mant x * 2 ** eexp x
Proof
  rewrite_tac[mag_def] >> strip_tac >>
  `ffrac x < 8388608 /\ ffrac y < 8388608` by (mp_tac (Q.SPEC `x` (GEN_ALL fexp_lt)) >>
     mp_tac (Q.SPEC `y` (GEN_ALL fexp_lt)) >> simp_tac arith_ss []) >>
  RULE_ASSUM_TAC (REWRITE_RULE [EVAL ``2n ** 23``]) >> `fexp y <= fexp x` by decide_tac >>
  rewrite_tac[eexp_def, mant_def, EVAL ``2n ** 23``] >> Cases_on `fexp y = fexp x` >-
    (`ffrac y < ffrac x` by decide_tac >> Cases_on `fexp x = 0` >> asm_rewrite_tac[LT_MULT_RCANCEL] >> simp_tac arith_ss [] >> decide_tac) >>
  `fexp y < fexp x /\ fexp x <> 0` by decide_tac >> asm_rewrite_tac[] >>
  `8388608 * 2 ** fexp x <= (8388608 + ffrac x) * 2 ** fexp x` by simp_tac arith_ss [LE_MULT_RCANCEL] >>
  `!a b c. a < c /\ c <= b ==> (a:num) < b` by decide_tac >> pop_assum irule >>
  qexists_tac `8388608 * 2 ** fexp x` >> asm_rewrite_tac[] >>
  Cases_on `fexp y = 0` >> asm_rewrite_tac[] >| [
    `2 ** 1 <= 2n ** fexp x` by (rewrite_tac[MATCH_MP EXP_BASE_LE_MONO (DECIDE ``1n < 2``)] >> decide_tac) >>
    `8388608 * 2 ** 1 <= 8388608 * 2n ** fexp x` by (rewrite_tac[LE_MULT_LCANCEL] >> asm_rewrite_tac[]) >>
    `ffrac y * 2 ** 1 < 8388608 * 2 ** 1` by (rewrite_tac[LT_MULT_RCANCEL] >> simp_tac arith_ss [] >> decide_tac) >>
    decide_tac,
    `2 ** SUC (fexp y) <= 2n ** fexp x` by (rewrite_tac[MATCH_MP EXP_BASE_LE_MONO (DECIDE ``1n < 2``)] >> decide_tac) >>
    `8388608 * 2 ** SUC (fexp y) <= 8388608 * 2n ** fexp x` by (rewrite_tac[LE_MULT_LCANCEL] >> asm_rewrite_tac[]) >>
    `(8388608 + ffrac y) * 2 ** fexp y < 16777216 * 2 ** fexp y` by (rewrite_tac[LT_MULT_RCANCEL] >> simp_tac arith_ss [] >> decide_tac) >>
    `16777216 * 2 ** fexp y = 8388608 * 2 ** SUC (fexp y)` by (rewrite_tac[EXP] >> decide_tac) >>
    decide_tac]
QED

Definition nval_def: nval w = mant w * 2 ** eexp w
End

Definition fkey_def: fkey w : int = if word_msb w then -&(mag w) else &(mag w)
End

Theorem mag_eq:
  mag x = mag y <=> fexp x = fexp y /\ ffrac x = ffrac y
Proof
  rewrite_tac[mag_def, EVAL ``2n ** 23``] >> eq_tac >- (strip_tac >>
    `ffrac x < 8388608 /\ ffrac y < 8388608` by (mp_tac (Q.SPEC `x` (GEN_ALL fexp_lt)) >>
       mp_tac (Q.SPEC `y` (GEN_ALL fexp_lt)) >> simp_tac arith_ss []) >> metis_tac[n_unique]) >> rw[]
QED

Theorem nval_order:
  fexp x < 255 /\ fexp y < 255 ==> (nval y < nval x <=> mag y < mag x) /\ (nval y = nval x <=> mag y = mag x)
Proof
  strip_tac >> rewrite_tac[nval_def] >>
  `mag y < mag x \/ mag y = mag x \/ mag x < mag y` by decide_tac >| [
    `mant y * 2 ** eexp y < mant x * 2 ** eexp x` by metis_tac[mag_strict] >> decide_tac,
    `fexp x = fexp y /\ ffrac x = ffrac y` by metis_tac[mag_eq] >> rw[mant_def, eexp_def],
    `mant x * 2 ** eexp x < mant y * 2 ** eexp y` by metis_tac[mag_strict] >> decide_tac]
QED

Theorem fval_nval:
  &mant w * (2 pow (eexp w + 362) / 2 pow 512) = &(nval w) * (2 pow 362 / 2r pow 512)
Proof
  rewrite_tac[nval_def, REAL_POW_ADD, GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW, real_div, REAL_MUL_ASSOC]
QED

Theorem nval_zero:
  nval w = 0 <=> mag w = 0
Proof
  rewrite_tac[nval_def, mag_def, MULT_EQ_0, EXP_EQ_0, mant_zero] >> simp_tac arith_ss []
QED

Theorem mag_fin:
  fexp w < 255 ==> mag w < 2139095040
Proof
  rewrite_tac[mag_def] >> strip_tac >> `ffrac w < 8388608` by (mp_tac (Q.SPEC `w` (GEN_ALL fexp_lt)) >> simp_tac arith_ss []) >>
  rewrite_tac[EVAL ``2n ** 23``] >> decide_tac
QED

Theorem sgn_cmp:
  0 <= (A:real) /\ 0 <= B /\ (A < B <=> m < n) /\ (A = B <=> m = n) /\ (A = 0 <=> m = 0) /\ (B = 0 <=> n = 0) ==>
  (((if s then -1 else 1) * A < (if t then -1 else 1) * B) <=> (if s then -&m else &m : int) < (if t then -&n else &n)) /\
  (((if s then -1 else 1) * A = (if t then -1 else 1) * B) <=> (if s then -&m else &m : int) = (if t then -&n else &n))
Proof
  strip_tac >>
  `(B < A <=> ~(A < B) /\ A <> B) /\ (n < m <=> ~(m < n) /\ m <> n)` by (conj_tac >- REAL_ARITH_TAC >> decide_tac) >>
  `(-A < B <=> ~(A = 0 /\ B = 0)) /\ (A = -B <=> A = 0 /\ B = 0) /\ ~(A < -B)` by
     (qpat_x_assum `0 <= A` mp_tac >> qpat_x_assum `0 <= B` mp_tac >> REAL_ARITH_TAC) >>
  Cases_on `s` >> Cases_on `t` >> simp[] >> metis_tac[]
QED

Theorem compare_floats:
  float_value f = Float a /\ float_value g = Float b ==>
  float_compare f g = if a < b then LT else if a = b then EQ else GT
Proof
  rw[float_compare_def]
QED

Theorem cmpFF:
  fexp x < 255 /\ fexp y < 255 ==>
  float_compare (fp32_to_float x) (fp32_to_float y) = if fkey x < fkey y then LT else if fkey x = fkey y then EQ else GT
Proof
  strip_tac >> rewrite_tac[fkey_def] >>
  mp_tac (Q.INST [`A` |-> `&nval (x:word32)`, `B` |-> `&nval (y:word32)`, `m` |-> `mag (x:word32)`, `n` |-> `mag (y:word32)`,
                  `s` |-> `word_msb (x:word32)`, `t` |-> `word_msb (y:word32)`] sgn_cmp) >>
  impl_tac >- (rewrite_tac[REAL_POS, REAL_OF_NUM_LT, REAL_OF_NUM_EQ, nval_zero] >> metis_tac[nval_order]) >> strip_tac >>
  mp_tac (Q.INST [`w` |-> `x:word32`] fp32_unpack) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  mp_tac (Q.INST [`w` |-> `y:word32`] fp32_unpack) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  RULE_ASSUM_TAC (REWRITE_RULE [fval_nval]) >>
  qabbrev_tac `cc = 2 pow 362 / 2r pow 512` >>
  qspecl_then [`fp32_to_float x`, `fp32_to_float y`, `(if word_msb x then -1 else 1) * (&nval x * cc)`,
               `(if word_msb y then -1 else 1) * (&nval y * cc)`] mp_tac (Q.GENL [`f`, `g`, `a`, `b`] compare_floats) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then (fn th => rewrite_tac[th]) >> `0 < cc` by (qunabbrev_tac `cc` >> simp_tac std_ss [REAL_LT_DIV, REAL_POW_LT, REAL_ARITH ``0r < 2``]) >>
  `cc <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  rewrite_tac[REAL_MUL_ASSOC] >> qpat_assum `0 < cc` (fn th => rewrite_tac[MATCH_MP REAL_LT_RMUL th]) >>
  rewrite_tac[REAL_EQ_RMUL] >> asm_rewrite_tac[GSYM REAL_MUL_ASSOC]
QED

Theorem compare_infs:
  (float_value f = Infinity /\ float_value g = Infinity ==>
   float_compare f g = if f.Sign = g.Sign then EQ else if f.Sign = 1w then LT else GT) /\
  (float_value f = Infinity /\ (?b. float_value g = Float b) ==> float_compare f g = if f.Sign = 1w then LT else GT) /\
  ((?a. float_value f = Float a) /\ float_value g = Infinity ==> float_compare f g = if g.Sign = 1w then GT else LT)
Proof
  rw[float_compare_def] >> rw[]
QED

Theorem key_inf:
  fexp x = 255 /\ ffrac x = 0 ==> fkey x = if word_msb x then -2139095040 else 2139095040
Proof
  rw[fkey_def, mag_def] >> EVAL_TAC
QED

Theorem key_fin:
  fexp x < 255 ==> -2139095040 < fkey x /\ fkey x < 2139095040
Proof
  strip_tac >> drule mag_fin >> rw[fkey_def] >> intLib.ARITH_TAC
QED

Theorem fcompare_key:
  ~fp32_isNan x /\ ~fp32_isNan y ==>
  float_compare (fp32_to_float x) (fp32_to_float y) = if fkey x < fkey y then LT else if fkey x = fkey y then EQ else GT
Proof
  rewrite_tac[nan_bits2] >> strip_tac >>
  `!w. fexp w = 255 /\ ffrac w = 0 ==> float_value (fp32_to_float w) = Infinity` by (rpt strip_tac >> drule fv_special >> asm_rewrite_tac[]) >>
  `!w. fexp w < 255 ==> ?r. float_value (fp32_to_float w) = Float r` by metis_tac[fp32_unpack] >>
  `fexp x < 255 \/ (fexp x = 255 /\ ffrac x = 0)` by metis_tac[fin_or_255] >>
  `fexp y < 255 \/ (fexp y = 255 /\ ffrac y = 0)` by metis_tac[fin_or_255] >|
  [irule cmpFF >> conj_tac >> first_assum ACCEPT_TAC,
   `float_compare (fp32_to_float x) (fp32_to_float y) = if (fp32_to_float y).Sign = 1w then GT else LT` by metis_tac[compare_infs] >>
   pop_assum (fn th => rewrite_tac[th, sign_field]) >> imp_res_tac key_fin >> imp_res_tac key_inf >>
   Cases_on `word_msb y` >> fs[] >> rw[] >> intLib.ARITH_TAC,
   `float_compare (fp32_to_float x) (fp32_to_float y) = if (fp32_to_float x).Sign = 1w then LT else GT` by metis_tac[compare_infs] >>
   pop_assum (fn th => rewrite_tac[th, sign_field]) >> imp_res_tac key_fin >> imp_res_tac key_inf >>
   Cases_on `word_msb x` >> fs[] >> rw[] >> intLib.ARITH_TAC,
   `float_compare (fp32_to_float x) (fp32_to_float y) = if (fp32_to_float x).Sign = (fp32_to_float y).Sign then EQ else if (fp32_to_float x).Sign = 1w then LT else GT` by metis_tac[compare_infs] >>
   pop_assum (fn th => rewrite_tac[th, sign_field, sgnw_eq]) >> imp_res_tac key_inf >>
   Cases_on `word_msb x` >> Cases_on `word_msb y` >> fs[] >> intLib.ARITH_TAC]
QED

Theorem fcmp_correct:
  (fp32_isNan x \/ fp32_isNan y ==> ~fp32_equal x y /\ ~fp32_lessThan x y /\ ~fp32_lessEqual x y) /\
  (~fp32_isNan x /\ ~fp32_isNan y ==>
   (fp32_equal x y <=> fkey x = fkey y) /\ (fp32_lessThan x y <=> fkey x < fkey y) /\ (fp32_lessEqual x y <=> fkey x <= fkey y))
Proof
  rewrite_tac[fp32_equal_def, fp32_lessThan_def, fp32_lessEqual_def, float_equal_def, float_less_than_def, float_less_equal_def] >>
  conj_tac >- (rewrite_tac[fp32_isNan_def, combinTheory.o_THM, float_is_nan_def] >> strip_tac >>
               rw[float_compare_def] >> BasicProvers.EVERY_CASE_TAC >> fs[]) >>
  strip_tac >> mp_tac fcompare_key >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then (fn th => rewrite_tac[th]) >> rw[] >> intLib.ARITH_TAC
QED

(* ---- Integer to float ---- *)

Definition itof_w_def:
  itof_w (x:word32) uns =
    if x = 0w then 0w else
    let neg = (~uns /\ word_msb x) in let mg = (if neg then w2n (-x) else w2n x) in
    rnd_w (if neg then 0x80000000w else 0w) 0w (mg * 2 ** 31) F 481
End

Theorem int_val:
  real_of_int (w2i (x:word32)) = (if word_msb x then -1 else 1) * &(if word_msb x then w2n (-x) else w2n x)
Proof
  rw[w2i_def, real_of_int_neg, real_of_int_num] >> REAL_ARITH_TAC
QED

Theorem itof_correct:
  itof_w x F = int_to_fp32 roundTiesToEven (w2i x) /\ itof_w x T = int_to_fp32 roundTiesToEven (&w2n x)
Proof
  rewrite_tac[itof_w_def, int_to_fp32_def, real_to_fp32_def, real_to_float_def, combinTheory.o_THM] >>
  rewrite_tac[EVAL ``roundTiesToEven = roundTowardNegative``] >> simp_tac std_ss [LET_THM] >>
  `!s m. 0 < m /\ m < 2 ** 32 ==>
      float_to_fp32 (float_round roundTiesToEven F ((if s then -1 else 1) * &m)) =
      rnd_w (if s then 0x80000000w else 0w) 0w (m * 2 ** 31) F 481` by
     (rpt strip_tac >>
      qspecl_then [`m * 2 ** 31`, `F`, `481`, `0`, `s`, `F`] mp_tac (Q.GENL [`q`, `sk`, `e`, `d`, `s`, `toneg`] rnd_spec_round) >>
      impl_tac >- (`0 < m * 2 ** 31 /\ m * 2 ** 31 < 2 ** 63` by (rewrite_tac[EVAL ``2n ** 63``, EVAL ``2n ** 31``] >>
                      qpat_x_assum `m < _` mp_tac >> qpat_x_assum `0 < m` mp_tac >> rewrite_tac[EVAL ``2n ** 32``] >> decide_tac) >>
                   asm_rewrite_tac[] >> simp_tac (srw_ss()) []) >>
      `(&(m * 2 ** 31) + 0) * (2 pow 481 / 2 pow 512) = &m : real` by
         (rewrite_tac[REAL_ADD_RID, GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW] >>
          `2r pow 512 = 2 pow 31 * 2 pow 481` by (rewrite_tac[GSYM REAL_POW_ADD] >> simp_tac arith_ss []) >>
          `2r pow 481 <> 0 /\ 2r pow 31 <> 0` by simp_tac std_ss [POW_NZ, REAL_ARITH ``2r <> 0``] >>
          qpat_x_assum `2r pow 512 = _` SUBST1_TAC >> rpt (pop_assum mp_tac) >> RealField.REAL_FIELD_TAC) >>
      pop_assum (fn th => rewrite_tac[th]) >> disch_then (fn th => rewrite_tac[th]) >>
      rewrite_tac[rnd_w_pos] >> simp_tac std_ss [LET_THM] >> rw[zero_bits, float_to_fp32_fp32_to_float]) >>
  `float_to_fp32 (float_round roundTiesToEven F 0) = 0w` by
     (`2 * abs 0r <= ulp (:23 # 8)` by simp_tac (srw_ss()) [ulp_positive] >>
      drule round_roundTiesToEven_is_plus_zero >> disch_then (fn th => rewrite_tac[th, zero_bits])) >>
  `w2n x < 2 ** 32 /\ w2n (-x) < 2 ** 32` by (`w2n x < dimword (:32) /\ w2n (-x) < dimword (:32)` by rewrite_tac[w2n_lt] >> fs[]) >>
  Cases_on `x = 0w` >> asm_rewrite_tac[] >- (EVAL_TAC >> asm_rewrite_tac[intrealTheory.real_of_int_num] >> EVAL_TAC >> asm_rewrite_tac[]) >>
  `0 < w2n x /\ 0 < w2n (-x)` by (rewrite_tac[GSYM NOT_ZERO_LT_ZERO, w2n_eq_0] >> asm_rewrite_tac[WORD_NEG_EQ_0]) >>
  rewrite_tac[int_val, real_of_int_num] >> conj_tac >| [
    first_x_assum (qspecl_then [`word_msb x`, `if word_msb x then w2n (-x) else w2n x`] mp_tac) >>
    impl_tac >- (Cases_on `word_msb x` >> asm_rewrite_tac[]) >> rewrite_tac[EVAL ``2n ** 31``] >> disch_then (fn th => rewrite_tac[th]),
    first_x_assum (qspecl_then [`F`, `w2n x`] mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
    rewrite_tac[EVAL ``2n ** 31``, REAL_MUL_LID] >> disch_then (fn th => rewrite_tac[th])]
QED

(* ---- Float to integer ---- *)

Definition tval_def:
  tval m e = if 150 <= e then m * 2 ** (e - 150) else m DIV 2 ** (150 - e)
End

Theorem floor_val:
  INT_FLOOR (&m * (2 pow (e + 362) / 2 pow 512)) = &(tval m e)
Proof
  rewrite_tac[INT_FLOOR, tval_def, real_of_int_num, real_of_int_add] >> Cases_on `150 <= e` >> asm_rewrite_tac[] >| [
    `e + 362 = (e - 150) + 512` by decide_tac >> pop_assum SUBST1_TAC >>
    `2r pow 512 <> 0` by simp_tac std_ss [POW_NZ, REAL_ARITH ``2r <> 0``] >>
    rewrite_tac[REAL_POW_ADD] >>
    `!y. y * 2r pow 512 / 2 pow 512 = y` by (pop_assum mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
    pop_assum (fn th => rewrite_tac[th]) >> rewrite_tac[GSYM REAL_OF_NUM_MUL, REAL_OF_NUM_POW, REAL_LE_REFL, REAL_LT_ADDR, REAL_LT_01],
    qabbrev_tac `k = 150 - e` >> `0 < 2n ** k /\ 0 < 2r pow k` by simp[] >>
    `2 pow (e + 362) / 2 pow 512 = inv (2r pow k)` by
       (`2r pow 512 = 2 pow (e + 362) * 2 pow k` by (rewrite_tac[GSYM REAL_POW_ADD] >> qunabbrev_tac `k` >> AP_TERM_TAC >> decide_tac) >>
        pop_assum SUBST1_TAC >> `2r pow (e + 362) <> 0 /\ 2r pow k <> 0` by simp[] >>
        rpt (pop_assum mp_tac) >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
    pop_assum SUBST1_TAC >>
    `m = m DIV 2 ** k * 2 ** k + m MOD 2 ** k /\ m MOD 2 ** k < 2 ** k` by metis_tac[DIVISION] >>
    qabbrev_tac `qq = m DIV 2 ** k` >> qabbrev_tac `rr = m MOD 2 ** k` >>
    qpat_x_assum `m = _` SUBST1_TAC >>
    rewrite_tac[GSYM REAL_OF_NUM_ADD, GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW, GSYM real_div] >>
    `(&rr:real) < 2 pow k` by (rewrite_tac[REAL_OF_NUM_POW, REAL_OF_NUM_LT] >> first_assum ACCEPT_TAC) >>
    `2r pow k <> 0` by simp[] >>
    `(&qq * 2 pow k + &rr) / 2 pow k = &qq + &rr / 2 pow k` by (pop_assum mp_tac >> RealField.REAL_FIELD_TAC) >>
    pop_assum SUBST1_TAC >> `0 <= &rr / 2r pow k /\ &rr / 2 pow k < 1` by simp[REAL_LE_DIV, REAL_LT_LDIV_EQ] >>
    pop_assum mp_tac >> pop_assum mp_tac >> REAL_ARITH_TAC]
QED

Definition ftoi_w_def:
  ftoi_w (x:word32) uns =
    if fp32_isNan x then 0w else
    let neg = word_msb x in let big = (190 <= eexp x) in let mg = tval (mant x) (eexp x) in
    if ~uns then
      (if neg then (if big \/ 2 ** 31 <= mg then 0x80000000w else -n2w mg)
       else (if big \/ 2 ** 31 <= mg then 0x7FFFFFFFw else n2w mg))
    else (if neg then 0w else if big \/ 2 ** 32 <= mg then 0xFFFFFFFFw else n2w mg)
End

Theorem tval_big:
  fexp x < 255 /\ 190 <= eexp x ==> 2 ** 63 <= tval (mant x) (eexp x)
Proof
  rw[tval_def, eexp_def, mant_def] >>
  `2n ** 40 <= 2 ** (fexp x - 150)` by (rewrite_tac[MATCH_MP EXP_BASE_LE_MONO (DECIDE ``1n < 2``)] >> decide_tac) >>
  `8388608 * 2 ** 40 <= (ffrac x + 8388608) * 2 ** (fexp x - 150)` by (irule LESS_MONO_MULT2 >> asm_rewrite_tac[] >> decide_tac) >>
  pop_assum mp_tac >> EVAL_TAC >> rewrite_tac[]
QED

(* Developed in the proof manager and replayed. *)
val _ = g `ftoi_w x F = f2i x /\ ftoi_w x T = f2u x`;
val _ = e (rewrite_tac[ftoi_w_def, f2i_def, f2u_def] >> Cases_on `fp32_isNan x` >> asm_rewrite_tac[] >>
  simp_tac std_ss [LET_THM, fp32_to_int_def, combinTheory.o_THM, float_to_int_def] >>
  pop_assum mp_tac >> rewrite_tac[nan_bits2] >> strip_tac >>
  `fexp x < 255 \/ (fexp x = 255 /\ ffrac x = 0)` by metis_tac[fin_or_255]);
val _ = e (drule fp32_unpack >> disch_then (fn th => rewrite_tac[th]) >>
   qspecl_then [`mant x`, `eexp x`] assume_tac (Q.GENL [`m`, `e`] floor_val) >>
   qabbrev_tac `vv = &mant x * (2 pow (eexp x + 362) / 2r pow 512)` >>
   simp_tac (srw_ss()) [sign_field] >> Cases_on `word_msb x` >> asm_rewrite_tac[REAL_MUL_LID, GSYM REAL_NEG_MINUS1, INT_CEILING_NEG]);
val _ = e (`190 <= eexp x ==> 2 ** 63 <= tval (mant x) (eexp x)` by metis_tac[tval_big] >> qabbrev_tac `mg = tval (mant x) (eexp x)` >>
   pop_assum mp_tac >> rewrite_tac[EVAL ``2n ** 63``] >> strip_tac >>
   rw[sat_def, integer_wordTheory.i2w_def] >> fs[] >> TRY intLib.ARITH_TAC);
val _ = e (`190 <= eexp x ==> 2 ** 63 <= tval (mant x) (eexp x)` by metis_tac[tval_big] >> qabbrev_tac `mg = tval (mant x) (eexp x)` >>
   pop_assum mp_tac >> rewrite_tac[EVAL ``2n ** 63``] >> strip_tac >>
   rw[sat_def, integer_wordTheory.i2w_def] >> fs[] >> TRY intLib.ARITH_TAC);
val _ = e (drule fv_special >> asm_rewrite_tac[] >> disch_then (fn th => rewrite_tac[th]) >> simp_tac (srw_ss()) [] >>
    `190 <= eexp x` by (rewrite_tac[eexp_def] >> asm_rewrite_tac[] >> EVAL_TAC) >> asm_rewrite_tac[]);
val _ = e (rewrite_tac[int_min_def]);

val ftoi_correct = save_thm ("ftoi_correct", top_thm ());
val _ = drop ();

(* ---- Square root ---- *)

Theorem sqrt_root:
  ?d. sqrt (&n) = &ROOT 2 n + d /\ 0 <= d /\ d < 1 /\ (d = 0 <=> ROOT 2 n * ROOT 2 n = n)
Proof
  qexists_tac `sqrt (&n) - &ROOT 2 n` >> rewrite_tac[REAL_SUB_ADD2] >>
  qabbrev_tac `r = ROOT 2 n` >>
  `r ** 2 <= n /\ n < SUC r ** 2` by (qunabbrev_tac `r` >> irule logrootTheory.ROOT >> decide_tac) >>
  `(&r:real) pow 2 <= &n /\ &n < (&r + 1:real) pow 2` by
     (rewrite_tac[REAL_OF_NUM_POW, REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_LT, GSYM ADD1] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `&r = sqrt ((&r:real) pow 2) /\ &r + 1 = sqrt ((&r + 1:real) pow 2)` by
     (conj_tac >> irule (GSYM POW_2_SQRT) >> simp_tac std_ss [REAL_POS] >> irule REAL_LE_ADD >> simp_tac std_ss [REAL_POS]) >>
  `&r <= sqrt (&n) /\ sqrt (&n) < &r + 1` by
     (conj_tac >| [pop_assum kall_tac >> pop_assum SUBST1_TAC >> irule SQRT_MONO_LE,
                   pop_assum SUBST1_TAC >> pop_assum kall_tac >> irule SQRT_MONO_LT] >>
      asm_rewrite_tac[] >> simp_tac std_ss [REAL_POW_LE, REAL_POS]) >>
  rpt conj_tac >| [pop_assum mp_tac >> pop_assum mp_tac >> REAL_ARITH_TAC, pop_assum mp_tac >> REAL_ARITH_TAC,
    rewrite_tac[REAL_SUB_0] >> eq_tac >| [
      strip_tac >> `(&n:real) = &r pow 2` by (pop_assum (SUBST1_TAC o SYM) >> irule (GSYM SQRT_POW_2) >> rewrite_tac[REAL_POS]) >>
      pop_assum mp_tac >> rewrite_tac[REAL_OF_NUM_POW, REAL_OF_NUM_EQ, EXP_2] >> disch_then (fn th => rewrite_tac[th]),
      strip_tac >> `(&n:real) = &r pow 2` by (qpat_x_assum `r * r = n` (SUBST1_TAC o SYM) >> rewrite_tac[REAL_OF_NUM_POW, EXP_2]) >>
      pop_assum SUBST1_TAC >> irule POW_2_SQRT >> rewrite_tac[REAL_POS]]]
QED

Definition sqrt_parts_def:
  sqrt_parts m ex =
    let m1 = m * 2 ** nsh m in let k1 = ex + 200 - nsh m in
    let m2 = (if ODD k1 then 2 * m1 else m1) in let k2 = (if ODD k1 then k1 - 1 else k1) in
    let mm = m2 * 2 ** 30 in let r = ROOT 2 mm in (r, r * r <> mm, k2 DIV 2 + 322)
End

Theorem sqrt_scale:
  k = 2 * h ==> sqrt (&mm * (2 pow (k + 132) / 2 pow 512)) = sqrt (&mm) * (2 pow (h + 322) / 2r pow 512)
Proof
  strip_tac >> `0 <= 2 pow (h + 322) / 2r pow 512` by simp_tac std_ss [REAL_LE_DIV, REAL_POW_LE, REAL_ARITH ``0r <= 2``] >>
  `2 pow (k + 132) / 2 pow 512 = (2 pow (h + 322) / 2r pow 512) pow 2` by
     (`2r pow 512 <> 0` by simp_tac std_ss [POW_NZ, REAL_ARITH ``2r <> 0``] >>
      `(2r pow (h + 322)) pow 2 = 2 pow (k + 132) * 2 pow 512` by
         (rewrite_tac[GSYM REAL_POW_ADD, REAL_POW_POW] >> AP_TERM_TAC >> decide_tac) >>
      rewrite_tac[REAL_POW_DIV] >> pop_assum (fn th => rewrite_tac[th]) >> pop_assum mp_tac >>
      qabbrev_tac `dD = 2r pow 512` >> qabbrev_tac `xX = 2r pow (k + 132)` >> rpt (pop_assum kall_tac) >>
      RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >> `0 <= (&mm:real)` by rewrite_tac[REAL_POS] >>
  `0 <= (2 pow (h + 322) / 2r pow 512) pow 2` by simp_tac std_ss [REAL_LE_POW2] >>
  mp_tac (Q.SPECL [`&mm`, `(2 pow (h + 322) / 2r pow 512) pow 2`] SQRT_MUL) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (fn th => rewrite_tac[th]) >> AP_TERM_TAC >> irule POW_2_SQRT >> first_assum ACCEPT_TAC
QED

(* Developed in the proof manager and replayed. *)
val _ = g `0 < m /\ m < 2 ** 24 /\ 1 <= ex /\ ex <= 254 ==>
  ?r sk e d. sqrt_parts m ex = (r, sk, e) /\
    sqrt (&m * (2 pow (ex + 362) / 2 pow 512)) = (&r + d) * (2 pow e / 2r pow 512) /\
    0 <= d /\ d < 1 /\ (sk <=> d <> 0) /\ 2 ** 25 <= r /\ r < 2 ** 63 /\ 62 <= e`;
val _ = e (strip_tac >> rewrite_tac[sqrt_parts_def, LET_DEF] >> BETA_TAC >>
   mp_tac (Q.INST [] nsh_ok) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
   qabbrev_tac `t = nsh m` >> qabbrev_tac `m1 = m * 2 ** t` >> qabbrev_tac `k1 = ex + 200 - t`);
val _ = e (sg `?m2 k2. (if ODD k1 then 2 * m1 else m1) = m2 /\ (if ODD k1 then k1 - 1 else k1) = k2 /\
       m2 * 2 ** k2 = m1 * 2 ** k1 /\ EVEN k2 /\ 2 ** 23 <= m2 /\ m2 < 2 ** 25 /\ 177 <= k2 /\ k2 <= k1`);
val _ = e (Cases_on `ODD k1` >> asm_rewrite_tac[]);
val _ = e (MAP_EVERY qexists_tac [`2 * m1`, `k1 - 1`] >> rewrite_tac[]);
val _ = e (`k1 = SUC (k1 - 1)` by (qunabbrev_tac `k1` >> decide_tac));
val _ = e (`EVEN (k1 - 1)` by (qpat_x_assum `ODD k1` mp_tac >> qpat_assum `k1 = SUC _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
                         rewrite_tac[ODD, GSYM EVEN_ODD]) >>
   `m1 * 2 ** k1 = 2 * m1 * 2 ** (k1 - 1)` by (qpat_assum `k1 = SUC _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
                         simp_tac arith_ss [EXP]) >>
   qpat_x_assum `k1 = SUC _` kall_tac >> asm_rewrite_tac[] >> RULE_ASSUM_TAC (REWRITE_RULE [EVAL ``2n ** 23``, EVAL ``2n ** 24``]) >>
   rewrite_tac[EVAL ``2n ** 23``, EVAL ``2n ** 25``] >> qunabbrev_tac `k1` >> decide_tac);
val _ = e (MAP_EVERY qexists_tac [`m1`, `k1`] >> rewrite_tac[] >> asm_rewrite_tac[EVEN_ODD] >>
   RULE_ASSUM_TAC (REWRITE_RULE [EVAL ``2n ** 23``, EVAL ``2n ** 24``]) >>
   rewrite_tac[EVAL ``2n ** 23``, EVAL ``2n ** 25``] >> qunabbrev_tac `k1` >> decide_tac);
val _ = e (qpat_x_assum `(if _ then 2 * _ else _) = _` (fn th => rewrite_tac[th]) >> qpat_x_assum `(if _ then _ - 1 else _) = _` (fn th => rewrite_tac[th]) >>
   qabbrev_tac `mm = m2 * 2 ** 30` >> qabbrev_tac `r = ROOT 2 mm` >>
   qspec_then `mm` strip_assume_tac (Q.GEN `n` sqrt_root) >>
   `k2 = 2 * (k2 DIV 2)` by (qpat_x_assum `EVEN k2` mp_tac >> rewrite_tac[EVEN_EXISTS] >> strip_tac >> asm_rewrite_tac[] >> simp_tac arith_ss []));
val _ = e (sg `m * 2 ** (ex + 362) = mm * 2 ** (k2 + 132)`);
val _ = e (`ex + 362 = t + k1 + 162` by (qunabbrev_tac `k1` >> decide_tac));
val _ = e (`m * 2 ** (ex + 362) = (m1 * 2 ** k1) * 2 ** 162` by (pop_assum SUBST1_TAC >> qunabbrev_tac `m1` >> rewrite_tac[EXP_ADD, MULT_ASSOC]));
val _ = e (`2n ** 30 * 2 ** (k2 + 132) = 2 ** k2 * 2 ** 162` by (rewrite_tac[GSYM EXP_ADD] >> AP_TERM_TAC >> decide_tac));
val _ = e (`mm * 2 ** (k2 + 132) = (m2 * 2 ** k2) * 2 ** 162` by (qunabbrev_tac `mm` >> pop_assum (fn th => rewrite_tac[GSYM MULT_ASSOC, th])));
val _ = e (qpat_x_assum `mm * _ = _` SUBST1_TAC >> qpat_x_assum `m * _ = _` SUBST1_TAC >> qpat_x_assum `m2 * _ = _` SUBST1_TAC >> rewrite_tac[]);
val _ = e (MAP_EVERY qexists_tac [`r`, `r * r <> mm`, `k2 DIV 2 + 322`, `d`] >> rewrite_tac[] >>
   `&m * (2 pow (ex + 362) / 2 pow 512) = &mm * (2 pow (k2 + 132) / 2r pow 512)` by
      (rewrite_tac[real_div, REAL_MUL_ASSOC] >> AP_THM_TAC >> AP_TERM_TAC >>
       rewrite_tac[REAL_OF_NUM_POW, REAL_OF_NUM_MUL, REAL_OF_NUM_EQ] >> first_assum ACCEPT_TAC) >>
   pop_assum SUBST1_TAC >>
   qpat_assum `k2 = 2 * _` (fn th => rewrite_tac[MATCH_MP sqrt_scale th]) >>
   qpat_x_assum `sqrt _ = _` (fn th => rewrite_tac[th]) >>
   `r ** 2 <= mm /\ mm < SUC r ** 2` by (qunabbrev_tac `r` >> irule logrootTheory.ROOT >> decide_tac) >>
   `2 ** 53 <= mm /\ mm < 2 ** 55` by (qunabbrev_tac `mm` >> RULE_ASSUM_TAC (REWRITE_RULE [EVAL ``2n ** 23``, EVAL ``2n ** 25``]) >>
       rewrite_tac[EVAL ``2n ** 30``, EVAL ``2n ** 53``, EVAL ``2n ** 55``] >> decide_tac) >>
   qunabbrev_tac `r` >> rewrite_tac[] >> rpt conj_tac);
val sq_tac = FIRST [first_assum ACCEPT_TAC, decide_tac,
  (metis_tac[] >> NO_TAC),
  (CCONTR_TAC >> `SUC (ROOT 2 mm) <= 2 ** 25` by (pop_assum mp_tac >> rewrite_tac[EVAL ``2n ** 25``] >> decide_tac) >>
   `SUC (ROOT 2 mm) ** 2 <= (2 ** 25) ** 2` by (rewrite_tac[EXP_2] >> irule LESS_MONO_MULT2 >> conj_tac >> first_assum ACCEPT_TAC) >>
   qpat_x_assum `mm < SUC _ ** 2` mp_tac >> qpat_x_assum `2 ** 53 <= mm` mp_tac >> pop_assum mp_tac >>
   rewrite_tac[EVAL ``(2n ** 25) ** 2``, EVAL ``2n ** 53``] >> decide_tac),
  (CCONTR_TAC >> `2 ** 63 <= ROOT 2 mm` by (pop_assum mp_tac >> rewrite_tac[NOT_LESS]) >>
   `(2 ** 63) ** 2 <= ROOT 2 mm ** 2` by (rewrite_tac[EXP_2] >> irule LESS_MONO_MULT2 >> conj_tac >> first_assum ACCEPT_TAC) >>
   qpat_x_assum `ROOT 2 mm ** 2 <= mm` mp_tac >> qpat_x_assum `mm < 2 ** 55` mp_tac >> pop_assum mp_tac >>
   rewrite_tac[EVAL ``(2n ** 63) ** 2``, EVAL ``2n ** 55``] >> decide_tac)];
val _ = (e sq_tac; e sq_tac; e sq_tac; e sq_tac; e sq_tac; e sq_tac);

val sqrt_parts_ok = save_thm ("sqrt_parts_ok", top_thm ());
val _ = drop ();

Definition fsqrt_w_def:
  fsqrt_w (x:word32) =
    let ax = x && 0x7FFFFFFFw in
    if 0x7F800000w <+ ax then 0x7FC00000w
    else if ax = 0w then x
    else if word_msb x then 0x7FC00000w
    else if ax = 0x7F800000w then x
    else let (r, sk, e) = sqrt_parts (mant x) (eexp x) in rnd_w 0w 0w r sk e
End

Theorem zero_words:
  (fexp x = 0 /\ ffrac x = 0 ==> x = if word_msb x then 0x80000000w else 0w) /\
  fp32_to_float 0x80000000w = float_minus_zero (:23 # 8)
Proof
  conj_tac >- (strip_tac >> once_rewrite_tac[GSYM fp32_to_float_11] >> rewrite_tac[fp32_fields_w] >>
               Cases_on `word_msb x` >> asm_rewrite_tac[] >> EVAL_TAC) >>
  EVAL_TAC >> simp[float_minus_zero_def, float_plus_zero_def, float_negate_def]
QED

Theorem neg0_w:
  fp32_to_float x = float_minus_zero (:23 # 8) ==> fexp x = 0 /\ ffrac x = 0
Proof
 
  strip_tac >> `x = float_to_fp32 (fp32_to_float x)` by rewrite_tac[float_to_fp32_fp32_to_float] >>
  pop_assum mp_tac >> asm_rewrite_tac[zero_bits] >> disch_then SUBST1_TAC >> rewrite_tac[fexp_def, ffrac_def] >> EVAL_TAC
QED

val _ = g `fsqrt_w x = canon32 (fp32_sqrt roundTiesToEven x)`;
val _ = e (rewrite_tac[fsqrt_w_def] >> CONV_TAC (LAND_CONV (SIMP_CONV std_ss [LET_THM])) >> rewrite_tac[mag_cases] >>
  rewrite_tac[fp32_sqrt_def, combinTheory.o_THM, float_sqrt_def, sign_field, sgnw_eq] >>
  `((if word_msb x then 1w else 0w : word1) = 0w) <=> ~word_msb x` by (Cases_on `word_msb x` >> asm_rewrite_tac[] >> EVAL_TAC) >>
  pop_assum (fn th => rewrite_tac[th]) >>
  Cases_on `fexp x = 255`);
(* infinite / nan *)
val _ = e (drule fv_special >> disch_then (fn th => rewrite_tac[th]) >> asm_rewrite_tac[] >> Cases_on `ffrac x = 0` >> asm_rewrite_tac[] >>
   Cases_on `word_msb x` >> asm_rewrite_tac[] >>
   TRY (Cases_on `fp32_to_float x = float_minus_zero (:23 # 8)` >-
          (drule neg0_w >> strip_tac >> qpat_x_assum `fexp x = 255` mp_tac >> asm_rewrite_tac[] >> simp_tac arith_ss []) >> asm_rewrite_tac[]) >>
   simp_tac (srw_ss()) [] >>
   FIRST [irule canon_nan >> rewrite_tac[some_nan_properties] >> NO_TAC,
          rewrite_tac[inf_w] >> `~fp32_isNan (0x7F800000w:word32)` by (rewrite_tac[nan_bits2, fexp_def, ffrac_def] >> EVAL_TAC) >>
          drule canon_id >> disch_then SUBST1_TAC >>
          qspecl_then [`x`, `0x7F800000w`] mp_tac (Q.GENL [`x`, `y`] inf_eq) >>
          impl_tac >- (asm_rewrite_tac[] >> rewrite_tac[fexp_def, ffrac_def] >> EVAL_TAC) >>
          disch_then (fn th => rewrite_tac[th]) >> asm_rewrite_tac[] >> EVAL_TAC]);
(* finite *)
val _ = e (`fexp x < 255` by (mp_tac (Q.SPEC `x` (GEN_ALL fin_or_255)) >> asm_rewrite_tac[]) >> asm_rewrite_tac[] >>
   Cases_on `fexp x = 0 /\ ffrac x = 0` >> asm_rewrite_tac[]);
val _ = e (qpat_x_assum `_ /\ _` strip_assume_tac >> drule_all (cj 1 zero_words) >> strip_tac >> Cases_on `word_msb x` >> asm_rewrite_tac[] >>
   FIRST [rewrite_tac[cj 2 zero_words, zero_bits] >> irule (GSYM canon_id) >> rewrite_tac[zero_not_nan] >> NO_TAC,
          ALL_TAC]);

Theorem fv0:
  float_value (fp32_to_float (0w:word32)) = Float 0
Proof
 
  `fexp (0w:word32) < 255 /\ mant (0w:word32) = 0` by (rewrite_tac[mant_zero, fexp_def, ffrac_def] >> EVAL_TAC) >>
  drule fp32_unpack >> disch_then (fn th => rewrite_tac[th]) >> asm_rewrite_tac[REAL_MUL_LZERO, REAL_MUL_RZERO]
QED

val th0 = prove(``2 * abs 0r <= ulp (:23 # 8)``, rewrite_tac[ABS_0, REAL_MUL_RZERO] >> irule REAL_LT_IMP_LE >> rewrite_tac[binary_ieeeTheory.ulp_positive]);
val _ = e (rewrite_tac[fv0] >> simp_tac (srw_ss()) [] >> rewrite_tac[realTheory.SQRT_0, round_snd, MATCH_MP round_roundTiesToEven_is_plus_zero th0, zero_bits]);
val _ = e (rewrite_tac[MATCH_MP canon_id (cj 2 zero_not_nan)]);
(* nonzero finite *)
val _ = e (Cases_on `word_msb x` >> asm_rewrite_tac[]);
val _ = e (Cases_on `fp32_to_float x = float_minus_zero (:23 # 8)` >- (drule neg0_w >> strip_tac >> qpat_x_assum `~(_ /\ _)` mp_tac >> asm_rewrite_tac[]) >>
   asm_rewrite_tac[] >> CONV_TAC SYM_CONV >> irule canon_nan >> rewrite_tac[some_nan_properties]);
val fv_case = TypeBase.case_def_of ``:float_value``;
val _ = e (drule fp32_unpack >> disch_then (fn th => rewrite_tac[th]) >> qpat_x_assum `~word_msb x` (fn th => rewrite_tac[th, REAL_MUL_LID, fv_case, round_snd]) >>
   qspecl_then [`mant x`, `eexp x`] mp_tac (Q.GENL [`m`, `ex`] sqrt_parts_ok));
val _ = e (impl_tac >- (rewrite_tac[mant_lt] >> drule eexp_range >> strip_tac >> asm_rewrite_tac[] >>
                `mant x <> 0` by asm_rewrite_tac[mant_zero] >> decide_tac) >>
   strip_tac >> qpat_x_assum `sqrt_parts _ _ = _` (fn th => rewrite_tac[th]) >> simp_tac std_ss [] >>
   qpat_x_assum `sqrt _ = _` (fn th => rewrite_tac[th]));
val _ = e (rewrite_tac[round_snd] >> qspecl_then [`r`, `sk`, `e`, `d`, `F`, `F`] mp_tac (Q.GENL [`q`, `sk`, `e`, `d`, `s`, `toneg`] rnd_spec_round) >>
   impl_tac >- (`0 < r` by (irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** 25` >> asm_rewrite_tac[] >> EVAL_TAC) >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> disch_then kall_tac >> first_assum ACCEPT_TAC));
val _ = e (   rewrite_tac[REAL_MUL_LID] >> disch_then (fn th => rewrite_tac[th]) >>
   qspecl_then [`F`, `r`, `sk`, `e`] mp_tac (Q.GENL [`s`, `q`, `sk`, `e`] rnd_w_pos) >> rewrite_tac[] >>
   disch_then (fn th => rewrite_tac[th]) >> simp_tac std_ss [LET_THM] >>
   Cases_on `rnd_spec r sk e = 0` >> asm_rewrite_tac[zero_bits, float_to_fp32_fp32_to_float, MATCH_MP canon_id (cj 2 zero_not_nan)] >>
   CONV_TAC SYM_CONV >> irule canon_id >> rewrite_tac[MATCH_MP rnd_not_nan rnd_spec_le]);
val fsqrt_correct = save_thm ("fsqrt_correct", top_thm ());
val _ = drop ();
