(* binary32 in software, operation by operation: a float word's fields and value in the scale gpuRound rounds in, and each operation
   gpuops.pnk computes, proved against machine_ieee. *)
Theory gpuFloat
Ancestors
  machine_ieee binary_ieee real arithmetic words bit gpuRound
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
