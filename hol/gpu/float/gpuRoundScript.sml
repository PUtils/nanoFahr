(* The rounding binary32 in software rests on: round_core, an integer rounding of (q + d) * 2^(e - 512) to nearest even, computed
   from q's bits, a round bit and a sticky bit, is exactly binary_ieee's float_round roundTiesToEven, overflow and underflow included.
   The proofs were developed in HOL's proof manager; several are replayed here step by step. *)
Theory gpuRound
Ancestors
  machine_ieee binary_ieee real logroot arithmetic words bit
Libs
  wordsLib realLib blastLib RealField proofManagerLib

Theorem fp32_fields:
  E < 255 /\ f < 2 ** 23 ==>
  fp32_to_float (n2w (E * 2 ** 23 + f)) = <| Sign := 0w; Exponent := n2w E; Significand := n2w f |> /\
  fp32_to_float (n2w (2 ** 31 + E * 2 ** 23 + f)) = <| Sign := 1w; Exponent := n2w E; Significand := n2w f |>
Proof
  rw[fp32_to_float_n2w, bitTheory.DIVMOD_2EXP_def] >>
  `(f + 2147483648) DIV 8388608 = 256` by (irule DIV_UNIQUE >> qexists_tac `f` >> simp[]) >>
  `(E + 256) DIV 256 = 1` by (irule DIV_UNIQUE >> qexists_tac `E` >> simp[]) >> simp[LESS_DIV_EQ_ZERO]
QED
Theorem pow_split[local]:
  2r pow 512 = 2r pow 127 * 2r pow 23 * 2r pow 362 /\ 2r pow 363 = 2r * 2r pow 362
Proof
  rewrite_tac[GSYM REAL_POW_ADD, GSYM pow] >> simp_tac arith_ss []
QED
Theorem field1[local]:
  (a:real) <> 0 /\ (b:real) <> 0 /\ (c:real) <> 0 ==>
  (x / a * (1 + z / b) = (b + z) * (x * c) / (a * b * c)) /\ (2 / a * (z / b) = z * (2 * c) / (a * b * c))
Proof
  RealField.REAL_FIELD_TAC
QED
Theorem consts[local]:
  dimindex (:23) = 23 /\ INT_MAX (:8) = 127 /\ dimindex (:8) = 8
Proof
  EVAL_TAC
QED
Theorem fp32_value0[local]:
  E < 255 /\ f < 2 ** 23 /\ (s = 0w \/ s = 1w) ==>
   float_to_real (<| Sign := s; Exponent := n2w E; Significand := n2w f |> : (23,8) float) =
   (if s = 1w then -1 else 1) * (if E = 0 then 2 / 2 pow 127 * (&f / 2 pow 23) else 2 pow E / 2 pow 127 * (1 + &f / 2 pow 23))
Proof
  strip_tac >> `(n2w E = 0w : word8 <=> E = 0) /\ w2n (n2w E : word8) = E /\ w2n (n2w f : 23 word) = f` by (fs[] >> simp[]) >>
  `-1 pow w2n (1w:word1) = -1r /\ -1 pow w2n (0w:word1) = 1r` by EVAL_TAC >>
  rewrite_tac[float_to_real_def, binary_ieeeTheory.float_accfupds, combinTheory.K_THM, consts] >> asm_rewrite_tac[] >>
  `s = 1w \/ (s <> 1w /\ s = 0w)` by (fs[] >> EVAL_TAC) >> pop_assum strip_assume_tac >> asm_rewrite_tac[] >>
  Cases_on `E = 0` >> asm_rewrite_tac[REAL_MUL_ASSOC, REAL_MUL_LID, EVAL ``(0w:word1) = 1w``]
QED
Theorem fp32_value:
  E < 255 /\ f < 2 ** 23 /\ (s = 0w \/ s = 1w) ==>
   float_to_real (<| Sign := s; Exponent := n2w E; Significand := n2w f |> : (23,8) float) =
   (if s = 1w then -1 else 1) * ((if E = 0 then &f * 2 pow 363 else &(2 ** 23 + f) * 2 pow (E + 362)) / 2 pow 512)
Proof
  disch_then (SUBST1_TAC o MATCH_MP fp32_value0) >> AP_TERM_TAC >>
  rewrite_tac[pow_split, REAL_POW_ADD] >>
  `&(2 ** 23 + f) = 2r pow 23 + &f` by rewrite_tac[GSYM REAL_ADD, REAL_OF_NUM_POW] >> pop_assum SUBST1_TAC >>
  `2r pow 127 <> 0 /\ 2r pow 23 <> 0 /\ 2r pow 362 <> 0` by simp_tac std_ss [POW_NZ, REAL_ARITH ``2r <> 0``] >>
  Cases_on `E = 0` >> asm_rewrite_tac[] >> metis_tac[field1]
QED

Theorem field2[local]:
  (a:real) <> 0 /\ (c:real) <> 0 ==> x / a = x * c / (a * c)
Proof
  RealField.REAL_FIELD_TAC
QED
Theorem ULP_value:
  E < 256 ==> ULP (n2w E : word8, (:23)) = 2 pow (if E = 0 then 363 else E + 362) / 2 pow 512
Proof
  strip_tac >> `(n2w E = 0w : word8 <=> E = 0) /\ w2n (n2w E : word8) = E` by (fs[] >> simp[]) >>
  rewrite_tac[ULP_def, consts, EVAL ``127n + 23``] >> asm_rewrite_tac[] >>
  `2r pow 512 = 2 pow 150 * 2 pow 362 /\ 2r pow 363 = 2 pow 1 * 2 pow 362` by
     (rewrite_tac[GSYM REAL_POW_ADD] >> simp_tac arith_ss []) >>
  `2r pow 150 <> 0 /\ 2r pow 362 <> 0` by simp_tac std_ss [POW_NZ, REAL_ARITH ``2r <> 0``] >>
  Cases_on `E = 0` >> asm_rewrite_tac[REAL_POW_ADD] >> irule field2 >> asm_rewrite_tac[]
QED
Theorem threshold_value:
  threshold (:23 # 8) = &((2 ** 25 - 1) * 2 ** 615) / 2 pow 512
Proof
  rewrite_tac[threshold_def] >> EVAL_TAC >> REAL_ARITH_TAC
QED

Theorem inf_bits:
  fp32_to_float (n2w 0x7F800000) = float_plus_infinity (:23 # 8) /\
  fp32_to_float (n2w (2 ** 31 + 0x7F800000)) = float_minus_infinity (:23 # 8)
Proof
  EVAL_TAC >> simp[float_plus_infinity_def, float_minus_infinity_def, float_negate_def] >> EVAL_TAC
QED

(* Scaling by a positive g. *)
Theorem scale_lemmas:
  0 < (g:real) ==>
  (a * g <= b * g <=> a <= b) /\ (a * g < b * g <=> a < b) /\ abs (a * g - b * g) = abs (a - b) * g /\
  abs ((if s then -1 else 1) * a - (if s then -1 else 1) * b) = abs (a - b) /\ abs ((if s then -1 else 1) * a) = abs a
Proof
  strip_tac >> `abs g = g` by simp[ABS_REFL, REAL_LT_IMP_LE] >>
  simp[REAL_LE_RMUL, REAL_LT_RMUL, GSYM REAL_SUB_RDISTRIB, ABS_MUL] >> Cases_on `s` >> simp[] >> REAL_ARITH_TAC
QED

Theorem nat_real_scale:
  &(n * 2 ** k) / 2 pow 512 = &n * (2 pow k / 2 pow 512) /\
  &(n * 2 ** (j + k)) / 2 pow 512 = &(n * 2 ** j) * (2 pow k / 2 pow 512)
Proof
  rewrite_tac[GSYM REAL_OF_NUM_MUL, REAL_OF_NUM_POW, real_div, REAL_POW_ADD, REAL_MUL_ASSOC] >> rewrite_tac[EXP_ADD, GSYM REAL_OF_NUM_MUL, REAL_MUL_ASSOC]
QED

val H = `1 <= sh /\ q = r * 2 ** sh + rm /\ rm < 2 ** sh /\ 2 * half = 2 ** sh /\ r < 2 ** 24 /\
   (363 < u ==> 2 ** 23 <= r) /\ 363 <= u /\ u = sh + e /\
   (up <=> half < rm \/ (rm = half /\ (sk \/ ODD r))) /\ r1 = r + (if up then 1 else 0) /\
   N = (u - 363) * 2 ** 23 + r1 /\ 0 <= (d:real) /\ d < 1 /\ (sk <=> d <> 0)`;
fun hq t = Term.inst [] (Parse.Term t);
Theorem ulp_value:
  ulp (:23 # 8) = &(1 * 2 ** 363) / 2 pow 512
Proof
  rewrite_tac[ulp_def] >> `(0w:word8) = n2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  simp_tac arith_ss [ULP_value, REAL_OF_NUM_POW]
QED

Theorem abs_sgn:
  0 <= a ==> abs ((if s then -1 else 1) * a) = a /\ abs ((if s then -1 else 1) * a - (if s then -1 else 1) * b) = abs (a - b)
Proof
  Cases_on `s` >> rw[REAL_MUL_LID, GSYM REAL_NEG_MINUS1, ABS_NEG, ABS_REFL] >> REAL_ARITH_TAC
QED
Theorem le_rmul2:
  0 < g ==> (2 * (a * g) <= b * g <=> 2 * a <= b) /\ (b * g < 2 * (a * g) <=> b < 2 * a) /\ (a * g <= b * g <=> a <= b) /\
    (a * g < b * g <=> a < b) /\ (4 * (a * g) <= b * g <=> 4 * a <= b) /\ (2 * (a * g) = b * g <=> 2 * a = b)
Proof
  strip_tac >> rewrite_tac[REAL_MUL_ASSOC] >> simp[REAL_LE_RMUL, REAL_LT_RMUL, REAL_EQ_RMUL] >>
  `g <> 0` by (strip_tac >> fs[]) >> simp[REAL_EQ_RMUL]
QED
Theorem case_zero:
  ^(hq H) /\ N = 0 ==> 2 * abs ((if s then -1 else 1) * ((&q + d) * (2 pow e / 2 pow 512))) <= ulp (:23 # 8)
Proof
  rpt strip_tac >> qpat_x_assum `N = 0` SUBST_ALL_TAC >> `r1 = 0 /\ u = 363` by (fs[] >> decide_tac) >> qpat_x_assum `0 = _` kall_tac >>
  `r = 0 /\ ~up` by (Cases_on `up` >> fs[]) >>
  `0 < 2 pow e / 2r pow 512` by simp[REAL_LT_DIV] >>
  rewrite_tac[ulp_value] >> `363 = sh + e` by decide_tac >> pop_assum (fn th => rewrite_tac[th]) >>
  rewrite_tac[cj 2 nat_real_scale, MULT_LEFT_1] >>
  `0 <= &q + d` by (irule REAL_LE_ADD >> simp[]) >>
  `0 <= (&q + d) * (2 pow e / 2 pow 512)` by (irule REAL_LE_MUL >> simp[REAL_LT_IMP_LE]) >>
  drule (cj 1 abs_sgn) >> disch_then (fn th => rewrite_tac[th]) >>
  drule le_rmul2 >> disch_then (fn th => rewrite_tac[th]) >>
  `q = rm` by (qpat_x_assum `q = _` SUBST1_TAC >> asm_rewrite_tac[MULT_CLAUSES, ADD_CLAUSES]) >>
  `~(half < rm) /\ ~(rm = half /\ (sk \/ ODD r))` by metis_tac[] >>
  `&(2 ** sh) = 2 * &half` by (qpat_x_assum `2 * half = _` (fn th => rewrite_tac[GSYM th]) >> simp_tac std_ss [REAL_MUL]) >>
  pop_assum SUBST1_TAC >> qpat_x_assum `q = rm` SUBST1_TAC >>
  Cases_on `rm = half` >-
   (`~sk` by metis_tac[] >> `d = 0` by metis_tac[] >> asm_rewrite_tac[] >> REAL_ARITH_TAC) >>
  `rm + 1 <= half` by decide_tac >> `&(rm + 1) <= &half` by asm_rewrite_tac[REAL_OF_NUM_LE] >>
  pop_assum mp_tac >> rewrite_tac[GSYM REAL_ADD] >> qpat_x_assum `d < 1` mp_tac >> REAL_ARITH_TAC
QED

Theorem n_divmod:
  N < 255 * 2 ** 23 /\ E = N DIV 2 ** 23 /\ f = N MOD 2 ** 23 ==> E < 255 /\ f < 2 ** 23 /\ N = E * 2 ** 23 + f
Proof
  strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> simp[DIV_LT_X] >>
  qspec_then `N` strip_assume_tac (MATCH_MP DIVISION (DECIDE ``0 < 8388608n``)) >> decide_tac
QED
Theorem n_unique:
  (a:num) * 8388608 + b = c * 8388608 + d /\ b < 8388608 /\ d < 8388608 ==> a = c /\ b = d
Proof
  strip_tac >> `(a * 8388608 + b) DIV 8388608 = a /\ (c * 8388608 + d) DIV 8388608 = c /\
    (a * 8388608 + b) MOD 8388608 = b /\ (c * 8388608 + d) MOD 8388608 = d` by simp[DIV_MULT, MOD_MULT] >> metis_tac[]
QED
g `r < 2 ** 24 /\ (363 < u ==> 2 ** 23 <= r) /\ 363 <= u /\ r1 = r + (if up then 1 else 0) /\
  N = (u - 363) * 2 ** 23 + r1 /\ 0 < N /\ N < 255 * 2 ** 23 /\ E = N DIV 2 ** 23 /\ f = N MOD 2 ** 23 ==>
  E < 255 /\ f < 2 ** 23 /\ N = E * 2 ** 23 + f /\
  (if E = 0 then f * 2 ** 363 else (2 ** 23 + f) * 2 ** (E + 362)) = r1 * 2 ** u /\
  (if E = 0 then 363 else E + 362) = (if r1 = 2 ** 24 then u + 1 else u) /\
  (f = 0 /\ E <> 1 ==> r1 = 2 ** 24 \/ (r1 = r /\ ~up)) /\ (ODD f <=> ODD r1) /\
  (r1 = 2 ** 24 ==> f = 0 /\ E <> 1 /\ up) /\ r1 <= 2 ** 24`;
val p23 = EVAL ``2n ** 23`` and p24 = EVAL ``2n ** 24``;
e (strip_tac >> drule_all n_divmod >> strip_tac >> qpat_x_assum `E = _` kall_tac >> qpat_x_assum `f = _` kall_tac >>
   asm_rewrite_tac[] >> fs[p23, p24]);
e (`r1 <= 16777216` by (Cases_on `up` >> fs[]) >>
   `r1 < 8388608 ==> u = 363` by (rpt strip_tac >> CCONTR_TAC >> `363 < u` by decide_tac >> res_tac >> Cases_on `up` >> fs[]));
e (`r1 < 8388608 \/ (8388608 <= r1 /\ r1 < 16777216) \/ r1 = 16777216` by decide_tac);
(* subnormal *)
e (`u = 363` by res_tac >> `E * 8388608 + f = 0 * 8388608 + r1` by decide_tac >> drule n_unique >> impl_tac >- decide_tac >>
   strip_tac >> qpat_x_assum `r1 = r + _` (SUBST_ALL_TAC o SYM) >> rpt BasicProvers.VAR_EQ_TAC >> rw[] >> fs[]);
(* mid *)
e (`E * 8388608 + f = (u - 362) * 8388608 + (r1 - 8388608)` by decide_tac >> drule n_unique >> impl_tac >- decide_tac >>
   strip_tac >> qpat_assum `r1 = r + _` (fn th => rewrite_tac[GSYM th]) >> qpat_x_assum `E = _` SUBST_ALL_TAC >> qpat_x_assum `f = _` SUBST_ALL_TAC >>
   `u - 362 + 362 = u /\ u - 362 <> 0 /\ 8388608 + (r1 - 8388608) = r1 /\ r1 - 8388608 + 8388608 = r1 /\ r1 <> 16777216` by decide_tac >>
   asm_rewrite_tac[] >> rpt conj_tac >>
   FIRST [(strip_tac >> `363 < u` by decide_tac >> res_tac >> Cases_on `up` >> fs[] >> NO_TAC),
          (`8388608 <= r + (if up then 1 else 0)` by
             (Cases_on `up` >> qpat_x_assum `r1 = _` mp_tac >> qpat_x_assum `8388608 <= r1` mp_tac >>
              simp_tac std_ss [] >> decide_tac) >>
           simp[ODD_SUB] >> EVAL_TAC)]);
(* carry *)
e (`up /\ r = 16777215` by (Cases_on `up` >> qpat_x_assum `r1 = r + _` mp_tac >> asm_rewrite_tac[] >> decide_tac) >>
   `E * 8388608 + f = (u - 361) * 8388608 + 0` by decide_tac >> drule n_unique >> impl_tac >- decide_tac >> strip_tac >>
   qpat_assum `r1 = r + _` (fn th => rewrite_tac[GSYM th]) >> qpat_x_assum `E = _` SUBST_ALL_TAC >> qpat_x_assum `f = _` SUBST_ALL_TAC >>
   `u - 361 + 362 = u + 1 /\ u - 361 <> 0 /\ u - 361 <> 1` by decide_tac >> asm_rewrite_tac[] >> rewrite_tac[EXP_ADD] >> simp[]);
val n_fields = save_thm ("n_fields", top_thm ());
val _ = drop ();
g `^(hq H) ==>
  2 * abs (&(r1 * 2 ** sh) - (&q + d)) <= &(2 ** sh) /\
  (2 * abs (&(r1 * 2 ** sh) - (&q + d)) = &(2 ** sh) ==> EVEN r1) /\
  (1 <= r \/ up ==> &(2 ** sh) < 2 * (&q + d)) /\
  (up ==> &q + d < &(r1 * 2 ** sh)) /\
  (~up ==> &(r1 * 2 ** sh) <= &q + d) /\
  (~up ==> 2 * (&q + d) <= &((2 * r1 + 1) * 2 ** sh) /\ (ODD r1 ==> 2 * (&q + d) < &((2 * r1 + 1) * 2 ** sh)))`;
e (strip_tac >>
   `&q = &(r * 2 ** sh) + &rm` by (qpat_x_assum `q = _` SUBST1_TAC >> rewrite_tac[REAL_ADD]) >>
   `&(r1 * 2 ** sh) = &(r * 2 ** sh) + (if up then &(2 ** sh) else 0)` by
      (qpat_x_assum `r1 = _` SUBST1_TAC >> Cases_on `up` >> rewrite_tac[RIGHT_ADD_DISTRIB, MULT_CLAUSES, REAL_ADD, REAL_ADD_RID, ADD_CLAUSES]) >>
   `&((2 * r1 + 1) * 2 ** sh) = 2 * &(r1 * 2 ** sh) + &(2 ** sh)` by
      (rewrite_tac[GSYM REAL_ADD, GSYM REAL_MUL] >> REAL_ARITH_TAC) >>
   `&(2 ** sh) = 2 * &half` by (qpat_x_assum `2 * half = _` (SUBST1_TAC o SYM) >> rewrite_tac[REAL_MUL]) >>
   `&rm + 1 <= (&(2 ** sh):real)` by (rewrite_tac[REAL_OF_NUM_ADD, REAL_OF_NUM_LE] >> decide_tac) >>
   `1 <= r ==> &(2 ** sh) <= &(r * 2 ** sh)` by
      (rewrite_tac[REAL_OF_NUM_LE] >> strip_tac >> `1 * 2 ** sh <= r * 2 ** sh` suffices_by rewrite_tac[MULT_CLAUSES] >>
       rewrite_tac[LE_MULT_RCANCEL] >> decide_tac) >>
   `r = 0 ==> &(r * 2 ** sh) = (0:real)` by (strip_tac >> asm_rewrite_tac[MULT_CLAUSES]) >>
   `(half < rm ==> &half + 1 <= (&rm:real)) /\ (rm < half ==> &rm + 1 <= (&half:real)) /\ (rm = half ==> (&rm:real) = &half)` by
      (rewrite_tac[REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_EQ] >> decide_tac) >>
   `(0:real) <= &(r * 2 ** sh) /\ (0:real) <= &rm` by rewrite_tac[REAL_POS]);
e (qabbrev_tac `(A:real) = &(r * 2 ** sh)` >> qabbrev_tac `(P:real) = &(2 ** sh)` >> qabbrev_tac `(R1:real) = &(r1 * 2 ** sh)` >>
   qabbrev_tac `(T1:real) = &((2 * r1 + 1) * 2 ** sh)` >> qabbrev_tac `(M:real) = &rm` >> qabbrev_tac `(Hf:real) = &half` >>
   qpat_x_assum `&q = _` SUBST1_TAC);
e (`0 < P` by (qpat_x_assum `M + 1 <= P` mp_tac >> qpat_x_assum `0 <= M` mp_tac >> REAL_ARITH_TAC) >>
   qpat_x_assum `P = 2 * Hf` (fn th => assume_tac th >> rewrite_tac[th]) >>
   qpat_x_assum `T1 = _` (fn th => rewrite_tac[th]) >>
   qpat_x_assum `R1 = _` (fn th => rewrite_tac[th]) >>
   qpat_x_assum `r1 = _` (fn th => rewrite_tac[th]) >>
   qpat_x_assum `up <=> _` (fn th => rewrite_tac[th] >> assume_tac th) >>
   qpat_x_assum `sk <=> _` (fn th => rewrite_tac[th]));
e (map_every (fn q => qpat_x_assum q kall_tac) [`q = _`, `rm < _`, `2 * half = _`, `r < _`, `363 < u ==> _`, `363 <= u`, `u = _`,
     `N = _`, `1 <= sh`, `up <=> _`] >> rpt (qpat_x_assum `Abbrev _` kall_tac));
e (`rm < half \/ rm = half \/ half < rm` by decide_tac);
e (`~(half < rm) /\ rm <> half` by decide_tac >> res_tac >> asm_rewrite_tac[REAL_ADD_RID, ADD_CLAUSES] >>
       rpt conj_tac >> rpt strip_tac >> TRY (REAL_ASM_ARITH_TAC >> NO_TAC));
e (`ODD r ==> P <= A` by (strip_tac >> `1 <= r` by (Cases_on `r` >> fs[]) >> res_tac) >>
   `(ODD r ==> EVEN (r + 1)) /\ (~ODD r ==> EVEN r)` by rewrite_tac[GSYM ADD1, EVEN, EVEN_ODD, ODD] >>
   `~(half < half)` by decide_tac >> `M = Hf` by metis_tac[] >> qpat_x_assum `rm = half` SUBST_ALL_TAC >>
   Cases_on `d = 0` >> Cases_on `ODD r` >> asm_rewrite_tac[REAL_ADD_RID, ADD_CLAUSES] >>
   rpt conj_tac >> rpt strip_tac >> TRY (REAL_ASM_ARITH_TAC >> NO_TAC) >> TRY (res_tac >> REAL_ASM_ARITH_TAC >> NO_TAC) >> metis_tac[]);
e (`~(rm = half)` by decide_tac >> res_tac >> asm_rewrite_tac[REAL_ADD_RID, ADD_CLAUSES] >>
   rpt conj_tac >> rpt strip_tac >> TRY (REAL_ASM_ARITH_TAC >> NO_TAC) >> `F` suffices_by rewrite_tac[] >> REAL_ASM_ARITH_TAC);
val y_facts = save_thm ("y_facts", top_thm ());
val _ = drop ();
g `r1 <= 2 ** 24 /\ N < 255 * 2 ** 23 /\ N = (u - 363) * 2 ** 23 + r1 /\ 363 <= u /\ (r1 < 2 ** 23 ==> u = 363) /\
   u = sh + e /\ 1 <= sh ==>
   ?k. e + k = 615 /\ r1 * 2 ** sh <= (2 ** 25 - 1) * 2 ** k /\
       (r1 < 2 ** 24 ==> (2 * r1 + 1) * 2 ** sh <= 2 * (2 ** 25 - 1) * 2 ** k /\
                         (r1 <> 2 ** 24 - 1 ==> (2 * r1 + 1) * 2 ** sh < 2 * (2 ** 25 - 1) * 2 ** k))`;
e (rewrite_tac[EVAL ``2n ** 23``, EVAL ``2n ** 24``, EVAL ``2n ** 25``] >> strip_tac >>
   `u <= 616 /\ (r1 = 16777216 ==> u <= 615) /\ (r1 < 8388608 ==> u = 363)` by (rpt strip_tac >> decide_tac ORELSE res_tac) >>
   qexists_tac `615 - e` >> `e <= 615` by decide_tac >> conj_tac >- decide_tac);
e (qabbrev_tac `k = 615 - e` >> `sh <= k + 1 /\ (r1 = 16777216 ==> sh <= k) /\ (r1 < 8388608 ==> sh + 2 <= k)` by
     (qunabbrev_tac `k` >> rpt strip_tac >> res_tac >> decide_tac) >>
   `2n ** sh <= 2 * 2 ** k /\ (r1 = 16777216 ==> 2n ** sh <= 2 ** k) /\ 0n < 2 ** k` by
     (rewrite_tac[GSYM EXP] >> simp[EXP_BASE_LE_MONO] >> rpt strip_tac >> res_tac >> decide_tac) >>
   qabbrev_tac `X = 2n ** sh` >> qabbrev_tac `KK = 2n ** k` >>
   `!a c. a <= c ==> a * X <= c * X` by metis_tac[LESS_MONO_MULT] >>
   Cases_on `r1 = 16777216` >- (res_tac >> asm_rewrite_tac[] >> decide_tac) >>
   `r1 <= 16777215 /\ 2 * r1 + 1 <= 33554431 /\ (r1 <> 16777215 ==> 2 * r1 + 1 <= 33554429)` by decide_tac >>
   `r1 * X <= 16777215 * X /\ (2 * r1 + 1) * X <= 33554431 * X /\ (r1 <> 16777215 ==> (2 * r1 + 1) * X <= 33554429 * X)` by
     metis_tac[]);

e (qabbrev_tac `ZZ = r1 * X` >> qabbrev_tac `WW = (2 * r1 + 1) * X` >> rpt strip_tac >> res_tac >> decide_tac);
val n_thresh = save_thm ("n_thresh", top_thm ());
val _ = drop ();
g `q = r * 2 ** sh + rm /\ 2 * half = 2 ** sh /\ r < 2 ** 24 /\ (363 < u ==> 2 ** 23 <= r) /\ 363 <= u /\ u = sh + e /\
   (up <=> half < rm \/ (rm = half /\ (sk \/ ODD r))) /\ r1 = r + (if up then 1 else 0) /\
   N = (u - 363) * 2 ** 23 + r1 /\ 255 * 2 ** 23 <= N ==> (2 ** 25 - 1) * 2 ** 615 <= q * 2 ** e`;
e (rewrite_tac[EVAL ``2n ** 23``, EVAL ``2n ** 24``, EVAL ``2n ** 25``] >> strip_tac >>
   `q * 2 ** e = r * 2 ** u + rm * 2 ** e` by (asm_rewrite_tac[RIGHT_ADD_DISTRIB, EXP_ADD, MULT_ASSOC]) >>
   `2 * (half * 2 ** e) = 2 ** u` by (asm_rewrite_tac[EXP_ADD, MULT_ASSOC]) >>
   pop_assum mp_tac >> pop_assum mp_tac >> qpat_x_assum `q = _` kall_tac >> rpt strip_tac >>
   `r1 <= 16777216` by (Cases_on `up` >> fs[]) >>
   Cases_on `r1 = 16777216`);
e (`up /\ r = 16777215` by (Cases_on `up` >> qpat_x_assum `r1 = r + _` mp_tac >> asm_rewrite_tac[] >> decide_tac) >>
   `half <= rm` by (`half < rm \/ rm = half` by metis_tac[] >> decide_tac) >>
   `half * 2 ** e <= rm * 2 ** e` by metis_tac[LESS_MONO_MULT] >>
   `616 <= u` by decide_tac >> `2n ** 616 <= 2 ** u` by simp[EXP_BASE_LE_MONO] >>
   qpat_x_assum `q * 2 ** e = _` SUBST1_TAC >> qpat_x_assum `r = _` SUBST1_TAC >>
   qpat_x_assum `2n ** 616 <= _` mp_tac >> qpat_x_assum `2 * _ = 2 ** u` mp_tac >> qpat_x_assum `half * _ <= _` mp_tac >>
   rewrite_tac[EVAL ``2n ** 615``, EVAL ``2n ** 616``] >>
   qabbrev_tac `W1 = half * 2 ** e` >> qabbrev_tac `W2 = rm * 2 ** e` >> qabbrev_tac `U = 2n ** u` >> decide_tac);
e (`617 <= u` by decide_tac >> `8388608 <= r` by (res_tac >> decide_tac) >>
   `8388608 * 2 ** u <= r * 2 ** u` by metis_tac[LESS_MONO_MULT] >> `2n ** 617 <= 2 ** u` by simp[EXP_BASE_LE_MONO] >>
   qpat_x_assum `q * 2 ** e = _` SUBST1_TAC >>
   qpat_x_assum `2n ** 617 <= _` mp_tac >> qpat_x_assum `8388608 * _ <= _` mp_tac >>
   rewrite_tac[EVAL ``2n ** 615``, EVAL ``2n ** 617``] >>
   qabbrev_tac `W2 = rm * 2 ** e` >> qabbrev_tac `U = 2n ** u` >> qabbrev_tac `RU = r * U` >> decide_tac);
val n_over = save_thm ("n_over", top_thm ());
val _ = drop ();
Theorem e_not_max:
  E < 255 ==> (n2w E : word8) <> UINT_MAXw
Proof
  strip_tac >> `(-1w : word8) = n2w 255` by EVAL_TAC >> `E MOD 256 = E` by (irule LESS_MOD >> decide_tac) >> `UINT_MAXw = (n2w 255 : word8)` by EVAL_TAC >> pop_assum SUBST1_TAC >> simp_tac (srw_ss()) [] >> decide_tac
QED

Theorem pw_g[local]:
  2 pow (j + e) / 2 pow 512 = &(2 ** j) * (2 pow e / 2r pow 512)
Proof
  rewrite_tac[REAL_POW_ADD, REAL_OF_NUM_POW, real_div, REAL_MUL_ASSOC] >> rewrite_tac[EXP_ADD, GSYM REAL_OF_NUM_MUL]
QED
Theorem div512[local]:
  (&a / 2 pow 512 <= &b / 2r pow 512 <=> a <= b) /\ (&a / 2 pow 512 < &b / 2r pow 512 <=> a < b)
Proof
  `0 < 2r pow 512` by simp[] >> simp[REAL_LE_RDIV_EQ, REAL_LT_RDIV_EQ, REAL_DIV_RMUL]
QED
Theorem real_of_if[local]:
  (if E = 0 then &f * 2 pow 363 else &(2 ** 23 + f) * 2 pow (E + 362)) =
  (&(if E = 0 then f * 2 ** 363 else (2 ** 23 + f) * 2 ** (E + 362)) : real)
Proof
  Cases_on `E = 0` >> asm_rewrite_tac[GSYM REAL_OF_NUM_MUL, REAL_OF_NUM_POW]
QED
Theorem sgn_word[local]:
  ((if s then 1w else 0w : word1) = 0w \/ (if s then 1w else 0w : word1) = 1w) /\
  ((if (if s then 1w else 0w : word1) = 1w then -1 else 1r) = if s then -1 else 1)
Proof
  Cases_on `s` >> EVAL_TAC
QED
g `^(hq H) /\ 0 < N /\ N < 255 * 2 ** 23 ==>
   round roundTiesToEven ((if s then -1 else 1) * ((&q + d) * (2 pow e / 2 pow 512))) : (23,8) float =
   <| Sign := (if s then 1w else 0w); Exponent := n2w (N DIV 2 ** 23); Significand := n2w (N MOD 2 ** 23) |>`;
e (strip_tac >> qabbrev_tac `E = N DIV 2 ** 23` >> qabbrev_tac `f = N MOD 2 ** 23` >>
   mp_tac n_fields >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[markerTheory.Abbrev_def]) >> strip_tac >>
   mp_tac y_facts >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac);
e (RULE_ASSUM_TAC (REWRITE_RULE [EVAL ``2n ** 23``, EVAL ``2n ** 24``]));
e (`r <= r1 /\ r1 <= r + 1 /\ (up <=> r1 = r + 1)` by (Cases_on `up` >> qpat_x_assum `r1 = _` (fn th => rewrite_tac[th]) >> decide_tac));
e (`r1 < 8388608 ==> u = 363` by (rpt strip_tac >> CCONTR_TAC >> `363 < u` by decide_tac >> res_tac >> decide_tac));

e (mp_tac n_thresh >> rewrite_tac[EVAL ``2n ** 23``, EVAL ``2n ** 24``, EVAL ``2n ** 25``]);
e (impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >> strip_tac);
e (`&(2 ** sh) < 2 * (&q + d)` by (`1 <= r \/ up` suffices_by metis_tac[] >> CCONTR_TAC >> `r = 0 /\ r1 = 0` by (fs[] >> decide_tac) >> `363 < u` by decide_tac >> res_tac >> decide_tac));
e (qabbrev_tac `G = 2 pow e / 2r pow 512` >> `0 < G` by simp[Abbr `G`, REAL_LT_DIV]);
e (qabbrev_tac `y = <|Sign := (if s then 1w else 0w); Exponent := (n2w E : word8); Significand := (n2w f : 23 word)|>`);
e (`y.Exponent = n2w E /\ y.Significand = n2w f` by (qunabbrev_tac `y` >> rewrite_tac[binary_ieeeTheory.float_accfupds, combinTheory.K_THM]));
e (`((n2w f : 23 word) = 0w <=> f = 0) /\ ((n2w E : word8) = 1w <=> E = 1) /\ (word_lsb (n2w f : 23 word) <=> ODD f)` by
      (qpat_x_assum `f < _` mp_tac >> qpat_x_assum `E < _` mp_tac >> simp_tac (srw_ss()) [wordsTheory.word_lsb_n2w] >>
       rpt strip_tac >> `E MOD 256 = E` by (irule LESS_MOD >> decide_tac) >> pop_assum (fn th => rewrite_tac[th])));
e (sg `float_value y = Float ((if s then -1 else 1) * (&(r1 * 2 ** sh) * G : real))`);
e (`y.Exponent <> UINT_MAXw` by (asm_rewrite_tac[] >> irule e_not_max >> first_assum ACCEPT_TAC));
e (rewrite_tac[float_value_def] >> qpat_x_assum `y.Exponent <> _` (fn th => rewrite_tac[th]) >> AP_TERM_TAC);
e (qpat_x_assum `Abbrev (y = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
   qspec_then `if s then 1w else 0w` mp_tac (Q.GEN `s` fp32_value) >>
   impl_tac >- (rewrite_tac[sgn_word, EVAL ``2n ** 23``] >> conj_tac >> first_assum ACCEPT_TAC) >>
   disch_then SUBST1_TAC >> rewrite_tac[sgn_word, real_of_if, EVAL ``2n ** 23``]);
e (qpat_x_assum `(if E = 0 then _ else _) = r1 * _` (fn th => rewrite_tac[th]) >>
   qpat_x_assum `u = sh + e` (fn th => rewrite_tac[th]) >> qunabbrev_tac `G` >> rewrite_tac[cj 2 nat_real_scale]);
e (sg `ULP (y.Exponent,(:23)) = &(if r1 = 16777216 then 2 * 2 ** sh else 2 ** sh) * G`);
e (qpat_x_assum `y.Exponent = _` (fn th => rewrite_tac[th]));
e (`E < 256` by decide_tac >> drule ULP_value >> disch_then (fn th => rewrite_tac[th]));
e (qpat_x_assum `(if E = 0 then 363 else _) = _` (fn th => rewrite_tac[th]));
e (qpat_x_assum `u = sh + e` (fn th => rewrite_tac[th]) >> qunabbrev_tac `G`);
e (Cases_on `r1 = 16777216` >> asm_rewrite_tac[] >>
   TRY (`sh + e + 1 = (sh + 1) + e` by decide_tac >> pop_assum SUBST1_TAC) >> rewrite_tac[pw_g, GSYM ADD1, EXP]);
e (`ulp (:23 # 8) <= &(2 ** sh) * G` by
     (rewrite_tac[ulp_value] >> qunabbrev_tac `G` >>
      `&(2 ** sh) * (2 pow e / 2 pow 512) = &(1 * 2 ** (sh + e)) / 2r pow 512` by rewrite_tac[cj 2 nat_real_scale, MULT_CLAUSES] >>
      pop_assum (fn th => rewrite_tac[th]) >> rewrite_tac[div512, MULT_CLAUSES] >>
      `363 <= sh + e` by decide_tac >> simp_tac arith_ss [EXP_BASE_LE_MONO] >> decide_tac));
e (`threshold (:23 # 8) = &((2 ** 25 - 1) * 2 ** k) * G` by
     (rewrite_tac[threshold_value] >> `615 = k + e` by decide_tac >> pop_assum (fn th => rewrite_tac[th]) >>
      qunabbrev_tac `G` >> rewrite_tac[cj 2 nat_real_scale]));
e (qabbrev_tac `Y = &q + d : real` >> qabbrev_tac `R1 = &(r1 * 2 ** sh) : real` >>
   `0 <= Y /\ 0 <= R1` by (qunabbrev_tac `Y` >> qunabbrev_tac `R1` >> rewrite_tac[REAL_POS] >> irule REAL_LE_ADD >> rewrite_tac[REAL_POS] >> first_assum ACCEPT_TAC) >>
   `0 <= Y * G /\ 0 <= R1 * G` by (conj_tac >> irule REAL_LE_MUL >> asm_rewrite_tac[] >> irule REAL_LT_IMP_LE >> first_assum ACCEPT_TAC) >>
   `abs ((if s then -1 else 1) * (R1 * G)) = R1 * G /\ abs ((if s then -1 else 1) * (Y * G)) = Y * G /\
    abs ((if s then -1 else 1) * (R1 * G) - (if s then -1 else 1) * (Y * G)) = abs (R1 - Y) * G` by
      metis_tac[abs_sgn, scale_lemmas]);
fun asmr qs = MAP_EVERY (fn q => qpat_assum q (fn th => rewrite_tac[th])) qs;
val Tcast = `&(r1 * 2 ** sh) <= (&((33554432 - 1) * 2 ** k) : real)`;
e (`R1 <= &((33554432 - 1) * 2 ** k)` by (qunabbrev_tac `R1` >> rewrite_tac[REAL_OF_NUM_LE] >> first_assum ACCEPT_TAC) >>
   Cases_on `r1 = 16777216`);
(* carry *)
e (`f = 0 /\ E <> 1 /\ up` by metis_tac[] >> irule round_roundTiesToEven0);
val ylt = `Y < R1` by (qpat_x_assum `up ==> Y < R1` irule >> first_assum ACCEPT_TAC);
e (rpt conj_tac);
e (asmr [`y.Exponent = _`, `_ = 1w <=> _`] >> first_assum ACCEPT_TAC);
e (asmr [`y.Significand = _`, `_ = 0w <=> _`] >> first_assum ACCEPT_TAC);
e (asmr [`abs _ = Y * G`, `threshold _ = _`] >> qpat_assum `0 < G` (fn th => rewrite_tac[MATCH_MP le_rmul2 th, EVAL ``2n ** 25``]) >>
       ylt >> irule REAL_LTE_TRANS >> qexists_tac `R1` >> conj_tac >> first_assum ACCEPT_TAC);
e (asmr [`abs _ = Y * G`] >> irule REAL_LET_TRANS >> qexists_tac `&(2 ** sh) * G`);
e (conj_tac);
val ulp_tac = FIRST [first_assum ACCEPT_TAC,
  qpat_assum `0 < G` (fn th => rewrite_tac[MATCH_MP le_rmul2 th]) >> first_assum ACCEPT_TAC];
e ulp_tac;
e ulp_tac;
e (qexists_tac `(if s then -1 else 1) * (R1 * G)` >> asmr [`abs _ = R1 * G`, `abs _ = Y * G`, `abs (_ - _) = _`, `ULP _ = _`] >>
   qpat_assum `0 < G` (fn th => rewrite_tac[MATCH_MP le_rmul2 th, REAL_NOT_LE]));
e (qpat_assum `r1 = 16777216` (fn th => rewrite_tac[th]) >> rpt conj_tac
   >- (qpat_x_assum `up ==> Y < R1` irule >> first_assum ACCEPT_TAC)
   >- first_assum ACCEPT_TAC >>
   rewrite_tac[GSYM REAL_MUL] >> qpat_x_assum `2 * abs _ <= _` mp_tac >> REAL_ARITH_TAC);
e (irule round_roundTiesToEven);
e (conj_tac);
e (asmr [`abs _ = Y * G`, `threshold _ = _`] >> qpat_assum `0 < G` (fn th => rewrite_tac[MATCH_MP le_rmul2 th, EVAL ``2n ** 25``]) >>
   ASM_CASES_TAC ``up:bool`` >-
     (`Y < R1` by (qpat_x_assum `up ==> Y < R1` irule >> first_assum ACCEPT_TAC) >>
      irule REAL_LTE_TRANS >> qexists_tac `R1` >> conj_tac >> first_assum ACCEPT_TAC) >>
   `r1 < 16777216` by decide_tac >>
   qpat_x_assum `~up ==> 2 * Y <= _ /\ _` mp_tac >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
   qpat_x_assum `r1 < 16777216 ==> _` mp_tac >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
   `&((2 * r1 + 1) * 2 ** sh) <= (&(2 * (33554432 - 1) * 2 ** k) : real)` by (rewrite_tac[REAL_OF_NUM_LE] >> first_assum ACCEPT_TAC) >>
   `r1 <> 16777216 - 1 ==> &((2 * r1 + 1) * 2 ** sh) < (&(2 * (33554432 - 1) * 2 ** k) : real)` by
      (rewrite_tac[REAL_OF_NUM_LT] >> first_assum ACCEPT_TAC) >>
   `&(2 * (33554432 - 1) * 2 ** k) = 2 * (&((33554432 - 1) * 2 ** k) : real)` by rewrite_tac[GSYM REAL_MUL, REAL_MUL_ASSOC] >>
   pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
   Cases_on `r1 = 16777216 - 1` >-
     (`ODD r1` by (pop_assum SUBST1_TAC >> EVAL_TAC) >> res_tac >>
      qpat_x_assum `2 * Y < _` mp_tac >> qpat_x_assum `&((2 * r1 + 1) * _) <= _` mp_tac >> REAL_ARITH_TAC) >>
   res_tac >> qpat_x_assum `2 * Y <= _` mp_tac >> qpat_x_assum `&((2 * r1 + 1) * _) < _` mp_tac >> REAL_ARITH_TAC);
e (conj_tac);
e (asmr [`abs _ = Y * G`] >> irule REAL_LET_TRANS >> qexists_tac `&(2 ** sh) * G` >> conj_tac >> ulp_tac);
e (qexists_tac `(if s then -1 else 1) * (R1 * G)` >>
   asmr [`abs _ = R1 * G`, `abs _ = Y * G`, `abs (_ - _) = _`, `ULP _ = _`, `y.Significand = _`, `y.Exponent = _`,
         `_ = 0w <=> _`, `_ = 1w <=> _`, `word_lsb _ <=> _`, `r1 <> _`] >>
   qpat_assum `0 < G` (fn th => rewrite_tac[MATCH_MP le_rmul2 th]) >> rpt conj_tac);
e (first_assum ACCEPT_TAC);
e (strip_tac >> qpat_x_assum `~up ==> R1 <= Y` irule >>
   `r1 = 16777216 \/ r1 = r /\ ~up` by (qpat_x_assum `f = 0 /\ E <> 1 ==> _` irule >> conj_tac >> first_assum ACCEPT_TAC) >>
   pop_assum mp_tac >> qpat_x_assum `r1 <> 16777216` mp_tac >> tautLib.TAUT_TAC);
e (strip_tac >> `EVEN r1` by (qpat_x_assum `_ = _ ==> EVEN r1` irule >> first_assum ACCEPT_TAC) >>
   qpat_x_assum `ODD f <=> _` (fn th => rewrite_tac[th]) >> pop_assum mp_tac >> rewrite_tac[EVEN_ODD]);
e (first_assum ACCEPT_TAC);
val case_mid = save_thm ("case_mid", top_thm ());
val _ = drop ();
Theorem small_n2w[local]:
  (E < 256 ==> ((n2w E : word8) = 0w <=> E = 0)) /\ (f < 8388608 ==> ((n2w f : 23 word) = 0w <=> f = 0))
Proof
  rpt strip_tac >> simp_tac (srw_ss()) [] >> asm_simp_tac arith_ss [LESS_MOD]
QED
g `^(hq H) ==>
   float_round roundTiesToEven toneg ((if s then -1 else 1) * ((&q + d) * (2 pow e / 2 pow 512))) : (23,8) float =
     if N = 0 then (if toneg then float_minus_zero (:23 # 8) else float_plus_zero (:23 # 8))
     else fp32_to_float (n2w (if s then 2 ** 31 + MIN N 0x7F800000 else MIN N 0x7F800000))`;
e (strip_tac >> Cases_on `N = 0`);
(* zero *)
e (qpat_assum `N = 0` (fn th => rewrite_tac[th]) >>
   `2 * abs ((if s then -1 else 1) * ((&q + d) * (2 pow e / 2 pow 512))) <= ulp (:23 # 8)` by
     (mp_tac case_zero >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> rewrite_tac[]) >>
   Cases_on `toneg` >> rewrite_tac[] >| [irule round_roundTiesToEven_is_minus_zero, irule round_roundTiesToEven_is_plus_zero] >>
   first_assum ACCEPT_TAC);
e (qpat_assum `N <> 0` (fn th => rewrite_tac[th]) >> Cases_on `255 * 2 ** 23 <= N`);
(* overflow *)
e (`MIN N 2139095040 = 2139095040` by (rewrite_tac[MIN_DEF] >> qpat_x_assum `255 * _ <= N` mp_tac >> rewrite_tac[EVAL ``2n ** 23``] >> decide_tac) >>
   pop_assum (fn th => rewrite_tac[th]) >>
   `(2 ** 25 - 1) * 2 ** 615 <= q * 2 ** e` by (mp_tac n_over >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> rewrite_tac[]) >>
   `0 < 2 pow e / 2r pow 512` by simp_tac std_ss [REAL_LT_DIV, REAL_POW_LT, REAL_ARITH ``0r < 2``]);
e (sg `threshold (:23 # 8) <= (&q + d) * (2 pow e / 2 pow 512)`);
e (rewrite_tac[threshold_value] >> irule REAL_LE_TRANS >> qexists_tac `&(q * 2 ** e) / 2 pow 512`);
e (conj_tac);
e (rewrite_tac[div512]);
e (first_assum ACCEPT_TAC);
e (rewrite_tac[cj 1 nat_real_scale]);
e (qpat_assum `0 < 2 pow e / _` (fn th => rewrite_tac[MATCH_MP le_rmul2 th]) >> qpat_x_assum `0 <= d` mp_tac >> REAL_ARITH_TAC);
e (Cases_on `s` >> rewrite_tac[float_round_def, LET_THM] >> BETA_TAC >| [
     `round roundTiesToEven (-1 * ((&q + d) * (2 pow e / 2 pow 512))) = float_minus_infinity (:23 # 8)` by
        (irule round_roundTiesToEven_minus_infinity >> qpat_x_assum `threshold _ <= _` mp_tac >> REAL_ARITH_TAC),
     `round roundTiesToEven (1 * ((&q + d) * (2 pow e / 2 pow 512))) = float_plus_infinity (:23 # 8)` by
        (irule round_roundTiesToEven_plus_infinity >> qpat_x_assum `threshold _ <= _` mp_tac >> REAL_ARITH_TAC)] >>
   pop_assum (fn th => rewrite_tac[th]) >> rewrite_tac[inf_bits, EVAL ``2n ** 31``, infinity_properties]);
e (`N < 255 * 2 ** 23 /\ 0 < N` by decide_tac >>
   `MIN N 2139095040 = N` by (rewrite_tac[MIN_DEF] >> qpat_x_assum `N < _` mp_tac >> rewrite_tac[EVAL ``2n ** 23``] >> decide_tac) >>
   pop_assum (fn th => rewrite_tac[th]) >>
   mp_tac case_mid >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
   qabbrev_tac `E = N DIV 2 ** 23` >> qabbrev_tac `f = N MOD 2 ** 23` >>
   `E < 255 /\ f < 2 ** 23 /\ N = E * 2 ** 23 + f` by (mp_tac n_divmod >> impl_tac >- (qunabbrev_tac `E` >> qunabbrev_tac `f` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rewrite_tac[]) >> rewrite_tac[]));
e (`fp32_to_float (n2w (if s then 2 ** 31 + N else N)) = <|Sign := if s then 1w else 0w; Exponent := n2w E; Significand := n2w f|>` by
     (qpat_assum `N = E * _ + _` SUBST1_TAC >> mp_tac fp32_fields >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
      strip_tac >> Cases_on `s` >> rewrite_tac[ADD_ASSOC] >> first_assum ACCEPT_TAC) >>
   pop_assum (fn th => rewrite_tac[th]) >> irule float_round_non_zero >> conj_tac >- first_assum ACCEPT_TAC >>
   `E < 256 /\ f < 8388608` by (qpat_x_assum `f < _` mp_tac >> rewrite_tac[EVAL ``2n ** 23``] >> decide_tac) >>
   `(n2w E : word8) = 0w <=> E = 0` by (irule (cj 1 small_n2w) >> first_assum ACCEPT_TAC) >>
   `(n2w f : 23 word) = 0w <=> f = 0` by (irule (cj 2 small_n2w) >> first_assum ACCEPT_TAC) >>
   qpat_x_assum `(n2w E : word8) = _ <=> _` (fn th => rewrite_tac[th]) >>
   qpat_x_assum `(n2w f : 23 word) = _ <=> _` (fn th => rewrite_tac[th]) >>
   qpat_x_assum `N = E * _ + _` mp_tac >> qpat_x_assum `N <> 0` mp_tac >> rewrite_tac[EVAL ``2n ** 23``] >> decide_tac);
val round_core = save_thm ("round_core", top_thm ());
val _ = drop ();

(* ---- The rounder as gpuops.pnk computes it ---- *)

Definition rnd_spec_def:
  rnd_spec (q:num) sk (e:num) =
    let k = (if sk then 0 else 62 - LOG2 q) in
    let q1 = q * 2 ** k in
    let e1 = e - k in
    let u = MAX (e1 + LOG2 q1 - 23) 363 in
    let sh = u - e1 in
    if 64 <= sh then 0 else
    let r = q1 DIV 2 ** sh in
    let rm = q1 MOD 2 ** sh in
    let half = 2 ** (sh - 1) in
    let r1 = r + (if half < rm \/ (rm = half /\ (sk \/ ODD r)) then 1 else 0) in
      MIN ((u - 363) * 2 ** 23 + r1) 0x7F800000
End
Theorem log2_prop[local]:
  0 < n ==> 2 ** LOG2 n <= n /\ n < 2 ** SUC (LOG2 n)
Proof
  rewrite_tac[bitTheory.LOG2_def] >> metis_tac[LOG2_PROPERTY]
QED
Theorem log2_mult[local]:
  0 < n ==> LOG2 (n * 2 ** m) = LOG2 n + m
Proof
  rewrite_tac[bitTheory.LOG2_def] >> metis_tac[LOG2_MULT_EXP]
QED
g `0 < q /\ q < 2 ** 63 /\ (sk ==> 2 ** 25 <= q) /\ 62 <= e ==>
   let k = (if sk then 0 else 62 - LOG2 q) in
   0 < q * 2 ** k /\ q * 2 ** k < 2 ** 63 /\ 24 <= LOG2 (q * 2 ** k) /\ k <= e /\ (~sk ==> LOG2 (q * 2 ** k) = 62)`;
e (strip_tac >> simp_tac std_ss [LET_THM] >>
   `2 ** LOG2 q <= q /\ q < 2 ** SUC (LOG2 q)` by (irule log2_prop >> first_assum ACCEPT_TAC) >> qabbrev_tac `L = LOG2 q` >>
   `L < 63` by (`2n ** L < 2 ** 63` by metis_tac[LESS_EQ_LESS_TRANS] >> fs[EXP_BASE_LT_MONO]) >>
   Cases_on `sk` >> simp_tac std_ss [EXP, MULT_RIGHT_1]);
e (`2 ** 25 <= q` by (qpat_x_assum `T ==> _` mp_tac >> rewrite_tac[]) >>
   `25 <= LOG2 q` by (irule (cj 1 bitTheory.TWOEXP_LE_IMP_LE_LOG2) >> first_assum ACCEPT_TAC) >>
   rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac >> qpat_x_assum `q < 2 ** 63` mp_tac >> EVAL_TAC);
e (`LOG2 (q * 2 ** (62 - L)) = 62` by (qunabbrev_tac `L` >> simp[log2_mult]) >>
   asm_rewrite_tac[] >> rpt conj_tac >> TRY decide_tac);
e (`2n ** SUC L * 2 ** (62 - L) = 2 ** 63` by (rewrite_tac[GSYM EXP_ADD] >> AP_TERM_TAC >> decide_tac) >>
   `q * 2 ** (62 - L) < 2 ** SUC L * 2 ** (62 - L)` by (qpat_x_assum `q < 2 ** SUC L` mp_tac >> simp_tac arith_ss [LT_MULT_RCANCEL]) >>
   pop_assum mp_tac >> pop_assum (fn th => rewrite_tac[th]) >> EVAL_TAC);
val norm_ok = save_thm ("norm_ok", top_thm ());
val _ = drop ();
g `0 < q /\ q < 2 ** 63 /\ (sk ==> 2 ** 25 <= q) /\ 62 <= e /\ 0 <= (d:real) /\ d < 1 /\ (sk <=> d <> 0) ==>
   float_round roundTiesToEven toneg ((if s then -1 else 1) * ((&q + d) * (2 pow e / 2 pow 512))) : (23,8) float =
   if rnd_spec q sk e = 0 then (if toneg then float_minus_zero (:23 # 8) else float_plus_zero (:23 # 8))
   else fp32_to_float (n2w (if s then 2 ** 31 + rnd_spec q sk e else rnd_spec q sk e))`;
e (strip_tac >> mp_tac norm_ok >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp_tac std_ss [LET_THM] >> strip_tac >>
   qabbrev_tac `k = if sk then 0 else 62 - LOG2 q` >> qabbrev_tac `q1 = q * 2 ** k` >> qabbrev_tac `e1 = e - k`);
e (sg `(&q + d) * (2 pow e / 2 pow 512) = (&q1 + d) * (2 pow e1 / 2r pow 512)`);
e (qunabbrev_tac `q1` >> qunabbrev_tac `e1` >> Cases_on `sk`);
e (`k = 0` by simp[Abbr `k`] >> pop_assum (fn th => rewrite_tac[th, EXP, MULT_RIGHT_1, SUB_0]));
e (`d = 0` by metis_tac[] >> pop_assum (fn th => rewrite_tac[th, REAL_ADD_RID]) >> `e = k + (e - k)` by decide_tac >>
   pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
   rewrite_tac[REAL_POW_ADD, GSYM REAL_OF_NUM_MUL, real_div, REAL_MUL_ASSOC] >> rewrite_tac[REAL_OF_NUM_POW]);
e (pop_assum (fn th => rewrite_tac[th]) >> rewrite_tac[rnd_spec_def] >> simp_tac std_ss [LET_THM] >>
   qpat_x_assum `Abbrev (k = _)` (fn th => assume_tac th >> rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] (GSYM th)]) >>
   qpat_x_assum `Abbrev (q1 = _)` (fn th => assume_tac th >> rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] (GSYM th)]) >>
   qpat_x_assum `Abbrev (e1 = _)` (fn th => assume_tac th >> rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] (GSYM th)]));
e (rewrite_tac[GSYM (EVAL ``2n ** 23``), GSYM (EVAL ``2n ** 31``)] >>
   qabbrev_tac `u = MAX (e1 + LOG2 q1 - 23) 363` >> qabbrev_tac `sh = u - e1` >> qabbrev_tac `r = q1 DIV 2 ** sh` >>
   qabbrev_tac `rm = q1 MOD 2 ** sh` >> qabbrev_tac `half = 2n ** (sh - 1)` >>
   qabbrev_tac `up = (half < rm \/ (rm = half /\ (sk \/ ODD r)))` >> qabbrev_tac `r1 = r + if up then 1 else 0` >>
   qabbrev_tac `N = (u - 363) * 2 ** 23 + r1`);
e (`24 <= LOG2 q1 /\ 0 < q1 /\ q1 < 2 ** 63` by (qunabbrev_tac `q1` >> rewrite_tac[EVAL ``2n ** 63``] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp_tac arith_ss [] >> first_assum ACCEPT_TAC) >>
   `2 ** LOG2 q1 <= q1 /\ q1 < 2 ** SUC (LOG2 q1)` by (irule log2_prop >> first_assum ACCEPT_TAC) >>
   qabbrev_tac `p = LOG2 q1` >>
   `e1 + p - 23 <= u /\ 363 <= u /\ (363 < u ==> u = e1 + p - 23)` by (qunabbrev_tac `u` >> rw[MAX_DEF]) >>
   `1 <= sh /\ u = sh + e1 /\ p <= sh + 23` by (qunabbrev_tac `sh` >> decide_tac) >>
   `0 < 2n ** sh` by simp_tac arith_ss [] >>
   `q1 = r * 2 ** sh + rm /\ rm < 2 ** sh` by (qunabbrev_tac `r` >> qunabbrev_tac `rm` >> metis_tac[DIVISION]) >>
   `2 * half = 2 ** sh` by (qunabbrev_tac `half` >> `sh = SUC (sh - 1)` by decide_tac >>
      pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >> rewrite_tac[EXP]));
e (sg `r < 2 ** 24`);
e (qunabbrev_tac `r` >> simp_tac arith_ss [DIV_LT_X]);
e (`2n ** SUC p <= 2 ** (24 + sh)` by (simp_tac arith_ss [EXP_BASE_LE_MONO] >> decide_tac) >>
   `2n ** (24 + sh) = 16777216 * 2 ** sh` by rewrite_tac[EXP_ADD, EVAL ``2n ** 24``] >>
   qpat_x_assum `q1 < 2 ** SUC p` mp_tac >> pop_assum mp_tac >> pop_assum mp_tac >>
   qabbrev_tac `A = 2n ** SUC p` >> qabbrev_tac `B = 2n ** (24 + sh)` >> qabbrev_tac `C = 2n ** sh` >> decide_tac);
e (`363 < u ==> 2 ** 23 <= r` by
     (strip_tac >> `sh + 23 = p` by decide_tac >> qunabbrev_tac `r` >> qpat_assum `0 < 2n ** sh` (fn th => rewrite_tac[MATCH_MP X_LE_DIV th]) >>
      `2n ** 23 * 2 ** sh = 2 ** p` by (rewrite_tac[GSYM EXP_ADD] >> AP_TERM_TAC >> decide_tac) >>
      pop_assum (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC));
e (mp_tac (Q.INST [`q` |-> `q1`, `e` |-> `e1`] round_core) >> impl_tac);
e (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (first_assum (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def])));
e (disch_then (fn th => rewrite_tac[th]) >> `MIN N 2139095040 = 0 <=> N = 0` by (rewrite_tac[MIN_DEF] >> rw[]) >>
   Cases_on `64 <= sh` >> pop_assum (fn th => assume_tac th >> rewrite_tac[th]) >> qpat_assum `MIN _ _ = 0 <=> _` (fn th => rewrite_tac[th]));
e (`p < 63` by (`2n ** p < 2 ** 63` by (irule LESS_EQ_LESS_TRANS >> qexists_tac `q1` >> conj_tac >> first_assum ACCEPT_TAC) >>
                 pop_assum mp_tac >> rewrite_tac[MATCH_MP EXP_BASE_LT_MONO (DECIDE ``1n < 2``)]) >>
   `u = 363` by decide_tac >>
   `2n ** 63 <= 2 ** sh /\ 2n ** 63 <= half` by (qunabbrev_tac `half` >> rewrite_tac[MATCH_MP EXP_BASE_LE_MONO (DECIDE ``1n < 2``)] >> decide_tac) >>
   `r = 0 /\ rm = q1` by (qunabbrev_tac `r` >> qunabbrev_tac `rm` >> conj_tac >>
       TRY (irule LESS_DIV_EQ_ZERO) >> TRY (irule LESS_MOD) >> decide_tac) >>
   `~up` by (qunabbrev_tac `up` >> qpat_x_assum `rm = q1` SUBST1_TAC >> qpat_x_assum `q1 < 2 ** 63` mp_tac >>
             qpat_x_assum `2n ** 63 <= half` mp_tac >> rewrite_tac[DE_MORGAN_THM] >> decide_tac) >>
   `N = 0` by (qunabbrev_tac `N` >> qunabbrev_tac `r1` >> qpat_x_assum `~up` (fn th => rewrite_tac[th]) >>
               qpat_x_assum `r = 0` SUBST1_TAC >> qpat_x_assum `u = 363` SUBST1_TAC >> EVAL_TAC) >>
   pop_assum (fn th => rewrite_tac[th]));
val rnd_spec_round = save_thm ("rnd_spec_round", top_thm ());

val _ = drop ();
