(* The VM's arithmetic helpers, as words: what mulhu, cadd, csub and cmul in vm.pnk compute, proved equal to alu_eval. Nothing here is
   about Pancake; helpersScript.sml shows each body computes these expressions. *)
Theory arith
Ancestors
  machine integer_word
Libs
  wordsLib blastLib intLib

open arithmeticTheory wordsTheory bitTheory;
val expand = prove(``(x1 * E + x0) * (y1 * E + y0) = (x1 * y1) * (E * E) + (x0 * y1) * E + (x1 * y0) * E + x0 * y0:num``,
  simp[LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >> metis_tac[MULT_ASSOC, MULT_COMM, ADD_ASSOC, ADD_COMM]);
val hi_parts = prove(``x0 < 2 ** 32 /\ y0 < 2 ** 32 ==>
  ((x1 * 2 ** 32 + x0) * (y1 * 2 ** 32 + y0)) DIV 2 ** 64 =
  x1 * y1 + (x0 * y1) DIV 2 ** 32 + (x1 * y0) DIV 2 ** 32 +
  ((x0 * y0) DIV 2 ** 32 + (x0 * y1) MOD 2 ** 32 + (x1 * y0) MOD 2 ** 32) DIV 2 ** 32``,
  strip_tac >> rewrite_tac[expand] >>
  qabbrev_tac `P11 = x1 * y1` >> qabbrev_tac `P01 = x0 * y1` >> qabbrev_tac `P10 = x1 * y0` >> qabbrev_tac `P00 = x0 * y0` >>
  qabbrev_tac `Dm = (P00 DIV 2 ** 32 + P01 MOD 2 ** 32 + P10 MOD 2 ** 32)` >>
  `!k:num. k = k DIV 2 ** 32 * 2 ** 32 + k MOD 2 ** 32` by (gen_tac >> irule (CONJUNCT1 (SPEC_ALL (MATCH_MP DIVISION (EQT_ELIM (EVAL ``0n < 2 ** 32``)))))) >>
  `P00 = P00 DIV 2 ** 32 * 2 ** 32 + P00 MOD 2 ** 32 /\ P01 = P01 DIV 2 ** 32 * 2 ** 32 + P01 MOD 2 ** 32 /\
   P10 = P10 DIV 2 ** 32 * 2 ** 32 + P10 MOD 2 ** 32 /\ Dm = Dm DIV 2 ** 32 * 2 ** 32 + Dm MOD 2 ** 32` by metis_tac[] >>
  pop_assum kall_tac >>
  `P00 MOD 2 ** 32 < 2 ** 32 /\ Dm MOD 2 ** 32 < 2 ** 32` by simp[] >>
  irule DIV_UNIQUE >> qexists_tac `Dm MOD 2 ** 32 * 2 ** 32 + P00 MOD 2 ** 32` >>
  qunabbrev_tac `Dm` >>
  qabbrev_tac `a = P00 DIV 2 ** 32` >> qabbrev_tac `b = P00 MOD 2 ** 32` >>
  qabbrev_tac `c = P01 DIV 2 ** 32` >> qabbrev_tac `d = P01 MOD 2 ** 32` >>
  qabbrev_tac `f = P10 DIV 2 ** 32` >> qabbrev_tac `g = P10 MOD 2 ** 32` >>
  qabbrev_tac `h = (a + d + g) DIV 2 ** 32` >> qabbrev_tac `k = (a + d + g) MOD 2 ** 32` >>
  `a + d + g = h * 2 ** 32 + k` by (qunabbrev_tac `h` >> qunabbrev_tac `k` >> first_x_assum (qspec_then `a + d + g` ACCEPT_TAC)) >>
  rpt (qpat_x_assum `_ = _` mp_tac) >> simp[] >> rpt strip_tac >> fs[] >> decide_tac);
val L1 = prove(``!x:word64. x && 4294967295w = n2w (w2n x MOD 2 ** 32)``,
  gen_tac >> Cases_on `x` >> simp[] >> `4294967295w = n2w (2 ** 32 - 1) : word64` by simp[] >> pop_assum SUBST1_TAC >>
  simp[WORD_AND_EXP_SUB1]);
val L2 = prove(``!x:word64. x >>> 32 = n2w (w2n x DIV 2 ** 32)``,
  gen_tac >> `w2n (x >>> 32) = w2n x DIV 2 ** 32` by simp[w2n_lsr] >> metis_tac[n2w_w2n]);
val L1n = prove(``!a. n2w a && 4294967295w = n2w (a MOD 2 ** 32) : word64``,
  gen_tac >> `4294967295w = n2w (2 ** 32 - 1) : word64` by simp[] >> pop_assum SUBST1_TAC >> simp[WORD_AND_EXP_SUB1]);
val L2n = prove(``!a. a < 2 ** 64 ==> n2w a >>> 32 = n2w (a DIV 2 ** 32) : word64``,
  rpt strip_tac >> fs[L2]);
val mul_lt = prove(``!a b:num. a < 2 ** 32 /\ b < 2 ** 32 ==> a * b < 2 ** 64``,
  rpt strip_tac >> `a * b <= 4294967295 * 4294967295` by (irule LESS_MONO_MULT2 >> fs[]) >> fs[]);
val sum3 = prove(``!a b c:num. a < 2 ** 32 /\ b < 2 ** 32 /\ c < 2 ** 32 ==> a + b + c < 2 ** 64``, simp[]);
val split32 = prove(``!k:num. k = k DIV 2 ** 32 * 2 ** 32 + k MOD 2 ** 32``,
  gen_tac >> irule (CONJUNCT1 (SPEC_ALL (MATCH_MP DIVISION (EQT_ELIM (EVAL ``0n < 2 ** 32``))))));
val mulhu_w = prove(``!x y : word64.
  let x0 = x && 4294967295w in let x1 = x >>> 32 in let y0 = y && 4294967295w in let y1 = y >>> 32 in
  let p00 = x0 * y0 in let p01 = x0 * y1 in let p10 = x1 * y0 in let p11 = x1 * y1 in
  let mid = (p00 >>> 32) + (p01 && 4294967295w) + (p10 && 4294967295w) in
  p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32) = n2w ((w2n x * w2n y) DIV 2 ** 64)``,
  rpt gen_tac >> simp_tac std_ss [LET_THM, L1, L2] >>
  qabbrev_tac `X = w2n x` >> qabbrev_tac `Y = w2n y` >>
  `X < 2 ** 64 /\ Y < 2 ** 64` by (mp_tac (Q.ISPEC `x:word64` w2n_lt) >> mp_tac (Q.ISPEC `y:word64` w2n_lt) >> simp[Abbr`X`, Abbr`Y`]) >>
  `X MOD 2 ** 32 < 2 ** 32 /\ Y MOD 2 ** 32 < 2 ** 32 /\ X DIV 2 ** 32 < 2 ** 32 /\ Y DIV 2 ** 32 < 2 ** 32` by fs[DIV_LT_X] >>
  qabbrev_tac `x0 = X MOD 2 ** 32` >> qabbrev_tac `x1 = X DIV 2 ** 32` >>
  qabbrev_tac `y0 = Y MOD 2 ** 32` >> qabbrev_tac `y1 = Y DIV 2 ** 32` >>
  `x0 * y0 < 2 ** 64 /\ x0 * y1 < 2 ** 64 /\ x1 * y0 < 2 ** 64 /\ x1 * y1 < 2 ** 64` by simp[mul_lt] >>
  `(x0 * y0) DIV 2 ** 32 < 2 ** 32` by fs[DIV_LT_X] >>
  `(x0 * y0) DIV 2 ** 32 + (x0 * y1) MOD 2 ** 32 + (x1 * y0) MOD 2 ** 32 < 2 ** 64` by (
     irule sum3 >> simp[] >> first_assum ACCEPT_TAC) >>
  simp_tac std_ss [word_mul_n2w, word_add_n2w, w2n_n2w, dimword_64] >> fs[] >>
  `X = x1 * 4294967296 + x0 /\ Y = y1 * 4294967296 + y0` by (map_every qunabbrev_tac [`x0`, `x1`, `y0`, `y1`] >> metis_tac[SIMP_RULE std_ss [] split32]) >>
  qpat_x_assum `X = _` (fn th => rewrite_tac[th]) >> qpat_x_assum `Y = _` (fn th => rewrite_tac[th]) >>
  `((x1 * 4294967296 + x0) * (y1 * 4294967296 + y0)) DIV 18446744073709551616 =
     x1 * y1 + (x0 * y1) DIV 4294967296 + (x1 * y0) DIV 4294967296 +
     ((x0 * y0) DIV 4294967296 + (x0 * y1) MOD 4294967296 + (x1 * y0) MOD 4294967296) DIV 4294967296` by (
       mp_tac hi_parts >> simp_tac std_ss [] >> disch_then irule >> simp[]) >>
  pop_assum SUBST1_TAC >> simp[]);

val fit_iff = prove(``!v. w2i (i2w v : word64) = v <=> INT_MIN (:64) <= v /\ v <= INT_MAX (:64)``,
  gen_tac >> eq_tac >- metis_tac[w2i_le, w2i_ge] >> metis_tac[w2i_i2w]);
val checked_fit = prove(``!x y v. x <> INT_MINw /\ y <> INT_MINw ==>
   checked x y v = if w2i (i2w v : word64) = v then i2w v else INT_MINw``,
  rw[checked_def, undefined_word_def, fit_iff] >> fs[INT_MIN_def, INT_MAX_def, dimindex_64] >> TRY intLib.ARITH_TAC >>
  `v = -9223372036854775808` by intLib.ARITH_TAC >> rw[] >> EVAL_TAC);
val add_bits = prove(``!x s:word64. (((x ?? s) && (y ?? s)) >>> 63 <> 0w) <=> (word_msb x = word_msb y /\ word_msb x <> word_msb s)``,
  BBLAST_TAC);
val sub_bits = prove(``!x y s:word64. (((x ?? y) && (x ?? s)) >>> 63 <> 0w) <=> (word_msb x <> word_msb y /\ word_msb x <> word_msb s)``,
  BBLAST_TAC);
val cadd_w = prove(``!x y:word64. (if x = 1w << 63 \/ y = 1w << 63 then 1w << 63 else
     if ((x ?? (x + y)) && (y ?? (x + y))) >>> 63 <> 0w then 1w << 63 else x + y) = checked x y (w2i x + w2i y)``,
  rpt gen_tac >> `1w << 63 = INT_MINw : word64` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  Cases_on `x = INT_MINw \/ y = INT_MINw` >- (fs[checked_def, undefined_word_def]) >> fs[checked_fit, word_add_i2w, add_bits, GSYM overflow] >> rw[] >> fs[]);
val csub_w = prove(``!x y:word64. (if x = 1w << 63 \/ y = 1w << 63 then 1w << 63 else
     if ((x ?? y) && (x ?? (x - y))) >>> 63 <> 0w then 1w << 63 else x - y) = checked x y (w2i x - w2i y)``,
  rpt gen_tac >> `1w << 63 = INT_MINw : word64` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  Cases_on `x = INT_MINw \/ y = INT_MINw` >- (fs[checked_def, undefined_word_def]) >> fs[checked_fit, word_sub_i2w, sub_bits, GSYM sub_overflow] >> rw[] >> fs[]);
val sw_i2w = prove(``!w:word64. sw2sw w : word128 = i2w (w2i w)``,
  gen_tac >> `sw2sw (i2w (w2i w) : word64) : word128 = i2w (w2i w)` by (irule sw2sw_i2w >> simp[w2i_le, w2i_ge]) >> fs[]);
val w2i_sw = prove(``!w:word64. w2i (sw2sw w : word128) = w2i w``,
  gen_tac >> rw[sw_i2w] >> irule w2i_i2w >>
  mp_tac (Q.ISPEC `w:word64` w2i_le) >> mp_tac (Q.ISPEC `w:word64` w2i_ge) >> simp[INT_MIN_def, INT_MAX_def] >> intLib.ARITH_TAC);
val sw_split = prove(``!x:word64. sw2sw x : word128 = w2w x - (if word_msb x then 18446744073709551616w else 0w)``,
  gen_tac >> Cases_on `word_msb x` >> asm_rewrite_tac[] >> rpt (pop_assum mp_tac) >> BBLAST_TAC);
val prod_split = prove(``!(x:word64) (y:word64). sw2sw x * sw2sw y : word128 =
    (w2w x * w2w y : word128) - (((if word_msb x then w2w y else 0w) + (if word_msb y then w2w x else 0w)) << 64)``,
  rpt gen_tac >> rewrite_tac[sw_split, WORD_MUL_LSL] >> rw[] >> srw_tac[WORD_ARITH_ss][WORD_LEFT_ADD_DISTRIB, WORD_RIGHT_ADD_DISTRIB, WORD_LEFT_SUB_DISTRIB, WORD_RIGHT_SUB_DISTRIB]);
val hi_shift = prove(``!Z K:word128. (w2w ((Z - (K << 64)) >>> 64) : word64) = w2w (Z >>> 64) - w2w K``, BBLAST_TAC);
val lo_shift = prove(``!Z K:word128. (w2w (Z - (K << 64)) : word64) = w2w Z``, BBLAST_TAC);
val w2w_K = prove(``!(x:word64) (y:word64). (w2w ((if word_msb x then w2w y else 0w) + (if word_msb y then w2w x else 0w) : word128) : word64) =
     (if word_msb x then y else 0w) + (if word_msb y then x else 0w)``,
  rpt gen_tac >> rw[] >> BBLAST_TAC);
val Z_eq = prove(``!(x:word64) (y:word64). (w2w x * w2w y : word128) = n2w (w2n x * w2n y)``,
  rw[w2w_def, word_mul_n2w]);
val prod_lt = prove(``!(x:word64) (y:word64). w2n x * w2n y < 2 ** 128``,
  rpt gen_tac >> `w2n x <= 18446744073709551615 /\ w2n y <= 18446744073709551615` by (
     mp_tac (Q.ISPEC `x:word64` w2n_lt) >> mp_tac (Q.ISPEC `y:word64` w2n_lt) >> simp[]) >>
  `w2n x * w2n y <= 18446744073709551615 * 18446744073709551615` by (irule LESS_MONO_MULT2 >> simp[]) >> fs[]);
val Z_hi = prove(``!(x:word64) (y:word64). (w2w ((w2w x * w2w y : word128) >>> 64) : word64) = n2w ((w2n x * w2n y) DIV 2 ** 64)``,
  rpt gen_tac >> rewrite_tac[Z_eq] >>
  `w2n ((n2w (w2n x * w2n y) : word128) >>> 64) = (w2n x * w2n y) DIV 2 ** 64` by (
     simp[w2n_lsr] >> mp_tac (SPEC_ALL prod_lt) >> simp[]) >>
  simp[w2w_def]);
val Z_lo = prove(``!(x:word64) (y:word64). (w2w (w2w x * w2w y : word128) : word64) = x * y``,
  rpt gen_tac >> rewrite_tac[Z_eq] >> simp[w2w_n2w] >> Cases_on `x` >> Cases_on `y` >> simp[word_mul_n2w]);
val int_mul_le = prove(``!m n M N. m <= M /\ n <= N ==> &m * &n <= &M * &N : int``,
  rw[integerTheory.INT_MUL] >> irule LESS_MONO_MULT2 >> simp[]);
val prod_val = prove(``!(x:word64) (y:word64). w2i (sw2sw x * sw2sw y : word128) = w2i x * w2i y``,
  rpt gen_tac >> rewrite_tac[sw_i2w] >>
  `i2w (w2i x) * i2w (w2i y) : word128 = i2w (w2i x * w2i y)` by (
     `w2i (i2w (w2i x) : word128) = w2i x /\ w2i (i2w (w2i y) : word128) = w2i y` by metis_tac[w2i_sw, sw_i2w] >>
     metis_tac[word_mul_i2w]) >>
  pop_assum SUBST1_TAC >> irule w2i_i2w >>
  `ABS (w2i x) <= 2 ** 63 /\ ABS (w2i y) <= 2 ** 63` by (
     mp_tac (Q.ISPEC `x:word64` w2i_le) >> mp_tac (Q.ISPEC `x:word64` w2i_ge) >>
     mp_tac (Q.ISPEC `y:word64` w2i_le) >> mp_tac (Q.ISPEC `y:word64` w2i_ge) >>
     simp[INT_MIN_def, INT_MAX_def, integerTheory.INT_ABS] >> rw[] >> intLib.ARITH_TAC) >>
  `ABS (w2i x * w2i y) <= 2 ** 126` by (
     rewrite_tac[GSYM integerTheory.INT_ABS_MUL] >>
     `?m. ABS (w2i x) = &m` by metis_tac[integerTheory.INT_OF_NUM, integerTheory.INT_ABS_POS] >>
     `?n. ABS (w2i y) = &n` by metis_tac[integerTheory.INT_OF_NUM, integerTheory.INT_ABS_POS] >>
     fs[] >> `&m * &n <= &(2 ** 63) * &(2 ** 63) : int` by (irule int_mul_le >> fs[]) >> fs[]) >>
  fs[INT_MIN_def, INT_MAX_def, integerTheory.INT_ABS] >> pop_assum mp_tac >> rw[] >> intLib.ARITH_TAC);
val fit128 = prove(``!P:word128. (w2i (w2w P : word64) = w2i P) <=> (w2w (P >>> 64) : word64) = (w2w P : word64) >> 63``,
  gen_tac >> `w2i (w2w P : word64) = w2i (sw2sw (w2w P : word64) : word128)` by simp[w2i_sw] >>
  pop_assum SUBST1_TAC >> simp[w2i_11] >> BBLAST_TAC);
val msb_shr = prove(``!x:word64. (x >>> 63 <> 0w) <=> word_msb x``, BBLAST_TAC);
val hi_eq = prove(``!(x:word64) (y:word64). (w2w ((sw2sw x * sw2sw y : word128) >>> 64) : word64) =
     n2w ((w2n x * w2n y) DIV 2 ** 64) - (if word_msb x then y else 0w) - (if word_msb y then x else 0w)``,
  rpt gen_tac >> rewrite_tac[prod_split, hi_shift, Z_hi, w2w_K] >> rw[] >> srw_tac[WORD_ARITH_ss][WORD_LEFT_ADD_DISTRIB]);
val lo_eq = prove(``!(x:word64) (y:word64). (w2w (sw2sw x * sw2sw y : word128) : word64) = x * y``,
  rewrite_tac[prod_split, lo_shift, Z_lo]);
val cmul_fit = prove(``!(x:word64) (y:word64). (w2i (x * y) = w2i x * w2i y) <=>
     n2w ((w2n x * w2n y) DIV 2 ** 64) - (if word_msb x then y else 0w) - (if word_msb y then x else 0w) = (x * y) >> 63``,
  rpt gen_tac >> rewrite_tac[GSYM lo_eq, GSYM prod_val, GSYM hi_eq, fit128]);
val COND_SWAP_NOT = prove(``!c a b. (if ~c then a else b) = if c then b else a``, rw[]);
val nest = prove(``!a b (h:word64) x y. (if b then (if a then h - y else h) - x else (if a then h - y else h)) =
     h - (if a then y else 0w) - (if b then x else 0w)``, rw[]);
val cmul_w = prove(``!(x:word64) (y:word64). (if x = 1w << 63 \/ y = 1w << 63 then 1w << 63 else
     let hi0 = n2w ((w2n x * w2n y) DIV 2 ** 64) in
     let hi1 = (if x >>> 63 <> 0w then hi0 - y else hi0) in
     let hi2 = (if y >>> 63 <> 0w then hi1 - x else hi1) in
     if hi2 <> (x * y) >> 63 then 1w << 63 else x * y) = checked x y (w2i x * w2i y)``,
  rpt gen_tac >> `1w << 63 = INT_MINw : word64` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  Cases_on `x = INT_MINw \/ y = INT_MINw` >- (fs[checked_def, undefined_word_def]) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >> asm_simp_tac std_ss [checked_fit, word_mul_i2w, msb_shr, LET_THM, nest, cmul_fit] >> rewrite_tac[COND_SWAP_NOT]);


Theorem mulhu_spec:
  !(x:word64) (y:word64).
    let x0 = x && 4294967295w in let x1 = x >>> 32 in let y0 = y && 4294967295w in let y1 = y >>> 32 in
    let p00 = x0 * y0 in let p01 = x0 * y1 in let p10 = x1 * y0 in let p11 = x1 * y1 in
    let mid = (p00 >>> 32) + (p01 && 4294967295w) + (p10 && 4294967295w) in
    p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32) = alu_eval Mulhu x y
Proof
  rewrite_tac[alu_eval_def, mulhu_w]
QED

Theorem cadd_spec:
  !(x:word64) (y:word64). (if x = 1w << 63 \/ y = 1w << 63 then 1w << 63 else
     if ((x ?? (x + y)) && (y ?? (x + y))) >>> 63 <> 0w then 1w << 63 else x + y) = alu_eval Cadd x y
Proof
  rewrite_tac[alu_eval_def, cadd_w]
QED

Theorem csub_spec:
  !(x:word64) (y:word64). (if x = 1w << 63 \/ y = 1w << 63 then 1w << 63 else
     if ((x ?? y) && (x ?? (x - y))) >>> 63 <> 0w then 1w << 63 else x - y) = alu_eval Csub x y
Proof
  rewrite_tac[alu_eval_def, csub_w]
QED

(* hi0 is mulhu's result, by mulhu_spec. *)
Theorem cmul_spec:
  !(x:word64) (y:word64). (if x = 1w << 63 \/ y = 1w << 63 then 1w << 63 else
     let hi0 = alu_eval Mulhu x y in
     let hi1 = (if x >>> 63 <> 0w then hi0 - y else hi0) in
     let hi2 = (if y >>> 63 <> 0w then hi1 - x else hi1) in
     if hi2 <> (x * y) >> 63 then 1w << 63 else x * y) = alu_eval Cmul x y
Proof
  rewrite_tac[alu_eval_def, cmul_w]
QED

val _ = intLib.deprecate_int ();

(* Unsigned division, one quotient bit per round, high bit first. After the rounds for bits 63 down to j, rem and q hold the remainder
   and quotient of x's top bits, x DIV 2^j; the round for bit j-1 extends both by one bit. *)
(* one round of restoring division, on numbers *)
val round_num = prove(``!X Y j. 0 < Y ==>
   let Xi = X DIV 2 ** (j + 1) in let b = (X DIV 2 ** j) MOD 2 in let R = 2 * (Xi MOD Y) + b in
   (X DIV 2 ** j) MOD Y = (if Y <= R then R - Y else R) /\
   (X DIV 2 ** j) DIV Y = 2 * (Xi DIV Y) + (if Y <= R then 1 else 0)``,
  rpt gen_tac >> strip_tac >> simp_tac std_ss [LET_THM] >>
  `X DIV 2 ** (j + 1) = (X DIV 2 ** j) DIV 2` by simp[EXP_ADD, DIV_DIV_DIV_MULT] >>
  pop_assum SUBST1_TAC >> qabbrev_tac `Z = X DIV 2 ** j` >>
  `Z = 2 * (Z DIV 2) + Z MOD 2` by (`0n < 2` by simp[] >> metis_tac[DIVISION, MULT_COMM]) >>
  qabbrev_tac `H = Z DIV 2` >> qabbrev_tac `b = Z MOD 2` >> `b < 2` by simp[Abbr`b`] >>
  `H = Y * (H DIV Y) + H MOD Y /\ H MOD Y < Y` by metis_tac[DIVISION, MULT_COMM] >>
  qabbrev_tac `D = H DIV Y` >> qabbrev_tac `M = H MOD Y` >>
  `Z = (2 * D) * Y + (2 * M + b)` by fs[] >>
  Cases_on `Y <= 2 * M + b` >> asm_simp_tac std_ss [] >> conj_tac >>
  FIRST [irule MOD_UNIQUE >> FIRST (map (fn t => qexists_tac t >> fs[] >> NO_TAC) [`2 * D + 1`, `2 * D`]),
         irule DIV_UNIQUE >> FIRST (map (fn t => qexists_tac t >> fs[] >> NO_TAC) [`2 * M + b - Y`, `2 * M + b`])]);
val or_bit = prove(``!r w:word64. (r << 1) || (w && 1w) = (r << 1) + (w && 1w)``, BBLAST_TAC);
val and1 = prove(``!w:word64. w && 1w = n2w (w2n w MOD 2)``,
  gen_tac >> Cases_on `w` >> `1w = n2w (2 ** 1 - 1) : word64` by simp[] >> pop_assum SUBST1_TAC >> simp[WORD_AND_EXP_SUB1]);
val even_bit = prove(``!D i. (D * 2 ** (i + 1)) DIV 2 ** i MOD 2 <> 1``,
  rpt gen_tac >> `D * 2 ** (i + 1) = (2 * D) * 2 ** i` by simp[EXP_ADD] >> pop_assum SUBST1_TAC >>
  simp[MULT_DIV] >> simp[MOD_EQ_0, Once MULT_COMM]);
val bit_clear = prove(``!D j. j < 64 ==> (n2w (D * 2 ** (j + 1)) : word64) && (1w << j) = 0w``,
  rw[fcpTheory.CART_EQ, word_and_def, fcpTheory.FCP_BETA, word_1_lsl, word_0] >>
  Cases_on `i = j` >> gvs[word_index, BIT_TWO_POW] >> simp[BIT_def, BITS_THM, even_bit]);
val w2n_lt64 = prove(``!w:word64. w2n w < 2 ** 64``, gen_tac >> mp_tac (Q.ISPEC `w:word64` w2n_lt) >> simp[]);
val xi_lt = prove(``!X j. X < 2 ** 64 ==> X DIV 2 ** (j + 1) < 2 ** 63``,
  rpt strip_tac >> `0 < 2 ** (j + 1)` by simp[] >>
  `2 ** 64 <= 2 ** 63 * 2 ** (j + 1)` by (
     `2 ** 64 = 2 ** 63 * 2 ** 1` by simp[] >> pop_assum SUBST1_TAC >> irule LESS_MONO_MULT2 >> simp[EXP_BASE_LE_MONO]) >>
  pop_assum mp_tac >> pop_assum (fn th => rewrite_tac[MATCH_MP DIV_LT_X th]) >> strip_tac >>
  irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** 64` >> asm_rewrite_tac[]);
val alg = prove(``!D P:num. D * (P * 2) + P = (2 * D + 1) * P /\ D * (P * 2) = 2 * D * P /\ 2 * D * P + P = (2 * D + 1) * P``,
  rpt gen_tac >> rewrite_tac[RIGHT_ADD_DISTRIB, MULT_LEFT_1] >> metis_tac[MULT_ASSOC, MULT_COMM]);
val round_w = prove(``!(x:word64) (y:word64) j. j < 64 /\ y <> 0w ==>
   let r0 = n2w ((w2n x DIV 2 ** (j + 1)) MOD w2n y) : word64 in
   let q = n2w ((w2n x DIV 2 ** (j + 1)) DIV w2n y * 2 ** (j + 1)) : word64 in
   let rem1 = (r0 << 1) || ((x >>> j) && 1w) in
   (if rem1 >=+ y then rem1 - y else rem1) = n2w ((w2n x DIV 2 ** j) MOD w2n y) /\
   (if rem1 >=+ y then q || (1w << j) else q) = n2w ((w2n x DIV 2 ** j) DIV w2n y * 2 ** j)``,
  rpt gen_tac >> strip_tac >> simp_tac std_ss [LET_THM] >>
  qabbrev_tac `X = w2n x` >> qabbrev_tac `Y = w2n y` >>
  `Y < 2 ** 64 /\ X < 2 ** 64` by simp[Abbr`X`, Abbr`Y`, w2n_lt64] >> `0 < Y` by (simp[Abbr`Y`] >> Cases_on `y` >> fs[]) >>
  qabbrev_tac `Xi = X DIV 2 ** (j + 1)` >> `Xi < 2 ** 63` by (qunabbrev_tac `Xi` >> irule xi_lt >> first_assum ACCEPT_TAC) >>
  `Xi MOD Y < 2 ** 63` by (irule LESS_EQ_LESS_TRANS >> qexists_tac `Xi` >> asm_rewrite_tac[] >> simp[MOD_LESS_EQ]) >>
  qabbrev_tac `b = (X DIV 2 ** j) MOD 2` >> `b < 2` by simp[Abbr`b`] >>
  `(n2w (Xi MOD Y) << 1 || (x >>> j && 1w)) = n2w (2 * (Xi MOD Y) + b) : word64` by (
     rewrite_tac[or_bit, and1] >> simp[w2n_lsr, WORD_MUL_LSL, word_mul_n2w, word_add_n2w, Abbr`b`]) >>
  pop_assum SUBST1_TAC >> qabbrev_tac `R = 2 * (Xi MOD Y) + b` >> `R < 2 ** 64` by (qunabbrev_tac `R` >> fs[]) >>
  `(n2w R >=+ y) <=> Y <= R` by fs[WORD_HS, Abbr`Y`] >> pop_assum SUBST1_TAC >>
  mp_tac (Q.SPECL [`X`, `Y`, `j`] round_num) >> asm_simp_tac std_ss [LET_THM] >> strip_tac >>
  qabbrev_tac `D = Xi DIV Y` >>
  `D * 2 ** (j + 1) < 2 ** 64` by (
     `D <= Xi` by simp[Abbr`D`, DIV_LESS_EQ] >> `Xi * 2 ** (j + 1) <= X` by (`0 < 2 ** (j + 1)` by simp[] >> qunabbrev_tac `Xi` >> metis_tac[DIVISION, LESS_EQ_ADD]) >>
     `D * 2 ** (j + 1) <= Xi * 2 ** (j + 1)` by simp[] >> decide_tac) >>
  Cases_on `Y <= R` >> asm_simp_tac std_ss [] >| [
    conj_tac >- (`y = n2w Y` by simp[Abbr`Y`] >> pop_assum SUBST1_TAC >> irule (GSYM n2w_sub) >> fs[]) >>
    `n2w (D * 2 ** (j + 1)) || (1w << j) = n2w (D * 2 ** (j + 1)) + (1w << j) : word64` by (
       qspecl_then [`D`, `j`] mp_tac bit_clear >> impl_tac >- simp[] >> strip_tac >> drule WORD_ADD_OR >> simp[]) >>
    pop_assum SUBST1_TAC >> rewrite_tac[word_1_lsl, word_add_n2w, EXP_ADD, EXP_1, alg],
    rewrite_tac[EXP_ADD, EXP_1, alg]]);


Theorem udiv_round = round_w;
