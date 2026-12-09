(* Rounding from fewer bits: rnd_spec's result depends only on the value it rounds, so the low bits of a long q can be folded into
   its last bit (jam), and q shifted. 32-bit code for the float operations rests on these. *)
Theory gpuFix
Ancestors
  machine_ieee binary_ieee real arithmetic words bit logroot gpuRound gpuFloat
Libs
  wordsLib realLib RealField

(* Linear arithmetic with powers of literals worked out. *)
val pow_conv = DEPTH_CONV reduceLib.EXP_CONV;
fun only_tac ths = rpt (pop_assum kall_tac) >> MAP_EVERY (mp_tac o CONV_RULE pow_conv) ths >> CONV_TAC pow_conv >> decide_tac;
val num_tac = RULE_ASSUM_TAC (CONV_RULE pow_conv) >> CONV_TAC pow_conv >> decide_tac;

(* b is the magnitude of the binary32 nearest v. *)
Definition rval_def:
  rval (v:real) b <=>
    b <= 2139095040 /\
    float_round roundTiesToEven F v : (23,8) float = (if b = 0 then float_plus_zero (:23 # 8) else fp32_to_float (n2w b))
End

Theorem rval_fun:
  rval v b /\ rval v c ==> b = c
Proof
  `!x. (if x = 0 then float_plus_zero (:23 # 8) else fp32_to_float (n2w x)) = fp32_to_float (n2w x)`
    by (rw[] >> rewrite_tac[GSYM zero_bits, fp32_to_float_float_to_fp32]) >>
  asm_rewrite_tac[rval_def] >> strip_tac >>
  `float_to_fp32 (fp32_to_float (n2w b)) = float_to_fp32 (fp32_to_float (n2w c))` by metis_tac[] >>
  pop_assum mp_tac >> rewrite_tac[float_to_fp32_fp32_to_float, n2w_11] >> `b < dimword (:32) /\ c < dimword (:32)` by simp[] >>
  asm_simp_tac std_ss [LESS_MOD]
QED

Theorem spec_rval:
  0 < q /\ q < 2 ** 63 /\ (sk ==> 2 ** 25 <= q) /\ 62 <= e /\ 0 <= (d:real) /\ d < 1 /\ (sk <=> d <> 0) ==>
  rval ((&q + d) * (2 pow e / 2 pow 512)) (rnd_spec q sk e)
Proof
  strip_tac >> rewrite_tac[rval_def, rnd_spec_le] >>
  mp_tac (Q.INST [`toneg` |-> `F`, `s` |-> `F`] rnd_spec_round) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  simp_tac std_ss [REAL_MUL_LID]
QED

Theorem core_rval:
  1 <= sh /\ q = r * 2 ** sh + rm /\ rm < 2 ** sh /\ 2 * half = 2 ** sh /\ r < 2 ** 24 /\ (363 < u ==> 2 ** 23 <= r) /\
  363 <= u /\ u = sh + e /\ (up <=> half < rm \/ (rm = half /\ ODD r)) /\ N = (u - 363) * 2 ** 23 + r + (if up then 1 else 0) ==>
  rval (&q * (2 pow e / 2 pow 512)) (MIN N 2139095040)
Proof
  strip_tac >> rewrite_tac[rval_def] >> conj_tac >- simp[] >>
  mp_tac (Q.INST [`toneg` |-> `F`, `s` |-> `F`, `d` |-> `0`, `sk` |-> `F`, `r1` |-> `r + if up then 1 else 0`] round_core) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
  simp_tac std_ss [REAL_MUL_LID, REAL_ADD_RID] >> strip_tac >> `MIN N 2139095040 = 0 <=> N = 0` by rw[MIN_DEF] >> asm_rewrite_tac[]
QED

Theorem spec_shift:
  0 < q /\ q * 2 ** k < 2 ** 63 /\ 62 + k <= e ==> rnd_spec (q * 2 ** k) F (e - k) = rnd_spec q F e
Proof
  strip_tac >> irule rval_fun >> qexists_tac `(&q + 0) * (2 pow e / 2 pow 512)` >>
  `1 <= 2n ** k` by simp[ONE_LE_EXP] >> `q * 1 <= q * 2 ** k` by simp[] >>
  `q < 2 ** 63` by decide_tac >>
  reverse conj_tac >- (irule spec_rval >> fs[]) >>
  `(&q + 0) * (2 pow e / 2 pow 512) = (&(q * 2 ** k) + 0) * (2 pow (e - k) / 2r pow 512)`
    by (`e = k + (e - k)` by decide_tac >> pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
        rewrite_tac[REAL_POW_ADD, GSYM REAL_OF_NUM_MUL, REAL_ADD_RID, real_div, REAL_MUL_ASSOC, GSYM REAL_OF_NUM_POW]) >>
  pop_assum SUBST1_TAC >> irule spec_rval >> simp[]
QED

Theorem sticky_iff[local]:
  P <> 0 /\ 0 <= d /\ (sk <=> d <> 0r) ==> (sk \/ low <> 0n <=> (&low + d) / P <> 0)
Proof
  strip_tac >> asm_simp_tac std_ss [real_div, REAL_ENTIRE, REAL_INV_EQ_0] >> Cases_on `low = 0` >- simp[] >>
  `0 < &low : real` by (rewrite_tac[REAL_LT] >> decide_tac) >>
  `&low + d <> 0` by (pop_assum mp_tac >> qpat_x_assum `0 <= d` mp_tac >> REAL_ARITH_TAC) >> simp[]
QED

Theorem spec_split:
  2 ** 25 <= hi /\ low < 2 ** k /\ hi * 2 ** k + low < 2 ** 63 /\ 62 <= e ==>
  rnd_spec (hi * 2 ** k + low) sk e = rnd_spec hi (sk \/ low <> 0) (e + k)
Proof
  strip_tac >> qabbrev_tac `d = if sk then 1r / 2 else 0` >> irule rval_fun >>
  qexists_tac `(&(hi * 2 ** k + low) + d) * (2 pow e / 2 pow 512)` >>
  `1 <= 2n ** k` by simp[ONE_LE_EXP] >> `hi * 1 <= hi * 2 ** k` by simp[] >>
  `0 <= d /\ d < 1 /\ (sk <=> d <> 0)` by (rw[Abbr `d`] >> EVAL_TAC) >>
  `0 < hi * 2 ** k + low /\ 2 ** 25 <= hi * 2 ** k + low /\ hi < 2 ** 63`
    by (qabbrev_tac `P = hi * 2 ** k` >> num_tac) >>
  conj_tac >- (irule spec_rval >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> strip_tac >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `P = 2r pow k` >> `0 < P` by simp[Abbr `P`, REAL_POW_LT] >> `P <> 0` by (strip_tac >> fs[]) >>
  `&(2 ** k) = P /\ 2 pow k = P` by simp[Abbr `P`, REAL_OF_NUM_POW] >>
  `(&(hi * 2 ** k + low) + d) * (2 pow e / 2 pow 512) = (&hi + (&low + d) / P) * (2 pow (e + k) / 2r pow 512)`
    by (rewrite_tac[REAL_POW_ADD, GSYM REAL_OF_NUM_ADD, GSYM REAL_OF_NUM_MUL] >> asm_rewrite_tac[] >>
        `2r pow 512 <> 0` by simp[] >> qabbrev_tac `D = 2r pow 512` >> qabbrev_tac `E = 2r pow e` >>
        qpat_x_assum `P <> 0` mp_tac >> qpat_x_assum `D <> 0` mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >>
  mp_tac (Q.INST [`q` |-> `hi`, `sk` |-> `sk \/ low <> 0n`, `d` |-> `(&(low:num) + d) / P`, `e` |-> `e + k`] spec_rval) >>
  impl_tac >- (
    conj_tac >- num_tac >> conj_tac >- first_assum ACCEPT_TAC >> conj_tac >- (strip_tac >> first_assum ACCEPT_TAC) >>
    conj_tac >- decide_tac >>
    conj_tac >- (irule REAL_LE_DIV >> conj_tac
                 >- (irule REAL_LE_ADD >> simp_tac std_ss [REAL_POS] >> first_assum ACCEPT_TAC)
                 >> irule REAL_LT_IMP_LE >> first_assum ACCEPT_TAC) >>
    conj_tac >- (qpat_assum `0 < P` (fn th => rewrite_tac[MATCH_MP REAL_LT_LDIV_EQ th, REAL_MUL_LID]) >>
                 `&(low + 1) <= &(2 ** k) : real` by (rewrite_tac[REAL_LE] >> decide_tac) >> pop_assum mp_tac >>
                 asm_rewrite_tac[GSYM REAL_OF_NUM_ADD] >> qpat_x_assum `d < 1` mp_tac >> REAL_ARITH_TAC) >>
    irule sticky_iff >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then ACCEPT_TAC
QED

(* q with its last bit set if s: what lies below q is folded into it. *)
Definition jam_def:
  jam q s = 2 * (q DIV 2) + if ODD q \/ s then 1 else 0n
End

Theorem odd_split:
  q = 2 * (q DIV 2) + if ODD q then 1 else 0
Proof
  Cases_on `ODD q`
  >- (fs[ODD_EXISTS] >> `SUC (2 * m) DIV 2 = m` by (irule DIV_UNIQUE >> qexists_tac `1` >> simp[]) >> fs[ADD1])
  >> fs[GSYM EVEN_ODD, EVEN_EXISTS] >> `(2 * m) DIV 2 = m` by (irule DIV_UNIQUE >> qexists_tac `0` >> simp[]) >>
  simp[ODD_EVEN, EVEN_DOUBLE]
QED

Theorem jam_F:
  jam q F = q
Proof
  rewrite_tac[jam_def, GSYM odd_split]
QED

Theorem jam_range:
  q <= jam q s /\ jam q s <= q + 1 /\ (EVEN b /\ q < b ==> jam q s < b)
Proof
  assume_tac odd_split >> rewrite_tac[jam_def] >> qabbrev_tac `h = q DIV 2` >>
  Cases_on `ODD q` >> Cases_on `s` >> fs[] >> TRY (rpt strip_tac >> fs[EVEN_EXISTS] >> decide_tac)
QED

Theorem spec_jam:
  2 ** 26 <= q /\ q < 2 ** 62 /\ 62 <= e ==> rnd_spec (jam q s) F e = rnd_spec q s e
Proof
  strip_tac >> assume_tac odd_split >> RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV (REWR_CONV (EVAL ``2n ** 26``) ORELSEC REWR_CONV (EVAL ``2n ** 62``)))) >>
  `33554432 <= q DIV 2` by (simp[X_LE_DIV] >> decide_tac) >>
  qspecl_then [`q DIV 2`, `if ODD q \/ s then 1 else 0`, `1`, `e`, `F`] mp_tac (Q.GENL [`hi`, `low`, `k`, `e`, `sk`] spec_split) >>
  impl_tac >- (Cases_on `ODD q \/ s` >> Cases_on `ODD q` >> fs[]) >>
  qspecl_then [`q DIV 2`, `if ODD q then 1 else 0`, `1`, `e`, `s`] mp_tac (Q.GENL [`hi`, `low`, `k`, `e`, `sk`] spec_split) >>
  impl_tac >- (Cases_on `ODD q` >> fs[]) >>
  `q DIV 2 * 2 ** 1 = 2 * (q DIV 2)` by simp[] >> pop_assum SUBST1_TAC >> rewrite_tac[GSYM odd_split] >>
  disch_then SUBST1_TAC >> rewrite_tac[GSYM jam_def] >> disch_then SUBST1_TAC >>
  AP_THM_TAC >> AP_TERM_TAC >> Cases_on `s` >> Cases_on `ODD q` >> simp[]
QED

(* The low bits of a long q folded into the rest. *)
Theorem spec_fold:
  2 ** 26 <= hi /\ low < 2 ** k /\ hi * 2 ** k + low < 2 ** 63 /\ hi < 2 ** 62 /\ 62 <= e ==>
  rnd_spec (jam hi (sk \/ low <> 0)) F (e + k) = rnd_spec (hi * 2 ** k + low) sk e
Proof
  strip_tac >> mp_tac spec_split >> impl_tac >- (fs[] >> decide_tac) >> disch_then SUBST1_TAC >> irule spec_jam >> fs[]
QED

Theorem up_bits[local]:
  (low:num) < h ==> ((h < (if o2 then h else 0) + low \/ ((if o2 then h else 0) + low = h /\ o1)) <=> o2 /\ (low <> 0 \/ o1))
Proof
  Cases_on `o2` >> Cases_on `o1` >> simp[]
QED

(* The rounder on 32 bits: q with its top bit at 31, the shift that leaves 24 bits or, for a subnormal result, fewer, a round bit and
   whether anything below it was lost. *)
Theorem round32:
  2 ** 31 <= q /\ q < 2 ** 32 /\ s = (if e < 355 then 362 - e else 7) /\ r2 = q DIV 2 ** s /\
  r1 = r2 DIV 2 + (if ODD r2 /\ (q MOD 2 ** s <> 0 \/ ODD (r2 DIV 2)) then 1 else 0) /\ 62 <= e ==>
  rnd_spec q F e = if 31 < s then 0 else MIN ((e + s - 362) * 2 ** 23 + r1) 2139095040
Proof
  strip_tac >> irule rval_fun >> qexists_tac `&q * (2 pow e / 2 pow 512)` >>
  conj_tac >- (`&q * (2 pow e / 2 pow 512) = (&q + 0) * (2 pow e / 2r pow 512)` by simp[] >>
               pop_assum SUBST1_TAC >> irule spec_rval >> fs[]) >>
  qabbrev_tac `h = 2n ** s` >> `0 < h` by simp[Abbr `h`] >>
  `q = r2 * h + q MOD h /\ q MOD h < h` by metis_tac[DIVISION] >> assume_tac (Q.INST [`q` |-> `r2`] odd_split) >>
  qabbrev_tac `low = q MOD h` >> qabbrev_tac `r = r2 DIV 2` >>
  qabbrev_tac `rm = (if ODD r2 then h else 0) + low` >>
  `2n ** (s + 1) = 2 * h` by simp[Abbr `h`, EXP_ADD] >>
  `rm < 2 * h` by (rw[Abbr `rm`]) >>
  `q = r * (2 * h) + rm`
    by (qpat_x_assum `q = _` (fn th => CONV_TAC (LAND_CONV (REWR_CONV th))) >>
        qpat_x_assum `r2 = _ + _` (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
        simp[Abbr `rm`] >> rw[RIGHT_ADD_DISTRIB]) >>
  qabbrev_tac `up = (h < rm \/ (rm = h /\ ODD r))` >>
  `up <=> ODD r2 /\ (low <> 0 \/ ODD r)` by (qunabbrev_tac `up` >> qunabbrev_tac `rm` >> irule up_bits >> first_assum ACCEPT_TAC) >>
  `8 <= s + 1 /\ 363 <= s + 1 + e /\ (363 < s + 1 + e ==> s = 7)` by (rw[] >> fs[]) >>
  `7 <= s` by decide_tac >> `2n ** 7 <= h` by (qunabbrev_tac `h` >> asm_simp_tac arith_ss [EXP_BASE_LE_MONO]) >>
  qpat_x_assum `r2 = 2 * _ + _` kall_tac >> qpat_x_assum `q = r2 * h + low` kall_tac >>
  `2 ** 8 <= 2 * h` by (qpat_x_assum `2 ** 7 <= h` (fn th => only_tac [th])) >>
  `r < 2 ** 24`
    by (CCONTR_TAC >> `2 ** 24 <= r` by (pop_assum mp_tac >> rewrite_tac[NOT_LESS]) >>
        `2 ** 24 * 2 ** 8 <= r * (2 * h)` by (irule LESS_MONO_MULT2 >> conj_tac >> first_assum ACCEPT_TAC) >> pop_assum mp_tac >>
        qpat_x_assum `q = r * _ + _` mp_tac >> qpat_x_assum `q < _` mp_tac >> qabbrev_tac `rh = r * (2 * h)` >>
        rpt (pop_assum kall_tac) >> CONV_TAC pow_conv >> decide_tac) >>
  `363 < s + 1 + e ==> 2 ** 23 <= r`
    by (strip_tac >> `s = 7` by res_tac >> `h = 128` by (qunabbrev_tac `h` >> pop_assum SUBST1_TAC >> EVAL_TAC) >>
        qpat_x_assum `q = r * _ + _` mp_tac >> qpat_x_assum `rm < _` mp_tac >> qpat_x_assum `2 ** 31 <= q` mp_tac >>
        pop_assum SUBST1_TAC >> rpt (pop_assum kall_tac) >> CONV_TAC pow_conv >> decide_tac) >>
  mp_tac (Q.INST [`sh` |-> `s + 1`, `half` |-> `h`, `u` |-> `s + 1 + e`, `N` |-> `(s + 1 + e - 363) * 2 ** 23 + r + if up then 1 else 0`]
            core_rval) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- simp_tac arith_ss []
      >- (qpat_x_assum `2 ** (s + 1) = _` SUBST1_TAC >> first_assum ACCEPT_TAC)
      >- (qpat_x_assum `2 ** (s + 1) = _` SUBST1_TAC >> first_assum ACCEPT_TAC)
      >- (qpat_x_assum `2 ** (s + 1) = _` SUBST1_TAC >> rewrite_tac[])
      >> FIRST [REFL_TAC, first_assum (ACCEPT_TAC o REWRITE_RULE [markerTheory.Abbrev_def])])
  >> `(s + 1 + e - 363) * 2 ** 23 + r + (if up then 1 else 0) = (e + s - 362) * 2 ** 23 + r1`
    by (`s + 1 + e - 363 = e + s - 362` by decide_tac >> pop_assum SUBST1_TAC >>
        qpat_x_assum `r1 = _` SUBST1_TAC >> qpat_x_assum `up <=> _` (fn th => rewrite_tac[th, ADD_ASSOC])) >>
  pop_assum SUBST1_TAC >> strip_tac >> Cases_on `31 < s`
  >- (`e < 355 /\ e + s - 362 = 0`
        by (qpat_x_assum `s = _` mp_tac >> Cases_on `e < 355` >> asm_rewrite_tac[] >> decide_tac) >>
      `2n ** 32 <= h` by (qunabbrev_tac `h` >> asm_simp_tac arith_ss [EXP_BASE_LE_MONO]) >>
      `r2 = 0` by (qpat_x_assum `r2 = q DIV h` SUBST1_TAC >> irule LESS_DIV_EQ_ZERO >> decide_tac) >>
      `r1 = 0` by (qpat_x_assum `r1 = _` SUBST1_TAC >> qunabbrev_tac `r` >> asm_rewrite_tac[] >> EVAL_TAC) >>
      qpat_x_assum `rval _ _` mp_tac >> asm_rewrite_tac[] >> EVAL_TAC)
  >> qpat_x_assum `~(31 < s)` (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC
QED
