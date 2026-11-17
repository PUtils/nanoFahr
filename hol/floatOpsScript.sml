(* float.pnk's operations, each mirrored word for word and proved to compute floatSpec's ieee_ops: the decoding of an f64, the
   classes of its values, the sticky shift, and then one theorem per instruction. *)
Theory floatOps
Ancestors
  floatWord floatRound floatSpec machine machine_ieee binary_ieee real integer integer_word words logroot arithmetic
Libs
  wordsLib realLib intLib blastLib

val _ = Parse.reveal "abs"; val _ = Parse.temp_clear_overloads_on "abs"; val _ = Parse.temp_overload_on ("abs", ``realax$abs``);
val _ = Parse.temp_clear_overloads_on "**"; val _ = Parse.temp_overload_on ("**", ``arithmetic$EXP``);
val rveq = rpt BasicProvers.VAR_EQ_TAC; val mul_ac = CONV_TAC (AC_CONV (REAL_MUL_ASSOC, REAL_MUL_COMM));
fun show_goal (asl, w) = (print "\n=== FAILED GOAL ===\n"; List.app (fn a => print ("  " ^ term_to_string a ^ "\n")) (rev asl); print ("  ----\n  " ^ term_to_string w ^ "\n"));
fun D tac g = tac g handle e => (show_goal g; raise e);
fun is_real_rel t = (let val (_, args) = strip_comb (dest_neg t handle _ => t) in
  length args = 2 andalso type_of (hd args) = realSyntax.real_ty end) handle _ => false;
val keep_real = rpt (qpat_x_assum `_` (fn th => if is_real_rel (concl th) then NO_TAC else kall_tac th)) ;
val keep_real = fn (asl, w) => ([(filter is_real_rel asl, w)], fn [th] => itlist (fn a => fn th => ADD_ASSUM a th) asl th | _ => raise Match);
val real_cast = RULE_ASSUM_TAC (REWRITE_RULE [GSYM REAL_OF_NUM_LT, GSYM REAL_OF_NUM_LE, GSYM REAL_ADD, GSYM REAL_MUL]) >>
  REWRITE_TAC [GSYM REAL_ADD, GSYM REAL_MUL];
val lin_tac = D (real_cast >> keep_real >> rpt (pop_assum mp_tac) >> REAL_ARITH_TAC);
fun is_num_rel t = (let val t' = dest_neg t handle _ => t in
  (let val (_, args) = strip_comb t' in length args = 2 andalso type_of (hd args) = numSyntax.num andalso
     not (can (find_term (fn x => numSyntax.is_exp x orelse numSyntax.is_mod x orelse numSyntax.is_div x)) t') end)
  orelse (is_disj t' andalso List.all is_num_rel (strip_disj t')) end) handle _ => false;
val keep_num = fn (asl, w) => ([(filter is_num_rel asl, w)], fn [th] => itlist (fn a => fn th => ADD_ASSUM a th) asl th | _ => raise Match);
val nat_tac = D (keep_num >> decide_tac);
val mul_ac2 = simp_tac (srw_ss()) [AC REAL_MUL_ASSOC REAL_MUL_COMM];
val intro = DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS);
val red_conv = DEPTH_CONV (CHANGED_CONV numLib.REDUCE_CONV);
val nat_tac = D (RULE_ASSUM_TAC (fn th => CONV_RULE red_conv th handle _ => th) >> TRY (CONV_TAC red_conv) >> keep_num >> decide_tac);
(* Linear arithmetic over the natural-number facts, with each nonlinear subterm (a power with a variable exponent, a DIV or MOD
   by a non-numeral, a product of two non-numerals) treated as an opaque variable. *)
fun is_nonlin x =
  (numSyntax.is_exp x andalso not (numSyntax.is_numeral (rand x))) orelse
  ((numSyntax.is_div x orelse numSyntax.is_mod x) andalso not (numSyntax.is_numeral (rand x))) orelse
  (numSyntax.is_mult x andalso not (numSyntax.is_numeral (rand x)) andalso not (numSyntax.is_numeral (rand (rator x))));
fun is_num_rel2 t = (let val t' = dest_neg t handle _ => t in
  (let val (_, args) = strip_comb t' in length args = 2 andalso type_of (hd args) = numSyntax.num end)
  orelse ((is_disj t' orelse is_conj t') andalso List.all is_num_rel2 (strip_disj t' @ strip_conj t')) end) handle _ => false;
val keep_num2 = fn (asl, w) => ([(filter is_num_rel2 asl, w)], fn [th] => itlist (fn a => fn th => ADD_ASSUM a th) asl th | _ => raise Match);
val gen_nonlin = fn (asl, w) =>
  let val ts = op_mk_set aconv (find_terms is_nonlin w)
      val ts = Listsort.sort (fn (a, b) => Int.compare (term_size b, term_size a)) ts
  in MAP_EVERY (fn t => SPEC_TAC (t, genvar numSyntax.num)) ts (asl, w) end;
val nat_tac = D (RULE_ASSUM_TAC (fn th => CONV_RULE red_conv th handle _ => th) >> TRY (CONV_TAC red_conv) >> keep_num2 >>
  rpt (pop_assum mp_tac) >> gen_nonlin >> rpt gen_tac >> decide_tac);

Definition mant_w_def:
  mant_w (x : word64) : word64 =
    if (x >>> 52) && 2047w = 0w then x && ((1w << 52) - 1w) else (x && ((1w << 52) - 1w)) || (1w << 52)
End

Definition expo_w_def:
  expo_w (x : word64) : word64 = if (x >>> 52) && 2047w = 0w then 1w else (x >>> 52) && 2047w
End

(* A finite f64: its exponent field is not all ones. *)
Definition fin64_def:
  fin64 (x : word64) <=> ~(2047w << 52 <+ (x && ((1w << 63) - 1w))) /\ x && ((1w << 63) - 1w) <> 2047w << 52
End

Theorem fin64_exp:
  fin64 x ==> (62 >< 52) x <> (UINT_MAXw : word11)
Proof
  rw[fin64_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem mant_expo_bits:
  w2n (mant_w x) = (if (62 >< 52) x = (0w : word11) then w2n ((51 >< 0) x : 52 word) else 2 ** 52 + w2n ((51 >< 0) x : 52 word)) /\
  w2n (expo_w x) = (if (62 >< 52) x = (0w : word11) then 1 else w2n ((62 >< 52) x : word11))
Proof
  `w2n ((51 >< 0) x : 52 word) < 2 ** 52 /\ w2n ((62 >< 52) x : word11) < 2 ** 11` by
    (mp_tac (INST_TYPE [alpha |-> ``:52``] w2n_lt) >> mp_tac (INST_TYPE [alpha |-> ``:11``] w2n_lt) >> simp[]) >>
  conj_tac
  >- (`(mant_w x = if (62 >< 52) x = (0w : word11) then w2w ((51 >< 0) x : 52 word) else 1w << 52 + w2w ((51 >< 0) x : 52 word))` by
        (rw[mant_w_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
      pop_assum SUBST1_TAC >> rw[w2w_def] >> fs[word_add_n2w])
  >> `expo_w x = if (62 >< 52) x = (0w : word11) then 1w else w2w ((62 >< 52) x : word11)` by (rw[expo_w_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
  pop_assum SUBST1_TAC >> rw[w2w_def] >> fs[]
QED

Theorem sign_bit:
  w2n ((63 >< 63) (x : word64) : word1) = w2n (x >>> 63)
Proof
  `x >>> 63 = (w2w ((63 >< 63) x : word1) : word64)` by BBLAST_TAC >> pop_assum SUBST1_TAC >> simp[w2n_w2w]
QED

Theorem fp64_fields:
  fp64_to_float x = <| Sign := (63 >< 63) x; Exponent := n2w (w2n ((62 >< 52) x : word11)); Significand := n2w (w2n ((51 >< 0) x : 52 word)) |>
Proof
  simp[fp64_to_float_def, float_component_equality]
QED

Theorem dec64:
  fin64 x ==>
  float_value (fp64_to_float x) =
    Float (-1 pow w2n (x >>> 63) * (&w2n (mant_w x) * 2 pow (w2n (expo_w x) - 1) * ulp (:52 # 11)))
Proof
  ((strip_tac >> drule fin64_exp >> strip_tac >> rewrite_tac[fp64_fields, float_value_def])) >>
    ((simp_tac std_ss [float_accfupds, combinTheory.K_THM] >> IF_CASES_TAC >- fs[n2w_w2n] >> AP_TERM_TAC)) >>
    ((qabbrev_tac `be = w2n ((62 >< 52) x : word11)` >> qabbrev_tac `f = w2n ((51 >< 0) x : 52 word)` >>
  `be < dimword (:11) /\ f < 2 ** dimindex (:52)` by (qunabbrev_tac `be` >> qunabbrev_tac `f` >> rewrite_tac[GSYM dimword_def, w2n_lt]))) >>
    ((mp_tac (INST_TYPE [``:'t`` |-> ``:52``, ``:'w`` |-> ``:11``] (Q.INST [`s` |-> `(63 >< 63) (x : word64)`] (SPEC_ALL real_of_float))) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC)) >>
    ((simp_tac std_ss [sign_bit, mant_expo_bits])) >>
    ((`((62 >< 52) x = (0w : word11)) <=> be = 0` by (simp[Abbr `be`] >> metis_tac[w2n_eq_0]) >> asm_rewrite_tac[])) >>
    ((`(2:num) ** dimindex (:52) = 4503599627370496` by EVAL_TAC >> pop_assum SUBST1_TAC >> qpat_assum `Abbrev (f = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th]) >> qpat_assum `Abbrev (be = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th]) >> Cases_on `w2n ((62 >< 52) (x : word64) : word11) = 0` >> asm_rewrite_tac[] >> simp[]))
QED

Theorem cls64:
  ((2047w << 52 <+ (x && ((1w << 63) - 1w))) <=> float_value (fp64_to_float x) = NaN) /\
  ((x && ((1w << 63) - 1w) = 2047w << 52) <=> float_value (fp64_to_float x) = Infinity) /\
  (fin64 x <=> ?r. float_value (fp64_to_float x) = Float r)
Proof
  rewrite_tac[float_value_def, fp64_to_float_def, fin64_def] >> simp_tac (srw_ss()) [] >> rpt conj_tac >> rw[] >>
  rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem sign64:
  (fp64_to_float x).Sign = (63 >< 63) x
Proof
  simp[fp64_to_float_def]
QED

Theorem enc64:
  float_to_fp64 (float_plus_infinity (:52 # 11)) = 2047w << 52 /\
  float_to_fp64 (float_minus_infinity (:52 # 11)) = (1w << 63) || (2047w << 52) /\
  float_to_fp64 (float_plus_zero (:52 # 11)) = 0w /\ float_to_fp64 (float_minus_zero (:52 # 11)) = 1w << 63
Proof
  simp[float_to_fp64_def, float_plus_infinity_def, float_minus_infinity_def, float_negate_def, float_plus_zero_def,
       float_minus_zero_def] >> EVAL_TAC
QED

Theorem nan_out64:
  float_is_nan f ==> canon64 (float_to_fp64 f) = 4095w << 51
Proof
  strip_tac >> `fp64_isNan (float_to_fp64 f)` by simp[fp64_isNan_def, fp64_to_float_float_to_fp64] >>
  fs[nan64_bits, canon64_def]
QED

(* Shifting j right by d with the lost bits or'ed into the lowest as a sticky bit. *)
Definition jam_shr_def:
  jam_shr (j : num) (d : num) =
    if j MOD 2 ** d = 0 then j DIV 2 ** d else if ODD (j DIV 2 ** d) then j DIV 2 ** d else j DIV 2 ** d + 1
End

Theorem div_frac:
  0 < D ==> &j / &D = &(j DIV D) + &(j MOD D) / &D : real /\ 0 <= &(j MOD D) / &D : real /\ &(j MOD D) / &D < 1 : real /\
  (j MOD D <> 0 ==> 0 < &(j MOD D) / &D : real)
Proof
  strip_tac >> `(0 : real) < &D /\ (&D : real) <> 0` by simp[] >> `j = j DIV D * D + j MOD D /\ j MOD D < D` by metis_tac[DIVISION] >>
  rpt conj_tac
  >- (asm_simp_tac std_ss [REAL_EQ_LDIV_EQ, REAL_ADD_RDISTRIB, REAL_DIV_RMUL] >>
      rewrite_tac[REAL_OF_NUM_MUL, REAL_OF_NUM_ADD, REAL_OF_NUM_EQ] >> first_assum ACCEPT_TAC)
  >- simp[REAL_LE_DIV]
  >- simp[REAL_LT_LDIV_EQ]
  >> strip_tac >> simp[REAL_LT_RDIV_EQ]
QED

Theorem jamz_shr_exact:
  jamz (jam_shr j d) (&j / &(2 ** d))
Proof
  `0 < 2 ** d` by simp[] >> drule div_frac >> disch_then (qspec_then `j` strip_assume_tac) >>
  qabbrev_tac `q = j DIV 2 ** d` >> qabbrev_tac `r = j MOD 2 ** d` >> qabbrev_tac `t = &r / &(2 ** d) : real` >>
  asm_rewrite_tac[] >> rewrite_tac[jam_shr_def] >>
  qpat_x_assum `Abbrev (q = _)` (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev (r = _)` (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >> asm_rewrite_tac[] >>
  Cases_on `r = 0`
  >- (`t = 0` by simp[Abbr `t`] >> asm_rewrite_tac[jamz_def] >> conj_tac >> strip_tac >> lin_tac)
  >> `0 < t` by metis_tac[] >> asm_rewrite_tac[] >> Cases_on `ODD q` >> asm_rewrite_tac[jamz_def] >> conj_tac >> strip_tac >>
  TRY (`ODD (q + 1)` by (rewrite_tac[GSYM ADD1, ODD] >> first_assum ACCEPT_TAC)) >>
  TRY (`F` suffices_by simp[] >> metis_tac[arithmeticTheory.ODD_EVEN] >> NO_TAC) >> lin_tac
QED

Theorem jam_shr_exact:
  jam (jam_shr j d) (y + &d) (&j * pw y)
Proof
  rewrite_tac[jam_jamz, pw_add, pw_num] >> `0 < pw y /\ (0 : real) < 2 pow d` by simp[pw_pos] >>
  `&j * pw y / (pw y * 2 pow d) = &j / &(2 ** d)` by
    (simp[real_div, REAL_INV_MUL, REAL_POS_NZ, GSYM REAL_OF_NUM_POW] >>
     `pw y * inv (pw y) = 1` by simp[REAL_MUL_RINV, REAL_POS_NZ] >> mul_ac2 >> metis_tac[REAL_MUL_ASSOC, REAL_MUL_RID, REAL_MUL_COMM]) >>
  pop_assum SUBST1_TAC >> rewrite_tac[jamz_shr_exact]
QED

Theorem or1:
  q < 2 ** 64 ==> ((n2w q : word64) || 1w) = n2w (if ODD q then q else q + 1)
Proof
  strip_tac >> drule_then assume_tac wl_odd >> Cases_on `ODD q` >> asm_rewrite_tac[]
  >- (`(n2w q : word64) && 1w = 1w` by fs[] >> pop_assum mp_tac >> BBLAST_TAC)
  >> `(n2w q : word64) && 1w = 0w` by (`((n2w q : word64) && 1w = 0w) \/ ((n2w q : word64) && 1w = 1w)` by BBLAST_TAC >> fs[]) >>
  rewrite_tac[GSYM word_add_n2w] >> pop_assum mp_tac >> BBLAST_TAC
QED

Theorem shr_jam_nat:
  J < 2 ** 64 /\ d < 2 ** 64 ==> shr_jam_w (n2w J) (n2w d) = n2w (jam_shr J d)
Proof
  (strip_tac >> rewrite_tac[shr_jam_w_def]) >>
    (`((63w : word64) <=+ n2w d) <=> 63 <= d` by (`(63w : word64) = n2w 63` by simp[] >> pop_assum SUBST1_TAC >> irule wl_ls >> nat_tac)) >>
    (pop_assum SUBST1_TAC >> Cases_on `63 <= d` >> asm_rewrite_tac[])
  >- ((`2 ** 63 <= 2 ** d` by (irule EXP_BASE_LEQ_MONO_IMP >> nat_tac)) >>
    (`((n2w J : word64) <> 0w) <=> J <> 0` by (`(0w : word64) = n2w 0` by simp[] >> pop_assum SUBST1_TAC >> irule (METIS_PROVE [] ``(a <=> b) ==> (~a <=> ~b)``) >> irule wl_eq >> nat_tac)) >>
    (pop_assum SUBST1_TAC >> rewrite_tac[jam_shr_def] >> Cases_on `J < 2 ** d`)
      >- (`J DIV 2 ** d = 0 /\ J MOD 2 ** d = J` by simp[DIV_EQ_0, LESS_MOD] >> asm_rewrite_tac[] >> rw[])
      >> (`d = 63` by (CCONTR_TAC >> `2 ** 64 <= 2 ** d` by (irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >> nat_tac) >> rveq) >>
    (`J DIV 2 ** 63 = 1` by (simp[DIV_EQ_X] >> nat_tac) >> `J <> 0` by nat_tac >> asm_rewrite_tac[] >> rw[]))
  >> (`d < 64 /\ w2n (n2w d : word64) = d` by (conj_tac >- nat_tac >> fs[]) >> pop_assum SUBST1_TAC >>
  `(n2w J : word64) >>> d = n2w (J DIV 2 ** d)` by (irule wl_lsr >> first_assum ACCEPT_TAC) >>
  `(n2w J : word64) && ((1w << d) - 1w) = n2w (J MOD 2 ** d)` by (irule wl_mask >> conj_tac >> first_assum ACCEPT_TAC) >>
  ntac 2 (pop_assum SUBST1_TAC)) >>
    (`J MOD 2 ** d < 2 ** 64` by (irule LESS_EQ_LESS_TRANS >> qexists_tac `J` >> simp[MOD_LESS_EQ]) >>
  `((n2w (J MOD 2 ** d) : word64) <> 0w) <=> J MOD 2 ** d <> 0` by (`(0w : word64) = n2w 0` by simp[] >> pop_assum SUBST1_TAC >>
     irule (METIS_PROVE [] ``(a <=> b) ==> (~a <=> ~b)``) >> irule wl_eq >> nat_tac) >> pop_assum SUBST1_TAC) >>
    `J DIV 2 ** d < 2 ** 64` by (irule LESS_EQ_LESS_TRANS >> qexists_tac `J` >> simp[DIV_LESS_EQ]) >>
    (rewrite_tac[jam_shr_def] >> rw[] >> simp[or1])
QED

Theorem ulp64:
  ulp (:52 # 11) = pw (-1074)
Proof
  simp[ulp_eq, pw_def] >> EVAL_TAC
QED

Theorem frwf_snd:
  SND (float_round_with_flags m t r) = float_round m t r
Proof
  simp[float_round_with_flags_def]
QED

Theorem round_zero_val:
  float_round roundTiesToEven t 0 = if t then float_minus_zero (:'t # 'w) else float_plus_zero (:'t # 'w)
Proof
  `2 * abs (0 : real) <= ulp (:'t # 'w)` by simp[] >> drule round_roundTiesToEven_is_zero >> strip_tac >>
  simp[float_round_def] >> asm_rewrite_tac[zero_properties]
QED

Theorem rnd_zero:
  float_is_zero (rnd s j y : ('t, 'w) float) ==> rnd s j y = if s = 1w then float_minus_zero (:'t # 'w) else float_plus_zero (:'t # 'w)
Proof
  rewrite_tac[float_is_zero] >> strip_tac >>
  simp[float_component_equality, float_minus_zero_def, float_plus_zero_def, float_negate_def, rnd_sign] >> rw[] >>
  Cases_on `s` >> fs[] >> `n = 0` by fs[dimword_1] >> fs[]
QED

(* float_round_rnd when the sign of the zero float_round would give is the result's own. *)
Theorem float_round_rnd_s:
  2 ** (dimindex (:'t) + 2) <= j /\ jam j y (abs x / ulp (:'t # 'w)) /\ x <> 0 /\
  s = (if x < 0 then 1w else 0w) /\ 2 <= dimindex (:'w) /\ (toneg <=> s = 1w) ==>
  float_round roundTiesToEven toneg x = (rnd s j y : ('t, 'w) float)
Proof
  strip_tac >> drule_all float_round_rnd >> disch_then (qspec_then `toneg` SUBST1_TAC) >>
  IF_CASES_TAC >> rewrite_tac[] >> drule rnd_zero >> disch_then SUBST1_TAC >> qpat_assum `toneg <=> _` SUBST1_TAC >> rewrite_tac[]
QED

Theorem n2w_not_max:
  be < UINT_MAX (:'w) ==> (n2w be : 'w word) <> UINT_MAXw
Proof
  strip_tac >> rewrite_tac[word_T_def] >> `UINT_MAX (:'w) < dimword (:'w)` by simp[UINT_MAX_def] >>
  `be < dimword (:'w)` by decide_tac >> simp[n2w_11]
QED

Theorem rnd_shape:
  ?be f. (rnd s j y : ('t, 'w) float) =
    if UINT_MAX (:'w) <= be then <| Sign := s; Exponent := UINT_MAXw; Significand := 0w |>
    else <| Sign := s; Exponent := n2w be; Significand := f |>
Proof
  qabbrev_tac `d = y + &LOG 2 j - &dimindex (:'t)` >> qabbrev_tac `e = if 0 < d then Num d else 0` >>
  qabbrev_tac `sh = Num (&e - y)` >> qabbrev_tac `q = j DIV 2 ** sh` >> qabbrev_tac `r = j MOD 2 ** sh` >>
  qabbrev_tac `M = q + (if 2 ** (sh - 1) < r \/ (r = 2 ** (sh - 1) /\ ODD q) then 1 else 0)` >>
  qabbrev_tac `be = if M = 2 ** (dimindex (:'t) + 1) then e + 2 else if M < 2 ** dimindex (:'t) then 0 else e + 1` >>
  qexistsl_tac [`be`, `n2w (if M = 2 ** (dimindex (:'t) + 1) then 0 else M)`] >> irule rnd_alt >>
  qexistsl_tac [`d`, `e`, `q`, `r`, `sh`] >> simp[Abbr `d`, Abbr `e`, Abbr `sh`, Abbr `q`, Abbr `r`, Abbr `M`, Abbr `be`]
QED

Theorem rnd_not_nan:
  ~float_is_nan (rnd s j y : ('t, 'w) float)
Proof
  strip_assume_tac (INST_TYPE [alpha |-> ``:'t``, beta |-> ``:'w``] rnd_shape) >> pop_assum SUBST1_TAC >>
  Cases_on `UINT_MAX (:'w) <= be` >> asm_rewrite_tac[float_is_nan_def, float_value_def] >> simp_tac (srw_ss()) [] >>
  `be < UINT_MAX (:'w)` by decide_tac >> drule n2w_not_max >> simp[]
QED

Theorem rnd_not_nan64:
  canon64 (float_to_fp64 (rnd s j y)) = float_to_fp64 (rnd s j y)
Proof
  irule canon64_number >> simp[fp64_isNan_def, fp64_to_float_float_to_fp64, rnd_not_nan]
QED
(* fmul in float.pnk. mulhu is vm.pnk's, the high word of the product. *)
Definition fmul_w_def:
  fmul_w (x : word64) (y : word64) : word64 =
    let ax = x && ((1w << 63) - 1w) in let ay = y && ((1w << 63) - 1w) in
    if 2047w << 52 <+ ax \/ 2047w << 52 <+ ay then 4095w << 51 else
    let s = (x ?? y) >>> 63 in
    if ax = 2047w << 52 then (if ay = 0w then 4095w << 51 else (s << 63) || (2047w << 52)) else
    if ay = 2047w << 52 then (if ax = 0w then 4095w << 51 else (s << 63) || (2047w << 52)) else
    if ax = 0w \/ ay = 0w then s << 63 else
    let mx = mant_w x in let ex = expo_w x in let my = mant_w y in let ey = expo_w y in
    let lo = mx * my in let hi = (n2w ((w2n mx * w2n my) DIV 2 ** 64) : word64) in
    if hi = 0w then
      (let l = top_w lo in
       if l <+ 63w then rnd_w s (lo << w2n (62w - l)) (ex + ey + l + 2958w) 52w 11w
       else rnd_w s (shr_jam_w lo 1w) (ex + ey + 3021w) 52w 11w)
    else
      (let lh = top_w hi in let s2 = lh + 2w in
       let jj0 = (hi << w2n (64w - s2)) + (lo >>> w2n s2) in
       rnd_w s (if lo && ((1w << w2n s2) - 1w) <> 0w then jj0 || 1w else jj0) (ex + ey + s2 + 3020w) 52w 11w)
End

Theorem sign_xor:
  ((fp64_to_float x).Sign = (fp64_to_float y).Sign <=> (x ?? y) >>> 63 = 0w) /\ ((x ?? y) >>> 63 = 0w \/ (x ?? y) >>> 63 = 1w)
Proof
  simp[fp64_to_float_def] >> BBLAST_TAC
QED

Theorem inf_out:
  ((s : word64) = 0w \/ s = 1w) ==>
  canon64 (float_to_fp64 (if s = 0w then float_plus_infinity (:52 # 11) else float_minus_infinity (:52 # 11))) = (s << 63) || (2047w << 52)
Proof
  rw[] >> simp[enc64, canon64_def] >> EVAL_TAC
QED

Theorem zero_out:
  ((s : word64) = 0w \/ s = 1w) ==>
  canon64 (float_to_fp64 (if s = 1w then float_minus_zero (:52 # 11) else float_plus_zero (:52 # 11))) = s << 63
Proof
  rw[] >> simp[enc64, canon64_def] >> EVAL_TAC
QED

Theorem zero64:
  x && ((1w << 63) - 1w) = 0w ==> fp64_to_float x = if x >>> 63 = 0w then float_plus_zero (:52 # 11) else float_minus_zero (:52 # 11)
Proof
  rw[fp64_to_float_def, float_plus_zero_def, float_minus_zero_def, float_negate_def, float_component_equality] >>
  rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem nz64:
  fin64 x /\ x && ((1w << 63) - 1w) <> 0w ==> ?r. float_value (fp64_to_float x) = Float r /\ r <> 0
Proof
  strip_tac >> drule dec64 >> strip_tac >> qexists_tac `-1 pow w2n (x >>> 63) * (&w2n (mant_w x) * 2 pow (w2n (expo_w x) - 1) * ulp (:52 # 11))` >>
  simp[] >> `mant_w x <> 0w` by (pop_assum kall_tac >> rpt (pop_assum mp_tac) >> rw[mant_w_def, fin64_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
  simp[POW_NZ]
QED

Theorem mant_bounds_w:
  fin64 x /\ x && ((1w << 63) - 1w) <> 0w ==>
  0w <+ mant_w x /\ mant_w x <+ 1w << 53 /\ 1w <=+ expo_w x /\ expo_w x <=+ 2046w
Proof
  rw[fin64_def, mant_w_def, expo_w_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem mant_bounds:
  fin64 x /\ x && ((1w << 63) - 1w) <> 0w ==>
  0 < w2n (mant_w x) /\ w2n (mant_w x) < 2 ** 53 /\ 1 <= w2n (expo_w x) /\ w2n (expo_w x) <= 2046
Proof
  strip_tac >> drule_all mant_bounds_w >> simp[WORD_LO, WORD_LS]
QED

Theorem sg_bits:
  w2n (((x : word64) ?? y) >>> 63) = (w2n (x >>> 63) + w2n (y >>> 63)) MOD 2 /\ w2n (x >>> 63) < 2 /\ w2n (y >>> 63) < 2
Proof
  `x >>> 63 = 0w \/ x >>> 63 = 1w` by BBLAST_TAC >> `y >>> 63 = 0w \/ y >>> 63 = 1w` by BBLAST_TAC >>
  `(x ?? y) >>> 63 = (x >>> 63) ?? (y >>> 63)` by BBLAST_TAC >> fs[] >> EVAL_TAC
QED

Definition fv64_def:
  fv64 (x : word64) = -1 pow w2n (x >>> 63) * (&w2n (mant_w x) * 2 pow (w2n (expo_w x) - 1) * ulp (:52 # 11))
End

Theorem abs_v64:
  1 <= w2n (expo_w x) ==> abs (fv64 x) = &w2n (mant_w x) * pw (&w2n (expo_w x) - 1075)
Proof
  strip_tac >> rewrite_tac[fv64_def, abs_sign, ulp64] >>
  `0 <= &w2n (mant_w x) * 2 pow (w2n (expo_w x) - 1) * pw (-1074)` by simp[REAL_LE_MUL, pw_pos, REAL_LT_IMP_LE] >>
  pop_assum (fn th => rewrite_tac[REWRITE_RULE [GSYM ABS_REFL] th]) >> rewrite_tac[GSYM REAL_MUL_ASSOC] >>
  rewrite_tac[GSYM pw_num, GSYM pw_add] >> `&(w2n (expo_w x) - 1) + -1074 = &w2n (expo_w x) - 1075 : int` by intLib.ARITH_TAC >>
  pop_assum SUBST1_TAC >> rewrite_tac[]
QED

Theorem prod_val:
  1 <= w2n (expo_w x) /\ 1 <= w2n (expo_w y) ==>
  abs (fv64 x * fv64 y) / ulp (:52 # 11) = &(w2n (mant_w x) * w2n (mant_w y)) * pw (&(w2n (expo_w x) + w2n (expo_w y)) - 1076)
Proof
  strip_tac >> rewrite_tac[REAL_ABS_MUL] >> imp_res_tac abs_v64 >> asm_rewrite_tac[ulp64] >>
  `0 < pw (-1074)` by simp[pw_pos] >> simp[REAL_EQ_LDIV_EQ] >> rewrite_tac[GSYM REAL_OF_NUM_MUL] >>
  `pw (&w2n (expo_w x) - 1075) * pw (&w2n (expo_w y) - 1075) = pw (&(w2n (expo_w x) + w2n (expo_w y)) - 1076) * pw (-1074)` by
    (rewrite_tac[GSYM pw_add] >> AP_TERM_TAC >> intLib.ARITH_TAC) >>
  pop_assum mp_tac >> mul_ac2 >> strip_tac >> metis_tac[REAL_MUL_ASSOC, REAL_MUL_COMM]
QED

Theorem fv64_pos:
  fin64 x /\ x && ((1w << 63) - 1w) <> 0w ==> 0 < &w2n (mant_w x) * 2 pow (w2n (expo_w x) - 1) * ulp (:52 # 11)
Proof
  strip_tac >> drule_all mant_bounds >> strip_tac >> irule REAL_LT_MUL >> simp[] >> irule REAL_LT_MUL >> simp[]
QED

Theorem prod_sign:
  fin64 x /\ x && ((1w << 63) - 1w) <> 0w /\ fin64 y /\ y && ((1w << 63) - 1w) <> 0w ==>
  (fv64 x * fv64 y < 0 <=> (x ?? y) >>> 63 = 1w) /\ fv64 x * fv64 y <> 0
Proof
  strip_tac >> imp_res_tac fv64_pos >> rewrite_tac[fv64_def] >>
  qabbrev_tac `A = &w2n (mant_w x) * 2 pow (w2n (expo_w x) - 1) * ulp (:52 # 11)` >>
  qabbrev_tac `B = &w2n (mant_w y) * 2 pow (w2n (expo_w y) - 1) * ulp (:52 # 11)` >>
  `0 < A * B` by simp[REAL_LT_MUL] >>
  `(x >>> 63 = 0w \/ x >>> 63 = 1w) /\ (y >>> 63 = 0w \/ y >>> 63 = 1w) /\ (x ?? y) >>> 63 = (x >>> 63) ?? (y >>> 63)` by BBLAST_TAC >>
  pop_assum SUBST1_TAC >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >> TRY (`-A * B = -(A * B) /\ A * -B = -(A * B) /\ -A * -B = A * B` by REAL_ARITH_TAC) >> lin_tac
QED

(* The finite non-zero product, given any correct description of it: rnd_w rounds it to what IEEE multiplication gives. *)
Theorem fmul_branch:
  fin64 x /\ x && ((1w << 63) - 1w) <> 0w /\ fin64 y /\ y && ((1w << 63) - 1w) <> 0w /\
  jam (w2n jj) (&w2n yy - 4096) (&(w2n (mant_w x) * w2n (mant_w y)) * pw (&(w2n (expo_w x) + w2n (expo_w y)) - 1076)) /\
  2 ** 54 <= w2n jj /\ w2n jj < 2 ** 63 /\ w2n yy < 2 ** 20 ==>
  rnd_w ((x ?? y) >>> 63) jj yy 52w 11w = canon64 (float_to_fp64 (SND (float_mul roundTiesToEven (fp64_to_float x) (fp64_to_float y))))
Proof
  strip_tac >> `float_value (fp64_to_float x) = Float (fv64 x) /\ float_value (fp64_to_float y) = Float (fv64 y)` by
    (rewrite_tac[fv64_def] >> conj_tac >> irule dec64 >> first_assum ACCEPT_TAC) >>
  Q.SUBGOAL_THEN `(x ?? y) >>> 63 = 0w \/ (x ?? y) >>> 63 = 1w` assume_tac >- BBLAST_TAC >>
  mp_tac prod_sign >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  Q.SUBGOAL_THEN `(fp64_to_float x).Sign = (fp64_to_float y).Sign <=> (x ?? y) >>> 63 = 0w` assume_tac >- simp[sign_xor] >>
  `1 <= w2n (expo_w x) /\ 1 <= w2n (expo_w y)` by metis_tac[mant_bounds] >>
  qabbrev_tac `sg = (x ?? y) >>> 63` >> asm_rewrite_tac[float_mul_def] >> simp_tac (srw_ss()) [frwf_snd] >>
  `float_round roundTiesToEven (sg <> 0w) (fv64 x * fv64 y) =
     (rnd (w2w sg) (w2n jj) (&w2n yy - 4096) : (52, 11) float)` by
    (irule float_round_rnd_s >> asm_rewrite_tac[] >>
     mp_tac prod_val >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >> rpt conj_tac
     >- simp[] >- (simp[] >> fs[])
     >- (qpat_assum `sg = 0w \/ _` strip_assume_tac >> asm_rewrite_tac[] >> EVAL_TAC)
     >- (qpat_assum `sg = 0w \/ _` strip_assume_tac >> asm_rewrite_tac[] >> EVAL_TAC)
     >> first_assum ACCEPT_TAC) >>
  pop_assum SUBST1_TAC >> rewrite_tac[rnd_not_nan64] >>
  `rnd_w sg jj yy 52w 11w = float_to_fp64 (rnd (w2w sg) (w2n jj) (&w2n yy - 4096))` by (irule rnd_w_64 >> asm_rewrite_tac[]) >>
  first_assum ACCEPT_TAC
QED

Theorem log2_bounds:
  0 < P ==> 2 ** LOG 2 P <= P /\ P < 2 ** (LOG 2 P + 1)
Proof
  strip_tac >> drule logrootTheory.LOG2_PROPERTY >> simp[ADD1]
QED

Theorem lsl_n2w:
  P * 2 ** k < 2 ** 64 ==> (n2w P : word64) << k = n2w (P * 2 ** k)
Proof
  simp[WORD_MUL_LSL, word_mul_n2w]
QED

Theorem fmul_caseA1:
  0 < P /\ P < 2 ** 64 /\ LOG 2 P < 63 ==>
  (n2w P : word64) << w2n (62w - n2w (LOG 2 P) : word64) = n2w (P * 2 ** (62 - LOG 2 P)) /\
  2 ** 62 <= P * 2 ** (62 - LOG 2 P) /\ P * 2 ** (62 - LOG 2 P) < 2 ** 63
Proof
  strip_tac >> drule log2_bounds >> strip_tac >> qabbrev_tac `L = LOG 2 P` >>
  `(62w - n2w L : word64) = n2w (62 - L) /\ w2n (n2w (62 - L) : word64) = 62 - L` by
    (`L <= 62` by decide_tac >> conj_tac >- (`(62w : word64) = n2w 62` by simp[] >> pop_assum SUBST1_TAC >> irule wl_sub >> nat_tac) >> simp[]) >>
  asm_rewrite_tac[] >>
  `2 ** 62 = 2 ** L * 2 ** (62 - L) /\ 2 ** 63 = 2 ** (L + 1) * 2 ** (62 - L)` by (simp[GSYM EXP_ADD] >> nat_tac) >>
  `2 ** 62 <= P * 2 ** (62 - L) /\ P * 2 ** (62 - L) < 2 ** 63` by
    (asm_rewrite_tac[] >> conj_tac >- (irule LESS_MONO_MULT >> simp[]) >> simp[LT_MULT_RCANCEL]) >>
  asm_rewrite_tac[] >> irule lsl_n2w >> nat_tac
QED

Theorem div_facts:
  0 < D ==> D * (P DIV D) <= P /\ P < D * (P DIV D) + D
Proof
  strip_tac >> drule DIVISION >> disch_then (qspec_then `P` strip_assume_tac) >> decide_tac
QED

Theorem jam_shr_range:
  2 ** (62 + d) <= P /\ P < 2 ** (63 + d) ==> 2 ** 62 <= jam_shr P d /\ jam_shr P d < 2 ** 63
Proof
  strip_tac >> `0 < 2 ** d` by simp[] >> drule div_facts >> disch_then (qspec_then `P` strip_assume_tac) >>
  qabbrev_tac `Q = P DIV 2 ** d` >> qabbrev_tac `D = 2 ** d` >>
  `2 ** (62 + d) = D * 2 ** 62 /\ 2 ** (63 + d) = D * 2 ** 63` by simp[Abbr `D`, EXP_ADD] >>
  `D * Q < D * 2 ** 63` by (irule LESS_EQ_LESS_TRANS >> qexists_tac `P` >> fs[]) >>
  `D * 2 ** 62 < D * (Q + 1)` by (irule LESS_EQ_LESS_TRANS >> qexists_tac `P` >> fs[LEFT_ADD_DISTRIB]) >>
  `Q < 2 ** 63 /\ 2 ** 62 < Q + 1` by fs[LT_MULT_LCANCEL] >>
  rewrite_tac[jam_shr_def] >> qpat_x_assum `Abbrev (Q = _)` (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  asm_rewrite_tac[] >> rw[] >> TRY nat_tac >> CCONTR_TAC >> `P DIV D = 2 ** 63 - 1` by nat_tac >> qpat_x_assum `~ODD _` mp_tac >> pop_assum SUBST1_TAC >> EVAL_TAC
QED

Theorem fmul_caseB:
  2 ** 64 <= P /\ P < 2 ** 106 ==>
  LOG 2 (P DIV 2 ** 64) + 2 < 64 /\ w2n (n2w (LOG 2 (P DIV 2 ** 64)) + 2w : word64) = LOG 2 (P DIV 2 ** 64) + 2 /\
  (if (n2w P : word64) && ((1w << (LOG 2 (P DIV 2 ** 64) + 2)) - 1w) <> 0w
   then ((n2w (P DIV 2 ** 64) : word64) << w2n (64w - (n2w (LOG 2 (P DIV 2 ** 64)) + 2w) : word64) + (n2w P >>> (LOG 2 (P DIV 2 ** 64) + 2))) || 1w
   else (n2w (P DIV 2 ** 64) : word64) << w2n (64w - (n2w (LOG 2 (P DIV 2 ** 64)) + 2w) : word64) + (n2w P >>> (LOG 2 (P DIV 2 ** 64) + 2))) =
    n2w (jam_shr P (LOG 2 (P DIV 2 ** 64) + 2)) /\
  2 ** (62 + (LOG 2 (P DIV 2 ** 64) + 2)) <= P /\ P < 2 ** (63 + (LOG 2 (P DIV 2 ** 64) + 2))
Proof
  ((strip_tac >> qabbrev_tac `H = P DIV 2 ** 64` >> qabbrev_tac `R = P MOD 2 ** 64`)) >>
    ((`P = H * 2 ** 64 + R /\ R < 2 ** 64` by (qunabbrev_tac `H` >> qunabbrev_tac `R` >> `(0:num) < 2 ** 64` by simp[] >> drule DIVISION >> disch_then (qspec_then `P` strip_assume_tac) >> conj_tac >> first_assum ACCEPT_TAC))) >>
    ((`0 < H /\ H < 2 ** 42` by (simp[Abbr `H`, X_LT_DIV, DIV_LT_X] >> nat_tac))) >>
    ((`2 ** LOG 2 H <= H /\ H < 2 ** (LOG 2 H + 1)` by (irule log2_bounds >> first_assum ACCEPT_TAC) >> qabbrev_tac `lh = LOG 2 H`)) >>
    ((`lh < 42` by (CCONTR_TAC >> `2 ** 42 <= 2 ** lh` by (irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >> nat_tac))) >>
    ((`(n2w lh + 2w : word64) = n2w (lh + 2)` by rewrite_tac[word_add_n2w] >> pop_assum SUBST1_TAC >>
  `w2n (n2w (lh + 2) : word64) = lh + 2` by (simp[] >> nat_tac) >> pop_assum SUBST1_TAC)) >>
    ((`(64w - n2w (lh + 2) : word64) = n2w (62 - lh)` by (`(64w : word64) = n2w 64` by simp[] >> pop_assum SUBST1_TAC >>
          `62 - lh = 64 - (lh + 2)` by nat_tac >> pop_assum SUBST1_TAC >> irule wl_sub >> nat_tac) >> pop_assum SUBST1_TAC >>
  `w2n (n2w (62 - lh) : word64) = 62 - lh` by (simp[] >> nat_tac) >> pop_assum SUBST1_TAC)) >>
    ((`2 ** 64 = 2 ** (62 - lh) * 2 ** (lh + 2) /\ 2 ** 63 = 2 ** (lh + 1) * 2 ** (62 - lh)` by (rewrite_tac[GSYM EXP_ADD] >> conj_tac >> AP_TERM_TAC >> nat_tac) >>
       `H * 2 ** (62 - lh) < 2 ** 63` by (qpat_assum `2 ** 63 = _` SUBST1_TAC >> simp[LT_MULT_RCANCEL]) >>
       `(n2w H : word64) << (62 - lh) = n2w (H * 2 ** (62 - lh))` by (irule lsl_n2w >> nat_tac) >> pop_assum SUBST1_TAC)) >>
    ((`(H * 2 ** (62 - lh)) * 2 ** (lh + 2) = H * 2 ** 64` by (rewrite_tac[GSYM MULT_ASSOC, GSYM EXP_ADD] >> AP_TERM_TAC >> AP_TERM_TAC >> nat_tac))) >>
    ((`P = (H * 2 ** (62 - lh)) * 2 ** (lh + 2) + R` by (pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC))) >>
    ((`(n2w P : word64) = n2w R` by (qpat_assum `Abbrev (R = _)` (fn th => rewrite_tac [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
           ONCE_REWRITE_TAC [GSYM n2w_mod] >> simp_tac (srw_ss()) []) >> pop_assum SUBST1_TAC >>
       `(n2w R : word64) >>> (lh + 2) = n2w (R DIV 2 ** (lh + 2))` by (irule wl_lsr >> first_assum ACCEPT_TAC) >> pop_assum SUBST1_TAC)) >>
    ((`(n2w R : word64) && ((1w << (lh + 2)) - 1w) = n2w (R MOD 2 ** (lh + 2))` by (irule wl_mask >> nat_tac) >> pop_assum SUBST1_TAC >>
       `0 < 2 ** (lh + 2)` by simp_tac (srw_ss()) [] >>
       `R MOD 2 ** (lh + 2) = P MOD 2 ** (lh + 2)` by (qpat_assum `P = _ * _ * _ + R` SUBST1_TAC >> simp_tac (srw_ss()) [MOD_TIMES]) >>
       `P DIV 2 ** (lh + 2) = H * 2 ** (62 - lh) + R DIV 2 ** (lh + 2)` by (qpat_assum `P = _ * _ * _ + R` SUBST1_TAC >> simp_tac (srw_ss()) [ADD_DIV_ADD_DIV]) >>
       rewrite_tac[word_add_n2w] >> qpat_x_assum `P DIV _ = _` (SUBST1_TAC o SYM) >> qpat_x_assum `R MOD _ = _` SUBST1_TAC)) >>
    ((`2 ** (62 + (lh + 2)) = 2 ** lh * 2 ** 64 /\ 2 ** (63 + (lh + 2)) = 2 ** (lh + 1) * 2 ** 64 /\ 2 ** (lh + 1) = 2 * 2 ** lh` by
         (rewrite_tac[GSYM EXP_ADD, GSYM EXP] >> rpt conj_tac >> AP_TERM_TAC >> nat_tac) >>
       `2 ** (62 + (lh + 2)) <= P /\ P < 2 ** (63 + (lh + 2))` by nat_tac >>
       `2 ** (lh + 2) = 2 * 2 ** (lh + 1) /\ 2 ** (lh + 2) <= 2 ** 64` by
         (conj_tac >- (rewrite_tac[GSYM EXP] >> AP_TERM_TAC >> nat_tac) >> irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >>
       `P DIV 2 ** (lh + 2) < 2 ** 64` by (simp_tac (srw_ss()) [DIV_LT_X] >> nat_tac) >>
       `P MOD 2 ** (lh + 2) < 2 ** 64` by (`P MOD 2 ** (lh + 2) < 2 ** (lh + 2)` by simp_tac (srw_ss()) [MOD_LESS] >> nat_tac) >>
       `((n2w (P MOD 2 ** (lh + 2)) : word64) <> 0w) <=> P MOD 2 ** (lh + 2) <> 0` by (`(0w : word64) = n2w 0` by simp_tac (srw_ss()) [] >> pop_assum SUBST1_TAC >>
          irule (METIS_PROVE [] ``(a <=> b) ==> (~a <=> ~b)``) >> irule wl_eq >> nat_tac) >> pop_assum SUBST1_TAC >>
       qpat_assum `P DIV _ < 2 ** 64` (fn th => rewrite_tac[MATCH_MP or1 th]) >> rewrite_tac[jam_shr_def] >> rw[] >> nat_tac))
QED

Theorem jam_exact_scale:
  jam (P * 2 ** k) (y0 - &k) (&P * pw y0)
Proof
  `&P * pw y0 = &(P * 2 ** k) * pw (y0 - &k)` by
    (rewrite_tac[GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW, GSYM pw_num, GSYM REAL_MUL_ASSOC, GSYM pw_add] >>
     `&k + (y0 - &k) = y0 : int` by intLib.ARITH_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[]) >>
  pop_assum SUBST1_TAC >> rewrite_tac[jam_exact]
QED

val nan_tac = ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule nan_out64 >> fs[cls64] >>
  Cases_on `float_value (fp64_to_float x)` >> Cases_on `float_value (fp64_to_float y)` >> fs[float_mul_def, some_nan_properties];
val sgn_tac = qpat_assum `_.Sign = _.Sign <=> _` (fn th => rewrite_tac[th]) >> ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule (SIMP_RULE (srw_ss()) [] inf_out) >> first_assum ACCEPT_TAC;
val zsgn_tac = qpat_assum `_.Sign = _.Sign <=> _` (fn th => rewrite_tac[th]) >>
  `(~(sg = 0w)) <=> sg = 1w` by (qpat_assum `sg = 0w \/ _` strip_assume_tac >> asm_rewrite_tac[] >> EVAL_TAC) >> asm_rewrite_tac[] >>
  ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule (SIMP_RULE (srw_ss()) [] zero_out) >> first_assum ACCEPT_TAC;
val abbr_back = qpat_assum `Abbrev (M1 = _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (M2 = _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (E1 = _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (E2 = _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  qpat_assum `Abbrev (P = _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]);

(* fmul: IEEE multiplication. *)
Theorem fmul_w_correct:
  fmul_w x y = ieee_ops.f_mul x y
Proof
  (rewrite_tac[ieee_ops_def] >> simp_tac (srw_ss()) [] >> rewrite_tac[fp64_mul_def] >> rewrite_tac[fmul_w_def] >> simp_tac std_ss [LET_THM]) >>
  (Cases_on `2047w << 52 <+ x && ((1w << 63) - 1w) \/ 2047w << 52 <+ y && ((1w << 63) - 1w)` >> asm_rewrite_tac[])
  >- nan_tac
  >> (`float_value (fp64_to_float x) <> NaN /\ float_value (fp64_to_float y) <> NaN` by fs[cls64] >>
       qabbrev_tac `sg = (x ?? y) >>> 63` >>
       Q.SUBGOAL_THEN `((fp64_to_float x).Sign = (fp64_to_float y).Sign <=> sg = 0w) /\ (sg = 0w \/ sg = 1w)` (MAP_EVERY assume_tac o CONJUNCTS)
         >- simp[Abbr `sg`, sign_xor]) >>
  (Cases_on `x && ((1w << 63) - 1w) = 2047w << 52` >> asm_rewrite_tac[])
  >- (`float_value (fp64_to_float x) = Infinity` by fs[cls64] >> Cases_on `y && ((1w << 63) - 1w) = 0w` >> asm_rewrite_tac[]
  >- (ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule nan_out64 >> drule zero64 >> strip_tac >> asm_rewrite_tac[] >>
      Cases_on `y >>> 63 = 0w` >> asm_rewrite_tac[] >> simp[float_mul_def, some_nan_properties])
  >> Cases_on `y && ((1w << 63) - 1w) = 2047w << 52`
  >- (`float_value (fp64_to_float y) = Infinity` by fs[cls64] >> asm_rewrite_tac[float_mul_def] >> simp_tac (srw_ss()) [] >> sgn_tac)
  >> `fin64 y` by fs[fin64_def, cls64] >> drule_all nz64 >> strip_tac >> asm_rewrite_tac[float_mul_def] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >> sgn_tac)
  >> (`fin64 x` by fs[fin64_def, cls64] >> Cases_on `y && ((1w << 63) - 1w) = 2047w << 52` >> asm_rewrite_tac[]
  >- (`float_value (fp64_to_float y) = Infinity` by fs[cls64] >> Cases_on `x && ((1w << 63) - 1w) = 0w` >> asm_rewrite_tac[]
      >- (ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule nan_out64 >> drule zero64 >> strip_tac >> asm_rewrite_tac[] >>
          Cases_on `x >>> 63 = 0w` >> asm_rewrite_tac[] >> simp[float_mul_def, some_nan_properties])
      >> drule_all nz64 >> strip_tac >> asm_rewrite_tac[float_mul_def] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >> sgn_tac)) >>
  (`fin64 y` by fs[fin64_def, cls64] >> Cases_on `x && ((1w << 63) - 1w) = 0w \/ y && ((1w << 63) - 1w) = 0w` >> asm_rewrite_tac[])
  >- (`?rx ry. float_value (fp64_to_float x) = Float rx /\ float_value (fp64_to_float y) = Float ry /\ rx * ry = 0` by
          (qpat_x_assum `_ \/ _` strip_assume_tac
           >- (`?ry. float_value (fp64_to_float y) = Float ry` by fs[cls64] >> qexistsl_tac [`0`, `ry`] >> drule zero64 >> rw[] >> simp[])
           >> `?rx. float_value (fp64_to_float x) = Float rx` by fs[cls64] >> qexistsl_tac [`rx`, `0`] >> drule zero64 >> rw[] >> simp[]) >>
        asm_rewrite_tac[float_mul_def] >> simp_tac (srw_ss()) [frwf_snd] >> asm_rewrite_tac[round_zero_val] >> zsgn_tac)
  >> (qpat_x_assum `~(_ \/ _)` (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
       qspec_then `x` mp_tac (GEN_ALL mant_bounds) >> qspec_then `y` mp_tac (GEN_ALL mant_bounds) >> asm_rewrite_tac[] >> rpt strip_tac >>
       qabbrev_tac `M1 = w2n (mant_w x)` >> qabbrev_tac `M2 = w2n (mant_w y)` >> qabbrev_tac `E1 = w2n (expo_w x)` >> qabbrev_tac `E2 = w2n (expo_w y)` >>
       `mant_w x * mant_w y = n2w (M1 * M2) /\ expo_w x = n2w E1 /\ expo_w y = n2w E2` by
         (qunabbrev_tac `M1` >> qunabbrev_tac `M2` >> qunabbrev_tac `E1` >> qunabbrev_tac `E2` >> rewrite_tac[GSYM word_mul_n2w, n2w_w2n]) >>
       qpat_assum `mant_w x * mant_w y = _` (fn th => rewrite_tac[th]) >> qpat_assum `expo_w x = _` (fn th => rewrite_tac[th]) >>
       qpat_assum `expo_w y = _` (fn th => rewrite_tac[th]) >> rewrite_tac[GSYM (EVAL ``2 ** 64 : num``)] >>
       qabbrev_tac `P = M1 * M2` >> `0 < P /\ P < 2 ** 106` by
         (qunabbrev_tac `P` >> conj_tac >- (irule LESS_MULT2 >> nat_tac) >>
          `M1 * M2 <= (2 ** 53 - 1) * (2 ** 53 - 1)` by (irule LESS_MONO_MULT2 >> nat_tac) >> pop_assum mp_tac >> CONV_TAC (LAND_CONV (RAND_CONV EVAL)) >> nat_tac)) >>
  (`P DIV 2 ** 64 < 2 ** 64` by (simp_tac (srw_ss()) [DIV_LT_X] >> nat_tac) >>
       `((n2w (P DIV 2 ** 64) : word64) = 0w) <=> P DIV 2 ** 64 = 0` by (`(0w : word64) = n2w 0` by simp_tac (srw_ss()) [] >> pop_assum SUBST1_TAC >> irule wl_eq >> nat_tac) >>
       pop_assum SUBST1_TAC >> qpat_x_assum `Abbrev (sg = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
       Cases_on `P DIV 2 ** 64 = 0` >> asm_rewrite_tac[])
  >- ((`P < 2 ** 64` by (qpat_x_assum `P DIV _ = 0` mp_tac >> simp_tac (srw_ss()) [DIV_EQ_0]) >>
       `top_w (n2w P) = n2w (LOG 2 P)` by (`(n2w P : word64) <> 0w` by (`(0w : word64) = n2w 0` by simp_tac (srw_ss()) [] >> pop_assum SUBST1_TAC >>
            `((n2w P : word64) = n2w 0) <=> P = 0` by (irule wl_eq >> nat_tac) >> pop_assum SUBST1_TAC >> nat_tac) >>
          drule top_w_log2 >> disch_then SUBST1_TAC >> `w2n (n2w P : word64) = P` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
          pop_assum SUBST1_TAC >> rewrite_tac[]) >> pop_assum SUBST1_TAC >>
       drule log2_bounds >> strip_tac >> `LOG 2 P < 64` by (CCONTR_TAC >> `2 ** 64 <= 2 ** LOG 2 P` by (irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >> nat_tac) >>
       `((n2w (LOG 2 P) : word64) <+ 63w) <=> LOG 2 P < 63` by (`(63w : word64) = n2w 63` by simp_tac (srw_ss()) [] >> pop_assum SUBST1_TAC >> irule wl_lo >> nat_tac) >>
       pop_assum SUBST1_TAC >> Cases_on `LOG 2 P < 63` >> asm_rewrite_tac[])
      >- (mp_tac fmul_caseA1 >> impl_tac >- nat_tac >> strip_tac >> qpat_x_assum `_ << _ = _` SUBST1_TAC >>
        `(n2w E1 + n2w E2 + n2w (LOG 2 P) + 2958w : word64) = n2w (E1 + E2 + LOG 2 P + 2958)` by rewrite_tac[word_add_n2w] >> pop_assum SUBST1_TAC >>
        `w2n (n2w (P * 2 ** (62 - LOG 2 P)) : word64) = P * 2 ** (62 - LOG 2 P)` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
        `w2n (n2w (E1 + E2 + LOG 2 P + 2958) : word64) = E1 + E2 + LOG 2 P + 2958` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
        irule fmul_branch >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> abbr_back >> asm_rewrite_tac[] >> TRY nat_tac >>
        `&(E1 + E2 + LOG 2 P + 2958) - 4096 = (&(E1 + E2) - 1076) - &(62 - LOG 2 P) : int` by intLib.ARITH_TAC >> pop_assum SUBST1_TAC >>
        rewrite_tac[jam_exact_scale])
      >> (`2 ** 63 <= P` by (`LOG 2 P = 63` by nat_tac >> qpat_x_assum `2 ** LOG 2 P <= P` mp_tac >> asm_rewrite_tac[]) >>
        `shr_jam_w (n2w P) 1w = n2w (jam_shr P 1)` by (`(1w : word64) = n2w 1` by simp_tac (srw_ss()) [] >> pop_assum SUBST1_TAC >> irule shr_jam_nat >> nat_tac) >>
        pop_assum SUBST1_TAC >>
        `(n2w E1 + n2w E2 + 3021w : word64) = n2w (E1 + E2 + 3021)` by rewrite_tac[word_add_n2w] >> pop_assum SUBST1_TAC >>
        `2 ** 62 <= jam_shr P 1 /\ jam_shr P 1 < 2 ** 63` by (irule jam_shr_range >> simp_tac (srw_ss()) [] >> nat_tac) >>
        `w2n (n2w (jam_shr P 1) : word64) = jam_shr P 1` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
        `w2n (n2w (E1 + E2 + 3021) : word64) = E1 + E2 + 3021` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
        irule fmul_branch >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> abbr_back >> asm_rewrite_tac[] >> TRY nat_tac >>
        `&(E1 + E2 + 3021) - 4096 = (&(E1 + E2) - 1076) + &1 : int` by intLib.ARITH_TAC >> pop_assum SUBST1_TAC >>
        rewrite_tac[jam_shr_exact]))
  >> (`2 ** 64 <= P` by (qpat_x_assum `P DIV _ <> 0` mp_tac >> simp_tac (srw_ss()) [DIV_EQ_0] >> nat_tac) >>
       `top_w (n2w (P DIV 2 ** 64)) = n2w (LOG 2 (P DIV 2 ** 64))` by
         (`(n2w (P DIV 2 ** 64) : word64) <> 0w` by (`(0w : word64) = n2w 0` by simp_tac (srw_ss()) [] >> pop_assum SUBST1_TAC >>
            `((n2w (P DIV 2 ** 64) : word64) = n2w 0) <=> P DIV 2 ** 64 = 0` by (irule wl_eq >> nat_tac) >> pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC) >>
          drule top_w_log2 >> disch_then SUBST1_TAC >>
          `w2n (n2w (P DIV 2 ** 64) : word64) = P DIV 2 ** 64` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
          pop_assum SUBST1_TAC >> rewrite_tac[]) >> pop_assum SUBST1_TAC >>
       mp_tac fmul_caseB >> impl_tac >- nat_tac >> strip_tac >>
       qpat_assum `w2n (n2w _ + 2w) = _` SUBST1_TAC >> qpat_x_assum `(if _ then _ else _) = _` SUBST1_TAC >>
       qabbrev_tac `lh = LOG 2 (P DIV 2 ** 64)` >>
       `(n2w E1 + n2w E2 + (n2w lh + 2w) + 3020w : word64) = n2w (E1 + E2 + (lh + 2) + 3020)` by rewrite_tac[word_add_n2w] >> pop_assum SUBST1_TAC >>
       `2 ** 62 <= jam_shr P (lh + 2) /\ jam_shr P (lh + 2) < 2 ** 63` by (irule jam_shr_range >> conj_tac >> first_assum ACCEPT_TAC) >>
       `w2n (n2w (jam_shr P (lh + 2)) : word64) = jam_shr P (lh + 2)` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
       `w2n (n2w (E1 + E2 + (lh + 2) + 3020) : word64) = E1 + E2 + (lh + 2) + 3020` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
       irule fmul_branch >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> abbr_back >> asm_rewrite_tac[] >> TRY nat_tac >>
       `&(E1 + E2 + (lh + 2) + 3020) - 4096 = (&(E1 + E2) - 1076) + &(lh + 2) : int` by intLib.ARITH_TAC >> pop_assum SUBST1_TAC >>
       rewrite_tac[jam_shr_exact])
QED

(* ---- Conversion from a long ---- *)

(* fitof in float.pnk. *)
Definition fitof_w_def:
  fitof_w (x : word64) : word64 =
    if x = 0w then 0w else
    let s = x >>> 63 in let n = (if s <> 0w then 0w - x else x) in let l = top_w n in
    if l <+ 63w then rnd_w s (n << w2n (62w - l)) (l + 5108w) 52w 11w else rnd_w s (n >>> 1) 5171w 52w 11w
End

(* float_round_rnd, for a result rnd shows is not a zero, whatever the sign of zero would have been. *)
Theorem float_round_rnd_nz:
  2 ** (dimindex (:'t) + 2) <= j /\ jam j y (abs x / ulp (:'t # 'w)) /\ x <> 0 /\
  s = (if x < 0 then 1w else 0w) /\ 2 <= dimindex (:'w) /\ ~float_is_zero (rnd s j y : ('t, 'w) float) ==>
  float_round roundTiesToEven toneg x = (rnd s j y : ('t, 'w) float)
Proof
  strip_tac >> drule_all float_round_rnd >> disch_then (qspec_then `toneg` SUBST1_TAC) >> asm_rewrite_tac[]
QED

(* With y not negative the value is at least one unit, so rnd is normal or infinite, never zero. *)
Theorem rnd_nz:
  2 ** (dimindex (:'t) + 2) <= j /\ 0 <= y ==> ~float_is_zero (rnd s j y : ('t, 'w) float)
Proof
  strip_tac >>
  qabbrev_tac `d = y + &LOG 2 j - &dimindex (:'t)` >> qabbrev_tac `e = if 0 < d then Num d else 0` >>
  qabbrev_tac `sh = Num (&e - y)` >> qabbrev_tac `q = j DIV 2 ** sh` >> qabbrev_tac `r = j MOD 2 ** sh` >>
  qabbrev_tac `M = q + (if 2 ** (sh - 1) < r \/ (r = 2 ** (sh - 1) /\ ODD q) then 1 else 0)` >>
  qabbrev_tac `be = if M = 2 ** (dimindex (:'t) + 1) then e + 2 else if M < 2 ** dimindex (:'t) then 0 else e + 1` >>
  `(rnd s j y : ('t, 'w) float) =
    if UINT_MAX (:'w) <= be then <| Sign := s; Exponent := UINT_MAXw; Significand := 0w |>
    else <| Sign := s; Exponent := n2w be; Significand := n2w (if M = 2 ** (dimindex (:'t) + 1) then 0 else M) |>` by
    (irule rnd_alt >> qexistsl_tac [`d`, `e`, `q`, `r`, `sh`] >> simp[Abbr `d`, Abbr `e`, Abbr `sh`, Abbr `q`, Abbr `r`, Abbr `M`, Abbr `be`]) >>
  pop_assum SUBST1_TAC >>
  `0 < e ==> 2 ** dimindex (:'t) <= q` by (qunabbrev_tac `q` >> mp_tac (Q.INST [`tb` |-> `dimindex (:'t)`] (SPEC_ALL rnd_norm)) >>
     impl_tac >- simp[Abbr `d`, Abbr `e`, Abbr `sh`] >> simp[]) >>
  `0 < j` by (irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** (dimindex (:'t) + 2)` >> simp[]) >>
  `2 ** LOG 2 j <= j /\ j < 2 ** SUC (LOG 2 j)` by metis_tac[logrootTheory.LOG2_PROPERTY] >>
  `dimindex (:'t) + 2 <= LOG 2 j` by (CCONTR_TAC >> `SUC (LOG 2 j) <= dimindex (:'t) + 2` by decide_tac >>
     `2 ** SUC (LOG 2 j) <= 2 ** (dimindex (:'t) + 2)` by simp[EXP_BASE_LE_MONO] >> decide_tac) >>
  `0 < d` by (simp[Abbr `d`] >> intLib.ARITH_TAC) >> `0 < e` by (simp[Abbr `e`] >> intLib.ARITH_TAC) >>
  `2 ** dimindex (:'t) <= M` by (res_tac >> simp[Abbr `M`] >> rw[] >> decide_tac) >>
  `1 <= be` by (simp[Abbr `be`] >> rw[] >> decide_tac) >>
  rewrite_tac[float_is_zero] >> IF_CASES_TAC >> simp_tac (srw_ss()) []
  >- (rewrite_tac[word_T_def] >> `0 < UINT_MAX (:'w) /\ UINT_MAX (:'w) < dimword (:'w)` by simp[UINT_MAX_def, ONE_LT_dimword] >>
      simp[n2w_11])
  >> `be < dimword (:'w)` by (`UINT_MAX (:'w) < dimword (:'w)` by simp[UINT_MAX_def] >> decide_tac) >> simp[n2w_11]
QED

Theorem neg_bounds_w:
  (x : word64) <> 0w ==> (~word_msb x ==> 0w <+ x /\ x <=+ 0x8000000000000000w) /\ (word_msb x ==> 0w <+ -x /\ -x <=+ 0x8000000000000000w)
Proof
  BBLAST_TAC
QED

Theorem neg_bounds:
  (x : word64) <> 0w ==> (~word_msb x ==> 0 < w2n x /\ w2n x <= 2 ** 63) /\ (word_msb x ==> 0 < w2n (-x) /\ w2n (-x) <= 2 ** 63)
Proof
  strip_tac >> drule neg_bounds_w >> simp[WORD_LO, WORD_LS]
QED

Theorem int_abs_word:
  x <> 0w ==>
  abs (real_of_int (w2i (x : word64))) = &w2n (if x >>> 63 <> 0w then 0w - x else x) /\
  (real_of_int (w2i x) < 0 <=> x >>> 63 = 1w) /\ (x >>> 63 = 0w \/ x >>> 63 = 1w) /\
  0 < w2n (if x >>> 63 <> 0w then 0w - x else x) /\ w2n (if x >>> 63 <> 0w then 0w - x else x) <= 2 ** 63
Proof
  strip_tac >> drule neg_bounds >> strip_tac >>
  `(x >>> 63 <> 0w <=> word_msb x) /\ (x >>> 63 = 1w <=> word_msb x) /\ (x >>> 63 = 0w \/ x >>> 63 = 1w)` by BBLAST_TAC >>
  asm_rewrite_tac[] >> rewrite_tac[WORD_SUB_LZERO, integer_wordTheory.w2i_def] >> Cases_on `word_msb x` >> fs[] >>
  simp_tac (srw_ss()) [intrealTheory.real_of_int_neg, intrealTheory.real_of_int_num, ABS_NEG, ABS_N] >> fs[]
QED

Theorem div_ulp64:
  a * pw 1074 = a / ulp (:52 # 11)
Proof
  rewrite_tac[ulp64, real_div] >> `inv (pw (-1074)) = pw 1074` by (ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule REAL_RINV_UNIQ >> rewrite_tac[GSYM pw_add] >> simp[pw_def]) >>
  pop_assum SUBST1_TAC >> rewrite_tac[]
QED

Theorem fitof_branch:
  x <> 0w /\ jam (w2n jj) (&w2n yy - 4096) (&w2n (if x >>> 63 <> 0w then 0w - x else x) * pw 1074) /\
  2 ** 54 <= w2n jj /\ w2n jj < 2 ** 63 /\ 4096 <= w2n yy /\ w2n yy < 2 ** 20 ==>
  rnd_w (x >>> 63) jj yy 52w 11w = canon64 (float_to_fp64 (float_round roundTiesToEven F (real_of_int (w2i x))))
Proof
  strip_tac >> drule int_abs_word >> strip_tac >>
  `float_round roundTiesToEven F (real_of_int (w2i x)) = (rnd (w2w (x >>> 63)) (w2n jj) (&w2n yy - 4096) : (52, 11) float)` by
    (irule float_round_rnd_nz >> asm_rewrite_tac[] >> rpt conj_tac
     >| [irule rnd_nz >> conj_tac >- (simp_tac (srw_ss()) [] >> nat_tac) >> qpat_x_assum `4096 <= w2n yy` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC,
         strip_tac >> `(&w2n (if x >>> 63 <> 0w then 0w - x else x) : real) = 0` by metis_tac[ABS_0] >> fs[],
         simp[],
         simp[] >> fs[],
         EVAL_TAC,
         qpat_x_assum `jam _ _ _` mp_tac >> rewrite_tac[div_ulp64] >> qpat_x_assum `x >>> 63 = _` (fn th => rewrite_tac[th]) >> simp_tac (srw_ss()) []]) >>
  pop_assum SUBST1_TAC >> rewrite_tac[rnd_not_nan64] >> irule rnd_w_64 >> asm_rewrite_tac[]
QED

Theorem fitof_w_correct:
  fitof_w x = ieee_ops.f_of_long x
Proof
  ((rewrite_tac[ieee_ops_def] >> simp_tac (srw_ss()) [] >> rewrite_tac[int_to_fp64_def, real_to_fp64_def, real_to_float_def, combinTheory.o_THM] >>
       rewrite_tac[fitof_w_def] >> simp_tac std_ss [LET_THM] >> Cases_on `x = 0w` >> asm_rewrite_tac[]))
  >| [((`w2i (0w : word64) = 0` by EVAL_TAC >> asm_rewrite_tac[intrealTheory.real_of_int_num, round_zero_val] >> rewrite_tac[canon64_def, float_to_fp64_def, float_plus_zero_def] >> EVAL_TAC)),
     ((`(roundTiesToEven = roundTowardNegative) <=> F` by EVAL_TAC >> pop_assum SUBST1_TAC >> drule int_abs_word >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> qabbrev_tac `n = if x >>> 63 <> 0w then 0w - x else x` >> qabbrev_tac `N = w2n n` >>
       `n = n2w N` by simp[Abbr `N`] >> `top_w n = n2w (LOG 2 N)` by (`n <> 0w` by (strip_tac >> fs[Abbr `N`]) >> drule top_w_log2 >> simp[Abbr `N`]) >>
       asm_rewrite_tac[] >> `0 < N` by first_assum ACCEPT_TAC >> drule log2_bounds >> strip_tac >>
       `LOG 2 N < 64` by (CCONTR_TAC >> `2 ** 64 <= 2 ** LOG 2 N` by (irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >> nat_tac) >>
       `((n2w (LOG 2 N) : word64) <+ 63w) <=> LOG 2 N < 63` by (`(63w : word64) = n2w 63` by simp_tac (srw_ss()) [] >> pop_assum SUBST1_TAC >> irule wl_lo >> nat_tac) >>
       pop_assum SUBST1_TAC >> Cases_on `LOG 2 N < 63` >> asm_rewrite_tac[]))
       >| [(mp_tac (Q.INST [`P` |-> `N`] fmul_caseA1) >> impl_tac >- nat_tac >> strip_tac >> asm_rewrite_tac[] >>
       `w2n (if x >>> 63 <> 0w then 0w - x else x) = N` by simp[Abbr `N`, Abbr `n`] >>
       `(n2w (LOG 2 N) : word64) + 5108w = n2w (LOG 2 N + 5108)` by simp_tac (srw_ss()) [word_add_n2w] >> pop_assum SUBST1_TAC >>
       irule fitof_branch >> asm_rewrite_tac[] >>
       `w2n (n2w (LOG 2 N + 5108) : word64) = LOG 2 N + 5108 /\ w2n (n2w (N * 2 ** (62 - LOG 2 N)) : word64) = N * 2 ** (62 - LOG 2 N)` by
         (simp_tac (srw_ss()) [] >> nat_tac) >> asm_rewrite_tac[] >>
       `(&(LOG 2 N + 5108) - 4096 : int) = 1074 - &(62 - LOG 2 N)` by (qpat_x_assum `LOG 2 N < 63` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
       pop_assum SUBST1_TAC >> rewrite_tac[jam_exact_scale] >> nat_tac),
           (`N = 2 ** 63` by (`63 <= LOG 2 N` by decide_tac >> `2 ** 63 <= 2 ** LOG 2 N` by simp[EXP_BASE_LE_MONO] >> decide_tac) >>
       `w2n (if x >>> 63 <> 0w then 0w - x else x) = N` by simp[Abbr `N`, Abbr `n`] >>
       `(n2w N : word64) >>> 1 = n2w (2 ** 62)` by (asm_rewrite_tac[] >> EVAL_TAC) >> pop_assum SUBST1_TAC >>
       irule fitof_branch >> asm_rewrite_tac[] >>
       `&(2 ** 63) * pw 1074 = &(2 ** 62) * pw (&w2n (5171w : word64) - 4096)` by
         (`(&w2n (5171w : word64) - 4096 : int) = 1074 + 1` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[pw_add] >>
          `pw 1 = 2` by EVAL_TAC >> pop_assum SUBST1_TAC >> simp_tac (srw_ss()) [REAL_MUL_ASSOC]) >>
       `w2n (n2w (2 ** 62) : word64) = 2 ** 62` by simp_tac (srw_ss()) [] >> asm_rewrite_tac[jam_exact] >> EVAL_TAC)]]
QED

(* ---- Addition and subtraction ---- *)

(* With a value of at least one unit, rnd is never a zero. *)
Theorem rnd_ge1:
  2 ** (dimindex (:'t) + 2) <= j /\ jam j y v /\ 1 <= v ==> ~float_is_zero (rnd s j y : ('t, 'w) float)
Proof
  (strip_tac >>
  qabbrev_tac `d = y + &LOG 2 j - &dimindex (:'t)` >> qabbrev_tac `e = if 0 < d then Num d else 0` >>
  qabbrev_tac `sh = Num (&e - y)` >> qabbrev_tac `q = j DIV 2 ** sh` >> qabbrev_tac `r = j MOD 2 ** sh` >>
  qabbrev_tac `M = q + (if 2 ** (sh - 1) < r \/ (r = 2 ** (sh - 1) /\ ODD q) then 1 else 0)` >>
  qabbrev_tac `be = if M = 2 ** (dimindex (:'t) + 1) then e + 2 else if M < 2 ** dimindex (:'t) then 0 else e + 1` >>
  `(rnd s j y : ('t, 'w) float) =
    if UINT_MAX (:'w) <= be then <| Sign := s; Exponent := UINT_MAXw; Significand := 0w |>
    else <| Sign := s; Exponent := n2w be; Significand := n2w (if M = 2 ** (dimindex (:'t) + 1) then 0 else M) |>` by
    (irule rnd_alt >> qexistsl_tac [`d`, `e`, `q`, `r`, `sh`] >> simp[Abbr `d`, Abbr `e`, Abbr `sh`, Abbr `q`, Abbr `r`, Abbr `M`, Abbr `be`]) >>
  pop_assum SUBST1_TAC >>
  mp_tac (Q.INST [`tb` |-> `dimindex (:'t)`] (SPEC_ALL rnd_norm)) >> impl_tac >- simp[Abbr `d`, Abbr `e`, Abbr `sh`] >> intro) >> Q.SUBGOAL_THEN `1 <= q` assume_tac
  >- (Cases_on `0 < e` >- (qpat_x_assum `0 < e ==> _` drule >> strip_tac >> (qunabbrev_tac `q` >> irule LESS_EQ_TRANS >> qexists_tac `2 ** dimindex (:'t)` >> conj_tac >- simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC)) >> (`y = -&sh` by (qpat_x_assum `&sh = _` mp_tac >> qpat_x_assum `~(0 < e)` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
  `pw y = inv (2 pow sh)` by (`~(0 <= -&sh : int)` by (qpat_x_assum `2 <= sh` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
     qpat_x_assum `y = _` (fn th => rewrite_tac[th, pw_def]) >> pop_assum (fn th => rewrite_tac[th]) >> simp_tac (srw_ss()) []) >>
  `jamz j (v * &(2 ** sh))` by (qpat_x_assum `jam _ _ _` mp_tac >> pop_assum (fn th => rewrite_tac[jam_jamz, real_div, th, REAL_INV_INV, REAL_OF_NUM_POW])) >>
  `&(2 ** sh) <= v * &(2 ** sh)` by (`1 * &(2 ** sh) <= v * &(2 ** sh)` by (irule REAL_LE_RMUL_IMP >> simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
     pop_assum mp_tac >> rewrite_tac[REAL_MUL_LID]) >>
  `2 ** sh <= j` by (qpat_x_assum `jamz _ _` mp_tac >> rewrite_tac[jamz_def] >> Cases_on `EVEN j` >> asm_rewrite_tac[arithmeticTheory.ODD_EVEN] >> strip_tac
     >- (qpat_x_assum `_ <= _ * _` mp_tac >> asm_rewrite_tac[REAL_OF_NUM_LE])
     >> `&(2 ** sh) < (&(j + 1) : real)` by (rewrite_tac[GSYM REAL_ADD] >> lin_tac) >> pop_assum mp_tac >> rewrite_tac[REAL_OF_NUM_LT] >> nat_tac) >>
  (qunabbrev_tac `q` >> simp_tac (srw_ss()) [X_LE_DIV] >> first_assum ACCEPT_TAC)))
  >> (`1 <= M` by (qunabbrev_tac `M` >> rw[] >> decide_tac) >> rewrite_tac[float_is_zero] >> IF_CASES_TAC >> simp_tac (srw_ss()) []) >> (`be < dimword (:'w)` by (`UINT_MAX (:'w) < dimword (:'w)` by simp[UINT_MAX_def] >> decide_tac) >>
  pop_assum (fn th => rewrite_tac[MATCH_MP LESS_MOD th]) >> strip_tac >> qpat_x_assum `Abbrev (be = _)` mp_tac >>
  rewrite_tac[markerTheory.Abbrev_def] >> pop_assum SUBST1_TAC >> rw[] >> `M < dimword (:'t)` by simp[dimword_def] >> simp[])
QED

(* The larger magnitude, compared on the bits, has the larger exponent, and with the same exponent the larger significand. *)
Theorem fadd_order_w:
  (y && ((1w << 63) - 1w)) <=+ (x && ((1w << 63) - 1w)) ==>
  expo_w y <=+ expo_w x /\ (expo_w y = expo_w x ==> mant_w y <=+ mant_w x)
Proof
  rw[expo_w_def, mant_w_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem jam_shr_le:
  jam_shr J d <= J DIV 2 ** d + 1
Proof
  rw[jam_shr_def]
QED

Theorem jam_shr_small:
  d <= 9 ==> jam_shr (M * 2 ** 9) d = M * 2 ** (9 - d)
Proof
  strip_tac >> `M * 2 ** 9 = (M * 2 ** (9 - d)) * 2 ** d` by (rewrite_tac[GSYM MULT_ASSOC, GSYM EXP_ADD] >> `9 - d + d = 9` by decide_tac >> asm_rewrite_tac[]) >>
  pop_assum SUBST1_TAC >> rewrite_tac[jam_shr_def] >> simp_tac (srw_ss()) [MOD_EQ_0, MULT_DIV]
QED
(* The two significands, aligned: the smaller's shifted with its sticky bit, never above the larger's, the sum fits, and a shift by 10 or
   more leaves the difference at least 2^54. *)
Theorem fadd_nat[local]:
  1 <= ES /\ ES <= EB /\ (ES = EB ==> MS <= MB) /\ MB < 2 ** 53 /\ MS < 2 ** 53 /\ (2 <= EB ==> 2 ** 52 <= MB) ==>
  jam_shr (MS * 2 ** 9) (EB - ES) <= MB * 2 ** 9 /\ MB * 2 ** 9 + jam_shr (MS * 2 ** 9) (EB - ES) < 2 ** 63 /\
  (10 <= EB - ES ==> 2 ** 54 <= MB * 2 ** 9 - jam_shr (MS * 2 ** 9) (EB - ES))
Proof
  strip_tac >> qabbrev_tac `d = EB - ES` >> Cases_on `d <= 9`
  >- (drule jam_shr_small >> disch_then (qspec_then `MS` SUBST1_TAC) >>
      `MS * 2 ** (9 - d) <= MS * 2 ** 9` by (irule LESS_MONO_MULT2 >> simp_tac (srw_ss()) [EXP_BASE_LE_MONO]) >>
      Cases_on `d = 0`
      >- (`ES = EB` by (qunabbrev_tac `d` >> nat_tac) >> `MS <= MB` by res_tac >> asm_rewrite_tac[] >> nat_tac)
      >> `2 <= EB` by (qunabbrev_tac `d` >> nat_tac) >> `2 ** 52 <= MB` by res_tac >>
      `MS * 2 ** (9 - d) <= MS * 2 ** 8` by (irule LESS_MONO_MULT2 >> simp_tac (srw_ss()) [EXP_BASE_LE_MONO] >> nat_tac) >> nat_tac)
  >> `2 <= EB` by (qunabbrev_tac `d` >> nat_tac) >> `2 ** 52 <= MB` by res_tac >>
  `(MS * 2 ** 9) DIV 2 ** d <= (MS * 2 ** 9) DIV 2 ** 10` by
    (irule dividesTheory.DIV_LE_MONOTONE_REVERSE >> simp_tac (srw_ss()) [EXP_BASE_LE_MONO] >> nat_tac) >>
  `(MS * 2 ** 9) DIV 2 ** 10 < 2 ** 52` by (simp_tac (srw_ss()) [DIV_LT_X] >> nat_tac) >>
  assume_tac (Q.INST [`J` |-> `MS * 2 ** 9`] jam_shr_le) >> nat_tac
QED
val ra_tac = RULE_ASSUM_TAC (REWRITE_RULE [GSYM REAL_ADD, REAL_ADD_LDISTRIB, REAL_SUB_LDISTRIB, REAL_MUL_RID]) >>
  rewrite_tac[GSYM REAL_ADD, REAL_ADD_LDISTRIB, REAL_SUB_LDISTRIB, REAL_MUL_RID] >>
  rpt (qpat_x_assum `EVEN _` kall_tac) >> rpt (qpat_x_assum `~EVEN _` kall_tac) >> rpt (qpat_x_assum `T` kall_tac) >>
  rpt (qpat_x_assum `_ <= _ : num` kall_tac) >> rpt (pop_assum mp_tac) >> REAL_ARITH_TAC;

(* Adding or taking off an exact even number of units keeps a description correct. *)
Theorem jam_addsub:
  jam j y v /\ EVEN a ==> jam (a + j) y (&a * pw y + v) /\ (j <= a ==> jam (a - j) y (&a * pw y - v))
Proof
  rewrite_tac[jam_def] >> strip_tac >> conj_tac
  >- (`EVEN (a + j) <=> EVEN j` by (rewrite_tac[EVEN_ADD] >> asm_rewrite_tac[]) >> asm_rewrite_tac[ODD_EVEN, GSYM REAL_ADD] >>
      rpt strip_tac >> fs[ODD_EVEN] >> ra_tac)
  >> strip_tac >> `EVEN (a - j) <=> EVEN j` by (drule EVEN_SUB >> disch_then SUBST1_TAC >> asm_rewrite_tac[]) >>
  `&(a - j) = &a - &j : real` by (irule REAL_OF_NUM_SUB >> first_assum ACCEPT_TAC) >>
  pop_assum SUBST1_TAC >> asm_rewrite_tac[ODD_EVEN] >> rpt strip_tac >> fs[ODD_EVEN] >> ra_tac
QED

(* A count of units at a scale, as a whole number of units. *)
Theorem pw_units:
  1 <= E ==> &M * pw (&E - 1) = &(M * 2 ** (E - 1))
Proof
  strip_tac >> `&E - 1 = &(E - 1) : int` by (qpat_x_assum `1 <= E` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
  asm_rewrite_tac[pw_num, GSYM REAL_MUL, REAL_OF_NUM_POW]
QED

Theorem pw_shift:
  &(P * 2 ** k) * pw (y - &k) = &P * pw y
Proof
  rewrite_tac[GSYM REAL_MUL, GSYM REAL_OF_NUM_POW, GSYM pw_num, GSYM REAL_MUL_ASSOC, GSYM pw_add] >>
  `&k + (y - &k) = y : int` by intLib.ARITH_TAC >> asm_rewrite_tac[]
QED
Theorem abs_units:
  0 < u ==> abs (&n * u) / u = &n /\ abs (-(&n * u)) / u = &n /\ 0 <= &n * u
Proof
  strip_tac >> `0 <= &n * u` by (irule REAL_LE_MUL >> simp_tac (srw_ss()) [] >> lin_tac) >>
  `u <> 0` by lin_tac >> asm_rewrite_tac[ABS_NEG] >> `abs (&n * u) = &n * u` by asm_rewrite_tac[ABS_REFL] >>
  asm_rewrite_tac[real_div, GSYM REAL_MUL_ASSOC] >> `u * inv u = 1` by (irule REAL_MUL_RINV >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[REAL_MUL_RID]
QED

(* Two magnitudes with signs, the first the larger: the magnitude and sign of their sum. *)
Theorem fadd_val[local]:
  (sb = 0w \/ sb = 1w) /\ (ss = 0w \/ ss = 1w) /\ 0 < u /\ NS <= NB /\ 0 < NB /\
  vb = (if sb = 0w then &NB * u else -(&NB * u)) /\ vs = (if ss = 0w then &NS * u else -(&NS * u)) ==>
  (sb = ss ==> abs (vb + vs) / u = &(NB + NS) /\ (vb + vs < 0 <=> sb = 1w) /\ vb + vs <> 0) /\
  (sb <> ss ==> abs (vb + vs) / u = &(NB - NS) /\ (NS < NB ==> (vb + vs < 0 <=> sb = 1w) /\ vb + vs <> 0) /\ (NS = NB ==> vb + vs = 0))
Proof
  strip_tac >> qpat_x_assum `vb = _` SUBST1_TAC >> qpat_x_assum `vs = _` SUBST1_TAC >>
  drule abs_units >> strip_tac >>
  `0 < &NB * u` by (irule REAL_LT_MUL >> simp_tac (srw_ss()) [] >> conj_tac >> TRY (first_assum ACCEPT_TAC) >> nat_tac) >>
  `&NB * u + &NS * u = &(NB + NS) * u /\ -(&NB * u) + -(&NS * u) = -(&(NB + NS) * u)` by
    (rewrite_tac[GSYM REAL_ADD, REAL_ADD_RDISTRIB] >> REAL_ARITH_TAC) >>
  `&NB * u + -(&NS * u) = &(NB - NS) * u /\ -(&NB * u) + &NS * u = -(&(NB - NS) * u)` by
    (`&(NB - NS) = &NB - &NS : real` by (irule REAL_OF_NUM_SUB >> first_assum ACCEPT_TAC) >> asm_rewrite_tac[REAL_SUB_RDISTRIB] >> REAL_ARITH_TAC) >>
  `NS < NB ==> 0 < &(NB - NS) * u` by (strip_tac >> irule REAL_LT_MUL >> simp_tac (srw_ss()) [] >> conj_tac >> TRY (first_assum ACCEPT_TAC) >> nat_tac) >>
  `0 < &(NB + NS) * u` by (irule REAL_LT_MUL >> simp_tac (srw_ss()) [] >> conj_tac >> TRY (first_assum ACCEPT_TAC) >> nat_tac) >>
  `0 <= &NS * u` by (irule REAL_LE_MUL >> simp_tac (srw_ss()) [] >> lin_tac) >>
  `~((1w : word64) = 0w) /\ ~((0w : word64) = 1w)` by EVAL_TAC >>
  rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> rveq >> asm_rewrite_tac[] >> rpt strip_tac >> gvs[] >> TRY lin_tac
QED
(* A finite f64 is a whole number of units, with its sign. *)
Theorem fv64_units:
  fv64 x = if x >>> 63 = 0w then &(w2n (mant_w x) * 2 ** (w2n (expo_w x) - 1)) * ulp (:52 # 11)
          else -(&(w2n (mant_w x) * 2 ** (w2n (expo_w x) - 1)) * ulp (:52 # 11))
Proof
  Q.SUBGOAL_THEN `x >>> 63 = 0w \/ x >>> 63 = 1w` assume_tac >- BBLAST_TAC >> `w2n (0w : word64) = 0 /\ w2n (1w : word64) = 1 /\ (1w : word64) <> 0w` by EVAL_TAC >>
  qpat_x_assum `_ \/ _` strip_assume_tac >> asm_rewrite_tac[fv64_def] >>
  rewrite_tac[GSYM REAL_MUL, GSYM REAL_OF_NUM_POW, REAL_MUL_ASSOC, pow, POW_1, REAL_MUL_LID, REAL_ARITH ``-1 * a = -a : real``] >> rewrite_tac[REAL_MUL_LNEG]
QED

Theorem units_le[local]:
  1 <= ES /\ ES <= EB /\ (ES = EB ==> MS <= MB) /\ MS < 2 ** 53 /\ (2 <= EB ==> 2 ** 52 <= MB) ==>
  MS * 2 ** (ES - 1) <= MB * 2 ** (EB - 1)
Proof
  strip_tac >> Cases_on `ES = EB`
  >- (`MS <= MB` by (qpat_x_assum `ES = EB ==> _` irule >> first_assum ACCEPT_TAC) >> qpat_x_assum `ES = EB` SUBST1_TAC >>
      irule LESS_MONO_MULT >> first_assum ACCEPT_TAC) >>
  `2 <= EB` by nat_tac >> `2 ** 52 <= MB` by res_tac >>
  `MS * 2 ** (ES - 1) <= 2 ** 53 * 2 ** (ES - 1)` by (irule LESS_MONO_MULT >> nat_tac) >>
  `2 ** 53 * 2 ** (ES - 1) <= 2 ** 52 * 2 ** (EB - 1)` by
    (rewrite_tac[GSYM EXP_ADD] >> simp_tac (srw_ss()) [EXP_BASE_LE_MONO] >> nat_tac) >>
  `2 ** 52 * 2 ** (EB - 1) <= MB * 2 ** (EB - 1)` by (irule LESS_MONO_MULT >> first_assum ACCEPT_TAC) >>
  nat_tac
QED

(* The two aligned at the larger's exponent less 10: the smaller described by its sticky shift, exactly when the shift is at most 9,
   and the larger exactly. *)
Theorem fadd_small[local]:
  1 <= ES /\ ES <= EB ==>
  jam (jam_shr (MS * 2 ** 9) (EB - ES)) (&EB - 10) (&(MS * 2 ** (ES - 1))) /\
  &(MB * 2 ** 9) * pw (&EB - 10) = &(MB * 2 ** (EB - 1)) /\
  (EB - ES <= 9 ==> &(jam_shr (MS * 2 ** 9) (EB - ES)) * pw (&EB - 10) = &(MS * 2 ** (ES - 1)))
Proof
  strip_tac >> `1 <= EB` by nat_tac >>
  `&(MS * 2 ** 9) * pw (&ES - 10) = &(MS * 2 ** (ES - 1))` by
    (`&ES - 10 = (&ES - 1) - &9 : int` by intLib.ARITH_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[pw_shift] >> irule pw_units >> first_assum ACCEPT_TAC) >>
  rpt conj_tac
  >- (pop_assum (SUBST1_TAC o GSYM) >> `&EB - 10 = (&ES - 10) + &(EB - ES) : int` by intLib.ARITH_TAC >> pop_assum SUBST1_TAC >>
      rewrite_tac[jam_shr_exact])
  >- (`&EB - 10 = (&EB - 1) - &9 : int` by intLib.ARITH_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[pw_shift] >> irule pw_units >> first_assum ACCEPT_TAC)
  >> strip_tac >> drule jam_shr_small >> disch_then (qspec_then `MS` SUBST1_TAC) >>
  `&EB - 10 = (&ES - 1) - &(9 - (EB - ES)) : int` by (qpat_x_assum `EB - ES <= 9` mp_tac >> qpat_x_assum `ES <= EB` mp_tac >> qpat_x_assum `1 <= ES` mp_tac >>
     rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
  pop_assum SUBST1_TAC >> rewrite_tac[pw_shift] >> irule pw_units >> first_assum ACCEPT_TAC
QED

(* The finite sum, not zero, given any correct description of it with at least one unit: rnd_w rounds it to what IEEE addition gives. *)
Theorem fadd_branch:
  fin64 b /\ fin64 s /\ fv64 b + fv64 s <> 0 /\ (fv64 b + fv64 s < 0 <=> b >>> 63 = 1w) /\ 1 <= abs (fv64 b + fv64 s) / ulp (:52 # 11) /\
  jam (w2n jj) (&w2n yy - 4096) (abs (fv64 b + fv64 s) / ulp (:52 # 11)) /\ 2 ** 54 <= w2n jj /\ w2n jj < 2 ** 63 /\ w2n yy < 2 ** 20 ==>
  rnd_w (b >>> 63) jj yy 52w 11w = canon64 (float_to_fp64 (SND (float_add roundTiesToEven (fp64_to_float b) (fp64_to_float s))))
Proof
  strip_tac >> `float_value (fp64_to_float b) = Float (fv64 b) /\ float_value (fp64_to_float s) = Float (fv64 s)` by
    (rewrite_tac[fv64_def] >> conj_tac >> irule dec64 >> first_assum ACCEPT_TAC) >>
  Q.SUBGOAL_THEN `b >>> 63 = 0w \/ b >>> 63 = 1w` assume_tac >- BBLAST_TAC >>
  `~(fv64 b = 0 /\ fv64 s = 0)` by (strip_tac >> qpat_x_assum `fv64 b + fv64 s <> 0` mp_tac >> asm_rewrite_tac[REAL_ADD_RID]) >>
  asm_rewrite_tac[float_add_def] >> simp_tac (srw_ss()) [frwf_snd] >>
  `(fv64 b = 0 /\ fv64 s = 0 /\ (fp64_to_float b).Sign = (fp64_to_float s).Sign) <=> F` by
    (rewrite_tac[] >> strip_tac >> qpat_x_assum `~(_ /\ _)` mp_tac >> asm_rewrite_tac[]) >> pop_assum SUBST1_TAC >> rewrite_tac[] >>
  `float_round roundTiesToEven F (fv64 b + fv64 s) = (rnd (w2w (b >>> 63)) (w2n jj) (&w2n yy - 4096) : (52, 11) float)` by
    (irule float_round_rnd_nz >> asm_rewrite_tac[] >> rpt conj_tac
     >| [irule (GEN_ALL rnd_ge1) >> conj_tac >- (qpat_x_assum `2 ** 54 <= _` mp_tac >> simp_tac (srw_ss()) []) >> qexists_tac `abs (fv64 b + fv64 s) / ulp (:52 # 11)` >> conj_tac >> first_assum ACCEPT_TAC,
         simp_tac (srw_ss()) [],
         qpat_x_assum `2 ** 54 <= _` mp_tac >> simp_tac (srw_ss()) [],
         qpat_assum `b >>> 63 = 0w \/ _` strip_assume_tac >> asm_rewrite_tac[] >> EVAL_TAC]) >>
  pop_assum SUBST1_TAC >> rewrite_tac[rnd_not_nan64] >> irule rnd_w_64 >> asm_rewrite_tac[]
QED

Theorem jam_zero:
  jam j y 0 ==> j = 0
Proof
  rewrite_tac[jam_def] >> `0 < pw y` by simp_tac (srw_ss()) [pw_pos] >> Cases_on `EVEN j` >> asm_rewrite_tac[ODD_EVEN] >> strip_tac
  >- (`&j = 0 : real` by (qpat_x_assum `0 = _` mp_tac >> rewrite_tac[Once EQ_SYM_EQ, REAL_ENTIRE] >> strip_tac >> fs[] >> lin_tac) >> fs[])
  >> `&j - 1 < 0 : real` by (CCONTR_TAC >> `0 <= (&j - 1) * pw y` by (irule REAL_LE_MUL >> lin_tac) >> lin_tac) >>
  `&j < (&1 : real)` by lin_tac >> pop_assum mp_tac >> rewrite_tac[REAL_LT] >> nat_tac
QED

(* The rest of fadd once the sum is the whole number J at the larger's exponent less 10: normalised to 2^62 when below 2^54, where it is
   exact, and rounded. *)
Theorem fadd_finish[local]:
  fin64 b /\ fin64 s /\ fv64 b + fv64 s <> 0 /\ (fv64 b + fv64 s < 0 <=> b >>> 63 = 1w) /\ 1 <= abs (fv64 b + fv64 s) / ulp (:52 # 11) /\
  0 < J /\ J < 2 ** 63 /\ 1 <= EB /\ EB <= 2046 /\
  jam J (&EB - 10) (abs (fv64 b + fv64 s) / ulp (:52 # 11)) /\
  (J < 2 ** 54 ==> abs (fv64 b + fv64 s) / ulp (:52 # 11) = &J * pw (&EB - 10)) ==>
  (if (n2w J : word64) <+ 1w << 54 then rnd_w (b >>> 63) (n2w J << w2n (62w - top_w (n2w J))) (n2w EB + top_w (n2w J) + 4024w) 52w 11w
   else rnd_w (b >>> 63) (n2w J) (n2w EB + 4086w) 52w 11w) =
  canon64 (float_to_fp64 (SND (float_add roundTiesToEven (fp64_to_float b) (fp64_to_float s))))
Proof
  strip_tac >>
  `((n2w J : word64) <+ 1w << 54) <=> J < 2 ** 54` by
    (`(1w : word64) << 54 = n2w (2 ** 54)` by EVAL_TAC >> pop_assum SUBST1_TAC >> irule wl_lo >> nat_tac) >>
  pop_assum SUBST1_TAC >> Cases_on `J < 2 ** 54` >> asm_rewrite_tac[]
  >- (`top_w (n2w J) = n2w (LOG 2 J)` by
        (`(n2w J : word64) <> 0w` by (`(0w : word64) = n2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
            `((n2w J : word64) = n2w 0) <=> J = 0` by (irule wl_eq >> nat_tac) >> pop_assum SUBST1_TAC >> nat_tac) >>
         drule top_w_log2 >> disch_then SUBST1_TAC >>
         `w2n (n2w J : word64) = J` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
         pop_assum SUBST1_TAC >> rewrite_tac[]) >>
      pop_assum SUBST1_TAC >> `0 < J` by first_assum ACCEPT_TAC >> drule log2_bounds >> strip_tac >>
      `LOG 2 J < 54` by (CCONTR_TAC >> `2 ** 54 <= 2 ** LOG 2 J` by (irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >> nat_tac) >>
      mp_tac (Q.INST [`P` |-> `J`] fmul_caseA1) >> impl_tac >- nat_tac >> strip_tac >> qpat_x_assum `_ << _ = _` SUBST1_TAC >>
      `(n2w EB + n2w (LOG 2 J) + 4024w : word64) = n2w (EB + LOG 2 J + 4024)` by rewrite_tac[word_add_n2w] >> pop_assum SUBST1_TAC >>
      `abs (fv64 b + fv64 s) / ulp (:52 # 11) = &J * pw (&EB - 10)` by res_tac >>
      `w2n (n2w (J * 2 ** (62 - LOG 2 J)) : word64) = J * 2 ** (62 - LOG 2 J)` by
        (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
      `w2n (n2w (EB + LOG 2 J + 4024) : word64) = EB + LOG 2 J + 4024` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
      `&(EB + LOG 2 J + 4024) - 4096 = (&EB - 10) - &(62 - LOG 2 J) : int` by
        (qpat_x_assum `LOG 2 J < 54` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
      irule fadd_branch >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac[jam_exact_scale] >> nat_tac)
  >> `w2n (n2w J : word64) = J` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  `(n2w EB + 4086w : word64) = n2w (EB + 4086)` by rewrite_tac[word_add_n2w] >> pop_assum SUBST1_TAC >>
  `w2n (n2w (EB + 4086) : word64) = EB + 4086` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  `&(EB + 4086) - 4096 = &EB - 10 : int` by intLib.ARITH_TAC >>
  irule fadd_branch >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac[] >> nat_tac
QED

Theorem mant_bounds0_w:
  fin64 x ==> mant_w x <+ 1w << 53 /\ 1w <=+ expo_w x /\ expo_w x <=+ 2046w /\ (2w <=+ expo_w x ==> 1w << 52 <=+ mant_w x)
Proof
  rw[fin64_def, mant_w_def, expo_w_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

(* The bounds of a finite f64's significand and exponent, zero included, and a normal one's leading bit. *)
Theorem mant_bounds0:
  fin64 x ==>
  w2n (mant_w x) < 2 ** 53 /\ 1 <= w2n (expo_w x) /\ w2n (expo_w x) <= 2046 /\ (2 <= w2n (expo_w x) ==> 2 ** 52 <= w2n (mant_w x))
Proof
  strip_tac >> drule mant_bounds0_w >> simp[WORD_LO, WORD_LS]
QED

Theorem sign_ne:
  ((x ?? y) >>> 63 <> 0w <=> x >>> 63 <> y >>> 63) /\ ((fp64_to_float x).Sign = (fp64_to_float y).Sign <=> x >>> 63 = y >>> 63) /\
  (x >>> 63 = 0w \/ x >>> 63 = 1w)
Proof
  simp[fp64_to_float_def] >> BBLAST_TAC
QED

(* fadd in float.pnk past its special cases, with b the operand of the larger magnitude. *)
Definition fadd_core_w_def:
  fadd_core_w (b : word64) (s : word64) : word64 =
    let mb = mant_w b in let eb = expo_w b in let ms = mant_w s in let es = expo_w s in
    let a1 = mb << 9 in let b1 = shr_jam_w (ms << 9) (eb - es) in
    let jj = (if (b ?? s) >>> 63 <> 0w then a1 - b1 else a1 + b1) in
    if jj = 0w then 0w else
    if jj <+ 1w << 54 then (let l = top_w jj in rnd_w (b >>> 63) (jj << w2n (62w - l)) (eb + l + 4024w) 52w 11w)
    else rnd_w (b >>> 63) jj (eb + 4086w) 52w 11w
End

(* fadd past its special cases, b the larger in magnitude and not zero, is IEEE addition. *)
Theorem fadd_core_correct:
  fin64 b /\ fin64 s /\ b && ((1w << 63) - 1w) <> 0w /\ s && ((1w << 63) - 1w) <=+ b && ((1w << 63) - 1w) ==>
  fadd_core_w b s = canon64 (float_to_fp64 (SND (float_add roundTiesToEven (fp64_to_float b) (fp64_to_float s))))
Proof
  (strip_tac >> rewrite_tac[fadd_core_w_def] >> simp_tac std_ss [LET_THM] >>
  qspec_then `b` mp_tac (GEN_ALL mant_bounds) >> asm_rewrite_tac[] >> strip_tac >>
  qspec_then `b` mp_tac (GEN_ALL mant_bounds0) >> asm_rewrite_tac[] >> strip_tac >>
  qspec_then `s` mp_tac (GEN_ALL mant_bounds0) >> asm_rewrite_tac[] >> strip_tac >>
  qpat_assum `_ <=+ _` (strip_assume_tac o MATCH_MP fadd_order_w) >>
  `w2n (expo_w s) <= w2n (expo_w b)` by fs[WORD_LS] >>
  `w2n (expo_w s) = w2n (expo_w b) ==> w2n (mant_w s) <= w2n (mant_w b)` by (strip_tac >> fs[WORD_LS]) >>
  qspec_then `b` assume_tac (GEN_ALL fv64_units) >> qspec_then `s` assume_tac (GEN_ALL fv64_units) >>
  `0 < ulp (:52 # 11)` by rewrite_tac[ulp64, pw_pos] >>
  MAP_EVERY assume_tac (CONJUNCTS (Q.INST [`x` |-> `b`, `y` |-> `s`] sign_ne)) >> assume_tac (last (CONJUNCTS (Q.INST [`x` |-> `s`, `y` |-> `b`] sign_ne))) >>
  `float_value (fp64_to_float b) = Float (fv64 b) /\ float_value (fp64_to_float s) = Float (fv64 s)` by
    (rewrite_tac[fv64_def] >> conj_tac >> irule dec64 >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `MB = w2n (mant_w b)` >> qabbrev_tac `EB = w2n (expo_w b)` >> qabbrev_tac `MS = w2n (mant_w s)` >> qabbrev_tac `ES = w2n (expo_w s)` >>
  `mant_w b = n2w MB /\ expo_w b = n2w EB /\ mant_w s = n2w MS /\ expo_w s = n2w ES` by
    (qunabbrev_tac `MB` >> qunabbrev_tac `EB` >> qunabbrev_tac `MS` >> qunabbrev_tac `ES` >> rewrite_tac[n2w_w2n]) >>
  qpat_assum `mant_w b = _` (fn th => rewrite_tac[th]) >> qpat_assum `expo_w b = _` (fn th => rewrite_tac[th]) >>
  qpat_assum `mant_w s = _` (fn th => rewrite_tac[th]) >> qpat_assum `expo_w s = _` (fn th => rewrite_tac[th])) >> (`(n2w MB : word64) << 9 = n2w (MB * 2 ** 9) /\ (n2w MS : word64) << 9 = n2w (MS * 2 ** 9)` by (conj_tac >> irule lsl_n2w >> nat_tac)) >> (`(n2w EB : word64) - n2w ES = n2w (EB - ES)` by (irule wl_sub >> nat_tac)) >> (`shr_jam_w (n2w (MS * 2 ** 9)) (n2w (EB - ES)) = n2w (jam_shr (MS * 2 ** 9) (EB - ES))` by (irule shr_jam_nat >> nat_tac) >> asm_rewrite_tac[]) >> (mp_tac (Q.INST [`MB` |-> `MB`] fadd_nat) >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> nat_tac) >> strip_tac) >> (mp_tac (Q.INST [`MB` |-> `MB`] fadd_small) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac) >> (mp_tac (Q.INST [`MB` |-> `MB`] units_le) >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> nat_tac) >> strip_tac) >> (`0 < MB * 2 ** (EB - 1)` by (irule LESS_MULT2 >> simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC)) >> (qabbrev_tac `A = MB * 2 ** 9` >> qabbrev_tac `B = jam_shr (MS * 2 ** 9) (EB - ES)` >>
  qabbrev_tac `NB = MB * 2 ** (EB - 1)` >> qabbrev_tac `NS = MS * 2 ** (ES - 1)`) >> (`EVEN A` by (qunabbrev_tac `A` >> simp_tac (srw_ss()) [EVEN_MULT])) >> (mp_tac (Q.INST [`sb` |-> `b >>> 63`, `ss` |-> `s >>> 63`, `u` |-> `ulp (:52 # 11)`, `vb` |-> `fv64 b`, `vs` |-> `fv64 s`] (INST_TYPE [``:'a`` |-> ``:64``] fadd_val))) >> (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> (strip_tac >> Cases_on `b >>> 63 = s >>> 63`)
  >| [(qpat_x_assum `b >>> 63 = s >>> 63 ==> _` drule >> strip_tac >> `(b >>> 63 <> s >>> 63) <=> F` by asm_rewrite_tac[] >> pop_assum SUBST1_TAC >> rewrite_tac[] >>
   `(n2w A + n2w B : word64) = n2w (A + B)` by rewrite_tac[word_add_n2w] >> pop_assum SUBST1_TAC >>
   `0 < A + B` by (qunabbrev_tac `A` >> nat_tac) >>
   `((n2w (A + B) : word64) = 0w) <=> F` by (`(0w : word64) = n2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
      `((n2w (A + B) : word64) = n2w 0) <=> A + B = 0` by (irule wl_eq >> nat_tac) >> pop_assum SUBST1_TAC >> nat_tac) >>
   pop_assum SUBST1_TAC >> rewrite_tac[]) >> (irule fadd_finish >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY nat_tac) >| [(strip_tac >> `EB - ES <= 9` by (CCONTR_TAC >> `10 <= EB - ES` by nat_tac >> `2 ** 54 <= A - B` by res_tac >> nat_tac) >>
  `&B * pw (&EB - 10) = &NS` by res_tac >> qpat_assum `abs _ / _ = &(NB + NS)` SUBST1_TAC >>
  rewrite_tac[GSYM REAL_ADD, REAL_ADD_RDISTRIB] >> asm_rewrite_tac[]), (qpat_assum `abs _ / _ = &(NB + NS)` SUBST1_TAC >> rewrite_tac[REAL_LE] >> nat_tac), (qpat_assum `abs _ / _ = &(NB + NS)` SUBST1_TAC >> rewrite_tac[GSYM REAL_ADD] >> qpat_assum `&A * pw _ = &NB` (SUBST1_TAC o GSYM) >>
  qpat_assum `jam B _ _` (fn th => mp_tac (MATCH_MP jam_addsub (CONJ th (ASSUME ``EVEN A``)))) >> strip_tac >> first_assum ACCEPT_TAC)],
      (qpat_x_assum `b >>> 63 <> s >>> 63 ==> _` drule >> strip_tac >> `(b >>> 63 <> s >>> 63) <=> T` by asm_rewrite_tac[] >> pop_assum SUBST1_TAC >> rewrite_tac[] >>
  `(n2w A - n2w B : word64) = n2w (A - B)` by (irule wl_sub >> nat_tac) >> pop_assum SUBST1_TAC >>
  qpat_assum `jam B _ _` (fn th => mp_tac (MATCH_MP jam_addsub (CONJ th (ASSUME ``EVEN A``)))) >> strip_tac >>
  `jam (A - B) (&EB - 10) (&NB - &NS)` by (qpat_assum `&A * pw _ = &NB` (SUBST1_TAC o GSYM) >> res_tac) >>
  `&(NB - NS) = &NB - &NS : real` by (irule REAL_OF_NUM_SUB >> first_assum ACCEPT_TAC) >>
  Cases_on `A - B = 0`) >| [(`&NB - &NS = 0 : real` by (qpat_x_assum `jam (A - B) _ _` mp_tac >> qpat_assum `A - B = 0` SUBST1_TAC >> simp_tac (srw_ss()) [jam_def]) >>
  `NS = NB` by (`&NB = (&NS : real)` by lin_tac >> pop_assum mp_tac >> rewrite_tac[REAL_OF_NUM_EQ] >> nat_tac) >>
  `fv64 b + fv64 s = 0` by res_tac >> qpat_assum `A - B = 0` SUBST1_TAC >>
  `(n2w 0 : word64) = 0w` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[] >>
  `((fp64_to_float b).Sign = (fp64_to_float s).Sign) <=> F` by asm_rewrite_tac[] >>
  qpat_x_assum `fv64 b = if _ then _ else _` kall_tac >> qpat_x_assum `fv64 s = if _ then _ else _` kall_tac >>
  asm_rewrite_tac[float_add_def] >> simp_tac (srw_ss()) [frwf_snd] >> qpat_assum `fv64 b + fv64 s = 0` (fn th => rewrite_tac[th, round_zero_val]) >>
  rewrite_tac[canon64_def, float_to_fp64_def, float_plus_zero_def] >> EVAL_TAC), (`NS <> NB` by (strip_tac >> `&NB - &NS = 0 : real` by (pop_assum SUBST1_TAC >> rewrite_tac[REAL_SUB_REFL]) >>
     qpat_x_assum `jam (A - B) _ (&NB - &NS)` mp_tac >> pop_assum SUBST1_TAC >> strip_tac >> drule jam_zero >> qpat_x_assum `~(A - B = 0)` mp_tac >> rewrite_tac[IMP_CLAUSES, NOT_CLAUSES]) >>
  `NS < NB` by nat_tac >> qpat_x_assum `NS < NB ==> _` drule >> strip_tac >>
  `((n2w (A - B) : word64) = 0w) <=> F` by (`(0w : word64) = n2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
      `((n2w (A - B) : word64) = n2w 0) <=> A - B = 0` by (irule wl_eq >> nat_tac) >> pop_assum SUBST1_TAC >> asm_rewrite_tac[]) >>
  pop_assum SUBST1_TAC >> rewrite_tac[] >>
  irule fadd_finish >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY nat_tac) >| [(strip_tac >> `EB - ES <= 9` by (CCONTR_TAC >> `10 <= EB - ES` by nat_tac >> `2 ** 54 <= A - B` by res_tac >> nat_tac) >>
  `&B * pw (&EB - 10) = &NS` by res_tac >> qpat_assum `abs _ / _ = &(NB - NS)` SUBST1_TAC >>
  `&(A - B) = &A - &B : real` by (irule REAL_OF_NUM_SUB >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[REAL_SUB_RDISTRIB]), (qpat_assum `abs _ / _ = &(NB - NS)` SUBST1_TAC >> rewrite_tac[REAL_LE] >> nat_tac), (qpat_assum `abs _ / _ = &(NB - NS)` SUBST1_TAC >> asm_rewrite_tac[])]]]
QED


Theorem add_comm_fin:
  float_value a = Float r1 /\ float_value b = Float r2 ==> SND (float_add m a b) = SND (float_add m b a)
Proof
  strip_tac >> asm_rewrite_tac[float_add_def] >> simp_tac (srw_ss()) [] >> `r2 + r1 = r1 + r2` by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >> `(r2 = 0 /\ r1 = 0 /\ b.Sign = a.Sign) <=> (r1 = 0 /\ r2 = 0 /\ a.Sign = b.Sign)` by metis_tac[] >>
  pop_assum SUBST1_TAC >> Cases_on `r1 = 0 /\ r2 = 0 /\ a.Sign = b.Sign` >> asm_rewrite_tac[] >> fs[]
QED

Theorem neg64:
  fp64_to_float (y ?? (1w << 63)) = float_negate (fp64_to_float y)
Proof
  simp[fp64_to_float_def, float_negate_def, float_component_equality] >> BBLAST_TAC
QED

Theorem fv_neg:
  float_value (float_negate a) = (case float_value a of Float r => Float (-r) | NaN => NaN | Infinity => Infinity)
Proof
  simp[float_value_def, float_negate_def, float_to_real_negate] >> rw[] >>
  `float_negate a = a with Sign := ~a.Sign` by simp[float_negate_def] >> fs[float_to_real_negate] >>
  qspec_then `a` mp_tac float_to_real_negate >> simp[float_negate_def]
QED

Theorem sign1_not:
  ((a : word1) = ~b <=> a <> b)
Proof
  BBLAST_TAC
QED

Theorem zero_bits:
  ((x : word64) && ((1w << 63) - 1w) = 0w /\ x >>> 63 = 0w ==> x = 0w) /\ (x && ((1w << 63) - 1w) = 0w /\ x >>> 63 = 1w ==> x = 1w << 63)
Proof
  conj_tac >> BBLAST_TAC
QED

(* fadd in float.pnk. *)
Definition fadd_w_def:
  fadd_w (x : word64) (y : word64) : word64 =
    let ax = x && ((1w << 63) - 1w) in let ay = y && ((1w << 63) - 1w) in
    if 2047w << 52 <+ ax \/ 2047w << 52 <+ ay then 4095w << 51 else
    if ax = 2047w << 52 then (if ay = 2047w << 52 /\ x <> y then 4095w << 51 else x) else
    if ay = 2047w << 52 then y else
    if ax = 0w /\ ay = 0w then (if x = y then x else 0w) else
    if ax <+ ay then fadd_core_w y x else fadd_core_w x y
End

val canon_x = rewrite_tac[float_to_fp64_fp64_to_float, canon64_def] >> qpat_x_assum `x && _ = 2047w << 52` mp_tac >> simp_tac (srw_ss()) [] >> strip_tac >> asm_rewrite_tac[WORD_LOWER_REFL];

val canon_y = rewrite_tac[float_to_fp64_fp64_to_float, canon64_def] >> qpat_x_assum `y && _ = 2047w << 52` mp_tac >> simp_tac (srw_ss()) [] >> strip_tac >> asm_rewrite_tac[WORD_LOWER_REFL];

val zb = TRY (`x = 0w` by (irule (CONJUNCT1 zero_bits) >> conj_tac >> first_assum ACCEPT_TAC)) >>
  TRY (`x = 1w << 63` by (irule (CONJUNCT2 zero_bits) >> conj_tac >> first_assum ACCEPT_TAC)) >>
  TRY (`y = 0w` by (irule (CONJUNCT1 zero_bits) >> conj_tac >> first_assum ACCEPT_TAC)) >>
  TRY (`y = 1w << 63` by (irule (CONJUNCT2 zero_bits) >> conj_tac >> first_assum ACCEPT_TAC)) >>
  qpat_x_assum `x = _` SUBST_ALL_TAC >> qpat_x_assum `y = _` SUBST_ALL_TAC >>
  rewrite_tac[float_plus_zero_def, float_minus_zero_def, float_negate_def, canon64_def, float_to_fp64_def] >> EVAL_TAC;

Theorem fadd_w_correct:
  fadd_w x y = ieee_ops.f_add x y
Proof
  (rewrite_tac[ieee_ops_def] >> simp_tac (srw_ss()) [] >> rewrite_tac[fp64_add_def] >> rewrite_tac[fadd_w_def] >> simp_tac std_ss [LET_THM] >>
  Cases_on `2047w << 52 <+ x && ((1w << 63) - 1w) \/ 2047w << 52 <+ y && ((1w << 63) - 1w)` >> asm_rewrite_tac[])
  >| [(ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule nan_out64 >> fs[cls64] >> Cases_on `float_value (fp64_to_float x)` >> Cases_on `float_value (fp64_to_float y)` >> fs[float_add_def, some_nan_properties]),
      (`float_value (fp64_to_float x) <> NaN /\ float_value (fp64_to_float y) <> NaN` by fs[cls64] >>
  MAP_EVERY assume_tac (CONJUNCTS sign_ne) >> qpat_assum `~(_ \/ _)` (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >> Cases_on `x && ((1w << 63) - 1w) = 2047w << 52` >> asm_rewrite_tac[]) >| [(`float_value (fp64_to_float x) = Infinity` by fs[cls64] >> Cases_on `y && ((1w << 63) - 1w) = 2047w << 52 /\ x <> y` >> asm_rewrite_tac[]) >| [(`float_value (fp64_to_float y) = Infinity` by fs[cls64] >>
   `x >>> 63 <> y >>> 63` by (qpat_x_assum `_ /\ _` mp_tac >> qpat_x_assum `x && _ = _` mp_tac >> BBLAST_TAC) >>
   ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule nan_out64 >> asm_rewrite_tac[float_add_def] >> simp_tac (srw_ss()) [some_nan_properties]), (Cases_on `float_value (fp64_to_float y)`
  >- (asm_rewrite_tac[float_add_def] >> simp_tac (srw_ss()) [] >> canon_x)
  >- (`y && ((1w << 63) - 1w) = 2047w << 52` by (rewrite_tac[Q.INST [`x` |-> `y`] cls64] >> first_assum ACCEPT_TAC) >>
      `x = y` by (qpat_x_assum `~(_ /\ _)` mp_tac >> asm_rewrite_tac[]) >> qpat_x_assum `x = y` SUBST_ALL_TAC >>
      asm_rewrite_tac[float_add_def] >> simp_tac (srw_ss()) [] >> canon_y)
  >> fs[])],
              (Cases_on `y && ((1w << 63) - 1w) = 2047w << 52` >> asm_rewrite_tac[]) >| [(`float_value (fp64_to_float y) = Infinity` by fs[cls64] >> `fin64 x` by (rewrite_tac[fin64_def] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `?r. float_value (fp64_to_float x) = Float r` by fs[cls64] >> asm_rewrite_tac[float_add_def] >> simp_tac (srw_ss()) [] >> canon_y),
                      (`fin64 x /\ fin64 y` by (rewrite_tac[fin64_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  assume_tac (last (CONJUNCTS (Q.INST [`x` |-> `y`] sign_ne))) >>
  Cases_on `x && ((1w << 63) - 1w) = 0w /\ y && ((1w << 63) - 1w) = 0w` >> asm_rewrite_tac[]) >| [(qpat_x_assum `x && _ = 0w /\ _` strip_assume_tac) >> (`fp64_to_float x = if x >>> 63 = 0w then float_plus_zero (:52 # 11) else float_minus_zero (:52 # 11)` by (irule zero64 >> first_assum ACCEPT_TAC)) >> (`fp64_to_float y = if y >>> 63 = 0w then float_plus_zero (:52 # 11) else float_minus_zero (:52 # 11)` by (irule zero64 >> first_assum ACCEPT_TAC)) >> (`(1w : word64) <> 0w` by EVAL_TAC >>
  qpat_x_assum `x >>> 63 = 0w \/ _` strip_assume_tac >> qpat_x_assum `y >>> 63 = 0w \/ _` strip_assume_tac >>
  asm_rewrite_tac[float_add_def, float_values] >> simp_tac (srw_ss()) [frwf_snd, round_zero_val] >> zb),
                              (Cases_on `x && ((1w << 63) - 1w) <+ y && ((1w << 63) - 1w)` >> asm_rewrite_tac[]) >| [(`y && ((1w << 63) - 1w) <> 0w` by (qpat_x_assum `_ <+ _` mp_tac >> rpt (pop_assum kall_tac) >> BBLAST_TAC) >>
  `x && ((1w << 63) - 1w) <=+ y && ((1w << 63) - 1w)` by (irule WORD_LOWER_IMP_LOWER_OR_EQ >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.INST [`b` |-> `y`, `s` |-> `x`] fadd_core_correct) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >>
  `?r1. float_value (fp64_to_float x) = Float r1` by (rewrite_tac[GSYM (CONJUNCT2 (CONJUNCT2 cls64))] >> first_assum ACCEPT_TAC) >>
  `?r2. float_value (fp64_to_float y) = Float r2` by (rewrite_tac[GSYM (CONJUNCT2 (CONJUNCT2 (Q.INST [`x` |-> `y`] cls64)))] >> first_assum ACCEPT_TAC) >>
  metis_tac[add_comm_fin]), (qpat_x_assum `~(_ <+ _)` (assume_tac o REWRITE_RULE [WORD_NOT_LOWER]) >>
  `x && ((1w << 63) - 1w) <> 0w` by (strip_tac >> qpat_x_assum `~(_ /\ _)` mp_tac >> qpat_x_assum `y && _ <=+ _` mp_tac >> qpat_x_assum `x && _ = 0w` mp_tac >>
     rpt (pop_assum kall_tac) >> BBLAST_TAC) >>
  mp_tac (Q.INST [`b` |-> `x`, `s` |-> `y`] fadd_core_correct) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then ACCEPT_TAC)]]]]]
QED


(* Subtraction is addition of the operand with its sign flipped, which is how float.pnk does it. *)
Theorem fsub_add:
  ieee_ops.f_sub x y = ieee_ops.f_add x (y ?? (1w << 63))
Proof
  `!a. canon64 (float_to_fp64 (float_some_qnan a : (52, 11) float)) = 4095w << 51` by (gen_tac >> irule nan_out64 >> simp[some_nan_properties]) >>
  rewrite_tac[ieee_ops_def] >> simp_tac (srw_ss()) [] >> rewrite_tac[fp64_sub_def, fp64_add_def, neg64, SIMP_RULE (srw_ss()) [] neg64] >>
  rewrite_tac[float_sub_def, float_add_def, fv_neg] >>
  Cases_on `float_value (fp64_to_float x)` >> Cases_on `float_value (fp64_to_float y)` >>
  asm_rewrite_tac[] >> simp_tac (srw_ss()) [float_negate_def, sign1_not, real_sub] >> rw[] >> gvs[]
QED

Theorem fsub_w_correct:
  fadd_w x (y ?? (1w << 63)) = ieee_ops.f_sub x y
Proof
  rewrite_tac[fsub_add, fadd_w_correct]
QED


(* ---- Division ---- *)

val ring_tac = rewrite_tac[GSYM REAL_OF_NUM_EQ, GSYM REAL_ADD, GSYM REAL_MUL] >> REAL_ARITH_TAC;

Theorem lsl1:
  P < 2 ** 63 ==> (n2w P : word64) << 1 = n2w (2 * P)
Proof
  strip_tac >> `2 * P = P * 2 ** 1` by (rewrite_tac[EXP_1] >> decide_tac) >> pop_assum SUBST1_TAC >> irule lsl_n2w >> nat_tac
QED

(* qdiv's loop in float.pnk, k turns of it. *)
Definition qdiv_loop_def:
  qdiv_loop (0 : num) (q : word64) (rm : word64) (my : word64) = (q, rm) /\
  qdiv_loop (SUC k) q rm my =
    if my <=+ rm then qdiv_loop k ((q << 1) || 1w) ((rm - my) << 1) my else qdiv_loop k (q << 1) (rm << 1) my
End

Definition qdiv_w_def:
  qdiv_w (mx : word64) (my : word64) : word64 =
    let (q, rm) = qdiv_loop 62 0w mx my in if rm <> 0w then (q << 1) || 1w else q << 1
End

(* Each turn doubles 2 q my + rem and keeps rem below 2 my: the bits of the quotient, one a turn. *)
Theorem qdiv_loop_inv[local]:
  !k Q R. R < 2 * MY /\ 0 < MY /\ MY < 2 ** 53 /\ (Q + 1) * 2 ** k <= 2 ** 63 ==>
  ?Q' R'. qdiv_loop k (n2w Q) (n2w R) (n2w MY) = (n2w Q', n2w R') /\
          2 * Q' * MY + R' = (2 * Q * MY + R) * 2 ** k /\ R' < 2 * MY /\ Q' < (Q + 1) * 2 ** k
Proof
  Induct >- (rpt strip_tac >> qexistsl_tac [`Q`, `R`] >> rewrite_tac[qdiv_loop_def] >> simp_tac (srw_ss()) [] >> nat_tac) >>
  rpt strip_tac >> rewrite_tac[qdiv_loop_def] >>
  `(Q + 1) * 2 ** SUC k = (2 * Q + 2) * 2 ** k` by rw[EXP, LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB] >>
  `(2 * Q * MY + R) * 2 ** SUC k = ((2 * Q * MY + R) * 2) * 2 ** k` by simp_tac (srw_ss() ++ ARITH_ss) [EXP] >>
  `Q < 2 ** 62` by (`(Q + 1) * 2 <= (2 * Q + 2) * 2 ** k` by (`(Q + 1) * 2 = (2 * Q + 2) * 1` by nat_tac >> pop_assum SUBST1_TAC >>
       irule LESS_MONO_MULT2 >> simp_tac (srw_ss()) []) >> nat_tac) >>
  `R < 2 ** 54` by nat_tac >>
  `((n2w MY : word64) <=+ n2w R) <=> MY <= R` by (irule wl_ls >> nat_tac) >> pop_assum SUBST1_TAC >>
  `(n2w Q : word64) << 1 = n2w (2 * Q)` by (irule lsl1 >> nat_tac) >> pop_assum SUBST1_TAC >>
  Cases_on `MY <= R`
  >- (`(n2w (2 * Q) : word64) || 1w = n2w (2 * Q + 1)` by (`2 * Q < 2 ** 64` by nat_tac >> drule or1 >> disch_then SUBST1_TAC >>
         `~ODD (2 * Q)` by simp_tac (srw_ss()) [ODD_EVEN, EVEN_DOUBLE] >> asm_rewrite_tac[]) >>
      `((n2w R : word64) - n2w MY) << 1 = n2w (2 * (R - MY))` by
        (`(n2w R : word64) - n2w MY = n2w (R - MY)` by (irule wl_sub >> nat_tac) >> pop_assum SUBST1_TAC >> irule lsl1 >> nat_tac) >>
      asm_rewrite_tac[] >>
      `2 * Q + 1 + 1 = 2 * Q + 2` by decide_tac >>
      first_x_assum (qspecl_then [`2 * Q + 1`, `2 * (R - MY)`] mp_tac) >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac[] >> nat_tac) >>
      strip_tac >> qexistsl_tac [`Q'`, `R'`] >> asm_rewrite_tac[] >>
      `2 * (2 * Q + 1) * MY + 2 * (R - MY) = (2 * Q * MY + R) * 2` by
        (qpat_x_assum `MY <= R` mp_tac >> rpt (pop_assum kall_tac) >> strip_tac >> `?D. R = MY + D` by (qexists_tac `R - MY` >> decide_tac) >>
         rveq >> `MY + D - MY = D` by decide_tac >> pop_assum SUBST1_TAC >> ring_tac) >>
      pop_assum SUBST1_TAC >> asm_rewrite_tac[] >> qpat_x_assum `Q' < _` mp_tac >> asm_rewrite_tac[])
  >> `(n2w R : word64) << 1 = n2w (2 * R)` by (irule lsl1 >> nat_tac) >>
  asm_rewrite_tac[] >>
  `(2 * Q + 1) * 2 ** k <= (2 * Q + 2) * 2 ** k` by (irule LESS_MONO_MULT >> decide_tac) >>
  first_x_assum (qspecl_then [`2 * Q`, `2 * R`] mp_tac) >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> nat_tac) >>
  strip_tac >> qexistsl_tac [`Q'`, `R'`] >> asm_rewrite_tac[] >>
  `2 * (2 * Q) * MY + 2 * R = (2 * Q * MY + R) * 2` by ring_tac >> pop_assum SUBST1_TAC >> rewrite_tac[] >> nat_tac
QED

(* qdiv, on significands in [2^52, 2^53): a description of mx 2^62 / my, in [2^61, 2^63). *)
Theorem qdiv_w_val[local]:
  2 ** 52 <= MX /\ MX < 2 ** 53 /\ 2 ** 52 <= MY /\ MY < 2 ** 53 ==>
  ?J. qdiv_w (n2w MX) (n2w MY) = n2w J /\ 2 ** 61 <= J /\ J < 2 ** 63 /\ jam J 0 (&MX * 2 pow 62 / &MY)
Proof
  strip_tac >> rewrite_tac[qdiv_w_def] >>
  mp_tac (Q.SPECL [`62`, `0`, `MX`] (Q.GEN `k` (Q.GEN `Q` (Q.GEN `R` (SPEC_ALL qdiv_loop_inv))))) >>
  impl_tac >- nat_tac >> strip_tac >> asm_rewrite_tac[] >> simp_tac std_ss [LET_THM, pairTheory.UNCURRY] >>
  `((n2w R' : word64) <> 0w) <=> R' <> 0` by (`(0w : word64) = n2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
     `((n2w R' : word64) = n2w 0) <=> R' = 0` by (irule wl_eq >> nat_tac) >> asm_rewrite_tac[]) >> pop_assum SUBST1_TAC >>
  `(n2w Q' : word64) << 1 = n2w (2 * Q')` by (irule lsl1 >> nat_tac) >> pop_assum SUBST1_TAC >>
  `(n2w (2 * Q') : word64) || 1w = n2w (2 * Q' + 1)` by (`2 * Q' < 2 ** 64` by nat_tac >> drule or1 >> disch_then SUBST1_TAC >>
     `~ODD (2 * Q')` by simp_tac (srw_ss()) [ODD_EVEN, EVEN_DOUBLE] >> asm_rewrite_tac[]) >> pop_assum SUBST1_TAC >>
  `2 * Q' * MY = 2 * (Q' * MY)` by rewrite_tac[MULT_ASSOC] >>
  `2 ** 60 <= Q'` by (CCONTR_TAC >> `Q' + 1 <= 2 ** 60` by nat_tac >>
     `(Q' + 1) * MY <= 2 ** 60 * MY` by (irule LESS_MONO_MULT >> first_assum ACCEPT_TAC) >>
     `(Q' + 1) * MY = Q' * MY + MY` by rewrite_tac[RIGHT_ADD_DISTRIB, MULT_LEFT_1] >> nat_tac) >>
  `pw 0 = 1` by simp_tac (srw_ss()) [pw_def] >>
  `&MX * 2 pow 62 = 2 * &Q' * &MY + &R' : real` by
    (rewrite_tac[REAL_OF_NUM_POW, REAL_MUL, REAL_ADD] >> rewrite_tac[REAL_OF_NUM_EQ] >> nat_tac) >>
  `0 < (&MY : real)` by (rewrite_tac[REAL_LT] >> nat_tac) >> `&R' < 2 * (&MY : real)` by (rewrite_tac[REAL_MUL, REAL_LT] >> nat_tac) >>
  Cases_on `R' = 0` >> asm_rewrite_tac[]
  >- (qexists_tac `2 * Q'` >> rewrite_tac[] >> rpt conj_tac >> TRY nat_tac >>
      `(2 * &Q' * &MY + 0) / &MY = &(2 * Q') : real` by
        (asm_simp_tac std_ss [REAL_EQ_LDIV_EQ] >> rewrite_tac[REAL_ADD_RID, GSYM REAL_MUL]) >> pop_assum SUBST1_TAC >>
      mp_tac (Q.INST [`j` |-> `2 * Q'`, `y` |-> `0`] jam_exact) >> asm_rewrite_tac[REAL_MUL_RID])
  >> qexists_tac `2 * Q' + 1` >> rewrite_tac[] >> rpt conj_tac >> TRY nat_tac >>
  `ODD (2 * Q' + 1)` by simp_tac (srw_ss()) [ODD_ADD, ODD_EVEN, EVEN_DOUBLE] >>
  `~EVEN (2 * Q' + 1)` by asm_rewrite_tac[GSYM ODD_EVEN] >> asm_rewrite_tac[jam_def, REAL_MUL_RID] >>
  `0 < (&R' : real)` by (rewrite_tac[REAL_LT] >> nat_tac) >>
  asm_simp_tac std_ss [REAL_LT_RDIV_EQ, REAL_LT_LDIV_EQ] >> rewrite_tac[GSYM REAL_ADD, GSYM REAL_MUL] >>
  qpat_x_assum `0 < &R'` mp_tac >> qpat_x_assum `&R' < _` mp_tac >> rpt (pop_assum kall_tac) >> REAL_ARITH_TAC
QED

Theorem norm52:
  0 < P /\ P < 2 ** 53 ==>
  LOG 2 P <= 52 /\ (n2w P : word64) << w2n (52w - n2w (LOG 2 P) : word64) = n2w (P * 2 ** (52 - LOG 2 P)) /\
  2 ** 52 <= P * 2 ** (52 - LOG 2 P) /\ P * 2 ** (52 - LOG 2 P) < 2 ** 53
Proof
  strip_tac >> drule log2_bounds >> strip_tac >> qabbrev_tac `L = LOG 2 P` >>
  `L <= 52` by (CCONTR_TAC >> `2 ** 53 <= 2 ** L` by (irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >> nat_tac) >>
  `(52w - n2w L : word64) = n2w (52 - L) /\ w2n (n2w (52 - L) : word64) = 52 - L` by
    (conj_tac >- (`(52w : word64) = n2w 52` by simp[] >> pop_assum SUBST1_TAC >> irule wl_sub >> nat_tac) >> simp[]) >>
  asm_rewrite_tac[] >>
  `2 ** 52 = 2 ** L * 2 ** (52 - L) /\ 2 ** 53 = 2 ** (L + 1) * 2 ** (52 - L)` by (simp[GSYM EXP_ADD] >> nat_tac) >>
  `2 ** 52 <= P * 2 ** (52 - L) /\ P * 2 ** (52 - L) < 2 ** 53` by
    (asm_rewrite_tac[] >> conj_tac >- (irule LESS_MONO_MULT >> simp[]) >> simp[LT_MULT_RCANCEL]) >>
  asm_rewrite_tac[] >> irule lsl_n2w >> nat_tac
QED

Theorem pw_inv:
  inv (pw y) = pw (-y)
Proof
  ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule REAL_RINV_UNIQ >> rewrite_tac[GSYM pw_add] >>
  `y + -y = 0 : int` by intLib.ARITH_TAC >> `-y + y = 0 : int` by intLib.ARITH_TAC >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [pw_def]
QED

(* A description scales with its value by any power of two. *)
Theorem jam_scale:
  jam j y v ==> jam j (y + z) (v * pw z)
Proof
  rewrite_tac[jam_def, pw_add, REAL_MUL_ASSOC] >> `0 < pw z` by rewrite_tac[pw_pos] >> rpt strip_tac >> res_tac >> asm_rewrite_tac[] >>
  asm_simp_tac std_ss [REAL_LT_RMUL]
QED

Theorem div_sign:
  y <> 0 ==> (x / y < 0 <=> x * y < 0) /\ (x / y = 0 <=> x = 0)
Proof
  strip_tac >> conj_tac >- (
    `0 < y * y` by (`0 <= y * y` by rewrite_tac[REAL_LE_SQUARE] >> `y * y <> 0` by asm_rewrite_tac[REAL_ENTIRE] >> lin_tac) >>
    `x / y = (x * y) * inv (y * y)` by
      (rewrite_tac[real_div, REAL_INV_MUL'] >> `y * inv y = 1` by (irule REAL_MUL_RINV >> first_assum ACCEPT_TAC) >>
       `x * y * (inv y * inv y) = x * inv y * (y * inv y)` by mul_ac >> pop_assum SUBST1_TAC >> asm_rewrite_tac[REAL_MUL_RID]) >>
    pop_assum SUBST1_TAC >> `0 < inv (y * y)` by asm_rewrite_tac[REAL_LT_INV_EQ] >>
    `(x * y) * inv (y * y) < 0 * inv (y * y) <=> x * y < 0` by (irule REAL_LT_RMUL >> first_assum ACCEPT_TAC) >>
    fs[REAL_MUL_LZERO])
  >> asm_rewrite_tac[real_div, REAL_ENTIRE, REAL_INV_EQ_0]
QED

(* A quotient of finite values, in units, against qdiv's description of the normalised significands. *)
Theorem quot_val[local]:
  LX <= 52 /\ LY <= 52 ==>
  (&MX0 * pw (&EX - 1075)) / (&MY0 * pw (&EY - 1075)) / pw (-1074) =
  (&(MX0 * 2 ** (52 - LX)) * 2 pow 62 / &(MY0 * 2 ** (52 - LY))) * pw (&EX + &LX - &EY - &LY + 1012)
Proof
  strip_tac >> rewrite_tac[real_div, REAL_INV_MUL', pw_inv, GSYM REAL_OF_NUM_MUL, GSYM REAL_OF_NUM_POW, GSYM pw_num] >>
  `&MX0 * pw (&EX - 1075) * (inv (&MY0) * pw (-(&EY - 1075))) * pw (- -1074) =
   &MX0 * inv (&MY0) * (pw (&EX - 1075) * pw (-(&EY - 1075)) * pw (- -1074))` by mul_ac >>
  `&MX0 * pw (&(52 - LX)) * pw 62 * (inv (&MY0) * pw (-&(52 - LY))) * pw (&EX + &LX - &EY - &LY + 1012) =
   &MX0 * inv (&MY0) * (pw (&(52 - LX)) * pw 62 * pw (-&(52 - LY)) * pw (&EX + &LX - &EY - &LY + 1012))` by mul_ac >>
  asm_rewrite_tac[GSYM pw_add] >> AP_TERM_TAC >> AP_TERM_TAC >>
  `&(52 - LX) = 52 - &LX : int /\ &(52 - LY) = 52 - &LY : int` by (conj_tac >> irule (GSYM integerTheory.INT_SUB) >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[] >> intLib.ARITH_TAC
QED

(* fdiv in float.pnk. *)
Definition fdiv_w_def:
  fdiv_w (x : word64) (y : word64) : word64 =
    let ax = x && ((1w << 63) - 1w) in let ay = y && ((1w << 63) - 1w) in
    if 2047w << 52 <+ ax \/ 2047w << 52 <+ ay then 4095w << 51 else
    let s = (x ?? y) >>> 63 in
    if ax = 2047w << 52 then (if ay = 2047w << 52 then 4095w << 51 else (s << 63) || (2047w << 52)) else
    if ay = 2047w << 52 then s << 63 else
    if ay = 0w then (if ax = 0w then 4095w << 51 else (s << 63) || (2047w << 52)) else
    if ax = 0w then s << 63 else
    let mx = mant_w x in let ex = expo_w x in let my = mant_w y in let ey = expo_w y in
    let lx = top_w mx in let ly = top_w my in
    rnd_w s (qdiv_w (mx << w2n (52w - lx)) (my << w2n (52w - ly))) (ex + lx + 5108w - (ey + ly)) 52w 11w
End

(* The finite non-zero quotient, given any correct description of it: rnd_w rounds it to what IEEE division gives. *)
Theorem fdiv_branch:
  fin64 x /\ x && ((1w << 63) - 1w) <> 0w /\ fin64 y /\ y && ((1w << 63) - 1w) <> 0w /\
  jam (w2n jj) (&w2n yy - 4096) (abs (fv64 x / fv64 y) / ulp (:52 # 11)) /\
  2 ** 54 <= w2n jj /\ w2n jj < 2 ** 63 /\ w2n yy < 2 ** 20 ==>
  rnd_w ((x ?? y) >>> 63) jj yy 52w 11w = canon64 (float_to_fp64 (SND (float_div roundTiesToEven (fp64_to_float x) (fp64_to_float y))))
Proof
  strip_tac >> `float_value (fp64_to_float x) = Float (fv64 x) /\ float_value (fp64_to_float y) = Float (fv64 y)` by
    (rewrite_tac[fv64_def] >> conj_tac >> irule dec64 >> first_assum ACCEPT_TAC) >>
  Q.SUBGOAL_THEN `(x ?? y) >>> 63 = 0w \/ (x ?? y) >>> 63 = 1w` assume_tac >- BBLAST_TAC >>
  mp_tac prod_sign >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `fv64 y <> 0` by (strip_tac >> qpat_x_assum `fv64 x * fv64 y <> 0` mp_tac >> asm_rewrite_tac[REAL_MUL_RZERO]) >>
  `fv64 x <> 0` by (strip_tac >> qpat_x_assum `fv64 x * fv64 y <> 0` mp_tac >> asm_rewrite_tac[REAL_MUL_LZERO]) >>
  `(fv64 x / fv64 y < 0 <=> (x ?? y) >>> 63 = 1w) /\ fv64 x / fv64 y <> 0` by
    (qpat_x_assum `fv64 y <> 0` (fn th => rewrite_tac[MATCH_MP div_sign th]) >> asm_rewrite_tac[]) >>
  Q.SUBGOAL_THEN `(fp64_to_float x).Sign = (fp64_to_float y).Sign <=> (x ?? y) >>> 63 = 0w` assume_tac >- simp[sign_xor] >>
  qabbrev_tac `sg = (x ?? y) >>> 63` >> asm_rewrite_tac[float_div_def] >> simp_tac (srw_ss()) [frwf_snd] >> asm_rewrite_tac[frwf_snd] >>
  `float_round roundTiesToEven (sg <> 0w) (fv64 x / fv64 y) = (rnd (w2w sg) (w2n jj) (&w2n yy - 4096) : (52, 11) float)` by
    (irule float_round_rnd_s >> asm_rewrite_tac[] >> rpt conj_tac >>
     TRY (simp_tac (srw_ss()) [] >> qpat_x_assum `2 ** 54 <= _` mp_tac >> simp_tac (srw_ss()) [] >> NO_TAC) >>
     TRY (EVAL_TAC >> NO_TAC) >> qpat_assum `sg = 0w \/ _` strip_assume_tac >> asm_rewrite_tac[] >> EVAL_TAC) >>
  pop_assum SUBST1_TAC >> rewrite_tac[rnd_not_nan64] >> irule rnd_w_64 >> asm_rewrite_tac[]
QED

val dsgn_tac = qpat_assum `_.Sign = _.Sign <=> _` (fn th => rewrite_tac[th]) >> ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule (SIMP_RULE (srw_ss()) [] inf_out) >> first_assum ACCEPT_TAC;
val dzero_tac = qpat_assum `_.Sign = _.Sign <=> _` (fn th => rewrite_tac[th]) >>
  `(1w : word64) <> 0w` by EVAL_TAC >> qpat_assum `sg = 0w \/ _` strip_assume_tac >> asm_rewrite_tac[] >>
  rewrite_tac[float_plus_zero_def, float_minus_zero_def, float_negate_def, canon64_def, float_to_fp64_def] >> EVAL_TAC;
Theorem fdiv_w_correct:
  fdiv_w x y = ieee_ops.f_div x y
Proof
  (rewrite_tac[ieee_ops_def] >> simp_tac (srw_ss()) [] >> rewrite_tac[fp64_div_def] >> rewrite_tac[fdiv_w_def] >> simp_tac std_ss [LET_THM] >>
  Cases_on `2047w << 52 <+ x && ((1w << 63) - 1w) \/ 2047w << 52 <+ y && ((1w << 63) - 1w)` >> asm_rewrite_tac[])
  >| [(ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule nan_out64 >> fs[cls64] >> Cases_on `float_value (fp64_to_float x)` >> Cases_on `float_value (fp64_to_float y)` >> fs[float_div_def, some_nan_properties]),
      (`float_value (fp64_to_float x) <> NaN /\ float_value (fp64_to_float y) <> NaN` by fs[cls64] >>
  qpat_assum `~(_ \/ _)` (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM]) >>
  qabbrev_tac `sg = (x ?? y) >>> 63` >>
  Q.SUBGOAL_THEN `((fp64_to_float x).Sign = (fp64_to_float y).Sign <=> sg = 0w) /\ (sg = 0w \/ sg = 1w)` (MAP_EVERY assume_tac o CONJUNCTS)
    >- simp[Abbr `sg`, sign_xor] >>
  Cases_on `x && ((1w << 63) - 1w) = 2047w << 52` >> asm_rewrite_tac[]) >| [(`float_value (fp64_to_float x) = Infinity` by fs[cls64] >> Cases_on `y && ((1w << 63) - 1w) = 2047w << 52` >> asm_rewrite_tac[]) >| [(`float_value (fp64_to_float y) = Infinity` by fs[cls64] >> ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule nan_out64 >>
  asm_rewrite_tac[float_div_def] >> simp_tac (srw_ss()) [some_nan_properties]), (`fin64 y` by (rewrite_tac[fin64_def] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `?r. float_value (fp64_to_float y) = Float r` by (rewrite_tac[GSYM (CONJUNCT2 (CONJUNCT2 (Q.INST [`x` |-> `y`] cls64)))] >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[float_div_def] >> simp_tac (srw_ss()) [] >> dsgn_tac)],
              (`fin64 x` by (rewrite_tac[fin64_def] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `?r. float_value (fp64_to_float x) = Float r` by (rewrite_tac[GSYM (CONJUNCT2 (CONJUNCT2 cls64))] >> first_assum ACCEPT_TAC) >>
  Cases_on `y && ((1w << 63) - 1w) = 2047w << 52` >> asm_rewrite_tac[]) >| [(`float_value (fp64_to_float y) = Infinity` by fs[cls64] >> asm_rewrite_tac[float_div_def] >> simp_tac (srw_ss()) [] >> dzero_tac),
                      (`fin64 y` by (rewrite_tac[fin64_def] >> conj_tac >> first_assum ACCEPT_TAC) >>
  `?r'. float_value (fp64_to_float y) = Float r'` by (rewrite_tac[GSYM (CONJUNCT2 (CONJUNCT2 (Q.INST [`x` |-> `y`] cls64)))] >> first_assum ACCEPT_TAC) >>
  Cases_on `y && ((1w << 63) - 1w) = 0w` >> asm_rewrite_tac[]) >| [(`r' = 0` by (drule zero64 >> strip_tac >> qpat_x_assum `float_value (fp64_to_float y) = _` mp_tac >> asm_rewrite_tac[] >> rw[float_values]) >>
  Cases_on `x && ((1w << 63) - 1w) = 0w` >> asm_rewrite_tac[]) >| [(`r = 0` by (drule zero64 >> strip_tac >> qpat_x_assum `float_value (fp64_to_float x) = _` mp_tac >> asm_rewrite_tac[] >> rw[float_values]) >>
  ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule nan_out64 >> asm_rewrite_tac[float_div_def] >> simp_tac (srw_ss()) [some_nan_properties]), (`r <> 0` by (mp_tac nz64 >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     qpat_x_assum `float_value (fp64_to_float x) = Float r` mp_tac >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >> strip_tac >> fs[]) >> asm_rewrite_tac[float_div_def] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >> dsgn_tac)],
                              (`r' <> 0` by (mp_tac (Q.INST [`x` |-> `y`] nz64) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
     qpat_x_assum `float_value (fp64_to_float y) = Float r'` mp_tac >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >> strip_tac >> fs[]) >>
  Cases_on `x && ((1w << 63) - 1w) = 0w` >> asm_rewrite_tac[]) >| [(`r = 0` by (drule zero64 >> strip_tac >> qpat_x_assum `float_value (fp64_to_float x) = _` mp_tac >> asm_rewrite_tac[] >> rw[float_values]) >>
  asm_rewrite_tac[float_div_def] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac[frwf_snd, REAL_DIV_LZERO, round_zero_val] >> dzero_tac), (qspec_then `x` mp_tac (GEN_ALL mant_bounds) >> asm_rewrite_tac[] >> strip_tac >>
  qspec_then `y` mp_tac (GEN_ALL mant_bounds) >> asm_rewrite_tac[] >> strip_tac >>
  `float_value (fp64_to_float x) = Float (fv64 x) /\ float_value (fp64_to_float y) = Float (fv64 y)` by
    (rewrite_tac[fv64_def] >> conj_tac >> irule dec64 >> first_assum ACCEPT_TAC) >>
  `fv64 y <> 0` by (qpat_x_assum `float_value (fp64_to_float y) = Float r'` mp_tac >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >> strip_tac >> fs[]) >>
  `abs (fv64 x / fv64 y) / ulp (:52 # 11) =
   (&w2n (mant_w x) * pw (&w2n (expo_w x) - 1075)) / (&w2n (mant_w y) * pw (&w2n (expo_w y) - 1075)) / pw (-1074)` by
    (rewrite_tac[REAL_ABS_DIV, ulp64] >> `1 <= w2n (expo_w x) /\ 1 <= w2n (expo_w y)` by (conj_tac >> first_assum ACCEPT_TAC) >>
     imp_res_tac abs_v64 >> asm_rewrite_tac[]) >>
  qabbrev_tac `MX0 = w2n (mant_w x)` >> qabbrev_tac `EX = w2n (expo_w x)` >> qabbrev_tac `MY0 = w2n (mant_w y)` >> qabbrev_tac `EY = w2n (expo_w y)` >>
  `mant_w x = n2w MX0 /\ expo_w x = n2w EX /\ mant_w y = n2w MY0 /\ expo_w y = n2w EY` by
    (qunabbrev_tac `MX0` >> qunabbrev_tac `EX` >> qunabbrev_tac `MY0` >> qunabbrev_tac `EY` >> rewrite_tac[n2w_w2n]) >>
  qpat_assum `mant_w x = _` (fn th => rewrite_tac[th]) >> qpat_assum `expo_w x = _` (fn th => rewrite_tac[th]) >>
  qpat_assum `mant_w y = _` (fn th => rewrite_tac[th]) >> qpat_assum `expo_w y = _` (fn th => rewrite_tac[th])) >> (`top_w (n2w MX0) = n2w (LOG 2 MX0) /\ top_w (n2w MY0) = n2w (LOG 2 MY0)` by
    (`!P. 0 < P /\ P < 2 ** 53 ==> top_w (n2w P) = n2w (LOG 2 P)` by
       (rpt strip_tac >> `(n2w P : word64) <> 0w` by (`(0w : word64) = n2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
           `((n2w P : word64) = n2w 0) <=> P = 0` by (irule wl_eq >> nat_tac) >> pop_assum SUBST1_TAC >> nat_tac) >>
        drule top_w_log2 >> disch_then SUBST1_TAC >> `w2n (n2w P : word64) = P` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
        pop_assum SUBST1_TAC >> rewrite_tac[]) >>
     conj_tac >> first_x_assum irule >> conj_tac >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[] >>
  mp_tac (Q.INST [`P` |-> `MX0`] norm52) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  mp_tac (Q.INST [`P` |-> `MY0`] norm52) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  asm_rewrite_tac[]) >> (mp_tac (Q.INST [`MX` |-> `MX0 * 2 ** (52 - LOG 2 MX0)`, `MY` |-> `MY0 * 2 ** (52 - LOG 2 MY0)`] qdiv_w_val) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >> asm_rewrite_tac[] >>
  qabbrev_tac `LX = LOG 2 MX0` >> qabbrev_tac `LY = LOG 2 MY0` >>
  `(n2w EX + n2w LX + 5108w - (n2w EY + n2w LY) : word64) = n2w (EX + LX + 5108 - (EY + LY))` by
    (rewrite_tac[word_add_n2w] >> irule wl_sub >> nat_tac) >> pop_assum SUBST1_TAC >>
  qpat_x_assum `Abbrev (sg = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  `w2n (n2w J : word64) = J` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  `w2n (n2w (EX + LX + 5108 - (EY + LY)) : word64) = EX + LX + 5108 - (EY + LY)` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  irule fdiv_branch >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac[] >> TRY nat_tac) >> (mp_tac (Q.INST [`LX` |-> `LX`, `LY` |-> `LY`] quot_val) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >>
  `&(EX + LX + 5108 - (EY + LY)) - 4096 = 0 + (&EX + &LX - &EY - &LY + 1012) : int` by
    (`EY + LY <= EX + LX + 5108` by nat_tac >> pop_assum mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
  pop_assum SUBST1_TAC >> irule jam_scale >> first_assum ACCEPT_TAC)]]]]]
QED



(* ---- Square root ---- *)

(* qsqrt's loop in float.pnk, i turns of it left; the digit it brings down is the i-th base-4 digit of m 2^66. *)
Definition qsqrt_loop_def:
  qsqrt_loop (0 : num) (rm : word64) (root : word64) (m : word64) = (rm, root) /\
  qsqrt_loop (SUC i) rm root m =
    let pair = (if 33w <=+ (n2w i : word64) then (m >>> w2n (((n2w i : word64) << 1) - 66w)) && 3w else 0w) in
    let rm1 = (rm << 2) || pair in let trial = (root << 2) || 1w in
    if trial <=+ rm1 then qsqrt_loop i (rm1 - trial) ((root << 1) || 1w) m else qsqrt_loop i rm1 (root << 1) m
End

Definition qsqrt_w_def:
  qsqrt_w (m : word64) : word64 =
    let (rm, root) = qsqrt_loop 60 0w 0w m in if rm <> 0w then (root << 1) || 1w else root << 1
End

Theorem sq_digit:
  M < 2 ** 54 /\ i < 60 ==>
  (if 33w <=+ (n2w i : word64) then ((n2w M : word64) >>> w2n (((n2w i : word64) << 1) - 66w)) && 3w else 0w) =
  n2w ((M * 2 ** 66 DIV 4 ** i) MOD 4)
Proof
  strip_tac >> `(33w <=+ (n2w i : word64)) <=> 33 <= i` by (`(33w : word64) = n2w 33` by EVAL_TAC >> pop_assum SUBST1_TAC >> irule wl_ls >> nat_tac) >>
  pop_assum SUBST1_TAC >> `4 ** i = 2 ** (2 * i)` by rewrite_tac[EXP_EXP_MULT, GSYM (EVAL ``2 ** 2``)] >> pop_assum SUBST1_TAC >>
  Cases_on `33 <= i` >> asm_rewrite_tac[]
  >- (`((n2w i : word64) << 1) - 66w = n2w (2 * i - 66)` by
        (`(n2w i : word64) << 1 = n2w (2 * i)` by (irule lsl1 >> nat_tac) >> pop_assum SUBST1_TAC >>
         `(66w : word64) = n2w 66` by EVAL_TAC >> pop_assum SUBST1_TAC >> irule wl_sub >> nat_tac) >> pop_assum SUBST1_TAC >>
      `w2n (n2w (2 * i - 66) : word64) = 2 * i - 66` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >> pop_assum SUBST1_TAC >>
      `(n2w M : word64) >>> (2 * i - 66) = n2w (M DIV 2 ** (2 * i - 66))` by (irule wl_lsr >> nat_tac) >> pop_assum SUBST1_TAC >>
      `(3w : word64) = n2w (2 ** 2 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[WORD_AND_EXP_SUB1] >>
      `2 ** (2 * i) = 2 ** 66 * 2 ** (2 * i - 66)` by (rewrite_tac[GSYM EXP_ADD] >> `66 + (2 * i - 66) = 2 * i` by nat_tac >> asm_rewrite_tac[]) >>
      pop_assum SUBST1_TAC >> `0 < 2 ** 66 /\ 0 < 2 ** (2 * i - 66)` by simp_tac (srw_ss()) [] >>
      `M * 2 ** 66 DIV (2 ** 66 * 2 ** (2 * i - 66)) = M DIV 2 ** (2 * i - 66)` by
        (asm_simp_tac std_ss [GSYM DIV_DIV_DIV_MULT, MULT_DIV]) >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [])
  >> `2 ** 66 = 2 ** (66 - 2 * i) * 2 ** (2 * i)` by (rewrite_tac[GSYM EXP_ADD] >> `66 - 2 * i + 2 * i = 66` by nat_tac >> asm_rewrite_tac[]) >>
  pop_assum SUBST1_TAC >> `0 < 2 ** (2 * i)` by simp_tac (srw_ss()) [] >>
  `M * (2 ** (66 - 2 * i) * 2 ** (2 * i)) DIV 2 ** (2 * i) = M * 2 ** (66 - 2 * i)` by asm_simp_tac std_ss [MULT_ASSOC, MULT_DIV] >>
  pop_assum SUBST1_TAC >> `2 ** (66 - 2 * i) = 4 * 2 ** (64 - 2 * i)` by
    (`66 - 2 * i = 2 + (64 - 2 * i)` by nat_tac >> asm_rewrite_tac[EXP_ADD] >> simp_tac (srw_ss()) []) >>
  pop_assum SUBST1_TAC >> `M * (4 * 2 ** (64 - 2 * i)) = (M * 2 ** (64 - 2 * i)) * 4` by simp_tac (srw_ss()) [AC MULT_ASSOC MULT_COMM] >>
  pop_assum SUBST1_TAC >> simp_tac (srw_ss()) [MOD_EQ_0]
QED

Theorem or_low_w:
  ((w : word64) << 2) || 0w = (w << 2) + 0w /\ (w << 2) || 1w = (w << 2) + 1w /\ (w << 2) || 2w = (w << 2) + 2w /\ (w << 2) || 3w = (w << 2) + 3w
Proof
  rpt conj_tac >> BBLAST_TAC
QED

Theorem or_low:
  A < 2 ** 62 /\ d < 4 ==> ((n2w A : word64) << 2) || n2w d = n2w (4 * A + d)
Proof
  strip_tac >> Q.SUBGOAL_THEN `d = 0 \/ d = 1 \/ d = 2 \/ d = 3` (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) >- decide_tac >>
  rewrite_tac[or_low_w] >> `(n2w A : word64) << 2 = n2w (A * 2 ** 2)` by (irule lsl_n2w >> nat_tac) >> pop_assum SUBST1_TAC >>
  rewrite_tac[word_add_n2w] >> simp_tac (srw_ss()) [AC MULT_ASSOC MULT_COMM]
QED
Theorem qsqrt_loop_inv:
  !i R0 T0. i <= 60 /\ M < 2 ** 54 /\ T0 * T0 + R0 = M * 2 ** 66 DIV 4 ** i /\ R0 <= 2 * T0 ==>
  ?R TT. qsqrt_loop i (n2w R0) (n2w T0) (n2w M) = (n2w R, n2w TT) /\ TT * TT + R = M * 2 ** 66 /\ R <= 2 * TT
Proof
  (Induct) >| [(rpt strip_tac >> qexistsl_tac [`R0`, `T0`] >> rewrite_tac[qsqrt_loop_def] >> fs[]), (rpt strip_tac >> rewrite_tac[qsqrt_loop_def] >> rewrite_tac[LET_THM] >> BETA_TAC >>
  mp_tac (Q.INST [`i` |-> `i`] sq_digit) >> impl_tac >- nat_tac >> disch_then SUBST1_TAC >>
  qabbrev_tac `D = M * 2 ** 66 DIV 4 ** i` >>
  `M * 2 ** 66 DIV 4 ** SUC i = D DIV 4` by (qunabbrev_tac `D` >> rewrite_tac[EXP] >> simp_tac (srw_ss()) [DIV_DIV_DIV_MULT, AC MULT_ASSOC MULT_COMM]) >>
  `D = D DIV 4 * 4 + D MOD 4 /\ D MOD 4 < 4` by ACCEPT_TAC (SPEC ``D:num`` (MATCH_MP DIVISION (DECIDE ``0 < 4:num``))) >>
  qabbrev_tac `d = D MOD 4` >> qabbrev_tac `D1 = D DIV 4` >>
  `M * 2 ** 66 < 2 ** 120` by nat_tac >>
  `D <= M * 2 ** 66` by (qunabbrev_tac `D` >> irule DIV_LESS_EQ >> simp_tac (srw_ss()) []) >>
  `D1 <= D` by (qunabbrev_tac `D1` >> irule DIV_LESS_EQ >> decide_tac) >>
  `T0 < 2 ** 60` by (CCONTR_TAC >> `2 ** 60 * 2 ** 60 <= T0 * T0` by (irule LESS_MONO_MULT2 >> nat_tac) >> nat_tac) >>
  `R0 < 2 ** 61` by nat_tac >>
  `(n2w R0 : word64) << 2 || n2w d = n2w (4 * R0 + d)` by (irule or_low >> nat_tac) >> pop_assum SUBST1_TAC >>
  `(n2w T0 : word64) << 2 || 1w = n2w (4 * T0 + 1)` by (irule or_low >> nat_tac) >> pop_assum SUBST1_TAC >>
  `((n2w (4 * T0 + 1) : word64) <=+ n2w (4 * R0 + d)) <=> 4 * T0 + 1 <= 4 * R0 + d` by (irule wl_ls >> nat_tac) >> pop_assum SUBST1_TAC >>
  `(n2w T0 : word64) << 1 = n2w (2 * T0)` by (irule lsl1 >> nat_tac) >> pop_assum SUBST1_TAC >>
  Cases_on `4 * T0 + 1 <= 4 * R0 + d`) >| [(qpat_assum `4 * T0 + 1 <= _` (fn th => rewrite_tac[th]) >> `(n2w (2 * T0) : word64) || 1w = n2w (2 * T0 + 1)` by (`2 * T0 < 2 ** 64` by (qpat_x_assum `T0 < _` mp_tac >> rpt (pop_assum kall_tac) >> nat_tac) >> drule or1 >> disch_then SUBST1_TAC >>
         `~ODD (2 * T0)` by simp_tac (srw_ss()) [ODD_EVEN, EVEN_DOUBLE] >> asm_rewrite_tac[]) >> pop_assum SUBST1_TAC >>
  `?E. 4 * R0 + d = 4 * T0 + 1 + E` by (qexists_tac `4 * R0 + d - (4 * T0 + 1)` >> nat_tac) >>
  `(n2w (4 * R0 + d) : word64) - n2w (4 * T0 + 1) = n2w E` by (`E = 4 * R0 + d - (4 * T0 + 1)` by nat_tac >> pop_assum SUBST1_TAC >> irule wl_sub >> nat_tac) >>
  pop_assum SUBST1_TAC >> first_x_assum irule >> rpt conj_tac >> TRY nat_tac >>
  qpat_x_assum `T0 * T0 + R0 = _` mp_tac >> qpat_x_assum `M * 2 ** 66 DIV 4 ** SUC i = D1` mp_tac >> qpat_x_assum `D = _` mp_tac >> qpat_x_assum `4 * R0 + d = _` mp_tac >> rpt (pop_assum kall_tac) >>
  rewrite_tac[GSYM REAL_OF_NUM_EQ, GSYM REAL_ADD, GSYM REAL_MUL] >> REAL_ARITH_TAC), (qpat_assum `~(4 * T0 + 1 <= _)` (fn th => rewrite_tac[th]) >> first_x_assum irule >> rpt conj_tac >> TRY nat_tac >>
  qpat_x_assum `T0 * T0 + R0 = _` mp_tac >> qpat_x_assum `M * 2 ** 66 DIV 4 ** SUC i = D1` mp_tac >> qpat_x_assum `D = _` mp_tac >> rpt (pop_assum kall_tac) >>
  rewrite_tac[GSYM REAL_OF_NUM_EQ, GSYM REAL_ADD, GSYM REAL_MUL] >> REAL_ARITH_TAC)]]
QED


Theorem sqrt_sq[local]:
  sqrt (&(TT * TT)) = &TT
Proof
  `&(TT * TT) = (&TT : real) pow 2` by rewrite_tac[POW_2, REAL_MUL] >> pop_assum SUBST1_TAC >> irule POW_2_SQRT >> simp_tac (srw_ss()) []
QED

(* qsqrt, on a significand in [2^52, 2^54): a description of 2 sqrt (m 2^66), in [2^60, 2^61). *)
Theorem qsqrt_w_val:
  2 ** 52 <= M /\ M < 2 ** 54 ==>
  ?J. qsqrt_w (n2w M) = n2w J /\ 2 ** 60 <= J /\ J < 2 ** 61 /\ jam J 0 (2 * sqrt (&M * 2 pow 66))
Proof
  strip_tac >> rewrite_tac[qsqrt_w_def] >>
  `M * 2 ** 66 DIV 4 ** 60 = 0` by (irule LESS_DIV_EQ_ZERO >> nat_tac) >>
  mp_tac (Q.SPECL [`60`, `0`, `0`] (Q.GEN `i` (Q.GEN `R0` (Q.GEN `T0` (SPEC_ALL qsqrt_loop_inv))))) >>
  impl_tac >- (asm_rewrite_tac[] >> nat_tac) >> strip_tac >> asm_rewrite_tac[] >> simp_tac std_ss [LET_THM, pairTheory.UNCURRY] >>
  `TT < 2 ** 60` by (CCONTR_TAC >> `2 ** 60 * 2 ** 60 <= TT * TT` by (irule LESS_MONO_MULT2 >> nat_tac) >> nat_tac) >>
  `2 ** 59 <= TT` by (CCONTR_TAC >> `(TT + 1) * (TT + 1) <= 2 ** 59 * 2 ** 59` by (irule LESS_MONO_MULT2 >> nat_tac) >>
     `(TT + 1) * (TT + 1) = TT * TT + 2 * TT + 1` by ring_tac >> nat_tac) >>
  `((n2w R : word64) <> 0w) <=> R <> 0` by (`(0w : word64) = n2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
     `((n2w R : word64) = n2w 0) <=> R = 0` by (irule wl_eq >> nat_tac) >> asm_rewrite_tac[]) >> pop_assum SUBST1_TAC >>
  `(n2w TT : word64) << 1 = n2w (2 * TT)` by (irule lsl1 >> nat_tac) >> pop_assum SUBST1_TAC >>
  `(n2w (2 * TT) : word64) || 1w = n2w (2 * TT + 1)` by (`2 * TT < 2 ** 64` by nat_tac >> drule or1 >> disch_then SUBST1_TAC >>
     `~ODD (2 * TT)` by simp_tac (srw_ss()) [ODD_EVEN, EVEN_DOUBLE] >> asm_rewrite_tac[]) >> pop_assum SUBST1_TAC >>
  `&M * 2 pow 66 = &(TT * TT + R) : real` by (asm_rewrite_tac[REAL_OF_NUM_POW, REAL_MUL]) >> pop_assum SUBST1_TAC >>
  `pw 0 = 1` by simp_tac (srw_ss()) [pw_def] >>
  Cases_on `R = 0`
  >- (qpat_x_assum `R = 0` SUBST_ALL_TAC >> rewrite_tac[] >> qexists_tac `2 * TT` >> rewrite_tac[] >> rpt conj_tac >> TRY nat_tac >> rewrite_tac[ADD_0, sqrt_sq] >>
      mp_tac (Q.INST [`j` |-> `2 * TT`, `y` |-> `0`] jam_exact) >> asm_rewrite_tac[REAL_MUL_RID, GSYM REAL_MUL])
  >> qpat_assum `R <> 0` (fn th => rewrite_tac[th]) >> qexists_tac `2 * TT + 1` >> rewrite_tac[] >> rpt conj_tac >> TRY nat_tac >>
  `ODD (2 * TT + 1)` by simp_tac (srw_ss()) [ODD_ADD, ODD_EVEN, EVEN_DOUBLE] >>
  `~EVEN (2 * TT + 1)` by asm_rewrite_tac[GSYM ODD_EVEN] >> rewrite_tac[jam_def] >>
  qpat_assum `~EVEN _` (fn th => rewrite_tac[th]) >> qpat_assum `ODD _` (fn th => rewrite_tac[th]) >> qpat_assum `pw 0 = 1` (fn th => rewrite_tac[th, REAL_MUL_RID]) >>
  `&TT < sqrt (&(TT * TT + R))` by (`sqrt (&(TT * TT)) < sqrt (&(TT * TT + R))` by (irule SQRT_MONO_LT >> simp_tac (srw_ss()) [] >> nat_tac) >>
     pop_assum mp_tac >> rewrite_tac[sqrt_sq]) >>
  `sqrt (&(TT * TT + R)) < &TT + 1` by (`sqrt (&(TT * TT + R)) < sqrt (&((TT + 1) * (TT + 1)))` by (irule SQRT_MONO_LT >>
       simp_tac (srw_ss()) [] >> `(TT + 1) * (TT + 1) = TT * TT + 2 * TT + 1` by ring_tac >> pop_assum SUBST1_TAC >> nat_tac) >>
     pop_assum mp_tac >> rewrite_tac[sqrt_sq, REAL_OF_NUM_ADD]) >>
  qpat_x_assum `&TT < _` mp_tac >> qpat_x_assum `_ < &TT + 1` mp_tac >> rpt (pop_assum kall_tac) >>
  rewrite_tac[GSYM REAL_ADD, GSYM REAL_MUL] >> REAL_ARITH_TAC
QED

Theorem sqrt_pw2:
  sqrt (pw (2 * k)) = pw k
Proof
  `pw (2 * k) = pw k pow 2` by (rewrite_tac[POW_2, GSYM pw_add] >> AP_TERM_TAC >> intLib.ARITH_TAC) >> pop_assum SUBST1_TAC >>
  irule POW_2_SQRT >> irule REAL_LT_IMP_LE >> rewrite_tac[pw_pos]
QED

(* The square root of a positive value of significand MF and even exponent AF, in units, against qsqrt's description. *)
Theorem sqrt_val[local]:
  EVEN AF ==> sqrt (&MF * pw (&AF - 1128)) / pw (-1074) = (2 * sqrt (&MF * 2 pow 66)) * pw (&(AF DIV 2) + 476)
Proof
  strip_tac >> `&AF - 1128 = 2 * (&(AF DIV 2) - 564) : int` by
    (`AF = 2 * (AF DIV 2)` by (fs[EVEN_EXISTS] >> simp_tac (srw_ss()) [MULT_DIV, Once MULT_COMM]) >>
     pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >> rewrite_tac[GSYM INT_MUL] >> intLib.ARITH_TAC) >>
  pop_assum SUBST1_TAC >>
  `(2 : real) pow 66 = pw (2 * 33)` by simp_tac (srw_ss()) [pw_def] >> pop_assum SUBST1_TAC >>
  `0 <= (&MF : real) /\ !k. 0 <= pw k` by (simp_tac (srw_ss()) [] >> gen_tac >> irule REAL_LT_IMP_LE >> rewrite_tac[pw_pos]) >>
  asm_simp_tac std_ss [SQRT_MUL, sqrt_pw2] >> rewrite_tac[real_div, pw_inv] >>
  `(2 : real) = pw 1` by simp_tac (srw_ss()) [pw_def] >> pop_assum SUBST1_TAC >>
  `sqrt (&MF) * pw (&(AF DIV 2) - 564) * pw (- -1074) = sqrt (&MF) * (pw (&(AF DIV 2) - 564) * pw (- -1074))` by mul_ac >>
  `pw 1 * (sqrt (&MF) * pw 33) * pw (&(AF DIV 2) + 476) = sqrt (&MF) * (pw 1 * pw 33 * pw (&(AF DIV 2) + 476))` by mul_ac >>
  asm_rewrite_tac[GSYM pw_add] >> AP_TERM_TAC >> AP_TERM_TAC >> intLib.ARITH_TAC
QED

(* fsqrt in float.pnk. *)
Definition fsqrt_w_def:
  fsqrt_w (x : word64) : word64 =
    let ax = x && ((1w << 63) - 1w) in
    if 2047w << 52 <+ ax then 4095w << 51 else
    if x = 2047w << 52 then x else
    if ax = 0w then x else
    if x >>> 63 <> 0w then 4095w << 51 else
    let m0 = mant_w x in let e = expo_w x in let l = top_w m0 in
    let m = m0 << w2n (52w - l) in let a = e + l + 1w in
    let m' = (if a && 1w <> 0w then m << 1 else m) in let a' = (if a && 1w <> 0w then a - 1w else a) in
    rnd_w 0w (qsqrt_w m') ((a' >>> 1) + 4572w) 52w 11w
End

(* The square root of a finite positive value, given any correct description of it: rnd_w rounds it to what IEEE gives. *)
Theorem fsqrt_branch:
  fin64 x /\ x && ((1w << 63) - 1w) <> 0w /\ x >>> 63 = 0w /\
  jam (w2n jj) (&w2n yy - 4096) (sqrt (fv64 x) / ulp (:52 # 11)) /\
  2 ** 54 <= w2n jj /\ w2n jj < 2 ** 63 /\ 4096 <= w2n yy /\ w2n yy < 2 ** 20 ==>
  rnd_w 0w jj yy 52w 11w = canon64 (float_to_fp64 (SND (float_sqrt roundTiesToEven (fp64_to_float x))))
Proof
  strip_tac >> `float_value (fp64_to_float x) = Float (fv64 x)` by (rewrite_tac[fv64_def] >> irule dec64 >> first_assum ACCEPT_TAC) >>
  `(fp64_to_float x).Sign = 0w` by (rewrite_tac[sign64] >> qpat_x_assum `x >>> 63 = 0w` mp_tac >> BBLAST_TAC) >>
  `0 < fv64 x` by (drule_all fv64_pos >> strip_tac >> `w2n (0w : word64) = 0` by EVAL_TAC >> asm_rewrite_tac[fv64_def, pow, REAL_MUL_LID]) >>
  `0 < sqrt (fv64 x)` by (irule SQRT_POS_LT >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac[float_sqrt_def] >> simp_tac (srw_ss()) [frwf_snd] >>
  `float_round roundTiesToEven F (sqrt (fv64 x)) = (rnd (w2w (0w : word64)) (w2n jj) (&w2n yy - 4096) : (52, 11) float)` by
    (irule float_round_rnd_nz >> rpt conj_tac
     >| [irule rnd_nz >> conj_tac >- (qpat_x_assum `2 ** 54 <= _` mp_tac >> simp_tac (srw_ss()) []) >>
         qpat_x_assum `4096 <= w2n yy` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC,
         lin_tac,
         EVAL_TAC,
         qpat_x_assum `2 ** 54 <= _` mp_tac >> simp_tac (srw_ss()) [],
         `~(sqrt (fv64 x) < 0)` by lin_tac >> asm_rewrite_tac[] >> EVAL_TAC,
         `abs (sqrt (fv64 x)) = sqrt (fv64 x)` by (rewrite_tac[ABS_REFL] >> lin_tac) >> asm_rewrite_tac[]]) >>
  pop_assum SUBST1_TAC >> rewrite_tac[rnd_not_nan64] >> irule rnd_w_64 >> asm_rewrite_tac[]
QED

Theorem sq_norm[local]:
  L <= 52 /\ 1 <= E ==>
  &M0 * pw (&E - 1075) = &(M0 * 2 ** (52 - L)) * pw (&(E + L + 1) - 1128) /\
  (1 <= A ==> &(Mn * 2) * pw (&(A - 1) - 1128) = &Mn * pw (&A - 1128))
Proof
  strip_tac >> conj_tac
  >- (`&(E + L + 1) - 1128 = (&E - 1075) - &(52 - L) : int` by (qpat_x_assum `L <= 52` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
      pop_assum SUBST1_TAC >> rewrite_tac[pw_shift])
  >> strip_tac >> `&(A - 1) - 1128 = (&A - 1128) - &1 : int` by (qpat_x_assum `1 <= A` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
  pop_assum SUBST1_TAC >> `Mn * 2 = Mn * 2 ** 1` by simp_tac (srw_ss()) [] >> pop_assum SUBST1_TAC >> rewrite_tac[pw_shift]
QED

Theorem fsqrt_w_correct:
  fsqrt_w x = ieee_ops.f_sqrt x
Proof
  (rewrite_tac[ieee_ops_def] >> simp_tac (srw_ss()) [] >> rewrite_tac[fp64_sqrt_def] >> rewrite_tac[fsqrt_w_def] >> simp_tac std_ss [LET_THM] >>
  MAP_EVERY assume_tac (CONJUNCTS (Q.INST [`y` |-> `x`] sign_ne)) >>
  Cases_on `2047w << 52 <+ x && ((1w << 63) - 1w)` >> asm_rewrite_tac[])
  >| [(`float_value (fp64_to_float x) = NaN` by fs[cls64] >>
  `fp64_to_float x <> float_minus_zero (:52 # 11)` by (strip_tac >> qpat_x_assum `float_value _ = NaN` mp_tac >> asm_rewrite_tac[float_values] >> simp_tac (srw_ss()) []) >>
  ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule nan_out64 >> asm_rewrite_tac[float_sqrt_def] >> rw[some_nan_properties]),
      (Cases_on `x = 2047w << 52` >> asm_rewrite_tac[]) >| [(`float_value (fp64_to_float (2047w << 52)) = Infinity /\ (fp64_to_float (2047w << 52)).Sign = 0w` by
     (rewrite_tac[sign64, GSYM (el 2 (CONJUNCTS cls64))] >> EVAL_TAC) >>
  asm_rewrite_tac[float_sqrt_def] >> simp_tac (srw_ss()) [] >> rewrite_tac[enc64] >> EVAL_TAC),
              (Cases_on `x && ((1w << 63) - 1w) = 0w` >> asm_rewrite_tac[]) >| [(drule zero64 >> disch_then (fn th => rewrite_tac[th]) >> qpat_x_assum `x >>> 63 = 0w \/ _` strip_assume_tac
  >- (`x = 0w` by (irule (CONJUNCT1 zero_bits) >> conj_tac >> first_assum ACCEPT_TAC) >> asm_rewrite_tac[] >>
      `(float_plus_zero (:52 # 11)).Sign = 0w` by (rewrite_tac[float_plus_zero_def] >> EVAL_TAC) >> asm_rewrite_tac[float_sqrt_def, float_values] >>
      simp_tac (srw_ss()) [frwf_snd] >> `sqrt (0 : real) = 0` by EVAL_TAC >> asm_rewrite_tac[round_zero_val] >> rewrite_tac[enc64] >> EVAL_TAC)
  >> `x = 1w << 63` by (irule (CONJUNCT2 zero_bits) >> conj_tac >> first_assum ACCEPT_TAC) >>
  `(1w : word64) <> 0w` by EVAL_TAC >> asm_rewrite_tac[] >>
  `(float_minus_zero (:52 # 11)).Sign = 1w` by (rewrite_tac[float_minus_zero_def, float_negate_def, float_plus_zero_def] >> EVAL_TAC) >>
  `(1w : word1) <> 0w` by EVAL_TAC >> asm_rewrite_tac[float_sqrt_def] >>
  simp_tac (srw_ss()) [] >> rewrite_tac[enc64] >> EVAL_TAC),
                      (Cases_on `x >>> 63 = 0w` >> asm_rewrite_tac[]) >| [(`fin64 x` by (rewrite_tac[fin64_def] >> conj_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `~(x = _)` mp_tac >> qpat_x_assum `x >>> 63 = 0w` mp_tac >> rpt (pop_assum kall_tac) >> BBLAST_TAC) >>
  qspec_then `x` mp_tac (GEN_ALL mant_bounds) >> asm_rewrite_tac[] >> strip_tac >>
  `0 <= fv64 x` by (drule_all fv64_pos >> strip_tac >> `w2n (0w : word64) = 0` by EVAL_TAC >> asm_rewrite_tac[fv64_def, pow, REAL_MUL_LID] >> lin_tac) >>
  `fv64 x = &w2n (mant_w x) * pw (&w2n (expo_w x) - 1075)` by (`abs (fv64 x) = fv64 x` by asm_rewrite_tac[ABS_REFL] >> pop_assum (SUBST1_TAC o GSYM) >>
     irule abs_v64 >> first_assum ACCEPT_TAC) >>
  qabbrev_tac `M0 = w2n (mant_w x)` >> qabbrev_tac `E = w2n (expo_w x)` >>
  `mant_w x = n2w M0 /\ expo_w x = n2w E` by (qunabbrev_tac `M0` >> qunabbrev_tac `E` >> rewrite_tac[n2w_w2n]) >>
  qpat_assum `mant_w x = _` (fn th => rewrite_tac[th]) >> qpat_assum `expo_w x = _` (fn th => rewrite_tac[th]) >>
  `top_w (n2w M0) = n2w (LOG 2 M0)` by
    (`(n2w M0 : word64) <> 0w` by (`(0w : word64) = n2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
        `((n2w M0 : word64) = n2w 0) <=> M0 = 0` by (irule wl_eq >> nat_tac) >> pop_assum SUBST1_TAC >> nat_tac) >>
     drule top_w_log2 >> disch_then SUBST1_TAC >> `w2n (n2w M0 : word64) = M0` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
     pop_assum SUBST1_TAC >> rewrite_tac[]) >> pop_assum SUBST1_TAC >>
  mp_tac (Q.INST [`P` |-> `M0`] norm52) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >> asm_rewrite_tac[] >>
  qabbrev_tac `L = LOG 2 M0` >> qabbrev_tac `Mn = M0 * 2 ** (52 - L)` >>
  `(n2w E + n2w L + 1w : word64) = n2w (E + L + 1)` by rewrite_tac[word_add_n2w] >> pop_assum SUBST1_TAC >>
  `((n2w (E + L + 1) : word64) && 1w <> 0w) <=> ODD (E + L + 1)` by
    (`!w : word64. (w && 1w <> 0w) <=> (w && 1w = 1w)` by BBLAST_TAC >> pop_assum (fn th => rewrite_tac[th]) >> irule wl_odd >> nat_tac) >>
  pop_assum SUBST1_TAC >>
  `&M0 * pw (&E - 1075) = &Mn * pw (&(E + L + 1) - 1128)` by (qunabbrev_tac `Mn` >> mp_tac (Q.INST [`A` |-> `E + L + 1`] sq_norm) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac) >>
  `x = x` by rewrite_tac[] >>
  qpat_x_assum `x = x` kall_tac) >> (Cases_on `ODD (E + L + 1)` >> asm_rewrite_tac[]) >| [(`(n2w Mn : word64) << 1 = n2w (2 * Mn)` by (irule lsl1 >> nat_tac) >> pop_assum SUBST1_TAC >>
  `(n2w (E + L + 1) : word64) - 1w = n2w (E + L + 1 - 1)` by (irule wl_sub >> nat_tac) >> pop_assum SUBST1_TAC >>
  `E + L + 1 - 1 = E + L` by decide_tac >> pop_assum SUBST1_TAC >>
  `&(Mn * 2) * pw (&(E + L + 1 - 1) - 1128) = &Mn * pw (&(E + L + 1) - 1128)` by
     (mp_tac (Q.INST [`A` |-> `E + L + 1`] sq_norm) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >> first_x_assum irule >> decide_tac) >>
  `fv64 x = &(2 * Mn) * pw (&(E + L) - 1128)` by (qpat_x_assum `fv64 x = &M0 * _` SUBST1_TAC >> qpat_x_assum `&M0 * _ = _` SUBST1_TAC >>
     qpat_x_assum `&(Mn * 2) * _ = _` (SUBST1_TAC o GSYM) >> `E + L + 1 - 1 = E + L` by decide_tac >> pop_assum SUBST1_TAC >> rewrite_tac[Once MULT_COMM]) >>
  `(n2w (E + L) : word64) >>> 1 = n2w ((E + L) DIV 2)` by (`(E + L) DIV 2 = (E + L) DIV 2 ** 1` by simp_tac (srw_ss()) [] >> pop_assum SUBST1_TAC >> irule wl_lsr >> nat_tac) >>
  pop_assum SUBST1_TAC >> rewrite_tac[word_add_n2w] >>
  mp_tac (Q.INST [`M` |-> `2 * Mn`] qsqrt_w_val) >> impl_tac >- nat_tac >> strip_tac >> asm_rewrite_tac[] >>
  `w2n (n2w J : word64) = J` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  `(E + L) DIV 2 < 2048` by (simp_tac (srw_ss()) [DIV_LT_X] >> nat_tac) >>
  `w2n (n2w ((E + L) DIV 2 + 4572) : word64) = (E + L) DIV 2 + 4572` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  irule fsqrt_branch >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac[] >> TRY nat_tac >>
  rewrite_tac[ulp64] >> `EVEN (E + L)` by (qpat_x_assum `ODD (E + L + 1)` mp_tac >> rewrite_tac[ODD_ADD, EVEN_ADD, GSYM ODD_EVEN] >> simp_tac (srw_ss()) [] >> rewrite_tac[ODD_EVEN] >> rpt strip_tac >> fs[]) >>
  qpat_x_assum `EVEN _` (fn th => rewrite_tac[MATCH_MP sqrt_val th]) >>
  `&((E + L) DIV 2 + 4572) - 4096 = 0 + (&((E + L) DIV 2) + 476) : int` by intLib.ARITH_TAC >> pop_assum SUBST1_TAC >>
  irule jam_scale >> first_assum ACCEPT_TAC), (`fv64 x = &Mn * pw (&(E + L + 1) - 1128)` by (qpat_x_assum `fv64 x = &M0 * _` SUBST1_TAC >> qpat_x_assum `&M0 * _ = _` SUBST1_TAC >> rewrite_tac[]) >>
  `(n2w (E + L + 1) : word64) >>> 1 = n2w ((E + L + 1) DIV 2)` by (`(E + L + 1) DIV 2 = (E + L + 1) DIV 2 ** 1` by simp_tac (srw_ss()) [] >> pop_assum SUBST1_TAC >> irule wl_lsr >> nat_tac) >>
  pop_assum SUBST1_TAC >> rewrite_tac[word_add_n2w] >>
  mp_tac (Q.INST [`M` |-> `Mn`] qsqrt_w_val) >> impl_tac >- nat_tac >> strip_tac >> asm_rewrite_tac[] >>
  `w2n (n2w J : word64) = J` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  `(E + L + 1) DIV 2 < 2048` by (simp_tac (srw_ss()) [DIV_LT_X] >> nat_tac) >>
  `w2n (n2w ((E + L + 1) DIV 2 + 4572) : word64) = (E + L + 1) DIV 2 + 4572` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  irule fsqrt_branch >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> asm_rewrite_tac[] >> TRY nat_tac >>
  rewrite_tac[ulp64] >> `EVEN (E + L + 1)` by (qpat_x_assum `~(ODD (E + L + 1))` mp_tac >> rewrite_tac[ODD_ADD, EVEN_ADD, GSYM ODD_EVEN] >> simp_tac (srw_ss()) [] >> rewrite_tac[ODD_EVEN] >> rpt strip_tac >> fs[]) >>
  qpat_x_assum `EVEN _` (fn th => rewrite_tac[MATCH_MP sqrt_val th]) >>
  `&((E + L + 1) DIV 2 + 4572) - 4096 = 0 + (&((E + L + 1) DIV 2) + 476) : int` by intLib.ARITH_TAC >> pop_assum SUBST1_TAC >>
  irule jam_scale >> first_assum ACCEPT_TAC)], (`x >>> 63 = 1w` by (qpat_x_assum `x >>> 63 = 0w \/ _` mp_tac >> asm_rewrite_tac[]) >>
  `(fp64_to_float x).Sign = 1w` by (rewrite_tac[sign64] >> qpat_x_assum `x >>> 63 = 1w` mp_tac >> BBLAST_TAC) >>
  `fp64_to_float x <> float_minus_zero (:52 # 11)` by
    (strip_tac >> `float_to_fp64 (fp64_to_float x) = 1w << 63` by asm_rewrite_tac[enc64] >> pop_assum mp_tac >>
     rewrite_tac[float_to_fp64_fp64_to_float] >> strip_tac >> qpat_x_assum `x && _ <> 0w` mp_tac >> asm_rewrite_tac[] >> EVAL_TAC) >>
  `(1w : word1) <> 0w` by EVAL_TAC >>
  ONCE_REWRITE_TAC[EQ_SYM_EQ] >> irule nan_out64 >> asm_rewrite_tac[float_sqrt_def] >> simp_tac (srw_ss()) [some_nan_properties])]]]]
QED



(* ---- Comparison and conversion to a long: the machine's own definitions, on the bits ---- *)

Theorem low63_w:
  w2n (x && ((1w << 63) - 1w) : word64) = w2n x MOD 2 ** 63
Proof
  `(1w << 63) - 1w : word64 = n2w (2 ** 63 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  Cases_on `x` >> simp[WORD_AND_EXP_SUB1] >> fs[dimword_64] >>
  `n MOD 9223372036854775808 < 18446744073709551616` by
     (irule LESS_TRANS >> qexists_tac `9223372036854775808` >> simp[]) >> simp[]
QED

Theorem top_bit_w:
  ((x : word64) >>> 63 <> 0w <=> ~(w2n x < 2 ** 63)) /\ (x >>> 63 = 0w <=> w2n x < 2 ** 63)
Proof
  `(x >>> 63 <> 0w <=> ~(x <+ 0x8000000000000000w)) /\ (x >>> 63 = 0w <=> x <+ 0x8000000000000000w)` by BBLAST_TAC >>
  asm_rewrite_tac[WORD_LO] >> simp_tac (srw_ss()) []
QED

Theorem nan_w:
  f_is_nan x <=> 2047w << 52 <+ x && ((1w << 63) - 1w)
Proof
  rewrite_tac[f_is_nan_ieee, nan64_bits] >> simp_tac (srw_ss()) []
QED

(* fcmp's key for a float that is not a NaN, as a signed word, is the machine's f_key. *)
Theorem f_key_w:
  w2i (if x >>> 63 <> 0w then 0w - (x && ((1w << 63) - 1w)) else x && ((1w << 63) - 1w)) = f_key x
Proof
  rewrite_tac[f_key_def, top_bit_w, GSYM low63_w, f_low63_def] >> Cases_on `w2n x < 2 ** 63` >> asm_rewrite_tac[]
  >- (rewrite_tac[w2i_def] >> `~word_msb (x && ((1w << 63) - 1w))` by BBLAST_TAC >> asm_rewrite_tac[])
  >> rewrite_tac[WORD_SUB_LZERO] >> Cases_on `x && ((1w << 63) - 1w) = 0w`
  >- (asm_rewrite_tac[WORD_NEG_0] >> EVAL_TAC)
  >> rewrite_tac[w2i_def] >> `word_msb (-(x && ((1w << 63) - 1w)))` by (pop_assum mp_tac >> BBLAST_TAC) >>
  asm_rewrite_tac[WORD_NEG_NEG]
QED

(* fcmp in float.pnk. *)
Definition fcmp_w_def:
  fcmp_w (op : word64) (x : word64) (y : word64) : word64 =
    let ax = x && ((1w << 63) - 1w) in let ay = y && ((1w << 63) - 1w) in
    if 2047w << 52 <+ ax \/ 2047w << 52 <+ ay then 0w else
    let kx = (if x >>> 63 <> 0w then 0w - ax else ax) in let ky = (if y >>> 63 <> 0w then 0w - ay else ay) in
    if op = 100w then (if kx < ky then 1w else 0w) else
    if op = 101w then (if kx < ky \/ kx = ky then 1w else 0w) else
    if kx = ky then 1w else 0w
End

Theorem fcmp_w_correct:
  fcmp_w 100w x y = fcmp_eval FLt x y /\ fcmp_w 101w x y = fcmp_eval FLe x y /\ fcmp_w 102w x y = fcmp_eval FEq x y
Proof
  rewrite_tac[fcmp_w_def, fcmp_eval_def, nan_w] >> simp_tac std_ss [LET_THM] >>
  rewrite_tac[WORD_LTi, GSYM w2i_11, f_key_w] >> simp_tac (srw_ss()) [] >> rw[] >> intLib.ARITH_TAC
QED

(* ftoi in float.pnk. *)
Definition ftoi_w_def:
  ftoi_w (x : word64) : word64 =
    let mask = (1w << 63) - 1w in let ax = x && mask in
    if 2047w << 52 <+ ax then 0w else
    let e = (x >>> 52) && 2047w in let m = (x && ((1w << 52) - 1w)) || (1w << 52) in let neg = x >>> 63 in
    if e <+ 1023w then 0w else
    if 1086w <=+ e then (if neg = 0w then mask else 1w << 63) else
    let v = (if e <+ 1075w then m >>> w2n (1075w - e) else m << w2n (e - 1075w)) in
    if neg = 0w then v else 0w - v
End

Theorem i2w_num:
  i2w (&v) = (n2w v : 'a word) /\ i2w (-&v) = -(n2w v : 'a word)
Proof
  rw[i2w_def] >> Cases_on `v = 0` >> fs[] >> intLib.ARITH_TAC
QED

Theorem ftoi_fields:
  (x >>> 52) && 2047w = (n2w ((w2n x DIV 2 ** 52) MOD 2 ** 11) : word64) /\
  (x && ((1w << 52) - 1w)) || (1w << 52) = (n2w (w2n x MOD 2 ** 52 + 2 ** 52) : word64)
Proof
  Cases_on `x` >> `w2n (n2w n : word64) = n` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> fs[dimword_64]) >> pop_assum SUBST1_TAC >>
  `n < 2 ** 64` by fs[dimword_64] >> conj_tac
  >- (`(n2w n : word64) >>> 52 = n2w (n DIV 2 ** 52)` by (irule wl_lsr >> first_assum ACCEPT_TAC) >> pop_assum SUBST1_TAC >>
      `(2047w : word64) = n2w (2 ** 11 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac[WORD_AND_EXP_SUB1])
  >> `!w : word64. (w && ((1w << 52) - 1w)) || (1w << 52) = (w && ((1w << 52) - 1w)) + (1w << 52)` by BBLAST_TAC >>
  pop_assum (fn th => rewrite_tac[th]) >> `(1w << 52) - 1w : word64 = n2w (2 ** 52 - 1) /\ ((1w : word64) << 52) = n2w (2 ** 52)` by EVAL_TAC >>
  asm_rewrite_tac[WORD_AND_EXP_SUB1, word_add_n2w]
QED

Theorem ftoi_w_correct:
  ftoi_w x = f_to_long x
Proof
  rewrite_tac[ftoi_w_def, f_to_long_def, nan_w] >> rewrite_tac[LET_THM] >> BETA_TAC >>
  Cases_on `2047w << 52 <+ x && ((1w << 63) - 1w)` >> asm_rewrite_tac[] >>
  rewrite_tac[ftoi_fields, top_bit_w, WORD_SUB_LZERO, i2w_num] >>
  qabbrev_tac `E = (w2n x DIV 2 ** 52) MOD 2 ** 11` >> qabbrev_tac `M = w2n x MOD 2 ** 52 + 2 ** 52` >>
  `E < 2 ** 11` by (qunabbrev_tac `E` >> simp_tac (srw_ss()) [MOD_LESS]) >>
  `M < 2 ** 53` by (qunabbrev_tac `M` >> `w2n x MOD 2 ** 52 < 2 ** 52` by simp_tac (srw_ss()) [MOD_LESS] >> nat_tac) >>
  `((n2w E : word64) <+ 1023w <=> E < 1023) /\ ((1086w : word64) <=+ n2w E <=> 1086 <= E) /\ ((n2w E : word64) <+ 1075w <=> E < 1075)` by
    (rpt conj_tac >> TRY (irule wl_lo >> nat_tac) >> irule wl_ls >> nat_tac) >>
  asm_rewrite_tac[] >> `INT_MAXw = (1w << 63) - 1w : word64 /\ INT_MINw = (1w : word64) << 63` by EVAL_TAC >> asm_rewrite_tac[] >> BETA_TAC >>
  Cases_on `E < 1023` >> asm_rewrite_tac[] >> Cases_on `1086 <= E` >> asm_rewrite_tac[] >> Cases_on `E < 1075` >> asm_rewrite_tac[]
  >- (`(1075w : word64) - n2w E = n2w (1075 - E)` by (irule wl_sub >> nat_tac) >>
      pop_assum SUBST1_TAC >> `w2n (n2w (1075 - E) : word64) = 1075 - E` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
      pop_assum SUBST1_TAC >> `(n2w M : word64) >>> (1075 - E) = n2w (M DIV 2 ** (1075 - E))` by (irule wl_lsr >> nat_tac) >>
      pop_assum SUBST1_TAC >> rewrite_tac[])
  >> `n2w E - (1075w : word64) = n2w (E - 1075)` by (irule wl_sub >> nat_tac) >>
  pop_assum SUBST1_TAC >> `w2n (n2w (E - 1075) : word64) = E - 1075` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  pop_assum SUBST1_TAC >> `(n2w M : word64) << (E - 1075) = n2w (M * 2 ** (E - 1075))` by
    (irule lsl_n2w >> `M * 2 ** (E - 1075) <= M * 2 ** 10` by (irule LESS_MONO_MULT2 >> simp_tac (srw_ss()) [EXP_BASE_LE_MONO] >> nat_tac) >> nat_tac) >>
  pop_assum SUBST1_TAC >> rewrite_tac[]
QED

(* ---- Conversion to and from a single ---- *)

Theorem ulp32:
  ulp (:23 # 8) = pw (-149)
Proof
  simp[ulp_eq, pw_def] >> EVAL_TAC
QED

Theorem canon32_number:
  ~fp32_isNan r ==> canon32 r = r
Proof
  rw[canon32_def, nan32_bits]
QED

Theorem canon32_nan_out:
  fp32_isNan r ==> canon32 r = 0x7FC00000w
Proof
  rw[canon32_def, nan32_bits]
QED

Theorem rnd_not_nan32:
  canon32 (float_to_fp32 (rnd s j y)) = float_to_fp32 (rnd s j y)
Proof
  irule canon32_number >> simp[fp32_isNan_def, fp32_to_float_float_to_fp32, rnd_not_nan]
QED

Theorem enc32:
  float_to_fp32 (float_plus_infinity (:23 # 8)) = 0x7F800000w /\ float_to_fp32 (float_minus_infinity (:23 # 8)) = 0xFF800000w /\
  float_to_fp32 (float_plus_zero (:23 # 8)) = 0w /\ float_to_fp32 (float_minus_zero (:23 # 8)) = 0x80000000w
Proof
  simp[float_to_fp32_def, float_plus_infinity_def, float_minus_infinity_def, float_negate_def, float_plus_zero_def,
       float_minus_zero_def] >> EVAL_TAC
QED

Theorem fp32_zero_enc:
  float_to_fp32 f = 0w ==> f = float_plus_zero (:23 # 8)
Proof
  strip_tac >> `fp32_to_float (float_to_fp32 f) = fp32_to_float 0w` by asm_rewrite_tac[] >>
  fs[fp32_to_float_float_to_fp32] >> pop_assum SUBST1_TAC >> rewrite_tac[float_plus_zero_def] >> EVAL_TAC
QED

(* machine_ieee's f64 to f32 conversion, by the class of the operand. *)
Theorem to32_cases:
  (float_value (fp64_to_float x) = Float r ==> fp64_to_fp32 roundTiesToEven x = float_to_fp32 (float_round roundTiesToEven F r)) /\
  (float_value (fp64_to_float x) = Infinity ==>
     fp64_to_fp32 roundTiesToEven x =
       float_to_fp32 (if (fp64_to_float x).Sign = 0w then float_plus_infinity (:23 # 8) else float_minus_infinity (:23 # 8))) /\
  (float_value (fp64_to_float x) = NaN ==> fp32_isNan (fp64_to_fp32 roundTiesToEven x))
Proof
  rpt conj_tac >> strip_tac >>
  asm_simp_tac (srw_ss()) [fp64_to_fp32_def, fp64_to_fp32_with_flags_def, convert_def, real_to_fp32_with_flags_def,
    real_to_float_with_flags_def, frwf_snd, LET_THM, pairTheory.SND_PAIR_MAP] >>
  rewrite_tac[fp32_isNan_def, combinTheory.o_THM, fp32_to_float_float_to_fp32] >> SELECT_ELIM_TAC >> rewrite_tac[] >>
  qexists_tac `float_some_qnan (FP_Sqrt roundTiesToEven (float_plus_zero (:23 # 8)))` >> rewrite_tac[some_nan_properties]
QED

(* ftos in float.pnk. *)
Definition ftos_w_def:
  ftos_w (x : word64) : word64 =
    let ax = x && ((1w << 63) - 1w) in let s = x >>> 63 in
    if 2047w << 52 <+ ax then 511w << 22 else
    if ax = 2047w << 52 then (s << 31) || (255w << 23) else
    if ax = 0w then s << 31 else
    let m = mant_w x in let e = expo_w x in let l = top_w m in
    rnd_w s (m << w2n (62w - l)) (e + l + 3108w) 23w 8w
End

Theorem ftos_w_correct:
  ftos_w x = ieee_ops.f_to_single x
Proof
  (rewrite_tac[ieee_ops_def] >> simp_tac (srw_ss()) [] >> rewrite_tac[to_single_def, ftos_w_def] >> rewrite_tac[LET_THM] >> BETA_TAC >>
  MAP_EVERY assume_tac (CONJUNCTS (Q.INST [`y` |-> `x`] sign_ne)) >>
  `(word_msb x <=> x >>> 63 = 1w) /\ ((fp64_to_float x).Sign = 0w <=> x >>> 63 = 0w)` by (rewrite_tac[sign64] >> BBLAST_TAC) >>
  Cases_on `2047w << 52 <+ x && ((1w << 63) - 1w)` >> asm_rewrite_tac[])
  >| [(`float_value (fp64_to_float x) = NaN` by fs[cls64] >> drule (el 3 (CONJUNCTS to32_cases)) >> strip_tac >>
  qabbrev_tac `r = fp64_to_fp32 roundTiesToEven x` >> `r <> 0w` by (strip_tac >> qpat_x_assum `fp32_isNan r` mp_tac >> asm_rewrite_tac[nan32_bits] >> EVAL_TAC) >>
  asm_rewrite_tac[] >> imp_res_tac canon32_nan_out >> asm_rewrite_tac[] >> EVAL_TAC),
      (`float_value (fp64_to_float x) <> NaN` by fs[cls64] >> Cases_on `x && ((1w << 63) - 1w) = 2047w << 52` >> asm_rewrite_tac[]) >| [(`float_value (fp64_to_float x) = Infinity` by fs[cls64] >> drule (el 2 (CONJUNCTS to32_cases)) >> disch_then SUBST1_TAC >>
  asm_rewrite_tac[] >> qpat_x_assum `x >>> 63 = 0w \/ _` strip_assume_tac >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [enc32] >> EVAL_TAC),
              (`fin64 x` by (rewrite_tac[fin64_def] >> conj_tac >> first_assum ACCEPT_TAC) >> Cases_on `x && ((1w << 63) - 1w) = 0w` >> asm_rewrite_tac[]) >| [(`float_value (fp64_to_float x) = Float 0` by (drule zero64 >> disch_then SUBST1_TAC >> rw[float_values]) >>
  drule (el 1 (CONJUNCTS to32_cases)) >> disch_then SUBST1_TAC >> rewrite_tac[round_zero_val, enc32] >>
  qpat_x_assum `x >>> 63 = 0w \/ _` strip_assume_tac >> asm_rewrite_tac[] >> EVAL_TAC), (`float_value (fp64_to_float x) = Float (fv64 x)` by (rewrite_tac[fv64_def] >> irule dec64 >> first_assum ACCEPT_TAC) >>
  drule (el 1 (CONJUNCTS to32_cases)) >> disch_then SUBST1_TAC >>
  qspec_then `x` mp_tac (GEN_ALL mant_bounds) >> asm_rewrite_tac[] >> strip_tac >>
  `fv64 x <> 0 /\ (fv64 x < 0 <=> x >>> 63 = 1w)` by
    (qspec_then `x` assume_tac (GEN_ALL fv64_units) >> drule_all fv64_pos >> strip_tac >>
     `0 < &(w2n (mant_w x) * 2 ** (w2n (expo_w x) - 1)) * ulp (:52 # 11)` by
       (qpat_x_assum `0 < _` mp_tac >> rewrite_tac[GSYM REAL_MUL, GSYM REAL_OF_NUM_POW, REAL_MUL_ASSOC]) >>
     qpat_x_assum `x >>> 63 = 0w \/ _` strip_assume_tac >> asm_rewrite_tac[] >> `(1w : word64) <> 0w /\ (0w : word64) <> 1w` by EVAL_TAC >> asm_rewrite_tac[] >> conj_tac >> lin_tac) >>
  `abs (fv64 x) / ulp (:23 # 8) = &w2n (mant_w x) * pw (&w2n (expo_w x) - 926)` by
    (`1 <= w2n (expo_w x)` by first_assum ACCEPT_TAC >> imp_res_tac abs_v64 >> asm_rewrite_tac[ulp32, real_div, pw_inv, GSYM REAL_MUL_ASSOC, GSYM pw_add] >>
     AP_TERM_TAC >> AP_TERM_TAC >> intLib.ARITH_TAC) >>
  qabbrev_tac `M = w2n (mant_w x)` >> qabbrev_tac `E = w2n (expo_w x)` >>
  `mant_w x = n2w M /\ expo_w x = n2w E` by (qunabbrev_tac `M` >> qunabbrev_tac `E` >> rewrite_tac[n2w_w2n]) >>
  qpat_assum `mant_w x = _` (fn th => rewrite_tac[th]) >> qpat_assum `expo_w x = _` (fn th => rewrite_tac[th]) >>
  `top_w (n2w M) = n2w (LOG 2 M)` by
    (`(n2w M : word64) <> 0w` by (`(0w : word64) = n2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
        `((n2w M : word64) = n2w 0) <=> M = 0` by (irule wl_eq >> nat_tac) >> pop_assum SUBST1_TAC >> nat_tac) >>
     drule top_w_log2 >> disch_then SUBST1_TAC >> `w2n (n2w M : word64) = M` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
     pop_assum SUBST1_TAC >> rewrite_tac[]) >> pop_assum SUBST1_TAC >>
  `0 < M` by first_assum ACCEPT_TAC >> drule log2_bounds >> strip_tac >>
  `LOG 2 M < 63` by (CCONTR_TAC >> `2 ** 63 <= 2 ** LOG 2 M` by (irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >> nat_tac) >>
  mp_tac (Q.INST [`P` |-> `M`] fmul_caseA1) >> impl_tac >- nat_tac >> strip_tac >> qpat_x_assum `_ << _ = _` SUBST1_TAC >>
  qabbrev_tac `L = LOG 2 M` >>
  `(n2w E + n2w L + 3108w : word64) = n2w (E + L + 3108)` by rewrite_tac[word_add_n2w] >> pop_assum SUBST1_TAC >>
  `rnd_w (x >>> 63) (n2w (M * 2 ** (62 - L))) (n2w (E + L + 3108)) 23w 8w =
   w2w (float_to_fp32 (rnd (w2w (x >>> 63)) (M * 2 ** (62 - L)) (&(E + L + 3108) - 4096)))` by
    (`w2n (n2w (M * 2 ** (62 - L)) : word64) = M * 2 ** (62 - L) /\ w2n (n2w (E + L + 3108) : word64) = E + L + 3108` by
       (conj_tac >> rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
     mp_tac (Q.INST [`s` |-> `x >>> 63`, `j` |-> `n2w (M * 2 ** (62 - L))`, `yb` |-> `n2w (E + L + 3108)`] rnd_w_32) >>
     asm_rewrite_tac[] >> disch_then irule >> nat_tac) >> pop_assum SUBST1_TAC) >> (qabbrev_tac `RR = (rnd (w2w (x >>> 63)) (M * 2 ** (62 - L)) (&(E + L + 3108) - 4096) : (23, 8) float)` >>
  `float_round roundTiesToEven F (fv64 x) = if float_is_zero RR then (if F then float_minus_zero (:23 # 8) else float_plus_zero (:23 # 8)) else RR` by
    (qunabbrev_tac `RR` >> irule float_round_rnd >> rpt conj_tac >>
     TRY (EVAL_TAC >> NO_TAC) >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
     TRY (simp_tac (srw_ss()) [] >> nat_tac >> NO_TAC) >>
     TRY (asm_rewrite_tac[] >> qpat_x_assum `x >>> 63 = 0w \/ _` strip_assume_tac >> asm_rewrite_tac[] >> EVAL_TAC >> NO_TAC) >>
     asm_rewrite_tac[] >> `&(E + L + 3108) - 4096 = (&E - 926) - &(62 - L) : int` by (qpat_x_assum `L < 63` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
     pop_assum SUBST1_TAC >> rewrite_tac[jam_exact_scale]) >>
  pop_assum SUBST1_TAC >> rewrite_tac[] >> Cases_on `float_is_zero RR` >> asm_rewrite_tac[]) >| [(qpat_x_assum `Abbrev (RR = _)` (fn th => assume_tac (REWRITE_RULE [markerTheory.Abbrev_def] th)) >>
  `RR = if (w2w (x >>> 63) : word1) = 1w then float_minus_zero (:23 # 8) else float_plus_zero (:23 # 8)` by (qpat_x_assum `RR = _` SUBST_ALL_TAC >> irule rnd_zero >> first_assum ACCEPT_TAC) >>
  pop_assum SUBST1_TAC >> qpat_x_assum `x >>> 63 = 0w \/ _` strip_assume_tac >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [enc32] >> EVAL_TAC), (`float_to_fp32 RR <> 0w` by (strip_tac >> drule fp32_zero_enc >> strip_tac >> qpat_x_assum `~float_is_zero RR` mp_tac >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [float_is_zero, float_plus_zero_def]) >>
  asm_rewrite_tac[] >> qunabbrev_tac `RR` >> rewrite_tac[rnd_not_nan32])]]]]
QED


(* An f32's significand and exponent, as for an f64, and its classes and value. *)
Definition mant32_w_def:
  mant32_w (w : word32) : word32 = if (w >>> 23) && 255w = 0w then w && 0x7FFFFFw else (w && 0x7FFFFFw) || 0x800000w
End

Definition expo32_w_def:
  expo32_w (w : word32) : word32 = if (w >>> 23) && 255w = 0w then 1w else (w >>> 23) && 255w
End

Definition fin32_def:
  fin32 (w : word32) <=> ~(0x7F800000w <+ (w && 0x7FFFFFFFw)) /\ w && 0x7FFFFFFFw <> 0x7F800000w
End

Theorem cls32:
  ((0x7F800000w <+ (w && 0x7FFFFFFFw)) <=> float_value (fp32_to_float w) = NaN) /\
  ((w && 0x7FFFFFFFw = 0x7F800000w) <=> float_value (fp32_to_float w) = Infinity) /\
  (fin32 w <=> ?r. float_value (fp32_to_float w) = Float r)
Proof
  rewrite_tac[float_value_def, fp32_to_float_def, fin32_def] >> simp_tac (srw_ss()) [] >> rpt conj_tac >> rw[] >>
  rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem mant_expo_bits32:
  w2n (mant32_w w) = (if (30 >< 23) w = (0w : word8) then w2n ((22 >< 0) w : 23 word) else 2 ** 23 + w2n ((22 >< 0) w : 23 word)) /\
  w2n (expo32_w w) = (if (30 >< 23) w = (0w : word8) then 1 else w2n ((30 >< 23) w : word8))
Proof
  `w2n ((22 >< 0) w : 23 word) < 2 ** 23 /\ w2n ((30 >< 23) w : word8) < 2 ** 8` by
    (mp_tac (INST_TYPE [alpha |-> ``:23``] w2n_lt) >> mp_tac (INST_TYPE [alpha |-> ``:8``] w2n_lt) >> simp[]) >>
  conj_tac
  >- (`(mant32_w w = if (30 >< 23) w = (0w : word8) then w2w ((22 >< 0) w : 23 word) else 1w << 23 + w2w ((22 >< 0) w : 23 word))` by
        (rw[mant32_w_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
      pop_assum SUBST1_TAC >> rw[w2w_def] >> fs[word_add_n2w])
  >> `expo32_w w = if (30 >< 23) w = (0w : word8) then 1w else w2w ((30 >< 23) w : word8)` by (rw[expo32_w_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
  pop_assum SUBST1_TAC >> rw[w2w_def] >> fs[]
QED

Theorem sign_bit32:
  w2n ((31 >< 31) (w : word32) : word1) = w2n (w >>> 31)
Proof
  `w >>> 31 = (w2w ((31 >< 31) w : word1) : word32)` by BBLAST_TAC >> pop_assum SUBST1_TAC >> simp[w2n_w2w]
QED

Theorem fp32_fields:
  fp32_to_float w = <| Sign := (31 >< 31) w; Exponent := n2w (w2n ((30 >< 23) w : word8)); Significand := n2w (w2n ((22 >< 0) w : 23 word)) |>
Proof
  simp[fp32_to_float_def, float_component_equality]
QED

Theorem fin32_exp:
  fin32 w ==> (30 >< 23) w <> (UINT_MAXw : word8)
Proof
  rw[fin32_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem dec32:
  fin32 w ==>
  float_value (fp32_to_float w) =
    Float (-1 pow w2n (w >>> 31) * (&w2n (mant32_w w) * 2 pow (w2n (expo32_w w) - 1) * ulp (:23 # 8)))
Proof
  strip_tac >> drule fin32_exp >> strip_tac >> rewrite_tac[fp32_fields, float_value_def] >>
  simp_tac std_ss [float_accfupds, combinTheory.K_THM] >> IF_CASES_TAC >- fs[n2w_w2n] >> AP_TERM_TAC >>
  qabbrev_tac `be = w2n ((30 >< 23) w : word8)` >> qabbrev_tac `f = w2n ((22 >< 0) w : 23 word)` >>
  `be < dimword (:8) /\ f < 2 ** dimindex (:23)` by (qunabbrev_tac `be` >> qunabbrev_tac `f` >> rewrite_tac[GSYM dimword_def, w2n_lt]) >>
  mp_tac (INST_TYPE [``:'t`` |-> ``:23``, ``:'w`` |-> ``:8``] (Q.INST [`s` |-> `(31 >< 31) (w : word32)`] (SPEC_ALL real_of_float))) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >>
  simp_tac std_ss [sign_bit32, mant_expo_bits32] >>
  `((30 >< 23) w = (0w : word8)) <=> be = 0` by (simp[Abbr `be`] >> metis_tac[w2n_eq_0]) >> asm_rewrite_tac[] >>
  `(2:num) ** dimindex (:23) = 8388608` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  qpat_assum `Abbrev (f = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  qpat_assum `Abbrev (be = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  Cases_on `w2n ((30 >< 23) (w : word32) : word8) = 0` >> asm_rewrite_tac[] >> simp[]
QED

Theorem mant_bounds32_w:
  fin32 w /\ w && 0x7FFFFFFFw <> 0w ==> 0w <+ mant32_w w /\ mant32_w w <+ 0x1000000w /\ 1w <=+ expo32_w w /\ expo32_w w <=+ 254w
Proof
  rw[fin32_def, mant32_w_def, expo32_w_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem mant_bounds32:
  fin32 w /\ w && 0x7FFFFFFFw <> 0w ==>
  0 < w2n (mant32_w w) /\ w2n (mant32_w w) < 2 ** 24 /\ 1 <= w2n (expo32_w w) /\ w2n (expo32_w w) <= 254
Proof
  strip_tac >> drule_all mant_bounds32_w >> rewrite_tac[WORD_LO, WORD_LS] >> simp_tac (srw_ss()) []
QED

Theorem fp64_zero_enc:
  float_to_fp64 f = 0w ==> f = float_plus_zero (:52 # 11)
Proof
  strip_tac >> `fp64_to_float (float_to_fp64 f) = fp64_to_float 0w` by asm_rewrite_tac[] >>
  fs[fp64_to_float_float_to_fp64] >> pop_assum SUBST1_TAC >> rewrite_tac[float_plus_zero_def] >> EVAL_TAC
QED

(* machine_ieee's f32 to f64 conversion, by the class of the operand. *)
Theorem to64_cases:
  (float_value (fp32_to_float w) = Float r ==> fp32_to_fp64 w = float_to_fp64 (float_round roundTiesToEven F r)) /\
  (float_value (fp32_to_float w) = Infinity ==>
     fp32_to_fp64 w =
       float_to_fp64 (if (fp32_to_float w).Sign = 0w then float_plus_infinity (:52 # 11) else float_minus_infinity (:52 # 11))) /\
  (float_value (fp32_to_float w) = NaN ==> fp64_isNan (fp32_to_fp64 w))
Proof
  rpt conj_tac >> strip_tac >>
  asm_simp_tac (srw_ss()) [fp32_to_fp64_def, fp32_to_fp64_with_flags_def, convert_def, real_to_fp64_with_flags_def,
    real_to_float_with_flags_def, frwf_snd, LET_THM, pairTheory.SND_PAIR_MAP] >>
  rewrite_tac[fp64_isNan_def, combinTheory.o_THM, fp64_to_float_float_to_fp64] >> SELECT_ELIM_TAC >> rewrite_tac[] >>
  qexists_tac `float_some_qnan (FP_Sqrt roundTiesToEven (float_plus_zero (:52 # 11)))` >> rewrite_tac[some_nan_properties]
QED

(* stof in float.pnk. *)
Definition stof_w_def:
  stof_w (x : word64) : word64 =
    let x32 = x && 4294967295w in let a32 = x32 && 2147483647w in let s = x32 >>> 31 in
    if 255w << 23 <+ a32 then 4095w << 51 else
    if a32 = 255w << 23 then (s << 63) || (2047w << 52) else
    if a32 = 0w then s << 63 else
    let f = x32 && ((1w << 23) - 1w) in let e0 = (x32 >>> 23) && 255w in
    let m = (if e0 = 0w then f else f || (1w << 23)) in let e = (if e0 = 0w then 1w else e0) in
    let l = top_w m in rnd_w s (m << w2n (62w - l)) (e + l + 4958w) 52w 11w
End

(* stof's operations on the low half of a register, against the f32 it holds. *)
Theorem stof_bits:
  ((255w << 23 <+ ((x : word64) && 4294967295w) && 2147483647w) <=> (0x7F800000w <+ (w2w x : word32) && 0x7FFFFFFFw)) /\
  (((x && 4294967295w) && 2147483647w = 255w << 23) <=> ((w2w x : word32) && 0x7FFFFFFFw = 0x7F800000w)) /\
  (((x && 4294967295w) && 2147483647w = 0w) <=> ((w2w x : word32) && 0x7FFFFFFFw = 0w)) /\
  (x && 4294967295w) >>> 31 = w2w ((w2w x : word32) >>> 31) /\
  ((x && 4294967295w) >>> 31 = 0w \/ (x && 4294967295w) >>> 31 = 1w) /\
  (word_msb (w2w x : word32) <=> (x && 4294967295w) >>> 31 = 1w) /\
  (((x && 4294967295w) >>> 31 = 0w) <=> (w2w x : word32) >>> 31 = 0w) /\
  ((if ((x && 4294967295w) >>> 23) && 255w = 0w then (x && 4294967295w) && ((1w << 23) - 1w)
    else ((x && 4294967295w) && ((1w << 23) - 1w)) || (1w << 23)) = w2w (mant32_w (w2w x))) /\
  ((if ((x && 4294967295w) >>> 23) && 255w = 0w then 1w else ((x && 4294967295w) >>> 23) && 255w) = w2w (expo32_w (w2w x)))
Proof
  rewrite_tac[mant32_w_def, expo32_w_def] >>
  `(((x && 4294967295w) >>> 23) && 255w = 0w) <=> (((w2w x : word32) >>> 23) && 255w = 0w)` by BBLAST_TAC >>
  pop_assum (fn th => rewrite_tac[th]) >> rpt conj_tac >> TRY (BBLAST_TAC >> NO_TAC) >> rw[] >> BBLAST_TAC
QED

Theorem stof_w_correct:
  stof_w x = ieee_ops.f_of_single x
Proof
  (rewrite_tac[ieee_ops_def] >> simp_tac (srw_ss()) [] >> rewrite_tac[of_single_def, stof_w_def] >> rewrite_tac[LET_THM] >> BETA_TAC >>
  MAP_EVERY assume_tac (CONJUNCTS stof_bits) >> qabbrev_tac `w = (w2w x : word32)` >>
  qabbrev_tac `s = (x && 4294967295w) >>> 31` >>
  `(fp32_to_float w).Sign = 0w <=> s = 0w` by (qpat_x_assum `(s = 0w) <=> _` (fn th => rewrite_tac[th]) >> rewrite_tac[fp32_to_float_def] >> simp_tac (srw_ss()) [] >> BBLAST_TAC) >>
  asm_rewrite_tac[] >> Cases_on `0x7F800000w <+ w && 0x7FFFFFFFw` >> asm_rewrite_tac[])
  >| [(`float_value (fp32_to_float w) = NaN` by fs[cls32] >> drule (el 3 (CONJUNCTS to64_cases)) >> strip_tac >>
  qabbrev_tac `r = fp32_to_fp64 w` >> `r <> 0w` by (strip_tac >> qpat_x_assum `fp64_isNan r` mp_tac >> asm_rewrite_tac[nan64_bits] >> EVAL_TAC) >>
  asm_rewrite_tac[] >> `canon64 r = 0x7FF8000000000000w` by (qpat_x_assum `fp64_isNan r` mp_tac >> rw[canon64_def, nan64_bits]) >> asm_rewrite_tac[] >> EVAL_TAC),
      (`float_value (fp32_to_float w) <> NaN` by fs[cls32] >> Cases_on `w && 0x7FFFFFFFw = 0x7F800000w` >> asm_rewrite_tac[]) >| [(`float_value (fp32_to_float w) = Infinity` by fs[cls32] >> drule (el 2 (CONJUNCTS to64_cases)) >> disch_then SUBST1_TAC >>
  asm_rewrite_tac[] >> Q.SUBGOAL_THEN `w >>> 31 = 0w \/ w >>> 31 = 1w` strip_assume_tac >- BBLAST_TAC >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [enc64] >> EVAL_TAC),
              (`fin32 w` by (rewrite_tac[fin32_def] >> conj_tac >> first_assum ACCEPT_TAC) >> Cases_on `w && 0x7FFFFFFFw = 0w` >> asm_rewrite_tac[]) >| [(`mant32_w w = 0w` by (rewrite_tac[mant32_w_def] >> qpat_x_assum `w && _ = 0w` mp_tac >> rpt (pop_assum kall_tac) >> rw[] >> rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
  `float_value (fp32_to_float w) = Float 0` by (drule dec32 >> disch_then SUBST1_TAC >> asm_rewrite_tac[] >> simp_tac (srw_ss()) []) >>
  drule (el 1 (CONJUNCTS to64_cases)) >> disch_then SUBST1_TAC >> rewrite_tac[round_zero_val, enc64] >>
  Q.SUBGOAL_THEN `w >>> 31 = 0w \/ w >>> 31 = 1w` strip_assume_tac >- BBLAST_TAC >> asm_rewrite_tac[] >> EVAL_TAC), (drule dec32 >> strip_tac >> drule (el 1 (CONJUNCTS to64_cases)) >> disch_then SUBST1_TAC >>
  mp_tac (Q.INST [`w` |-> `w`] mant_bounds32) >> impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qabbrev_tac `M = w2n (mant32_w w)` >> qabbrev_tac `E = w2n (expo32_w w)` >>
  `w2w (mant32_w w) = (n2w M : word64) /\ w2w (expo32_w w) = (n2w E : word64)` by (qunabbrev_tac `M` >> qunabbrev_tac `E` >> rewrite_tac[w2w_def]) >>
  asm_rewrite_tac[] >>
  `top_w (n2w M) = n2w (LOG 2 M)` by
    (`(n2w M : word64) <> 0w` by (`(0w : word64) = n2w 0` by EVAL_TAC >> pop_assum SUBST1_TAC >>
        `((n2w M : word64) = n2w 0) <=> M = 0` by (irule wl_eq >> nat_tac) >> pop_assum SUBST1_TAC >> nat_tac) >>
     drule top_w_log2 >> disch_then SUBST1_TAC >> `w2n (n2w M : word64) = M` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
     pop_assum SUBST1_TAC >> rewrite_tac[]) >> pop_assum SUBST1_TAC >>
  `0 < M` by first_assum ACCEPT_TAC >> drule log2_bounds >> strip_tac >>
  `LOG 2 M < 63` by (CCONTR_TAC >> `2 ** 63 <= 2 ** LOG 2 M` by (irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >> nat_tac) >>
  mp_tac (Q.INST [`P` |-> `M`] fmul_caseA1) >> impl_tac >- nat_tac >> strip_tac >> qpat_x_assum `_ << _ = _` SUBST1_TAC >>
  qabbrev_tac `L = LOG 2 M` >>
  `(n2w E + n2w L + 4958w : word64) = n2w (E + L + 4958)` by rewrite_tac[word_add_n2w] >> pop_assum SUBST1_TAC >>
  qabbrev_tac `P = &M * 2 pow (E - 1) * ulp (:23 # 8)` >>
  `0 < P` by (qunabbrev_tac `P` >> irule REAL_LT_MUL >> rewrite_tac[ulp32, pw_pos] >> irule REAL_LT_MUL >> simp_tac (srw_ss()) [] >> nat_tac) >>
  `P / ulp (:52 # 11) = &M * pw (&E + 924)` by
    (qunabbrev_tac `P` >> rewrite_tac[ulp32, ulp64, real_div, pw_inv] >>
     `(2 : real) pow (E - 1) = pw (&E - 1)` by (`&E - 1 = &(E - 1) : int` by (qpat_x_assum `1 <= E` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
        asm_rewrite_tac[pw_num]) >> pop_assum SUBST1_TAC >> rewrite_tac[GSYM REAL_MUL_ASSOC, GSYM pw_add] >> AP_TERM_TAC >> AP_TERM_TAC >> intLib.ARITH_TAC) >>
  Q.SUBGOAL_THEN `w >>> 31 = 0w \/ w >>> 31 = 1w` strip_assume_tac >- BBLAST_TAC) >| [(asm_rewrite_tac[] >> `w2w (0w : word32) = (0w : word64) /\ w2w (0w : word64) = (0w : word1) /\ w2n (0w : word32) = 0` by EVAL_TAC >> asm_rewrite_tac[] >>
  `-1 pow 0 * P = P` by (rewrite_tac[pow, POW_1] >> REAL_ARITH_TAC) >> pop_assum SUBST1_TAC >>
  `float_round roundTiesToEven F (P) = (rnd (0w : word1) (M * 2 ** (62 - L)) (&(E + L + 4958) - 4096) : (52, 11) float)` by
    (irule float_round_rnd_nz >> rpt conj_tac >>
     TRY (EVAL_TAC >> NO_TAC) >> TRY (lin_tac >> NO_TAC) >>
     TRY (simp_tac (srw_ss()) [] >> nat_tac >> NO_TAC) >>
     TRY (`~(P < 0)` by lin_tac >> asm_rewrite_tac[] >> EVAL_TAC >> NO_TAC) >>
     TRY (irule rnd_nz >> conj_tac >- (simp_tac (srw_ss()) [] >> nat_tac) >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
     `abs (P) = P` by (rewrite_tac[ABS_REFL] >> lin_tac) >> asm_rewrite_tac[] >>
     `&(E + L + 4958) - 4096 = (&E + 924) - &(62 - L) : int` by (qpat_x_assum `L < 63` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
     pop_assum SUBST1_TAC >> rewrite_tac[jam_exact_scale]) >>
  pop_assum SUBST1_TAC >>
  `float_to_fp64 (rnd (0w : word1) (M * 2 ** (62 - L)) (&(E + L + 4958) - 4096) : (52, 11) float) <> 0w` by
    (strip_tac >> drule fp64_zero_enc >> strip_tac >>
     `~float_is_zero (rnd (0w : word1) (M * 2 ** (62 - L)) (&(E + L + 4958) - 4096) : (52, 11) float)` by
       (irule rnd_nz >> conj_tac >- (simp_tac (srw_ss()) [] >> nat_tac) >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
     pop_assum mp_tac >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [float_is_zero, float_plus_zero_def]) >>
  asm_rewrite_tac[rnd_not_nan64] >>
  `w2n (n2w (M * 2 ** (62 - L)) : word64) = M * 2 ** (62 - L) /\ w2n (n2w (E + L + 4958) : word64) = E + L + 4958` by
    (conj_tac >> rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  mp_tac (Q.INST [`s` |-> `0w : word64`, `j` |-> `n2w (M * 2 ** (62 - L))`, `yb` |-> `n2w (E + L + 4958)`] rnd_w_64) >>
  asm_rewrite_tac[] >> impl_tac >- nat_tac >> disch_then ACCEPT_TAC), (asm_rewrite_tac[] >> `w2w (1w : word32) = (1w : word64) /\ w2w (1w : word64) = (1w : word1) /\ w2n (1w : word32) = 1` by EVAL_TAC >> asm_rewrite_tac[] >>
  `-1 pow 1 * P = -P` by (rewrite_tac[pow, POW_1] >> REAL_ARITH_TAC) >> pop_assum SUBST1_TAC >>
  `float_round roundTiesToEven F (-P) = (rnd (1w : word1) (M * 2 ** (62 - L)) (&(E + L + 4958) - 4096) : (52, 11) float)` by
    (irule float_round_rnd_nz >> rpt conj_tac >>
     TRY (EVAL_TAC >> NO_TAC) >> TRY (lin_tac >> NO_TAC) >>
     TRY (simp_tac (srw_ss()) [] >> nat_tac >> NO_TAC) >>
     TRY (`-P < 0` by lin_tac >> asm_rewrite_tac[] >> EVAL_TAC >> NO_TAC) >>
     TRY (irule rnd_nz >> conj_tac >- (simp_tac (srw_ss()) [] >> nat_tac) >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
     `abs (-P) = P` by (rewrite_tac[ABS_NEG, ABS_REFL] >> lin_tac) >> asm_rewrite_tac[] >>
     `&(E + L + 4958) - 4096 = (&E + 924) - &(62 - L) : int` by (qpat_x_assum `L < 63` mp_tac >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
     pop_assum SUBST1_TAC >> rewrite_tac[jam_exact_scale]) >>
  pop_assum SUBST1_TAC >>
  `float_to_fp64 (rnd (1w : word1) (M * 2 ** (62 - L)) (&(E + L + 4958) - 4096) : (52, 11) float) <> 0w` by
    (strip_tac >> drule fp64_zero_enc >> strip_tac >>
     `~float_is_zero (rnd (1w : word1) (M * 2 ** (62 - L)) (&(E + L + 4958) - 4096) : (52, 11) float)` by
       (irule rnd_nz >> conj_tac >- (simp_tac (srw_ss()) [] >> nat_tac) >> rpt (pop_assum kall_tac) >> intLib.ARITH_TAC) >>
     pop_assum mp_tac >> asm_rewrite_tac[] >> simp_tac (srw_ss()) [float_is_zero, float_plus_zero_def]) >>
  asm_rewrite_tac[rnd_not_nan64] >>
  `w2n (n2w (M * 2 ** (62 - L)) : word64) = M * 2 ** (62 - L) /\ w2n (n2w (E + L + 4958) : word64) = E + L + 4958` by
    (conj_tac >> rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  mp_tac (Q.INST [`s` |-> `1w : word64`, `j` |-> `n2w (M * 2 ** (62 - L))`, `yb` |-> `n2w (E + L + 4958)`] rnd_w_64) >>
  asm_rewrite_tac[] >> impl_tac >- nat_tac >> disch_then ACCEPT_TAC)]]]]
QED

