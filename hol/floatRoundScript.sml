(* IEEE round to nearest even, as an algorithm on naturals: rnd, proved to be binary_ieee's float_round for any real it is given a
   description of. The description is the one software floating point keeps (j, y): the real is j * 2^y units of the smallest
   subnormal exactly when j is even, and strictly within one unit of it when j is odd, the odd bit standing for every bit shifted out.
   Generic in the format, so it serves f64 and f32 alike. *)
Theory floatRound
Ancestors
  binary_ieee real integer words logroot arithmetic
Libs
  wordsLib realLib intLib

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

Theorem ulp_eq:
  ulp (:'t # 'w) = 2 / 2 pow (INT_MAX (:'w) + dimindex (:'t))
Proof
  simp[ulp_def, ULP_def]
QED

Theorem ULP_eq:
  1 <= be /\ be < dimword (:'w) ==> ULP (n2w be : 'w word, (:'t)) = 2 pow (be - 1) * ulp (:'t # 'w)
Proof
  Cases_on `be` >> rw[ULP_def, ulp_eq] >> fs[pow, real_div]
QED

Theorem cancel_inv:
  P <> 0r ==> a * P * (1 + x * inv P) = a * (P + x)
Proof
  strip_tac >> simp[REAL_LDISTRIB, REAL_ADD_LDISTRIB] >>
  `a * P * (x * inv P) = a * x * (P * inv P)` by mul_ac >> simp[REAL_MUL_RINV]
QED

Theorem real_of_float:
  f < 2 ** dimindex (:'t) /\ be < dimword (:'w) ==>
  float_to_real (<| Sign := s; Exponent := n2w be; Significand := n2w f |> : ('t, 'w) float) =
    -1 pow w2n s * (&(if be = 0 then f else 2 ** dimindex (:'t) + f) * 2 pow (be - 1) * ulp (:'t # 'w))
Proof
  strip_tac >> `w2n (n2w f : 't word) = f` by fs[dimword_def] >> Cases_on `be` >>
  asm_simp_tac (srw_ss()) [float_to_real_def, ulp_eq, real_div, REAL_POW_ADD, REAL_INV_MUL] >>
  `2 pow dimindex (:'t) <> 0r` by simp[] >> asm_simp_tac std_ss [cancel_inv] >>
  rewrite_tac[GSYM REAL_ADD, GSYM REAL_OF_NUM_POW, pow] >> mul_ac
QED
Definition pw_def:
  pw (y:int) : real = if 0 <= y then 2 pow (Num y) else inv (2 pow (Num (-y)))
End

Theorem pw_sub:
  pw (&a - &b) = 2 pow a / 2 pow b
Proof
  Cases_on `b <= a`
  >- (`&a - &b = &(a - b) : int` by intLib.ARITH_TAC >> simp[pw_def] >> simp[GSYM REAL_POW_ADD])
  >> `&a - &b = -&(b - a) : int /\ ~(0 <= &a - &b : int) /\ &b - &a = &(b - a) : int` by intLib.ARITH_TAC >> simp[pw_def] >>
  simp[GSYM REAL_POW_ADD]
QED

Theorem int_diff:
  !y:int. ?a b. y = &a - &b
Proof
  gen_tac >> Cases_on `0 <= y`
  >- (qexistsl_tac [`Num y`, `0`] >> intLib.ARITH_TAC)
  >> qexistsl_tac [`0`, `Num (-y)`] >> intLib.ARITH_TAC
QED

Theorem pw_add:
  pw (y + z) = pw y * pw z
Proof
  qspec_then `y` strip_assume_tac int_diff >> qspec_then `z` strip_assume_tac int_diff >> rveq >>
  `&a - &b + (&a' - &b') = &(a + a') - &(b + b') : int` by intLib.ARITH_TAC >> simp[pw_sub] >>
  simp[REAL_POW_ADD, real_div, REAL_INV_MUL] >> mul_ac
QED

Theorem pw_num:
  pw (&n) = 2 pow n
Proof
  simp[pw_def]
QED

Theorem pw_pos:
  0 < pw y
Proof
  rw[pw_def] >> simp[REAL_LT_INV_EQ]
QED

(* j describes v at y: exactly j * 2^y when j is even, strictly within 2^y of it when j is odd. *)
Definition jam_def:
  jam (j:num) (y:int) (v:real) <=>
    (EVEN j ==> v = &j * pw y) /\ (ODD j ==> (&j - 1) * pw y < v /\ v < (&j + 1) * pw y)
End

(* An exact value is described by any j it is j * 2^y of. *)
Theorem jam_exact:
  jam j y (&j * pw y)
Proof
  rw[jam_def] >> `0 < pw y` by simp[pw_pos] >> simp[REAL_LT_RMUL] >> REAL_ARITH_TAC
QED

(* The same, with the scale divided out. *)
Definition jamz_def:
  jamz (j:num) (z:real) <=> (EVEN j ==> z = &j) /\ (ODD j ==> &j - 1 < z /\ z < &j + 1)
End

Theorem jam_jamz:
  jam j y v <=> jamz j (v / pw y)
Proof
  `0 < pw y` by simp[pw_pos] >> simp[jam_def, jamz_def, REAL_EQ_LDIV_EQ, REAL_LT_LDIV_EQ, REAL_LT_RDIV_EQ]
QED

(* Where the bits rounded off put the value, j = Q + r with Q a multiple of 2H: below half, at half (only for an even j, so exactly),
   or above. *)

Theorem jamz_split:
  jamz j z /\ j = Q + r /\ EVEN Q /\ r < 2 * H /\ EVEN H /\ 2 <= H ==>
  (r < H ==> &Q <= z /\ z < &(Q + H)) /\ (r = H ==> z = &(Q + H)) /\ (H < r ==> &(Q + H) < z /\ z < &(Q + 2 * H))
Proof
  strip_tac >> rveq >> `r + 1 <= 2 * H` by decide_tac >>
  Cases_on `EVEN (Q + r)`
  >- (`z = &(Q + r)` by fs[jamz_def] >> pop_assum SUBST1_TAC >> rpt conj_tac >> strip_tac >> rveq >> simp[])
  >> `ODD (Q + r)` by fs[arithmeticTheory.ODD_EVEN] >> `&(Q + r) - 1 < z /\ z < &(Q + r) + 1` by fs[jamz_def] >>
  `~EVEN r` by metis_tac[arithmeticTheory.EVEN_ADD] >> `1 <= r` by (Cases_on `r` >> fs[]) >>
  rpt conj_tac >> strip_tac
  >- (`r + 1 <= H` by decide_tac >> lin_tac)
  >- (rveq >> fs[])
  >> `H + 1 <= r` by decide_tac >> lin_tac
QED
(* Rounds j * 2^y units (j's low bit sticky, as jam says) to nearest even, in the format with dimindex (:'t) fraction bits. e is the
   result's unit as a power of two of the format's smallest, sh how many bits of j that drops: at least 2, so the sticky bit and the one
   above it are both below the result. *)
Definition rnd_def:
  rnd (s : word1) (j : num) (y : int) : ('t, 'w) float =
    let d = y + &LOG 2 j - &dimindex (:'t) in
    let e = (if 0 < d then Num d else 0) in
    let sh = Num (&e - y) in
    let q = j DIV 2 ** sh in
    let r = j MOD 2 ** sh in
    let M = q + (if 2 ** (sh - 1) < r \/ (r = 2 ** (sh - 1) /\ ODD q) then 1 else 0) in
    let be = (if M = 2 ** (dimindex (:'t) + 1) then e + 2 else if M < 2 ** dimindex (:'t) then 0 else e + 1) in
    if UINT_MAX (:'w) <= be then <| Sign := s; Exponent := UINT_MAXw; Significand := 0w |>
    else <| Sign := s; Exponent := n2w be; Significand := n2w (if M = 2 ** (dimindex (:'t) + 1) then 0 else M) |>
End

Theorem rnd_norm:
  2 ** (tb + 2) <= j /\ d = y + &LOG 2 j - &tb /\ e = (if 0 < d then Num d else 0) /\ sh = Num (&e - y) ==>
  &sh = &e - y /\ 2 <= sh /\ j DIV 2 ** sh < 2 ** (tb + 1) /\ (0 < e ==> 2 ** tb <= j DIV 2 ** sh /\ &e = d)
Proof
  strip_tac >> qabbrev_tac `L = LOG 2 j` >>
  `0 < j` by (irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** (tb + 2)` >> simp[]) >>
  `2 ** L <= j /\ j < 2 ** SUC L` by metis_tac[logrootTheory.LOG2_PROPERTY] >>
  `tb + 2 <= L` by (CCONTR_TAC >> `SUC L <= tb + 2` by decide_tac >>
                   `2 ** SUC L <= 2 ** (tb + 2)` by simp[EXP_BASE_LE_MONO] >> decide_tac) >>
  `&e = (if 0 < d then d else 0) /\ d <= &e` by (rw[] >> intLib.ARITH_TAC) >>
  `&sh = &e - y` by (qpat_x_assum `sh = _` SUBST1_TAC >> irule (snd (EQ_IMP_RULE (SPEC_ALL INT_OF_NUM))) >> intLib.ARITH_TAC) >>
  `0 < e ==> &e = d` by (rw[] >> fs[]) >>
  qpat_x_assum `sh = _` kall_tac >> qpat_x_assum `e = _` kall_tac >> qpat_x_assum `&e = if _ then _ else _` kall_tac >>
  qpat_x_assum `Abbrev _` kall_tac >> rveq >>
  `L <= tb + sh` by intLib.ARITH_TAC >> `0 < 2 ** sh` by simp[] >>
  rpt conj_tac >- simp[] >- intLib.ARITH_TAC
  >- (simp[DIV_LT_X] >> irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** SUC L` >> simp[GSYM EXP_ADD, EXP_BASE_LE_MONO])
  >> strip_tac >> `sh + tb = L` by (res_tac >> intLib.ARITH_TAC) >> simp[] >>
  simp[X_LE_DIV] >> irule LESS_EQ_TRANS >> qexists_tac `2 ** L` >> simp[GSYM EXP_ADD]
QED
Theorem abs_sign:
  (abs (-1 pow n * a) : real) = abs (a : real)
Proof
  rewrite_tac[REAL_ABS_MUL, GSYM POW_ABS, ABS_NEG, ABS_1, POW_ONE, REAL_MUL_LID]
QED

Theorem abs_diff_sign:
  0 < (U:real) ==> (abs (-1 pow n * (a * U) - -1 pow n * (b * U)) : real) = abs (a - b) * U
Proof
  strip_tac >> `-1 pow n * (a * U) - -1 pow n * (b * U) = -1 pow n * ((a - b) * U)` by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >> simp[abs_sign, REAL_ABS_MUL, REAL_LT_IMP_LE]
QED

(* round_roundTiesToEven with the float's value and x in units U of the float's last place: x is Y of them, the float M. *)
val char_facts =
  `abs (-1 pow w2n fl.Sign * (&M * U)) = &M * U` by (rewrite_tac[abs_sign] >> simp[ABS_REFL, REAL_LE_MUL, REAL_LT_IMP_LE]) >>
  `abs x = Y * U` by (qpat_x_assum `x = _` SUBST1_TAC >> rewrite_tac[abs_sign] >> simp[ABS_REFL, REAL_LE_MUL, REAL_LT_IMP_LE]) >>
  `abs (-1 pow w2n fl.Sign * (&M * U) - x) = abs (&M - Y) * U` by (qpat_x_assum `x = _` SUBST1_TAC >> irule abs_diff_sign >> simp[]) >>
  qpat_x_assum `x = _` kall_tac;

Theorem round_char:
  0 < U /\ 0 <= Y /\ x = -1 pow w2n fl.Sign * (Y * U) /\ float_value (fl : ('t, 'w) float) = Float (-1 pow w2n fl.Sign * (&M * U)) /\
  ULP (fl.Exponent, (:'t)) = U /\ 2 * abs (&M - Y) <= 1 /\ (2 * abs (&M - Y) = 1 ==> ~word_lsb fl.Significand) /\
  (fl.Significand = 0w /\ fl.Exponent <> 1w ==> &M <= Y) /\ ulp (:'t # 'w) < 2 * abs x /\ abs x < threshold (:'t # 'w) ==>
  round roundTiesToEven x = fl
Proof
  strip_tac >> char_facts >> irule round_roundTiesToEven >> asm_rewrite_tac[] >> qexists_tac `-1 pow w2n fl.Sign * (&M * U)` >>
  asm_rewrite_tac[] >> `U <> 0` by simp[REAL_POS_NZ] >> rpt conj_tac
  >- (strip_tac >> irule REAL_LE_RMUL_IMP >> simp[REAL_LT_IMP_LE] >> metis_tac[])
  >- (strip_tac >> qpat_x_assum `2 * abs (&M - Y) = 1 ==> _` irule >>
      `(2 * abs (&M - Y)) * U = 1 * U` by (rewrite_tac[GSYM REAL_MUL_ASSOC, REAL_MUL_LID] >> first_assum ACCEPT_TAC) >>
      metis_tac[REAL_EQ_RMUL])
  >> `(2 * abs (&M - Y)) * U <= 1 * U` by (irule REAL_LE_RMUL_IMP >> simp[REAL_LT_IMP_LE]) >>
  pop_assum mp_tac >> rewrite_tac[GSYM REAL_MUL_ASSOC, REAL_MUL_LID]
QED

(* The same when rounding up reaches a power of two: the float's last place is then 2U. *)
Theorem round_char0:
  0 < U /\ 0 <= Y /\ x = -1 pow w2n fl.Sign * (Y * U) /\ float_value (fl : ('t, 'w) float) = Float (-1 pow w2n fl.Sign * (&M * U)) /\
  ULP (fl.Exponent, (:'t)) = 2 * U /\ 2 * abs (&M - Y) <= 1 /\ fl.Significand = 0w /\ fl.Exponent <> 1w /\ Y < &M /\
  ulp (:'t # 'w) < 2 * abs x /\ abs x < threshold (:'t # 'w) ==>
  round roundTiesToEven x = fl
Proof
  strip_tac >> char_facts >> irule round_roundTiesToEven0 >> asm_rewrite_tac[] >> qexists_tac `-1 pow w2n fl.Sign * (&M * U)` >>
  asm_rewrite_tac[] >> conj_tac >- simp[REAL_NOT_LE, REAL_LT_RMUL] >>
  `(2 * abs (&M - Y)) * U <= 1 * U` by (irule REAL_LE_RMUL_IMP >> simp[REAL_LT_IMP_LE]) >>
  pop_assum mp_tac >> rewrite_tac[GSYM REAL_MUL_ASSOC, REAL_MUL_LID] >> lin_tac
QED

(* The threshold, rounding to which overflows, is (2^(t+2) - 1) 2^(emax - 3) of the smallest unit. *)
Theorem threshold_eq:
  2 <= dimindex (:'w) ==>
  threshold (:'t # 'w) = (4 * 2 pow dimindex (:'t) - 1) * 2 pow (UINT_MAX (:'w) - 3) * ulp (:'t # 'w)
Proof
  strip_tac >> `3 <= UINT_MAX (:'w)` by (simp[UINT_MAX_def, dimword_def] >> `(2:num) ** 2 <= 2 ** dimindex (:'w)` by simp[EXP_BASE_LE_MONO] >> qabbrev_tac `X = (2:num) ** dimindex (:'w)` >> fs[] >> decide_tac) >>
  simp[threshold_def, ulp_eq] >> `UINT_MAX (:'w) - 1 = (UINT_MAX (:'w) - 3) + 2` by decide_tac >> pop_assum SUBST1_TAC >>
  simp[REAL_POW_ADD, pow] >> qabbrev_tac `A = 2 pow (UINT_MAX (:'w) - 3)` >> qabbrev_tac `P = 2 pow dimindex (:'t)` >>
  qabbrev_tac `B = 2 pow INT_MAX (:'w)` >> `P <> 0 /\ B <> 0` by simp[Abbr `P`, Abbr `B`] >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >>
  `P * (1 / 2 * inv P) = 1 / 2 * (P * inv P)` by mul_ac >> rewrite_tac[REAL_SUB_LDISTRIB] >> asm_simp_tac std_ss [REAL_MUL_RINV] >>
  REAL_ARITH_TAC
QED
(* Where the value lies, as a multiple Y of the result's last place, against q and half a place. *)
Definition yc_def:
  yc (q:num) (r:num) (H:num) (Y:real) <=>
    (r < H ==> &q <= Y /\ Y < &q + 1 / 2) /\ (r = H ==> Y = &q + 1 / 2) /\ (H < r ==> &q + 1 / 2 < Y /\ Y < &q + 1)
End

Theorem yc_of_jamz:
  jamz j z /\ 2 <= sh /\ q = j DIV 2 ** sh /\ r = j MOD 2 ** sh ==> yc q r (2 ** (sh - 1)) (z / &(2 ** sh))
Proof
  strip_tac >> qpat_x_assum `q = _` (assume_tac o SYM) >> qpat_x_assum `r = _` (assume_tac o SYM) >> qabbrev_tac `H = 2 ** (sh - 1)` >>
  `2 ** sh = 2 * H` by (simp[Abbr `H`] >> `sh = SUC (sh - 1)` by decide_tac >>
                        pop_assum (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >> simp[EXP]) >>
  `2 <= H` by (simp[Abbr `H`] >> `sh - 1 = SUC (sh - 2)` by decide_tac >> simp[EXP] >> simp[ONE_LE_EXP]) >>
  `EVEN H` by (`sh - 1 = SUC (sh - 2)` by decide_tac >> simp[Abbr `H`, EXP, EVEN_MULT]) >>
  `j = q * 2 ** sh + r /\ r < 2 ** sh` by (`0 < 2 ** sh` by simp[] >> drule DIVISION >> metis_tac[]) >>
  `EVEN (2 ** sh)` by (`sh = SUC (sh - 1)` by decide_tac >> pop_assum SUBST1_TAC >> rewrite_tac[EXP, EVEN_MULT] >> EVAL_TAC) >>
  `EVEN (q * 2 ** sh)` by metis_tac[EVEN_MULT] >>
  mp_tac (Q.INST [`Q` |-> `q * 2 ** sh`] (SPEC_ALL jamz_split)) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
  qpat_x_assum `2 ** sh = _` SUBST_ALL_TAC >> qpat_x_assum `Abbrev _` kall_tac >>
  `0 < &(2 * H) : real` by simp[] >>
  `&(q * (2 * H)) = &q * &(2 * H) /\ &(q * (2 * H) + H) = (&q + 1 / 2) * &(2 * H) /\
   &(q * (2 * H) + 2 * H) = (&q + 1) * &(2 * H) : real` by
    (simp_tac std_ss [GSYM REAL_ADD, GSYM REAL_MUL, REAL_ADD_RDISTRIB] >> `&H = 1 / 2 * (2 * &H) : real` by REAL_ARITH_TAC >> simp[]) >>
  rpt (qpat_x_assum `&_ = _ * &(2 * H)` (fn th => rewrite_tac[th])) >> qabbrev_tac `C = &(2 * H) : real` >>
  `!a. a * C <= z <=> a <= z / C` by simp[REAL_LE_RDIV_EQ] >>
  `!a. z < a * C <=> z / C < a` by simp[REAL_LT_LDIV_EQ] >>
  `!a. a * C < z <=> a < z / C` by simp[REAL_LT_RDIV_EQ] >>
  `!a. z = a * C <=> z / C = a` by (rw[] >> simp[REAL_EQ_LDIV_EQ] >> metis_tac[]) >>
  rewrite_tac[yc_def] >> metis_tac[]
QED

(* What the decision gives: within half a place, a tie only with an even result, and the rest the cases below need. *)
val abs_tac = rewrite_tac[realaxTheory.real_abs] >> rpt (COND_CASES_TAC >> TRY (rpt strip_tac >> lin_tac >> NO_TAC)) >> rpt strip_tac >> lin_tac;

val no_tie = strip_tac >> `F` suffices_by simp[] >> pop_assum mp_tac >> abs_tac;

Theorem yc_decide:
  yc q r H Y /\ M = q + (if H < r \/ (r = H /\ ODD q) then 1 else 0) ==>
  2 * abs (&M - Y) <= 1 /\ (2 * abs (&M - Y) = 1 ==> EVEN M) /\ &q <= Y /\ Y < &q + 1 /\
  (M = q ==> &M <= Y) /\ (M = q + 1 ==> &q + 1 / 2 <= Y) /\ (Y < &M + 1 / 2 \/ (Y = &M + 1 / 2 /\ EVEN M /\ M = q))
Proof
  rewrite_tac[yc_def] >> strip_tac >> Cases_on `r < H`
  >- (`M = q` by (qpat_x_assum `M = _` SUBST1_TAC >> `~(H < r) /\ r <> H` by decide_tac >> asm_simp_tac std_ss []) >>
      qpat_x_assum `r < H ==> _` mp_tac >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      qpat_x_assum `M = q` SUBST_ALL_TAC >> rpt (qpat_x_assum `_ ==> _` kall_tac) >> rpt conj_tac
      >| [abs_tac, no_tie, lin_tac, lin_tac, strip_tac >> lin_tac, strip_tac >> fs[], disj1_tac >> lin_tac])
  >> Cases_on `r = H`
  >- (qpat_x_assum `r = H ==> _` mp_tac >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >> Cases_on `ODD q`
      >- (`M = q + 1` by (qpat_x_assum `M = _` SUBST1_TAC >> asm_simp_tac std_ss []) >> qpat_x_assum `M = q + 1` SUBST_ALL_TAC >>
          `EVEN (q + 1)` by fs[arithmeticTheory.EVEN_ADD, arithmeticTheory.ODD_EVEN] >>
          rpt (qpat_x_assum `_ ==> _` kall_tac) >> rpt conj_tac
          >| [abs_tac, strip_tac >> first_assum ACCEPT_TAC, lin_tac, lin_tac, strip_tac >> fs[], strip_tac >> lin_tac, disj1_tac >> lin_tac])
      >> `M = q` by (qpat_x_assum `M = _` SUBST1_TAC >> asm_simp_tac std_ss []) >> qpat_x_assum `M = q` SUBST_ALL_TAC >>
      `EVEN q` by fs[arithmeticTheory.ODD_EVEN] >> rpt (qpat_x_assum `_ ==> _` kall_tac) >> rpt conj_tac
      >| [abs_tac, strip_tac >> first_assum ACCEPT_TAC, lin_tac, lin_tac, strip_tac >> lin_tac, strip_tac >> fs[], disj2_tac >> simp[]])
  >> `H < r` by decide_tac >> `M = q + 1` by (qpat_x_assum `M = _` SUBST1_TAC >> asm_simp_tac std_ss []) >>
  qpat_x_assum `H < r ==> _` mp_tac >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  qpat_x_assum `M = q + 1` SUBST_ALL_TAC >> rpt (qpat_x_assum `_ ==> _` kall_tac) >> rpt conj_tac
  >| [abs_tac, no_tie, lin_tac, lin_tac, strip_tac >> fs[], strip_tac >> lin_tac, disj1_tac >> lin_tac]
QED
(* What the cases below share: x is Y places of 2^e units, Y is where yc_decide puts it, and q is normalised. *)
val rset = ``x = -1 pow w2n (s:word1) * (Y * (2 pow e * ulp (:'t # 'w))) /\ 0 <= Y /\
    2 * abs (&M - Y) <= 1 /\ (2 * abs (&M - Y) = 1 ==> EVEN M) /\ &q <= Y /\ Y < &q + 1 /\
    (M = q ==> &M <= Y) /\ (M = q + 1 ==> &q + 1 / 2 <= Y) /\ (Y < &M + 1 / 2 \/ (Y = &M + 1 / 2 /\ EVEN M /\ M = q)) /\
    (M = q \/ M = q + 1) /\ q < 2 ** (dimindex (:'t) + 1) /\ (0 < e ==> 2 ** dimindex (:'t) <= q) /\ 2 <= dimindex (:'w)``;

(* Brings a conjunction of hypotheses in without splitting its disjunctions. *)
val intro = DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS);

Theorem rset_abs:
  x = -1 pow w2n (s:word1) * (Y * (2 pow e * ulp (:'t # 'w))) /\ 0 <= Y ==>
  0 < 2 pow e * ulp (:'t # 'w) /\ abs x = Y * (2 pow e * ulp (:'t # 'w))
Proof
  strip_tac >> `0 < 2 pow e * ulp (:'t # 'w)` by simp[REAL_LT_MUL] >> conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `x = _` SUBST1_TAC >> rewrite_tac[abs_sign, ABS_REFL] >> irule REAL_LE_MUL >> simp[REAL_LT_IMP_LE]
QED

Theorem pow_e_ge1:
  1 <= 2 pow e
Proof
  simp[REAL_OF_NUM_POW, ONE_LE_EXP]
QED

Theorem dim_bounds:
  2 <= dimindex (:'w) ==> 3 <= UINT_MAX (:'w) /\ UINT_MAX (:'w) < dimword (:'w) /\ 2 <= 2 ** dimindex (:'t)
Proof
  strip_tac >> simp[UINT_MAX_def, dimword_def] >>
  `(2:num) ** 2 <= 2 ** dimindex (:'w)` by simp[EXP_BASE_LE_MONO] >> `0 < dimindex (:'t)` by simp[DIMINDEX_GT_0] >>
  `(2:num) ** 1 <= 2 ** dimindex (:'t)` by simp[EXP_BASE_LE_MONO] >>
  qabbrev_tac `X = (2:num) ** dimindex (:'w)` >> fs[]
QED

(* A value below threshold: Y places of 2^e units, Y < 2^(t+1) - 1/2 and e at most emax - 2. *)
Theorem below_threshold:
  2 <= dimindex (:'w) /\ e + 2 <= UINT_MAX (:'w) /\ 0 <= Y /\ Y < 2 * 2 pow dimindex (:'t) - 1 / 2 ==>
  Y * (2 pow e * ulp (:'t # 'w)) < threshold (:'t # 'w)
Proof
  strip_tac >> drule dim_bounds >> strip_tac >> simp[threshold_eq] >> `0 < ulp (:'t # 'w)` by simp[] >>
  `UINT_MAX (:'w) - 2 = SUC (UINT_MAX (:'w) - 3)` by decide_tac >>
  `2 pow e <= 2 pow (UINT_MAX (:'w) - 2)` by (irule REAL_POW_MONO >> simp[]) >>
  pop_assum mp_tac >> qpat_x_assum `_ = SUC _` SUBST1_TAC >> rewrite_tac[pow] >> strip_tac >>
  qabbrev_tac `A = 2 pow (UINT_MAX (:'w) - 3)` >> qabbrev_tac `P = 2 pow dimindex (:'t)` >> qabbrev_tac `E = 2 pow e` >>
  qabbrev_tac `u = ulp (:'t # 'w)` >> `0 < E` by simp[Abbr `E`] >>
  `Y * E <= Y * (2 * A)` by (irule REAL_LE_LMUL_IMP >> simp[]) >>
  `Y * (2 * A) < (2 * P - 1 / 2) * (2 * A)` by (irule REAL_LT_RMUL_IMP >> simp[Abbr `A`]) >>
  `Y * E < (4 * P - 1) * A` by (`(2 * P - 1 / 2) * (2 * A) = (4 * P - 1) * A` by REAL_ARITH_TAC >> metis_tac[REAL_LET_TRANS]) >>
  `A * (4 * P - 1) = (4 * P - 1) * A` by simp[REAL_MUL_COMM] >> pop_assum SUBST1_TAC >> first_assum ACCEPT_TAC
QED
Theorem round_normal:
  ^rset /\ M <> 2 ** (dimindex (:'t) + 1) /\ ~(M < 2 ** dimindex (:'t)) /\ e + 1 < UINT_MAX (:'w) ==>
  round roundTiesToEven x = (<| Sign := s; Exponent := n2w (e + 1); Significand := n2w M |> : ('t, 'w) float)
Proof
  (intro >> drule_all rset_abs >> strip_tac >> drule dim_bounds >> strip_tac) >>
    (`2 ** (dimindex (:'t) + 1) = 2 * 2 ** dimindex (:'t)` by simp[EXP_ADD]) >>
    (qabbrev_tac `P = 2 ** dimindex (:'t)` >> `P <= M /\ M < 2 * P` by (fs[] >> decide_tac)) >>
    (irule round_char) >>
    (`(&P : real) = 2 pow dimindex (:'t)` by simp[Abbr `P`, REAL_OF_NUM_POW] >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def])) >>
    (`ODD (2 * P - 1)` by (`2 * P - 1 = SUC (2 * (P - 1))` by nat_tac >> pop_assum SUBST1_TAC >> rewrite_tac[ODD_DOUBLE]) >>
  `Y < 2 * &P - 1 / 2` by (qpat_x_assum `Y < _ \/ _` strip_assume_tac
     >- (`M + 1 <= 2 * P` by nat_tac >> `&(M + 1) <= (&(2 * P) : real)` by simp[] >> lin_tac)
     >> `M <> 2 * P - 1` by (strip_tac >> metis_tac[arithmeticTheory.ODD_EVEN]) >>
     `M + 2 <= 2 * P` by nat_tac >> `&(M + 2) <= (&(2 * P) : real)` by simp[] >> lin_tac)) >>
    (conj_tac >- (asm_rewrite_tac[] >> irule below_threshold >> simp[] >> metis_tac[])) >>
    (`1 <= q` by decide_tac >> `1 <= Y` by (`&1 <= &q : real` by simp[] >> lin_tac) >>
       `ulp (:'t # 'w) <= 2 pow e * ulp (:'t # 'w)` by (`1 * ulp (:'t # 'w) <= 2 pow e * ulp (:'t # 'w)` by (irule REAL_LE_RMUL_IMP >> simp[pow_e_ge1]) >> fs[])) >>
    (conj_tac >- (asm_rewrite_tac[] >> `1 * (2 pow e * ulp (:'t # 'w)) <= Y * (2 pow e * ulp (:'t # 'w))` by (irule REAL_LE_RMUL_IMP >> simp[REAL_LT_IMP_LE]) >>
   `0 < ulp (:'t # 'w)` by simp[] >> lin_tac)) >>
    (qexistsl_tac [`M`, `2 pow e * ulp (:'t # 'w)`, `Y`] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac[]) >>
    (`dimword (:'t) = P` by (rewrite_tac[dimword_def] >> first_assum ACCEPT_TAC) >> pop_assum SUBST1_TAC >> rpt conj_tac)
  >| [(`M MOD P = M - P` by (`M = 1 * P + (M - P)` by nat_tac >> pop_assum (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >> irule MOD_MULT >> nat_tac)) >>
    (`(n2w M : 't word) = n2w (M - P)` by (rewrite_tac[n2w_11, dimword_def] >> qpat_x_assum `2 ** dimindex _ = P` (fn th => rewrite_tac[th]) >>
         `(M - P) MOD P = M - P` by (irule LESS_MOD >> nat_tac) >> asm_rewrite_tac[])) >>
    (`(n2w (e + 1) : 'w word) <> UINT_MAXw` by (rewrite_tac[word_T_def, n2w_11] >> `e + 1 < dimword (:'w)` by nat_tac >> simp[LESS_MOD] >> nat_tac)) >>
    (`float_to_real (<| Sign := s; Exponent := n2w (e + 1); Significand := n2w (M - P) |> : ('t, 'w) float) =
         -1 pow w2n s * (&(if e + 1 = 0 then M - P else 2 ** dimindex (:'t) + (M - P)) * 2 pow (e + 1 - 1) * ulp (:'t # 'w))` by
         (irule real_of_float >> qpat_x_assum `2 ** dimindex _ = P` (fn th => rewrite_tac[th]) >> nat_tac)) >>
    (`(n2w (e + 1) : 'w word) <> -1w` by (rewrite_tac[WORD_NEG_1] >> first_assum ACCEPT_TAC)) >>
    (qpat_x_assum `n2w M = _` SUBST1_TAC >> qpat_x_assum `n2w (e + 1) <> -1w` (fn th => simp_tac (srw_ss()) [float_value_def, th])) >>
    (qpat_x_assum `float_to_real _ = _` SUBST1_TAC >> `e + 1 <> 0 /\ P + (M - P) = M /\ e + 1 - 1 = e` by nat_tac >>
        qpat_x_assum `2 ** dimindex _ = P` (fn th => rewrite_tac[th]) >> pop_assum (fn th => rewrite_tac[th])) >>
    (rewrite_tac[ASSUME ``e + 1 <> 0``]) >>
    (qpat_x_assum `P + (M - P) = M` SUBST1_TAC >> mul_ac2),
   mul_ac2,
   (`ULP (n2w (e + 1) : 'w word, (:'t)) = 2 pow (e + 1 - 1) * ulp (:'t # 'w)` by (irule ULP_eq >> nat_tac) >>
       pop_assum SUBST1_TAC >> `e + 1 - 1 = e` by nat_tac >> pop_assum SUBST1_TAC >> mul_ac2),
   (strip_tac >> `e + 1 < dimword (:'w)` by nat_tac) >>
    (`(e + 1) MOD dimword (:'w) = e + 1` by (irule LESS_MOD >> first_assum ACCEPT_TAC)) >>
    (`0 < e` by (qpat_x_assum `(e + 1) MOD _ <> 1` mp_tac >> pop_assum SUBST1_TAC >> decide_tac)) >>
    (`P <= q` by metis_tac[]) >>
    (`M MOD P = M - P` by (`M = 1 * P + (M - P)` by nat_tac >> pop_assum (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >> irule MOD_MULT >> nat_tac) >> `M - P = 0` by metis_tac[]) >>
    (`M = P` by nat_tac) >>
    (`M = q` by nat_tac) >>
    (metis_tac[]),
   (strip_tac >> metis_tac[arithmeticTheory.ODD_EVEN]),
   (simp[REAL_LT_MUL])]
QED
Theorem round_carry:
  ^rset /\ M = 2 ** (dimindex (:'t) + 1) /\ e + 2 < UINT_MAX (:'w) ==>
  round roundTiesToEven x = (<| Sign := s; Exponent := n2w (e + 2); Significand := 0w |> : ('t, 'w) float)
Proof
  ((intro >> drule_all rset_abs >> strip_tac >> drule dim_bounds >> strip_tac)) >>
    ((`2 ** (dimindex (:'t) + 1) = 2 * 2 ** dimindex (:'t)` by simp[EXP_ADD])) >>
    ((qabbrev_tac `P = 2 ** dimindex (:'t)` >> `M = q + 1 /\ q = 2 * P - 1` by (fs[] >> decide_tac))) >>
    ((`(&P : real) = 2 pow dimindex (:'t)` by simp[Abbr `P`, REAL_OF_NUM_POW] >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]))) >>
    ((irule round_char0)) >>
    ((`e + 2 < dimword (:'w)` by nat_tac >> conj_tac >- (simp_tac (srw_ss()) [] >> rewrite_tac[n2w_11] >> `1 < dimword (:'w)` by nat_tac >> simp[LESS_MOD] >> nat_tac))) >>
    ((conj_tac >- simp_tac (srw_ss()) [])) >>
    ((`Y * (2 pow e * ulp (:'t # 'w)) = Y / 2 * (2 pow (e + 1) * ulp (:'t # 'w))` by (rewrite_tac[GSYM ADD1, pow] >> simp[real_div] >> mul_ac2 >> `inv 2 * 2 = 1r` by simp[REAL_MUL_LINV] >> metis_tac[REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_COMM]))) >>
    ((conj_tac >- (asm_rewrite_tac[] >> irule below_threshold >> rpt conj_tac >> TRY nat_tac >> TRY (simp[REAL_LE_DIV] >> NO_TAC) >>
   `Y < 2 * &P` by (`q + 1 = 2 * P` by nat_tac >> `&q + 1 = (&(2 * P) : real)` by (pop_assum (SUBST1_TAC o SYM) >> simp[REAL_ADD]) >> lin_tac) >>
   simp[REAL_LT_LDIV_EQ] >> `2 <= (&P : real)` by simp[] >> lin_tac))) >>
    ((`1 <= q` by nat_tac >> `1 <= Y` by (`&1 <= &q : real` by simp[] >> lin_tac) >>
       conj_tac >- (asm_rewrite_tac[] >> `1 * (2 pow e * ulp (:'t # 'w)) <= Y * (2 pow e * ulp (:'t # 'w))` by (irule REAL_LE_RMUL_IMP >> simp[REAL_LT_IMP_LE]) >>
         `ulp (:'t # 'w) <= 2 pow e * ulp (:'t # 'w)` by (`1 * ulp (:'t # 'w) <= 2 pow e * ulp (:'t # 'w)` by (irule REAL_LE_RMUL_IMP >> simp[pow_e_ge1]) >> fs[]) >>
         `0 < ulp (:'t # 'w)` by simp[] >> lin_tac))) >>
    ((qexistsl_tac [`M`, `2 pow e * ulp (:'t # 'w)`, `Y`] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >> rpt conj_tac))
  >| [((`(n2w (e + 2) : 'w word) <> -1w` by (rewrite_tac[WORD_NEG_1, word_T_def, n2w_11] >> simp[LESS_MOD] >> nat_tac))) >>
    ((`float_to_real (<| Sign := s; Exponent := n2w (e + 2); Significand := n2w 0 |> : ('t, 'w) float) =
         -1 pow w2n s * (&(if e + 2 = 0 then 0 else 2 ** dimindex (:'t) + 0) * 2 pow (e + 2 - 1) * ulp (:'t # 'w))` by
         (irule real_of_float >> simp[]))) >>
    ((pop_assum mp_tac >> qpat_x_assum `n2w (e + 2) <> -1w` (fn th => simp_tac (srw_ss()) [float_value_def, th]) >> disch_then SUBST1_TAC)) >>
    ((`e + 2 - 1 = SUC e /\ 2 * P - 1 + 1 = 2 * P` by nat_tac >> asm_rewrite_tac[pow, GSYM REAL_MUL] >> mul_ac2)),
     ((qpat_x_assum `Y * _ = Y / 2 * _` (fn th => rewrite_tac[GSYM th]) >> mul_ac2)),
     ((`ULP (n2w (e + 2) : 'w word, (:'t)) = 2 pow (e + 2 - 1) * ulp (:'t # 'w)` by (irule ULP_eq >> nat_tac) >>
       pop_assum SUBST1_TAC >> `e + 2 - 1 = SUC e` by nat_tac >> pop_assum SUBST1_TAC >> rewrite_tac[pow] >> mul_ac2)),
     ((`2 * P - 1 + 1 = q + 1` by nat_tac >> pop_assum SUBST1_TAC >> lin_tac)),
     ((simp[REAL_LT_MUL]))]
QED
Theorem round_subnormal:
  ^rset /\ M < 2 ** dimindex (:'t) /\ M <> 0 ==>
  round roundTiesToEven x = (<| Sign := s; Exponent := n2w 0; Significand := n2w M |> : ('t, 'w) float)
Proof
  ((intro >> drule_all rset_abs >> strip_tac >> drule dim_bounds >> strip_tac)) >>
    ((qabbrev_tac `P = 2 ** dimindex (:'t)` >> `(&P : real) = 2 pow dimindex (:'t)` by simp[Abbr `P`, REAL_OF_NUM_POW] >>
  qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]))) >>
    ((`e = 0` by (CCONTR_TAC >> `0 < e` by nat_tac >> `P <= q` by metis_tac[] >> nat_tac) >> pop_assum SUBST_ALL_TAC >>
       qpat_x_assum `0 < 0 ==> _` kall_tac >> `2 pow 0 * ulp (:'t # 'w) = ulp (:'t # 'w)` by simp[] >> pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> rewrite_tac[th]))) >>
    ((`1 < 2 * Y` by (Cases_on `q = 0`
   >- (`M = 1` by nat_tac >> `M = q + 1` by nat_tac >> `&q + 1 / 2 <= Y` by metis_tac[] >> Cases_on `Y = 1 / 2`
       >- (`2 * abs (&M - Y) = 1` by (qpat_x_assum `M = 1` SUBST1_TAC >> qpat_x_assum `Y = _` SUBST1_TAC >> rewrite_tac[realaxTheory.real_abs] >> COND_CASES_TAC >> lin_tac) >>
           `EVEN M` by metis_tac[] >> `EVEN 1` by metis_tac[] >> pop_assum mp_tac >> EVAL_TAC)
       >> `1 / 2 <= Y` by (qpat_x_assum `&q + _ <= Y` mp_tac >> qpat_x_assum `q = 0` SUBST1_TAC >> simp[]) >>
       `1 / 2 < Y` by metis_tac[REAL_LT_LE] >> lin_tac)
   >> `1 <= q` by nat_tac >> `&1 <= &q : real` by simp[] >> lin_tac))) >>
    ((irule round_char)) >>
    ((conj_tac >- (asm_rewrite_tac[] >> `Y * ulp (:'t # 'w) = Y * (2 pow 0 * ulp (:'t # 'w))` by simp[] >> pop_assum SUBST1_TAC >>
   irule below_threshold >> qpat_x_assum `&P = _` (fn th => rewrite_tac[GSYM th]) >> rpt conj_tac >> TRY nat_tac >> TRY (first_assum ACCEPT_TAC) >>
   `q + 1 <= P` by nat_tac >> `&(q + 1) <= (&P : real)` by simp[] >> `2 <= (&P : real)` by simp[] >> lin_tac))) >>
    ((conj_tac >- (asm_rewrite_tac[] >> `0 < ulp (:'t # 'w)` by simp[] >> `1 * ulp (:'t # 'w) < (2 * Y) * ulp (:'t # 'w)` by simp[REAL_LT_RMUL] >>
   pop_assum mp_tac >> rewrite_tac[REAL_MUL_LID, REAL_MUL_ASSOC]))) >>
    ((qexistsl_tac [`M`, `ulp (:'t # 'w)`, `Y`] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac[] >> rpt conj_tac))
  >| [((`(0w : 'w word) <> -1w` by (rewrite_tac[WORD_NEG_1, word_T_def] >> `0 < UINT_MAX (:'w)` by nat_tac >> simp[n2w_11, LESS_MOD] >> nat_tac))) >>
    ((mp_tac (Q.INST [`be` |-> `0`, `f` |-> `M`] (SPEC_ALL real_of_float)) >> impl_tac >- (qpat_x_assum `2 ** dimindex _ = P` (fn th => rewrite_tac[th]) >> nat_tac))) >>
    ((qpat_x_assum `0w <> -1w` (fn th => simp_tac (srw_ss()) [float_value_def, th]) >> disch_then SUBST1_TAC >> mul_ac2)),
     (mul_ac2),
     ((simp[ulp_def])),
     ((`dimword (:'t) = P` by (rewrite_tac[dimword_def] >> first_assum ACCEPT_TAC) >> pop_assum SUBST1_TAC >>
       `M MOD P = M` by (irule LESS_MOD >> nat_tac) >> pop_assum SUBST1_TAC >> disch_tac >> `F` suffices_by simp[] >> nat_tac)),
     ((strip_tac >> metis_tac[arithmeticTheory.ODD_EVEN]))]
QED
Theorem above_threshold:
  2 <= dimindex (:'w) /\ UINT_MAX (:'w) <= e + 2 /\ 4 * 2 pow dimindex (:'t) - 1 <= 2 * Y ==>
  threshold (:'t # 'w) <= Y * (2 pow e * ulp (:'t # 'w))
Proof
  ((strip_tac >> drule dim_bounds >> strip_tac >> simp[threshold_eq] >> `0 < ulp (:'t # 'w)` by simp[])) >>
    ((`UINT_MAX (:'w) - 2 = SUC (UINT_MAX (:'w) - 3)` by nat_tac >>
  `2 pow (UINT_MAX (:'w) - 2) <= 2 pow e` by (irule REAL_POW_MONO >> simp[] >> nat_tac) >>
  pop_assum mp_tac >> qpat_x_assum `_ = SUC _` SUBST1_TAC >> rewrite_tac[pow] >> strip_tac)) >>
    ((qabbrev_tac `A = 2 pow (UINT_MAX (:'w) - 3)` >> qabbrev_tac `P = 2 pow dimindex (:'t)` >> qabbrev_tac `E = 2 pow e` >>
  `0 < A /\ 0 < E /\ 2 <= P` by (simp[Abbr `A`, Abbr `E`, Abbr `P`] >> `(2:num) <= 2 ** dimindex (:'t)` by simp[] >> fs[REAL_OF_NUM_POW]))) >>
    (`0 <= Y` by lin_tac >> `Y * (2 * A) <= Y * E` by (irule REAL_LE_LMUL_IMP >> conj_tac >> first_assum ACCEPT_TAC) >>
     `(4 * P - 1) * A <= (2 * Y) * A` by (irule REAL_LE_RMUL_IMP >> simp[REAL_LT_IMP_LE]) >>
     `A * (4 * P - 1) = (4 * P - 1) * A /\ (2 * Y) * A = Y * (2 * A)` by (conj_tac >> mul_ac) >> metis_tac[REAL_LE_TRANS])
QED
Theorem round_zero:
  ^rset /\ M = 0 ==> 2 * abs x <= ulp (:'t # 'w)
Proof
  ((intro >> drule_all rset_abs >> strip_tac >> drule dim_bounds >> strip_tac)) >>
    ((qabbrev_tac `P = 2 ** dimindex (:'t)` >> `2 <= P` by simp[Abbr `P`] >> qpat_x_assum `Abbrev _` kall_tac)) >>
    ((`q = 0` by nat_tac >> `e = 0` by (CCONTR_TAC >> `0 < e` by nat_tac >> `P <= q` by metis_tac[] >> nat_tac))) >>
    ((`2 * Y <= 1` by (qpat_x_assum `Y < _ \/ _` strip_assume_tac >> qpat_x_assum `M = 0` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >> lin_tac))) >>
    ((qpat_x_assum `abs x = _` SUBST1_TAC >> qpat_x_assum `e = 0` SUBST1_TAC >> rewrite_tac[pow, REAL_MUL_LID] >> `0 < ulp (:'t # 'w)` by simp[] >>
       `(2 * Y) * ulp (:'t # 'w) <= 1 * ulp (:'t # 'w)` by (irule REAL_LE_RMUL_IMP >> simp[REAL_LT_IMP_LE]) >> pop_assum mp_tac >> rewrite_tac[REAL_MUL_ASSOC, REAL_MUL_LID]))
QED
Theorem round_overflow:
  ^rset /\ UINT_MAX (:'w) <= (if M = 2 ** (dimindex (:'t) + 1) then e + 2 else if M < 2 ** dimindex (:'t) then 0 else e + 1) ==>
  threshold (:'t # 'w) <= abs x
Proof
  (intro >> drule_all rset_abs >> strip_tac >> drule dim_bounds >> strip_tac) >>
  (`2 ** (dimindex (:'t) + 1) = 2 * 2 ** dimindex (:'t)` by simp[EXP_ADD] >> pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
       qabbrev_tac `P = 2 ** dimindex (:'t)` >> `(&P : real) = 2 pow dimindex (:'t)` by simp[Abbr `P`, REAL_OF_NUM_POW] >>
       qpat_x_assum `Abbrev _` (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >> qpat_x_assum `abs x = _` SUBST1_TAC) >>
  (Cases_on `M = 2 * P`)
  >- (`UINT_MAX (:'w) <= e + 2` by (qpat_x_assum `UINT_MAX _ <= _` mp_tac >> qpat_x_assum `M = 2 * P` (fn th => rewrite_tac[th]) >> simp[]) >>
        `M = q + 1 /\ q + 1 = 2 * P` by nat_tac >> `&q + 1 / 2 <= Y` by metis_tac[] >> `&(q + 1) = (&(2 * P) : real)` by asm_rewrite_tac[] >>
        irule above_threshold >> qpat_x_assum `&P = _` (fn th => rewrite_tac[GSYM th]) >> asm_rewrite_tac[] >> lin_tac) >>
  (Cases_on `M < P`)
  >- (`UINT_MAX (:'w) <= 0` by (qpat_x_assum `UINT_MAX _ <= _` mp_tac >> asm_simp_tac std_ss []) >> nat_tac)
  >> (`UINT_MAX (:'w) <= e + 1` by (qpat_x_assum `UINT_MAX _ <= _` mp_tac >> asm_simp_tac std_ss []) >> `0 < e` by nat_tac >>
        `P <= q` by (qpat_x_assum `0 < e ==> _` irule >> nat_tac) >> `(&P : real) <= &q` by simp[] >>
        `Y * (2 pow e * ulp (:'t # 'w)) = (2 * Y) * (2 pow (e - 1) * ulp (:'t # 'w))` by
          (`e = SUC (e - 1)` by nat_tac >> pop_assum (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >> rewrite_tac[pow] >> mul_ac) >>
        pop_assum SUBST1_TAC >> irule above_threshold >> qpat_x_assum `&P = _` (fn th => rewrite_tac[GSYM th]) >> rpt conj_tac >> TRY nat_tac >> lin_tac)
QED
Theorem rnd_alt:
  d = y + &LOG 2 j - &dimindex (:'t) /\ e = (if 0 < d then Num d else 0) /\ sh = Num (&e - y) /\
  q = j DIV 2 ** sh /\ r = j MOD 2 ** sh /\
  M = q + (if 2 ** (sh - 1) < r \/ (r = 2 ** (sh - 1) /\ ODD q) then 1 else 0) /\
  be = (if M = 2 ** (dimindex (:'t) + 1) then e + 2 else if M < 2 ** dimindex (:'t) then 0 else e + 1) ==>
  (rnd s j y : ('t, 'w) float) =
    if UINT_MAX (:'w) <= be then <| Sign := s; Exponent := UINT_MAXw; Significand := 0w |>
    else <| Sign := s; Exponent := n2w be; Significand := n2w (if M = 2 ** (dimindex (:'t) + 1) then 0 else M) |>
Proof
  strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> simp_tac std_ss [rnd_def, LET_THM]
QED
Theorem div3_cancel:
  ul <> 0 /\ p <> 0 /\ c <> 0 ==> (a:real) / ul / p / c * (c * p * ul) = a
Proof
  strip_tac >> simp[real_div] >> `inv ul * ul = 1 /\ inv p * p = 1 /\ inv c * c = 1` by simp[REAL_MUL_LINV] >> mul_ac2 >>
  metis_tac[REAL_MUL_ASSOC, REAL_MUL_RID, REAL_MUL_COMM]
QED
val fin_tac = rewrite_tac[float_round_def, LET_THM] >> BETA_TAC >> qpat_x_assum `round _ _ = _` SUBST1_TAC >>
  qpat_x_assum `~float_is_zero _` (fn th => rewrite_tac[th]);
val sig_tac = qpat_assum `be = _` SUBST1_TAC;

(* The rounding theorem: a non-zero x that j describes at y, j having at least t + 3 bits, rounds to rnd's float. *)
Theorem float_round_rnd:
  2 ** (dimindex (:'t) + 2) <= j /\ jam j y (abs x / ulp (:'t # 'w)) /\ x <> 0 /\
  s = (if x < 0 then 1w else 0w) /\ 2 <= dimindex (:'w) ==>
  float_round roundTiesToEven toneg x =
    if float_is_zero (rnd s j y : ('t, 'w) float) then (if toneg then float_minus_zero (:'t # 'w) else float_plus_zero (:'t # 'w))
    else rnd s j y
Proof
  ((strip_tac >> qabbrev_tac `d = y + &LOG 2 j - &dimindex (:'t)` >> qabbrev_tac `e = if 0 < d then Num d else 0` >>
  qabbrev_tac `sh = Num (&e - y)` >> qabbrev_tac `q = j DIV 2 ** sh` >> qabbrev_tac `r = j MOD 2 ** sh` >>
  qabbrev_tac `M = q + (if 2 ** (sh - 1) < r \/ (r = 2 ** (sh - 1) /\ ODD q) then 1 else 0)` >>
  qabbrev_tac `be = if M = 2 ** (dimindex (:'t) + 1) then e + 2 else if M < 2 ** dimindex (:'t) then 0 else e + 1`)) >>
    ((`(rnd s j y : ('t, 'w) float) =
    if UINT_MAX (:'w) <= be then <| Sign := s; Exponent := UINT_MAXw; Significand := 0w |>
    else <| Sign := s; Exponent := n2w be; Significand := n2w (if M = 2 ** (dimindex (:'t) + 1) then 0 else M) |>` by
    (irule rnd_alt >> fs[markerTheory.Abbrev_def]) >> pop_assum SUBST1_TAC)) >>
    ((`&sh = &e - y /\ 2 <= sh /\ q < 2 ** (dimindex (:'t) + 1) /\ (0 < e ==> 2 ** dimindex (:'t) <= q /\ &e = d)` by
    (simp[Abbr `q`] >> irule rnd_norm >> simp[Abbr `d`, Abbr `e`, Abbr `sh`]))) >>
    ((`0 < ulp (:'t # 'w)` by simp[])) >>
    ((`0 < pw y` by simp[pw_pos])) >>
    ((`(0 : real) < &(2 ** sh)` by simp[])) >>
    ((`jamz j (abs x / ulp (:'t # 'w) / pw y)` by metis_tac[jam_jamz])) >>
    ((`yc q r (2 ** (sh - 1)) (abs x / ulp (:'t # 'w) / pw y / &(2 ** sh))` by (irule yc_of_jamz >> conj_tac >- first_assum ACCEPT_TAC >>
          qexists_tac `j` >> asm_simp_tac std_ss [Abbr `q`, Abbr `r`]))) >>
    ((qabbrev_tac `Y = abs x / ulp (:'t # 'w) / pw y / &(2 ** sh)`)) >>
    ((mp_tac (Q.INST [`H` |-> `2 ** (sh - 1)`] (SPEC_ALL yc_decide)) >> impl_tac >- asm_simp_tac std_ss [Abbr `M`] >>
        disch_then (MAP_EVERY assume_tac o CONJUNCTS))) >>
    ((`2 pow e = &(2 ** sh) * pw y` by (rewrite_tac[GSYM REAL_OF_NUM_POW, GSYM pw_num, GSYM pw_add] >> `&sh + y = &e` by intLib.ARITH_TAC >> simp[pw_num]) >>
  `abs x = Y * (2 pow e * ulp (:'t # 'w))` by (pop_assum SUBST1_TAC >> qunabbrev_tac `Y` >> irule (GSYM div3_cancel) >> simp[REAL_POS_NZ]))) >>
    ((`0 <= Y` by (qunabbrev_tac `Y` >> simp[REAL_LE_DIV, REAL_LT_IMP_LE]) >>
  `x = -1 pow w2n s * (Y * (2 pow e * ulp (:'t # 'w)))` by (qpat_x_assum `abs x = _` (SUBST1_TAC o SYM) >> qpat_x_assum `s = _` SUBST1_TAC >>
     Cases_on `x < 0` >> asm_simp_tac (srw_ss()) [realaxTheory.real_abs] >> TRY (`~(0 <= x)` by lin_tac >> simp[] >> NO_TAC) >> `0 <= x` by lin_tac >> simp[]))) >>
    (((Q.SUBGOAL_THEN `M = q \/ M = q + 1` assume_tac >- rw[Abbr `M`]) >> `0 < e ==> 2 ** dimindex (:'t) <= q` by metis_tac[])) >>
    ((Cases_on `UINT_MAX (:'w) <= be`))
  >- (((qpat_assum `UINT_MAX _ <= be` (fn th => rewrite_tac[th]) >> drule dim_bounds >> strip_tac >>
   `(UINT_MAXw : 'w word) <> 0w` by (rewrite_tac[word_T_def] >> `0 < UINT_MAX (:'w)` by nat_tac >> simp[n2w_11, LESS_MOD] >> nat_tac) >>
   `~float_is_zero (<| Sign := s; Exponent := UINT_MAXw; Significand := 0w |> : ('t, 'w) float)` by (rewrite_tac[float_is_zero] >> simp[]) >>
   pop_assum (fn th => rewrite_tac[th] >> assume_tac th))) >>
    ((mp_tac (SPEC_ALL round_overflow) >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qpat_x_assum `UINT_MAX _ <= be` mp_tac >> simp[Abbr `be`]) >> strip_tac)) >>
    ((`round roundTiesToEven x = (<| Sign := s; Exponent := UINT_MAXw; Significand := 0w |> : ('t, 'w) float)` by
   (qpat_x_assum `s = _` SUBST1_TAC >> Cases_on `x < 0`
    >- (qpat_assum `x < 0` (fn th => rewrite_tac[th]) >>
        `abs x = -x` by (rewrite_tac[realaxTheory.real_abs] >> `~(0 <= x)` by lin_tac >> pop_assum (fn th => rewrite_tac[th])) >>
        `x <= -threshold (:'t # 'w)` by (qpat_x_assum `threshold _ <= abs x` mp_tac >> pop_assum SUBST1_TAC >> strip_tac >> lin_tac) >>
        drule round_roundTiesToEven_minus_infinity >> simp[float_minus_infinity_def, float_negate_def, float_plus_infinity_def])
    >> qpat_assum `~(x < 0)` (fn th => rewrite_tac[th]) >>
    `abs x = x` by (rewrite_tac[realaxTheory.real_abs] >> `0 <= x` by lin_tac >> pop_assum (fn th => rewrite_tac[th])) >>
    `threshold (:'t # 'w) <= x` by (qpat_x_assum `threshold _ <= abs x` mp_tac >> pop_assum SUBST1_TAC >> simp[]) >>
    drule round_roundTiesToEven_plus_infinity >> simp[float_plus_infinity_def]))) >>
    ((rewrite_tac[float_round_def, LET_THM] >> BETA_TAC >> qpat_x_assum `round _ _ = _` SUBST1_TAC >>
        qpat_x_assum `~float_is_zero _` (fn th => rewrite_tac[th]))))
  >> ((qpat_assum `~(UINT_MAX _ <= be)` (fn th => rewrite_tac[th]) >> drule dim_bounds >> strip_tac >> `be < UINT_MAX (:'w)` by nat_tac >> Cases_on `M = 0`))
  >- (((`be = 0` by (qunabbrev_tac `be` >> `0 < 2 ** dimindex (:'t) /\ 0 < 2 ** (dimindex (:'t) + 1)` by simp[] >>
           qpat_assum `M = 0` SUBST1_TAC >> asm_simp_tac std_ss []) >>
        `(if M = 2 ** (dimindex (:'t) + 1) then 0 else M) = 0` by (qpat_assum `M = 0` SUBST1_TAC >> simp[]) >>
        pop_assum SUBST1_TAC >> pop_assum SUBST1_TAC >>
        `float_is_zero (<| Sign := s; Exponent := n2w 0; Significand := n2w 0 |> : ('t, 'w) float)` by simp[float_is_zero] >>
        pop_assum (fn th => rewrite_tac[th]))) >>
    ((mp_tac (SPEC_ALL round_zero) >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >> strip_tac)) >>
    ((drule round_roundTiesToEven_is_zero >> strip_tac >> rewrite_tac[float_round_def, LET_THM] >> BETA_TAC >> asm_rewrite_tac[zero_properties])))
  >> ((Cases_on `M = 2 ** (dimindex (:'t) + 1)`))
  >- (((`be = e + 2` by (qunabbrev_tac `be` >> qpat_assum `M = _` (fn th => rewrite_tac[th])))) >>
    ((`(if M = 2 ** (dimindex (:'t) + 1) then 0 else M) = 0` by (qpat_assum `M = _` (fn th => rewrite_tac[th])) >> pop_assum SUBST1_TAC >> sig_tac)) >>
    ((`round roundTiesToEven x = (<| Sign := s; Exponent := n2w (e + 2); Significand := 0w |> : ('t, 'w) float)` by
          (mp_tac (SPEC_ALL round_carry) >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> nat_tac) >> simp[]))) >>
    ((`~float_is_zero (<| Sign := s; Exponent := n2w (e + 2); Significand := n2w 0 |> : ('t, 'w) float)` by
          (rewrite_tac[float_is_zero] >> simp_tac (srw_ss()) [] >> `e + 2 < dimword (:'w)` by nat_tac >> simp[LESS_MOD]))) >>
    (fin_tac))
  >> ((`(if M = 2 ** (dimindex (:'t) + 1) then 0 else M) = M` by (qpat_assum `~(M = _)` (fn th => rewrite_tac[th])) >> pop_assum SUBST1_TAC >>
        Cases_on `M < 2 ** dimindex (:'t)`))
  >- ((`be = 0` by (qunabbrev_tac `be` >> qpat_assum `~(M = _)` (fn th => rewrite_tac[th]) >> qpat_assum `M < _` (fn th => rewrite_tac[th])) >> sig_tac >>
        `round roundTiesToEven x = (<| Sign := s; Exponent := n2w 0; Significand := n2w M |> : ('t, 'w) float)` by
          (mp_tac (SPEC_ALL round_subnormal) >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC)) >> simp[]) >>
        `~float_is_zero (<| Sign := s; Exponent := n2w 0; Significand := n2w M |> : ('t, 'w) float)` by
          (rewrite_tac[float_is_zero] >> simp_tac (srw_ss()) [dimword_def] >> `M MOD 2 ** dimindex (:'t) = M` by (irule LESS_MOD >> first_assum ACCEPT_TAC) >> simp[]) >> fin_tac))
  >> ((`be = e + 1` by (qunabbrev_tac `be` >> qpat_assum `~(M = _)` (fn th => rewrite_tac[th]) >> qpat_assum `~(M < _)` (fn th => rewrite_tac[th])) >> sig_tac >>
        `round roundTiesToEven x = (<| Sign := s; Exponent := n2w (e + 1); Significand := n2w M |> : ('t, 'w) float)` by
          (mp_tac (SPEC_ALL round_normal) >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> nat_tac) >> simp[]) >>
        `~float_is_zero (<| Sign := s; Exponent := n2w (e + 1); Significand := n2w M |> : ('t, 'w) float)` by
          (rewrite_tac[float_is_zero] >> simp_tac (srw_ss()) [] >> `e + 1 < dimword (:'w)` by nat_tac >> simp[LESS_MOD]) >> fin_tac))
QED
