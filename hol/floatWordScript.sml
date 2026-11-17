(* Word-level mirrors of float.pnk's functions, each defined exactly as the Pancake code computes it, and proved against the IEEE
   operations they implement. rnd_w, float.pnk's rounding, is rnd of floatRound packed as the format's bits. *)
Theory floatWord
Ancestors
  floatRound floatSpec machine_ieee binary_ieee real integer words logroot arithmetic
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

(* top in float.pnk: the index of the highest set bit, by binary search. *)
Definition top_w_def:
  top_w (x : word64) : word64 =
    let n1 = (if x >>> 32 <> 0w then 32w else 0w) in let v1 = (if x >>> 32 <> 0w then x >>> 32 else x) in
    let n2 = (if v1 >>> 16 <> 0w then n1 + 16w else n1) in let v2 = (if v1 >>> 16 <> 0w then v1 >>> 16 else v1) in
    let n3 = (if v2 >>> 8 <> 0w then n2 + 8w else n2) in let v3 = (if v2 >>> 8 <> 0w then v2 >>> 8 else v2) in
    let n4 = (if v3 >>> 4 <> 0w then n3 + 4w else n3) in let v4 = (if v3 >>> 4 <> 0w then v3 >>> 4 else v3) in
    let n5 = (if v4 >>> 2 <> 0w then n4 + 2w else n4) in let v5 = (if v4 >>> 2 <> 0w then v4 >>> 2 else v4) in
    if v5 >>> 1 <> 0w then n5 + 1w else n5
End

(* One stage of the search: with x DIV 2^N = v below 2^(2k), shifting v right by k when that leaves something keeps the equation
   and puts v below 2^k. *)
Theorem top_stage:
  w2n (x : word64) DIV 2 ** N = w2n (v : word64) /\ w2n v < 2 ** (2 * k) /\ v <> 0w /\ 0 < k /\ k < 64 ==>
  w2n x DIV 2 ** (if v >>> k <> 0w then N + k else N) = w2n (if v >>> k <> 0w then v >>> k else v) /\
  w2n (if v >>> k <> 0w then v >>> k else v) < 2 ** k /\ (if v >>> k <> 0w then v >>> k else v) <> 0w
Proof
  strip_tac >> `w2n (v >>> k) = w2n v DIV 2 ** k` by simp[w2n_lsr] >>
  `(v >>> k <> 0w) <=> 2 ** k <= w2n v` by (`(v >>> k = 0w) <=> (w2n (v >>> k) = 0)` by simp[] >> pop_assum SUBST1_TAC >>
     asm_rewrite_tac[] >> simp[DIV_EQ_0, NOT_LESS]) >>
  pop_assum SUBST1_TAC >> Cases_on `2 ** k <= w2n v` >> asm_rewrite_tac[]
  >- (rpt conj_tac
      >- (simp[EXP_ADD, GSYM DIV_DIV_DIV_MULT])
      >- (simp[DIV_LT_X] >> `2 ** (2 * k) = 2 ** k * 2 ** k` by simp[GSYM EXP_ADD] >> fs[])
      >> `w2n v DIV 2 ** k <> 0` by simp[DIV_EQ_0] >> strip_tac >> fs[])
  >> fs[NOT_LESS_EQUAL]
QED

Definition stg_def:
  stg k (n : word64, v : word64) = (if v >>> k <> 0w then n + n2w k else n, if v >>> k <> 0w then v >>> k else v)
End

Theorem top_w_stg:
  top_w x = FST (stg 1 (stg 2 (stg 4 (stg 8 (stg 16 (stg 32 (0w, x)))))))
Proof
  simp_tac std_ss [top_w_def, stg_def, LET_THM] >> rw[]
QED

Theorem stg_inv:
  w2n (x : word64) DIV 2 ** w2n n = w2n v /\ w2n v < 2 ** (2 * k) /\ v <> 0w /\ 0 < k /\ w2n n + 2 * k <= 64 ==>
  (\(n', v'). w2n x DIV 2 ** w2n n' = w2n v' /\ w2n v' < 2 ** k /\ v' <> 0w /\ w2n n' + k <= 64) (stg k (n, v))
Proof
  strip_tac >> `k < 64` by decide_tac >> drule_all top_stage >> simp[stg_def] >> strip_tac >>
  Cases_on `v >>> k <> 0w` >> fs[] >>
  `w2n (n + n2w k) = w2n n + k` by (Cases_on `n` >> fs[word_add_n2w]) >> fs[]
QED

Theorem top_w_div:
  x <> 0w ==> w2n x DIV 2 ** w2n (top_w x) = 1
Proof
  strip_tac >> rewrite_tac[top_w_stg] >>
  `(\(n', v'). w2n x DIV 2 ** w2n n' = w2n v' /\ w2n v' < 2 ** 32 /\ v' <> 0w /\ w2n n' + 32 <= 64) (stg 32 (0w, x))` by
    (irule stg_inv >> simp[] >> mp_tac (Q.ISPEC `x : word64` w2n_lt) >> simp[]) >>
  Cases_on `stg 32 (0w, x)` >> fs[] >>
  `(\(n', v'). w2n x DIV 2 ** w2n n' = w2n v' /\ w2n v' < 2 ** 16 /\ v' <> 0w /\ w2n n' + 16 <= 64) (stg 16 (q, r))` by (irule stg_inv >> simp[]) >>
  Cases_on `stg 16 (q, r)` >> fs[] >>
  `(\(n', v'). w2n x DIV 2 ** w2n n' = w2n v' /\ w2n v' < 2 ** 8 /\ v' <> 0w /\ w2n n' + 8 <= 64) (stg 8 (q', r'))` by (irule stg_inv >> simp[]) >>
  Cases_on `stg 8 (q', r')` >> fs[] >>
  `(\(n', v'). w2n x DIV 2 ** w2n n' = w2n v' /\ w2n v' < 2 ** 4 /\ v' <> 0w /\ w2n n' + 4 <= 64) (stg 4 (q'', r''))` by (irule stg_inv >> simp[]) >>
  Cases_on `stg 4 (q'', r'')` >> fs[] >>
  `(\(n', v'). w2n x DIV 2 ** w2n n' = w2n v' /\ w2n v' < 2 ** 2 /\ v' <> 0w /\ w2n n' + 2 <= 64) (stg 2 (q''', r'''))` by (irule stg_inv >> simp[]) >>
  Cases_on `stg 2 (q''', r''')` >> fs[] >>
  `(\(n', v'). w2n x DIV 2 ** w2n n' = w2n v' /\ w2n v' < 2 ** 1 /\ v' <> 0w /\ w2n n' + 1 <= 64) (stg 1 (q'''', r''''))` by (irule stg_inv >> simp[]) >>
  Cases_on `stg 1 (q'''', r'''')` >> fs[] >> `w2n r''''' <> 0` by simp[] >> decide_tac
QED

Theorem top_w_log2:
  x <> 0w ==> top_w x = n2w (LOG 2 (w2n x))
Proof
  strip_tac >> drule top_w_div >> qabbrev_tac `n = w2n (top_w x)` >> strip_tac >>
  `0 < 2 ** n` by simp[] >>
  `w2n x = w2n x DIV 2 ** n * 2 ** n + w2n x MOD 2 ** n /\ w2n x MOD 2 ** n < 2 ** n` by metis_tac[DIVISION] >>
  `2 ** n <= w2n x /\ w2n x < 2 ** SUC n` by (qpat_x_assum `w2n x = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     qpat_x_assum `_ DIV _ = 1` (fn th => rewrite_tac[th, EXP]) >> decide_tac) >>
  `LOG 2 (w2n x) = n` by (irule logrootTheory.LOG2_UNIQUE >> conj_tac >> first_assum ACCEPT_TAC) >>
  simp[Abbr `n`]
QED
(* shr_jam in float.pnk. *)
Definition shr_jam_w_def:
  shr_jam_w (v : word64) (d : word64) : word64 =
    if 63w <=+ d then (if v <> 0w then 1w else 0w)
    else if v && ((1w << w2n d) - 1w) <> 0w then (v >>> w2n d) || 1w else v >>> w2n d
End

(* rnd in float.pnk. *)
Definition rnd_w_def:
  rnd_w (s : word64) (j : word64) (yb : word64) (t : word64) (w : word64) : word64 =
    let l = top_w j in
    let e = (if t + 4096w <=+ yb + l then (yb + l) - (t + 4096w) else 0w) in
    let sh = (e + 4096w) - yb in
    let q = (if sh <+ 64w then j >>> w2n sh else 0w) in
    let r = j && ((1w << w2n sh) - 1w) in
    let half = 1w << w2n (sh - 1w) in
    let up = (if sh <+ 64w then (if (r = half /\ q && 1w = 1w) then 1w else if half <+ r then 1w else 0w) else 0w) in
    let mt0 = q + up in
    let be0 = e + 1w in
    let mt = (if mt0 = 1w << w2n (t + 1w) then 1w << w2n t else mt0) in
    let be1 = (if mt0 = 1w << w2n (t + 1w) then be0 + 1w else be0) in
    let be = (if mt <+ 1w << w2n t then 0w else be1) in
    let emax = (1w << w2n w) - 1w in
    if emax <=+ be then (s << w2n (t + w)) || (emax << w2n t)
    else (s << w2n (t + w)) || (be << w2n t) || (mt && ((1w << w2n t) - 1w))
End

Theorem num_sub_int:
  (if 0 < &a - &b : int then Num (&a - &b) else 0) = a - b
Proof
  Cases_on `b <= a`
  >- (`&a - &b = &(a - b) : int` by intLib.ARITH_TAC >> pop_assum SUBST1_TAC >> rw[] >> intLib.ARITH_TAC)
  >> `~(0 < &a - &b : int)` by intLib.ARITH_TAC >> simp[]
QED
Theorem wl_lsr:
  J < 2 ** 64 ==> (n2w J : word64) >>> k = n2w (J DIV 2 ** k)
Proof
  strip_tac >> `w2n ((n2w J : word64) >>> k) = J DIV 2 ** k` by fs[w2n_lsr] >> metis_tac[n2w_w2n]
QED

Theorem wl_pow:
  k < 64 ==> (1w : word64) << k = n2w (2 ** k)
Proof
  simp[WORD_MUL_LSL, word_mul_n2w]
QED

Theorem wl_mask:
  k < 64 /\ J < 2 ** 64 ==> ((n2w J : word64) && ((1w << k) - 1w)) = n2w (J MOD 2 ** k)
Proof
  strip_tac >> simp[wl_pow] >> `0 < 2 ** k /\ 2 ** k < 2 ** 64` by simp[EXP_BASE_LT_MONO] >>
  `(n2w (2 ** k) - 1w : word64) = n2w (2 ** k - 1)` by fs[n2w_sub] >> fs[WORD_AND_EXP_SUB1]
QED

Theorem wl_odd:
  Q < 2 ** 64 ==> (((n2w Q : word64) && 1w) = 1w <=> ODD Q)
Proof
  strip_tac >> `(1w : word64) = n2w (2 ** 1 - 1)` by simp[] >> pop_assum (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
  rewrite_tac[WORD_AND_EXP_SUB1] >> simp[ODD_EVEN, EVEN_MOD2] >> `Q MOD 2 < 2` by simp[] >> `(Q MOD 2 = 0) \/ (Q MOD 2 = 1)` by decide_tac >> fs[]
QED

Theorem wl_monus:
  a < 2 ** 64 /\ b < 2 ** 64 ==> (if (n2w b : word64) <=+ n2w a then n2w a - n2w b else 0w) = n2w (a - b)
Proof
  strip_tac >> fs[word_ls_n2w] >> rw[] >- fs[n2w_sub] >> `a - b = 0` by decide_tac >> simp[]
QED

Theorem wl_sub:
  b <= a /\ a < 2 ** 64 ==> (n2w a : word64) - n2w b = n2w (a - b)
Proof
  strip_tac >> fs[n2w_sub]
QED

Theorem wl_eq:
  a < 2 ** 64 /\ b < 2 ** 64 ==> (((n2w a : word64) = n2w b) <=> a = b)
Proof
  strip_tac >> fs[n2w_11]
QED

Theorem wl_lo:
  a < 2 ** 64 /\ b < 2 ** 64 ==> (((n2w a : word64) <+ n2w b) <=> a < b)
Proof
  strip_tac >> fs[word_lo_n2w]
QED

Theorem wl_mt0[local]:
  J < 2 ** 63 /\ 2 <= SH ==>
  ((if SH < 64 then (n2w J : word64) >>> SH else 0w) +
   (if SH < 64 then (if ((n2w J : word64) && ((1w << SH) - 1w) = 1w << (SH - 1) /\ ((n2w J : word64) >>> SH) && 1w = 1w) then 1w
                     else if (1w : word64) << (SH - 1) <+ (n2w J : word64) && ((1w << SH) - 1w) then 1w else 0w) else 0w)) =
  n2w (J DIV 2 ** SH + (if 2 ** (SH - 1) < J MOD 2 ** SH \/ (J MOD 2 ** SH = 2 ** (SH - 1) /\ ODD (J DIV 2 ** SH)) then 1 else 0))
Proof
  (strip_tac >> `J < 2 ** 64` by nat_tac >> Cases_on `SH < 64`)
  >- ((`SH - 1 < 64 /\ J DIV 2 ** SH < 2 ** 64 /\ J MOD 2 ** SH < 2 ** 64 /\ 2 ** (SH - 1) < 2 ** 64` by
        (rpt conj_tac >> TRY decide_tac
         >- (irule LESS_EQ_LESS_TRANS >> qexists_tac `J` >> simp[DIV_LESS_EQ])
         >- (irule LESS_EQ_LESS_TRANS >> qexists_tac `J` >> simp[MOD_LESS_EQ])
         >> simp[EXP_BASE_LT_MONO])) >>
    (asm_rewrite_tac[] >>
  `(n2w J : word64) && ((1w << SH) - 1w) = n2w (J MOD 2 ** SH)` by (irule wl_mask >> conj_tac >> first_assum ACCEPT_TAC) >>
  `(1w : word64) << (SH - 1) = n2w (2 ** (SH - 1))` by (irule wl_pow >> first_assum ACCEPT_TAC) >>
  `(n2w J : word64) >>> SH = n2w (J DIV 2 ** SH)` by (irule wl_lsr >> first_assum ACCEPT_TAC) >>
  ntac 3 (pop_assum (fn th => rewrite_tac[th])) >>
  `((n2w (J DIV 2 ** SH) : word64) && 1w = 1w) <=> ODD (J DIV 2 ** SH)` by (irule wl_odd >> first_assum ACCEPT_TAC) >>
  pop_assum (fn th => rewrite_tac[th])) >>
    (`((n2w (J MOD 2 ** SH) : word64) = n2w (2 ** (SH - 1))) <=> J MOD 2 ** SH = 2 ** (SH - 1)` by (irule wl_eq >> conj_tac >> first_assum ACCEPT_TAC) >>
       `((n2w (2 ** (SH - 1)) : word64) <+ n2w (J MOD 2 ** SH)) <=> 2 ** (SH - 1) < J MOD 2 ** SH` by (irule wl_lo >> conj_tac >> first_assum ACCEPT_TAC) >>
       ntac 2 (pop_assum (fn th => rewrite_tac[th])) >> rw[word_add_n2w] >> fs[]))
  >> (asm_rewrite_tac[]) >>
    (`2 ** 63 <= 2 ** (SH - 1)` by (irule EXP_BASE_LEQ_MONO_IMP >> rw[] >> nat_tac)) >>
    (`2 ** (SH - 1) <= 2 ** SH` by (irule EXP_BASE_LEQ_MONO_IMP >> rw[])) >>
    (`J < 2 ** (SH - 1)` by metis_tac[LESS_LESS_EQ_TRANS] >> `J < 2 ** SH` by metis_tac[LESS_LESS_EQ_TRANS]) >>
    (`J DIV 2 ** SH = 0 /\ J MOD 2 ** SH = J` by simp[DIV_EQ_0, LESS_MOD] >> asm_rewrite_tac[]) >>
    (`~(2 ** (SH - 1) < J) /\ J <> 2 ** (SH - 1)` by (rpt strip_tac >> fs[]) >> asm_rewrite_tac[] >> simp[])
QED

Theorem wl_ls:
  a < 2 ** 64 /\ b < 2 ** 64 ==> (((n2w a : word64) <=+ n2w b) <=> a <= b)
Proof
  strip_tac >> fs[word_ls_n2w]
QED

Theorem wl_w2w:
  x < dimword (:'a) /\ dimindex (:'a) <= 64 ==> (w2w (n2w x : 'a word) : word64) = n2w x
Proof
  simp[w2w_def]
QED

Theorem wl_w2w_mod:
  dimindex (:'a) <= 64 ==> (w2w (n2w x : 'a word) : word64) = n2w (x MOD dimword (:'a))
Proof
  simp[w2w_def]
QED

val w2w_tac = TRY (rewrite_tac[WORD_NEG_1, word_T_def] >> qpat_assum `UINT_MAX _ = _` (fn th => rewrite_tac[th])) >>
  TRY (`EN + 1 + 1 = EN + 2` by decide_tac >> pop_assum SUBST1_TAC) >> CONV_TAC (RAND_CONV (REWR_CONV EQ_SYM_EQ) ORELSEC REWR_CONV EQ_SYM_EQ) >>
  irule wl_w2w >> `dimword (:'w) = 2 ** WW` by (rewrite_tac[dimword_def] >> qpat_assum `Abbrev (WW = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
  pop_assum SUBST1_TAC >> qpat_assum `Abbrev (WW = _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >> nat_tac;

(* rnd in float.pnk computes rnd's float, packed as the format's bits. *)
Theorem rnd_w_bits:
  dimindex (:'t) + dimindex (:'w) <= 63 /\ 2 <= dimindex (:'w) /\ (s = 0w \/ s = 1w) /\
  2 ** (dimindex (:'t) + 2) <= w2n j /\ w2n j < 2 ** 63 /\ w2n yb < 2 ** 20 ==>
  rnd_w s j yb (n2w (dimindex (:'t))) (n2w (dimindex (:'w))) =
    (s << (dimindex (:'t) + dimindex (:'w))) ||
    (w2w (rnd (w2w s) (w2n j) (&w2n yb - 4096) : ('t, 'w) float).Exponent << dimindex (:'t)) ||
    w2w (rnd (w2w s) (w2n j) (&w2n yb - 4096) : ('t, 'w) float).Significand
Proof
  (intro >> qabbrev_tac `T0 = dimindex (:'t)` >> qabbrev_tac `WW = dimindex (:'w)` >> qabbrev_tac `J = w2n (j : word64)` >> qabbrev_tac `YB = w2n (yb : word64)` >>
       qabbrev_tac `L = LOG 2 J` >> `j = n2w J /\ yb = n2w YB` by simp[Abbr `J`, Abbr `YB`]) >>
    (`0 < J` by (irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** (T0 + 2)` >> simp[]) >>
       `2 ** L <= J /\ J < 2 ** SUC L` by metis_tac[logrootTheory.LOG2_PROPERTY] >>
       `T0 + 2 <= L` by (CCONTR_TAC >> `SUC L <= T0 + 2` by decide_tac >> `2 ** SUC L <= 2 ** (T0 + 2)` by simp[EXP_BASE_LE_MONO] >> decide_tac) >>
       `L <= 62` by (CCONTR_TAC >> `63 <= L` by decide_tac >> `2 ** 63 <= 2 ** L` by simp[EXP_BASE_LE_MONO] >> decide_tac) >>
       `top_w j = n2w L` by (simp[Abbr `L`, Abbr `J`] >> irule top_w_log2 >> strip_tac >> fs[])) >>
    (qabbrev_tac `EN = if T0 + 4096 <= YB + L then YB + L - (T0 + 4096) else 0` >>
       `YB + L <= EN + 4096 + T0 /\ YB + 2 <= EN + 4096 /\ EN <= YB + L` by (rw[Abbr `EN`] >> nat_tac) >>
       qabbrev_tac `SH = EN + 4096 - YB` >> `2 <= SH /\ L <= T0 + SH` by (simp[Abbr `SH`] >> nat_tac) >>
       qabbrev_tac `Q = J DIV 2 ** SH` >> qabbrev_tac `R = J MOD 2 ** SH` >>
       qabbrev_tac `M = Q + (if 2 ** (SH - 1) < R \/ (R = 2 ** (SH - 1) /\ ODD Q) then 1 else 0)` >>
       qabbrev_tac `BE = if M = 2 ** (T0 + 1) then EN + 2 else if M < 2 ** T0 then 0 else EN + 1`) >>
    (`(rnd (w2w s) J (&YB - 4096) : ('t, 'w) float) =
    if UINT_MAX (:'w) <= BE then <| Sign := w2w s; Exponent := UINT_MAXw; Significand := 0w |>
    else <| Sign := w2w s; Exponent := n2w BE; Significand := n2w (if M = 2 ** (T0 + 1) then 0 else M) |>` by
    (qunabbrev_tac `T0` >> irule rnd_alt >> qexistsl_tac [`&YB - 4096 + &LOG 2 J - &dimindex (:'t) : int`, `EN`, `Q`, `R`, `SH`] >>
     `(if (0:int) < &YB - 4096 + &LOG 2 J - &dimindex (:'t) then Num (&YB - 4096 + &LOG 2 J - &dimindex (:'t)) else 0) = EN` by
       (qunabbrev_tac `EN` >> qunabbrev_tac `L` >> Cases_on `dimindex (:'t) + 4096 < YB + LOG 2 J`
        >- (`(0:int) < &YB - 4096 + &LOG 2 J - &dimindex (:'t) /\ &YB - 4096 + &LOG 2 J - &dimindex (:'t) = &(YB + LOG 2 J - (dimindex (:'t) + 4096)) : int`
              by intLib.ARITH_TAC >> asm_rewrite_tac[integerTheory.NUM_OF_INT] >> rw[] >> nat_tac)
        >> `~((0:int) < &YB - 4096 + &LOG 2 J - &dimindex (:'t))` by intLib.ARITH_TAC >> asm_rewrite_tac[] >> rw[] >> nat_tac) >>
     `Num (&EN - (&YB - 4096 : int)) = SH` by (simp[Abbr `SH`] >> intLib.ARITH_TAC) >>
     asm_simp_tac std_ss [Abbr `Q`, Abbr `R`, Abbr `M`, Abbr `BE`, Abbr `L`]) >> pop_assum SUBST1_TAC) >>
    (simp_tac std_ss [rnd_w_def, LET_THM] >> qpat_x_assum `top_w _ = _` (fn th => rewrite_tac[th]) >>
       qpat_x_assum `j = _` SUBST1_TAC >> qpat_x_assum `yb = _` SUBST1_TAC) >>
    (rewrite_tac[word_add_n2w] >> `T0 + 4096 < 2 ** 64 /\ YB + L < 2 ** 64` by nat_tac >>
       `(if n2w (T0 + 4096) <=+ (n2w (YB + L) : word64) then n2w (YB + L) - n2w (T0 + 4096) else (0w : word64)) = n2w EN` by
         (simp[wl_monus, Abbr `EN`] >> rw[] >> nat_tac) >> pop_assum (fn th => rewrite_tac[th])) >>
    (rewrite_tac[word_add_n2w] >> `(n2w (EN + 4096) : word64) - n2w YB = n2w SH` by (qunabbrev_tac `SH` >> irule wl_sub >> nat_tac) >> pop_assum (fn th => rewrite_tac[th])) >>
    (`SH < 2 ** 20 + 4096` by (simp[Abbr `SH`] >> nat_tac) >>
       `w2n (n2w SH : word64) = SH /\ (n2w SH : word64) - 1w = n2w (SH - 1) /\ w2n (n2w (SH - 1) : word64) = SH - 1 /\
        w2n (n2w T0 : word64) = T0 /\ w2n (n2w (T0 + 1) : word64) = T0 + 1 /\ w2n (n2w (T0 + WW) : word64) = T0 + WW /\
        w2n (n2w WW : word64) = WW /\ ((n2w SH : word64) <+ 64w <=> SH < 64)` by
         (rpt conj_tac >> TRY (irule wl_sub) >> fs[word_lo_n2w] >> nat_tac) >>
       rewrite_tac[word_add_n2w] >> asm_rewrite_tac[]) >>
    (mp_tac (SPEC_ALL wl_mt0) >> impl_tac >- nat_tac >> disch_then (fn th => rewrite_tac[th]) >>
       `J DIV 2 ** SH + (if 2 ** (SH - 1) < J MOD 2 ** SH \/ (J MOD 2 ** SH = 2 ** (SH - 1) /\ ODD (J DIV 2 ** SH)) then 1 else 0) = M` by
         simp[Abbr `M`, Abbr `Q`, Abbr `R`] >> pop_assum (fn th => rewrite_tac[th])) >>
    (`1 <= T0` by (`0 < dimindex (:'t)` by simp[DIMINDEX_GT_0] >> simp[Abbr `T0`] >> decide_tac) >>
        `2 ** (T0 + 1) < 2 ** 64 /\ 2 ** T0 < 2 ** 64 /\ 2 ** WW < 2 ** 64 /\ 2 ** T0 <= 2 ** (T0 + 1) /\ 0 < 2 ** T0` by
          (rpt conj_tac >> simp[EXP_BASE_LT_MONO, EXP_BASE_LE_MONO] >> nat_tac) >>
        `(1w : word64) << (T0 + 1) = n2w (2 ** (T0 + 1)) /\ (1w : word64) << T0 = n2w (2 ** T0) /\ (1w : word64) << WW = n2w (2 ** WW)` by
          (rpt conj_tac >> irule wl_pow >> nat_tac) >> asm_rewrite_tac[]) >>
    (`Q < 2 ** (T0 + 1)` by (simp[Abbr `Q`, DIV_LT_X] >> irule LESS_LESS_EQ_TRANS >> qexists_tac `2 ** SUC L` >> conj_tac >- first_assum ACCEPT_TAC >>
          rewrite_tac[GSYM EXP_ADD] >> irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >>
        `M <= 2 ** (T0 + 1)` by (simp[Abbr `M`] >> rw[] >> nat_tac) >>
        `((n2w M : word64) = n2w (2 ** (T0 + 1))) <=> M = 2 ** (T0 + 1)` by (irule wl_eq >> nat_tac) >> pop_assum (fn th => rewrite_tac[th])) >>
    (`UINT_MAX (:'w) = 2 ** WW - 1` by (rewrite_tac[UINT_MAX_def, dimword_def] >> qpat_assum `Abbrev (WW = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
        `0 < 2 ** WW` by simp[] >>
        `(n2w (2 ** WW) : word64) - 1w = n2w (UINT_MAX (:'w))` by (qpat_assum `UINT_MAX _ = _` SUBST1_TAC >> irule wl_sub >> nat_tac) >>
        `(n2w (2 ** T0) : word64) - 1w = n2w (2 ** T0 - 1)` by (irule wl_sub >> nat_tac) >>
        ntac 2 (pop_assum (fn th => rewrite_tac[th] >> assume_tac th))) >>
    (Cases_on `M = 2 ** (T0 + 1)` >> asm_rewrite_tac[])
  >- (`BE = EN + 2` by simp[Abbr `BE`] >> `2 ** WW - 1 < 2 ** 64 /\ EN + 2 < 2 ** 64 /\ 2 ** T0 - 1 < 2 ** 64` by nat_tac >>
        `((n2w (2 ** WW - 1) : word64) <=+ n2w (EN + 1 + 1)) <=> 2 ** WW - 1 <= EN + 2` by (`EN + 1 + 1 = EN + 2` by decide_tac >> pop_assum SUBST1_TAC >> irule wl_ls >> nat_tac) >>
        `(n2w (2 ** T0) : word64) && n2w (2 ** T0 - 1) = 0w` by simp[WORD_AND_EXP_SUB1] >>
        asm_rewrite_tac[WORD_LOWER_REFL] >> Cases_on `2 ** WW - 1 <= EN + 2` >> asm_rewrite_tac[] >>
        simp_tac (srw_ss()) [] >> AP_TERM_TAC >> AP_THM_TAC >> AP_TERM_TAC >> w2w_tac)
  >> (`M < 2 ** 64 /\ 2 ** WW - 1 < 2 ** 64 /\ EN + 1 < 2 ** 64 /\ 2 ** T0 - 1 < 2 ** 64 /\ 2 ** T0 < 2 ** 64` by nat_tac >>
        `((n2w M : word64) <+ n2w (2 ** T0)) <=> M < 2 ** T0` by (irule wl_lo >> nat_tac) >>
        `(n2w M : word64) && n2w (2 ** T0 - 1) = n2w (M MOD 2 ** T0)` by simp[WORD_AND_EXP_SUB1] >>
        `(w2w (n2w M : 't word) : word64) = n2w (M MOD 2 ** T0)` by (simp[wl_w2w_mod, dimword_def] >> qpat_assum `Abbrev (T0 = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th]) >> nat_tac) >>
        asm_rewrite_tac[] >> Cases_on `M < 2 ** T0` >> asm_rewrite_tac[])
  >- ((`BE = 0` by (qunabbrev_tac `BE` >> asm_simp_tac std_ss [])) >>
    (`4 <= 2 ** WW` by (`2 ** 2 <= 2 ** WW` by (irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >> pop_assum mp_tac >> CONV_TAC (LAND_CONV red_conv) >> rewrite_tac[])) >>
    (`((n2w (2 ** WW - 1) : word64) <=+ 0w) <=> F` by (`(0w : word64) = n2w 0` by simp[] >> pop_assum SUBST1_TAC >>
            `((n2w (2 ** WW - 1) : word64) <=+ n2w 0) <=> 2 ** WW - 1 <= 0` by (irule wl_ls >> nat_tac) >> pop_assum SUBST1_TAC >> nat_tac)) >>
    (`~(2 ** WW - 1 <= 0)` by nat_tac >> asm_rewrite_tac[]) >>
    (simp_tac std_ss [float_accfupds, combinTheory.K_THM] >> qpat_assum `w2w (n2w M) = _` (fn th => rewrite_tac[th]) >> rewrite_tac[w2w_0, ZERO_SHIFT, WORD_OR_CLAUSES]))
  >> (`BE = EN + 1` by (qunabbrev_tac `BE` >> asm_simp_tac std_ss []) >>
        `((n2w (2 ** WW - 1) : word64) <=+ n2w (EN + 1)) <=> 2 ** WW - 1 <= EN + 1` by (irule wl_ls >> nat_tac) >>
        `dimword (:'w) = 2 ** WW` by (rewrite_tac[dimword_def] >> qpat_assum `Abbrev (WW = _)` (fn th => rewrite_tac[REWRITE_RULE [markerTheory.Abbrev_def] th])) >>
        `dimindex (:'w) <= 64` by (qpat_assum `Abbrev (WW = _)` (fn th => rewrite_tac[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >> nat_tac) >>
        asm_rewrite_tac[] >> Cases_on `2 ** WW - 1 <= EN + 1` >> asm_rewrite_tac[] >>
        simp_tac std_ss [float_accfupds, combinTheory.K_THM] >> qpat_assum `w2w (n2w M) = _` (fn th => rewrite_tac[th]) >>
        rewrite_tac[w2w_0, ZERO_SHIFT, WORD_OR_CLAUSES, word_T_def] >> qpat_assum `UINT_MAX _ = _` (fn th => rewrite_tac[th]) >>
        TRY (`(w2w (n2w (2 ** WW - 1) : 'w word) : word64) = n2w (2 ** WW - 1)` by (irule wl_w2w >> asm_rewrite_tac[] >> nat_tac)) >>
        TRY (`(w2w (n2w (EN + 1) : 'w word) : word64) = n2w (EN + 1)` by (irule wl_w2w >> asm_rewrite_tac[] >> nat_tac)) >> asm_rewrite_tac[])
QED

Theorem pack64:
  (((a : word1) @@ (((b : word11) @@ (c : 52 word)) : 63 word)) : word64) = (w2w a << 63) || (w2w b << 52) || w2w c
Proof
  BBLAST_TAC
QED

Theorem pack32:
  (w2w (((a : word1) @@ (((b : word8) @@ (c : 23 word)) : 31 word)) : word32) : word64) = (w2w a << 31) || (w2w b << 23) || w2w c
Proof
  BBLAST_TAC
QED

Theorem sign_w2w:
  (s = 0w \/ s = 1w) ==> (w2w (w2w s : word1) : word64) = s
Proof
  rw[] >> EVAL_TAC
QED

Theorem rnd_sign:
  (rnd s j y : ('t, 'w) float).Sign = s
Proof
  simp[rnd_def, LET_THM] >> rw[]
QED

(* The two formats' rounding, as float.pnk calls rnd. *)
Theorem rnd_w_64:
  (s = 0w \/ s = 1w) /\ 2 ** 54 <= w2n j /\ w2n j < 2 ** 63 /\ w2n yb < 2 ** 20 ==>
  rnd_w s j yb 52w 11w = float_to_fp64 (rnd (w2w s) (w2n j) (&w2n yb - 4096))
Proof
  intro >> mp_tac (INST_TYPE [``:'t`` |-> ``:52``, ``:'w`` |-> ``:11``] rnd_w_bits) >> impl_tac >- (simp[] >> fs[]) >>
  disch_then (SUBST1_TAC o SIMP_RULE (srw_ss()) []) >>
  simp_tac std_ss [float_to_fp64_def, pack64, rnd_sign] >> qpat_assum `_ \/ _` (fn th => simp[MATCH_MP sign_w2w th])
QED

Theorem rnd_w_32:
  (s = 0w \/ s = 1w) /\ 2 ** 25 <= w2n j /\ w2n j < 2 ** 63 /\ w2n yb < 2 ** 20 ==>
  rnd_w s j yb 23w 8w = w2w (float_to_fp32 (rnd (w2w s) (w2n j) (&w2n yb - 4096)))
Proof
  intro >> mp_tac (INST_TYPE [``:'t`` |-> ``:23``, ``:'w`` |-> ``:8``] rnd_w_bits) >> impl_tac >- (simp[] >> fs[]) >>
  disch_then (SUBST1_TAC o SIMP_RULE (srw_ss()) []) >>
  simp_tac std_ss [float_to_fp32_def, pack32, rnd_sign] >> qpat_assum `_ \/ _` (fn th => simp[MATCH_MP sign_w2w th])
QED
