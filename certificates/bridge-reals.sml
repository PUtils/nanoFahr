(* The bridge's proofs about the reals, in OpenTheory's names for them: loaded by bridge-proofs.sml where base has the reals. *)

(* HOL4's realax assumes its reals' field and order axioms; these prove them from OpenTheory's real package, as HOL4's
   prove_real_assums does, from the same theorems. In a bridge before realax, its theorems are not in base: each is truth. *)
fun lemma t tac = prove (t, tac) handle _ => (print ("no lemma " ^ term_to_string t ^ "\n"); truth);
val r_le_total = exact ``Number_Real__3c_3d x y \/ Number_Real__3c_3d y x``;
val r_lt = exact ``Number_Real__3c x y <=> ~Number_Real__3c_3d y x``;
val r_le_trans = exact ``Number_Real__3c_3d x y /\ Number_Real__3c_3d y z ==> Number_Real__3c_3d x z``;
val r_le_antisym = exact ``Number_Real__3c_3d x y /\ Number_Real__3c_3d y x <=> (x = y)``;
val r_le_ladd = exact ``Number_Real__3c_3d y z ==> Number_Real__3c_3d (Number_Real__2b x y) (Number_Real__2b x z)``;
val r_add_assoc = exact ``Number_Real__2b x (Number_Real__2b y z) = Number_Real__2b (Number_Real__2b x y) z``;
val r_add_lid = exact ``Number_Real__2b (Number_Real_fromNatural Number_Natural_zero) x = x``;
val r_add_linv = exact ``Number_Real__2b (Number_Real__7e x) x = Number_Real_fromNatural Number_Natural_zero``;
val r_add_sym = exact ``Number_Real__2b x y = Number_Real__2b y x``;
val r_mul_sym = exact ``Number_Real__2a x y = Number_Real__2a y x``;
val r_ldistrib = exact ``Number_Real__2a x (Number_Real__2b y z) = Number_Real__2b (Number_Real__2a x y) (Number_Real__2a x z)``;
val r_mul_assoc = exact ``Number_Real__2a x (Number_Real__2a y z) = Number_Real__2a (Number_Real__2a x y) z``;
val r_mul_lid = exact ``Number_Real__2a (Number_Real_fromNatural (Number_Natural_bit1 Number_Natural_zero)) x = x``;
val r_le_mul = exact ``Number_Real__3c_3d (Number_Real_fromNatural Number_Natural_zero) x /\
                       Number_Real__3c_3d (Number_Real_fromNatural Number_Natural_zero) y ==>
                       Number_Real__3c_3d (Number_Real_fromNatural Number_Natural_zero) (Number_Real__2a x y)``;
val r_le_refl = exact ``Number_Real__3c_3d x x``;
val r_mul_linv = exact ``~(x = Number_Real_fromNatural Number_Natural_zero) ==>
                         (Number_Real__2a (Number_Real_inv x) x = Number_Real_fromNatural (Number_Natural_bit1 Number_Natural_zero))``;
val r_of_num_add = exact ``Number_Real__2b (Number_Real_fromNatural m) (Number_Real_fromNatural n) =
                           Number_Real_fromNatural (Number_Natural_plus m n)``;
val r_of_num_eq = exact ``(Number_Real_fromNatural m = Number_Real_fromNatural n) <=> (m = n)``;
val r_pow0 = exact ``Number_Real__5e x Number_Natural_zero = _``;
val r_powsuc = exact ``Number_Real__5e x (Number_Natural_suc n) = Number_Real__2a x (Number_Real__5e x n)``;
val r0_def = exact ``HOL4_realax_real_5f0 = _``;
val r1_def = exact ``HOL4_realax_real_5f1 = _``;
val rinv_def = exact ``HOL4_realax_inv = _``;
val n_add1 = exact ``Number_Natural_suc n = Number_Natural_plus n (Number_Natural_bit1 Number_Natural_zero)``;
val n_suc_nz = exact ``~(Number_Natural_suc n = Number_Natural_zero)``;

val r_lt_trans = lemma ``!x y z. Number_Real__3c x y /\ Number_Real__3c y z ==> Number_Real__3c x z``
  (rpt gen_tac \\ PURE_REWRITE_TAC [r_lt]
   \\ metis_tac [r_le_total, r_le_trans]);
val r_add_lid_uniq = lemma ``!x y. (Number_Real__2b x y = y) <=> (x = Number_Real_fromNatural Number_Natural_zero)``
  (metis_tac [r_add_lid, r_add_sym, r_add_linv, r_add_assoc]);
val r_mul_lzero = lemma ``!x. Number_Real__2a (Number_Real_fromNatural Number_Natural_zero) x = Number_Real_fromNatural Number_Natural_zero``
  (metis_tac [r_add_lid_uniq, r_add_lid, r_ldistrib, r_mul_sym]);
val r_entire = lemma ``!x y. (Number_Real__2a x y = Number_Real_fromNatural Number_Natural_zero) <=>
                             (x = Number_Real_fromNatural Number_Natural_zero) \/ (y = Number_Real_fromNatural Number_Natural_zero)``
  (metis_tac [r_mul_linv, r_mul_lid, r_mul_assoc, r_mul_lzero, r_mul_sym]);

val real_defs = [r0_def, r1_def, rinv_def, uid_def];
fun about_reals (_, w) = can (find_term (fn t => is_const t andalso let val n = fst (dest_const t) in String.isPrefix "Number_Real" n orelse String.isPrefix "HOL4_realax" n end)) w;
fun real_tac0 tac = (fn g => if about_reals g then ALL_TAC g else NO_TAC g) \\ PURE_REWRITE_TAC real_defs \\ BETA_TAC \\ tac;
val realax_tactics = map real_tac0 [
  (* 0 = real_0 /\ !n. &SUC n = &n + real_1 *)
  conj_tac >- REFL_TAC \\ gen_tac \\ PURE_REWRITE_TAC [n_add1] \\ MATCH_ACCEPT_TAC (GSYM r_of_num_add),
  (* x < y /\ y < z ==> x < z *)
  MATCH_ACCEPT_TAC r_lt_trans,
  (* y < z ==> x + y < x + z *)
  rpt gen_tac \\ PURE_REWRITE_TAC [r_lt]
  \\ strip_tac
  \\ `Number_Real__3c_3d (Number_Real__2b x y) (Number_Real__2b x z)` by metis_tac [r_le_ladd, r_le_total]
  \\ strip_tac
  \\ `Number_Real__2b x z = Number_Real__2b x y` by metis_tac [r_le_antisym]
  \\ `Number_Real__2b (Number_Real__2b (Number_Real__7e x) x) z = Number_Real__2b (Number_Real__2b (Number_Real__7e x) x) y`
       by metis_tac [r_add_assoc]
  \\ `z = y` by metis_tac [r_add_lid, r_add_linv]
  \\ metis_tac [r_le_refl],
  (* 0 < x /\ 0 < y ==> 0 < x * y *)
  rpt gen_tac \\ PURE_REWRITE_TAC [r_lt] \\ strip_tac
  \\ `Number_Real__3c_3d (Number_Real_fromNatural Number_Natural_zero) x /\
      Number_Real__3c_3d (Number_Real_fromNatural Number_Natural_zero) y` by metis_tac [r_le_total]
  \\ `Number_Real__3c_3d (Number_Real_fromNatural Number_Natural_zero) (Number_Real__2a x y)` by metis_tac [r_le_mul]
  \\ strip_tac
  \\ `Number_Real__2a x y = Number_Real_fromNatural Number_Natural_zero` by metis_tac [r_le_antisym]
  \\ metis_tac [r_entire, r_le_refl],
  (* trichotomy, irreflexivity, <= as not < *)
  metis_tac [r_lt, r_le_total, r_le_antisym],
  PURE_REWRITE_TAC [r_lt] \\ metis_tac [r_le_refl],
  SIMP_TAC bool_ss [FUN_EQ_THM] \\ metis_tac [r_lt],
  (* the identities *)
  MATCH_ACCEPT_TAC r_add_linv,
  MATCH_ACCEPT_TAC r_add_lid,
  MATCH_ACCEPT_TAC r_mul_lid,
  (* 1 <> 0 *)
  PURE_REWRITE_TAC [r_of_num_eq, bit1_thm] \\ MATCH_ACCEPT_TAC n_suc_nz,
  (* inverses *)
  rpt strip_tac \\ asm_rewrite_tac [] \\ MATCH_MP_TAC r_mul_linv \\ FIRST_ASSUM ACCEPT_TAC,
  REWRITE_TAC [],
  (* pow *)
  conj_tac \\ rpt gen_tac \\ (MATCH_ACCEPT_TAC r_pow0 ORELSE MATCH_ACCEPT_TAC r_powsuc)];

(* HOL4's realTheory assumes facts about the reals that its decision procedures use: the signs of sums, products and numerals,
   comparisons as differences, abs, max and min by cases, and the completeness of the positive reals. These prove them from
   OpenTheory's real package, and from the field and order axioms the lemmas above prove. *)
val rlemma = lemma;
val rexact = exact;
val _ = List.app temp_overload_on
  [("rle", ``Number_Real__3c_3d``), ("rlt", ``Number_Real__3c``), ("rge", ``Number_Real__3e_3d``), ("rgt", ``Number_Real__3e``),
   ("radd", ``Number_Real__2b``), ("rmul", ``Number_Real__2a``), ("rneg", ``Number_Real__7e``), ("rsub", ``Number_Real__2d``),
   ("rabs", ``Number_Real_abs``), ("rmax", ``Number_Real_max``), ("rmin", ``Number_Real_min``), ("rof", ``Number_Real_fromNatural``),
   ("n0", ``Number_Natural_zero``), ("nle", ``Number_Natural_lesseq``), ("nlt", ``Number_Natural_less``),
   ("nplus", ``Number_Natural_plus``)];

val r_ge = rexact ``rge x y <=> rle y x``;
val r_gt = rexact ``rgt x y <=> rlt y x``;
val r_sub = rexact ``rsub x y = radd x (rneg y)``;
val r_abs = rexact ``rabs x = if rle (rof n0) x then x else rneg x``;
val r_max = rexact ``rmax x y = if rle x y then y else x``;
val r_min = rexact ``rmin x y = if rle x y then x else y``;
val r_of_num_le = rexact ``rle (rof m) (rof n) <=> nle m n``;
val r_of_num_mul = rexact ``rmul (rof m) (rof n) = rof (Number_Natural_times m n)``;
val r_div = rexact ``~(y = rof n0) ==> (Number_Real__2f x y = rmul x (Number_Real_inv y))``;
val r_sup = rexact ``(?x. p x) /\ (?m. !x. p x ==> rle x m) ==> ?s. (!x. p x ==> rle x s) /\ !m. (!x. p x ==> rle x m) ==> rle s m``;
val r_lt_mul0 = rexact ``rlt HOL4_realax_real_5f0 x /\ rlt HOL4_realax_real_5f0 y ==> rlt HOL4_realax_real_5f0 (rmul x y)``;
val r_lt_mul = PURE_REWRITE_RULE [r0_def] r_lt_mul0;
val hdiv_def = rexact ``HOL4_realax__2f = _``;
val n_not_le = rexact ``~(nle m n) <=> nlt n m``;
val n_zero_le = rexact ``nle n0 n``;
val n_add_eq0 = rexact ``(nplus m n = n0) <=> (m = n0) /\ (n = n0)``;
val n_le_zero = CONJUNCT1 (rexact ``(!n. nle n n0 <=> (n = n0)) /\ _``) handle _ => truth;

val add_rid = rlemma ``!x. radd x (rof n0) = x`` (metis_tac [r_add_lid, r_add_sym]);
val add_rinv = rlemma ``!x. radd x (rneg x) = rof n0`` (metis_tac [r_add_linv, r_add_sym]);
val add_lcancel = rlemma ``!x y z. (radd x y = radd x z) <=> (y = z)``
  (rpt gen_tac \\ eq_tac \\ strip_tac \\ asm_rewrite_tac []
   \\ `radd (rneg x) (radd x y) = radd (rneg x) (radd x z)` by asm_rewrite_tac []
   \\ metis_tac [r_add_assoc, r_add_linv, r_add_lid]);
val neg_unique = rlemma ``!x y. (radd x y = rof n0) <=> (y = rneg x)``
  (metis_tac [add_lcancel, add_rinv]);
val neg_neg = rlemma ``!x. rneg (rneg x) = x`` (metis_tac [neg_unique, r_add_linv]);
val neg_0 = rlemma ``rneg (rof n0) = rof n0`` (metis_tac [neg_unique, r_add_lid]);
val neg_add = rlemma ``!x y. rneg (radd x y) = radd (rneg x) (rneg y)``
  (rpt gen_tac \\ CONV_TAC SYM_CONV \\ PURE_REWRITE_TAC [GSYM neg_unique]
   \\ `radd (radd x y) (radd (rneg x) (rneg y)) = radd (radd x (rneg x)) (radd y (rneg y))` by metis_tac [r_add_assoc, r_add_sym]
   \\ asm_rewrite_tac [add_rinv, r_add_lid]);
val neg_eq = rlemma ``!x y. (rneg x = rneg y) <=> (x = y)`` (metis_tac [neg_neg]);
val mul_rzero = rlemma ``!x. rmul x (rof n0) = rof n0`` (metis_tac [r_mul_lzero, r_mul_sym]);
val mul_lneg = rlemma ``!x y. rmul (rneg x) y = rneg (rmul x y)``
  (rpt gen_tac \\ PURE_REWRITE_TAC [GSYM neg_unique]
   \\ metis_tac [r_ldistrib, r_mul_sym, add_rinv, r_mul_lzero]);
val mul_rneg = rlemma ``!x y. rmul x (rneg y) = rneg (rmul x y)`` (metis_tac [mul_lneg, r_mul_sym]);
val neg_mul2 = rlemma ``!x y. rmul (rneg x) (rneg y) = rmul x y`` (metis_tac [mul_lneg, mul_rneg, neg_neg]);

val not_lt = rlemma ``!x y. ~(rlt x y) <=> rle y x`` (rewrite_tac [r_lt]);
val not_le = rlemma ``!x y. ~(rle x y) <=> rlt y x`` (rewrite_tac [r_lt]);
val lt_imp_le = rlemma ``!x y. rlt x y ==> rle x y`` (metis_tac [r_lt, r_le_total]);
val lt_le_trans = rlemma ``!x y z. rlt x y /\ rle y z ==> rlt x z`` (metis_tac [r_lt, r_le_trans]);
val le_lt_trans = rlemma ``!x y z. rle x y /\ rlt y z ==> rlt x z`` (metis_tac [r_lt, r_le_trans]);
val le_ladd = rlemma ``!x y z. rle (radd x y) (radd x z) <=> rle y z``
  (rpt gen_tac \\ eq_tac >- (strip_tac
   \\ `rle (radd (rneg x) (radd x y)) (radd (rneg x) (radd x z))` by metis_tac [r_le_ladd]
   \\ metis_tac [r_add_assoc, r_add_linv, r_add_lid]) \\ MATCH_ACCEPT_TAC r_le_ladd);
val le_radd = rlemma ``!x y z. rle (radd y x) (radd z x) <=> rle y z`` (metis_tac [le_ladd, r_add_sym]);
val lt_ladd = rlemma ``!x y z. rlt (radd x y) (radd x z) <=> rlt y z`` (rewrite_tac [r_lt, le_ladd]);
val le_neg = rlemma ``!x y. rle (rneg x) (rneg y) <=> rle y x``
  (rpt gen_tac \\ CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [GSYM (SPEC ``radd x y`` le_radd)]))
   \\ `radd (rneg x) (radd x y) = y` by metis_tac [r_add_assoc, r_add_linv, r_add_lid]
   \\ `radd (rneg y) (radd x y) = x` by metis_tac [r_add_assoc, r_add_linv, r_add_lid, r_add_sym]
   \\ asm_rewrite_tac []);
val le_neg0 = rlemma ``!x. rle (rof n0) (rneg x) <=> rle x (rof n0)`` (metis_tac [le_neg, neg_0]);
val neg_le0 = rlemma ``!x. rle (rneg x) (rof n0) <=> rle (rof n0) x`` (metis_tac [le_neg, neg_0]);
val le_0n = rlemma ``!n. rle (rof n0) (rof n)`` (rewrite_tac [r_of_num_le, n_zero_le]);
val le_neg_r = rlemma ``!x y. rle x (rneg y) <=> rle (radd x y) (rof n0)``
  (rpt gen_tac \\ CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [GSYM (SPEC ``y:Number_Real_real`` le_radd)]))
   \\ rewrite_tac [r_add_linv]);
val ofnum_le_neg = rlemma ``!m n. rle (rof m) (rneg (rof n)) <=> (m = n0) /\ (n = n0)``
  (rewrite_tac [le_neg_r, r_of_num_add, r_of_num_le, n_le_zero, n_add_eq0]);
val neg_le_ofnum = rlemma ``!m n. rle (rneg (rof m)) (rof n)`` (metis_tac [r_le_trans, neg_le0, le_0n]);
val neg_eq_ofnum = rlemma ``!m n. (rneg (rof m) = rof n) <=> (m = n0) /\ (n = n0)``
  (rpt gen_tac \\ CONV_TAC (LAND_CONV (REWR_CONV EQ_SYM_EQ)) \\ rewrite_tac [GSYM neg_unique, r_of_num_add]
   \\ rewrite_tac [r_of_num_eq, n_add_eq0]);
val ofnum_eq_neg = rlemma ``!m n. (rof m = rneg (rof n)) <=> (m = n0) /\ (n = n0)``
  (rewrite_tac [GSYM neg_unique, r_of_num_add, r_of_num_eq, n_add_eq0] \\ metis_tac []);
val le_add = rlemma ``!x y. rle (rof n0) x /\ rle (rof n0) y ==> rle (rof n0) (radd x y)``
  (rpt strip_tac \\ `rle (radd (rof n0) y) (radd x y)` by metis_tac [le_radd] \\ metis_tac [r_le_trans, r_add_lid]);
val lt_add1 = rlemma ``!x y. rle (rof n0) x /\ rlt (rof n0) y ==> rlt (rof n0) (radd x y)``
  (rpt strip_tac \\ `rle (radd (rof n0) y) (radd x y)` by metis_tac [le_radd] \\ metis_tac [lt_le_trans, r_add_lid]);
val lt_add2 = rlemma ``!x y. rlt (rof n0) x /\ rle (rof n0) y ==> rlt (rof n0) (radd x y)``
  (metis_tac [lt_add1, r_add_sym]);
val sub_le = rlemma ``!x y. rle (rof n0) (rsub y x) <=> rle x y``
  (rewrite_tac [r_sub] \\ rpt gen_tac \\ CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [GSYM (SPEC ``x:Number_Real_real`` le_radd)]))
   \\ rewrite_tac [r_add_lid, GSYM r_add_assoc, r_add_linv, add_rid]);
val sub_lt = rlemma ``!x y. rlt (rof n0) (rsub y x) <=> rlt x y``
  (rewrite_tac [r_lt] \\ rpt gen_tac \\ AP_TERM_TAC \\ rewrite_tac [r_sub]
   \\ CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [GSYM (SPEC ``x:Number_Real_real`` le_radd)]))
   \\ rewrite_tac [r_add_lid, GSYM r_add_assoc, r_add_linv, add_rid]);
val sub_eq0 = rlemma ``!x y. (rsub x y = rof n0) <=> (x = y)`` (rewrite_tac [r_sub, neg_unique, neg_eq] \\ metis_tac []);
val neg_sub = rlemma ``!x y. rneg (rsub x y) = rsub y x`` (rewrite_tac [r_sub, neg_add, neg_neg] \\ metis_tac [r_add_sym]);
val neq_lt = rlemma ``!x y. ~(x = y) <=> rlt y x \/ rlt x y`` (metis_tac [r_lt, r_le_total, r_le_antisym]);

val neg1_mul = rlemma ``!x. rmul (rneg (rof (Number_Natural_bit1 n0))) x = rneg x`` (rewrite_tac [mul_lneg, r_mul_lid]);
val neg_abs = rlemma ``!x. rneg (rabs x) = rmin (rneg x) x``
  (gen_tac \\ rewrite_tac [r_abs, r_min] \\ Cases_on `rle (rof n0) x`
   >- (`rle (rneg x) x` by metis_tac [r_le_trans, neg_le0] \\ asm_rewrite_tac [])
   \\ `~rle (rneg x) x` by metis_tac [r_le_trans, le_neg0, r_le_total]
   \\ asm_rewrite_tac [neg_neg]);
val neg_max = rlemma ``!x y. rneg (rmax x y) = rmin (rneg x) (rneg y)``
  (rpt gen_tac \\ rewrite_tac [r_max, r_min, le_neg] \\ Cases_on `rle x y` \\ Cases_on `rle y x` \\ asm_rewrite_tac []
   \\ metis_tac [r_le_antisym, r_le_total]);
val min_radd = rlemma ``!u v a. radd (rmin u v) a = rmin (radd u a) (radd v a)``
  (rewrite_tac [r_min, le_radd] \\ rpt gen_tac \\ Cases_on `rle u v` \\ asm_rewrite_tac []);
val min_ladd = rlemma ``!u v a. radd a (rmin u v) = rmin (radd a u) (radd a v)``
  (rewrite_tac [r_min, le_ladd] \\ rpt gen_tac \\ Cases_on `rle u v` \\ asm_rewrite_tac []);
val min_ge = rlemma ``!u v r. rge (rmin u v) r <=> rge u r /\ rge v r``
  (rewrite_tac [r_min, r_ge] \\ rpt gen_tac \\ Cases_on `rle u v` \\ asm_rewrite_tac []
   \\ metis_tac [r_le_trans, r_le_total]);
val min_gt = rlemma ``!u v r. rgt (rmin u v) r <=> rgt u r /\ rgt v r``
  (rewrite_tac [r_min, r_gt] \\ rpt gen_tac \\ Cases_on `rle u v` \\ asm_rewrite_tac []
   \\ metis_tac [lt_le_trans, r_le_total, not_le, lt_imp_le]);

(* Each tactic only on goals with one of its patterns in them, so that one goal's tactics fail fast on the others. *)
val mul_rid = rlemma ``!x. rmul x (rof (Number_Natural_bit1 n0)) = x`` (metis_tac [r_mul_lid, r_mul_sym]);
val le_min = rlemma ``!u v r. rle r (rmin u v) <=> rle r u /\ rle r v`` (rewrite_tac [GSYM r_ge, min_ge]);
val lt_min = rlemma ``!u v r. rlt r (rmin u v) <=> rlt r u /\ rlt r v`` (rewrite_tac [GSYM r_gt, min_gt]);

fun real5_tac (pats, tac) =
  (fn g as (_, w) => if List.exists (fn p => can (find_term (can (match_term p))) w) pats then ALL_TAC g else NO_TAC g)
  \\ PURE_REWRITE_TAC (hdiv_def :: real_defs) \\ BETA_TAC \\ tac;
val real5_tactics = map real5_tac [
  (* x / y = x * inv y *)
  ([``HOL4_realax__2f x y``],
   rpt gen_tac \\ Cases_on `y = rof n0` \\ asm_rewrite_tac [mul_rzero] \\ MATCH_MP_TAC r_div \\ FIRST_ASSUM ACCEPT_TAC),
  (* the signs of numerals compared, added, multiplied *)
  ([``rgt (rneg (rof m)) (rof n)``, ``rge (rof m) (rneg (rof n))``, ``rlt (rof m) (rneg (rof n))``,
    ``rle (rneg (rof m)) (rof n)``],
   rewrite_tac [r_gt, r_ge, r_lt, r_of_num_le, le_neg, n_not_le, ofnum_le_neg, neg_le_ofnum] \\ metis_tac []),
  ([``radd (rneg (rof m)) (rof m)``], rewrite_tac [r_add_linv, add_rinv]),
  ([``rmul (rneg (rof m)) (rneg (rof n))``], rewrite_tac [r_of_num_mul, neg_mul2, mul_lneg, mul_rneg, neg_neg]),
  ([``rmul (rof n0) (rneg (rof x))``], rewrite_tac [r_mul_lzero, mul_rzero, mul_lneg, mul_rneg, neg_0]),
  ([``rneg (rof m) = rof n``], rewrite_tac [r_of_num_eq, neg_eq, neg_eq_ofnum, ofnum_eq_neg]),
  ([``radd (rneg (rof m)) (rneg (rof n))``],
   rewrite_tac [GSYM r_of_num_add] \\ rpt conj_tac
   \\ metis_tac [neg_add, r_add_assoc, r_add_sym, r_add_linv, r_add_lid, add_rinv, add_rid]),
  ([``(y = rof n0) ==> !x. rmul x y = rof n0``], strip_tac \\ asm_rewrite_tac [mul_rzero]),
  (* the signs of sums and products of signed terms *)
  ([``(x = rof n0) /\ (y = rof n0) ==> (radd x y = rof n0)``],
   rewrite_tac [r_ge, r_gt] \\ rpt conj_tac \\ rpt strip_tac \\ asm_rewrite_tac [r_add_lid, add_rid, r_le_refl]
   \\ metis_tac [le_add, lt_add1, lt_add2, lt_imp_le]),
  ([``(x = rof n0) /\ (y = rof n0) ==> (rmul x y = rof n0)``],
   rewrite_tac [r_ge, r_gt] \\ rpt conj_tac \\ rpt strip_tac \\ asm_rewrite_tac [r_mul_lzero, mul_rzero, r_le_refl]
   \\ metis_tac [r_le_mul, r_lt_mul, lt_imp_le]),
  ([``(rof n0 = a) /\ (rof n0 = b) ==> (rof n0 = radd a b)``],
   rpt conj_tac \\ rpt strip_tac \\ metis_tac [le_add, lt_add1, lt_add2, lt_imp_le, r_add_lid, add_rid]),
  ([``(rof n0 = y) ==> (rof n0 = rmul x y)``],
   rpt conj_tac \\ rpt strip_tac \\ metis_tac [mul_rzero, r_le_mul, r_lt_mul, r_mul_sym]),
  (* one times, either side *)
  ([``x = rmul (rof (Unwanted_id (Number_Natural_bit1 n0))) x``, ``x = rmul x (rof (Unwanted_id (Number_Natural_bit1 n0)))``],
   rewrite_tac [r_mul_lid, mul_rid]),
  ([``rneg x = rmul (rneg (rof (Unwanted_id (Number_Natural_bit1 n0)))) x``], rewrite_tac [neg1_mul]),
  ([``radd x (rof n0) = x``], MATCH_ACCEPT_TAC add_rid),
  ([``rge (rof n) (rof n0)``], rewrite_tac [r_ge, le_0n]),
  (* sums in any order *)
  ([``radd (radd l1 r1) (radd l2 r2) = radd (radd l1 l2) (radd r1 r2)``],
   SIMP_TAC bool_ss [simpLib.AC (GSYM r_add_assoc) r_add_sym]),
  (* comparisons as differences *)
  ([``(x = y) <=> (rof n0 = radd y (rneg x))``],
   rewrite_tac [GSYM r_sub, sub_le, sub_lt] \\ metis_tac [sub_eq0]),
  ([``~(rle x y) <=> rlt y x``], rewrite_tac [not_le, not_lt, neq_lt] \\ metis_tac []),
  ([``rlt x y <=> rgt (rsub y x) (rof n0)``],
   rewrite_tac [r_gt, r_ge, not_lt, not_le, sub_lt, sub_le, sub_eq0, neg_sub, neq_lt]),
  (* completeness, for sets of positive reals *)
  ([``?s. !y. (?x. P x /\ rlt y x) <=> rlt y s``],
   rpt strip_tac
   \\ `?s. (!x. P x ==> rle x s) /\ !m. (!x. P x ==> rle x m) ==> rle s m`
        by (MATCH_MP_TAC r_sup \\ metis_tac [lt_imp_le])
   \\ qexists_tac `s` \\ gen_tac \\ eq_tac
   >- metis_tac [lt_le_trans]
   \\ metis_tac [r_lt]),
  (* abs and max by cases *)
  ([``P (rabs x) <=> Q``, ``P (rmax x y) <=> Q``],
   rewrite_tac [r_abs, r_max, r_ge, r_gt, not_le] \\ COND_CASES_TAC \\ asm_rewrite_tac [GSYM not_le]),
  ([``(rabs x = x) \/ (rabs x = rneg x)``], rewrite_tac [r_abs] \\ COND_CASES_TAC \\ rewrite_tac []),
  ([``(rle (rof n0) x /\ (rabs x = x)) \/ (rle (rof n0) (rneg x) /\ (rabs x = rneg x))``],
   rewrite_tac [r_abs, le_neg0] \\ COND_CASES_TAC \\ asm_rewrite_tac [] \\ metis_tac [r_le_total]),
  ([``rle (rof n0) (radd (rneg (rabs x)) y)``], rewrite_tac [neg_abs, min_radd, le_min, lt_min] \\ metis_tac []),
  (* abs, max and min in linear sums, as min *)
  ([``rge (rmul (rneg (rof (Unwanted_id (Number_Natural_bit1 n0)))) (rabs x)) r``],
   SIMP_TAC bool_ss
     [simpLib.AC (GSYM r_add_assoc) r_add_sym, neg1_mul, r_mul_lid, neg_abs, neg_max, min_radd, min_ladd, min_ge, min_gt])];
val _ = real_tactics := realax_tactics @ real5_tactics;
