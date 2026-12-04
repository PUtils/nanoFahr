(* Proofs for the bridge's goals its automatic provers do not find: HOL4's recursion theorems and its definitions of
   constants base defines another way. Each is HOL4's own proof from src/boss/prove_base_assumsScript.sml (by Ramana Kumar and
   Chun Tian), adapted to the bridge: base's constants have the same names here (bridge.py's NAMES), and the lemmas are found
   among base's theorems the same way. Used by certificates/bridge.sml, which tries each on every goal it has not proved. *)

open BasicProvers;
fun amatch pat = List.filter (DB.matches pat) base;
fun lemma pat = case amatch pat of
                    th :: _ => th
                  | [] => raise Fail ("base has no theorem matching " ^ term_to_string pat);
fun lemma_or_truth pat = lemma pat handle Fail msg => (print (msg ^ "\n"); truth);

val if_T = lemma_or_truth ``if T then t1 else t2``;
val if_F = lemma_or_truth ``if F then t1 else t2``;
val ex_unique_thm = lemma_or_truth ``(?!x. p x) <=> _ /\ _``;
val fun_eq_thm = lemma_or_truth ``(!x. f x = g x) <=> (f = g)``;
val list_rec = lemma_or_truth ``fn (Data_List_cons h t) = f h t (fn t)``;
val list_ind = lemma_or_truth ``_ ==> !l:'a Data_List_list. P l``;
val o_def = lemma_or_truth ``Function_o = _``;
val sum_cases = lemma_or_truth ``(?a. x = Data_Sum_left a) \/ _``;
val sum_case_thms = amatch ``Data_Sum_case_left_right f g (_ _) = _``;
val forall_eq = lemma_or_truth ``(!x. (x = t) ==> P x) <=> P t``;
val ex_def = lemma_or_truth ``$? = _``;
val select_ax = lemma_or_truth ``p t ==> p ($@ p)``;
val one_thm = lemma_or_truth ``_ = Data_Unit_unit``;
val empty_thm = lemma_or_truth ``Relation_empty _ _``;
val bit1_thm = lemma_or_truth ``Number_Natural_bit1 _ = _``;
val plus_suc = lemma_or_truth ``Number_Natural_plus _ (Number_Natural_suc _)``;
val num_ind = lemma_or_truth ``_ ==> !n. P (n:Number_Natural_natural)``;
val bit0_zero = lemma_or_truth ``Number_Natural_bit0 Number_Natural_zero``;
val bit0_suc = lemma_or_truth ``Number_Natural_bit0 _ = _ _``;
val plus_zero = lemma_or_truth ``Number_Natural_plus Number_Natural_zero _``;
val plus_suc1 = lemma_or_truth ``Number_Natural_plus (Number_Natural_suc _) _``;
val num_cases = lemma_or_truth ``(n = Number_Natural_zero) \/ ?n. _``;
val less_refl = lemma_or_truth ``Number_Natural_less x x``;
val less_zero = lemma_or_truth ``~(Number_Natural_less _ (Number_Natural_zero))``;
val less_suc_suc = lemma_or_truth ``Number_Natural_less (Number_Natural_suc _) b``;
val less_suc = lemma_or_truth ``Number_Natural_less n (Number_Natural_suc n)``;
val less_trans = lemma_or_truth ``Number_Natural_less x y /\ Number_Natural_less y z ==> _``;
val less_lesseq = lemma_or_truth ``Number_Natural_less m (Number_Natural_suc n) <=> Number_Natural_lesseq m n``;
val less_or_eq = lemma_or_truth ``Number_Natural_lesseq _ _ <=> (Number_Natural_less _ _) \/ _``;
val trichotomy = lemma_or_truth ``_ \/ _ \/ (_ = _)``;
val F_imp = lemma_or_truth ``F ==> t``;
val not_not = lemma_or_truth ``~(~ _)``;
val and_imp_intro = lemma_or_truth ``(a ==> b ==> c) <=> _``;
val filter_nil = lemma_or_truth ``Data_List_filter _ Data_List_nil``;
val filter_cons = lemma_or_truth ``Data_List_filter _ (Data_List_cons _ _)``;
val unzip_nil = lemma_or_truth ``Data_List_unzip Data_List_nil``;
val unzip_cons = lemma_or_truth ``Data_List_unzip (Data_List_cons _ _)``;
val unpair = lemma_or_truth ``Data_Pair_comma (Data_Pair_fst _) _``;
val tc_def = lemma_or_truth ``!x. Relation_transitiveClosure x = _``;
val bigIntersect_thm = lemma_or_truth ``Relation_bigIntersect a b c <=> _``;
val mem_fromPred = lemma_or_truth ``Set_member r (Set_fromPredicate _)``;
val subrelation_thm = lemma_or_truth ``Relation_subrelation x s <=> !x y. _``;
val transitive_thm = lemma_or_truth ``Relation_transitive _ <=> _``;
val ex_imp = lemma_or_truth ``((?x. _) ==> _) <=> _``;
val forall_eq2 = lemma_or_truth ``(!x. (t = x) ==> P x) <=> P t``;
val imp_antisym_ax = base_taut ``!t1 t2. (t1 ==> t2) ==> (t2 ==> t1) ==> (t1 <=> t2)``;
val F_IMP2 = base_taut ``!A. A ==> ~A ==> F``;

(* HOL4 specifies RES_ABSTRACT, by new_specification, and no article defines it. This defines it: inside p as m, outside as
   @y. T (not ARB, which bool_defs defines by a specification, after the bridge). The statement is not trusted: where a proof
   cites it, certificates/chain.py makes it RES_ABSTRACT's definition, which the reader accepts only for a constant nothing has
   defined yet. HOL4's specification then follows from it. *)
val res_abstract_def = mk_thm ([], ``RES_ABSTRACT = \p m x. if (x:'a) IN p then (m x : 'b) else @y. T``);

(* HOL4's itself, as certificates/chain.py defines it: the bijections and the one value. *)
fun find_concl P = List.find (P o concl) base;
val itself_rep_abs = valOf (find_concl (fn c => is_eq c andalso can (find_term (fn t => is_const t andalso
                       String.isSuffix "rep" (fst (dest_const t)) andalso String.isSubstring "itself" (fst (dest_const t)))) c
                       andalso is_abs (lhs c) andalso is_eq (body (lhs c)))) handle Option => truth;
val itself_abs_rep = valOf (find_concl (fn c => is_eq c andalso is_abs (lhs c) andalso is_comb (body (lhs c)) andalso
                       can (find_term (fn t => is_const t andalso String.isSubstring "itself" (fst (dest_const t)) andalso
                       String.isSuffix "abs" (fst (dest_const t)))) c andalso not (is_eq (body (lhs c))))) handle Option => truth;
val the_value_def = valOf (find_concl (fn c => is_eq c andalso is_const (lhs c) andalso fst (dest_const (lhs c)) = "the_value"))
                    handle Option => truth;

(* A theorem of base whose statement, its quantifiers stripped, is an instance of pat. *)
fun exact pat = case List.find (fn th => can (match_term pat) (concl (SPEC_ALL th))) base of
                    SOME th => th
                  | NONE => (print ("base has no theorem " ^ term_to_string pat ^ "\n"); truth);

(* HOL4's Omega library negates int_arith's elim_lt_coeffs1 and elim_lt_coeffs2 as it loads: -n < m * x and m * x < -n.
   Each follows from the positive lemma at -x, after negating both sides of both comparisons. *)
val int_lt_coeffs1 = exact ``~(m = Number_Natural_zero) ==>
  (HOL4_integer_int_5flt (HOL4_integer_int_5fof_5fnum n) (HOL4_integer_int_5fmul (HOL4_integer_int_5fof_5fnum m) x) <=> _)``;
val int_lt_coeffs2 = exact ``~(m = Number_Natural_zero) ==>
  (HOL4_integer_int_5flt (HOL4_integer_int_5fmul (HOL4_integer_int_5fof_5fnum m) x) (HOL4_integer_int_5fof_5fnum n) <=> _)``;
val int_lt_neg = exact ``HOL4_integer_int_5flt (HOL4_integer_int_5fneg x) (HOL4_integer_int_5fneg y) <=> HOL4_integer_int_5flt y x``;
val int_neg_rmul = exact ``HOL4_integer_int_5fneg (HOL4_integer_int_5fmul x y) = HOL4_integer_int_5fmul x (HOL4_integer_int_5fneg y)``;
val int_negneg = exact ``HOL4_integer_int_5fneg (HOL4_integer_int_5fneg x) = x``;
fun int_neg_tac lemma =
  strip_tac \\ ONCE_REWRITE_TAC [GSYM int_lt_neg] \\ PURE_REWRITE_TAC [int_negneg, int_neg_rmul]
  \\ MATCH_MP_TAC lemma \\ FIRST_ASSUM ACCEPT_TAC;

(* HOL4's ring normalizer's lemma: from a commutative semiring's axioms (add, mul, r0, r1, and pwr by its recursion), the
   equations it rewrites with. The laws of powers are by induction on the exponent. *)
val uid_def = exact ``Unwanted_id = _``;
val bit2_zero = exact ``HOL4_arithmetic_BIT2 Number_Natural_zero = _``;
val times_zero = exact ``Number_Natural_times m Number_Natural_zero = Number_Natural_zero``;
val times_suc = exact ``Number_Natural_times m (Number_Natural_suc n) = Number_Natural_plus m (Number_Natural_times m n)``;
fun has_var name (_, w) = List.exists (fn v => fst (dest_var v) = name) (free_vars w);
fun semiring_tac0 (g as (_, w)) =
 ((if has_var "pwr" g andalso has_var "mul" g andalso is_imp w then ALL_TAC else NO_TAC)
  \\ strip_tac
  \\ `!a b c d. mul (mul a b) (mul c d) = mul (mul a c) (mul b d)` by metis_tac []
  \\ `!p q x. mul (pwr x p) (pwr x q) = pwr x (Number_Natural_plus p q)` by (
       ho_match_mp_tac num_ind \\ conj_tac >- metis_tac [plus_zero] \\ metis_tac [plus_suc1])
  \\ `!q x y. pwr (mul x y) q = mul (pwr x q) (pwr y q)` by (ho_match_mp_tac num_ind \\ conj_tac \\ metis_tac [])
  \\ `!q p x. pwr (pwr x p) q = pwr x (Number_Natural_times p q)` by (
       ho_match_mp_tac num_ind \\ conj_tac >- metis_tac [times_zero] \\ metis_tac [times_suc])
  \\ PURE_REWRITE_TAC [uid_def] \\ BETA_TAC
  \\ PURE_REWRITE_TAC [bit2_zero, bit1_thm, bit0_zero]
  \\ rpt conj_tac \\ metis_tac []) g;
(* Metis needs more than the bridge's usual 10 s on some of the conjuncts. *)
fun semiring_tac g =
  let val old = !metisTools.limit
      val _ = metisTools.limit := {time = SOME 60.0, infs = NONE}
  in (semiring_tac0 g before metisTools.limit := old) handle e => (metisTools.limit := old; raise e) end;

val special_tactics = [
  int_neg_tac int_lt_coeffs1,
  int_neg_tac int_lt_coeffs2,
  semiring_tac,

  (* |- !e. ?f. f (:'a) = e *)
  rpt gen_tac \\ qexists_tac ‘\x. e’ \\ BETA_TAC \\ REFL_TAC,

  (* |- !P. P (:'a) ==> !ii. P ii, from the bijections: every value is abs (@y. T) *)
  rpt strip_tac
  \\ ‘ii = the_value’ suffices_by (disch_then SUBST1_TAC \\ first_assum ACCEPT_TAC)
  \\ ASSUME_TAC (BETA_RULE (AP_THM itself_abs_rep ``ii:'a itself``))
  \\ ASSUME_TAC (BETA_RULE (AP_THM itself_rep_abs (mk_comb (rator (rand (body (lhs (concl itself_abs_rep)))), ``ii:'a itself``))))
  \\ PURE_REWRITE_TAC [the_value_def]
  \\ metis_tac [],

  (* |- (!p m x. x IN p ==> RES_ABSTRACT p m x = m x) /\
        !p m1 m2. (!x. x IN p ==> m1 x = m2 x) ==> RES_ABSTRACT p m1 = RES_ABSTRACT p m2 *)
  PURE_REWRITE_TAC[res_abstract_def]
  \\ CONV_TAC(DEPTH_CONV BETA_CONV)
  \\ conj_tac \\ rpt strip_tac
  >- ASM_REWRITE_TAC[]
  \\ CONV_TAC FUN_EQ_CONV \\ BETA_TAC \\ gen_tac
  \\ ASM_CASES_TAC ``(x:'a) IN p``
  \\ ASM_REWRITE_TAC[]
  \\ RES_TAC,

  (* |- !t1 t2. ?fn. fn T = t1 /\ fn F = t2 *)
  rpt gen_tac
  \\ qexists_tac`\b. if b then t1 else t2`
  \\ CONV_TAC(DEPTH_CONV BETA_CONV)
  \\ PURE_REWRITE_TAC[if_T,if_F]
  \\ conj_tac \\ REFL_TAC,

  (* |- !x f. ?!fn1. fn1 [] = x /\ !h t. fn1 (h::t) = f (fn1 t) h t *)
  rpt gen_tac
  \\ CONV_TAC(HO_REWR_CONV ex_unique_thm)
  \\ conj_tac >- (
       Q.ISPECL_THEN[`x`,`\h t a. f a h t`]strip_assume_tac list_rec
       \\ qexists_tac`fn`
       \\ first_x_assum (fn th => conj_tac >- MATCH_ACCEPT_TAC th)
       \\ first_x_assum (MATCH_ACCEPT_TAC o BETA_RULE) )
  \\ rpt gen_tac \\ strip_tac
  \\ PURE_REWRITE_TAC[GSYM fun_eq_thm]
  \\ ho_match_mp_tac list_ind
  \\ rpt VAR_EQ_TAC
  \\ conj_tac >- (first_assum MATCH_ACCEPT_TAC)
  \\ rpt strip_tac
  \\ rpt (last_x_assum(qspecl_then[`h`,`x`]mp_tac))
  \\ pop_assum SUBST_ALL_TAC
  \\ disch_then(SUBST_ALL_TAC o SYM)
  \\ disch_then (MATCH_ACCEPT_TAC),

  (* |- !f g. ?!h. h o INL = f /\ h o INR = g *)
  rpt gen_tac
  \\ CONV_TAC(HO_REWR_CONV ex_unique_thm)
  \\ PURE_REWRITE_TAC[o_def]
  \\ PURE_REWRITE_TAC[GSYM fun_eq_thm]
  \\ CONV_TAC(DEPTH_CONV BETA_CONV)
  \\ rpt strip_tac
  >- ( qexists_tac`Data_Sum_case_left_right f g`
    \\ PURE_REWRITE_TAC sum_case_thms
    \\ PURE_REWRITE_TAC[fun_eq_thm]
    \\ conj_tac \\ REFL_TAC )
  \\ Q.ISPEC_THEN`x`FULL_STRUCT_CASES_TAC sum_cases
  >- ( rpt(first_x_assum(qspec_then`a`SUBST_ALL_TAC))
    \\ REFL_TAC)
  \\ rpt(first_x_assum(qspec_then`b`SUBST_ALL_TAC))
  \\ REFL_TAC,

  (* |- !P t. (!x. x = t ==> P x) ==> $? P *)
  (* base's ? is defined as (\p. !q. (!x. p x ==> q) ==> q) here, not by select as in the base HOL4 wrote this for *)
  PURE_REWRITE_TAC[forall_eq,ex_def]
  \\ CONV_TAC(DEPTH_CONV BETA_CONV)
  \\ rpt strip_tac
  \\ first_x_assum (MATCH_MP_TAC o SPEC ``t:'a``)
  \\ first_assum ACCEPT_TAC,

  (* |- transitiveClosure = (\R a b. !P. (!x y. R x y ==> P x y) /\ (!x y z. P x y /\ P y z ==> P x z) ==> P a b) *)
  PURE_REWRITE_TAC[GSYM fun_eq_thm]
  \\ PURE_REWRITE_TAC[tc_def,bigIntersect_thm,mem_fromPred]
  \\ CONV_TAC(DEPTH_CONV BETA_CONV)
  \\ Ho_Rewrite.PURE_REWRITE_TAC[ex_imp]
  \\ PURE_REWRITE_TAC[subrelation_thm,transitive_thm]
  \\ PURE_ONCE_REWRITE_TAC[GSYM and_imp_intro]
  \\ Ho_Rewrite.PURE_REWRITE_TAC[forall_eq2]
  \\ rpt gen_tac
  \\ PURE_REWRITE_TAC[GSYM and_imp_intro]
  \\ REFL_TAC,

  (* |- () = @x. T *)
  PURE_ONCE_REWRITE_TAC[one_thm] \\ REFL_TAC,

  (* |- !f g. f = g, for f g into the unit type *)
  rpt gen_tac
  \\ PURE_REWRITE_TAC[GSYM fun_eq_thm]
  \\ gen_tac
  \\ PURE_ONCE_REWRITE_TAC[one_thm] \\ REFL_TAC,

  (* |- Relation.empty = (\x y. F) *)
  PURE_REWRITE_TAC[GSYM fun_eq_thm,EQF_INTRO (SPEC_ALL empty_thm)]
  \\ CONV_TAC (DEPTH_CONV BETA_CONV)
  \\ rpt gen_tac \\ REFL_TAC,

  (* |- bit1 = (\n. n + (n + SUC 0)) *)
  PURE_REWRITE_TAC[GSYM fun_eq_thm,bit1_thm,plus_suc]
  \\ CONV_TAC(DEPTH_CONV BETA_CONV)
  \\ gen_tac
  \\ AP_TERM_TAC
  \\ qid_spec_tac`x`
  \\ ho_match_mp_tac num_ind
  \\ PURE_REWRITE_TAC[bit0_zero,bit0_suc,plus_zero,plus_suc1]
  \\ conj_tac >- REFL_TAC
  \\ gen_tac
  \\ disch_then SUBST_ALL_TAC
  \\ PURE_REWRITE_TAC[plus_suc]
  \\ REFL_TAC,

  (* |- $< = (\m n. ?P. (!n. P (SUC n) ==> P n) /\ P m /\ ~P n) *)
  PURE_REWRITE_TAC[GSYM fun_eq_thm]
  \\ qx_genl_tac[`a`,`b`]
  \\ CONV_TAC(DEPTH_CONV BETA_CONV)
  \\ match_mp_tac (PURE_REWRITE_RULE[and_imp_intro] imp_antisym_ax)
  \\ conj_tac \\ strip_tac
  >- (
    qexists_tac`\x. Number_Natural_less x b`
    \\ CONV_TAC(DEPTH_CONV BETA_CONV)
    \\ reverse conj_tac
    >- (
      conj_tac >- (first_assum ACCEPT_TAC)
      \\ MATCH_ACCEPT_TAC less_refl )
    \\ gen_tac
    \\ Q.ISPEC_THEN`b`FULL_STRUCT_CASES_TAC num_cases
    >- (
      PURE_REWRITE_TAC[EQF_INTRO (SPEC_ALL less_zero)]
      \\ disch_then ACCEPT_TAC)
    \\ PURE_REWRITE_TAC[less_suc_suc]
    \\ strip_tac
    \\ match_mp_tac less_trans
    \\ qexists_tac`n'`
    \\ conj_tac >- (first_assum ACCEPT_TAC)
    \\ MATCH_ACCEPT_TAC less_suc )
  \\ `!n. Number_Natural_less n a ==> P n`
  by (
    qpat_x_assum`P a`mp_tac
    \\ qid_spec_tac`a`
    \\ ho_match_mp_tac num_ind
    \\ conj_tac
    >- (
      PURE_REWRITE_TAC[EQF_INTRO (SPEC_ALL less_zero)]
      \\ ntac 2 strip_tac
      \\ CONV_TAC(REWR_CONV F_imp))
    \\ rpt strip_tac
    \\ `P a` by (first_x_assum(fn th => (first_x_assum match_mp_tac \\
                                         first_assum ACCEPT_TAC)))
    \\ `!n. Number_Natural_less n a ==> P n`
           by (first_x_assum match_mp_tac \\ first_assum ACCEPT_TAC)
    \\ first_x_assum(assume_tac o CONV_RULE(REWR_CONV less_lesseq))
    \\ first_x_assum(strip_assume_tac o CONV_RULE(REWR_CONV less_or_eq))
    >- (
      first_x_assum match_mp_tac
      \\ first_assum ACCEPT_TAC)
    \\ VAR_EQ_TAC
    \\ first_assum ACCEPT_TAC )
  \\ qspecl_then[`a`,`b`]strip_assume_tac trichotomy
  >- (
    qspec_then`Number_Natural_less a b`(match_mp_tac o EQT_ELIM) F_imp
    \\ qspec_then`~(P b)`(match_mp_tac o UNDISCH) F_IMP2
    \\ PURE_REWRITE_TAC[not_not]
    \\ first_x_assum match_mp_tac
    \\ first_assum ACCEPT_TAC )
  \\ VAR_EQ_TAC
  \\ first_x_assum(assume_tac o EQF_INTRO)
  \\ first_x_assum(fn th => (first_x_assum(mp_tac o EQ_MP th)))
  \\ PURE_REWRITE_TAC[F_imp],

  (* |- FILTER's two equations *)
  conj_tac >- MATCH_ACCEPT_TAC filter_nil
  \\ MATCH_ACCEPT_TAC filter_cons,

  (* |- UNZIP's two equations *)
  conj_tac >- MATCH_ACCEPT_TAC unzip_nil
  \\ PURE_REWRITE_TAC[unzip_cons]
  \\ rpt gen_tac
  \\ conj_tac
  \\ MATCH_ACCEPT_TAC(GSYM unpair)];

(* A case constant's equation with a value, (case x of ... = v) <=> the ways x can be built that lead to v: on the cases of x,
   by its case clauses, its constructors' distinctness and injectivity. *)
fun case_eq_tac name cases ths (g as (_, w)) =
  let val t = lhs (lhs w)
      val (c, args) = strip_comb t
      val _ = if is_const c andalso fst (dest_const c) = name then () else raise Fail "not this case constant"
  in (STRIP_ASSUME_TAC (ISPEC (hd args) cases) \\ asm_rewrite_tac ths \\ metis_tac ths) g end;
val cv_ind = exact ``(!m. P (HOL4_cv_Num m)) /\ (!c d. P c /\ P d ==> P (HOL4_cv_Pair c d)) ==> !c. P c``;
val cv_cases = prove (``!c. (?n. c = HOL4_cv_Num n) \/ ?a b. c = HOL4_cv_Pair a b``, ho_match_mp_tac cv_ind \\ metis_tac [])
               handle _ => truth;
val cv_case_ths = [exact ``(!n nmf prf. HOL4_cv_cv_5fCASE (HOL4_cv_Num n) nmf prf = nmf n) /\ _``,
                   exact ``~(HOL4_cv_Num n = HOL4_cv_Pair c d)``, exact ``(HOL4_cv_Num m = HOL4_cv_Num n) <=> (m = n)``,
                   exact ``(HOL4_cv_Pair c d = HOL4_cv_Pair e f) <=> (c = e) /\ (d = f)``];
val cv_case_ths = cv_case_ths @ [GSYM (List.nth (cv_case_ths, 1))] handle _ => cv_case_ths;
val sum_case_ths = [exact ``(!x f f1. HOL4_sum_sum_5fCASE (Data_Sum_left x) f f1 = f x) /\ _``,
                    exact ``~(Data_Sum_left a = Data_Sum_right b)``,
                    exact ``(!a b. (Data_Sum_left a = Data_Sum_left b) <=> (a = b)) /\ _``];
val sum_case_ths = sum_case_ths @ [GSYM (List.nth (sum_case_ths, 1))] handle _ => sum_case_ths;
val one_case_thm = exact ``HOL4_one_one_5fCASE u x = x``;
(* HOL4 specifies bool's itself_case, and no article defines it: as RES_ABSTRACT, defined here, and only where a proof cites
   it does certificates/chain.py make it the definition, which the reader accepts only for a constant nothing has defined. *)
val itself_case_def = mk_thm ([], ``itself_case = \(i:'a itself) (b:'b). b``);
val case_tactics = [
  case_eq_tac "HOL4_cv_cv_5fCASE" cv_cases cv_case_ths,
  case_eq_tac "HOL4_sum_sum_5fCASE" sum_cases sum_case_ths,
  (fn g as (_, w) => if can (find_term (fn t => is_const t andalso fst (dest_const t) = "HOL4_one_one_5fCASE")) w
                     then (rewrite_tac [one_case_thm] \\ metis_tac [one_thm]) g else NO_TAC g),
  (fn g as (_, w) => if can (find_term (fn t => is_const t andalso fst (dest_const t) = "itself_case")) w
                     then (PURE_REWRITE_TAC [itself_case_def] \\ BETA_TAC \\ gen_tac \\ REFL_TAC) g else NO_TAC g)];
(* ~(a = b) from a conjunct of one of base's theorems, ~(b = a): a datatype's distinctness, stated the other way round. *)
fun neq_sym_tac (g as (_, w)) =
  let val (a, b) = dest_eq (dest_neg w)
      val flipped = mk_neg (mk_eq (b, a))
      val th = valOf (List.find (fn th => aconv (concl th) flipped) (List.concat (map CONJUNCTS base)))
  in ACCEPT_TAC (CONV_RULE (RAND_CONV SYM_CONV) th) g end;
(* HOL4 defines bool's RES_SELECT, and no article does: as RES_ABSTRACT, defined here by HOL4's own definition, and only where a
   proof cites it does certificates/chain.py make it the definition, which the reader accepts only for a constant nothing has
   defined. *)
val res_select_def = mk_thm ([], ``RES_SELECT = \(p:'a -> bool) m. @x. x IN p /\ m x``);
fun res_select_tac (g as (_, w)) =
  if can (find_term (fn t => is_const t andalso fst (dest_const t) = "RES_SELECT")) w
  then (PURE_REWRITE_TAC [res_select_def] \\ BETA_TAC \\ rpt gen_tac \\ REFL_TAC) g else NO_TAC g;
(* Any datatype's case theorem, !f. f (T_CASE x ...) <=> (?a. x = C a /\ f (...)) \/ ..., as HOL4's TypeBase states it: by
   cases on x, with base's theorems about T's constructors (its nchotomy, case equations, distinctness and injectivity, which
   mention nothing the goal does not). *)
fun gen_case_tac (g as (_, w)) =
  let
    val (_, body) = dest_forall w
    val (c, args) = strip_comb (rand (lhs body))
    val _ = if is_const c andalso String.isSuffix "_5fCASE" (fst (dest_const c)) then () else raise Fail "not a case"
    val x = hd args
    val ty = type_of x
    val conjs = List.concat (map (map SPEC_ALL o CONJUNCTS o SPEC_ALL) (List.filter (null o hyp) base))
    (* T's case clauses: c applied to a constructor *)
    val clauses = List.filter (fn th => let val (f, xs) = strip_comb (lhs (concl th)) in
                                          same_const f c andalso type_of (hd xs) = ty end handle _ => false) conjs
    (* its constructors' distinctness, both ways round, and injectivity *)
    fun at_ty t = type_of t = ty
    val distinct = List.filter (fn th => let val (l, r) = dest_eq (dest_neg (concl th)) in
                                           at_ty l andalso not (is_var l) andalso not (is_var r) end handle _ => false) conjs
    val inj = List.filter (fn th => let val (l, _) = dest_eq (concl th) val (a, b) = dest_eq l in
                                      at_ty a andalso not (is_var a) andalso not (is_var b) end handle _ => false) conjs
    val ths = clauses @ distinct @ map GSYM distinct @ inj
    (* its nchotomy: each disjunct, x = C a1 .. an under its existentials (not, say, an enumeration's x = num2T n /\ n < k) *)
    fun nchotomy th = let val (v, b) = dest_forall (concl th) in
                        null (hyp th) andalso type_of v = ty andalso
                        List.all (fn d => let val (l, _) = dest_eq (snd (strip_exists d)) in aconv l v end) (strip_disj b)
                      end handle _ => false
    (* or, where base states none, one from the constructors the case clauses name, by the datatype's induction *)
    fun derived () =
      let
        val pats = map (fn th => hd (snd (strip_comb (lhs (concl th))))) clauses
        val v = variant (free_vars w) (mk_var ("x", ty))
        val st = mk_forall (v, list_mk_disj (map (fn p => list_mk_exists (free_vars p, mk_eq (v, p))) pats))
        fun induction th = let val c = snd (dest_imp (snd (strip_forall (concl th)))) in
                             null (hyp th) andalso type_of (fst (dest_forall c)) = ty end handle _ => false
        val ind = valOf (List.find induction base)
      in TAC_PROOF (([], st), ho_match_mp_tac ind \\ rpt strip_tac \\ metis_tac []) end
    val nch = case List.find nchotomy base of SOME th => th | NONE => derived ()
  in (gen_tac \\ STRIP_ASSUME_TAC (ISPEC x nch) \\ POP_ASSUM SUBST_ALL_TAC \\ SIMP_TAC bool_ss ths) g end;
(* A datatype's size equations as HOL4's DataSize states them for the theories that use it: through list_size, option_size and
   pair_size, where the datatype's own article states them through auxiliaries, such as shape1_size for a list of shapes.
   DataSize's own proof: by the datatype's induction, each auxiliary is the measure its type has; then base's equations,
   rewritten with that. *)
local
  fun eqn_head c = fst (strip_comb (lhs (snd (strip_forall c))))
  fun heads th = map eqn_head (strip_conj (concl th))
  fun arg_ty f = fst (dom_rng (type_of f))
  fun bridge_const n = prim_mk_const {Thy = "nanofahr_bridge", Name = n}
  fun same_head a b = same_const (fst (strip_comb a)) (fst (strip_comb b))
in
fun size_setup w =
  let
    val ghs = map eqn_head (strip_conj w)
    val S = valOf (List.find (fn th => null (hyp th) andalso
              (let val hs = heads th in List.exists (same_const (hd ghs)) hs andalso
                                       List.exists (fn h => not (List.exists (same_const h) ghs)) hs end
               handle _ => false)) base)
    val sconjs = strip_conj (concl S)
    val numty = type_of (lhs (snd (strip_forall (hd sconjs))))
    val rators = List.foldl (fn (c, acc) => let val r = rator (lhs (snd (strip_forall c))) in
                                              if List.exists (same_head r) acc then acc else acc @ [r] end) [] sconjs
    val main = List.filter (fn r => List.exists (same_const (fst (strip_comb r))) ghs) rators
    fun measure ty =
      case List.find (fn r => arg_ty r = ty) main of
          SOME r => r
        | NONE =>
          (case (SOME (dest_type ty) handle HOL_ERR _ => NONE) of
               SOME ("Data_List_list", [t]) => mk_icomb (bridge_const "HOL4_list_list_5fsize", measure t)
             | SOME ("Data_Option_option", [t]) => mk_icomb (bridge_const "HOL4_basicSize_option_5fsize", measure t)
             | SOME ("Data_Pair_prod", [a, b]) => list_mk_icomb (bridge_const "HOL4_basicSize_pair_5fsize", [measure a, measure b])
             | _ => (* what base's equations measure a value of this type by *)
               rator (hd (find_terms (fn t => is_comb t andalso is_var (rand t) andalso type_of (rand t) = ty andalso
                                              type_of t = numty andalso
                                              not (List.exists (same_head t) rators)) (concl S))))
    fun eq r = let val x = variant (free_vars r) (mk_var ("x", arg_ty r)) in
                 mk_forall (x, mk_eq (mk_comb (r, x), mk_comb (measure (arg_ty r), x))) end
    val eqs = list_mk_conj (map eq rators)
    val tys = map arg_ty rators
    val ind = valOf (List.find (fn th => null (hyp th) andalso
                (let val c = snd (dest_imp (snd (strip_forall (concl th)))) in
                   map (type_of o fst o dest_forall) (strip_conj c) = tys end handle _ => false)) base)
    val combs = List.mapPartial (fn n => SOME (bridge_const n) handle _ => NONE)
                  ["HOL4_list_list_5fsize", "HOL4_basicSize_option_5fsize", "HOL4_basicSize_pair_5fsize"]
    (* the list, option and pair measures' equations, at each constructor: the first base states for each (not their
       definitions, which would unfold them, nor a second form of an equation) *)
    val rules0 = List.filter (fn th => null (hyp th) andalso
                   (let val hs = heads th in not (null hs) andalso List.all (fn h => List.exists (same_const h) combs) hs end
                    handle _ => false)) base
    fun key th = let val l = lhs (concl th) in (fst (dest_const (fst (strip_comb l))), fst (dest_const (fst (strip_comb (rand l))))) end
    val rules = List.foldl (fn (th, acc) => (case (SOME (key th) handle _ => NONE) of
                                                 SOME k => if List.exists (fn t => key t = k) acc then acc else acc @ [th]
                                               | NONE => acc))
                  [] (List.concat (map (map SPEC_ALL o CONJUNCTS o SPEC_ALL) rules0))
    (* 0 + m = m and m + 0 = m, as DataSize uses them *)
    val adds = List.filter (fn th =>
                 let val (l, r) = dest_eq (concl th) val (c, [a, b]) = strip_comb l in
                   is_var r andalso type_of r = numty andalso is_const c andalso
                   ((aconv a r andalso is_const b) orelse (aconv b r andalso is_const a)) end handle _ => false)
                 (List.concat (map (CONJUNCTS o SPEC_ALL) base) |> map SPEC_ALL)
  in (S, eqs, ind, rules, adds) end
fun size_tac (g as (_, w)) =
  let
    val (S, eqs, ind, rules, adds) = size_setup w
    val th1 = TAC_PROOF (([], eqs), ho_match_mp_tac ind \\ TRY (PURE_REWRITE_TAC [uid_def]) \\ TRY BETA_TAC \\ REWRITE_TAC (BETA_RULE (PURE_REWRITE_RULE [uid_def] S) :: rules @ adds) \\ rpt (CHANGED_TAC BETA_TAC)
                                    \\ rpt strip_tac \\ ASSUM_LIST REWRITE_TAC)
    val useful = List.filter (fn th => let val (l, r) = dest_eq (concl (SPEC_ALL th)) in not (aconv l r) end) (CONJUNCTS th1)
  in REWRITE_TAC [REWRITE_RULE useful S] g end
end;
val special_tactics = special_tactics @ case_tactics @ [gen_case_tac, size_tac, neq_sym_tac, res_select_tac];

(* The reals' proofs, in bridge-reals.sml: only where base has OpenTheory's reals, since they are stated in its names. *)
val real_tactics = ref ([] : tactic list);
val _ = if is_const (Parse.Term `Number_Real__3c_3d`) then use "bridge-reals.sml" else ();
val special_tactics = special_tactics @ !real_tactics;
fun by_special g = tryfind (fn tac => TAC_PROOF (([], g), tac)) special_tactics;
