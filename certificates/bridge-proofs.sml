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

val special_tactics = [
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

fun by_special g = tryfind (fn tac => TAC_PROOF (([], g), tac)) special_tactics;
