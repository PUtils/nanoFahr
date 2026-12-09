(* arm8Backend's equations, for any target. CakeML's backend_<t> (compiler/backend/cv_compute) defines each backend function again with
   <t>_config put in for the assembler configuration, so that cv_compute can evaluate it. prove_eqs {target = t, conf = c, conf_def}
   proves each specialised function f_t equal to f at c, in the order backend_asmLib defines them, and saves it as f_t_eq in the theory
   being built. arm8Backend has the same proofs written out for Arm64. *)
structure targetBackendLib :> targetBackendLib =
struct
open preamble;

fun prove_eqs {target, conf = asm_conf, conf_def} =
  let
    val thy = "backend_" ^ target
    val suffix = "_" ^ target
    (* What backend_asmLib simplifies with: each field of the configuration. *)
    val fields = TypeBase.accessors_of (type_of asm_conf)
      |> map (rator o fst o dest_eq o concl o SPEC_ALL)
      |> map (fn tm => mk_icomb (tm, asm_conf))
      |> map (fn tm => SIMP_CONV (srw_ss()) [conf_def] tm)
      |> LIST_CONJ
    (* The goal for one function f: for all arguments, with the configuration c being asm_conf, f c ... = f_t ..., with the
       original's definition in one-line form and the specialised one's as an equation. *)
    fun setup gen0 = let
      val th1 = gen0 |> DefnBase.one_line_ify NONE |> SPEC_ALL
      val (_, args) = th1 |> concl |> lhs |> strip_comb
      val cv = first (fn tm => is_var tm andalso can (match_term tm) asm_conf) args
      val th1 = INST_TYPE (snd (match_term cv asm_conf)) th1
      val (f, args) = th1 |> concl |> lhs |> strip_comb
      val cv = first (fn tm => type_of tm = type_of asm_conf) args
      val rest = filter (fn a => not (aconv a cv)) args
      val fname = fst (dest_const f)
      val spec = prim_mk_const {Thy = thy, Name = fname ^ suffix}
      val spec = inst (match_type (type_of spec) (type_of (list_mk_abs (rest, mk_var ("z", type_of (lhs (concl th1))))))) spec
                 handle HOL_ERR _ => spec
      val sd = DB.fetch thy (fname ^ suffix ^ "_def") |> SPEC_ALL
      val spec_def = if is_eq (concl sd) then sd else if is_neg (concl sd) then EQF_INTRO sd else EQT_INTRO sd
      val goal = list_mk_forall (args, mk_imp (mk_eq (cv, asm_conf), mk_eq (lhs (concl th1), list_mk_comb (spec, rest))))
      in (fname, goal, th1, spec_def) end
    fun ind_of gen0 = let
      val (c, _) = strip_comb (lhs (concl (SPEC_ALL (CONJUNCT1 (SPEC_ALL gen0) handle HOL_ERR _ => gen0))))
      val {Thy, Name, ...} = dest_thy_const c
      in SOME (DB.fetch Thy (Name ^ "_ind")) handle HOL_ERR _ => NONE end
    val eqs = ref ([] : thm list)
    (* f c x1 .. xn = f_t x1 .. xn, and the same with trailing arguments dropped, for partial applications such as MAP (f c a). *)
    fun etas th = let
      val (l, _) = dest_eq (concl th)
      val (_, a) = dest_comb l
      in if is_var a then th :: (etas (EXT (GEN a th)) handle HOL_ERR _ => []) else [th] end
      handle HOL_ERR _ => [th]
    fun unfold (th1, spec_def) = CONV_TAC (LAND_CONV (REWR_CONV th1)) >> CONV_TAC (RAND_CONV (REWR_CONV spec_def))
    fun ss () = fields :: combinTheory.o_DEF :: LET_THM :: !eqs
    fun ss2 () = fields :: combinTheory.o_DEF :: !eqs
    fun close1 () = gvs (ss ()) >> rpt (CASE_TAC >> gvs (ss ())) >> rw[] >> gvs (ss ())
    fun close2 () = gvs (ss2 ()) >> rpt ((CASE_TAC ORELSE pairarg_tac) >> gvs (ss2 ())) >> rw[] >> gvs (ss2 ())
    (* By the original's own induction, or none if it is not recursive. *)
    fun default_tac gen0 x = let
      val start = case ind_of gen0 of SOME ind => ho_match_mp_tac ind | NONE => rpt gen_tac
      val pre = start >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> unfold x
      in (pre >> close1 () >> NO_TAC) ORELSE (pre >> close2 ()) end
    (* enc_lines_again's induction splits a pair, and remove_labels_loop's speaks of lab_to_target's enc_secs_again: plain inductions. *)
    fun lines_tac x =
      rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> MAP_EVERY qid_spec_tac [`pos'`, `v`] >>
      Induct_on `v0` >> rpt gen_tac >> unfold x >> close1 ()
    fun clock_tac x = Induct >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> unfold x >> close1 ()
    fun prove_eq (gen0, tac) = let
      val (fname, goal, th1, spec_def) = setup gen0
      val th = TAC_PROOF (([], goal), tac (th1, spec_def)) |> SIMP_RULE bool_ss [] |> SPEC_ALL
      val _ = eqs := etas th @ !eqs
      in save_thm (fname ^ suffix ^ "_eq", GEN_ALL th) end
    fun d gen0 = (gen0, default_tac gen0)
  in
    map prove_eq
      [d word_instTheory.inst_select_exp_def, d word_instTheory.inst_select_def, d word_allocTheory.get_forced_def,
       d backend_asmTheory.enc_line_def, d backend_asmTheory.enc_sec_def, d backend_asmTheory.enc_sec_list_def,
       (backend_asmTheory.enc_lines_again_def, lines_tac), d backend_asmTheory.enc_secs_again_def,
       d asmTheory.reg_ok_def, d asmTheory.fp_reg_ok_def, d asmTheory.fp_ok_def, d asmTheory.reg_imm_ok_def,
       d asmTheory.arith_ok_def, d asmTheory.inst_ok_def, d asmTheory.cmp_ok_def, d asmTheory.asm_ok_def,
       d lab_to_targetTheory.line_ok_light_def, d lab_to_targetTheory.sec_ok_light_def,
       (backend_asmTheory.remove_labels_loop_def, clock_tac),
       d backend_asmTheory.remove_labels_def, d backend_asmTheory.compile_lab_def, d backend_asmTheory.lab_to_target_def,
       d backend_asmTheory.from_lab_def, d backend_asmTheory.from_stack_def,
       d word_to_stackTheory.comp_def, d word_to_stackTheory.compile_prog_def, d word_to_stackTheory.compile_word_to_stack_def,
       d (backend_asmTheory.from_word_def |> REWRITE_RULE [word_to_stackTheory.compile_def]), d backend_asmTheory.word_alloc_inlogic_def,
       d backend_asmTheory.each_inlogic_def, d backend_asmTheory.word_to_word_inlogic_def, d backend_asmTheory.from_word_0_def]
  end;

end
