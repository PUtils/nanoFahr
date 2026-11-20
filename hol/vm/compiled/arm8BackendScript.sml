(* CakeML's Arm64 backend, as evaluated, is CakeML's backend. backend_arm8 (compiler/backend/cv_compute) defines each backend function
   again with arm8_config put in for the assembler configuration, so that cv_compute can evaluate it, and keeps the link to the
   original only for the CakeML compiler as a whole (compile_cake_arm8_thm). A Pancake program enters the backend at from_word_0,
   for which there is none. This theory proves each specialised function equal to the original at arm8_config, in the order
   backend_asmLib defines them, and from that the lemma nfrunCompiled needs: what from_word_0_arm8 gives for a Pancake program is
   what compile_prog_max, the function pan_to_target_compile_semantics is stated for, gives. *)
Theory arm8Backend
Ancestors
  backend_arm8 backend backend_asm pan_to_targetProof arm8_target
Libs
  preamble

val asm_conf = ``arm8_config``;

(* What backend_asmLib simplifies with: each field of arm8_config. *)
val fields = TypeBase.accessors_of (type_of asm_conf)
  |> map (rator o fst o dest_eq o concl o SPEC_ALL)
  |> map (fn tm => mk_icomb (tm, asm_conf))
  |> map (fn tm => SIMP_CONV (srw_ss()) [arm8_targetTheory.arm8_config_def] tm)
  |> LIST_CONJ;

(* The goal for one function f: for all arguments, with the configuration c being arm8_config, f c ... = f_arm8 ..., with the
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
  val spec = prim_mk_const {Thy = "backend_arm8", Name = fname ^ "_arm8"}
  val spec = inst (match_type (type_of spec) (type_of (list_mk_abs (rest, mk_var ("z", type_of (lhs (concl th1))))))) spec
             handle HOL_ERR _ => spec
  val sd = DB.fetch "backend_arm8" (fname ^ "_arm8_def") |> SPEC_ALL
  val spec_def = if is_eq (concl sd) then sd else if is_neg (concl sd) then EQF_INTRO sd else EQT_INTRO sd
  val goal = list_mk_forall (args, mk_imp (mk_eq (cv, asm_conf), mk_eq (lhs (concl th1), list_mk_comb (spec, rest))))
  in (fname, goal, th1, spec_def) end;

fun ind_of gen0 = let
  val (c, _) = strip_comb (lhs (concl (SPEC_ALL (CONJUNCT1 (SPEC_ALL gen0) handle HOL_ERR _ => gen0))))
  val {Thy, Name, ...} = dest_thy_const c
  in SOME (DB.fetch Thy (Name ^ "_ind")) handle HOL_ERR _ => NONE end;

val eqs = ref ([] : thm list);

(* f c x1 .. xn = f_arm8 x1 .. xn, and the same with trailing arguments dropped, for partial applications such as MAP (f c a). *)
fun etas th = let
  val (l, _) = dest_eq (concl th)
  val (_, a) = dest_comb l
  in if is_var a then th :: (etas (EXT (GEN a th)) handle HOL_ERR _ => []) else [th] end
  handle HOL_ERR _ => [th];

fun unfold (th1, spec_def) = CONV_TAC (LAND_CONV (REWR_CONV th1)) >> CONV_TAC (RAND_CONV (REWR_CONV spec_def));
fun ss () = fields :: combinTheory.o_DEF :: LET_THM :: !eqs;
fun ss2 () = fields :: combinTheory.o_DEF :: !eqs;
fun close1 () = gvs (ss ()) >> rpt (CASE_TAC >> gvs (ss ())) >> rw[] >> gvs (ss ());
fun close2 () = gvs (ss2 ()) >> rpt ((CASE_TAC ORELSE pairarg_tac) >> gvs (ss2 ())) >> rw[] >> gvs (ss2 ());

(* By the original's own induction, or none if it is not recursive. *)
fun default_tac gen0 x = let
  val start = case ind_of gen0 of SOME ind => ho_match_mp_tac ind | NONE => rpt gen_tac
  val pre = start >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> unfold x
  in (pre >> close1 () >> NO_TAC) ORELSE (pre >> close2 ()) end;

(* enc_lines_again's induction splits a pair, and remove_labels_loop's speaks of lab_to_target's enc_secs_again: plain inductions. *)
fun lines_tac x =
  rpt gen_tac >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> MAP_EVERY qid_spec_tac [`pos'`, `v`] >>
  Induct_on `v0` >> rpt gen_tac >> unfold x >> close1 ();
fun clock_tac x = Induct >> rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> unfold x >> close1 ();

fun prove_eq (gen0, tac) = let
  val (fname, goal, th1, spec_def) = setup gen0
  val th = TAC_PROOF (([], goal), tac (th1, spec_def)) |> SIMP_RULE bool_ss [] |> SPEC_ALL
  val _ = eqs := etas th @ !eqs
  in save_thm (fname ^ "_arm8_eq", GEN_ALL th) end;

fun d gen0 = (gen0, default_tac gen0);

val _ = map prove_eq
  [d word_instTheory.inst_select_exp_def, d word_instTheory.inst_select_def, d word_allocTheory.get_forced_def,
   d backend_asmTheory.enc_line_def, d backend_asmTheory.enc_sec_def, d backend_asmTheory.enc_sec_list_def, (backend_asmTheory.enc_lines_again_def, lines_tac), d backend_asmTheory.enc_secs_again_def,
   d asmTheory.reg_ok_def, d asmTheory.fp_reg_ok_def, d asmTheory.fp_ok_def, d asmTheory.reg_imm_ok_def,
   d asmTheory.arith_ok_def, d asmTheory.inst_ok_def, d asmTheory.cmp_ok_def, d asmTheory.asm_ok_def,
   d lab_to_targetTheory.line_ok_light_def, d lab_to_targetTheory.sec_ok_light_def, (backend_asmTheory.remove_labels_loop_def, clock_tac),
   d backend_asmTheory.remove_labels_def, d backend_asmTheory.compile_lab_def, d backend_asmTheory.lab_to_target_def, d backend_asmTheory.from_lab_def, d backend_asmTheory.from_stack_def,
   d word_to_stackTheory.comp_def, d word_to_stackTheory.compile_prog_def, d word_to_stackTheory.compile_word_to_stack_def,
   d (backend_asmTheory.from_word_def |> REWRITE_RULE [word_to_stackTheory.compile_def]), d backend_asmTheory.word_alloc_inlogic_def, d backend_asmTheory.each_inlogic_def,
   d backend_asmTheory.word_to_word_inlogic_def, d backend_asmTheory.from_word_0_def];

val from_word_0_arm8_eq = DB.fetch "arm8Backend" "from_word_0_arm8_eq";

(* ---- From backend_asm's from_word_0 to backend's: backend_asm's own lemmas, which it keeps local, restated ---- *)

Theorem from_lab_thm[local]:
  backend_asm$from_lab asm_conf c names p bm =
  SOME (bytes,bytes_len,bm1,bm1_len,ffi_names,shmem_len,syms,conf_str) ⇒
  ∃c1.
    backend$from_lab asm_conf c names p bm = SOME (bytes,bm1,c1) ∧
    ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧
    syms = c1.symbols ∧ LENGTH bytes = bytes_len ∧ LENGTH bm1 = bm1_len ∧
    LENGTH c1.lab_conf.shmem_extra = shmem_len ∧ conf_str = encode_backend_config c1
Proof
  gvs [backend_asmTheory.from_lab_def,backendTheory.from_lab_def]
  \\ gvs [backend_asmTheory.attach_bitmaps_def |> DefnBase.one_line_ify NONE, AllCaseEqs()] \\ rw []
  \\ gvs [backend_asmTheory.compile_lab_def,backend_asmTheory.lab_to_target_def,
          lab_to_targetTheory.compile_def, lab_to_targetTheory.compile_lab_def]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ pop_assum kall_tac
  \\ gvs [AllCaseEqs()]
  \\ rpt (pairarg_tac \\ gvs [])
  \\ gvs [backendTheory.attach_bitmaps_def]
QED

Theorem from_stack_thm[local]:
  backend_asm$from_stack asm_conf c names p bm =
  SOME (bytes,bytes_len,bm1,bm1_len,ffi_names,shmem_len,syms,conf_str) ⇒
  ∃c1.
    backend$from_stack asm_conf c names p bm = SOME (bytes,bm1,c1) ∧
    ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) ∧
    syms = c1.symbols ∧ LENGTH bytes = bytes_len ∧ LENGTH bm1 = bm1_len ∧
    LENGTH c1.lab_conf.shmem_extra = shmem_len ∧ conf_str = encode_backend_config c1
Proof
  gvs [backend_asmTheory.from_stack_def,backendTheory.from_stack_def] \\ rw []
  \\ drule from_lab_thm \\ strip_tac \\ gvs []
QED

Theorem word_to_word_inlogic_thm[local]:
  word_to_word_inlogic asm_conf c.word_to_word_conf p = SOME (col,prog) ⇒
  word_to_word$compile c.word_to_word_conf asm_conf p = (col,prog)
Proof
  gvs [word_to_word_inlogic_def,word_to_wordTheory.compile_def]
  \\ pairarg_tac \\ gvs [AllCaseEqs()] \\ rw []
  \\ last_x_assum kall_tac
  \\ pop_assum mp_tac
  \\ qspec_tac (‘ZIP (p,n_oracles)’,‘xs’)
  \\ qid_spec_tac ‘prog’
  \\ Induct_on ‘xs’
  \\ gvs [each_inlogic_def]
  \\ PairCases
  \\ gvs [each_inlogic_def,AllCaseEqs(),word_alloc_inlogic_def]
  \\ rpt strip_tac \\ gvs []
  \\ gvs [word_to_wordTheory.full_compile_single_def]
  \\ gvs [word_to_wordTheory.compile_single_def]
  \\ rw [] \\ gvs [word_allocTheory.word_alloc_def]
QED

(* ---- What compile_prog_max gives ---- *)

(* from_stack reads the stack, data and label configurations, not the word ones. *)
Theorem from_stack_confs[local]:
  backend$from_stack asm_conf c' names p bm = SOME (bytes, bm1, c1) /\
  c'.stack_conf = c.stack_conf /\ c'.data_conf = c.data_conf /\ c'.lab_conf = c.lab_conf ==>
  ?c2. backend$from_stack asm_conf c names p bm = SOME (bytes, bm1, c2) /\ c2.lab_conf = c1.lab_conf
Proof
  simp[backendTheory.from_stack_def, backendTheory.from_lab_def, DefnBase.one_line_ify NONE backendTheory.attach_bitmaps_def] >>
  strip_tac >> fs[] >> every_case_tac >> gvs[]
QED

Theorem compile_prog_max_arm8:
  from_word_0_arm8 (c, pan_to_word$compile_prog ARMv8 prog, LN) =
    SOME (bytes,bytes_len,bm,bm_len,ffi_names,shmem_len,syms,conf_str) /\
  mc.target.config = arm8_config /\ ~c.stack_conf.perf_calls ==>
  ?c1. FST (compile_prog_max c mc prog) = SOME (bytes, bm, c1) /\
       ffi_names = ffinames_to_string_list (the [] c1.lab_conf.ffi_names) /\
       LENGTH c1.lab_conf.shmem_extra = shmem_len
Proof
  strip_tac >>
  `backend_asm$from_word_0 arm8_config (c, pan_to_word$compile_prog ARMv8 prog, LN) =
     SOME (bytes,bytes_len,bm,bm_len,ffi_names,shmem_len,syms,conf_str)` by simp[from_word_0_arm8_eq] >>
  pop_assum mp_tac >> rpt (qpat_x_assum `from_word_0_arm8 _ = _` kall_tac) >>
  simp[backend_asmTheory.from_word_0_def, backend_asmTheory.from_word_def, AllCaseEqs()] >> strip_tac >>
  rpt (pairarg_tac >> gvs[]) >>
  imp_res_tac word_to_word_inlogic_thm >> gvs[] >> drule from_stack_thm >> strip_tac >>
  simp[compile_prog_max_def] >>
  `arm8_config.ISA = ARMv8` by simp[arm8_targetTheory.arm8_config_def] >> gvs[] >>
  qpat_x_assum `from_stack _ _ _ _ _ = SOME (_,_,_)` assume_tac >>
  drule from_stack_confs >> disch_then (qspec_then `c` mp_tac) >> simp[] >> strip_tac >> simp[]
QED
