(* A translated file as one Pancake program, tr_decls, for any file, and what CakeML's pan_to_target_compile_semantics asks of it that
   does not depend on the machine. nfrunCode does the same for nfrun by evaluating the one program; here the program depends on the file,
   so what concerns the translated code is proved of the translator. *)
Theory trCode
Ancestors
  panSem panLang panProps pan_globals pan_to_wordProof pan_to_targetProof vmProg vmFloatProg nfrunProg nfrunCode nfrunMain file
  ntl ntlMerge ntlPan ntlPanRun ntlPanMain
Libs
  preamble

(* ---- The program ---- *)

(* L is how many instructions a block may cover beyond its first. *)
Definition tr_decls_def:
  tr_decls L fb = MAP fdecl (nfrun_code ++ core_code ++ float_code ++ tr_code L (loaded_prog fb (file_image fb)))
End

Theorem tr_functions:
  functions (tr_decls L fb) = nfrun_code ++ core_code ++ float_code ++ tr_code L (loaded_prog fb (file_image fb))
Proof
  rewrite_tac[tr_decls_def, functions_fdecl]
QED

(* ---- Every Panop the translator writes has two arguments ---- *)

Definition ge_def:
  ge (e : 64 panLang$exp) = every_exp (\x. !op es. x = Panop op es ==> LENGTH es = 2) e
End

Definition gp_def:
  gp (c : 64 panLang$prog) = EVERY (every_exp (\x. !op es. x = Panop op es ==> LENGTH es = 2)) (exps_of c)
End

Theorem ge_exps[local]:
  ge (panLang$Const w) /\ ge (panLang$Var vk x) /\ (ge (panLang$Load sh e) <=> ge e) /\ (ge (panLang$Op b es) <=> EVERY ge es) /\
  (ge (panLang$Panop op es) <=> LENGTH es = 2 /\ EVERY ge es) /\ (ge (panLang$Cmp c e1 e2) <=> ge e1 /\ ge e2) /\
  (ge (panLang$Shift sf e1 e2) <=> ge e1 /\ ge e2)
Proof
  simp[ge_def, every_exp_def] >> `ge = every_exp (\x. !op es. x = Panop op es ==> LENGTH es = 2)` by simp[FUN_EQ_THM, ge_def] >> simp[] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> rewrite_tac[]
QED

Theorem gp_progs[local]:
  gp panLang$Skip /\ gp panLang$Break /\ gp panLang$Continue /\ (gp (panLang$Seq a b) <=> gp a /\ gp b) /\
  (gp (panLang$If e a b) <=> ge e /\ gp a /\ gp b) /\ (gp (panLang$While e a) <=> ge e /\ gp a) /\
  (gp (panLang$Dec x sh e a) <=> ge e /\ gp a) /\ (gp (panLang$DecCall x sh f es a) <=> EVERY ge es /\ gp a) /\
  (gp (panLang$Assign vk x e) <=> ge e) /\ (gp (panLang$Store e1 e2) <=> ge e1 /\ ge e2) /\ (gp (panLang$Return e) <=> ge e)
Proof
  simp[gp_def, ge_def, exps_of_def] >> `ge = every_exp (\x. !op es. x = Panop op es ==> LENGTH es = 2)` by simp[FUN_EQ_THM, ge_def] >>
  simp[] >> metis_tac[]
QED

val good = [ge_exps, gp_progs, rv_def, lv_def, kw_def, ra_def, fuel_low_def, charge_def, ea_exp_def, oob_def];

Theorem handover_good[local]:
  ge pcx ==> gp (handover pcx)
Proof
  simp ([handover_def, flush_def, reload_def, EVAL ``COUNT_LIST 16``, seqs_def] @ good)
QED

Theorem leave_good[local]:
  gp (leave j)
Proof
  simp (leave_def :: good)
QED

Theorem op_code_good[local]:
  op_code op = SOME b ==> gp b
Proof
  rw[op_code_def, AllCaseEqs()] >> simp good >> gvs[alu_exp_def, AllCaseEqs()] >> simp good
QED

Theorem mem_code_good[local]:
  mem_code b imm nb mop = SOME a ==> gp a
Proof
  rw[mem_code_def, AllCaseEqs()] >> simp good
QED

Theorem seg_body_good[local]:
  seg_body ops = SOME (g, b) ==> ge g /\ gp b
Proof
  rw[seg_body_def, AllCaseEqs()] >> simp good >> metis_tac[op_code_good, mem_code_good]
QED

Theorem exit_code_good[local]:
  exit_code n x = SOME (g, e) ==> ge g /\ gp e
Proof
  rw[exit_code_def, AllCaseEqs()] >> simp good
QED

Theorem last_good[local]:
  gp (last_code n j b)
Proof
  Cases_on `b` >> simp[last_code_def] >> every_case_tac >> imp_res_tac seg_body_good >> imp_res_tac exit_code_good >>
  simp (leave_good :: good)
QED

Theorem mid_good[local]:
  gp (mid_code j ops)
Proof
  simp[mid_code_def] >> every_case_tac >> imp_res_tac seg_body_good >> simp (leave_good :: good)
QED

Theorem blk_good[local]:
  !l i. gp (blk_code p i l)
Proof
  Induct >- simp (blk_code_def :: leave_good :: good) >> Cases_on `l` >> simp [blk_code_def, last_good, mid_good, gp_progs]
QED

Theorem tree_good[local]:
  !f es. (!i. gp (f i)) ==> gp (tree f es)
Proof
  ho_match_mp_tac tree_ind >> rpt strip_tac >> once_rewrite_tac[tree_def] >> IF_CASES_TAC >> fs[]
  >- (CASE_TAC >> simp good) >> simp good
QED

Theorem tr_body_good:
  gp (tr_body L p)
Proof
  simp ([tr_body_def, loop_body_def, blocks_def, blk_tree_def, EVAL ``COUNT_LIST 16``, decs_def, handover_good, tree_good, blk_good] @ good)
QED

(* ---- The code side conditions ---- *)

(* tr_body is made a variable before EVAL_TAC: its tree, of a program not known, would unfold for ever. *)

Theorem tr_names_distinct:
  ALL_DISTINCT (MAP FST (functions (tr_decls L fb)))
Proof
  rewrite_tac[tr_functions, nfrun_code_def, core_code_def, float_code_def, tr_code_def] >>
  Q.SPEC_TAC (`tr_body L (loaded_prog fb (file_image fb))`, `b`) >> gen_tac >> EVAL_TAC
QED

Theorem tr_distinct_params:
  distinct_params (functions (tr_decls L fb))
Proof
  rewrite_tac[tr_functions, nfrun_code_def, core_code_def, float_code_def, tr_code_def, distinct_params_def] >>
  Q.SPEC_TAC (`tr_body L (loaded_prog fb (file_image fb))`, `b`) >> gen_tac >> EVAL_TAC
QED

(* nfrun's own functions are good because nfrun is. *)
Theorem tr_good_code:
  pancake_good_code (tr_decls L fb)
Proof
  mp_tac nfrun_good_code >> simp[pancake_good_code_def, nfrun_decls_def, tr_decls_def] >> strip_tac >>
  simp[tr_code_def, fdecl_def, good_panops_def] >>
  mp_tac (REWRITE_RULE [gp_def] (Q.INST [`p` |-> `loaded_prog fb (file_image fb)`] tr_body_good)) >>
  simp[tr_prep_body_def, tr_fast_body_def, exps_of_def, every_exp_def, kw_def, lv_def]
QED

Theorem tr_eids:
  size_of_eids (tr_decls L fb) = 0
Proof
  rewrite_tac[tr_decls_def, size_of_eids_def] >>
  `!l. FILTER is_exn_decl (MAP fdecl l) = []` suffices_by simp[] >>
  Induct >> TRY PairCases >> simp[fdecl_def, is_exn_decl_def]
QED

Theorem tr_stcnames:
  decs_stcnames [] (tr_decls L fb) = SOME []
Proof
  irule decs_stcnames_only_functions2 >> simp[tr_decls_def, every_is_function]
QED

Theorem tr_dec_shapes:
  dec_shapes (tr_decls L fb) = []
Proof
  rewrite_tac[tr_decls_def] >>
  `!l. dec_shapes (MAP fdecl l) = []` suffices_by simp[] >>
  Induct >> TRY PairCases >> simp[fdecl_def, dec_shapes_def]
QED

(* ---- The code table the declarations build ---- *)

Definition tr_table_def:
  tr_table L fb = FEMPTY |++ functions (tr_decls L fb)
End

Theorem tr_wf_shapes[local]:
  EVERY (\(n, ps, b, r). EVERY (is_wf_shape [] o SND) ps /\ is_wf_shape [] r)
    (nfrun_code ++ core_code ++ float_code ++ tr_code L (loaded_prog fb (file_image fb)))
Proof
  rewrite_tac[nfrun_code_def, core_code_def, float_code_def, tr_code_def] >>
  Q.SPEC_TAC (`tr_body L (loaded_prog fb (file_image fb))`, `b`) >> gen_tac >> EVAL_TAC
QED

Theorem tr_evaluate_decls:
  s.structs = [] ==> evaluate_decls s (tr_decls L fb) = SOME (s with code := s.code |++ functions (tr_decls L fb))
Proof
  strip_tac >> rewrite_tac[tr_functions, tr_decls_def] >> irule evaluate_decls_fdecl >> asm_rewrite_tac[tr_wf_shapes]
QED

Theorem tr_table_flookup[local]:
  FLOOKUP (tr_table L fb) n = ALOOKUP (nfrun_code ++ core_code ++ float_code ++ tr_code L (loaded_prog fb (file_image fb))) n
Proof
  `ALL_DISTINCT (MAP FST (nfrun_code ++ core_code ++ float_code ++ tr_code L (loaded_prog fb (file_image fb))))` by
    metis_tac[tr_names_distinct, tr_functions] >>
  rewrite_tac[tr_table_def, FLOOKUP_FUPDATE_LIST, tr_functions] >>
  drule alookup_distinct_reverse >> disch_then (fn th => rewrite_tac[th]) >> CASE_TAC >> simp[FLOOKUP_DEF]
QED

Theorem tr_table_holds:
  core_in (tr_table L fb) /\ float_in (tr_table L fb) /\ tr_in L (loaded_prog fb (file_image fb)) (tr_table L fb) /\ nfrun_in (tr_table L fb)
Proof
  `ALL_DISTINCT (MAP FST (nfrun_code ++ core_code ++ float_code ++ tr_code L (loaded_prog fb (file_image fb))))` by
    metis_tac[tr_names_distinct, tr_functions] >>
  rw[core_in_def, float_in_def, tr_in_def, nfrun_in_def, tr_table_flookup] >> irule alookup_app4 >> simp[]
QED

Theorem tr_table_main:
  FLOOKUP (tr_table L fb) «main» = SOME ([], main_body, One)
Proof
  `ALOOKUP nfrun_code «main» = SOME ([], main_body, One)` by (rewrite_tac[nfrun_code_def] >> EVAL_TAC) >>
  metis_tac[tr_table_holds, nfrun_in_def]
QED

(* ---- semantics_decls from one run of main's body ---- *)

Theorem tr_semantics_decls:
  panSem$evaluate (main_body, (s : (64, 'ffi) panSem$state) with <| structs := []; code := tr_table L fb; clock := k; locals := FEMPTY |>) =
    (SOME r, t) /\ s.code = FEMPTY /\
  ((?w. r = Return (ValWord w)) /\ res = Terminate Success t.ffi.io_events \/
   (?e. r = FinalFFI e /\ res = Terminate (FFI_outcome e) t.ffi.io_events)) ==>
  semantics_decls s «main» (tr_decls L fb) = res
Proof
  strip_tac >> simp[semantics_decls_def, tr_stcnames] >>
  qspec_then `s with structs := []` mp_tac (GEN_ALL tr_evaluate_decls) >> simp[] >>
  disch_then (fn th => rewrite_tac[th]) >> simp[] >> rewrite_tac[GSYM tr_table_def] >>
  irule semantics_main >> simp[tr_table_main] >>
  `s with <|structs := []; code := tr_table L fb; clock := k; locals := FEMPTY|> =
   s with <|locals := FEMPTY; structs := []; code := tr_table L fb; clock := k|>` by simp[state_component_equality] >>
  fs[] >> metis_tac[]
QED

(* ---- The translation's functions, as EVAL can run them ---- *)

Theorem blk_len_compute:
  blk_len es L p i =
    if L = 0 then 1 else
    case SND (tr_block p i) of
    | XGoto t pc => if t = i + 1 /\ i + 1 < p.code_len /\ ~MEM (i + 1) es then 1 + blk_len es (L - 1) p (i + 1) else 1
    | _ => 1
Proof
  Cases_on `L` >> simp[blk_len_def]
QED

Theorem blk_code_compute:
  blk_code p i l =
    if l = 0 then leave i else
    if l = 1 then last_code p.code_len i (tr_block p i) else
    Seq (mid_code i (FST (tr_block p i))) (blk_code p (i + 1) (l - 1))
Proof
  Cases_on `l` >- simp[blk_code_def] >> rename1 `SUC n` >> Cases_on `n` >> simp[blk_code_def]
QED
