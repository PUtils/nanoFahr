(* fgtr as a CakeML program: it reads the host's words on standard input and writes the kernel's code on standard output
   (fgtrScript). fgtr_whole_prog_spec: what it writes is what the HOL function fgtr says. Compiled with cake (Makefile). *)
Theory fgtrProg
Ancestors
  cfApp basis_ffi fgtr
Libs
  preamble basis

val _ = temp_delsimps ["NORMEQ_CONV"];

val _ = translation_extends "basisProg";
val _ = use_sub_check true;

(* ---- The functions, translated ---- *)

(* The decoder names an operation by its number through num2unop, num2binop and num2aop, which the translator cannot take; these
   say the same, below each enumeration's size, which is all the decoder asks of them. *)
Definition unop_of_def:
  unop_of (n : num) =
    if n = 0 then INeg else if n = 1 then INot else if n = 2 then FNeg else if n = 3 then FAbs else if n = 4 then FSqrt
    else if n = 5 then FToI else if n = 6 then FToU else if n = 7 then IToF else UToF
End

Definition binop_of_def:
  binop_of (n : num) =
    if n = 0 then IAdd else if n = 1 then ISub else if n = 2 then IMul else if n = 3 then UDiv else if n = 4 then SDiv
    else if n = 5 then URem else if n = 6 then SRem else if n = 7 then IAnd else if n = 8 then IOr else if n = 9 then IXor
    else if n = 10 then IShl else if n = 11 then UShr else if n = 12 then SShr else if n = 13 then IEq else if n = 14 then INe
    else if n = 15 then ULt else if n = 16 then SLt else if n = 17 then ULe else if n = 18 then SLe else if n = 19 then FAdd
    else if n = 20 then FSub else if n = 21 then FMul else if n = 22 then FDiv else if n = 23 then FEq else if n = 24 then FLt
    else FLe
End

Definition aop_of_def:
  aop_of (n : num) =
    if n = 0 then AAdd else if n = 1 then AUMin else if n = 2 then AUMax else if n = 3 then ASMin else if n = 4 then ASMax
    else if n = 5 then AAnd else if n = 6 then AOr else AXor
End

Theorem enum_of[local]:
  (!n. n < 9 ==> num2unop n = unop_of n) /\ (!n. n < 26 ==> num2binop n = binop_of n) /\
  (!n. n < 8 ==> num2aop n = aop_of n)
Proof
  rpt (conj_tac ORELSE CONV_TAC (numLib.BOUNDED_FORALL_CONV ALL_CONV)) >> TRY (simp[] >> NO_TAC) >>
  ONCE_REWRITE_TAC[GSYM gpuMachineTheory.unop2num_11, GSYM gpuMachineTheory.binop2num_11, GSYM gpuMachineTheory.aop2num_11] >>
  simp[iffLR gpuMachineTheory.unop2num_num2unop, iffLR gpuMachineTheory.binop2num_num2binop,
       iffLR gpuMachineTheory.aop2num_num2aop] >>
  EVAL_TAC
QED

val enum_rw = SIMP_RULE bool_ss [Cong COND_CONG, enum_of];

val res = translate unop_of_def;
val res = translate binop_of_def;
val res = translate aop_of_def;
val res = translate (enum_rw gpuChannelTheory.dec_exp_def);
val res = translate gpuChannelTheory.dec_space_def;
val res = translate (enum_rw gpuChannelTheory.dec_stmt_def);
val res = translate gpuMachineTheory.barrier_free_def;
val res = translate gpuMachineTheory.kernel_ok_stmt_def;
val res = translate gpuMachineTheory.kernel_ok_def;
val res = translate gpuChannelTheory.dec_kernel_def;
val res = translate gpuLowerTheory.len_of_def;
val res = translate gpuLowerTheory.inside_def;
val res = translate gpuLowerTheory.eq0_def;
val res = translate gpuMachineTheory.int_min_def;
(* The basis has no translation of a word's negation; subtraction from 0w is the same. *)
Theorem word32_neg[local]:
  !w : word32. -w = 0w - w
Proof
  simp[wordsTheory.WORD_SUB_LZERO]
QED

val res = translate word32_neg;
val res = translate gpuLowerTheory.scase_def;
val res = translate gpuLowerTheory.lower_bin_def;
val res = translate gpuLowerTheory.lower_un_def;
val res = translate gpuLowerTheory.nseq_def;
val res = translate gpuSoftTheory.nst_def;
val res = translate gpuSoftTheory.norm_def;
val res = translate gpuSoftTheory.eqc_def;
val res = translate gpuSoftTheory.unfin_def;
val res = translate gpuSoftTheory.addm_def;
val res = translate gpuSoftTheory.infq_def;
val res = translate gpuSoftTheory.rnd_b_def;
val res = translate gpuSoftTheory.fadd_b_def;
val res = translate gpuSoftTheory.key_def;
val res = translate gpuSoftTheory.fcmp_b_def;
val res = translate gpuSoftTheory.digit_def;
val res = translate gpuSoftTheory.unpack_def;
val res = translate gpuSoftTheory.divm_def;
val res = translate gpuSoftTheory.mags_def;
val res = translate gpuSoftTheory.fdiv_b_def;
val res = translate gpuSoftTheory.hi16_def;
val res = translate gpuSoftTheory.lo16_def;
val res = translate gpuSoftTheory.mulm_def;
val res = translate gpuSoftTheory.fmul_b_def;
val res = translate gpuSoftTheory.fsub_b_def;
val res = translate gpuSoftTheory.erng_def;
val res = translate gpuSoftTheory.hadd_b_def;
val res = translate gpuSoftTheory.hmul_b_def;
val res = translate gpuSoftTheory.hsub_b_def;
val res = translate gpuSoftTheory.soft_bin_def;
val res = translate gpuSoftTheory.fsgn_b_def;
val res = translate gpuSoftTheory.root_def;
val res = translate gpuSoftTheory.roots_def;
val res = translate gpuSoftTheory.sqrtm_def;
val res = translate gpuSoftTheory.fsqrt_b_def;
val res = translate gpuSoftTheory.ftoi_b_def;
val res = translate gpuSoftTheory.itof_b_def;
val res = translate gpuSoftTheory.soft_un_def;
val res = translate gpuLowerTheory.lower_e_def;
val res = translate gpuLowerTheory.lower_e2_def;
val res = translate gpuLowerTheory.lspace_of_def;
val res = translate gpuLowerTheory.lower_s_def;
val res = translate gpuLowerTheory.eregs_def;
val res = translate gpuLowerTheory.sregs_def;
val res = translate gpuLowerTheory.efl_def;
val res = translate gpuLowerTheory.tmps_def;
val res = translate gpuLowerTheory.stemps_def;
val res = translate gpuLowerTheory.lower_kh_def;
val res = translate gpuMslTheory.msl_e_def;
val res = translate gpuMslTheory.msl_p_def;
val res = translate gpuMslTheory.msl_s_def;
val res = translate gpuMslProofTheory.msl_k_def;
val res = translate gpuMslTheory.mevars_def;
val res = translate gpuMslTheory.msvars_def;
(* A number's decimal digits, through the basis's Int.toString. *)
Theorem num_str_basis[local]:
  num_str n = explode (mlint$num_to_str n)
Proof
  simp[gpuMslTheory.num_str_def, mlintTheory.num_to_str_def, mlintTheory.toString_thm]
QED

val res = translate num_str_basis;
val res = translate gpuMslTheory.aname_def;
val res = translate gpuMslTheory.asigned_def;
val res = translate gpuMslTheory.lit_def;
val res = translate gpuMslTheory.pexp_def;
val res = translate gpuMslTheory.pplace_def;
val res = translate gpuMslTheory.pstmt_def;
(* nub, with membership as the translator's MEMBER. *)
Definition nubm_def:
  nubm [] = [] /\ nubm (x :: l) = if MEMBER x l then nubm l else x :: nubm l
End

Theorem nub_nubm[local]:
  !l. nub l = nubm l
Proof
  Induct >> rw[nubm_def, listTheory.nub_def, GSYM ml_translatorTheory.MEMBER_INTRO]
QED

val res = translate nubm_def;
val res = translate (REWRITE_RULE [nub_nubm] gpuMslTheory.pkernel_def);
val res = translate gpuSpirvTheory.eok_def;
val res = translate gpuSpirvTheory.pok_def;
val res = translate gpuSpirvTheory.sok_def;
val res = translate gpuSpirvTheory.spv_pro_def;
val res = translate gpuSpirvTheory.spv_bin_def;
val res = translate gpuSpirvTheory.spv_cmp_def;
val res = translate gpuSpirvTheory.spv_e_def;
(* spv_s recurses on a statement with the label and body as a pair. The translator's induction goal asks for each recursive call
   at whatever counter and pair it is made with, so it follows from induction on the statement alone. *)
val res = translate_no_ind gpuSpirvTheory.spv_s_def;

Theorem spv_s_ind[local]:
  spv_s_ind
Proof
  once_rewrite_tac [fetch "-" "spv_s_ind_def"] >> rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
  `!s nh n p. P nh n p s` suffices_by metis_tac[] >>
  Induct >> rpt strip_tac >> last_x_assum match_mp_tac >> rpt strip_tac >> gvs[FORALL_PROD] >> metis_tac[pairTheory.PAIR]
QED

val _ = spv_s_ind |> update_precondition;
val res = translate gpuSpirvTheory.evmax_def;
val res = translate gpuSpirvTheory.svmax_def;
val res = translate gpuSpirvTheory.spv_k_def;
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.bbase_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.vbase_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.fty_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.fbase_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.eid_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.tid_def);
val res = translate indexedListsTheory.findi_def;
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.ecst_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.ebound_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.eaop_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.earg_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.ebi_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.ebin_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.ecmp_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.isf_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.einstr_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.emerge_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.eterm_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.eblock_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.evars_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.efun_def);
(* ewords with n2w applied, as the translator takes it. *)
Theorem ewords_eta[local]:
  ewords [] = [] /\
  ewords ((op, xs) :: is) = (n2w (65536 * (LENGTH xs + 1) + op) : word32) :: MAP (\x. n2w x) xs ++ ewords is
Proof
  simp[gpuSpirvBinTheory.ewords_def, ETA_THM]
QED

val res = translate ewords_eta;
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.aok_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.iok_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.fext_def);
(* The constants' declarations in pre, walked along the list rather than indexed into it. *)
Theorem pre_consts[local]:
  !cs. GENLIST (\k. (43n, [3n; 22 + k; w2n (EL k cs : word32)])) (LENGTH cs) =
       MAPi_ACC (\k c. (43n, [3n; 22 + k; w2n c])) 0 [] cs
Proof
  rw[GSYM indexedListsTheory.MAPi_compute, listTheory.LIST_EQ_REWRITE]
QED

val res = translate indexedListsTheory.MAPi_ACC_def;
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO, pre_consts] gpuSpirvBinTheory.pre_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.aconst_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.consts_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.fids_def);
val res = translate (REWRITE_RULE [nub_nubm, ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.spv_layout_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.wfi_def);
val res = translate (REWRITE_RULE [ml_translatorTheory.MEMBER_INTRO] gpuSpirvBinTheory.spv_enc_def);

val res = translate fgtrTheory.le_words_def;
val res = translate fgtrTheory.word_chars_def;
val res = translate fgtrTheory.kb_def;
val res = translate fgtrTheory.fgtr_def;

(* fgtr's preconditions all hold: efun needs a non-empty list of blocks, which spv_k always gives. *)
Theorem spv_k_blocks[local]:
  spv_k lk nh = SOME sm ==> sm.sblocks <> []
Proof
  rw[gpuSpirvTheory.spv_k_def] >> pairarg_tac >> gvs[]
QED

fun fgtr_side_tac g =
  (rw[fetch "-" "fgtr_side_def", fetch "-" "spv_enc_side_def", fetch "-" "efun_side_def"] >> gvs[] >>
   metis_tac[spv_k_blocks]) g;

Theorem fgtr_side_T[local]:
  !s. fgtr_side s
Proof
  fgtr_side_tac
QED

val _ = fgtr_side_T |> update_precondition;

(* ---- The program ---- *)

Quote add_cakeml:
  fun main u =
    case TextIO.inputAllFrom None of
      None => ()
    | Some s =>
        (case fgtr s of
           Inl e => TextIO.output TextIO.stdErr e
         | Inr out => TextIO.print out)
End

(* What a run leaves of the file system, when its standard input holds text. *)
Definition fgtr_fs_def:
  fgtr_fs fs text =
    let fs1 = fastForwardFD fs 0 in
      case fgtr (implode text) of
      | INL e => add_stderr fs1 e
      | INR out => add_stdout fs1 out
End

Theorem main_spec:
  stdin_content fs = SOME text ==>
  app (p:'ffi ffi_proj) main_v [Conv NONE []] (STDIO fs) (POSTv uv. &UNIT_TYPE () uv * STDIO (fgtr_fs fs text))
Proof
  strip_tac >> xcf_with_def (fetch "-" "main_v_def") >>
  xlet_auto >- (xcon >> xsimpl) >>
  xlet `POSTv sv. &OPTION_TYPE STRING_TYPE (SOME (implode text)) sv * STDIO (fastForwardFD fs 0)`
  >- (xapp_spec (INST_TYPE [alpha |-> ``:mlstring``] inputAllFrom_NONE_spec) >> xsimpl >>
      simp [OPTION_TYPE_def] >> xsimpl) >>
  fs [OPTION_TYPE_def] >> xmatch >>
  xlet_auto >- xsimpl >>
  simp [fgtr_fs_def] >> Cases_on `fgtr (implode text)` >> fs [SUM_TYPE_def] >> xmatch
  >- (xapp_spec output_stderr_spec >> xsimpl)
  >> xapp >> xsimpl
QED

Theorem fgtr_fs_numchars[local]:
  ?ll. fgtr_fs fs text = (fgtr_fs fs text with numchars := ll) /\ ll = fs.numchars
Proof
  simp [fgtr_fs_def] >> every_case_tac >> simp [GSYM add_stdo_with_numchars, with_same_numchars, GSYM fastForwardFD_with_numchars]
QED

Theorem fgtr_whole_prog_spec:
  stdin_content fs = SOME text ==> whole_prog_spec main_v cl fs NONE ((=) (fgtr_fs fs text))
Proof
  strip_tac >> simp [whole_prog_spec_def] >> qexists_tac `fgtr_fs fs text` >>
  reverse conj_tac >- metis_tac [fgtr_fs_numchars] >>
  match_mp_tac (MP_CANON (MATCH_MP app_wgframe (UNDISCH main_spec))) >> xsimpl
QED

Theorem fgtr_semantics = prove_sem_thm "main" "fgtr_prog" fgtr_whole_prog_spec;
