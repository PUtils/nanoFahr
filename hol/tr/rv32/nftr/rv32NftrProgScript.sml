(* Backend RV32 (docs/design/translator-rv32.md): nftr-rv32, the program. It reads a .nfb file on standard input and writes the
   assembly of one RV32 function, named by its argument, on standard output. nftr_whole_prog_spec: what it writes is what the HOL
   function nftr says. *)
Theory rv32NftrProg
Ancestors
  cfApp basis_ffi machine ntl rv32Spec rv32Ops rv32Data rv32Check rv32Ins rv32Block rv32Run rv32Emit rv32Nftr
Libs
  preamble basis

val _ = temp_delsimps ["NORMEQ_CONV"];

val _ = translation_extends "basisProg";
val _ = use_sub_check true;

(* ---- The functions, translated ---- *)

val _ = register_type ``:alu``;
val _ = register_type ``:ext``;
val _ = register_type ``:width``;
val _ = register_type ``:fbin``;
val _ = register_type ``:fcmp``;
val _ = register_type ``:fun1``;
val _ = register_type ``:instr``;
val _ = register_type ``:trap``;
val _ = register_type ``:status``;
val _ = register_type ``:nop``;
val _ = register_type ``:nexit``;
val _ = register_type ``:rop``;
val _ = register_type ``:iop``;
val _ = register_type ``:shop``;
val _ = register_type ``:bop``;
val _ = register_type ``:lop``;
val _ = register_type ``:sop``;
val _ = register_type ``:ins``;

val res = translate machineTheory.alu_of_opcode_def;
val res = translate machineTheory.is_reg_def;

(* The vector part of decode: imm's bytes and the lane count without a division by a variable. *)
Theorem v_imm_byte[local]:
  imm_byte (w : word32) 0 = w2n w MOD 256 /\ imm_byte w 1 = (w2n w DIV 256) MOD 256 /\
  imm_byte w 2 = (w2n w DIV 65536) MOD 256 /\ imm_byte w 3 = (w2n w DIV 16777216) MOD 256
Proof
  simp[machineTheory.imm_byte_def]
QED

Theorem v_lanes[local]:
  lanes ln = case ln of L8 => 16n | L16 => 8 | L32 => 4 | L64 => 2
Proof
  Cases_on `ln` >> EVAL_TAC
QED

val res = translate machineTheory.lane_of_def;
val res = translate machineTheory.flane_of_def;
val res = translate machineTheory.lane_bytes_def;
val res = translate v_lanes;
val res = translate machineTheory.viop_of_def;
val res = translate machineTheory.vfop_of_def;
val res = translate machineTheory.vbop_of_def;
val res = translate machineTheory.vmop_of_def;
val res = translate machineTheory.vint_ok_def;
val res = translate machineTheory.vflt_ok_def;
val res = translate machineTheory.vmov_ok_def;
val res = translate (machineTheory.vdecode_def |> REWRITE_RULE [v_imm_byte]);

val res = translate machineTheory.decode_def;
val res = translate machineTheory.width_bytes_def;
val res = translate ntlTheory.tr_instr_def;

(* The encoding. *)
val res = translate rv32SpecTheory.f3_def;
val res = translate rv32SpecTheory.rd_f_def;
val res = translate rv32SpecTheory.rs1_f_def;
val res = translate rv32SpecTheory.rs2_f_def;
val res = translate rv32SpecTheory.rop_code_def;
val res = translate rv32SpecTheory.iop_f3_def;
val res = translate rv32SpecTheory.shop_code_def;
val res = translate rv32SpecTheory.bop_f3_def;
val res = translate rv32SpecTheory.lop_f3_def;
val res = translate rv32SpecTheory.sop_f3_def;
val res = translate rv32_enc_ml;

(* The operations. *)
val res = translate mv_def;
val res = translate add_code_def;
val res = translate sub_code_def;
val res = translate logic_code_def;
val res = translate mul_code_def;
val res = translate mulhu_code_def;
val res = translate mask5_code_def;
val res = translate shl_code_def;
val res = translate shr_code_def;
val res = translate sra_code_def;
val res = translate cmp_code_def;
val res = translate eq_code_def;
val res = translate mov_code_def;
val res = translate ext_code_def;
val res = translate li_code_ml;
val res = translate ea_code_def;
val res = translate mask_code_def;
val res = translate sel_code_def;
val res = translate tlt_code_def;
val res = translate nz_code_def;
val res = translate nan_code_def;
val res = translate fcmp_code_def;
val res = translate ftoi_a_def;
val res = translate ftoi_b_def;
val res = translate ftoi_c_def;
val res = translate ftoi_code_def;

(* Memory. *)
val res = translate li32_code_ml;
val res = translate addr_code_def;
val res = translate load_code_def;
val res = translate store_code_def;
val res = translate spill_ld_code_def;
val res = translate spill_st_code_def;
val res = translate ldb_def;
val res = translate ld2_code_def;
val res = translate ld4_code_def;
val res = translate stb_def;
val res = translate st2_code_def;
val res = translate st4_code_def;
val res = translate load_ub_code_def;
val res = translate store_ub_code_def;

(* The checks and the instructions. *)
val res = translate skip_jal_def;
val res = translate charge_code_ml;
val res = translate bounds_code_ml;
val res = translate branch_code_def;
val res = translate alu_body_def;
val res = translate opr_def;
val res = translate ld_def;
val res = translate st_def;
val res = translate alu_ins_def;
val res = translate un_ins_def;
val res = translate li_ins_def;
val res = translate acc_pre_def;
val res = translate load_ins_def;
val res = translate store_ins_def;
val res = translate sel_ins_def;
val res = translate jd_def;
val res = translate alu_fn_def;
val res = translate f_ins_def;

(* The blocks, the shared code and the image. *)
val res = translate jrel_def;
val res = translate st_num_def;
val res = translate stop_pre_def;
val res = translate stop_code_def;
val res = translate pick_def;
val res = translate halt_code_def;
val res = translate jump_code_def;
val res = translate jr_code_def;
val res = translate exit_code_def;
val res = translate sts_r_def;
val res = translate (SPEC_ALL sts_ml);
val res = translate lds_r_def;
val res = translate (SPEC_ALL lds_ml);
val res = translate saved_def;
val res = translate prs_ml;
val res = translate enter_code_ml;
val res = translate bad_code_def;
val res = translate leave_code_def;
val res = translate ret_code_def;
val res = translate shared_def;
val res = translate f_body_def;
val res = translate f_block_def;
val res = translate f_loc_def;
val res = translate f_img_def;

(* The file and the text. *)
val res = translate std_vp_def;
val res = translate halt_ok_def;
val res = translate ok_ins_ml;
val res = translate all_ok_def;
val res = translate img_nums_def;
val res = translate code_nums_def;
val res = translate b_at_def;
val res = translate s32_def;
val res = translate s64_def;
val res = translate s_sorted_def;
val res = translate s_parse_def;
val res = translate s_fetch_def;
val res = translate ft_of_def;
val res = translate name_ok_def;
val res = translate line_def;
val res = translate quad_def;
val res = translate head_def;
val res = translate code_words_def;
val res = translate marks_def;
val res = translate nftr_def;

(* ---- The program ---- *)

Definition usage_def:
  usage = strlit "usage: nftr-rv32 NAME < program.nfb > name.S\n"
End

val res = translate usage_def;

(* An error goes to standard error, and to the assembler as an #error, so that a build with it stops. *)
Definition failed_def:
  failed = strlit "#error nftr-rv32 could not translate this file\n"
End

val res = translate failed_def;

Quote add_cakeml:
  fun fail msg = (TextIO.print failed; TextIO.output TextIO.stdErr msg)
End

Quote add_cakeml:
  fun main u =
    case CommandLine.arguments () of
      [name] =>
        (case TextIO.inputAllFrom None of
           None => ()
         | Some s =>
             (case nftr name s of
                Inl e => fail e
              | Inr ls => TextIO.print_list ls))
    | _ => fail usage
End

Theorem fail_spec[local]:
  STRING_TYPE msg msgv ==>
  app (p:'ffi ffi_proj) fail_v [msgv] (STDIO fs) (POSTv uv. &UNIT_TYPE () uv * STDIO (add_stderr (add_stdout fs failed) msg))
Proof
  rpt strip_tac >> xcf_with_def (fetch "-" "fail_v_def") >> assume_tac (fetch "-" "failed_v_thm") >>
  xlet `POSTv uv. &UNIT_TYPE () uv * STDIO (add_stdout fs failed)`
  >- (xapp >> xsimpl >> qexistsl [`emp`, `failed`, `fs`] >> xsimpl)
  >> xapp_spec output_stderr_spec >> xsimpl >> qexistsl [`emp`, `msg`, `add_stdout fs failed`] >> xsimpl
QED

(* What a run leaves of the file system, when its standard input holds text. *)
Definition nftr_fs_def:
  nftr_fs cl fs text =
    case TL cl of
    | [nm] =>
        (let fs1 = fastForwardFD fs 0 in
           case nftr nm (implode text) of
           | INL e => add_stderr (add_stdout fs1 failed) e
           | INR ls => add_stdout fs1 (concat ls))
    | _ => add_stderr (add_stdout fs failed) usage
End

Theorem main_spec:
  stdin_content fs = SOME text ==>
  app (p:'ffi ffi_proj) main_v [Conv NONE []] (STDIO fs * COMMANDLINE cl)
    (POSTv uv. &UNIT_TYPE () uv * STDIO (nftr_fs cl fs text) * COMMANDLINE cl)
Proof
  strip_tac >> xcf_with_def (fetch "-" "main_v_def") >> assume_tac (fetch "-" "usage_v_thm") >>
  reverse (Cases_on `wfcl cl`) >- (simp [COMMANDLINE_def] >> xpull) >> fs [wfcl_def] >>
  xlet_auto >- (xcon >> xsimpl) >>
  xlet_auto >- xsimpl >>
  Cases_on `TL cl` >> fs [LIST_TYPE_def]
  >- (xmatch >> xapp >> xsimpl >> qexistsl [`COMMANDLINE cl`, `usage`, `fs`] >> simp [nftr_fs_def] >> xsimpl) >>
  Cases_on `t` >> fs [LIST_TYPE_def] >> xmatch
  >- (xlet_auto >- (xcon >> xsimpl) >>
      xlet `POSTv sv. &OPTION_TYPE STRING_TYPE (SOME (implode text)) sv * STDIO (fastForwardFD fs 0) * COMMANDLINE cl`
      >- (xapp_spec (INST_TYPE [alpha |-> ``:mlstring``] inputAllFrom_NONE_spec) >> xsimpl >> qexistsl [`COMMANDLINE cl`, `text`, `fs`, `STRING_TYPE`] >>
          simp [OPTION_TYPE_def] >> xsimpl) >>
      fs [OPTION_TYPE_def] >> xmatch >>
      xlet_auto >- xsimpl >>
      simp [nftr_fs_def] >> Cases_on `nftr h (implode text)` >> fs [SUM_TYPE_def] >> xmatch
      >- (xapp >> xsimpl >> qexistsl [`COMMANDLINE cl`, `x`, `fastForwardFD fs 0`] >> xsimpl)
      >> xapp >> xsimpl >> qexistsl [`COMMANDLINE cl`, `y`, `fastForwardFD fs 0`] >> xsimpl)
  >> xapp >> xsimpl >> qexistsl [`COMMANDLINE cl`, `usage`, `fs`] >> simp [nftr_fs_def] >> xsimpl
QED

Theorem nftr_fs_numchars[local]:
  ?ll. nftr_fs cl fs text = (nftr_fs cl fs text with numchars := ll) /\ ll = fs.numchars
Proof
  simp [nftr_fs_def] >> every_case_tac >> simp [GSYM add_stdo_with_numchars, with_same_numchars, GSYM fastForwardFD_with_numchars]
QED

Theorem nftr_whole_prog_spec:
  stdin_content fs = SOME text ==> whole_prog_spec main_v cl fs NONE ((=) (nftr_fs cl fs text))
Proof
  strip_tac >> simp [whole_prog_spec_def] >> qexists_tac `nftr_fs cl fs text` >>
  reverse conj_tac >- metis_tac [nftr_fs_numchars] >>
  match_mp_tac (MP_CANON (MATCH_MP app_wgframe (UNDISCH main_spec))) >> xsimpl
QED

Theorem nftr_semantics = prove_sem_thm "main" "nftr_prog" nftr_whole_prog_spec;
