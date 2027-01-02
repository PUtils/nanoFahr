(* NTL to IA-32 (docs/design/translator-ia32.md): nftr-ia32, the program. It reads a .nfb file on standard input and writes the bytes
   of ia32_image for its program on standard output. nftr_whole_prog_spec: what it writes is what the HOL function nftr says. *)
Theory ia32NftrProg
Ancestors
  cfApp basis_ffi machine ntl x86_coretypes ia32Ins ia32Ops ia32Data ia32Check ia32Block ia32Func ia32Main ia32Nftr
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
val _ = register_type ``:nexit``;
val _ = register_type ``:Xreg``;
val _ = register_type ``:bop``;
val _ = register_type ``:sop``;
val _ = register_type ``:cnd``;
val _ = register_type ``:ia32Ins$ins``;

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

val res = translate rnum_def;
val res = translate bop_rm_def;
val res = translate bop_mr_def;
val res = translate cnd_n_def;
val res = translate bop_n_def;
val res = translate sop_n_def;
val res = translate imm_bytes_def;
val res = translate dsp_def;
val res = translate enc_def;
val res = translate bytes_def;

val res = translate lo_def;
val res = translate hi_def;
val res = translate two_code_def;
val res = translate bit_out_def;
val res = translate ltu_code_def;
val res = translate slt_code_def;
val res = translate eq_code_def;
val res = translate mul_code_def;
val res = translate mulhu_code_def;
val res = translate stage_def;
val res = translate shl_step_def;
val res = translate shr_step_def;
val res = translate sra_step_def;
val res = translate ladder_def;
val res = translate shift_code_def;
val res = translate alu_code_def;
val res = translate ext_code_def;
val res = translate li_code_asr;
val res = translate mov_code_def;
val res = translate sel_code_def;
val res = translate ld_acc_def;
val res = translate st_acc_def;
val res = translate lim_d_def;
val res = translate load_code_def;
val res = translate store_code_def;
val res = translate sx_asr;
val res = translate check_hi_def;
val res = translate check_lo_def;
val res = translate charge_code_def;
val res = translate refund_code_def;

val res = translate ok_ins_def;
val res = translate jmp_to_def;
val res = translate jcc_to_def;
val res = translate hand_code_def;
val res = translate stub_def;
val res = translate exit_code_def;
val res = translate jp_code_def;
val res = translate hp_code_def;
val res = translate call_code_def;
val res = translate res_code_def;
val res = translate ret_code_def;
val res = translate lim_code_def;
val res = translate entry1_def;
val res = translate entry2_def;
val res = translate entry_code_def;
val res = translate leave_code_def;

val res = translate f_exit_def;
val res = translate f_ins_def;
val res = translate f_block_def;
val res = translate loc_list_def;
val res = translate loc_at_def;
val res = translate f_image_def;
val res = translate b_at_def;
val res = translate s32_def;
val res = translate s64_def;
val res = translate s_sorted_def;
val res = translate s_parse_def;
val res = translate s_fetch_def;
val res = translate ft_of_def;
val res = translate out_bytes_def;

Theorem out_bytes_side[local]:
  !bs. out_bytes_side bs
Proof
  simp [fetch "-" "out_bytes_side_def"] >> Induct >> simp [] >> rpt strip_tac >>
  mp_tac (INST_TYPE [alpha |-> ``:8``] wordsTheory.w2n_lt) >> simp []
QED
val _ = update_precondition out_bytes_side;

val res = translate nftr_def;

(* ---- The program ---- *)

Definition usage_def:
  usage = strlit "usage: nftr-ia32 < program.nfb > program.bin\n"
End

val res = translate usage_def;

Quote add_cakeml:
  fun main u =
    case CommandLine.arguments () of
      [] =>
        (case TextIO.inputAllFrom None of
           None => ()
         | Some s =>
             (case nftr s of
                Inl e => TextIO.output TextIO.stdErr e
              | Inr out => TextIO.print out))
    | _ => TextIO.output TextIO.stdErr usage
End

(* What a run leaves of the file system, when its standard input holds text. *)
Definition nftr_fs_def:
  nftr_fs cl fs text =
    case TL cl of
    | [] =>
        (let fs1 = fastForwardFD fs 0 in
           case nftr (implode text) of
           | INL e => add_stderr fs1 e
           | INR out => add_stdout fs1 out)
    | _ => add_stderr fs usage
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
  Cases_on `TL cl` >> fs [LIST_TYPE_def] >> xmatch
  >- (xlet_auto >- (xcon >> xsimpl) >>
      xlet `POSTv sv. &OPTION_TYPE STRING_TYPE (SOME (implode text)) sv * STDIO (fastForwardFD fs 0) * COMMANDLINE cl`
      >- (xapp_spec (INST_TYPE [alpha |-> ``:mlstring``] inputAllFrom_NONE_spec) >> xsimpl >>
          qexistsl [`COMMANDLINE cl`, `text`, `fs`, `STRING_TYPE`] >> simp [OPTION_TYPE_def] >> xsimpl) >>
      fs [OPTION_TYPE_def] >> xmatch >>
      xlet_auto >- xsimpl >>
      simp [nftr_fs_def] >> Cases_on `nftr (implode text)` >> fs [SUM_TYPE_def] >> xmatch
      >- (xapp_spec output_stderr_spec >> xsimpl >> qexistsl [`COMMANDLINE cl`, `x`, `fastForwardFD fs 0`] >> xsimpl)
      >> xapp >> xsimpl >> qexistsl [`COMMANDLINE cl`, `y`, `fastForwardFD fs 0`] >> xsimpl)
  >> xapp_spec output_stderr_spec >> xsimpl >> qexistsl [`COMMANDLINE cl`, `usage`, `fs`] >> simp [nftr_fs_def] >> xsimpl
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
