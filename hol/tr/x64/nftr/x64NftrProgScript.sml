(* Backend B on x86-64 (docs/design/translator.md): nftr-x64, the program. It reads a .nfb file on standard input and writes the bytes
   of x64_bytes_plain x64_vloc (K 32) for its program on standard output. nftr_whole_prog_spec: what it writes is what the HOL function nftr
   says. *)
Theory x64NftrProg
Ancestors
  cfApp basis_ffi machine ntl x64Ops x64Ins x64Block x64Run x64Fbytes x64Zenc x64Nftr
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
val res = translate alu_ok_def;
val res = translate ok_ins_def;
val res = translate rel_def;
val res = translate p_step_def;
val res = translate p_jump_def;
val res = translate p_status_def;
val res = translate t_pos_def;
val res = translate r_pos_def;

val res = translate b32_def;
val res = translate b64_def;
val res = translate sx_def;
val res = translate f8_def;
val res = translate zj_def;
val res = translate zjmp_def;
val res = translate z_goto_def;
val res = translate z_addi_def;
val res = translate zcmpi_def;
val res = translate z_sub10_def;
val res = translate z_add10_def;
val res = translate z_mov64_def;
val res = translate z_movi_def;
val res = translate pr_def;
val res = translate zop_def;
val res = translate zli_def;

val res = translate z_mid_def;
val res = translate z_ext_def;
val res = translate z_ldi_def;
val res = translate z_sti_def;
val res = translate z_lim_def;
val res = translate z_stl_def;
val res = translate z_addr_def;
val res = translate z_guard_def;
val res = translate z_alu_def;
val res = translate z_ins_def;
val res = translate z_test_def;
val res = translate z_jr_def;
val res = translate z_exit_def;
val res = translate z_charge_def;
val res = translate z_stub_def;
val res = translate z_stubs_def;
val res = translate f_exit_def;
val res = translate f_path_def;
val res = translate f_get_def;
val res = translate z_body_def;
val res = translate z_block_def;
val res = translate zc_enter_def;
val res = translate zc_status_def;
val res = translate zc_jump_def;
val res = translate zc_reload_def;
val res = translate zc_step_def;
val res = translate zc_leave_def;
val res = translate z_lims_def;
val res = translate z_spos_def;
val res = translate z_lpos_def;
val res = translate z_bpos_def;
val res = translate z_shared_def;
val res = translate loc_list_def;
val res = translate loc_at_def;
val res = translate f_loc_def;
val res = translate z_bytes_def;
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
  usage = strlit "usage: nftr-x64 < program.nfb > program.bin\n"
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
           | INR res => add_stdout fs1 res)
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
