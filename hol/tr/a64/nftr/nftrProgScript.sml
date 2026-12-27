(* Backend B, NTL to Arm64 (docs/design/translator.md): nftr, the program. It reads a .nfb file on standard input and writes the assembly
   of one function, named by its argument, on standard output. nftr_whole_prog_spec: what it writes is what the HOL function nftr says. *)
Theory nftrProg
Ancestors
  cfApp basis_ffi machine a64Emit a64Nftr
Libs
  preamble basis

val _ = temp_delsimps ["NORMEQ_CONV"];

val _ = translation_extends "basisProg";
val _ = use_sub_check true;

(* ---- The functions, translated ---- *)

val _ = register_type ``:'a spt``;
val _ = register_type ``:alu``;
val _ = register_type ``:ext``;
val _ = register_type ``:width``;
val _ = register_type ``:fbin``;
val _ = register_type ``:fcmp``;
val _ = register_type ``:fun1``;
val _ = register_type ``:instr``;

val res = translate sptreeTheory.lookup_def;
val res = translate sptreeTheory.lrnext_def;
val res = translate sptreeTheory.insert_def;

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

val res = translate vn_def;
val res = translate r3_def;
val res = translate n_li2_def;
val res = translate n_li_def;
val res = translate n_halves_def;
val res = translate n_lneg_def;
val res = translate n_movks_def;
val res = translate n_lis_def;
val res = translate n_liv_def;
val res = translate sx_def;

val res = translate n_goto_def;
val res = translate n_cmpi_def;
val res = translate n_alu_def;
val res = translate alu_ok_def;
val res = translate n_sel_def;
val res = translate n_ext_def;
val res = translate n_zero_def;
val res = translate n_div_def;
val res = translate n_rem_def;
val res = translate n_ea_def;
val res = translate n_addr_def;
val res = translate wn_def;
val res = translate n_check_def;
val res = translate n_guard_def;
val res = translate n_load_def;
val res = translate n_store_def;
val res = translate n_ins_def;
val res = translate n_ok_def;
val res = translate n_rel19_def;
val res = translate n_bcond_def;
val res = translate n_cbnz_def;
val res = translate n_cmpv_def;
val res = translate n_jr_def;
val res = translate n_exit_def;
val res = translate n_next_def;
val res = translate n_path_def;
val res = translate n_get_def;
val res = translate n_fcnd_def;
val res = translate n_fuse_def;
val res = translate n_fused_def;
val res = translate n_body_def;
val res = translate n_stub_def;
val res = translate n_stubs_def;
val res = translate MIN_DEF;
val res = translate n_block_def;
val res = translate shared_nums_def;
val res = translate n_dispatch_def;
val res = translate loc_list_def;
val res = translate loc_at_def;
val res = translate n_near_def;
val res = translate a64_nums_def;
val res = translate leads_def;
val res = translate add_all_def;
val res = translate lead_set_def;
val res = translate mem_num_def;
val res = translate walk_def;
val res = translate close_def;
val res = translate members_def;
val res = translate starts_def;
val res = translate cov_of_def;
val res = translate rets_def;
val res = translate likely_def;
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
  usage = strlit "usage: nftr NAME < program.nfb > name.S\n"
End

val res = translate usage_def;

(* An error goes to standard error, and to the assembler as an #error, so that a build with it stops. *)
Definition failed_def:
  failed = strlit "#error nftr could not translate this file\n"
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
