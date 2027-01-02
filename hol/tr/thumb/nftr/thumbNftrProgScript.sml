(* Backend T (docs/design/translator-thumb.md): nftr-thumb, the program. It reads a .nfb file on standard input and writes
   thumb_bytes of its program on standard output. nftr_whole_prog_spec: what it writes is what the HOL function nftr says. *)
Theory thumbNftrProg
Ancestors
  cfApp basis_ffi machine ntl thumbStep thumbLower thumbArith thumbData thumbJump thumbExit thumbBlock thumbStack thumbCall
  thumbEmit thumbFbytes thumbNftr
Libs
  preamble basis blastLib

val _ = temp_delsimps ["NORMEQ_CONV"];

val _ = translation_extends "basisProg";
val _ = use_sub_check true;

(* The translator has no word extraction or complement: each is written with shifts, w2w and xor. *)
Theorem ext_rws[local]:
  ((31 >< 24) (v : word32) = w2w (v >>> 24) : word8) /\ ((23 >< 16) v = w2w (v >>> 16) : word8) /\
  ((15 >< 8) v = w2w (v >>> 8) : word8) /\ ((7 >< 0) v = w2w v : word8) /\
  ((15 >< 0) v = w2w v : word16) /\ ((31 >< 16) v = w2w (v >>> 16) : word16) /\
  ((7 >< 0) (h : word16) = w2w h : word8) /\ ((15 >< 8) h = w2w (h >>> 8) : word8) /\
  (~v = v ?? 0xFFFFFFFFw)
Proof
  rpt conj_tac >> BBLAST_TAC
QED

fun tr th = translate (REWRITE_RULE [ext_rws] th);

(* ---- The functions, translated ---- *)

val _ = register_type ``:alu``;
val _ = register_type ``:ext``;
val _ = register_type ``:width``;
val _ = register_type ``:fbin``;
val _ = register_type ``:fcmp``;
val _ = register_type ``:fun1``;
val _ = register_type ``:instr``;
val _ = register_type ``:tins``;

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

val res = tr tenc_def;
val res = tr ld2_def;
val res = tr st2_def;
val res = tr bin_def;
val res = tr ltu_ops_def;
val res = tr shl_ops_def;
val res = tr shr_ops_def;
val res = tr sra_ops_def;
val res = tr mul_ops_def;
val res = tr umull_ops_def;
val res = tr mulhu_ops_def;
val res = tr cadd_ops_def;
val res = tr csub_ops_def;
val res = tr cmul_fix_ops_def;
val res = tr mulc_ops_def;
val res = tr cmul_end_ops_def;
val res = tr cmul_ops_def;
val res = tr mov_tcode_def;
val res = tr sel_tcode_def;
val res = tr alu_tcode_def;
val res = tr ext_tcode_def;
val res = tr li_ops_def;
val res = tr li_tcode_def;
val res = tr ea_ops_def;
val res = tr lw_ops_def;
val res = tr ldb_ops_def;
val res = tr sw_ops_def;
val res = tr stb_ops_def;
val res = tr load_tcode_def;
val res = tr store_tcode_def;
val res = tr check_ops_def;
val res = tr jr_chk_ops_def;
val res = tr jr_disp_ops_def;
val res = tr jr_ops_def;
val res = tr entry_ops_def;
val res = tr li7_ops_def;
val res = tr far_ops_def;
val res = tr hand_ops_def;
val res = tr charge_ops_def;
val res = tr far_to_def;
val res = tr hand_to_def;
val res = tr charge_to_def;
val res = tr simple_def;
val res = tr guarded_def;
val res = tr bnz_blk_def;
val res = tr jr_disp7_def;
val res = tr jr_q_def;
val res = tr jr_blk_def;
val res = tr ok_t_def;
val res = tr tblk_def;
Theorem tblk_side[local]:
  !loc x tb n h i ins. tblk_side loc x tb n h i ins
Proof
  simp [fetch "-" "tblk_side_def"] >> rpt strip_tac >> rename1 `alu_tcode f _ _ _` >> Cases_on `f` >> simp [alu_tcode_def]
QED
val _ = update_precondition tblk_side;
val res = tr his_def;
val res = tr los_def;
val res = tr exit_code_def;
val res = tr ld_ops_def;
val res = tr load_code_def;
val res = tr shared_def;
val res = tr tab_ent_def;
val res = tr f_tblock_def;
val res = tr loc_list_def;
val res = tr loc_at_def;
val res = tr f_hws_def;
val res = tr f_bytes_def;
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
  usage = strlit "usage: nftr-thumb < program.nfb > program.bin\n"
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
