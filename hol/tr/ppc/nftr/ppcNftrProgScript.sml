(* Backend P, NTL to 32-bit PowerPC (docs/design/translator-ppc.md): nftr-ppc, the program. It reads a .nfb file on standard input and
   writes ppc_bytes for its program on standard output. nftr_whole_prog_spec: what it writes is what the HOL function nftr says. *)
Theory ppcNftrProg
Ancestors
  cfApp basis_ffi machine ppc_ast ppcEnc ppcOps ppcBlock ppcCode ppcRun ppcEmit ppcFbytes ppcNftr
Libs
  preamble basis wordsLib blastLib

val _ = temp_delsimps ["NORMEQ_CONV"];

val _ = translation_extends "basisProg";
val _ = use_sub_check true;

(* ---- Word operations, in forms the translator takes ---- *)

Theorem hi16[local]:
  ((31 >< 16) (v : word32) : word16) = w2w (v >>> 16)
Proof
  BBLAST_TAC
QED

Theorem lo16[local]:
  ((15 >< 0) (v : word32) : word16) = w2w v
Proof
  BBLAST_TAC
QED

Theorem msb32[local]:
  word_msb (v : word32) <=> (v >>> 31 = 1w)
Proof
  BBLAST_TAC
QED

(* native, as a case: the translator takes it without an equality on alu. *)
Theorem native_case[local]:
  native f <=> case f of Mul => F | Mulhu => F | Cadd => F | Csub => F | Cmul => F | _ => T
Proof
  Cases_on `f` >> EVAL_TAC
QED

val words = [hi16, lo16, msb32];
fun tr th = translate (REWRITE_RULE words th);

(* ---- The functions, translated ---- *)

val _ = register_type ``:alu``;
val _ = register_type ``:ext``;
val _ = register_type ``:width``;
val _ = register_type ``:fbin``;
val _ = register_type ``:fcmp``;
val _ = register_type ``:fun1``;
val _ = register_type ``:instr``;
val _ = register_type ``:ppc_ast$instruction``;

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

val res = tr xf_def;
val res = tr df_def;
val res = tr enc_def;

val res = translate rk_def;
val res = translate rr_def;
val res = translate rfn_def;
val res = translate rtab_def;
val res = translate rfh_def;
val res = translate rfl_def;
val res = translate sbh_def;
val res = translate sbl_def;
val res = translate sch_def;
val res = translate scl_def;
val res = translate sah_def;
val res = translate sal_def;
val res = translate t0_def;
val res = translate t1_def;
val res = translate t2_def;
val res = translate t3_def;
val res = translate t4_def;
val res = translate rel24_def;
val res = translate b_to_def;
val res = translate bc_to_def;
val res = tr li32_def;
val res = translate ld_def;
val res = translate sd_def;
val res = translate ld2_def;
val res = translate ld4_def;
val res = translate sd2_def;

val res = translate mr_def;
val res = translate li_def;
val res = translate sign_def;
val res = translate add_code_def;
val res = translate sub_code_def;
val res = translate logic_code_def;
val res = translate borrow_code_def;
val res = translate ltu_code_def;
val res = translate slt_code_def;
val res = translate eq_code_def;
val res = translate shl_code_def;
val res = translate shr_code_def;
val res = translate sra_code_def;
val res = translate sext_code_def;
val res = translate zext32_code_def;
val res = translate mov_code_def;
val res = tr li_code_def;
val res = translate sel_code_def;

val res = translate native_case;
val res = translate alu_mc_def;
val res = translate ext_mc_def;
val res = translate sel_mc_def;
val res = translate body_def;
val res = translate fuel_code_def;
val res = translate nat_ok_def;
val res = translate bnz_code_def;
val res = translate jr_code_def;
val res = translate ins_code_def;
val res = translate stub_def;

val res = translate enter_code_def;
val res = translate status_code_def;
val res = translate reload_code_def;
val res = translate jump_code_def;
val res = translate hand_code_def;
val res = translate call_code_def;
val res = translate shared_def;

val res = translate be4_def;
val res = translate pro_words_def;
val res = translate epi_words_def;

val res = translate f_block_def;
val res = translate loc_list_def;
val res = translate loc_at_def;
val res = translate f_words_def;
val res = translate f_bytes_def;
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
  usage = strlit "usage: nftr-ppc < program.nfb > program.bin\n"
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

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
