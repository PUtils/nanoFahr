(* Backend MIPS64 (docs/design/translator-mips64.md): nftr-mips64, the program. It reads a .nfb file on standard input and writes the
   assembly of one MIPS64 function, named by its argument, on standard output. nftr_whole_prog_spec: what it writes is what the HOL
   function nftr says. *)
Theory m64NftrProg
Ancestors
  cfApp basis_ffi machine ntl mips m64Step m64Ops m64Data m64Ins m64Block m64Code m64Run m64Emit m64Nftr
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
val _ = register_type ``:mips$instruction``;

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

(* The encoding. *)
val res = translate rr_def;
val res = translate ii_def;
val res = translate menc_def;

(* The operations. *)
val res = translate nop_def;
val res = translate boff_ml;
val res = translate b_to_def;
val res = translate f_vreg_def;
val res = translate vregs_def;
val res = translate li_code_ml;
val res = translate mov_code_def;
val res = translate ext_code_def;
val res = translate alu_code_def;
val res = translate sel_code_def;
Theorem native_ml[local]:
  native f <=> case f of Add => T | Sub => T | And => T | Or => T | Xor => T | Ltu => T | Slt => T | Eq => T | Shl => T
                       | Shr => T | Sra => T | Mul => T | Mulhu => T | _ => F
Proof
  Cases_on `f` >> simp [native_def]
QED

val res = translate native_ml;
val res = translate nat_ok_def;

(* The blocks, the shared code and the image. *)
Theorem neg_w16[local]:
  -1w : word16 = 65535w /\ -112w : word16 = 65424w
Proof
  EVAL_TAC
QED

val res = translate (REWRITE_RULE [neg_w16] fuel_code_def);
val res = translate stub_def;
val res = translate f_body_def;
val res = translate f_ins_def;
val res = translate f_block_def;
val res = translate f_loc_def;
val res = translate lds_r_def;
val res = translate sds_r_def;
val res = translate (CONJUNCT1 (SPEC_ALL lds_ml));
val res = translate (CONJUNCT2 (SPEC_ALL lds_ml));
val res = translate saved_def;
val res = translate (REWRITE_RULE [neg_w16] enter_code_def);
val res = translate status_code_def;
val res = translate reload_code_def;
val res = translate dispatch_code_def;
val res = translate step_code_def;
val res = translate leave_code_def;
val res = translate shared_def;
val res = translate f_words_def;

(* The file and the text. *)
Theorem img_nums_ml[local]:
  img_nums ft n = MAP (\w. w2n (w : word32)) (f_words ft n)
Proof
  rewrite_tac [img_nums_def] >> AP_THM_TAC >> AP_TERM_TAC >> rewrite_tac [FUN_EQ_THM] >> BETA_TAC >> rewrite_tac []
QED

val res = translate img_nums_ml;
val res = translate b_at_def;
val res = translate s32_def;
val res = translate s64_def;
val res = translate s_sorted_def;
val res = translate s_parse_def;
val res = translate s_fetch_def;
val res = translate ft_of_def;
val res = translate name_ok_def;
val res = translate line_def;
val res = translate bline_def;
val res = translate quad_def;
val res = translate head_def;
val res = translate code_bytes_def;
val res = translate marks_def;
val res = translate nftr_def;

(* ---- The program ---- *)

Definition usage_def:
  usage = strlit "usage: nftr-mips64 NAME < program.nfb > name.S\n"
End

val res = translate usage_def;

(* An error goes to standard error, and to the assembler as an #error, so that a build with it stops. *)
Definition failed_def:
  failed = strlit "#error nftr-mips64 could not translate this file\n"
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
