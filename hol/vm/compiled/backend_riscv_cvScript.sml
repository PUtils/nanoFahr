(* CakeML's backend_x64_cv for RISC-V, which CakeML does not have: the riscv-specialised backend functions (backend_riscv) as cv
   equations, so that cv_eval can run from_word_0_riscv and to_livesets_0_riscv on a Pancake program, and riscv_export for the
   assembly. The encoder first: riscv_enc, through the L3 model's Encode. The rest follows backend_x64_cv line by line. *)
Theory backend_riscv_cv[no_sig_docs]
Ancestors
  cv_std backend_cv backend_64_cv backend_riscv riscv riscv_target to_data_cv export_riscv riscv_config
Libs
  preamble cv_transLib

(* ---- The encoder ---- *)

Theorem IN_INSERT[cv_inline,local] = IN_INSERT;
Theorem NOT_IN_EMPTY[cv_inline,local] = NOT_IN_EMPTY;
Theorem v2w_sing[cv_inline,local] = miscTheory.v2w_sing;

(* The model's instruction formats. cv_auto_trans does not find their definitions by itself. *)
val _ = List.app (ignore o cv_auto_trans)
  [riscvTheory.Rtype_def, riscvTheory.R4type_def, riscvTheory.Itype_def, riscvTheory.Stype_def, riscvTheory.SBtype_def,
   riscvTheory.Utype_def, riscvTheory.UJtype_def, riscvTheory.opc_def, riscvTheory.amofunc_def];
val _ = cv_auto_trans riscvTheory.Encode_def;
val _ = cv_trans riscv_targetTheory.riscv_encode_def;
val _ = cv_trans asmSemTheory.is_test_def;
(* riscv_ast tests bits with w ' n, which cv cannot translate; word_bit n w says the same for n below the width. *)
Theorem fcp_index_word_bit[local]:
  !(w:word64) n. n < 64 ==> (w ' n <=> word_bit n w)
Proof
  simp[wordsTheory.word_bit]
QED

Theorem fcp_index_word_bit32[local]:
  !(w:word32) n. n < 32 ==> (w ' n <=> word_bit n w)
Proof
  simp[wordsTheory.word_bit]
QED

val _ = cv_auto_trans (SRULE [SF LET_ss, fcp_index_word_bit, fcp_index_word_bit32] riscv_targetTheory.riscv_const32_def);

(* riscv_bop_r, riscv_sh, riscv_shv and riscv_memop give a constructor, a function, which cv cannot hold: each is replaced by a
   case on the operation with the constructor applied. *)
Theorem riscv_bop_r_app[local]:
  !b x. riscv_bop_r b x = case b of Add => ADD x | Sub => SUB x | And => AND x | Or => OR x | Xor => XOR x
Proof
  Cases >> rw[riscv_targetTheory.riscv_bop_r_def]
QED

Theorem riscv_sh_app[local]:
  !sh x A. (if sh = Ror then A else [Shift (riscv_sh sh x)]) =
           case sh of Lsl => [Shift (SLLI x)] | Lsr => [Shift (SRLI x)] | Asr => [Shift (SRAI x)] | Ror => A
Proof
  Cases >> rw[riscv_targetTheory.riscv_sh_def]
QED

Theorem riscv_shv_app[local]:
  !sh x A. (if sh = Ror then A else [Shift (riscv_shv sh x)]) =
           case sh of Lsl => [Shift (SLL x)] | Lsr => [Shift (SRL x)] | Asr => [Shift (SRA x)] | Ror => A
Proof
  Cases >> rw[riscv_targetTheory.riscv_shv_def]
QED

Theorem riscv_memop_app[local]:
  !mop P Q. (case riscv_memop mop of INL f => P f | INR f => Q f) =
            case mop of Load => P LD | Load32 => P LWU | Load16 => P LHU | Load8 => P LBU
                      | Store => Q SD | Store32 => Q SW | Store16 => Q SH | Store8 => Q SB
Proof
  Cases >> rw[riscv_targetTheory.riscv_memop_def]
QED

val _ = cv_auto_trans (SRULE [SF LET_ss, fcp_index_word_bit, riscv_bop_r_app, riscv_targetTheory.riscv_bop_i_def,
                              riscv_sh_app, riscv_shv_app, riscv_memop_app] riscv_targetTheory.riscv_ast_def);
val _ = cv_auto_trans (riscv_targetTheory.riscv_enc_def |> SRULE [combinTheory.o_DEF, LIST_BIND_def, FUN_EQ_THM]);

(* ---- The backend, as in backend_x64_cv ---- *)

val pre = cv_auto_trans_pre "" comp_riscv_def;

Theorem comp_riscv_pre[cv_pre,local]:
  ∀perf v bs kf. comp_riscv_pre perf v bs kf
Proof
  gen_tac \\ gen_tac \\ completeInduct_on ‘prog_size (K 0) v’
  \\ rw [] \\ gvs [PULL_FORALL]
  \\ rw [] \\ simp [Once pre]
  \\ rw [] \\ gvs []
  \\ last_x_assum irule
  \\ gvs [wordLangTheory.prog_size_def]
QED

val _ = cv_auto_trans compile_prog_riscv_def;

val pre = cv_auto_trans_pre "" compile_word_to_stack_riscv_def;

Theorem compile_word_to_stack_riscv_pre[cv_pre]:
  ∀perf k v bitmaps. compile_word_to_stack_riscv_pre perf k v bitmaps
Proof
  Induct_on`v`
  \\ rw [] \\ simp [Once pre]
QED

Theorem fp_reg_ok_riscv_def[local,cv_inline] = fp_reg_ok_riscv_def;

val _ = cv_auto_trans inst_ok_riscv_def;
val _ = cv_auto_trans asm_ok_riscv_def;
val _ = cv_auto_trans line_ok_light_riscv_def;
val _ = cv_auto_trans sec_ok_light_riscv_def;

val pre = cv_trans_pre "" enc_lines_again_riscv_def;

Theorem enc_lines_again_riscv_pre[cv_pre,local]:
  ∀labs ffis pos v0 v. enc_lines_again_riscv_pre labs ffis pos v0 v
Proof
  Induct_on ‘v0’ \\ simp [Once pre]
QED

val pre = cv_trans_pre "" enc_secs_again_riscv_def;

Theorem enc_secs_again_riscv_pre[cv_pre,local]:
  ∀pos labs ffis v. enc_secs_again_riscv_pre pos labs ffis v
Proof
  Induct_on ‘v’ \\ simp [Once pre]
QED

val pre = cv_auto_trans_pre "" remove_labels_loop_riscv_def;

Theorem remove_labels_loop_riscv_pre[cv_pre]:
  ∀clock pos init_labs ffis sec_list.
    remove_labels_loop_riscv_pre clock pos init_labs ffis sec_list
Proof
  Induct_on ‘clock’ \\ simp [Once pre]
QED

val _ = cv_trans enc_line_riscv_def;
val _ = cv_auto_trans enc_sec_riscv_def;
val _ = cv_auto_trans enc_sec_list_riscv_def;
val _ = cv_trans remove_labels_riscv_def;
val _ = cv_auto_trans compile_lab_riscv_def;
val _ = cv_trans lab_to_target_riscv_def;
val _ = cv_trans from_lab_riscv_def;

val _ = cv_trans (from_stack_riscv_def
  |> SRULE [data_to_wordTheory.max_heap_limit_def,backend_commonTheory.word_shift_def]);

val _ = cv_auto_trans from_word_riscv_def;

val pre = cv_trans_pre "" get_forced_riscv_def;
Theorem get_forced_riscv_pre[cv_pre,local]:
  ∀v acc. get_forced_riscv_pre v acc
Proof
  gen_tac \\ completeInduct_on ‘prog_size (K 0) v’
  \\ rw [] \\ gvs [PULL_FORALL]
  \\ simp [Once pre] \\ rw []
  \\ gvs [] \\ last_x_assum $ irule
  \\ gvs [wordLangTheory.prog_size_def]
QED

val _ = cv_trans word_alloc_inlogic_riscv_def;

val pre = cv_trans_pre "" inst_select_exp_riscv_def;
Theorem inst_select_exp_riscv_pre[cv_pre]:
  ∀v tar temp. inst_select_exp_riscv_pre tar temp v
Proof
  gen_tac \\ completeInduct_on ‘exp_size (K 0) v’
  \\ rw [] \\ gvs [PULL_FORALL]
  \\ rw [] \\ simp [Once pre]
  \\ rw [] \\ gvs []
  \\ last_x_assum irule
  \\ gvs [wordLangTheory.exp_size_def]
QED

val pre = cv_trans_pre "" inst_select_riscv_def;
Theorem inst_select_riscv_pre[cv_pre,local]:
  ∀v temp. inst_select_riscv_pre temp v
Proof
  gen_tac \\ completeInduct_on ‘prog_size (K 0) v’
  \\ rw [] \\ gvs [PULL_FORALL]
  \\ simp [Once pre] \\ rw []
  \\ first_x_assum irule \\ gvs [wordLangTheory.prog_size_def]
QED

val pre = each_inlogic_riscv_def |> cv_trans_pre "";
Theorem each_inlogic_riscv_pre[cv_pre,local]:
  ∀v. each_inlogic_riscv_pre v
Proof
  Induct \\ rw [] \\ simp [Once pre]
QED

val _ = cv_trans word_to_word_inlogic_riscv_def;
val _ = cv_trans from_word_0_riscv_def;

val _ = cv_auto_trans backend_riscvTheory.to_livesets_0_riscv_def;

(* ---- The assembly ---- *)

Definition export_funcs_alt_riscv_def:
  export_funcs_alt_riscv [] e = e /\
  export_funcs_alt_riscv (x::xs) e = export_funcs_alt_riscv xs (export_func e x)
End

Theorem export_funcs_alt_riscv_thm[local]:
  !xs e. export_funcs_alt_riscv xs e = FOLDL export_func e xs
Proof
  Induct >> rw[export_funcs_alt_riscv_def]
QED

val _ = cv_auto_trans export_funcs_alt_riscv_def;

val _ = cv_auto_trans
        (export_riscvTheory.export_funcs_def
           |> SRULE [combinTheory.o_DEF, combinTheory.C_DEF, GSYM export_funcs_alt_riscv_thm, MEM_EXISTS]);

val _ = cv_auto_trans
        (export_riscvTheory.riscv_export_def
           |> REWRITE_RULE [to_words_line_word, to_words_line_byte, split16_eq_chunks16]);
