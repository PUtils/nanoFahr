(* The NTL backend for 32-bit ARM (docs/design/translator-armv6k.md): step lemmas for the shared code of arm32RunScript.sml, made as
   arm32StepScript.sml makes its own: loads and stores at sp and at the control block, the stack's adjustment, the limits and the
   return. *)
Theory arm32RunStep
Ancestors
  arm_step arm32Step
Libs
  wordsLib blastLib arm_stepLib

Theorem imm8_ok[local]:
  ((w2w (imm : word8) : word32) <=+ (255w : word32) <=> T)
Proof
  BBLAST_TAC
QED

Theorem imm12_ok[local]:
  ((11 >< 0) (w2w (imm : word12) : word32) <=+ (4095w : word32) <=> T) /\
  ((11 >< 0) imm <=+ (4095w : word32) <=> T)
Proof
  conj_tac >> BBLAST_TAC
QED

Theorem align4[local]:
  !x : word32. Align (x, 4) = (x >>> 2) << 2
Proof
  gen_tac >>
  `(x >>> 2) << 2 = n2w (2 ** 2) * n2w (w2n (x >>> 2))` by rewrite_tac [wordsTheory.WORD_MUL_LSL, wordsTheory.n2w_w2n] >>
  pop_assum SUBST1_TAC >> rewrite_tac [wordsTheory.word_mul_n2w, wordsTheory.w2n_lsr, armTheory.Align_def] >>
  rewrite_tac [EVAL ``2n ** 2``]
QED

(* A branch offset: 24 bits, times 4, always in reach and aligned. *)
Theorem br_ok[local]:
  !w : word24. (-33554432w <= ((sw2sw w : word32) << 2) <=> T) /\ (((sw2sw w : word32) << 2) <= 33554428w <=> T) /\
               (Aligned ((sw2sw w : word32) << 2, 4n) <=> T) /\ ((25 >< 2) ((sw2sw w : word32) << 2) : word24) = w
Proof
  gen_tac >> rewrite_tac [armTheory.Aligned_def, align4] >> rpt conj_tac >> BBLAST_TAC
QED

(* ---- The machinery ---- *)

val enc_rws = [armTheory.encode_def, armTheory.e_data_def, armTheory.e_load_def, armTheory.e_store_def,
               armTheory.e_multiply_def, armTheory.e_media_def, armTheory.EncodeImmShift_def, armTheory.EncodeRegShift_def,
               armTheory.EncodeAddSubOpc_def, armTheory.e_branch_def, boolTheory.LET_DEF, imm12_ok, imm8_ok, br_ok];
val enc_ss = srw_ss() ++ bitstringLib.v2w_n2w_ss ++ wordsLib.WORD_EXTRACT_ss;
fun enc_conv tm = SIMP_CONV enc_ss enc_rws tm;

val bool1 = rhs o concl o blastLib.BBLAST_CONV o fcpSyntax.mk_fcp_index;
(* The instruction's 32 bits, most significant first, and the theorem giving its enc. *)
fun bits_of ci =
  let val eth = enc_conv (mk_comb (prim_mk_const {Thy = "arm", Name = "encode"}, ci))
      val w = rand (rhs (concl eth))
      val bs = List.tabulate (32, fn i => bool1 (w, numLib.term_of_int (31 - i)))
      val enc_th = REWRITE_RULE [eth] (SPEC_ALL (REWRITE_CONV [enc_def] (mk_comb (``enc``, ci))))
                   |> SIMP_RULE (srw_ss()) []
  in (enc_th, listSyntax.mk_list (bs, Type.bool)) end;

val ev6 = arm_stepLib.arm_eval "v6K,le,arm";
val ev7 = arm_stepLib.arm_eval "v7,le,arm";
val st = ``s : arm_state``;
val ms = ``ms : arm_state``;

(* The registers of user mode, by number. *)
val R_user = LIST_CONJ (List.tabulate (15, fn i => EVAL ``R_mode 16w ^(wordsSyntax.mk_wordii (i, 4))``));

Theorem v2w12[local]:
  !w : word12. v2w [w ' 11; w ' 10; w ' 9; w ' 8; w ' 7; w ' 6; w ' 5; w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w8[local]:
  !w : word8. (v2w [w ' 7; w ' 6; w ' 5; w ' 4] : word4) @@ (v2w [w ' 3; w ' 2; w ' 1; w ' 0] : word4) = w
Proof
  BBLAST_TAC
QED

Theorem v2w8b[local]:
  !w : word8. v2w [w ' 7; w ' 6; w ' 5; w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w24[local]:
  !w : word24. v2w [w ' 23; w ' 22; w ' 21; w ' 20; w ' 19; w ' 18; w ' 17; w ' 16; w ' 15; w ' 14; w ' 13; w ' 12;
                    w ' 11; w ' 10; w ' 9; w ' 8; w ' 7; w ' 6; w ' 5; w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem br_clean[local]:
  !w : word24. ((sw2sw ((w @@ (0w : word2)) : 26 word) : word32) = ((sw2sw w : word32) << 2)) /\ 
               (aligned 2 ((sw2sw w : word32) << 2) <=> T)
Proof
  gen_tac >> conj_tac >- BBLAST_TAC >> simp_tac std_ss [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

val clean_ss = srw_ss() ++ bitstringLib.v2w_n2w_ss;
val clean_rws = [R_user, wordsTheory.SHIFT_ZERO, wordsTheory.WORD_ADD_0, combinTheory.UPDATE_EQ, v2w12, v2w8, v2w8b, v2w24, br_clean];

(* The model's theorem for instruction bits v, condition case x, under ev, with the state ms and user mode. *)
fun model_thm ev x v =
  ev (x, v) |> INST [st |-> ms] |> PROVE_HYP (ASSUME ``^ms.CPSR.M = 16w``)
  |> Conv.CONV_RULE (SIMP_CONV clean_ss (ASSUME ``^ms.CPSR.M = 16w`` :: clean_rws))
  |> utilsLib.ALL_HYP_CONV_RULE (SIMP_CONV clean_ss (ASSUME ``^ms.CPSR.M = 16w`` :: clean_rws));

(* The hypotheses of a model theorem that arm32_ok and the code do not give: the flags a condition tests, and the alignment of an
   access. *)
fun extra th =
  List.filter (fn h => not (can (find_term (fn t => same_const t ``arm_state_MEM`` orelse
                                                    same_const t ``arm_state_Architecture`` orelse
                                                    same_const t ``arm_state_exception`` orelse
                                                    same_const t ``arm_state_Extensions`` orelse
                                                    same_const t ``GoodMode``)) h) andalso
                       not (aconv h ``aligned 2 (^ms.REG RName_PC)``) andalso
                       not (aconv h ``^ms.CPSR.M = 16w``) andalso
                       not (List.exists (fn f => aconv h (mk_neg (mk_comb (f, ``^ms.CPSR``))))
                              [``PSR_E``, ``PSR_J``, ``PSR_T``]) andalso
                       not (is_neg h andalso is_eq (dest_neg h) andalso wordsSyntax.is_word_literal (lhs (dest_neg h))))
    (hyp th);

(* A step lemma: name, the condition case (as arm_eval takes it), the instruction. *)
fun step_lemma name x ci =
  let val (enc_th, v) = bits_of ci
      val th6 = model_thm ev6 x v
      val th7 = model_thm ev7 x v
      val cond = extra th6
      val () = if aconv (concl th6) (concl th7) then ()
               else raise mk_HOL_ERR "arm32Step" "step_lemma" (name ^ ": ARMv6K and ARMv7-A differ")
      val code = ``word_at ^ms.MEM (^ms.REG RName_PC) (enc ^ci)``
      val hyp_tm = list_mk_conj ([``arm32_ok ^ms``, code] @ cond)
      val goal = mk_forall (ms, mk_imp (hyp_tm, concl th6))
      fun from th =
        mp_tac (REWRITE_RULE [AND_IMP_INTRO] (DISCH_ALL th)) >> impl_tac THENL
        [rpt conj_tac >> fs [arm32_ok_def, word_at_def, enc_th, arm_stepTheory.GoodMode_def] >>
         rfs [] >> TRY BBLAST_TAC,
         simp []]
      val tac = gen_tac >> strip_tac >> `ms.CPSR.M = 16w` by fs [arm32_ok_def] >>
                `ms.Architecture = ARMv6K \/ ms.Architecture = ARMv7_A` by fs [arm32_ok_def] >>
                pop_assum strip_assume_tac >| [from th6, from th7]
  in save_thm (name, prove (goal, tac)) before print ("step lemma " ^ name ^ "\n") end;


val al = ``14w : word4``;
val w4 = fn i => wordsSyntax.mk_wordii (i, 4);
fun imm12 i = wordsSyntax.mk_wordii (i, 12);

(* ldr t, [n, #imm] and str t, [n, #imm]. *)
fun ldr t n = step_lemma ("step_ldr_" ^ Int.toString t ^ "_" ^ Int.toString n) [true]
  ``(^al, Load (LoadWord (T, T, F, ^(w4 t), ^(w4 n), immediate_form1 (w2w (imm : word12)))))``;
fun str t n = step_lemma ("step_str_" ^ Int.toString t ^ "_" ^ Int.toString n) [true]
  ``(^al, Store (StoreWord (T, T, F, ^(w4 t), ^(w4 n), immediate_form1 (w2w (imm : word12)))))``;

val _ = List.app (fn (t, n) => ignore (ldr t n))
  [(12, 13), (0, 12), (1, 12), (4, 12), (5, 12), (6, 12), (7, 12), (8, 12),
   (4, 13), (5, 13), (6, 13), (7, 13), (8, 13), (9, 13), (10, 13), (11, 13), (14, 13)];
val _ = List.app (fn (t, n) => ignore (str t n))
  [(0, 13), (1, 13), (4, 13), (5, 13), (6, 13), (7, 13), (8, 13), (9, 13), (10, 13), (11, 13), (14, 13),
   (0, 12), (1, 12), (6, 12), (7, 12)];

(* sub sp, sp, #48 and add sp, sp, #48. *)
val _ = step_lemma "step_sub_sp" [true] ``(^al, Data (ArithLogicImmediate (2w, F, 13w, 13w, 48w)))``;
val _ = step_lemma "step_add_sp" [true] ``(^al, Data (ArithLogicImmediate (4w, F, 13w, 13w, 48w)))``;

(* A limit from the size in r8: subs d, r8, #k; movcc d, #0. *)
fun lim d k =
  (step_lemma ("step_subs_" ^ Int.toString d) [true]
     ``(^al, Data (ArithLogicImmediate (2w, T, ^(w4 d), 8w, ^(imm12 k))))``;
   step_lemma ("step_movcc_" ^ Int.toString d ^ "_t") [false, true] ``(3w : word4, Data (Move (F, F, ^(w4 d), 0w)))``;
   step_lemma ("step_movcc_" ^ Int.toString d ^ "_f") [true, false] ``(3w : word4, Data (Move (F, F, ^(w4 d), 0w)))``);
val _ = lim 10 1;
val _ = lim 11 3;
val _ = lim 14 7;

(* mov r0, r12; bx lr. *)
val _ = step_lemma "step_mov0_12" [true] ``(^al, Data (Register (13w, F, 0w, 0w, 12w, SRType_LSL, 0)))``;
val _ = step_lemma "step_bx14" [true] ``(^al, Branch (BranchExchange 14w))``;
