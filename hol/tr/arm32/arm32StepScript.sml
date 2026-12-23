(* The NTL backend for 32-bit ARM (docs/design/translator-armv6k.md): what each ARM instruction the backend uses does, as HOL4's L3
   model of ARM (examples/l3-machine-code/arm) has it, in ARM mode and user mode, on ARMv6K and on ARMv7-A alike.

   Each lemma is one instruction, placed at the pc by the model's own encoder: NextStateARM takes it to the state the lemma names. The
   lemmas are made by arm_stepLib's evaluation of the instruction's bits, once with the architecture set to ARMv6K and once to ARMv7-A;
   an instruction ARMv6K does not have gives no theorem under the first, so nothing here uses one. *)
Theory arm32Step
Ancestors
  arm_step
Libs
  wordsLib blastLib arm_stepLib

(* ---- Where an instruction sits, and the state it can run in ---- *)

(* The four bytes of w at a, little-endian. *)
Definition word_at_def:
  word_at (m : word32 -> word8) a (w : word32) <=>
    m a = (7 >< 0) w /\ m (a + 1w) = (15 >< 8) w /\ m (a + 2w) = (23 >< 16) w /\ m (a + 3w) = (31 >< 24) w
End

(* An instruction under its condition, as the model encodes it in ARM mode; one the model cannot encode is 0w. *)
Definition enc_def:
  enc (c : word4, i) = case encode (c, i) of ARM w => w | _ => 0w
End

(* What every step lemma asks of the state: user mode, ARM mode, little-endian, no Jazelle, no security extension, no exception
   pending, the pc on a word, and an architecture the code runs on. *)
Definition arm32_ok_def:
  arm32_ok (ms : arm_state) <=>
    ms.CPSR.M = 16w /\ ~ms.CPSR.E /\ ~ms.CPSR.J /\ ~ms.CPSR.T /\ ~ms.Extensions Extension_Security /\
    (ms.Architecture = ARMv6K \/ ms.Architecture = ARMv7_A) /\ ms.exception = NoException /\ aligned 2 (ms.REG RName_PC)
End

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

(* ---- Data processing on pairs of words ---- *)

val al = ``14w : word4``;
fun data opc s d n m = ``(^al, Data (Register (^opc, ^s, ^d, ^n, ^m, SRType_LSL, 0)))``;

val step_adds = step_lemma "step_adds" [true] (data ``4w:word4`` T ``0w:word4`` ``0w:word4`` ``2w:word4``);
val step_adc = step_lemma "step_adc" [true] (data ``5w:word4`` F ``1w:word4`` ``1w:word4`` ``3w:word4``);
val step_subs = step_lemma "step_subs" [true] (data ``2w:word4`` T ``0w:word4`` ``0w:word4`` ``2w:word4``);
val step_sbc = step_lemma "step_sbc" [true] (data ``6w:word4`` F ``1w:word4`` ``1w:word4`` ``3w:word4``);

val w4 = fn i => wordsSyntax.mk_wordii (i, 4);
fun dp name opc s d n m = step_lemma name [true] (data (w4 opc) (if s then T else F) (w4 d) (w4 n) (w4 m));
val _ = dp "step_and0" 0 false 0 0 2;
val _ = dp "step_and1" 0 false 1 1 3;
val _ = dp "step_orr0" 12 false 0 0 2;
val _ = dp "step_orr1" 12 false 1 1 3;
val _ = dp "step_eor0" 1 false 0 0 2;
val _ = dp "step_eor1" 1 false 1 1 3;
val _ = dp "step_add1" 4 false 1 1 3;
val _ = dp "step_sbcs12" 6 true 12 1 3;

val _ = step_lemma "step_mul3" [true] ``(^al, Multiply (Multiply32 (F, 3w, 0w, 3w)))``;
val _ = step_lemma "step_mla3" [true] ``(^al, Multiply (MultiplyAccumulate (F, 3w, 1w, 2w, 3w)))``;
val _ = step_lemma "step_umull" [true] ``(^al, Multiply (MultiplyLong (F, F, F, 1w, 0w, 0w, 2w)))``;

val _ = step_lemma "step_cmp02" [true] ``(^al, Data (TestCompareRegister (2w, 0w, 2w, SRType_LSL, 0)))``;
val step_cmpeq13_t = step_lemma "step_cmpeq13_t" [false, true] ``(0w : word4, Data (TestCompareRegister (2w, 1w, 3w, SRType_LSL, 0)))``;
val step_cmpeq13_f = step_lemma "step_cmpeq13_f" [true, false] ``(0w : word4, Data (TestCompareRegister (2w, 1w, 3w, SRType_LSL, 0)))``;

fun mov c d i = ``(^c, Data (Move (F, F, ^(w4 d), ^(wordsSyntax.mk_wordii (i, 12)))))``;
val _ = step_lemma "step_mov0_0" [true] (mov al 0 0);
val _ = step_lemma "step_mov1_0" [true] (mov al 1 0);
val step_movcc_t = step_lemma "step_movcc_t" [false, true] (mov ``3w : word4`` 0 1);
val step_movcc_f = step_lemma "step_movcc_f" [true, false] (mov ``3w : word4`` 0 1);
val step_movlt_t = step_lemma "step_movlt_t" [false, true] (mov ``11w : word4`` 0 1);
val step_movlt_f = step_lemma "step_movlt_f" [true, false] (mov ``11w : word4`` 0 1);
val step_moveq_t = step_lemma "step_moveq_t" [false, true] (mov ``0w : word4`` 0 1);
val step_moveq_f = step_lemma "step_moveq_f" [true, false] (mov ``0w : word4`` 0 1);

(* ---- Shifts of a pair by a register: the count masked to 6 bits, its distance from 32 both ways ---- *)

fun imm12 i = wordsSyntax.mk_wordii (i, 12);
fun ali name opc s d n i = step_lemma name [true] ``(^al, Data (ArithLogicImmediate (^(w4 opc), ^(if s then T else F), ^(w4 d), ^(w4 n), ^(imm12 i))))``;
val _ = ali "step_and2_63" 0 false 2 2 63;
val _ = ali "step_sub3_32" 2 false 3 2 32;
val _ = ali "step_subs3_32" 2 true 3 2 32;
val _ = ali "step_rsb12_32" 3 false 12 2 32;

(* mov d, n, <shift> s *)
fun shr name d n t sr = step_lemma name [true] ``(^al, Data (ShiftRegister (F, F, ^(w4 d), ^(w4 n), ^t, ^(w4 sr))))``;
val _ = shr "step_lsl0_2" 0 0 ``SRType_LSL`` 2;
val _ = shr "step_lsl1_2" 1 1 ``SRType_LSL`` 2;
val _ = shr "step_lsr0_2" 0 0 ``SRType_LSR`` 2;
val _ = shr "step_lsr1_2" 1 1 ``SRType_LSR`` 2;
val _ = shr "step_asr1_2" 1 1 ``SRType_ASR`` 2;

(* orr d, d, m, <shift> s *)
fun orrs name d m t sr = step_lemma name [true]
  ``(^al, Data (RegisterShiftedRegister (12w, F, ^(w4 d), ^(w4 d), ^(w4 m), ^t, ^(w4 sr))))``;
val _ = orrs "step_orr1_0lsl3" 1 0 ``SRType_LSL`` 3;
val _ = orrs "step_orr1_0lsr12" 1 0 ``SRType_LSR`` 12;
val _ = orrs "step_orr0_1lsl12" 0 1 ``SRType_LSL`` 12;
val _ = orrs "step_orr0_1lsr3" 0 1 ``SRType_LSR`` 3;

(* movpl r0, r1, asr r3 *)
val step_movpl_t = step_lemma "step_movpl_t" [false, true] ``(5w : word4, Data (ShiftRegister (F, F, 0w, 1w, SRType_ASR, 3w)))``;
val step_movpl_f = step_lemma "step_movpl_f" [true, false] ``(5w : word4, Data (ShiftRegister (F, F, 0w, 1w, SRType_ASR, 3w)))``;

(* ---- Moves, extensions and constants ---- *)

val _ = step_lemma "step_sxtb0" [true] ``(^al, Media (ExtendByte (F, 0w, 15w, 0w, 0)))``;
val _ = step_lemma "step_sxth0" [true] ``(^al, Media (ExtendHalfword (F, 0w, 15w, 0w, 0)))``;
val _ = step_lemma "step_asr1_0_31" [true] ``(^al, Data (ShiftImmediate (F, F, 1w, 0w, SRType_ASR, 31)))``;

(* The four bytes of a constant: mov r0, #b0; orr r0, r0, #b1 << 8; orr r0, r0, #b2 << 16; orr r0, r0, #b3 << 24. *)
val _ = step_lemma "step_mov0_b" [true] ``(^al, Data (Move (F, F, 0w, w2w (b : word8))))``;
val _ = step_lemma "step_orr0_b8" [true] ``(^al, Data (ArithLogicImmediate (12w, F, 0w, 0w, 0xC00w || w2w (b : word8))))``;
val _ = step_lemma "step_orr0_b16" [true] ``(^al, Data (ArithLogicImmediate (12w, F, 0w, 0w, 0x800w || w2w (b : word8))))``;
val _ = step_lemma "step_orr0_b24" [true] ``(^al, Data (ArithLogicImmediate (12w, F, 0w, 0w, 0x400w || w2w (b : word8))))``;

(* ---- The fuel in r6:r7, and branches ---- *)

val _ = step_lemma "step_subs6" [true] ``(^al, Data (ArithLogicImmediate (2w, T, 6w, 6w, w2w (i : word8))))``;
val _ = step_lemma "step_sbcs7_0" [true] ``(^al, Data (ArithLogicImmediate (6w, T, 7w, 7w, 0w)))``;
val _ = step_lemma "step_adds6" [true] ``(^al, Data (ArithLogicImmediate (4w, T, 6w, 6w, w2w (i : word8))))``;
val _ = step_lemma "step_adc7_0" [true] ``(^al, Data (ArithLogicImmediate (5w, F, 7w, 7w, 0w)))``;
val _ = step_lemma "step_b" [true] ``(^al, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2)))``;
val step_bcc_t = step_lemma "step_bcc_t" [false, true] ``(3w : word4, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2)))``;
val step_bcc_f = step_lemma "step_bcc_f" [true, false] ``(3w : word4, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2)))``;
val step_bcs_t = step_lemma "step_bcs_t" [false, true] ``(2w : word4, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2)))``;
val step_bcs_f = step_lemma "step_bcs_f" [true, false] ``(2w : word4, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2)))``;

(* ---- The bounds check: the address b + imm into r12 (low) and r3 (high), then the comparison with a limit ---- *)

val _ = step_lemma "step_mov2_b" [true] ``(^al, Data (Move (F, F, 2w, w2w (b : word8))))``;
val _ = step_lemma "step_orr2_b8" [true] ``(^al, Data (ArithLogicImmediate (12w, F, 2w, 2w, 0xC00w || w2w (b : word8))))``;
val _ = step_lemma "step_orr2_b16" [true] ``(^al, Data (ArithLogicImmediate (12w, F, 2w, 2w, 0x800w || w2w (b : word8))))``;
val _ = step_lemma "step_orr2_b24" [true] ``(^al, Data (ArithLogicImmediate (12w, F, 2w, 2w, 0x400w || w2w (b : word8))))``;
val _ = step_lemma "step_asr3_2_31" [true] ``(^al, Data (ShiftImmediate (F, F, 3w, 2w, SRType_ASR, 31)))``;
val _ = dp "step_adds12" 4 true 12 0 2;
val _ = dp "step_adc3" 5 false 3 1 3;
val _ = step_lemma "step_cmp3_0" [true] ``(^al, Data (TestCompareImmediate (2w, 3w, 0w)))``;
fun cmpeq_lim name l =
  (step_lemma (name ^ "_t") [false, true] ``(0w : word4, Data (TestCompareRegister (2w, 12w, ^(w4 l), SRType_LSL, 0)))``;
   step_lemma (name ^ "_f") [true, false] ``(0w : word4, Data (TestCompareRegister (2w, 12w, ^(w4 l), SRType_LSL, 0)))``);
val _ = cmpeq_lim "step_cmpeq12_8" 8;
val _ = cmpeq_lim "step_cmpeq12_10" 10;
val _ = cmpeq_lim "step_cmpeq12_11" 11;
val _ = cmpeq_lim "step_cmpeq12_14" 14;

(* ---- Accesses at r5 + r12 ---- *)

val rf = ``register_form1 (12w, SRType_LSL, 0)``;
val _ = step_lemma "step_ldrb0" [true] ``(^al, Load (LoadByte (T, T, T, F, 0w, 5w, ^rf)))``;
val _ = step_lemma "step_ldrh0" [true] ``(^al, Load (LoadHalf (T, T, T, F, 0w, 5w, ^rf)))``;
val _ = step_lemma "step_ldr0" [true] ``(^al, Load (LoadWord (T, T, F, 0w, 5w, ^rf)))``;
val _ = step_lemma "step_strb0" [true] ``(^al, Store (StoreByte (T, T, F, 0w, 5w, ^rf)))``;
val _ = step_lemma "step_strh0" [true] ``(^al, Store (StoreHalf (T, T, F, 0w, 5w, ^rf)))``;
val _ = step_lemma "step_str0" [true] ``(^al, Store (StoreWord (T, T, F, 0w, 5w, ^rf)))``;
val _ = step_lemma "step_ldrd12" [true] ``(^al, Load (LoadDual (T, T, F, 0w, 1w, 5w, register_form2 12w)))``;
val _ = step_lemma "step_strd12" [true] ``(^al, Store (StoreDual (T, T, F, 0w, 1w, 5w, register_form2 12w)))``;

(* The alignment test before an access of 2, 4 or 8 bytes: tst r12, #n-1, then bne to the hand-over. *)
val _ = step_lemma "step_tst12_1" [true] ``(^al, Data (TestCompareImmediate (0w, 12w, 1w)))``;
val _ = step_lemma "step_tst12_3" [true] ``(^al, Data (TestCompareImmediate (0w, 12w, 3w)))``;
val _ = step_lemma "step_tst12_7" [true] ``(^al, Data (TestCompareImmediate (0w, 12w, 7w)))``;
val step_bne_t = step_lemma "step_bne_t" [false, true] ``(1w : word4, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2)))``;
val step_bne_f = step_lemma "step_bne_f" [true, false] ``(1w : word4, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2)))``;

(* ---- Exits ---- *)

(* XBranch: orrs r0, r0, r1 sets Z when the register is 0. *)
val _ = dp "step_orrs0_1" 12 true 0 0 1;
(* XJump: code_len into r12, cmp r1, #0; cmpeq r0, r12; then add r12, pc, r0, lsl #2 and bx r12 into the table. *)
val _ = step_lemma "step_mov12_b" [true] ``(^al, Data (Move (F, F, 12w, w2w (b : word8))))``;
val _ = step_lemma "step_orr12_b8" [true] ``(^al, Data (ArithLogicImmediate (12w, F, 12w, 12w, 0xC00w || w2w (b : word8))))``;
val _ = step_lemma "step_orr12_b16" [true] ``(^al, Data (ArithLogicImmediate (12w, F, 12w, 12w, 0x800w || w2w (b : word8))))``;
val _ = step_lemma "step_orr12_b24" [true] ``(^al, Data (ArithLogicImmediate (12w, F, 12w, 12w, 0x400w || w2w (b : word8))))``;
val _ = step_lemma "step_cmp1_0" [true] ``(^al, Data (TestCompareImmediate (2w, 1w, 0w)))``;
val _ = step_lemma "step_cmpeq0_12_t" [false, true] ``(0w : word4, Data (TestCompareRegister (2w, 0w, 12w, SRType_LSL, 0)))``;
val _ = step_lemma "step_cmpeq0_12_f" [true, false] ``(0w : word4, Data (TestCompareRegister (2w, 0w, 12w, SRType_LSL, 0)))``;
val _ = step_lemma "step_add12pc" [true] ``(^al, Data (Register (4w, F, 12w, 15w, 0w, SRType_LSL, 2)))``;
val _ = step_lemma "step_bx12" [true] ``(^al, Branch (BranchExchange 12w))``;

(* ---- The register block: a pair of words at r4 plus an 8-bit immediate ---- *)

fun ldrd t = ``(^al, Load (LoadDual (T, T, F, ^(w4 t), ^(w4 (t + 1)), 4w, immediate_form2 (w2w (imm : word8)))))``;
val _ = step_lemma "step_ldrd0" [true] (ldrd 0);
val _ = step_lemma "step_ldrd2" [true] (ldrd 2);
val _ = step_lemma "step_strd0" [true] ``(^al, Store (StoreDual (T, T, F, 0w, 1w, 4w, immediate_form2 (w2w (imm : word8)))))``;
(* ldrdeq r0, [r4, #imm], for sel: taken, and not. *)
val ldrdeq0 = ``(0w : word4, Load (LoadDual (T, T, F, 0w, 1w, 4w, immediate_form2 (w2w (imm : word8)))))``;
val _ = step_lemma "step_ldrdeq0_t" [false, true] ldrdeq0;
val _ = step_lemma "step_ldrdeq0_f" [true, false] ldrdeq0;

(* ---- Conditional instructions, both ways in one lemma ---- *)

Theorem step_movcc:
  !ms. arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (3w, Data (Move (F, F, 0w, 1w)))) ==>
  NextStateARM ms = SOME (ms with <| CurrentCondition := 3w; Encoding := Encoding_ARM;
    REG := ms.REG⦇RName_PC ↦ ms.REG RName_PC + 4w; RName_0usr ↦ if ms.CPSR.C then ms.REG RName_0usr else 1w⦈; undefined := F |>)
Proof
  rpt strip_tac >> Cases_on `ms.CPSR.C`
  >- (drule_all step_movcc_f >> rw [] >>
      rw [armTheory.arm_state_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [])
  >> drule_all step_movcc_t >> rw []
QED

Theorem step_movlt:
  !ms. arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (11w, Data (Move (F, F, 0w, 1w)))) ==>
  NextStateARM ms = SOME (ms with <| CurrentCondition := 11w; Encoding := Encoding_ARM;
    REG := ms.REG⦇RName_PC ↦ ms.REG RName_PC + 4w;
                   RName_0usr ↦ if ms.CPSR.N = ms.CPSR.V then ms.REG RName_0usr else 1w⦈; undefined := F |>)
Proof
  rpt strip_tac >> Cases_on `ms.CPSR.N = ms.CPSR.V`
  >- (drule_all step_movlt_f >> rw [] >>
      rw [armTheory.arm_state_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [])
  >> drule_all step_movlt_t >> rw []
QED

Theorem step_moveq:
  !ms. arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (0w, Data (Move (F, F, 0w, 1w)))) ==>
  NextStateARM ms = SOME (ms with <| CurrentCondition := 0w; Encoding := Encoding_ARM;
    REG := ms.REG⦇RName_PC ↦ ms.REG RName_PC + 4w; RName_0usr ↦ if ms.CPSR.Z then 1w else ms.REG RName_0usr⦈; undefined := F |>)
Proof
  rpt strip_tac >> Cases_on `ms.CPSR.Z`
  >- (drule_all step_moveq_t >> rw [])
  >> drule_all step_moveq_f >> rw [] >>
  rw [armTheory.arm_state_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw []
QED

Theorem step_movpl:
  !ms. arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (5w, Data (ShiftRegister (F, F, 0w, 1w, SRType_ASR, 3w)))) ==>
  NextStateARM ms = SOME (ms with <| CurrentCondition := 5w; Encoding := Encoding_ARM;
    REG := ms.REG⦇RName_PC ↦ ms.REG RName_PC + 4w;
                   RName_0usr ↦ if ms.CPSR.N then ms.REG RName_0usr
                                else ms.REG RName_1usr >> w2n ((7 >< 0) (ms.REG RName_3usr) : word8)⦈; undefined := F |>)
Proof
  rpt strip_tac >> Cases_on `ms.CPSR.N`
  >- (drule_all step_movpl_f >> rw [] >>
      rw [armTheory.arm_state_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [])
  >> drule_all step_movpl_t >> rw []
QED

(* A conditional branch: taken on carry clear (cc) or set (cs). *)
Theorem step_bcc:
  !ms. arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (3w, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2)))) ==>
  NextStateARM ms = SOME (ms with <| CurrentCondition := 3w; Encoding := Encoding_ARM;
    REG := ms.REG⦇RName_PC ↦ if ms.CPSR.C then ms.REG RName_PC + 4w else ms.REG RName_PC + (sw2sw w : word32) << 2 + 8w⦈;
    undefined := F |>)
Proof
  rpt strip_tac >> Cases_on `ms.CPSR.C`
  >- (drule_all step_bcc_f >> rw [])
  >> drule_all step_bcc_t >> rw []
QED

Theorem step_bcs:
  !ms. arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (2w, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2)))) ==>
  NextStateARM ms = SOME (ms with <| CurrentCondition := 2w; Encoding := Encoding_ARM;
    REG := ms.REG⦇RName_PC ↦ if ms.CPSR.C then ms.REG RName_PC + (sw2sw w : word32) << 2 + 8w else ms.REG RName_PC + 4w⦈;
    undefined := F |>)
Proof
  rpt strip_tac >> Cases_on `ms.CPSR.C`
  >- (drule_all step_bcs_t >> rw [])
  >> drule_all step_bcs_f >> rw []
QED

Theorem step_bne:
  !ms. arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (1w, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2)))) ==>
  NextStateARM ms = SOME (ms with <| CurrentCondition := 1w; Encoding := Encoding_ARM;
    REG := ms.REG⦇RName_PC ↦ if ms.CPSR.Z then ms.REG RName_PC + 4w else ms.REG RName_PC + (sw2sw w : word32) << 2 + 8w⦈;
    undefined := F |>)
Proof
  rpt strip_tac >> Cases_on `ms.CPSR.Z`
  >- (drule_all step_bne_f >> rw [])
  >> drule_all step_bne_t >> rw []
QED

(* cmpeq r12, rl, both ways, for each limit register. *)
fun merge_cmpeq l rn =
  let val tm = Term [QUOTE ("!ms. arm32_ok ms /\\ word_at ms.MEM (ms.REG RName_PC) (enc (0w, Data (TestCompareRegister (2w, 12w, " ^
        Int.toString l ^ "w, SRType_LSL, 0)))) ==> NextStateARM ms = SOME (ms with <| CPSR := (if ms.CPSR.Z then " ^
        "ms.CPSR with <| C := CARRY_OUT (ms.REG RName_12usr) (~ms.REG " ^ rn ^ ") T; " ^
        "N := word_bit 31 (ms.REG RName_12usr + -1w * ms.REG " ^ rn ^ "); " ^
        "V := OVERFLOW (ms.REG RName_12usr) (~ms.REG " ^ rn ^ ") T; " ^
        "Z := (ms.REG RName_12usr + -1w * ms.REG " ^ rn ^ " = 0w) |> else ms.CPSR); " ^
        "CurrentCondition := 0w; Encoding := Encoding_ARM; REG := (RName_PC =+ ms.REG RName_PC + 4w) ms.REG; undefined := F |>)")]
      val name = "step_cmpeq12_" ^ Int.toString l
      val tt = DB.fetch "-" (name ^ "_t") and tf = DB.fetch "-" (name ^ "_f")
  in save_thm (name, prove (tm,
       rpt strip_tac >> Cases_on `ms.CPSR.Z`
       >- (drule_all tt >> rw [])
       >> drule_all tf >> rw [] >>
       rw [armTheory.arm_state_component_equality, armTheory.PSR_component_equality]))
  end;
val step_cmpeq12_8 = merge_cmpeq 8 "RName_8usr";
val step_cmpeq12_10 = merge_cmpeq 10 "RName_10usr";
val step_cmpeq12_11 = merge_cmpeq 11 "RName_11usr";
val step_cmpeq12_14 = merge_cmpeq 14 "RName_LRusr";

Theorem step_cmpeq0_12:
  !ms. arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (0w, Data (TestCompareRegister (2w, 0w, 12w, SRType_LSL, 0)))) ==>
  NextStateARM ms = SOME (ms with <| CPSR := (if ms.CPSR.Z then
      ms.CPSR with <| C := CARRY_OUT (ms.REG RName_0usr) (~ms.REG RName_12usr) T;
                      N := word_bit 31 (ms.REG RName_0usr + -1w * ms.REG RName_12usr);
                      V := OVERFLOW (ms.REG RName_0usr) (~ms.REG RName_12usr) T;
                      Z := (ms.REG RName_0usr + -1w * ms.REG RName_12usr = 0w) |> else ms.CPSR);
    CurrentCondition := 0w; Encoding := Encoding_ARM; REG := ms.REG⦇RName_PC ↦ ms.REG RName_PC + 4w⦈; undefined := F |>)
Proof
  rpt strip_tac >> Cases_on `ms.CPSR.Z`
  >- (drule_all (DB.fetch "-" "step_cmpeq0_12_t") >> rw [])
  >> drule_all (DB.fetch "-" "step_cmpeq0_12_f") >> rw [] >>
  rw [armTheory.arm_state_component_equality, armTheory.PSR_component_equality]
QED

Theorem step_cmpeq13:
  !ms. arm32_ok ms /\ word_at ms.MEM (ms.REG RName_PC) (enc (0w, Data (TestCompareRegister (2w, 1w, 3w, SRType_LSL, 0)))) ==>
  NextStateARM ms = SOME (ms with <| CPSR := (if ms.CPSR.Z then
      ms.CPSR with <| C := CARRY_OUT (ms.REG RName_1usr) (~ms.REG RName_3usr) T;
                      N := word_bit 31 (ms.REG RName_1usr + -1w * ms.REG RName_3usr);
                      V := OVERFLOW (ms.REG RName_1usr) (~ms.REG RName_3usr) T;
                      Z := (ms.REG RName_1usr + -1w * ms.REG RName_3usr = 0w) |> else ms.CPSR);
    CurrentCondition := 0w; Encoding := Encoding_ARM; REG := ms.REG⦇RName_PC ↦ ms.REG RName_PC + 4w⦈; undefined := F |>)
Proof
  rpt strip_tac >> Cases_on `ms.CPSR.Z`
  >- (drule_all step_cmpeq13_t >> rw [])
  >> drule_all step_cmpeq13_f >> rw [] >>
  rw [armTheory.arm_state_component_equality, armTheory.PSR_component_equality]
QED
