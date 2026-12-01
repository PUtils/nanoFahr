(* Backend B, NTL to Arm64 (docs/design/translator.md): what each Arm64 instruction the backend uses does, as HOL4's L3 model of
   Armv8-A (examples/l3-machine-code/arm8) has it, for any registers but 31.

   Each lemma is one instruction, given by its abstract syntax and placed by its encoding (the model's own Encode) at the pc:
   NextStateARM8 takes it to the state the lemma names. arm8_stepLib does the work, from the instruction's bits with the register
   fields left as variables; register 31 is the zero register or the stack pointer, which the backend never uses, so its cases are
   left out. *)
Theory a64Step
Ancestors
  arm8_step
Libs
  wordsLib blastLib arm8_stepLib

(* ---- Where an instruction sits, and the state it can run in ---- *)

(* The four bytes of w at a, little-endian. *)
Definition word_at_def:
  word_at (m : word64 -> word8) a (w : word32) <=>
    m a = (7 >< 0) w /\ m (a + 1w) = (15 >< 8) w /\ m (a + 2w) = (23 >< 16) w /\ m (a + 3w) = (31 >< 24) w
End

(* What every step lemma asks of the state: user mode, little-endian, no exception pending, the pc on an instruction, and stack
   alignment checking off (the backend never uses the stack pointer as a base). *)
Definition a64_ok_def:
  a64_ok (ms : arm8_state) <=>
    aligned 2 ms.PC /\ ms.exception = NoException /\ ms.PSTATE.EL = 0w /\ ~ms.SCTLR_EL1.E0E /\ ~ms.SCTLR_EL1.SA0
End

(* An instruction's encoding; one the model cannot encode is 0w, which decodes to nothing the backend uses. *)
Definition enc_def:
  enc i = case Encode i of ARM8 w => w | BadCode _ => 0w
End

(* The state after an instruction that writes register d and moves on. *)
Definition set_x_def:
  set_x (ms : arm8_state) (d : word5) (v : word64) = ms with <| PC := ms.PC + 4w ; REG := (d =+ v) ms.REG ; branch_hint := NONE |>
End

(* ---- The machinery ---- *)

val enc_rw = [arm8Theory.Encode_def, arm8Theory.e_data_def, arm8Theory.e_sf_def, arm8Theory.EncodeLogicalOp_def,
  arm8Theory.e_load_store_def, arm8Theory.e_LoadStoreRegister_def, arm8Theory.e_LoadStoreImmediate_def,
  arm8Theory.e_branch_def, arm8Theory.ShiftType2num_thm, arm8Theory.MemOp2num_thm, arm8Theory.ExtendType2num_thm,
  arm8Theory.LogicalOp2num_thm, arm8Theory.MoveWideOp2num_thm, arm8Theory.BranchType2num_thm, LET_THM];

val bool1 = rhs o concl o blastLib.BBLAST_CONV o fcpSyntax.mk_fcp_index;
fun bits w = List.tabulate (32, fn i => bool1 (w, numLib.term_of_int (31 - i)));
fun enc_thm ast = SIMP_CONV (srw_ss()) enc_rw (mk_comb (prim_mk_const {Thy = "arm8", Name = "Encode"}, ast));

(* The model's step theorems for ast, with its register fields as variables. *)
fun step_thms ast =
  let val eth = enc_thm ast
      val w = rand (rhs (concl eth))
  in (eth, arm8_stepLib.arm8_step (listSyntax.mk_list (bits w, Type.bool))) end;

Theorem v2w5[local]:
  !w:word5. v2w [w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w4[local]:
  !w:word4. v2w [w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w2[local]:
  !w:word2. v2w [w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w16[local]:
  !w:word16. v2w [w ' 15; w ' 14; w ' 13; w ' 12; w ' 11; w ' 10; w ' 9; w ' 8; w ' 7; w ' 6; w ' 5; w ' 4; w ' 3; w ' 2;
                  w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem sub_zero[local]:
  !x y : word64. (x + -1w * y = 0w <=> x = y)
Proof
  rpt gen_tac >> BBLAST_TAC
QED

Theorem ShiftValue_n[local]:
  (!x n. ShiftValue (x, DecodeShift 0w, n) = x << n) /\ (!x n. ShiftValue (x, DecodeShift 1w, n) = x >>> n) /\
  (!x n. ShiftValue (x, DecodeShift 2w, n) = x >> n)
Proof
  rw [arm8Theory.ShiftValue_def, arm8Theory.DecodeShift_def, arm8Theory.num2ShiftType_thm]
QED

Theorem DecodeRegExtend3[local]:
  DecodeRegExtend 3w = ExtendType_UXTX
Proof
  rw [arm8Theory.DecodeRegExtend_def, arm8Theory.num2ExtendType_thm]
QED

(* The flags a subtraction x - y sets, as subs and cmp set them. *)
Definition sub_flags_def:
  sub_flags (p : ProcState) (x : word64) y =
    p with <| N := word_msb (x - y) ; Z := (x = y) ; C := (y <=+ x) ;
              V := (word_msb x <> word_msb y /\ word_msb (x - y) <> word_msb x) |>
End

val flag_defs = List.map (#1 o #2) (List.filter (fn ((_, n), _) => String.isSuffix "_def" n)
                                      (DB.find "CARRY_OUT" @ DB.find "OVERFLOW"));

val simp_rws = [v2w5, v2w4, v2w2, v2w16, ShiftValue_n, set_x_def, DecodeRegExtend3, arm8_stepTheory.ExtendValue_0,
                arm8_stepTheory.ExtendWord, sub_flags_def];

(* Proves a step lemma for the instruction ast: the bytes from word_at, the state from a64_ok, and the one step theorem whose
   conditions hold, register 31 excluded. *)
fun step_tac extra ast =
  let val (eth, ths) = step_thms ast
      val ths' = map (REWRITE_RULE [AND_IMP_INTRO] o Q.INST [`s` |-> `ms`] o DISCH_ALL) ths
      val rws = [combinTheory.UPDATE_def] @ simp_rws @ extra
      val ss = srw_ss() ++ bitstringLib.v2w_n2w_ss
      val finish = (asm_simp_tac ss rws >> NO_TAC) ORELSE
                   (asm_simp_tac ss rws >> rw [arm8Theory.arm8_state_component_equality, arm8Theory.ProcState_component_equality,
                                     FUN_EQ_THM] >> rw [] >> TRY BBLAST_TAC >> NO_TAC)
  in rpt strip_tac >> fs [a64_ok_def, word_at_def, enc_def, eth] >>
     FIRST (map (fn th => (mp_tac th >> impl_tac >- (rpt conj_tac >> full_simp_tac (srw_ss() ++ bitstringLib.v2w_n2w_ss) (v2w5 :: simp_rws) >> BBLAST_TAC) >> finish)) ths')
  end;

(* ---- Arithmetic ---- *)

Theorem step_add:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (AddSubShiftedRegister@64 (1w, F, F, ShiftType_LSL, rc, 0w, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb + ms.REG rc))
Proof
  step_tac [] ``Data (AddSubShiftedRegister@64 (1w, F, F, ShiftType_LSL, rc:word5, 0w, rb:word5, ra:word5))``
QED

Theorem step_sub:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (AddSubShiftedRegister@64 (1w, T, F, ShiftType_LSL, rc, 0w, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb - ms.REG rc))
Proof
  step_tac [] ``Data (AddSubShiftedRegister@64 (1w, T, F, ShiftType_LSL, rc:word5, 0w, rb:word5, ra:word5))``
QED

Theorem step_mul:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (MultiplyAddSub@64 (1w, F, rc, 31w, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb * ms.REG rc))
Proof
  step_tac [] ``Data (MultiplyAddSub@64 (1w, F, rc:word5, 31w, rb:word5, ra:word5))``
QED

Theorem mulhu_extract:
  (127 >< 64) ((w2w (x:word64) : word128) * w2w (y:word64)) : word64 = n2w ((w2n x * w2n y) DIV 2 ** 64)
Proof
  Cases_on `x` >> Cases_on `y` >>
  fs [wordsTheory.w2w_def, wordsTheory.word_mul_n2w, wordsTheory.word_extract_n2w, wordsTheory.w2n_n2w,
      bitTheory.BITS_THM2, arithmeticTheory.DIV_MOD_MOD_DIV, arithmeticTheory.LESS_MOD] >>
  `n * n' <= (2 ** 64 - 1) * (2 ** 64 - 1)` by (irule arithmeticTheory.LESS_MONO_MULT2 >> simp []) >>
  `n * n' < 2 ** 128` by fs [] >>
  simp [arithmeticTheory.LESS_MOD, arithmeticTheory.DIV_MOD_MOD_DIV, bitTheory.BITS_THM2] >>
  simp [arithmeticTheory.DIV_LT_X, arithmeticTheory.LESS_MOD]
QED

Theorem step_umulh:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (MultiplyHigh (F, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (n2w ((w2n (ms.REG rb) * w2n (ms.REG rc)) DIV 2 ** 64)))
Proof
  step_tac [mulhu_extract] ``Data (MultiplyHigh (F, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_lslv:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (Shift@64 (1w, ShiftType_LSL, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb << (w2n (ms.REG rc) MOD 64)))
Proof
  step_tac [] ``Data (Shift@64 (1w, ShiftType_LSL, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_lsrv:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (Shift@64 (1w, ShiftType_LSR, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb >>> (w2n (ms.REG rc) MOD 64)))
Proof
  step_tac [] ``Data (Shift@64 (1w, ShiftType_LSR, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_asrv:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (Shift@64 (1w, ShiftType_ASR, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb >> (w2n (ms.REG rc) MOD 64)))
Proof
  step_tac [] ``Data (Shift@64 (1w, ShiftType_ASR, rc:word5, rb:word5, ra:word5))``
QED

(* Arm64 divides by 0 to 0; the backend has tested the divisor before. *)
Theorem step_udiv:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (Division@64 (1w, T, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (if ms.REG rc = 0w then 0w else ms.REG rb // ms.REG rc))
Proof
  step_tac [] ``Data (Division@64 (1w, T, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_sdiv:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (Division@64 (1w, F, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (if ms.REG rc = 0w then 0w else ms.REG rb / ms.REG rc))
Proof
  step_tac [] ``Data (Division@64 (1w, F, rc:word5, rb:word5, ra:word5))``
QED

(* ---- Logical operations and moves ---- *)

Theorem step_and:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_AND, F, F, ShiftType_LSL, 0, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb && ms.REG rc))
Proof
  step_tac [] ``Data (LogicalShiftedRegister@64 (1w, LogicalOp_AND, F, F, ShiftType_LSL, 0, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_orr:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb || ms.REG rc))
Proof
  step_tac [] ``Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, rc:word5, rb:word5, ra:word5))``
QED

Theorem step_eor:
  ra <> 31w /\ rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_EOR, F, F, ShiftType_LSL, 0, rc, rb, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb ?? ms.REG rc))
Proof
  step_tac [] ``Data (LogicalShiftedRegister@64 (1w, LogicalOp_EOR, F, F, ShiftType_LSL, 0, rc:word5, rb:word5, ra:word5))``
QED

(* mov xa, xb is orr xa, xzr, xb. *)
Theorem step_mov:
  ra <> 31w /\ rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, rb, 31w, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra (ms.REG rb))
Proof
  step_tac [] ``Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, rb:word5, 31w, ra:word5))``
QED

(* ---- Compare, and set on a condition ---- *)

(* cmp xb, xc is subs xzr, xb, xc. *)
Theorem step_cmp:
  rb <> 31w /\ rc <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, rc, 0w, rb, 31w)))) ==>
  NextStateARM8 ms =
    SOME (ms with <| PC := ms.PC + 4w ; PSTATE := sub_flags ms.PSTATE (ms.REG rb) (ms.REG rc) ; branch_hint := NONE |>)
Proof
  step_tac [wordsTheory.ADD_WITH_CARRY_SUB, sub_zero]
    ``Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, rc:word5, 0w, rb:word5, 31w))``
QED

(* cset xa, c is csinc xa, xzr, xzr with the condition inverted: 0 when it holds, else 1. *)
Theorem step_csinc:
  ra <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (ConditionalSelect@64 (1w, F, T, cnd, 31w, 31w, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra
    (if ConditionTest (cnd, ms.PSTATE.N, ms.PSTATE.Z, ms.PSTATE.C, ms.PSTATE.V) then 0w else 1w))
Proof
  step_tac [] ``Data (ConditionalSelect@64 (1w, F, T, cnd:word4, 31w, 31w, ra:word5))``
QED

(* ---- Byte loads and stores, at a base register plus an index register ---- *)

Theorem step_ldrb:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@8 (0w, F, MemOp_LOAD, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (set_x ms rt (w2w (ms.MEM (ms.REG rm + ms.REG rn))))
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@8 (0w, F, MemOp_LOAD, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

Theorem step_strb:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@8 (0w, F, MemOp_STORE, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (ms with <| MEM := (ms.REG rm + ms.REG rn =+ w2w (ms.REG rt)) ms.MEM ; PC := ms.PC + 4w ;
                                      branch_hint := NONE |>)
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@8 (0w, F, MemOp_STORE, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

(* ---- Constants ---- *)

(* movz xa, #i, lsl #(16 hw), in the model's own terms; the value for each hw the code uses is evaluated where it is used. *)
Theorem step_movz:
  ra <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (MoveWide@64 (1w, MoveWideOp_Z, hw, i, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra
    (bit_field_insert (w2n ((hw @@ (0w:word4)) : word6) + 15) (w2n ((hw @@ (0w:word4)) : word6)) i 0w))
Proof
  step_tac [] ``Data (MoveWide@64 (1w, MoveWideOp_Z, hw:word2, i:word16, ra:word5))``
QED

(* movk xa, #i, lsl #(16 hw): the other bits kept. *)
Theorem step_movk:
  ra <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (MoveWide@64 (1w, MoveWideOp_K, hw, i, ra)))) ==>
  NextStateARM8 ms = SOME (set_x ms ra
    (bit_field_insert (w2n ((hw @@ (0w:word4)) : word6) + 15) (w2n ((hw @@ (0w:word4)) : word6)) i (ms.REG ra)))
Proof
  step_tac [] ``Data (MoveWide@64 (1w, MoveWideOp_K, hw:word2, i:word16, ra:word5))``
QED

(* ---- Wider loads, at an aligned address ----

   arm8_stepLib gives these for an aligned address only. The model faults on an unaligned one only when SCTLR.A is set, so the
   unaligned case is a separate path in the code. *)

Theorem step_ldrh:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\ aligned 1 (ms.REG rm + ms.REG rn) /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@16 (1w, F, MemOp_LOAD, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (set_x ms rt (w2w (mem_half ms.MEM (ms.REG rm + ms.REG rn))))
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@16 (1w, F, MemOp_LOAD, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

Theorem step_ldrw:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\ aligned 2 (ms.REG rm + ms.REG rn) /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@32 (2w, F, MemOp_LOAD, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (set_x ms rt (w2w (mem_word ms.MEM (ms.REG rm + ms.REG rn))))
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@32 (2w, F, MemOp_LOAD, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

Theorem step_ldrx:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\ aligned 3 (ms.REG rm + ms.REG rn) /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@64 (3w, F, MemOp_LOAD, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (set_x ms rt (mem_dword ms.MEM (ms.REG rm + ms.REG rn)))
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@64 (3w, F, MemOp_LOAD, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

(* ---- Wider stores, at an aligned address ---- *)

Theorem step_strh:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\ aligned 1 (ms.REG rm + ms.REG rn) /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@16 (1w, F, MemOp_STORE, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (ms with <| MEM := (ms.REG rm + ms.REG rn + 1w =+ (15 >< 8) (w2w (ms.REG rt) : word16)) ((ms.REG rm + ms.REG rn =+ (7 >< 0) (w2w (ms.REG rt) : word16)) (ms.MEM)) ; PC := ms.PC + 4w ; branch_hint := NONE |>)
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@16 (1w, F, MemOp_STORE, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

Theorem step_strw:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\ aligned 2 (ms.REG rm + ms.REG rn) /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@32 (2w, F, MemOp_STORE, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (ms with <| MEM := (ms.REG rm + ms.REG rn + 3w =+ (31 >< 24) (w2w (ms.REG rt) : word32)) ((ms.REG rm + ms.REG rn + 2w =+ (23 >< 16) (w2w (ms.REG rt) : word32)) ((ms.REG rm + ms.REG rn + 1w =+ (15 >< 8) (w2w (ms.REG rt) : word32)) ((ms.REG rm + ms.REG rn =+ (7 >< 0) (w2w (ms.REG rt) : word32)) (ms.MEM)))) ; PC := ms.PC + 4w ; branch_hint := NONE |>)
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@32 (2w, F, MemOp_STORE, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED

Theorem step_strx:
  rt <> 31w /\ rn <> 31w /\ rm <> 31w /\ a64_ok ms /\ aligned 3 (ms.REG rm + ms.REG rn) /\
  word_at ms.MEM ms.PC (enc (LoadStore (LoadStoreRegister@64 (3w, F, MemOp_STORE, F, rm, ExtendType_UXTX, 0, rn, rt)))) ==>
  NextStateARM8 ms = SOME (ms with <| MEM := (ms.REG rm + ms.REG rn + 7w =+ (63 >< 56) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 6w =+ (55 >< 48) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 5w =+ (47 >< 40) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 4w =+ (39 >< 32) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 3w =+ (31 >< 24) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 2w =+ (23 >< 16) (ms.REG rt)) ((ms.REG rm + ms.REG rn + 1w =+ (15 >< 8) (ms.REG rt)) ((ms.REG rm + ms.REG rn =+ (7 >< 0) (ms.REG rt)) (ms.MEM)))))))) ; PC := ms.PC + 4w ; branch_hint := NONE |>)
Proof
  step_tac [] ``LoadStore (LoadStoreRegister@64 (3w, F, MemOp_STORE, F, rm:word5, ExtendType_UXTX, 0, rn:word5, rt:word5))``
QED
