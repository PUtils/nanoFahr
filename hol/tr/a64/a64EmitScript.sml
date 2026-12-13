(* Backend B, NTL to Arm64 (docs/design/translator.md): a64_words computed with plain numbers, for a program to run.

   Each function here is one of the code's, with an instruction as the number it is encoded to, and each ..._nums lemma says the numbers are the
   encoded instructions. nftr/a64NftrScript.sml puts them together. *)
Theory a64Emit
Ancestors
  list rich_list machine theorems ntl a64Step a64Lower a64Data a64Check a64Ops a64Ins a64Block a64Mem a64Run
Libs
  wordsLib blastLib

(* ---- Encodings, as sums ---- *)

val () = computeLib.add_funs [arm8Theory.CountTrailing_def, arm8Theory.EncodeBitMaskAux_def, arm8Theory.EncodeBitMask_def,
  arm8Theory.DecodeBitMasks_def, arm8Theory.HighestSetBit_def, arm8Theory.Ones_def, arm8Theory.Replicate_def];
val masks = map EVAL [``EncodeBitMask (7w:word64)``, ``EncodeBitMask (3w:word64)``, ``EncodeBitMask (1w:word64)``];
val enc_rw = [enc_def, arm8Theory.Encode_def, arm8Theory.e_data_def, arm8Theory.e_sf_def, arm8Theory.EncodeLogicalOp_def,
  arm8Theory.e_load_store_def, arm8Theory.e_LoadStoreRegister_def, arm8Theory.e_LoadStoreImmediate_def,
  arm8Theory.e_branch_def, arm8Theory.ShiftType2num_thm, arm8Theory.MemOp2num_thm, arm8Theory.ExtendType2num_thm,
  arm8Theory.LogicalOp2num_thm, arm8Theory.MoveWideOp2num_thm, arm8Theory.BranchType2num_thm, LET_THM, off19_def, off26_def,
  sxt_masks, field_eqs] @ masks;
val enc_tac = rpt strip_tac >> simp_tac (srw_ss()) enc_rw >> simp_tac (srw_ss() ++ bitstringLib.v2w_n2w_ss) [] >> BBLAST_TAC;

(* Three registers: m at bit 16, n at 5, d at 0. *)
Definition f3_def:
  f3 (c : word32) (m : word5) (n : word5) (d : word5) : word32 = c + w2w m << 16 + w2w n << 5 + w2w d
End

Theorem enc_regs[local]:
  enc (Data (AddSubShiftedRegister@64 (1w, F, F, ShiftType_LSL, m, 0w, n, d))) = f3 0x8B000000w m n d /\
  enc (Data (AddSubShiftedRegister@64 (1w, T, F, ShiftType_LSL, m, 0w, n, d))) = f3 0xCB000000w m n d /\
  enc (Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, m, 0w, n, d))) = f3 0xEB000000w m n d /\
  enc (Data (MultiplyAddSub@64 (1w, F, m, 31w, n, d))) = f3 0x9B007C00w m n d /\
  enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_AND, F, F, ShiftType_LSL, 0, m, n, d))) = f3 0x8A000000w m n d /\
  enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, m, n, d))) = f3 0xAA000000w m n d /\
  enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_EOR, F, F, ShiftType_LSL, 0, m, n, d))) = f3 0xCA000000w m n d /\
  enc (Data (LogicalShiftedRegister@32 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, m, n, d))) = f3 0x2A000000w m n d /\
  enc (Data (Shift@64 (1w, ShiftType_LSL, m, n, d))) = f3 0x9AC02000w m n d /\
  enc (Data (Shift@64 (1w, ShiftType_LSR, m, n, d))) = f3 0x9AC02400w m n d /\
  enc (Data (Shift@64 (1w, ShiftType_ASR, m, n, d))) = f3 0x9AC02800w m n d /\
  enc (Data (MultiplyHigh (F, m, n, d))) = f3 0x9BC07C00w m n d /\
  enc (Data (Division@64 (1w, T, m, n, d))) = f3 0x9AC00800w m n d /\
  enc (Data (Division@64 (1w, F, m, n, d))) = f3 0x9AC00C00w m n d /\
  enc (Data (MultiplyAddSub@64 (1w, T, m, a, n, d))) = f3 0x9B008000w m n d + w2w a << 10 /\
  enc (Data (ConditionalSelect@64 (1w, F, T, cnd, m, n, d))) = f3 0x9A800400w m n d + w2w (cnd : word4) << 12 /\
  enc (Data (ConditionalSelect@64 (1w, F, F, cnd, m, n, d))) = f3 0x9A800000w m n d + w2w cnd << 12 /\
  enc (Data (BitfieldMove@64 (1w, T, T, 0xFFw, 0xFFw, 0, 7, n, d))) = f3 0x93401C00w 0w n d /\
  enc (Data (BitfieldMove@64 (1w, T, T, 0xFFFFw, 0xFFFFw, 0, 15, n, d))) = f3 0x93403C00w 0w n d /\
  enc (Data (BitfieldMove@64 (1w, T, T, 0xFFFFFFFFw, 0xFFFFFFFFw, 0, 31, n, d))) = f3 0x93407C00w 0w n d
Proof
  rewrite_tac [f3_def] >> rpt conj_tac >> enc_tac
QED

Theorem enc_imm[local]:
  enc (Data (AddSubImmediate@64 (1w, F, F, w2w (i : word12), n, d))) = f3 0x91000000w 0w n d + w2w i << 10 /\
  enc (Data (AddSubImmediate@64 (1w, T, F, w2w i, n, d))) = f3 0xD1000000w 0w n d + w2w i << 10 /\
  enc (Data (AddSubImmediate@64 (1w, T, T, w2w i, n, d))) = f3 0xF1000000w 0w n d + w2w i << 10 /\
  enc (Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 1w, n, d))) = f3 0xF2400000w 0w n d /\
  enc (Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 3w, n, d))) = f3 0xF2400400w 0w n d /\
  enc (Data (LogicalImmediate@64 (1w, LogicalOp_AND, T, 7w, n, d))) = f3 0xF2400800w 0w n d /\
  enc (Data (MoveWide@64 (1w, MoveWideOp_Z, hw, v, d))) = 0xD2800000w + w2w (hw : word2) << 21 + w2w (v : word16) << 5 + w2w d /\
  enc (Data (MoveWide@64 (1w, MoveWideOp_K, hw, v, d))) = 0xF2800000w + w2w hw << 21 + w2w v << 5 + w2w d /\
  enc (Data (MoveWide@64 (1w, MoveWideOp_N, hw, v, d))) = 0x92800000w + w2w hw << 21 + w2w v << 5 + w2w d
Proof
  rewrite_tac [f3_def] >> rpt conj_tac >> enc_tac
QED

Theorem enc_jump[local]:
  enc (Branch (BranchConditional (off19 d, cnd))) = 0x54000000w + w2w d << 5 + w2w cnd /\
  enc (Branch (CompareAndBranch@64 (1w, T, off19 d, t))) = 0xB4000000w + w2w d << 5 + w2w t /\
  enc (Branch (CompareAndBranch@64 (1w, F, off19 d, t))) = 0xB5000000w + w2w d << 5 + w2w t /\
  enc (Branch (BranchImmediate (off26 e, BranchType_JMP))) = 0x14000000w + w2w e /\
  enc (Branch (BranchRegister (n, BranchType_JMP))) = 0xD61F0000w + w2w n << 5 /\
  enc (Branch (BranchRegister (n, BranchType_CALL))) = 0xD63F0000w + w2w n << 5 /\
  enc (Branch (BranchRegister (n, BranchType_RET))) = 0xD65F0000w + w2w n << 5
Proof
  rpt conj_tac >> enc_tac
QED

Theorem enc_mem[local]:
  enc (LoadStore (LoadStoreRegister@8 (0w, F, MemOp_LOAD, F, m, ExtendType_UXTX, 0, n, t))) = f3 0x38606800w m n t /\
  enc (LoadStore (LoadStoreRegister@16 (1w, F, MemOp_LOAD, F, m, ExtendType_UXTX, 0, n, t))) = f3 0x78606800w m n t /\
  enc (LoadStore (LoadStoreRegister@32 (2w, F, MemOp_LOAD, F, m, ExtendType_UXTX, 0, n, t))) = f3 0xB8606800w m n t /\
  enc (LoadStore (LoadStoreRegister@64 (3w, F, MemOp_LOAD, F, m, ExtendType_UXTX, 0, n, t))) = f3 0xF8606800w m n t /\
  enc (LoadStore (LoadStoreRegister@8 (0w, F, MemOp_STORE, F, m, ExtendType_UXTX, 0, n, t))) = f3 0x38206800w m n t /\
  enc (LoadStore (LoadStoreRegister@16 (1w, F, MemOp_STORE, F, m, ExtendType_UXTX, 0, n, t))) = f3 0x78206800w m n t /\
  enc (LoadStore (LoadStoreRegister@32 (2w, F, MemOp_STORE, F, m, ExtendType_UXTX, 0, n, t))) = f3 0xB8206800w m n t /\
  enc (LoadStore (LoadStoreRegister@64 (3w, F, MemOp_STORE, F, m, ExtendType_UXTX, 0, n, t))) = f3 0xF8206800w m n t /\
  enc (LoadStore (LoadStoreRegister@32 (2w, F, MemOp_LOAD, T, m, ExtendType_UXTX, 2, n, t))) = f3 0xB8A07800w m n t
Proof
  rewrite_tac [f3_def] >> rpt conj_tac >> enc_tac
QED

Theorem enc_words[local]:
  enc (ldri rt rn i) = f3 0xF9400000w 0w rn rt + w2w (n2w i : word12) << 10 /\
  enc (stri rt rn i) = f3 0xF9000000w 0w rn rt + w2w (n2w i : word12) << 10
Proof
  rewrite_tac [f3_def, ldri_def, stri_def] >> conj_tac >> qabbrev_tac `k = n2w i : word12` >> pop_assum kall_tac >> enc_tac
QED

(* ---- Fields, from numbers ---- *)

(* The machine register of VM register j. *)
Definition vn_def:
  vn (j : num) = if j < 10 then j + 19 else j - 1
End

Theorem vreg_vn[local]:
  vreg j = n2w (vn j)
Proof
  rw [vreg_def, vn_def]
QED

Theorem vn_lt[local]:
  j < 16 ==> vn j < 32
Proof
  rw [vn_def]
QED

Definition r3_def:
  r3 (c : num) m n (d : num) = c + 65536 * m + 32 * n + d
End

Theorem f3_r3[local]:
  m < 32 /\ n < 32 /\ d < 32 ==> f3 (n2w c) (n2w m) (n2w n) (n2w d) = n2w (r3 c m n d)
Proof
  rw [f3_def, r3_def, wordsTheory.w2w_def, wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w]
QED

Theorem fields[local]:
  (w2w (n2w i : word12) : word32) = n2w (i MOD 4096) /\ (w2w (n2w i : word16) : word32) = n2w (i MOD 65536) /\
  (w2w (n2w i : 19 word) : word32) = n2w (i MOD 524288) /\ (w2w (n2w i : 26 word) : word32) = n2w (i MOD 67108864) /\
  (r < 32 ==> (w2w (n2w r : word5) : word32) = n2w r)
Proof
  rw [wordsTheory.w2w_def]
QED

Theorem chunks[local]:
  v < 18446744073709551616 ==>
  (15 >< 0) (n2w v : word64) = n2w v : word16 /\ (31 >< 16) (n2w v : word64) = n2w (v DIV 65536) : word16 /\
  (47 >< 32) (n2w v : word64) = n2w (v DIV 4294967296) : word16 /\
  (63 >< 48) (n2w v : word64) = n2w (v DIV 281474976710656) : word16
Proof
  strip_tac >> rw [wordsTheory.word_extract_n2w, bitTheory.BITS_THM] >> simp [arithmeticTheory.MOD_MOD]
QED

(* Both sides as sums of their terms. *)
val sum_tac = rewrite_tac [r3_def, GSYM wordsTheory.word_add_n2w] >> simp_tac (srw_ss()) [];

val shifts = [wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w];

(* ---- The pieces ---- *)

Definition n_li2_def:
  n_li2 r v = [3531603968 + 32 * (v MOD 65536) + r; 4070572032 + 32 * (v DIV 65536 MOD 65536) + r : num]
End

Definition n_li_def:
  n_li r v =
    [3531603968 + 32 * (v MOD 65536) + r; 4070572032 + 32 * (v DIV 65536 MOD 65536) + r;
     4072669184 + 32 * (v DIV 4294967296 MOD 65536) + r; 4074766336 + 32 * (v DIV 281474976710656 MOD 65536) + r : num]
End

(* A constant as lis_code builds it: the halves of v, the background, movz or movn, then movk. *)
Definition n_halves_def:
  n_halves v = [(0n, v MOD 65536); (1, v DIV 65536 MOD 65536); (2, v DIV 4294967296 MOD 65536); (3, v DIV 281474976710656 MOD 65536)]
End

Definition n_lneg_def:
  n_lneg v <=> LENGTH (FILTER (\(k : num, h : num). h = 65535) (n_halves v)) > LENGTH (FILTER (\(k : num, h : num). h = 0) (n_halves v))
End

Definition n_movks_def:
  n_movks r [] = [] /\
  n_movks r ((k, h) :: l) = (4068474880 + 2097152 * k + 32 * h + r : num) :: n_movks r l
End

Definition n_lis_def:
  n_lis r v =
    let ng = n_lneg v ; l = FILTER (\(k : num, h : num). h <> (if ng then 65535 else 0)) (n_halves v) in
      case l of
      | [] => [(if ng then 2457862144 else 3531603968) + r]
      | (k, h) :: rest => ((if ng then 2457862144 else 3531603968) + 2097152 * k + 32 * (if ng then 65535 - h else h) + r) :: n_movks r rest
End

Definition n_liv_def:
  n_liv r v = n_lis r v
End

Theorem halves_num[local]:
  v < 18446744073709551616 ==> halves (n2w v) = MAP (\(k, h). (n2w k, n2w h)) (n_halves v)
Proof
  strip_tac >> simp [halves_def, n_halves_def, chunks] >> rw [] >> simp [wordsTheory.n2w_11, arithmeticTheory.MOD_MOD]
QED

Theorem halves_small[local]:
  EVERY (\(k, h). k < 4 /\ h < 65536) (n_halves v)
Proof
  simp [n_halves_def]
QED

Theorem filter_halves[local]:
  EVERY (\(k, h). k < 4 /\ h < 65536) l /\ c < 65536 ==>
  FILTER (\(hw : word2, i : word16). i <> n2w c) (MAP (\(k, h). (n2w k, n2w h)) l) =
    MAP (\(k, h). (n2w k, n2w h)) (FILTER (\(k : num, h : num). h <> c) l) /\
  LENGTH (FILTER (\(hw : word2, i : word16). i = n2w c) (MAP (\(k, h). (n2w k, n2w h)) l)) =
    LENGTH (FILTER (\(k : num, h : num). h = c) l)
Proof
  Induct_on `l` >> simp [] >> rpt gen_tac >> PairCases_on `h` >> simp [] >> strip_tac >> rw [] >> fs []
QED

Theorem movks_nums[local]:
  !l. r < 32 /\ EVERY (\(k, h). k < 4 /\ h < 65536) l ==>
      MAP enc (movks (n2w r) (MAP (\(k, h). (n2w k, n2w h)) l)) = MAP n2w (n_movks r l)
Proof
  Induct >> simp [movks_def, n_movks_def] >> rpt gen_tac >> PairCases_on `h` >> simp [movks_def, n_movks_def] >> strip_tac >>
  simp ([enc_imm, wordsTheory.w2w_def] @ shifts) >> sum_tac
QED

Theorem lis_nums[local]:
  r < 32 /\ v < 18446744073709551616 ==> MAP enc (lis_code (n2w r) (n2w v)) = MAP n2w (n_lis r v)
Proof
  strip_tac >> simp_tac std_ss [lis_code_def, n_lis_def, LET_THM, lis_neg_def, n_lneg_def] >>
  asm_simp_tac std_ss [halves_num] >>
  `(0xFFFFw : word16) = n2w 65535 /\ (0w : word16) = n2w 0` by simp [] >>
  `!c. c < 65536 ==> FILTER (\(hw : word2, i : word16). i <> n2w c) (MAP (\(k, h). (n2w k, n2w h)) (n_halves v)) =
                    MAP (\(k, h). (n2w k, n2w h)) (FILTER (\(k : num, h : num). h <> c) (n_halves v)) /\
                    LENGTH (FILTER (\(hw : word2, i : word16). i = n2w c) (MAP (\(k, h). (n2w k, n2w h)) (n_halves v))) =
                    LENGTH (FILTER (\(k : num, h : num). h = c) (n_halves v))` by (rpt strip_tac >> simp [filter_halves, halves_small]) >>
  `(if LENGTH (FILTER (\(k : num, h : num). h = 65535) (n_halves v)) > LENGTH (FILTER (\(k : num, h : num). h = 0) (n_halves v))
    then (0xFFFFw : word16) else 0w) = n2w (if LENGTH (FILTER (\(k : num, h : num). h = 65535) (n_halves v)) >
                                              LENGTH (FILTER (\(k : num, h : num). h = 0) (n_halves v)) then 65535 else 0)` by rw [] >>
  asm_simp_tac std_ss [] >>
  qabbrev_tac `ng = (LENGTH (FILTER (\(k : num, h : num). h = 65535) (n_halves v)) > LENGTH (FILTER (\(k : num, h : num). h = 0) (n_halves v)))` >>
  `(if ng then 65535 else 0) < 65536` by rw [] >> asm_simp_tac std_ss [] >>
  `EVERY (\(k, h). k < 4 /\ h < 65536) (FILTER (\(k : num, h : num). h <> (if ng then 65535 else 0)) (n_halves v))`
    by (irule EVERY_FILTER_IMP >> simp [halves_small]) >>
  Cases_on `FILTER (\(k : num, h : num). h <> (if ng then 65535 else 0)) (n_halves v)` >> simp_tac std_ss [listTheory.MAP]
  >- (Cases_on `ng` >> fs [] >> simp ([enc_imm, wordsTheory.w2w_def] @ shifts) >> sum_tac) >>
  PairCases_on `h` >> fs [] >> simp [movks_nums] >>
  Cases_on `ng` >> fs [] >> simp ([enc_imm, wordsTheory.w2w_def, wordsTheory.word_1comp_n2w, movks_nums] @ shifts) >> sum_tac
QED

Theorem li_nums[local]:
  r < 32 /\ v < 18446744073709551616 ==>
  MAP enc (li2_code (n2w r) (n2w v)) = MAP n2w (n_li2 r v) /\ MAP enc (li_code (n2w r) (n2w v)) = MAP n2w (n_li r v) /\
  MAP enc (liv_code (n2w r) (n2w v)) = MAP n2w (n_liv r v)
Proof
  strip_tac >>
  `MAP enc (li2_code (n2w r) (n2w v)) = MAP n2w (n_li2 r v) /\ MAP enc (li_code (n2w r) (n2w v)) = MAP n2w (n_li r v)`
    by simp ([li2_code_def, li_code_def, n_li2_def, n_li_def, enc_imm, chunks, fields] @ shifts) >>
  simp [liv_code_def, n_liv_def, lis_nums]
QED

(* A 32-bit constant, sign-extended to 64. *)
Definition sx_def:
  sx (imm : word32) = let v = w2n imm in if v < 2147483648 then v else v + 18446744069414584320
End

Theorem sx_word[local]:
  (sw2sw (imm : word32) : word64) = n2w (sx imm) /\ sx imm < 18446744073709551616
Proof
  Cases_on `imm` >> fs [sx_def] >> rw [wordsTheory.sw2sw_def, bitTheory.SIGN_EXTEND_def, bitTheory.BIT_def, bitTheory.BITS_THM] >>
  fs [] >> rpt (pop_assum mp_tac) >> rw [] >> intLib.ARITH_TAC
QED

Definition n_goto_def:
  n_goto h t = [335544320 + (t + (67108864 - h MOD 67108864)) MOD 67108864 : num]
End

Theorem rel26_num[local]:
  rel26 h t = n2w (t + (67108864 - h MOD 67108864))
Proof
  `h MOD 67108864 < 67108864` by simp [] >>
  rewrite_tac [rel26_def] >>
  `(n2w h : 26 word) = n2w (h MOD 67108864)` by simp [] >> pop_assum SUBST1_TAC >>
  qabbrev_tac `k = h MOD 67108864` >>
  `(n2w (67108864 - k) : 26 word) = -(n2w k)` by (simp [wordsTheory.word_2comp_n2w] >> Cases_on `k = 0` >> simp []) >>
  rewrite_tac [GSYM wordsTheory.word_add_n2w] >> asm_rewrite_tac [wordsTheory.word_sub_def]
QED

Theorem goto_nums:
  MAP enc (goto_at h t) = MAP n2w (n_goto h t)
Proof
  simp ([goto_at_def, goto_code_def, n_goto_def, enc_jump, rel26_num, fields] @ shifts)
QED

Definition n_cmpi_def:
  n_cmpi r v cnd d = n_li2 16 v ++ [r3 3942645760 16 r 31; 1409286144 + 32 * (d MOD 524288) + cnd]
End

Theorem cmpi_nums[local]:
  r < 32 /\ v < 18446744073709551616 /\ cnd < 16 ==>
  MAP enc (cmpi_code (n2w r) (n2w v) (n2w cnd) (n2w d)) = MAP n2w (n_cmpi r v cnd d)
Proof
  strip_tac >> simp ([cmpi_code_def, n_cmpi_def, li_nums, enc_regs, enc_jump, f3_r3, fields] @ shifts) >>
  simp [wordsTheory.w2w_def] >> sum_tac
QED

(* A branch within 1 MB either way. *)
Definition n_rel19_def:
  n_rel19 h t = (t + (524288 - h MOD 524288)) MOD 524288
End

Theorem rel19_num[local]:
  rel19 h t = n2w (t + (524288 - h MOD 524288))
Proof
  `h MOD 524288 < 524288` by simp [] >>
  rewrite_tac [rel19_def] >>
  `(n2w h : 19 word) = n2w (h MOD 524288)` by simp [] >> pop_assum SUBST1_TAC >>
  qabbrev_tac `k = h MOD 524288` >>
  `(n2w (524288 - k) : 19 word) = -(n2w k)` by (simp [wordsTheory.word_2comp_n2w] >> Cases_on `k = 0` >> simp []) >>
  rewrite_tac [GSYM wordsTheory.word_add_n2w] >> asm_rewrite_tac [wordsTheory.word_sub_def]
QED

Definition n_bcond_def:
  n_bcond h t cnd = 1409286144 + 32 * n_rel19 h t + cnd : num
End

Theorem bcond_nums[local]:
  cnd < 16 ==> enc (bcond_at h t (n2w cnd)) = n2w (n_bcond h t cnd)
Proof
  strip_tac >> simp ([bcond_at_def, n_bcond_def, n_rel19_def, enc_jump, rel19_num, fields] @ shifts) >>
  simp [wordsTheory.w2w_def] >> sum_tac
QED

Definition n_cbnz_def:
  n_cbnz r h t = 3036676096 + 32 * n_rel19 h t + r : num
End

Theorem cbnz_nums[local]:
  a < 16 ==> enc (cbnz_at a h t) = n2w (n_cbnz (vn a) h t)
Proof
  strip_tac >> `vn a < 32` by simp [vn_lt] >>
  simp ([cbnz_at_def, n_cbnz_def, n_rel19_def, enc_jump, rel19_num, vreg_vn, fields] @ shifts) >> sum_tac
QED

(* cmp xr, #v, or v in x16 and cmp xr, x16. *)
Definition n_cmpv_def:
  n_cmpv r v = if v < 4096 then [4043309087 + 32 * r + 1024 * v] else n_li2 16 v ++ [r3 3942645760 16 r 31 : num]
End

Theorem cmpv_nums[local]:
  r < 32 /\ v < 18446744073709551616 ==>
  MAP enc (cmpv_code (n2w r) v) = MAP n2w (n_cmpv r v) /\ LENGTH (cmpv_code (n2w r) v) = LENGTH (n_cmpv r v)
Proof
  strip_tac >> reverse conj_tac >- rw [cmpv_len, n_cmpv_def, n_li2_def] >>
  rw [cmpv_code_def, n_cmpv_def]
  >- (simp ([enc_imm, fields] @ shifts) >> simp ([f3_def, fields] @ shifts) >> sum_tac)
  >> simp ([li_nums, enc_regs, f3_r3] @ shifts) >> sum_tac
QED

(* ---- One instruction's operations ---- *)

Definition n_alu_def:
  n_alu f a b c =
    case f of
    | Add => [r3 2332033024 (vn c) (vn b) (vn a)]
    | Sub => [r3 3405774848 (vn c) (vn b) (vn a)]
    | Mul => [r3 2600500224 (vn c) (vn b) (vn a)]
    | And => [r3 2315255808 (vn c) (vn b) (vn a)]
    | Or => [r3 2852126720 (vn c) (vn b) (vn a)]
    | Xor => [r3 3388997632 (vn c) (vn b) (vn a)]
    | Shl => [r3 2596282368 (vn c) (vn b) (vn a)]
    | Shr => [r3 2596283392 (vn c) (vn b) (vn a)]
    | Sra => [r3 2596284416 (vn c) (vn b) (vn a)]
    | Mulhu => [r3 2613083136 (vn c) (vn b) (vn a)]
    | Ltu => [r3 3942645760 (vn c) (vn b) 31; r3 (2592080896 + 4096 * 2) 31 31 (vn a)]
    | Eq => [r3 3942645760 (vn c) (vn b) 31; r3 (2592080896 + 4096 * 1) 31 31 (vn a)]
    | Slt => [r3 3942645760 (vn c) (vn b) 31; r3 (2592080896 + 4096 * 10) 31 31 (vn a)]
    | _ => []
End

Definition alu_ok_def:
  alu_ok f = case f of Cadd => F | Csub => F | Cmul => F | _ => T
End

Theorem alu_nums[local]:
  a < 16 /\ b < 16 /\ c < 16 ==>
  (alu_code f a b c <> NONE <=> alu_ok f) /\
  (alu_ok f ==> MAP enc (THE (alu_code f a b c)) = MAP n2w (n_alu f a b c))
Proof
  strip_tac >> `vn a < 32 /\ vn b < 32 /\ vn c < 32` by simp [vn_lt] >>
  Cases_on `f` >> simp [alu_code_def, alu_ok_def, n_alu_def, cmp_set_def, enc_regs, vreg_vn, f3_r3] >>
  simp [SIMP_RULE (srw_ss()) [] (Q.INST [`d` |-> `31`] f3_r3), SIMP_RULE (srw_ss()) [] (Q.INST [`m` |-> `31`, `n` |-> `31`] f3_r3)] >>
  sum_tac
QED

(* cmp xb, #0, then csel xa, xc, xd, ne. *)
Definition n_sel_def:
  n_sel a b c d = [4043309087 + 32 * vn b; r3 (2592079872 + 4096 * 1) (vn d) (vn c) (vn a)]
End

Theorem sel_nums[local]:
  a < 16 /\ b < 16 /\ c < 16 /\ d < 16 ==> MAP enc (sel_code a b c d) = MAP n2w (n_sel a b c d)
Proof
  strip_tac >> `vn a < 32 /\ vn b < 32 /\ vn c < 32 /\ vn d < 32` by simp [vn_lt] >>
  rewrite_tac [sel_code_def, listTheory.MAP, enc_imm, enc_regs] >>
  simp ([n_sel_def, vreg_vn, f3_def, fields] @ shifts) >> sum_tac >>
  `2592083968 + 65536 * vn d + 32 * vn c + vn a < 4294967296` by decide_tac >> simp [arithmeticTheory.LESS_MOD]
QED

Definition n_ext_def:
  n_ext f a b =
    case f of
    | Sext8 => r3 2470452224 0 (vn b) (vn a)
    | Sext16 => r3 2470460416 0 (vn b) (vn a)
    | Sext32 => r3 2470476800 0 (vn b) (vn a)
    | Zext32 => r3 704643072 (vn b) 31 (vn a)
End

Theorem ext_nums[local]:
  a < 16 /\ b < 16 ==> enc (ext_ins f a b) = n2w (n_ext f a b)
Proof
  strip_tac >> `vn a < 32 /\ vn b < 32` by simp [vn_lt] >>
  Cases_on `f` >> simp [ext_ins_def, n_ext_def, enc_regs, vreg_vn] >>
  simp [SIMP_RULE (srw_ss()) [] (Q.INST [`m` |-> `0`] f3_r3), SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `31`] f3_r3)]
QED

(* The zero test, then a division's code. *)
Definition n_zero_def:
  n_zero c d = [3019898880 + 32 * (d MOD 524288) + vn c]
End

Definition n_div_def:
  n_div u a b c = [r3 (if u then 2596276224 else 2596277248) (vn c) (vn b) (vn a)]
End

Definition n_rem_def:
  n_rem u a b c = [r3 (if u then 2596276224 else 2596277248) (vn c) (vn b) 16; r3 (2600501248 + 1024 * vn b) (vn c) 16 (vn a)]
End

Theorem div_nums[local]:
  a < 16 /\ b < 16 /\ c < 16 ==>
  MAP enc (zero_code c (n2w d)) = MAP n2w (n_zero c d) /\ MAP enc (div_code u a b c) = MAP n2w (n_div u a b c) /\
  MAP enc (rem_code u a b c) = MAP n2w (n_rem u a b c)
Proof
  strip_tac >> `vn a < 32 /\ vn b < 32 /\ vn c < 32` by simp [vn_lt] >>
  Cases_on `u` >> simp ([zero_code_def, div_code_def, rem_code_def, n_zero_def, n_div_def, n_rem_def, enc_regs, enc_jump, vreg_vn,
    fields, f3_r3, SIMP_RULE (srw_ss()) [] (Q.INST [`d` |-> `16`] f3_r3), SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `16`] f3_r3)] @
    shifts) >> simp [r3_def]
QED

(* The register that holds an access's address. *)
Definition n_ea_def:
  n_ea b (imm : word32) = if w2n imm = 0 then vn b else 16
End

Theorem ea_nums[local]:
  b < 16 ==> ea_reg b imm = n2w (n_ea b imm) /\ n_ea b imm < 32
Proof
  strip_tac >> `vn b < 32` by simp [vn_lt] >> Cases_on `imm` >> rw [ea_reg_def, n_ea_def, vreg_vn] >> fs []
QED

Definition n_addr_def:
  n_addr b (imm : word32) =
    let v = w2n imm in
      if v = 0 then []
      else if v < 4096 then [r3 (2432696320 + 1024 * v) 0 (vn b) 16]
      else if 4294963200 < v then [r3 (3506438144 + 1024 * (4294967296 - v)) 0 (vn b) 16]
      else n_li 17 (sx imm) ++ [r3 2332033024 17 (vn b) 16]
End

Theorem addr_nums[local]:
  b < 16 ==> MAP enc (addr_code b imm) = MAP n2w (n_addr b imm)
Proof
  strip_tac >> `vn b < 32` by simp [vn_lt] >> Cases_on `imm` >> rename1 `v < dimword (:32)` >>
  `v < 4294967296` by fs [] >> `w2n (n2w v : word32) = v` by simp [] >>
  `(n2w v : word32) <+ 4096w <=> v < 4096` by simp [wordsTheory.WORD_LO] >>
  `(n2w v : word32) = 0w <=> v = 0` by simp [] >>
  rewrite_tac [addr_code_def, n_addr_def, LET_THM] >> BETA_TAC >> asm_rewrite_tac [] >>
  Cases_on `v = 0` >> asm_rewrite_tac [MAP] >>
  Cases_on `v < 4096` >> asm_rewrite_tac []
  >- (`(w2w (n2w v : word32) : word12) = n2w v` by simp [wordsTheory.w2w_def] >>
      asm_rewrite_tac [MAP, enc_imm, vreg_vn, fields] >>
      simp ([SIMP_RULE (srw_ss()) [] (Q.INST [`m` |-> `0`, `d` |-> `16`] f3_r3)] @ shifts) >> simp [r3_def]) >>
  `-(n2w v : word32) = n2w (4294967296 - v)` by simp [wordsTheory.word_2comp_n2w] >>
  `4294967296 - v < 4294967296` by decide_tac >>
  `(n2w (4294967296 - v) : word32) <+ 4096w <=> 4294963200 < v` by simp [wordsTheory.WORD_LO] >>
  asm_rewrite_tac [] >> Cases_on `4294963200 < v` >> asm_rewrite_tac []
  >- (`4294967296 - v < 4096` by decide_tac >> qabbrev_tac `k = 4294967296 - v` >>
      `(w2w (n2w k : word32) : word12) = n2w k` by simp [wordsTheory.w2w_def] >>
      asm_rewrite_tac [MAP, enc_imm, vreg_vn, fields] >>
      simp ([SIMP_RULE (srw_ss()) [] (Q.INST [`m` |-> `0`, `d` |-> `16`] f3_r3)] @ shifts) >> simp [r3_def])
  >> rewrite_tac [ea_code_def, MAP_APPEND, MAP, sx_word, enc_regs, vreg_vn] >>
  simp [sx_word, SIMP_RULE (srw_ss()) [] (Q.INST [`r` |-> `17`] li_nums),
        SIMP_RULE (srw_ss()) [] (Q.INST [`m` |-> `17`, `d` |-> `16`] f3_r3)]
QED

(* The limit's register, less 2, is the width's number. *)
Definition wn_def:
  wn W8 = 0n /\ wn W16 = 1 /\ wn W32 = 2 /\ wn W64 = 3
End

Definition n_check_def:
  n_check r wd d = [r3 3942645760 (2 + wn wd) r 31; 1409286146 + 32 * (d MOD 524288)]
End

Theorem check_nums[local]:
  r < 32 ==> MAP enc (check_code (n2w r) wd (n2w d)) = MAP n2w (n_check r wd d)
Proof
  strip_tac >>
  Cases_on `wd` >> simp ([check_code_def, n_check_def, wn_def, lim_reg_def, enc_regs, enc_jump, fields] @ shifts) >>
  simp [f3_def, r3_def] >> simp ([wordsTheory.w2w_def] @ shifts)
QED

Definition n_guard_def:
  n_guard h c wd b imm =
    let a = n_addr b imm ; l = h + LENGTH a in a ++ n_check (n_ea b imm) wd (c - (l + 1))
End

Theorem guard_nums[local]:
  b < 16 ==> MAP enc (guard_at h c wd b imm) = MAP n2w (n_guard h c wd b imm)
Proof
  strip_tac >> `LENGTH (addr_code b imm) = LENGTH (n_addr b imm)` by metis_tac [addr_nums, LENGTH_MAP] >>
  simp [guard_at_def, guard_code_def, n_guard_def, addr_nums, ea_nums, check_nums]
QED

Definition n_load_def:
  n_load wd a r = 945842208 + 65536 * r + 1073741824 * wn wd + vn a
End

Definition n_store_def:
  n_store wd a r = 941647904 + 65536 * r + 1073741824 * wn wd + vn a
End

Theorem mem_nums[local]:
  a < 16 /\ r < 32 ==> enc (load_ins wd a (n2w r)) = n2w (n_load wd a r) /\ enc (store_ins wd a (n2w r)) = n2w (n_store wd a r)
Proof
  strip_tac >> `vn a < 32` by simp [vn_lt] >>
  Cases_on `wd` >> simp [load_ins_def, store_ins_def, n_load_def, n_store_def, wn_def, enc_mem, vreg_vn, f3_def] >>
  simp ([fields] @ shifts)
QED

Definition n_ins_def:
  n_ins h c (i : num) ins =
    case ins of
    | Li a imm => n_liv (vn a) (sx imm)
    | Mov a b => [r3 2852126720 (vn b) 31 (vn a)]
    | Ext f a b => [n_ext f a b]
    | Alu f a b d => n_alu f a b d
    | Sel a b c d => n_sel a b c d
    | Divu a b d => n_zero d (c - h) ++ n_div T a b d
    | Divs a b d => n_zero d (c - h) ++ n_div F a b d
    | Remu a b d => n_zero d (c - h) ++ n_rem T a b d
    | Rems a b d => n_zero d (c - h) ++ n_rem F a b d
    | Load wd a b imm => n_guard h c wd b imm ++ [n_load wd a (n_ea b imm)]
    | Store wd a b imm => n_guard h c wd b imm ++ [n_store wd a (n_ea b imm)]
    | Jal a t => n_liv (vn a) (i + 1)
    | _ => []
End

Definition n_ok_def:
  n_ok n i ins =
    case ins of
    | Li a imm => a < 16 /\ i + 1 < n
    | Mov a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Ext f a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n /\ alu_ok f
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ i + 1 < n
    | Divu a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Remu a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Divs a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Rems a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Load wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Store wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Jmp t => t < n
    | Bnz a t => a < 16 /\ t < n /\ i + 1 < n
    | Jal a t => a < 16 /\ t < n
    | Jr a => a < 16
    | _ => F
End

Theorem n_ok_thm[local]:
  ok_ins n i ins = n_ok n i ins
Proof
  Cases_on `ins` >> simp [ok_ins_def, n_ok_def] >> metis_tac [alu_nums]
QED

Theorem ins_nums[local]:
  n_ok n i ins /\ i < 18446744073709551615 ==> MAP enc (ins_code h c i ins) = MAP n2w (n_ins h c i ins)
Proof
  Cases_on `ins` >> simp [n_ok_def, ins_code_def, n_ins_def] >> strip_tac >>
  simp [vreg_vn, sx_word, li_nums, vn_lt, ext_nums, alu_nums, sel_nums, div_nums, guard_nums, ea_nums, mem_nums, mov_code_def, enc_regs,
        SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `31`] f3_r3)]
QED

(* ---- Exits ---- *)

Definition n_jr_def:
  n_jr nr lc n h c a [] =
    n_cmpv (vn a) n ++ [1409286146 + 32 * ((c - (h + LENGTH (n_cmpv (vn a) n))) MOD 524288)] ++
    [r3 2852126720 (vn a) 31 17] ++ n_goto (h + LENGTH (n_cmpv (vn a) n) + 2) 88 /\
  n_jr nr lc n h c a (r :: rs) =
    if nr then n_cmpv (vn a) r ++ [n_bcond (h + LENGTH (n_cmpv (vn a) r)) (lc r) 0] ++
               n_jr nr lc n (h + LENGTH (n_cmpv (vn a) r) + 1) c a rs
    else n_cmpv (vn a) r ++ [1409286209] ++ n_goto (h + LENGTH (n_cmpv (vn a) r) + 1) (lc r) ++
         n_jr nr lc n (h + LENGTH (n_cmpv (vn a) r) + 2) c a rs
End

Theorem mov17_nums[local]:
  a < 16 ==> enc (Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, n2w (vn a), 31w, 17w))) =
             n2w (r3 2852126720 (vn a) 31 17)
Proof
  strip_tac >> `vn a < 32` by simp [vn_lt] >> simp [enc_regs] >>
  simp [SIMP_RULE (srw_ss()) [] (Q.INST [`n` |-> `31`, `d` |-> `17`] f3_r3)]
QED

Theorem jr_nums[local]:
  !rs h. a < 16 /\ n < 18446744073709551616 /\ EVERY (\r. r < n) rs ==>
         MAP enc (jr_code nr lc n h c a rs) = MAP n2w (n_jr nr lc n h c a rs)
Proof
  Induct >> rpt strip_tac >> `vn a < 32` by simp [vn_lt] >>
  `!v. v < 18446744073709551616 ==>
       MAP enc (cmpv_code (n2w (vn a)) v) = MAP n2w (n_cmpv (vn a) v) /\ LENGTH (cmpv_code (n2w (vn a)) v) = LENGTH (n_cmpv (vn a) v)`
    by (rpt gen_tac >> strip_tac >> irule cmpv_nums >> simp []) >>
  fs [] >> rw [jr_code_def, n_jr_def, vreg_vn, goto_nums, p_jump_def] >>
  simp ([enc_jump, fields, mov17_nums, SIMP_RULE (srw_ss()) [] (Q.INST [`cnd` |-> `0`] bcond_nums)] @ shifts) >>
  TRY sum_tac
QED

Definition n_exit_def:
  n_exit nr lc rs n h c i ins =
    case ins of
    | Jmp t => n_goto h (lc t)
    | Jal a t => n_goto h (lc t)
    | Bnz a t => if nr then n_cbnz (vn a) h (lc t) :: n_goto (h + 1) (lc (i + 1))
                 else n_zero a 2 ++ n_goto (h + 1) (lc t) ++ n_goto (h + 2) (lc (i + 1))
    | Jr a => n_jr nr lc n h c a (FILTER (\r. r < n) rs)
    | _ => n_goto h (lc (i + 1))
End

Theorem exit_nums[local]:
  n_ok n i ins /\ n < 18446744073709551616 ==>
  MAP enc (exit_code nr lc rs n h c (SND (tr_instr i ins))) = MAP n2w (n_exit nr lc rs n h c i ins)
Proof
  Cases_on `ins` >> simp [n_ok_def, tr_instr_def, exit_code_def, n_exit_def, goto_nums] >> strip_tac
  >- (rw [cbnz_nums, goto_nums] >>
      simp [SIMP_RULE (srw_ss()) [] (Q.INST [`d` |-> `2`, `a` |-> `0`, `b` |-> `0`] div_nums), goto_nums])
  >> irule jr_nums >> simp [EVERY_FILTER]
QED

(* The bnz after a compare, on the compare's flags: the condition is cmp_cnd's, the other way round. *)
Definition n_fcnd_def:
  n_fcnd f = case f of Ltu => SOME 3n | Eq => SOME 0 | Slt => SOME 11 | _ => NONE
End

Definition n_fuse_def:
  n_fuse ins ins' =
    case ins of
    | Alu f a b c => (case ins' of Bnz a' t => if a' = a then n_fcnd f else NONE | _ => NONE)
    | _ => NONE
End

Definition n_fused_def:
  n_fused k ins' lc h (j : num) = case ins' of Bnz a t => n_bcond h (lc t) k :: n_goto (h + 1) (lc (j + 1)) | _ => []
End

Theorem fused_nums[local]:
  IS_SOME (fuse ins ins') = IS_SOME (n_fuse ins ins') /\
  (IS_SOME (fuse ins ins') ==>
   MAP enc (fused_code (THE (fuse ins ins')) ins' lc h j) = MAP n2w (n_fused (THE (n_fuse ins ins')) ins' lc h j))
Proof
  Cases_on `ins` >> simp [fuse_def, n_fuse_def] >> Cases_on `ins'` >> simp [] >> rw [] >>
  Cases_on `a` >> fs [cmp_cnd_def, n_fcnd_def, fused_code_def, n_fused_def, goto_nums] >>
  simp [SIMP_RULE (srw_ss()) [] (Q.INST [`cnd` |-> `3`] bcond_nums), SIMP_RULE (srw_ss()) [] (Q.INST [`cnd` |-> `0`] bcond_nums),
        SIMP_RULE (srw_ss()) [] (Q.INST [`cnd` |-> `11`] bcond_nums)]
QED

(* ---- A block ---- *)

(* The only pc after an instruction, when there is only one. *)
Definition n_next_def:
  n_next (i : num) ins = case ins of Jmp t => SOME t | Jal a t => SOME t | Bnz a t => NONE | Jr a => NONE | _ => SOME (i + 1)
End

(* ft fetches: the decoded instruction at a pc. *)
Definition n_path_def:
  n_path ft n 0 (i : num) = [] /\
  n_path ft n (SUC k) i =
    if ~(i < n) then []
    else case ft i of
         | NONE => []
         | SOME ins => if n_ok n i ins then i :: (case n_next i ins of SOME t => n_path ft n k t | NONE => []) else []
End

Theorem path_nums[local]:
  !k i. (!i. i < p.code_len ==> ft i = fetch p i) ==> path p k i = n_path ft p.code_len k i
Proof
  Induct >> rw [path_def, n_path_def] >> Cases_on `fetch p i` >> simp [n_ok_thm] >> rw [] >>
  Cases_on `x` >> fs [tr_instr_def, n_next_def, n_ok_def]
QED

Definition n_get_def:
  n_get ft (i : num) = case ft i of SOME ins => ins | NONE => Jmp 0
End

Definition n_body_def:
  n_body nr ft lc lk n h c [] = [] /\
  n_body nr ft lc lk n h c (i :: ps) =
    let ins = n_get ft i ; ic = n_ins h c i ins ; hh = h + LENGTH ic in
      ic ++ (case ps of
             | [] => n_exit nr lc (lk i) n hh c i ins
             | j :: rest =>
                 if nr /\ rest = [] /\ IS_SOME (n_fuse ins (n_get ft j)) then
                   n_fused (THE (n_fuse ins (n_get ft j))) (n_get ft j) lc hh j
                 else n_body nr ft lc lk n hh (c + 4) ps)
End

Theorem body_nums[local]:
  !ps h c. (!i. i < p.code_len ==> ft i = fetch p i) /\ p.code_len < 18446744073709551616 /\ chain p ps ==>
           MAP enc (body nr lc lk p h c ps) = MAP n2w (n_body nr ft lc lk p.code_len h c ps)
Proof
  Induct >- simp [body_def, n_body_def] >> rpt strip_tac >> fs [chain_def, n_ok_thm] >> rename1 `fetch p i = SOME ins` >>
  `n_get ft i = ins` by simp [n_get_def] >>
  `!h c. MAP enc (ins_code h c i ins) = MAP n2w (n_ins h c i ins)` by (rpt gen_tac >> irule ins_nums >> fs [] >> metis_tac []) >>
  `!h c. LENGTH (ins_code h c i ins) = LENGTH (n_ins h c i ins)` by metis_tac [LENGTH_MAP] >>
  simp_tac std_ss [body_def, n_body_def, LET_THM] >> asm_simp_tac std_ss [optionTheory.THE_DEF, MAP_APPEND] >>
  Cases_on `ps` >> fs []
  >- (irule exit_nums >> fs [])
  >> rename1 `chain p (j :: rest)` >> qpat_x_assum `chain p (j :: rest)` (strip_assume_tac o REWRITE_RULE [chain_def]) >>
  rename1 `fetch p j = SOME ins2` >> `n_get ft j = ins2` by simp [n_get_def] >>
  asm_simp_tac std_ss [fuses_def, HD, TL, optionTheory.THE_DEF, NOT_CONS_NIL] >>
  `IS_SOME (fuse ins ins2) = IS_SOME (n_fuse ins ins2)` by simp [fused_nums] >>
  Cases_on `nr /\ rest = [] /\ IS_SOME (n_fuse ins ins2)`
  >- (asm_rewrite_tac [] >> fs [] >> simp [fused_nums])
  >> asm_rewrite_tac [] >> fs []
QED

Definition n_stub_def:
  n_stub c n i = [r3 (2432696320 + 1024 * (n MOD 4096)) 0 15 15] ++ n_li2 17 i ++ n_goto (c + 3) 45
End

Theorem stub_nums[local]:
  i < 18446744073709551616 ==> MAP enc (stub c n i) = MAP n2w (n_stub c n i)
Proof
  strip_tac >> simp [stub_def, n_stub_def, refund_code_def, enc_imm, goto_nums, p_step_def,
                     SIMP_RULE (srw_ss()) [] (Q.INST [`r` |-> `17`] li_nums)] >>
  simp [f3_def, r3_def, fields] >> simp ([wordsTheory.w2w_def] @ shifts)
QED

Definition n_stubs_def:
  n_stubs c [] = [] /\
  n_stubs c (i :: ps) = n_stub c (LENGTH ps + 1) i ++ n_stubs (c + 4) ps
End

Theorem stubs_nums[local]:
  !ps c. EVERY (\i. i < 18446744073709551616) ps ==> MAP enc (stubs c ps) = MAP n2w (n_stubs c ps)
Proof
  Induct >> rw [stubs_def, n_stubs_def, stub_nums, arithmeticTheory.ADD1]
QED

Definition n_block_def:
  n_block nr ft lc lk cov n h i =
    let ps = n_path ft n (MIN (cov i) 4095) i in
      case ps of
      | [] => n_li2 17 i ++ n_goto (h + 2) 45
      | _ => let c = h + 2 + LENGTH (n_body nr ft (\t. 0) lk n 0 0 ps) ; l = LENGTH ps in
               [r3 (4043309056 + 1024 * (l MOD 4096)) 0 15 15; 1409286147 + 32 * ((c - (h + 1)) MOD 524288)] ++
               n_body nr ft lc lk n (h + 2) c ps ++ n_stubs c ps
End

Theorem chain_pcs[local]:
  !ps. chain p ps ==> EVERY (\i. i < p.code_len) ps
Proof
  Induct >> simp [chain_def]
QED

Theorem block_nums:
  (!i. i < p.code_len ==> ft i = fetch p i) /\ p.code_len < 18446744073709551616 /\ i < p.code_len ==>
  MAP enc (block nr lc lk cov p h i) = MAP n2w (n_block nr ft lc lk cov p.code_len h i)
Proof
  strip_tac >> `!k i. path p k i = n_path ft p.code_len k i` by metis_tac [path_nums] >>
  qabbrev_tac `ps = n_path ft p.code_len (MIN (cov i) 4095) i` >>
  `chain p ps` by metis_tac [path_chain] >>
  simp [block_def, n_block_def] >> Cases_on `ps` >> simp []
  >- simp [goto_nums, p_step_def, SIMP_RULE (srw_ss()) [] (Q.INST [`r` |-> `17`] li_nums)] >>
  qabbrev_tac `ps = h'::t` >>
  `LENGTH (body nr lc lk p 0 0 ps) = LENGTH (n_body nr ft (\t. 0) lk p.code_len 0 0 ps)`
    by (`MAP enc (body nr (\t. 0) lk p 0 0 ps) = MAP n2w (n_body nr ft (\t. 0) lk p.code_len 0 0 ps)` by (irule body_nums >> simp []) >>
        metis_tac [LENGTH_MAP, body_len]) >>
  `EVERY (\i. i < 18446744073709551616) ps` by (drule chain_pcs >> rw [EVERY_MEM] >> res_tac >> fs []) >>
  simp [body_nums, stubs_nums, charge_code_def, enc_imm, enc_jump] >>
  simp [f3_def, r3_def, fields, Abbr `ps`, arithmeticTheory.ADD1] >> simp ([wordsTheory.w2w_def] @ shifts)
QED

(* ---- The shared code, already encoded ---- *)

val shared_th =
  (SIMP_CONV (srw_ss()) [shared_def, enter_code_def, status_code_def, reload_code_def, step_code_def, leave_code_def, saved_def, vregs_def,
     strs_def, ldrs_def, lim_code_def, mv_def, vreg_def, enc_regs, enc_imm, enc_jump, enc_words, goto_nums, n_goto_def, f3_def] THENC
   SIMP_CONV (srw_ss()) enc_rw THENC EVAL THENC
   DEPTH_CONV bitstringLib.v2w_n2w_CONV)
  ``MAP enc shared``;
val shared_words = rhs (concl shared_th);
val shared_list = listSyntax.mk_list (map rand (fst (listSyntax.dest_list shared_words)), numSyntax.num);

Definition shared_nums_def:
  shared_nums = ^shared_list
End

Theorem shared_nums_thm:
  MAP enc shared = MAP n2w shared_nums
Proof
  rewrite_tac [shared_th, shared_nums_def, MAP]
QED

Definition n_dispatch_def:
  n_dispatch n = n_cmpi 17 n 2 5 ++ [268435632; 3098638865; 2333147664; 3592356352] ++ n_goto 92 45
End

Theorem jump_th[local] = (SIMP_CONV (srw_ss()) [jump_code_def, enc_mem, enc_jump, enc_regs, f3_def] THENC
                          SIMP_CONV (srw_ss()) enc_rw THENC EVAL THENC
   DEPTH_CONV bitstringLib.v2w_n2w_CONV) ``MAP enc (jump_code 20w)``;

Theorem dispatch_nums:
  n < 18446744073709551616 ==> MAP enc (dispatch_code n) = MAP n2w (n_dispatch n)
Proof
  strip_tac >> simp [dispatch_code_def, n_dispatch_def, jump_th, goto_nums, p_step_def,
                     SIMP_RULE (srw_ss()) [] (Q.INST [`r` |-> `17`, `cnd` |-> `2`, `d` |-> `5`] cmpi_nums)]
QED
