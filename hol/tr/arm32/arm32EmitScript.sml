(* The NTL backend for 32-bit ARM (docs/design/translator-armv6k.md): arm32_words computed with plain numbers, for a program to run.

   Each n_ function here is one of the code's, with an instruction as the number the model's encoder gives it, and each ..._nums lemma
   says the numbers are the encoded instructions. arm32_nums_thm puts them together: arm32_words is MAP n2w of arm32_nums. *)
Theory arm32Emit
Ancestors
  list rich_list machine theorems ntl arm_step arm32Step arm32Ops arm32Check arm32Mem arm32Exit arm32Ins arm32Block arm32RunStep
  arm32Run
Libs
  wordsLib blastLib

(* ---- The encoder, as arm32StepScript.sml evaluates it ---- *)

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

Theorem br_ok[local]:
  !w : word24. (-33554432w <= ((sw2sw w : word32) << 2) <=> T) /\ (((sw2sw w : word32) << 2) <= 33554428w <=> T) /\
               (Aligned ((sw2sw w : word32) << 2, 4n) <=> T) /\ ((25 >< 2) ((sw2sw w : word32) << 2) : word24) = w
Proof
  gen_tac >> rewrite_tac [armTheory.Aligned_def, align4] >> rpt conj_tac >> BBLAST_TAC
QED

val enc_rws = [enc_def, armTheory.encode_def, armTheory.e_data_def, armTheory.e_load_def, armTheory.e_store_def,
               armTheory.e_multiply_def, armTheory.e_media_def, armTheory.EncodeImmShift_def, armTheory.EncodeRegShift_def,
               armTheory.EncodeAddSubOpc_def, armTheory.e_branch_def, boolTheory.LET_DEF, imm12_ok, imm8_ok, br_ok];
val enc_ss = srw_ss() ++ bitstringLib.v2w_n2w_ss ++ wordsLib.WORD_EXTRACT_ss;
val enc_tac = simp_tac enc_ss enc_rws >> BBLAST_TAC;

(* A closed instruction's number; each one worked out is kept in fixed, for the proofs. *)
val fixed = ref ([] : thm list);
fun enc_n tm =
  let val th = (SIMP_CONV enc_ss enc_rws THENC EVAL) ``enc ^tm`` in fixed := th :: !fixed; rand (rhs (concl th)) end;
fun fixed_tac g = simp (!fixed) g;
fun enc_ns tms = listSyntax.mk_list (map enc_n tms, numSyntax.num);
val al = ``14w : word4``;

val shifts = [wordsTheory.w2w_def, wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w, wordsTheory.word_add_n2w];

(* ---- Branches ---- *)

Definition n_rel_def:
  n_rel h t = (t + (16777216 - (h + 2) MOD 16777216)) MOD 16777216
End

Definition n_b_def:
  n_b c h t = 268435456 * c + 167772160 + n_rel h t
End

Theorem enc_br[local]:
  enc (c, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2))) = w2w c << 28 + 0xA000000w + w2w w
Proof
  enc_tac
QED

Theorem rel24_num[local]:
  (w2w (rel24 h t) : word32) = n2w (n_rel h t)
Proof
  `(h + 2) MOD 16777216 < 16777216` by simp [] >>
  rewrite_tac [rel24_def, n_rel_def] >>
  `(n2w (h + 2) : word24) = n2w ((h + 2) MOD 16777216)` by simp [] >> pop_assum SUBST1_TAC >>
  qabbrev_tac `k = (h + 2) MOD 16777216` >>
  `(n2w (16777216 - k) : word24) = -(n2w k)` by (simp [wordsTheory.word_2comp_n2w] >> Cases_on `k = 0` >> simp []) >>
  `(n2w t - n2w k : word24) = n2w (t + (16777216 - k))` by asm_rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.word_sub_def] >>
  pop_assum SUBST1_TAC >> simp [wordsTheory.w2w_def]
QED

Theorem br_nums:
  c < 16 ==> enc (n2w c, Branch (BranchTarget ((sw2sw (rel24 h t) : word32) << 2))) = n2w (n_b c h t) /\
             enc (br_at (n2w c) h t) = n2w (n_b c h t)
Proof
  strip_tac >> rewrite_tac [br_at_def, enc_br, rel24_num, n_b_def] >> simp shifts
QED

Theorem goto_nums:
  MAP enc (goto_code h t) = MAP n2w [n_b 14 h t]
Proof
  simp [goto_code_def, br_nums]
QED

(* ---- A word a byte at a time, into r0, r2 or r12 ---- *)

Definition bytes_def:
  bytes (d : word4) (v : word32) =
    [(14w : word4, Data (Move (F, F, d, w2w ((7 >< 0) v : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, d, d, 0xC00w || w2w ((15 >< 8) v : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, d, d, 0x800w || w2w ((23 >< 16) v : word8))));
     (14w, Data (ArithLogicImmediate (12w, F, d, d, 0x400w || w2w ((31 >< 24) v : word8))))]
End

Definition n_bytes_def:
  n_bytes d x =
    [3818913792 + 4096 * d + x MOD 256; 3816819712 + 69632 * d + x DIV 256 MOD 256;
     3816818688 + 69632 * d + x DIV 65536 MOD 256; 3816817664 + 69632 * d + x DIV 16777216 MOD 256]
End

Theorem enc_bytes[local]:
  enc (14w, Data (Move (F, F, d, w2w (b : word8)))) = 0xE3A00000w + w2w d << 12 + w2w b /\
  enc (14w, Data (ArithLogicImmediate (12w, F, d, d, 0xC00w || w2w b))) = 0xE3800C00w + w2w d << 16 + w2w d << 12 + w2w b /\
  enc (14w, Data (ArithLogicImmediate (12w, F, d, d, 0x800w || w2w b))) = 0xE3800800w + w2w d << 16 + w2w d << 12 + w2w b /\
  enc (14w, Data (ArithLogicImmediate (12w, F, d, d, 0x400w || w2w b))) = 0xE3800400w + w2w d << 16 + w2w d << 12 + w2w b
Proof
  rpt conj_tac >> enc_tac
QED

Theorem bytes_nums:
  d < 16 ==> MAP enc (bytes (n2w d) (n2w x)) = MAP n2w (n_bytes d x)
Proof
  strip_tac >> rewrite_tac [bytes_def, n_bytes_def, MAP, enc_bytes] >>
  simp ([wordsTheory.word_extract_n2w, bitTheory.BITS_THM] @ shifts)
QED

(* ---- ldrd and strd, the VM's register j at r4 + 8j ---- *)

Definition n_dual_def:
  n_dual (k : num) j = k + 256 * (j DIV 2) + 8 * (j MOD 2)
End

val lt16 = DECIDE ``(j : num) < 16 <=> j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/
                              j = 10 \/ j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/ j = 15``;

Theorem dual_nums:
  j < 16 ==> enc (ldrd0 j) = n2w (n_dual 3787718864 j) /\ enc (ldrd2 j) = n2w (n_dual 3787727056 j) /\
             enc (strd0 j) = n2w (n_dual 3787718896 j)
Proof
  rewrite_tac [lt16] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> rpt conj_tac >>
  CONV_TAC (LAND_CONV (SIMP_CONV enc_ss ([ldrd0_def, ldrd2_def, strd0_def] @ enc_rws))) >> EVAL_TAC
QED

Theorem ldrdeq_nums:
  j < 16 ==> enc (ldrdeq0 j) = n2w (n_dual 29622480 j)
Proof
  rewrite_tac [lt16] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  CONV_TAC (LAND_CONV (SIMP_CONV enc_ss (ldrdeq0_def :: enc_rws))) >> EVAL_TAC
QED

(* ---- Instructions ---- *)

val ld0 = ``n_dual 3787718864``;
val ld2 = ``n_dual 3787727056``;
val st0 = ``n_dual 3787718896``;

Definition n_li_def:
  n_li a x = n_bytes 0 x ++ [^(enc_n ``(^al, Data (ShiftImmediate (F, F, 1w, 0w, SRType_ASR, 31)))``); ^st0 a]
End

Theorem li_nums[local]:
  a < 16 ==> MAP enc (li_code a (n2w x)) = MAP n2w (n_li a x)
Proof
  strip_tac >>
  `li_code a (n2w x) = bytes 0w (n2w x) ++ [(14w, Data (ShiftImmediate (F, F, 1w, 0w, SRType_ASR, 31))); strd0 a]`
    by simp [li_code_def, bytes_def] >>
  pop_assum SUBST1_TAC >> rewrite_tac [MAP_APPEND, n_li_def] >>
  simp [bytes_nums |> Q.INST [`d` |-> `0`] |> SIMP_RULE std_ss [], dual_nums] >> fixed_tac
QED

(* The middles: fixed instructions, as numbers. *)
val mids = map (fn f => (f, enc_ns (fst (listSyntax.dest_list (rand (rhs (concl (EVAL ``alu_mid ^f``)))))))) [
  ``Add``, ``Sub``, ``Mul``, ``Shl``, ``Shr``, ``Sra``, ``And``, ``Or``, ``Xor``, ``Ltu``, ``Slt``, ``Eq``];
fun mid f = snd (valOf (List.find (fn (g, _) => aconv f g) mids));

Definition n_alu_mid_def:
  n_alu_mid Add = ^(mid ``Add``) /\ n_alu_mid Sub = ^(mid ``Sub``) /\ n_alu_mid Mul = ^(mid ``Mul``) /\
  n_alu_mid Shl = ^(mid ``Shl``) /\ n_alu_mid Shr = ^(mid ``Shr``) /\ n_alu_mid Sra = ^(mid ``Sra``) /\
  n_alu_mid And = ^(mid ``And``) /\ n_alu_mid Or = ^(mid ``Or``) /\ n_alu_mid Xor = ^(mid ``Xor``) /\
  n_alu_mid Ltu = ^(mid ``Ltu``) /\ n_alu_mid Slt = ^(mid ``Slt``) /\ n_alu_mid Eq = ^(mid ``Eq``) /\
  n_alu_mid Mulhu = [] /\ n_alu_mid Cadd = [] /\ n_alu_mid Csub = [] /\ n_alu_mid Cmul = []
End

Theorem alu_mid_nums[local]:
  alu_mid f = SOME m ==> MAP enc m = MAP n2w (n_alu_mid f)
Proof
  Cases_on `f` >> simp [alu_mid_def, n_alu_mid_def] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> fixed_tac
QED

Definition n_alu_def:
  n_alu f a b c = [^ld0 b; ^ld2 c] ++ n_alu_mid f ++ [^st0 a]
End

Definition n_ext_mid_def:
  n_ext_mid Sext8 = ^(enc_ns (fst (listSyntax.dest_list (rhs (concl (EVAL ``ext_mid Sext8``)))))) /\
  n_ext_mid Sext16 = ^(enc_ns (fst (listSyntax.dest_list (rhs (concl (EVAL ``ext_mid Sext16``)))))) /\
  n_ext_mid Sext32 = ^(enc_ns (fst (listSyntax.dest_list (rhs (concl (EVAL ``ext_mid Sext32``)))))) /\
  n_ext_mid Zext32 = ^(enc_ns (fst (listSyntax.dest_list (rhs (concl (EVAL ``ext_mid Zext32``))))))
End

Definition n_ext_def:
  n_ext f a b = [^ld0 b] ++ n_ext_mid f ++ [^st0 a]
End

Definition n_sel_def:
  n_sel a b c d = [^ld0 b; ^(enc_n ``(^al, Data (Register (12w, T, 0w, 0w, 1w, SRType_LSL, 0)))``); ^ld0 c; n_dual 29622480 d; ^st0 a]
End

Definition n_mov_def:
  n_mov a b = [^ld0 b; ^st0 a]
End

(* The bounds check, and the alignment test, to the hand-over at c. *)
Definition n_lim_def:
  n_lim W8 = ^(enc_n ``(0w : word4, Data (TestCompareRegister (2w, 12w, 8w, SRType_LSL, 0)))``) /\
  n_lim W16 = ^(enc_n ``(0w : word4, Data (TestCompareRegister (2w, 12w, 10w, SRType_LSL, 0)))``) /\
  n_lim W32 = ^(enc_n ``(0w : word4, Data (TestCompareRegister (2w, 12w, 11w, SRType_LSL, 0)))``) /\
  n_lim W64 = ^(enc_n ``(0w : word4, Data (TestCompareRegister (2w, 12w, 14w, SRType_LSL, 0)))``)
End

Definition n_check_def:
  n_check b x wd h c =
    [^ld0 b] ++ n_bytes 2 x ++
    ^(enc_ns [``(^al, Data (ShiftImmediate (F, F, 3w, 2w, SRType_ASR, 31)))``,
              ``(^al, Data (Register (4w, T, 12w, 0w, 2w, SRType_LSL, 0)))``,
              ``(^al, Data (Register (5w, F, 3w, 1w, 3w, SRType_LSL, 0)))``,
              ``(^al, Data (TestCompareImmediate (2w, 3w, 0w)))``]) ++
    [n_lim wd; n_b 2 (h + 10) c]
End

Definition n_align_def:
  n_align W8 h c = [] /\
  n_align W16 h c = [^(enc_n ``(^al, Data (TestCompareImmediate (0w, 12w, 1w)))``); n_b 1 (h + 12) c] /\
  n_align W32 h c = [^(enc_n ``(^al, Data (TestCompareImmediate (0w, 12w, 3w)))``); n_b 1 (h + 12) c] /\
  n_align W64 h c = [^(enc_n ``(^al, Data (TestCompareImmediate (0w, 12w, 7w)))``); n_b 1 (h + 12) c]
End

Definition n_guard_def:
  n_guard h c wd b x = n_check b x wd h c ++ n_align wd h c
End

val b2 = bytes_nums |> Q.INST [`d` |-> `2`] |> SIMP_RULE std_ss [];
val br2 = br_nums |> Q.INST [`c` |-> `2`] |> SIMP_RULE std_ss [];
val br1 = br_nums |> Q.INST [`c` |-> `1`] |> SIMP_RULE std_ss [];

Theorem guard_nums[local]:
  b < 16 ==> MAP enc (guard_at h c wd b imm) = MAP n2w (n_guard h c wd b (w2n imm))
Proof
  strip_tac >> Cases_on `imm` >> `w2n (n2w n : word32) = n` by fs [] >> pop_assum SUBST1_TAC >> rename1 `n2w x` >>
  imp_res_tac dual_nums >>
  `check_code b (n2w x) wd (rel24 (h + 10) c) =
     [ldrd0 b] ++ bytes 2w (n2w x) ++
     [(14w, Data (ShiftImmediate (F, F, 3w, 2w, SRType_ASR, 31))); (14w, Data (Register (4w, T, 12w, 0w, 2w, SRType_LSL, 0)));
      (14w, Data (Register (5w, F, 3w, 1w, 3w, SRType_LSL, 0))); (14w, Data (TestCompareImmediate (2w, 3w, 0w)));
      (0w, Data (TestCompareRegister (2w, 12w, lim_num wd, SRType_LSL, 0)));
      (2w, Branch (BranchTarget ((sw2sw (rel24 (h + 10) c) : word32) << 2)))]` by rewrite_tac [check_code_def, bytes_def, APPEND] >>
  Cases_on `wd` >>
  asm_rewrite_tac ([guard_at_def, n_guard_def, n_check_def, MAP_APPEND, MAP, APPEND, lim_num_def, n_lim_def, align_code_def,
                    n_align_def, b2, br2, br1] @ !fixed) >>
  rewrite_tac [GSYM APPEND_ASSOC, APPEND]
QED

Definition n_load_def:
  n_load W8 a = ^(enc_ns [``(^al, Load (LoadByte (T, T, T, F, 0w, 5w, register_form1 (12w, SRType_LSL, 0))))``,
                          ``(^al, Data (Move (F, F, 1w, 0w)))``]) ++ [^st0 a] /\
  n_load W16 a = ^(enc_ns [``(^al, Load (LoadHalf (T, T, T, F, 0w, 5w, register_form1 (12w, SRType_LSL, 0))))``,
                           ``(^al, Data (Move (F, F, 1w, 0w)))``]) ++ [^st0 a] /\
  n_load W32 a = ^(enc_ns [``(^al, Load (LoadWord (T, T, F, 0w, 5w, register_form1 (12w, SRType_LSL, 0))))``,
                           ``(^al, Data (Move (F, F, 1w, 0w)))``]) ++ [^st0 a] /\
  n_load W64 a = ^(enc_ns [``(^al, Load (LoadDual (T, T, F, 0w, 1w, 5w, register_form2 12w)))``]) ++ [^st0 a]
End

Definition n_store_def:
  n_store W8 a = [^ld0 a] ++ ^(enc_ns [``(^al, Store (StoreByte (T, T, F, 0w, 5w, register_form1 (12w, SRType_LSL, 0))))``]) /\
  n_store W16 a = [^ld0 a] ++ ^(enc_ns [``(^al, Store (StoreHalf (T, T, F, 0w, 5w, register_form1 (12w, SRType_LSL, 0))))``]) /\
  n_store W32 a = [^ld0 a] ++ ^(enc_ns [``(^al, Store (StoreWord (T, T, F, 0w, 5w, register_form1 (12w, SRType_LSL, 0))))``]) /\
  n_store W64 a = [^ld0 a] ++ ^(enc_ns [``(^al, Store (StoreDual (T, T, F, 0w, 1w, 5w, register_form2 12w)))``])
End

Definition n_ins_def:
  n_ins h c (i : num) ins =
    case ins of
    | Li a imm => n_li a (w2n imm)
    | Mov a b => n_mov a b
    | Ext f a b => n_ext f a b
    | Alu f a b d => n_alu f a b d
    | Sel a b c' d => n_sel a b c' d
    | Load wd a b imm => n_guard h c wd b (w2n imm) ++ n_load wd a
    | Store wd a b imm => n_guard h c wd b (w2n imm) ++ n_store wd a
    | Jal a t => n_li a (i + 1)
    | _ => []
End

Theorem ins_nums:
  ok_ins n i ins ==> MAP enc (ins_code h c i ins) = MAP n2w (n_ins h c i ins)
Proof
  Cases_on `ins` >> simp [ok_ins_def, ins_code_def, n_ins_def] >> strip_tac
  >- (Cases_on `c'` >> simp [li_nums])
  >- simp [mov_code_def, n_mov_def, dual_nums]
  >- (simp [ext_code_def, n_ext_def, dual_nums] >> Cases_on `e` >> simp [ext_mid_def, n_ext_mid_def] >> fixed_tac)
  >- (Cases_on `alu_mid a` >> fs [alu_code_def] >> simp [n_alu_def, dual_nums] >> metis_tac [alu_mid_nums])
  >- (simp [sel_code_def, n_sel_def, dual_nums, ldrdeq_nums] >> fixed_tac)
  >- (rewrite_tac [MAP_APPEND] >> BINOP_TAC >- simp [guard_nums] >>
      Cases_on `w` >> simp [load_code_def, n_load_def, dual_nums] >> fixed_tac)
  >- (rewrite_tac [MAP_APPEND] >> BINOP_TAC >- simp [guard_nums] >>
      Cases_on `w` >> simp [store_code_def, n_store_def, dual_nums] >> fixed_tac)
  >> simp [li_nums]
QED

(* ---- Exits ---- *)

Definition n_jtest_def:
  n_jtest a n h c =
    [^ld0 a] ++ n_bytes 12 n ++
    [^(enc_n ``(^al, Data (TestCompareImmediate (2w, 1w, 0w)))``);
     ^(enc_n ``(0w : word4, Data (TestCompareRegister (2w, 0w, 12w, SRType_LSL, 0)))``); n_b 2 (h + 7) c]
End

Definition n_exit_def:
  n_exit lc n h c x =
    case x of
    | XGoto t pc => [n_b 14 h (lc t)]
    | XBranch a t1 t2 pc =>
        [^ld0 a; ^(enc_n ``(^al, Data (Register (12w, T, 0w, 0w, 1w, SRType_LSL, 0)))``); n_b 1 (h + 2) (lc t1);
         n_b 14 (h + 3) (lc t2)]
    | XJump a pc => n_jtest a n h c ++ [n_b 14 (h + 8) 60]
    | _ => []
End

Theorem jtest_nums[local]:
  a < 16 ==> MAP enc (jtest_code a n h c) = MAP n2w (n_jtest a n h c)
Proof
  strip_tac >>
  `jtest_code a n h c =
     [ldrd0 a] ++ bytes 12w (n2w n) ++
     [(14w, Data (TestCompareImmediate (2w, 1w, 0w))); (0w, Data (TestCompareRegister (2w, 0w, 12w, SRType_LSL, 0)));
      br_at 2w (h + 7) c]` by simp [jtest_code_def, bytes_def] >>
  simp [n_jtest_def, MAP_APPEND, dual_nums, bytes_nums |> Q.INST [`d` |-> `12`] |> SIMP_RULE std_ss []] >>
  simp [br_nums] >> fixed_tac
QED

Theorem exit_nums[local]:
  ok_ins n i ins ==>
  MAP enc (exit_code lc n h c (SND (tr_instr i ins))) = MAP n2w (n_exit lc n h c (SND (tr_instr i ins)))
Proof
  strip_tac >>
  `(?t pc. SND (tr_instr i ins) = XGoto t pc) \/ (?a t1 t2 pc. SND (tr_instr i ins) = XBranch a t1 t2 pc /\ a < 16) \/
   (?a pc. SND (tr_instr i ins) = XJump a pc /\ a < 16)` by (Cases_on `ins` >> fs [ok_ins_def, tr_instr_def]) >>
  asm_rewrite_tac [] >> simp [exit_code_def, n_exit_def, goto_nums, p_jump_def]
  >- (simp [branch_code_def, dual_nums] >> simp [br_nums] >> fixed_tac)
  >> simp [MAP_APPEND, jtest_nums, goto_nums]
QED

(* ---- Blocks ---- *)

Definition n_body_def:
  n_body lc p h c [] = [] /\
  n_body lc p h c (i :: ps) =
    let ins = THE (fetch p i) in
    let ic = n_ins h c i ins in
      ic ++ (if ps = [] then n_exit lc p.code_len (h + LENGTH ic) c (SND (tr_instr i ins))
             else n_body lc p (h + LENGTH ic) (c + 7) ps)
End

Theorem body_nums[local]:
  !ps h c. chain p ps ==> MAP enc (body lc p h c ps) = MAP n2w (n_body lc p h c ps)
Proof
  Induct >- simp [body_def, n_body_def] >> qx_gen_tac `j` >> rpt strip_tac >>
  fs [chain_def, body_def, n_body_def] >>
  qpat_x_assum `ok_ins _ _ _` (fn th => assume_tac (GEN_ALL (MATCH_MP ins_nums th)) >> assume_tac (GEN_ALL (MATCH_MP exit_nums th))) >>
  `!h c. LENGTH (ins_code h c j ins) = LENGTH (n_ins h c j ins)` by metis_tac [LENGTH_MAP] >>
  simp [LET_THM, MAP_APPEND] >> rw []
QED

Definition n_stub_def:
  n_stub c n i =
    [^(enc_n ``(^al, Data (ArithLogicImmediate (4w, T, 6w, 6w, 0w)))``) + n MOD 256;
     ^(enc_n ``(^al, Data (ArithLogicImmediate (5w, F, 7w, 7w, 0w)))``)] ++ n_bytes 0 i ++ [n_b 14 (c + 6) 14]
End

Definition n_stubs_def:
  n_stubs c [] = [] /\
  n_stubs c (i :: ps) = n_stub c (LENGTH (i :: ps)) i ++ n_stubs (c + 7) ps
End

Theorem enc_imm8[local]:
  enc (14w, Data (ArithLogicImmediate (4w, T, 6w, 6w, w2w (b : word8)))) = 0xE2966000w + w2w b /\
  enc (14w, Data (ArithLogicImmediate (2w, T, 6w, 6w, w2w b))) = 0xE2566000w + w2w b
Proof
  conj_tac >> enc_tac
QED

Theorem li0_bytes[local]:
  li0_code v = bytes 0w v
Proof
  simp [li0_code_def, bytes_def]
QED

Theorem stub_nums[local]:
  MAP enc (stub c n i) = MAP n2w (n_stub c n i)
Proof
  simp [stub_def, n_stub_def, refund_code_def, li0_bytes, MAP_APPEND, goto_nums, p_step_def,
        bytes_nums |> Q.INST [`d` |-> `0`] |> SIMP_RULE std_ss []] >>
  simp ([enc_imm8] @ shifts) >> fixed_tac
QED

Theorem stubs_nums[local]:
  !ps c. MAP enc (stubs c ps) = MAP n2w (n_stubs c ps)
Proof
  Induct >> simp [stubs_def, n_stubs_def, MAP_APPEND, stub_nums]
QED

Definition n_block_def:
  n_block lc cov p h i =
    let ps = path p (MIN (cov i) 255) i in
      if ps = [] then n_bytes 0 i ++ [n_b 14 (h + 4) 14]
      else let c = h + 3 + LENGTH (n_body lc p 0 0 ps) in
             [^(enc_n ``(^al, Data (ArithLogicImmediate (2w, T, 6w, 6w, 0w)))``) + LENGTH ps MOD 256;
              ^(enc_n ``(^al, Data (ArithLogicImmediate (6w, T, 7w, 7w, 0w)))``); n_b 3 (h + 2) c] ++
             n_body lc p (h + 3) c ps ++ n_stubs c ps
End

Theorem block_nums:
  MAP enc (block lc cov p h i) = MAP n2w (n_block lc cov p h i)
Proof
  `chain p (path p (MIN (cov i) 255) i)` by simp [path_chain] >>
  qabbrev_tac `ps = path p (MIN (cov i) 255) i` >>
  `LENGTH (body lc p 0 0 ps) = LENGTH (n_body lc p 0 0 ps)` by metis_tac [body_nums, LENGTH_MAP] >>
  simp [block_def, n_block_def] >> rw [MAP_APPEND, li0_bytes, goto_nums, p_step_def, body_nums, stubs_nums,
        bytes_nums |> Q.INST [`d` |-> `0`] |> SIMP_RULE std_ss []] >>
  simp [charge_code_def] >> simp ([br_nums, enc_imm8] @ shifts) >> fixed_tac
QED

(* ---- The shared code, the dispatch and the table ---- *)

val shared_th =
  (SIMP_CONV (srw_ss()) [shared_def, enter_code_def, miss_code_def, step_code_def, call_code_def, leave_code_def, status_code_def,
     reload_code_def, saved_no_def, ldri_def, stri_def, goto_code_def, br_nums] THENC
   SIMP_CONV enc_ss (MAP :: enc_rws) THENC EVAL)
  ``MAP enc shared``;
val shared_list = listSyntax.mk_list (map rand (fst (listSyntax.dest_list (rhs (concl shared_th)))), numSyntax.num);

Definition shared_nums_def:
  shared_nums = ^shared_list
End

Theorem shared_nums_thm:
  MAP enc shared = MAP n2w shared_nums
Proof
  rewrite_tac [shared_th, shared_nums_def, MAP]
QED

Definition n_dispatch_def:
  n_dispatch n =
    [^(enc_n ``(^al, Data (TestCompareImmediate (2w, 1w, 0w)))``)] ++ n_bytes 12 n ++
    [^(enc_n ``(0w : word4, Data (TestCompareRegister (2w, 0w, 12w, SRType_LSL, 0)))``); n_b 2 59 12;
     ^(enc_n ``(^al, Data (Register (4w, F, 12w, 15w, 0w, SRType_LSL, 2)))``);
     ^(enc_n ``(^al, Branch (BranchExchange 12w))``)]
End

Theorem dispatch_nums:
  MAP enc (dispatch_code n) = MAP n2w (n_dispatch n)
Proof
  `dispatch_code n =
     [(14w, Data (TestCompareImmediate (2w, 1w, 0w)))] ++ bytes 12w (n2w n) ++
     [(0w, Data (TestCompareRegister (2w, 0w, 12w, SRType_LSL, 0))); br_at 2w 59 12;
      (14w, Data (Register (4w, F, 12w, 15w, 0w, SRType_LSL, 2))); (14w, Branch (BranchExchange 12w))]`
    by simp [dispatch_code_def, bytes_def] >>
  simp [n_dispatch_def, MAP_APPEND, bytes_nums |> Q.INST [`d` |-> `12`] |> SIMP_RULE std_ss []] >>
  simp [br_nums] >> fixed_tac
QED

Definition n_tbl_def:
  n_tbl h lc i 0 = [] /\
  n_tbl h lc i (SUC m) = n_b 14 (h + i) (lc i) :: n_tbl h lc (i + 1) m
End

Theorem tbl_nums[local]:
  !m i. MAP enc (tbl h lc i m) = MAP n2w (n_tbl h lc i m)
Proof
  Induct >> simp [tbl_def, n_tbl_def, br_nums]
QED

(* ---- The function ---- *)

Definition arm32_nums_def:
  arm32_nums cov p =
    if fits cov p then
      shared_nums ++ n_dispatch p.code_len ++ n_tbl 62 (loc cov p) 0 p.code_len ++
      FLAT (GENLIST (\i. n_block (loc cov p) cov p (loc cov p i) i) p.code_len)
    else shared_nums ++ [n_b 14 53 12]
End

Theorem arm32_nums_thm:
  arm32_words cov p = MAP n2w (arm32_nums cov p)
Proof
  rw [arm32_words_def, arm32_nums_def, MAP_APPEND, shared_nums_thm, dispatch_nums, tbl_nums, goto_nums, MAP_FLAT, MAP_GENLIST] >>
  AP_TERM_TAC >> irule GENLIST_CONG >> simp [blk_words_def, block_nums]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("arm32_nums_thm", arm32_nums_thm)];
