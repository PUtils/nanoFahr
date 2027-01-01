(* Backend RV32 (docs/design/translator-rv32.md): NTL's 64-bit integer operations on pairs of 32-bit registers, and one lemma per
   operation, against rv32Spec.

   A VM value v lives in a pair (l, h): l holds its low 32 bits and h its high 32. Two pairs are the same pair or share no register,
   so the only aliasing an operation meets is a destination equal to a source, and each sequence reads a source before it writes the
   half that could alias it. The scratch registers are ra, t0, t1 and t2 (x1, x5, x6, x7); no pair uses them or x0.

   Each lemma: the code, run from a state whose source pairs hold a and b, ends with the destination pair holding what alu_eval (or
   ext_eval, or Li's sign extension) gives, every other register but the scratch ones as it was, the memory as it was, and the pc after
   the code. *)
Theory rv32Ops
Ancestors
  machine rv32Spec
Libs
  wordsLib blastLib

(* ---- Straight-line code ---- *)

Definition code_at_def:
  code_at m a [] = T /\
  code_at m a (i :: is) = (word_at m a (rv32_enc i) /\ code_at m (a + 4w) is)
End

Definition rv32_seq_def:
  rv32_seq [] t = SOME t /\
  rv32_seq (i :: is) t = case rv32_exec i t of NONE => NONE | SOME t' => rv32_seq is t'
End

(* An instruction that goes on to the next and writes no memory. *)
Definition plain_def:
  plain (Op _ _ _ _) = T /\ plain (OpImm _ _ _ _) = T /\ plain (Shift _ _ _ _) = T /\ plain (Lui _ _) = T /\
  plain (Auipc _ _) = T /\ plain (Load _ _ _ _) = T /\
  plain (Jal _ _) = F /\ plain (Jalr _ _ _) = F /\ plain (Branch _ _ _ _) = F /\ plain (Store _ _ _ _) = F
End

Theorem exec_plain:
  plain i /\ rv32_exec i t = SOME t' ==> t'.pc = t.pc + 4w /\ t'.mem = t.mem
Proof
  Cases_on `i` >> rw [plain_def, rv32_exec_def, wx_def] >> gvs [wx_def]
QED

Theorem seq_run:
  !is t t'.
    EVERY plain is /\ code_at t.mem t.pc is /\ rv32_seq is t = SOME t' ==>
    NRC rv32_step (LENGTH is) t t' /\ t'.pc = t.pc + n2w (4 * LENGTH is) /\ t'.mem = t.mem
Proof
  Induct >- simp [rv32_seq_def] >>
  rpt gen_tac >> simp [rv32_seq_def, code_at_def] >> strip_tac >>
  Cases_on `rv32_exec h t` >> fs [] >>
  drule_all exec_plain >> strip_tac >>
  first_x_assum (qspecl_then [`x`, `t'`] mp_tac) >> impl_tac >- gvs [] >> strip_tac >>
  rpt conj_tac
  >- (simp [arithmeticTheory.NRC] >> qexists_tac `x` >> simp [rv32_step_def] >> metis_tac [])
  >- (simp [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w] >> simp [])
  >> simp []
QED

Theorem rv32_seq_append:
  !xs t. rv32_seq (xs ++ ys) t = case rv32_seq xs t of NONE => NONE | SOME t' => rv32_seq ys t'
Proof
  Induct >> rw [rv32_seq_def] >> Cases_on `rv32_exec h t` >> simp []
QED

(* ---- Pairs ---- *)

Definition scratch_def:
  scratch (r : word5) <=> r = 1w \/ r = 5w \/ r = 6w \/ r = 7w
End

Definition holds_def:
  holds t (l, h) (v : word64) <=> rx t l = (31 >< 0) v /\ rx t h = (63 >< 32) v
End

Definition pr_ok_def:
  pr_ok ((l : word5), (h : word5)) <=>
    l <> 0w /\ h <> 0w /\ l <> h /\ l <> 1w /\ l <> 5w /\ l <> 6w /\ l <> 7w /\ h <> 1w /\ h <> 5w /\ h <> 6w /\ h <> 7w
End

Definition apart_def:
  apart ((l1 : word5), (h1 : word5)) (l2, h2) <=>
    (l1 = l2 /\ h1 = h2) \/ (l1 <> l2 /\ l1 <> h2 /\ h1 <> l2 /\ h1 <> h2)
End

(* What a lemma leaves alone. *)
Definition kept_def:
  kept t t' (l, h) <=> t'.mem = t.mem /\ !r. r <> l /\ r <> h /\ ~scratch r ==> rx t' r = rx t r
End

(* The scratch registers by name. *)
Overload S1 = ``1w : word5``
Overload S2 = ``5w : word5``
Overload S3 = ``6w : word5``
Overload S4 = ``7w : word5``

Definition mv_def:
  mv d s = OpImm ADDI d s 0w
End

(* ---- The sequences ---- *)

Definition add_code_def:
  add_code (dl, dh) (al, ah) (bl, bh) =
    [Op ADD S2 al bl; Op SLTU S1 S2 bl; Op ADD dh ah bh; Op ADD dh dh S1; mv dl S2]
End

Definition sub_code_def:
  sub_code (dl, dh) (al, ah) (bl, bh) = [Op SLTU S1 al bl; Op SUB dl al bl; Op SUB dh ah bh; Op SUB dh dh S1]
End

Definition logic_code_def:
  logic_code f (dl, dh) (al, ah) (bl, bh) = [Op f dl al bl; Op f dh ah bh]
End

Definition mul_code_def:
  mul_code (dl, dh) (al, ah) (bl, bh) =
    [Op MUL S1 al bh; Op MUL S2 ah bl; Op ADD S1 S1 S2; Op MULHU S2 al bl; Op ADD S1 S1 S2; Op MUL dl al bl; mv dh S1]
End

(* The high 64 bits of the product. Column 1 (bits 32 to 63): the high word of al * bl and the low words of al * bh and ah * bl,
   summed in S1 for its carries, which S3 counts. Column 2: the high words of al * bh and ah * bl, the low word of ah * bh and
   those carries, in S1, with its own carries in S3. Column 3: the high word of ah * bh and column 2's carries. *)
Definition mulhu_code_def:
  mulhu_code (dl, dh) (al, ah) (bl, bh) =
    [Op MULHU S1 al bl; Op MUL S2 al bh; Op ADD S1 S1 S2; Op SLTU S3 S1 S2;
     Op MUL S2 ah bl; Op ADD S1 S1 S2; Op SLTU S2 S1 S2; Op ADD S3 S3 S2;
     Op MULHU S1 al bh; Op ADD S1 S1 S3; Op SLTU S3 S1 S3;
     Op MULHU S2 ah bl; Op ADD S1 S1 S2; Op SLTU S2 S1 S2; Op ADD S3 S3 S2;
     Op MUL S2 ah bh; Op ADD S1 S1 S2; Op SLTU S2 S1 S2; Op ADD S3 S3 S2;
     Op MULHU S2 ah bh; Op ADD S3 S3 S2; mv dl S1; mv dh S3]
End

(* S4 := all ones when bit 5 of the shift is set, else 0. *)
Definition mask5_code_def:
  mask5_code bl = [Shift SLLI S4 bl 26w; Shift SRAI S4 S4 31w]
End

(* x := m ? y : x is x ?? ((x ?? y) && m), through S3. *)
Definition shl_code_def:
  shl_code (dl, dh) (al, ah) (bl, bh : word5) =
    [Op SLL S1 al bl; Op SLL S2 ah bl; Shift SRLI S3 al 1w; OpImm XORI S4 bl 0xFFFw; Op SRL S3 S3 S4; Op OR S2 S2 S3] ++
    mask5_code bl ++
    [Op XOR S3 S2 S1; Op AND S3 S3 S4; Op XOR dh S2 S3; Op AND S3 S1 S4; Op XOR dl S1 S3]
End

Definition shr_code_def:
  shr_code (dl, dh) (al, ah) (bl, bh : word5) =
    [Op SRL S1 ah bl; Op SRL S2 al bl; Shift SLLI S3 ah 1w; OpImm XORI S4 bl 0xFFFw; Op SLL S3 S3 S4; Op OR S2 S2 S3] ++
    mask5_code bl ++
    [Op XOR S3 S2 S1; Op AND S3 S3 S4; Op XOR dl S2 S3; Op AND S3 S1 S4; Op XOR dh S1 S3]
End

Definition sra_code_def:
  sra_code (dl, dh) (al, ah) (bl, bh : word5) =
    [Op SRA S1 ah bl; Op SRL S2 al bl; Shift SLLI S3 ah 1w; OpImm XORI S4 bl 0xFFFw; Op SLL S3 S3 S4; Op OR S2 S2 S3] ++
    mask5_code bl ++
    [Op XOR S3 S2 S1; Op AND S3 S3 S4; Op XOR dl S2 S3;
     Shift SRAI S3 ah 31w; Op XOR S3 S3 S1; Op AND S3 S3 S4; Op XOR dh S1 S3]
End

Definition cmp_code_def:
  cmp_code f (dl, dh) (al, ah) (bl, bh) =
    [Op f S1 ah bh; Op SLTU S2 al bl; Op XOR S3 ah bh; OpImm SLTIU S3 S3 1w; Op AND S2 S2 S3; Op OR dl S1 S2; mv dh 0w]
End

Definition eq_code_def:
  eq_code (dl, dh) (al, ah) (bl, bh) =
    [Op XOR S1 ah bh; Op XOR S2 al bl; Op OR S1 S1 S2; OpImm SLTIU dl S1 1w; mv dh 0w]
End

Definition mov_code_def:
  mov_code (dl, dh) (bl, bh) = [mv dl bl; mv dh bh]
End

Definition ext_code_def:
  ext_code Sext8 (dl, dh) (bl, bh : word5) = [Shift SLLI dl bl 24w; Shift SRAI dl dl 24w; Shift SRAI dh dl 31w] /\
  ext_code Sext16 (dl, dh) (bl, bh) = [Shift SLLI dl bl 16w; Shift SRAI dl dl 16w; Shift SRAI dh dl 31w] /\
  ext_code Sext32 (dl, dh) (bl, bh) = [mv dl bl; Shift SRAI dh dl 31w] /\
  ext_code Zext32 (dl, dh) (bl, bh) = [mv dl bl; mv dh 0w]
End

(* lui then addi: the addi's immediate is sign-extended, so the upper part makes up for it. *)
Definition li_code_def:
  li_code (dl, dh) (imm : word32) =
    [Lui dl ((31 >< 12) (imm - sw2sw ((11 >< 0) imm : word12))); OpImm ADDI dl dl ((11 >< 0) imm); Shift SRAI dh dl 31w]
End

(* ---- The 64-bit facts each sequence rests on ---- *)

Theorem shamt_and[local]:
  !b : word32. shamt b = w2n (b && 31w)
Proof
  gen_tac >>
  `b && 31w = n2w (w2n b MOD 32) : word32`
    by (`b && 31w = n2w (w2n b) && n2w (2 ** 5 - 1) : word32` by simp [] >> pop_assum SUBST1_TAC >>
        rewrite_tac [wordsTheory.WORD_AND_EXP_SUB1] >> simp []) >>
  `w2n b MOD 32 < 32` by simp [] >>
  asm_rewrite_tac [shamt_def, wordsTheory.w2n_n2w] >> simp []
QED

Theorem mod64_and[local]:
  !b : word64. w2n b MOD 64 = w2n (b && 63w)
Proof
  gen_tac >>
  `b && 63w = n2w (w2n b MOD 64) : word64`
    by (`b && 63w = n2w (w2n b) && n2w (2 ** 6 - 1) : word64` by simp [] >> pop_assum SUBST1_TAC >>
        rewrite_tac [wordsTheory.WORD_AND_EXP_SUB1] >> simp []) >>
  `w2n b MOD 64 < 64` by simp [] >>
  asm_rewrite_tac [shamt_def, wordsTheory.w2n_n2w] >> simp []
QED

Theorem sh5[local]:
  !w : word5. w2n w = w2n (w2w w : word32)
Proof
  simp [wordsTheory.w2n_w2w]
QED

val bv_rw = [shamt_and, mod64_and, GSYM wordsTheory.word_lsl_bv_def, GSYM wordsTheory.word_lsr_bv_def,
             GSYM wordsTheory.word_asr_bv_def];

(* ---- Multiplication, through the naturals ---- *)

Theorem lo_n2w[local]:
  !n. (31 >< 0) (n2w n : word64) : word32 = n2w n
Proof
  rw [wordsTheory.word_extract_n2w, bitTheory.BITS_THM, wordsTheory.n2w_11]
QED

Theorem hi_n2w[local]:
  !n. (63 >< 32) (n2w n : word64) : word32 = n2w (n DIV 2 ** 32)
Proof
  rw [wordsTheory.word_extract_n2w, bitTheory.BITS_THM, wordsTheory.n2w_11]
QED

Theorem half_split:
  !a : word64. w2n a = w2n ((63 >< 32) a : word32) * 2 ** 32 + w2n ((31 >< 0) a : word32)
Proof
  Cases >> rewrite_tac [lo_n2w, hi_n2w, wordsTheory.w2n_n2w] >> fs [] >>
  `n DIV 4294967296 < 4294967296` by fs [arithmeticTheory.DIV_LT_X] >>
  asm_simp_tac std_ss [arithmeticTheory.LESS_MOD] >>
  qspec_then `n` strip_assume_tac (MATCH_MP arithmeticTheory.DIVISION (DECIDE ``0 < 4294967296n``)) >> decide_tac
QED

Theorem poly[local]:
  !h1 l1 h2 l2 k : num. (h1 * k + l1) * (h2 * k + l2) = (h1 * h2 * k + l1 * h2 + h1 * l2) * k + l1 * l2
Proof
  rpt gen_tac >> rewrite_tac [arithmeticTheory.LEFT_ADD_DISTRIB, arithmeticTheory.RIGHT_ADD_DISTRIB] >>
  simp_tac bool_ss [AC arithmeticTheory.MULT_ASSOC arithmeticTheory.MULT_COMM] >>
  simp_tac bool_ss [AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM]
QED

Theorem two32[local]:
  n2w (2 ** 32) = 0w : word32
Proof
  EVAL_TAC
QED

(* The carry out of a 32-bit sum, through the naturals: the bit-blaster does not finish on a 64-bit sum against its halves. *)
Theorem carry32[local]:
  !x y : word32. n2w ((w2n x + w2n y) DIV 2 ** 32) : word32 = if x + y <+ y then 1w else 0w
Proof
  Cases >> Cases >> fs [wordsTheory.WORD_LO, wordsTheory.word_add_n2w, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  Cases_on `n + n' < 4294967296`
  >- simp [arithmeticTheory.LESS_DIV_EQ_ZERO, arithmeticTheory.LESS_MOD] >>
  `(n + n') DIV 4294967296 = 1` by (irule arithmeticTheory.DIV_UNIQUE >> qexists_tac `n + n' - 4294967296` >> decide_tac) >>
  `(n + n') MOD 4294967296 = n + n' - 4294967296` by (irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `1` >> decide_tac) >>
  `n + n' - 4294967296 < n'` by decide_tac >>
  asm_simp_tac std_ss []
QED

Theorem add_fact[local]:
  !a b : word64.
    (31 >< 0) (a + b) : word32 = (31 >< 0) a + (31 >< 0) b /\
    (63 >< 32) (a + b) : word32 =
      (63 >< 32) a + (63 >< 32) b + (if (31 >< 0) a + (31 >< 0) b <+ ((31 >< 0) b : word32) then 1w else 0w)
Proof
  rpt gen_tac >>
  qabbrev_tac `al = (31 >< 0) a : word32` >> qabbrev_tac `ah = (63 >< 32) a : word32` >>
  qabbrev_tac `bl = (31 >< 0) b : word32` >> qabbrev_tac `bh = (63 >< 32) b : word32` >>
  `w2n a = w2n ah * 2 ** 32 + w2n al /\ w2n b = w2n bh * 2 ** 32 + w2n bl`
    by (unabbrev_all_tac >> rewrite_tac [half_split]) >>
  `w2n a + w2n b = (w2n ah + w2n bh) * 2 ** 32 + (w2n al + w2n bl)`
    by (asm_rewrite_tac [] >> simp [arithmeticTheory.RIGHT_ADD_DISTRIB]) >>
  `a + b = n2w (w2n a + w2n b)` by rewrite_tac [wordsTheory.word_add_def] >>
  pop_assum SUBST1_TAC >> qpat_x_assum `w2n a + w2n b = _` SUBST1_TAC >> rewrite_tac [lo_n2w, hi_n2w] >>
  `(0:num) < 2 ** 32` by simp [] >>
  rewrite_tac [MATCH_MP arithmeticTheory.ADD_DIV_ADD_DIV (ASSUME ``(0:num) < 2 ** 32``)] >>
  rewrite_tac [GSYM wordsTheory.word_add_n2w, GSYM wordsTheory.word_mul_n2w, wordsTheory.n2w_w2n, two32,
               wordsTheory.WORD_MULT_CLAUSES, wordsTheory.WORD_ADD_0, carry32]
QED

Theorem sub_fact[local]:
  !a b : word64.
    (31 >< 0) (a - b) : word32 = (31 >< 0) a - (31 >< 0) b /\
    (63 >< 32) (a - b) : word32 =
      (63 >< 32) a - (63 >< 32) b - (if ((31 >< 0) a : word32) <+ (31 >< 0) b then 1w else 0w)
Proof
  rpt gen_tac >> qspecl_then [`a - b`, `b`] mp_tac add_fact >> rewrite_tac [wordsTheory.WORD_SUB_ADD] >> strip_tac >>
  asm_rewrite_tac [wordsTheory.WORD_ADD_SUB] >> simp []
QED

Theorem mul_fact[local]:
  !a b : word64.
    let al = (31 >< 0) a : word32 ; ah = (63 >< 32) a : word32 ; bl = (31 >< 0) b : word32 ; bh = (63 >< 32) b : word32 in
    (31 >< 0) (a * b) : word32 = al * bl /\
    (63 >< 32) (a * b) : word32 = al * bh + ah * bl + n2w ((w2n al * w2n bl) DIV 2 ** 32)
Proof
  rpt gen_tac >> simp_tac std_ss [LET_THM] >>
  qabbrev_tac `al = (31 >< 0) a : word32` >> qabbrev_tac `ah = (63 >< 32) a : word32` >>
  qabbrev_tac `bl = (31 >< 0) b : word32` >> qabbrev_tac `bh = (63 >< 32) b : word32` >>
  `w2n a = w2n ah * 2 ** 32 + w2n al /\ w2n b = w2n bh * 2 ** 32 + w2n bl`
    by (unabbrev_all_tac >> rewrite_tac [half_split]) >>
  `a * b = n2w (w2n a * w2n b)` by rewrite_tac [wordsTheory.word_mul_def] >>
  pop_assum SUBST1_TAC >> asm_rewrite_tac [lo_n2w, hi_n2w, poly] >>
  `(0:num) < 2 ** 32` by simp [] >>
  rewrite_tac [MATCH_MP arithmeticTheory.ADD_DIV_ADD_DIV (ASSUME ``(0:num) < 2 ** 32``)] >>
  rewrite_tac [GSYM wordsTheory.word_add_n2w, GSYM wordsTheory.word_mul_n2w, wordsTheory.n2w_w2n, two32,
               wordsTheory.WORD_MULT_CLAUSES, wordsTheory.WORD_ADD_0] >>
  simp [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]
QED

Theorem mul_fold[local]:
  !a b : word64.
    (31 >< 0) (a * b) : word32 = (31 >< 0) a * (31 >< 0) b /\
    (63 >< 32) (a * b) : word32 =
      (31 >< 0) a * (63 >< 32) b + (63 >< 32) a * (31 >< 0) b + rop_eval MULHU ((31 >< 0) a) ((31 >< 0) b)
Proof
  rewrite_tac [SIMP_RULE std_ss [LET_THM] mul_fact, rop_eval_def, EVAL ``2n ** 32``]
QED

(* A tactic that prints its goal when it fails. *)
fun show_goal (asl, w) = (print "\n=== FAILED GOAL ===\n"; List.app (fn a => print ("  " ^ term_to_string a ^ "\n")) (rev asl);
  print ("  ----\n  " ^ term_to_string w ^ "\n"));
fun D tac g = tac g handle e => (show_goal g; raise e);

(* mulhu: the high 64 bits of the 128-bit product, from the four 32 x 32 products. The middle column's carries go into the
   high column, and the high column's into the top. *)
Theorem carry_eq[local]:
  !x y : word32. w2n x + w2n y = w2n (x + y) + 2 ** 32 * w2n (if x + y <+ y then 1w else 0w : word32)
Proof
  Cases >> Cases >> fs [wordsTheory.WORD_LO, wordsTheory.word_add_n2w, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  Cases_on `n + n' < 4294967296`
  >- simp [arithmeticTheory.LESS_MOD] >>
  `(n + n') MOD 4294967296 = n + n' - 4294967296` by (irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `1` >> decide_tac) >>
  `n + n' - 4294967296 < n'` by decide_tac >> simp []
QED

Theorem mul_split[local]:
  !a b : word32. w2n a * w2n b = w2n (rop_eval MULHU a b) * 2 ** 32 + w2n (a * b)
Proof
  rpt gen_tac >> simp [rop_eval_def, wordsTheory.word_mul_def, wordsTheory.w2n_n2w] >>
  `w2n a < 4294967296 /\ w2n b < 4294967296` by (rpt conj_tac >> irule (SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt))) >>
  `w2n a * w2n b <= 4294967295 * 4294967295` by (irule arithmeticTheory.LESS_MONO_MULT2 >> simp []) >>
  `w2n a * w2n b < 4294967296 * 4294967296` by fs [] >>
  `w2n a * w2n b DIV 4294967296 < 4294967296` by simp [arithmeticTheory.DIV_LT_X] >>
  simp [arithmeticTheory.LESS_MOD] >>
  metis_tac [arithmeticTheory.DIVISION, DECIDE ``0 < 4294967296n``, arithmeticTheory.MULT_COMM]
QED

Theorem b2w_add[local]:
  !p q. w2n ((if p then 1w else 0w) + (if q then 1w else 0w) : word32) =
        w2n (if p then 1w else 0w : word32) + w2n (if q then 1w else 0w : word32)
Proof
  Cases >> Cases >> EVAL_TAC
QED

(* The column sums, as linear facts: the products of the carries by 2 ** 32 stand as single terms. *)
Theorem carry2[local]:
  !a b c m1 m2 p1 p2 : num. a + b = m1 + p1 /\ m1 + c = m2 + p2 ==> a + b + c = m2 + (p1 + p2)
Proof
  rpt strip_tac >> decide_tac
QED

Theorem carry3[local]:
  !w1 w2 a b c k0 w3 p1 p2 p3 : num.
    a + k0 = w1 + p1 /\ w1 + b = w2 + p2 /\ w2 + c = w3 + p3 ==> a + b + c + k0 = w3 + (p1 + p2 + p3)
Proof
  rpt strip_tac >> decide_tac
QED

Theorem two64[local]:
  (2 : num) ** 64 = 2 ** 32 * 2 ** 32
Proof
  CONV_TAC numLib.REDUCE_CONV
QED

(* A ring identity: distribute, then put the products and the sums in one order. *)
fun ring_tac g =
  (rewrite_tac [arithmeticTheory.LEFT_ADD_DISTRIB, arithmeticTheory.RIGHT_ADD_DISTRIB] >>
   TRY (simp_tac bool_ss [AC arithmeticTheory.MULT_ASSOC arithmeticTheory.MULT_COMM]) >>
   TRY (simp_tac bool_ss [AC arithmeticTheory.ADD_ASSOC arithmeticTheory.ADD_COMM])) g;

(* The product of two 64-bit numbers by 32-bit columns, given the column sums. *)
Theorem col_ring[local]:
  !q hhh lhh hlh llh hhl lhl hll lll m2 k0 w3 j : num.
    hll + llh + lhl = m2 + q * k0 /\ hlh + hhl + lhh + k0 = w3 + q * j ==>
    ((hhh * q + lhh) * q + (hlh * q + llh) + (hhl * q + lhl)) * q + (hll * q + lll) =
    ((j + hhh) * q + w3) * (q * q) + (m2 * q + lll)
Proof
  rpt strip_tac >>
  `((hhh * q + lhh) * q + (hlh * q + llh) + (hhl * q + lhl)) * q + (hll * q + lll) =
   hhh * q * q * q + (hlh + hhl + lhh) * q * q + (hll + llh + lhl) * q + (lll : num)` by ring_tac >>
  `hhh * q * q * q + (hlh + hhl + lhh) * q * q + (hll + llh + lhl) * q + lll =
   hhh * q * q * q + (hlh + hhl + lhh) * q * q + (m2 + q * k0) * q + (lll : num)`
    by (qpat_x_assum `hll + llh + lhl = _` (fn th => rewrite_tac [th])) >>
  `hhh * q * q * q + (hlh + hhl + lhh) * q * q + (m2 + q * k0) * q + lll =
   hhh * q * q * q + (hlh + hhl + lhh + k0) * q * q + m2 * q + (lll : num)` by ring_tac >>
  `hhh * q * q * q + (hlh + hhl + lhh + k0) * q * q + m2 * q + lll =
   hhh * q * q * q + (w3 + q * j) * q * q + m2 * q + (lll : num)`
    by (qpat_x_assum `hlh + hhl + lhh + k0 = _` (fn th => rewrite_tac [th])) >>
  `hhh * q * q * q + (w3 + q * j) * q * q + m2 * q + lll =
   ((j + hhh) * q + w3) * (q * q) + (m2 * q + (lll : num))` by ring_tac >>
  pop_assum (fn e5 => pop_assum (fn e4 => pop_assum (fn e3 => pop_assum (fn e2 => pop_assum (fn e1 =>
    ACCEPT_TAC (TRANS e1 (TRANS e2 (TRANS e3 (TRANS e4 e5)))))))))
QED

Theorem mulhu_fact[local]:
  !a b : word64.
    let al = (31 >< 0) a : word32 ; ah = (63 >< 32) a : word32 ; bl = (31 >< 0) b : word32 ; bh = (63 >< 32) b : word32 ;
        m1 = rop_eval MULHU al bl + al * bh ; c1 = (if m1 <+ al * bh then 1w else 0w : word32) ;
        m2 = m1 + ah * bl ; c2 = (if m2 <+ ah * bl then 1w else 0w : word32) ; k0 = c1 + c2 ;
        w1 = rop_eval MULHU al bh + k0 ; k1 = (if w1 <+ k0 then 1w else 0w : word32) ;
        w2 = w1 + rop_eval MULHU ah bl ; k2 = (if w2 <+ rop_eval MULHU ah bl then 1w else 0w : word32) ;
        w3 = w2 + ah * bh ; k3 = (if w3 <+ ah * bh then 1w else 0w : word32) in
    (31 >< 0) (alu_eval Mulhu a b) : word32 = w3 /\
    (63 >< 32) (alu_eval Mulhu a b) : word32 = k1 + k2 + k3 + rop_eval MULHU ah bh
Proof
  rpt gen_tac >> D (simp_tac bool_ss [LET_THM, alu_eval_def]) >>
  qabbrev_tac `al = (31 >< 0) a : word32` >> qabbrev_tac `ah = (63 >< 32) a : word32` >>
  qabbrev_tac `bl = (31 >< 0) b : word32` >> qabbrev_tac `bh = (63 >< 32) b : word32` >>
  `w2n a = w2n ah * 2 ** 32 + w2n al /\ w2n b = w2n bh * 2 ** 32 + w2n bl`
    by D (unabbrev_all_tac >> rewrite_tac [half_split]) >>
  qabbrev_tac `m1 = rop_eval MULHU al bl + al * bh` >> qabbrev_tac `c1 = (if m1 <+ al * bh then 1w else 0w : word32)` >>
  qabbrev_tac `m2 = m1 + ah * bl` >> qabbrev_tac `c2 = (if m2 <+ ah * bl then 1w else 0w : word32)` >>
  qabbrev_tac `k0 = c1 + c2` >>
  qabbrev_tac `w1 = rop_eval MULHU al bh + k0` >> qabbrev_tac `k1 = (if w1 <+ k0 then 1w else 0w : word32)` >>
  qabbrev_tac `w2 = w1 + rop_eval MULHU ah bl` >> qabbrev_tac `k2 = (if w2 <+ rop_eval MULHU ah bl then 1w else 0w : word32)` >>
  qabbrev_tac `w3 = w2 + ah * bh` >> qabbrev_tac `k3 = (if w3 <+ ah * bh then 1w else 0w : word32)` >>
  (* the carries, in the naturals *)
  `w2n (rop_eval MULHU al bl) + w2n (al * bh) = w2n m1 + 2 ** 32 * w2n c1` by D (unabbrev_all_tac >> rewrite_tac [carry_eq]) >>
  `w2n m1 + w2n (ah * bl) = w2n m2 + 2 ** 32 * w2n c2` by D (unabbrev_all_tac >> rewrite_tac [carry_eq]) >>
  `w2n k0 = w2n c1 + w2n c2` by D (unabbrev_all_tac >> rewrite_tac [b2w_add]) >>
  `w2n (rop_eval MULHU al bh) + w2n k0 = w2n w1 + 2 ** 32 * w2n k1` by D (unabbrev_all_tac >> rewrite_tac [carry_eq]) >>
  `w2n w1 + w2n (rop_eval MULHU ah bl) = w2n w2 + 2 ** 32 * w2n k2` by D (unabbrev_all_tac >> rewrite_tac [carry_eq]) >>
  `w2n w2 + w2n (ah * bh) = w2n w3 + 2 ** 32 * w2n k3` by D (unabbrev_all_tac >> rewrite_tac [carry_eq]) >>
  `w2n (al * bl) < 2 ** 32 /\ w2n m2 < 2 ** 32 /\ w2n w3 < 2 ** 32` by
    D (rewrite_tac [EVAL ``2n ** 32``] >> rpt conj_tac >>
       irule (SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt))) >>
  qabbrev_tac `X = w2n k1 + w2n k2 + w2n k3 + w2n (rop_eval MULHU ah bh)` >>
  (* the product, by columns *)
  `w2n a * w2n b = (X * 2 ** 32 + w2n w3) * 2 ** 64 + (w2n m2 * 2 ** 32 + w2n (al * bl))` by
    D (`w2n (rop_eval MULHU al bl) + w2n (al * bh) + w2n (ah * bl) = w2n m2 + 2 ** 32 * w2n k0` by
         D (qpat_x_assum `w2n k0 = _` SUBST1_TAC >> rewrite_tac [arithmeticTheory.LEFT_ADD_DISTRIB] >>
            match_mp_tac carry2 >> qexists_tac `w2n m1` >> conj_tac >> first_assum ACCEPT_TAC) >>
       `w2n (rop_eval MULHU al bh) + w2n (rop_eval MULHU ah bl) + w2n (ah * bh) + w2n k0 =
        w2n w3 + 2 ** 32 * (w2n k1 + w2n k2 + w2n k3)` by
         D (rewrite_tac [arithmeticTheory.LEFT_ADD_DISTRIB] >> match_mp_tac carry3 >>
            qexists_tac `w2n w1` >> qexists_tac `w2n w2` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
       qpat_x_assum `w2n a = _` (fn t1 => qpat_x_assum `w2n b = _` (fn t2 => rewrite_tac [t1, t2])) >>
       rewrite_tac [poly, mul_split, two64] >> qunabbrev_tac `X` >>
       match_mp_tac col_ring >> qexists_tac `w2n k0` >> conj_tac >> first_assum ACCEPT_TAC) >>
  `w2n m2 * 2 ** 32 + w2n (al * bl) < 2 ** 64` by
    D (qpat_x_assum `w2n (al * bl) < _` mp_tac >> qpat_x_assum `w2n m2 < _` mp_tac >> rpt (pop_assum kall_tac) >>
       CONV_TAC numLib.REDUCE_CONV >> decide_tac) >>
  `(w2n a * w2n b) DIV 2 ** 64 = X * 2 ** 32 + w2n w3` by
    D (qpat_x_assum `w2n a * w2n b = _` SUBST1_TAC >> irule arithmeticTheory.DIV_MULT >> first_assum ACCEPT_TAC) >>
  `(X * 2 ** 32 + w2n w3) DIV 2 ** 32 = X` by
    D (irule arithmeticTheory.DIV_MULT >> first_assum ACCEPT_TAC) >>
  D (rewrite_tac [lo_n2w, hi_n2w] >> qpat_x_assum `_ DIV 2 ** 64 = _` SUBST1_TAC >>
     qpat_x_assum `_ DIV 2 ** 32 = _` SUBST1_TAC >> qunabbrev_tac `X` >>
     rewrite_tac [GSYM wordsTheory.word_add_n2w, GSYM wordsTheory.word_mul_n2w, wordsTheory.n2w_w2n, two32,
                  wordsTheory.WORD_MULT_CLAUSES, wordsTheory.WORD_ADD_0, wordsTheory.WORD_ADD_ASSOC])
QED

Theorem logic_fact[local]:
  !a b : word64.
    (31 >< 0) (a && b) : word32 = (31 >< 0) a && (31 >< 0) b /\ (63 >< 32) (a && b) : word32 = (63 >< 32) a && (63 >< 32) b /\
    (31 >< 0) (a || b) : word32 = (31 >< 0) a || (31 >< 0) b /\ (63 >< 32) (a || b) : word32 = (63 >< 32) a || (63 >< 32) b /\
    (31 >< 0) (a ?? b) : word32 = (31 >< 0) a ?? (31 >< 0) b /\ (63 >< 32) (a ?? b) : word32 = (63 >< 32) a ?? (63 >< 32) b
Proof
  BBLAST_TAC
QED

(* The comparisons on the halves, as booleans: the bit-blaster does not see through a word chosen by an if. *)
Theorem cmp_bool[local]:
  !a b : word64.
    (a <+ b <=> ((63 >< 32) a : word32) <+ (63 >< 32) b \/
                ((31 >< 0) a : word32) <+ (31 >< 0) b /\ (63 >< 32) a ?? ((63 >< 32) b : word32) <+ 1w) /\
    (a < b <=> ((63 >< 32) a : word32) < (63 >< 32) b \/
               ((31 >< 0) a : word32) <+ (31 >< 0) b /\ (63 >< 32) a ?? ((63 >< 32) b : word32) <+ 1w) /\
    (a = b <=> ((63 >< 32) a ?? (63 >< 32) b) || ((31 >< 0) a ?? ((31 >< 0) b : word32)) <+ 1w)
Proof
  BBLAST_TAC
QED

Theorem b2w_or[local]:
  !p q r. (if p \/ q /\ r then 1w else 0w : word64) =
          w2w ((if p then 1w else 0w : word32) || ((if q then 1w else 0w) && (if r then 1w else 0w)))
Proof
  Cases >> Cases >> Cases >> EVAL_TAC
QED

Theorem b2w_one[local]:
  !p. (if p then 1w else 0w : word64) = w2w (if p then 1w else 0w : word32)
Proof
  Cases >> EVAL_TAC
QED

Theorem cmp_fact[local]:
  !a b : word64.
    (if a <+ b then 1w else 0w : word64) =
      w2w ((if ((63 >< 32) a : word32) <+ (63 >< 32) b then 1w else 0w : word32) ||
           ((if ((31 >< 0) a : word32) <+ (31 >< 0) b then 1w else 0w) &&
            (if (63 >< 32) a ?? ((63 >< 32) b : word32) <+ 1w then 1w else 0w))) /\
    (if a < b then 1w else 0w : word64) =
      w2w ((if ((63 >< 32) a : word32) < (63 >< 32) b then 1w else 0w : word32) ||
           ((if ((31 >< 0) a : word32) <+ (31 >< 0) b then 1w else 0w) &&
            (if (63 >< 32) a ?? ((63 >< 32) b : word32) <+ 1w then 1w else 0w))) /\
    (if a = b then 1w else 0w : word64) =
      w2w (if ((63 >< 32) a ?? (63 >< 32) b) || ((31 >< 0) a ?? ((31 >< 0) b : word32)) <+ 1w then 1w else 0w : word32)
Proof
  rpt gen_tac >> qspecl_then [`a`, `b`] strip_assume_tac cmp_bool >> asm_rewrite_tac [] >>
  rpt conj_tac >- rewrite_tac [b2w_or] >- rewrite_tac [b2w_or] >> rewrite_tac [b2w_one]
QED

Theorem pair_w2w[local]:
  !x : word32. (31 >< 0) (w2w x : word64) = x /\ (63 >< 32) (w2w x : word64) = 0w : word32
Proof
  BBLAST_TAC
QED

(* The shifts: the halves shifted by b mod 32, the bits crossing over shifted by 1 and then by ~b (31 - b mod 32), and the halves
   chosen by bit 5 of b. *)
Theorem shl_fact[local]:
  !a : word64 b : word32.
    let s = b && 31w ; m = (b << 26) >> 31 ;
        l2 = (31 >< 0) a <<~ s ; h2 = ((63 >< 32) a <<~ s) || ((((31 >< 0) a : word32) >>> 1) >>>~ (~b && 31w)) in
    (31 >< 0) (a <<~ (w2w b && 63w)) : word32 = l2 ?? (l2 && m) /\
    (63 >< 32) (a <<~ (w2w b && 63w)) : word32 = h2 ?? ((h2 ?? l2) && m)
Proof
  simp_tac std_ss [LET_THM] >> BBLAST_TAC
QED

Theorem shr_fact[local]:
  !a : word64 b : word32.
    let s = b && 31w ; m = (b << 26) >> 31 ;
        h2 = (63 >< 32) a >>>~ s ; l2 = ((31 >< 0) a >>>~ s) || ((((63 >< 32) a : word32) << 1) <<~ (~b && 31w)) in
    (31 >< 0) (a >>>~ (w2w b && 63w)) : word32 = l2 ?? ((l2 ?? h2) && m) /\
    (63 >< 32) (a >>>~ (w2w b && 63w)) : word32 = h2 ?? (h2 && m)
Proof
  simp_tac std_ss [LET_THM] >> BBLAST_TAC
QED

Theorem sra_fact[local]:
  !a : word64 b : word32.
    let s = b && 31w ; m = (b << 26) >> 31 ;
        h2 = (63 >< 32) a >>~ s ; l2 = ((31 >< 0) a >>>~ s) || ((((63 >< 32) a : word32) << 1) <<~ (~b && 31w)) in
    (31 >< 0) (a >>~ (w2w b && 63w)) : word32 = l2 ?? ((l2 ?? h2) && m) /\
    (63 >< 32) (a >>~ (w2w b && 63w)) : word32 = h2 ?? ((((63 >< 32) a >> 31) ?? h2) && m)
Proof
  simp_tac std_ss [LET_THM] >> BBLAST_TAC
QED

(* The low 6 bits of a 64-bit value are those of its low half. *)
Theorem low6[local]:
  !b : word64. b && 63w = w2w ((31 >< 0) b : word32) && 63w
Proof
  BBLAST_TAC
QED

(* The simplifier joins a shift by 1 and a shift by a register into one shift by a sum, which the bit-blaster does not take; these
   split it again. *)
Theorem lsr_split[local]:
  !x : word32 w : word32. x >>> (w2n w + 1) = (x >>> 1) >>>~ w
Proof
  simp [wordsTheory.word_lsr_bv_def, wordsTheory.LSR_ADD]
QED

Theorem lsl_split[local]:
  !x : word32 w : word32. x << (w2n w + 1) = (x << 1) <<~ w
Proof
  simp [wordsTheory.word_lsl_bv_def, wordsTheory.LSL_ADD]
QED

(* ---- Running a sequence ---- *)

(* MULHU stays folded: unfolded, the simplifier does not finish on the square of a register. *)
val rop_rw = filter (fn th => not (can (find_term (same_const ``MULHU``)) (concl th))) (BODY_CONJUNCTS rop_eval_def);

val seq_rw = [rv32_seq_def, rv32_exec_def, wx_def, rx_def, rv32_seq_append, mv_def, mask5_code_def] @ rop_rw @ [iop_eval_def,
              shop_eval_def, combinTheory.APPLY_UPDATE_THM, holds_def, kept_def, scratch_def];

(* The pair facts in the form the simplifier uses: registers named, distinct, and apart. *)
fun pairs_tac (g as (asl, _)) =
  (fs [pr_ok_def, apart_def] >> rpt (qpat_x_assum `_ \/ _` strip_assume_tac) >> gvs []) g;

(* The sources' halves as the registers that hold them, so that a fact about the 64-bit value meets the registers the code read. *)
fun op_tac facts =
  rpt strip_tac >> pairs_tac >> fs [holds_def, rx_def] >>
  rpt (qpat_x_assum `t.x _ = _` (assume_tac o SYM)) >>
  simp (seq_rw @ facts) >> rw [] >> gvs [] >> rw [] >> gvs [];

(* The bit-blaster with the cases the simplifier split on: every assumption that does not mention the state, moved into the goal. *)
fun asm_blast g =
  (rpt (first_x_assum (fn th => if free_in ``t : rv32`` (concl th) then NO_TAC else mp_tac th)) >> BBLAST_TAC) g;

(* ---- The lemmas ---- *)

Theorem add_correct:
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (add_code d a b) t = SOME t' /\ holds t' d (alu_eval Add x y) /\ kept t t' d
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >> simp [add_code_def, alu_eval_def, add_fact] >> op_tac [add_fact]
QED

Theorem sub_correct:
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (sub_code d a b) t = SOME t' /\ holds t' d (alu_eval Sub x y) /\ kept t t' d
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >> simp [sub_code_def, alu_eval_def, sub_fact] >> op_tac [sub_fact, SIMP_RULE (srw_ss()) [] sub_fact]
QED

Definition logic_op_def:
  logic_op And = SOME AND /\ logic_op Or = SOME OR /\ logic_op Xor = SOME XOR /\ logic_op _ = NONE
End

Theorem logic_correct:
  logic_op f = SOME g /\
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (logic_code g d a b) t = SOME t' /\ holds t' d (alu_eval f x y) /\ kept t t' d
Proof
  Cases_on `f` >> simp [logic_op_def] >> strip_tac >> gvs [] >>
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >> simp [logic_code_def, alu_eval_def, logic_fact] >> op_tac [logic_fact]
QED

Theorem mul_correct:
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (mul_code d a b) t = SOME t' /\ holds t' d (alu_eval Mul x y) /\ kept t t' d
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >>
  simp [mul_code_def, alu_eval_def, mul_fold] >> op_tac [mul_fold] >>
  simp [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]
QED

Theorem mulhu_correct:
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (mulhu_code d a b) t = SOME t' /\ holds t' d (alu_eval Mulhu x y) /\ kept t t' d
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >>
  simp [mulhu_code_def] >> op_tac [SIMP_RULE std_ss [LET_THM] mulhu_fact] >>
  simp [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]
QED

Theorem cmp_correct:
  (f = Ltu /\ g = SLTU \/ f = Slt /\ g = SLT) /\
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (cmp_code g d a b) t = SOME t' /\ holds t' d (alu_eval f x y) /\ kept t t' d
Proof
  strip_tac >> gvs [] >>
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >>
  simp [cmp_code_def, alu_eval_def, cmp_fact, pair_w2w] >> op_tac [cmp_fact, pair_w2w]
QED

Theorem eq_correct:
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (eq_code d a b) t = SOME t' /\ holds t' d (alu_eval Eq x y) /\ kept t t' d
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >>
  simp [eq_code_def, alu_eval_def, cmp_fact, pair_w2w] >> op_tac [cmp_fact, pair_w2w]
QED

(* sel: the mask, all ones when the condition's pair is not 0, in s4; then each half of the result is e's, with the bits where
   c's differ flipped where the mask is set. d is written only after both its sources' halves of the same side are read, so it
   may be c or e. *)
Definition mask_code_def:
  mask_code (bl, bh : word5) = [Op OR S4 bl bh; Op SLTU S4 0w S4; Op SUB S4 0w S4]
End

Definition sel_code_def:
  sel_code (dl, dh) (cl, ch) (el, eh : word5) =
    [Op XOR S2 cl el; Op AND S2 S2 S4; Op XOR dl S2 el; Op XOR S3 ch eh; Op AND S3 S3 S4; Op XOR dh S3 eh]
End

Theorem mask_correct:
  pr_ok b /\ holds t b x ==>
  ?t'. rv32_seq (mask_code b) t = SOME t' /\ rx t' S4 = (if x <> 0w then 0xFFFFFFFFw else 0w) /\ t'.mem = t.mem /\
       !r. r <> S4 ==> rx t' r = rx t r
Proof
  PairCases_on `b` >> rpt strip_tac >> fs [pr_ok_def] >> fs [holds_def, rx_def] >>
  simp (mask_code_def :: seq_rw) >> rw [] >> gvs [] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem sel_correct:
  pr_ok d /\ pr_ok c /\ pr_ok e /\ apart d c /\ apart d e /\ holds t c y /\ holds t e z /\
  (rx t S4 = 0xFFFFFFFFw \/ rx t S4 = 0w) ==>
  ?t'. rv32_seq (sel_code d c e) t = SOME t' /\ holds t' d (if rx t S4 = 0w then z else y) /\ kept t t' d
Proof
  PairCases_on `c` >> PairCases_on `d` >> PairCases_on `e` >> simp [sel_code_def] >>
  rpt strip_tac >> pairs_tac >> fs [holds_def, rx_def] >>
  rpt (qpat_x_assum `t.x _ = _` (assume_tac o SYM)) >>
  simp seq_rw >> rw [] >> gvs [] >> rw [] >> gvs [] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem shl_correct:
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (shl_code d a b) t = SOME t' /\ holds t' d (alu_eval Shl x y) /\ kept t t' d
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >>
  simp ([shl_code_def, alu_eval_def] @ bv_rw) >> once_rewrite_tac [low6] >>
  simp [SIMP_RULE std_ss [LET_THM] shl_fact] >> op_tac [] >> simp (sh5 :: bv_rw) >> rewrite_tac [lsr_split, lsl_split] >> rpt (qpat_x_assum `(_ >< _) _ = (_ >< _) _` mp_tac) >> BBLAST_TAC
QED

Theorem shr_correct:
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (shr_code d a b) t = SOME t' /\ holds t' d (alu_eval Shr x y) /\ kept t t' d
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >>
  simp ([shr_code_def, alu_eval_def] @ bv_rw) >> once_rewrite_tac [low6] >>
  simp [SIMP_RULE std_ss [LET_THM] shr_fact] >> op_tac [] >> simp (sh5 :: bv_rw) >> rewrite_tac [lsr_split, lsl_split] >> rpt (qpat_x_assum `(_ >< _) _ = (_ >< _) _` mp_tac) >> BBLAST_TAC
QED

Theorem sra_correct:
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (sra_code d a b) t = SOME t' /\ holds t' d (alu_eval Sra x y) /\ kept t t' d
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >>
  simp ([sra_code_def, alu_eval_def] @ bv_rw) >> once_rewrite_tac [low6] >>
  simp [SIMP_RULE std_ss [LET_THM] sra_fact] >> op_tac [] >> simp (sh5 :: bv_rw) >> rewrite_tac [lsr_split, lsl_split] >> rpt (qpat_x_assum `(_ >< _) _ = (_ >< _) _` mp_tac) >> BBLAST_TAC
QED

Theorem mov_correct:
  pr_ok d /\ pr_ok b /\ apart d b /\ holds t b y ==>
  ?t'. rv32_seq (mov_code d b) t = SOME t' /\ holds t' d y /\ kept t t' d
Proof
  PairCases_on `b` >> PairCases_on `d` >> simp [mov_code_def] >> op_tac []
QED

Theorem ext_correct:
  pr_ok d /\ pr_ok b /\ apart d b /\ holds t b y ==>
  ?t'. rv32_seq (ext_code f d b) t = SOME t' /\ holds t' d (ext_eval f y) /\ kept t t' d
Proof
  PairCases_on `b` >> PairCases_on `d` >> Cases_on `f` >> simp [ext_code_def, ext_eval_def] >> op_tac [] >> asm_blast
QED

Theorem li_correct:
  pr_ok d ==>
  ?t'. rv32_seq (li_code d imm) t = SOME t' /\ holds t' d (sw2sw imm) /\ kept t t' d
Proof
  PairCases_on `d` >> simp [li_code_def] >> op_tac [] >> asm_blast
QED

(* A memory access's address: the base pair plus the offset, sign-extended, the offset built in the scratch pair S3, S4. *)
Definition ea_code_def:
  ea_code d b (imm : word32) = li_code (S3, S4) imm ++ add_code d b (S3, S4)
End

Theorem ea_correct:
  pr_ok d /\ pr_ok b /\ apart d b /\ holds t b x ==>
  ?t'. rv32_seq (ea_code d b imm) t = SOME t' /\ holds t' d (x + sw2sw imm) /\ kept t t' d
Proof
  PairCases_on `b` >> PairCases_on `d` >> simp [ea_code_def, li_code_def, add_code_def, add_fact] >> op_tac [add_fact] >> asm_blast
QED

(* Every sequence above is plain, so it runs as steps of the machine. *)
(* ---- fcmp ---- *)

(* A float as a signed key on its halves: when the sign is set, every bit but the sign flipped. The key orders the floats that are
   not NaNs as fcmp does, but for -0 against +0, which the code tests apart. *)
Definition tlt_code_def:
  tlt_code (al, ah : word5) (bl, bh : word5) =
    [Shift SRAI S1 ah 31w; Shift SRLI S1 S1 1w; Op XOR S1 S1 ah; Shift SRAI S2 bh 31w; Shift SRLI S2 S2 1w; Op XOR S2 S2 bh;
     Op SLT S3 S1 S2; Op XOR S1 S1 S2; OpImm SLTIU S1 S1 1w; Shift SRAI S2 ah 31w; Op XOR S2 S2 al; Shift SRAI S4 bh 31w;
     Op XOR S4 S4 bl; Op SLTU S2 S2 S4; Op AND S1 S1 S2; Op OR S3 S3 S1]
End

(* S1 := 1 unless both are zeros of either sign. *)
Definition nz_code_def:
  nz_code (al, ah : word5) (bl, bh : word5) =
    [Shift SLLI S1 ah 1w; Op OR S1 S1 al; Shift SLLI S2 bh 1w; Op OR S1 S1 S2; Op OR S1 S1 bl; Op SLTU S1 0w S1]
End

(* S3 := 0 if either is a NaN: the high half less its sign, plus 1 if the low half is not 0, above 0x7FF00000. *)
Definition nan_code_def:
  nan_code (al, ah : word5) (bl, bh : word5) =
    [Shift SLLI S1 ah 1w; Shift SRLI S1 S1 1w; Op SLTU S2 0w al; Op ADD S1 S1 S2; Lui S2 0x7FF00w; Op SLTU S1 S2 S1;
     OpImm XORI S1 S1 1w; Op AND S3 S3 S1;
     Shift SLLI S1 bh 1w; Shift SRLI S1 S1 1w; Op SLTU S4 0w bl; Op ADD S1 S1 S4; Op SLTU S1 S2 S1;
     OpImm XORI S1 S1 1w; Op AND S3 S3 S1]
End

(* The result is built in S3 and written to d last, so d may be a or b. *)
Definition fcmp_code_def:
  fcmp_code f (dl, dh : word5) (al, ah : word5) (bl, bh : word5) =
    (case f of
     | FLt => tlt_code (al, ah) (bl, bh) ++ nz_code (al, ah) (bl, bh) ++ [Op AND S3 S3 S1]
     | FLe => tlt_code (bl, bh) (al, ah) ++ nz_code (al, ah) (bl, bh) ++ [Op AND S3 S3 S1; OpImm XORI S3 S3 1w]
     | FEq => [Op XOR S1 ah bh; Op XOR S2 al bl; Op OR S1 S1 S2; OpImm SLTIU S3 S1 1w] ++ nz_code (al, ah) (bl, bh) ++
              [OpImm XORI S1 S1 1w; Op OR S3 S3 S1]) ++
    nan_code (al, ah) (bl, bh) ++ [mv dl S3; mv dh 0w]
End

(* fcmp on the halves. *)
Definition fcmp_h_def:
  fcmp_h f (xl : word32) (xh : word32) (yl : word32) (yh : word32) <=>
    let thx = xh ?? ((xh >> 31) >>> 1) ; thy = yh ?? ((yh >> 31) >>> 1) ; tlx = xl ?? (xh >> 31) ; tly = yl ?? (yh >> 31) ;
        nz = (((xh << 1) || xl || (yh << 1) || yl) <> 0w) ;
        mx = (xh << 1) >>> 1 ; my = (yh << 1) >>> 1 ;
        nanx = (0x7FF00000w <+ mx \/ mx = 0x7FF00000w /\ xl <> 0w) ;
        nany = (0x7FF00000w <+ my \/ my = 0x7FF00000w /\ yl <> 0w) in
    ~nanx /\ ~nany /\
    case f of
    | FLt => (thx < thy \/ thx = thy /\ tlx <+ tly) /\ nz
    | FLe => ~((thy < thx \/ thy = thx /\ tly <+ tlx) /\ nz)
    | FEq => (xh ?? yh) || (xl ?? yl) = 0w \/ ~nz
End

Theorem low63_rv[local]:
  w2n (x && ((1w << 63) - 1w) : word64) = w2n x MOD 2 ** 63
Proof
  `(1w << 63) - 1w : word64 = n2w (2 ** 63 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  Cases_on `x` >> simp [wordsTheory.WORD_AND_EXP_SUB1] >> fs [wordsTheory.dimword_64] >>
  `n MOD 9223372036854775808 < 18446744073709551616` by
     (irule arithmeticTheory.LESS_TRANS >> qexists_tac `9223372036854775808` >> simp []) >> simp []
QED

Theorem nan_rv[local]:
  f_is_nan x <=> 2047w << 52 <+ x && ((1w << 63) - 1w : word64)
Proof
  rewrite_tac [f_is_nan_def, f_low63_def, GSYM low63_rv] >>
  `9218868437227405312 = w2n (0x7FF0000000000000w : word64)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  rewrite_tac [GSYM wordsTheory.WORD_LO] >> BBLAST_TAC
QED

Theorem top_bit_rv[local]:
  ((x : word64) >>> 63 <> 0w <=> ~(w2n x < 2 ** 63)) /\ (x >>> 63 = 0w <=> w2n x < 2 ** 63)
Proof
  `(x >>> 63 <> 0w <=> ~(x <+ 0x8000000000000000w)) /\ (x >>> 63 = 0w <=> x <+ 0x8000000000000000w)` by BBLAST_TAC >>
  asm_rewrite_tac [wordsTheory.WORD_LO] >> simp_tac (srw_ss()) []
QED

Theorem f_key_rv[local]:
  integer_word$w2i (if x >>> 63 <> 0w then 0w - (x && ((1w << 63) - 1w)) else x && ((1w << 63) - 1w : word64)) = f_key x
Proof
  rewrite_tac [f_key_def, top_bit_rv, GSYM low63_rv, f_low63_def] >> Cases_on `w2n x < 2 ** 63` >> asm_rewrite_tac []
  >- (rewrite_tac [integer_wordTheory.w2i_def] >> `~word_msb (x && ((1w << 63) - 1w))` by BBLAST_TAC >> asm_rewrite_tac [])
  >> rewrite_tac [wordsTheory.WORD_SUB_LZERO] >> Cases_on `x && ((1w << 63) - 1w) = 0w`
  >- (asm_rewrite_tac [wordsTheory.WORD_NEG_0] >> EVAL_TAC)
  >> rewrite_tac [integer_wordTheory.w2i_def] >> `word_msb (-(x && ((1w << 63) - 1w)))` by (pop_assum mp_tac >> BBLAST_TAC) >>
  asm_rewrite_tac [wordsTheory.WORD_NEG_NEG]
QED

(* fcmp_eval through the keys as signed words, then on the halves, case by case on the signs. *)
Theorem fcmp_fact[local]:
  !f x y : word64.
    (31 >< 0) (fcmp_eval f x y) : word32 =
      (if fcmp_h f ((31 >< 0) x) ((63 >< 32) x) ((31 >< 0) y) ((63 >< 32) y) then 1w else 0w) /\
    (63 >< 32) (fcmp_eval f x y) : word32 = 0w
Proof
  rpt gen_tac >> conj_tac
  >- (rewrite_tac [fcmp_eval_def, nan_rv, GSYM f_key_rv, GSYM integer_wordTheory.WORD_LTi, GSYM integer_wordTheory.WORD_LEi,
                   integer_wordTheory.w2i_11, fcmp_h_def] >>
      Cases_on `f` >> simp_tac (srw_ss()) [LET_THM] >>
      Cases_on `x >>> 63 = 0w` >> Cases_on `y >>> 63 = 0w` >> asm_rewrite_tac [] >> rw [] >>
      rpt (pop_assum mp_tac) >> BBLAST_TAC)
  >> Cases_on `f` >> rw [fcmp_eval_def] >> EVAL_TAC
QED

Theorem b2w_rw[local]:
  (!p q. (if p then 1w else 0w) && (if q then 1w else 0w) = (if p /\ q then 1w else 0w : word32)) /\
  (!p q. (if p then 1w else 0w) || (if q then 1w else 0w) = (if p \/ q then 1w else 0w : word32)) /\
  (!p. (if p then 1w else 0w) ?? 1w = (if ~p then 1w else 0w : word32)) /\
  (!p q. ((if p then 1w else 0w : word32) = if q then 1w else 0w) <=> (p <=> q)) /\
  sw2sw (1w : word12) = 1w : word32 /\ sw2sw (0w : word12) = 0w : word32
Proof
  rpt conj_tac >> rpt Cases >> EVAL_TAC
QED

Theorem fcmp_correct:
  pr_ok d /\ pr_ok a /\ pr_ok b /\ apart d a /\ apart d b /\ apart a b /\ holds t a x /\ holds t b y ==>
  ?t'. rv32_seq (fcmp_code f d a b) t = SOME t' /\ holds t' d (fcmp_eval f x y) /\ kept t t' d
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >> Cases_on `f` >>
  simp [fcmp_code_def, tlt_code_def, nz_code_def, nan_code_def] >>
  rpt strip_tac >> pairs_tac >> fs [holds_def, rx_def] >>
  rpt (qpat_x_assum `t.x _ = _` (assume_tac o SYM)) >> simp (seq_rw @ [fcmp_fact, b2w_rw]) >>
  rw [fcmp_h_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem fcmp_plain:
  EVERY plain (fcmp_code f d a b)
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >> Cases_on `f` >>
  simp [fcmp_code_def, tlt_code_def, nz_code_def, nan_code_def, mv_def, plain_def]
QED

(* ---- ftoi ---- *)

(* f_to_long on the bits: m * 2 ** 11 is the mantissa with its leading 1 at bit 63, and one right shift by 1086 - e gives the magnitude
   for every exponent in range. A NaN's exponent is taken as 0, so it falls in the class that gives 0. d is written only once a has
   been read in full, so d may be a. *)
Definition ftoi_a_def:
  ftoi_a (al, ah : word5) =
    [Shift SLLI S2 ah 1w; Shift SRLI S2 S2 1w; Op SLTU S3 0w al; Op ADD S2 S2 S3; Lui S3 0x7FF00w; Op SLTU S2 S3 S2;
     Shift SRLI S1 ah 20w; Op SUB S2 0w S2; OpImm ANDI S2 S2 0x7FFw; Op XOR S1 S1 S2;
     Shift SLLI S2 ah 11w; Shift SRLI S3 al 21w; Op OR S2 S2 S3; Lui S3 0x80000w; Op OR S2 S2 S3; Shift SLLI S3 al 11w;
     OpImm ANDI S4 S1 0x7FFw; OpImm ADDI S4 S4 0xBC2w; Op SUB S4 0w S4]
End

Definition ftoi_b_def:
  ftoi_b (dl, dh : word5) =
    [Op SRL dh S2 S4; Op SRL dl S3 S4; Shift SLLI S3 S2 1w; OpImm XORI S2 S4 0xFFFw; Op SLL S3 S3 S2; Op OR dl dl S3;
     Shift SLLI S2 S4 26w; Shift SRAI S2 S2 31w;
     Op XOR S3 dl dh; Op AND S3 S3 S2; Op XOR dl dl S3; Op AND S3 dh S2; Op XOR dh dh S3]
End

Definition ftoi_c_def:
  ftoi_c (dl, dh : word5) =
    [Shift SLLI S2 S1 20w; Shift SRAI S2 S2 31w;
     Op XOR dl dl S2; Op XOR dh dh S2; Shift SRLI S3 S2 31w; Op ADD dl dl S3; Op SLTU S3 dl S3; Op ADD dh dh S3;
     OpImm ANDI S3 S1 0x7FFw; OpImm SLTIU S4 S3 1023w; OpImm ADDI S4 S4 0xFFFw; Op AND dl dl S4; Op AND dh dh S4;
     OpImm SLTIU S4 S3 1086w; OpImm ADDI S4 S4 0xFFFw;
     OpImm XORI S1 S2 0xFFFw; Op XOR S3 dl S1; Op AND S3 S3 S4; Op XOR dl dl S3;
     Shift SRLI S1 S1 1w; Shift SLLI S3 S2 31w; Op OR S1 S1 S3;
     Op XOR S3 dh S1; Op AND S3 S3 S4; Op XOR dh dh S3]
End

(* a: the exponent with the sign above it into s1 (a NaN's exponent as 0), the mantissa at the top of s2:s3, the shift into s4.
   b: the 64-bit shift right into d. c: the sign, then 0 below the range and the saturated value above it. *)
Definition ftoi_code_def:
  ftoi_code d b = ftoi_a b ++ ftoi_b d ++ ftoi_c d
End

(* f_to_long with the exponent as a word and the mantissa scaled to the top of the word. *)
Definition ftoi_w_def:
  ftoi_w (x : word64) =
    let e = (x >>> 52) && 0x7FFw ; mag = ((x << 11) || 0x8000000000000000w) >>>~ (1086w - e) in
    if f_is_nan x then 0w
    else if e <+ 1023w then 0w
    else if 1086w <=+ e then (if word_msb x then INT_MINw else INT_MAXw)
    else if word_msb x then -mag else mag
End

Theorem low11_rv[local]:
  !y : word64. w2n (y && 0x7FFw) = w2n y MOD 2 ** 11
Proof
  gen_tac >> `0x7FFw : word64 = n2w (2 ** 11 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  Cases_on `y` >> simp [wordsTheory.WORD_AND_EXP_SUB1] >> fs [wordsTheory.dimword_64] >>
  `n MOD 2048 < 18446744073709551616` by
     (irule arithmeticTheory.LESS_TRANS >> qexists_tac `2048` >> simp []) >> simp []
QED

Theorem low52_rv[local]:
  !y : word64. w2n (y && 0xFFFFFFFFFFFFFw) = w2n y MOD 2 ** 52
Proof
  gen_tac >> `0xFFFFFFFFFFFFFw : word64 = n2w (2 ** 52 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  Cases_on `y` >> simp [wordsTheory.WORD_AND_EXP_SUB1] >> fs [wordsTheory.dimword_64] >>
  `n MOD 4503599627370496 < 18446744073709551616` by
     (irule arithmeticTheory.LESS_TRANS >> qexists_tac `4503599627370496` >> simp []) >> simp []
QED

Theorem v_rv[local]:
  w2n ((x << 11) || 0x8000000000000000w : word64) = (w2n x MOD 2 ** 52 + 2 ** 52) * 2 ** 11
Proof
  `(x << 11) || 0x8000000000000000w = ((x && 0xFFFFFFFFFFFFFw) + 0x10000000000000w) << 11` by BBLAST_TAC >>
  pop_assum SUBST1_TAC >> Cases_on `x` >> rename1 `n < dimword _` >>
  `0xFFFFFFFFFFFFFw : word64 = n2w (2 ** 52 - 1)` by EVAL_TAC >> pop_assum SUBST1_TAC >>
  rewrite_tac [wordsTheory.WORD_AND_EXP_SUB1, wordsTheory.word_add_n2w, wordsTheory.word_lsl_n2w] >>
  `n MOD 2 ** 52 < 2 ** 52` by simp [] >>
  `2048 * (n MOD 4503599627370496 + 4503599627370496) < 18446744073709551616` by
     (`n MOD 4503599627370496 < 4503599627370496` by simp [] >> pop_assum mp_tac >>
      qspec_tac (`n MOD 4503599627370496`, `m`) >> rpt strip_tac >> decide_tac) >>
  fs [wordsTheory.dimword_64, arithmeticTheory.LESS_MOD]
QED

Theorem pos_rv[local]:
  w2n (x : word64) < 2 ** 63 <=> ~word_msb x
Proof
  `word_msb x <=> ~(x <+ 0x8000000000000000w)` by BBLAST_TAC >>
  asm_rewrite_tac [wordsTheory.WORD_LO] >> simp_tac (srw_ss()) []
QED

Theorem sub_rv[local]:
  w2n (e : word64) < 1086 ==> w2n (1086w - e) = 1086 - w2n e
Proof
  strip_tac >> `w2n (1086w : word64) = 1086` by EVAL_TAC >>
  `e <=+ 1086w` by (asm_rewrite_tac [wordsTheory.WORD_LS] >> decide_tac) >> drule wordsTheory.word_sub_w2n >> asm_rewrite_tac []
QED

Theorem div_a[local]:
  !m j. (m * 2 ** 11) DIV 2 ** (j + 11) = m DIV 2 ** j
Proof
  rpt gen_tac >>
  `0 < (2:num) ** 11 /\ 0 < (2:num) ** j` by simp [] >>
  `(2:num) ** (j + 11) = 2 ** 11 * 2 ** j` by (rewrite_tac [arithmeticTheory.EXP_ADD] >> MATCH_ACCEPT_TAC arithmeticTheory.MULT_COMM) >>
  pop_assum SUBST1_TAC >>
  `(m * 2 ** 11) DIV 2 ** 11 = m` by (irule arithmeticTheory.MULT_DIV >> asm_rewrite_tac []) >>
  `(m * 2 ** 11) DIV 2 ** 11 DIV 2 ** j = (m * 2 ** 11) DIV (2 ** 11 * 2 ** j)` by
     (irule arithmeticTheory.DIV_DIV_DIV_MULT >> asm_rewrite_tac []) >>
  metis_tac []
QED

Theorem div_b[local]:
  !m i j. i + j = 11 ==> (m * 2 ** 11) DIV 2 ** j = m * 2 ** i
Proof
  rpt strip_tac >>
  qpat_x_assum `_ = 11` (fn th => rewrite_tac [GSYM th]) >>
  rewrite_tac [arithmeticTheory.EXP_ADD, arithmeticTheory.MULT_ASSOC] >> irule arithmeticTheory.MULT_DIV >> simp []
QED

Theorem i2w_rv[local]:
  i2w (&n) = n2w n : word64 /\ i2w (-&n) = -n2w n : word64
Proof
  rw [integer_wordTheory.i2w_def] >> gvs []
QED

Theorem ftoi_w_thm[local]:
  f_to_long x = ftoi_w x
Proof
  simp_tac bool_ss [f_to_long_def, ftoi_w_def, LET_THM] >>
  Cases_on `f_is_nan x` >> asm_rewrite_tac [] >>
  qabbrev_tac `e = (x >>> 52) && 0x7FFw : word64` >>
  `(w2n x DIV 2 ** 52) MOD 2 ** 11 = w2n e` by simp [Abbr `e`, low11_rv, wordsTheory.w2n_lsr] >>
  pop_assum (fn th => rewrite_tac [th]) >>
  rewrite_tac [pos_rv, wordsTheory.WORD_LO, wordsTheory.WORD_LS] >>
  `w2n (1023w : word64) = 1023 /\ w2n (1086w : word64) = 1086` by EVAL_TAC >> asm_rewrite_tac [] >>
  Cases_on `w2n e < 1023` >> asm_rewrite_tac [] >>
  Cases_on `1086 <= w2n e` >> asm_rewrite_tac [] >- (Cases_on `word_msb x` >> asm_rewrite_tac []) >>
  `w2n e < 1086` by decide_tac >>
  `w2n (((x << 11) || 0x8000000000000000w) >>>~ (1086w - e)) =
     ((w2n x MOD 2 ** 52 + 2 ** 52) * 2 ** 11) DIV 2 ** (1086 - w2n e)` by
     (rewrite_tac [wordsTheory.word_lsr_bv_def, wordsTheory.w2n_lsr, v_rv] >> simp [sub_rv]) >>
  qabbrev_tac `mag = ((x << 11) || 0x8000000000000000w) >>>~ (1086w - e)` >>
  `mag = n2w (((w2n x MOD 2 ** 52 + 2 ** 52) * 2 ** 11) DIV 2 ** (1086 - w2n e))` by metis_tac [wordsTheory.n2w_w2n] >>
  pop_assum SUBST1_TAC >> rewrite_tac [i2w_rv] >>
  Cases_on `w2n e < 1075` >> asm_rewrite_tac []
  >- (`1086 - w2n e = (1075 - w2n e) + 11` by decide_tac >> asm_rewrite_tac [div_a] >>
      Cases_on `word_msb x` >> asm_rewrite_tac [])
  >> qspecl_then [`w2n x MOD 2 ** 52 + 2 ** 52`, `w2n e - 1075`, `1086 - w2n e`] mp_tac div_b >>
  impl_tac >- decide_tac >> disch_then (fn th => rewrite_tac [th]) >>
  Cases_on `word_msb x` >> asm_rewrite_tac []
QED

(* The values the three parts leave. *)
Definition ftoi_s1_def:
  ftoi_s1 (xl : word32) (xh : word32) =
    (xh >>> 20) ?? ((0w - (if 0x7FF00000w <+ ((xh << 1) >>> 1) + (if 0w <+ xl then 1w else 0w) then 1w else 0w)) && 0x7FFw)
End

Definition ftoi_vh_def:
  ftoi_vh (xl : word32) (xh : word32) = ((xh << 11) || (xl >>> 21)) || 0x80000000w
End

Definition ftoi_s4_def:
  ftoi_s4 (ex : word32) = 0w - (ex + 0xFFFFFBC2w)
End

Definition ftoi_fin_def:
  ftoi_fin (s1 : word32) (r : word64) =
    if 1086w <=+ (s1 && 0x7FFw) then (if word_bit 11 s1 then INT_MINw else INT_MAXw)
    else if (s1 && 0x7FFw) <+ 1023w then 0w
    else if word_bit 11 s1 then -r else r
End

Theorem cat_halves[local]:
  (!(x : word32) (y : word32). (31 >< 0) ((x @@ y) : word64) : word32 = y) /\ (!(x : word32) (y : word32). (63 >< 32) ((x @@ y) : word64) : word32 = x) /\
  (!w : word64. ((63 >< 32) w : word32) @@ ((31 >< 0) w : word32) = w)
Proof
  rpt conj_tac >> rpt gen_tac >> BBLAST_TAC
QED

Theorem ftoi_a_run[local]:
  al <> 0w /\ ah <> 0w /\ ~scratch al /\ ~scratch ah ==>
  ?t'. rv32_seq (ftoi_a (al, ah)) t = SOME t' /\ t'.mem = t.mem /\ (!r. ~scratch r ==> rx t' r = rx t r) /\
       rx t' S1 = ftoi_s1 (rx t al) (rx t ah) /\ rx t' S2 = ftoi_vh (rx t al) (rx t ah) /\ rx t' S3 = rx t al << 11 /\
       rx t' S4 = ftoi_s4 (ftoi_s1 (rx t al) (rx t ah) && 0x7FFw)
Proof
  rw [scratch_def] >> simp (seq_rw @ [ftoi_a_def]) >>
  simp [ftoi_s1_def, ftoi_vh_def, ftoi_s4_def] >> rpt conj_tac >> BBLAST_TAC
QED

Theorem ftoi_b_run[local]:
  dl <> 0w /\ dh <> 0w /\ dl <> dh /\ ~scratch dl /\ ~scratch dh ==>
  ?t'. rv32_seq (ftoi_b (dl, dh)) t = SOME t' /\ t'.mem = t.mem /\ (!r. r <> dl /\ r <> dh /\ ~scratch r ==> rx t' r = rx t r) /\
       rx t' S1 = rx t S1 /\
       rx t' dl = (31 >< 0) (((rx t S2 @@ rx t S3) : word64) >>>~ (w2w (rx t S4) && 63w)) /\
       rx t' dh = (63 >< 32) (((rx t S2 @@ rx t S3) : word64) >>>~ (w2w (rx t S4) && 63w))
Proof
  rewrite_tac [SIMP_RULE std_ss [LET_THM] shr_fact] >> rewrite_tac [cat_halves] >>
  rw [scratch_def] >> simp (seq_rw @ [ftoi_b_def]) >>
  simp (sh5 :: bv_rw) >> rewrite_tac [lsr_split, lsl_split] >> BBLAST_TAC
QED

Theorem ftoi_c_run[local]:
  dl <> 0w /\ dh <> 0w /\ dl <> dh /\ ~scratch dl /\ ~scratch dh ==>
  ?t'. rv32_seq (ftoi_c (dl, dh)) t = SOME t' /\ t'.mem = t.mem /\ (!r. r <> dl /\ r <> dh /\ ~scratch r ==> rx t' r = rx t r) /\
       rx t' dl = (31 >< 0) (ftoi_fin (rx t S1) (rx t dh @@ rx t dl)) /\ rx t' dh = (63 >< 32) (ftoi_fin (rx t S1) (rx t dh @@ rx t dl))
Proof
  rw [scratch_def] >> simp (seq_rw @ [ftoi_c_def]) >>
  rewrite_tac [ftoi_fin_def, EVAL ``INT_MINw : word64``, EVAL ``INT_MAXw : word64``] >>
  rpt conj_tac >> TRY (rw [combinTheory.UPDATE_APPLY] >> NO_TAC) >> rpt IF_CASES_TAC >>
  qabbrev_tac `s1 = t.x 1w` >> qabbrev_tac `l = t.x dl` >> qabbrev_tac `h = t.x dh` >>
  rpt (qpat_x_assum `Abbrev _` kall_tac) >> rpt (qpat_x_assum `_ <> (_ : word5)` kall_tac) >>
  rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

(* ftoi_w in the values the parts leave. *)
Theorem ftoi_w_fin[local]:
  ftoi_w y =
  ftoi_fin (ftoi_s1 ((31 >< 0) y) ((63 >< 32) y))
    (((ftoi_vh ((31 >< 0) y) ((63 >< 32) y) @@ (((31 >< 0) y : word32) << 11)) : word64) >>>~
     (w2w (ftoi_s4 (ftoi_s1 ((31 >< 0) y) ((63 >< 32) y) && 0x7FFw)) && 63w))
Proof
  simp_tac bool_ss [ftoi_w_def, ftoi_fin_def, LET_THM] >>
  qabbrev_tac `e = (y >>> 52) && 0x7FFw : word64` >>
  `ftoi_s1 ((31 >< 0) y) ((63 >< 32) y) && 0x7FFw = if f_is_nan y then 0w else w2w e` by
     (rewrite_tac [ftoi_s1_def, nan_rv] >> qunabbrev_tac `e` >>
      Cases_on `0w <+ ((31 >< 0) y : word32)` >> asm_rewrite_tac [] >>
      rpt IF_CASES_TAC >> rpt (pop_assum mp_tac) >> BBLAST_TAC) >>
  `word_bit 11 (ftoi_s1 ((31 >< 0) y) ((63 >< 32) y)) <=> word_msb y` by (rewrite_tac [ftoi_s1_def] >> BBLAST_TAC) >>
  `ftoi_vh ((31 >< 0) y) ((63 >< 32) y) @@ (((31 >< 0) y : word32) << 11) = (y << 11) || 0x8000000000000000w : word64` by
     (rewrite_tac [ftoi_vh_def] >> BBLAST_TAC) >>
  `e <+ 2048w` by (qunabbrev_tac `e` >> BBLAST_TAC) >>
  asm_rewrite_tac [] >>
  Cases_on `f_is_nan y` >> asm_rewrite_tac []
  >- rewrite_tac [EVAL ``1086w <=+ (0w : word32)``, EVAL ``(0w : word32) <+ 1023w``] >>
  `(1086w <=+ (w2w e : word32) <=> 1086w <=+ e) /\ ((w2w e : word32) <+ 1023w <=> e <+ 1023w)` by
     (qpat_x_assum `e <+ 2048w` mp_tac >> BBLAST_TAC) >>
  asm_rewrite_tac [] >>
  Cases_on `e <+ 1023w` >> asm_rewrite_tac []
  >- (`~(1086w <=+ e)` by (qpat_x_assum `e <+ 1023w` mp_tac >> BBLAST_TAC) >> asm_rewrite_tac []) >>
  Cases_on `1086w <=+ e` >> asm_rewrite_tac [] >>
  `w2w (ftoi_s4 (w2w e)) && 63w = 1086w - e : word64` by
     (rewrite_tac [ftoi_s4_def] >> qpat_x_assum `e <+ 2048w` mp_tac >> qpat_x_assum `~(e <+ _)` mp_tac >>
      qpat_x_assum `~(_ <=+ e)` mp_tac >> BBLAST_TAC) >>
  asm_rewrite_tac []
QED

Theorem ftoi_correct:
  pr_ok d /\ pr_ok b /\ apart d b /\ holds t b y ==>
  ?t'. rv32_seq (ftoi_code d b) t = SOME t' /\ holds t' d (f_to_long y) /\ kept t t' d
Proof
  PairCases_on `b` >> PairCases_on `d` >> rewrite_tac [pr_ok_def, holds_def] >> strip_tac >>
  mp_tac (Q.INST [`al` |-> `b0`, `ah` |-> `b1`] ftoi_a_run) >> impl_tac >- asm_rewrite_tac [scratch_def] >>
  disch_then (qx_choose_then `t1` strip_assume_tac) >>
  mp_tac (Q.INST [`dl` |-> `d0`, `dh` |-> `d1`, `t` |-> `t1`] ftoi_b_run) >> impl_tac >- asm_rewrite_tac [scratch_def] >>
  disch_then (qx_choose_then `t2` strip_assume_tac) >>
  mp_tac (Q.INST [`dl` |-> `d0`, `dh` |-> `d1`, `t` |-> `t2`] ftoi_c_run) >> impl_tac >- asm_rewrite_tac [scratch_def] >>
  disch_then (qx_choose_then `t3` strip_assume_tac) >>
  qexists_tac `t3` >>
  `rv32_seq (ftoi_code (d0, d1) (b0, b1)) t = SOME t3` by asm_simp_tac (srw_ss()) [ftoi_code_def, rv32_seq_append] >>
  asm_rewrite_tac [holds_def, kept_def, cat_halves, ftoi_w_thm, ftoi_w_fin] >> rpt strip_tac >> metis_tac []
QED

Theorem ftoi_plain:
  EVERY plain (ftoi_code d b)
Proof
  PairCases_on `b` >> PairCases_on `d` >> simp [ftoi_code_def, ftoi_a_def, ftoi_b_def, ftoi_c_def, plain_def]
QED

Theorem codes_plain:
  EVERY plain (add_code d a b) /\ EVERY plain (sub_code d a b) /\ EVERY plain (logic_code g d a b) /\
  EVERY plain (mul_code d a b) /\ EVERY plain (mulhu_code d a b) /\ EVERY plain (cmp_code g d a b) /\ EVERY plain (eq_code d a b) /\
  EVERY plain (shl_code d a b) /\ EVERY plain (shr_code d a b) /\ EVERY plain (sra_code d a b) /\
  EVERY plain (mov_code d b) /\ EVERY plain (ext_code f d b) /\ EVERY plain (li_code d imm) /\ EVERY plain (ea_code d b imm)
Proof
  PairCases_on `a` >> PairCases_on `b` >> PairCases_on `d` >> Cases_on `f` >>
  simp [add_code_def, sub_code_def, logic_code_def, mul_code_def, mulhu_code_def, cmp_code_def, eq_code_def, shl_code_def, shr_code_def,
        sra_code_def, mov_code_def, ext_code_def, li_code_def, ea_code_def, add_code_def, mask5_code_def, mv_def, plain_def]
QED
