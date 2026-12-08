(* Backend RV32 (docs/design/translator-rv32.md): rv32Spec checked against HOL4's L3 RISC-V model in its 32-bit mode.

   L3 in 32-bit mode (mcpuid.ArchBase = 0) keeps 64-bit registers, pc and addresses. rv32_rel relates an RV32 state to an L3 state:
   the pc is the sign extension of the RV32 pc (canonical), RV32 address a is L3's byte at the sign extension of a, and each register
   holds its RV32 value in its low 32 bits.

   For each instruction here, rv32_l3_* says: from a state in rv32_rel, with the instruction's encoding (rv32_enc) at the pc, L3's
   NextRISCV takes a step to a state in rv32_rel with the state rv32_exec gives. The step theorems are riscv_stepLib's, made from the
   instruction's bits with its fields left as variables, in 32-bit mode. Writes to x0 are left out: the backend never emits one.
   rv32_l3_seq then carries a run of straight-line code from rv32Spec to L3. *)
Theory rv32L3
Ancestors
  rv32Spec rv32Ops riscv_step
Libs
  wordsLib blastLib riscv_stepLib

(* ---- The relation ---- *)

Definition rv32_rel_def:
  rv32_rel (t : rv32) (s : riscv_state) <=>
    (s.c_MCSR s.procID).mcpuid.ArchBase = 0w /\ (s.c_MCSR s.procID).mstatus.VM = 0w /\
    s.exception = NoException /\ s.c_NextFetch s.procID = NONE /\
    s.c_PC s.procID = sw2sw t.pc /\ (1 >< 0) t.pc = (0w : word2) /\
    (!r. r <> 0w ==> (31 >< 0) (s.c_gpr s.procID r) = t.x r) /\
    (!a. s.MEM8 (sw2sw a) = t.mem a)
End

Definition l3_next_def:
  l3_next s s' <=> NextRISCV s = SOME s'
End

Theorem pc_bytes[local]:
  !pc : word32. (1 >< 0) pc = (0w : word2) ==>
    (sw2sw pc : word64) + 1w = sw2sw (pc + 1w) /\ (sw2sw pc : word64) + 2w = sw2sw (pc + 2w) /\
    (sw2sw pc : word64) + 3w = sw2sw (pc + 3w)
Proof
  BBLAST_TAC
QED

Theorem pc_next[local]:
  !pc : word32. (1 >< 0) pc = (0w : word2) /\ pc <> 0x7FFFFFFCw ==>
    (sw2sw pc : word64) + 4w = sw2sw (pc + 4w) /\ (1 >< 0) (pc + 4w) = (0w : word2)
Proof
  BBLAST_TAC
QED

Theorem rel_bytes[local]:
  rv32_rel t s ==>
  s.MEM8 (s.c_PC s.procID) = t.mem t.pc /\ s.MEM8 (s.c_PC s.procID + 1w) = t.mem (t.pc + 1w) /\
  s.MEM8 (s.c_PC s.procID + 2w) = t.mem (t.pc + 2w) /\ s.MEM8 (s.c_PC s.procID + 3w) = t.mem (t.pc + 3w)
Proof
  rw [rv32_rel_def] >> drule pc_bytes >> simp []
QED

(* A step that writes rd and goes on, in L3, keeps the relation with rv32Spec's wx. *)
Theorem rel_write[local]:
  rv32_rel t s /\ rd <> 0w /\ t.pc <> 0x7FFFFFFCw /\
  s'.procID = s.procID /\ s'.c_MCSR = s.c_MCSR /\ s'.exception = s.exception /\ s'.c_NextFetch = s.c_NextFetch /\
  s'.MEM8 = s.MEM8 /\ s'.c_PC s'.procID = s.c_PC s.procID + 4w /\
  (!r. r <> rd ==> s'.c_gpr s'.procID r = s.c_gpr s.procID r) /\ (31 >< 0) (s'.c_gpr s'.procID rd) = u ==>
  rv32_rel (wx t rd u) s'
Proof
  rw [rv32_rel_def, wx_def] >> gvs [] >>
  TRY (drule_all pc_next >> simp [] >> NO_TAC) >>
  rw [combinTheory.APPLY_UPDATE_THM]
QED

(* ---- Step theorems from the encoding ---- *)

val bool1 = rhs o concl o blastLib.BBLAST_CONV o fcpSyntax.mk_fcp_index;
fun bits w = List.tabulate (32, fn i => bool1 (w, numLib.term_of_int (31 - i)));
val enc_rws = [rv32_enc_def, rop_code_def, iop_f3_def, shop_code_def, f3_def, rd_f_def, rs1_f_def, rs2_f_def];
fun enc_thm ins = SIMP_CONV (srw_ss()) enc_rws (mk_comb (``rv32_enc``, ins));
fun step_thm ins =
  let val eth = enc_thm ins
      val v = listSyntax.mk_list (bits (rhs (concl eth)), Type.bool)
  in (eth, riscv_stepLib.riscv_step v) end;

Theorem v2w5[local]:
  !w : word5. v2w [w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w6[local]:
  !w : word5. v2w [F; w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] = (w2w w : word6)
Proof
  BBLAST_TAC
QED

Theorem v2w12[local]:
  !w : word12. v2w [w ' 11; w ' 10; w ' 9; w ' 8; w ' 7; w ' 6; w ' 5; w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem v2w20[local]:
  !w : word20. v2w [w ' 19; w ' 18; w ' 17; w ' 16; w ' 15; w ' 14; w ' 13; w ' 12; w ' 11; w ' 10; w ' 9; w ' 8; w ' 7; w ' 6;
                    w ' 5; w ' 4; w ' 3; w ' 2; w ' 1; w ' 0] = w
Proof
  BBLAST_TAC
QED

Theorem lo_n2w[local]:
  !n. (31 >< 0) (n2w n : word64) : word32 = n2w n
Proof
  rw [wordsTheory.word_extract_n2w, bitTheory.BITS_THM, wordsTheory.n2w_11]
QED

Theorem lo_w2n[local]:
  !a : word64. (31 >< 0) a : word32 = n2w (w2n a)
Proof
  metis_tac [lo_n2w, wordsTheory.n2w_w2n]
QED

Theorem mul_lo[local]:
  !a b : word64. (31 >< 0) (a * b) : word32 = (31 >< 0) a * (31 >< 0) b
Proof
  rpt gen_tac >> `a * b = n2w (w2n a * w2n b)` by rewrite_tac [wordsTheory.word_mul_def] >>
  pop_assum SUBST1_TAC >> rewrite_tac [lo_n2w, lo_w2n, wordsTheory.word_mul_n2w]
QED

val skip_rws = [riscv_stepTheory.Skip, riscvTheory.Skip_def];

(* From the step theorem for ins: the bytes come from word_at and rv32_rel; the state the theorem names keeps the relation; and
   what is left is the value written, a fact about words. *)
fun step_tac ins fin =
  let val (eth, th) = step_thm ins
      val th' = th |> DISCH_ALL |> REWRITE_RULE [AND_IMP_INTRO]
  in rpt strip_tac >> imp_res_tac rel_bytes >>
     qpat_x_assum `word_at _ _ _` (strip_assume_tac o REWRITE_RULE [word_at_def, eth]) >>
     mp_tac th' >>
     impl_tac >- (rpt conj_tac >> gvs [rv32_rel_def, v2w5, v2w6] >> (BBLAST_TAC ORELSE (rpt strip_tac >> BBLAST_TAC))) >>
     disch_then SUBST1_TAC >> gvs [rv32_exec_def] >>
     `(s.c_MCSR s.procID).mcpuid.ArchBase = 0w` by fs [rv32_rel_def] >>
     `!r. rx t r = if r = 0w then 0w else (31 >< 0) (s.c_gpr s.procID r)` by (rw [rx_def] >> fs [rv32_rel_def]) >>
     drule rel_write >> disch_then irule >>
     simp ([combinTheory.APPLY_UPDATE_THM, v2w5, v2w6, v2w12, v2w20, rop_eval_def, iop_eval_def, shop_eval_def, shamt_def] @
           skip_rws) >>
     rw [] >> fin
  end;

fun stmt i =
  ``rd <> 0w /\ rv32_rel t s /\ word_at t.mem t.pc (rv32_enc ^i) /\ t.pc <> 0x7FFFFFFCw /\ rv32_exec ^i t = SOME t' ==>
    ?s'. l3_next s s' /\ rv32_rel t' s'``;

fun lemma name i fin =
  save_thm ("rv32_l3_" ^ name,
    prove (stmt i, simp [l3_next_def] >> step_tac i fin));

(* Shifts by a register: the shift by the low 5 bits as a shift by a word, which the bit-blaster takes. *)
Theorem shamt_bv[local]:
  !b : word32. w2n b MOD 32 = w2n (b && 31w)
Proof
  gen_tac >>
  `b && 31w = n2w (w2n b MOD 32) : word32`
    by (`b && 31w = n2w (w2n b) && n2w (2 ** 5 - 1) : word32` by simp [] >> pop_assum SUBST1_TAC >>
        rewrite_tac [wordsTheory.WORD_AND_EXP_SUB1] >> simp []) >>
  `w2n b MOD 32 < 32` by simp [] >>
  asm_rewrite_tac [shamt_def, wordsTheory.w2n_n2w] >> simp []
QED

(* L3's compares in 32-bit mode are on the extensions to 64 bits; these take them down to 32 bits. *)
Theorem sw_lt[local]:
  !a b : word32. ((sw2sw a : word64) < sw2sw b <=> a < b) /\ ((sw2sw a : word64) < 0w <=> a < 0w) /\
                 (0w < (sw2sw a : word64) <=> 0w < a) /\
                 ((sw2sw a : word64) <+ sw2sw b <=> a <+ b) /\ (0w <+ (sw2sw a : word64) <=> 0w <+ a) /\
                 ((sw2sw a : word64) = 0w <=> a = 0w) /\ ((w2w a : word64) = 0w <=> a = 0w)
Proof
  BBLAST_TAC
QED

(* Shifts by a 5-bit immediate: as shifts by a word, which the bit-blaster takes. *)
Theorem shift_bv[local]:
  (!x : word32 k : word5. x << w2n k = x <<~ w2w k /\ x >>> w2n k = x >>>~ w2w k /\ x >> w2n k = x >>~ w2w k) /\
  (!x : word64 k : word5. x << w2n k = x <<~ w2w k /\ x >>> w2n k = x >>>~ w2w k /\ x >> w2n k = x >>~ w2w k) /\
  (!k : word5. w2n (w2w k : word6) = w2n k)
Proof
  rw [wordsTheory.word_lsl_bv_def, wordsTheory.word_lsr_bv_def, wordsTheory.word_asr_bv_def, wordsTheory.w2n_w2w]
QED

val bv = [shift_bv, sw_lt, shamt_bv, GSYM wordsTheory.word_lsl_bv_def, GSYM wordsTheory.word_lsr_bv_def, GSYM wordsTheory.word_asr_bv_def];

(* The bit-blaster for everything but the products, which go through the naturals. *)
(* The cases the simplifier split on go into the goal: every assumption about words, but not the relation, the code, the steps, the memory or the pc. *)
fun blastable c =
  not (is_forall c) andalso not (is_exists c) andalso
  not (can (find_term (fn x => is_const x andalso
         let val n = fst (dest_const x) in
           List.exists (fn k => String.isSubstring k n) ["rv32_rel", "word_at", "rv32_exec", "l3_next", "NextRISCV", "MEM", "mem", "PC", "pc", "Skip"]
         end)) c) andalso
  (not (is_eq c) orelse wordsSyntax.is_word_type (type_of (lhs c)) orelse type_of (lhs c) = bool);

fun asm_blast g = (rpt (first_x_assum (fn th => if blastable (concl th) then mp_tac th else NO_TAC)) >> BBLAST_TAC) g;

(* L3 writes a compare's result as a one-bit list; as an if, the cases split and go to the bit-blaster as assumptions. *)
Theorem v2w_bit[local]:
  !b. (31 >< 0) (v2w [b] : word64) : word32 = if b then 1w else 0w
Proof
  Cases >> EVAL_TAC
QED

val blast = simp (v2w_bit :: bv) >> rw bv >> asm_blast;

(* MULHU: L3's product of the zero extensions, through the naturals. *)
val mulhu_tac =
  simp [wordsTheory.w2w_def, wordsTheory.word_mul_n2w, wordsTheory.word_extract_n2w, bitTheory.BITS_THM, wordsTheory.w2n_n2w,
        wordsTheory.n2w_11];

val op_thms = map (fn (n, f, fin) => lemma n ``Op ^f rd rs1 rs2`` fin)
  [("add", ``rv32Spec$ADD``, blast), ("sub", ``rv32Spec$SUB``, blast), ("sll", ``rv32Spec$SLL``, blast), ("slt", ``rv32Spec$SLT``, blast),
   ("sltu", ``rv32Spec$SLTU``, blast), ("xor", ``rv32Spec$XOR``, blast), ("srl", ``rv32Spec$SRL``, blast), ("sra", ``rv32Spec$SRA``, blast),
   ("or", ``rv32Spec$OR``, blast), ("and", ``rv32Spec$AND``, blast),
   ("mul", ``rv32Spec$MUL``, simp [mul_lo]), ("mulhu", ``rv32Spec$MULHU``, mulhu_tac)];

val opimm_thms = map (fn (n, f) => lemma n ``OpImm ^f rd rs1 i12`` blast)
  [("addi", ``rv32Spec$ADDI``), ("slti", ``rv32Spec$SLTI``), ("sltiu", ``rv32Spec$SLTIU``), ("xori", ``rv32Spec$XORI``), ("ori", ``rv32Spec$ORI``), ("andi", ``rv32Spec$ANDI``)];

val shift_thms = map (fn (n, f) => lemma n ``Shift ^f rd rs1 k5`` blast)
  [("slli", ``rv32Spec$SLLI``), ("srli", ``rv32Spec$SRLI``), ("srai", ``rv32Spec$SRAI``)];

val lui_thm = lemma "lui" ``Lui rd i20`` blast;

(* ---- All of them, and straight-line code ---- *)

Definition l3_checked_def:
  l3_checked (Op f rd _ _) = (rd <> 0w /\ MEM f [rv32Spec$ADD; rv32Spec$SUB; rv32Spec$SLL; rv32Spec$SLT; rv32Spec$SLTU; rv32Spec$XOR; rv32Spec$SRL; rv32Spec$SRA;
                        rv32Spec$OR; rv32Spec$AND; rv32Spec$MUL; rv32Spec$MULHU]) /\
  l3_checked (OpImm _ rd _ _) = (rd <> 0w) /\
  l3_checked (Shift _ rd _ _) = (rd <> 0w) /\
  l3_checked (Lui rd _) = (rd <> 0w) /\
  l3_checked _ = F
End

Theorem rv32_l3_step:
  l3_checked i /\ rv32_rel t s /\ word_at t.mem t.pc (rv32_enc i) /\ t.pc <> 0x7FFFFFFCw /\ rv32_exec i t = SOME t' ==>
  ?s'. l3_next s s' /\ rv32_rel t' s'
Proof
  Cases_on `i` >> simp [l3_checked_def] >> rpt strip_tac >>
  TRY (rename1 `rv32_exec (Op f _ _ _) _` >> Cases_on `f` >> gvs []) >>
  TRY (rename1 `rv32_exec (OpImm f _ _ _) _` >> Cases_on `f`) >>
  TRY (rename1 `rv32_exec (Shift f _ _ _) _` >> Cases_on `f`) >>
  FIRST (map (fn th => drule_all th >> simp [] >> NO_TAC) (op_thms @ opimm_thms @ shift_thms @ [lui_thm]))
QED

Theorem checked_plain[local]:
  l3_checked i ==> plain i
Proof
  Cases_on `i` >> simp [l3_checked_def, plain_def]
QED

Theorem rv32_l3_seq:
  !is t s t'.
    EVERY l3_checked is /\ rv32_rel t s /\ code_at t.mem t.pc is /\ rv32_seq is t = SOME t' /\
    (!k. k < LENGTH is ==> t.pc + n2w (4 * k) <> 0x7FFFFFFCw) ==>
    ?s'. NRC l3_next (LENGTH is) s s' /\ rv32_rel t' s'
Proof
  Induct >- (simp [rv32_seq_def] >> metis_tac []) >>
  rpt gen_tac >> simp [rv32_seq_def, code_at_def] >> strip_tac >>
  Cases_on `rv32_exec h t` >> fs [] >>
  `t.pc <> 0x7FFFFFFCw` by (first_x_assum (qspec_then `0` mp_tac) >> simp []) >>
  drule_all rv32_l3_step >> strip_tac >>
  `x.pc = t.pc + 4w /\ x.mem = t.mem` by metis_tac [exec_plain, checked_plain] >>
  first_x_assum (qspecl_then [`x`, `s'`, `t'`] mp_tac) >> impl_tac
  >- (gvs [] >> rpt strip_tac >> first_x_assum (qspec_then `SUC k` mp_tac) >>
      simp [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
      simp [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]) >>
  strip_tac >> simp [arithmeticTheory.NRC] >> metis_tac []
QED
