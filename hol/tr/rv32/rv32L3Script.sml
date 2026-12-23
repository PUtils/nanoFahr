(* Backend RV32 (docs/design/translator-rv32.md): rv32Spec checked against HOL4's L3 RISC-V model in its 32-bit mode.

   L3 in 32-bit mode (mcpuid.ArchBase = 0) keeps 64-bit registers, pc and addresses. rv32_rel relates an RV32 state to an L3 state:
   the pc is the sign extension of the RV32 pc (canonical), RV32 address a is L3's byte at the sign extension of a, and each register
   holds its RV32 value in its low 32 bits.

   A load, a store or a jalr adds the whole 64-bit register to its offset, so its base must be canonical (canon) and the sum must not
   cross 2^31 (nov). rv32_relc adds a set C of registers known to be canonical. A load and srai make their result canonical, any other
   write takes its register out of C.

   For each instruction here, rv32_l3_* says: from a state in rv32_rel, with the instruction's encoding (rv32_enc) at the pc, L3's
   NextRISCV takes a step to a state in rv32_rel with the state rv32_exec gives, every register but rd unchanged in all 64 bits, and rd
   canonical where the instruction makes it so. The step theorems are riscv_stepLib's, made from the instruction's bits with its fields
   left as variables, in 32-bit mode. Writes to x0 are left out, but for jal and jalr, which the backend emits with x0 as a jump.
   rv32_l3_run then carries a run of rv32_cstep, steps whose side conditions hold, from rv32Spec to L3. *)
Theory rv32L3
Ancestors
  rv32Spec rv32Ops riscv_step alignment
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

(* r holds the sign extension of its low 32 bits. x0 counts as canonical: L3 reads it as 0. *)
Definition canon_def:
  canon s (r : word5) <=> r = 0w \/ s.c_gpr s.procID r = sw2sw ((31 >< 0) (s.c_gpr s.procID r) : word32)
End

(* a + b does not cross 2^31: the sum of the sign extensions is the sign extension of the sum. *)
Definition nov_def:
  nov (a : word32) (b : word32) <=> (sw2sw a : word64) + sw2sw b = sw2sw (a + b)
End

(* Every register but rd as it was, in all 64 bits. *)
Definition l3_kept_def:
  l3_kept (rd : word5) s s' <=> s'.procID = s.procID /\ !r. r <> rd ==> s'.c_gpr s'.procID r = s.c_gpr s.procID r
End

(* The instructions whose result is canonical. *)
Definition canon_out_def:
  canon_out (Shift f _ _ _) = (f = SRAI) /\ canon_out (Load _ _ _ _) = T /\
  canon_out (Op _ _ _ _) = F /\ canon_out (OpImm _ _ _ _) = F /\ canon_out (Lui _ _) = F /\ canon_out (Auipc _ _) = F /\
  canon_out (Jal _ _) = F /\ canon_out (Jalr _ _ _) = F /\ canon_out (Branch _ _ _ _) = F /\ canon_out (Store _ _ _ _) = F
End

Definition rv32_relc_def:
  rv32_relc C t s <=> rv32_rel t s /\ !r. r IN C ==> canon s r
End

Theorem rel_mem8[local]:
  rv32_rel t s ==> !a. s.MEM8 (sw2sw a) = t.mem a
Proof
  rw [rv32_rel_def]
QED

(* A step that writes memory and goes on. *)
Theorem rel_store[local]:
  rv32_rel t s /\ t.pc <> 0x7FFFFFFCw /\
  s'.procID = s.procID /\ s'.c_MCSR = s.c_MCSR /\ s'.exception = s.exception /\ s'.c_NextFetch = s.c_NextFetch /\
  s'.c_PC s'.procID = s.c_PC s.procID + 4w /\ s'.c_gpr = s.c_gpr /\ t'.pc = t.pc + 4w /\ t'.x = t.x /\
  (!a. s'.MEM8 (sw2sw a) = t'.mem a) ==>
  rv32_rel t' s'
Proof
  rw [rv32_rel_def] >> gvs [] >> drule_all pc_next >> simp []
QED

(* A step to any pc, with the memory as it was. *)
Theorem rel_next[local]:
  rv32_rel t s /\ s'.procID = s.procID /\ s'.c_MCSR = s.c_MCSR /\ s'.exception = s.exception /\
  s'.c_NextFetch s'.procID = NONE /\ s'.MEM8 = s.MEM8 /\ t'.mem = t.mem /\
  s'.c_PC s'.procID = sw2sw t'.pc /\ (1 >< 0) t'.pc = (0w : word2) /\
  (!r. r <> 0w ==> (31 >< 0) (s'.c_gpr s'.procID r) = t'.x r) ==>
  rv32_rel t' s'
Proof
  rw [rv32_rel_def] >> gvs []
QED

Theorem kept_canon[local]:
  l3_kept rd s s' /\ canon s r /\ r <> rd ==> canon s' r
Proof
  rw [l3_kept_def, canon_def] >> simp []
QED
(* ---- Step theorems from the encoding ---- *)

val bool1 = rhs o concl o blastLib.BBLAST_CONV o fcpSyntax.mk_fcp_index;
fun bits w = List.tabulate (32, fn i => bool1 (w, numLib.term_of_int (31 - i)));
val enc_rws = [rv32_enc_def, rop_code_def, iop_f3_def, shop_code_def, lop_f3_def, sop_f3_def, bop_f3_def, f3_def, rd_f_def, rs1_f_def, rs2_f_def];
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

(* L3 adds an access's offset inside each arm of the test for x0; these take it out. *)
Theorem if_add[local]:
  !c (x : 'a word) y k. (if c then x + k else y + k) = (if c then x else y) + k
Proof
  rw []
QED

Theorem if_and[local]:
  !c (x : 'a word) y k. (if c then k && x else k && y) = k && (if c then x else y)
Proof
  rw []
QED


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


(* From the step theorem for ins: the bytes come from word_at and rv32_rel; the state the theorem names keeps the relation; and
   what is left is the value written, a fact about words. *)
fun step_pre ins =
  let val (eth, th) = step_thm ins
      val th' = th |> DISCH_ALL |> REWRITE_RULE [AND_IMP_INTRO]
  in rpt strip_tac >> imp_res_tac rel_bytes >>
     qpat_x_assum `word_at _ _ _` (strip_assume_tac o REWRITE_RULE [word_at_def, eth]) >>
     mp_tac th' >>
     impl_tac >- (rpt conj_tac >> gvs [rv32_rel_def, v2w5, v2w6] >> (BBLAST_TAC ORELSE (rpt strip_tac >> BBLAST_TAC))) >>
     disch_then SUBST1_TAC >> gvs [rv32_exec_def] >>
     `(s.c_MCSR s.procID).mcpuid.ArchBase = 0w` by fs [rv32_rel_def] >>
     `!r. rx t r = if r = 0w then 0w else (31 >< 0) (s.c_gpr s.procID r)` by (rw [rx_def] >> fs [rv32_rel_def])
  end;

(* The goals left after the step, by their shape. *)
fun when_goal p tac (g as (_, w)) = if can (match_term p) w then tac g else ALL_TAC g;

val kept_tac = when_goal ``l3_kept r s0 s1`` (simp [l3_kept_def, combinTheory.APPLY_UPDATE_THM, v2w5]);
fun canon_tac fin =
  when_goal ``(b : bool) ==> c`` (simp [canon_out_def, canon_def, combinTheory.APPLY_UPDATE_THM, v2w5, v2w6] >> fin) >>
  when_goal ``canon s0 r`` (simp [canon_def, combinTheory.APPLY_UPDATE_THM, v2w5] >> fin);

fun step_tac ins fin =
  step_pre ins >> rpt conj_tac >> kept_tac >> canon_tac blast >>
  when_goal ``rv32_rel t0 s0``
    (drule rel_write >> disch_then irule >>
     simp ([combinTheory.APPLY_UPDATE_THM, v2w5, v2w6, v2w12, v2w20, rop_eval_def, iop_eval_def, shop_eval_def, shamt_def] @
           skip_rws) >>
     rw [] >> fin);

fun stmt i =
  ``rd <> 0w /\ rv32_rel t s /\ word_at t.mem t.pc (rv32_enc ^i) /\ t.pc <> 0x7FFFFFFCw /\ rv32_exec ^i t = SOME t' ==>
    ?s'. l3_next s s' /\ rv32_rel t' s' /\ l3_kept rd s s' /\ (canon_out ^i ==> canon s' rd)``;

fun lemma name i fin =
  save_thm ("rv32_l3_" ^ name,
    prove (stmt i, simp [l3_next_def] >> step_tac i fin));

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

(* ---- Memory, branches and jumps ---- *)

Theorem al_bits[local]:
  !a : word32. (naturally_aligned a 4 <=> (1 >< 0) a = (0w : word2)) /\ (naturally_aligned a 2 <=> (0 >< 0) a = (0w : word1)) /\
               naturally_aligned a 1
Proof
  Cases >> simp [naturally_aligned_def, wordsTheory.word_extract_n2w, bitTheory.BITS_THM, wordsTheory.n2w_11]
QED

(* An aligned access does not cross 2^31 inside itself. *)
Theorem al_add[local]:
  !a : word32.
    ((1 >< 0) a = (0w : word2) ==>
       aligned 2 (sw2sw a : word64) /\ sw2sw a + 1w = (sw2sw (a + 1w) : word64) /\ sw2sw a + 2w = (sw2sw (a + 2w) : word64) /\
       sw2sw a + 3w = (sw2sw (a + 3w) : word64)) /\
    ((0 >< 0) a = (0w : word1) ==> aligned 1 (sw2sw a : word64) /\ sw2sw a + 1w = (sw2sw (a + 1w) : word64))
Proof
  simp_tac (srw_ss()) [aligned_bitwise_and] >> BBLAST_TAC
QED

val rd4 = EVAL ``rd_mem m a 4`` |> SIMP_RULE (srw_ss()) [GSYM wordsTheory.WORD_ADD_ASSOC];
val rd2 = EVAL ``rd_mem m a 2`` |> SIMP_RULE (srw_ss()) [GSYM wordsTheory.WORD_ADD_ASSOC];
val rd1 = EVAL ``rd_mem m a 1``;
val wr4 = EVAL ``wr_mem m a 4 v`` |> SIMP_RULE (srw_ss()) [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.LSR_ADD];
val wr2 = EVAL ``wr_mem m a 2 v`` |> SIMP_RULE (srw_ss()) [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.LSR_ADD];
val wr1 = EVAL ``wr_mem m a 1 v``;

Theorem sw_11[local]:
  !a b : word32. (sw2sw a : word64) = sw2sw b <=> a = b
Proof
  BBLAST_TAC
QED

(* L3's address, base plus offset in 64 bits, is the sign extension of rv32Spec's. *)
Theorem addr_eq[local]:
  !t s r (i : word12). rv32_rel t s /\ canon s r /\ nov (rx t r) (sw2sw i) ==>
    (if r = 0w then sw2sw i else sw2sw i + s.c_gpr s.procID r) = (sw2sw (rx t r + sw2sw i) : word64)
Proof
  rpt gen_tac >> Cases_on `r = 0w` >> asm_rewrite_tac [rx_def, nov_def, canon_def] >- (strip_tac >> BBLAST_TAC) >>
  rewrite_tac [rv32_rel_def] >> strip_tac >>
  `(31 >< 0) (s.c_gpr s.procID r) = t.x r` by res_tac >>
  qpat_x_assum `s.c_gpr _ _ = _` SUBST1_TAC >> pop_assum SUBST1_TAC >>
  qpat_x_assum `_ + _ = _` (SUBST1_TAC o SYM) >> BBLAST_TAC
QED

(* The bytes of an access are different addresses. *)
Theorem addr_ne[local]:
  !a : word32. (a = a + 1w <=> F) /\ (a = a + 2w <=> F) /\ (a = a + 3w <=> F) /\ (a + 1w = a <=> F) /\
    (a + 1w = a + 2w <=> F) /\ (a + 1w = a + 3w <=> F) /\ (a + 2w = a <=> F) /\ (a + 2w = a + 1w <=> F) /\
    (a + 2w = a + 3w <=> F) /\ (a + 3w = a <=> F) /\ (a + 3w = a + 1w <=> F) /\ (a + 3w = a + 2w <=> F)
Proof
  BBLAST_TAC
QED

fun mem_thm ins =
  let val (eth, th) = step_thm ins
  in (eth, th |> DISCH_ALL |> REWRITE_RULE [AND_IMP_INTRO] |> SIMP_RULE std_ss [v2w5, v2w12, if_add, if_and]) end;

(* Up to the step theorem with its address rewritten as rv32Spec's, its hypotheses discharged, and the state it names in the goal. *)
fun mem_pre ins =
  let val (eth, th) = mem_thm ins
  in rpt strip_tac >> imp_res_tac rel_bytes >> imp_res_tac rel_mem8 >>
     qpat_x_assum `word_at _ _ _` (strip_assume_tac o REWRITE_RULE [word_at_def, eth]) >>
     qpat_x_assum `rv32_exec _ _ = _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [rv32_exec_def, LET_THM, lop_bytes_def, sop_bytes_def, al_bits]) >>
     drule_all addr_eq >> disch_then (fn eq => mp_tac (REWRITE_RULE [eq] th)) >>
     qabbrev_tac `a = rx t rs1 + sw2sw i12` >> imp_res_tac al_add >>
     impl_tac >- (rpt conj_tac >> gvs [rv32_rel_def, v2w5] >> (BBLAST_TAC ORELSE (rpt strip_tac >> BBLAST_TAC))) >>
     disch_then SUBST1_TAC >> gvs [] >>
     `(s.c_MCSR s.procID).mcpuid.ArchBase = 0w` by fs [rv32_rel_def]
  end;

fun load_tac ins =
  mem_pre ins >> rpt conj_tac >> kept_tac >> canon_tac BBLAST_TAC >>
  when_goal ``rv32_rel t0 s0``
    (drule rel_write >> disch_then irule >>
     simp ([combinTheory.APPLY_UPDATE_THM, lop_ext_def, rd4, rd2, rd1] @ skip_rws) >> BBLAST_TAC);

fun store_tac ins =
  mem_pre ins >>
  `!r. rx t r = if r = 0w then 0w else (31 >< 0) (s.c_gpr s.procID r)` by (rw [rx_def] >> fs [rv32_rel_def]) >>
  rpt conj_tac >> kept_tac >>
  when_goal ``rv32_rel t0 s0``
    (drule rel_store >> disch_then irule >> simp skip_rws >>
     gen_tac >> simp [combinTheory.APPLY_UPDATE_THM, sw_11, wr4, wr2, wr1] >> rw [addr_ne] >> gvs [addr_ne] >> BBLAST_TAC);

fun load_stmt i =
  ``rd <> 0w /\ rv32_rel t s /\ canon s rs1 /\ nov (rx t rs1) (sw2sw i12) /\ word_at t.mem t.pc (rv32_enc ^i) /\
    t.pc <> 0x7FFFFFFCw /\ rv32_exec ^i t = SOME t' ==>
    ?s'. l3_next s s' /\ rv32_rel t' s' /\ l3_kept rd s s' /\ (canon_out ^i ==> canon s' rd)``;

fun store_stmt i =
  ``rv32_rel t s /\ canon s rs1 /\ nov (rx t rs1) (sw2sw i12) /\ word_at t.mem t.pc (rv32_enc ^i) /\
    t.pc <> 0x7FFFFFFCw /\ rv32_exec ^i t = SOME t' ==>
    ?s'. l3_next s s' /\ rv32_rel t' s' /\ l3_kept 0w s s'``;

val load_thms = map (fn (n, f) => save_thm ("rv32_l3_" ^ n,
    prove (load_stmt ``rv32Spec$Load ^f rd rs1 i12``, simp [l3_next_def] >> load_tac ``rv32Spec$Load ^f rd rs1 i12``)))
  [("lb", ``rv32Spec$LB``), ("lh", ``rv32Spec$LH``), ("lw", ``rv32Spec$LW``), ("lbu", ``rv32Spec$LBU``), ("lhu", ``rv32Spec$LHU``)];

val store_thms = map (fn (n, f) => save_thm ("rv32_l3_" ^ n,
    prove (store_stmt ``rv32Spec$Store ^f rs1 rs2 i12``, simp [l3_next_def] >> store_tac ``rv32Spec$Store ^f rs1 rs2 i12``)))
  [("sb", ``rv32Spec$SB``), ("sh", ``rv32Spec$SH``), ("sw", ``rv32Spec$SW``)];

(* Branches and jumps: the target and the link, with the pc's facts given to the bit-blaster too. *)
fun pc_blastable c =
  not (is_forall c) andalso not (is_exists c) andalso
  not (can (find_term (fn x => is_const x andalso
         let val n = fst (dest_const x) in
           List.exists (fn k => String.isSubstring k n) ["rv32_rel", "word_at", "rv32_exec", "l3_next", "NextRISCV", "MEM", "mem", "Skip"]
         end)) c) andalso
  (not (is_eq c) orelse wordsSyntax.is_word_type (type_of (lhs c)) orelse type_of (lhs c) = bool);

fun pc_blast g = (rpt (first_x_assum (fn th => if pc_blastable (concl th) then mp_tac th else NO_TAC)) >> BBLAST_TAC) g;

(* A taken branch or jal: L3's target, the pc plus the offset in 64 bits, is the sign extension of rv32Spec's when the sum does not
   cross 2^31. *)
Theorem br_target[local]:
  !pc (i : word12).
    (sw2sw pc : word64) + sw2sw (sw2sw ((w2w i : 13 word) << 1) : word32) = sw2sw (pc + sw2sw ((w2w i : 13 word) << 1)) ==>
    sw2sw pc + sw2sw i << 1 = sw2sw (pc + sw2sw ((w2w i : 13 word) << 1)) : word64
Proof
  rpt gen_tac >> disch_then (SUBST1_TAC o SYM) >> BBLAST_TAC
QED

Theorem jal_target[local]:
  !pc (i : word20).
    (sw2sw pc : word64) + sw2sw (sw2sw ((w2w i : 21 word) << 1) : word32) = sw2sw (pc + sw2sw ((w2w i : 21 word) << 1)) ==>
    sw2sw pc + sw2sw i << 1 = sw2sw (pc + sw2sw ((w2w i : 21 word) << 1)) : word64
Proof
  rpt gen_tac >> disch_then (SUBST1_TAC o SYM) >> BBLAST_TAC
QED

fun jump_tac ins addr br =
  let val (eth, th) = mem_thm ins
  in rpt strip_tac >> imp_res_tac rel_bytes >>
     qpat_x_assum `word_at _ _ _` (strip_assume_tac o REWRITE_RULE [word_at_def, eth]) >>
     `s.c_PC s.procID = sw2sw t.pc /\ (1 >< 0) t.pc = (0w : word2) /\ (s.c_MCSR s.procID).mcpuid.ArchBase = 0w /\
      (!r. r <> 0w ==> (31 >< 0) (s.c_gpr s.procID r) = t.x r)` by fs [rv32_rel_def] >>
     `(rs1 <> 0w ==> (31 >< 0) (s.c_gpr s.procID rs1) = t.x rs1) /\
      (rs2 <> 0w ==> (31 >< 0) (s.c_gpr s.procID rs2) = t.x rs2)` by fs [rv32_rel_def] >>
     (if addr then drule_all addr_eq >> disch_then (fn eq => mp_tac (REWRITE_RULE [eq] th)) else mp_tac th) >>
     impl_tac >- (rpt conj_tac >> gvs [rv32_rel_def, v2w5] >> pc_blast) >>
     disch_then SUBST1_TAC >> simp [] >>
     `!r. rx t r = if r = 0w then 0w else (31 >< 0) (s.c_gpr s.procID r)` by rw [rx_def] >>
     fs [nov_def] >> imp_res_tac br_target >> imp_res_tac jal_target >>
     (if br then Cases_on `rs1 = 0w` >> Cases_on `rs2 = 0w` >> fs [] else ALL_TAC) >>
     qpat_x_assum `rv32_exec _ _ = _` mp_tac >> simp [rv32_exec_def, jump_to_def, bop_eval_def, wx_def] >> rw [] >>
     rpt conj_tac >> kept_tac >>
     when_goal ``rv32_rel t0 s0``
       (drule rel_next >> disch_then irule >> simp ([combinTheory.APPLY_UPDATE_THM] @ skip_rws) >> rw [] >> gvs [sw_11] >> ((asm_blast >> NO_TAC) ORELSE pc_blast))
  end;

fun jump_stmt hyps i kd =
  ``^hyps /\ word_at t.mem t.pc (rv32_enc ^i) /\ t.pc <> 0x7FFFFFFCw /\ rv32_exec ^i t = SOME t' ==>
    ?s'. l3_next s s' /\ rv32_rel t' s' /\ l3_kept ^kd s s'``;

fun jump_lemma name hyps i kd addr br =
  save_thm ("rv32_l3_" ^ name, prove (jump_stmt hyps i kd, simp [l3_next_def] >> jump_tac i addr br));

val br_hyp = ``rv32_rel t s /\ nov t.pc (sw2sw ((w2w (i12 : word12) : 13 word) << 1))``;
val br_thms = map (fn (n, f) => jump_lemma n br_hyp ``rv32Spec$Branch ^f rs1 rs2 i12`` ``0w : word5`` false true)
  [("beq", ``rv32Spec$BEQ``), ("bne", ``rv32Spec$BNE``), ("blt", ``rv32Spec$BLT``), ("bge", ``rv32Spec$BGE``),
   ("bltu", ``rv32Spec$BLTU``), ("bgeu", ``rv32Spec$BGEU``)];

val jal_hyp = ``rv32_rel t s /\ nov t.pc (sw2sw ((w2w (i20 : word20) : 21 word) << 1))``;
val jal_thm = jump_lemma "jal" ``(rd : word5) <> 0w /\ ^jal_hyp`` ``rv32Spec$Jal rd i20`` ``rd : word5`` false false;
val jal0_thm = jump_lemma "jal0" jal_hyp ``rv32Spec$Jal 0w i20`` ``0w : word5`` false false;

val jalr_hyp = ``rv32_rel t s /\ canon s rs1 /\ nov (rx t rs1) (sw2sw (i12 : word12))``;
val jalr_thm = jump_lemma "jalr" ``(rd : word5) <> 0w /\ ^jalr_hyp`` ``rv32Spec$Jalr rd rs1 i12`` ``rd : word5`` true false;
val jalr0_thm = jump_lemma "jalr0" jalr_hyp ``rv32Spec$Jalr 0w rs1 i12`` ``0w : word5`` true false;

(* ---- All of them, and runs ---- *)

(* The side conditions of an instruction, in terms of the RV32 state and the set C of registers known to be canonical. *)
Definition l3_ok_def:
  l3_ok C (Op f rd _ _) t = (rd <> 0w /\ MEM f [rv32Spec$ADD; rv32Spec$SUB; rv32Spec$SLL; rv32Spec$SLT; rv32Spec$SLTU; rv32Spec$XOR;
                                               rv32Spec$SRL; rv32Spec$SRA; rv32Spec$OR; rv32Spec$AND; rv32Spec$MUL; rv32Spec$MULHU]) /\
  l3_ok C (OpImm _ rd _ _) t = (rd <> 0w) /\
  l3_ok C (rv32Spec$Shift _ rd _ _) t = (rd <> 0w) /\
  l3_ok C (Lui rd _) t = (rd <> 0w) /\
  l3_ok C (Auipc _ _) t = F /\
  l3_ok C (rv32Spec$Load _ rd rs1 imm) t = (rd <> 0w /\ (rs1 = 0w \/ rs1 IN C) /\ nov (rx t rs1) (sw2sw imm)) /\
  l3_ok C (rv32Spec$Store _ rs1 _ imm) t = ((rs1 = 0w \/ rs1 IN C) /\ nov (rx t rs1) (sw2sw imm)) /\
  l3_ok C (rv32Spec$Branch _ _ _ off) t = nov t.pc (sw2sw ((w2w off : 13 word) << 1)) /\
  l3_ok C (Jal _ off) t = nov t.pc (sw2sw ((w2w off : 21 word) << 1)) /\
  l3_ok C (Jalr _ rs1 imm) t = ((rs1 = 0w \/ rs1 IN C) /\ nov (rx t rs1) (sw2sw imm))
End

(* The register an instruction writes; x0 for none. *)
Definition wreg_def:
  wreg (Op _ rd _ _) = rd /\ wreg (OpImm _ rd _ _) = rd /\ wreg (rv32Spec$Shift _ rd _ _) = rd /\ wreg (Lui rd _) = rd /\
  wreg (Auipc rd _) = rd /\ wreg (Jal rd _) = rd /\ wreg (Jalr rd _ _) = rd /\ wreg (rv32Spec$Load _ rd _ _) = rd /\
  wreg (rv32Spec$Store _ _ _ _) = 0w /\ wreg (rv32Spec$Branch _ _ _ _) = 0w
End

Definition l3_upd_def:
  l3_upd C i = if canon_out i then wreg i INSERT C else C DELETE wreg i
End

Theorem ok_canon[local]:
  (r = 0w \/ r IN C) /\ (!r. r IN C ==> canon s r) ==> canon s r
Proof
  rw [canon_def] >> simp []
QED

Theorem rv32_l3_one[local]:
  l3_ok C i t /\ (!r. r IN C ==> canon s r) /\ rv32_rel t s /\ word_at t.mem t.pc (rv32_enc i) /\ t.pc <> 0x7FFFFFFCw /\
  rv32_exec i t = SOME t' ==>
  ?s'. l3_next s s' /\ rv32_rel t' s' /\ l3_kept (wreg i) s s' /\ (canon_out i ==> canon s' (wreg i))
Proof
  Cases_on `i` >> simp [l3_ok_def] >> rpt strip_tac >> `canon s 0w` by simp [canon_def] >>
  TRY (qpat_x_assum `_ IN C` (fn th => first_assum (fn ih => assume_tac (MATCH_MP ih th)))) >>
  TRY (rename1 `rv32_exec (Op f _ _ _) _` >> Cases_on `f` >> gvs []) >>
  TRY (rename1 `rv32_exec (OpImm f _ _ _) _` >> Cases_on `f`) >>
  TRY (rename1 `rv32_exec (rv32Spec$Shift f _ _ _) _` >> Cases_on `f`) >>
  TRY (rename1 `rv32_exec (rv32Spec$Load f _ _ _) _` >> Cases_on `f`) >>
  TRY (rename1 `rv32_exec (rv32Spec$Store f _ _ _) _` >> Cases_on `f`) >>
  TRY (rename1 `rv32_exec (rv32Spec$Branch f _ _ _) _` >> Cases_on `f`) >>
  TRY (rename1 `rv32_exec (Jal r _) _` >> Cases_on `r = 0w` >> gvs []) >>
  TRY (rename1 `rv32_exec (Jalr r _ _) _` >> Cases_on `r = 0w` >> gvs []) >>
  TRY (qpat_x_assum `(_ : word5) = 0w` SUBST_ALL_TAC) >>
  FIRST (map (fn th => drule_all th >> strip_tac >> gvs [wreg_def, canon_out_def] >> metis_tac [] >> NO_TAC)
    (op_thms @ opimm_thms @ shift_thms @ [lui_thm] @ load_thms @ store_thms @ br_thms @ [jal_thm, jal0_thm, jalr_thm, jalr0_thm]))
QED

Theorem rv32_l3_step:
  l3_ok C i t /\ rv32_relc C t s /\ word_at t.mem t.pc (rv32_enc i) /\ t.pc <> 0x7FFFFFFCw /\ rv32_exec i t = SOME t' ==>
  ?s'. l3_next s s' /\ rv32_relc (l3_upd C i) t' s'
Proof
  rw [rv32_relc_def] >> drule_all rv32_l3_one >> strip_tac >> qexists_tac `s'` >> rw [l3_upd_def] >>
  metis_tac [kept_canon]
QED

(* A step of rv32Spec whose side conditions hold, with the set of canonical registers carried along. *)
Definition rv32_cstep_def:
  rv32_cstep (C, t) (C', t') <=>
    ?i. word_at t.mem t.pc (rv32_enc i) /\ l3_ok C i t /\ t.pc <> 0x7FFFFFFCw /\ rv32_exec i t = SOME t' /\ C' = l3_upd C i
End

Theorem rv32_l3_run:
  !n C t C' t' s. NRC rv32_cstep n (C, t) (C', t') /\ rv32_relc C t s ==> ?s'. NRC l3_next n s s' /\ rv32_relc C' t' s'
Proof
  Induct >- (simp [arithmeticTheory.NRC] >> metis_tac []) >>
  simp [arithmeticTheory.NRC] >> rpt strip_tac >> rename1 `rv32_cstep _ z` >> PairCases_on `z` >>
  gvs [rv32_cstep_def] >> drule_all rv32_l3_step >> strip_tac >> first_x_assum drule_all >> strip_tac >> metis_tac []
QED
