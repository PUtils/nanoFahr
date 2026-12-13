(* Backend RV32 (docs/design/translator-rv32.md): straight-line runs that L3 follows, and the code for memory accesses.

   lseq is rv32_seq with each step's side conditions for L3 checked (l3_ok: a canonical base, an address that does not cross 2^31)
   and the set of canonical registers carried along; lseq_run turns such a run, over code that lies in a region R no store writes,
   into rv32_cstep steps, which rv32_l3_run carries to L3. The operations' code needs no side conditions (lseq_simple).

   The instance's memory starts at the address in a1 (rv32_mem). An access forms its address in S1: the low half of the base, plus
   the offset, which goes through S2 by lui and addi, plus a1, and then srai S1, S1, 0, which makes it canonical for L3 and changes
   nothing on RV32. Its check has shown that the access lies in the instance's memory, so the high half of the address is 0 and is
   not needed here. An aligned access is one lbu, lhu or lw (one sb, sh or sw), and 8 bytes are two words, the second at offset 4.
   Any other access goes a byte at a time (load_ub_correct, store_ub_correct).

   VM registers 8 to 15 live in the register block, whose address is the word at k + 32, k in a0: spill_ld_correct and
   spill_st_correct move one of them between the block and a pair. *)
Theory rv32Data
Ancestors
  machine rv32Spec rv32Ops rv32L3
Libs
  wordsLib blastLib

(* rv32Spec's names, over the RISC-V model's. *)
val _ = List.app (fn n => (Parse.temp_clear_overloads_on n; Parse.temp_overload_on (n, prim_mk_const {Thy = "rv32Spec", Name = n})))
  ["XORI", "XOR", "Store", "Shift", "SW", "SUB", "SRLI", "SRL", "SRAI", "SRA", "SLTU", "SLTIU", "SLTI", "SLT", "SLLI", "SLL", "SH",
   "SB", "REMU", "REM", "ORI", "OR", "MULHU", "MULHSU", "MULH", "MUL", "Load", "LW", "LHU", "LH", "LBU", "LB", "Jal", "DIVU",
   "Branch", "BNE", "BLTU", "BLT", "BGEU", "BGE", "BEQ", "ANDI", "AND", "ADDI", "ADD"];

(* ---- Straight-line runs that L3 follows ---- *)

(* A store writes nothing in R, where the code is. *)
Definition wr_out_def:
  wr_out R (Store f rs1 rs2 imm) t = (!j. j < sop_bytes f ==> ~R (rx t rs1 + sw2sw imm + n2w j)) /\
  wr_out R (Op _ _ _ _) t = T /\ wr_out R (OpImm _ _ _ _) t = T /\ wr_out R (Shift _ _ _ _) t = T /\
  wr_out R (Lui _ _) t = T /\ wr_out R (Auipc _ _) t = T /\ wr_out R (Jal _ _) t = T /\ wr_out R (Jalr _ _ _) t = T /\
  wr_out R (Branch _ _ _ _) t = T /\ wr_out R (Load _ _ _ _) t = T
End

(* rv32_seq, with each step's side conditions for L3 checked and the canonical registers carried along. *)
Definition lseq_def:
  lseq R C [] t = SOME t /\
  lseq R C (i :: is) t =
    if l3_ok C i t /\ wr_out R i t then (case rv32_exec i t of NONE => NONE | SOME t1 => lseq R (l3_upd C i) is t1) else NONE
End

Theorem lseq_append:
  !xs C t. lseq R C (xs ++ ys) t = case lseq R C xs t of NONE => NONE | SOME t1 => lseq R (FOLDL l3_upd C xs) ys t1
Proof
  Induct >> rw [lseq_def] >> Cases_on `rv32_exec h t` >> simp []
QED

Definition flows_def:
  flows i <=> plain i \/ ?f a b c. i = Store f a b c
End

Definition pc_ok_def:
  pc_ok (pc : word32) n <=> !j. j < n ==> pc + n2w (4 * j) <> 0x7FFFFFFCw
End

Definition code_in_def:
  code_in R (pc : word32) n <=> !k. k < 4 * n ==> R (pc + n2w k)
End

Theorem pc_arith[local]:
  (a : word32) + n2w (SUC j) = a + 1w + n2w j /\ a + 4w + n2w k = a + n2w (k + 4) /\
  a + n2w (4 * (j + 1)) = a + 4w + n2w (4 * j) /\ a + 4w + n2w (4 * n) = a + n2w (4 * SUC n)
Proof
  rewrite_tac [arithmeticTheory.ADD1, arithmeticTheory.MULT_SUC, arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w] >>
  rpt conj_tac >> CONV_TAC wordsLib.WORD_ARITH_CONV
QED

Theorem wr_mem_out:
  !n m a v x. (!j. j < n ==> x <> a + n2w j) ==> wr_mem m a n v x = m x
Proof
  Induct >> rewrite_tac [wr_mem_def] >> rpt strip_tac >>
  `wr_mem ((a =+ w2w v) m) (a + 1w) n (v >>> 8) x = ((a =+ w2w v) m) x`
    by (first_x_assum irule >> rpt strip_tac >> first_x_assum (qspec_then `SUC j` mp_tac) >> simp [pc_arith]) >>
  pop_assum SUBST1_TAC >> rewrite_tac [combinTheory.APPLY_UPDATE_THM] >>
  first_x_assum (qspec_then `0` mp_tac) >> simp []
QED

Theorem flow_exec[local]:
  flows i /\ wr_out R i t /\ rv32_exec i t = SOME t1 ==> t1.pc = t.pc + 4w /\ !a. R a ==> t1.mem a = t.mem a
Proof
  strip_tac >> gvs [flows_def] >- (drule_all exec_plain >> simp []) >>
  gvs [rv32_exec_def, wr_out_def, LET_THM] >> rw [] >> irule wr_mem_out >> rpt strip_tac >>
  first_x_assum (qspec_then `j` mp_tac) >> gvs []
QED

Theorem code_in_tl:
  code_in R a (SUC n) ==> code_in R (a + 4w) n /\ R a /\ R (a + 1w) /\ R (a + 2w) /\ R (a + 3w)
Proof
  rewrite_tac [code_in_def] >> rpt strip_tac
  >- (rewrite_tac [pc_arith] >> first_x_assum irule >> simp [])
  >> FIRST (map (fn k => first_x_assum (qspec_then k mp_tac) >> simp [] >> NO_TAC) [`0`, `1`, `2`, `3`])
QED

Theorem pc_ok_tl[local]:
  pc_ok a (SUC n) ==> pc_ok (a + 4w) n /\ a <> 0x7FFFFFFCw
Proof
  rewrite_tac [pc_ok_def] >> rpt strip_tac
  >- (first_x_assum (qspec_then `j + 1` mp_tac) >> simp [pc_arith])
  >> first_x_assum (qspec_then `0` mp_tac) >> simp []
QED

Theorem code_at_agree:
  !is a. code_at m a is /\ code_in R a (LENGTH is) /\ (!b. R b ==> m' b = m b) ==> code_at m' a is
Proof
  Induct >> simp [code_at_def] >> rpt gen_tac >> strip_tac >> drule code_in_tl >> strip_tac >>
  fs [word_at_def] >> metis_tac []
QED

(* A run of lseq over code in R is a run of rv32_cstep, which rv32_l3_run carries to L3. *)
Theorem lseq_run:
  !is C t t'.
    EVERY flows is /\ code_at t.mem t.pc is /\ code_in R t.pc (LENGTH is) /\ pc_ok t.pc (LENGTH is) /\ lseq R C is t = SOME t' ==>
    NRC rv32_cstep (LENGTH is) (C, t) (FOLDL l3_upd C is, t') /\ t'.pc = t.pc + n2w (4 * LENGTH is) /\
    !a. R a ==> t'.mem a = t.mem a
Proof
  Induct >- simp [lseq_def] >>
  rpt gen_tac >> simp [lseq_def, code_at_def] >> strip_tac >>
  Cases_on `rv32_exec h t` >> fs [] >> rename1 `rv32_exec h t = SOME t1` >>
  drule_all flow_exec >> strip_tac >> imp_res_tac code_in_tl >> imp_res_tac pc_ok_tl >>
  `code_at t1.mem t1.pc is` by (asm_rewrite_tac [] >> irule code_at_agree >> metis_tac []) >>
  first_x_assum (qspecl_then [`l3_upd C h`, `t1`, `t'`] mp_tac) >> impl_tac >- gvs [] >> strip_tac >>
  rpt conj_tac
  >- (simp [arithmeticTheory.NRC] >> qexists_tac `(l3_upd C h, t1)` >> simp [rv32_cstep_def] >> metis_tac [])
  >- (qpat_x_assum `t'.pc = _` SUBST1_TAC >> qpat_x_assum `t1.pc = _` SUBST1_TAC >>
      rewrite_tac [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w] >> CONV_TAC wordsLib.WORD_ARITH_CONV)
  >> metis_tac []
QED

(* What the operations emit: L3 follows it from any state, so lseq is rv32_seq on it. *)
Definition simple_def:
  simple (Op f rd _ _) = (rd <> 0w /\ MEM f [ADD; SUB; SLL; SLT; SLTU; XOR; SRL; SRA; OR; AND; MUL; MULHU]) /\
  simple (OpImm _ rd _ _) = (rd <> 0w) /\ simple (Shift _ rd _ _) = (rd <> 0w) /\ simple (Lui rd _) = (rd <> 0w) /\
  simple (Auipc _ _) = F /\ simple (Jal _ _) = F /\ simple (Jalr _ _ _) = F /\ simple (Branch _ _ _ _) = F /\
  simple (Load _ _ _ _) = F /\ simple (Store _ _ _ _) = F
End

Theorem lseq_simple:
  !is C t. EVERY simple is ==> lseq R C is t = rv32_seq is t
Proof
  Induct >> simp [lseq_def, rv32_seq_def] >> Cases >> simp [simple_def, l3_ok_def, wr_out_def, rv32_exec_def]
QED

Theorem simple_flows:
  EVERY simple is ==> EVERY flows is
Proof
  rw [listTheory.EVERY_MEM] >> res_tac >> Cases_on `e` >> fs [simple_def, flows_def, plain_def]
QED
(* ---- The instance's memory ---- *)

Overload A1 = ``11w : word5``

(* The instance's n bytes of memory start at the address in a1, and do not wrap around the address space or cross 2^31. *)
Definition rv32_mem_def:
  rv32_mem n (m : num -> word8) t <=>
    w2n (rx t A1) + n <= dimword (:32) /\ (2 ** 31 <= w2n (rx t A1) \/ w2n (rx t A1) + n <= 2 ** 31) /\
    !k. k < n ==> t.mem (rx t A1 + n2w k) = m k
End

(* lui then addi. *)
Definition li32_code_def:
  li32_code r (imm : word32) = [Lui r ((31 >< 12) (imm - sw2sw ((11 >< 0) imm : word12))); OpImm ADDI r r ((11 >< 0) imm)]
End

(* S1 := the low half of the base, plus the offset, plus the memory's start, made canonical for L3. *)
Definition addr_code_def:
  addr_code (bl : word5) (imm : word32) = li32_code S2 imm ++ [Op ADD S1 bl S2; Op ADD S1 S1 A1; Shift SRAI S1 S1 0w]
End

Theorem li32_val[local]:
  !imm : word32. (w2w ((31 >< 12) (imm - sw2sw ((11 >< 0) imm : word12)) : word20) : word32) << 12 + sw2sw ((11 >< 0) imm : word12) = imm
Proof
  BBLAST_TAC
QED

val run_rw = [lseq_def, lseq_append, l3_ok_def, wr_out_def, l3_upd_def, canon_out_def, wreg_def, rv32_exec_def, wx_def, rx_def,
              iop_eval_def, rop_eval_def, shop_eval_def, combinTheory.APPLY_UPDATE_THM, scratch_def, mv_def, LET_THM];

Theorem addr_correct:
  !bl R C off t (x : word64). ~scratch bl /\ rx t bl = (31 >< 0) x ==>
  ?t1. lseq R C (addr_code bl off) t = SOME t1 /\ rx t1 S1 = (31 >< 0) (x + sw2sw off) + rx t A1 /\ t1.mem = t.mem /\
       (!r. ~scratch r ==> rx t1 r = rx t r) /\ S1 IN FOLDL l3_upd C (addr_code bl off)
Proof
  rpt gen_tac >> strip_tac >> fs [scratch_def] >> qpat_x_assum `rx t bl = _` (assume_tac o REWRITE_RULE [rx_def]) >>
  simp ([addr_code_def, li32_code_def] @ run_rw) >> BBLAST_TAC
QED

(* ---- Addresses in the instance's memory ---- *)

Theorem lo_w2n[local]:
  w2n (e : word64) < 2 ** 32 ==> ((31 >< 0) e : word32) = n2w (w2n e)
Proof
  Cases_on `e` >> rw [wordsTheory.word_extract_n2w, bitTheory.BITS_THM, wordsTheory.n2w_11]
QED

(* Byte j of an access at e, as the code forms its address, is byte e + j of the instance. *)
Theorem addr_k[local]:
  rv32_mem n m t /\ w2n (e : word64) + nb <= n /\ j < nb ==>
  (31 >< 0) e + rx t A1 + n2w j = rx t A1 + n2w (w2n e + j) /\ w2n e + j < n
Proof
  rw [rv32_mem_def] >> `w2n e < 2 ** 32` by fs [] >> simp [lo_w2n] >>
  rewrite_tac [GSYM wordsTheory.word_add_n2w] >> CONV_TAC wordsLib.WORD_ARITH_CONV
QED

Theorem mem_byte[local]:
  rv32_mem n m t /\ w2n (e : word64) + nb <= n /\ j < nb ==> t.mem ((31 >< 0) e + rx t A1 + n2w j) = m (w2n e + j)
Proof
  strip_tac >> drule_all addr_k >> strip_tac >> fs [rv32_mem_def]
QED

Theorem nov_lt[local]:
  !a : word32. a <+ 0x7FFFFFFCw \/ 0x80000000w <=+ a /\ a <+ 0xFFFFFFFCw ==> nov a 4w
Proof
  rewrite_tac [nov_def] >> BBLAST_TAC
QED

(* The second word of an 8-byte access does not take its address across 2^31. *)
Theorem nov4[local]:
  rv32_mem n m t /\ w2n (e : word64) + 8 <= n ==> nov ((31 >< 0) e + rx t A1) 4w
Proof
  rw [rv32_mem_def] >> `w2n e < 2 ** 32` by fs [] >> simp [lo_w2n] >> irule nov_lt >>
  simp [wordsTheory.WORD_LO, wordsTheory.WORD_LS, wordsTheory.word_add_def, wordsTheory.w2n_n2w] >>
  `w2n e + w2n (rx t A1) < 4294967296` by fs [] >> simp []
QED

Theorem al_bits[local]:
  !a : word32. (naturally_aligned a 4 <=> (1 >< 0) a = (0w : word2)) /\ (naturally_aligned a 2 <=> (0 >< 0) a = (0w : word1)) /\
               naturally_aligned a 1
Proof
  Cases >> simp [naturally_aligned_def, wordsTheory.word_extract_n2w, bitTheory.BITS_THM, wordsTheory.n2w_11]
QED

Theorem al4[local]:
  !a : word32. naturally_aligned a 4 ==> naturally_aligned (a + 4w) 4
Proof
  rewrite_tac [al_bits] >> BBLAST_TAC
QED

Theorem lo_add[local]:
  !x : word64 off : word32. (31 >< 0) x + off = (31 >< 0) (x + sw2sw off) : word32
Proof
  BBLAST_TAC
QED

(* ---- Loads and stores, at an aligned address ---- *)

(* How aligned an access must be: RV32 reads 8 bytes as two words. *)
Definition acc_align_def:
  acc_align W8 = 1n /\ acc_align W16 = 2 /\ acc_align W32 = 4 /\ acc_align W64 = 4
End

Definition load_code_def:
  load_code W8 (dl, dh) bl off = addr_code bl off ++ [Load LBU dl S1 0w; mv dh 0w] /\
  load_code W16 (dl, dh) bl off = addr_code bl off ++ [Load LHU dl S1 0w; mv dh 0w] /\
  load_code W32 (dl, dh) bl off = addr_code bl off ++ [Load LW dl S1 0w; mv dh 0w] /\
  load_code W64 (dl, dh) bl off = addr_code bl off ++ [Load LW dl S1 0w; Load LW dh S1 4w]
End

Definition store_code_def:
  store_code W8 (al, ah) bl off = addr_code bl off ++ [Store SB S1 al 0w] /\
  store_code W16 (al, ah) bl off = addr_code bl off ++ [Store SH S1 al 0w] /\
  store_code W32 (al, ah) bl off = addr_code bl off ++ [Store SW S1 al 0w] /\
  store_code W64 (al, ah) bl off = addr_code bl off ++ [Store SW S1 al 0w; Store SW S1 ah 4w]
End

val rd4 = EVAL ``rd_mem m a 4`` |> SIMP_RULE (srw_ss()) [GSYM wordsTheory.WORD_ADD_ASSOC];
val rd2 = EVAL ``rd_mem m a 2`` |> SIMP_RULE (srw_ss()) [GSYM wordsTheory.WORD_ADD_ASSOC];
val rd1 = EVAL ``rd_mem m a 1``;
val ld8 = EVAL ``load_le m a 8`` |> SIMP_RULE arith_ss [GSYM arithmeticTheory.ADD_ASSOC];
val ld4 = EVAL ``load_le m a 4`` |> SIMP_RULE arith_ss [GSYM arithmeticTheory.ADD_ASSOC];
val ld2 = EVAL ``load_le m a 2`` |> SIMP_RULE arith_ss [GSYM arithmeticTheory.ADD_ASSOC];
val ld1 = EVAL ``load_le m a 1`` |> SIMP_RULE arith_ss [GSYM arithmeticTheory.ADD_ASSOC];
val sw4 = EVAL ``sw2sw (4w : word12) : word32``;

Theorem nov0[local]:
  nov a 0w /\ sw2sw (0w : word12) = 0w : word32 /\ sw2sw (4w : word12) = 4w : word32
Proof
  simp [nov_def] >> EVAL_TAC
QED

Theorem al4b[local]:
  !a : word32. (1 >< 0) a = (0w : word2) ==> (1 >< 0) (a + 4w) = (0w : word2)
Proof
  BBLAST_TAC
QED

(* Byte j of the access, for j < nb, as the code reads it, from rv32_mem. *)
fun bytes_tac nb =
  map_every (fn j => sg `t.mem ((31 >< 0) (x + sw2sw off) + rx t A1 + n2w ^(numSyntax.term_of_int j)) =
                         m (w2n (x + sw2sw off) + ^(numSyntax.term_of_int j))`
                       >- (irule mem_byte >> qpat_assum `w2n _ + _ <= _` (irule_at Any) >> simp [])) (List.tabulate (nb, I));

(* The address as one name, so that the simplifier leaves it alone. *)
val ad_tac =
  qabbrev_tac `ad = (31 >< 0) (x + sw2sw off) + rx t A1` >>
  qpat_x_assum `rx t1 S1 = _` (assume_tac o SIMP_RULE (srw_ss()) [] o REWRITE_RULE [rx_def]) >>
  qpat_x_assum `naturally_aligned _ _` (assume_tac o SIMP_RULE (srw_ss()) [al_bits]) >>
  qpat_x_assum `t.mem (_ + 0w) = _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  TRY (qpat_x_assum `rx t bl = _` kall_tac) >> imp_res_tac al4b;

fun acc_pre nb =
  PairCases_on `d` >> strip_tac >>
  mp_tac (Q.SPECL [`bl`, `R`, `C`, `off`, `t`, `x`] addr_correct) >> impl_tac >- simp [] >> strip_tac >>
  (if nb = 8 then sg `nov ((31 >< 0) (x + sw2sw off) + rx t A1) 4w` >- metis_tac [nov4] else ALL_TAC) >>
  bytes_tac nb >> ad_tac;

val load_fin =
  gvs [pr_ok_def] >> rw [combinTheory.APPLY_UPDATE_THM] >>
  FIRST [BBLAST_TAC >> NO_TAC, qpat_x_assum `!r. ~scratch r ==> _` (qspec_then `r` mp_tac) >> simp [scratch_def, rx_def]];

fun load_tac nb rd ld =
  acc_pre nb >>
  simp ([load_code_def, lseq_append, rd, ld, lop_ext_def, lop_bytes_def, al_bits, holds_def, kept_def, nov0] @ run_rw) >> load_fin;

Theorem load_correct:
  pr_ok d /\ FST d <> A1 /\ SND d <> A1 /\ ~scratch bl /\ rx t bl = (31 >< 0) (x : word64) /\ rv32_mem n m t /\
  w2n (x + sw2sw off) + width_bytes wd <= n /\ naturally_aligned ((31 >< 0) (x + sw2sw off) + rx t A1) (acc_align wd) ==>
  ?t'. lseq R C (load_code wd d bl off) t = SOME t' /\ holds t' d (load_le m (w2n (x + sw2sw off)) (width_bytes wd)) /\ kept t t' d
Proof
  Cases_on `wd` >> rewrite_tac [load_code_def, width_bytes_def, acc_align_def]
  >- load_tac 1 rd1 ld1
  >- load_tac 2 rd2 ld2
  >- load_tac 4 rd4 ld4
  >> load_tac 8 rd4 ld8
QED


(* ---- What a store writes ---- *)

Theorem wr_mem_at[local]:
  !nb m a v j. j < nb /\ nb <= 4 ==> wr_mem m a nb v (a + n2w j) = w2w (v >>> (8 * j))
Proof
  Induct >- simp [] >> rewrite_tac [wr_mem_def] >> rpt strip_tac >> Cases_on `j`
  >- (simp [] >> `wr_mem ((a =+ w2w v) m) (a + 1w) nb (v >>> 8) a = ((a =+ w2w v) m) a`
        suffices_by simp [combinTheory.APPLY_UPDATE_THM] >>
      irule wr_mem_out >> rpt strip_tac >>
      `a + 1w + n2w j = a + n2w (SUC j)` by simp [pc_arith] >>
      `n2w (SUC j) <> (0w : word32)` by simp [wordsTheory.n2w_11] >>
      metis_tac [wordsTheory.WORD_ADD_INV_0_EQ])
  >> rewrite_tac [pc_arith] >> first_x_assum (qspecl_then [`(a =+ w2w v) m`, `a + 1w`, `v >>> 8`, `n`] mp_tac) >>
  impl_tac >- fs [] >> simp [wordsTheory.LSR_ADD, arithmeticTheory.MULT_SUC]
QED


(* A write of the low nb bytes of w at e, through the code's address, is NTL's mem_write of v there. *)
Theorem wr_rel[local]:
  w2n a1 + n <= dimword (:32) /\ (!k. k < n ==> tm (a1 + n2w k) = m k) /\ w2n (e : word64) + nb <= n /\ 0 < nb /\ nb <= 4 /\
  (!j. j < nb ==> byte_of v j = w2w (w >>> (8 * j))) ==>
  !k. k < n ==> wr_mem tm ((31 >< 0) e + a1) nb w (a1 + n2w k) = mem_write m (w2n e) nb v k
Proof
  rpt strip_tac >> `w2n e < 2 ** 32` by fs [] >>
  `(31 >< 0) e = n2w (w2n e) : word32` by (irule lo_w2n >> asm_rewrite_tac []) >>
  `(31 >< 0) e + a1 = a1 + n2w (w2n e)` by (asm_rewrite_tac [] >> CONV_TAC wordsLib.WORD_ARITH_CONV) >>
  pop_assum SUBST1_TAC >> rw [mem_write_def]
  >- (`a1 + n2w k = a1 + n2w (w2n e) + n2w (k - w2n e)` by
        (rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> simp []) >>
      pop_assum SUBST1_TAC >> simp [wr_mem_at])
  >> `wr_mem tm (a1 + n2w (w2n e)) nb w (a1 + n2w k) = tm (a1 + n2w k)` suffices_by simp [] >>
  irule wr_mem_out >> rpt strip_tac >>
  `k < 4294967296 /\ w2n e + j < 4294967296` by fs [] >>
  qpat_x_assum `a1 + n2w k = _` mp_tac >>
  rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11] >>
  simp []
QED


Theorem mem_write_8[local]:
  mem_write (mem_write m a 4 v) (a + 4) 4 (v >>> 32) = mem_write m a 8 v
Proof
  rw [FUN_EQ_THM, mem_write_def, byte_of_def, wordsTheory.LSR_ADD] >> rw [] >>
  TRY (`8 * (x - (a + 4)) + 32 = 8 * (x - a)` by decide_tac >> simp []) >> fs []
QED

Theorem bytes_lo[local]:
  !v : word64. (!j. j < 4 ==> byte_of v j = w2w (((31 >< 0) v : word32) >>> (8 * j))) /\
               (!j. j < 2 ==> byte_of v j = w2w (((31 >< 0) v : word32) >>> (8 * j))) /\
               (!j. j < 1 ==> byte_of v j = w2w (((31 >< 0) v : word32) >>> (8 * j))) /\
               (!j. j < 4 ==> byte_of (v >>> 32) j = w2w (((63 >< 32) v : word32) >>> (8 * j)))
Proof
  rpt conj_tac >> rpt strip_tac >> `j = 0 \/ j = 1 \/ j = 2 \/ j = 3` by (pop_assum mp_tac >> DECIDE_TAC) >>
  gvs [byte_of_def] >> BBLAST_TAC
QED


(* The state after a store of the low nb bytes of w, when v's bytes are w's. *)
Theorem store_rel[local]:
  rv32_mem n m t /\ t1.x A1 = t.x A1 /\ w2n (e : word64) + nb <= n /\ 0 < nb /\ nb <= 4 /\
  (!j. j < nb ==> byte_of v j = w2w (w >>> (8 * j))) ==>
  rv32_mem n (mem_write m (w2n e) nb v) (t1 with <| pc := p ; mem := wr_mem t.mem ((31 >< 0) e + rx t A1) nb w |>)
Proof
  strip_tac >> fs [rv32_mem_def, rx_def] >> rpt strip_tac >>
  mp_tac (Q.INST [`a1` |-> `t.x A1`, `tm` |-> `t.mem`] wr_rel) >> simp []
QED

Theorem lo_add4[local]:
  !e : word64 a. (31 >< 0) e + a + 4w = (31 >< 0) (e + 4w) + a : word32
Proof
  BBLAST_TAC
QED

Theorem store_rel8[local]:
  rv32_mem n m t /\ t1.x A1 = t.x A1 /\ w2n (e : word64) + 8 <= n ==>
  rv32_mem n (mem_write m (w2n e) 8 v)
    (t1 with <| pc := p ;
                mem := wr_mem (wr_mem t.mem ((31 >< 0) e + rx t A1) 4 ((31 >< 0) v)) ((31 >< 0) e + rx t A1 + 4w) 4 ((63 >< 32) v) |>)
Proof
  strip_tac >>
  `rv32_mem n (mem_write m (w2n e) 4 v) (t1 with <| pc := p ; mem := wr_mem t.mem ((31 >< 0) e + rx t A1) 4 ((31 >< 0) v) |>)`
    by (irule store_rel >> simp [bytes_lo]) >>
  `w2n (e + 4w) = w2n e + 4` by (simp [wordsTheory.word_add_def] >> fs [rv32_mem_def]) >>
  qmatch_asmsub_abbrev_tac `rv32_mem n m1 t2` >>
  `rv32_mem n (mem_write m1 (w2n (e + 4w)) 4 (v >>> 32))
     (t1 with <| pc := p ; mem := wr_mem t2.mem ((31 >< 0) (e + 4w) + rx t2 A1) 4 ((63 >< 32) v) |>)`
    by (irule store_rel >> simp [bytes_lo, Abbr `t2`]) >>
  gvs [Abbr `m1`, Abbr `t2`, mem_write_8, rx_def, lo_add4]
QED


(* The bytes a store writes are outside R, where the code is. *)
Theorem rout[local]:
  rv32_mem n m t /\ w2n (e : word64) + nb <= n /\ (!k. k < n ==> ~R (rx t A1 + n2w k)) ==>
  !j. j < nb ==> ~R ((31 >< 0) e + rx t A1 + n2w j)
Proof
  rpt strip_tac >> drule_all addr_k >> strip_tac >> metis_tac []
QED

Theorem rout4[local]:
  (!j. j < 8 ==> ~R ((a : word32) + n2w j)) ==> !j. j < 4 ==> ~R (a + n2w j + 4w)
Proof
  rpt strip_tac >> `a + n2w j + 4w = a + n2w (j + 4)` by (rewrite_tac [GSYM wordsTheory.word_add_n2w] >> CONV_TAC wordsLib.WORD_ARITH_CONV) >>
  fs [] >> first_x_assum (qspec_then `j + 4` mp_tac) >> simp []
QED

fun store_pre nb =
  PairCases_on `d` >> strip_tac >>
  mp_tac (Q.SPECL [`bl`, `R`, `C`, `off`, `t`, `x`] addr_correct) >> impl_tac >- simp [] >> strip_tac >>
  imp_res_tac rout >> (if nb = 8 then imp_res_tac nov4 else ALL_TAC) >>
  `t1.x d0 = (31 >< 0) v /\ t1.x d1 = (63 >< 32) v /\ t1.x A1 = t.x A1 /\ d0 <> 0w /\ d1 <> 0w` by
    (fs [holds_def, pr_ok_def, rx_def] >>
     qpat_x_assum `!r. ~scratch r ==> _` (fn th => map_every (fn q => mp_tac (Q.SPEC q th)) [`d0`, `d1`, `A1`]) >>
     simp [scratch_def, rx_def]) >>
  qabbrev_tac `ad = (31 >< 0) (x + sw2sw off) + rx t A1` >>
  qpat_x_assum `rx t1 S1 = _` (assume_tac o SIMP_RULE (srw_ss()) [] o REWRITE_RULE [rx_def]) >>
  qpat_x_assum `naturally_aligned _ _` (assume_tac o SIMP_RULE (srw_ss()) [al_bits]) >> imp_res_tac al4b >> imp_res_tac rout4;

val store_fin =
  rpt conj_tac >>
  FIRST [qpat_x_assum `!j. j < 1 ==> _` (qspec_then `0` mp_tac) >> simp [] >> NO_TAC,
         qunabbrev_tac `ad` >> irule store_rel8 >> simp [rx_def] >> NO_TAC,
         qunabbrev_tac `ad` >> irule store_rel >> simp [bytes_lo, rx_def] >> NO_TAC,
         rw [] >> qpat_x_assum `!r. ~scratch r ==> _` (qspec_then `r` mp_tac) >> simp [scratch_def, rx_def] >> NO_TAC];

(* NStore wd a b imm, once its check has passed, at an aligned address outside the code: the instance's memory is mem_write's. *)
Theorem store_correct:
  pr_ok d /\ ~scratch bl /\ rx t bl = (31 >< 0) (x : word64) /\ holds t d v /\ rv32_mem n m t /\
  w2n (x + sw2sw off) + width_bytes wd <= n /\ naturally_aligned ((31 >< 0) (x + sw2sw off) + rx t A1) (acc_align wd) /\
  (!k. k < n ==> ~R (rx t A1 + n2w k)) ==>
  ?t'. lseq R C (store_code wd d bl off) t = SOME t' /\ rv32_mem n (mem_write m (w2n (x + sw2sw off)) (width_bytes wd) v) t' /\
       !r. ~scratch r ==> rx t' r = rx t r
Proof
  Cases_on `wd` >> rewrite_tac [store_code_def, width_bytes_def, acc_align_def] >>
  FIRST (map (fn nb => store_pre nb >> simp ([store_code_def, lseq_append, sop_bytes_def, al_bits, nov0] @ run_rw) >>
                       store_fin >> NO_TAC) [1, 2, 4, 8])
QED

(* The access code goes on to the next instruction, so lseq_run applies to it. *)
Theorem acc_flows:
  EVERY flows (addr_code bl off) /\ EVERY flows (load_code wd d bl off) /\ EVERY flows (store_code wd d bl off)
Proof
  PairCases_on `d` >> Cases_on `wd` >>
  simp [addr_code_def, li32_code_def, load_code_def, store_code_def, flows_def, plain_def, mv_def]
QED

Theorem acc_len:
  LENGTH (addr_code bl off) = 5 /\ LENGTH (load_code wd d bl off) = 7 /\
  LENGTH (store_code wd d bl off) = if wd = W64 then 7 else 6
Proof
  PairCases_on `d` >> Cases_on `wd` >> simp [addr_code_def, li32_code_def, load_code_def, store_code_def]
QED


(* ---- Spills: VM registers 8 to 15, in the register block ---- *)

Overload A0 = ``10w : word5``

(* The register block's address: the low word of k's slot at offset 32. *)
Definition blk_def:
  blk t = rd_mem t.mem (rx t A0 + 32w) 4
End

(* What L3 needs of k and of the block: word-aligned, and no offset the code uses takes an address across 2^31. *)
Definition blk_ok_def:
  blk_ok t <=> naturally_aligned (rx t A0) 4 /\ nov (rx t A0) 32w /\ naturally_aligned (blk t) 4 /\ !k. k < 128 ==> nov (blk t) (n2w k)
End

(* VM register 8 + j to and from a pair: the block's address into S1, then a word for each half. *)
Definition spill_ld_code_def:
  spill_ld_code (l, h) j = [Load LW S1 A0 32w; Load LW l S1 (n2w (8 * j)); Load LW h S1 (n2w (8 * j + 4))]
End

Definition spill_st_code_def:
  spill_st_code (l, h) j = [Load LW S1 A0 32w; Store SW S1 l (n2w (8 * j)); Store SW S1 h (n2w (8 * j + 4))]
End

Theorem off_sw[local]:
  j < 16 ==> sw2sw (n2w (8 * j) : word12) = (n2w (8 * j) : word32) /\ sw2sw (n2w (8 * j + 4) : word12) = (n2w (8 * j + 4) : word32)
Proof
  strip_tac >> `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/ j = 10 \/ j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/ j = 15` by DECIDE_TAC >> gvs [] >> EVAL_TAC
QED

Theorem al8[local]:
  !a : word32 j. naturally_aligned a 4 /\ j < 16 ==>
    naturally_aligned (a + 32w) 4 /\ naturally_aligned (a + n2w (8 * j)) 4 /\ naturally_aligned (a + n2w (8 * j + 4)) 4
Proof
  rpt gen_tac >> strip_tac >> `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/ j = 10 \/ j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/ j = 15` by DECIDE_TAC >> gvs [] >>
  pop_assum mp_tac >> rewrite_tac [al_bits] >> BBLAST_TAC
QED

val sp_pre =
  PairCases_on `d` >> rw [blk_ok_def] >> imp_res_tac off_sw >>
  `naturally_aligned (rx t A0 + 32w) 4` by metis_tac [al8] >>
  `naturally_aligned (blk t + n2w (8 * j)) 4 /\ naturally_aligned (blk t + n2w (8 * j + 4)) 4` by metis_tac [al8] >>
  `nov (blk t) (n2w (8 * j)) /\ nov (blk t) (n2w (8 * j + 4))` by (conj_tac >> first_x_assum irule >> DECIDE_TAC) >>
  qpat_x_assum `!k. k < 128 ==> _` kall_tac >>
  fs [blk_def, rx_def, pr_ok_def] >> qabbrev_tac `b = rd_mem t.mem (t.x 10w + 32w) 4`;

Theorem spill_ld_correct:
  j < 16 /\ blk_ok t /\ A0 IN C /\ pr_ok d /\ FST d <> A0 /\ SND d <> A0 ==>
  ?t'. lseq R C (spill_ld_code d j) t = SOME t' /\
       rx t' (FST d) = rd_mem t.mem (blk t + n2w (8 * j)) 4 /\ rx t' (SND d) = rd_mem t.mem (blk t + n2w (8 * j + 4)) 4 /\
       kept t t' d /\ (!r. r <> FST d /\ r <> SND d /\ r <> S1 ==> rx t' r = rx t r)
Proof
  sp_pre >> simp ([spill_ld_code_def, lop_ext_def, lop_bytes_def, kept_def] @ run_rw) >>
  simp [combinTheory.APPLY_UPDATE_THM] >> rw [] >> gvs [combinTheory.APPLY_UPDATE_THM]
QED

(* The block's bytes for the slot must be outside R, where the code is. *)
Theorem spill_st_correct:
  j < 16 /\ blk_ok t /\ A0 IN C /\ pr_ok d /\
  (!k. k < 4 ==> ~R (blk t + n2w k + n2w (8 * j)) /\ ~R (blk t + n2w k + n2w (8 * j + 4))) ==>
  ?t'. lseq R C (spill_st_code d j) t = SOME t' /\
       t'.mem = wr_mem (wr_mem t.mem (blk t + n2w (8 * j)) 4 (rx t (FST d))) (blk t + n2w (8 * j + 4)) 4 (rx t (SND d)) /\
       !r. r <> S1 ==> rx t' r = rx t r
Proof
  sp_pre >> simp ([spill_st_code_def, lop_ext_def, lop_bytes_def, sop_bytes_def] @ run_rw) >>
  simp [combinTheory.APPLY_UPDATE_THM] >> rw [] >> gvs [combinTheory.APPLY_UPDATE_THM]
QED

(* ---- Loads and stores at any address, a byte at a time ---- *)

(* An access the check has not found aligned: lbu, then shifted and or-ed in, for each further byte; a store takes each byte with srli
   and stores it with sb. A byte access is always aligned. *)

Definition ldb_def:
  ldb r (q : num) k = [Load LBU S2 S1 (n2w (q + k)); Shift SLLI S2 S2 (n2w (8 * k)); Op OR r r S2]
End

Definition ld2_code_def:
  ld2_code r q = Load LBU r S1 (n2w q) :: ldb r q 1
End

Definition ld4_code_def:
  ld4_code r q = Load LBU r S1 (n2w q) :: ldb r q 1 ++ ldb r q 2 ++ ldb r q 3
End

Definition stb_def:
  stb r (q : num) k = [Shift SRLI S2 r (n2w (8 * k)); Store SB S1 S2 (n2w (q + k))]
End

Definition st2_code_def:
  st2_code r q = Store SB S1 r (n2w q) :: stb r q 1
End

Definition st4_code_def:
  st4_code r q = Store SB S1 r (n2w q) :: stb r q 1 ++ stb r q 2 ++ stb r q 3
End

Definition load_ub_code_def:
  load_ub_code W8 d bl off = load_code W8 d bl off /\
  load_ub_code W16 (dl, dh) bl off = addr_code bl off ++ ld2_code dl 0 ++ [mv dh 0w] /\
  load_ub_code W32 (dl, dh) bl off = addr_code bl off ++ ld4_code dl 0 ++ [mv dh 0w] /\
  load_ub_code W64 (dl, dh) bl off = addr_code bl off ++ ld4_code dl 0 ++ ld4_code dh 4
End

Definition store_ub_code_def:
  store_ub_code W8 d bl off = store_code W8 d bl off /\
  store_ub_code W16 (al, ah) bl off = addr_code bl off ++ st2_code al 0 /\
  store_ub_code W32 (al, ah) bl off = addr_code bl off ++ st4_code al 0 /\
  store_ub_code W64 (al, ah) bl off = addr_code bl off ++ st4_code al 0 ++ st4_code ah 4
End

Theorem nov_j[local]:
  !a : word32 j. j < 8 /\ (a <+ n2w (2147483648 - j) \/ 0x80000000w <=+ a /\ a <+ n2w (4294967296 - j)) ==> nov a (n2w j)
Proof
  rpt gen_tac >> strip_tac >> `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/ j = 10 \/ j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/ j = 15` by DECIDE_TAC >>
  gvs [] >> rewrite_tac [nov_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem nov_acc[local]:
  rv32_mem n m t /\ w2n (e : word64) + nb <= n /\ j < nb /\ nb <= 8 ==> nov ((31 >< 0) e + rx t A1) (n2w j)
Proof
  rewrite_tac [rv32_mem_def] >> rpt strip_tac >> (Cases_on `j = 0` >- simp [nov0]) >>
  `w2n e < 2 ** 32` by fs [] >> simp [lo_w2n] >> irule nov_j >>
  `(4294967296 - j) MOD 4294967296 = 4294967296 - j /\ (2147483648 - j) MOD 4294967296 = 2147483648 - j` by simp [] >>
  simp [wordsTheory.WORD_LO, wordsTheory.WORD_LS, wordsTheory.word_add_def, wordsTheory.w2n_n2w] >>
  `w2n e + w2n (rx t A1) < 4294967296` by fs [] >> simp [] >>
  fs [wordsTheory.dimword_32] >> rpt (qpat_x_assum `!k. _` kall_tac) >> rpt (pop_assum mp_tac) >> DECIDE_TAC
QED

val sw8 = LIST_CONJ (map (fn j => EVAL ``sw2sw (n2w ^(numSyntax.term_of_int j) : word12) : word32``) [1, 2, 3, 4, 5, 6, 7]);

fun nov_tac nb =
  map_every (fn j => sg `nov ((31 >< 0) (x + sw2sw off) + rx t A1) (n2w ^(numSyntax.term_of_int j))`
                       >- (mp_tac (Q.INST [`nb` |-> `^(numSyntax.term_of_int nb)`, `j` |-> `^(numSyntax.term_of_int j)`, `e` |-> `x + sw2sw (off : word32)`] nov_acc) >>
                           simp []))
            (List.tabulate (nb, I));

val ad_ub_tac =
  qabbrev_tac `ad = (31 >< 0) (x + sw2sw off) + rx t A1` >>
  qpat_x_assum `rx t1 S1 = _` (assume_tac o SIMP_RULE (srw_ss()) [] o REWRITE_RULE [rx_def]) >>
  qpat_x_assum `t.mem (_ + 0w) = _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_x_assum `nov _ 0w` kall_tac >>
  TRY (qpat_x_assum `rx t bl = _` kall_tac);

fun ub_pre nb =
  PairCases_on `d` >> strip_tac >>
  mp_tac (Q.SPECL [`bl`, `R`, `C`, `off`, `t`, `x`] addr_correct) >> impl_tac >- simp [] >> strip_tac >>
  nov_tac nb >> bytes_tac nb >> ad_ub_tac;

fun ub_load nb ld =
  ub_pre nb >>
  simp ([load_ub_code_def, ld2_code_def, ld4_code_def, ldb_def, lseq_append, rich_listTheory.FOLDL_APPEND, rd1, ld, nov0, pr_ok_def, lop_ext_def, lop_bytes_def,
         al_bits, holds_def, kept_def, sw8] @ run_rw) >> load_fin;

(* The same, at any address, a byte at a time. *)
Theorem load_ub_correct:
  pr_ok d /\ FST d <> A1 /\ SND d <> A1 /\ ~scratch bl /\ rx t bl = (31 >< 0) (x : word64) /\ rv32_mem n m t /\
  w2n (x + sw2sw off) + width_bytes wd <= n ==>
  ?t'. lseq R C (load_ub_code wd d bl off) t = SOME t' /\ holds t' d (load_le m (w2n (x + sw2sw off)) (width_bytes wd)) /\ kept t t' d
Proof
  Cases_on `wd`
  >- (mp_tac (Q.INST [`wd` |-> `W8`] load_correct) >> simp [acc_align_def, al_bits, load_ub_code_def])
  >> rewrite_tac [width_bytes_def]
  >- ub_load 2 ld2
  >- ub_load 4 ld4
  >> ub_load 8 ld8
QED

(* store_rel and store_rel8 for any state whose memory is the write's. *)
Theorem store_rel_any[local]:
  rv32_mem n m t /\ t'.x A1 = t.x A1 /\ t'.mem = wr_mem t.mem ((31 >< 0) e + rx t A1) nb w /\ w2n (e : word64) + nb <= n /\
  0 < nb /\ nb <= 4 /\ (!j. j < nb ==> byte_of v j = w2w (w >>> (8 * j))) ==>
  rv32_mem n (mem_write m (w2n e) nb v) t'
Proof
  strip_tac >> `t' = t' with <| pc := t'.pc ; mem := wr_mem t.mem ((31 >< 0) e + rx t A1) nb w |>`
    by simp [rv32_component_equality] >>
  pop_assum SUBST1_TAC >> irule store_rel >> simp []
QED

Theorem store_rel8_any[local]:
  rv32_mem n m t /\ t'.x A1 = t.x A1 /\ w2n (e : word64) + 8 <= n /\
  t'.mem = wr_mem (wr_mem t.mem ((31 >< 0) e + rx t A1) 4 ((31 >< 0) v)) ((31 >< 0) e + rx t A1 + 4w) 4 ((63 >< 32) v) ==>
  rv32_mem n (mem_write m (w2n e) 8 v) t'
Proof
  strip_tac >>
  `t' = t' with <| pc := t'.pc ; mem := wr_mem (wr_mem t.mem ((31 >< 0) e + rx t A1) 4 ((31 >< 0) v)) ((31 >< 0) e + rx t A1 + 4w) 4 ((63 >< 32) v) |>`
    by simp [rv32_component_equality] >>
  pop_assum SUBST1_TAC >> irule store_rel8 >> simp []
QED

val wr1 = EVAL ``wr_mem m a 1 v``;
val wr2 = EVAL ``wr_mem m a 2 v`` |> SIMP_RULE (srw_ss()) [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.LSR_ADD];
val wr4 = EVAL ``wr_mem m a 4 v`` |> SIMP_RULE (srw_ss()) [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.LSR_ADD];

fun ub_store_pre nb =
  PairCases_on `d` >> strip_tac >>
  mp_tac (Q.SPECL [`bl`, `R`, `C`, `off`, `t`, `x`] addr_correct) >> impl_tac >- simp [] >> strip_tac >>
  imp_res_tac rout >> nov_tac nb >>
  `t1.x d0 = (31 >< 0) v /\ t1.x d1 = (63 >< 32) v /\ t1.x A1 = t.x A1 /\ d0 <> 0w /\ d1 <> 0w` by
    (fs [holds_def, pr_ok_def, rx_def] >>
     qpat_x_assum `!r. ~scratch r ==> _` (fn th => map_every (fn q => mp_tac (Q.SPEC q th)) [`d0`, `d1`, `A1`]) >>
     simp [scratch_def, rx_def]) >>
  qabbrev_tac `ad = (31 >< 0) (x + sw2sw off) + rx t A1` >>
  qpat_x_assum `rx t1 S1 = _` (assume_tac o SIMP_RULE (srw_ss()) [] o REWRITE_RULE [rx_def]) >>
  qpat_x_assum `nov _ 0w` kall_tac >> qpat_x_assum `pr_ok _` (strip_assume_tac o REWRITE_RULE [pr_ok_def]) >>
  `~R ad` by (qpat_x_assum `!j. j < _ ==> ~R (ad + _)` (qspec_then `0` mp_tac) >> simp []);

fun ub_store nb =
  ub_store_pre nb >>
  simp ([store_ub_code_def, st2_code_def, st4_code_def, stb_def, lseq_append, rich_listTheory.FOLDL_APPEND, wr1, nov0, sop_bytes_def,
         al_bits, sw8] @ run_rw) >>
  rpt conj_tac >>
  FIRST [qpat_x_assum `!j. j < _ ==> ~R _` (qspec_then `0` mp_tac) >> simp [] >> NO_TAC,
         qunabbrev_tac `ad` >> irule store_rel_any >> simp [bytes_lo] >> qexistsl_tac [`t`, `(31 >< 0) v`] >>
           simp [wr2, wr4, rx_def, combinTheory.APPLY_UPDATE_THM] >> NO_TAC,
         qunabbrev_tac `ad` >> irule store_rel8_any >> simp [] >> qexists_tac `t` >>
           simp [wr4, rx_def, combinTheory.APPLY_UPDATE_THM] >> NO_TAC,
         rw [] >> qpat_x_assum `!r. ~scratch r ==> _` (qspec_then `r` mp_tac) >> simp [scratch_def, rx_def] >> NO_TAC];

(* The same, at any address, a byte at a time. *)
Theorem store_ub_correct:
  pr_ok d /\ ~scratch bl /\ rx t bl = (31 >< 0) (x : word64) /\ holds t d v /\ rv32_mem n m t /\
  w2n (x + sw2sw off) + width_bytes wd <= n /\ (!k. k < n ==> ~R (rx t A1 + n2w k)) ==>
  ?t'. lseq R C (store_ub_code wd d bl off) t = SOME t' /\ rv32_mem n (mem_write m (w2n (x + sw2sw off)) (width_bytes wd) v) t' /\
       !r. ~scratch r ==> rx t' r = rx t r
Proof
  Cases_on `wd`
  >- (mp_tac (Q.INST [`wd` |-> `W8`] store_correct) >> simp [acc_align_def, al_bits, store_ub_code_def])
  >> rewrite_tac [width_bytes_def]
  >- ub_store 2
  >- ub_store 4
  >> ub_store 8
QED

Theorem ub_flows:
  EVERY flows (load_ub_code wd d bl off) /\ EVERY flows (store_ub_code wd d bl off) /\ EVERY flows (spill_ld_code d j) /\
  EVERY flows (spill_st_code d j)
Proof
  PairCases_on `d` >> Cases_on `wd` >>
  simp [load_ub_code_def, store_ub_code_def, spill_ld_code_def, spill_st_code_def, ld2_code_def, ld4_code_def, ldb_def, st2_code_def,
        st4_code_def, stb_def, acc_flows, flows_def, plain_def, mv_def]
QED
