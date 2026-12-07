(* NTL to IA-32 (docs/design/translator-ia32.md): what each instruction the backend uses does, as HOL4's IA-32 model
   (examples/machine-code/instruction-set-models/x86) has it.

   abs ebp cr s is the part of a model state the code works on: the registers, eip, the flags, the 32 words of the register
   block at EBP, and memory outside the block with what of it can be read and written. cr is the code region: abs counts no
   byte of it as writable, so no instruction aexec allows can change the code. ins_step: an instruction whose bytes are at eip
   steps, by the model's X86_NEXT, to a state whose abs is what aexec (ia32InsScript.sml) says, with the register block still
   readable and writable, the code region's bytes as they were and the instruction cache as it was or empty (frame). x86_Lib's
   x86_step evaluates the model's decoder and semantics on each instruction's bytes, with displacements and immediates left as
   variables; each instance is proved from that, for every choice of registers. Only the instructions that use the register
   block (blk_ins) need EBP to hold ebp. *)
Theory ia32Step
Ancestors
  words ia32Ins x86_ x86_icache x86_seq_monad x86_opsem x86_ast x86_coretypes bit_list
Libs
  wordsLib blastLib x86_Lib dep_rewrite intLib

Definition inblk_def:
  inblk (ebp : word32) a <=> ?k. k < 128 /\ a = ebp + n2w k
End
Definition bytes_at_def:
  bytes_at s (a : word32) [] = T /\
  bytes_at s a (b :: bs) = (XREAD_INSTR a s = SOME b /\ bytes_at s (a + 1w) bs)
End
Definition blk_ok_def:
  blk_ok (ebp : word32) s <=> !k. k < 128 ==> CAN_XREAD_MEM (ebp + n2w k) s /\ CAN_XWRITE_MEM (ebp + n2w k) s
End
Definition xm_def:
  xm ((r,e,f,m,i) : x86_state) = m
End
Definition xi_def:
  xi ((r,e,f,m,i) : x86_state) = i
End
(* What a step leaves: the bytes of the code (cr, outside the block) as they were, and the instruction cache as it was or empty. *)
Definition frame_def:
  frame (ebp : word32) cr s t <=>
    (!a. cr a /\ ~inblk ebp a ==> xm t a = xm s a) /\ (!a. xi t a = xi s a \/ xi t a = NONE)
End
Definition abs_def:
  abs ebp cr s =
    <| R := (\r. XREAD_REG r s) ; E := XREAD_EIP s ; F := (\f. XREAD_EFLAG f s) ;
       B := (\j. if j < 32 then XREAD_MEM2_WORD (ebp + n2w (4 * j)) s else 0w) ;
       M := (\a. if inblk ebp a then 0w else XREAD_MEM2 a s) ;
       RD := (\a. ~inblk ebp a /\ CAN_XREAD_MEM a s) ; WR := (\a. ~inblk ebp a /\ ~cr a /\ CAN_XWRITE_MEM a s) |>
End
Theorem abs_proj:
  (abs ebp cr s).R = (\r. XREAD_REG r s) /\ (abs ebp cr s).E = XREAD_EIP s /\ (abs ebp cr s).F = (\f. XREAD_EFLAG f s) /\
  (j < 32 ==> (abs ebp cr s).B j = XREAD_MEM2_WORD (ebp + n2w (4 * j)) s)
Proof
  rw [abs_def]
QED
Theorem can_mem2:
  CAN_XWRITE_MEM c s ==>
  (CAN_XREAD_MEM a (XWRITE_MEM2 c x s) <=> CAN_XREAD_MEM a s) /\ (CAN_XWRITE_MEM a (XWRITE_MEM2 c x s) <=> CAN_XWRITE_MEM a s)
Proof
  PairCases_on `s` >>
  rw [CAN_XREAD_MEM, CAN_XWRITE_MEM, XWRITE_MEM2_def, combinTheory.APPLY_UPDATE_THM] >>
  Cases_on `a = c` >> fs [] >> Cases_on `s3 c` >> fs [] >> Cases_on `x'` >> fs []
QED
Theorem can_simple:
  (CAN_XREAD_MEM a (XWRITE_REG r w s) <=> CAN_XREAD_MEM a s) /\ (CAN_XWRITE_MEM a (XWRITE_REG r w s) <=> CAN_XWRITE_MEM a s) /\
  (CAN_XREAD_MEM a (XWRITE_EIP e s) <=> CAN_XREAD_MEM a s) /\ (CAN_XWRITE_MEM a (XWRITE_EIP e s) <=> CAN_XWRITE_MEM a s) /\
  (CAN_XREAD_MEM a (XWRITE_EFLAG f b s) <=> CAN_XREAD_MEM a s) /\
  (CAN_XWRITE_MEM a (XWRITE_EFLAG f b s) <=> CAN_XWRITE_MEM a s) /\
  (CAN_XREAD_MEM a (XCLEAR_ICACHE s) <=> CAN_XREAD_MEM a s) /\ (CAN_XWRITE_MEM a (XCLEAR_ICACHE s) <=> CAN_XWRITE_MEM a s)
Proof
  PairCases_on `s` >>
  rw [CAN_XREAD_MEM, CAN_XWRITE_MEM, XWRITE_REG_def, XWRITE_EIP_def, XWRITE_EFLAG_def, XCLEAR_ICACHE_def]
QED
Theorem abs_simple:
  abs ebp cr (XWRITE_REG r w s) = abs ebp cr s with R := (r =+ w) (abs ebp cr s).R /\
  abs ebp cr (XWRITE_EIP e s) = abs ebp cr s with E := e /\
  abs ebp cr (XWRITE_EFLAG f b s) = abs ebp cr s with F := (f =+ b) (abs ebp cr s).F /\
  abs ebp cr (XCLEAR_ICACHE s) = abs ebp cr s
Proof
  rw [abs_def, ast_component_equality, FUN_EQ_THM, XREAD_CLAUSES, combinTheory.APPLY_UPDATE_THM, can_simple,
      XREAD_MEM2_WORD_def] >>
  rw [] >> PairCases_on `s` >> fs [XREAD_MEM2_def, XCLEAR_ICACHE_def, XREAD_REG_def, XWRITE_REG_def, XREAD_EFLAG_def,
     XWRITE_EFLAG_def, combinTheory.APPLY_UPDATE_THM]
QED
Theorem sw2sw_small:
  k < 128 ==> sw2sw (n2w k : word8) = (n2w k : word32)
Proof
  strip_tac >>
  `!x : word8. x <+ 128w ==> sw2sw x = (w2w x : word32)` by BBLAST_TAC >>
  pop_assum (qspec_then `n2w k` mp_tac) >> simp [wordsTheory.WORD_LO, wordsTheory.w2w_def]
QED
Theorem addr_norm:
  (0w : word32) + a + n2w x + n2w y = a + n2w (x + y) /\ (0w : word32) + a + n2w x = a + n2w x /\
  (a : word32) + n2w x + n2w y = a + n2w (x + y)
Proof
  rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w, WORD_ADD_0]
QED
Theorem slot_ne:
  j < 32 /\ j' < 32 /\ u < 4 /\ u' < 4 ==>
  ((ebp : word32) + n2w (4 * j + u) = ebp + n2w (4 * j' + u') <=> j = j' /\ u = u')
Proof
  strip_tac >> rewrite_tac [WORD_EQ_ADD_LCANCEL, n2w_11] >>
  `4 * j + u < dimword (:32) /\ 4 * j' + u' < dimword (:32)` by simp [dimword_def] >>
  simp [arithmeticTheory.LESS_MOD] >> intLib.COOPER_TAC
QED
Theorem read_write_word:
  j < 32 /\ j' < 32 ==>
  XREAD_MEM2_WORD ((ebp : word32) + n2w (4 * j)) (XWRITE_MEM2_WORD (ebp + n2w (4 * j')) w s) =
  if j = j' then w else XREAD_MEM2_WORD (ebp + n2w (4 * j)) s
Proof
  strip_tac >> rewrite_tac [XREAD_MEM2_WORD_def, XWRITE_MEM2_WORD_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  asm_simp_tac std_ss [XREAD_CLAUSES, slot_ne] >> rw [] >>
  simp [word2bytes_thm, EL_thm, bit_listTheory.bytes2word_def] >> BBLAST_TAC
QED
Theorem read_over_word:
  XREAD_REG r (XWRITE_MEM2_WORD a w s) = XREAD_REG r s /\ XREAD_EIP (XWRITE_MEM2_WORD a w s) = XREAD_EIP s /\
  XREAD_EFLAG f (XWRITE_MEM2_WORD a w s) = XREAD_EFLAG f s
Proof
  rewrite_tac [XWRITE_MEM2_WORD_def, XREAD_CLAUSES]
QED
Theorem inblk_slot:
  j < 32 /\ u < 4 ==> inblk ebp (ebp + n2w (4 * j + u))
Proof
  rw [inblk_def] >> qexists_tac `4 * j + u` >> simp []
QED
Theorem read_word_other:
  (!u. u < 4 ==> a <> c + n2w u) ==> XREAD_MEM2 a (XWRITE_MEM2_WORD c w s) = XREAD_MEM2 a s
Proof
  rw [XWRITE_MEM2_WORD_def, XREAD_CLAUSES] >>
  first_x_assum (fn th => map_every (fn n => mp_tac (Q.SPEC n th)) [`0`, `1`, `2`, `3`]) >> simp [WORD_ADD_0]
QED
Theorem can_word:
  (!u. u < 4 ==> CAN_XWRITE_MEM (c + n2w u) s) ==>
  (CAN_XREAD_MEM a (XWRITE_MEM2_WORD c w s) <=> CAN_XREAD_MEM a s) /\
  (CAN_XWRITE_MEM a (XWRITE_MEM2_WORD c w s) <=> CAN_XWRITE_MEM a s)
Proof
  strip_tac >> first_assum (fn th => map_every (fn n => assume_tac (SIMP_RULE std_ss [WORD_ADD_0] (Q.SPEC n th))) [`0`, `1`, `2`, `3`]) >>
  fs [XWRITE_MEM2_WORD_def] >> simp [can_mem2]
QED
Theorem slot_inblk:
  j < 32 /\ ~inblk ebp c ==> !u. u < 4 ==> c <> (ebp : word32) + n2w (4 * j) + n2w u
Proof
  rewrite_tac [inblk_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >> rpt strip_tac >>
  qpat_x_assum `~_` mp_tac >> simp_tac std_ss [] >> qexists_tac `4 * j + u` >> asm_simp_tac arith_ss []
QED
Theorem abs_mem1:
  CAN_XWRITE_MEM c s /\ ~inblk ebp c ==>
  abs ebp cr (XWRITE_MEM2 c x s) = abs ebp cr s with M := (c =+ x) (abs ebp cr s).M
Proof
  strip_tac >> rewrite_tac [abs_def] >> simp_tac (srw_ss()) [FUN_EQ_THM] >>
  asm_simp_tac std_ss [can_mem2, XREAD_CLAUSES, combinTheory.APPLY_UPDATE_THM] >> conj_tac
  >- (rpt strip_tac >> COND_CASES_TAC >> simp_tac std_ss [] >> rewrite_tac [XREAD_MEM2_WORD_def] >>
      `!u. u < 4 ==> c <> ebp + n2w (4 * j) + n2w u` by metis_tac [slot_inblk] >>
      pop_assum (fn th => map_every (fn n => assume_tac (SIMP_RULE std_ss [WORD_ADD_0] (Q.SPEC n th))) [`0`, `1`, `2`, `3`]) >>
      asm_simp_tac std_ss [XREAD_CLAUSES, WORD_ADD_0])
  >> rpt strip_tac >> rpt COND_CASES_TAC >> fs []
QED
Theorem abs_wr1:
  (abs ebp cr s).WR c ==> abs ebp cr (XWRITE_MEM2 c b s) = wr1 (abs ebp cr s) c b
Proof
  simp_tac (srw_ss()) [abs_def] >> strip_tac >> drule_all abs_mem1 >> simp [abs_def, wr1_def]
QED
Theorem abs_mrw:
  ((abs ebp cr s).M a = if inblk ebp a then 0w else XREAD_MEM2 a s) /\
  ((abs ebp cr s).RD a <=> ~inblk ebp a /\ CAN_XREAD_MEM a s) /\
  ((abs ebp cr s).WR a <=> ~inblk ebp a /\ ~cr a /\ CAN_XWRITE_MEM a s)
Proof
  simp [abs_def]
QED
Theorem abs_wr4:
  wr_ok4 (abs ebp cr s) c ==> abs ebp cr (XWRITE_MEM2_WORD c w s) = wr4 (abs ebp cr s) c w
Proof
  rewrite_tac [wr_ok4_def, abs_mrw] >> strip_tac >>
  rewrite_tac [XWRITE_MEM2_WORD_def, WORD_ADD_0] >>
  asm_simp_tac std_ss [abs_mem1, can_mem2] >> simp_tac (srw_ss()) [wr4_def]
QED
Theorem abs_rd1:
  (abs ebp cr s).RD a ==> XREAD_MEM2 a s = (abs ebp cr s).M a /\ CAN_XREAD_MEM a s
Proof
  rewrite_tac [abs_mrw] >> strip_tac >> asm_rewrite_tac []
QED
Theorem abs_rd4:
  rd_ok4 (abs ebp cr s) a ==>
  XREAD_MEM2_WORD a s = rd4 (abs ebp cr s) a /\
  CAN_XREAD_MEM a s /\ CAN_XREAD_MEM (a + 1w) s /\ CAN_XREAD_MEM (a + 2w) s /\ CAN_XREAD_MEM (a + 3w) s
Proof
  rewrite_tac [rd_ok4_def, abs_mrw] >> strip_tac >> asm_simp_tac std_ss [XREAD_MEM2_WORD_def, rd4_def, abs_mrw, WORD_ADD_0]
QED
Theorem abs_wcan:
  (abs ebp cr s).WR a ==> CAN_XWRITE_MEM a s
Proof
  rw [abs_mrw]
QED
Theorem abs_wcan4:
  wr_ok4 (abs ebp cr s) a ==>
  CAN_XWRITE_MEM a s /\ CAN_XWRITE_MEM (a + 1w) s /\ CAN_XWRITE_MEM (a + 2w) s /\ CAN_XWRITE_MEM (a + 3w) s
Proof
  rw [wr_ok4_def, abs_mrw]
QED
Theorem blk_slot_can:
  blk_ok ebp s /\ j < 32 ==> !u. u < 4 ==>
    CAN_XREAD_MEM (ebp + n2w (4 * j) + n2w u) s /\ CAN_XWRITE_MEM (ebp + n2w (4 * j) + n2w u) s
Proof
  rewrite_tac [blk_ok_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >> rpt strip_tac >>
  first_x_assum (qspec_then `4 * j + u` mp_tac) >> asm_simp_tac arith_ss []
QED
Theorem abs_slot:
  blk_ok ebp s /\ j < 32 ==>
  abs ebp cr (XWRITE_MEM2_WORD (ebp + n2w (4 * j)) w s) = abs ebp cr s with B := (j =+ w) (abs ebp cr s).B
Proof
  strip_tac >> `!u. u < 4 ==> CAN_XWRITE_MEM (ebp + n2w (4 * j) + n2w u) s` by metis_tac [blk_slot_can] >>
  rewrite_tac [abs_def] >> simp_tac (srw_ss()) [FUN_EQ_THM] >>
  asm_simp_tac std_ss [can_word, read_over_word, combinTheory.APPLY_UPDATE_THM] >>
  conj_tac >- (rw [read_write_word] >> gvs [read_write_word]) >>
  rpt strip_tac >> COND_CASES_TAC >> simp_tac std_ss [] >> irule read_word_other >>
  rpt strip_tac >> gvs [inblk_def] >> first_x_assum (qspec_then `4 * j + u` mp_tac) >>
  simp_tac std_ss [GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp []
QED
Theorem frame_refl:
  frame ebp cr s s
Proof
  simp [frame_def]
QED
Theorem frame_trans:
  frame ebp cr s t /\ frame ebp cr t u ==> frame ebp cr s u
Proof
  rw [frame_def] >> metis_tac []
QED
Theorem frame_simple:
  frame ebp cr s (XWRITE_REG r w s) /\ frame ebp cr s (XWRITE_EIP e s) /\
  frame ebp cr s (XWRITE_EFLAG f b s) /\ frame ebp cr s (XCLEAR_ICACHE s)
Proof
  PairCases_on `s` >> simp [frame_def, xm_def, xi_def, XWRITE_REG_def, XWRITE_EIP_def, XWRITE_EFLAG_def,
    XCLEAR_ICACHE_def, X86_ICACHE_EMPTY_def]
QED
Theorem frame_mem:
  (cr c ==> inblk ebp c) ==> frame ebp cr s (XWRITE_MEM2 c x s)
Proof
  PairCases_on `s` >> rw [frame_def, xm_def, xi_def, XWRITE_MEM2_def, combinTheory.APPLY_UPDATE_THM] >> rw [] >> fs []
QED
Theorem frame_word:
  (!u. u < 4 ==> cr (c + n2w u) ==> inblk ebp (c + n2w u)) ==> frame ebp cr s (XWRITE_MEM2_WORD c w s)
Proof
  strip_tac >> first_assum (fn th => map_every (fn n => assume_tac (SIMP_RULE std_ss [WORD_ADD_0] (Q.SPEC n th))) [`0`, `1`, `2`, `3`]) >>
  rewrite_tac [XWRITE_MEM2_WORD_def, WORD_ADD_0] >>
  metis_tac [frame_mem, frame_trans]
QED
Theorem blk_simple:
  (blk_ok ebp (XWRITE_REG r w s) <=> blk_ok ebp s) /\ (blk_ok ebp (XWRITE_EIP e s) <=> blk_ok ebp s) /\
  (blk_ok ebp (XWRITE_EFLAG f b s) <=> blk_ok ebp s) /\ (blk_ok ebp (XCLEAR_ICACHE s) <=> blk_ok ebp s)
Proof
  simp [blk_ok_def, can_simple]
QED
Theorem blk_mem:
  CAN_XWRITE_MEM c s ==> (blk_ok ebp (XWRITE_MEM2 c x s) <=> blk_ok ebp s)
Proof
  simp [blk_ok_def, can_mem2]
QED
Theorem blk_word:
  (!u. u < 4 ==> CAN_XWRITE_MEM (c + n2w u) s) ==> (blk_ok ebp (XWRITE_MEM2_WORD c w s) <=> blk_ok ebp s)
Proof
  simp [blk_ok_def, can_word]
QED
Theorem ok4_upd:
  (wr_ok4 (A with R := x) c <=> wr_ok4 A c) /\ (wr_ok4 (A with E := e) c <=> wr_ok4 A c) /\
  (wr_ok4 (A with F := f) c <=> wr_ok4 A c) /\ (wr_ok4 (A with B := b) c <=> wr_ok4 A c) /\
  (rd_ok4 (A with R := x) c <=> rd_ok4 A c) /\ (rd_ok4 (A with E := e) c <=> rd_ok4 A c) /\
  (rd_ok4 (A with F := f) c <=> rd_ok4 A c) /\ (rd_ok4 (A with B := b) c <=> rd_ok4 A c)
Proof
  simp [wr_ok4_def, rd_ok4_def]
QED
Theorem lt4:
  (!u. u < 4 ==> P u) <=> P (0:num) /\ P 1 /\ P 2 /\ P 3
Proof
  eq_tac >- simp [] >> rpt strip_tac >>
  `u = 0 \/ u = 1 \/ u = 2 \/ u = 3` by decide_tac >> pop_assum strip_assume_tac >> rw []
QED
Theorem frame_wr4:
  frame ebp cr s u /\ wr_ok4 (abs ebp cr u) c ==> frame ebp cr s (XWRITE_MEM2_WORD c w u)
Proof
  rpt strip_tac >> irule frame_trans >> qexists_tac `u` >> asm_rewrite_tac [] >> irule frame_word >>
  fs [wr_ok4_def, abs_mrw] >> simp_tac std_ss [lt4, WORD_ADD_0] >> asm_rewrite_tac []
QED
Theorem frame_wr1:
  frame ebp cr s u /\ (abs ebp cr u).WR c ==> frame ebp cr s (XWRITE_MEM2 c x u)
Proof
  rpt strip_tac >> irule frame_trans >> qexists_tac `u` >> asm_rewrite_tac [] >> irule frame_mem >> fs [abs_mrw]
QED
Theorem frame_slot:
  frame ebp cr s u /\ j < 32 ==> frame ebp cr s (XWRITE_MEM2_WORD (ebp + n2w (4 * j)) w u)
Proof
  rpt strip_tac >> irule frame_trans >> qexists_tac `u` >> asm_rewrite_tac [] >> irule frame_word >>
  rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >> rpt strip_tac >> irule inblk_slot >> asm_rewrite_tac []
QED
Theorem frame_step:
  (frame ebp cr s u ==> frame ebp cr s (XWRITE_REG r w u)) /\
  (frame ebp cr s u ==> frame ebp cr s (XWRITE_EIP e u)) /\
  (frame ebp cr s u ==> frame ebp cr s (XWRITE_EFLAG f b u)) /\
  (frame ebp cr s u ==> frame ebp cr s (XCLEAR_ICACHE u))
Proof
  metis_tac [frame_trans, frame_simple]
QED
Theorem blk_wr4:
  wr_ok4 (abs ebp cr u) c ==> (blk_ok ebp (XWRITE_MEM2_WORD c w u) <=> blk_ok ebp u)
Proof
  strip_tac >> irule blk_word >> fs [wr_ok4_def, abs_mrw] >> simp_tac std_ss [lt4, WORD_ADD_0] >> asm_rewrite_tac []
QED
Theorem blk_wr1:
  (abs ebp cr u).WR c ==> (blk_ok ebp (XWRITE_MEM2 c x u) <=> blk_ok ebp u)
Proof
  strip_tac >> irule blk_mem >> fs [abs_mrw]
QED
Theorem blk_slot:
  blk_ok ebp u /\ j < 32 ==> blk_ok ebp (XWRITE_MEM2_WORD (ebp + n2w (4 * j)) w u)
Proof
  strip_tac >> `!u'. u' < 4 ==> CAN_XWRITE_MEM (ebp + n2w (4 * j) + n2w u') u` by metis_tac [blk_slot_can] >>
  metis_tac [blk_word]
QED
Theorem blk_can2:
  blk_ok ebp s /\ j < 32 ==>
  (!u. u < 4 ==> CAN_XREAD_MEM (ebp + n2w (4 * j + u)) s /\ CAN_XWRITE_MEM (ebp + n2w (4 * j + u)) s) /\
  CAN_XREAD_MEM (ebp + n2w (4 * j)) s /\ CAN_XWRITE_MEM (ebp + n2w (4 * j)) s
Proof
  rw [blk_ok_def]
QED
Theorem wr_proj:
  (wr4 A c w).R = A.R /\ (wr4 A c w).E = A.E /\ (wr4 A c w).F = A.F /\ (wr4 A c w).B = A.B /\
  (wr4 A c w).RD = A.RD /\ (wr4 A c w).WR = A.WR /\
  (wr1 A c b).R = A.R /\ (wr1 A c b).E = A.E /\ (wr1 A c b).F = A.F /\ (wr1 A c b).B = A.B /\
  (wr1 A c b).RD = A.RD /\ (wr1 A c b).WR = A.WR
Proof
  simp [wr4_def, wr1_def]
QED
Theorem ok4_wr:
  (wr_ok4 (wr4 A c w) a <=> wr_ok4 A a) /\ (rd_ok4 (wr4 A c w) a <=> rd_ok4 A a) /\
  (wr_ok4 (wr1 A c b) a <=> wr_ok4 A a) /\ (rd_ok4 (wr1 A c b) a <=> rd_ok4 A a)
Proof
  simp [wr4_def, wr1_def, wr_ok4_def, rd_ok4_def]
QED
Theorem blk_wc4:
  CAN_XWRITE_MEM c u /\ CAN_XWRITE_MEM (c + 1w) u /\ CAN_XWRITE_MEM (c + 2w) u /\ CAN_XWRITE_MEM (c + 3w) u ==>
  (blk_ok ebp (XWRITE_MEM2_WORD c w u) <=> blk_ok ebp u)
Proof
  strip_tac >> irule blk_word >> simp_tac std_ss [lt4, WORD_ADD_0] >> asm_rewrite_tac []
QED
Theorem abs_B:
  j < 32 ==> !ebp cr s. (abs ebp cr s).B j = XREAD_MEM2_WORD (ebp + n2w (4 * j)) s
Proof
  simp [abs_proj]
QED
Theorem scale_rw:
  n2w (2 ** w2n (0w : word2)) * (x : word32) = x /\ n2w (2 ** w2n (2w : word2)) * (x : word32) = 4w * x
Proof
  simp []
QED
Theorem wr_upd:
  wr4 (A with F := f) c w = wr4 A c w with F := f /\ wr4 (A with R := r) c w = wr4 A c w with R := r /\
  wr4 (A with E := e) c w = wr4 A c w with E := e /\ wr4 (A with B := b) c w = wr4 A c w with B := b /\
  wr1 (A with F := f) c x = wr1 A c x with F := f /\ wr1 (A with R := r) c x = wr1 A c x with R := r /\
  wr1 (A with E := e) c x = wr1 A c x with E := e /\ wr1 (A with B := b) c x = wr1 A c x with B := b
Proof
  simp [wr4_def, wr1_def]
QED

(* ---- The tactic for one instance ---- *)

val norm_rw = [scale_rw, GSYM WORD_ADD_ASSOC, word_add_n2w, WORD_ADD_0, arithmeticTheory.ADD_0];
val flag_rw = [pzs_def, arith_flags_def, logic_flags_def, carry_flags_def, erased_def, add_with_carry_out_def,
  sub_with_borrow_out_def, word_signed_overflow_add_def, word_signed_overflow_sub_def, bool2num_def];
val ins_rw = [aexec_def, scratch_def, enc_def, bytes_at_def, imm_bytes_def, rnum_def, bop_rm_def, bop_mr_def, bop_n_def,
  sop_n_def, cnd_n_def, dsp_def, dbase_def, baddr_def, xaddr_def, taddr_def, cnd_ok_def, cnd_val_def,
  bop_do_def, opd_do_def, bop_ok_def, bop_res_def, bop_flags_def, cf_def, sop_eval_def, LET_THM];
val my_ss = simpLib.remove_ssfrags ["word arith", "word subtract", "word shift", "normalizer", "Omega", "cooper", "int_arith",
                                     "INT_REDUCE", "intReduce", "integer"] (srw_ss ());
(* abs of the model's result, written as updates of abs of s. *)
val abs_w = [abs_simple, abs_slot, abs_wr4, abs_wr1, ok4_upd, ok4_wr, wr_proj, read_over_word, XREAD_CLAUSES, abs_proj,
             put_def, next_def, enc_length, wr_upd];
(* The block still readable and writable, and the code region kept. *)
val side_w = [frame_refl, frame_step, frame_wr4, frame_wr1, frame_slot, blk_simple, blk_wc4, blk_mem, blk_slot, can_simple,
              abs_simple, abs_wr4, abs_wr1, abs_slot, ok4_upd, ok4_wr, wr_proj] @ norm_rw;
val fin_rw = abs_w @ [wr4_def, wr1_def, rd4_def, ast_component_equality, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] @ flag_rw;
val frame_tac =
  rpt (FIRST ([MATCH_ACCEPT_TAC frame_refl] @ map MATCH_MP_TAC (CONJUNCTS frame_step) @
              map (fn th => irule th >> rpt conj_tac) [frame_slot, frame_wr4, frame_wr1])) >>
  rpt (asm_simp_tac std_ss side_w >> NO_TAC);

fun inst_goal blk ins =
  if blk then
    ``!s ebp cr A'. bytes_at s (XREAD_EIP s) (enc ^ins) /\ XREAD_REG EBP s = ebp /\ blk_ok ebp s /\
       aexec ^ins (abs ebp cr s) = SOME A' ==>
       ?t. X86_NEXT s = SOME t /\ abs ebp cr t = A' /\ blk_ok ebp t /\ frame ebp cr s t``
  else
    ``!s ebp cr A'. bytes_at s (XREAD_EIP s) (enc ^ins) /\ blk_ok ebp s /\
       aexec ^ins (abs ebp cr s) = SOME A' ==>
       ?t. X86_NEXT s = SOME t /\ abs ebp cr t = A' /\ blk_ok ebp t /\ frame ebp cr s t``;

(* aexec's conditions give what the model's step theorem assumes (the bytes, the memory the instruction reads or writes);
   then each of abs, blk_ok and frame of the result. flags: the flags a branch's two cases split on. *)
fun inst_tac flags th =
  rpt gen_tac >> strip_tac >>
  full_simp_tac my_ss (AllCaseEqs () :: abs_proj :: ins_rw) >>
  rpt (qpat_x_assum `?x. _` strip_assume_tac) >>
  imp_res_tac abs_B >> full_simp_tac std_ss [] >>
  imp_res_tac abs_rd4 >> imp_res_tac abs_wcan4 >> imp_res_tac abs_rd1 >> imp_res_tac abs_wcan >>
  full_simp_tac std_ss norm_rw >>
  qpat_x_assum `_ = A'` (SUBST1_TAC o SYM) >>
  mp_tac th >> impl_tac
  >- (asm_simp_tac arith_ss [sw2sw_small] >> rewrite_tac norm_rw >> asm_rewrite_tac [] >>
      TRY (drule_all blk_can2 >> strip_tac) >> fs [] >> NO_TAC) >>
  strip_tac >> MAP_EVERY (fn f => Cases_on `^f`) flags >>
  asm_simp_tac std_ss [] >> asm_simp_tac arith_ss [sw2sw_small] >> rewrite_tac norm_rw >> asm_rewrite_tac [] >>
  rpt conj_tac >>
  FIRST [asm_simp_tac my_ss abs_w >> rewrite_tac norm_rw >> NO_TAC,
         asm_simp_tac std_ss side_w >> NO_TAC,
         frame_tac >> NO_TAC,
         asm_simp_tac my_ss fin_rw >> rpt conj_tac >> TRY (Cases >> simp [] >> NO_TAC) >> rw [] >> fs [] >> NO_TAC];

(* ---- Every instance ---- *)

fun hx n = let val s = Int.fmt StringCvt.HEX n in if size s = 1 then "0" ^ s else s end;
val i8 = ``imm8 : word8``;
val i32 = ``imm32 : word32``;
val slot = [i8 |-> ``n2w (4 * j) : word8``];
val disp = [i8 |-> ``n2w d : word8``];
val imm = [i32 |-> ``w : word32``];
val kk = [i8 |-> ``n2w k : word8``];
fun mk c args = list_mk_comb (c, args);
val j = ``j : num`` and w = ``w : word32`` and k = ``k : num`` and d = ``d : num``;
val ZF = ``THE (XREAD_EFLAG X_ZF s)`` and CF = ``THE (XREAD_EFLAG X_CF s)``;
fun cross xs ys = List.concat (map (fn x => map (fn y => (x, y)) ys) xs);
val regs = [(``EAX``, 0), (``ECX``, 1), (``EDX``, 2), (``EBX``, 3)];
val nregs = regs @ [(``EBP``, 5), (``ESI``, 6), (``EDI``, 7)];
val bops = [(``BAdd``, 0x03, 0x01, 0), (``BAdc``, 0x13, 0x11, 2), (``BSub``, 0x2B, 0x29, 5), (``BSbb``, 0x1B, 0x19, 3),
            (``BAnd``, 0x23, 0x21, 4), (``BOr``, 0x0B, 0x09, 1), (``BXor``, 0x33, 0x31, 6), (``BCmp``, 0x3B, 0x39, 7)];
val sops = [(``SShl``, 4), (``SShr``, 5), (``SSar``, 7)];
val cnds = [(``CE``, 0x84, [ZF]), (``CNE``, 0x85, [ZF]), (``CA``, 0x87, [CF, ZF]), (``CNA``, 0x86, [CF, ZF]),
            (``CB``, 0x82, [CF]), (``CNB``, 0x83, [CF])];
(* [b + d8] with g in the reg field: EDI is modrm 0x47 + 8g, ESP is 0x44 + 8g then SIB 0x24. *)
fun dhex b g = if b = 7 then hx (0x47 + 8 * g) else hx (0x44 + 8 * g) ^ "24";
val bases = [(``EDI``, 7), (``ESP``, 4)];
val old_instances =
  List.concat [
    map (fn (r, n) => (mk ``Ld`` [r, j], "8B" ^ hx (0x45 + 8 * n), slot, [], true)) regs,
    map (fn (r, n) => (mk ``St`` [j, r], "89" ^ hx (0x45 + 8 * n), slot, [], true)) regs,
    map (fn ((b, c, _, _), (r, n)) => (mk ``Op`` [b, r, j], hx c ^ hx (0x45 + 8 * n), slot, [], true)) (cross bops regs),
    map (fn ((b, c, _, _), ((r1, n1), (r2, n2))) => (mk ``OpR`` [b, r1, r2], hx c ^ hx (0xC0 + 8 * n1 + n2), [], [], false))
        (cross bops (cross regs regs)),
    map (fn ((b, _, _, m), (r, n)) => (mk ``OpI`` [b, r, w], "81" ^ hx (0xC0 + 8 * m + n), imm, [], false)) (cross bops regs),
    map (fn ((r1, n1), (r2, n2)) => (mk ``MovR`` [r1, r2], "8B" ^ hx (0xC0 + 8 * n1 + n2), [], [], false)) (cross regs regs),
    map (fn (r, n) => (mk ``MovI`` [r, w], hx (0xB8 + n), imm, [], false)) regs,
    [(mk ``MulM`` [j], "F765", slot, [], true)],
    map (fn ((s, m), (r, n)) => (mk ``Sh`` [s, r, k], "C1" ^ hx (0xC0 + 8 * m + n), kk, [], false)) (cross sops regs),
    map (fn (r, n) => (mk ``TestI`` [r, w], "F7" ^ hx (0xC0 + n), imm, [], false)) regs,
    [(mk ``Je`` [k], "74", kk, [ZF], false)]];
val new_instances =
  List.concat [
    map (fn ((r, n), (b, m)) => (mk ``LdD`` [r, b, d], "8B" ^ dhex m n, disp, [], false)) (cross nregs bases),
    map (fn ((r, n), (b, m)) => (mk ``StD`` [b, d, r], "89" ^ dhex m n, disp, [], false)) (cross regs bases),
    map (fn ((f, c, _, _), ((r, n), (b, m))) => (mk ``OpS`` [f, r, b, d], hx c ^ dhex m n, disp, [], false))
        (cross bops (cross regs bases)),
    map (fn ((f, _, c, _), ((r, n), (b, m))) => (mk ``OpD`` [f, b, d, r], hx c ^ dhex m n, disp, [], false))
        (cross bops (cross regs bases)),
    map (fn (r, n) => (mk ``LdX`` [r, d], "8B" ^ hx (0x44 + 8 * n) ^ "06", disp, [], false)) regs,
    map (fn (r, n) => (mk ``StX`` [d, r], "89" ^ hx (0x44 + 8 * n) ^ "06", disp, [], false)) regs,
    map (fn (r, n) => (mk ``LdXB`` [r, d], "0FB6" ^ hx (0x44 + 8 * n) ^ "06", disp, [], false)) regs,
    map (fn (r, n) => (mk ``StXB`` [d, r], "88" ^ hx (0x44 + 8 * n) ^ "06", disp, [], false)) regs,
    map (fn (r, n) => (mk ``LdT`` [r, w], "8B" ^ hx (0x84 + 8 * n) ^ "83", imm, [], false)) regs,
    map (fn (r, n) => (mk ``Push`` [r], hx (0x50 + n), [], [], false)) nregs,
    map (fn (r, n) => (mk ``Pop`` [r], hx (0x58 + n), [], [], false)) nregs,
    [(mk ``Call`` [w], "E8", imm, [], false), (mk ``Jmp`` [w], "E9", imm, [], false), (``Ret``, "C3", [], [], false)],
    map (fn (r, n) => (mk ``CallR`` [r], "FF" ^ hx (0xD0 + n), [], [], false)) regs,
    map (fn (r, n) => (mk ``JmpR`` [r], "FF" ^ hx (0xE0 + n), [], [], false)) regs,
    map (fn (c, n, fl) => (mk ``Jcc`` [c, w], "0F" ^ hx n, imm, fl, false)) cnds,
    [(mk ``DivM`` [j], "F775", slot, [], true)],
    [(mk ``SpOp`` [``BAdd``, w], "81C4", imm, [], false), (mk ``SpOp`` [``BSub``, w], "81EC", imm, [], false)]];

val inst_thms =
  map (fn (ins, hex, sub, flags, blk) => GEN_ALL (prove (inst_goal blk ins, inst_tac flags (INST sub (x86_step hex)))))
      (old_instances @ new_instances);

fun split_tac (g as (_, w)) =
  case List.filter (fn v => List.exists (fn ty => type_of v = ty) [``:Xreg``, ``:bop``, ``:sop``, ``:cnd``]) (free_vars w) of
    [] => NO_TAC g
  | v :: _ => STRUCT_CASES_TAC (ISPEC v (TypeBase.nchotomy_of (type_of v))) g;

(* ---- One lemma for every instruction ---- *)

(* The instructions that use the register block, through EBP. *)
Definition blk_ins_def:
  blk_ins i <=> case i of Ld _ _ => T | St _ _ => T | Op _ _ _ => T | MulM _ => T | DivM _ => T | _ => F
End

Theorem ins_step:
  !i s ebp cr A'. bytes_at s (XREAD_EIP s) (enc i) /\ (blk_ins i ==> XREAD_REG EBP s = ebp) /\ blk_ok ebp s /\
                  aexec i (abs ebp cr s) = SOME A' ==>
                  ?t. X86_NEXT s = SOME t /\ abs ebp cr t = A' /\ blk_ok ebp t /\ frame ebp cr s t
Proof
  Cases >> rpt split_tac >> rewrite_tac [blk_ins_def, TypeBase.case_def_of ``:ins``] >> BETA_TAC >> rewrite_tac [] >>
  FIRST [FIRST (map MATCH_ACCEPT_TAC inst_thms),
         simp [aexec_def, scratch_def, dbase_def, AllCaseEqs ()]]
QED
