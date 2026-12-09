(* NTL to IA-32 (docs/design/translator-ia32.md): the fuel charge and the bounds check, on the abstract state.

   ia_rel p s A: the block at EBP holds the VM's registers, byte x of the instance's memory is at ESI + x, the fuel is the 64-bit
   word at EDI + 8, and the four limits are the words at ESP, ESP + 4, ESP + 8 and ESP + 12. The fuel's and the limits' bytes are
   outside the instance's memory and apart from each other. *)
Theory ia32Check
Ancestors
  words machine ntl ia32Ins ia32Ops ia32Data
Libs
  wordsLib blastLib

(* ---- The relation ---- *)

(* An access of width wd at x is in bounds when x is below lim p wd. *)
Definition lim_def:
  lim (p : prog) wd = p.mem_size + 1 - width_bytes wd
End

Definition lim_d_def:
  lim_d W8 = 0n /\ lim_d W16 = 4 /\ lim_d W32 = 8 /\ lim_d W64 = 12
End

Definition fuel_at_def:
  fuel_at A (v : word64) <=>
    rd_ok4 A (A.R EDI + 8w) /\ wr_ok4 A (A.R EDI + 8w) /\ rd_ok4 A (A.R EDI + 12w) /\ wr_ok4 A (A.R EDI + 12w) /\
    rd4 A (A.R EDI + 8w) = w2w v /\ rd4 A (A.R EDI + 12w) = w2w (v >>> 32)
End

Definition lims_at_def:
  lims_at p A <=> !wd. rd_ok4 A (A.R ESP + n2w (lim_d wd)) /\ rd4 A (A.R ESP + n2w (lim_d wd)) = n2w (lim p wd)
End

(* The bytes the code keeps for itself: the fuel's eight and the limits' sixteen. *)
Definition fuel_byte_def:
  fuel_byte A (c : word32) <=> ?k. k < 8 /\ c = A.R EDI + n2w (8 + k)
End

Definition lim_byte_def:
  lim_byte A (c : word32) <=> ?k. k < 16 /\ c = A.R ESP + n2w k
End

Definition ia_st_def:
  ia_st p (s : state) A v <=>
    vm_blk s.regs A /\ vm_mem p s.mem A /\ fuel_at A v /\ lims_at p A /\
    (!y. y < p.mem_size ==> ~fuel_byte A (A.R ESI + n2w y) /\ ~lim_byte A (A.R ESI + n2w y)) /\
    (!c. fuel_byte A c ==> ~lim_byte A c)
End

Definition ia_rel_def:
  ia_rel p (s : state) A <=> ia_st p s A (n2w s.fuel) /\ s.fuel < dimword (:64)
End

(* ---- What keeps the relation ---- *)

Theorem rd4_same:
  (!k. k < 4 ==> A'.M (a + n2w k) = A.M (a + n2w k)) ==> rd4 A' a = rd4 A a
Proof
  rw [rd4_def] >> first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >>
  first_assum (qspec_then `2` mp_tac) >> first_x_assum (qspec_then `3` mp_tac) >> simp []
QED

Theorem ok4_same:
  A'.RD = A.RD /\ A'.WR = A.WR ==> (rd_ok4 A' a <=> rd_ok4 A a) /\ (wr_ok4 A' a <=> wr_ok4 A a)
Proof
  rw [rd_ok4_def, wr_ok4_def]
QED

Theorem lim_d_lt:
  !wd k. k < 4 ==> lim_d wd + k < 16
Proof
  Cases >> simp [lim_d_def]
QED

Theorem fuel_d:
  !k. k < 4 ==> (a : word32) + 8w + n2w k = a + n2w (8 + k) /\ a + 12w + n2w k = a + n2w (8 + (4 + k))
Proof
  rpt strip_tac >> rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w, arithmeticTheory.ADD_ASSOC] >>
  CONV_TAC numLib.REDUCE_CONV
QED

Theorem lim_dk:
  (a : word32) + n2w d + n2w k = a + n2w (d + k)
Proof
  rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w]
QED

Theorem wr4_other:
  (!k. k < 4 ==> c <> a + n2w k) ==> (wr4 A a w).M c = A.M c
Proof
  rw [wr4_def, combinTheory.APPLY_UPDATE_THM] >>
  first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >>
  first_assum (qspec_then `2` mp_tac) >> first_x_assum (qspec_then `3` mp_tac) >> simp []
QED

Theorem fuel_frame:
  fuel_at A v /\ A'.R EDI = A.R EDI /\ A'.RD = A.RD /\ A'.WR = A.WR /\ (!c. fuel_byte A c ==> A'.M c = A.M c) ==>
  fuel_at A' v
Proof
  strip_tac >> fs [fuel_at_def, rd_ok4_def, wr_ok4_def] >>
  `!k. k < 8 ==> A'.M (A.R EDI + n2w (8 + k)) = A.M (A.R EDI + n2w (8 + k))` by
    (rpt strip_tac >> first_x_assum irule >> rewrite_tac [fuel_byte_def] >> qexists_tac `k` >> asm_rewrite_tac []) >>
  `rd4 A' (A.R EDI + 8w) = rd4 A (A.R EDI + 8w) /\ rd4 A' (A.R EDI + 12w) = rd4 A (A.R EDI + 12w)` by
    (conj_tac >> irule rd4_same >> rpt strip_tac
     >- (qpat_x_assum `!k. k < 8 ==> _` (qspec_then `k` mp_tac) >> rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >>
         asm_simp_tac arith_ss [])
     >> qpat_x_assum `!k. k < 8 ==> _` (qspec_then `k + 4` mp_tac) >> rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >>
     asm_simp_tac arith_ss []) >>
  fs []
QED

(* The scratch registers, the flags and eip can change, the fuel to v', and memory away from the limits and the instance's
   memory. *)
Theorem st_frame:
  ia_st p s A v /\ keeps A A' /\ A'.B = A.B /\ A'.RD = A.RD /\ A'.WR = A.WR /\ fuel_at A' v' /\
  (!c. lim_byte A c \/ (?y. y < p.mem_size /\ c = A.R ESI + n2w y) ==> A'.M c = A.M c) ==>
  ia_st p s A' v'
Proof
  strip_tac >> fs [keeps_def] >>
  `(!c. fuel_byte A' c <=> fuel_byte A c) /\ (!c. lim_byte A' c <=> lim_byte A c)` by simp [fuel_byte_def, lim_byte_def] >>
  fs [ia_st_def] >> rpt conj_tac
  >- fs [vm_blk_def]
  >- (fs [vm_mem_def] >> rpt strip_tac >> fs [] >>
      qpat_x_assum `!c. lim_byte A c \/ _ ==> _` (qspec_then `n2w x + A.R ESI` mp_tac) >>
      impl_tac >- (disj2_tac >> qexists_tac `x` >> simp []) >> simp [])
  >> fs [lims_at_def, rd_ok4_def] >> gen_tac >> first_x_assum (qspec_then `wd` strip_assume_tac) >> asm_rewrite_tac [] >>
  qpat_x_assum `rd4 A _ = _` (SUBST1_TAC o SYM) >> irule rd4_same >> rpt strip_tac >>
  qpat_x_assum `!c. lim_byte A c \/ _ ==> _` irule >> disj1_tac >> rewrite_tac [lim_byte_def] >>
  qexists_tac `lim_d wd + k` >> conj_tac >- (irule lim_d_lt >> simp []) >>
  metis_tac [WORD_ADD_COMM, WORD_ADD_ASSOC, word_add_n2w]
QED

Theorem rel_frame:
  ia_rel p s A /\ keeps A A' /\ A'.B = A.B /\ A'.RD = A.RD /\ A'.WR = A.WR /\ A'.M = A.M ==> ia_rel p s A'
Proof
  rw [ia_rel_def] >> mp_tac (Q.INST [`v` |-> `n2w s.fuel`, `v'` |-> `n2w s.fuel`] st_frame) >>
  impl_tac >> simp [] >> irule fuel_frame >> fs [keeps_def, ia_st_def] >> metis_tac []
QED

Theorem st_vm:
  s'.regs = s.regs /\ s'.mem = s.mem ==> (ia_st p s' A v <=> ia_st p s A v)
Proof
  rw [ia_st_def]
QED

(* ---- The fuel charge ---- *)

(* sub [edi + 8], eax and sbb [edi + 12], eax, with the cost and then 0 in EAX: CF set is the fuel not covering it. *)
Definition charge_code_def:
  charge_code n (d : word32) = [MovI EAX (n2w n); OpD BSub EDI 8 EAX; MovI EAX 0w; OpD BSbb EDI 12 EAX; Jcc CB d]
End

(* What a hand-over for an uncovered charge gives back first. *)
Definition refund_code_def:
  refund_code n = [MovI EAX (n2w n); OpD BAdd EDI 8 EAX; MovI EAX 0w; OpD BAdc EDI 12 EAX]
End

Theorem mem_upd:
  (!f. rd4 (A with R updated_by f) = rd4 A) /\ (!f. rd4 (A with E updated_by f) = rd4 A) /\
  (!f. rd4 (A with F updated_by f) = rd4 A) /\ (!f. rd4 (A with B updated_by f) = rd4 A) /\
  (!f. rd_ok4 (A with R updated_by f) = rd_ok4 A) /\ (!f. rd_ok4 (A with E updated_by f) = rd_ok4 A) /\
  (!f. rd_ok4 (A with F updated_by f) = rd_ok4 A) /\ (!f. rd_ok4 (A with B updated_by f) = rd_ok4 A) /\
  (!f. rd_ok4 (A with M updated_by f) = rd_ok4 A) /\
  (!f. wr_ok4 (A with R updated_by f) = wr_ok4 A) /\ (!f. wr_ok4 (A with E updated_by f) = wr_ok4 A) /\
  (!f. wr_ok4 (A with F updated_by f) = wr_ok4 A) /\ (!f. wr_ok4 (A with B updated_by f) = wr_ok4 A) /\
  (!f. wr_ok4 (A with M updated_by f) = wr_ok4 A)
Proof
  rw [FUN_EQ_THM, rd4_def, rd_ok4_def, wr_ok4_def]
QED

Theorem wr4_fields:
  (wr4 A a w).R = A.R /\ (wr4 A a w).E = A.E /\ (wr4 A a w).F = A.F /\ (wr4 A a w).B = A.B /\
  (wr4 A a w).RD = A.RD /\ (wr4 A a w).WR = A.WR /\ rd_ok4 (wr4 A a w) = rd_ok4 A /\ wr_ok4 (wr4 A a w) = wr_ok4 A
Proof
  rw [wr4_def, FUN_EQ_THM, rd_ok4_def, wr_ok4_def]
QED

Theorem self_add:
  ((a : word32) = a + c <=> c = 0w) /\ (a + c = a <=> c = 0w)
Proof
  metis_tac [WORD_ADD_INV_0_EQ]
QED

Theorem rd4_wr4:
  rd4 (wr4 A a w) a = w /\ rd4 (wr4 A a w) (a + 4w) = rd4 A (a + 4w)
Proof
  simp [rd4_def, wr4_def, combinTheory.APPLY_UPDATE_THM, word2bytes_4, self_add, bit_listTheory.bytes2word_def] >> BBLAST_TAC
QED

Theorem rd4_wr4_fuel:
  rd4 (wr4 A (e + 8w) w) (e + 12w) = rd4 A (e + 12w)
Proof
  mp_tac (Q.INST [`a` |-> `e + 8w`] rd4_wr4) >> rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp []
QED

Theorem rd4_wr4_fuel2:
  rd4 (wr4 A (e + 12w) w) (e + 8w) = rd4 A (e + 8w)
Proof
  simp [rd4_def, wr4_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem borrow64:
  (w2n (w2w ((v : word64) >>> 32) : word32) < bool2num (w2w v <+ (m : word32)) <=> v <+ w2w m)
Proof
  Cases_on `w2w v <+ m` >> asm_rewrite_tac [x86_opsemTheory.bool2num_def] >> pop_assum mp_tac
  >- (`!x : word32. w2n x < 1 <=> x = 0w` by (rw [] >> eq_tac >> rw [] >> Cases_on `x` >> fs []) >>
      asm_rewrite_tac [] >> BBLAST_TAC)
  >> simp_tac arith_ss [] >> BBLAST_TAC
QED

val charge_rw = [aexec_def, put_def, next_def, scratch_def, dbase_def, baddr_def, opd_do_def, bop_ok_def, bop_res_def,
  bop_flags_def, cnd_ok_def, cnd_val_def, carry_flags_def, arith_flags_def, cf_def, pzs_def,
  x86_opsemTheory.sub_with_borrow_out_def, x86_opsemTheory.add_with_carry_out_def, mem_upd, wr4_fields, rd4_wr4,
  rd4_wr4_fuel, rd4_wr4_fuel2, combinTheory.APPLY_UPDATE_THM, borrow64, bytes_def, enc_length, dsp_def];

(* The run of the charge: eip at its end, or at the hand-over d further on when the fuel does not cover it; the fuel less the cost
   modulo 2^64 either way. *)
Theorem charge_correct:
  n < 4294967296 /\ ia_rel p s A ==>
  ?A'. aseq (charge_code n d) A = SOME A' /\ ia_st p s A' (n2w s.fuel - n2w n) /\ keeps A A' /\ A'.B = A.B /\
       A'.E = A.E + n2w (LENGTH (bytes (charge_code n d))) + (if s.fuel < n then d else 0w)
Proof
  rpt strip_tac >> qpat_x_assum `ia_rel _ _ _` (strip_assume_tac o REWRITE_RULE [ia_rel_def]) >>
  `(n2w n : word64) = w2w (n2w n : word32) /\ (s.fuel < n <=> (n2w s.fuel : word64) <+ w2w (n2w n : word32))` by
    simp [w2w_def, w2n_n2w, WORD_LO] >> asm_rewrite_tac [] >>
  qabbrev_tac `m = (n2w n : word32)` >> qabbrev_tac `v = (n2w s.fuel : word64)` >>
  `fuel_at A v` by fs [ia_st_def] >> pop_assum (strip_assume_tac o REWRITE_RULE [fuel_at_def]) >>
  `!c. lim_byte A c \/ (?y. y < p.mem_size /\ c = A.R ESI + n2w y) ==> !k. k < 8 ==> c <> A.R EDI + n2w (8 + k)` by
    (fs [ia_st_def] >> rpt strip_tac >> fs [fuel_byte_def] >> metis_tac []) >>
  simp_tac std_ss [charge_code_def, aseq_def] >> simp charge_rw >> rpt conj_tac >>
  TRY (asm_simp_tac (srw_ss ()) [keeps_def, wr4_fields, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  TRY (Cases_on `v <+ w2w m` >> asm_simp_tac (srw_ss ()) [] >> NO_TAC) >>
  match_mp_tac (Q.INST [`v'` |-> `v1`] st_frame) >>
  asm_simp_tac (srw_ss ()) [keeps_def, wr4_fields, fuel_at_def, mem_upd, rd4_wr4, rd4_wr4_fuel, rd4_wr4_fuel2,
                            combinTheory.APPLY_UPDATE_THM] >>
  conj_tac >- (Cases_on `w2w v <+ m` >> asm_rewrite_tac [x86_opsemTheory.bool2num_def] >> pop_assum mp_tac >> BBLAST_TAC) >>
  gen_tac >> disch_tac >> qpat_x_assum `!c. _ ==> !k. _` (qspec_then `c` mp_tac) >>
  impl_tac >- (fs [] >> metis_tac [WORD_ADD_COMM]) >> strip_tac >>
  MAP_EVERY (fn k => first_assum (qspec_then k (assume_tac o SIMP_RULE arith_ss []))) [`0`,`1`,`2`,`3`,`4`,`5`,`6`,`7`] >>
  asm_simp_tac (srw_ss ()) [wr4_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem charge_done:
  ~(s.fuel < n) /\ s.fuel < dimword (:64) /\ ia_st p s A (n2w s.fuel - n2w n) ==> ia_rel p (s with fuel := s.fuel - n) A
Proof
  strip_tac >> rewrite_tac [ia_rel_def] >>
  `(s with fuel := s.fuel - n).fuel = s.fuel - n` by simp_tac (srw_ss ()) [] >> pop_assum SUBST1_TAC >>
  `n2w (s.fuel - n) = (n2w s.fuel - n2w n : word64)` by (irule n2w_sub >> decide_tac) >> pop_assum SUBST1_TAC >>
  `ia_st p (s with fuel := s.fuel - n) A (n2w s.fuel - n2w n) <=> ia_st p s A (n2w s.fuel - n2w n)` by
    (irule st_vm >> simp_tac (srw_ss ()) []) >>
  asm_rewrite_tac [] >> decide_tac
QED

Theorem refund_correct:
  n < 4294967296 /\ s.fuel < dimword (:64) /\ ia_st p s A (n2w s.fuel - n2w n) ==>
  ?A'. aseq (refund_code n) A = SOME A' /\ ia_rel p s A' /\ keeps A A' /\ A'.B = A.B /\
       A'.E = A.E + n2w (LENGTH (bytes (refund_code n)))
Proof
  rpt strip_tac >> `w2w (n2w n : word32) = (n2w n : word64)` by simp [w2w_def, w2n_n2w, arithmeticTheory.LESS_MOD] >>
  qabbrev_tac `v = (n2w s.fuel - n2w n : word64)` >>
  `(n2w s.fuel : word64) = v + w2w (n2w n : word32)` by (qunabbrev_tac `v` >> asm_rewrite_tac [WORD_SUB_ADD]) >>
  qabbrev_tac `m = (n2w n : word32)` >> qpat_x_assum `w2w m = _` kall_tac >>
  `fuel_at A v` by fs [ia_st_def] >> pop_assum (strip_assume_tac o REWRITE_RULE [fuel_at_def]) >>
  `!c. lim_byte A c \/ (?y. y < p.mem_size /\ c = A.R ESI + n2w y) ==> !k. k < 8 ==> c <> A.R EDI + n2w (8 + k)` by
    (fs [ia_st_def] >> rpt strip_tac >> fs [fuel_byte_def] >> metis_tac []) >>
  simp_tac std_ss [refund_code_def, aseq_def] >> simp charge_rw >> asm_rewrite_tac [ia_rel_def] >> rpt conj_tac >>
  TRY (asm_simp_tac (srw_ss ()) [keeps_def, wr4_fields, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  match_mp_tac (Q.INST [`v'` |-> `v1`] st_frame) >>
  asm_simp_tac (srw_ss ()) [keeps_def, wr4_fields, fuel_at_def, mem_upd, rd4_wr4, rd4_wr4_fuel, rd4_wr4_fuel2,
                            combinTheory.APPLY_UPDATE_THM, carry32] >>
  conj_tac >- (conj_tac >- BBLAST_TAC >> Cases_on `m + w2w v <+ m` >> asm_rewrite_tac [x86_opsemTheory.bool2num_def] >> pop_assum mp_tac >> BBLAST_TAC) >>
  gen_tac >> disch_tac >> qpat_x_assum `!c. _ ==> !k. _` (qspec_then `c` mp_tac) >>
  impl_tac >- (fs [] >> metis_tac [WORD_ADD_COMM]) >> strip_tac >>
  MAP_EVERY (fn k => first_assum (qspec_then k (assume_tac o SIMP_RULE arith_ss []))) [`0`,`1`,`2`,`3`,`4`,`5`,`6`,`7`] >>
  asm_simp_tac (srw_ss ()) [wr4_def, combinTheory.APPLY_UPDATE_THM]
QED

(* The charge and the refund write only the fuel's bytes. *)
fun inst8 k = first_assum (qspec_then k ((fn th => assume_tac th >> assume_tac (GSYM th)) o
                  ONCE_REWRITE_RULE [WORD_ADD_COMM] o SIMP_RULE arith_ss []));

Theorem charge_mem:
  aseq (charge_code n d) A = SOME A' ==> A'.RD = A.RD /\ A'.WR = A.WR /\ !c. ~fuel_byte A c ==> A'.M c = A.M c
Proof
  simp_tac std_ss [charge_code_def, aseq_def] >> simp (bop_do_def :: charge_rw) >> strip_tac >> fs [AllCaseEqs ()] >>
  rw [] >> simp [wr4_fields] >> fs [fuel_byte_def] >> MAP_EVERY inst8 [`0`,`1`,`2`,`3`,`4`,`5`,`6`,`7`] >>
  asm_simp_tac (srw_ss ()) [wr4_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem refund_mem:
  aseq (refund_code n) A = SOME A' ==> A'.RD = A.RD /\ A'.WR = A.WR /\ !c. ~fuel_byte A c ==> A'.M c = A.M c
Proof
  simp_tac std_ss [refund_code_def, aseq_def] >> simp (bop_do_def :: charge_rw) >> strip_tac >> fs [AllCaseEqs ()] >>
  rw [] >> simp [wr4_fields] >> fs [fuel_byte_def] >> MAP_EVERY inst8 [`0`,`1`,`2`,`3`,`4`,`5`,`6`,`7`] >>
  asm_simp_tac (srw_ss ()) [wr4_def, combinTheory.APPLY_UPDATE_THM]
QED

(* ---- The bounds check ---- *)

(* The high half of the offset's sign extension. *)
Definition sx_def:
  sx (imm : word32) = if word_msb imm then 0xFFFFFFFFw else 0w : word32
End

(* The address's halves, into EAX and EDX, and jne to d1 when the high half is not 0. *)
Definition check_hi_def:
  check_hi b imm (d1 : word32) = [Ld EAX (lo b); OpI BAdd EAX imm; Ld EDX (hi b); OpI BAdc EDX (sx imm); Jcc CNE d1]
End

(* cmp eax, [esp + lim_d wd] and jae to d2. *)
Definition check_lo_def:
  check_lo wd (d2 : word32) = [OpS BCmp EAX ESP (lim_d wd); Jcc CNB d2]
End

Theorem high_zero:
  ((w2w ((x : word64) >>> 32) : word32) = 0w <=> w2n x < dimword (:32))
Proof
  `w2n x < dimword (:32) <=> x <+ 0x100000000w` by simp [WORD_LO] >> asm_rewrite_tac [] >> BBLAST_TAC
QED

(* The high half after adc edx, sx imm is 0 exactly when the address fits in 32 bits. *)
Theorem high_carry:
  (n2w (bool2num (4294967296 <= w2n imm + w2n (w2w (r : word64) : word32))) + sx imm + w2w (r >>> 32) = 0w) <=>
  w2n (r + sw2sw imm) < 4294967296
Proof
  `n2w (bool2num (4294967296 <= w2n imm + w2n (w2w r : word32))) + sx imm + w2w (r >>> 32) =
     (w2w ((r + sw2sw imm) >>> 32) : word32)` by
    (rewrite_tac [carry32, sx_def] >> Cases_on `imm + w2w r <+ imm` >> Cases_on `word_msb imm` >>
     asm_rewrite_tac [x86_opsemTheory.bool2num_def] >> rpt (pop_assum mp_tac) >> simp_tac std_ss [] >> BBLAST_TAC) >>
  asm_rewrite_tac [high_zero] >> simp []
QED

(* cmp against the limit: below it is in bounds. *)
Theorem lo_lim:
  w2n (x : word64) < 4294967296 /\ p.mem_size + 8 < 4294967296 ==>
  ((w2w x : word32) <+ n2w (lim p wd) <=> in_bounds p (w2n x) (width_bytes wd))
Proof
  strip_tac >> `w2n (w2w x : word32) = w2n x` by simp [w2w_def, w2n_n2w] >>
  `lim p wd < 4294967296` by (Cases_on `wd` >> simp [lim_def, width_bytes_def]) >>
  asm_simp_tac arith_ss [WORD_LO, w2n_n2w, lim_def, in_bounds_def] >> Cases_on `wd` >> simp [width_bytes_def]
QED

Theorem check_hi_correct:
  ia_rel p s A /\ b < 16 ==>
  ?A'. aseq (check_hi b imm d1) A = SOME A' /\ ia_rel p s A' /\ keeps A A' /\ A'.B = A.B /\ A'.M = A.M /\
       A'.R EAX = w2w (s.regs b + sw2sw imm) /\
       A'.E = A.E + n2w (LENGTH (bytes (check_hi b imm d1))) + (if ea s b imm < dimword (:32) then 0w else d1)
Proof
  rpt strip_tac >> `vm_blk s.regs A` by fs [ia_rel_def, ia_st_def] >> drule vm_blk_slots >>
  disch_then (qspec_then `b` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
  simp_tac std_ss [check_hi_def, aseq_def] >>
  simp (charge_rw @ [lo_def, hi_def, bop_do_def, ea_def, high_carry]) >> rpt conj_tac >>
  TRY (simp [keeps_def, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  TRY (irule rel_frame >> qexists_tac `A` >> simp [keeps_def, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  TRY (rw [] >> fs [] >> NO_TAC) >> TRY (BBLAST_TAC >> NO_TAC) >>
  Cases_on `w2n (sw2sw imm + s.regs b) < 4294967296` >> asm_rewrite_tac [WORD_ADD_0] >>
  simp [AC WORD_ADD_COMM WORD_ADD_ASSOC]
QED

Theorem check_lo_correct:
  ia_rel p s A /\ A.R EAX = w2w (s.regs b + sw2sw imm) /\ ea s b imm < dimword (:32) ==>
  ?A'. aseq (check_lo wd d2) A = SOME A' /\ ia_rel p s A' /\ keeps A A' /\ A'.B = A.B /\ A'.M = A.M /\
       A'.E = A.E + n2w (LENGTH (bytes (check_lo wd d2))) +
              (if in_bounds p (ea s b imm) (width_bytes wd) then 0w else d2)
Proof
  rpt strip_tac >> `lims_at p A /\ vm_mem p s.mem A` by fs [ia_rel_def, ia_st_def] >>
  qpat_x_assum `lims_at _ _` (qspec_then `wd` strip_assume_tac o REWRITE_RULE [lims_at_def]) >>
  `p.mem_size + 8 < 4294967296` by fs [vm_mem_def] >>
  `(w2w (s.regs b + sw2sw imm) : word32) <+ n2w (lim p wd) <=> in_bounds p (ea s b imm) (width_bytes wd)` by
    (rewrite_tac [ea_def] >> irule lo_lim >> fs [ea_def]) >>
  simp_tac std_ss [check_lo_def, aseq_def] >> asm_simp_tac std_ss charge_rw >> simp [bop_do_def] >>
  `lim_d wd < 128` by (Cases_on `wd` >> simp [lim_d_def]) >>
  asm_simp_tac (srw_ss ()) (charge_rw @ [bop_do_def]) >> rpt conj_tac >>
  TRY (simp [keeps_def, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  TRY (irule rel_frame >> qexists_tac `A` >> simp [keeps_def, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  `sw2sw imm + s.regs b = s.regs b + sw2sw imm` by simp [WORD_ADD_COMM] >> pop_assum SUBST1_TAC >>
  Cases_on `in_bounds p (ea s b imm) (width_bytes wd)` >> asm_rewrite_tac [WORD_ADD_0] >>
  simp [AC WORD_ADD_COMM WORD_ADD_ASSOC]
QED
