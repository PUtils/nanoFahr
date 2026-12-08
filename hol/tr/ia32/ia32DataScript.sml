(* NTL to IA-32 (docs/design/translator-ia32.md): the code for loads and stores of the instance's memory, once the access is
   checked.

   The instance's memory starts at ESI: byte x of it is at ESI + x, readable and writable (vm_mem). An access computes the low half
   of its address into EAX, the base register's low half plus the offset: a checked access has a high half of 0, and the offset's
   low half is the offset itself. Then it reads or writes at [esi + eax], the value's halves in ECX and EBX. *)
Theory ia32Data
Ancestors
  words machine ntl ia32Ins ia32Ops
Libs
  wordsLib blastLib

(* ---- The instance's memory ---- *)

Definition vm_mem_def:
  vm_mem (p : prog) (m : num -> word8) (A : ast) <=>
    p.mem_size + 8 < dimword (:32) /\
    !x. x < p.mem_size ==> A.RD (A.R ESI + n2w x) /\ A.WR (A.R ESI + n2w x) /\ A.M (A.R ESI + n2w x) = m x
End

(* ---- The code ---- *)

Definition ld_acc_def:
  ld_acc W64 = [LdX ECX 0; LdX EBX 4] /\
  ld_acc W32 = [LdX ECX 0; MovI EBX 0w] /\
  ld_acc W16 = [LdXB ECX 0; LdXB EBX 1; Sh SShl EBX 8; OpR BOr ECX EBX; MovI EBX 0w] /\
  ld_acc W8 = [LdXB ECX 0; MovI EBX 0w]
End

Definition st_acc_def:
  st_acc W64 = [StX 0 ECX; StX 4 EBX] /\
  st_acc W32 = [StX 0 ECX] /\
  st_acc W16 = [StXB 0 ECX; Sh SShr ECX 8; StXB 1 ECX] /\
  st_acc W8 = [StXB 0 ECX]
End

Definition load_code_def:
  load_code wd a b (imm : word32) = [Ld EAX (lo b); OpI BAdd EAX imm] ++ ld_acc wd ++ [St (lo a) ECX; St (hi a) EBX]
End

Definition store_code_def:
  store_code wd a b (imm : word32) = [Ld EAX (lo b); OpI BAdd EAX imm; Ld ECX (lo a); Ld EBX (hi a)] ++ st_acc wd
End

(* ---- Values ---- *)

Theorem low_ea:
  x < dimword (:32) /\ x = w2n ((r : word64) + sw2sw (imm : word32)) ==> (w2w r : word32) + imm = n2w x
Proof
  rw [] >> `(w2w (r + sw2sw imm) : word32) = n2w (w2n (r + sw2sw imm))` by
    (simp_tac std_ss [wordsTheory.w2w_def] >> simp [wordsTheory.n2w_11, arithmeticTheory.LESS_MOD]) >>
  pop_assum (SUBST1_TAC o SYM) >> BBLAST_TAC
QED

Theorem load_le_8:
  w2w (load_le m a 8) = bytes2word [m a; m (a + 1); m (a + 2); m (a + 3)] : word32 /\
  w2w (load_le m a 8 >>> 32) = bytes2word [m (a + 4); m (a + 5); m (a + 6); m (a + 7)] : word32
Proof
  rewrite_tac [numLib.num_CONV ``8:num``, numLib.num_CONV ``7:num``, numLib.num_CONV ``6:num``, numLib.num_CONV ``5:num``,
               numLib.num_CONV ``4:num``, numLib.num_CONV ``3:num``, numLib.num_CONV ``2:num``, numLib.num_CONV ``1:num``,
               load_le_def, bit_listTheory.bytes2word_def] >>
  simp_tac arith_ss [arithmeticTheory.ADD1, GSYM arithmeticTheory.ADD_ASSOC] >> BBLAST_TAC
QED

Theorem load_le_4:
  load_le m a 4 = w2w (bytes2word [m a; m (a + 1); m (a + 2); m (a + 3)] : word32)
Proof
  rewrite_tac [numLib.num_CONV ``4:num``, numLib.num_CONV ``3:num``, numLib.num_CONV ``2:num``, numLib.num_CONV ``1:num``,
               load_le_def, bit_listTheory.bytes2word_def] >>
  simp_tac arith_ss [arithmeticTheory.ADD1, GSYM arithmeticTheory.ADD_ASSOC] >> BBLAST_TAC
QED

Theorem load_le_2:
  load_le m a 2 = w2w (m a) + 256w * w2w (m (a + 1)) /\ load_le m a 1 = w2w (m a)
Proof
  rewrite_tac [numLib.num_CONV ``2:num``, numLib.num_CONV ``1:num``, load_le_def] >> simp [arithmeticTheory.ADD1]
QED

Theorem word2bytes_4:
  word2bytes 4 (w : word32) = [(7 >< 0) w; (7 >< 0) (w >> 8); (7 >< 0) (w >> 8 >> 8); (7 >< 0) (w >> 8 >> 8 >> 8)]
Proof
  simp_tac std_ss [Ntimes bit_listTheory.word2bytes_def 5]
QED

(* Byte x + k of the instance, as the code addresses it: ESI + x, then + k. *)
Theorem mem_at:
  vm_mem p m A /\ x + k < p.mem_size ==>
  A.RD (A.R ESI + n2w x + n2w k) /\ A.WR (A.R ESI + n2w x + n2w k) /\ A.M (A.R ESI + n2w x + n2w k) = m (x + k)
Proof
  strip_tac >> rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >> fs [vm_mem_def]
QED

(* Each byte of an access of up to n bytes at x, as an assumption. *)
fun bytes_tac n =
  MAP_EVERY (fn k => TRY ([QUOTE ("x + " ^ Int.toString k ^ " < p.mem_size")] by decide_tac >> drule_all mem_at >>
                          strip_tac))
    (List.tabulate (n, I));

(* ---- Loads ---- *)

val data_rw = [aseq_def, aexec_def, scratch_def, bop_do_def, bop_ok_def, bop_res_def, bop_flags_def, sop_eval_def, next_def,
  put_def, xaddr_def, rd_ok4_def, wr_ok4_def, rd4_def, wr4_def, wr1_def, combinTheory.APPLY_UPDATE_THM, lo_def, hi_def];

(* The address's low half, the base's low half plus the offset, when the access is in bounds. *)
Theorem ea_low:
  vm_blk r A /\ b < 16 /\ vm_mem p m A /\ in_bounds p (w2n (r b + sw2sw imm)) n ==>
  A.B (2 * b) + imm = n2w (w2n (r b + sw2sw imm)) /\ w2n (r b + sw2sw imm) < dimword (:32)
Proof
  rw [vm_blk_def, vm_mem_def, in_bounds_def, lo_def] >> once_rewrite_tac [WORD_ADD_COMM] >> irule low_ea >> simp []
QED

Theorem load_seq:
  vm_blk r A /\ vm_mem p m A /\ a < 16 /\ b < 16 /\ in_bounds p (w2n (r b + sw2sw imm)) (width_bytes wd) ==>
  ?A'. aseq (load_code wd a b imm) A = SOME A' /\ keeps A A' /\ A'.M = A.M /\ A'.RD = A.RD /\ A'.WR = A.WR /\
       vm_blk (set_reg r a (load_le m (w2n (r b + sw2sw imm)) (width_bytes wd))) A'
Proof
  strip_tac >> drule_all ea_low >> strip_tac >>
  qabbrev_tac `x = w2n (r b + sw2sw imm)` >> fs [in_bounds_def] >>
  Cases_on `wd` >> fs [width_bytes_def, load_code_def, ld_acc_def] >>
  imp_res_tac vm_blk_slots >> bytes_tac 8 >>
  full_simp_tac (srw_ss () ++ ARITH_ss) data_rw >> rpt conj_tac >>
  TRY (simp [keeps_def, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  irule vm_blk_put >> simp [] >> qexists_tac `A` >> simp [] >> irule upd2 >>
  simp [load_le_8, load_le_4, load_le_2] >> BBLAST_TAC
QED

(* ---- Stores ---- *)

Theorem vm_mem_write:
  vm_mem p m A /\ x + n <= p.mem_size /\ A'.R ESI = A.R ESI /\ A'.RD = A.RD /\ A'.WR = A.WR /\
  (!k. k < n ==> A'.M (A.R ESI + n2w x + n2w k) = byte_of v k) /\
  (!y. y < p.mem_size /\ ~(x <= y /\ y < x + n) ==> A'.M (A.R ESI + n2w y) = A.M (A.R ESI + n2w y)) ==>
  vm_mem p (mem_write m x n v) A'
Proof
  rw [vm_mem_def, mem_write_def] >> rw [] >> fs [] >>
  qpat_x_assum `!k. k < n ==> _` (qspec_then `x' - x` mp_tac) >> rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  simp [word_add_n2w]
QED

(* The store's bytes, and memory elsewhere as it was. *)
Theorem store_run:
  vm_blk r A /\ vm_mem p m A /\ a < 16 /\ b < 16 /\ in_bounds p (w2n (r b + sw2sw imm)) (width_bytes wd) ==>
  ?A'. aseq (store_code wd a b imm) A = SOME A' /\ keeps A A' /\ A'.B = A.B /\ A'.RD = A.RD /\ A'.WR = A.WR /\
       (!k. k < width_bytes wd ==> A'.M (A.R ESI + n2w (w2n (r b + sw2sw imm)) + n2w k) = byte_of (r a) k) /\
       (!c. (!k. k < width_bytes wd ==> c <> A.R ESI + n2w (w2n (r b + sw2sw imm)) + n2w k) ==> A'.M c = A.M c)
Proof
  strip_tac >> drule_all ea_low >> strip_tac >>
  qabbrev_tac `x = w2n (r b + sw2sw imm)` >> fs [in_bounds_def] >>
  Cases_on `wd` >> fs [width_bytes_def, store_code_def, st_acc_def] >>
  imp_res_tac vm_blk_slots >> bytes_tac 8 >>
  full_simp_tac (srw_ss () ++ ARITH_ss) data_rw >> rpt conj_tac >>
  TRY (simp [keeps_def, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  simp_tac (srw_ss ()) [arithmeticTheory.BOUNDED_FORALL_THM] >> rpt strip_tac >>
  asm_simp_tac (srw_ss ()) [word2bytes_4, byte_of_def] >> BBLAST_TAC
QED

Theorem addr_k:
  n2w y + (e : word32) = n2w k + n2w x + e /\ y < 4294967296 /\ k + x < 4294967296 ==> y = k + x
Proof
  rewrite_tac [word_add_n2w, WORD_EQ_ADD_RCANCEL, n2w_11, dimword_32] >> strip_tac >> fs [arithmeticTheory.LESS_MOD]
QED

Theorem store_seq:
  vm_blk r A /\ vm_mem p m A /\ a < 16 /\ b < 16 /\ in_bounds p (w2n (r b + sw2sw imm)) (width_bytes wd) ==>
  ?A'. aseq (store_code wd a b imm) A = SOME A' /\ keeps A A' /\ A'.B = A.B /\ A'.RD = A.RD /\ A'.WR = A.WR /\
       vm_mem p (mem_write m (w2n (r b + sw2sw imm)) (width_bytes wd) (r a)) A' /\
       !c. (!y. y < p.mem_size ==> c <> A.R ESI + n2w y) ==> A'.M c = A.M c
Proof
  strip_tac >> mp_tac store_run >> impl_tac >- asm_rewrite_tac [] >> strip_tac >> qexists_tac `A'` >> asm_rewrite_tac [] >>
  qabbrev_tac `x = w2n (r b + sw2sw imm)` >> fs [in_bounds_def] >>
  `p.mem_size < dimword (:32)` by fs [vm_mem_def] >> conj_tac
  >- (irule vm_mem_write >> fs [keeps_def] >> qexists_tac `A` >> rw [] >>
      first_x_assum irule >> rpt strip_tac >> drule addr_k >> simp [])
  >> rpt strip_tac >> first_x_assum irule >> rpt strip_tac >> qpat_x_assum `!y. _` (qspec_then `k + x` mp_tac) >>
  rewrite_tac [GSYM word_add_n2w] >> simp []
QED
