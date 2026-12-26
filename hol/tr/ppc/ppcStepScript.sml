(* Backend P, NTL to 32-bit PowerPC (docs/design/translator-ppc.md): what each PowerPC instruction the backend computes with does, as the
   PowerPC model (hol/tr/ppc/model) has it.

   alu names the instructions that write one general register from general registers and an immediate, and nothing else the backend
   reads: each is its destination and a function of the registers. exec_alu says the model's own semantics agrees with it for every
   such instruction; step_alu that PPC_NEXT runs it, from its encoding at an aligned pc; nexts_alus that PPC_NEXT runs a list of them
   placed one after another. What they do to CR0 and CA is left open: the backend's integer code never reads either. *)
Theory ppcStep
Ancestors
  ppcEnc ppc_ ppc_opsem ppc_seq_monad ppc_decoder bit_list
Libs
  wordsLib blastLib

(* ---- The instructions ---- *)

(* rA, or 0 when the field is 0, as addi and addis read it. *)
Definition rz_def:
  rz (g : ppc_reg -> word32) (a : word5) = if a = 0w then 0w else g (PPC_IR a)
End

Definition alu_def:
  alu i : (word5 # ((ppc_reg -> word32) -> word32)) option =
    case i of
    | Padd d a b => SOME (d, \g. g (PPC_IR a) + g (PPC_IR b))
    | Paddi d a k => SOME (d, \g. rz g a + sw2sw k)
    | Paddis d a k => SOME (d, \g. rz g a + (sw2sw k << 16))
    | Pand_ a s b => SOME (a, \g. g (PPC_IR s) && g (PPC_IR b))
    | Pandc a s b => SOME (a, \g. g (PPC_IR s) && ~g (PPC_IR b))
    | Pandi_ a s k => SOME (a, \g. g (PPC_IR s) && w2w k)
    | Pandis_ a s k => SOME (a, \g. g (PPC_IR s) && (w2w k << 16))
    | Peqv a s b => SOME (a, \g. ~(g (PPC_IR s) ?? g (PPC_IR b)))
    | Pextsb a s => SOME (a, \g. sw2sw (w2w (g (PPC_IR s)) : word8))
    | Pextsh a s => SOME (a, \g. sw2sw (w2w (g (PPC_IR s)) : word16))
    | Pmullw d a b => SOME (d, \g. g (PPC_IR a) * g (PPC_IR b))
    | Pmulli d a k => SOME (d, \g. g (PPC_IR a) * sw2sw k)
    | Pnand a s b => SOME (a, \g. ~(g (PPC_IR s) && g (PPC_IR b)))
    | Pnor a s b => SOME (a, \g. ~(g (PPC_IR s) || g (PPC_IR b)))
    | Por a s b => SOME (a, \g. g (PPC_IR s) || g (PPC_IR b))
    | Porc a s b => SOME (a, \g. g (PPC_IR s) || ~g (PPC_IR b))
    | Pori a s k => SOME (a, \g. g (PPC_IR s) || w2w k)
    | Poris a s k => SOME (a, \g. g (PPC_IR s) || (w2w k << 16))
    | Pslw a s b => SOME (a, \g. g (PPC_IR s) << w2n (w2w (g (PPC_IR b)) : word6))
    | Psraw a s b => SOME (a, \g. g (PPC_IR s) >> w2n (w2w (g (PPC_IR b)) : word6))
    | Psrawi a s n => SOME (a, \g. g (PPC_IR s) >> w2n (w2w (w2w n : word32) : word6))
    | Psrw a s b => SOME (a, \g. g (PPC_IR s) >>> w2n (w2w (g (PPC_IR b)) : word6))
    | Psubfc d a b => SOME (d, \g. g (PPC_IR b) - g (PPC_IR a))
    | Psubfic d a k => SOME (d, \g. sw2sw k - g (PPC_IR a))
    | Pxor a s b => SOME (a, \g. g (PPC_IR s) ?? g (PPC_IR b))
    | Pxori a s k => SOME (a, \g. g (PPC_IR s) ?? w2w k)
    | Pxoris a s k => SOME (a, \g. g (PPC_IR s) ?? (w2w k << 16))
    | _ => NONE
End

(* The general registers after one, and after a list. *)
Definition alu_upd_def:
  alu_upd i (g : ppc_reg -> word32) = case alu i of SOME (d, f) => (PPC_IR d =+ f g) g | NONE => g
End

Definition run_alu_def:
  run_alu [] g = g /\
  run_alu (i :: is) g = run_alu is (alu_upd i g)
End

(* None of them reads the pc. *)
Theorem alu_pc:
  alu i = SOME (d, f) ==> f ((PPC_PC =+ x) g) = f g
Proof
  Cases_on `i` >> simp [alu_def] >> rw [] >> simp [rz_def, combinTheory.APPLY_UPDATE_THM]
QED

(* ---- The model agrees ---- *)

val ss = [OK_nextinstr_def, bit_update_def, const_high_def, const_low_def, const_high_s_def, const_low_s_def, effective_address_def,
  goto_label_def, gpr_or_zero_def, no_carry_def, ppc_sint_cmp_def, ppc_uint_cmp_def, read_bit_word_def, read_ireg_def,
  reg_update_def, sint_compare_def, sint_reg_update_def, uint_compare_def, uint_reg_update_def, seq_monad_thm, write_reg_def,
  read_reg_def, write_mem_def, read_mem_def, read_status_def, write_status_def, write_reg_seq_def, read_reg_seq_def,
  write_status_seq_def, constT_def, seqT_def, parT_def, parT_unit_def, failureT_def, PREAD_CLAUSES, PREAD_R_def, PWRITE_R_def,
  PWRITE_S_def, opmonTheory.option_apply_def, combinTheory.APPLY_UPDATE_THM, wordsTheory.w2w_id, wordsTheory.w2w_0];

Theorem exec_alu:
  alu i = SOME (d, f) ==>
  ?st'. ppc_exec_instr ii i (r, st, m) = SOME ((), ((PPC_PC =+ r PPC_PC + 4w) ((PPC_IR d =+ f r) r), st', m))
Proof
  Cases_on `i` >> simp [alu_def, ppc_exec_instr_def] >> strip_tac >> rpt BasicProvers.VAR_EQ_TAC >>
  simp (rz_def :: ss) >> rw [] >> fs (rz_def :: ss) >> simp [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [] >>
  fs [wordsTheory.WORD_ADD_0]
QED

(* The four bytes of w at a, big-endian. *)
Definition word_at_def:
  word_at (m : word32 -> word8 option) a (w : word32) <=>
    m a = SOME ((31 >< 24) w) /\ m (a + 1w) = SOME ((23 >< 16) w) /\ m (a + 2w) = SOME ((15 >< 8) w) /\
    m (a + 3w) = SOME ((7 >< 0) w)
End

val w2bits_8 = ppcEncTheory.w2bits_8;

Theorem w2bits_bytes:
  w2bits ((7 >< 0) w : word8) ++ w2bits ((15 >< 8) w : word8) ++ w2bits ((23 >< 16) w : word8) ++
  w2bits ((31 >< 24) (w : word32) : word8) = w2bits w
Proof
  rewrite_tac [w2bits_8, ppcEncTheory.w2bits_32, listTheory.APPEND] >> simp [] >> BBLAST_TAC
QED

Theorem step_alu:
  alu i = SOME (d, f) /\ dec_ok i /\ r PPC_PC && 3w = 0w /\ word_at m (r PPC_PC) (enc i) ==>
  ?st'. PPC_NEXT (r, st, m) = SOME ((PPC_PC =+ r PPC_PC + 4w) ((PPC_IR d =+ f r) r), st', m)
Proof
  rw [word_at_def, dec_ok_def] >>
  qpat_x_assum `alu _ = _` (fn th => strip_assume_tac (Q.INST [`ii` |-> `iiid_dummy`] (MATCH_MP exec_alu th))) >>
  qexists_tac `st'` >>
  mp_tac (Q.INST [`xs` |-> `w2bits (enc i)`, `s` |-> `(r, st, m)`, `tt` |-> `()`,
                  `s'` |-> `((PPC_PC =+ r PPC_PC + 4w) ((PPC_IR d =+ f r) r), st', m)`] PPC_NEXT_THM) >>
  simp [] >>
  disch_then (qspecl_then [`(31 >< 24) (enc i)`, `(23 >< 16) (enc i)`, `(15 >< 8) (enc i)`, `(7 >< 0) (enc i)`] mp_tac) >>
  simp [w2bits_bytes, PREAD_R_def, PREAD_M_def, wordsTheory.WORD_ADD_0]
QED

(* ---- Straight-line code ---- *)

Definition code_at_def:
  (code_at m a [] <=> T) /\
  (code_at m a (i :: is) <=> word_at m a (enc i) /\ code_at m (a + 4w) is)
End

Definition nexts_def:
  nexts 0 s = SOME s /\
  nexts (SUC n) s = case PPC_NEXT s of NONE => NONE | SOME s' => nexts n s'
End

Definition alu_ok_def:
  alu_ok i <=> IS_SOME (alu i) /\ dec_ok i
End

Theorem run_alu_pc:
  !is g. EVERY alu_ok is ==> run_alu is ((PPC_PC =+ x) g) = (PPC_PC =+ x) (run_alu is g)
Proof
  Induct >> rw [run_alu_def, alu_ok_def, alu_upd_def] >> Cases_on `alu h` >> fs [] >> Cases_on `x'` >>
  drule alu_pc >> rw [] >>
  `(PPC_IR q =+ r g) ((PPC_PC =+ x) g) = (PPC_PC =+ x) ((PPC_IR q =+ r g) g)` by
    (match_mp_tac combinTheory.UPDATE_COMMUTES >> simp []) >> simp []
QED

Theorem nexts_alus:
  !is r st. EVERY alu_ok is /\ r PPC_PC && 3w = 0w /\ code_at m (r PPC_PC) is ==>
    ?st'. nexts (LENGTH is) (r, st, m) = SOME ((PPC_PC =+ r PPC_PC + n2w (4 * LENGTH is)) (run_alu is r), st', m)
Proof
  Induct >- rw [nexts_def, run_alu_def] >>
  rpt strip_tac >> fs [code_at_def, alu_ok_def] >> Cases_on `alu h` >> fs [] >> PairCases_on `x` >>
  `?st1. PPC_NEXT (r, st, m) = SOME ((PPC_PC =+ r PPC_PC + 4w) ((PPC_IR x0 =+ x1 r) r), st1, m)` by
    (irule step_alu >> fs [] >> qexists_tac `h` >> fs []) >>
  simp [nexts_def] >>
  first_x_assum (qspecl_then [`(PPC_PC =+ r PPC_PC + 4w) ((PPC_IR x0 =+ x1 r) r)`, `st1`] mp_tac) >>
  impl_tac >- (conj_tac >- (simp [combinTheory.APPLY_UPDATE_THM] >> qpat_x_assum `3w && _ = 0w` mp_tac >> BBLAST_TAC) >>
               simp [combinTheory.APPLY_UPDATE_THM]) >>
  strip_tac >> qexists_tac `st'` >> pop_assum mp_tac >>
  simp [run_alu_def, alu_upd_def, run_alu_pc, combinTheory.APPLY_UPDATE_THM, combinTheory.UPDATE_EQ,
    arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

(* ---- Every instruction, from its semantics ----

   step_exec: PPC_NEXT runs an instruction the decoder gives back, from its encoding at an aligned pc, as the model's semantics says.
   The lemmas after it say what that semantics does for each instruction the shared code and the blocks use besides the alu ones. *)

Theorem step_exec:
  dec_ok i /\ r PPC_PC && 3w = 0w /\ word_at m (r PPC_PC) (enc i) /\
  ppc_exec_instr iiid_dummy i (r, st, m) = SOME ((), s') ==> PPC_NEXT (r, st, m) = SOME s'
Proof
  rw [word_at_def, dec_ok_def] >>
  mp_tac (Q.INST [`xs` |-> `w2bits (enc i)`, `s` |-> `(r, st, m)`, `tt` |-> `()`] PPC_NEXT_THM) >> simp [] >>
  disch_then (qspecl_then [`(31 >< 24) (enc i)`, `(23 >< 16) (enc i)`, `(15 >< 8) (enc i)`, `(7 >< 0) (enc i)`] mp_tac) >>
  simp [w2bits_bytes, PREAD_R_def, PREAD_M_def, wordsTheory.WORD_ADD_0]
QED

(* The four bytes of w written at a, big-endian, the order stw writes them in. *)
Definition put_word_def:
  put_word (m : word32 -> word8 option) a (w : word32) =
    (a + 3w =+ SOME ((7 >< 0) w)) ((a + 2w =+ SOME ((15 >< 8) w)) ((a + 1w =+ SOME ((23 >< 16) w)) ((a =+ SOME ((31 >< 24) w)) m)))
End

Definition mapped_def:
  mapped (m : word32 -> word8 option) a <=> IS_SOME (m a) /\ IS_SOME (m (a + 1w)) /\ IS_SOME (m (a + 2w)) /\ IS_SOME (m (a + 3w))
End

(* CR0 after a compare: LT, GT and EQ known, SO not. *)
Definition cmp_st_def:
  cmp_st lt gt eq (st : ppc_bit -> bool option) =
    (PPC_CR0 3w =+ NONE) ((PPC_CR0 2w =+ SOME eq) ((PPC_CR0 1w =+ SOME gt) ((PPC_CR0 0w =+ SOME lt) st)))
End

(* The address a load or store with base field a and offset k reads. *)
Definition ea_def:
  ea g (a : word5) (k : word16) = rz g a + sw2sw k
End

val ss2 = ss @ [write_mem_seq_def, read_mem_seq_def, PREAD_M_def, PWRITE_M_def, PREAD_S_def, reg_load_def, load_word_def,
  read_mem_aux_def, assertT_def, reg_store_def, ppc_write_mem_aux_def, bit_listTheory.address_aligned_def,
  ppc_branch_condition_def, bit_listTheory.word2bytes_def, wordsTheory.WORD_ADD_0];

val ex = simp (ppc_exec_instr_def :: rz_def :: ea_def :: cmp_st_def :: ss2);

Theorem exec_b:
  ppc_exec_instr ii (Pb li) (r, st, m) = SOME ((), ((PPC_PC =+ r PPC_PC + sw2sw li * 4w) r, st, m))
Proof
  ex
QED

Theorem exec_cmpwi:
  ppc_exec_instr ii (Pcmpwi a k) (r, st, m) =
  SOME ((), ((PPC_PC =+ r PPC_PC + 4w) r, cmp_st (r (PPC_IR a) < sw2sw k) (sw2sw k < r (PPC_IR a)) (r (PPC_IR a) = sw2sw k) st, m))
Proof
  ex
QED

Theorem exec_cmplwi:
  ppc_exec_instr ii (Pcmplwi a k) (r, st, m) =
  SOME ((), ((PPC_PC =+ r PPC_PC + 4w) r, cmp_st (r (PPC_IR a) <+ w2w k) (w2w k <+ r (PPC_IR a)) (r (PPC_IR a) = w2w k) st, m))
Proof
  ex
QED

Theorem exec_cmplw:
  ppc_exec_instr ii (Pcmplw a b) (r, st, m) =
  SOME ((), ((PPC_PC =+ r PPC_PC + 4w) r,
             cmp_st (r (PPC_IR a) <+ r (PPC_IR b)) (r (PPC_IR b) <+ r (PPC_IR a)) (r (PPC_IR a) = r (PPC_IR b)) st, m))
Proof
  ex
QED

Theorem exec_mtctr:
  ppc_exec_instr ii (Pmtctr s) (r, st, m) = SOME ((), ((PPC_PC =+ r PPC_PC + 4w) ((PPC_CTR =+ r (PPC_IR s)) r), st, m))
Proof
  ex
QED

Theorem exec_mtlr:
  ppc_exec_instr ii (Pmtlr s) (r, st, m) = SOME ((), ((PPC_PC =+ r PPC_PC + 4w) ((PPC_LR =+ r (PPC_IR s)) r), st, m))
Proof
  ex
QED

Theorem exec_mflr:
  ppc_exec_instr ii (Pmflr d) (r, st, m) = SOME ((), ((PPC_PC =+ r PPC_PC + 4w) ((PPC_IR d =+ r PPC_LR) r), st, m))
Proof
  ex
QED

Theorem exec_bctr:
  ppc_exec_instr ii Pbctr (r, st, m) = SOME ((), ((PPC_PC =+ r PPC_CTR) r, st, m))
Proof
  ex
QED

Theorem exec_bctrl:
  ppc_exec_instr ii Pbctrl (r, st, m) = SOME ((), ((PPC_LR =+ r PPC_PC + 4w) ((PPC_PC =+ r PPC_CTR) r), st, m))
Proof
  ex
QED

Theorem exec_bl:
  ppc_exec_instr ii (Pbl li) (r, st, m) =
  SOME ((), ((PPC_LR =+ r PPC_PC + 4w) ((PPC_PC =+ r PPC_PC + sw2sw li * 4w) r), st, m))
Proof
  ex
QED

Theorem exec_blr:
  ppc_exec_instr ii Pblr (r, st, m) = SOME ((), ((PPC_PC =+ r PPC_LR) r, st, m))
Proof
  ex
QED

Theorem exec_bc:
  st (PPC_CR0 bi) = SOME b ==>
  ppc_exec_instr ii (Pbc bo bi bd) (r, st, m) =
  SOME ((), ((PPC_PC =+ if ppc_branch_condition bo b then r PPC_PC + sw2sw bd * 4w else r PPC_PC + 4w) r, st, m))
Proof
  rw [] >> simp (ppc_exec_instr_def :: PREAD_S_def :: ss) >> rw [] >> simp ss >> simp [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM]
QED

Theorem exec_lwz:
  word_at m (ea r a k) v /\ ea r a k && 3w = 0w ==>
  ppc_exec_instr ii (Plwz d k a) (r, st, m) = SOME ((), ((PPC_PC =+ r PPC_PC + 4w) ((PPC_IR d =+ v) r), st, m))
Proof
  Cases_on `a = 0w` >> fs [word_at_def, ea_def, rz_def] >> strip_tac >> simp (ppc_exec_instr_def :: ss2) >>
  simp [bit_listTheory.bytes2word_def, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [] >> BBLAST_TAC
QED

Theorem exec_lbz:
  m (ea r a k) = SOME b ==>
  ppc_exec_instr ii (Plbz d k a) (r, st, m) = SOME ((), ((PPC_PC =+ r PPC_PC + 4w) ((PPC_IR d =+ w2w b) r), st, m))
Proof
  Cases_on `a = 0w` >> fs [ea_def, rz_def] >> strip_tac >> simp (ppc_exec_instr_def :: ss2) >>
  simp [bit_listTheory.bytes2word_def, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM]
QED

(* ---- Stores ---- *)

Theorem assert_T[local]:
  assertT T f = f
Proof
  simp ([FUN_EQ_THM, assertT_def] @ ss)
QED

Theorem w2b4[local]:
  word2bytes 4 (x : word32) = [(7 >< 0) x; (15 >< 8) x; (23 >< 16) x; (31 >< 24) x]
Proof
  rewrite_tac [Once bit_listTheory.word2bytes_def] >> simp [] >> rewrite_tac [Once bit_listTheory.word2bytes_def] >> simp [] >>
  rewrite_tac [Once bit_listTheory.word2bytes_def] >> simp [] >> rewrite_tac [Once bit_listTheory.word2bytes_def] >> simp [] >>
  rewrite_tac [Once bit_listTheory.word2bytes_def] >> simp [] >> BBLAST_TAC
QED

Theorem w2b1[local]:
  word2bytes 1 (x : word32) = [(7 >< 0) x]
Proof
  rewrite_tac [Once bit_listTheory.word2bytes_def] >> simp [] >> rewrite_tac [Once bit_listTheory.word2bytes_def] >> simp []
QED

Theorem write4[local]:
  IS_SOME (m a) /\ IS_SOME (m (a + 1w)) /\ IS_SOME (m (a + 2w)) /\ IS_SOME (m (a + 3w : word32)) ==>
  ppc_write_mem_aux ii a [x0; x1; x2; x3] (r, st, m) =
  SOME ((), (r, st, (a + 3w =+ SOME x3) ((a + 2w =+ SOME x2) ((a + 1w =+ SOME x1) ((a =+ SOME x0) m)))))
Proof
  rw [optionTheory.IS_SOME_EXISTS] >>
  `a <> a + 1w /\ a <> a + 2w /\ a <> a + 3w /\ a + 1w <> a + 2w /\ a + 1w <> a + 3w /\ a + 2w <> a + 3w` by BBLAST_TAC >>
  simp ([ppc_write_mem_aux_def, write_mem_seq_def, PREAD_M_def, PWRITE_M_def, wordsTheory.WORD_ADD_ASSOC] @ ss)
QED

Theorem write1[local]:
  IS_SOME (m a) ==> ppc_write_mem_aux ii a [x0] (r, st, m) = SOME ((), (r, st, (a =+ SOME x0) m))
Proof
  rw [optionTheory.IS_SOME_EXISTS] >> simp ([ppc_write_mem_aux_def, write_mem_seq_def, PREAD_M_def, PWRITE_M_def] @ ss)
QED

val ss_ea = filter (fn th => not (exists (fn d => aconv (concl th) (concl d))
  [effective_address_def, gpr_or_zero_def, const_low_s_def])) ss;

Theorem exec_stw:
  mapped m (ea r a k) /\ ea r a k && 3w = 0w ==>
  ppc_exec_instr ii (Pstw s k a) (r, st, m) = SOME ((), ((PPC_PC =+ r PPC_PC + 4w) r, st, put_word m (ea r a k) (r (PPC_IR s))))
Proof
  rw [mapped_def] >> qabbrev_tac `x = ea r a k` >>
  `effective_address (gpr_or_zero ii a) (const_low_s k) (r, st, m) = SOME (x, (r, st, m))` by
    (unabbrev_all_tac >> rw (ea_def :: rz_def :: ss)) >>
  PURE_REWRITE_TAC [ppc_exec_instr_def, OK_nextinstr_def, reg_store_def] >>
  simp ([bit_listTheory.address_aligned_def, assert_T, w2b4, write4] @ ss_ea) >> simp [put_word_def]
QED

Theorem exec_stb:
  IS_SOME (m (ea r a k)) ==>
  ppc_exec_instr ii (Pstb s k a) (r, st, m) =
  SOME ((), ((PPC_PC =+ r PPC_PC + 4w) r, st, (ea r a k =+ SOME ((7 >< 0) (r (PPC_IR s)))) m))
Proof
  rw [] >> qabbrev_tac `x = ea r a k` >>
  `effective_address (gpr_or_zero ii a) (const_low_s k) (r, st, m) = SOME (x, (r, st, m))` by
    (unabbrev_all_tac >> rw (ea_def :: rz_def :: ss)) >>
  PURE_REWRITE_TAC [ppc_exec_instr_def, OK_nextinstr_def, reg_store_def] >>
  simp ([bit_listTheory.address_aligned_def, assert_T, w2b1, write1] @ ss_ea)
QED

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
