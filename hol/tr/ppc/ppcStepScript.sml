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
