(* Backend B, NTL to Arm64 (docs/design/translator.md): where the VM's state lives in an Arm64 state, the Arm64 code each NTL
   operation becomes, and one lemma per operation, that its code run from a state holding the VM state ends holding the state the
   operation leaves (nop_eval in ntlScript.sml). *)
Theory a64Lower
Ancestors
  machine ntl a64Step
Libs
  wordsLib blastLib

(* ---- Where the VM's state lives ---- *)

(* VM register j: r0 to r9 in x19 to x28, r10 to r15 in x9 to x14. *)
Definition vreg_def:
  vreg (j:num) : word5 = if j < 10 then n2w (j + 19) else n2w (j - 1)
End

Theorem vreg_11:
  !a b. a < 16 /\ b < 16 ==> (vreg a = vreg b <=> a = b)
Proof
  rw [vreg_def] >> fs []
QED

(* No VM register is register 31, the fuel's x15, or a register the code uses for anything else (x0 to x8, x16 to x18). *)
Theorem vreg_not:
  !j. j < 16 ==> vreg j <> 31w /\ vreg j <> 15w /\ vreg j <> 0w /\ vreg j <> 1w /\ vreg j <> 2w /\ vreg j <> 3w /\
                 vreg j <> 4w /\ vreg j <> 5w /\ vreg j <> 6w /\ vreg j <> 7w /\ vreg j <> 8w /\ vreg j <> 16w /\
                 vreg j <> 17w /\ vreg j <> 18w /\ vreg j <> 29w
Proof
  rw [vreg_def]
QED

(* The VM's registers in theirs. *)
Definition a64_regs_def:
  a64_regs (s : state) (ms : arm8_state) <=> !j. j < 16 ==> ms.REG (vreg j) = s.regs j
End

(* ---- The code ---- *)

Definition code_at_def:
  code_at m a [] = T /\
  code_at m a (i :: is) = (word_at m a (enc i) /\ code_at m (a + 4w) is)
End

Definition a64_next_def:
  a64_next ms ms' <=> NextStateARM8 ms = SOME ms'
End

(* cmp xb, xc; then cset xa on cnd, as csinc xa, xzr, xzr on its inverse cnd. *)
Definition cmp_set_def:
  cmp_set cnd a b c =
    [Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, vreg c, 0w, vreg b, 31w));
     Data (ConditionalSelect@64 (1w, F, T, cnd, 31w, 31w, vreg a))]
End

(* NAlu f a b c. The checked operations are handed over to vm_step, so they have no code here. *)
Definition alu_code_def:
  alu_code f a b c =
    case f of
    | Add => SOME [Data (AddSubShiftedRegister@64 (1w, F, F, ShiftType_LSL, vreg c, 0w, vreg b, vreg a))]
    | Sub => SOME [Data (AddSubShiftedRegister@64 (1w, T, F, ShiftType_LSL, vreg c, 0w, vreg b, vreg a))]
    | Mul => SOME [Data (MultiplyAddSub@64 (1w, F, vreg c, 31w, vreg b, vreg a))]
    | And => SOME [Data (LogicalShiftedRegister@64 (1w, LogicalOp_AND, F, F, ShiftType_LSL, 0, vreg c, vreg b, vreg a))]
    | Or => SOME [Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, vreg c, vreg b, vreg a))]
    | Xor => SOME [Data (LogicalShiftedRegister@64 (1w, LogicalOp_EOR, F, F, ShiftType_LSL, 0, vreg c, vreg b, vreg a))]
    | Shl => SOME [Data (Shift@64 (1w, ShiftType_LSL, vreg c, vreg b, vreg a))]
    | Shr => SOME [Data (Shift@64 (1w, ShiftType_LSR, vreg c, vreg b, vreg a))]
    | Sra => SOME [Data (Shift@64 (1w, ShiftType_ASR, vreg c, vreg b, vreg a))]
    | Mulhu => SOME [Data (MultiplyHigh (F, vreg c, vreg b, vreg a))]
    | Ltu => SOME (cmp_set 2w a b c)     (* cset lo: csinc on hs *)
    | Eq => SOME (cmp_set 1w a b c)      (* cset eq: csinc on ne *)
    | Slt => SOME (cmp_set 10w a b c)    (* cset lt: csinc on ge *)
    | _ => NONE
End

(* ---- What the code does ---- *)

(* What an operation's code leaves alone: the memory, the stack pointer, the fuel and every register that holds no VM register. *)
Definition a64_keeps_def:
  a64_keeps ms ms' <=>
    ms'.MEM = ms.MEM /\ ms'.SP_EL0 = ms.SP_EL0 /\ a64_ok ms' /\
    (!r. (!j. j < 16 ==> r <> vreg j) ==> ms'.REG r = ms.REG r)
End

Theorem slt_flags[local]:
  !x y : word64. ((word_msb (x - y) <=> word_msb x <> word_msb y /\ word_msb (x - y) <> word_msb x) <=> y <= x) /\
  ((y <=+ x) <=> ~(x <+ y))
Proof
  rpt gen_tac >> BBLAST_TAC
QED

Theorem aligned_4[local]:
  aligned 2 (pc : word64) ==> aligned 2 (pc + 4w)
Proof
  rw [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

Theorem aligned_8[local]:
  aligned 2 (pc : word64) ==> aligned 2 (pc + 8w)
Proof
  rw [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

(* One instruction that writes VM register a and nothing else. *)
Theorem one_step:
  NextStateARM8 ms = SOME (set_x ms (vreg a) v) /\ a < 16 /\ a64_ok ms /\ a64_regs s ms ==>
  ?ms'. a64_next ms ms' /\ ms'.PC = ms.PC + 4w /\ a64_keeps ms ms' /\ a64_regs (set_r s a v) ms'
Proof
  rw [a64_next_def] >>
  fs [set_x_def, a64_keeps_def, a64_ok_def, aligned_4, a64_regs_def, set_r_def, set_reg_def,
      combinTheory.APPLY_UPDATE_THM] >>
  rw [] >> gvs [vreg_11] >> metis_tac []
QED

(* cmp xb, xc, then csinc xa on cnd. *)
Theorem cmp_set_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ a64_regs s ms /\ a64_ok ms /\ code_at ms.MEM ms.PC (cmp_set cnd a b c) ==>
  ?ms'. NRC a64_next 2 ms ms' /\ ms'.PC = ms.PC + 8w /\ a64_keeps ms ms' /\
        ms'.PSTATE = sub_flags ms.PSTATE (s.regs b) (s.regs c) /\
        a64_regs (set_r s a
          (if ConditionTest (cnd, word_msb (s.regs b - s.regs c), s.regs b = s.regs c, s.regs c <=+ s.regs b,
                             word_msb (s.regs b) <> word_msb (s.regs c) /\
                             word_msb (s.regs b - s.regs c) <> word_msb (s.regs b)) then 0w else 1w)) ms'
Proof
  simp [cmp_set_def, code_at_def] >> strip_tac >>
  `vreg a <> 31w /\ vreg b <> 31w /\ vreg c <> 31w` by metis_tac [vreg_not] >>
  drule_all step_cmp >> strip_tac >>
  qabbrev_tac `ms1 = ms with <| PC := ms.PC + 4w ; PSTATE := sub_flags ms.PSTATE (ms.REG (vreg b)) (ms.REG (vreg c)) ;
                                branch_hint := NONE |>` >>
  `a64_ok ms1 /\ word_at ms1.MEM ms1.PC (enc (Data (ConditionalSelect@64 (1w, F, T, cnd, 31w, 31w, vreg a))))`
    by (unabbrev_all_tac >> fs [a64_ok_def, aligned_4, sub_flags_def]) >>
  drule_all step_csinc >> strip_tac >>
  qexists_tac `set_x ms1 (vreg a)
    (if ConditionTest (cnd, ms1.PSTATE.N, ms1.PSTATE.Z, ms1.PSTATE.C, ms1.PSTATE.V) then 0w else 1w)` >>
  rpt conj_tac
  >- (rewrite_tac [arithmeticTheory.TWO, arithmeticTheory.ONE, arithmeticTheory.NRC] >> simp [a64_next_def] >>
      qexists_tac `ms1` >> simp [])
  >- (unabbrev_all_tac >> simp [set_x_def])
  >- (unabbrev_all_tac >> rw [a64_keeps_def, set_x_def, a64_ok_def, combinTheory.APPLY_UPDATE_THM] >>
      fs [a64_ok_def, aligned_4, aligned_8])
  >- (unabbrev_all_tac >> fs [a64_regs_def, set_x_def])
  >> unabbrev_all_tac >> fs [a64_regs_def, set_x_def, set_r_def, set_reg_def, sub_flags_def, combinTheory.APPLY_UPDATE_THM] >>
  rw [] >> gvs [vreg_11]
QED

(* The value cset leaves after cmp, for each of the three compares. *)
Theorem cmp_vals[local]:
  !x y : word64.
    (if ConditionTest (2w, word_msb (x - y), x = y, y <=+ x, word_msb x <> word_msb y /\ word_msb (x - y) <> word_msb x)
     then 0w else 1w) = alu_eval Ltu x y /\
    (if ConditionTest (1w, word_msb (x - y), x = y, y <=+ x, word_msb x <> word_msb y /\ word_msb (x - y) <> word_msb x)
     then 0w else 1w) = alu_eval Eq x y /\
    (if ConditionTest (10w, word_msb (x - y), x = y, y <=+ x, word_msb x <> word_msb y /\ word_msb (x - y) <> word_msb x)
     then 0w else 1w) = alu_eval Slt x y
Proof
  rpt gen_tac >> simp [alu_eval_def, arm8_stepTheory.ConditionTest] >> rw [] >> FULL_BBLAST_TAC
QED

(* The condition cset tests for each compare: the result is 0 when it holds. *)
Definition cmp_cnd_def:
  cmp_cnd f = case f of Ltu => SOME (2w : word4) | Eq => SOME 1w | Slt => SOME 10w | _ => NONE
End

(* A compare's code leaves the flags telling whether its result is 0. *)
Theorem cmp_flags:
  cmp_cnd f = SOME cnd /\ alu_code f a b c = SOME is /\ a < 16 /\ b < 16 /\ c < 16 /\ a64_regs s ms /\ a64_ok ms /\
  code_at ms.MEM ms.PC is ==>
  ?ms'. NRC a64_next (LENGTH is) ms ms' /\ ms'.PC = ms.PC + n2w (4 * LENGTH is) /\ a64_keeps ms ms' /\
        a64_regs (set_r s a (alu_eval f (s.regs b) (s.regs c))) ms' /\
        (ConditionTest (cnd, ms'.PSTATE.N, ms'.PSTATE.Z, ms'.PSTATE.C, ms'.PSTATE.V) <=> alu_eval f (s.regs b) (s.regs c) = 0w)
Proof
  rpt strip_tac >> Cases_on `f` >> gvs [cmp_cnd_def, alu_code_def] >>
  drule_all cmp_set_correct >> strip_tac >> qexists_tac `ms'` >> fs [cmp_set_def, GSYM cmp_vals] >>
  simp [sub_flags_def] >> rw []
QED

fun single th =
  mp_tac (Q.INST [`ra` |-> `vreg a`, `rb` |-> `vreg b`, `rc` |-> `vreg c`] th) >> impl_tac >- fs [code_at_def] >>
  strip_tac >> drule_all one_step >> strip_tac >> qexists_tac `ms'` >> fs [a64_regs_def, alu_eval_def] >>
  NO_TAC;

Theorem alu_code_correct:
  alu_code f a b c = SOME is /\ a < 16 /\ b < 16 /\ c < 16 /\ a64_regs s ms /\ a64_ok ms /\ code_at ms.MEM ms.PC is ==>
  ?ms'. NRC a64_next (LENGTH is) ms ms' /\ ms'.PC = ms.PC + n2w (4 * LENGTH is) /\ a64_keeps ms ms' /\
        a64_regs (set_r s a (alu_eval f (s.regs b) (s.regs c))) ms'
Proof
  rpt strip_tac >> `vreg a <> 31w /\ vreg b <> 31w /\ vreg c <> 31w` by metis_tac [vreg_not] >>
  Cases_on `f` >> gvs [alu_code_def] >>
  TRY (drule_all cmp_set_correct >> disch_then (strip_assume_tac o REWRITE_RULE [cmp_vals]) >>
       qexists_tac `ms'` >> fs [cmp_set_def] >> NO_TAC) >>
  fs [arithmeticTheory.NRC_1] >>
  FIRST (map single [step_add, step_sub, step_mul, step_umulh, step_lslv, step_lsrv, step_asrv, step_and, step_orr,
                     step_eor])
QED

(* NSel a b c d: cmp xb, #0, then csel xa, xc, xd, ne. *)
Definition sel_code_def:
  sel_code a b c d =
    [Data (AddSubImmediate@64 (1w, T, T, w2w (0w : word12), vreg b, 31w));
     Data (ConditionalSelect@64 (1w, F, F, 1w, vreg d, vreg c, vreg a))]
End

Theorem sel_code_correct:
  a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ a64_regs s ms /\ a64_ok ms /\ code_at ms.MEM ms.PC (sel_code a b c d) ==>
  ?ms'. NRC a64_next 2 ms ms' /\ ms'.PC = ms.PC + 8w /\ a64_keeps ms ms' /\
        a64_regs (set_r s a (if s.regs b <> 0w then s.regs c else s.regs d)) ms'
Proof
  rewrite_tac [sel_code_def, code_at_def] >> strip_tac >>
  `vreg a <> 31w /\ vreg b <> 31w /\ vreg c <> 31w /\ vreg d <> 31w` by metis_tac [vreg_not] >>
  mp_tac (Q.INST [`rb` |-> `vreg b`, `i` |-> `0w`] step_cmpi) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `ms1 = ms with <| PC := ms.PC + 4w ; PSTATE := sub_flags ms.PSTATE (ms.REG (vreg b)) (w2w (0w : word12)) ;
                                branch_hint := NONE |>` >>
  `a64_ok ms1 /\ word_at ms1.MEM ms1.PC (enc (Data (ConditionalSelect@64 (1w, F, F, 1w, vreg d, vreg c, vreg a))))`
    by (unabbrev_all_tac >> fs [a64_ok_def, aligned_4, sub_flags_def]) >>
  mp_tac (Q.INST [`ra` |-> `vreg a`, `rb` |-> `vreg c`, `rc` |-> `vreg d`, `cnd` |-> `1w`, `ms` |-> `ms1`] step_csel_reg) >>
  impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `set_x ms1 (vreg a)
    (if ConditionTest (1w, ms1.PSTATE.N, ms1.PSTATE.Z, ms1.PSTATE.C, ms1.PSTATE.V) then ms1.REG (vreg c) else ms1.REG (vreg d))` >>
  rpt conj_tac
  >- (rewrite_tac [arithmeticTheory.TWO, arithmeticTheory.ONE, arithmeticTheory.NRC] >> simp [a64_next_def] >>
      qexists_tac `ms1` >> simp [])
  >- (unabbrev_all_tac >> simp [set_x_def])
  >- (unabbrev_all_tac >> rw [a64_keeps_def, set_x_def, a64_ok_def, combinTheory.APPLY_UPDATE_THM] >>
      fs [a64_ok_def, aligned_4, aligned_8])
  >> unabbrev_all_tac >>
  fs [a64_regs_def, set_x_def, set_r_def, set_reg_def, sub_flags_def, arm8_stepTheory.ConditionTest,
      combinTheory.APPLY_UPDATE_THM] >>
  rw [] >> gvs [vreg_11]
QED
