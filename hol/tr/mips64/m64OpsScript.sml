(* Backend MIPS64 (docs/design/translator-mips64.md): straight-line code, and the NTL operations as MIPS instruction lists.

   ex gives what one straight-line instruction does to the state, as m64Step's lemma for it says; xs runs a list of them. run_seq
   carries xs to NextStateMIPS for code in memory, so each operation's lemma below is about xs alone: what it leaves in its
   destination, and that it touches nothing else but its scratch registers. *)
Theory m64Ops
Ancestors
  machine m64Step
Libs
  wordsLib blastLib

(* ---- Straight-line code ---- *)

Definition ex_def:
  ex i s =
    case i of
    | ArithR (DADDU (rs, rt, rd)) => SOME (set_r s rd (s.gpr rs + s.gpr rt))
    | ArithR (DSUBU (rs, rt, rd)) => SOME (set_r s rd (s.gpr rs - s.gpr rt))
    | ArithR (AND (rs, rt, rd)) => SOME (set_r s rd (s.gpr rs && s.gpr rt))
    | ArithR (OR (rs, rt, rd)) => SOME (set_r s rd (s.gpr rs || s.gpr rt))
    | ArithR (XOR (rs, rt, rd)) => SOME (set_r s rd (s.gpr rs ?? s.gpr rt))
    | ArithR (NOR (rs, rt, rd)) => SOME (set_r s rd (~(s.gpr rs || s.gpr rt)))
    | ArithR (SLT (rs, rt, rd)) => SOME (set_r s rd (v2w [s.gpr rs < s.gpr rt]))
    | ArithR (SLTU (rs, rt, rd)) => SOME (set_r s rd (v2w [s.gpr rs <+ s.gpr rt]))
    | ArithR (MOVN (rs, rt, rd)) => SOME (set_r s rd (if s.gpr rt <> 0w then s.gpr rs else s.gpr rd))
    | Shift (DSLLV (rs, rt, rd)) => SOME (set_r s rd (s.gpr rt << w2n ((5 >< 0) (s.gpr rs) : 6 word)))
    | Shift (DSRLV (rs, rt, rd)) => SOME (set_r s rd (s.gpr rt >>> w2n ((5 >< 0) (s.gpr rs) : 6 word)))
    | Shift (DSRAV (rs, rt, rd)) => SOME (set_r s rd (s.gpr rt >> w2n ((5 >< 0) (s.gpr rs) : 6 word)))
    | Shift (SLL (rt, rd, sa)) => SOME (set_r s rd (sw2sw (((31 >< 0) (s.gpr rt) : word32) << w2n sa)))
    | Shift (DSLL (rt, rd, sa)) => SOME (set_r s rd (s.gpr rt << w2n sa))
    | Shift (DSRL (rt, rd, sa)) => SOME (set_r s rd (s.gpr rt >>> w2n sa))
    | Shift (DSRA (rt, rd, sa)) => SOME (set_r s rd (s.gpr rt >> w2n sa))
    | Shift (DSLL32 (rt, rd, sa)) => SOME (set_r s rd (s.gpr rt << (w2n sa + 32)))
    | Shift (DSRL32 (rt, rd, sa)) => SOME (set_r s rd (s.gpr rt >>> (w2n sa + 32)))
    | Shift (DSRA32 (rt, rd, sa)) => SOME (set_r s rd (s.gpr rt >> (w2n sa + 32)))
    | ArithI (DADDIU (rs, rt, imm)) => SOME (set_r s rt (s.gpr rs + sw2sw imm))
    | ArithI (ORI (rs, rt, imm)) => SOME (set_r s rt (s.gpr rs || w2w imm))
    | ArithI (ANDI (rs, rt, imm)) => SOME (set_r s rt (s.gpr rs && w2w imm))
    | ArithI (XORI (rs, rt, imm)) => SOME (set_r s rt (s.gpr rs ?? w2w imm))
    | ArithI (SLTIU (rs, rt, imm)) => SOME (set_r s rt (v2w [s.gpr rs <+ sw2sw imm]))
    | ArithI (LUI (rt, imm)) => SOME (set_r s rt (sw2sw ((imm @@ (0w : word16)) : word32)))
    | MultDiv (DMULTU (rs, rt)) =>
        SOME (set_hl s ((127 >< 64) ((w2w (s.gpr rs) : 128 word) * w2w (s.gpr rt)))
                       ((63 >< 0) ((w2w (s.gpr rs) : 128 word) * w2w (s.gpr rt))))
    | MultDiv (DDIVU (rs, rt)) =>
        if s.gpr rt = 0w then NONE else SOME (set_hl s (word_mod (s.gpr rs) (s.gpr rt)) (s.gpr rs // s.gpr rt))
    | MultDiv (DDIV (rs, rt)) =>
        if s.gpr rt = 0w then NONE else SOME (set_hl s (word_rem (s.gpr rs) (s.gpr rt)) (word_quot (s.gpr rs) (s.gpr rt)))
    | MultDiv (MFHI rd) => (case s.hi of SOME v => SOME (set_r s rd v) | NONE => NONE)
    | MultDiv (MFLO rd) => (case s.lo of SOME v => SOME (set_r s rd v) | NONE => NONE)
    | Load (LBU (rs, rt, imm)) => SOME (set_ld s rt (w2w (s.MEM (sw2sw imm + s.gpr rs))))
    | _ => NONE
End

(* Every register field of the instruction is not $0. *)
Definition nz_def:
  nz i <=>
    case i of
    | ArithR (DADDU (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | ArithR (DSUBU (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | ArithR (AND (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | ArithR (OR (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | ArithR (XOR (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | ArithR (NOR (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | ArithR (SLT (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | ArithR (SLTU (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | ArithR (MOVN (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | Shift (DSLLV (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | Shift (DSRLV (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | Shift (DSRAV (rs, rt, rd)) => rs <> 0w /\ rt <> 0w /\ rd <> 0w
    | Shift (SLL (rt, rd, sa)) => rt <> 0w /\ rd <> 0w
    | Shift (DSLL (rt, rd, sa)) => rt <> 0w /\ rd <> 0w
    | Shift (DSRL (rt, rd, sa)) => rt <> 0w /\ rd <> 0w
    | Shift (DSRA (rt, rd, sa)) => rt <> 0w /\ rd <> 0w
    | Shift (DSLL32 (rt, rd, sa)) => rt <> 0w /\ rd <> 0w
    | Shift (DSRL32 (rt, rd, sa)) => rt <> 0w /\ rd <> 0w
    | Shift (DSRA32 (rt, rd, sa)) => rt <> 0w /\ rd <> 0w
    | ArithI (DADDIU (rs, rt, imm)) => rs <> 0w /\ rt <> 0w
    | ArithI (ORI (rs, rt, imm)) => rs <> 0w /\ rt <> 0w
    | ArithI (ANDI (rs, rt, imm)) => rs <> 0w /\ rt <> 0w
    | ArithI (XORI (rs, rt, imm)) => rs <> 0w /\ rt <> 0w
    | ArithI (SLTIU (rs, rt, imm)) => rs <> 0w /\ rt <> 0w
    | ArithI (LUI (rt, imm)) => rt <> 0w
    | MultDiv (DMULTU (rs, rt)) => rs <> 0w /\ rt <> 0w
    | MultDiv (DDIVU (rs, rt)) => rs <> 0w /\ rt <> 0w
    | MultDiv (DDIV (rs, rt)) => rs <> 0w /\ rt <> 0w
    | MultDiv (MFHI rd) => rd <> 0w
    | MultDiv (MFLO rd) => rd <> 0w
    | Load (LBU (rs, rt, imm)) => rs <> 0w /\ rt <> 0w
    | _ => F
End

Theorem ex_fields[local]:
  ex i s = SOME s' ==>
  s'.MEM = s.MEM /\ s'.PC = s.PC + 4w /\ s'.BranchDelay = s.BranchDelay /\ s'.BranchTo = s.BranchTo /\
  s'.CP0.Config = s.CP0.Config /\ s'.CP0.Status = s.CP0.Status /\ s'.exception = s.exception /\
  s'.exceptionSignalled = s.exceptionSignalled
Proof
  simp [ex_def] >> BasicProvers.EVERY_CASE_TAC >> rw [] >> simp [set_r_def, set_hl_def, set_ld_def, tick_def]
QED

val steps = [daddu_step, dsubu_step, and_step, or_step, xor_step, nor_step, slt_step, sltu_step, movn_step, dsllv_step,
  dsrlv_step, dsrav_step, sll_step, dsll_step, dsrl_step, dsra_step, dsll32_step, dsrl32_step, dsra32_step, daddiu_step, ori_step,
  andi_step, xori_step, sltiu_step, lui_step, dmultu_step, ddivu_step, ddiv_step, mfhi_step, mflo_step, lbu_step];

Theorem ex_step:
  m64_ok s /\ word_at s.MEM s.PC (enc i) /\ nz i /\ ex i s = SOME s' ==>
  NextStateMIPS s = SOME s' /\ m64_ok s' /\ s'.MEM = s.MEM /\ s'.PC = s.PC + 4w
Proof
  strip_tac >>
  `NextStateMIPS s = SOME s'` by
    (qpat_x_assum `ex _ _ = _` mp_tac >> qpat_x_assum `nz _` mp_tac >>
     simp [ex_def, nz_def] >> BasicProvers.EVERY_CASE_TAC >> rw [] >> fs [] >>
     FIRST (map (fn th => drule_all th >> fs [] >> NO_TAC) steps)) >>
  imp_res_tac ex_fields >>
  fs [m64_ok_def] >> fs [alignmentTheory.aligned_extract] >> qpat_x_assum `(1 >< 0) s.PC = _` mp_tac >> BBLAST_TAC
QED

Definition xs_def:
  xs [] s = SOME s /\
  xs (i :: is) s = case ex i s of NONE => NONE | SOME s1 => xs is s1
End

Definition code_at_def:
  code_at m a [] = T /\
  code_at m a (i :: is) = (word_at m a (enc i) /\ code_at m (a + 4w) is)
End

Theorem code_at_append:
  !is js a. code_at m a (is ++ js) <=> code_at m a is /\ code_at m (a + n2w (4 * LENGTH is)) js
Proof
  Induct >> rw [code_at_def] >>
  simp [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem nexts_add:
  !m n s. nexts (m + n) s = case nexts m s of NONE => NONE | SOME s1 => nexts n s1
Proof
  Induct >> rw [nexts_def, arithmeticTheory.ADD_CLAUSES] >> Cases_on `NextStateMIPS s` >> simp []
QED

Theorem xs_append:
  !is js s. xs (is ++ js) s = case xs is s of NONE => NONE | SOME s1 => xs js s1
Proof
  Induct >> rw [xs_def] >> Cases_on `ex h s` >> simp []
QED

Theorem run_seq:
  !is s s'. m64_ok s /\ code_at s.MEM s.PC is /\ EVERY nz is /\ xs is s = SOME s' ==>
            nexts (LENGTH is) s = SOME s' /\ m64_ok s' /\ s'.MEM = s.MEM /\ s'.PC = s.PC + n2w (4 * LENGTH is)
Proof
  Induct >- (rw [xs_def] >> simp [CONJUNCT1 nexts_def]) >>
  rpt gen_tac >> simp [xs_def, code_at_def] >> strip_tac >> Cases_on `ex h s` >> fs [] >>
  drule_all ex_step >> strip_tac >>
  first_x_assum (qspecl_then [`x`, `s'`] mp_tac) >> impl_tac >- fs [] >> strip_tac >>
  asm_rewrite_tac [CONJUNCT2 nexts_def] >> simp [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w] >>
  metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC]
QED

(* ---- The operations ---- *)

(* The scratch registers: at, t1 to t3, t8, t9. *)
Definition scratch_def:
  scratch (r : word5) <=> r = 1w \/ r = 13w \/ r = 14w \/ r = 15w \/ r = 24w \/ r = 25w
End

(* What an operation's code leaves: d holds v, and every other register that is not scratch is as it was. hi and lo may change. *)
Definition gives_def:
  gives is s d v <=>
    ?s'. xs is s = SOME s' /\ s'.gpr d = v /\ (!r. r <> d /\ ~scratch r ==> s'.gpr r = s.gpr r) /\
         s'.MEM = s.MEM
End

val ex_ss = [xs_def, ex_def, set_r_def, set_hl_def, set_ld_def, tick_def, gives_def, combinTheory.APPLY_UPDATE_THM];

(* li: lui of the upper half, ori of the lower; lui's own sign extension gives the value's upper 32 bits. *)
Definition li_code_def:
  li_code (d : word5) (v : word32) =
    [ArithI (LUI (d, (31 >< 16) v)); ArithI (ORI (d, d, (15 >< 0) v))]
End

Theorem li_correct:
  gives (li_code d v) s d (sw2sw v)
Proof
  simp (li_code_def :: ex_ss) >> rw [] >> BBLAST_TAC
QED

Definition mov_code_def:
  mov_code (d : word5) b = [ArithI (DADDIU (b, d, 0w))]
End

Theorem mov_correct:
  gives (mov_code d b) s d (s.gpr b)
Proof
  simp (mov_code_def :: ex_ss) >> rw []
QED

(* Sign extension of the low 8 or 16 bits: shift them to the top, then back, arithmetically; of 32, sll by 0; zero extension of
   32, shift up and back logically. *)
Definition ext_code_def:
  ext_code Sext8 d b = [Shift (DSLL32 (b, d, 24w)); Shift (DSRA32 (d, d, 24w))] /\
  ext_code Sext16 d b = [Shift (DSLL32 (b, d, 16w)); Shift (DSRA32 (d, d, 16w))] /\
  ext_code Sext32 d b = [Shift (SLL (b, d, 0w))] /\
  ext_code Zext32 d b = [Shift (DSLL32 (b, d, 0w)); Shift (DSRL32 (d, d, 0w))]
End

Theorem ext_correct:
  gives (ext_code f d b) s d (ext_eval f (s.gpr b))
Proof
  Cases_on `f` >> simp (ext_code_def :: ext_eval_def :: ex_ss) >> rw [] >> BBLAST_TAC
QED

(* The low half of the 128-bit product is the 64-bit product. *)
Theorem mullo_128[local]:
  !x y : word64. (63 >< 0) ((w2w x : 128 word) * w2w y) : word64 = x * y
Proof
  Cases >> Cases >> fs [wordsTheory.w2w_def, wordsTheory.word_mul_n2w, wordsTheory.word_extract_n2w, bitTheory.BITS_ZERO3] >>
  simp [arithmeticTheory.MOD_MULT_MOD |> Q.SPECL [`18446744073709551616`, `18446744073709551616`] |> SIMP_RULE arith_ss []]
QED

Theorem mulhu_128[local]:
  !x y : word64. (127 >< 64) ((w2w x : 128 word) * w2w y) : word64 = n2w ((w2n x * w2n y) DIV 2 ** 64)
Proof
  Cases >> Cases >> fs [wordsTheory.w2w_def, wordsTheory.word_mul_n2w, wordsTheory.word_extract_n2w, bitTheory.BITS_THM] >>
  simp []
QED

(* The integer operations NTL's alu has that are one or two instructions here; the checked ones hand over. s1: the scratch eq uses. *)
Definition alu_code_def:
  alu_code f (d : word5) b c =
    case f of
    | Add => SOME [ArithR (DADDU (b, c, d))]
    | Sub => SOME [ArithR (DSUBU (b, c, d))]
    | And => SOME [ArithR (AND (b, c, d))]
    | Or => SOME [ArithR (OR (b, c, d))]
    | Xor => SOME [ArithR (XOR (b, c, d))]
    | Ltu => SOME [ArithR (SLTU (b, c, d))]
    | Slt => SOME [ArithR (SLT (b, c, d))]
    | Eq => SOME [ArithR (XOR (b, c, 1w)); ArithI (SLTIU (1w, d, 1w))]
    | Shl => SOME [Shift (DSLLV (c, b, d))]
    | Shr => SOME [Shift (DSRLV (c, b, d))]
    | Sra => SOME [Shift (DSRAV (c, b, d))]
    | Mul => SOME [MultDiv (DMULTU (b, c)); MultDiv (MFLO d)]
    | Mulhu => SOME [MultDiv (DMULTU (b, c)); MultDiv (MFHI d)]
    | _ => NONE
End

Theorem shift_mod[local]:
  !y : word64. w2n ((5 >< 0) y : 6 word) = w2n y MOD 64
Proof
  Cases >> fs [wordsTheory.word_extract_n2w, bitTheory.BITS_ZERO3]
QED

Theorem alu_correct:
  alu_code f d b c = SOME is ==> gives is s d (alu_eval f (s.gpr b) (s.gpr c))
Proof
  Cases_on `f` >> simp [alu_code_def] >> rw [] >>
  simp (alu_eval_def :: shift_mod :: mulhu_128 :: mullo_128 :: ex_ss) >> rw [scratch_def] >> fs [] >>
  rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

(* sel: the else value into s1, then the then value over it where the condition is not 0, then into d. Every source is read
   before d is written. *)
Definition sel_code_def:
  sel_code (d : word5) b c e = [ArithI (DADDIU (e, 1w, 0w)); ArithR (MOVN (c, b, 1w)); ArithI (DADDIU (1w, d, 0w))]
End

Theorem sel_correct:
  b <> 1w /\ c <> 1w ==> gives (sel_code d b c e) s d (if s.gpr b <> 0w then s.gpr c else s.gpr e)
Proof
  strip_tac >> simp (sel_code_def :: ex_ss) >> rw [scratch_def] >> fs []
QED
