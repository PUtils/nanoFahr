(* What fast.pnk's table says, on the machine's side alone: the entry each instruction gets, and the facts about fetch and run that the
   proofs of vm_prep and vm_fast need. Nothing here mentions Pancake. *)
Theory fastSpec
Ancestors
  machine theorems
Libs
  preamble wordsLib blastLib

(* An entry's first word: the kind, and the register fields times 8 at bits 8, 16 and 24. *)
Definition fl_def:
  fl (kd:num) (a:num) (b:num) (c:num) : word64 = n2w kd || (n2w a << 11) || (n2w b << 19) || (n2w c << 27)
End

Definition alu_kind_def:
  (alu_kind Add = SOME 3n) /\ (alu_kind Sub = SOME 4) /\ (alu_kind Mul = SOME 5) /\ (alu_kind And = SOME 6) /\
  (alu_kind Or = SOME 7) /\ (alu_kind Xor = SOME 8) /\ (alu_kind Shl = SOME 9) /\ (alu_kind Shr = SOME 10) /\
  (alu_kind Ltu = SOME 11) /\ (alu_kind Eq = SOME 12) /\ (alu_kind Slt = SOME 13) /\ (alu_kind Sra = SOME 14) /\
  (alu_kind Mulhu = NONE) /\ (alu_kind Cadd = NONE) /\ (alu_kind Csub = NONE) /\ (alu_kind Cmul = NONE)
End

Definition ld_kind_def:
  (ld_kind W8 = 15n) /\ (ld_kind W16 = 16) /\ (ld_kind W32 = 17) /\ (ld_kind W64 = 18)
End

Definition st_kind_def:
  (st_kind W8 = 19n) /\ (st_kind W16 = 20) /\ (st_kind W32 = 21) /\ (st_kind W64 = 22)
End

(* The entry instruction i of n gets, when vm_fast takes it itself: NONE leaves it to vm_step. A step that moves to i + 1 needs i + 1
   inside the code, and a jump to a constant needs its target inside, so a step vm_fast takes never leaves the code. *)
Definition entry_of_def:
  entry_of n i ins =
    case ins of
    | Li a imm => if i + 1 < n then SOME (fl 1 a 0 0, sw2sw imm) else NONE
    | Mov a b => if i + 1 < n then SOME (fl 2 a b 0, 0w) else NONE
    | Alu f a b c => (case alu_kind f of SOME kd => if i + 1 < n then SOME (fl kd a b c, 0w) else NONE | NONE => NONE)
    | Load wd a b imm => if i + 1 < n then SOME (fl (ld_kind wd) a b 0, sw2sw imm) else NONE
    | Store wd a b imm => if i + 1 < n then SOME (fl (st_kind wd) a b 0, sw2sw imm) else NONE
    | Jmp t => if t < n then SOME (fl 23 0 0 0, n2w t) else NONE
    | Bnz a t => if i + 1 < n /\ t < n then SOME (fl 24 a 0 0, n2w t) else NONE
    | Jal a t => if t < n then SOME (fl 25 a 0 0, n2w t) else NONE
    | Jr a => SOME (fl 26 a 0 0, 0w)
    | _ => NONE
End

(* The two words of instruction i's entry: (0, 0) for every instruction left to vm_step, an illegal one included. *)
Definition prep_entry_def:
  prep_entry p i = case fetch p i of
                   | SOME ins => (case entry_of p.code_len i ins of SOME e => e | NONE => (0w, 0w))
                   | NONE => (0w : word64, 0w : word64)
End

(* The opcodes that can have an entry other than (0, 0). *)
Definition fast_ops_def:
  fast_ops = [2n; 3; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 28; 29; 32; 33; 34; 35; 36; 37; 38; 39; 48; 49; 50; 51]
End

Theorem alu_opcode_of:
  alu_of_opcode n = SOME f ==> alu_opcode f = n
Proof
  rw[alu_of_opcode_def] >> simp[alu_opcode_def]
QED

(* Decoding gives back the opcode it decoded. *)
Theorem decode_encode:
  decode op a b c imm = SOME ins ==> encode_op ins = op
Proof
  rw[decode_def] >> gvs[encode_op_def] >> every_case_tac >> gvs[encode_op_def] >> metis_tac[alu_opcode_of]
QED

Theorem entry_fast:
  entry_of n i ins = SOME e ==> MEM (encode_op ins) fast_ops
Proof
  Cases_on `ins` >> rw[entry_of_def] >> every_case_tac >> gvs[] >>
  TRY (rename1 `alu_kind f` >> Cases_on `f` >> gvs[alu_kind_def]) >>
  TRY (rename1 `width_bytes w` >> Cases_on `w`) >> TRY (rename1 `Load w` >> Cases_on `w`) >> TRY (rename1 `Store w` >> Cases_on `w`) >>
  simp[encode_op_def, alu_opcode_def, fast_ops_def]
QED

(* An instruction whose opcode is not one of fast_ops gets (0, 0). *)
Theorem prep_entry_slow:
  ~MEM (w2n (p.code_byte (8 * i))) fast_ops ==> prep_entry p i = (0w, 0w)
Proof
  rw[prep_entry_def] >> every_case_tac >> simp[] >> fs[fetch_def, LET_THM] >> every_case_tac >> fs[] >>
  imp_res_tac decode_encode >> imp_res_tac entry_fast >> gvs[]
QED

(* Every register an instruction names is one of the sixteen. *)
Definition regs_ok_def:
  regs_ok ins <=>
    case ins of
    | Halt a => a < 16 | Li a _ => a < 16 | Mov a b => a < 16 /\ b < 16 | Ext _ a b => a < 16 /\ b < 16
    | Alu _ a b c => a < 16 /\ b < 16 /\ c < 16 | Divu a b c => a < 16 /\ b < 16 /\ c < 16
    | Remu a b c => a < 16 /\ b < 16 /\ c < 16 | Divs a b c => a < 16 /\ b < 16 /\ c < 16
    | Rems a b c => a < 16 /\ b < 16 /\ c < 16 | FBin _ a b c => a < 16 /\ b < 16 /\ c < 16
    | FCmp _ a b c => a < 16 /\ b < 16 /\ c < 16 | FUn _ a b => a < 16 /\ b < 16
    | Load _ a b _ => a < 16 /\ b < 16 | Store _ a b _ => a < 16 /\ b < 16
    | Jmp t => t < 2 ** 32 | Bnz a t => a < 16 /\ t < 2 ** 32 | Jal a t => a < 16 /\ t < 2 ** 32 | Jr a => a < 16
    | Host _ => T | HostIo _ => T
End

Theorem fetch_regs:
  fetch p i = SOME ins ==> regs_ok ins
Proof
  rw[fetch_def, LET_THM, decode_def] >> every_case_tac >> gvs[regs_ok_def, is_reg_def] >>
  TRY (qmatch_goalsub_abbrev_tac `w2n imm32 < _` >> mp_tac (Q.ISPEC `imm32 : word32` w2n_lt) >> simp[]) >>
  rpt (pop_assum mp_tac) >> rw[] >> fs[]
QED

(* Runs compose, and once stopped, a run stays where it stopped. *)
Theorem run_add:
  !a s w. run fo host (a + b) p s w = (let (s1, w1) = run fo host a p s w in run fo host b p s1 w1)
Proof
  Induct >> rw[run_def] >> pairarg_tac >> fs[] >>
  `SUC a + b = SUC (a + b)` by decide_tac >> pop_assum SUBST1_TAC >> simp[run_def]
QED

Theorem run_settled:
  (FST (run fo host a p s w)).stat <> Running /\ (FST (run fo host b p s w)).stat <> Running ==>
  run fo host a p s w = run fo host b p s w
Proof
  `!a b. a <= b /\ (FST (run fo host a p s w)).stat <> Running ==> run fo host b p s w = run fo host a p s w` suffices_by
    (rpt strip_tac >> Cases_on `a <= b` >> fs[] >> `b <= a` by decide_tac >> metis_tac[]) >>
  rpt strip_tac >> `b = a + (b - a)` by decide_tac >> pop_assum SUBST1_TAC >> simp[run_add] >>
  Cases_on `run fo host a p s w` >> fs[run_stopped]
QED
