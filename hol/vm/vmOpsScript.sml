(* vm_step on a running machine with an instruction to fetch, one opcode at a time. *)
Theory vmOps
Ancestors
  panSem panLang vmProg machine arith helpers calls funs vmStep
Libs
  preamble wordsLib blastLib vmTacsLib

Theorem addr_ne[local]:
  ((a:word64) = a + c <=> c = 0w) /\ (a + c = a <=> c = 0w)
Proof
  BBLAST_TAC
QED

Theorem and01[local]:
  ((if a then 1w else 0w) && (if b then 1w else 0w) : word64) = (if a /\ b then 1w else 0w)
Proof
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC
QED

Theorem or01b[local]:
  ((if a then 1w else 0w) || (if b then 1w else 0w) : word64) = (if a \/ b then 1w else 0w)
Proof
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC
QED

Theorem small8[local]:
  !b:word8 N. N < 2 ** 64 ==>
    ((n2w (w2n b) : word64) <+ n2w N <=> w2n b < N) /\ ((n2w (w2n b) : word64) = n2w N <=> w2n b = N) /\
    ((n2w (w2n b) : word64) >=+ n2w N <=> N <= w2n b) /\ ((n2w (w2n b) : word64) <=+ n2w N <=> w2n b <= N) /\
    w2n (n2w (w2n b) : word64) = w2n b
Proof
  rpt gen_tac >> strip_tac >> `w2n b < 2 ** 64` by (mp_tac (Q.SPEC `b` b8) >> simp[]) >>
  fs[word_lo_n2w, word_hs_n2w, word_ls_n2w]
QED

Theorem dec1[local]:
  0 < a ==> (n2w a + -1w : word64) = n2w (a - 1)
Proof
  strip_tac >> `a = (a - 1) + 1` by decide_tac >> pop_assum (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[GSYM word_add_n2w]
QED

Theorem nums[local]:
  a < 2 ** 64 /\ b < 2 ** 64 ==>
  ((n2w a : word64) = n2w b <=> a = b) /\ ((n2w a : word64) <+ n2w b <=> a < b) /\ ((n2w a : word64) >=+ n2w b <=> b <= a)
Proof
  rw[word_lo_n2w, word_hs_n2w]
QED

Theorem w2w32_0[local]:
  ((w2w (x : word32) : word64) = 0w <=> x = 0w)
Proof
  BBLAST_TAC
QED

Theorem reg_eq[local]:
  i < 16 /\ j < 16 ==> ((r + (n2w i << 3) = r + (n2w j << 3) : word64) <=> i = j)
Proof
  rw[WORD_EQ_ADD_LCANCEL, WORD_MUL_LSL, word_mul_n2w]
QED

Theorem one01[local]:
  ((1w && (if c then 1w else 0w) : word64) = if c then 1w else 0w) /\ (((if c then 1w else 0w) && 1w : word64) = if c then 1w else 0w) /\
  ((1w || (if c then 1w else 0w) : word64) = 1w) /\ (((if c then 1w else 0w) || 1w : word64) = 1w) /\
  ((0w || (if c then 1w else 0w) : word64) = if c then 1w else 0w) /\ (((if c then 1w else 0w) || 0w : word64) = if c then 1w else 0w)
Proof
  Cases_on `c` >> EVAL_TAC
QED

val mem_ss = [alu_of_opcode_def, one01, w2w32_0, w2n_eq_0, mem_load_def, mem_stores_def, mem_store_def, flatten_def, combinTheory.APPLY_UPDATE_THM, mlb_upd, addr_ne, flag,
              and01, or01b, w2w8, small8, dec1];
val call_lems = [call_reg, call_next, call_sext8, call_sext16, call_sext32, call_is_alu, call_alu_op, call_udiv, call_fits,
                 call_load_mem, call_store_le, call_goto];

val vm_concl = ``?ck M'. evaluate (vm_step_body, t) = (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; clock := ck; memory := M' |>) /\
    t.clock <= ck + 200 /\ ck <= t.clock /\
    rep k r m c h M' t.memaddrs t.be p (FST (step fo host p s w)) /\ SND (step fo host p s w) = w``;

fun op_hyp n = ``rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\
  s.pc < p.code_len /\ p.code_byte (8 * s.pc) = n2w ^(numSyntax.term_of_int n) /\
  t.locals = FEMPTY |+ («k», ValWord k) /\ t.code = vm_code /\ 200 <= t.clock /\
  (!i. fetch p s.pc = SOME i ==> implemented i)``;

(* Lay out what the evaluation reads, run it, then read the machine's step and check rep at each end. *)
val setup_tac =
  rpt strip_tac >>
  `!j. j < 8 ==> mem_load_byte t.memory t.memaddrs t.be (c + (n2w s.pc << 3) + n2w j) = SOME (p.code_byte (8 * s.pc + j)) /\
                 ~MEM (byte_align (c + (n2w s.pc << 3) + n2w j)) (ctrl k) /\
                 (!i. i < 16 ==> byte_align (c + (n2w s.pc << 3) + n2w j) <> r + (n2w i << 3))` by metis_tac[code_bytes] >>
  qpat_x_assum `!j. j < 8 ==> _` (fn th =>
    map_every (fn j => mp_tac (Q.SPEC j th) >> simp_tac (srw_ss()) [] >> strip_tac) [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`]) >>
  fs[rep_def, layout_def, ctrl_def, stat_code_def] >>
  `p.code_len < 2 ** 64` by fs[] >>
  `n2w s.fuel <> (0w : word64) /\ (n2w s.pc : word64) <+ n2w p.code_len` by simp[nums] >>
  simp[vm_step_body_def] >> run_tac call_lems mem_ss;

(* The machine's uses of the immediate, in the VM's form, so both sides normalise alike. *)
Theorem imm_forms[local]:
  (imm_of_bytes b4 b5 b6 b7 = 0w <=>
     ((n2w (w2n (b4:word8)) : word64) || n2w (w2n (b5:word8)) << 8 || n2w (w2n (b6:word8)) << 16 || n2w (w2n (b7:word8)) << 24) = 0w) /\
  sw2sw (imm_of_bytes b4 b5 b6 b7) =
     ext_eval Sext32 ((n2w (w2n b4) : word64) || n2w (w2n b5) << 8 || n2w (w2n b6) << 16 || n2w (w2n b7) << 24) /\
  w2n (imm_of_bytes b4 b5 b6 b7) =
     w2n ((n2w (w2n b4) : word64) || n2w (w2n b5) << 8 || n2w (w2n b6) << 16 || n2w (w2n b7) << 24)
Proof
  rewrite_tac[imm_word] >> rpt conj_tac
  >- (rw[w2w32_0])
  >- (rw[ext_eval_def] >> BBLAST_TAC)
  >> simp[w2n_w2w]
QED

val leaf_tac =
  simp[panSemTheory.state_component_equality, PULL_EXISTS] >>
  simp[step_def, step_cost_1, fetch_def, LET_THM, module_on_def, decode_def, is_reg_def, alu_of_opcode_def, imm_forms] >>
  simp[exec_def, goto_def, set_reg_def, goto_mem_def] >>
  TRY (`s.pc + 1 < 2 ** 64` by fs[]) >> TRY (simp[word_add_n2w, nums]) >> rw[] >>
  TRY (simp[combinTheory.APPLY_UPDATE_THM, addr_ne, stat_code_def, mlb_upd, reg_eq]) >> rw[] >> fs[];

Theorem vm_step_op3:
  ^(op_hyp 3) ==> ^vm_concl
Proof
  setup_tac >> leaf_tac
QED
