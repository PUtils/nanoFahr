(* What vm_step's per-opcode theorems share: small word lemmas, the hypotheses and conclusion, and the tactics. *)
structure vmOpsLib =
struct
open HolKernel Parse boolLib bossLib preamble wordsLib blastLib vmTacsLib
     panSemTheory panLangTheory vmProgTheory machineTheory arithTheory helpersTheory callsTheory funsTheory vmStepTheory;

val addr_ne = prove(``((a:word64) = a + c <=> c = 0w) /\ (a + c = a <=> c = 0w)``,
  BBLAST_TAC);

val and01 = prove(``((if a then 1w else 0w) && (if b then 1w else 0w) : word64) = (if a /\ b then 1w else 0w)``,
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC);

val or01b = prove(``((if a then 1w else 0w) || (if b then 1w else 0w) : word64) = (if a \/ b then 1w else 0w)``,
  Cases_on `a` >> Cases_on `b` >> EVAL_TAC);

val small8 = prove(``!b:word8 N. N < 2 ** 64 ==>
    ((n2w (w2n b) : word64) <+ n2w N <=> w2n b < N) /\ ((n2w (w2n b) : word64) = n2w N <=> w2n b = N) /\
    ((n2w (w2n b) : word64) >=+ n2w N <=> N <= w2n b) /\ ((n2w (w2n b) : word64) <=+ n2w N <=> w2n b <= N) /\
    w2n (n2w (w2n b) : word64) = w2n b``,
  rpt gen_tac >> strip_tac >> `w2n b < 2 ** 64` by (mp_tac (Q.SPEC `b` b8) >> simp[]) >>
  fs[word_lo_n2w, word_hs_n2w, word_ls_n2w]);

val dec1 = prove(``0 < a ==> (n2w a + -1w : word64) = n2w (a - 1)``,
  strip_tac >> `a = (a - 1) + 1` by decide_tac >> pop_assum (fn th => CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp[GSYM word_add_n2w]);

val nums = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==>
  ((n2w a : word64) = n2w b <=> a = b) /\ ((n2w a : word64) <+ n2w b <=> a < b) /\ ((n2w a : word64) >=+ n2w b <=> b <= a)``,
  rw[word_lo_n2w, word_hs_n2w]);

val w2w32_0 = prove(``((w2w (x : word32) : word64) = 0w <=> x = 0w)``,
  BBLAST_TAC);

val reg_eq = prove(``i < 16 /\ j < 16 ==> ((r + (n2w i << 3) = r + (n2w j << 3) : word64) <=> i = j)``,
  rw[WORD_EQ_ADD_LCANCEL, WORD_MUL_LSL, word_mul_n2w]);

val one01 = prove(``((1w && (if c then 1w else 0w) : word64) = if c then 1w else 0w) /\ (((if c then 1w else 0w) && 1w : word64) = if c then 1w else 0w) /\
  ((1w || (if c then 1w else 0w) : word64) = 1w) /\ (((if c then 1w else 0w) || 1w : word64) = 1w) /\
  ((0w || (if c then 1w else 0w) : word64) = if c then 1w else 0w) /\ (((if c then 1w else 0w) || 0w : word64) = if c then 1w else 0w)``,
  Cases_on `c` >> EVAL_TAC);

val mem_ss = [alu_of_opcode_def, one01, w2w32_0, w2n_eq_0, mem_load_def, mem_stores_def, mem_store_def, flatten_def, combinTheory.APPLY_UPDATE_THM, mlb_upd, addr_ne, flag,
              and01, or01b, w2w8, small8, dec1];
val call_lems = [call_reg, call_next, call_sext8, call_sext16, call_sext32, call_is_alu, call_alu_op, call_udiv, call_fits,
                 call_load_rep, call_store_le, call_goto];

val vm_concl = ``?ck M'. evaluate (vm_step_body, t) = (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; clock := ck; memory := M' |>) /\
    t.clock <= ck + 200 /\ ck <= t.clock /\
    rep k r m c M' t.memaddrs t.be p (FST (step fo host p s w)) /\ SND (step fo host p s w) = w``;

fun op_hyp n = ``rep k r m c t.memory t.memaddrs t.be p s /\ layout k r m c t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\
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
  qpat_assum `!i. i < 16 ==> t.memory (r + (n2w i << 3)) = _` (mp_tac o Q.SPEC `0`) >> simp_tac (srw_ss()) [] >> strip_tac >>
  qpat_assum `!i. i < 16 ==> r + (n2w i << 3) IN _ /\ _` (mp_tac o Q.SPEC `0`) >> simp_tac (srw_ss()) [] >> strip_tac >>
  `p.code_len < 2 ** 64` by fs[] >>
  `n2w s.fuel <> (0w : word64) /\ (n2w s.pc : word64) <+ n2w p.code_len` by simp[nums] >>
  simp[vm_step_body_def] >> run_tac call_lems mem_ss;

(* The machine's uses of the immediate, in the VM's form, so both sides normalise alike. *)
val imm_forms = prove(``(imm_of_bytes b4 b5 b6 b7 = 0w <=>
     ((n2w (w2n (b4:word8)) : word64) || n2w (w2n (b5:word8)) << 8 || n2w (w2n (b6:word8)) << 16 || n2w (w2n (b7:word8)) << 24) = 0w) /\
  sw2sw (imm_of_bytes b4 b5 b6 b7) =
     ext_eval Sext32 ((n2w (w2n b4) : word64) || n2w (w2n b5) << 8 || n2w (w2n b6) << 16 || n2w (w2n b7) << 24) /\
  w2n (imm_of_bytes b4 b5 b6 b7) =
     w2n ((n2w (w2n b4) : word64) || n2w (w2n b5) << 8 || n2w (w2n b6) << 16 || n2w (w2n b7) << 24)``,
  rewrite_tac[imm_word] >> rpt conj_tac
  >- (rw[w2w32_0])
  >- (rw[ext_eval_def] >> BBLAST_TAC)
  >> simp[w2n_w2w]);

val imm_lt64 = prove(``w2n (imm_of_bytes b4 b5 b6 b7) < 2 ** 64``,
  mp_tac (Q.ISPEC `imm_of_bytes b4 b5 b6 b7` w2n_lt) >> simp[]);

val leaf_tac =
  (* Only the instruction hypothesis is simplified here, with the guards the evaluation left: for an instruction the VM does not
     implement it becomes F. *)
  qpat_x_assum `!i. fetch _ _ = SOME _ ==> _` (fn th => fn (asl, w) =>
    let val th' = SIMP_RULE (srw_ss()) ([fetch_def, LET_THM, module_on_def, decode_def, is_reg_def, alu_of_opcode_def, imm_forms,
                                         implemented_def] @ map ASSUME asl) th
    in if concl th' ~~ F then ACCEPT_TAC (CONTR w th') (asl, w) else ALL_TAC (asl, w) end) >>
  simp[panSemTheory.state_component_equality, PULL_EXISTS] >>
  simp[step_def, step_cost_1, fetch_def, LET_THM, module_on_def, decode_def, is_reg_def, alu_of_opcode_def, imm_forms] >>
  simp[exec_def, goto_def, set_reg_def, goto_mem_def, imm_forms, WORD_LO, w2n_n2w, n2w_w2n, arithmeticTheory.LESS_MOD,
       in_bounds_def, width_bytes_def, ext_eval_def, mem_write_def] >>
  TRY (`s.pc + 1 < 2 ** 64` by fs[]) >> TRY (simp[word_add_n2w, nums]) >> rw[] >>
  TRY (simp[combinTheory.APPLY_UPDATE_THM, addr_ne, stat_code_def, mlb_upd, reg_eq, imm_forms, WORD_LO, w2n_n2w, n2w_w2n, arithmeticTheory.LESS_MOD]) >>
  rw[] >> fs[imm_forms, WORD_LO, w2n_n2w, n2w_w2n, arithmeticTheory.LESS_MOD, in_bounds_def, width_bytes_def, ext_eval_def, mem_write_def];


fun op_thm n = (``^(op_hyp n) ==> ^vm_concl``, setup_tac >> leaf_tac);

(* Every opcode decode gives a meaning to. Any other byte is illegal, to the VM and to the machine. *)
val valid_ops = ``[1n; 2; 3; 4; 5; 6; 7; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31; 32; 33; 34; 35; 36; 37;
                   38; 39; 48; 49; 50; 51; 64; 65; 80; 81; 82; 83; 96; 97; 98; 99; 100; 101; 102; 104; 105; 106; 107; 108]``;
val illegal_hyp = ``rep k r m c t.memory t.memaddrs t.be p s /\ layout k r m c t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\
  s.pc < p.code_len /\ ~MEM (w2n (p.code_byte (8 * s.pc))) ^valid_ops /\
  t.locals = FEMPTY |+ («k», ValWord k) /\ t.code = vm_code /\ 200 <= t.clock /\
  (!i. fetch p s.pc = SOME i ==> implemented i)``;
val illegal_thm = (``^illegal_hyp ==> ^vm_concl``, setup_tac >> leaf_tac);
end
