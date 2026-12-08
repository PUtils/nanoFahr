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

(* sel's immediate below 16, in the form the byte loads leave it: the else register is the low byte, and the three above are 0. *)
val imm_lo16 = prove(``((n2w (w2n (b4:word8)) : word64) || n2w (w2n (b5:word8)) << 8 || n2w (w2n (b6:word8)) << 16 ||
                         n2w (w2n (b7:word8)) << 24) <+ 16w <=> w2n b4 < 16 /\ b5 = 0w /\ b6 = 0w /\ b7 = 0w``,
  `w2n b4 < 16 <=> b4 <+ 16w` by simp[WORD_LO] >> pop_assum SUBST1_TAC >>
  rewrite_tac[GSYM w2w_def] >> BBLAST_TAC);

val mem_ss0 = [imm_lo16, alu_of_opcode_def, one01, w2w32_0, w2n_eq_0, mem_load_def, mem_stores_def, mem_store_def, flatten_def, combinTheory.APPLY_UPDATE_THM, mlb_upd, addr_ne, flag,
              and01, or01b, w2w8, small8, dec1];
(* is_op's test on a known opcode byte: membership, decided. *)
val mem_ss = is_known_def :: is_known_byte :: known_ops_def :: mem_ss0;
(* call_load_rep as the load branches meet it. simp flattens the address m + (off + base) to m + off + base, so matching it against
   mb + ea splits it in the wrong place: here the base is pinned by the local «m», and the offset is the address less it. The bytes are
   those rep gives for the memory before the fuel store, which the frame condition shows the load does not see. *)
val call_load_upd = prove(``
  FLOOKUP t.locals «m» = SOME (ValWord mb) /\ t.memaddrs = dm /\ t.be = be /\
  (!j. j < msz ==> mem_load_byte M0 dm be (mb + n2w j) = SOME (sm j)) /\ t.memory = (ka =+ wv) M0 /\
  (!j. j < msz ==> byte_align (mb + n2w j) <> ka) /\
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord n) /\
  (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\ w2n (a - mb) + w2n n <= msz ==>
  evaluate (DecCall rt One «load_le» [e1; e2] p1, t) =
    (\(res',st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (load_le sm (w2n (a - mb)) (w2n n))) (t with clock := t.clock - 1)))``,
  rpt strip_tac >>
  `!j. j < msz ==> mem_load_byte t.memory t.memaddrs t.be (mb + n2w j) = SOME (sm j)`
     by (rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> asm_rewrite_tac[] >> metis_tac[mlb_upd]) >>
  mp_tac (Q.INST [`ea` |-> `a - mb`] (SPEC_ALL call_load_rep)) >> simp[]);

(* After store_le writes n bytes at mb + ea, the data bytes read as the machine's mem_write says. *)
val data_store = prove(``(!j. j < msz ==> mem_load_byte M dm be (mb + n2w j) = SOME (sm j)) /\ w2n ea + n <= msz /\ n <= 8 /\
    msz < 2 ** 64 ==>
  !j. j < msz ==> mem_load_byte (stores M dm be (mb + ea) v 0 n) dm be (mb + n2w j) = SOME (mem_write sm (w2n ea) n v j)``,
  rpt strip_tac >>
  `!i. i < n ==> mem_load_byte M dm be (mb + ea + n2w (0 + i)) <> NONE` by
     (rpt strip_tac >> `w2n ea + i < msz` by decide_tac >> res_tac >> fs[GSYM word_add_n2w, n2w_w2n]) >>
  mp_tac (Q.SPECL [`n`, `M`, `0`, `mb + n2w j`] (Q.INST [`a` |-> `mb + ea`] stores_load)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >>
  `!i. i < n ==> (mb + n2w j = mb + ea + n2w (0 + i) <=> j = w2n ea + i)` by
     (rpt strip_tac >> `mb + ea + n2w (0 + i) = mb + n2w (w2n ea + i)` by simp[GSYM word_add_n2w, n2w_w2n] >>
      pop_assum SUBST1_TAC >> `w2n ea + i < 2 ** 64 /\ j < 2 ** 64` by (fs[] >> decide_tac) >>
      rw[WORD_EQ_ADD_LCANCEL] >> fs[]) >>
  rw[mem_write_def]
  >- (qpat_x_assum `!i. i < n ==> (_ <=> _)` (qspec_then `i` mp_tac) >> simp[] >> strip_tac >> rveq >>
      simp[GSYM word_add_n2w] >> `i < 2 ** 64` by (fs[] >> decide_tac) >> simp[WORD_LEFT_ADD_DISTRIB])
  >- (qpat_x_assum `!i. i < n ==> (_ <=> _)` (qspec_then `i` mp_tac) >> simp[] >> strip_tac >> fs[])
  >> (qpat_x_assum `~ (?i. _)` mp_tac >> simp[] >> strip_tac >>
      first_x_assum (qspec_then `j - w2n ea` mp_tac) >> impl_tac
      >- (qabbrev_tac `d = j - w2n ea` >> `j = w2n ea + d` by (unabbrev_all_tac >> decide_tac) >> simp[GSYM word_add_n2w]) >>
      strip_tac >> `j - w2n ea < n` by decide_tac >> fs[]));

(* A store inside the data block leaves every word no data byte shares, and every byte of such a word. *)
val store_frame = prove(``(!j. j < msz ==> byte_align (mb + n2w j) <> x) /\ w2n ea + n <= msz ==>
  stores M dm be (mb + ea) v 0 n x = M x``,
  rpt strip_tac >> irule stores_word >> rpt strip_tac >>
  `w2n ea + i < msz` by decide_tac >> `mb + ea + n2w (0 + i) = mb + n2w (w2n ea + i)` by simp[GSYM word_add_n2w, n2w_w2n] >>
  metis_tac[]);

val store_frame_byte = prove(``(!j. j < msz ==> byte_align (mb + n2w j) <> byte_align u) /\ w2n ea + n <= msz /\ n <= 8 /\
  (!i. i < n ==> mem_load_byte M dm be (mb + ea + n2w (0 + i)) <> NONE) ==>
  mem_load_byte (stores M dm be (mb + ea) v 0 n) dm be u = mem_load_byte M dm be u``,
  rpt strip_tac >> mp_tac (Q.SPECL [`n`, `M`, `0`, `u`] (Q.INST [`a` |-> `mb + ea`] stores_load)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >> rw[] >>
  qpat_x_assum `!j. j < msz ==> _` (qspec_then `w2n ea + i` mp_tac) >> simp[GSYM word_add_n2w]);

(* call_store_le as the store branches meet it, pinned as call_load_upd is. What it gives back is the memory after the store with what
   the leaves need of it: the data bytes are the machine's mem_write, and the control block, the registers and the code are as they
   were. Its layout hypothesis is the one setup_tac leaves, unfolded, so that it is found among the assumptions. *)
val call_store_upd = prove(``
  FLOOKUP t.locals «m» = SOME (ValWord mb) /\ t.memaddrs = dm /\ t.be = be /\
  (!j. j < msz ==> mem_load_byte M0 dm be (mb + n2w j) = SOME (sm j)) /\ t.memory = (ka =+ wv) M0 /\
  (!j. j < msz ==> (byte_align (mb + n2w j) <> kk /\ byte_align (mb + n2w j) <> kk + 8w /\ byte_align (mb + n2w j) <> kk + 16w /\
                    byte_align (mb + n2w j) <> kk + 24w /\ byte_align (mb + n2w j) <> kk + 32w /\ byte_align (mb + n2w j) <> kk + 40w /\
                    byte_align (mb + n2w j) <> kk + 48w /\ byte_align (mb + n2w j) <> kk + 56w /\ byte_align (mb + n2w j) <> kk + 64w /\
                    byte_align (mb + n2w j) <> kk + 72w /\ byte_align (mb + n2w j) <> kk + 80w /\ byte_align (mb + n2w j) <> kk + 88w /\
                    byte_align (mb + n2w j) <> kk + 96w /\ byte_align (mb + n2w j) <> kk + 104w /\ byte_align (mb + n2w j) <> kk + 112w) /\
                   (!i. i < 16 ==> byte_align (mb + n2w j) <> rr + n2w i << 3) /\
                   !j'. j' < 8 * cl ==> byte_align (mb + n2w j) <> byte_align (cc + n2w j')) /\
  (!j. j < msz ==> byte_align (mb + n2w j) <> ka) /\ msz < 2 ** 64 /\
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord n) /\ eval t e3 = SOME (ValWord v) /\
  (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\ w2n (a - mb) + w2n n <= msz ==>
  ?M2. (!j. j < msz ==> mem_load_byte M2 dm be (mb + n2w j) = SOME (mem_write sm (w2n (a - mb)) (w2n n) v j)) /\
    M2 kk = t.memory kk /\ M2 (kk + 8w) = t.memory (kk + 8w) /\ M2 (kk + 16w) = t.memory (kk + 16w) /\
    M2 (kk + 24w) = t.memory (kk + 24w) /\ M2 (kk + 32w) = t.memory (kk + 32w) /\ M2 (kk + 40w) = t.memory (kk + 40w) /\
    M2 (kk + 48w) = t.memory (kk + 48w) /\ M2 (kk + 56w) = t.memory (kk + 56w) /\ M2 (kk + 64w) = t.memory (kk + 64w) /\
    M2 (kk + 72w) = t.memory (kk + 72w) /\ M2 (kk + 80w) = t.memory (kk + 80w) /\ M2 (kk + 88w) = t.memory (kk + 88w) /\
    M2 (kk + 96w) = t.memory (kk + 96w) /\ M2 (kk + 104w) = t.memory (kk + 104w) /\ M2 (kk + 112w) = t.memory (kk + 112w) /\
    (!x. (!j. j < msz ==> byte_align (mb + n2w j) <> x) ==> M2 x = t.memory x) /\
    (!u. (mem_load_byte M2 dm be u = NONE) <=> (mem_load_byte t.memory dm be u = NONE)) /\
    (!i. i < 16 ==> M2 (rr + n2w i << 3) = t.memory (rr + n2w i << 3)) /\
    (!j. j < 8 * cl ==> mem_load_byte M2 dm be (cc + n2w j) = mem_load_byte t.memory dm be (cc + n2w j)) /\
    evaluate (DecCall rt One «store_le» [e1; e2; e3] p1, t) =
      (\(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord 0w) (t with <| clock := t.clock - 1; memory := M2 |>)))``,
  let
    val t_eval = irule call_store_le >> rw[]
    val t_data = rpt strip_tac >> irule (data_store |> UNDISCH |> Q.SPEC `j` |> DISCH_ALL |> SIMP_RULE std_ss [AND_IMP_INTRO]) >>
      conj_tac >- simp[] >> qexists_tac `msz` >> fs[]
    val t_word = irule store_frame >> qexists_tac `msz` >> rw[] >> res_tac >> fs[]
    val t_reg = rpt strip_tac >> irule store_frame >> qexists_tac `msz` >> rw[] >> res_tac >> fs[]
    val t_frame = rpt strip_tac >> irule store_frame >> qexists_tac `msz` >> fs[]
    val t_read = simp[readable_stores]
    val t_code = rpt strip_tac >> irule store_frame_byte >> rpt conj_tac >- (first_assum ACCEPT_TAC) >- simp[] >>
      qexists_tac `msz` >> rw[] >> res_tac >> fs[]
  in
    rpt strip_tac >>
    `!j. j < msz ==> mem_load_byte t.memory t.memaddrs t.be (mb + n2w j) = SOME (sm j)`
       by (rpt strip_tac >> rpt BasicProvers.VAR_EQ_TAC >> asm_rewrite_tac[] >> metis_tac[mlb_upd]) >>
    qabbrev_tac `ea = a - mb` >> `a = mb + ea` by simp[Abbr `ea`] >> pop_assum SUBST_ALL_TAC >>
    `w2n (mb + ea - mb) = w2n ea` by simp[] >> pop_assum SUBST_ALL_TAC >>
    `!i. i < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (mb + ea + n2w (0 + i)) <> NONE`
       by (rpt strip_tac >> `w2n ea + i < msz` by decide_tac >> res_tac >> fs[GSYM word_add_n2w, n2w_w2n]) >>
    `!k'. k' < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (mb + ea + n2w k') <> NONE`
       by (rpt strip_tac >> `w2n ea + k' < msz` by decide_tac >> res_tac >> fs[GSYM word_add_n2w, n2w_w2n]) >>
    qexists_tac `stores t.memory t.memaddrs t.be (mb + ea) v 0 (w2n n)` >> `w2n n <= 8` by (fs[] >> rveq >> simp[]) >>
    rpt BasicProvers.VAR_EQ_TAC >> rpt conj_tac >> FIRST (map (fn tc => tc >> NO_TAC) [t_eval, t_data, t_word, t_reg, t_frame, t_read, t_code])
  end);

val call_lems = [call_reg, call_next, call_sext8, call_sext16, call_sext32, call_is_op, call_is_alu, call_alu_op, call_udiv, call_fits,
                 call_load_upd, call_load_rep, call_store_upd, call_store_le, call_goto];

val vm_concl = ``?ck M'. evaluate (vm_step_body, t) = (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; clock := ck; memory := M' |>) /\
    frame k r m h p M' t.memory /\ t.clock <= ck + 200 /\ ck <= t.clock /\
    rep k r m c h M' t.memaddrs t.be p (FST (step fo host p s w)) /\ SND (step fo host p s w) = w``;

fun op_hyp n = ``rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\
  s.pc < p.code_len /\ p.code_byte (8 * s.pc) = n2w ^(numSyntax.term_of_int n) /\
  t.locals = FEMPTY |+ («k», ValWord k) /\ core_in t.code /\ 200 <= t.clock``;

(* Lay out what the evaluation reads, run it, then read the machine's step and check rep at each end. *)
fun setup_lems lems ss =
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
  simp[vm_step_body_def] >> run_tac lems ss;
fun setup_with ss = setup_lems call_lems ss;
val setup_tac = setup_with mem_ss;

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

(* The frame conjunct: every word the step does not write is as it was. What is not written gives, through wr_facts, the disequalities
   the updates need, the registers' among them in the literal forms the evaluation leaves; then the updates, or a lemma for what a call
   wrote (deps), or a frame fact already in the assumptions, as a call's store leaves one. *)
fun is_frame th = (let val (v, b) = dest_forall (concl th) val (_, c) = dest_imp b val (l, r) = dest_eq c
                   in is_comb l andalso rand l ~~ v andalso is_comb r andalso rand r ~~ v end) handle HOL_ERR _ => false;
fun frame_with deps extra =
  simp_tac std_ss [frame_def] >> rpt strip_tac >> imp_res_tac wr_facts >> fs[ctrl_def] >>
  qpat_assum `!i. i < 16 ==> _` (fn th =>
    map_every (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th)))
      [`1`, `2`, `3`, `4`, `5`, `6`, `7`, `8`, `9`, `10`, `11`, `12`, `13`, `14`, `15`]) >>
  FIRST [simp[combinTheory.APPLY_UPDATE_THM] >> NO_TAC,
         simp[combinTheory.APPLY_UPDATE_THM] >> DEP_REWRITE_TAC deps >> simp (combinTheory.APPLY_UPDATE_THM :: extra) >> NO_TAC,
         simp[combinTheory.APPLY_UPDATE_THM] >>
           FIRST_X_ASSUM (fn th => if is_frame th then mp_tac (SPEC ``a:word64`` th) else NO_TAC) >>
           impl_tac >- (rpt strip_tac >> fs[] >> NO_TAC) >> simp[combinTheory.APPLY_UPDATE_THM] >> NO_TAC];
val frame_tac = frame_with [] [];

(* imms: how the machine's uses of the immediate are rewritten; imm_forms for all but sel. *)
fun leaf_with imms =
  simp[panSemTheory.state_component_equality, PULL_EXISTS] >>
  simp([step_def, step_cost_1, fetch_def, LET_THM, module_on_def, decode_def, is_reg_def, alu_of_opcode_def] @ imms) >>
  simp([exec_def, goto_def, set_reg_def, goto_mem_def, WORD_LO, w2n_n2w, n2w_w2n, arithmeticTheory.LESS_MOD,
       in_bounds_def, width_bytes_def, ext_eval_def, mem_write_def] @ imms) >>
  TRY (`s.pc + 1 < 2 ** 64` by fs[]) >> TRY (simp[word_add_n2w, nums]) >> rw[] >>
  TRY (simp([combinTheory.APPLY_UPDATE_THM, addr_ne, stat_code_def, mlb_upd, reg_eq, WORD_LO, w2n_n2w, n2w_w2n, arithmeticTheory.LESS_MOD] @ imms)) >>
  rw[] >> fs([WORD_LO, w2n_n2w, n2w_w2n, arithmeticTheory.LESS_MOD, in_bounds_def, width_bytes_def, ext_eval_def, mem_write_def] @ imms) >>
  TRY frame_tac;
val leaf_tac = leaf_with [imm_forms];


fun op_thm n = (``^(op_hyp n) ==> ^vm_concl``, setup_tac >> leaf_tac);

(* Every byte decode does not know: is_op says so, and the VM traps before it reads anything else. Its hypothesis is turned into is_op's
   test at once, since as 54 disequalities the arithmetic over it does not end, and in the form the byte load leaves, n2w (w2n b): as
   w2w b the test is not recognised, and the evaluation runs on through every opcode. The machine's fetch is NONE. *)
val illegal_hyp = ``rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\
  s.pc < p.code_len /\ ~MEM (w2n (p.code_byte (8 * s.pc))) known_ops /\
  t.locals = FEMPTY |+ («k», ValWord k) /\ core_in t.code /\ 200 <= t.clock``;
val illegal_thm = (``^illegal_hyp ==> ^vm_concl``,
  rpt strip_tac >> `fetch p s.pc = NONE` by (irule fetch_unknown >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `~MEM _ known_ops` (assume_tac o REWRITE_RULE [wordsTheory.w2w_def] o REWRITE_RULE [GSYM is_known_byte]) >>
  setup_with mem_ss0 >>
  qpat_x_assum `fetch _ _ = NONE` (fn th => simp[step_def, step_cost_1, th]) >> leaf_tac);

(* The v128 module's opcodes, which layout keeps off: the VM traps them as illegal, as the machine's fetch does. *)
val v128_off_thm = fn n => (``^(op_hyp n) ==> ^vm_concl``,
  rpt strip_tac >> `~word_bit 2 p.modules` by fs[layout_def] >>
  `fetch p s.pc = NONE` by (simp[fetch_def, module_on_def] >> fs[arithmeticTheory.MULT_COMM]) >>
  `(p.modules && 4w) = 0w` by simp[mods_bit2] >>
  setup_tac >> qpat_x_assum `fetch _ _ = NONE` (fn th => simp[step_def, step_cost_1, th]) >> leaf_tac);
end
