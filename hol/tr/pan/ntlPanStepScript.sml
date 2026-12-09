(* The backend's inline code, continued: stores, the exits, and the hand-over to vm_step. *)
Theory ntlPanStep
Ancestors
  panSem panLang vmProg machine vmStep vmLoop ntl ntlMerge ntlPan ntlPanOps funs
Libs
  preamble wordsLib blastLib vmTacsLib

(* ---- Stores ---- *)

(* As vmOpsLib has them. *)
(* After store_le writes n bytes at mb + eo, the data bytes read as the machine's mem_write says. *)
val data_store = prove(``(!j. j < msz ==> mem_load_byte M dm be (mb + n2w j) = SOME (sm j)) /\ w2n eo + n <= msz /\ n <= 8 /\
    msz < 2 ** 64 ==>
  !j. j < msz ==> mem_load_byte (stores M dm be (mb + eo) v 0 n) dm be (mb + n2w j) = SOME (mem_write sm (w2n eo) n v j)``,
  rpt strip_tac >>
  `!i. i < n ==> mem_load_byte M dm be (mb + eo + n2w (0 + i)) <> NONE` by
     (rpt strip_tac >> `w2n eo + i < msz` by decide_tac >> res_tac >> fs[GSYM word_add_n2w, n2w_w2n]) >>
  mp_tac (Q.SPECL [`n`, `M`, `0`, `mb + n2w j`] (Q.INST [`a` |-> `mb + eo`] stores_load)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >>
  `!i. i < n ==> (mb + n2w j = mb + eo + n2w (0 + i) <=> j = w2n eo + i)` by
     (rpt strip_tac >> `mb + eo + n2w (0 + i) = mb + n2w (w2n eo + i)` by simp[GSYM word_add_n2w, n2w_w2n] >>
      pop_assum SUBST1_TAC >> `w2n eo + i < 2 ** 64 /\ j < 2 ** 64` by (fs[] >> decide_tac) >>
      rw[WORD_EQ_ADD_LCANCEL] >> fs[]) >>
  rw[mem_write_def]
  >- (qpat_x_assum `!i. i < n ==> (_ <=> _)` (qspec_then `i` mp_tac) >> simp[] >> strip_tac >> rveq >>
      simp[GSYM word_add_n2w] >> `i < 2 ** 64` by (fs[] >> decide_tac) >> simp[WORD_LEFT_ADD_DISTRIB])
  >- (qpat_x_assum `!i. i < n ==> (_ <=> _)` (qspec_then `i` mp_tac) >> simp[] >> strip_tac >> fs[])
  >> (qpat_x_assum `~ (?i. _)` mp_tac >> simp[] >> strip_tac >>
      first_x_assum (qspec_then `j - w2n eo` mp_tac) >> impl_tac
      >- (qabbrev_tac `d = j - w2n eo` >> `j = w2n eo + d` by (unabbrev_all_tac >> decide_tac) >> simp[GSYM word_add_n2w]) >>
      strip_tac >> `j - w2n eo < n` by decide_tac >> fs[]));

(* A store inside the data block leaves every word no data byte shares, and every byte of such a word. *)
val store_frame = prove(``(!j. j < msz ==> byte_align (mb + n2w j) <> x) /\ w2n eo + n <= msz ==>
  stores M dm be (mb + eo) v 0 n x = M x``,
  rpt strip_tac >> irule stores_word >> rpt strip_tac >>
  `w2n eo + i < msz` by decide_tac >> `mb + eo + n2w (0 + i) = mb + n2w (w2n eo + i)` by simp[GSYM word_add_n2w, n2w_w2n] >>
  metis_tac[]);

val store_frame_byte = prove(``(!j. j < msz ==> byte_align (mb + n2w j) <> byte_align u) /\ w2n eo + n <= msz /\ n <= 8 /\
  (!i. i < n ==> mem_load_byte M dm be (mb + eo + n2w (0 + i)) <> NONE) ==>
  mem_load_byte (stores M dm be (mb + eo) v 0 n) dm be u = mem_load_byte M dm be u``,
  rpt strip_tac >> mp_tac (Q.SPECL [`n`, `M`, `0`, `u`] (Q.INST [`a` |-> `mb + eo`] stores_load)) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >> rw[] >>
  qpat_x_assum `!j. j < msz ==> _` (qspec_then `w2n eo + i` mp_tac) >> simp[GSYM word_add_n2w]);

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
    qabbrev_tac `eo = a - mb` >> `a = mb + eo` by simp[Abbr `eo`] >> pop_assum SUBST_ALL_TAC >>
    `w2n (mb + eo - mb) = w2n eo` by simp[] >> pop_assum SUBST_ALL_TAC >>
    `!i. i < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (mb + eo + n2w (0 + i)) <> NONE`
       by (rpt strip_tac >> `w2n eo + i < msz` by decide_tac >> res_tac >> fs[GSYM word_add_n2w, n2w_w2n]) >>
    `!k'. k' < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (mb + eo + n2w k') <> NONE`
       by (rpt strip_tac >> `w2n eo + k' < msz` by decide_tac >> res_tac >> fs[GSYM word_add_n2w, n2w_w2n]) >>
    qexists_tac `stores t.memory t.memaddrs t.be (mb + eo) v 0 (w2n n)` >> `w2n n <= 8` by (fs[] >> rveq >> simp[]) >>
    rpt BasicProvers.VAR_EQ_TAC >> rpt conj_tac >> FIRST (map (fn tc => tc >> NO_TAC) [t_eval, t_data, t_word, t_reg, t_frame, t_read, t_code])
  end);

(* The memory after a store, as call_store_upd describes it, represents the machine after the store. *)
Theorem rep_store:
  rep k r m c h M dm be p s /\ layout k r m c h dm p /\
  (!j. j < p.mem_size ==> mem_load_byte M2 dm be (m + n2w j) = SOME (mm j)) /\
  M2 k = M k /\ M2 (k + 8w) = M (k + 8w) /\ M2 (k + 16w) = M (k + 16w) /\
  M2 (k + 24w) = M (k + 24w) /\ M2 (k + 32w) = M (k + 32w) /\ M2 (k + 40w) = M (k + 40w) /\
  M2 (k + 48w) = M (k + 48w) /\ M2 (k + 56w) = M (k + 56w) /\ M2 (k + 64w) = M (k + 64w) /\
  M2 (k + 72w) = M (k + 72w) /\ M2 (k + 80w) = M (k + 80w) /\ M2 (k + 88w) = M (k + 88w) /\
  M2 (k + 96w) = M (k + 96w) /\ M2 (k + 104w) = M (k + 104w) /\ M2 (k + 112w) = M (k + 112w) /\
  (!x. (!j. j < p.mem_size ==> byte_align (m + n2w j) <> x) ==> M2 x = M x) /\
  (!u. (mem_load_byte M2 dm be u = NONE) <=> (mem_load_byte M dm be u = NONE)) /\
  (!i. i < 16 ==> M2 (r + n2w i << 3) = M (r + n2w i << 3)) /\
  (!j. j < 8 * p.code_len ==> mem_load_byte M2 dm be (c + n2w j) = mem_load_byte M dm be (c + n2w j)) ==>
  rep k r m c h M2 dm be p (s with mem := mm)
Proof
  rw[rep_def] >> gvs[] >>
  TRY (qpat_x_assum `!x. (!j. _) ==> M2 x = M x` (qspec_then `h.tb + (n2w i << 3)` mp_tac) >> impl_tac
       >- (fs[layout_def] >> rpt strip_tac >> res_tac >> fs[]) >> simp[] >> NO_TAC) >>
  metis_tac[]
QED

val call_store_mm = call_store_upd |> Q.INST [`M0` |-> `t.memory`, `ka` |-> `kk + 8w`, `wv` |-> `t.memory (kk + 8w)`]
  |> SIMP_RULE std_ss [combinTheory.APPLY_UPDATE_ID]
  |> Q.INST [`mb` |-> `m`, `msz` |-> `p.mem_size`, `sm` |-> `s.mem`, `kk` |-> `k`, `rr` |-> `r`, `cc` |-> `c`, `cl` |-> `p.code_len`,
             `dm` |-> `t.memaddrs`, `be` |-> `t.be`];

Theorem store_correct:
  trel k r m c h p s t /\ core_in t.code /\ t.clock <> 0 /\ a < 16 /\ b < 16 /\ in_bounds p (ntl$ea s b imm) (width_bytes wd) ==>
  ?L M. evaluate (DecCall «t» One «store_le» [Op asm$Add [lv «m»; ea_exp b imm]; Const (n2w (width_bytes wd)); rv a] panLang$Skip, t) =
      (NONE, t with <| locals := L; memory := M; clock := t.clock - 1 |>) /\
    FLOOKUP L «pc» = FLOOKUP t.locals «pc» /\ frame k r m h p M t.memory /\
    trel k r m c h p (s with mem := mem_write s.mem (ntl$ea s b imm) (width_bytes wd) (s.regs a))
      (t with <| locals := L; memory := M; clock := t.clock - 1 |>)
Proof
  rpt strip_tac >> imp_res_tac trel_locals >> imp_res_tac trel_reg >>
  `?R P F. rep k r m c h t.memory t.memaddrs t.be p (s with <|regs := R; pc := P; fuel := F|>) /\ layout k r m c h t.memaddrs p`
    by (fs[trel_def] >> metis_tac[]) >> pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`rt` |-> `«t»`, `n` |-> `n2w (width_bytes wd)`, `v` |-> `s.regs a`, `addr` |-> `m + (s.regs b + sw2sw (imm:word32))`,
                  `p1` |-> `panLang$Skip`, `e1` |-> `Op asm$Add [lv «m»; ea_exp b (imm:word32)]`, `e2` |-> `Const (n2w (width_bytes wd))`,
                  `e3` |-> `rv a`] (INST [mk_var ("a", ``:word64``) |-> mk_var ("addr", ``:word64``)] (SPEC_ALL call_store_mm))) >>
  `m + (s.regs b + sw2sw (imm:word32)) - m = s.regs b + sw2sw imm` by metis_tac[WORD_ADD_SUB, WORD_ADD_COMM] >>
  `eval t (Op asm$Add [lv «m»; ea_exp b imm]) = SOME (ValWord (m + (s.regs b + sw2sw (imm:word32))))`
    by simp ([lv_def, ea_exp_def, rv_def] @ run_ss) >>
  `w2n (m + (s.regs b + sw2sw (imm:word32)) - m) + w2n (n2w (width_bytes wd) : word64) <= p.mem_size`
    by (pop_assum kall_tac >> pop_assum SUBST1_TAC >> fs[in_bounds_def, ntlTheory.ea_def, wb_facts]) >>
  impl_tac >- (fs[rep_def, layout_def, wb_facts] >> simp ([lv_def, rv_def, wb_facts] @ run_ss) >> rw[] >> res_tac >> fs[]) >>
  strip_tac >> pop_assum SUBST1_TAC >> simp run_ss >>
  simp[panSemTheory.state_component_equality, res_var_other, FLOOKUP_UPDATE] >> conj_tac
  >- (rw[frame_def, wr_def] >> qpat_x_assum `!x. (!j. _) ==> _` irule >> metis_tac[]) >>
  fs[trel_def, res_var_other, FLOOKUP_UPDATE, reg_nm_other] >>
  qexistsl_tac [`R`, `P`, `F'`] >>
  qmatch_goalsub_abbrev_tac `rep _ _ _ _ _ _ _ _ _ S0` >>
  `S0 = (s with <|regs := R; pc := P; fuel := F'|>) with mem := S0.mem` by simp[Abbr `S0`, machineTheory.state_component_equality] >>
  pop_assum SUBST1_TAC >> irule rep_store >> simp[Abbr `S0`] >>
  conj_tac >- simp[ntlTheory.ea_def, wb_mod, WORD_ADD_COMM] >> qexists_tac `t.memory` >> simp[]
QED

(* ---- Exits ---- *)

Theorem exit_guard:
  exit_code p.code_len x = SOME (g, e) /\ trel k r m c h p s t ==>
  ?w. eval t g = SOME (ValWord w) /\ (w = 0w ==> !a pc. x = XJump a pc ==> w2n (s.regs a) < p.code_len)
Proof
  rpt strip_tac >> `p.code_len < 2 ** 64` by fs[trel_def, layout_def] >>
  Cases_on `x` >> gvs[exit_code_def, AllCaseEqs()] >> simp run_ss >> imp_res_tac trel_reg >>
  simp ([rv_def, lv_def, WORD_HS] @ run_ss) >> rw[] >> fs[WORD_LO] >>
  `p.code_len MOD 18446744073709551616 = p.code_len` by simp[] >> fs[]
QED

Theorem exit_body:
  exit_code p.code_len x = SOME (g, e) /\ trel k r m c h p s t /\ (!a pc. x = XJump a pc ==> w2n (s.regs a) < p.code_len) ==>
  evaluate (e, t) = (SOME Continue, t with locals := t.locals |+ («pc», ValWord (n2w (nexit_eval p s x).pc))) /\
  nexit_eval p s x = s with pc := (nexit_eval p s x).pc /\ (nexit_eval p s x).pc < p.code_len
Proof
  rpt strip_tac >> `s.stat = Running` by fs[trel_def] >> imp_res_tac trel_locals >>
  `?v. FLOOKUP t.locals «pc» = SOME (ValWord v)` by fs[trel_def] >>
  Cases_on `x` >> gvs[exit_code_def, AllCaseEqs(), nexit_eval_def, jump_def] >> imp_res_tac trel_reg >>
  simp ([rv_def, lv_def] @ run_ss) >> rw[] >> gvs[] >>
  TRY (qpat_x_assum `~(_ < p.code_len)` mp_tac >> rw[] >> NO_TAC) >> simp ([machineTheory.state_component_equality, panSemTheory.state_component_equality] @ run_ss)
QED
