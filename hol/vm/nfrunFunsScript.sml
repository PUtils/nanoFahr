(* The loader's functions in nfrun.pnk, each proved from exactly the locals a call gives it: sorted checks the requested capabilities
   are strictly increasing, grant writes them to the VM's table and checks each against the host's allow table, parse is parse of
   fileScript.sml, returning the error's number, and report hands the host the four result words through @done. *)
Theory nfrunFuns
Ancestors
  panSem panLang vmProg machine helpers calls nfrunProg file funs vmStep
Libs
  preamble vmTacsLib blastLib vmLookupLib

val is_while = fn th => (let val l = lhs (concl (SPEC_ALL th))
                          in can (find_term (fn t => is_const t andalso fst (dest_const t) = "While")) l end) handle _ => false;
val while_def = LIST_CONJ (filter is_while (CONJUNCTS evaluate_def));
fun loop_of def = find_term (fn t => (let val (f, _) = strip_comb t in is_const f andalso fst (dest_const f) = "While" end)
                                     handle _ => false) (rhs (concl def));
fun def_loop name def = new_definition (name ^ "_def", mk_eq (mk_var (name, type_of (loop_of def)), loop_of def));
val sorted_loop_def = def_loop "sorted_loop" sorted_body_def;
val grant_loop_def = def_loop "grant_loop" grant_body_def;
val loop_ss = [mem_stores_def, mem_store_def, flatten_def, bytes_in_word_def, flag,
               ev_core, eval_def, FLOOKUP_UPDATE, shape_of_def, asmTheory.word_cmp_def, wordLangTheory.word_op_def,
               wordLangTheory.word_sh_def, fix_clock_def, is_wf_shape_def, size_of_sh_with_ctxt_def, is_valid_value_def,
               lookup_kvar_def, set_kvar_def, set_var_def, res_var_def, empty_locals_def, pan_op_def, dec_clock_def];

(* ---- Words and addresses ---- *)

(* Capability k: the four bytes from 4k, little endian, as load_le reads them. *)
Definition capw_def:
  capw (bs : num -> word8) k = load_le (\j. bs (4 * k + j)) 0 4
End

Theorem shl2[local]:
  (n2w p << 2) = (n2w (4 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

Theorem shl3[local]:
  (n2w p << 3) = (n2w (8 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

(* The address sorted computes for capability i - 1, in the form simp leaves it. *)
Theorem sub_addr[local]:
  1 <= i ==> (a:word64) + n2w i << 2 + 0xFFFFFFFFFFFFFFFCw = a + n2w (4 * (i - 1))
Proof
  Cases_on `i` >> simp[] >> rewrite_tac[shl2, ADD1, LEFT_ADD_DISTRIB, GSYM word_add_n2w, GSYM WORD_ADD_ASSOC] >>
  `(n2w (4 * 1):word64) + 0xFFFFFFFFFFFFFFFCw = 0w` by EVAL_TAC >> asm_rewrite_tac[WORD_ADD_0]
QED

Theorem load4[local]:
  load_le m a 4 = w2w (m a) + 256w * (w2w (m (a + 1)) + 256w * (w2w (m (a + 2)) + 256w * (w2w (m (a + 3)) + 256w * 0w)))
Proof
  ONCE_REWRITE_TAC [DECIDE ``4 = SUC (SUC (SUC (SUC 0)))``] >> rewrite_tac[load_le_def] >> simp[]
QED

Theorem lt32[local]:
  !x:word64. w2n x < 2 ** 32 <=> x <+ 0x100000000w
Proof
  rw[WORD_LO]
QED

Theorem capw_lt:
  w2n (capw bs k) < 2 ** 32
Proof
  rewrite_tac[capw_def, load4, lt32] >> BETA_TAC >> BBLAST_TAC
QED

Theorem w2w8_0[local]:
  (w2w (b:word8) = (0w:word64)) <=> (b = 0w)
Proof
  BBLAST_TAC
QED

Theorem mlb_word[local]:
  M' (byte_align u) = M (byte_align u) ==> mem_load_byte M' dm be u = mem_load_byte M dm be u
Proof
  rw[mem_load_byte_def]
QED

Theorem tb_distinct[local]:
  c < 2 ** 60 /\ k < c /\ k' < c ==> ((tb:word64) + n2w (8 * k) = tb + n2w (8 * k') <=> k = k')
Proof
  rw[EQ_IMP_THM] >> fs[WORD_EQ_ADD_LCANCEL] >> `8 * k < 2 ** 64 /\ 8 * k' < 2 ** 64` by simp[] >> fs[]
QED

Theorem w2n_small[local]:
  w2n (x:word64) < n /\ n < 2 ** 64 ==> (x <+ n2w n)
Proof
  rw[WORD_LO]
QED

(* load_le of four bytes from a + 4k, as a call. *)
Theorem call_load4:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord (a + n2w (4 * k))) /\ k < c /\
  (!j. j < 4 * c ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w j) = SOME (bs j)) ==>
  evaluate (DecCall rt One «load_le» [e1; Const 4w] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (capw bs k)) (t with clock := t.clock - 1)))
Proof
  strip_tac >> mp_tac (Q.INST [`e2` |-> `Const 4w`, `n` |-> `4w`, `bs` |-> `\j. bs (4 * k + j)`, `a` |-> `a + n2w (4 * k)`] call_load_le) >>
  simp[eval_def, capw_def] >>
  impl_tac >- (rpt strip_tac >> first_x_assum (qspec_then `4 * k + k'` mp_tac) >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp[]) >>
  simp[]
QED

(* ---- sorted ---- *)

Definition sorted_upto_def:
  sorted_upto bs i <=> !k. k + 1 < i ==> capw bs k <+ capw bs (k + 1)
End

Theorem upto_suc[local]:
  1 <= i ==> (sorted_upto bs (i + 1) <=> sorted_upto bs i /\ capw bs (i - 1) <+ capw bs i)
Proof
  rw[sorted_upto_def, EQ_IMP_THM] >- (first_x_assum (qspec_then `i - 1` mp_tac) >> simp[]) >>
  Cases_on `k + 1 < i` >- simp[] >> `k = i - 1` by decide_tac >> gvs[]
QED

Theorem upto_one[local]:
  sorted_upto bs 1 /\ sorted_upto bs 0
Proof
  rw[sorted_upto_def]
QED

Theorem sorted_loop_correct:
  !d (s : (64, 'ffi) panSem$state) i. 1 <= i /\ i + d = c /\ c < 2 ** 62 /\ 3 * d <= s.clock /\ core_in s.code /\
   FLOOKUP s.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP s.locals «c» = SOME (ValWord (n2w c)) /\
   FLOOKUP s.locals «a» = SOME (ValWord a) /\
   FLOOKUP s.locals «ok» = SOME (ValWord (if sorted_upto bs i then 1w else 0w)) /\
   (!j. j < 4 * c ==> mem_load_byte s.memory s.memaddrs s.be (a + n2w j) = SOME (bs j)) ==>
   ?lc. evaluate (sorted_loop, s) = (NONE, s with <| locals := lc; clock := s.clock - 3 * d |>) /\
        FLOOKUP lc «ok» = SOME (ValWord (if sorted_upto bs c then 1w else 0w))
Proof
  Induct
  >- (rpt strip_tac >> gvs[] >> simp[sorted_loop_def] >> simp[Once while_def] >> simp loop_ss >>
      qexists_tac `s.locals` >> simp[state_component_equality]) >>
  rpt strip_tac >>
  `i < c /\ s.clock <> 0 /\ i < 2 ** 62 /\ i - 1 < c` by fs[ADD1] >>
  `(n2w i : word64) <+ n2w c` by fs[WORD_LO] >>
  simp[sorted_loop_def] >> simp[Once while_def] >> simp loop_ss >>
  DEP_ONCE_REWRITE_TAC [Q.INST [`k` |-> `i - 1`] call_load4] >>
  conj_tac >- (simp loop_ss >> fs[sub_addr]) >>
  simp loop_ss >>
  DEP_ONCE_REWRITE_TAC [Q.INST [`k` |-> `i`] call_load4] >>
  conj_tac >- (simp (shl2 :: loop_ss) >> fs[]) >>
  Cases_on `capw bs (i - 1) <+ capw bs i` >> simp loop_ss >> rewrite_tac[GSYM sorted_loop_def] >>
  qmatch_goalsub_abbrev_tac `evaluate (sorted_loop, s1)` >>
  first_x_assum (qspecl_then [`s1`, `i + 1`] mp_tac) >>
  (impl_tac >- (unabbrev_all_tac >> simp (upto_suc :: word_add_n2w :: loop_ss) >>
                Cases_on `FLOOKUP s.locals «x»` >> Cases_on `FLOOKUP s.locals «y»` >>
                simp[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM] >> rw[] >> fs[upto_suc])) >>
  disch_then (qx_choose_then `lc'` strip_assume_tac) >> qexists_tac `lc'` >> simp[Abbr`s1`] >>
  simp[state_component_equality]
QED

(* Three ticks for each pair of neighbours. *)
Theorem sorted_correct:
  (t : (64, 'ffi) panSem$state).locals = FEMPTY |+ («a», ValWord a) |+ («c», ValWord (n2w c)) /\ c < 2 ** 62 /\
  3 * c <= t.clock /\ core_in t.code /\
  (!j. j < 4 * c ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w j) = SOME (bs j)) ==>
  evaluate (sorted_body, t) =
    (SOME (Return (ValWord (if sorted_upto bs c then 1w else 0w))), t with <| locals := FEMPTY; clock := t.clock - 3 * (c - 1) |>)
Proof
  strip_tac >> rewrite_tac[sorted_body_def, GSYM sorted_loop_def] >> simp loop_ss >>
  Cases_on `c = 0`
  >- (gvs[] >> simp[sorted_loop_def] >> simp[Once while_def] >> simp (upto_one :: loop_ss) >>
      simp[state_component_equality]) >>
  qmatch_goalsub_abbrev_tac `evaluate (sorted_loop, s1)` >>
  qspecl_then [`c - 1`, `s1`, `1`] mp_tac sorted_loop_correct >>
  impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE, upto_one]) >>
  disch_then (qx_choose_then `lc` strip_assume_tac) >> simp[] >> qunabbrev_tac `s1` >>
  simp loop_ss >> simp[state_component_equality]
QED

(* ---- grant ---- *)

(* Capabilities 0 to i - 1 are below the allow table's length, and the table holds a nonzero byte for each. *)
Definition granted_upto_def:
  granted_upto bs (ab : num -> word8) alen i <=> !k. k < i ==> w2n (capw bs k) < alen /\ ab (w2n (capw bs k)) <> 0w
End

Theorem ups_upd[local]:
  granted_upto bs ab alen (i + 1) <=> granted_upto bs ab alen i /\ w2n (capw bs i) < alen /\ ab (w2n (capw bs i)) <> 0w
Proof
  rw[granted_upto_def, EQ_IMP_THM] >> Cases_on `k = i` >> gvs[] >> first_x_assum irule >> decide_tac
QED

Theorem ups0[local]:
  granted_upto bs ab alen 0
Proof
  rw[granted_upto_def]
QED

val mem_tac =
  conj_tac >- (rpt strip_tac >> simp[combinTheory.APPLY_UPDATE_THM] >> IF_CASES_TAC
     >- (`i = k` by (qspecl_then [`c`, `i`, `k`] mp_tac (Q.GENL [`c`, `k`, `k'`] tb_distinct) >> simp[]) >> simp[])
     >> `k < i` by (Cases_on `k = i` >> fs[]) >> qpat_assum `!k. k < i ==> s.memory _ = _` irule >> simp[]) >>
  rpt strip_tac >> simp[combinTheory.APPLY_UPDATE_THM] >>
  `x' <> tb + n2w (8 * i)` by (first_x_assum (qspec_then `i` mp_tac) >> simp[]) >> simp[] >>
  qpat_assum `!x. (!k. k < i ==> _) ==> s.memory x = M x` irule >> rpt strip_tac >> first_x_assum (qspec_then `k` mp_tac) >> simp[];
val impl_tac2 = unabbrev_all_tac >> simp (ups_upd :: word_add_n2w :: loop_ss) >>
   Cases_on `FLOOKUP s.locals «x»` >> simp[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM] >> mem_tac;
val fin_tac = disch_then (qx_choosel_then [`lc'`, `M'`] strip_assume_tac) >> qexistsl_tac [`lc'`, `M'`] >> simp[Abbr`s1`] >>
  simp[state_component_equality];

(* The table words are written and nothing else; the bytes read, the file's and the allow table's, share no word with them. *)
Theorem grant_loop_correct:
  !d (s : (64, 'ffi) panSem$state) i. i + d = c /\ c < 2 ** 60 /\ alen < 2 ** 64 /\ 2 * d <= s.clock /\ core_in s.code /\
   FLOOKUP s.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP s.locals «c» = SOME (ValWord (n2w c)) /\
   FLOOKUP s.locals «a» = SOME (ValWord a) /\ FLOOKUP s.locals «al» = SOME (ValWord al) /\
   FLOOKUP s.locals «alen» = SOME (ValWord (n2w alen)) /\ FLOOKUP s.locals «tb» = SOME (ValWord tb) /\
   FLOOKUP s.locals «ok» = SOME (ValWord (if granted_upto bs ab alen i then 1w else 0w)) /\
   (!j. j < 4 * c ==> mem_load_byte M s.memaddrs s.be (a + n2w j) = SOME (bs j)) /\
   (!j. j < alen ==> mem_load_byte M s.memaddrs s.be (al + n2w j) = SOME (ab j)) /\
   (!k. k < c ==> tb + n2w (8 * k) IN s.memaddrs /\
                  (!j. j < 4 * c ==> byte_align (a + n2w j) <> tb + n2w (8 * k)) /\
                  (!j. j < alen ==> byte_align (al + n2w j) <> tb + n2w (8 * k))) /\
   (!k. k < i ==> s.memory (tb + n2w (8 * k)) = Word (capw bs k)) /\
   (!x. (!k. k < i ==> x <> tb + n2w (8 * k)) ==> s.memory x = M x) ==>
   ?lc M'. evaluate (grant_loop, s) = (NONE, s with <| locals := lc; clock := s.clock - 2 * d; memory := M' |>) /\
        FLOOKUP lc «ok» = SOME (ValWord (if granted_upto bs ab alen c then 1w else 0w)) /\
        (!k. k < c ==> M' (tb + n2w (8 * k)) = Word (capw bs k)) /\
        (!x. (!k. k < c ==> x <> tb + n2w (8 * k)) ==> M' x = M x)
Proof
  Induct
  >- (rpt strip_tac >> gvs[] >> simp[grant_loop_def] >> simp[Once while_def] >> simp loop_ss >>
      qexistsl_tac [`s.locals`, `s.memory`] >> simp[state_component_equality]) >>
  rpt strip_tac >> `i < c /\ s.clock <> 0 /\ i < 2 ** 60` by fs[ADD1] >> `(n2w i : word64) <+ n2w c` by fs[WORD_LO] >>
  `!j. j < 4 * c ==> mem_load_byte s.memory s.memaddrs s.be (a + n2w j) = SOME (bs j)` by (
     rpt strip_tac >> irule EQ_TRANS >> irule_at Any mlb_word >> qexists_tac `M` >> simp[]) >>
  simp[grant_loop_def] >> simp[Once while_def] >> simp loop_ss >>
  DEP_ONCE_REWRITE_TAC [Q.INST [`k` |-> `i`] call_load4] >>
  conj_tac >- (simp (shl2 :: loop_ss) >> metis_tac[]) >>
  simp (shl2 :: shl3 :: loop_ss) >> qabbrev_tac `x = capw bs i` >> `w2n x < 2 ** 32` by simp[Abbr`x`, capw_lt] >>
  `!k. k < c ==> byte_align (al + n2w (w2n x)) <> tb + n2w (8 * k) \/ alen <= w2n x` by (rpt strip_tac >>
     Cases_on `w2n x < alen` >> simp[] >> qpat_assum `!k. k < c ==> tb + _ IN _ /\ _` (qspec_then `k` mp_tac) >> simp[]) >>
  Cases_on `w2n x < alen`
  >- (`x <+ n2w alen` by (irule w2n_small >> simp[]) >>
      `mem_load_byte (s.memory⦇tb + n2w (8 * i) ↦ Word x⦈) s.memaddrs s.be (al + x) = SOME (ab (w2n x))` by (
         `al + x = al + n2w (w2n x)` by simp[] >> pop_assum SUBST1_TAC >>
         irule EQ_TRANS >> irule_at Any mlb_word >> qexists_tac `M` >> conj_tac
         >- (simp[combinTheory.APPLY_UPDATE_THM] >> qpat_assum `!x. (!k. k < i ==> _) ==> s.memory x = M x` irule >>
             rpt strip_tac >> `k < c` by simp[] >> metis_tac[]) >>
         qpat_assum `!j. j < alen ==> _` irule >> simp[]) >>
      simp (w2w8_0 :: loop_ss) >> Cases_on `ab (w2n x) = 0w` >> simp loop_ss >> rewrite_tac[GSYM grant_loop_def] >>
      qmatch_goalsub_abbrev_tac `evaluate (grant_loop, s1)` >>
      first_x_assum (qspecl_then [`s1`, `i + 1`] mp_tac) >> (impl_tac >- impl_tac2) >> fin_tac) >>
  `~(x <+ n2w alen)` by fs[WORD_LO] >> simp loop_ss >> rewrite_tac[GSYM grant_loop_def] >>
  qmatch_goalsub_abbrev_tac `evaluate (grant_loop, s1)` >>
  first_x_assum (qspecl_then [`s1`, `i + 1`] mp_tac) >> (impl_tac >- impl_tac2) >> fin_tac
QED

(* ---- Reading the file ---- *)

(* The file's bytes, from f. *)
Definition file_at_def:
  file_at M dm be (f:word64) fb <=> !j. j < LENGTH fb ==> mem_load_byte M dm be (f + n2w j) = SOME (EL j fb)
End

Theorem load_le_add[local]:
  !n m a k. load_le m a (n + k) = load_le m a n + n2w (256 ** n) * load_le m (a + n) k
Proof
  Induct >- simp[load_le_def] >>
  rpt gen_tac >> rewrite_tac[ADD_CLAUSES, load_le_def] >>
  first_x_assum (qspecl_then [`m`, `a + 1`, `k`] SUBST1_TAC) >>
  rewrite_tac[WORD_LEFT_ADD_DISTRIB, WORD_ADD_ASSOC, WORD_MULT_ASSOC, word_mul_n2w, EXP] >>
  `a + 1 + n = a + SUC n` by simp[] >> pop_assum SUBST1_TAC >> simp[ADD_CLAUSES]
QED

Theorem b_lt[local]:
  w2n (b:word8) < 256
Proof
  mp_tac (Q.ISPEC `b:word8` w2n_lt) >> simp[]
QED

Theorem le32_load:
  at + 4 <= LENGTH f ==> load_le (\j. EL (at + j) f) 0 4 = n2w (le32 f at)
Proof
  strip_tac >> simp[le32_def, imm_of_bytes_def, byte_at_def, load4, w2w_def, word_add_n2w, word_mul_n2w] >>
  qspec_then `EL at f` assume_tac (GEN_ALL b_lt) >> qspec_then `EL (at + 1) f` assume_tac (GEN_ALL b_lt) >>
  qspec_then `EL (at + 2) f` assume_tac (GEN_ALL b_lt) >> qspec_then `EL (at + 3) f` assume_tac (GEN_ALL b_lt) >>
  simp[]
QED

Theorem le64_load:
  at + 8 <= LENGTH f ==> load_le (\j. EL (at + j) f) 0 8 = n2w (le64 f at)
Proof
  strip_tac >> mp_tac (Q.SPECL [`4`, `\j. EL (at + j) f`, `0`, `4`] load_le_add) >> simp[] >> disch_then kall_tac >>
  `load_le (\j. EL (at + j) f) 4 4 = load_le (\j. EL (at + 4 + j) f) 0 4` by (rewrite_tac[load4] >> simp[]) >>
  simp[le64_def, le32_load, word_add_n2w, word_mul_n2w]
QED

fun call_file n lem = prove(``core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord (f + n2w at)) /\ at + ^n <= LENGTH fb /\
  file_at t.memory t.memaddrs t.be f fb ==>
  evaluate (DecCall rt One «load_le» [e1; Const (n2w ^n)] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (n2w (^(if n ~~ ``4n`` then ``le32 fb at`` else ``le64 fb at``)))) (t with clock := t.clock - 1)))``,
  rw[file_at_def] >> mp_tac (Q.INST [`e2` |-> `Const (n2w ^n)`, `n` |-> `n2w ^n`, `bs` |-> `\j. EL (at + j) fb`, `a` |-> `f + n2w at`] call_load_le) >>
  simp[eval_def, GSYM lem] >>
  impl_tac >- (rpt strip_tac >> first_x_assum (qspec_then `at + k` mp_tac) >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp[]) >>
  simp[]);

(* load_le of four and eight bytes from f + at, the le32 and le64 of fileScript.sml. *)
Theorem call_file32 = call_file ``4n`` le32_load;
Theorem call_file64 = call_file ``8n`` le64_load;

Theorem call_file32_0:
  core_in t.code /\ t.clock <> 0 /\ FLOOKUP t.locals vf = SOME (ValWord f) /\ 4 <= LENGTH fb /\
  file_at t.memory t.memaddrs t.be f fb ==>
  evaluate (DecCall rt One «load_le» [Var Local vf; Const 4w] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (n2w (le32 fb 0))) (t with clock := t.clock - 1)))
Proof
  strip_tac >> irule (Q.INST [`at` |-> `0`] call_file32) >> simp[eval_def, lookup_kvar_def]
QED

(* ---- sorted against caps_sorted ---- *)

val lookup_sorted = lookup_from nfrun_in_def nfrun_code_def "sorted";

Theorem sorted_from_iff[local]:
  !n f k. sorted_from f k n <=> !j. j < n ==> cap_at f (k + j) < cap_at f (k + j + 1)
Proof
  Induct >> rw[sorted_from_def, EQ_IMP_THM]
  >- (Cases_on `j` >> fs[ADD1] >> first_x_assum (qspec_then `n'` mp_tac) >> simp[])
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp[])
  >> first_x_assum (qspec_then `j + 1` mp_tac) >> simp[]
QED

Theorem capw_file[local]:
  56 + 4 * k + 4 <= LENGTH fb ==> capw (\j. EL (56 + j) fb) k = n2w (cap_at fb k)
Proof
  strip_tac >> simp[capw_def, cap_at_def, header_bytes_def] >> irule EQ_TRANS >> irule_at Any le32_load >> simp[] >>
  rewrite_tac[load4] >> simp[]
QED

Theorem sorted_caps:
  56 + 4 * c <= LENGTH fb ==> (sorted_upto (\j. EL (56 + j) fb) c <=> caps_sorted fb c)
Proof
  strip_tac >>
  `!k. k < c ==> capw (\j. EL (56 + j) fb) k = n2w (cap_at fb k)` by (rpt strip_tac >> irule capw_file >> simp[]) >>
  `!k. cap_at fb k < 18446744073709551616` by (rw[cap_at_def] >> qspecl_then [`fb`, `header_bytes + 4 * k`] mp_tac (GEN_ALL le32_lt) >> simp[]) >>
  qabbrev_tac `bs = \j. EL (56 + j) fb` >>
  simp[sorted_upto_def, caps_sorted_def, sorted_from_iff] >> rw[EQ_IMP_THM]
  >- (`cap_at fb j < 18446744073709551616 /\ cap_at fb (j + 1) < 18446744073709551616` by simp[] >>
      qpat_x_assum `!k. k + 1 < c ==> _` (qspec_then `j` mp_tac) >> simp[WORD_LO])
  >> `cap_at fb k < 18446744073709551616 /\ cap_at fb (k + 1) < 18446744073709551616` by simp[] >>
  qpat_x_assum `!j. j < c - 1 ==> cap_at fb j < cap_at fb (j + 1)` (qspec_then `k` mp_tac) >> simp[WORD_LO]
QED

Theorem locals_same[local]:
  ((t : ('a, 'b) panSem$state) with <| locals := t.locals; clock := c |>) = (t with clock := c) /\
  ((t : ('a, 'b) panSem$state) with <| locals := t.locals; memory := m; clock := c |>) = (t with <| memory := m; clock := c |>)
Proof
  simp[state_component_equality]
QED

Theorem call_sorted:
  nfrun_in t.code /\ core_in t.code /\ t.clock <> 0 /\ 3 * c <= t.clock - 1 /\
  eval t e1 = SOME (ValWord (f + 56w)) /\ eval t e2 = SOME (ValWord (n2w c)) /\ c < 2 ** 62 /\ 56 + 4 * c <= LENGTH fb /\
  file_at t.memory t.memaddrs t.be f fb ==>
  evaluate (DecCall rt One «sorted» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (if caps_sorted fb c then 1w else 0w)) (t with clock := t.clock - 1 - 3 * (c - 1))))
Proof
  strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («a», ValWord (f + 56w)) |+ («c», ValWord (n2w c))`, `f + 56w`, `c`,
               `\j. EL (56 + j) fb`] mp_tac (Q.GENL [`t`, `a`, `c`, `bs`] sorted_correct) >>
  impl_tac >- (simp[dec_clock_def] >> fs[file_at_def] >> rpt strip_tac >> first_x_assum (qspec_then `56 + j` mp_tac) >>
               rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp[]) >>
  simp[sorted_caps] >> strip_tac >>
  simp[evaluate_def, OPT_MMAP_def, lookup_sorted, FUPDATE_LIST_THM, fix_clock_def, shape_of_def] >>
  drule_then (fn th => simp[th]) lookup_sorted >> fs[dec_clock_def] >>
  simp[locals_same]
QED

(* The same, with its hypotheses in the form parse's checks leave them. *)
Theorem call_sorted':
  nfrun_in t.code /\ core_in t.code /\ t.clock <> 0 /\ 3 * LENGTH fb <= t.clock - 1 /\
  eval t e1 = SOME (ValWord (f + 56w)) /\ eval t e2 = SOME (ValWord (n2w c)) /\
  ~(LENGTH fb < 56) /\ ~((LENGTH fb - 56) DIV 4 < c) /\ LENGTH fb < 72057594037927936 /\
  file_at t.memory t.memaddrs t.be f fb ==>
  evaluate (DecCall rt One «sorted» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (if caps_sorted fb c then 1w else 0w)) (t with clock := t.clock - 1 - 3 * (c - 1))))
Proof
  strip_tac >> irule call_sorted >> simp[] >> `4 * c <= LENGTH fb - 56` by fs[NOT_LESS, X_LE_DIV] >> simp[]
QED

(* ---- parse ---- *)

(* Each error's number, as nf_file.h has it. *)
Definition err_num_def:
  err_num Truncated = 1n /\ err_num BadMagic = 2 /\ err_num BadVersion = 3 /\ err_num TooLarge = 4 /\
  err_num BadData = 5 /\ err_num BadLength = 6 /\ err_num BadCaps = 7 /\ err_num BadModules = 9
End

Definition parse_code_def:
  parse_code r = case r of Accepted _ => 0w | Rejected e => (n2w (err_num e) : word64)
End

(* The limits, from the five @args words after the fuel. *)
Definition lims_def:
  lims (w1:word64) (w2:word64) (w3:word64) (w4:word64) w5 =
    <| max_code := w2n w1; max_mem := w2n w2; max_io := w2n w3; max_caps := w2n w4; allow_modules := w5 |>
End

Theorem le32_mod[local]:
  le32 f at MOD 18446744073709551616 = le32 f at
Proof
  irule LESS_MOD >> mp_tac le32_lt >> simp[]
QED

Theorem le64_mod[local]:
  le64 f at MOD 18446744073709551616 = le64 f at
Proof
  irule LESS_MOD >> simp[le64_lt]
QED

Theorem lo64[local]:
  ((w:word64) <+ n2w (le64 f at) <=> w2n w < le64 f at) /\
  ((n2w (le64 f a) : word64) <+ n2w (le64 f b) <=> le64 f a < le64 f b)
Proof
  rw[WORD_LO] >> simp[le64_mod]
QED

Theorem sub56[local]:
  ~(L < 56) /\ L < 72057594037927936 ==> (n2w L + 0xFFFFFFFFFFFFFFC8w : word64) = n2w (L - 56)
Proof
  strip_tac >> `n2w L = n2w (L - 56) + (56w : word64)` by simp[word_add_n2w] >> pop_assum SUBST1_TAC >>
  rewrite_tac[GSYM WORD_ADD_ASSOC] >> `(56w : word64) + 0xFFFFFFFFFFFFFFC8w = 0w` by EVAL_TAC >> asm_rewrite_tac[WORD_ADD_0]
QED

Theorem lsr_n2w[local]:
  x < 2 ** 64 ==> ((n2w x : word64) >>> k = n2w (x DIV 2 ** k))
Proof
  strip_tac >> ONCE_REWRITE_TAC [GSYM w2n_11] >> rewrite_tac[w2n_lsr] >> `x DIV 2 ** k <= x` by simp[DIV_LESS_EQ] >> fs[]
QED

Theorem lsrL[local]:
  L < 72057594037927936 ==> ((n2w (L - y) : word64) >>> k = n2w ((L - y) DIV 2 ** k))
Proof
  strip_tac >> irule lsr_n2w >> simp[]
QED

Theorem subL_mod[local]:
  L < 72057594037927936 ==> ((L - y) MOD 18446744073709551616 = L - y)
Proof
  simp[]
QED

Theorem divL_mod[local]:
  L < 72057594037927936 /\ 0 < k ==> ((L - y) DIV k MOD 18446744073709551616 = (L - y) DIV k)
Proof
  strip_tac >> irule LESS_MOD >> irule LESS_EQ_LESS_TRANS >> qexists_tac `L - y` >> simp[DIV_LESS_EQ]
QED

fun rest_lem k sh = prove(``~((L - y) DIV ^k < c) /\ L < 72057594037927936 ==>
    ((n2w (L - y) + -1w * n2w c ≪ ^sh) : word64) = n2w (L - (^k * c + y))``,
  strip_tac >> `^k * c <= L - y` by (fs[NOT_LESS] >> fs[X_LE_DIV]) >>
  `n2w (L - y) = n2w (L - (^k * c + y)) + (n2w (^k * c) : word64)` by simp[word_add_n2w] >> pop_assum SUBST1_TAC >>
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >>
  rewrite_tac[GSYM WORD_ADD_ASSOC, GSYM WORD_NEG_MUL] >> `2 ** ^sh * c = ^k * c` by simp[] >> pop_assum SUBST1_TAC >>
  rewrite_tac[WORD_ADD_RINV, WORD_ADD_0]);
val rest4 = rest_lem ``4n`` ``2n``;
val rest8 = rest_lem ``8n`` ``3n``;

val prun_ss = rest4 :: rest8 :: subL_mod :: divL_mod :: lsrL :: sub56 :: mem_load_def :: lo64 :: le32_mod :: le64_mod :: loop_ss;
val prun = rpt (CHANGED_TAC (simp prun_ss) ORELSE call_tac [call_file32_0, call_file32, call_file64, call_sorted'] prun_ss ORELSE
                IF_CASES_TAC);
val pdefs = [WORD_LO, parse_def, header_bytes_def, parse_code_def, err_num_def, state_component_equality, magic_def, version_def,
             lims_def, LET_THM];
(* Each leaf against parse_def; the clock left over needs a check's DIV as a product, so that comes second. *)
val pfin = TRY (fs pdefs >> TRY decide_tac) >> TRY (fs [NOT_LESS, X_LE_DIV] >> decide_tac);

(* parse returns the number of the error fileScript.sml's parse rejects the file with, or 0 when it accepts it, from the file's bytes
   and the limits in the @args words at l. It changes nothing but the clock. *)
Theorem parse_correct:
  (t : (64, 'ffi) panSem$state).locals = FEMPTY |+ («f», ValWord f) |+ («len», ValWord (n2w (LENGTH fb))) |+ («l», ValWord l) /\
  LENGTH fb < 2 ** 56 /\ 3 * LENGTH fb + 20 <= t.clock /\ core_in t.code /\ nfrun_in t.code /\ file_at t.memory t.memaddrs t.be f fb /\
  l + 8w IN t.memaddrs /\ l + 16w IN t.memaddrs /\ l + 24w IN t.memaddrs /\ l + 32w IN t.memaddrs /\ l + 40w IN t.memaddrs /\
  t.memory (l + 8w) = Word w1 /\ t.memory (l + 16w) = Word w2 /\ t.memory (l + 24w) = Word w3 /\ t.memory (l + 32w) = Word w4 /\
  t.memory (l + 40w) = Word w5 ==>
  ?ck. evaluate (parse_body, t) = (SOME (Return (ValWord (parse_code (parse (lims w1 w2 w3 w4 w5) fb)))),
                                  t with <| locals := FEMPTY; clock := ck |>) /\ t.clock - (3 * LENGTH fb + 20) <= ck
Proof
  strip_tac >> simp[parse_body_def] >> `le32 fb 0 < 2 ** 32 /\ le32 fb 4 < 2 ** 32` by simp[le32_lt] >>
  `LENGTH fb < 72057594037927936` by fs[] >>
  `(n2w (LENGTH fb) <+ (56w:word64)) <=> LENGTH fb < 56` by fs[WORD_LO] >>
  prun >> TRY pfin
QED

(* Two ticks for each capability. *)
Theorem grant_correct:
  (t : (64, 'ffi) panSem$state).locals =
    FEMPTY |+ («a», ValWord a) |+ («c», ValWord (n2w c)) |+ («al», ValWord al) |+ («alen», ValWord (n2w alen)) |+ («tb», ValWord tb) /\
  c < 2 ** 60 /\ alen < 2 ** 64 /\ 2 * c <= t.clock /\ core_in t.code /\
  (!j. j < 4 * c ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w j) = SOME (bs j)) /\
  (!j. j < alen ==> mem_load_byte t.memory t.memaddrs t.be (al + n2w j) = SOME (ab j)) /\
  (!k. k < c ==> tb + n2w (8 * k) IN t.memaddrs /\
                 (!j. j < 4 * c ==> byte_align (a + n2w j) <> tb + n2w (8 * k)) /\
                 (!j. j < alen ==> byte_align (al + n2w j) <> tb + n2w (8 * k))) ==>
  ?M'. evaluate (grant_body, t) =
         (SOME (Return (ValWord (if granted_upto bs ab alen c then 1w else 0w))),
          t with <| locals := FEMPTY; clock := t.clock - 2 * c; memory := M' |>) /\
       (!k. k < c ==> M' (tb + n2w (8 * k)) = Word (capw bs k)) /\
       (!x. (!k. k < c ==> x <> tb + n2w (8 * k)) ==> M' x = t.memory x)
Proof
  strip_tac >> rewrite_tac[grant_body_def, GSYM grant_loop_def] >> simp loop_ss >>
  qmatch_goalsub_abbrev_tac `evaluate (grant_loop, s1)` >>
  qspecl_then [`c`, `s1`, `0`] mp_tac (Q.INST [`M` |-> `(t : (64, 'ffi) panSem$state).memory`] grant_loop_correct) >>
  impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE, ups0] >> metis_tac[]) >>
  disch_then (qx_choosel_then [`lc`, `M'`] strip_assume_tac) >> simp[] >> qunabbrev_tac `s1` >>
  simp loop_ss >> qexists_tac `M'` >> simp[state_component_equality]
QED

(* ---- report ---- *)

Theorem rb_num[local]:
  0 < n ==> read_bytearray (a:word64) n g =
     case g a of NONE => NONE | SOME b => case read_bytearray (a + 1w) (n - 1) g of NONE => NONE | SOME bs => SOME (b :: bs)
Proof
  Cases_on `n` >> simp[miscTheory.read_bytearray_def]
QED

Theorem stores_n[local]:
  0 < n ==> stores m dm be (a:word64) v k n = stores (st_byte m dm be (a + n2w k) (byte_of v k)) dm be a v (k + 1) (n - 1)
Proof
  Cases_on `n` >> simp[stores_def]
QED

Theorem readable_st_byte[local]:
  (mem_load_byte (st_byte m dm be (w:word64) b) dm be u = NONE) <=> (mem_load_byte m dm be u = NONE)
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  every_case_tac >> gvs[]
QED

Theorem load_st_byte[local]:
  mem_load_byte m dm be w <> NONE ==>
  mem_load_byte (st_byte m dm be (w:word64) b) dm be u = if u = w then SOME b else mem_load_byte m dm be u
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  `good_dimindex (:64)` by EVAL_TAC >> gvs[miscTheory.good_dimindex_get_byte_set_byte] >>
  every_case_tac >> gvs[] >> metis_tac[miscTheory.get_byte_set_byte_diff]
QED

Theorem addr_ne2[local]:
  ((a:word64) = a + c <=> c = 0w) /\ (a + c = a <=> c = 0w)
Proof
  BBLAST_TAC
QED

(* The memory after report's four stores: kind, x, y and pc, eight bytes each, low byte first, from a. *)
Definition report_mem_def:
  report_mem M dm be (a:word64) kd x y pc =
    stores (stores (stores (stores M dm be a kd 0 8) dm be (a + 8w) x 0 8) dm be (a + 16w) y 0 8) dm be (a + 24w) pc 0 8
End

(* What @done is given: the 32 bytes the stores left. Every address is concrete, so the read is worked out byte by byte. *)
Theorem report_bytes:
  (!j. j < 32 ==> mem_load_byte M dm be (a + n2w j) <> NONE) ==>
  read_bytearray a 32 (mem_load_byte (report_mem M dm be a kd x y pc) dm be) = SOME (le8 kd ++ le8 x ++ le8 y ++ le8 pc)
Proof
  strip_tac >>
  qpat_assum `!j. _` (fn th => map_every (fn j => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC j th)))
     (map (fn i => [QUOTE (Int.toString i)]) (List.tabulate (32, I)))) >>
  simp[report_mem_def, rb_num, miscTheory.read_bytearray_def, stores_n, stores_def, load_st_byte, readable_st_byte, le8_def, addr_ne2,
       WORD_EQ_ADD_LCANCEL]
QED

Theorem shift_rd[local]:
  (!j. j < 32 ==> mem_load_byte M dm be ((a:word64) + n2w j) <> NONE) /\ c <= 24 ==>
  !k. k < 8 ==> mem_load_byte M dm be (a + n2w c + n2w k) <> NONE
Proof
  strip_tac >> gen_tac >> strip_tac >> `a + n2w c + n2w k = a + n2w (c + k)` by rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  pop_assum SUBST1_TAC >> first_x_assum (qspec_then `c + k` mp_tac) >> simp[]
QED

(* The 32 bytes as store_le's four calls need them, eight at a time. *)
Theorem off_rd[local]:
  (!j. j < 32 ==> mem_load_byte M dm be ((a:word64) + n2w j) <> NONE) ==>
  (!k. k < 8 ==> mem_load_byte M dm be (a + n2w k) <> NONE) /\ (!k. k < 8 ==> mem_load_byte M dm be (a + 8w + n2w k) <> NONE) /\
  (!k. k < 8 ==> mem_load_byte M dm be (a + 16w + n2w k) <> NONE) /\ (!k. k < 8 ==> mem_load_byte M dm be (a + 24w + n2w k) <> NONE)
Proof
  strip_tac >> rpt conj_tac
  >- (gen_tac >> strip_tac >> first_x_assum (qspec_then `k` mp_tac) >> simp[])
  >> FIRST (map (fn c => mp_tac (Q.INST [`c` |-> c] shift_rd) >> simp[] >> NO_TAC) [`8`, `16`, `24`])
QED

(* call_store_le with its variables renamed: its address a would otherwise be taken for report's own a. *)
val call_st8 = Q.INST [`a` |-> `sa`, `n` |-> `sn`, `v` |-> `sv`] (SPEC_ALL call_store_le);

(* report stores the four words and calls @done with them, 32 bytes, and an empty buffer. If @done returns, so does report, with
   0; if the host ends the program there, the run ends with the host's outcome. Either way, after four ticks. *)
Theorem call_FFI_LENGTH[local]:
  call_FFI st index conf x = FFI_return new_st new_bytes ==> LENGTH x = LENGTH new_bytes
Proof
  fs[ffiTheory.call_FFI_def] >> every_case_tac >> rw[] >> fs[]
QED

Theorem report_correct:
  (t : (64, 'ffi) panSem$state).locals =
    FEMPTY |+ («a», ValWord a) |+ («kind», ValWord kd) |+ («x», ValWord x) |+ («y», ValWord y) |+ («pc», ValWord pc) /\
  core_in t.code /\ 4 <= t.clock /\ (!j. j < 32 ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w j) <> NONE) ==>
  evaluate (report_body, t) =
    case call_FFI t.ffi (ExtCall «done») (le8 kd ++ le8 x ++ le8 y ++ le8 pc) [] of
      FFI_return st' bs' => (SOME (Return (ValWord 0w)),
         t with <| locals := FEMPTY; clock := t.clock - 4; memory := report_mem t.memory t.memaddrs t.be a kd x y pc; ffi := st' |>)
    | FFI_final out => (SOME (FinalFFI out),
         t with <| locals := FEMPTY; clock := t.clock - 4; memory := report_mem t.memory t.memaddrs t.be a kd x y pc |>)
Proof
  strip_tac >> drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) off_rd >> simp[report_body_def] >>
  run_tac [call_st8] [readable_stores] >>
  `read_bytearray a 32 (mem_load_byte (report_mem t.memory t.memaddrs t.be a kd x y pc) t.memaddrs t.be) =
     SOME (le8 kd ++ le8 x ++ le8 y ++ le8 pc)` by (irule report_bytes >> first_assum ACCEPT_TAC) >>
  fs[report_mem_def, miscTheory.read_bytearray_def] >>
  Cases_on `call_FFI t.ffi (ExtCall «done») (le8 kd ++ le8 x ++ le8 y ++ le8 pc) []` >> simp[] >>
  imp_res_tac call_FFI_LENGTH >> fs[panSemTheory.write_bytearray_def]
QED
