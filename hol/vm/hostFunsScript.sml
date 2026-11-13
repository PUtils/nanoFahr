(* The VM's three loops for host calls, each proved from exactly the locals a call gives it: has_cap scans the capability table, copy and
   zero write bytes one at a time. The byte loops are specified by what they leave readable, not by a closed form: every byte they were
   to write holds its value, every other byte is as it was, and every word holding none of those bytes is untouched. *)
Theory hostFuns
Ancestors
  panSem panLang vmProg machine arith helpers
Libs
  preamble wordsLib blastLib

val run_ss = [evaluate_def, eval_def, FLOOKUP_UPDATE, shape_of_def, asmTheory.word_cmp_def, wordLangTheory.word_op_def,
              wordLangTheory.word_sh_def, fix_clock_def, is_wf_shape_def, size_of_sh_with_ctxt_def, is_valid_value_def,
              lookup_kvar_def, set_kvar_def, set_var_def, res_var_def, empty_locals_def, pan_op_def];
val is_while = fn th => (let val l = lhs (concl (SPEC_ALL th))
                          in can (find_term (fn t => is_const t andalso fst (dest_const t) = "While")) l end) handle _ => false;
val while_def = LIST_CONJ (filter is_while (CONJUNCTS evaluate_def));
val ev_nowhile = LIST_CONJ (filter (not o is_while) (CONJUNCTS evaluate_def));
val loop_ss = ev_nowhile :: tl run_ss;

fun loop_of def = find_term (fn t => (let val (f, _) = strip_comb t in is_const f andalso fst (dest_const f) = "While" end)
                                     handle _ => false) (rhs (concl def));
fun def_loop name def = new_definition (name ^ "_def", mk_eq (mk_var (name, type_of (loop_of def)), loop_of def));
val has_cap_loop_def = def_loop "has_cap_loop" has_cap_body_def;
val copy_loop_def = def_loop "copy_loop" copy_body_def;
val zero_loop_def = def_loop "zero_loop" zero_body_def;

Theorem flag[local]:
  ((if c then 1w else 0w) = (0w : word64) <=> ~c) /\ ((if c then 1w else 0w) <> (0w : word64) <=> c)
Proof
  rw[]
QED

Theorem suc_lt[local]:
  i + SUC d < 2 ** 64 ==> (n2w i : word64) <+ n2w (i + SUC d) /\ n2w i + 1w = (n2w (i + 1) : word64)
Proof
  strip_tac >> fs[] >> rw[WORD_LO, word_add_n2w]
QED

Theorem done_lt[local]:
  i < 2 ** 64 ==> ~((n2w i : word64) <+ n2w i)
Proof
  simp[WORD_LO]
QED

(* ---- Bytes ---- *)

Theorem store_ok[local]:
  mem_load_byte m dm be w <> NONE ==> mem_store_byte m dm be (w:word64) b = SOME (st_byte m dm be w b)
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[]
QED

Theorem readable_st[local]:
  (mem_load_byte (st_byte m dm be (w:word64) b) dm be u = NONE) <=> (mem_load_byte m dm be u = NONE)
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  every_case_tac >> gvs[]
QED

Theorem load_st[local]:
  mem_load_byte m dm be w <> NONE ==>
  mem_load_byte (st_byte m dm be (w:word64) b) dm be u = if u = w then SOME b else mem_load_byte m dm be u
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  `good_dimindex (:64)` by EVAL_TAC >> gvs[miscTheory.good_dimindex_get_byte_set_byte] >>
  every_case_tac >> gvs[] >> metis_tac[miscTheory.get_byte_set_byte_diff]
QED

Theorem word_st[local]:
  byte_align w <> a ==> st_byte m dm be (w:word64) b a = m a
Proof
  rw[st_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM]
QED

(* Bytes bs 0, ..., bs (n - 1) stored at a, ..., a + n - 1, in that order. *)
Definition bytes_st_def:
  bytes_st m dm be (a:word64) bs 0 = m /\
  bytes_st m dm be a bs (SUC n) = st_byte (bytes_st m dm be a bs n) dm be (a + n2w n) (bs n)
End

Theorem bytes_st_readable:
  !n u. (mem_load_byte (bytes_st m dm be a bs n) dm be u = NONE) <=> (mem_load_byte m dm be u = NONE)
Proof
  Induct >> simp[bytes_st_def, readable_st]
QED

Theorem bytes_st_word:
  !n w. (!j. j < n ==> byte_align (a + n2w j) <> w) ==> bytes_st m dm be (a:word64) bs n w = m w
Proof
  Induct >> rw[bytes_st_def] >> simp[word_st]
QED

Theorem bytes_st_other:
  !n u. (!j. j < n ==> mem_load_byte m dm be (a + n2w j) <> NONE) /\ (!j. j < n ==> u <> a + n2w j) ==>
        mem_load_byte (bytes_st m dm be (a:word64) bs n) dm be u = mem_load_byte m dm be u
Proof
  Induct >> rw[bytes_st_def] >> simp[load_st, bytes_st_readable]
QED

Theorem bytes_st_inside:
  !n j. n < 2 ** 64 /\ (!j. j < n ==> mem_load_byte m dm be (a + n2w j) <> NONE) /\ j < n ==>
        mem_load_byte (bytes_st m dm be (a:word64) bs n) dm be (a + n2w j) = SOME (bs j)
Proof
  Induct >> rw[bytes_st_def] >> simp[load_st, bytes_st_readable] >> rw[] >>
  `j <> n` by (strip_tac >> gvs[]) >> `j < n` by simp[] >>
  `a + n2w j <> (a + n2w n : word64)` by simp[addressTheory.WORD_EQ_ADD_CANCEL] >> simp[]
QED

(* ---- has_cap ---- *)

Theorem lo_lem[local]:
  i < n /\ n < 2 ** 64 ==> (n2w i : word64) <+ n2w n /\ n2w i + 1w = (n2w (i + 1) : word64)
Proof
  strip_tac >> `i < 2 ** 64` by decide_tac >> fs[WORD_LO, word_add_n2w]
QED

Theorem has_cap_loop_correct:
  !d s i. i + d = LENGTH caps /\ LENGTH caps < 2 ** 64 /\ d <= s.clock /\
   FLOOKUP s.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP s.locals «n» = SOME (ValWord (n2w (LENGTH caps))) /\
   FLOOKUP s.locals «t» = SOME (ValWord tb) /\ FLOOKUP s.locals «cap» = SOME (ValWord cap) /\
   FLOOKUP s.locals «g» = SOME (ValWord (if MEM cap (TAKE i caps) then 1w else 0w)) /\
   (!j. j < LENGTH caps ==> tb + (n2w j << 3) IN s.memaddrs /\ s.memory (tb + (n2w j << 3)) = Word (EL j caps)) ==>
   ?lc. evaluate (has_cap_loop, s) = (NONE, s with <| locals := lc; clock := s.clock - d |>) /\
        FLOOKUP lc «g» = SOME (ValWord (if MEM cap caps then 1w else 0w))
Proof
  Induct
  >- (rpt strip_tac >> gvs[] >> simp[has_cap_loop_def] >> simp[Once while_def] >> simp (done_lt :: flag :: loop_ss) >>
      qexists_tac `s.locals` >> gvs[panSemTheory.state_component_equality, TAKE_LENGTH_ID_rwt]) >>
  rpt strip_tac >> `i < LENGTH caps /\ s.clock <> 0` by decide_tac >>
  `(n2w i : word64) <+ n2w (LENGTH caps) /\ n2w i + 1w = (n2w (i + 1) : word64)` by (irule lo_lem >> simp[]) >>
  first_assum (qspec_then `i` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  simp[has_cap_loop_def] >> simp[Once while_def] >> simp (dec_clock_def :: loop_ss) >> simp[mem_load_def] >>
  rewrite_tac[GSYM has_cap_loop_def] >>
  `TAKE (i + 1) caps = TAKE i caps ++ [EL i caps]` by simp[GSYM SNOC_APPEND, TAKE_EL_SNOC] >>
  Cases_on `EL i caps = cap` >> simp (flag :: loop_ss) >> asm_rewrite_tac [] >> rewrite_tac[GSYM has_cap_loop_def] >>
  qmatch_goalsub_abbrev_tac `evaluate (has_cap_loop, s1)` >> first_x_assum (qspecl_then [`s1`, `i + 1`] mp_tac) >>
  (impl_tac >- (unabbrev_all_tac >> Cases_on `FLOOKUP s.locals «x»` >> simp[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM] >>
                rw[] >> fs[])) >>
  disch_then (qx_choose_then `lc'` strip_assume_tac) >> qexists_tac `lc'` >> simp[Abbr`s1`] >>
  simp[panSemTheory.state_component_equality]
QED

Theorem has_cap_correct:
  t.locals = FEMPTY |+ («t», ValWord tb) |+ («n», ValWord (n2w (LENGTH caps))) |+ («cap», ValWord cap) /\
  LENGTH caps < 2 ** 64 /\ LENGTH caps <= t.clock /\
  (!j. j < LENGTH caps ==> tb + (n2w j << 3) IN t.memaddrs /\ t.memory (tb + (n2w j << 3)) = Word (EL j caps)) ==>
  evaluate (has_cap_body, t) =
    (SOME (Return (ValWord (if MEM cap caps then 1w else 0w))), t with <| locals := FEMPTY; clock := t.clock - LENGTH caps |>)
Proof
  strip_tac >> rewrite_tac[has_cap_body_def, GSYM has_cap_loop_def] >> simp loop_ss >>
  qmatch_goalsub_abbrev_tac `evaluate (has_cap_loop, s1)` >>
  qspecl_then [`LENGTH caps`, `s1`, `0`] mp_tac has_cap_loop_correct >>
  impl_tac >- simp[Abbr`s1`, FLOOKUP_UPDATE] >>
  disch_then (qx_choose_then `lc` strip_assume_tac) >> simp[] >> qunabbrev_tac `s1` >>
  simp loop_ss >> simp[panSemTheory.state_component_equality]
QED

(* ---- zero and copy ---- *)

val w2w8 = BBLAST_PROVE ``w2w (w2w (b:word8) : word64) : word8 = b``;

Theorem zero_loop_correct:
  !d s i. i + d = n /\ n < 2 ** 64 /\ d <= s.clock /\
   FLOOKUP s.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP s.locals «n» = SOME (ValWord (n2w n)) /\
   FLOOKUP s.locals «dst» = SOME (ValWord dst) /\
   s.memory = bytes_st M s.memaddrs s.be dst (K 0w) i /\
   (!j. j < n ==> mem_load_byte M s.memaddrs s.be (dst + n2w j) <> NONE) ==>
   ?lc. evaluate (zero_loop, s) =
        (NONE, s with <| locals := lc; clock := s.clock - d; memory := bytes_st M s.memaddrs s.be dst (K 0w) n |>)
Proof
  Induct
  >- (rpt strip_tac >> gvs[] >> simp[zero_loop_def] >> simp[Once while_def] >> simp (done_lt :: flag :: loop_ss) >>
      qexists_tac `s.locals` >> gvs[panSemTheory.state_component_equality]) >>
  rpt strip_tac >> `i < n /\ s.clock <> 0` by decide_tac >>
  `(n2w i : word64) <+ n2w n /\ n2w i + 1w = (n2w (i + 1) : word64)` by (irule lo_lem >> simp[]) >>
  `mem_load_byte (bytes_st M s.memaddrs s.be dst (K 0w) i) s.memaddrs s.be (dst + n2w i) <> NONE` by simp[bytes_st_readable] >>
  simp[zero_loop_def] >> simp[Once while_def] >> simp (dec_clock_def :: flag :: loop_ss) >> asm_rewrite_tac[] >>
  simp (store_ok :: dec_clock_def :: flag :: loop_ss) >> rewrite_tac[GSYM zero_loop_def] >>
  qmatch_goalsub_abbrev_tac `evaluate (zero_loop, s1)` >> first_x_assum (qspecl_then [`s1`, `i + 1`] mp_tac) >>
  (impl_tac >- (unabbrev_all_tac >> simp[FLOOKUP_UPDATE, GSYM ADD1, bytes_st_def])) >>
  disch_then (qx_choose_then `lc'` strip_assume_tac) >> qexists_tac `lc'` >> simp[Abbr`s1`] >>
  simp[panSemTheory.state_component_equality]
QED

val w2w8 = BBLAST_PROVE ``w2w (w2w (b:word8) : word64) : word8 = b``;
Theorem copy_loop_correct:
  !d s i. i + d = n /\ n < 2 ** 64 /\ d <= s.clock /\
   FLOOKUP s.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP s.locals «n» = SOME (ValWord (n2w n)) /\
   FLOOKUP s.locals «dst» = SOME (ValWord dst) /\ FLOOKUP s.locals «src» = SOME (ValWord src) /\
   s.memory = bytes_st M s.memaddrs s.be dst bs i /\
   (!j. j < n ==> mem_load_byte M s.memaddrs s.be (dst + n2w j) <> NONE) /\
   (!j. j < n ==> mem_load_byte M s.memaddrs s.be (src + n2w j) = SOME (bs j)) /\
   (!j j'. j < n /\ j' < n ==> src + n2w j <> dst + n2w j') ==>
   ?lc. evaluate (copy_loop, s) =
        (NONE, s with <| locals := lc; clock := s.clock - d; memory := bytes_st M s.memaddrs s.be dst bs n |>)
Proof
  Induct
  >- (rpt strip_tac >> gvs[] >> simp[copy_loop_def] >> simp[Once while_def] >> simp (done_lt :: flag :: loop_ss) >>
      qexists_tac `s.locals` >> gvs[panSemTheory.state_component_equality]) >>
  rpt strip_tac >> `i < n /\ s.clock <> 0` by decide_tac >>
  `(n2w i : word64) <+ n2w n /\ n2w i + 1w = (n2w (i + 1) : word64)` by (irule lo_lem >> simp[]) >>
  `mem_load_byte (bytes_st M s.memaddrs s.be dst bs i) s.memaddrs s.be (dst + n2w i) <> NONE` by simp[bytes_st_readable] >>
  `mem_load_byte (bytes_st M s.memaddrs s.be dst bs i) s.memaddrs s.be (src + n2w i) = SOME (bs i)` by (
     DEP_REWRITE_TAC[bytes_st_other] >> simp[]) >>
  simp[copy_loop_def] >> simp[Once while_def] >> simp (dec_clock_def :: flag :: loop_ss) >> asm_rewrite_tac[] >>
  simp (w2w8 :: store_ok :: dec_clock_def :: flag :: loop_ss) >> rewrite_tac[GSYM copy_loop_def] >>
  qmatch_goalsub_abbrev_tac `evaluate (copy_loop, s1)` >> first_x_assum (qspecl_then [`s1`, `i + 1`] mp_tac) >>
  (impl_tac >- (unabbrev_all_tac >> simp[FLOOKUP_UPDATE, GSYM ADD1, bytes_st_def])) >>
  disch_then (qx_choose_then `lc'` strip_assume_tac) >> qexists_tac `lc'` >> simp[Abbr`s1`] >>
  simp[panSemTheory.state_component_equality]
QED

Theorem zero_correct:
  t.locals = FEMPTY |+ («dst», ValWord dst) |+ («n», ValWord (n2w n)) /\ n < 2 ** 64 /\ n <= t.clock /\
  (!j. j < n ==> mem_load_byte t.memory t.memaddrs t.be (dst + n2w j) <> NONE) ==>
  evaluate (zero_body, t) =
    (SOME (Return (ValWord 0w)),
     t with <| locals := FEMPTY; clock := t.clock - n; memory := bytes_st t.memory t.memaddrs t.be dst (K 0w) n |>)
Proof
  strip_tac >> rewrite_tac[zero_body_def, GSYM zero_loop_def] >> simp loop_ss >>
  qmatch_goalsub_abbrev_tac `evaluate (zero_loop, s1)` >>
  qspecl_then [`n`, `s1`, `0`] mp_tac (Q.INST [`M` |-> `t.memory`] zero_loop_correct) >>
  impl_tac >- simp[Abbr`s1`, FLOOKUP_UPDATE, bytes_st_def] >>
  disch_then (qx_choose_then `lc` strip_assume_tac) >> simp[] >> qunabbrev_tac `s1` >>
  simp loop_ss >> simp[panSemTheory.state_component_equality]
QED

Theorem copy_correct:
  t.locals = FEMPTY |+ («dst», ValWord dst) |+ («src», ValWord src) |+ («n», ValWord (n2w n)) /\ n < 2 ** 64 /\ n <= t.clock /\
  (!j. j < n ==> mem_load_byte t.memory t.memaddrs t.be (dst + n2w j) <> NONE) /\
  (!j. j < n ==> mem_load_byte t.memory t.memaddrs t.be (src + n2w j) = SOME (bs j)) /\
  (!j j'. j < n /\ j' < n ==> src + n2w j <> dst + n2w j') ==>
  evaluate (copy_body, t) =
    (SOME (Return (ValWord 0w)),
     t with <| locals := FEMPTY; clock := t.clock - n; memory := bytes_st t.memory t.memaddrs t.be dst bs n |>)
Proof
  strip_tac >> rewrite_tac[copy_body_def, GSYM copy_loop_def] >> simp loop_ss >>
  qmatch_goalsub_abbrev_tac `evaluate (copy_loop, s1)` >>
  qspecl_then [`n`, `s1`, `0`] mp_tac (Q.INST [`M` |-> `t.memory`] copy_loop_correct) >>
  impl_tac >- simp[Abbr`s1`, FLOOKUP_UPDATE, bytes_st_def] >>
  disch_then (qx_choose_then `lc` strip_assume_tac) >> simp[] >> qunabbrev_tac `s1` >>
  simp loop_ss >> simp[panSemTheory.state_component_equality]
QED
