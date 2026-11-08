(* The VM's small helpers, each proved to compute what machineScript.sml says. A function's body runs with exactly the locals a call
   gives it: its parameters, and nothing else. *)
Theory helpers
Ancestors
  panSem panLang vmProg machine arith
Libs
  preamble wordsLib blastLib

val run_ss = [evaluate_def, eval_def, FLOOKUP_UPDATE, shape_of_def, asmTheory.word_cmp_def, wordLangTheory.word_op_def,
              wordLangTheory.word_sh_def, fix_clock_def, is_wf_shape_def, size_of_sh_with_ctxt_def, is_valid_value_def,
              lookup_kvar_def, set_kvar_def, set_var_def, res_var_def, empty_locals_def, pan_op_def];

Theorem flag[local]:
  ((if c then 1w else 0w) = (0w : word64) <=> ~c) /\ ((if c then 1w else 0w) <> (0w : word64) <=> c)
Proof
  rw[]
QED

fun body_tac defs = simp (defs @ run_ss) >> rpt (IF_CASES_TAC >> simp run_ss) >> simp[flag];

Theorem sext8_correct:
  t.locals = FEMPTY |+ («v», ValWord v) ==>
  evaluate (sext8_body, t) = (SOME (Return (ValWord (ext_eval Sext8 v))), t with locals := FEMPTY)
Proof
  rw[sext8_body_def] >> body_tac [] >> gvs[flag, ext_eval_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem sext16_correct:
  t.locals = FEMPTY |+ («v», ValWord v) ==>
  evaluate (sext16_body, t) = (SOME (Return (ValWord (ext_eval Sext16 v))), t with locals := FEMPTY)
Proof
  rw[sext16_body_def] >> body_tac [] >> gvs[flag, ext_eval_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem sext32_correct:
  t.locals = FEMPTY |+ («v», ValWord v) ==>
  evaluate (sext32_body, t) = (SOME (Return (ValWord (ext_eval Sext32 v))), t with locals := FEMPTY)
Proof
  rw[sext32_body_def] >> body_tac [] >> gvs[flag, ext_eval_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

(* The second test of fits, on numbers: once ea is inside, msz - ea does not wrap. In the form Pancake's evaluation leaves it. *)
Theorem fits_arith[local]:
  ~((msz : word64) <+ ea) ==> (-1w * ea + msz <+ n <=> w2n msz < w2n ea + w2n n)
Proof
  strip_tac >> `-1w * ea + msz = msz - ea` by srw_tac[WORD_ARITH_ss][] >>
  pop_assum SUBST1_TAC >> `ea <=+ msz` by gvs[WORD_NOT_LOWER] >> simp[WORD_LO, word_sub_w2n] >> gvs[WORD_LS]
QED

(* n bytes from ea fit in msz bytes: the same test as in_bounds, on numbers that do not wrap. *)
Theorem fits_correct:
  t.locals = FEMPTY |+ («ea», ValWord ea) |+ («n», ValWord n) |+ («msz», ValWord msz) ==>
  evaluate (fits_body, t) =
    (SOME (Return (ValWord (if w2n ea + w2n n <= w2n msz then 1w else 0w))), t with locals := FEMPTY)
Proof
  rw[fits_body_def] >> body_tac [] >> gvs[flag] >> rfs[fits_arith, WORD_LO]
QED

Theorem or01[local]:
  ((if a then 1w else 0w) || (if b then 1w else 0w) : word64) <> 0w <=> a \/ b
Proof
  rw[]
QED

(* Pancake has no wide multiply; four 32-bit products give the high half. *)
Theorem mulhu_correct:
  t.locals = FEMPTY |+ («x», ValWord x) |+ («y», ValWord y) ==>
  evaluate (mulhu_body, t) = (SOME (Return (ValWord (alu_eval Mulhu x y))), t with locals := FEMPTY)
Proof
  rw[mulhu_body_def] >> body_tac [] >> rewrite_tac[GSYM (SIMP_RULE std_ss [LET_THM] mulhu_spec)] >> simp[]
QED

Theorem cadd_correct:
  t.locals = FEMPTY |+ («x», ValWord x) |+ («y», ValWord y) ==>
  evaluate (cadd_body, t) = (SOME (Return (ValWord (alu_eval Cadd x y))), t with locals := FEMPTY)
Proof
  rw[cadd_body_def] >> body_tac [] >> rewrite_tac[GSYM cadd_spec] >> fs[flag, or01] >> rw[] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem csub_correct:
  t.locals = FEMPTY |+ («x», ValWord x) |+ («y», ValWord y) ==>
  evaluate (csub_body, t) = (SOME (Return (ValWord (alu_eval Csub x y))), t with locals := FEMPTY)
Proof
  rw[csub_body_def] >> body_tac [] >> rewrite_tac[GSYM csub_spec] >> fs[flag, or01] >> rw[] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem load_le_num[local]:
  load_le m a 0 = 0w /\ (0 < n ==> load_le m a n = w2w (m a) + 256w * load_le m (a + 1) (n - 1))
Proof
  Cases_on `n` >> simp[load_le_def]
QED

(* n bytes, each one readable, assembled little endian. bs k is the byte at a + k. *)
Theorem load_le_correct:
  t.locals = FEMPTY |+ («a», ValWord a) |+ («n», ValWord n) /\ (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\
  (!k. k < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w k) = SOME (bs k)) ==>
  evaluate (load_le_body, t) = (SOME (Return (ValWord (load_le bs 0 (w2n n)))), t with locals := FEMPTY)
Proof
  strip_tac >> gvs[] >>
  map_every (fn k => TRY (first_assum (qspec_then k mp_tac) >> impl_tac >- simp[] >> simp_tac (srw_ss()) [] >> strip_tac))
    [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`] >>
  simp[load_le_body_def] >> body_tac [] >> simp[load_le_num] >> BBLAST_TAC
QED

(* A byte store, as a function, so a sequence of them can be rewritten. *)
Definition st_byte_def:
  st_byte m dm be (w:word64) b = case mem_store_byte m dm be w b of SOME m' => m' | NONE => m
End

(* A store never changes which bytes can be read. *)
Theorem readable_st[local]:
  (mem_load_byte (st_byte m dm be (w:word64) b) dm be u = NONE) <=> (mem_load_byte m dm be u = NONE)
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  every_case_tac >> gvs[]
QED

Theorem store_ok[local]:
  mem_load_byte m dm be w <> NONE ==> mem_store_byte m dm be (w:word64) b = SOME (st_byte m dm be w b)
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[]
QED

Theorem load_st[local]:
  mem_load_byte m dm be w <> NONE ==>
  mem_load_byte (st_byte m dm be (w:word64) b) dm be u = if u = w then SOME b else mem_load_byte m dm be u
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  `good_dimindex (:64)` by EVAL_TAC >> gvs[miscTheory.good_dimindex_get_byte_set_byte] >>
  every_case_tac >> gvs[] >> metis_tac[miscTheory.get_byte_set_byte_diff]
QED

(* Bytes k, k+1, ... of v stored at a + k, a + k + 1, ..., in that order. *)
Definition stores_def:
  stores m dm be (a:word64) v k 0 = m /\
  stores m dm be a v k (SUC n) = stores (st_byte m dm be (a + n2w k) (byte_of v k)) dm be a v (k + 1) n
End

Theorem stores_num[local]:
  stores m dm be a v k 0 = m /\
  (0 < n ==> stores m dm be a v k n = stores (st_byte m dm be (a + n2w k) (byte_of v k)) dm be a v (k + 1) (n - 1))
Proof
  Cases_on `n` >> simp[stores_def]
QED

Theorem addr_ne[local]:
  ((a:word64) = a + c <=> c = 0w) /\ (a + c = a <=> c = 0w)
Proof
  BBLAST_TAC
QED

Theorem store_le_correct:
  t.locals = FEMPTY |+ («a», ValWord a) |+ («n», ValWord n) |+ («v», ValWord v) /\ (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\
  (!k. k < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w k) <> NONE) ==>
  evaluate (store_le_body, t) =
    (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; memory := stores t.memory t.memaddrs t.be a v 0 (w2n n) |>)
Proof
  strip_tac >> gvs[] >>
  map_every (fn k => TRY (first_assum (qspec_then k mp_tac) >> impl_tac >- simp[] >> simp_tac (srw_ss()) [] >> strip_tac))
    [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`] >>
  simp[store_le_body_def] >> body_tac [store_ok, readable_st, addr_ne] >> simp[store_ok, readable_st, addr_ne, stores_num, byte_of_def] >>
  simp[state_component_equality]
QED

(* Loops: evaluate_def without its While clause, which simp would unfold forever, and that clause on its own, to unfold once. *)
val is_while = fn th => (let val l = lhs (concl (SPEC_ALL th))
                          in can (find_term (fn t => is_const t andalso fst (dest_const t) = "While")) l end) handle _ => false;
val while_def = LIST_CONJ (filter is_while (CONJUNCTS evaluate_def));
val ev_nowhile = LIST_CONJ (filter (not o is_while) (CONJUNCTS evaluate_def));
val loop_ss = ev_nowhile :: tl run_ss;

val udiv_loop_tm = find_term (fn t => (let val (f, _) = strip_comb t in is_const f andalso fst (dest_const f) = "While" end)
                                       handle _ => false) (rhs (concl udiv_body_def));
val udiv_loop_def = new_definition ("udiv_loop_def", mk_eq (mk_var ("udiv_loop", type_of udiv_loop_tm), udiv_loop_tm));

Theorem suc_m1[local]:
  n2w (SUC n) + -1w = (n2w n : word64)
Proof
  simp[ADD1, GSYM word_add_n2w]
QED

(* With n rounds left, rem and q hold the remainder and quotient of x's top 64 - n bits; each round costs one clock tick. *)
Theorem udiv_loop_correct:
  !n s. n <= 64 /\ n <= s.clock /\ y <> 0w /\
   FLOOKUP s.locals «i» = SOME (ValWord (n2w n)) /\ FLOOKUP s.locals «x» = SOME (ValWord x) /\
   FLOOKUP s.locals «y» = SOME (ValWord y) /\
   FLOOKUP s.locals «rem» = SOME (ValWord (n2w ((w2n x DIV 2 ** n) MOD w2n y))) /\
   FLOOKUP s.locals «q» = SOME (ValWord (n2w ((w2n x DIV 2 ** n) DIV w2n y * 2 ** n))) ==>
   ?lc. evaluate (udiv_loop, s) = (NONE, s with <| locals := lc; clock := s.clock - n |>) /\
        FLOOKUP lc «rem» = SOME (ValWord (n2w (w2n x MOD w2n y))) /\ FLOOKUP lc «q» = SOME (ValWord (n2w (w2n x DIV w2n y))) /\
        (!v. v <> «i» /\ v <> «rem» /\ v <> «q» ==> FLOOKUP lc v = FLOOKUP s.locals v)
Proof
  Induct_on `n`
  >- (rpt strip_tac >> simp[udiv_loop_def] >> simp[Once while_def] >> simp loop_ss >>
      qexists_tac `s.locals` >> simp[panSemTheory.state_component_equality]) >>
  rpt strip_tac >> `n2w (SUC n) <> (0w : word64) /\ s.clock <> 0` by simp[] >>
  `n < 64 /\ w2n (n2w n : word64) = n` by simp[] >>
  simp[udiv_loop_def] >> simp[Once while_def] >> simp (dec_clock_def :: suc_m1 :: loop_ss) >> rewrite_tac[GSYM udiv_loop_def] >>
  mp_tac (Q.SPECL [`x`, `y`, `n`] udiv_round |> SIMP_RULE (srw_ss()) [LET_THM, ADD1, WORD_HIGHER_EQ, GSYM WORD_NOT_LOWER]) >>
  impl_tac >- simp[] >> simp[ADD1, WORD_HIGHER_EQ, GSYM WORD_NOT_LOWER] >> strip_tac >>
  Cases_on `((n2w (w2n x DIV 2 ** (n + 1) MOD w2n y) : word64) << 1 || (1w && (x >>> n))) <+ y` >> fs[] >>
  simp (dec_clock_def :: suc_m1 :: loop_ss) >>
  qmatch_goalsub_abbrev_tac `evaluate (udiv_loop, s1)` >> first_x_assum (qspec_then `s1` mp_tac) >>
  (impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE] >> fs[ADD1])) >>
  disch_then (qx_choose_then `lc'` strip_assume_tac) >> qexists_tac `lc'` >> simp[Abbr`s1`] >>
  fs[panSemTheory.state_component_equality, FLOOKUP_UPDATE]
QED

(* Sixty-four rounds, so sixty-four clock ticks. *)
Theorem udiv_correct:
  t.locals = FEMPTY |+ («x», ValWord x) |+ («y», ValWord y) |+ («want_rem», ValWord wr) /\ y <> 0w /\ 64 <= t.clock ==>
  evaluate (udiv_body, t) =
    (SOME (Return (ValWord (if wr <> 0w then word_mod x y else x // y))), t with <| locals := FEMPTY; clock := t.clock - 64 |>)
Proof
  strip_tac >> rewrite_tac[udiv_body_def, GSYM udiv_loop_def] >> simp loop_ss >>
  qmatch_goalsub_abbrev_tac `evaluate (udiv_loop, s1)` >>
  `w2n x DIV 2 ** 64 = 0` by (simp[DIV_EQ_0] >> mp_tac (Q.ISPEC `x:word64` w2n_lt) >> simp[]) >>
  qspecl_then [`64`, `s1`] mp_tac udiv_loop_correct >> impl_tac >- simp[Abbr`s1`, FLOOKUP_UPDATE] >>
  disch_then (qx_choose_then `lc` strip_assume_tac) >> simp[] >>
  `FLOOKUP lc «want_rem» = SOME (ValWord wr)` by (first_x_assum (qspec_then `«want_rem»` mp_tac) >> simp[Abbr`s1`, FLOOKUP_UPDATE]) >>
  qpat_x_assum `!v. _` kall_tac >> qunabbrev_tac `s1` >>
  simp loop_ss >> rw[flag] >> gvs (flag :: word_div_def :: word_mod_def :: loop_ss) >> simp[panSemTheory.state_component_equality]
QED
