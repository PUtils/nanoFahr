(* vec.pnk's loops over the 16 bytes of a vector register: vsplat first. Each loop is cut out of its function's body as a constant and
   proved by induction on the lanes left, as helpers' udiv loop is. *)
Theory vmVecLoops
Ancestors
  panSem panLang vmProg vmVecProg vmVecFuns machine arith helpers calls
Libs
  preamble vmTacsLib vmLookupLib blastLib

val is_while = fn th => (let val l = lhs (concl (SPEC_ALL th))
                          in can (find_term (fn t => is_const t andalso fst (dest_const t) = "While")) l end) handle _ => false;
val while_def = LIST_CONJ (filter is_while (CONJUNCTS evaluate_def));
val ev_nowhile = LIST_CONJ (filter (not o is_while) (CONJUNCTS evaluate_def));
val loop_ss = dec_clock_def :: run_ss;

(* A call, with its side conditions proved by side: call_tac's, without its own simp. *)
fun vcall lem side (g as (asl, w)) =
  let val th = tryfind (fn tm => vmTacsLib.inst_call asl [] tm lem) (find_terms vmTacsLib.is_dc w)
  in (mp_tac th >> impl_tac >- side >> disch_then (fn th0 =>
        REPEAT_TCL CHOOSE_THEN (fn th =>
          let val cs = CONJUNCTS th
              val eqn = last cs
              val sd = map (SIMP_RULE (srw_ss()) []) (List.take (cs, length cs - 1))
          in map_every assume_tac sd >> once_rewrite_tac [eqn] end) th0)) g end;

fun loop_of body_def name =
  let val tm = find_term (fn t => (let val (f, _) = strip_comb t in is_const f andalso fst (dest_const f) = "While" end)
                                  handle _ => false) (rhs (concl body_def))
  in new_definition (name ^ "_def", mk_eq (mk_var (name, type_of tm), tm)) end;

(* ---- Calls to vm.pnk's store_le, here without funs ---- *)

Theorem call_store_le_v:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord n) /\ eval t e3 = SOME (ValWord v) /\
  (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\
  (!k. k < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w k) <> NONE) ==>
  evaluate (DecCall rt One «store_le» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w)
         (t with <| clock := t.clock - 1; memory := stores t.memory t.memaddrs t.be a v 0 (w2n n) |>)))
Proof
  rpt strip_tac >> irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >>
  drule_then (fn th => rewrite_tac[th]) lookup_store_le >> simp[FUPDATE_LIST_THM, dec_clock_def] >>
  qmatch_goalsub_abbrev_tac `evaluate (store_le_body, t0)` >>
  `evaluate (store_le_body, t0) = (SOME (Return (ValWord 0w)),
     t0 with <| locals := FEMPTY; memory := stores t0.memory t0.memaddrs t0.be a v 0 (w2n n) |>)`
    by (irule store_le_correct >> qunabbrev_tac `t0` >> gvs[]) >>
  simp[Abbr`t0`] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

(* A store never changes which bytes can be read. *)
Theorem readable_stores:
  !n m k. (mem_load_byte (stores m dm be (a:word64) v k n) dm be u = NONE) <=> (mem_load_byte m dm be u = NONE)
Proof
  Induct >> rw[stores_def] >>
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  every_case_tac >> gvs[]
QED

(* ---- vsplat ---- *)

(* n lanes of wn bytes, each holding x, stored from a on. *)
Definition splat_mem_def:
  splat_mem m dm be (a : word64) wn x 0 = m /\
  splat_mem m dm be a wn x (SUC n) = splat_mem (stores m dm be a x 0 wn) dm be (a + n2w wn) wn x n
End

val vsplat_loop_def = loop_of vsplat_body_def "vsplat_loop";

Theorem flookup_res_var:
  FLOOKUP (res_var l (n, v)) m = if m = n then v else FLOOKUP l m
Proof
  Cases_on `v` >> rw[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
QED

Theorem lane_addr[local]:
  (va : word64) + n2w i + n2w k = va + n2w (i + k)
Proof
  rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w]
QED

(* With n lanes left from byte i: each lane is one store_le call and one round, two clock ticks. *)
Theorem vsplat_loop_correct:
  !n s i. (wn = 1 \/ wn = 2 \/ wn = 4 \/ wn = 8) /\ i + n * wn = 16 /\ 2 * n <= s.clock /\ core_in s.code /\
    FLOOKUP s.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP s.locals «va» = SOME (ValWord va) /\
    FLOOKUP s.locals «w» = SOME (ValWord (n2w wn)) /\ FLOOKUP s.locals «x» = SOME (ValWord x) /\
    (!j. i <= j /\ j < 16 ==> mem_load_byte s.memory s.memaddrs s.be (va + n2w j) <> NONE) ==>
    ?lc. evaluate (vsplat_loop, s) =
           (NONE, s with <| locals := lc; clock := s.clock - 2 * n;
                            memory := splat_mem s.memory s.memaddrs s.be (va + n2w i) wn x n |>) /\
         (!v. v <> «i» /\ v <> «u» ==> FLOOKUP lc v = FLOOKUP s.locals v)
Proof
  Induct_on `n`
  >- (rpt strip_tac >> gvs[] >> simp[vsplat_loop_def] >> simp[Once while_def] >> simp loop_ss >>
      simp[splat_mem_def] >> qexists_tac `s.locals` >> simp[panSemTheory.state_component_equality]) >>
  rpt gen_tac >> disch_then (fn th => let val (a, rest) = CONJ_PAIR th in assume_tac a >> strip_assume_tac rest end) >>
  `w2n (n2w wn : word64) = wn /\ 0 < wn` by (qpat_x_assum `wn = 1 \/ _` strip_assume_tac >> gvs[]) >>
  `i < 16 /\ s.clock <> 0 /\ 2 <= s.clock` by gvs[MULT_CLAUSES] >>
  `n2w i <+ (16w : word64)` by simp[WORD_LO] >>
  simp[vsplat_loop_def] >> simp[Once while_def] >> simp loop_ss >> rewrite_tac[GSYM vsplat_loop_def] >>
  vcall call_store_le_v (simp loop_ss >> rpt gen_tac >> disch_tac >> rewrite_tac[lane_addr] >> qpat_x_assum `!j. _ ==> _` irule >>
    gvs[MULT_CLAUSES]) >>
  simp loop_ss >> qmatch_goalsub_abbrev_tac `evaluate (vsplat_loop, s1)` >>
  first_x_assum (qspecl_then [`s1`, `i + wn`] mp_tac) >>
  impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE, flookup_res_var, readable_stores, word_add_n2w] >> gvs[MULT_CLAUSES]) >>
  disch_then (qx_choose_then `lc'` strip_assume_tac) >> qexists_tac `lc'` >> simp[Abbr`s1`] >>
  simp[splat_mem_def, lane_addr, panSemTheory.state_component_equality, flookup_res_var, FLOOKUP_UPDATE] >> gvs[MULT_CLAUSES]
QED

(* Every lane of the register at va := x: 16 / wn lanes, two clock ticks each. *)
Theorem vsplat_correct:
  core_in t.code /\ (wn = 1 \/ wn = 2 \/ wn = 4 \/ wn = 8) /\ 32 <= t.clock /\
  t.locals = FEMPTY |+ («va», ValWord va) |+ («w», ValWord (n2w wn)) |+ («x», ValWord x) /\
  (!j. j < 16 ==> mem_load_byte t.memory t.memaddrs t.be (va + n2w j) <> NONE) ==>
  evaluate (vsplat_body, t) =
    (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; clock := t.clock - 2 * (16 DIV wn);
                                           memory := splat_mem t.memory t.memaddrs t.be va wn x (16 DIV wn) |>)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `0 + 16 DIV wn * wn = 16 /\ 2 * (16 DIV wn) <= 32` by (qpat_x_assum `wn = 1 \/ _` strip_assume_tac >> gvs[]) >>
  rewrite_tac[vsplat_body_def, GSYM vsplat_loop_def] >> simp loop_ss >>
  qmatch_goalsub_abbrev_tac `evaluate (vsplat_loop, s1)` >>
  qspecl_then [`16 DIV wn`, `s1`, `0`] mp_tac vsplat_loop_correct >>
  impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE] >> gvs[] >> rw[]) >>
  disch_then (qx_choose_then `lc` strip_assume_tac) >> simp[] >> simp loop_ss >>
  simp[Abbr`s1`, panSemTheory.state_component_equality]
QED

(* A call to load_le reading the bytes B (off + k), side conditions proved from the 16 bytes B of the register at the address. *)
fun vload off (g as (asl, w)) =
  let val lem = Q.INST [`bs` |-> `\k. B (^off + k)`] call_load_le
      val th = tryfind (fn tm => vmTacsLib.inst_call asl [] tm lem) (find_terms vmTacsLib.is_dc w)
  in (mp_tac th >> impl_tac >- (simp loop_ss >> rpt gen_tac >> disch_tac >> TRY (rewrite_tac[lane_addr]) >>
        qpat_assum `!j. j < 16 ==> _ = SOME _` irule >> simp[]) >>
      disch_then (fn eqn => once_rewrite_tac [eqn])) g end;

(* ---- vshuf ---- *)

(* Lane k of the result, as the loop picks it from the four lanes read first. *)
Definition shuf_lane_def:
  shuf_lane (sel : word64) (x0 : word64) x1 x2 x3 k =
    let j = (sel >>> (2 * k)) && 3w in
    if j = 2w then x2 else if j = 1w then x1 else if j = 0w then x0 else x3
End

(* n lanes of 4 bytes from lane k on, each its shuf_lane. *)
Definition shuf_mem_def:
  shuf_mem m dm be (va : word64) sel x0 x1 x2 x3 k 0 = m /\
  shuf_mem m dm be va sel x0 x1 x2 x3 k (SUC n) =
    shuf_mem (stores m dm be (va + n2w (4 * k)) (shuf_lane sel x0 x1 x2 x3 k) 0 4) dm be va sel x0 x1 x2 x3 (k + 1) n
End

val vshuf_loop_def = loop_of vshuf_body_def "vshuf_loop";

Theorem lsl2[local]:
  ((n2w k : word64) << 2) = n2w (4 * k)
Proof
  simp[WORD_MUL_LSL, word_mul_n2w]
QED

Theorem vshuf_loop_correct:
  !n s k. k + n = 4 /\ 2 * n <= s.clock /\ core_in s.code /\
    FLOOKUP s.locals «k» = SOME (ValWord (n2w k)) /\ FLOOKUP s.locals «va» = SOME (ValWord va) /\
    FLOOKUP s.locals «sel» = SOME (ValWord sel) /\
    FLOOKUP s.locals «x0» = SOME (ValWord x0) /\ FLOOKUP s.locals «x1» = SOME (ValWord x1) /\
    FLOOKUP s.locals «x2» = SOME (ValWord x2) /\ FLOOKUP s.locals «x3» = SOME (ValWord x3) /\
    (!j. 4 * k <= j /\ j < 16 ==> mem_load_byte s.memory s.memaddrs s.be (va + n2w j) <> NONE) ==>
    ?lc. evaluate (vshuf_loop, s) =
           (NONE, s with <| locals := lc; clock := s.clock - 2 * n;
                            memory := shuf_mem s.memory s.memaddrs s.be va sel x0 x1 x2 x3 k n |>) /\
         (!v. v <> «k» /\ v <> «j» /\ v <> «x» /\ v <> «u» ==> FLOOKUP lc v = FLOOKUP s.locals v)
Proof
  Induct_on `n`
  >- (rpt strip_tac >> gvs[] >> simp[vshuf_loop_def] >> simp[Once while_def] >> simp loop_ss >>
      simp[shuf_mem_def] >> qexists_tac `s.locals` >> simp[panSemTheory.state_component_equality]) >>
  rpt strip_tac >> `k < 4 /\ s.clock <> 0 /\ 2 <= s.clock` by gvs[] >>
  `n2w k <+ (4w : word64)` by simp[WORD_LO] >>
  `w2n ((n2w k : word64) << 1) = 2 * k` by simp[WORD_MUL_LSL, word_mul_n2w] >>
  simp[vshuf_loop_def] >> simp[Once while_def] >> simp loop_ss >> rewrite_tac[GSYM vshuf_loop_def] >>
  rpt (CHANGED_TAC (simp (vmTacsLib.flag :: lsl2 :: loop_ss)) ORELSE IF_CASES_TAC) >>
  vcall call_store_le_v (simp (vmTacsLib.flag :: lsl2 :: loop_ss) >> rpt gen_tac >> disch_tac >> rewrite_tac[lane_addr] >>
    qpat_x_assum `!j. _ ==> _` irule >> gvs[]) >>
  simp (vmTacsLib.flag :: lsl2 :: loop_ss) >> qmatch_goalsub_abbrev_tac `evaluate (vshuf_loop, s1)` >>
  first_x_assum (qspecl_then [`s1`, `k + 1`] mp_tac) >>
  (impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE, flookup_res_var, readable_stores, word_add_n2w] >> gvs[])) >>
  disch_then (qx_choose_then `lc'` strip_assume_tac) >> qexists_tac `lc'` >> simp[Abbr`s1`] >>
  simp[shuf_mem_def, shuf_lane_def, panSemTheory.state_component_equality, flookup_res_var, FLOOKUP_UPDATE] >> gvs[vmTacsLib.flag]
QED

(* The 32-bit lanes of the register at vb, B its bytes. *)
Definition lane32_def:
  lane32 (B : num -> word8) off = load_le (\k. B (off + k)) 0 4
End

(* shuf: four loads, then four lanes of two clock ticks each. vb is read whole first, so it may be va. *)
Theorem vshuf_correct:
  core_in t.code /\ 12 <= t.clock /\
  t.locals = FEMPTY |+ («va», ValWord va) |+ («vb», ValWord vb) |+ («sel», ValWord sel) /\
  (!j. j < 16 ==> mem_load_byte t.memory t.memaddrs t.be (vb + n2w j) = SOME (B j)) /\
  (!j. j < 16 ==> mem_load_byte t.memory t.memaddrs t.be (va + n2w j) <> NONE) ==>
  evaluate (vshuf_body, t) =
    (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; clock := t.clock - 12;
       memory := shuf_mem t.memory t.memaddrs t.be va sel (lane32 B 0) (lane32 B 4) (lane32 B 8) (lane32 B 12) 0 4 |>)
Proof
  strip_tac >> rewrite_tac[vshuf_body_def, GSYM vshuf_loop_def] >> simp loop_ss >>
  vload ``0n`` >> simp loop_ss >> vload ``4n`` >> simp loop_ss >> vload ``8n`` >> simp loop_ss >> vload ``12n`` >> simp loop_ss >>
  qmatch_goalsub_abbrev_tac `evaluate (vshuf_loop, s1)` >>
  qspecl_then [`4`, `s1`, `0`] mp_tac
    (Q.INST [`x0` |-> `lane32 B 0`, `x1` |-> `lane32 B 4`, `x2` |-> `lane32 B 8`, `x3` |-> `lane32 B 12`] vshuf_loop_correct) >>
  (impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE, lane32_def] >> gvs[])) >>
  disch_then (qx_choose_then `lc` strip_assume_tac) >> simp[] >> simp loop_ss >>
  simp[Abbr`s1`, panSemTheory.state_component_equality, lane32_def]
QED

(* ---- Byte stores, as helpers has them ---- *)

Theorem store_ok_v:
  mem_load_byte m dm be w <> NONE ==> mem_store_byte m dm be (w:word64) b = SOME (st_byte m dm be w b)
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[]
QED

Theorem readable_st_v:
  (mem_load_byte (st_byte m dm be (w:word64) b) dm be u = NONE) <=> (mem_load_byte m dm be u = NONE)
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  every_case_tac >> gvs[]
QED

Theorem load_st_v:
  mem_load_byte m dm be w <> NONE ==>
  mem_load_byte (st_byte m dm be (w:word64) b) dm be u = if u = w then SOME b else mem_load_byte m dm be u
Proof
  rw[st_byte_def, mem_load_byte_def, mem_store_byte_def] >> every_case_tac >> gvs[combinTheory.APPLY_UPDATE_THM] >>
  `good_dimindex (:64)` by EVAL_TAC >> gvs[miscTheory.good_dimindex_get_byte_set_byte] >>
  every_case_tac >> gvs[] >> metis_tac[miscTheory.get_byte_set_byte_diff]
QED

(* ---- vbyte and vswz ---- *)

Definition vbyte_val_def:
  vbyte_val (lo : word64) (hi : word64) (j : word64) =
    if j <+ 8w then (lo >>> w2n (j << 3)) && 255w else (hi >>> w2n ((j - 8w) << 3)) && 255w
End

Theorem sh3[local]:
  (j : word64) <+ 16w ==> (j <+ 8w ==> w2n (j << 3) < 64) /\ (~(j <+ 8w) ==> w2n ((j - 8w) << 3) < 64)
Proof
  strip_tac >> `(j <+ 8w ==> (j << 3) <+ 64w) /\ (~(j <+ 8w) ==> ((j - 8w) << 3) <+ (64w : word64))`
    by (pop_assum mp_tac >> BBLAST_TAC) >> fs[WORD_LO]
QED

Theorem vbyte_correct:
  t.locals = FEMPTY |+ («lo», ValWord lo) |+ («hi», ValWord hi) |+ («j», ValWord j) /\ j <+ 16w ==>
  evaluate (vbyte_body, t) = (SOME (Return (ValWord (vbyte_val lo hi j))), t with locals := FEMPTY)
Proof
  strip_tac >> imp_res_tac sh3 >> simp[vbyte_body_def] >> simp (vmTacsLib.flag :: run_ss) >>
  rpt (IF_CASES_TAC >> simp (vmTacsLib.flag :: run_ss)) >> gvs[vbyte_val_def, panSemTheory.state_component_equality]
QED

val lookup_vbyte = save_thm ("lookup_vbyte", lookup_from vec_in_def vec_code_def "vbyte");

Theorem call_vbyte:
  vec_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord lo) /\ eval t e2 = SOME (ValWord hi) /\
  eval t e3 = SOME (ValWord j) /\ j <+ 16w ==>
  evaluate (DecCall rt One «vbyte» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (vbyte_val lo hi j)) (t with clock := t.clock - 1)))
Proof
  rpt strip_tac >> irule deccall_pure >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >>
  drule_then (fn th => rewrite_tac[th]) lookup_vbyte >> simp[FUPDATE_LIST_THM] >>
  irule EQ_TRANS >> irule_at Any vbyte_correct >> simp[dec_clock_def] >> metis_tac[]
QED

(* Byte i of the result: byte j of lo, hi for j below 16, else 0. *)
Definition swz_val_def:
  swz_val lo hi (j : word64) = if j <+ 16w then vbyte_val lo hi j else 0w
End

(* n bytes from byte i on, byte i taking selector C i. *)
Definition swz_mem_def:
  swz_mem m dm be (va : word64) (C : num -> word8) lo hi i 0 = m /\
  swz_mem m dm be va C lo hi i (SUC n) =
    swz_mem (st_byte m dm be (va + n2w i) (w2w (swz_val lo hi (w2w (C i))))) dm be va C lo hi (i + 1) n
End

val vswz_loop_def = loop_of vswz_body_def "vswz_loop";

(* vc's bytes from i on are still its own: byte i of va is written after vc[i] is read, and va and vc are one register or
   disjoint. One round, and one vbyte call when the selector is below 16. *)
Theorem vswz_loop_correct:
  !n s i. i + n = 16 /\ 2 * n <= s.clock /\ vec_in s.code /\
    FLOOKUP s.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP s.locals «va» = SOME (ValWord va) /\
    FLOOKUP s.locals «vc» = SOME (ValWord vc) /\
    FLOOKUP s.locals «lo» = SOME (ValWord lo) /\ FLOOKUP s.locals «hi» = SOME (ValWord hi) /\
    (!j. i <= j /\ j < 16 ==> mem_load_byte s.memory s.memaddrs s.be (vc + n2w j) = SOME (C j)) /\
    (!j. i <= j /\ j < 16 ==> mem_load_byte s.memory s.memaddrs s.be (va + n2w j) <> NONE) /\
    (!i' j. i' < 16 /\ j < 16 /\ va + n2w i' = vc + n2w j ==> i' = j) ==>
    ?lc ck. evaluate (vswz_loop, s) =
              (NONE, s with <| locals := lc; clock := ck; memory := swz_mem s.memory s.memaddrs s.be va C lo hi i n |>) /\
            s.clock <= ck + 2 * n /\ ck <= s.clock /\
            (!v. v <> «i» /\ v <> «j» /\ v <> «x» /\ v <> «y» ==> FLOOKUP lc v = FLOOKUP s.locals v)
Proof
  Induct_on `n`
  >- (rpt strip_tac >> gvs[] >> simp[vswz_loop_def] >> simp[Once while_def] >> simp loop_ss >>
      simp[swz_mem_def] >> qexistsl_tac [`s.locals`, `s.clock`] >> simp[panSemTheory.state_component_equality]) >>
  rpt strip_tac >> `i < 16 /\ s.clock <> 0 /\ 2 <= s.clock` by gvs[] >>
  `n2w i <+ (16w : word64)` by simp[WORD_LO] >>
  `mem_load_byte s.memory s.memaddrs s.be (vc + n2w i) = SOME (C i)` by (first_x_assum irule >> simp[]) >>
  `mem_load_byte s.memory s.memaddrs s.be (va + n2w i) <> NONE` by (first_x_assum irule >> simp[]) >>
  simp[vswz_loop_def] >> simp[Once while_def] >> simp loop_ss >> rewrite_tac[GSYM vswz_loop_def] >>
  simp (vmTacsLib.flag :: store_ok_v :: flookup_res_var :: loop_ss) >>
  IF_CASES_TAC >> simp (vmTacsLib.flag :: store_ok_v :: flookup_res_var :: loop_ss)
  >- (vcall call_vbyte (simp loop_ss) >> simp (vmTacsLib.flag :: store_ok_v :: flookup_res_var :: loop_ss) >>
      qmatch_goalsub_abbrev_tac `evaluate (vswz_loop, s1)` >>
      first_x_assum (qspecl_then [`s1`, `i + 1`] mp_tac) >>
      (impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE, flookup_res_var, readable_st_v, load_st_v, word_add_n2w] >>
                    rw[] >> first_x_assum (qspecl_then [`i`, `j`] mp_tac) >> simp[])) >>
      disch_then (qx_choosel_then [`lc'`, `ck'`] strip_assume_tac) >> qexistsl_tac [`lc'`, `ck'`] >> simp[Abbr`s1`] >>
      simp[swz_mem_def, swz_val_def, panSemTheory.state_component_equality, flookup_res_var, FLOOKUP_UPDATE] >> gvs[] >> rw[]) >>
  qmatch_goalsub_abbrev_tac `evaluate (vswz_loop, s1)` >>
  first_x_assum (qspecl_then [`s1`, `i + 1`] mp_tac) >>
  (impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE, flookup_res_var, readable_st_v, load_st_v, word_add_n2w] >>
                rw[] >> first_x_assum (qspecl_then [`i`, `j`] mp_tac) >> simp[])) >>
  disch_then (qx_choosel_then [`lc'`, `ck'`] strip_assume_tac) >> qexistsl_tac [`lc'`, `ck'`] >> simp[Abbr`s1`] >>
  simp[swz_mem_def, swz_val_def, panSemTheory.state_component_equality, flookup_res_var, FLOOKUP_UPDATE] >> gvs[] >> rw[]
QED

(* The 64-bit halves of the register at vb, B its bytes. *)
Definition lane64_def:
  lane64 (B : num -> word8) off = load_le (\k. B (off + k)) 0 8
End

(* swz: vb read whole first, then sixteen bytes; at most 34 clock ticks. vc may be va. *)
Theorem vswz_correct:
  core_in t.code /\ vec_in t.code /\ 34 <= t.clock /\
  t.locals = FEMPTY |+ («va», ValWord va) |+ («vb», ValWord vb) |+ («vc», ValWord vc) /\
  (!j. j < 16 ==> mem_load_byte t.memory t.memaddrs t.be (vb + n2w j) = SOME (B j)) /\
  (!j. j < 16 ==> mem_load_byte t.memory t.memaddrs t.be (vc + n2w j) = SOME (C j)) /\
  (!j. j < 16 ==> mem_load_byte t.memory t.memaddrs t.be (va + n2w j) <> NONE) /\
  (!i' j. i' < 16 /\ j < 16 /\ va + n2w i' = vc + n2w j ==> i' = j) ==>
  ?ck. evaluate (vswz_body, t) =
         (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; clock := ck;
            memory := swz_mem t.memory t.memaddrs t.be va C (lane64 B 0) (lane64 B 8) 0 16 |>) /\
       t.clock <= ck + 34 /\ ck <= t.clock
Proof
  strip_tac >> rewrite_tac[vswz_body_def, GSYM vswz_loop_def] >> simp loop_ss >>
  vload ``0n`` >> simp loop_ss >> vload ``8n`` >> simp loop_ss >>
  qmatch_goalsub_abbrev_tac `evaluate (vswz_loop, s1)` >>
  qspecl_then [`16`, `s1`, `0`] mp_tac (Q.INST [`lo` |-> `lane64 B 0`, `hi` |-> `lane64 B 8`] vswz_loop_correct) >>
  (impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE, lane64_def] >> gvs[])) >>
  disch_then (qx_choosel_then [`lc`, `ck`] strip_assume_tac) >> qexists_tac `ck` >> simp[] >> simp loop_ss >>
  qunabbrev_tac `s1` >> gvs[panSemTheory.state_component_equality]
QED

(* ---- Stores that leave a byte alone ---- *)

Theorem load_stores:
  !n m k. (!kk. kk < n ==> mem_load_byte m dm be (a + n2w (k + kk)) <> NONE /\ u <> a + n2w (k + kk)) ==>
          mem_load_byte (stores m dm be (a : word64) v k n) dm be u = mem_load_byte m dm be u
Proof
  Induct >> rw[stores_def] >>
  `mem_load_byte m dm be (a + n2w k) <> NONE /\ u <> a + n2w k` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >>
  first_x_assum (qspecl_then [`st_byte m dm be (a + n2w k) (byte_of v k)`, `k + 1`] mp_tac) >>
  impl_tac >- (rpt gen_tac >> strip_tac >> first_x_assum (qspec_then `SUC kk` mp_tac) >> simp[readable_st_v, ADD1]) >>
  simp[load_st_v]
QED

Theorem addr_eq:
  a < 16 /\ b < 16 ==> (((va : word64) + n2w a = va + n2w b) <=> a = b)
Proof
  simp[WORD_EQ_ADD_LCANCEL]
QED

(* A store to lane i of va, wn bytes, leaves byte j of vb alone when j is past the lane and va and vb are one register or disjoint. *)
Theorem lane_keeps:
  (!j. i <= j /\ j < 16 ==> mem_load_byte m dm be (va + n2w j) = SOME (D j)) /\ i + wn <= 16 /\
  (!i' j. i' < 16 /\ j < 16 /\ va + n2w i' = vb + n2w j ==> i' = j) /\ i + wn <= j /\ j < 16 ==>
  mem_load_byte (stores m dm be ((va : word64) + n2w i) v 0 wn) dm be (vb + n2w j) = mem_load_byte m dm be (vb + n2w j)
Proof
  strip_tac >> irule load_stores >> rewrite_tac[ADD_CLAUSES, lane_addr] >> rpt gen_tac >> strip_tac >> conj_tac
  >- (first_x_assum (qspec_then `i + kk` mp_tac) >> simp[])
  >> strip_tac >> first_x_assum (qspecl_then [`i + kk`, `j`] mp_tac) >> simp[]
QED

Theorem lane_keeps_all:
  (!j. i <= j /\ j < 16 ==> mem_load_byte m dm be (va + n2w j) = SOME (D j)) /\ i + wn <= 16 /\
  (!i' j. i' < 16 /\ j < 16 /\ va + n2w i' = vb + n2w j ==> i' = j) /\
  (!j. i <= j /\ j < 16 ==> mem_load_byte m dm be (vb + n2w j) = SOME (B j)) ==>
  !j. i + wn <= j /\ j < 16 ==> mem_load_byte (stores m dm be ((va : word64) + n2w i) v 0 wn) dm be (vb + n2w j) = SOME (B j)
Proof
  rpt strip_tac >> drule_all lane_keeps >> disch_then (fn th => rewrite_tac[th]) >> first_x_assum irule >> simp[]
QED

Theorem lane_keeps2:
  (!i' j. i' < 16 /\ j < 16 /\ va + n2w i' = vb + n2w j ==> i' = j) ==>
  (!j. i <= j /\ j < 16 ==> mem_load_byte m dm be (va + n2w j) = SOME (D j)) /\ i + wn <= 16 /\ i + wn <= j /\ j < 16 ==>
  mem_load_byte (stores m dm be ((va : word64) + n2w i) v 0 wn) dm be (vb + n2w j) = mem_load_byte m dm be (vb + n2w j)
Proof
  rpt strip_tac >> drule_all lane_keeps >> simp[]
QED

(* Byte j of each register past lane i keeps its value across the lane's store: the alias fact for its register picks it. *)
val keep_tac = rpt strip_tac >> FIRST_ASSUM (fn al => drule_all (MATCH_MP lane_keeps2 al) >>
  disch_then (fn th => rewrite_tac[th]) >> first_x_assum irule >> simp[]);

Theorem self_alias:
  !i' j. i' < 16 /\ j < 16 /\ (va : word64) + n2w i' = va + n2w j ==> i' = j
Proof
  rpt strip_tac >> qpat_x_assum `_ + _ = _` mp_tac >> simp[addr_eq]
QED

(* ---- vlanes, kinds 0 (integer) and 2 (bits) ---- *)

Definition lane_res_def:
  lane_res (kind : word64) f w n x y d = if kind = 0w then vint1_val f w n x y else vbit1_val f d x y
End

(* c lanes of wn bytes from byte i on: B, C and D the bytes of vb, vc and va before the operation. *)
Definition lanes_mem_def:
  lanes_mem m dm be (va : word64) kind f nsh wn B C D i 0 = m /\
  lanes_mem m dm be va kind f nsh wn B C D i (SUC c) =
    lanes_mem (stores m dm be (va + n2w i)
                 (lane_res kind f (n2w wn) nsh (load_le (\k. B (i + k)) 0 wn) (load_le (\k. C (i + k)) 0 wn)
                    (load_le (\k. D (i + k)) 0 wn)) 0 wn)
              dm be va kind f nsh wn B C D (i + wn) c
End

val vlanes_loop_def = loop_of vlanes_body_def "vlanes_loop";

(* A call to load_le reading arr (off + k) from a register whose bytes from off on are arr's. *)
fun vld arr off (g as (asl, w)) =
  let val lem = Q.INST [`bs` |-> `\k. ^arr (^off + k)`] call_load_le
      val th = tryfind (fn tm => vmTacsLib.inst_call asl [] tm lem) (find_terms vmTacsLib.is_dc w)
  in (mp_tac th >> impl_tac >- (simp loop_ss >> rpt gen_tac >> disch_tac >> rewrite_tac[lane_addr] >>
        first_assum irule >> simp[]) >>
      disch_then (fn eqn => once_rewrite_tac [eqn])) g end;

val lss = vmTacsLib.flag :: flookup_res_var :: FLOOKUP_UPDATE :: loop_ss;

(* At most seven clock ticks a lane: the round, two loads, vint1's three or a load and vbit1, and the store. *)
Theorem vlanes_loop_correct:
  !c s i. (wn = 1 \/ wn = 2 \/ wn = 4 \/ wn = 8) /\ (kind = 0w \/ kind = 2w) /\ w2n nsh < 64 /\
    i + c * wn = 16 /\ 7 * c <= s.clock /\ core_in s.code /\ vec_in s.code /\
    FLOOKUP s.locals «i» = SOME (ValWord (n2w i)) /\ FLOOKUP s.locals «kind» = SOME (ValWord kind) /\
    FLOOKUP s.locals «va» = SOME (ValWord va) /\ FLOOKUP s.locals «vb» = SOME (ValWord vb) /\
    FLOOKUP s.locals «vc» = SOME (ValWord vc) /\ FLOOKUP s.locals «f» = SOME (ValWord f) /\
    FLOOKUP s.locals «w» = SOME (ValWord (n2w wn)) /\ FLOOKUP s.locals «n» = SOME (ValWord nsh) /\
    (!j. i <= j /\ j < 16 ==> mem_load_byte s.memory s.memaddrs s.be (vb + n2w j) = SOME (B j)) /\
    (!j. i <= j /\ j < 16 ==> mem_load_byte s.memory s.memaddrs s.be (vc + n2w j) = SOME (C j)) /\
    (!j. i <= j /\ j < 16 ==> mem_load_byte s.memory s.memaddrs s.be (va + n2w j) = SOME (D j)) /\
    (!i' j. i' < 16 /\ j < 16 /\ va + n2w i' = vb + n2w j ==> i' = j) /\
    (!i' j. i' < 16 /\ j < 16 /\ va + n2w i' = vc + n2w j ==> i' = j) ==>
    ?lc ck. evaluate (vlanes_loop, s) =
              (NONE, s with <| locals := lc; clock := ck;
                               memory := lanes_mem s.memory s.memaddrs s.be va kind f nsh wn B C D i c |>) /\
            s.clock <= ck + 7 * c /\ ck <= s.clock /\
            (!v. v <> «i» ==> FLOOKUP lc v = FLOOKUP s.locals v)
Proof
  Induct_on `c`
  >- (rpt strip_tac >> gvs[] >> simp[vlanes_loop_def] >> simp[Once while_def] >> simp loop_ss >>
      simp[lanes_mem_def] >> qexistsl_tac [`s.locals`, `s.clock`] >> simp[panSemTheory.state_component_equality]) >>
  rpt gen_tac >> disch_then (fn th => let val (a, rest) = CONJ_PAIR th val (b, rest2) = CONJ_PAIR rest
                                       in assume_tac a >> assume_tac b >> strip_assume_tac rest2 end) >>
  `w2n (n2w wn : word64) = wn /\ 0 < wn` by (qpat_x_assum `wn = 1 \/ _` strip_assume_tac >> gvs[]) >>
  `i + wn <= 16 /\ i < 16 /\ 7 <= s.clock /\ 7 * c <= s.clock - 7` by gvs[MULT_CLAUSES] >>
  `n2w i <+ (16w : word64)` by simp[WORD_LO] >>
  assume_tac (Q.SPEC `va` (GEN_ALL self_alias)) >>
  simp[vlanes_loop_def] >> simp[Once while_def] >> simp loop_ss >> rewrite_tac[GSYM vlanes_loop_def] >>
  vld ``B : num -> word8`` ``i : num`` >> simp loop_ss >> vld ``C : num -> word8`` ``i : num`` >>
  simp lss >>
  Cases_on `kind = 0w` >> simp lss
  >- (vcall call_vint1 (simp loop_ss) >> simp lss >>
      vcall call_store_le_v (simp loop_ss >> rpt gen_tac >> disch_tac >> rewrite_tac[lane_addr] >>
        qpat_x_assum `!j. _ ==> mem_load_byte _ _ _ (va + n2w j) = _` (qspec_then `i + k` mp_tac) >> simp[]) >>
      simp lss >> qmatch_goalsub_abbrev_tac `evaluate (vlanes_loop, s1)` >>
      first_x_assum (qspecl_then [`s1`, `i + wn`] mp_tac) >>
      (impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE, flookup_res_var, word_add_n2w] >> rpt conj_tac
                    >- fs[MULT_CLAUSES]

                    >> keep_tac)) >>
      disch_then (qx_choosel_then [`lc'`, `ck'`] strip_assume_tac) >> qexistsl_tac [`lc'`, `ck'`] >> simp[Abbr`s1`] >>
      simp[lanes_mem_def, lane_res_def, panSemTheory.state_component_equality, flookup_res_var, FLOOKUP_UPDATE] >> gvs[] >> rw[]) >>
  `kind = 2w` by fs[] >> simp lss >> vld ``D : num -> word8`` ``i : num`` >> simp lss >>
  vcall call_vbit1 (simp loop_ss) >> simp lss >>
  vcall call_store_le_v (simp loop_ss >> rpt gen_tac >> disch_tac >> rewrite_tac[lane_addr] >>
    qpat_x_assum `!j. _ ==> mem_load_byte _ _ _ (va + n2w j) = _` (qspec_then `i + k` mp_tac) >> simp[]) >>
  simp lss >> qmatch_goalsub_abbrev_tac `evaluate (vlanes_loop, s1)` >>
  first_x_assum (qspecl_then [`s1`, `i + wn`] mp_tac) >>
  (impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE, flookup_res_var, word_add_n2w] >> rpt conj_tac
                    >- fs[MULT_CLAUSES]

                    >> keep_tac)) >>
  disch_then (qx_choosel_then [`lc'`, `ck'`] strip_assume_tac) >> qexistsl_tac [`lc'`, `ck'`] >> simp[Abbr`s1`] >>
  simp[lanes_mem_def, lane_res_def, panSemTheory.state_component_equality, flookup_res_var, FLOOKUP_UPDATE] >> gvs[] >> rw[]
QED

(* lanes, kinds 0 and 2: 16 DIV wn lanes from byte 0; at most 112 clock ticks. vb and vc may each be va. *)
Theorem vlanes_correct:
  core_in t.code /\ vec_in t.code /\ (wn = 1 \/ wn = 2 \/ wn = 4 \/ wn = 8) /\ (kind = 0w \/ kind = 2w) /\
  w2n nsh < 64 /\ 112 <= t.clock /\
  t.locals = FEMPTY |+ («kind», ValWord kind) |+ («va», ValWord va) |+ («vb», ValWord vb) |+ («vc», ValWord vc) |+
               («f», ValWord f) |+ («w», ValWord (n2w wn)) |+ («n», ValWord nsh) /\
  (!j. j < 16 ==> mem_load_byte t.memory t.memaddrs t.be (vb + n2w j) = SOME (B j)) /\
  (!j. j < 16 ==> mem_load_byte t.memory t.memaddrs t.be (vc + n2w j) = SOME (C j)) /\
  (!j. j < 16 ==> mem_load_byte t.memory t.memaddrs t.be (va + n2w j) = SOME (D j)) /\
  (!i' j. i' < 16 /\ j < 16 /\ va + n2w i' = vb + n2w j ==> i' = j) /\
  (!i' j. i' < 16 /\ j < 16 /\ va + n2w i' = vc + n2w j ==> i' = j) ==>
  ?ck. evaluate (vlanes_body, t) =
         (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; clock := ck;
            memory := lanes_mem t.memory t.memaddrs t.be va kind f nsh wn B C D 0 (16 DIV wn) |>) /\
       t.clock <= ck + 112 /\ ck <= t.clock
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `0 + 16 DIV wn * wn = 16 /\ 7 * (16 DIV wn) <= 112` by (qpat_x_assum `wn = 1 \/ _` strip_assume_tac >> gvs[]) >>
  rewrite_tac[vlanes_body_def, GSYM vlanes_loop_def] >> simp loop_ss >>
  qmatch_goalsub_abbrev_tac `evaluate (vlanes_loop, s1)` >>
  qspecl_then [`16 DIV wn`, `s1`, `0`] mp_tac vlanes_loop_correct >>
  (impl_tac >- (simp[Abbr`s1`, FLOOKUP_UPDATE] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[] >> gvs[])) >>
  disch_then (qx_choosel_then [`lc`, `ck`] strip_assume_tac) >> qexists_tac `ck` >> simp[] >> simp loop_ss >>
  qunabbrev_tac `s1` >> gvs[panSemTheory.state_component_equality]
QED

