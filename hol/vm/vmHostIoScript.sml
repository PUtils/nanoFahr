(* What the byte call, opcode 65, needs beyond vmHost: the bytes the host is given and the bytes it answers with, through the VM's three
   stores, its copy in, its zeroing of the answer buffer and its copy out, each over a length known only at run time. *)
Theory vmHostIo
Ancestors
  panSem panLang vmProg machine arith helpers calls funs hostFuns vmStep vmHost
Libs
  preamble wordsLib blastLib vmTacsLib vmOpsLib vmHostLib

(* ---- Words and addresses ---- *)

Theorem load_le_shift:
  !n f a b. load_le f (a + b) n = load_le (\i. f (a + i)) b n
Proof
  Induct >> rw[load_le_def] >> first_x_assum (qspecl_then [`f`, `a`, `b + 1`] mp_tac) >> simp[]
QED

Theorem read_bytes_genlist:
  !n a. read_bytes m a n = GENLIST (\j. m (a + j)) n
Proof
  Induct >> rw[read_bytes_def, GENLIST_CONS, combinTheory.o_DEF, ADD1] >> simp[]
QED

Theorem mlb_word:
  M' (byte_align u) = M (byte_align u) ==> mem_load_byte M' dm be u = mem_load_byte M dm be u
Proof
  rw[mem_load_byte_def]
QED

Theorem addr_const:
  (a:word64) + n2w d + n2w j = a + n2w (d + j)
Proof
  rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w]
QED

Theorem addr_split:
  (a:word64) + y + n2w j = a + n2w (w2n y + j)
Proof
  Cases_on `y` >> rewrite_tac[w2n_n2w, addr_const] >> simp[]
QED

Theorem add_swap:
  (a:word64) + n2w i + n2w d = a + n2w d + n2w i
Proof
  SRW_TAC [wordsLib.WORD_ARITH_ss] []
QED

Theorem w2n_add_small:
  w2n (x:word64) < 2 ** 32 /\ d < 2 ** 32 ==> w2n (n2w d + x) = d + w2n x /\ w2n (x + n2w d) = d + w2n x
Proof
  Cases_on `x` >> simp[word_add_n2w]
QED

(* ---- Byte arrays ---- *)

Theorem addr_suc1[local]:
  (a:word64) + 1w + n2w m = a + n2w (SUC m)
Proof
  rewrite_tac[addr_const] >> simp[ADD1]
QED

Theorem read_bytearray_append:
  !m a xs. read_bytearray (a:word64) m g = SOME xs /\ read_bytearray (a + n2w m) n g = SOME ys ==>
           read_bytearray a (m + n) g = SOME (xs ++ ys)
Proof
  Induct >- (rw[miscTheory.read_bytearray_def] >> fs[]) >>
  rpt strip_tac >> fs[miscTheory.read_bytearray_def, ADD_CLAUSES] >> Cases_on `g a` >> fs[] >>
  Cases_on `read_bytearray (a + 1w) m g` >> fs[] >> rveq >>
  first_x_assum (qspecl_then [`a + 1w`, `x'`] mp_tac) >> simp[addr_suc1]
QED

Theorem read_bytearray_cong:
  !n (a:word64). (!i. i < n ==> g (a + n2w i) = g' (a + n2w i)) ==> read_bytearray a n g = read_bytearray a n g'
Proof
  Induct >> rw[miscTheory.read_bytearray_def] >>
  `g a = g' a` by (first_x_assum (qspec_then `0` mp_tac) >> simp[]) >> simp[] >>
  `read_bytearray (a + 1w) n g = read_bytearray (a + 1w) n g'` suffices_by simp[] >>
  first_x_assum irule >> rw[] >> first_x_assum (qspec_then `i + 1` mp_tac) >> rewrite_tac[addr_const] >> simp[ADD1]
QED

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

(* ---- The scratch buffer and the answer buffer ---- *)

val stores3 = ``stores (stores (stores M dm be sb v1 0 8) dm be (sb + 8w) v2 0 8) dm be (sb + 16w) v3 0 8``;

(* The 24 header bytes after the three stores: the capability, r5 and the output limit. *)
Theorem head_bytes:
  (!j. j < 24 ==> mem_load_byte M dm be (sb + n2w j) <> NONE) ==>
  read_bytearray sb 24 (mem_load_byte ^stores3 dm be) = SOME (le8 v1 ++ le8 v2 ++ le8 v3)
Proof
  strip_tac >>
  qpat_assum `!j. j < 24 ==> _` (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC `0` th))) >>
  simp[rb_num, miscTheory.read_bytearray_def, stores_n, stores_def, load_st_byte, readable_st_byte, le8_def, addr_ne2,
       WORD_EQ_ADD_LCANCEL]
QED

(* A byte none of the three stores touches reads as it did. *)
Theorem stores3_mlb:
  (!j. j < 24 ==> byte_align (sb + n2w j) <> byte_align u) ==> mem_load_byte ^stores3 dm be u = mem_load_byte M dm be u
Proof
  strip_tac >> irule mlb_word >> DEP_REWRITE_TAC [stores_word] >> rw[addr_const] >> first_x_assum irule >> simp[]
QED

(* A word holding none of the scratch bytes is untouched by everything before the copy out. *)
Theorem chain_word:
  (!j. j < 24 + cap ==> byte_align (sb + n2w j) <> x) /\ (!j. j < 16 + cap ==> byte_align (ob + n2w j) <> x) /\
  n <= cap /\ l <= 16 + cap /\ LENGTH bs' = l ==>
  write_bytearray ob bs' (bytes_st (bytes_st ^stores3 dm be (sb + 24w) bs n) dm be ob (K 0w) l) dm be x = M x
Proof
  strip_tac >> DEP_REWRITE_TAC [write_bytearray_word] >> conj_tac >- (rw[] >> first_x_assum irule >> simp[]) >>
  DEP_REWRITE_TAC [bytes_st_word] >> conj_tac >- (conj_tac >> rw[addr_const] >> first_x_assum irule >> simp[]) >>
  DEP_REWRITE_TAC [stores_word] >> rw[addr_const] >> first_x_assum irule >> simp[]
QED

Theorem chain_readable:
  (mem_load_byte (write_bytearray ob bs' (bytes_st (bytes_st ^stores3 dm be (sb + 24w) bs n) dm be ob (K 0w) l) dm be) dm be u = NONE) <=>
  (mem_load_byte M dm be u = NONE)
Proof
  simp[write_bytearray_readable, bytes_st_readable]
QED

(* What the host is given: the header and the input bytes, and l zeros to answer in. *)
Theorem host_io_args:
  (!j. j < 24 + cap ==> mem_load_byte M dm be (sb + n2w j) <> NONE) /\ (!j. j < 16 + cap ==> mem_load_byte M dm be (ob + n2w j) <> NONE) /\
  (!j j'. j < 24 + cap /\ j' < 16 + cap ==> sb + n2w j <> ob + n2w j') /\ n <= cap /\ l <= 16 + cap /\ cap < 2 ** 32 ==>
  read_bytearray sb (24 + n) (mem_load_byte (bytes_st (bytes_st ^stores3 dm be (sb + 24w) bs n) dm be ob (K 0w) l) dm be) =
    SOME (le8 v1 ++ le8 v2 ++ le8 v3 ++ GENLIST bs n) /\
  read_bytearray ob l (mem_load_byte (bytes_st (bytes_st ^stores3 dm be (sb + 24w) bs n) dm be ob (K 0w) l) dm be) = SOME (REPLICATE l 0w)
Proof
  strip_tac >>
  `!i. i < 24 + n ==> mem_load_byte (bytes_st (bytes_st ^stores3 dm be (sb + 24w) bs n) dm be ob (K 0w) l) dm be (sb + n2w i) =
                     mem_load_byte (bytes_st ^stores3 dm be (sb + 24w) bs n) dm be (sb + n2w i)` by (
     rpt strip_tac >> irule bytes_st_other >> simp[bytes_st_readable] >> rw[] >> first_x_assum irule >> simp[]) >>
  conj_tac
  >- (rewrite_tac[APPEND_ASSOC] >> irule read_bytearray_append >> conj_tac
      >- (irule EQ_TRANS >> qexists_tac `read_bytearray sb 24 (mem_load_byte ^stores3 dm be)` >> conj_tac
          >- (irule read_bytearray_cong >> rw[] >>
              `mem_load_byte (bytes_st ^stores3 dm be (sb + 24w) bs n) dm be (sb + n2w i) = mem_load_byte ^stores3 dm be (sb + n2w i)`
                suffices_by simp[] >>
              irule bytes_st_other >> rw[addr_const] >>
              `j + 24 < 18446744073709551616` by (fs[] >> decide_tac) >> simp[]) >>
          irule head_bytes >> rw[] >> first_x_assum irule >> simp[]) >>
      irule read_bytearray_bytes >> rw[] >>
      once_rewrite_tac[add_swap] >> first_x_assum (qspec_then `24 + i` mp_tac) >> impl_tac >- simp[] >>
      rewrite_tac[GSYM addr_const] >> disch_then SUBST1_TAC >> irule bytes_st_inside >> rw[addr_const] >> fs[] >>
      first_x_assum irule >> simp[]) >>
  rewrite_tac[REPLICATE_GENLIST] >>
  irule read_bytearray_bytes >> rpt strip_tac >> irule bytes_st_inside >> simp[bytes_st_readable] >> fs[]
QED

(* The host's answer, read back from the answer buffer. *)
Theorem ans_bytes:
  LENGTH bs' = l /\ l <= 16 + cap /\ cap < 2 ** 32 /\
  (!j. j < 16 + cap ==> mem_load_byte M dm be (ob + n2w j) <> NONE) /\ i < l ==>
  mem_load_byte (write_bytearray ob bs' (bytes_st (bytes_st ^stores3 dm be (sb + 24w) bs n) dm be ob (K 0w) l) dm be) dm be (ob + n2w i) =
    SOME (EL i bs')
Proof
  strip_tac >> irule write_bytearray_inside >> rw[bytes_st_readable] >> fs[] >> first_x_assum irule >> decide_tac
QED

(* The copy out, and the memory bytes it leaves. *)
Theorem out_mem:
  (!j. j < msz ==> mem_load_byte M4 dm be (mb + n2w j) = SOME (sm j)) /\ w2n ya + len <= msz /\ msz < 2 ** 64 ==>
  !j. j < msz ==> mem_load_byte (bytes_st M4 dm be (mb + ya) out len) dm be (mb + n2w j) = SOME (write_bytes sm (w2n ya) (GENLIST out len) j)
Proof
  rpt strip_tac >> simp[write_bytes_def] >> rw[]
  >- (`w2n ya + (j - w2n ya) = j` by decide_tac >>
      `mb + n2w j = mb + ya + n2w (j - w2n ya)` by (rewrite_tac[addr_split] >> asm_rewrite_tac[]) >> pop_assum SUBST1_TAC >>
      irule bytes_st_inside >> rw[addr_split] >> fs[] >> first_x_assum (qspec_then `w2n ya + j'` mp_tac) >> simp[]) >>
  DEP_REWRITE_TAC [bytes_st_other] >> rw[addr_split] >> fs[] >>
  `j' + w2n ya < 18446744073709551616 /\ j < 18446744073709551616` by decide_tac >> simp[]
QED

(* ---- Calls whose length is a word ---- *)

Theorem locals_same[local]:
  ((t : ('a, 'b) panSem$state) with <| locals := t.locals; memory := m; clock := c |>) = (t with <| memory := m; clock := c |>)
Proof
  simp[panSemTheory.state_component_equality]
QED

Theorem call_copy_w:
  t.code = vm_code /\ t.clock <> 0 /\ w2n nw <= t.clock - 1 /\
  eval t e1 = SOME (ValWord dst) /\ eval t e2 = SOME (ValWord src) /\ eval t e3 = SOME (ValWord nw) /\
  (!j. j < w2n nw ==> mem_load_byte t.memory t.memaddrs t.be (dst + n2w j) <> NONE) /\
  (!j. j < w2n nw ==> mem_load_byte t.memory t.memaddrs t.be (src + n2w j) = SOME (bs j)) /\
  (!j j'. j < w2n nw /\ j' < w2n nw ==> src + n2w j <> dst + n2w j') ==>
  evaluate (DecCall rt One «copy» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w)
                       (t with <| clock := t.clock - 1 - w2n nw; memory := bytes_st t.memory t.memaddrs t.be dst bs (w2n nw) |>)))
Proof
  rpt strip_tac >>
  qspec_then `dec_clock t with locals := FEMPTY |+ («dst», ValWord dst) |+ («src», ValWord src) |+ («n», ValWord nw)`
    mp_tac (Q.GEN `t` (Q.INST [`n` |-> `w2n (nw:word64)`] copy_correct)) >>
  simp_tac (srw_ss()) [n2w_w2n] >> impl_tac >- (simp[dec_clock_def] >> mp_tac (Q.ISPEC `nw:word64` w2n_lt) >> simp[]) >> strip_tac >>
  simp[evaluate_def, OPT_MMAP_def, vmHostTheory.lookup_copy, FUPDATE_LIST_THM, fix_clock_def, shape_of_def] >>
  fs[dec_clock_def, locals_same]
QED

Theorem call_zero_w:
  t.code = vm_code /\ t.clock <> 0 /\ w2n nw <= t.clock - 1 /\
  eval t e1 = SOME (ValWord dst) /\ eval t e2 = SOME (ValWord nw) /\
  (!j. j < w2n nw ==> mem_load_byte t.memory t.memaddrs t.be (dst + n2w j) <> NONE) ==>
  evaluate (DecCall rt One «zero» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w)
                       (t with <| clock := t.clock - 1 - w2n nw; memory := bytes_st t.memory t.memaddrs t.be dst (K 0w) (w2n nw) |>)))
Proof
  rpt strip_tac >>
  qspec_then `dec_clock t with locals := FEMPTY |+ («dst», ValWord dst) |+ («n», ValWord nw)`
    mp_tac (Q.GEN `t` (Q.INST [`n` |-> `w2n (nw:word64)`] hostFunsTheory.zero_correct)) >>
  simp_tac (srw_ss()) [n2w_w2n] >> impl_tac >- (simp[dec_clock_def] >> mp_tac (Q.ISPEC `nw:word64` w2n_lt) >> simp[]) >> strip_tac >>
  simp[evaluate_def, OPT_MMAP_def, vmHostTheory.lookup_zero, FUPDATE_LIST_THM, fix_clock_def, shape_of_def] >>
  fs[dec_clock_def, locals_same]
QED

(* A byte none of the scratch bytes' words holds reads as it did before the call. *)
Theorem chain_mlb:
  (!j. j < 24 + cap ==> byte_align (sb + n2w j) <> byte_align u) /\ (!j. j < 16 + cap ==> byte_align (ob + n2w j) <> byte_align u) /\
  n <= cap /\ l <= 16 + cap /\ LENGTH bs' = l ==>
  mem_load_byte (write_bytearray ob bs' (bytes_st (bytes_st ^stores3 dm be (sb + 24w) bs n) dm be ob (K 0w) l) dm be) dm be u =
  mem_load_byte M dm be u
Proof
  strip_tac >> irule mlb_word >> irule chain_word >> simp[] >> qexists_tac `cap` >> simp[]
QED

(* ---- The byte call, from its first store to its return ---- *)

(* Everything opcode 65 does once its checks have passed is one piece of vm_step's body: the call that stores the capability, and
   what follows it. Its proof is over abstract locals and memory, so it is done once rather than in every case of the step. *)
val hostio_seg =
  let fun is_dc_named nm t = (let val (f, args) = strip_comb t
                              in fst (dest_const f) = "DecCall" andalso term_to_string (hd args) = nm end) handle _ => false
  in hd (find_terms (fn t => is_dc_named "«z1»" t andalso can (find_term (fn u => term_to_string u = "«hostio»")) t)
                    (rhs (concl vmProgTheory.vm_step_body_def))) end;
val hostio_seg_def = new_definition ("hostio_seg_def", mk_eq (mk_var ("hostio_seg", type_of hostio_seg), hostio_seg));

val apart_tm = ``\x:word64. (!j. j < 24 + cap ==> byte_align (sb + n2w j) <> x) /\ (!j. j < 16 + cap ==> byte_align (ob + n2w j) <> x) /\
                    (!j. j < msz ==> byte_align (mb + n2w j) <> x)``;

(* The tactics the proof uses: calls the evaluation has reached, by callee, with the lemma's loose variables given. *)
local
  fun reached_calls (asl, w) = let val fvs = free_varsl (w :: asl) in
    List.filter (fn tm => List.all (fn v => op_mem aconv v fvs) (free_vars tm)) (find_terms is_dc w) end
  fun call_th name lem sub (g as (asl, w)) =
    let val tm = hd (List.filter (fn tm => callee tm = name) (reached_calls g))
    in INST sub (inst_call asl mem_ss tm lem) end
in
fun do_call name lem sub side (g as (asl, w)) =
  (mp_tac (call_th name lem sub g) >> impl_tac >- side >>
   disch_then (fn th0 => REPEAT_TCL CHOOSE_THEN (fn th =>
     let val cs = CONJUNCTS th
     in map_every assume_tac (List.take (cs, length cs - 1)) >> once_rewrite_tac [last cs] end) th0)) g
end;
fun goal_var (asl, w) nm = hd (List.filter (fn v => fst (dest_var v) = nm) (free_varsl (w :: asl)));
(* Instantiate a theorem's free variables by name with terms from the goal, matching types first. *)
fun inst_named th prs =
  let fun var th nm = hd (List.filter (fn v => fst (dest_var v) = nm) (free_vars (concl th)))
      val tys = List.foldl (fn ((nm, tm), s) => match_type (type_of (Term.inst s (var th nm))) (type_of tm) @ s) [] prs
      val th1 = INST_TYPE tys th
  in INST (map (fn (nm, tm) => var th1 nm |-> tm) prs) th1 end;
fun find_const nm n w = hd (List.filter (fn t => length (snd (strip_comb t)) = n)
   (find_terms (fn t => (fst (dest_const (fst (strip_comb t))) = nm) handle _ => false) w));
fun abbrev_tac name pick (g as (asl, w)) = let val m = pick w in ABBREV_TAC (mk_eq (mk_var (name, type_of m), m)) g end;

val sbr = `!j. j < cap + 24 ==> mem_load_byte _ _ _ (sb + n2w j) <> NONE`;
val obr = `!j. j < cap + 16 ==> mem_load_byte _ _ _ (ob + n2w j) <> NONE`;
val apart_sm = `!j j'. j < cap + 24 /\ j' < msz ==> byte_align (sb + n2w j) <> byte_align (mb + n2w j')`;
val apart_om = `!j j'. j < cap + 16 /\ j' < msz ==> byte_align (ob + n2w j) <> byte_align (mb + n2w j')`;
val memr = `!j. j < msz ==> mem_load_byte _ _ _ (mb + n2w j) = SOME (sm j)`;
val bsv = mk_var ("bs", ``:num -> word8``);
val ansv = mk_var ("ans", ``:word8 list``);

(* The three stores of the header. *)
val store_side = simp (mem_ss @ run_ss) >> rw[] >> fs[] >> TRY (qpat_assum sbr irule >> fs[] >> NO_TAC);
val stores_tac =
  map_every (fn off => `!i. i < 8 ==> mem_load_byte t.memory t.memaddrs t.be (sb + n2w ^(numSyntax.term_of_int off) + n2w i) <> NONE` by
     (rpt strip_tac >> qpat_assum sbr (qspec_then `^(numSyntax.term_of_int off) + i` mp_tac) >>
      rewrite_tac[GSYM addr_const] >> simp[]) >>
     pop_assum (assume_tac o SIMP_RULE (srw_ss()) [])) [8, 16] >>
  `!i. i < 8 ==> mem_load_byte t.memory t.memaddrs t.be (sb + n2w i) <> NONE` by (rw[] >> qpat_assum sbr irule >> simp[]) >>
  do_call "«store_le»" call_store_le [] store_side >> simp run_ss >>
  do_call "«store_le»" call_store_le [] store_side >> simp run_ss >>
  do_call "«store_le»" call_store_le [] store_side >> simp run_ss;

(* The copy in: from the instance's memory, which the stores did not touch, to the scratch buffer after the header. *)
val in_dst_tac = rw[] >> once_rewrite_tac[add_swap] >> rewrite_tac[addr_const] >> qpat_assum sbr irule >> fs[];
val in_src_tac = rw[addr_split] >> DEP_REWRITE_TAC[stores3_mlb] >> conj_tac >- (rw[] >> qpat_assum apart_sm irule >> fs[]) >>
  qpat_assum memr irule >> fs[];
val in_apart_tac = rw[addr_split] >> once_rewrite_tac[add_swap] >> rewrite_tac[addr_const] >> strip_tac >>
  qpat_x_assum apart_sm (qspecl_then [`24 + j'`, `w2n (xa:word64) + j`] mp_tac) >> simp[];
val copy_in_tac =
  do_call "«copy»" call_copy_w [bsv |-> ``\j. sm (w2n (xa:word64) + j) : word8``]
    (simp (mem_ss @ run_ss) >> rpt conj_tac >- in_dst_tac >- in_src_tac >> in_apart_tac) >> simp run_ss;

(* The zeroing of the answer buffer, then the foreign call, given exactly the bytes host_io_args names. *)
val zero_tac =
  `w2n yl < 2 ** 32 /\ w2n xl < 2 ** 32` by fs[] >>
  `w2n (16w + yl) = 16 + w2n yl /\ w2n (yl + 16w) = 16 + w2n yl /\ w2n (24w + xl) = 24 + w2n xl /\ w2n (xl + 24w) = 24 + w2n xl` by
    simp[w2n_add_small] >>
  do_call "«zero»" call_zero_w [] (simp (mem_ss @ run_ss) >> rw[bytes_st_readable] >> qpat_assum obr irule >> fs[]) >> simp run_ss;
fun args_tac (g as (asl, w)) =
  let val gv = goal_var g
      val tv = gv "t"
      val th = inst_named host_io_args [("M", ``^tv.memory``), ("dm", ``^tv.memaddrs``), ("be", ``^tv.be``), ("v1", gv "imm"),
        ("v2", gv "x5"), ("v3", gv "yl"), ("bs", ``\j. ^(gv "sm") (j + w2n ^(gv "xa"))``), ("n", ``w2n ^(gv "xl")``),
        ("l", ``w2n ^(gv "yl") + 16``), ("sb", gv "sb"), ("ob", gv "ob"), ("cap", gv "cap")]
      val c24 = ISPECL [``24:num``, ``w2n ^(gv "xl")``] ADD_COMM
  in (mp_tac th >> impl_tac >- (rpt conj_tac >> fs[]) >> strip_tac >>
      qpat_x_assum `read_bytearray sb _ _ = _` (assume_tac o REWRITE_RULE [c24]) >> asm_rewrite_tac[] >> simp_tac (srw_ss()) []) g end;
fun ffi_tac (g as (asl, w)) =
  let val [_, _, conf, buf] = snd (strip_comb (find_const "call_FFI" 4 w))
      val th = inst_named host_ffi [("st", ``^(goal_var g "t").ffi``), ("nm", ``«hostio»``), ("conf", conf), ("buf", buf)]
  in (mp_tac th >> impl_tac >- simp[] >> disch_then (qx_choosel_then [`w1`, `ans`] strip_assume_tac) >> asm_rewrite_tac[] >>
      simp run_ss) g end;

(* The two words of the answer. *)
val ans_side = simp (mem_ss @ run_ss) >> rw[] >> irule ans_bytes >> rpt conj_tac >> fs[] >> qexists_tac `cap` >> fs[];
val ans_side2 = simp (mem_ss @ run_ss) >> rw[] >> once_rewrite_tac[add_swap] >> rewrite_tac[addr_const] >>
  qmatch_goalsub_rename_tac `n2w (8 + kk)` >> `8 + kk = kk + 8` by simp[] >> pop_assum SUBST1_TAC >>
  irule ans_bytes >> rpt conj_tac >> fs[] >> qexists_tac `cap` >> fs[];
val loads_tac =
  do_call "«load_le»" call_load_le [bsv |-> ``\i. EL i ^ansv``] ans_side >> simp run_ss >>
  do_call "«load_le»" call_load_le [bsv |-> ``\i. EL (8 + i) ^ansv``] ans_side2 >> simp run_ss >>
  `load_le (λi. EL i ans) 8 8 = load_le (λi. EL (i + 8) ans) 0 8` by
    (qspecl_then [`8`, `\i. EL i ans`, `8`, `0`] mp_tac load_le_shift >> simp[]);

(* The memory before the copy out, as the conclusion needs it. *)
val m4_frame = rpt strip_tac >> qunabbrev_tac `M4` >> irule chain_word >> fs[] >> qexists_tac `cap` >> fs[];
val m4_mem = qx_gen_tac `jj` >> strip_tac >> irule EQ_TRANS >> qexists_tac `mem_load_byte t.memory t.memaddrs t.be (mb + n2w jj)` >>
  conj_tac >- (qunabbrev_tac `M4` >> irule chain_mlb >> fs[] >> qexists_tac `cap` >> rw[] >>
               FIRST [qpat_assum apart_sm irule >> fs[] >> NO_TAC, qpat_assum apart_om irule >> fs[]]) >>
  qpat_assum memr irule >> fs[];

(* The host answered with more bytes than the limit: status 9, and nothing else written. *)
val trap_tac =
  abbrev_tac "M4" (find_const "write_bytearray" 5) >> simp (mem_ss @ run_ss) >>
  CONV_TAC SWAP_EXISTS_CONV >> qexists_tac `M4` >> fs[WORD_LO] >> simp[panSemTheory.state_component_equality] >>
  rpt conj_tac >- m4_frame >- (qunabbrev_tac `M4` >> simp[chain_readable]) >> m4_mem;

(* Otherwise: the copy out, r0 and r1, and the jump. *)
val out_dst = rw[addr_split] >> qunabbrev_tac `M4` >> simp[chain_readable] >> `w2n ya + j < msz` by decide_tac >>
  qpat_x_assum memr (qspec_then `w2n ya + j` mp_tac) >> simp[];
val out_src = rw[] >> once_rewrite_tac[add_swap] >> rewrite_tac[addr_const] >> qmatch_goalsub_rename_tac `n2w (16 + kk)` >>
  `16 + kk = kk + 16` by simp[] >> pop_assum SUBST1_TAC >> qunabbrev_tac `M4` >> irule ans_bytes >> rpt conj_tac >> fs[] >>
  qexists_tac `cap` >> fs[];
val out_apart = rw[] >> once_rewrite_tac[add_swap] >> rewrite_tac[addr_const] >> rewrite_tac[addr_split] >> strip_tac >>
  qpat_x_assum apart_om (qspecl_then [`16 + j`, `w2n ya + j'`] mp_tac) >> simp[];
fun pick_m5 w = hd (List.filter (fn t => (case snd (strip_comb t) of (_ :: _ :: _ :: a :: _) => term_to_string a = "mb + ya" | _ => false))
                                (find_terms (fn t => (fst (dest_const (fst (strip_comb t))) = "bytes_st" andalso
                                                      length (snd (strip_comb t)) = 6) handle _ => false) w));
val ok_tac =
  abbrev_tac "M4" (find_const "write_bytearray" 5) >> fs[WORD_LO] >>
  do_call "«copy»" call_copy_w [bsv |-> ``\j. EL (j + 16) ^ansv``]
    (simp (mem_ss @ run_ss) >> rpt conj_tac >- out_dst >- out_src >> out_apart) >> simp run_ss >>
  abbrev_tac "M5c" pick_m5 >>
  `!x. (!j. j < cap + 24 ==> byte_align (sb + n2w j) <> x) /\ (!j. j < cap + 16 ==> byte_align (ob + n2w j) <> x) /\
       (!j. j < msz ==> byte_align (mb + n2w j) <> x) ==> M5c x = t.memory x` by (
     rpt strip_tac >> qunabbrev_tac `M5c` >> DEP_REWRITE_TAC[bytes_st_word] >> conj_tac
     >- (rw[addr_split] >> first_x_assum irule >> fs[]) >>
     qunabbrev_tac `M4` >> irule chain_word >> fs[] >> qexists_tac `cap` >> fs[]) >>
  `M5c (k + 32w) = Word r /\ M5c (k + 64w) = Word clen` by (
     conj_tac >> qpat_x_assum `!x. _ ==> M5c x = _` (fn th => assume_tac th >> DEP_REWRITE_TAC [th]) >> fs[]) >>
  simp (mem_ss @ run_ss) >>
  do_call "«goto»" call_goto [] (simp (mem_ss @ run_ss)) >> simp (mem_ss @ run_ss) >>
  CONV_TAC SWAP_EXISTS_CONV >> qexists_tac `M5c` >> simp[panSemTheory.state_component_equality] >> rpt conj_tac
  >- (qunabbrev_tac `M5c` >> qunabbrev_tac `M4` >> simp[bytes_st_readable, chain_readable]) >>
  rpt strip_tac >> qunabbrev_tac `M5c` >> irule out_mem >> qexists_tac `msz` >> fs[] >> m4_mem;

val hostio_seg_correct = store_thm ("hostio_seg_correct", ``
  t.code = vm_code /\
  FLOOKUP t.locals «k» = SOME (ValWord k) /\ FLOOKUP t.locals «pc» = SOME (ValWord pc) /\ FLOOKUP t.locals «imm» = SOME (ValWord imm) /\
  FLOOKUP t.locals «xa» = SOME (ValWord xa) /\ FLOOKUP t.locals «xl» = SOME (ValWord xl) /\
  FLOOKUP t.locals «ya» = SOME (ValWord ya) /\ FLOOKUP t.locals «yl» = SOME (ValWord yl) /\
  FLOOKUP t.locals «x5» = SOME (ValWord x5) /\ FLOOKUP t.locals «sb» = SOME (ValWord sb) /\
  FLOOKUP t.locals «ob» = SOME (ValWord ob) /\ FLOOKUP t.locals «m» = SOME (ValWord mb) /\
  FLOOKUP t.locals «z1» = NONE /\ FLOOKUP t.locals «z2» = NONE /\ FLOOKUP t.locals «z3» = NONE /\ FLOOKUP t.locals «z4» = NONE /\
  FLOOKUP t.locals «z5» = NONE /\ FLOOKUP t.locals «z6» = NONE /\ FLOOKUP t.locals «ret» = NONE /\ FLOOKUP t.locals «len» = NONE /\
  FLOOKUP t.locals «r» = NONE /\ FLOOKUP t.locals «z» = NONE /\
  host_ok t.ffi.oracle /\
  w2n xa + w2n xl <= msz /\ w2n ya + w2n yl <= msz /\ w2n xl <= cap /\ w2n yl <= cap /\ cap < 2 ** 32 /\ msz < 2 ** 64 /\
  25 + 3 * cap <= t.clock /\
  (!j. j < 24 + cap ==> mem_load_byte t.memory t.memaddrs t.be (sb + n2w j) <> NONE) /\
  (!j. j < 16 + cap ==> mem_load_byte t.memory t.memaddrs t.be (ob + n2w j) <> NONE) /\
  (!j. j < msz ==> mem_load_byte t.memory t.memaddrs t.be (mb + n2w j) = SOME (sm j)) /\
  (!j j'. j < 24 + cap /\ j' < 16 + cap ==> sb + n2w j <> ob + n2w j') /\
  (!j j'. j < 24 + cap /\ j' < msz ==> byte_align (sb + n2w j) <> byte_align (mb + n2w j')) /\
  (!j j'. j < 16 + cap /\ j' < msz ==> byte_align (ob + n2w j) <> byte_align (mb + n2w j')) /\
  EVERY (\x. x IN t.memaddrs /\ ^apart_tm x) [k; k + 16w; k + 32w; k + 64w; r; r + 8w] /\
  t.memory (k + 32w) = Word r /\ t.memory (k + 64w) = Word clen /\ r <> k + 64w /\ r + 8w <> k + 64w ==>
  ?ck M5 st' bs'.
    call_FFI t.ffi (ExtCall «hostio») (le8 imm ++ le8 x5 ++ le8 yl ++ GENLIST (\j. sm (w2n xa + j)) (w2n xl))
      (REPLICATE (16 + w2n yl) 0w) = FFI_return st' bs' /\ LENGTH bs' = 16 + w2n yl /\
    evaluate (hostio_seg, t) =
      (SOME (Return (ValWord 0w)),
       t with <| locals := FEMPTY; clock := ck; ffi := st';
                 memory := if w2n yl < w2n (load_le (\i. EL i bs') 8 8) then (k + 16w =+ Word 9w) M5
                           else goto_mem k (pc + 1w) clen ((r + 8w =+ Word (load_le (\i. EL i bs') 8 8))
                                                            ((r =+ Word (load_le (\i. EL i bs') 0 8)) M5)) |>) /\
    t.clock <= ck + 25 + 3 * cap /\ ck <= t.clock /\
    (!x. ^apart_tm x ==> M5 x = t.memory x) /\
    (!u. mem_load_byte M5 t.memaddrs t.be u = NONE <=> mem_load_byte t.memory t.memaddrs t.be u = NONE) /\
    (!j. j < msz ==> mem_load_byte M5 t.memaddrs t.be (mb + n2w j) =
           SOME (if w2n yl < w2n (load_le (\i. EL i bs') 8 8) then sm j
                 else write_bytes sm (w2n ya) (GENLIST (\i. EL (16 + i) bs') (w2n (load_le (\i. EL i bs') 8 8))) j))``,
  rpt strip_tac >> fs[] >> simp[hostio_seg_def] >> simp run_ss >>
  stores_tac >> copy_in_tac >> zero_tac >> args_tac >> ffi_tac >> loads_tac >>
  Cases_on `yl <+ load_le (λi. EL (i + 8) ans) 0 8` >> asm_rewrite_tac[] >> simp run_ss
  >- trap_tac >> ok_tac);

(* ---- From rep and layout to what hostio_seg_correct assumes ---- *)

(* A word one of registers 0 and 1 cannot share: every fact about the sixteen register words, at 0 and 1. *)
val reg01_tac = rw[] >> res_tac >> rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  rpt (qpat_x_assum `!i. i < 16 ==> _` (fn th => assume_tac (SIMP_RULE (srw_ss()) [WORD_MUL_LSL] (Q.SPEC `0` th)) >>
                                                 assume_tac (SIMP_RULE (srw_ss()) [WORD_MUL_LSL] (Q.SPEC `1` th)))) >> fs[WORD_MUL_LSL];

val apart_pre = ``\x:word64. (!j. j < 24 + p.io_cap ==> byte_align (h.sb + n2w j) <> x) /\
                    (!j. j < 16 + p.io_cap ==> byte_align (h.ob + n2w j) <> x) /\ (!j. j < p.mem_size ==> byte_align (m + n2w j) <> x)``;

(* The memory the byte call starts from is rep's, after the fuel store. *)
val hostio_pre = store_thm ("hostio_pre", ``rep k r m c h M dm be p s /\ layout k r m c h dm p ==>
  (!j. j < 24 + p.io_cap ==> mem_load_byte ((k + 8w =+ Word fv) M) dm be (h.sb + n2w j) <> NONE) /\
  (!j. j < 16 + p.io_cap ==> mem_load_byte ((k + 8w =+ Word fv) M) dm be (h.ob + n2w j) <> NONE) /\
  (!j. j < p.mem_size ==> mem_load_byte ((k + 8w =+ Word fv) M) dm be (m + n2w j) = SOME (s.mem j)) /\
  (!j j'. j < 24 + p.io_cap /\ j' < 16 + p.io_cap ==> h.sb + n2w j <> h.ob + n2w j') /\
  (!j j'. j < 24 + p.io_cap /\ j' < p.mem_size ==> byte_align (h.sb + n2w j) <> byte_align (m + n2w j')) /\
  (!j j'. j < 16 + p.io_cap /\ j' < p.mem_size ==> byte_align (h.ob + n2w j) <> byte_align (m + n2w j')) /\
  EVERY (\x. x IN dm /\ ^apart_pre x) [k; k + 16w; k + 32w; k + 64w; r; r + 8w] /\
  (k + 8w =+ Word fv) M (k + 32w) = Word r /\ (k + 8w =+ Word fv) M (k + 64w) = Word (n2w p.code_len) /\
  r <> k + 64w /\ r + 8w <> k + 64w /\ p.io_cap < 2 ** 32 /\ p.mem_size < 2 ** 64``,
  strip_tac >> drule_then assume_tac sb_ob_apart >> qpat_x_assum `layout _ _ _ _ _ _ _` (fn th => assume_tac th >> mp_tac th) >>
  rewrite_tac[layout_def, scratch_apart_def, ctrl_def] >> strip_tac >> fs[rep_def] >>
  simp[combinTheory.APPLY_UPDATE_THM, addr_ne, mlb_upd] >> rpt conj_tac >> reg01_tac);

Theorem fetch_hostio:
  p.code_byte (8 * pc) = 65w /\ p.code_byte (8 * pc + 1) = 0w /\ p.code_byte (8 * pc + 2) = 0w /\ p.code_byte (8 * pc + 3) = 0w ==>
  fetch p pc = SOME (HostIo (w2n (imm_of_bytes (p.code_byte (8 * pc + 4)) (p.code_byte (8 * pc + 5)) (p.code_byte (8 * pc + 6))
                                                (p.code_byte (8 * pc + 7)))))
Proof
  strip_tac >> `!k. pc * 8 + k = 8 * pc + k` by simp[] >> simp[fetch_def, LET_THM, module_on_def, decode_def, is_reg_def]
QED

(* The machine's step for a byte call, each refusal before the host runs. *)
Theorem hostio_step:
  s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\ fetch p s.pc = SOME (HostIo cap) ==>
  step fo host p s w =
    if ~p.granted cap then (s with <| fuel := s.fuel - 1; stat := Trapped BadCap |>, w)
    else if ~(w2n (s.regs 1) + w2n (s.regs 2) <= p.mem_size /\ w2n (s.regs 3) + w2n (s.regs 4) <= p.mem_size) then
      (s with <| fuel := s.fuel - 1; stat := Trapped MemFault |>, w)
    else if ~(w2n (s.regs 2) <= p.io_cap /\ w2n (s.regs 4) <= p.io_cap) then (s with <| fuel := s.fuel - 1; stat := Trapped IoTooLarge |>, w)
    else
      let ((ret, out), w') = host.h_bytes cap (s.regs 5) (read_bytes s.mem (w2n (s.regs 1)) (w2n (s.regs 2))) (w2n (s.regs 4)) w in
      if w2n (s.regs 4) < LENGTH out then (s with <| fuel := s.fuel - 1; stat := Trapped HostFault |>, w')
      else (goto p (set_reg (set_reg s.regs 0 ret) 1 (n2w (LENGTH out))) (write_bytes s.mem (w2n (s.regs 3)) out)
                 (s with fuel := s.fuel - 1) (s.pc + 1), w')
Proof
  rw[step_def, step_cost_1, exec_def, in_bounds_def] >> fs[] >> pairarg_tac >> fs[] >> rw[] >> fs[]
QED

Theorem reg1_eq:
  i < 16 ==> ((r:word64) + (n2w i << 3) = r + 8w <=> i = 1) /\ (r + 8w = r + (n2w i << 3) <=> i = 1)
Proof
  strip_tac >> simp[WORD_MUL_LSL, word_mul_n2w, WORD_EQ_ADD_LCANCEL] >> `8 * i < 18446744073709551616` by decide_tac >> simp[]
QED
