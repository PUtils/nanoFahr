(* chan.pnk's copy loops, each as a lemma about its While: the words a call brings read into cells (upload, staging, a dispatch's
   bounds), a buffer's words written out as bytes (download), the handles a dispatch names checked and their table entries copied, and
   cells copied (present). Create's zeros are gpuSwp's fill_loop. put_cells is what a run of cell stores leaves. *)
Theory chanLoops
Ancestors
  panSem panLang panProps gpuChannel gpuSys chanProg chanBytes
Libs
  preamble wordsLib gpuTacsLib chanTacsLib

val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flatten_def];

fun has_c c tm = can (find_term (fn x => same_const x c)) tm;
(* The hypothesis giving an expression's value for each pass, and the induction hypothesis: picked by shape, since a pattern cannot
   reach under their binders. *)
fun eval_hyp ttac = first_assum (fn th => if is_forall (concl th) andalso has_c ``panSem$eval`` (concl th) andalso
                                             not (has_c ``panSem$evaluate`` (concl th)) then ttac th else NO_TAC);
fun ih_x ttac = first_x_assum (fn th => if is_forall (concl th) andalso has_c ``panSem$evaluate`` (concl th) then ttac th else NO_TAC);

Theorem shl3[local]:
  (n2w p << 3) = (n2w (8 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

Theorem mlb_upd:
  byte_align u <> a ==> mem_load_byte ((a =+ w) M) dm be u = mem_load_byte M dm be u
Proof
  rw[mem_load_byte_def, combinTheory.APPLY_UPDATE_THM]
QED

(* ---- Cells ---- *)

(* The words vs stored in the cells from b, starting at cell j. *)
Definition put_cells_def:
  put_cells (b : word64) (j : num) ([] : word64 list) (M : word64 -> 64 word_lab) = M /\
  put_cells b j (v :: vs) M = put_cells b (j + 1) vs ((b + n2w (8 * j) =+ Word v) M)
End

Theorem put_cells_other:
  !vs j M x. (!c. j <= c /\ c < j + LENGTH vs ==> x <> b + n2w (8 * c)) ==> put_cells b j vs M x = M x
Proof
  Induct >> rw[put_cells_def, combinTheory.APPLY_UPDATE_THM] >>
  `x <> b + n2w (8 * j)` by (first_x_assum (qspec_then `j` mp_tac) >> simp[]) >> simp[] >>
  first_x_assum irule >> rw[] >> first_x_assum irule >> simp[]
QED

Theorem cell_ne:
  c < c' /\ 8 * c' < dimword (:64) ==> (b : word64) + n2w (8 * c) <> b + n2w (8 * c')
Proof
  rw[addressTheory.WORD_EQ_ADD_CANCEL] >> fs[dimword_64]
QED

Theorem put_cells_at:
  !vs j c M. c < LENGTH vs /\ 8 * (j + LENGTH vs) <= dimword (:64) ==>
    put_cells b j vs M (b + n2w (8 * (j + c))) = Word (EL c vs)
Proof
  Induct >> rw[put_cells_def] >> Cases_on `c`
  >- (simp[] >> DEP_REWRITE_TAC[put_cells_other] >> simp[combinTheory.APPLY_UPDATE_THM] >>
      rw[] >> irule cell_ne >> fs[])
  >- (first_x_assum (qspecl_then [`j + 1`, `n`] mp_tac) >> simp[ADD1])
QED

(* ---- Words read into cells ---- *)

(* Pass c reads the word at A c, which holds f's bytes from Q c, and stores it in cell c from d. Upload, the staging and a dispatch's
   bounds are this loop, with A c their own address. *)
Theorem rd_loop:
  !k j (t : (64,'ffi) panSem$state).
    FLOOKUP t.locals iv = SOME (ValWord (n2w j)) /\ FLOOKUP t.locals nv = SOME (ValWord (n2w (j + k))) /\
    FLOOKUP t.locals dv = SOME (ValWord d) /\ FLOOKUP t.locals wv = NONE /\
    iv <> nv /\ iv <> dv /\ wv <> iv /\ wv <> nv /\ wv <> dv /\ j + k < dimword (:64) /\ chan_in t.code /\
    (!c (s : (64,'ffi) panSem$state). j <= c /\ c < j + k /\ s.locals = t.locals |+ (iv, ValWord (n2w c)) ==>
       eval s ae = SOME (ValWord (A c))) /\
    (!c q. j <= c /\ c < j + k /\ q < 4 ==> mem_load_byte t.memory t.memaddrs t.be (A c + n2w q) = SOME (f (Q c + q))) /\
    (!c c' q. j <= c /\ c < j + k /\ j <= c' /\ c' < j + k /\ q < 4 ==> byte_align (A c + n2w q) <> d + n2w (8 * c')) /\
    (!c. j <= c /\ c < j + k ==> d + n2w (8 * c) IN t.memaddrs) /\ 2 * k <= t.clock ==>
    evaluate (While (Cmp Lower (Var Local iv) (Var Local nv))
       (Seq (Annot «location» l1) (DecCall wv One «rdw» [ae]
          (Seq (Seq (Annot «location» l2) (Store (Op Add [Var Local dv; Shift Lsl (Var Local iv) (Const (3w : word64))]) (Var Local wv)))
               (Seq (Annot «location» l3) (Assign Local iv (Op Add [Var Local iv; Const 1w])))))), t) =
    (NONE, t with <|locals := t.locals |+ (iv, ValWord (n2w (j + k))); clock := t.clock - 2 * k;
                    memory := put_cells d j (GENLIST (\c. w2w (get_word f (Q (j + c)))) k) t.memory|>)
Proof
  Induct >> rpt strip_tac
  >- (simp[Once evaluate_def] >> fs pss >> simp[state_component_equality, put_cells_def] >> fs[FLOOKUP_DEF] >>
      metis_tac[FUPDATE_ELIM]) >>
  `n2w j <+ (n2w (j + SUC k) : word64)` by (`j < dimword (:64)` by fs[] >> fs[word_lo_n2w]) >>
  `t.clock <> 0` by decide_tac >>
  `t.locals |+ (iv, ValWord (n2w j)) = t.locals` by (fs[FLOOKUP_DEF] >> metis_tac[FUPDATE_ELIM]) >>
  `eval t ae = SOME (ValWord (A j))` by (eval_hyp (fn th => mp_tac (Q.SPECL [`j`, `t`] th)) >> simp[]) >>
  `d + n2w (8 * j) IN t.memaddrs` by (qpat_x_assum `!c. _ ==> _ IN _` (qspec_then `j` mp_tac) >> simp[]) >>
  simp[Once evaluate_def] >> fs (pss @ [dec_clock_def]) >>
  qmatch_goalsub_abbrev_tac `evaluate (DecCall wv One «rdw» [ae] p1, _)` >>
  qspecl_then [`t with clock := t.clock - 1`, `ae`, `A j`, `f`, `Q j`, `wv`, `p1`] mp_tac
    (Q.GENL [`t`, `e`, `x`, `f`, `q`, `rt`, `p1`] call_rdw) >>
  impl_tac >- simp[panPropsTheory.eval_upd_clock_eq] >>
  disch_then SUBST1_TAC >>
  simp (pss @ [Abbr `p1`, set_var_def, FLOOKUP_UPDATE, mem_stores_def, mem_store_def, shl3, word_mul_n2w, word_add_n2w]) >>
  `t.locals \\ wv = t.locals` by (irule DOMSUB_NOT_IN_DOM >> fs[FLOOKUP_DEF]) >> pop_assum SUBST1_TAC >>
  qmatch_goalsub_abbrev_tac `evaluate (_, t2)` >> ih_x (qspecl_then [`j + 1`, `t2`] mp_tac) >>
  impl_tac >- (simp[Abbr `t2`, FLOOKUP_UPDATE] >> fs[ADD1] >> rpt strip_tac >> DEP_REWRITE_TAC[mlb_upd] >> simp[]) >>
  simp[Abbr `t2`, ADD1, put_cells_def, state_component_equality, GENLIST_CONS, FUPDATE_EQ, combinTheory.o_DEF] >>
  strip_tac >> AP_THM_TAC >> AP_TERM_TAC >> simp[GENLIST_FUN_EQ]
QED

(* ---- Words written out as bytes ---- *)

fun asm_with ss ttac = first_assum (fn th => let val s = term_to_string (concl th)
                                             in if List.all (fn x => String.isSubstring x s) ss then ttac th else NO_TAC end);

Theorem shl2[local]:
  (n2w p << 2) = (n2w (4 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

Theorem add_assoc_n2w[local]:
  (y : word64) + n2w a + n2w b = y + n2w (a + b)
Proof
  rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w]
QED

(* Download: pass c writes cell c from s, holding V c, as the four bytes from y + 4 c. Every other byte reads as before, and every word
   other than those the bytes are in is as before. *)
Theorem wr_loop:
  !k j (t : (64,'ffi) panSem$state).
    FLOOKUP t.locals iv = SOME (ValWord (n2w j)) /\ FLOOKUP t.locals nv = SOME (ValWord (n2w (j + k))) /\
    FLOOKUP t.locals yv = SOME (ValWord y) /\ FLOOKUP t.locals sv = SOME (ValWord s) /\ FLOOKUP t.locals zv = NONE /\
    iv <> nv /\ iv <> yv /\ iv <> sv /\ zv <> iv /\ zv <> nv /\ zv <> yv /\ zv <> sv /\ 4 * (j + k) < dimword (:64) /\
    chan_in t.code /\
    (!c. j <= c /\ c < j + k ==> s + n2w (8 * c) IN t.memaddrs /\ t.memory (s + n2w (8 * c)) = Word (V c)) /\
    (!c q. j <= c /\ c < j + k /\ q < 4 ==> byte_align (y + n2w (4 * c + q)) IN t.memaddrs /\
                                            ?w. t.memory (byte_align (y + n2w (4 * c + q))) = Word w) /\
    (!c c' q. j <= c /\ c < j + k /\ j <= c' /\ c' < j + k /\ q < 4 ==> byte_align (y + n2w (4 * c + q)) <> s + n2w (8 * c')) /\
    2 * k <= t.clock ==>
    ?M'. evaluate (While (Cmp Lower (Var Local iv) (Var Local nv))
           (Seq (Annot «location» l1) (DecCall zv One «wrw»
              [Op Add [Var Local yv; Shift Lsl (Var Local iv) (Const (2w : word64))];
               Load One (Op Add [Var Local sv; Shift Lsl (Var Local iv) (Const 3w)])]
              (Seq (Annot «location» l2) (Assign Local iv (Op Add [Var Local iv; Const 1w]))))), t) =
         (NONE, t with <|locals := t.locals |+ (iv, ValWord (n2w (j + k))); clock := t.clock - 2 * k; memory := M'|>) /\
         (!c q. j <= c /\ c < j + k /\ q < 4 ==>
                mem_load_byte M' t.memaddrs t.be (y + n2w (4 * c + q)) = SOME (byte (w2w (V c)) q)) /\
         (!x. (!c q. j <= c /\ c < j + k /\ q < 4 ==> x <> y + n2w (4 * c + q)) ==>
              mem_load_byte M' t.memaddrs t.be x = mem_load_byte t.memory t.memaddrs t.be x) /\
         (!a. (!c q. j <= c /\ c < j + k /\ q < 4 ==> a <> byte_align (y + n2w (4 * c + q))) ==> M' a = t.memory a)
Proof
  Induct >> rpt strip_tac
  >- (qexists_tac `t.memory` >> simp[Once evaluate_def] >> fs pss >> simp[state_component_equality] >> fs[FLOOKUP_DEF] >>
      metis_tac[FUPDATE_ELIM]) >>
  `n2w j <+ (n2w (j + SUC k) : word64)` by (`j + SUC k < dimword (:64)` by fs[] >> fs[word_lo_n2w]) >>
  `t.clock <> 0` by decide_tac >>
  `t.locals |+ (iv, ValWord (n2w j)) = t.locals` by (fs[FLOOKUP_DEF] >> metis_tac[FUPDATE_ELIM]) >>
  `s + n2w (8 * j) IN t.memaddrs /\ t.memory (s + n2w (8 * j)) = Word (V j)` by
    (qpat_x_assum `!c. _ ==> _ IN _ /\ _` (qspec_then `j` mp_tac) >> simp[]) >>
  `words_at t.memory t.memaddrs (y + n2w (4 * j)) 4` by
    (rewrite_tac[words_at_def, add_assoc_n2w] >> rpt strip_tac >>
     qpat_x_assum `!c q. _ ==> byte_align _ IN _ /\ _` (qspecl_then [`j`, `i`] mp_tac) >> simp[]) >>
  simp[Once evaluate_def] >> fs (pss @ [dec_clock_def]) >>
  qmatch_goalsub_abbrev_tac `evaluate (DecCall zv One «wrw» [e1; e2] p1, _)` >>
  qspecl_then [`t with clock := t.clock - 1`, `e1`, `y + n2w (4 * j)`, `e2`, `V j`, `zv`, `p1`] mp_tac
    (Q.GENL [`t`, `e1`, `x`, `e2`, `v`, `rt`, `p1`] call_wrw) >>
  impl_tac >- simp(pss @ [Abbr `e1`, Abbr `e2`, shl2, shl3, mem_load_def]) >>
  simp_tac std_ss [add_assoc_n2w] >> disch_then (qx_choose_then `M1` strip_assume_tac) >>
  qpat_x_assum `evaluate _ = _` SUBST1_TAC >>
  simp (pss @ [Abbr `p1`, set_var_def, FLOOKUP_UPDATE, word_add_n2w]) >>
  `t.locals \\ zv = t.locals` by (irule DOMSUB_NOT_IN_DOM >> fs[FLOOKUP_DEF]) >> pop_assum SUBST1_TAC >>
  qmatch_goalsub_abbrev_tac `evaluate (_, t2)` >> ih_x (qspecl_then [`j + 1`, `t2`] mp_tac) >>
  impl_tac >- (simp[Abbr `t2`, FLOOKUP_UPDATE] >> fs[ADD1] >> rpt strip_tac >>
    Cases_on `?i. i < 4 /\ byte_align (y + n2w (4 * c + q)) = byte_align (y + n2w (i + 4 * j))`
    >- (fs[] >> qpat_x_assum `words_at M1 _ _ _` mp_tac >> rewrite_tac[words_at_def, add_assoc_n2w] >>
        disch_then (qspec_then `i` mp_tac) >> simp[])
    >- (`M1 (byte_align (y + n2w (4 * c + q))) = t.memory (byte_align (y + n2w (4 * c + q)))` by
          (qpat_x_assum `!y'. (!i. _ ==> y' <> byte_align _) ==> _` irule >> metis_tac[]) >>
        simp[] >> qpat_x_assum `!c q. _ ==> byte_align _ IN _ /\ _` (qspecl_then [`c`, `q`] mp_tac) >> simp[])) >>
  disch_then (qx_choose_then `M2` strip_assume_tac) >> qexists_tac `M2` >> fs[Abbr `t2`, ADD1] >> rpt conj_tac
  >- simp[state_component_equality]
  >- (rpt strip_tac >> Cases_on `c = j`
      >- (rveq >> asm_with ["mem_load_byte M2", "mem_load_byte M1", "∀x"] (qspec_then `y + n2w (4 * c + q)` mp_tac) >>
          impl_tac
          >- (rpt strip_tac >> `4 * c + q < dimword (:64) /\ 4 * c' + q' < dimword (:64)` by fs[dimword_64] >>
              qpat_x_assum `y + _ = y + _` mp_tac >> simp_tac std_ss [addressTheory.WORD_EQ_ADD_CANCEL, n2w_11] >>
              fs[LESS_MOD, dimword_64]) >>
          disch_then SUBST1_TAC >> `4 * c + q = q + 4 * c` by decide_tac >> pop_assum SUBST1_TAC >>
          asm_with ["mem_load_byte M1", "byte (w2w (V c))"] (qspec_then `q` mp_tac) >> simp[]) >>
      first_x_assum irule >> simp[])
  >- (rpt strip_tac >>
      `mem_load_byte M2 t.memaddrs t.be x = mem_load_byte M1 t.memaddrs t.be x` by
        (asm_with ["mem_load_byte M2", "mem_load_byte M1", "∀x"] irule >> rpt strip_tac >>
         first_x_assum (qspecl_then [`c`, `q`] mp_tac) >> simp[]) >>
      `mem_load_byte M1 t.memaddrs t.be x = mem_load_byte t.memory t.memaddrs t.be x` by
        (asm_with ["mem_load_byte M1", "mem_load_byte t.memory", "∀y'"] irule >> rpt strip_tac >>
         first_x_assum (qspecl_then [`j`, `i`] mp_tac) >> simp[] >> simp[Once ADD_COMM]) >>
      simp[])
  >- (rpt strip_tac >>
      `M2 a = M1 a` by (asm_with ["M2 a = M1 a"] irule >> rpt strip_tac >> first_x_assum (qspecl_then [`c`, `q`] mp_tac) >> simp[]) >>
      `M1 a = t.memory a` by
        (asm_with ["M1 y' = t.memory y'"] irule >> rpt strip_tac >> first_x_assum (qspecl_then [`j`, `i`] mp_tac) >> simp[] >>
         simp[Once ADD_COMM]) >>
      simp[])
QED

(* ---- A dispatch's handles ---- *)

Theorem range_step[local]:
  P j ==> ((!c. j <= c /\ c < j + SUC k ==> P c) <=> (!c. j + 1 <= c /\ c < j + 1 + k ==> P c))
Proof
  rw[EQ_IMP_THM] >> Cases_on `c = j` >> fs[]
QED

(* Pass c reads handle c from A c; the first that is not below nb is refused NoBuffer. *)
Theorem hk_loop:
  !k j (t : (64,'ffi) panSem$state).
    FLOOKUP t.locals iv = SOME (ValWord (n2w j)) /\ FLOOKUP t.locals nv = SOME (ValWord (n2w (j + k))) /\
    FLOOKUP t.locals bv = SOME (ValWord nb) /\ FLOOKUP t.locals «h» = NONE /\
    iv <> nv /\ iv <> bv /\ «h» <> iv /\ «h» <> nv /\ «h» <> bv /\ j + k < dimword (:64) /\ chan_in t.code /\
    (!c (s : (64,'ffi) panSem$state). j <= c /\ c < j + k /\ s.locals = t.locals |+ (iv, ValWord (n2w c)) ==>
       eval s ae = SOME (ValWord (A c))) /\
    (!c q. j <= c /\ c < j + k /\ q < 4 ==> mem_load_byte t.memory t.memaddrs t.be (A c + n2w q) = SOME (f (Q c + q))) /\
    2 * k + 1 <= t.clock ==>
    ?ck. ck <= t.clock /\
    evaluate (While (Cmp Lower (Var Local iv) (Var Local nv))
       (Seq (Annot «location» l1) (DecCall «h» One «rdw» [ae]
          (Seq (Seq (Annot «location» l2)
                    (If (Cmp NotLower (Var Local «h») (Var Local bv))
                        (Seq (Annot «location» l3) (TailCall «refused» [Const (1w : word64)]))
                        (Seq (Annot «location» l4) Skip)))
               (Seq (Annot «location» l5) (Assign Local iv (Op Add [Var Local iv; Const 1w])))))), t) =
    if (!c. j <= c /\ c < j + k ==> (w2w (get_word f (Q c)) : word64) <+ nb) then
      (NONE, t with <|locals := t.locals |+ (iv, ValWord (n2w (j + k))); clock := t.clock - 2 * k|>)
    else (SOME (Return (ValWord (reply_word (Refused NoBuffer)))), t with <|locals := FEMPTY; clock := ck|>)
Proof
  Induct >> rpt strip_tac
  >- (qexists_tac `0` >> simp[Once evaluate_def] >> fs pss >> simp[state_component_equality] >> fs[FLOOKUP_DEF] >>
      metis_tac[FUPDATE_ELIM]) >>
  `n2w j <+ (n2w (j + SUC k) : word64)` by (`j < dimword (:64)` by fs[] >> fs[word_lo_n2w]) >>
  `t.clock <> 0` by decide_tac >>
  `t.locals |+ (iv, ValWord (n2w j)) = t.locals` by (fs[FLOOKUP_DEF] >> metis_tac[FUPDATE_ELIM]) >>
  `eval t ae = SOME (ValWord (A j))` by (eval_hyp (fn th => mp_tac (Q.SPECL [`j`, `t`] th)) >> simp[]) >>
  simp[Once evaluate_def] >> fs (pss @ [dec_clock_def]) >> simp[PULL_EXISTS] >>
  qmatch_goalsub_abbrev_tac `evaluate (DecCall «h» One «rdw» [ae] p1, _)` >>
  qspecl_then [`t with clock := t.clock - 1`, `ae`, `A j`, `f`, `Q j`, `«h»`, `p1`] mp_tac
    (Q.GENL [`t`, `e`, `x`, `f`, `q`, `rt`, `p1`] call_rdw) >>
  impl_tac >- (simp[panPropsTheory.eval_upd_clock_eq] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  disch_then SUBST1_TAC >> simp (pss @ [Abbr `p1`, set_var_def, FLOOKUP_UPDATE]) >>
  Cases_on `(w2w (get_word f (Q j)) : word64) <+ nb` >> simp[]
  >- (simp (pss @ [FLOOKUP_UPDATE, word_add_n2w]) >>
      `t.locals \\ «h» = t.locals` by (irule DOMSUB_NOT_IN_DOM >> fs[FLOOKUP_DEF]) >> pop_assum SUBST1_TAC >>
      qmatch_goalsub_abbrev_tac `evaluate (_, t2)` >> ih_x (qspecl_then [`j + 1`, `t2`] mp_tac) >>
      impl_tac >- (simp[Abbr `t2`, FLOOKUP_UPDATE] >> fs[ADD1]) >>
      disch_then (qx_choose_then `ck` strip_assume_tac) >> qexists_tac `ck` >> conj_tac >- fs[Abbr `t2`] >>
      pop_assum SUBST1_TAC >>
      qspecl_then [`\c. (w2w (get_word f (Q c)) : word64) <+ nb`, `j`, `k`] mp_tac (Q.GENL [`P`, `j`, `k`] range_step) >>
      simp[] >> disch_then kall_tac >> rw[Abbr `t2`, state_component_equality, ADD1]) >>
  `~(!c. j <= c /\ c < j + SUC k ==> (w2w (get_word f (Q c)) : word64) <+ nb)` by
    (strip_tac >> first_x_assum (qspec_then `j` mp_tac) >> simp[]) >>
  simp[] >> simp (pss @ [tail_refused_codes, res_var_def]) >>
  qexists_tac `t.clock - 3` >> simp[state_component_equality, empty_locals_def]
QED

Theorem shl4[local]:
  (n2w p << 4) = (n2w (8 * (2 * p)) : word64) /\ (n2w p << 4) + 8w = (n2w (8 * (2 * p + 1)) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w, word_add_n2w] >> simp[]
QED

(* Pass c copies the two table cells of handle c, from tb, to cells 2 c and 2 c + 1 from bt. *)
Theorem tb_loop:
  !k j (t : (64,'ffi) panSem$state).
    FLOOKUP t.locals iv = SOME (ValWord (n2w j)) /\ FLOOKUP t.locals nv = SOME (ValWord (n2w (j + k))) /\
    FLOOKUP t.locals btv = SOME (ValWord bt) /\ FLOOKUP t.locals tbv = SOME (ValWord tb) /\ FLOOKUP t.locals «h» = NONE /\
    iv <> nv /\ iv <> btv /\ iv <> tbv /\ «h» <> iv /\ «h» <> nv /\ «h» <> btv /\ «h» <> tbv /\
    16 * (j + k) < dimword (:64) /\ chan_in t.code /\
    (!c (s : (64,'ffi) panSem$state). j <= c /\ c < j + k /\ s.locals = t.locals |+ (iv, ValWord (n2w c)) ==>
       eval s ae = SOME (ValWord (A c))) /\
    (!c q. j <= c /\ c < j + k /\ q < 4 ==> mem_load_byte t.memory t.memaddrs t.be (A c + n2w q) = SOME (f (Q c + q))) /\
    (!c. j <= c /\ c < j + k ==>
       let h = (w2w (get_word f (Q c)) : word64) in
       tb + (h << 4) IN t.memaddrs /\ t.memory (tb + (h << 4)) = Word (E0 c) /\
       tb + ((h << 4) + 8w) IN t.memaddrs /\ t.memory (tb + ((h << 4) + 8w)) = Word (E1 c)) /\
    (!c c'. j <= c /\ c < j + k /\ 2 * j <= c' /\ c' < 2 * (j + k) ==>
       let h = (w2w (get_word f (Q c)) : word64) in
       tb + (h << 4) <> bt + n2w (8 * c') /\ tb + ((h << 4) + 8w) <> bt + n2w (8 * c') /\
       !q. q < 4 ==> byte_align (A c + n2w q) <> bt + n2w (8 * c')) /\
    (!c'. 2 * j <= c' /\ c' < 2 * (j + k) ==> bt + n2w (8 * c') IN t.memaddrs) /\ 2 * k <= t.clock ==>
    evaluate (While (Cmp Lower (Var Local iv) (Var Local nv))
       (Seq (Annot «location» l1) (DecCall «h» One «rdw» [ae]
          (Seq (Seq (Annot «location» l2)
                    (Store (Op Add [Var Local btv; Shift Lsl (Var Local iv) (Const (4w : word64))])
                           (Load One (Op Add [Var Local tbv; Shift Lsl (Var Local «h») (Const 4w)]))))
               (Seq (Seq (Annot «location» l3)
                         (Store (Op Add [Var Local btv; Op Add [Shift Lsl (Var Local iv) (Const 4w); Const 8w]])
                                (Load One (Op Add [Var Local tbv; Op Add [Shift Lsl (Var Local «h») (Const 4w); Const 8w]]))))
                    (Seq (Annot «location» l4) (Assign Local iv (Op Add [Var Local iv; Const 1w]))))))), t) =
    (NONE, t with <|locals := t.locals |+ (iv, ValWord (n2w (j + k))); clock := t.clock - 2 * k;
                    memory := put_cells bt (2 * j) (FLAT (GENLIST (\c. [E0 (j + c); E1 (j + c)]) k)) t.memory|>)
Proof
  Induct >> rpt strip_tac
  >- (simp[Once evaluate_def] >> fs pss >> simp[state_component_equality, put_cells_def] >> fs[FLOOKUP_DEF] >>
      metis_tac[FUPDATE_ELIM]) >>
  `n2w j <+ (n2w (j + SUC k) : word64)` by (`j + SUC k < dimword (:64)` by fs[] >> fs[word_lo_n2w]) >>
  `t.clock <> 0` by decide_tac >>
  `t.locals |+ (iv, ValWord (n2w j)) = t.locals` by (fs[FLOOKUP_DEF] >> metis_tac[FUPDATE_ELIM]) >>
  `eval t ae = SOME (ValWord (A j))` by (eval_hyp (fn th => mp_tac (Q.SPECL [`j`, `t`] th)) >> simp[]) >>
  simp[Once evaluate_def] >> fs (pss @ [dec_clock_def]) >>
  qmatch_goalsub_abbrev_tac `evaluate (DecCall «h» One «rdw» [ae] p1, _)` >>
  qspecl_then [`t with clock := t.clock - 1`, `ae`, `A j`, `f`, `Q j`, `«h»`, `p1`] mp_tac
    (Q.GENL [`t`, `e`, `x`, `f`, `q`, `rt`, `p1`] call_rdw) >>
  impl_tac >- (simp[panPropsTheory.eval_upd_clock_eq] >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  asm_with ["∀c", "Word (E0 c)"] (fn th => assume_tac (SIMP_RULE (srw_ss()) [LET_THM] (Q.SPEC `j` th))) >>
  `bt + n2w (8 * (2 * j)) IN t.memaddrs /\ bt + n2w (8 * (2 * j + 1)) IN t.memaddrs` by (conj_tac >> first_x_assum irule >> simp[]) >>
  disch_then SUBST1_TAC >> simp (pss @ [Abbr `p1`, set_var_def, FLOOKUP_UPDATE, shl4, mem_stores_def, mem_store_def, word_add_n2w]) >>
  qpat_x_assum `bt + n2w (8 * (2 * j)) IN _` mp_tac >> qpat_x_assum `bt + n2w (8 * (2 * j + 1)) IN _` mp_tac >>
  simp_tac std_ss [LEFT_ADD_DISTRIB, MULT_ASSOC] >> simp[] >> rpt strip_tac >>
  simp (pss @ [mem_stores_def, mem_store_def, FLOOKUP_UPDATE, word_add_n2w]) >>
  asm_with ["∀c c'", "tb +"] (fn th => mp_tac (Q.SPECL [`j`, `2 * j`] th) >> mp_tac (Q.SPECL [`j`, `2 * j + 1`] th)) >>
  simp_tac std_ss [LET_THM, LEFT_ADD_DISTRIB, MULT_ASSOC] >> simp[] >> rpt strip_tac >>
  simp (pss @ [shl4, mem_stores_def, mem_store_def, FLOOKUP_UPDATE, word_add_n2w, combinTheory.APPLY_UPDATE_THM]) >>
  `bt + n2w (16 * j) + 8w = bt + n2w (16 * j + 8)` by (rewrite_tac[GSYM add_assoc_n2w] >> simp[]) >> pop_assum SUBST_ALL_TAC >>
  simp (pss @ [mem_stores_def, mem_store_def, FLOOKUP_UPDATE, word_add_n2w]) >>
  `t.locals \\ «h» = t.locals` by (irule DOMSUB_NOT_IN_DOM >> fs[FLOOKUP_DEF]) >> pop_assum SUBST1_TAC >>
  qmatch_goalsub_abbrev_tac `evaluate (_, t2)` >> ih_x (qspecl_then [`j + 1`, `t2`] mp_tac) >>
  impl_tac >- (simp[Abbr `t2`, FLOOKUP_UPDATE] >> fs[ADD1, LET_THM] >> rpt conj_tac >> rpt strip_tac >> (
    asm_with ["∀c c'", "tb +"] (fn th => mp_tac (Q.SPECL [`c`, `2 * j`] th) >> mp_tac (Q.SPECL [`c`, `2 * j + 1`] th)) >>
    simp_tac std_ss [LEFT_ADD_DISTRIB, MULT_ASSOC] >> simp[] >> rpt strip_tac >>
    simp[mlb_upd, combinTheory.APPLY_UPDATE_THM] >>
    asm_with ["∀c", "Word (E0 c)"] (qspec_then `c` mp_tac) >> simp[]
  )) >>
  strip_tac >> simp[Abbr `t2`, ADD1, put_cells_def, GENLIST_CONS, state_component_equality, FUPDATE_EQ, combinTheory.o_DEF,
                    LEFT_ADD_DISTRIB] >>
  AP_THM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >> simp[GENLIST_FUN_EQ]
QED

(* ---- Cells copied ---- *)

(* Present: pass c copies cell c from s, holding V c, to cell c from D, the address the cell at fr holds. *)
Theorem cp_loop:
  !k j (t : (64,'ffi) panSem$state).
  FLOOKUP t.locals iv = SOME (ValWord (n2w j)) /\ FLOOKUP t.locals nv = SOME (ValWord (n2w (j + k))) /\
  FLOOKUP t.locals frv = SOME (ValWord fr) /\ FLOOKUP t.locals sv = SOME (ValWord s) /\
  iv <> nv /\ iv <> frv /\ iv <> sv /\ j + k < dimword (:64) /\
  fr IN t.memaddrs /\ t.memory fr = Word D /\
  (!c. j <= c /\ c < j + k ==> s + n2w (8 * c) IN t.memaddrs /\ t.memory (s + n2w (8 * c)) = Word (V c) /\
                               D + n2w (8 * c) IN t.memaddrs /\ D + n2w (8 * c) <> fr) /\
  (!c c'. j <= c /\ c < j + k /\ j <= c' /\ c' < j + k ==> D + n2w (8 * c) <> s + n2w (8 * c')) /\ k <= t.clock ==>
  evaluate (While (Cmp Lower (Var Local iv) (Var Local nv))
     (Seq (Seq (Annot «location» l1)
               (Store (Op Add [Load One (Var Local frv); Shift Lsl (Var Local iv) (Const (3w : word64))])
                      (Load One (Op Add [Var Local sv; Shift Lsl (Var Local iv) (Const 3w)]))))
          (Seq (Annot «location» l2) (Assign Local iv (Op Add [Var Local iv; Const 1w])))), t) =
  (NONE, t with <|locals := t.locals |+ (iv, ValWord (n2w (j + k))); clock := t.clock - k;
                  memory := put_cells D j (GENLIST (\c. V (j + c)) k) t.memory|>)
Proof
  Induct >> rpt strip_tac
  >- (simp[Once evaluate_def] >> fs pss >> simp[state_component_equality, put_cells_def] >> fs[FLOOKUP_DEF] >>
      metis_tac[FUPDATE_ELIM]) >>
  `n2w j <+ (n2w (j + SUC k) : word64)` by (`j + SUC k < dimword (:64)` by fs[] >> fs[word_lo_n2w]) >>
  `t.clock <> 0` by decide_tac >>
  asm_with ["∀c.", "Word (V c)"] (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC `j` th))) >>
  simp[Once evaluate_def] >> fs (pss @ [dec_clock_def]) >>
  simp (pss @ [shl3, mem_stores_def, mem_store_def, FLOOKUP_UPDATE, word_add_n2w]) >>
  qmatch_goalsub_abbrev_tac `evaluate (_, t2)` >> ih_x (qspecl_then [`j + 1`, `t2`] mp_tac) >>
  impl_tac >- (simp[Abbr `t2`, FLOOKUP_UPDATE, combinTheory.APPLY_UPDATE_THM] >> fs[ADD1] >> rpt strip_tac >>
               rw[combinTheory.APPLY_UPDATE_THM] >> fs[] >>
               TRY (asm_with ["∀c c'"] (qspecl_then [`j`, `c`] mp_tac) >> simp[] >> NO_TAC) >>
               asm_with ["∀c.", "Word (V c)"] (qspec_then `c` mp_tac) >> simp[]) >>
  strip_tac >> simp[Abbr `t2`, ADD1, put_cells_def, GENLIST_CONS, state_component_equality, FUPDATE_EQ, combinTheory.o_DEF] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp[GENLIST_FUN_EQ]
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanLoops");
