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

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanLoops");
