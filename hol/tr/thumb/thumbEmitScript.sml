(* Backend T, NTL to Thumb (docs/design/translator-thumb.md): the bytes of the code for a program, and that they are laid out as a
   call needs: the shared code, the table for jr at halfword 54, and the blocks after it, each where tloc puts it. *)
Theory thumbEmit
Ancestors
  list rich_list machine thumbStep thumbLower thumbJump thumbBlock thumbRun thumbStack thumbCall
Libs
  wordsLib blastLib

(* Where the block for pc i starts, in halfwords from base: after the shared code and the table, the blocks before it. *)
Definition tloc_def:
  tloc p i = 54 + 4 * p.code_len + SUM (GENLIST (blen p) i)
End

Definition tab_ent_def:
  tab_ent (e : word32) = MAP tenc entry_ops ++ [(15 >< 0) e; (31 >< 16) e]
End

Definition tab_hws_def:
  tab_hws p = FLAT (GENLIST (\j. tab_ent (n2w (2 * tloc p j) - n2w (2 * 54 + 8 * j + 6))) p.code_len)
End

Definition thumb_hws_def:
  thumb_hws p = shared p.code_len ++ tab_hws p ++ FLAT (GENLIST (\i. MAP tenc (tblock (tloc p) 39 54 p i)) p.code_len)
End

Definition thumb_bytes_def:
  thumb_bytes p = FLAT (MAP (\h : word16. [(7 >< 0) h; (15 >< 8) h] : word8 list) (thumb_hws p))
End

Definition bytes_at_def:
  bytes_at (m : word32 -> word8) a bs <=> !i. i < LENGTH bs ==> m (a + n2w i) = EL i bs
End

(* ---- Lengths ---- *)

Theorem tab_ent_len:
  LENGTH (tab_ent e) = 4
Proof
  simp [tab_ent_def, entry_ops_def]
QED

Theorem flat_len:
  !n f. (!i. LENGTH (f i) = c) ==> LENGTH (FLAT (GENLIST f n)) = c * n
Proof
  Induct >> simp [listTheory.GENLIST, rich_listTheory.FLAT_SNOC, arithmeticTheory.MULT_SUC]
QED

Theorem flat_len_sum:
  !n f. LENGTH (FLAT (GENLIST f n)) = SUM (GENLIST (\i. LENGTH (f i)) n)
Proof
  Induct >> simp [listTheory.GENLIST, rich_listTheory.FLAT_SNOC, listTheory.SUM_SNOC]
QED

Theorem tab_hws_len:
  LENGTH (tab_hws p) = 4 * p.code_len
Proof
  simp [tab_hws_def] >> irule flat_len >> simp [tab_ent_len]
QED

Theorem thumb_hws_len:
  LENGTH (thumb_hws p) = tloc p p.code_len
Proof
  simp [thumb_hws_def, shared_len, tab_hws_len, flat_len_sum, tloc_def, tblock_len] >>
  `(\i. blen p i) = blen p` by simp [FUN_EQ_THM] >> simp []
QED

(* ---- From bytes to halfwords ---- *)

Theorem bytes_hw:
  !hs a. bytes_at m a (FLAT (MAP (\h : word16. [(7 >< 0) h; (15 >< 8) h] : word8 list) hs)) ==> hw_at m a hs
Proof
  (Induct) >>
  (simp [hw_at_def]) >>
  (rpt gen_tac) >>
  (strip_tac) >>
  (conj_tac) >>
  (TRY (fs [bytes_at_def, half_at_def] >> first_assum (qspec_then `0` mp_tac) >> first_x_assum (qspec_then `1` mp_tac) >>
        simp [] >> NO_TAC)) >>
  (first_x_assum irule) >>
  (fs [bytes_at_def]) >>
  (rpt strip_tac) >>
  (first_x_assum (qspec_then `SUC (SUC i)` mp_tac)) >>
  (rewrite_tac [listTheory.EL, listTheory.TL, prim_recTheory.LESS_MONO_EQ]) >>
  (asm_rewrite_tac []) >>
  (`a + n2w (SUC (SUC i)) = a + n2w i + 2w`
     by (rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> AP_TERM_TAC >> AP_TERM_TAC >> decide_tac)) >>
  (asm_rewrite_tac [])
QED

Theorem hw_flat:
  !n f a. hw_at m a (FLAT (GENLIST f n)) ==>
          !i. i < n ==> hw_at m (a + n2w (2 * SUM (GENLIST (\j. LENGTH (f j)) i))) (f i)
Proof
  Induct >> simp [listTheory.GENLIST, rich_listTheory.FLAT_SNOC, hw_append, listTheory.SUM_SNOC] >> rpt strip_tac >>
  Cases_on `i = n` >> fs [flat_len_sum] >> first_x_assum irule >> simp []
QED

(* ---- The layout ---- *)

Theorem tab_sum:
  SUM (GENLIST (\j. LENGTH (tab_ent (f j))) i) = 4 * i
Proof
  simp [tab_ent_len] >> Induct_on `i` >> simp [listTheory.GENLIST, listTheory.SUM_SNOC]
QED

Theorem blk_sum:
  SUM (GENLIST (\j. LENGTH (MAP tenc (tblock loc x tb p j))) i) = SUM (GENLIST (blen p) i)
Proof
  simp [tblock_len] >> `(\j. blen p j) = blen p` by simp [FUN_EQ_THM] >> simp []
QED

Theorem sum_k:
  !n. SUM (GENLIST (\j. c) n) = c * n
Proof
  Induct >> simp [listTheory.GENLIST, listTheory.SUM_SNOC, arithmeticTheory.MULT_SUC]
QED

Theorem lohi:
  half_at m a ((15 >< 0) (e : word32)) /\ half_at m (a + 2w) ((31 >< 16) e) ==> mword m a = e
Proof
  (rw [half_at_def, mword_def]) >>
  (`a + 2w + 1w = a + 3w` by simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]) >>
  (fs []) >>
  (BBLAST_TAC)
QED

Theorem hw_blocks:
  hw_at m (base + n2w (2 * (54 + 4 * p.code_len))) (FLAT (GENLIST (\i. MAP tenc (tblock (tloc p) 39 54 p i)) p.code_len)) ==>
    !i. i < p.code_len ==> code_at m (base + n2w (2 * tloc p i)) (tblock (tloc p) 39 54 p i)
Proof
  (rpt strip_tac) >>
  (qpat_x_assum `hw_at _ _ _` (fn th => mp_tac (Q.SPEC `i` (MATCH_MP hw_flat th)))) >>
  (asm_rewrite_tac []) >>
  (BETA_TAC) >>
  (rewrite_tac [listTheory.LENGTH_MAP, tblock_len, hw_code]) >>
  (`(\j. blen p j) = blen p` by simp [FUN_EQ_THM]) >>
  (asm_rewrite_tac []) >>
  (`base + n2w (2 * (54 + 4 * p.code_len)) + n2w (2 * SUM (GENLIST (blen p) i)) = base + n2w (2 * tloc p i)`
     by (rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> AP_TERM_TAC >> AP_TERM_TAC >>
         simp_tac arith_ss [tloc_def])) >>
  (asm_rewrite_tac [])
QED

Theorem hw_table:
  hw_at m (base + n2w (2 * 54)) (tab_hws p) ==>
    !j. j < p.code_len ==>
        code_at m (base + n2w (2 * 54) + n2w (8 * j)) entry_ops /\
        mword m (base + n2w (2 * 54) + n2w (8 * j) + 4w) = n2w (2 * tloc p j) - n2w (2 * 54 + 8 * j + 6)
Proof
  (rpt strip_tac) >>
  (qpat_x_assum `hw_at _ _ (tab_hws _)` (fn th => mp_tac (Q.SPEC `j` (MATCH_MP hw_flat (REWRITE_RULE [tab_hws_def] th))))) >>
  (asm_rewrite_tac []) >>
  (BETA_TAC) >>
  (rewrite_tac [tab_ent_len, sum_k]) >>
  (rewrite_tac [tab_ent_def, hw_append, hw_code, listTheory.LENGTH_MAP, entry_ops_def, listTheory.LENGTH, hw_at_def]) >>
  (`2 * (4 * j) = 8 * j /\ !a : word32. a + n2w (2 * SUC (SUC 0)) = a + 4w` by simp []) >>
  (asm_rewrite_tac []) >>
  (strip_tac) >>
  (TRY conj_tac) >>
  (TRY (first_assum ACCEPT_TAC >> NO_TAC)) >>
  (irule lohi) >>
  (asm_rewrite_tac [])
QED

Theorem hw_parts:
  hw_at m base (thumb_hws p) ==>
  hw_at m base (shared p.code_len) /\
  (!j. j < p.code_len ==> code_at m (base + n2w (2 * 54) + n2w (8 * j)) entry_ops /\
                          mword m (base + n2w (2 * 54) + n2w (8 * j) + 4w) = n2w (2 * tloc p j) - n2w (2 * 54 + 8 * j + 6)) /\
  (!i. i < p.code_len ==> code_at m (base + n2w (2 * tloc p i)) (tblock (tloc p) 39 54 p i))
Proof
  (rewrite_tac [thumb_hws_def, hw_append, listTheory.LENGTH_APPEND, shared_len, tab_hws_len]) >>
  (strip_tac) >>
  (imp_res_tac hw_blocks) >>
  (imp_res_tac hw_table) >>
  (asm_rewrite_tac []) >>
  (TRY (rpt strip_tac >> res_tac >> asm_rewrite_tac []))
QED

Theorem tsafe_img:
  (!z. in_r base L z ==> ~in_r (t.r 7w) 128 z /\ ~in_r (t.h 0w) p.mem_size z) /\ a + len <= L /\ L < 2 ** 32 /\
  p.mem_size < 2 ** 32 ==>
  tsafe p t (base + n2w a) len
Proof
  (rw [tsafe_def] >> CCONTR_TAC >> fs [] >>
  first_x_assum (qspec_then `base + n2w (a + j)` mp_tac) >>
  simp [in_r_def, wordsTheory.w2n_n2w, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  qpat_x_assum `_ = _` (SUBST1_TAC o SYM) >> simp [wordsTheory.w2n_n2w]) >>
  (TRY (`a + j < 4294967296` by decide_tac >>
       asm_simp_tac arith_ss [wordsTheory.word_add_n2w, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD, wordsTheory.dimword_32]))
QED

Theorem loc_le:
  i < p.code_len ==> tloc p i + blen p i <= tloc p p.code_len /\ 54 + 4 * p.code_len <= tloc p i
Proof
  (strip_tac) >>
  (rewrite_tac [tloc_def]) >>
  (`SUM (GENLIST (blen p) (SUC i)) <= SUM (GENLIST (blen p) p.code_len)`
     by (`p.code_len = (p.code_len - SUC i) + SUC i` by decide_tac >> pop_assum SUBST1_TAC >>
         rewrite_tac [listTheory.GENLIST_APPEND, listTheory.SUM_APPEND] >> decide_tac)) >>
  (fs [listTheory.GENLIST, listTheory.SUM_SNOC])
QED

(* What a call needs of where things are, but the code: as call_lay has it, and the code with 512 bytes after it apart from the
   registers, the memory, the control block and the stack. *)
Definition img_ok_def:
  img_ok p base k sp M <=>
    aligned 2 base /\ aligned 2 k /\ aligned 2 sp /\ p.code_len < 2 ** 32 /\ p.mem_size < 2 ** 32 /\ w2n k + 168 < 2 ** 32 /\
    2 * tloc p p.code_len + 512 < 2 ** 32 /\
    (!z. in_r base (2 * tloc p p.code_len + 512) z ==>
         ~in_r k 168 z /\ ~in_r (mword M (k + 32w)) p.mem_size z /\ ~in_r (sp - 36w) 36 z) /\
    (!i x. i < p.mem_size /\ x < 128 ==> mword M (k + 32w) + n2w i <> k + 40w + n2w x) /\
    (!z. wr p k M z ==> ~in_r k 40 z /\ ~in_r (sp - 36w) 36 z) /\ (!z. in_r k 40 z ==> ~in_r (sp - 36w) 36 z)
End

Theorem in_r_k40:
  in_r (k + 40w : word32) 128 z ==> in_r k 168 z
Proof
  `!a n. n < 2 ** 32 ==> (in_r (a : word32) n z <=> z - a <+ n2w n)` by rw [in_r_def, wordsTheory.WORD_LO] >>
  simp [] >> BBLAST_TAC
QED

Theorem in_r_base:
  j < L /\ L < 2 ** 32 ==> in_r (base : word32) L (base + n2w j)
Proof
  rw [in_r_def, wordsTheory.w2n_n2w]
QED

Theorem exit_apart:
  (!z. in_r base L z ==> ~in_r k 168 z) /\ 94 <= L /\ L < 2 ** 32 ==>
    16w <=+ base + 78w - k /\ 16w <=+ k - (base + 78w : word32)
Proof
  (strip_tac) >>
  (`!a n z. n < 2 ** 32 ==> (in_r (a : word32) n z <=> z - a <+ n2w n)` by (rw [in_r_def, wordsTheory.WORD_LO])) >>
  (`(94w : word32) <=+ n2w L` by (fs [wordsTheory.WORD_LS])) >>
  (`in_r base L (base + 78w)` by (irule in_r_off >> asm_simp_tac arith_ss [])) >>
  (`in_r k 168 k` by (`(168 : num) < 2 ** 32` by simp [] >> asm_simp_tac std_ss [wordsTheory.WORD_SUB_REFL] >> EVAL_TAC)) >>
  (conj_tac) >>
  ((* first *)
   TRY (res_tac >> qpat_x_assum `~in_r k 168 (base + 78w)` mp_tac >>
        `(168 : num) < 2 ** 32` by simp [] >> asm_simp_tac std_ss [] >> BBLAST_TAC >> NO_TAC)) >>
  ((* second *)
   CCONTR_TAC) >>
  (`in_r base L k` suffices_by (strip_tac >> res_tac)) >>
  (qpat_x_assum `!a n z. _` (fn th => asm_simp_tac std_ss [th])) >>
  (qpat_x_assum `(94w : word32) <=+ n2w L` mp_tac) >>
  (qpat_x_assum `~(16w <=+ _)` mp_tac) >>
  (qspec_tac (`(n2w L) : word32`, `w`)) >>
  (BBLAST_TAC)
QED

Theorem thumb_lay:
  bytes_at M base (thumb_bytes p) /\ img_ok p base k sp M ==> call_lay p base (tloc p) k sp M
Proof
  (rewrite_tac [thumb_bytes_def]) >>
  (strip_tac) >>
  (drule bytes_hw) >>
  (strip_tac) >>
  (qpat_x_assum `img_ok _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [img_ok_def])) >>
  (qabbrev_tac `L = 2 * tloc p p.code_len + 512`) >>
  (`!j. j < L ==> in_r base L (base + n2w j)` by (rpt strip_tac >> irule in_r_base >> simp [])) >>
  (`!z. in_r base 108 z ==> in_r base L z`
     by (rw [in_r_def] >> qunabbrev_tac `L` >> `54 + 4 * p.code_len <= tloc p p.code_len` by simp [tloc_def] >> decide_tac)) >>
  (`!z. in_r k 16 z \/ in_r (k + 40w) 128 z ==> in_r k 168 z`
     by (rpt strip_tac >- (fs [in_r_def]) >> metis_tac [in_r_k40])) >>
  (rewrite_tac [call_lay_def]) >>
  (asm_rewrite_tac []) >>
  (rpt conj_tac) >>
  ((* the shared code *)
   TRY (drule hw_parts >> simp [] >> NO_TAC)) >>
  ((* what is written, the control block and the stack are apart from the shared code *)
   TRY (rpt strip_tac >> res_tac >> qpat_x_assum `wr _ _ _ _` (strip_assume_tac o REWRITE_RULE [wr_def]) >>
        rpt BasicProvers.VAR_EQ_TAC >>
        TRY (`in_r k 168 (k + 40w + n2w i)` by (irule in_r_k40 >> irule in_r_off >> simp []) >> metis_tac [] >> NO_TAC) >>
        `in_r (mword M (k + 32w)) p.mem_size (mword M (k + 32w) + n2w i)` by (irule in_r_off >> simp []) >>
        metis_tac [] >> NO_TAC)) >>
  (TRY (rw [wr_def] >> CCONTR_TAC >> fs [] >> res_tac >> fs [in_r_def, wordsTheory.w2n_n2w] >>
        rfs [wordsTheory.WORD_ADD_SUB2, wordsTheory.w2n_n2w] >> NO_TAC)) >>
  (TRY (rpt strip_tac >> res_tac >> metis_tac [] >> NO_TAC)) >>
  ((* the exit's code is apart from the control block's first 16 bytes *)
   TRY (mp_tac exit_apart >>
        impl_tac >- (rpt conj_tac >- metis_tac [] >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
                     qunabbrev_tac `L` >> simp [tloc_def]) >>
        strip_tac >> asm_rewrite_tac [] >> NO_TAC)) >>
  (TRY (CCONTR_TAC >> fs [wordsTheory.WORD_NOT_LOWER_EQUAL] >>
        TRY (first_x_assum (qspec_then `base + 78w` mp_tac) >> first_x_assum (qspec_then `78` mp_tac) >> simp [] >>
             simp [in_r_def, wordsTheory.WORD_LO] >> NO_TAC) >>
        first_x_assum (qspec_then `k` mp_tac) >> simp [in_r_def] >>
        qpat_x_assum `_ <+ 16w` mp_tac >> qunabbrev_tac `L` >> simp [wordsTheory.WORD_LO] >> rpt strip_tac >>
        `w2n (k - base) < L` suffices_by simp [] >>
        `k - base = k - (base + 78w) + 78w` by simp [] >> pop_assum SUBST1_TAC >>
        simp [wordsTheory.word_add_def, wordsTheory.w2n_n2w] >> NO_TAC)) >>
  ((* the blocks and the table, for any state of the run *)
   rpt strip_tac) >>
  (`hw_at t.mem base (thumb_hws p)`
     by (irule hw_keep >> qexists_tac `M` >> asm_rewrite_tac [thumb_hws_len] >> rpt strip_tac >> first_x_assum irule >>
         `j < L` by (qunabbrev_tac `L` >> decide_tac) >> metis_tac [])) >>
  (drule hw_parts) >>
  (strip_tac) >>
  (`!a len. a + len <= L ==> tsafe p t (base + n2w a) len`
     by (rpt strip_tac >> mp_tac tsafe_img >>
             impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> rpt strip_tac >>
                          qpat_x_assum `!z. in_r base L z ==> _` (qspec_then `z` mp_tac) >> asm_rewrite_tac [] >>
                          metis_tac []) >>
             rewrite_tac [])) >>
  (rewrite_tac [tlay_def, jr_tab_def, table_at_def]) >>
  (rpt conj_tac) >>
  (TRY (qpat_x_assum `aligned 2 base` mp_tac >> rewrite_tac [alignmentTheory.aligned_extract] >> BBLAST_TAC >> NO_TAC)) >>
  (TRY (first_assum ACCEPT_TAC >> NO_TAC)) >>
  (TRY (first_x_assum irule >> qunabbrev_tac `L` >> simp [tloc_def] >> NO_TAC)) >>
  (TRY (rw [listTheory.EL_GENLIST] >> fs [] >> NO_TAC)) >>
  (rpt strip_tac) >>
  (TRY (res_tac >> NO_TAC)) >>
  (first_x_assum irule) >>
  (qunabbrev_tac `L`) >>
  (drule loc_le) >>
  (simp [tblock_len])
QED
