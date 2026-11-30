(* chan.pnk's operations against chan_step, each on the GPU block chan_rep describes: the reply, the GPU state after, and nothing
   outside the GPU's cells changed (gframe). *)
Theory chanOps
Ancestors
  panSem panLang panProps gpuMachine gpuRep gpuLoad gpuSwp gpuChannel gpuSys chanProg chanBytes chanLoops chanLoad chanRep
Libs
  preamble wordsLib gpuTacsLib chanTacsLib chanRepLib

val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flatten_def];

(* The assumption whose text has each of ss: for hypotheses a pattern cannot reach under their binders. *)
fun asm_with ss ttac = first_assum (fn th => let val s = term_to_string (concl th)
                                             in if List.all (fn x => String.isSubstring x s) ss then ttac th else NO_TAC end);

Theorem shl3[local]:
  (n2w p << 3) = (n2w (8 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

Theorem shl4n[local]:
  (n2w p << 4) = (n2w (16 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

val evs = pss @ [LET_THM, pairTheory.UNCURRY_DEF, shl3, shl4n, mem_stores_def, mem_store_def, word_add_n2w, word_lo_n2w,
                 word_ls_n2w, FLOOKUP_UPDATE];

(* The literal offsets of the block's cells, and offsets the program computes, as cells. *)
Theorem ix_lits = LIST_CONJ (map (fn i => let val n = numSyntax.term_of_int i
   val tm = ``(b : word64) + n2w (8 * ^n) = ix b ^n`` in SIMP_RULE (srw_ss()) [] (prove(tm, rewrite_tac[ix_def])) end)
  (List.tabulate (25, fn i => i + 1)));

Theorem ix_n1[local]:
  n2w (8 * p) + b = ix b p
Proof
  rewrite_tac[ix_def] >> MATCH_ACCEPT_TAC WORD_ADD_COMM
QED

Theorem ix_n2[local]:
  n2w (16 * p) + b = ix b (2 * p)
Proof
  rewrite_tac[ix_def, MULT_ASSOC] >> simp[] >> MATCH_ACCEPT_TAC WORD_ADD_COMM
QED

Theorem ix_n3[local]:
  n2w (16 * p) + b + 8w = ix b (2 * p + 1)
Proof
  rewrite_tac[ix_def, LEFT_ADD_DISTRIB, MULT_ASSOC, GSYM word_add_n2w] >> simp[]
QED

Theorem fill_ix:
  fill (ix b j0) 0 n M x = if (?c. c < n /\ x = ix b (j0 + c)) then Word 0w else M x
Proof
  rewrite_tac[fill_apply, ix_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB] >> simp[]
QED

(* ---- What changes only the GPU ---- *)

Theorem in_gpu_ix:
  MEM (b, n) (regions gr ly gb) /\ i < n ==> in_gpu gr ly gb (ix b i)
Proof
  rw[in_gpu_def] >> metis_tac[]
QED

Theorem gframe_upd:
  gframe gr ly gb M M1 /\ in_gpu gr ly gb a ==> gframe gr ly gb M ((a =+ v) M1)
Proof
  rw[gframe_def, combinTheory.APPLY_UPDATE_THM] >> metis_tac[]
QED

Theorem gframe_fill:
  gframe gr ly gb M M1 /\ (!c. c < n ==> in_gpu gr ly gb (ix b (j0 + c))) ==> gframe gr ly gb M (fill (ix b j0) 0 n M1)
Proof
  rw[gframe_def, fill_ix] >> metis_tac[]
QED

Theorem gframe_refl[simp]:
  gframe gr ly gb M M
Proof
  rw[gframe_def]
QED

(* The evaluation rules without calls, so that a tail call is left for its lemma. *)
val ev_core2 = LIST_CONJ (filter (fn th => not (has_con "While" th orelse has_con "DecCall" th orelse has_con "Call" th))
                                 (CONJUNCTS evaluate_def));
val evs2 = (ev_core2 :: tl run_ss) @ [panSemTheory.eval_def, mem_load_def, flatten_def] @
           [LET_THM, pairTheory.UNCURRY_DEF, shl3, shl4n, mem_stores_def, mem_store_def, word_add_n2w, word_lo_n2w, word_ls_n2w,
            FLOOKUP_UPDATE];

(* Each region's cells are the GPU's. *)
Theorem in_gpu_regs = LIST_CONJ (List.tabulate (11, fn p => let val (bp, np) = List.nth (regl, p) in
  prove(``!i. i < ^np ==> in_gpu gr ly gb (ix ^bp i)``,
        rw[in_gpu_def] >> qexistsl_tac [`^bp`, `^np`, `i`] >> simp[regions_def]) end));

(* Stores and fills to the GPU's cells. *)
val gframe_tac = rpt (FIRST [MATCH_ACCEPT_TAC gframe_refl,
                             match_mp_tac gframe_upd >> reverse conj_tac >- (simp[in_gpu_regs] >> NO_TAC),
                             match_mp_tac gframe_fill >> reverse conj_tac >- (rpt strip_tac >> simp[in_gpu_regs] >> NO_TAC)]);

val geom_regs1 = DISCH ``gpu_geom gr ly gb dm`` (LIST_CONJ (map UNDISCH (CONJUNCTS geom_regs)));

val struct_ss = [buf_words_def, kernels_cells_def, SUM_APPEND, boff_def, TAKE_LENGTH_APPEND, EL_APPEND1, EL_LENGTH_APPEND,
                 TAKE_APPEND1, LESS_MOD];

(* A cell's value after the stores: each store or fill apart from it, or the one that wrote it. *)
val cell_tac = rpt IF_CASES_TAC >> TRY clash_tac >> fs[EL_REPLICATE, buf_words_def] >> TRY clash_tac;
val kern_tac = irule load_at_frame >> qexists_tac `M` >> reverse conj_tac >- fs[] >>
  imp_res_tac koff_le >> fs[kernels_cells_def] >> rw[ix_ix, combinTheory.APPLY_UPDATE_THM, fill_ix] >> cell_tac;
val frm_tac = irule frame_rep_frame >> qexists_tac `M` >> rw[combinTheory.APPLY_UPDATE_THM, fill_ix] >>
  cell_tac >> res_tac >> fs[] >> TRY clash_tac;

(* The block's facts with addresses as the program computes them. *)
val unfold_rep =
  qpat_x_assum `chan_rep _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (SIMP_RULE (srw_ss()) [chan_rep_def, ix_def] th)) >>
  qpat_x_assum `!i. i < 26 ==> _ IN _` (fn th => assume_tac th >>
    map_every (fn i => assume_tac (SIMP_RULE (srw_ss()) [ix_def] (Q.SPEC [QUOTE (Int.toString i)] th))) (List.tabulate (26, fn i => i)));

(* ---- Create ---- *)

Theorem create_rep:
  chan_rep gr g M gb ly /\ gpu_geom gr ly gb dm /\ n + buf_words g <= gr.max_words /\ LENGTH g.bufs < gr.max_buffers ==>
  chan_rep gr (g with bufs := g.bufs ++ [REPLICATE n 0w])
    ((ix gb 7 =+ Word (n2w (LENGTH g.bufs + 1))) ((ix gb 6 =+ Word (n2w (n + buf_words g)))
       (fill (ix ly.bw (buf_words g)) 0 n ((ix ly.bt (2 * LENGTH g.bufs + 1) =+ Word (n2w n))
       ((ix ly.bt (2 * LENGTH g.bufs) =+ Word (ix ly.bw (buf_words g))) M))))) gb ly
Proof
  strip_tac >> drule geom_regs1 >> strip_tac >>
  `n + buf_words g < 2 ** 64 /\ kernels_cells g < 2 ** 64 /\ LENGTH g.bufs < 2 ** 64` by fs[chan_rep_def, gpu_geom_def] >>
  fs[chan_rep_def] >> simp[combinTheory.APPLY_UPDATE_THM, fill_ix] >> rw[] >> TRY clash_tac >> TRY (fs struct_ss >> NO_TAC) >>
  FIRST [fs struct_ss >> imp_res_tac boff_le >> cell_tac >> TRY (first_x_assum (qspec_then `i` mp_tac) >> simp[] >> NO_TAC) >> NO_TAC,
         `b < LENGTH g.bufs` by fs[] >> imp_res_tac boff_le >> fs struct_ss >> cell_tac >> NO_TAC,
         kern_tac >> NO_TAC, frm_tac >> NO_TAC]
QED

(* Create n: a new buffer of n zeros, or NoRoom when the words or the buffers would pass the grant. *)
(* Cell 0 of the block, where a call leaves how many bytes it answered: a store to any other cell of the GPU leaves it. *)
val gb0_tac = rewrite_tac [combinTheory.APPLY_UPDATE_THM, fill_ix] >>
  rpt (IF_CASES_TAC >- (fs[] >> TRY (qpat_x_assum `?c. _` strip_assume_tac) >> clash_tac)) >> rewrite_tac [];

Theorem create_correct:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\
  t.locals = FEMPTY |+ («g», ValWord gb) |+ («n», ValWord (n2w n)) /\ n < 2 ** 56 /\ n + 1 <= t.clock ==>
  ?ck M'. evaluate (chan_create_body, (t : (64, 'ffi) panSem$state)) =
            (SOME (Return (ValWord (reply_word (FST (chan_step gr (Create n) (h, g)))))),
             t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
          FST (SND (chan_step gr (Create n) (h, g))) = h /\
          chan_rep gr (SND (SND (chan_step gr (Create n) (h, g)))) M' gb ly /\ gframe gr ly gb t.memory M' /\
          M' (ix gb 0) = t.memory (ix gb 0)
Proof
  strip_tac >> drule geom_regs1 >> strip_tac >>
  `gr.max_words < 2 ** 61 /\ gr.max_buffers < 2 ** 61` by fs[] >>
  `buf_words g + n < 2 ** 64 /\ LENGTH g.bufs < 2 ** 64` by fs[chan_rep_def] >>
  simp[chan_step_def] >> Cases_on `n + buf_words g <= gr.max_words /\ LENGTH g.bufs < gr.max_buffers` >> simp[]
  >| [(unfold_rep >> simp([chan_create_body_def] @ pss) >>
      `gr.max_words MOD 18446744073709551616 = gr.max_words /\ (n + buf_words g) MOD 18446744073709551616 = n + buf_words g /\
       gr.max_buffers MOD 18446744073709551616 = gr.max_buffers /\ LENGTH g.bufs MOD 18446744073709551616 = LENGTH g.bufs` by fs[] >>
      `~(gr.max_words < n + buf_words g) /\ ~(gr.max_buffers <= LENGTH g.bufs)` by fs[] >>
      `ly.bt + n2w (16 * LENGTH g.bufs) IN t.memaddrs /\ ly.bt + n2w (16 * LENGTH g.bufs) + 8w IN t.memaddrs` by
        (qpat_x_assum `!i. i < 2 * gr.max_buffers ==> ix ly.bt i IN _`
           (fn th => mp_tac (Q.SPEC `2 * LENGTH g.bufs` th) >> mp_tac (Q.SPEC `2 * LENGTH g.bufs + 1` th)) >>
         simp[ix_def, GSYM word_add_n2w, LEFT_ADD_DISTRIB]) >>
      rpt (CHANGED_TAC (fs evs)) >>
      `!c. c < n ==> n2w (8 * buf_words g) + ly.bw + n2w (8 * c) IN t.memaddrs` by
        (rpt strip_tac >> qpat_x_assum `!i. i < gr.max_words ==> ix ly.bw i IN _` (qspec_then `buf_words g + c` mp_tac) >>
         simp[ix_def, GSYM word_add_n2w, LEFT_ADD_DISTRIB]) >>
      DEP_ONCE_REWRITE_TAC[Q.INST [`b` |-> `n2w (8 * buf_words g) + ly.bw`] (Q.SPECL [`n`, `0`] fill_loop)] >> conj_tac
      >- (simp[FLOOKUP_UPDATE] >> fs[]) >>
      rpt (CHANGED_TAC (fs evs)) >>
      qexistsl_tac [`t.clock - n`, `((ix gb 7 =+ Word (n2w (LENGTH g.bufs + 1))) ((ix gb 6 =+ Word (n2w (n + buf_words g)))
         (fill (ix ly.bw (buf_words g)) 0 n ((ix ly.bt (2 * LENGTH g.bufs + 1) =+ Word (n2w n))
         ((ix ly.bt (2 * LENGTH g.bufs) =+ Word (ix ly.bw (buf_words g))) t.memory)))))`] >>
      simp[reply_word_def] >> conj_tac >- (rewrite_tac[ix_n1, ix_n2, ix_n3, ix_lits] >> simp[state_component_equality])), ALL_TAC] >- (
  conj_tac >- (irule create_rep >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[] >> metis_tac[]) >> conj_tac >- gframe_tac >> gb0_tac) >>
  unfold_rep >> simp([chan_create_body_def] @ evs2) >>
  `gr.max_words MOD 18446744073709551616 = gr.max_words /\ (n + buf_words g) MOD 18446744073709551616 = n + buf_words g /\
   gr.max_buffers MOD 18446744073709551616 = gr.max_buffers /\ LENGTH g.bufs MOD 18446744073709551616 = LENGTH g.bufs` by fs[] >>
  rpt (CHANGED_TAC (fs evs2)) >> Cases_on `gr.max_words < n + buf_words g` >> fs[] >>
  rpt (CHANGED_TAC (fs (tail_refused_codes :: evs2))) >>
  qexistsl_tac [`t.clock - 1`, `t.memory`] >> simp[state_component_equality, reply_word_def, gframe_refl]
QED

(* ---- The host's memory ---- *)

(* The host's bytes in the instance's memory from pa, none of their words the GPU's. *)
Definition host_rep_def:
  host_rep gr ly gb (M : word64 -> 64 word_lab) dm be (pa : word64) (h : host) <=>
  h.size < 2 ** 62 /\ !j. j < h.size ==> mem_load_byte M dm be (pa + n2w j) = SOME (h.mem j) /\ ~in_gpu gr ly gb (byte_align (pa + n2w j))
End

(* ---- Cells stored from a list ---- *)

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

Theorem ix_off[local]:
  n2w (8 * x) + ix b k = ix b (k + x)
Proof
  rewrite_tac[ix_def, LEFT_ADD_DISTRIB, GSYM word_add_n2w] >> metis_tac[WORD_ADD_COMM, WORD_ADD_ASSOC]
QED

Theorem ix_add[local]:
  ix b j + n2w (8 * c) = ix b (j + c)
Proof
  rewrite_tac[ix_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB]
QED

Theorem eq1[local]:
  pa + n2w q + n2w (a + 4 * c) = pa + n2w (a + 4 * c + q) : word64
Proof
  rewrite_tac[add_assoc_n2w] >> simp[]
QED

Theorem put_cells_ix_at:
  w2n (B : word64) + 8 * n < 2 ** 64 /\ k + LENGTH vs <= n /\ c < LENGTH vs ==>
    put_cells (ix B k) 0 vs M (ix B (k + c)) = Word (EL c vs)
Proof
  strip_tac >> `ix B (k + c) = ix B k + n2w (8 * (0 + c))` by simp[ix_add] >> pop_assum SUBST1_TAC >>
  irule put_cells_at >> fs[dimword_64]
QED

Theorem put_cells_ix_other:
  (!c. c < LENGTH vs ==> x <> ix B (k + c)) ==> put_cells (ix B k) 0 vs M x = M x
Proof
  strip_tac >> irule put_cells_other >> rw[] >> fs[GSYM ix_add] >> first_x_assum irule >> simp[]
QED

Theorem boff_mono:
  !bufs b1 b2. b1 < b2 /\ b2 <= LENGTH bufs ==> boff bufs b1 + LENGTH (EL b1 bufs) <= boff bufs b2
Proof
  Induct >> rw[boff_def] >> Cases_on `b1` >> Cases_on `b2` >> fs[boff_def] >>
  first_x_assum (qspecl_then [`n`, `n'`] mp_tac) >> simp[]
QED

Theorem boff_disj:
  b1 < LENGTH bufs /\ b2 < LENGTH bufs /\ b1 <> b2 /\ i1 < LENGTH (EL b1 bufs) /\ i2 < LENGTH (EL b2 bufs) ==>
    boff bufs b1 + i1 <> boff bufs b2 + i2
Proof
  strip_tac >> Cases_on `b1 < b2`
  >- (qspecl_then [`bufs`, `b1`, `b2`] mp_tac boff_mono >> simp[])
  >- (qspecl_then [`bufs`, `b2`, `b1`] mp_tac boff_mono >> simp[])
QED

Theorem gframe_put_cells:
  gframe gr ly gb M M1 /\ (!c. c < LENGTH vs ==> in_gpu gr ly gb (ix B (k + c))) ==>
  gframe gr ly gb M (put_cells (ix B k) 0 vs M1)
Proof
  rw[gframe_def] >> `!c. c < LENGTH vs ==> x <> ix B (k + c)` by
    (rpt strip_tac >> qpat_x_assum `!c. _ ==> in_gpu _ _ _ _` (qspec_then `c` mp_tac) >> fs[]) >>
  drule put_cells_ix_other >> simp[]
QED

(* ---- Upload ---- *)

(* A cell outside the ones put_cells writes. *)
val other_tac = DEP_REWRITE_TAC[put_cells_ix_other] >> rpt strip_tac >> fs[buf_words_def] >> clash_tac;

Theorem upload_rep:
  chan_rep gr g M gb ly /\ gpu_geom gr ly gb dm /\ b < LENGTH g.bufs /\ len + off <= LENGTH (EL b g.bufs) ==>
   chan_rep gr (g with bufs := LUPDATE (put_words off (words_of f a len) (EL b g.bufs)) b g.bufs)
     (put_cells (ix ly.bw (off + boff g.bufs b)) 0 (GENLIST (\c. w2w (get_word f (a + 4 * c))) len) M) gb ly
Proof
  strip_tac >> drule geom_regs1 >> strip_tac >> imp_res_tac boff_le >>
  `MAP LENGTH (LUPDATE (put_words off (words_of f a len) (EL b g.bufs)) b g.bufs) = MAP LENGTH g.bufs` by
    (irule lupdate_lengths >> fs[put_words_length]) >>
  `!b'. boff (LUPDATE (put_words off (words_of f a len) (EL b g.bufs)) b g.bufs) b' = boff g.bufs b'` by fs[boff_def, MAP_TAKE] >>
  `buf_words (g with bufs := LUPDATE (put_words off (words_of f a len) (EL b g.bufs)) b g.bufs) = buf_words g` by
    simp[buf_words_def] >>
  `kernels_cells (g with bufs := LUPDATE (put_words off (words_of f a len) (EL b g.bufs)) b g.bufs) = kernels_cells g` by
    simp[kernels_cells_def] >>
  fs[chan_rep_def, EL_LUPDATE] >> rw[] >> TRY (other_tac >> NO_TAC) >>
  FIRST (map (fn t => t >> NO_TAC) [
    simp[put_words_length] >> other_tac,
    Cases_on `off <= i /\ i < off + len`
    >- (`ix ly.bw (i + boff g.bufs b) = ix ly.bw ((off + boff g.bufs b) + (i - off))` by simp[] >> pop_assum SUBST1_TAC >>
        DEP_REWRITE_TAC[Q.INST [`n` |-> `gr.max_words`] put_cells_ix_at] >> fs[buf_words_def, put_words_length] >>
        simp[put_words_def, words_of_def, EL_GENLIST])
    >- (`EL i (put_words off (words_of f a len) (EL b g.bufs)) = EL i (EL b g.bufs)` by
          fs[put_words_def, words_of_def, EL_GENLIST, put_words_length] >>
        fs[put_words_length] >> other_tac),
    `!c. c < len ==> boff g.bufs b' + i <> c + (off + boff g.bufs b)` by
      (rpt strip_tac >> qspecl_then [`b'`, `g.bufs`, `b`, `i`, `off + c`] mp_tac
         (Q.GENL [`b1`, `bufs`, `b2`, `i1`, `i2`] boff_disj) >> simp[]) >> imp_res_tac boff_le >> other_tac,
    irule load_at_frame >> qexists_tac `M` >> reverse conj_tac >- fs[] >>
      imp_res_tac koff_le >> fs[kernels_cells_def] >> rw[ix_ix] >> other_tac,
    irule frame_rep_frame >> qexists_tac `M` >> rw[] >> TRY (other_tac >> NO_TAC) >> res_tac >> other_tac])
QED

(* Upload b, off: len words from host byte a into buffer b from word off; NoBuffer or OutOfRange as chan_step says. The host's range
   is checked by the caller. *)
Theorem upload_correct:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  t.locals = FEMPTY |+ («g», ValWord gb) |+ («b», ValWord (n2w b)) |+ («off», ValWord (n2w off)) |+ («a», ValWord (pa + n2w a)) |+
             («len», ValWord (n2w len)) /\
  b < 2 ** 24 /\ off < 2 ** 32 /\ a + 4 * len <= h.size /\ 2 * len + 2 <= t.clock ==>
  ?ck M'. evaluate (chan_upload_body, (t : (64, 'ffi) panSem$state)) =
            (SOME (Return (ValWord (reply_word (FST (chan_step gr (Upload b off a len) (h, g)))))),
             t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
          FST (SND (chan_step gr (Upload b off a len) (h, g))) = h /\
          chan_rep gr (SND (SND (chan_step gr (Upload b off a len) (h, g)))) M' gb ly /\ gframe gr ly gb t.memory M' /\
          M' (ix gb 0) = t.memory (ix gb 0)
Proof
  strip_tac >> drule geom_regs1 >> strip_tac >> fs[host_rep_def] >>
  `gr.max_words < 2 ** 61 /\ gr.max_buffers < 2 ** 61 /\ len < 2 ** 62` by fs[] >>
  simp[chan_step_def] >> Cases_on `b < LENGTH g.bufs` >> simp[] >>
  unfold_rep >> simp([chan_upload_body_def] @ evs2) >>
  `LENGTH g.bufs <= gr.max_buffers /\ buf_words g <= gr.max_words` by fs[chan_rep_def] >>
  `b MOD 18446744073709551616 = b /\ LENGTH g.bufs MOD 18446744073709551616 = LENGTH g.bufs` by fs[]
  >| [
   `ly.bt + n2w (16 * b) IN t.memaddrs /\ ly.bt + n2w (16 * b) + 8w IN t.memaddrs` by
     (qpat_x_assum `!i. i < 2 * gr.max_buffers ==> ix ly.bt i IN _`
        (fn th => mp_tac (Q.SPEC `2 * b` th) >> mp_tac (Q.SPEC `2 * b + 1` th)) >>
      simp[ix_def, GSYM word_add_n2w, LEFT_ADD_DISTRIB]) >>
   `boff g.bufs b + LENGTH (EL b g.bufs) <= buf_words g` by (imp_res_tac boff_le >> fs[buf_words_def]) >>
   `LENGTH (EL b g.bufs) MOD 18446744073709551616 = LENGTH (EL b g.bufs) /\
    (len + off) MOD 18446744073709551616 = len + off` by fs[] >>
   `t.memory (n2w (16 * b) + ly.bt) = Word (ix ly.bw (boff g.bufs b)) /\
    t.memory (n2w (16 * b) + ly.bt + 8w) = Word (n2w (LENGTH (EL b g.bufs)))` by
     (rewrite_tac[ix_n2, ix_n3] >> qpat_x_assum `chan_rep _ _ _ _ _` mp_tac >> simp[chan_rep_def]) >>
   rpt (CHANGED_TAC (fs evs2)) >> Cases_on `len + off <= LENGTH (EL b g.bufs)` >> fs[]
   >| [
    rpt (CHANGED_TAC (fs evs2)) >> rewrite_tac[ix_off] >>
    DEP_ONCE_REWRITE_TAC[Q.INST [`iv` |-> `«i»`, `nv` |-> `«len»`, `dv` |-> `«d»`, `wv` |-> `«w»`,
                  `ae` |-> `Op Add [Var Local «a»; Shift Lsl (Var Local «i») (Const 2w)]`,
                  `d` |-> `ix ly.bw (boff g.bufs b + off)`, `A` |-> `\c. pa + n2w (a + 4 * c)`, `f` |-> `(h : host).mem`,
                  `Q` |-> `\c. a + 4 * c`] (Q.SPECL [`len`, `0`] rd_loop)] >>
    rpt conj_tac >> TRY (simp[FLOOKUP_UPDATE] >> NO_TAC) >> TRY (EVAL_TAC >> NO_TAC) >> TRY (fs[] >> NO_TAC)
    >| [
     rpt strip_tac >> fs (pss @ [FLOOKUP_UPDATE, shl2, add_assoc_n2w]),
     rpt strip_tac >> fs [add_assoc_n2w],
     rpt strip_tac >> simp[ix_add] >> fs[] >>
     qpat_x_assum `byte_align _ = _` (fn th => assume_tac (REWRITE_RULE [eq1, ix_off] th)) >>
     asm_with ["in_gpu", "h.mem"] (fn th => mp_tac (Q.SPEC `a + 4 * c + q` th)) >> impl_tac >- fs[] >> strip_tac >>
     qpat_x_assum `~in_gpu _ _ _ _` mp_tac >> qpat_x_assum `byte_align _ = _` SUBST1_TAC >> simp[in_gpu_regs] >> fs[],
     rpt strip_tac >> simp[ix_add] >> qpat_x_assum `!i. i < gr.max_words ==> ix ly.bw i IN _` irule >> fs[],
     qexistsl_tac [`t.clock - 2 * len`,
       `put_cells (ix ly.bw (boff g.bufs b + off)) 0 (GENLIST (\c. w2w (get_word h.mem (a + 4 * c))) len) t.memory`] >>
     simp[reply_word_def, state_component_equality, DOMSUB_FUPDATE_THM, FUPDATE_EQ] >>
     conj_tac >- (irule upload_rep >> fs[] >> metis_tac[]) >>
     conj_tac >- (irule gframe_put_cells >> simp[gframe_refl] >> rpt strip_tac >> simp[in_gpu_regs] >> fs[buf_words_def]) >>
     other_tac],
    rpt (CHANGED_TAC (fs (tail_refused_codes :: evs2))) >>
    qexistsl_tac [`t.clock - 1`, `t.memory`] >> simp[state_component_equality, reply_word_def, gframe_refl]],
   rpt (CHANGED_TAC (fs (tail_refused_codes :: evs2))) >>
   qexistsl_tac [`t.clock - 1`, `t.memory`] >> simp[state_component_equality, reply_word_def, gframe_refl]]
QED

(* ---- Download ---- *)

val geom_apart1 = DISCH ``gpu_geom gr ly gb dm`` (LIST_CONJ (map UNDISCH (CONJUNCTS geom_apart)));

(* The representation reads only the GPU's cells, and not cell 0, where a call leaves how many bytes it answered. *)
Theorem chan_rep_agree:
  gpu_geom gr ly gb dm /\ chan_rep gr g M gb ly /\ (!x. in_gpu gr ly gb x /\ x <> ix gb 0 ==> M' x = M x) ==>
  chan_rep gr g M' gb ly
Proof
  strip_tac >> drule geom_regs1 >> drule geom_apart1 >> rpt strip_tac >>
  `!k. 0 < k /\ k < 26 ==> M' (ix gb k) = M (ix gb k)` by (rpt strip_tac >> first_x_assum irule >> simp[in_gpu_regs]) >>
  fs[chan_rep_def] >>
  `(!i. i < 2 * gr.max_buffers ==> M' (ix ly.bt i) = M (ix ly.bt i)) /\ (!i. i < gr.max_words ==> M' (ix ly.bw i) = M (ix ly.bw i)) /\
   (!i. i < gr.max_kernels ==> M' (ix ly.kt i) = M (ix ly.kt i)) /\
   (!i. i < gr.max_kernel_cells + ly.sl ==> M' (ix ly.kr i) = M (ix ly.kr i)) /\
   (!i. i < gr.max_words ==> M' (ix ly.fw i) = M (ix ly.fw i))` by
    (rpt conj_tac >> rpt strip_tac >> first_x_assum irule >> simp[in_gpu_regs] >> fs[]) >>
  imp_res_tac boff_le >> rpt strip_tac >> fs[buf_words_def]
  >| [imp_res_tac boff_le >> fs[buf_words_def],
      irule load_at_frame >> qexists_tac `M` >> reverse conj_tac >- fs[] >> imp_res_tac koff_le >> fs[kernels_cells_def] >> rw[ix_ix],
      irule frame_rep_frame >> qexists_tac `M` >> rw[] >> res_tac >> fs[]]
QED

Theorem mlb_word:
  mem_load_byte M dm be x = SOME v ==> byte_align x IN dm /\ ?w. M (byte_align x) = Word w
Proof
  rw[mem_load_byte_def] >> every_case_tac >> fs[]
QED

Theorem w2w32[local]:
  w2w (w2w (x : word32) : word64) = x
Proof
  blastLib.BBLAST_TAC
QED

Theorem pa_ne[local]:
  j < 2 ** 62 /\ k < 2 ** 62 /\ j <> k ==> (pa : word64) + n2w j <> pa + n2w k
Proof
  rw[addressTheory.WORD_EQ_ADD_CANCEL] >> fs[]
QED

Theorem split4[local]:
  (a:num) <= j /\ j < a + 4 * len ==> ?c q. c < len /\ q < 4 /\ j = a + (4 * c + q)
Proof
  strip_tac >> qexistsl_tac [`(j - a) DIV 4`, `(j - a) MOD 4`] >> simp[DIV_LT_X] >>
  qspec_then `4` mp_tac DIVISION >> simp[] >> disch_then (qspec_then `j - a` mp_tac) >> simp[]
QED

Theorem divmod4[local]:
  q < 4 ==> (4 * c + q) DIV 4 = c /\ (4 * c + q) MOD 4 = q
Proof
  strip_tac >> `4 * c + q = c * 4 + q` by simp[] >> pop_assum SUBST1_TAC >> simp[DIV_MULT, MOD_MULT]
QED

(* A host byte's word: addressable, a word, and not the GPU's. *)
val host_tac = asm_with ["in_gpu", "h.mem"] (fn th => mp_tac (Q.SPEC `a + (4 * c + q)` th)) >> impl_tac >- fs[] >>
               disch_then strip_assume_tac >> imp_res_tac mlb_word >> fs[] >> metis_tac[];
val clash2_tac = qpat_x_assum `~in_gpu _ _ _ _` mp_tac >> qpat_x_assum `byte_align _ = _` SUBST1_TAC >> asm_rewrite_tac[];

(* Download b, off: len words of buffer b from word off, as bytes from host byte a; the instance's memory changes only there and
   in the GPU's cells, and the block's cell 0 holds the bytes answered. *)
Theorem download_correct:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  t.locals = FEMPTY |+ («g», ValWord gb) |+ («b», ValWord (n2w b)) |+ («off», ValWord (n2w off)) |+ («y», ValWord (pa + n2w a)) |+
             («len», ValWord (n2w len)) /\
  b < 2 ** 24 /\ off < 2 ** 32 /\ a + 4 * len <= h.size /\ 2 * len + 2 <= t.clock ==>
  ?ck M'. evaluate (chan_download_body, (t : (64, 'ffi) panSem$state)) =
            (SOME (Return (ValWord (reply_word (FST (chan_step gr (Download b off a len) (h, g)))))),
             t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
          chan_rep gr (SND (SND (chan_step gr (Download b off a len) (h, g)))) M' gb ly /\
          host_rep gr ly gb M' t.memaddrs t.be pa (FST (SND (chan_step gr (Download b off a len) (h, g)))) /\
          (FST (chan_step gr (Download b off a len) (h, g)) = Ok ==> M' gb = Word (n2w (4 * len))) /\
          (FST (chan_step gr (Download b off a len) (h, g)) <> Ok ==> M' gb = t.memory gb) /\
          !x. ~in_gpu gr ly gb x /\ (!j. j < h.size ==> x <> byte_align (pa + n2w j)) ==> M' x = t.memory x
Proof
  strip_tac >> drule geom_regs1 >> strip_tac >> fs[host_rep_def] >>
  `gr.max_words < 2 ** 61 /\ gr.max_buffers < 2 ** 61 /\ len < 2 ** 62` by fs[] >>
  simp[chan_step_def] >> Cases_on `b < LENGTH g.bufs` >> simp[] >>
  unfold_rep >> simp([chan_download_body_def] @ evs2) >>
  `LENGTH g.bufs <= gr.max_buffers /\ buf_words g <= gr.max_words` by fs[chan_rep_def] >>
  `b MOD 18446744073709551616 = b /\ LENGTH g.bufs MOD 18446744073709551616 = LENGTH g.bufs` by fs[]
  >| [
   `ly.bt + n2w (16 * b) IN t.memaddrs /\ ly.bt + n2w (16 * b) + 8w IN t.memaddrs` by
     (qpat_x_assum `!i. i < 2 * gr.max_buffers ==> ix ly.bt i IN _`
        (fn th => mp_tac (Q.SPEC `2 * b` th) >> mp_tac (Q.SPEC `2 * b + 1` th)) >>
      simp[ix_def, GSYM word_add_n2w, LEFT_ADD_DISTRIB]) >>
   `boff g.bufs b + LENGTH (EL b g.bufs) <= buf_words g` by (imp_res_tac boff_le >> fs[buf_words_def]) >>
   `LENGTH (EL b g.bufs) MOD 18446744073709551616 = LENGTH (EL b g.bufs) /\
    (len + off) MOD 18446744073709551616 = len + off` by fs[] >>
   `t.memory (n2w (16 * b) + ly.bt) = Word (ix ly.bw (boff g.bufs b)) /\
    t.memory (n2w (16 * b) + ly.bt + 8w) = Word (n2w (LENGTH (EL b g.bufs)))` by
     (rewrite_tac[ix_n2, ix_n3] >> qpat_x_assum `chan_rep _ _ _ _ _` mp_tac >> simp[chan_rep_def]) >>
   rpt (CHANGED_TAC (fs evs2)) >> Cases_on `len + off <= LENGTH (EL b g.bufs)` >> fs[]
   >| [
    rpt (CHANGED_TAC (fs evs2)) >> rewrite_tac[ix_off] >>
    qmatch_goalsub_abbrev_tac `evaluate (While _ _, st)` >>
    qspecl_then [`len`, `0`, `st`] mp_tac
      (Q.INST [`iv` |-> `«i»`, `nv` |-> `«len»`, `yv` |-> `«y»`, `sv` |-> `«s»`, `zv` |-> `«z»`, `y` |-> `pa + n2w a`,
               `l1` |-> `«(161:8 162:11)»`, `l2` |-> `«(162:4 162:11)»`,
               `s` |-> `ix ly.bw (boff g.bufs b + off)`, `V` |-> `\c. w2w (EL (off + c) (EL b g.bufs))`] wr_loop) >>
    impl_tac >- (
      simp[Abbr `st`, FLOOKUP_UPDATE] >> rpt conj_tac >> TRY (EVAL_TAC >> NO_TAC) >> TRY (fs[] >> NO_TAC) >>
      FIRST (map (fn t => t >> NO_TAC) [
        rpt strip_tac >> rewrite_tac[ix_off] >>
          TRY (qpat_x_assum `!i. i < gr.max_words ==> ix ly.bw i IN _` irule >> fs[] >> NO_TAC) >>
          `ix ly.bw (off + boff g.bufs b + c) = ix ly.bw (boff g.bufs b + (c + off))` by simp[] >> pop_assum SUBST1_TAC >>
          qpat_x_assum `chan_rep _ _ _ _ _` mp_tac >> rewrite_tac[chan_rep_def] >> strip_tac >>
          asm_with ["Word (w2w"] (qspec_then `b` mp_tac) >> simp[],
        rpt strip_tac >> rewrite_tac[add_assoc_n2w] >> host_tac,
        rpt strip_tac >> qpat_x_assum `byte_align _ = _` (assume_tac o REWRITE_RULE [add_assoc_n2w, ix_off]) >>
          `in_gpu gr ly gb (ix ly.bw (off + boff g.bufs b + c'))` by (simp[in_gpu_regs] >> fs[]) >>
          asm_with ["in_gpu", "h.mem"] (fn th => mp_tac (Q.SPEC `a + (4 * c + q)` th)) >> impl_tac >- fs[] >>
          rpt strip_tac >> TRY (fs[] >> NO_TAC) >> clash2_tac])) >>
    disch_then (qx_choose_then `M2` strip_assume_tac) >> qpat_x_assum `evaluate _ = _` SUBST1_TAC >>
    simp[Abbr `st`] >> rpt (CHANGED_TAC (fs (shl2 :: evs2))) >>
    qexistsl_tac [`t.clock - 2 * len`, `(gb =+ Word (n2w (4 * len))) M2`] >>
    simp[reply_word_def, combinTheory.APPLY_UPDATE_THM, state_component_equality] >>
    `ix gb 0 = gb` by simp[ix_def] >>
    `in_gpu gr ly gb gb` by (qspec_then `0` mp_tac (CONJUNCT1 in_gpu_regs) >> simp[ix_def]) >>
    `!j. j < h.size ==> byte_align (pa + n2w j) <> gb` by
      (rpt strip_tac >> asm_with ["in_gpu", "h.mem"] (qspec_then `j` mp_tac) >> impl_tac >- fs[] >> strip_tac >>
       qpat_x_assum `~in_gpu _ _ _ (byte_align _)` mp_tac >> asm_rewrite_tac[]) >>
    rpt conj_tac
    >- (irule chan_rep_agree >> conj_tac >- (qexists_tac `t.memaddrs` >> fs[]) >> qexists_tac `t.memory` >>
        simp[combinTheory.APPLY_UPDATE_THM] >> rpt strip_tac >> `x <> gb` by (strip_tac >> fs[]) >> simp[] >>
        first_x_assum irule >> rpt strip_tac >>
        qpat_x_assum `x = _` (fn th => qpat_x_assum `in_gpu _ _ _ x` (assume_tac o REWRITE_RULE [th, add_assoc_n2w])) >>
        asm_with ["in_gpu", "h.mem"] (qspec_then `a + (4 * c + q)` mp_tac) >> impl_tac >- fs[] >> strip_tac >> fs[])
    >- (rpt strip_tac >>
        `byte_align (pa + n2w j) <> gb` by (asm_with ["byte_align (pa + n2w j) ≠ gb"] (fn th => irule th) >> first_assum ACCEPT_TAC) >>
        simp[mlb_upd, put_bytes_def] >> Cases_on `a <= j /\ j < a + 4 * len` >> simp[]
        >| [`?c q. c < len /\ q < 4 /\ j = a + (4 * c + q)` by (irule split4 >> fs[]) >> fs[] >> rveq >>
            simp[divmod4, LESS_DIV_EQ_ZERO] >>
            asm_with ["mem_load_byte M2", "byte (w2w"] (fn th => assume_tac (REWRITE_RULE [add_assoc_n2w] (SPECL [``c:num``, ``q:num``] th))) >>
            rfs[w2w32, EL_TAKE, EL_DROP, divmod4, LESS_DIV_EQ_ZERO],
            asm_with ["mem_load_byte M2", "mem_load_byte t.memory"] (qspec_then `pa + n2w j` mp_tac) >>
            impl_tac >- (rpt strip_tac >> pop_assum mp_tac >> rewrite_tac[add_assoc_n2w] >> irule pa_ne >> fs[]) >>
            disch_then SUBST1_TAC >> asm_with ["in_gpu", "h.mem"] (qspec_then `j` mp_tac) >> simp[]])
    >- (rpt strip_tac >> `gb <> x` by (strip_tac >> fs[]) >> simp[] >>
        asm_with ["M2 a' = t.memory a'"] irule >> rpt strip_tac >>
        asm_with ["x ≠ byte_align (pa + n2w j)"] (qspec_then `a + (4 * c + q)` mp_tac) >> impl_tac >- fs[] >>
        rewrite_tac[add_assoc_n2w] >> fs[] >>
        first_x_assum (qspec_then `a + (4 * c + q)` mp_tac) >> impl_tac >- fs[] >> rewrite_tac[add_assoc_n2w])
   ,
    rpt (CHANGED_TAC (fs (tail_refused_codes :: evs2))) >>
    qexistsl_tac [`t.clock - 1`, `t.memory`] >> simp[state_component_equality, reply_word_def] >> fs[host_rep_def]
   ],
    rpt (CHANGED_TAC (fs (tail_refused_codes :: evs2))) >>
    qexistsl_tac [`t.clock - 1`, `t.memory`] >> simp[state_component_equality, reply_word_def] >> fs[host_rep_def]
  ]
QED

(* ---- Present ---- *)

Theorem ix0[local]:
  ix b 0 = b
Proof
  simp[ix_def]
QED

val pr_cell = rpt IF_CASES_TAC >> TRY (fs[buf_words_def] >> clash_tac >> NO_TAC) >> other_tac;

Theorem present_rep:
  chan_rep gr g M gb ly /\ gpu_geom gr ly gb dm /\ b < LENGTH g.bufs /\ HH * WW <= LENGTH (EL b g.bufs) ==>
  chan_rep gr (g with frame := SOME (WW, HH, TAKE (HH * WW) (EL b g.bufs)))
    ((gb + 176w =+ Word (n2w HH)) ((gb + 168w =+ Word (n2w WW)) ((gb + 160w =+ Word 1w)
         (put_cells ly.fw 0 (GENLIST (\c. w2w (EL c (EL b g.bufs))) (HH * WW)) M)))) gb ly
Proof
  strip_tac >> drule geom_regs1 >> strip_tac >> imp_res_tac boff_le >>
  rewrite_tac[ix_lits] >> `ly.fw = ix ly.fw 0` by simp[ix0] >> pop_assum (fn th => once_rewrite_tac[th]) >>
  fs[chan_rep_def, combinTheory.APPLY_UPDATE_THM, frame_rep_def] >> rw[] >> TRY (other_tac >> NO_TAC) >>
  FIRST (map (fn t => t >> NO_TAC) [
    `kernels_cells (g with frame := SOME (WW, HH, TAKE (HH * WW) (EL b g.bufs))) = kernels_cells g` by simp[kernels_cells_def] >>
      fs[] >> TRY (other_tac >> NO_TAC),
    `b' < LENGTH g.bufs` by fs[] >> imp_res_tac boff_le >> pr_cell,
    irule load_at_frame >> qexists_tac `M` >> reverse conj_tac >- fs[] >> imp_res_tac koff_le >> fs[kernels_cells_def] >>
      rw[ix_ix, combinTheory.APPLY_UPDATE_THM] >> pr_cell,
    `ix ly.fw i = ix ly.fw (0 + i)` by simp[] >> pop_assum SUBST1_TAC >>
      DEP_REWRITE_TAC[Q.INST [`n` |-> `gr.max_words`] put_cells_ix_at] >> fs[buf_words_def, EL_TAKE]])
QED

(* Present b: the image is buffer b's first w * h words, w and h the two words from host byte a; NoBuffer, or BadShape when the buffer
   is too short. *)
Theorem present_correct:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  t.locals = FEMPTY |+ («g», ValWord gb) |+ («b», ValWord (n2w b)) |+ («a», ValWord (pa + n2w a)) /\
  b < 2 ** 24 /\ a + 8 <= h.size /\ w2n (get_word h.mem a) * w2n (get_word h.mem (a + 4)) + 4 <= t.clock ==>
  ?ck M'. evaluate (chan_present_body, (t : (64, 'ffi) panSem$state)) =
            (SOME (Return (ValWord (reply_word (FST (chan_step gr (Present b (w2n (get_word h.mem a)) (w2n (get_word h.mem (a + 4)))) (h, g)))))),
             t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
          FST (SND (chan_step gr (Present b (w2n (get_word h.mem a)) (w2n (get_word h.mem (a + 4)))) (h, g))) = h /\
          chan_rep gr (SND (SND (chan_step gr (Present b (w2n (get_word h.mem a)) (w2n (get_word h.mem (a + 4)))) (h, g)))) M' gb ly /\
          gframe gr ly gb t.memory M' /\ M' (ix gb 0) = t.memory (ix gb 0)
Proof
strip_tac >> drule geom_regs1 >> strip_tac >> fs[host_rep_def] >>
  `gr.max_words < 2 ** 61 /\ gr.max_buffers < 2 ** 61` by fs[] >>
  `!i. i < 8 ==> mem_load_byte t.memory t.memaddrs t.be (pa + n2w a + n2w i) = SOME (h.mem (a + i))` by
    (rpt strip_tac >> rewrite_tac[add_assoc_n2w] >> asm_with ["in_gpu", "h.mem"] (qspec_then `a + i` mp_tac) >> simp[]) >>
  `!i. i < 4 ==> mem_load_byte t.memory t.memaddrs t.be (pa + n2w a + 4w + n2w i) = SOME (h.mem (a + 4 + i))` by
    (rpt strip_tac >> `pa + n2w a + 4w + n2w i = pa + n2w a + n2w (4 + i)` by
       (rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w]) >> simp[] >>
     first_x_assum (qspec_then `4 + i` mp_tac) >> simp[]) >>
  simp[chan_step_def] >> unfold_rep >> simp([chan_present_body_def] @ evs2) >>
  DEP_ONCE_REWRITE_TAC[Q.INST [`f` |-> `(h : host).mem`, `q` |-> `a`, `x` |-> `pa + n2w a`] call_rdw] >>
  conj_tac >- (simp evs2 >> fs[]) >>
  simp evs2 >>
  DEP_ONCE_REWRITE_TAC[Q.INST [`f` |-> `(h : host).mem`, `q` |-> `a + 4`, `x` |-> `pa + n2w a + 4w`] call_rdw] >>
  conj_tac >- (simp evs2 >> fs[]) >>
  simp evs2 >>
qabbrev_tac `WW = w2n (get_word (h : host).mem a)` >> qabbrev_tac `HH = w2n (get_word (h : host).mem (a + 4))` >>
  `WW < 2 ** 32 /\ HH < 2 ** 32` by (unabbrev_all_tac >> simp[w2n_lt] >> metis_tac[w2n_lt, dimword_32]) >>
  `WW * HH < 2 ** 64` by (`WW * HH <= (2 ** 32 - 1) * (2 ** 32 - 1)` by (irule LESS_MONO_MULT2 >> fs[]) >> fs[]) >>
  `(w2w (get_word (h : host).mem a) : word64) = n2w WW /\ (w2w (get_word (h : host).mem (a + 4)) : word64) = n2w HH` by
    simp[Abbr `WW`, Abbr `HH`, w2w_def] >>
  `LENGTH g.bufs <= gr.max_buffers /\ buf_words g <= gr.max_words` by fs[chan_rep_def] >>
  `b MOD 18446744073709551616 = b /\ LENGTH g.bufs MOD 18446744073709551616 = LENGTH g.bufs /\
   (WW * HH) MOD 18446744073709551616 = WW * HH` by fs[] >>
  simp[word_mul_n2w] >> Cases_on `b < LENGTH g.bufs` >> simp[] >> rpt (CHANGED_TAC (fs (word_mul_n2w :: evs2)))
  >| [
`ly.bt + n2w (16 * b) IN t.memaddrs /\ ly.bt + n2w (16 * b) + 8w IN t.memaddrs` by
     (qpat_x_assum `!i. i < 2 * gr.max_buffers ==> ix ly.bt i IN _`
        (fn th => mp_tac (Q.SPEC `2 * b` th) >> mp_tac (Q.SPEC `2 * b + 1` th)) >>
      simp[ix_def, GSYM word_add_n2w, LEFT_ADD_DISTRIB]) >>
   `boff g.bufs b + LENGTH (EL b g.bufs) <= buf_words g` by (imp_res_tac boff_le >> fs[buf_words_def]) >>
   `LENGTH (EL b g.bufs) MOD 18446744073709551616 = LENGTH (EL b g.bufs)` by fs[] >>
   `t.memory (n2w (16 * b) + ly.bt) = Word (ix ly.bw (boff g.bufs b)) /\
    t.memory (n2w (16 * b) + ly.bt + 8w) = Word (n2w (LENGTH (EL b g.bufs)))` by
     (rewrite_tac[ix_n2, ix_n3] >> qpat_x_assum `chan_rep _ _ _ _ _` mp_tac >> simp[chan_rep_def]) >>
   rpt (CHANGED_TAC (fs (word_mul_n2w :: evs2))) >> Cases_on `WW * HH <= LENGTH (EL b g.bufs)` >> fs[] >>
   rpt (CHANGED_TAC (fs (word_mul_n2w :: evs2)))
   >| [
DEP_ONCE_REWRITE_TAC[Q.INST [`iv` |-> `«i»`, `nv` |-> `«n»`, `frv` |-> `«fr»`, `sv` |-> `«s»`, `fr` |-> `gb + 184w`,
       `s` |-> `ix ly.bw (boff g.bufs b)`, `D` |-> `ly.fw`, `V` |-> `\c. w2w (EL c (EL b g.bufs))`]
       (Q.SPECL [`HH * WW`, `0`] cp_loop)] >>
   rpt conj_tac >> TRY (simp[FLOOKUP_UPDATE] >> NO_TAC) >> TRY (EVAL_TAC >> NO_TAC) >> TRY (fs[] >> NO_TAC)
    >| [rpt gen_tac >> strip_tac >> rewrite_tac[ix_add] >> rewrite_tac[GSYM ix_def] >> simp[ix_lits] >> rpt conj_tac >>
       TRY (`c + boff g.bufs b = boff g.bufs b + c` by simp[] >> pop_assum SUBST1_TAC >>
            qpat_x_assum `chan_rep _ _ _ _ _` mp_tac >> rewrite_tac[chan_rep_def] >> strip_tac >>
            asm_with ["Word (w2w"] (qspec_then `b` mp_tac) >> fs[] >> NO_TAC) >>
       strip_tac >> fs[buf_words_def] >> clash_tac,
     rpt strip_tac >> qpat_x_assum `_ = _` (assume_tac o REWRITE_RULE [GSYM ix_def] o REWRITE_RULE [ix_add]) >>
       fs[buf_words_def] >> clash_tac,
     rpt (CHANGED_TAC (fs (word_mul_n2w :: evs2))) >>
       qexistsl_tac [`t.clock - (HH * WW + 2)`, `(gb + 176w =+ Word (n2w HH)) ((gb + 168w =+ Word (n2w WW)) ((gb + 160w =+ Word 1w)
         (put_cells ly.fw 0 (GENLIST (\c. w2w (EL c (EL b g.bufs))) (HH * WW)) t.memory)))`] >>
       simp[reply_word_def, state_component_equality] >>
       conj_tac >- (irule present_rep >> fs[] >> metis_tac[]) >>
       rewrite_tac[ix_lits] >> `ly.fw = ix ly.fw 0` by simp[ix0] >> pop_assum (fn th => once_rewrite_tac[th]) >>
       conj_tac >- rpt (FIRST [MATCH_ACCEPT_TAC gframe_refl,
                   match_mp_tac gframe_upd >> reverse conj_tac >- (simp[in_gpu_regs] >> NO_TAC),
                   match_mp_tac gframe_put_cells >> simp[gframe_refl] >> rpt strip_tac >> simp[in_gpu_regs] >> fs[] >> NO_TAC]) >>
       gb0_tac >> TRY other_tac],
    rpt (CHANGED_TAC (fs (tail_refused_codes :: word_mul_n2w :: evs2))) >>
     qexistsl_tac [`t.clock - 3`, `t.memory`] >> simp[state_component_equality, reply_word_def, gframe_refl]],
   rpt (CHANGED_TAC (fs (tail_refused_codes :: word_mul_n2w :: evs2))) >>
     qexistsl_tac [`t.clock - 3`, `t.memory`] >> simp[state_component_equality, reply_word_def, gframe_refl]]
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanOps");
