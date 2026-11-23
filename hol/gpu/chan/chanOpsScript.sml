(* chan.pnk's operations against chan_step, each on the GPU block chan_rep describes: the reply, the GPU state after, and nothing
   outside the GPU's cells changed (gframe). *)
Theory chanOps
Ancestors
  panSem panLang panProps gpuMachine gpuRep gpuLoad gpuSwp gpuChannel gpuSys chanProg chanBytes chanLoops chanLoad chanRep
Libs
  preamble wordsLib gpuTacsLib chanTacsLib chanRepLib

val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flatten_def];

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
Theorem create_correct:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\
  t.locals = FEMPTY |+ («g», ValWord gb) |+ («n», ValWord (n2w n)) /\ n < 2 ** 56 /\ n + 1 <= t.clock ==>
  ?ck M'. evaluate (chan_create_body, (t : (64, 'ffi) panSem$state)) =
            (SOME (Return (ValWord (reply_word (FST (chan_step gr (Create n) (h, g)))))),
             t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
          FST (SND (chan_step gr (Create n) (h, g))) = h /\
          chan_rep gr (SND (SND (chan_step gr (Create n) (h, g)))) M' gb ly /\ gframe gr ly gb t.memory M'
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
  conj_tac >- (irule create_rep >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[] >> metis_tac[]) >> gframe_tac) >>
  unfold_rep >> simp([chan_create_body_def] @ evs2) >>
  `gr.max_words MOD 18446744073709551616 = gr.max_words /\ (n + buf_words g) MOD 18446744073709551616 = n + buf_words g /\
   gr.max_buffers MOD 18446744073709551616 = gr.max_buffers /\ LENGTH g.bufs MOD 18446744073709551616 = LENGTH g.bufs` by fs[] >>
  rpt (CHANGED_TAC (fs evs2)) >> Cases_on `gr.max_words < n + buf_words g` >> fs[] >>
  rpt (CHANGED_TAC (fs (tail_refused_codes :: evs2))) >>
  qexistsl_tac [`t.clock - 1`, `t.memory`] >> simp[state_component_equality, reply_word_def, gframe_refl]
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanOps");
