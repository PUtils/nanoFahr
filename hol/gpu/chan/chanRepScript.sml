(* The GPU block: what chan.pnk's cells at g hold for a GPU state of chan_step (chan_rep), and where its regions are (gpu_geom). The
   regions are a list of bases and sizes in cells, each addressable and apart from every other, so that an operation's stores to one
   leave the rest, and anything outside them, as they were. *)
Theory chanRep
Ancestors
  gpuMachine gpuRep gpuLoad gpuChannel chanLoad
Libs
  preamble wordsLib

(* Where the regions are, beside the block's own 26 cells: the buffer table and words, the kernel table and region (with the slack
   after it), the staging, a dispatch's control block, buffer table and bounds, the image's words and a dispatch's working space. *)
Datatype:
  glay = <| bt : word64 ; bw : word64 ; kt : word64 ; kr : word64 ; sl : num ; sw : word64 ; nsw : num ; cb : word64 ;
            cbt : word64 ; cbd : word64 ; fw : word64 ; sr : word64 |>
End

Definition regions_def:
  regions gr ly (gb : word64) =
    [(gb, 26n); (ly.bt, 2 * gr.max_buffers); (ly.bw, gr.max_words); (ly.kt, gr.max_kernels);
     (ly.kr, gr.max_kernel_cells + ly.sl); (ly.sw, ly.nsw); (ly.cb, 25); (ly.cbt, 2 * ly.nsw); (ly.cbd, ly.nsw);
     (ly.fw, gr.max_words); (ly.sr, gr.max_scratch)]
End

(* A cell of the GPU. *)
Definition in_gpu_def:
  in_gpu gr ly gb x <=> ?b n i. MEM (b, n) (regions gr ly gb) /\ i < n /\ x = ix b i
End

(* Every region addressable, none wrapping past the top of memory, none at 0, and no two sharing a cell; and the limits the program's
   word arithmetic relies on: the work at most 2^31 so srank's cap fits, the working space below 2^24 as prep's bound, and slack for
   a kernel from as many words as the staging holds. *)
Definition gpu_geom_def:
  gpu_geom gr ly gb dm <=>
    (!b n. MEM (b, n) (regions gr ly gb) ==> 0 < w2n b /\ w2n b + 8 * n < 2 ** 64 /\ !i. i < n ==> ix b i IN dm) /\
    (!p q i j. p < LENGTH (regions gr ly gb) /\ q < LENGTH (regions gr ly gb) /\ p <> q /\
               i < SND (EL p (regions gr ly gb)) /\ j < SND (EL q (regions gr ly gb)) ==>
               ix (FST (EL p (regions gr ly gb))) i <> ix (FST (EL q (regions gr ly gb))) j) /\
    gr.max_work < 2 ** 31 /\ gr.max_scratch < 2 ** 24 /\ 4 * ly.nsw + 4 <= ly.sl /\ gr.max_buffers < 2 ** 32 /\
    gr.max_kernels < 2 ** 32
End

(* Where buffer b's words start among the buffer words, and kernel i's block in the kernel region. *)
Definition boff_def:
  boff (bufs : word32 list list) b = SUM (MAP LENGTH (TAKE b bufs))
End

Definition koff_def:
  koff (ks : kernel list) i = SUM (MAP kernel_cells (TAKE i ks))
End

Definition frame_rep_def:
  frame_rep (M : word64 -> 64 word_lab) gb fw NONE = (M (ix gb 20) = Word 0w) /\
  frame_rep M gb fw (SOME (w, h, ws)) =
    (M (ix gb 20) = Word 1w /\ M (ix gb 21) = Word (n2w w) /\ M (ix gb 22) = Word (n2w h) /\
     !i. i < LENGTH (ws : word32 list) ==> M (ix fw i) = Word (w2w (EL i ws)))
End

Definition chan_rep_def:
  chan_rep gr (g : gpu) (M : word64 -> 64 word_lab) gb ly <=>
    M (ix gb 1) = Word (n2w gr.max_words) /\ M (ix gb 2) = Word (n2w gr.max_work) /\ M (ix gb 3) = Word (n2w gr.max_buffers) /\
    M (ix gb 4) = Word (n2w gr.max_kernels) /\ M (ix gb 5) = Word (n2w gr.max_kernel_cells) /\
    M (ix gb 24) = Word (n2w gr.max_scratch) /\
    M (ix gb 6) = Word (n2w (buf_words g)) /\ M (ix gb 7) = Word (n2w (LENGTH g.bufs)) /\
    M (ix gb 8) = Word (n2w (LENGTH g.kernels)) /\ M (ix gb 9) = Word (n2w (kernels_cells g)) /\
    M (ix gb 10) = Word ly.bt /\ M (ix gb 11) = Word ly.bw /\ M (ix gb 12) = Word ly.kt /\ M (ix gb 13) = Word ly.kr /\
    M (ix gb 14) = Word (n2w ly.sl) /\ M (ix gb 15) = Word ly.sw /\ M (ix gb 16) = Word (n2w ly.nsw) /\ M (ix gb 17) = Word ly.cb /\
    M (ix gb 18) = Word ly.cbt /\ M (ix gb 19) = Word ly.cbd /\ M (ix gb 23) = Word ly.fw /\ M (ix gb 25) = Word ly.sr /\
    buf_words g <= gr.max_words /\ LENGTH g.bufs <= gr.max_buffers /\ LENGTH g.kernels <= gr.max_kernels /\
    kernels_cells g <= gr.max_kernel_cells /\
    (!b. b < LENGTH g.bufs ==>
         M (ix ly.bt (2 * b)) = Word (ix ly.bw (boff g.bufs b)) /\ M (ix ly.bt (2 * b + 1)) = Word (n2w (LENGTH (EL b g.bufs))) /\
         !i. i < LENGTH (EL b g.bufs) ==> M (ix ly.bw (boff g.bufs b + i)) = Word (w2w (EL i (EL b g.bufs)))) /\
    (!i. i < LENGTH g.kernels ==>
         M (ix ly.kt i) = Word (ix ly.kr (koff g.kernels i)) /\ load_at M (ix ly.kr (koff g.kernels i)) (EL i g.kernels) /\
         ?ws. dec_kernel ws = SOME (EL i g.kernels)) /\
    frame_rep M gb ly.fw g.frame /\ (!w h ws. g.frame = SOME (w, h, ws) ==> LENGTH ws <= gr.max_words)
End

(* What an operation may change: the GPU's cells. *)
Definition gframe_def:
  gframe gr ly gb (M : word64 -> 64 word_lab) M' <=> !x. ~in_gpu gr ly gb x ==> M' x = M x
End

(* ---- Where the regions are ---- *)

val regl = map pairSyntax.dest_pair (fst (listSyntax.dest_list (rhs (concl (SPEC_ALL regions_def)))));

fun asm_with ss ttac = first_assum (fn th => let val s = term_to_string (concl th)
                                             in if List.all (fn x => String.isSubstring x s) ss then ttac th else NO_TAC end);

fun apart_pq p q =
  let val (bp, np) = List.nth (regl, p) val (bq, nq) = List.nth (regl, q)
      val pt = numSyntax.term_of_int p val qt = numSyntax.term_of_int q
  in prove(``gpu_geom gr ly gb dm ==> !i j. i < ^np /\ j < ^nq ==> (ix ^bp i = ix ^bq j <=> F)``,
       rw[gpu_geom_def] >> asm_with ["regions", "≠"] (fn th => mp_tac (SPECL [pt, qt, ``i:num``, ``j:num``] th)) >>
       strip_tac >> fs[regions_def]) end;

Theorem ix_inj:
  w2n (b : word64) + 8 * n < 2 ** 64 /\ i < n /\ j < n ==> (ix b i = ix b j <=> i = j)
Proof
  rw[ix_def, addressTheory.WORD_EQ_ADD_CANCEL] >> `8 * i < 2 ** 64 /\ 8 * j < 2 ** 64` by decide_tac >> fs[]
QED

fun reg_p p =
  let val (bp, np) = List.nth (regl, p)
  in prove(``gpu_geom gr ly gb dm ==> 0 < w2n ^bp /\ w2n ^bp + 8 * ^np < 2 ** 64 /\ (!i. i < ^np ==> ix ^bp i IN dm) /\
               (!i j. i < ^np /\ j < ^np ==> (ix ^bp i = ix ^bp j <=> i = j))``,
       rw[gpu_geom_def] >> asm_with ["MEM"] (fn th => mp_tac (SPECL [bp, np] th)) >>
       rewrite_tac[regions_def, listTheory.MEM] >> simp_tac bool_ss [] >> strip_tac >> rpt conj_tac >> TRY (fs[] >> NO_TAC) >>
       rpt strip_tac >> mp_tac (SPECL [bp, np, ``i:num``, ``j:num``] (GENL [``b:word64``, ``n:num``, ``i:num``, ``j:num``] ix_inj)) >>
       fs[]) end;

(* Any two regions apart, each as a rewrite; and each region's own facts: above 0, not wrapping, addressable, its cells distinct. In
   the order of regions: pair (p, q) for p, q < 11, p <> q, and region p. *)
Theorem geom_apart = LIST_CONJ (List.concat (List.tabulate (11, fn p =>
  List.mapPartial (fn q => if p = q then NONE else SOME (apart_pq p q)) (List.tabulate (11, fn q => q)))));

Theorem geom_regs = LIST_CONJ (List.tabulate (11, fn p => reg_p p));

(* ---- What the representation reads ---- *)

Theorem exp_at_frame[local]:
  !e a. exp_at M ro a e /\ (!x. x IN ro ==> M' x = M x) ==> exp_at M' ro a e
Proof
  Induct >> rw[exp_at_def, cell_def] >> metis_tac[]
QED

Theorem stmt_at_frame[local]:
  !s a. stmt_at M ro a s /\ (!x. x IN ro ==> M' x = M x) ==> stmt_at M' ro a s
Proof
  Induct >> rw[stmt_at_def, cell_def] >> metis_tac[exp_at_frame]
QED

Theorem load_at_frame:
  load_at M L k /\ (!j. j < kernel_cells k ==> M' (ix L j) = M (ix L j)) ==> load_at M' L k
Proof
  rw[load_at_def, kernel_cells_def, GSYM scells_eq] >>
  TRY (first_x_assum (fn th => rewrite_tac[GSYM (SIMP_RULE (srw_ss()) [] (Q.SPEC `4` th)),
                                           GSYM (SIMP_RULE (srw_ss()) [] (Q.SPEC `5` th)),
                                           GSYM (SIMP_RULE (srw_ss()) [] (Q.SPEC `6` th)),
                                           GSYM (SIMP_RULE (srw_ss()) [] (Q.SPEC `7` th))] >> fs[] >> NO_TAC)) >>
  irule stmt_at_frame >> first_assum (irule_at Any) >> rw[nodes_def] >> fs[]
QED

Theorem koff_le:
  !ks i. i < LENGTH ks ==> koff ks i + kernel_cells (EL i ks) <= SUM (MAP kernel_cells ks)
Proof
  Induct >> rw[koff_def] >> Cases_on `i` >> fs[koff_def] >> first_x_assum (qspec_then `n` mp_tac) >> simp[]
QED

Theorem boff_le:
  !bufs b. b < LENGTH bufs ==> boff bufs b + LENGTH (EL b bufs) <= SUM (MAP LENGTH bufs)
Proof
  Induct >> rw[boff_def] >> Cases_on `b` >> fs[boff_def] >> first_x_assum (qspec_then `n` mp_tac) >> simp[]
QED

Theorem ix_ix:
  ix (ix b i) j = ix b (i + j)
Proof
  rewrite_tac[ix_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB]
QED

(* The kernels' clause and the image's hold of a memory that agrees on the cells they read. *)
Theorem kernels_frame:
  (!i. i < LENGTH ks ==> M (ix kt i) = Word (ix kr (koff ks i)) /\ load_at M (ix kr (koff ks i)) (EL i ks) /\ P i) /\
  (!i. i < LENGTH ks ==> M' (ix kt i) = M (ix kt i)) /\
  (!j. j < SUM (MAP kernel_cells ks) ==> M' (ix kr j) = M (ix kr j)) ==>
  !i. i < LENGTH ks ==> M' (ix kt i) = Word (ix kr (koff ks i)) /\ load_at M' (ix kr (koff ks i)) (EL i ks) /\ P i
Proof
  rpt strip_tac >> res_tac >> fs[] >> irule load_at_frame >> first_assum (irule_at Any) >> rw[ix_ix] >>
  first_x_assum irule >> drule koff_le >> simp[]
QED

Theorem frame_rep_frame:
  frame_rep M gb fw fr /\ M' (ix gb 20) = M (ix gb 20) /\ M' (ix gb 21) = M (ix gb 21) /\ M' (ix gb 22) = M (ix gb 22) /\
  (!w h ws i. fr = SOME (w, h, ws) /\ i < LENGTH ws ==> M' (ix fw i) = M (ix fw i)) ==>
  frame_rep M' gb fw fr
Proof
  Cases_on `fr` >> rw[frame_rep_def] >> PairCases_on `x` >> fs[frame_rep_def]
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanRep");
