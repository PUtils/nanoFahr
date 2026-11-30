(* LoadKernel: chan.pnk's chan_load against chan_step. The words are staged, then load runs given the kernel cells left; a kernel
   that fits is placed where the kernels' cells end, with its table entry and the counts (loadk_rep); otherwise load runs again
   given the slack too, which tells NoRoom (a kernel) from BadKernel (not one). Each reply as chan_step gives it, the host as it
   was, and nothing outside the GPU's cells changed. *)
Theory chanKernel
Ancestors
  panSem panLang panProps gpuMachine gpuRep gpuLoad gpuLoadProg gpuSwp gpuChannel gpuSys gpuChanSpec chanProg chanBytes chanWalk
  chanLoops chanLoad chanRep chanOps
Libs
  preamble wordsLib blastLib gpuTacsLib chanTacsLib chanRepLib proofManagerLib

val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flatten_def];
fun has_c c tm = can (find_term (fn x => same_const x c)) tm;
fun eval_hyp ttac = first_assum (fn th => if is_forall (concl th) andalso has_c ``panSem$eval`` (concl th) andalso
                                             not (has_c ``panSem$evaluate`` (concl th)) then ttac th else NO_TAC);
fun ih_x ttac = first_x_assum (fn th => if is_forall (concl th) andalso has_c ``panSem$evaluate`` (concl th) then ttac th else NO_TAC);
open chanOpsTheory;
val shl3 = prove(``(n2w p << 3) = (n2w (8 * p) : word64)``, rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]);
val shl4n = prove(``(n2w p << 4) = (n2w (16 * p) : word64)``, rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]);
val ix_n1 = prove(``n2w (8 * p) + b = ix b p``, rewrite_tac[ix_def] >> MATCH_ACCEPT_TAC WORD_ADD_COMM);
val ix_n2 = prove(``n2w (16 * p) + b = ix b (2 * p)``, rewrite_tac[ix_def, MULT_ASSOC] >> simp[] >> MATCH_ACCEPT_TAC WORD_ADD_COMM);
val ix_n3 = prove(``n2w (16 * p) + b + 8w = ix b (2 * p + 1)``, rewrite_tac[ix_def, LEFT_ADD_DISTRIB, MULT_ASSOC, GSYM word_add_n2w] >> simp[]);
val shl2 = prove(``(n2w p << 2) = (n2w (4 * p) : word64)``, rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]);
val add_assoc_n2w = prove(``(y : word64) + n2w a + n2w b = y + n2w (a + b)``, rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w]);
val ix_off = prove(``n2w (8 * x) + ix b k = ix b (k + x)``, rewrite_tac[ix_def, LEFT_ADD_DISTRIB, GSYM word_add_n2w] >> metis_tac[WORD_ADD_COMM, WORD_ADD_ASSOC]);
val ix_add = prove(``ix b j + n2w (8 * c) = ix b (j + c)``, rewrite_tac[ix_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB]);
val eq1 = prove(``pa + n2w q + n2w (a + 4 * c) = pa + n2w (a + 4 * c + q) : word64``, rewrite_tac[add_assoc_n2w] >> simp[]);
val w2w32 = prove(``w2w (w2w (x : word32) : word64) = x``, blastLib.BBLAST_TAC);
val pa_ne = prove(``j < 2 ** 62 /\ k < 2 ** 62 /\ j <> k ==> (pa : word64) + n2w j <> pa + n2w k``, rw[addressTheory.WORD_EQ_ADD_CANCEL] >> fs[]);
val split4 = prove(``(a:num) <= j /\ j < a + 4 * len ==> ?c q. c < len /\ q < 4 /\ j = a + (4 * c + q)``, strip_tac >> qexistsl_tac [`(j - a) DIV 4`, `(j - a) MOD 4`] >> simp[DIV_LT_X] >>
  qspec_then `4` mp_tac DIVISION >> simp[] >> disch_then (qspec_then `j - a` mp_tac) >> simp[]);
val divmod4 = prove(``q < 4 ==> (4 * c + q) DIV 4 = c /\ (4 * c + q) MOD 4 = q``, strip_tac >> `4 * c + q = c * 4 + q` by simp[] >> pop_assum SUBST1_TAC >> simp[DIV_MULT, MOD_MULT]);
val ix0 = prove(``ix b 0 = b``, simp[ix_def]);


fun asm_with ss ttac = first_assum (fn th => let val s = term_to_string (concl th)
                                             in if List.all (fn x => String.isSubstring x s) ss then ttac th else NO_TAC end);

val evs = pss @ [LET_THM, pairTheory.UNCURRY_DEF, shl3, shl4n, mem_stores_def, mem_store_def, word_add_n2w, word_lo_n2w,
                 word_ls_n2w, FLOOKUP_UPDATE];

val ev_core2 = LIST_CONJ (filter (fn th => not (has_con "While" th orelse has_con "DecCall" th orelse has_con "Call" th))
                                 (CONJUNCTS evaluate_def));
val evs2 = (ev_core2 :: tl run_ss) @ [panSemTheory.eval_def, mem_load_def, flatten_def] @
           [LET_THM, pairTheory.UNCURRY_DEF, shl3, shl4n, mem_stores_def, mem_store_def, word_add_n2w, word_lo_n2w, word_ls_n2w,
            FLOOKUP_UPDATE];

val gframe_tac = rpt (FIRST [MATCH_ACCEPT_TAC gframe_refl,
                             match_mp_tac gframe_upd >> reverse conj_tac >- (simp[in_gpu_regs] >> NO_TAC),
                             match_mp_tac gframe_fill >> reverse conj_tac >- (rpt strip_tac >> simp[in_gpu_regs] >> NO_TAC)]);

val geom_regs1 = DISCH ``gpu_geom gr ly gb dm`` (LIST_CONJ (map UNDISCH (CONJUNCTS geom_regs)));

val struct_ss = [buf_words_def, kernels_cells_def, SUM_APPEND, boff_def, TAKE_LENGTH_APPEND, EL_APPEND1, EL_LENGTH_APPEND,
                 TAKE_APPEND1, LESS_MOD];

val cell_tac = rpt IF_CASES_TAC >> TRY clash_tac >> fs[EL_REPLICATE, buf_words_def] >> TRY clash_tac;
val kern_tac = irule load_at_frame >> qexists_tac `M` >> reverse conj_tac >- fs[] >>
  imp_res_tac koff_le >> fs[kernels_cells_def] >> rw[ix_ix, combinTheory.APPLY_UPDATE_THM, fill_ix] >> cell_tac;
val frm_tac = irule frame_rep_frame >> qexists_tac `M` >> rw[combinTheory.APPLY_UPDATE_THM, fill_ix] >>
  cell_tac >> res_tac >> fs[] >> TRY clash_tac;

val unfold_rep =
  qpat_x_assum `chan_rep _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (SIMP_RULE (srw_ss()) [chan_rep_def, ix_def] th)) >>
  qpat_x_assum `!i. i < 26 ==> _ IN _` (fn th => assume_tac th >>
    map_every (fn i => assume_tac (SIMP_RULE (srw_ss()) [ix_def] (Q.SPEC [QUOTE (Int.toString i)] th))) (List.tabulate (26, fn i => i)));

val other_tac = DEP_REWRITE_TAC[put_cells_ix_other] >> rpt strip_tac >> fs[buf_words_def] >> clash_tac;

val geom_apart1 = DISCH ``gpu_geom gr ly gb dm`` (LIST_CONJ (map UNDISCH (CONJUNCTS geom_apart)));

val host_tac = asm_with ["in_gpu", "h.mem"] (fn th => mp_tac (Q.SPEC `a + (4 * c + q)` th)) >> impl_tac >- fs[] >>
               disch_then strip_assume_tac >> imp_res_tac mlb_word >> fs[] >> metis_tac[];
val clash2_tac = qpat_x_assum `~in_gpu _ _ _ _` mp_tac >> qpat_x_assum `byte_align _ = _` SUBST1_TAC >> asm_rewrite_tac[];

val pr_cell = rpt IF_CASES_TAC >> TRY (fs[buf_words_def] >> clash_tac >> NO_TAC) >> other_tac;




(* ---- The calls: load, stage ---- *)

val fcall_mem = prove(``FLOOKUP t.code f = SOME (ps, body, One) /\ OPT_MMAP (eval t) es = SOME args /\
  ALL_DISTINCT (MAP FST ps) /\ LIST_REL (\p a. SND p = shape_of a) ps args /\ t.clock <> 0 /\
  evaluate (body, dec_clock t with locals := FEMPTY |++ ZIP (MAP FST ps, args)) =
    (SOME (Return (ValWord v)), (dec_clock t with locals := FEMPTY |++ ZIP (MAP FST ps, args)) with <|locals := FEMPTY; memory := M'; clock := ck|>) ==>
  evaluate (DecCall rt One f es p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord v) (t with <|memory := M'; clock := ck|>)))``,
  rpt strip_tac >> simp[Once evaluate_def, lookup_code_def, shape_of_def] >>
  fs[fix_clock_def, dec_clock_def, shape_of_def] >>
  `t with <|locals := t.locals; memory := M'; clock := ck|> = t with <|memory := M'; clock := ck|>` by simp[state_component_equality] >>
  simp[]);
val load_lookup = prove(``load_in c ==> FLOOKUP c «load» = SOME ([(«L», One); («kw», One); («n», One); («cap», One)], load_body, One)``,
  rw[load_in_def] >> first_x_assum irule >> simp[load_code_def]);
val call_load = prove(``load_in t.code /\ eval t e1 = SOME (ValWord L) /\ eval t e2 = SOME (ValWord wa) /\
  eval t e3 = SOME (ValWord (n2w (LENGTH WS))) /\ eval t e4 = SOME (ValWord (n2w cap)) /\
  lgeom t.memaddrs L wa WS cap /\ (!i. i < LENGTH WS ==> t.memory (ix wa i) = Word (w2w (EL i WS))) /\
  4 * LENGTH WS + 3 <= t.clock ==>
  ?ck M' rv. evaluate (DecCall rt One «load» [e1; e2; e3; e4] p1, (t : (64, 'ffi) panSem$state)) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord rv) (t with <|memory := M'; clock := ck|>))) /\
    ck < t.clock /\ t.clock <= ck + 4 * LENGTH WS + 3 /\ (!x. (!i. i < cap ==> x <> ix L i) ==> M' x = t.memory x) /\
    case dkernel WS of
      NONE => rv = 0w
    | SOME k => if scells k.body + 8 <= cap then rv = 1w /\ load_at M' L k /\ t.clock <= ck + 4 * LENGTH WS + 3 else rv = 0w``,
  rpt strip_tac >> drule load_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («L», ValWord L) |+ («kw», ValWord wa) |+ («n», ValWord (n2w (LENGTH WS))) |+
                 («cap», ValWord (n2w cap))`] mp_tac (Q.GEN `t` load_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >>
  qexistsl_tac [`ck`, `M'`, `rv`] >> fs[dec_clock_def] >> rpt conj_tac >> TRY (fs[] >> NO_TAC) >>
  TRY (qpat_x_assum `option_CASE _ _ _` mp_tac >> every_case_tac >> simp[] >> NO_TAC) >>
  irule fcall_mem >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >> fs[state_component_equality]);

val chan_rep_reads = prove(``chan_rep gr g M gb ly /\
  (!k. 0 < k /\ k < 26 ==> M' (ix gb k) = M (ix gb k)) /\
  (!i. i < 2 * LENGTH g.bufs ==> M' (ix ly.bt i) = M (ix ly.bt i)) /\
  (!i. i < buf_words g ==> M' (ix ly.bw i) = M (ix ly.bw i)) /\
  (!i. i < LENGTH g.kernels ==> M' (ix ly.kt i) = M (ix ly.kt i)) /\
  (!i. i < kernels_cells g ==> M' (ix ly.kr i) = M (ix ly.kr i)) /\
  (!i. i < gr.max_words ==> M' (ix ly.fw i) = M (ix ly.fw i)) ==> chan_rep gr g M' gb ly``,
  strip_tac >> fs[chan_rep_def] >> rpt strip_tac >> imp_res_tac boff_le >> fs[buf_words_def]
  >| [irule load_at_frame >> qexists_tac `M` >> reverse conj_tac >- fs[] >> imp_res_tac koff_le >> fs[kernels_cells_def] >> rw[ix_ix],
      irule frame_rep_frame >> qexists_tac `M` >> rw[] >> res_tac >> fs[]]);
val stage_correct = prove(``chan_in t.code /\ t.locals = FEMPTY |+ («g», ValWord gb) |+ («a», ValWord pa') |+ («n», ValWord (n2w n)) /\
  n < 2 ** 62 /\ gb + 120w IN t.memaddrs /\ t.memory (gb + 120w) = Word sw /\
  (!c q. c < n /\ q < 4 ==> mem_load_byte t.memory t.memaddrs t.be (pa' + n2w (4 * c + q)) = SOME (f (Q0 + 4 * c + q))) /\
  (!c c' q. c < n /\ c' < n /\ q < 4 ==> byte_align (pa' + n2w (4 * c + q)) <> sw + n2w (8 * c')) /\
  (!c. c < n ==> sw + n2w (8 * c) IN t.memaddrs) /\ 2 * n <= t.clock ==>
  evaluate (stage_body, (t : (64, 'ffi) panSem$state)) =
    (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; clock := t.clock - 2 * n;
       memory := put_cells sw 0 (GENLIST (\c. w2w (get_word f (Q0 + 4 * c))) n) t.memory|>)``,
  strip_tac >> simp([stage_body_def] @ evs2) >>
  DEP_ONCE_REWRITE_TAC[Q.INST [`iv` |-> `«i»`, `nv` |-> `«n»`, `dv` |-> `«sw»`, `wv` |-> `«w»`,
                 `ae` |-> `Op Add [Var Local «a»; Shift Lsl (Var Local «i») (Const 2w)]`,
                 `d` |-> `sw`, `A` |-> `\c. pa' + n2w (4 * c)`, `Q` |-> `\c. Q0 + 4 * c`] (Q.SPECL [`n`, `0`] rd_loop)] >>
  rpt conj_tac >> TRY (simp[FLOOKUP_UPDATE] >> NO_TAC) >> TRY (EVAL_TAC >> NO_TAC) >> TRY (fs[] >> NO_TAC)
  >| [rpt strip_tac >> fs (pss @ [FLOOKUP_UPDATE, shl2]),
      rpt strip_tac >> simp[add_assoc_n2w] >> fs[] >> asm_with ["SOME (f"] (qspecl_then [`c`, `q`] mp_tac) >> simp[],
      rpt strip_tac >> simp[add_assoc_n2w] >> fs[] >> qpat_x_assum `byte_align _ = _` mp_tac >> rewrite_tac[add_assoc_n2w] >>
      asm_with ["≠ sw +"] (qspecl_then [`c`, `c'`, `q`] mp_tac) >> simp[]]);
val stage_lookup = prove(``chan_in c ==> FLOOKUP c «stage» = SOME ([(«g», One); («a», One); («n», One)], stage_body, One)``,
  rw[chan_in_def] >> first_x_assum irule >> simp[chan_code_def]);
val call_stage = prove(``chan_in t.code /\ eval t e1 = SOME (ValWord gb) /\ eval t e2 = SOME (ValWord pa') /\ eval t e3 = SOME (ValWord (n2w n)) /\
  n < 2 ** 62 /\ gb + 120w IN t.memaddrs /\ t.memory (gb + 120w) = Word sw /\
  (!c q. c < n /\ q < 4 ==> mem_load_byte t.memory t.memaddrs t.be (pa' + n2w (4 * c + q)) = SOME (f (Q0 + 4 * c + q))) /\
  (!c c' q. c < n /\ c' < n /\ q < 4 ==> byte_align (pa' + n2w (4 * c + q)) <> sw + n2w (8 * c')) /\
  (!c. c < n ==> sw + n2w (8 * c) IN t.memaddrs) /\ 2 * n + 1 <= t.clock ==>
  evaluate (DecCall rt One «stage» [e1; e2; e3] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w) (t with <|memory := put_cells sw 0 (GENLIST (\c. w2w (get_word f (Q0 + 4 * c))) n) t.memory;
                                                      clock := t.clock - 1 - 2 * n|>)))``,
  rpt strip_tac >> drule stage_lookup >> strip_tac >> irule fcall_mem >>
  simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («g», ValWord gb) |+ («a», ValWord pa') |+ («n», ValWord (n2w n))`]
    mp_tac (Q.GEN `t` stage_correct) >> impl_tac >- fs[dec_clock_def] >> simp[dec_clock_def, state_component_equality]);

(* ---- Arithmetic and the staged words ---- *)

val neg_add = prove(``x <= y ==> -1w * n2w x + n2w y = (n2w (y - x) : word64)``,
  strip_tac >> rewrite_tac[GSYM WORD_NEG_MUL] >> ONCE_REWRITE_TAC[WORD_ADD_COMM] >>
  rewrite_tac[GSYM word_sub_def] >> MATCH_MP_TAC (GSYM n2w_sub) >> first_assum ACCEPT_TAC);
val w2n_ix = prove(``w2n (b : word64) + 8 * i < 2 ** 64 ==> w2n (ix b i) = w2n b + 8 * i``,
  rw[ix_def, word_add_def] >> `8 * i < 2 ** 64` by decide_tac >> fs[]);
val staged_at = prove(``w2n (sw : word64) + 8 * nsw < 2 ** 64 /\ n <= nsw /\ i < n ==>
  put_cells sw 0 (GENLIST (\c. w2w (get_word m (a + 4 * c))) n) M (ix sw i) = Word (w2w (EL i (words_of m a n)))``,
  strip_tac >> `sw = ix sw 0` by simp[ix_def] >> pop_assum (fn th => once_rewrite_tac[th]) >>
  `ix (ix sw 0) i = ix sw (0 + i)` by simp[ix_ix] >> pop_assum SUBST1_TAC >>
  qspecl_then [`sw`, `nsw`, `0`, `GENLIST (\c. w2w (get_word m (a + 4 * c))) n`, `i`, `M`] mp_tac (Q.GENL [`B`, `n`, `k`, `vs`, `c`, `M`] put_cells_ix_at) >>
  simp[words_of_def, EL_GENLIST]);
fun find_load tm =
  let val pat = ``DecCall rt One «load» [e1; e2; e3; e4] p1 : 64 panLang$prog``
      val ts = find_terms (fn x => can (match_term pat) x) tm
      val ev = hd (find_terms (fn x => (case strip_comb x of (f, [p]) =>
                    same_const f ``panSem$evaluate`` andalso can (match_term pat) (fst (pairSyntax.dest_pair p)) | _ => false)) tm)
      val (c, s) = pairSyntax.dest_pair (rand ev)
  in (fst (match_term pat c), s) end;
fun ld_tac ws cap L wa (asl, w) =
  let val (sub, s) = find_load w
      val th = INST [mk_var ("t", type_of s) |-> s, ``WS : word32 list`` |-> ws, ``cap : num`` |-> cap,
                     ``L : word64`` |-> L, ``wa : word64`` |-> wa] (INST sub (SPEC_ALL call_load))
  in mp_tac th (asl, w) end;

(* ---- A kernel that fits: the block after its three stores ---- *)

val koff_app = prove(``!ks i. i <= LENGTH ks ==> koff (ks ++ [k]) i = koff ks i``,
  rw[koff_def, TAKE_APPEND1]);
val koff_len = prove(``koff ks (LENGTH ks) = SUM (MAP kernel_cells ks)``, rw[koff_def, TAKE_LENGTH_ID]);
val loadk_goal = ``chan_rep gr g M0 gb ly /\ gpu_geom gr ly gb dm /\ LENGTH g.kernels < gr.max_kernels /\
  kernels_cells g + kernel_cells k <= gr.max_kernel_cells /\ dec_kernel ws = SOME k /\
  load_at M (ix ly.kr (kernels_cells g)) k /\
  (!x. (!i. i < ly.nsw ==> x <> ix ly.sw i) /\ (!j. kernels_cells g <= j /\ j < gr.max_kernel_cells + ly.sl ==> x <> ix ly.kr j) ==>
       M x = M0 x) ==>
  chan_rep gr (g with kernels := g.kernels ++ [k])
    ((ix gb 9 =+ Word (n2w (kernels_cells g + kernel_cells k))) ((ix gb 8 =+ Word (n2w (LENGTH g.kernels + 1)))
      ((ix ly.kt (LENGTH g.kernels) =+ Word (ix ly.kr (kernels_cells g))) M))) gb ly``;
val loadk_rep = prove(loadk_goal,
  strip_tac >> drule geom_regs1 >> strip_tac >>
  `LENGTH g.kernels < 2 ** 61 /\ kernels_cells g + kernel_cells k < 2 ** 61` by fs[] >>
  `kernels_cells g <= gr.max_kernel_cells /\ buf_words g <= gr.max_words /\ LENGTH g.bufs <= gr.max_buffers` by fs[chan_rep_def] >>
  `chan_rep gr g M gb ly` by (irule chan_rep_reads >> qexists_tac `M0` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     rpt strip_tac >> qpat_x_assum `!x. _ /\ _ ==> M x = M0 x` irule >> rpt strip_tac >> clash_tac) >>
  qpat_x_assum `chan_rep gr g M0 _ _` kall_tac >>
  qpat_x_assum `chan_rep _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [chan_rep_def]) >>
  simp[chan_rep_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> TRY clash_tac >> TRY (fs struct_ss >> NO_TAC) >>
  FIRST [imp_res_tac boff_le >> fs[buf_words_def] >> cell_tac >> NO_TAC,
         simp[koff_app, koff_len, kernels_cells_def] >> NO_TAC,
         qexists_tac `ws` >> simp[EL_LENGTH_APPEND] >> NO_TAC,
         simp[koff_app, koff_len, EL_LENGTH_APPEND, GSYM kernels_cells_def] >> irule load_at_frame >> qexists_tac `M` >> simp[] >>
           rw[ix_ix, combinTheory.APPLY_UPDATE_THM] >> cell_tac >> NO_TAC,
         `i < LENGTH g.kernels` by fs[] >> `i <= LENGTH g.kernels` by fs[] >> simp[koff_app, EL_APPEND1] >>
           irule load_at_frame >> qexists_tac `M` >> reverse conj_tac >- fs[] >>
           imp_res_tac koff_le >> fs[kernels_cells_def] >> rw[ix_ix, combinTheory.APPLY_UPDATE_THM] >> cell_tac >> NO_TAC,
         frm_tac >> NO_TAC]);
val _ = save_thm ("loadk_rep", loadk_rep);
val _ = save_thm ("chan_rep_reads", chan_rep_reads);

(* ---- LoadKernel ---- *)

val lk_goal = ``chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\ load_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  t.locals = FEMPTY |+ («g», ValWord gb) |+ («a», ValWord (pa + n2w a)) |+ («n», ValWord (n2w n)) /\
  a + 4 * n <= h.size /\ n <= ly.nsw /\ 30 * n + 40 <= t.clock ==>
  ?ck M'. evaluate (chan_load_body, (t : (64, 'ffi) panSem$state)) =
            (SOME (Return (ValWord (reply_word (FST (chan_step gr (LoadKernel a (4 * n)) (h, g)))))),
             t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
          FST (SND (chan_step gr (LoadKernel a (4 * n)) (h, g))) = h /\
          chan_rep gr (SND (SND (chan_step gr (LoadKernel a (4 * n)) (h, g)))) M' gb ly /\ gframe gr ly gb t.memory M' /\
          M' (ix gb 0) = t.memory (ix gb 0)``;
val lktac1_tac = 
  strip_tac >> drule geom_regs1 >> strip_tac >> fs[host_rep_def] >>
  `ly.nsw < 2 ** 61 /\ gr.max_kernel_cells + ly.sl < 2 ** 61 /\ gr.max_kernels < 2 ** 61` by fs[] >>
  unfold_rep >> simp([chan_load_body_def] @ evs2) >>
  `!c q. c < n /\ q < 4 ==> mem_load_byte t.memory t.memaddrs t.be (pa + n2w a + n2w (4 * c + q)) = SOME (h.mem (a + 4 * c + q))` by
    (rpt strip_tac >> rewrite_tac[add_assoc_n2w] >> asm_with ["in_gpu", "h.mem"] (qspec_then `a + (4 * c + q)` mp_tac) >> simp[]) >>
  `!c c' q. c < n /\ c' < n /\ q < 4 ==> byte_align (pa + n2w a + n2w (4 * c + q)) <> ly.sw + n2w (8 * c')` by
    (rpt strip_tac >> `in_gpu gr ly gb (ix ly.sw c')` by (simp[in_gpu_regs] >> fs[]) >>
     asm_with ["in_gpu", "h.mem"] (qspec_then `a + (4 * c + q)` mp_tac) >> impl_tac >- fs[] >> strip_tac >>
     qpat_x_assum `byte_align _ = _` (assume_tac o REWRITE_RULE [add_assoc_n2w, GSYM ix_def]) >>
     qpat_x_assum `~in_gpu _ _ _ _` mp_tac >> qpat_x_assum `byte_align _ = _` SUBST1_TAC >> asm_rewrite_tac[]) >>
  `!c. c < n ==> ly.sw + n2w (8 * c) IN t.memaddrs` by
    (rpt strip_tac >> qpat_x_assum `!i. i < ly.nsw ==> ix ly.sw i IN _` (qspec_then `c` mp_tac) >> simp[ix_def]) >>
  DEP_ONCE_REWRITE_TAC[Q.INST [`f : num -> word8` |-> `(h : host).mem`, `Q0 : num` |-> `a`, `sw : word64` |-> `ly.sw`, `pa' : word64` |-> `pa + n2w a`] call_stage] >>
  conj_tac >- (simp evs2 >> fs[]) >>
  rpt (CHANGED_TAC (fs evs2))
;
val lktac2_tac = 
  qabbrev_tac `M1 = put_cells ly.sw 0 (GENLIST (\c. w2w (get_word (h : host).mem (a + 4 * c))) n) t.memory` >>
  `!k. k < 26 ==> M1 (ix gb k) = t.memory (ix gb k)` by
    (rpt strip_tac >> simp[Abbr `M1`] >> `ly.sw = ix ly.sw 0` by simp[ix_def] >> pop_assum (fn th => once_rewrite_tac[th]) >>
     irule put_cells_ix_other >> rpt strip_tac >> fs[] >> clash_tac) >>
  map_every (fn k => qpat_assum `!k. k < 26 ==> M1 _ = _` (assume_tac o SIMP_RULE (srw_ss()) [ix_def] o Q.SPEC [QUOTE (Int.toString k)]))
    [5, 4, 8, 9, 12, 13, 14, 15] >>
  rpt (CHANGED_TAC (fs evs2))
;
val lktac3_tac = 
  `kernels_cells g <= gr.max_kernel_cells /\ LENGTH g.kernels <= gr.max_kernels` by fs[chan_rep_def] >>
  `-1w * n2w (kernels_cells g) + n2w gr.max_kernel_cells = (n2w (gr.max_kernel_cells - kernels_cells g) : word64)` by
    (irule neg_add >> fs[]) >> pop_assum SUBST_ALL_TAC >>
  `n2w (8 * kernels_cells g) + ly.kr = ix ly.kr (kernels_cells g)` by rewrite_tac[ix_n1] >> pop_assum SUBST_ALL_TAC >>
  `LENGTH g.kernels MOD 18446744073709551616 = LENGTH g.kernels /\ gr.max_kernels MOD 18446744073709551616 = gr.max_kernels` by fs[] >>
  rpt (CHANGED_TAC (fs evs2)) >> Cases_on `LENGTH g.kernels < gr.max_kernels` >> fs[] >> rpt (CHANGED_TAC (fs evs2))
;
val staged_tac = rpt strip_tac >> qunabbrev_tac `M1` >>
  mp_tac (Q.INST [`sw : word64` |-> `ly.sw`, `nsw : num` |-> `ly.nsw`, `m : num -> word8` |-> `(h : host).mem`,
                  `M : word64 -> 64 word_lab` |-> `(t : (64, 'ffi) panSem$state).memory`] staged_at) >>
  simp[words_of_def, EL_GENLIST];
val side_tac =
  simp ([lgeom_def, word_add_n2w, LENGTH_GENLIST, words_of_def] @ evs2) >> fs[] >>
  `w2n ly.kr + 8 * kernels_cells g < 2 ** 64` by fs[] >> rpt conj_tac >> TRY (simp[w2n_ix] >> NO_TAC) >>
  TRY (simp[ix_ix] >> rpt strip_tac >> qpat_x_assum `!i. i < ly.sl + gr.max_kernel_cells ==> _` irule >> fs[] >> NO_TAC) >>
  TRY (staged_tac >> NO_TAC) >>
  rpt strip_tac >> qpat_x_assum `ix _ _ = ix _ _` (assume_tac o REWRITE_RULE [ix_ix]) >> clash_tac;
fun simp_hyps pats = MAP_EVERY (fn p => TRY (qpat_x_assum p (assume_tac o SIMP_RULE (srw_ss()) []))) pats;
val wlen = prove(``LENGTH (words_of m a n) = n``, simp[words_of_def]);
val div4 = prove(``(4 * n) MOD 4 = 0 /\ (4 * n) DIV 4 = n``,
  once_rewrite_tac[MULT_COMM] >> simp[MOD_EQ_0, MULT_DIV]);
val m1_tac = qunabbrev_tac `M1` >> `ly.sw = ix ly.sw 0` by simp[ix_def] >> pop_assum (fn th => once_rewrite_tac[th]) >>
  irule put_cells_ix_other >> fs[];
fun hop a b = [QUOTE ("!x. _ ==> " ^ a ^ " x = " ^ b ^ " x")];
fun chg_tac mems =
  `!x. (!i. i < n ==> x <> ix ly.sw i) /\ (!j. kernels_cells g <= j /\ j < gr.max_kernel_cells + ly.sl ==> x <> ix ly.kr j) ==>
       ^(mk_var (hd mems, ``:word64 -> 64 word_lab``)) x = t.memory x` by
    (rpt strip_tac >>
     MAP_EVERY (fn (a, b) => [QUOTE (a ^ " x = " ^ b ^ " x")] by
        (qpat_x_assum (hop a b) irule >> rw[ix_ix] >> qpat_x_assum `!j. _ /\ _ ==> x <> ix ly.kr j` irule >> fs[]))
       (ListPair.zip (List.take (mems, length mems - 1), tl mems)) >>
     `M1 x = t.memory x` by m1_tac >> fs[]);
fun fin_tac mx =
  `chan_rep gr g ^(mk_var (mx, ``:word64 -> 64 word_lab``)) gb ly` by
    (irule chan_rep_reads >> qexists_tac `t.memory` >> simp[] >> rpt conj_tac >> rpt strip_tac >>
     qpat_x_assum [QUOTE ("!x. _ /\\ _ ==> " ^ mx ^ " x = t.memory x")] irule >> rpt strip_tac >> clash_tac) >>
  `gframe gr ly gb t.memory ^(mk_var (mx, ``:word64 -> 64 word_lab``))` by
    (rw[gframe_def] >> qpat_x_assum [QUOTE ("!x. _ /\\ _ ==> " ^ mx ^ " x = t.memory x")] irule >> rpt strip_tac >>
     qpat_x_assum `~in_gpu _ _ _ _` mp_tac >> fs[in_gpu_regs]) >>
  `^(mk_var (mx, ``:word64 -> 64 word_lab``)) (ix gb 0) = t.memory (ix gb 0)` by
    (qpat_x_assum [QUOTE ("!x. _ /\\ _ ==> " ^ mx ^ " x = t.memory x")] irule >> rpt strip_tac >> clash_tac);
val fits2_tac =
  `dec_kernel (words_of (h : host).mem a n) = SOME x` by fs[GSYM dkernel_eq] >>
  `kernel_cells x <= 4 * n + 4` by (imp_res_tac kernel_cells_words >> fs[wlen]) >>
  `4 * ly.nsw + 4 <= ly.sl` by fs[gpu_geom_def] >>
  `scells x.body + 8 <= gr.max_kernel_cells - kernels_cells g + ly.sl` by fs[kernel_cells_def, scells_eq];
fun m_chain mems =
  `!x. (!i. i < n ==> x <> ix ly.sw i) ==> M1 x = t.memory x` by (rpt strip_tac >> m1_tac) >>
  MAP_EVERY (fn (a, b) =>
     [QUOTE ("!x. (!i. i < n ==> x <> ix ly.sw i) /\\ (!j. kernels_cells g <= j /\\ j < gr.max_kernel_cells + ly.sl ==> x <> ix ly.kr j) ==> "
             ^ a ^ " x = " ^ b ^ " x")] by
       (rpt strip_tac >> qpat_x_assum (hop a b) irule >> rw[ix_ix] >> qpat_x_assum `!j. _ /\ _ ==> x <> ix ly.kr j` irule >> fs[]))
    (ListPair.zip (List.take (mems, length mems - 1), tl mems)) >>
  [QUOTE ("!x. (!i. i < n ==> x <> ix ly.sw i) /\\ (!j. kernels_cells g <= j /\\ j < gr.max_kernel_cells + ly.sl ==> x <> ix ly.kr j) ==> "
          ^ hd mems ^ " x = t.memory x")] by metis_tac[];
fun refuse_tac mems =
  simp evs2 >> `c2 <> 0` by fs[] >> simp (CONJUNCTS tail_refused_codes @ evs2) >> m_chain mems >> fin_tac (hd mems) >>
  qexistsl_tac [`c2 - 1`, [QUOTE (hd mems)]] >> simp[state_component_equality, chan_step_def, div4, GSYM dkernel_eq];
fun side2 st =
  simp ([lgeom_def, word_add_n2w, LENGTH_GENLIST, words_of_def] @ evs2) >> fs[] >>
  `w2n ly.kr + 8 * kernels_cells g < 2 ** 64` by fs[] >> rpt conj_tac >> TRY (simp[w2n_ix] >> NO_TAC) >>
  TRY (simp[ix_ix] >> rpt strip_tac >> qpat_x_assum `!i. i < ly.sl + gr.max_kernel_cells ==> _` irule >> fs[] >> NO_TAC) >>
  TRY (st >> NO_TAC) >> TRY (fs[] >> NO_TAC) >>
  rpt strip_tac >> qpat_x_assum `ix _ _ = ix _ _` (assume_tac o REWRITE_RULE [ix_ix]) >> clash_tac;
fun load2_tac mx st =
  qpat_assum [QUOTE ("!k. k < 26 ==> " ^ mx ^ " (ix gb k) = _")] (assume_tac o SIMP_RULE (srw_ss()) [ix_def] o Q.SPEC `14`) >>
  rpt (CHANGED_TAC (fs evs2)) >>
  ld_tac ``words_of (h : host).mem a n`` ``gr.max_kernel_cells - kernels_cells g + ly.sl`` ``ix ly.kr (kernels_cells g)`` ``ly.sw`` >>
  impl_tac >- side2 st >>
  disch_then (qx_choosel_then [`c2`, `M3`, `rv2`] strip_assume_tac) >> qpat_x_assum `evaluate _ = _` SUBST1_TAC >> simp evs2 >>
  simp_hyps [`!x. _ ==> M3 x = _`, `c2 < _`, `option_CASE _ _ _`] >>
  TRY (qpat_x_assum `_ <= c2 + _ + _` (assume_tac o SIMP_RULE (srw_ss()) [wlen])) >>
  TRY (qpat_x_assum `option_CASE _ _ _` (assume_tac o SIMP_RULE (srw_ss()) [wlen]));
fun find_dec pat tm =
  let val ev = hd (find_terms (fn x => (case strip_comb x of (f, [p]) =>
                    same_const f ``panSem$evaluate`` andalso can (match_term pat) (fst (pairSyntax.dest_pair p)) | _ => false)) tm)
      val (c, s) = pairSyntax.dest_pair (rand ev)
  in (fst (match_term pat c), s) end;
fun sc_tac s0 ro a (asl, w) =
  let val (sub, s) = find_dec ``DecCall rt One «scells» [e1] p1 : 64 panLang$prog`` w
      val th = INST [mk_var ("t", type_of s) |-> s, ``s : stmt`` |-> s0, ``ro : word64 set`` |-> ro, ``a : word64`` |-> a]
                 (INST sub (SPEC_ALL call_scells))
  in mp_tac th (asl, w) end;
val _ = g `^lk_goal`;
val _ = e (lktac1_tac);
val _ = e (lktac2_tac);
val _ = e (lktac3_tac);
val _ = e (ld_tac ``words_of (h : host).mem a n`` ``gr.max_kernel_cells - kernels_cells g`` ``ix ly.kr (kernels_cells g)`` ``ly.sw`` >>
   impl_tac >- side_tac >>
   disch_then (qx_choosel_then [`c1`, `M2`, `rv`] strip_assume_tac) >> qpat_x_assum `evaluate _ = _` SUBST1_TAC >> simp evs2 >>
   simp_hyps [`!x. _ ==> M2 x = _`, `c1 < _`, `_ <= c1 + _`, `option_CASE _ _ _`] >>
   `!x. (!i. i < gr.max_kernel_cells - kernels_cells g ==> x <> ix (ix ly.kr (kernels_cells g)) i) ==> M2 x = M1 x` by
     (rpt strip_tac >> first_x_assum irule >> fs[]) >>
   `!k. k < 26 ==> M2 (ix gb k) = t.memory (ix gb k)` by
     (rpt strip_tac >> `M2 (ix gb k) = M1 (ix gb k)` suffices_by fs[] >> first_x_assum irule >> rpt strip_tac >>
      fs[ix_ix] >> clash_tac) >>
   `!i. i < n ==> M2 (ix ly.sw i) = Word (w2w (get_word (h : host).mem (a + 4 * i)))` by
     (rpt strip_tac >> `M2 (ix ly.sw i) = M1 (ix ly.sw i)` by (first_x_assum irule >> rpt strip_tac >> fs[ix_ix] >> clash_tac) >>
      pop_assum SUBST1_TAC >> staged_tac));
val _ = e (qpat_x_assum `_ <= c1 + _ + _` (assume_tac o SIMP_RULE (srw_ss()) [wlen]) >>
   qpat_x_assum `option_CASE _ _ _` (assume_tac o SIMP_RULE (srw_ss()) [wlen]));
val _ = e (qpat_x_assum `option_CASE _ _ _` mp_tac >> Cases_on `dkernel (words_of (h : host).mem a n)` >> simp[] >| [
     strip_tac,
     Cases_on `scells x.body + 8 <= gr.max_kernel_cells - kernels_cells g` >> simp[] >> strip_tac]);
val _ = e (load2_tac "M2" all_tac);
val _ = e (qpat_x_assum `option_CASE _ _ _` mp_tac >> simp[] >> strip_tac >> refuse_tac ["M3", "M2", "M1"]);
val _ = e (simp evs2 >>
   `dec_kernel (words_of (h : host).mem a n) = SOME x` by fs[GSYM dkernel_eq] >>
   `kernel_cells x <= 4 * n + 4` by (imp_res_tac kernel_cells_words >> fs[wlen]) >>
   `ix (ix ly.kr (kernels_cells g)) 8 = ix ly.kr (kernels_cells g) + 64w` by simp[ix_def] >>
   qpat_assum `load_at M2 _ _` (strip_assume_tac o REWRITE_RULE [load_at_def]) >>
   sc_tac ``x.body : stmt`` ``nodes (ix ly.kr (kernels_cells g)) 0 (scells x.body)`` ``ix ly.kr (kernels_cells g) + 64w`` >>
   impl_tac);
val _ = e (simp evs2 >> rpt conj_tac >| [
     qpat_x_assum `stmt_at _ _ _ x.body` mp_tac >> asm_rewrite_tac[],
     rw[SUBSET_DEF, nodes_def] >> simp[ix_ix] >> qpat_x_assum `!i. i < ly.sl + gr.max_kernel_cells ==> _ IN _` irule >>
       fs[kernel_cells_def, scells_eq],
     fs[kernel_cells_def, scells_eq]]);
val _ = e (disch_then (qx_choose_then `c3` strip_assume_tac) >> qpat_x_assum `evaluate _ = _` SUBST1_TAC >>
   qpat_assum `!k. k < 26 ==> M2 (ix gb k) = _` (assume_tac o SIMP_RULE (srw_ss()) [ix_def] o Q.SPEC `12`) >>
   `n2w (8 * LENGTH g.kernels) + ly.kt IN t.memaddrs` by
     (qpat_x_assum `!i. i < gr.max_kernels ==> ix ly.kt i IN _` (qspec_then `LENGTH g.kernels` mp_tac) >> simp[ix_def]) >>
   simp_hyps [`_ <= c3`, `c3 < _`] >> rpt (CHANGED_TAC (fs evs2)));
val _ = e (`!x. (!i. i < n ==> x <> ix ly.sw i) ==> M1 x = t.memory x` by (rpt strip_tac >> m1_tac));
val _ = e (`!x. (!i. i < n ==> x <> ix ly.sw i) /\ (!j. kernels_cells g <= j /\ j < gr.max_kernel_cells + ly.sl ==> x <> ix ly.kr j) ==>
       M2 x = M1 x` by (rpt strip_tac >> qpat_x_assum `!x. _ ==> M2 x = M1 x` irule >> rw[ix_ix] >> qpat_x_assum `!j. _ /\ _ ==> x <> ix ly.kr j` irule >> fs[]));
val _ = e (`!x. (!i. i < n ==> x <> ix ly.sw i) /\ (!j. kernels_cells g <= j /\ j < gr.max_kernel_cells + ly.sl ==> x <> ix ly.kr j) ==>
       M2 x = t.memory x` by metis_tac[]);
val _ = e (`kernels_cells g + kernel_cells x <= gr.max_kernel_cells` by fs[kernel_cells_def, scells_eq]);
val _ = e (`chan_step gr (LoadKernel a (4 * n)) (h, g) = (Handle (LENGTH g.kernels), h, g with kernels := g.kernels ++ [x])` by
     simp[chan_step_def, div4, GSYM dkernel_eq]);
val _ = e (qexistsl_tac [`c3`, `(ix gb 9 =+ Word (n2w (kernels_cells g + kernel_cells x))) ((ix gb 8 =+ Word (n2w (LENGTH g.kernels + 1)))
      ((ix ly.kt (LENGTH g.kernels) =+ Word (ix ly.kr (kernels_cells g))) M2))`] >>
   simp[reply_word_def] >> rpt conj_tac);
val _ = e (simp[state_component_equality, ix_def, kernel_cells_def]);
val _ = e (mp_tac (Q.INST [`M0` |-> `(t : (64, 'ffi) panSem$state).memory`, `M` |-> `M2`, `dm` |-> `(t : (64, 'ffi) panSem$state).memaddrs`,
                   `ws` |-> `words_of (h : host).mem a n`, `k` |-> `x`] loadk_rep) >>
   impl_tac >- (simp[] >> rpt strip_tac >> qpat_x_assum `!x. _ /\ _ ==> M2 x = t.memory x` irule >> fs[]) >> simp[]);
val _ = e (gframe_tac >> rw[gframe_def] >> qpat_x_assum `!x. _ /\ _ ==> M2 x = t.memory x` irule >> rpt strip_tac >>
   qpat_x_assum `~in_gpu _ _ _ _` mp_tac >> fs[in_gpu_regs]);
val _ = e (rewrite_tac [combinTheory.APPLY_UPDATE_THM] >> rpt (IF_CASES_TAC >- (fs[] >> clash_tac)) >>
   qpat_x_assum `!x. _ /\ _ ==> M2 x = t.memory x` irule >> rpt strip_tac >> clash_tac);
val _ = e (fits2_tac >> load2_tac "M2" all_tac >> qpat_x_assum `option_CASE _ _ _` mp_tac >> simp[] >> strip_tac >>
   refuse_tac ["M3", "M2", "M1"] >> fs[kernel_cells_def, scells_eq]);
val _ = e (`!i. i < n ==> M1 (ix ly.sw i) = Word (w2w (get_word (h : host).mem (a + 4 * i)))` by staged_tac >>
   load2_tac "M1" all_tac >> qpat_x_assum `option_CASE _ _ _` mp_tac >>
   Cases_on `dkernel (words_of (h : host).mem a n)` >> simp[] >| [
     strip_tac >> refuse_tac ["M3", "M1"],
     fits2_tac >> simp[] >> strip_tac >> refuse_tac ["M3", "M1"]]);
val loadkernel_correct = top_thm (); val _ = drop ();
val _ = save_thm ("loadkernel_correct", loadkernel_correct);

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanKernel");
