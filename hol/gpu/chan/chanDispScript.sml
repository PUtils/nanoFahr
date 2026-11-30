(* Dispatch: chan.pnk's chan_dispatch against chan_step. The words are read as a Dispatch, checked in chan_step's order (the kernel,
   the buffers, the work, the room), the bounds and the named buffers' table entries copied to the dispatch's own cells, prep lays
   out the control block, and the interpreter runs the kernel (loaded_dispatch_dclk). Each reply as chan_step gives it, the host as
   it was, and nothing outside the GPU's cells changed. *)
Theory chanDisp
Ancestors
  panSem panLang panProps gpuProg gpuMachine gpuRep gpuGrp gpuSwp gpuDisp gpuLoad gpuLoadProg gpuLayout gpuClock gpuChannel gpuSys
  gpuChanSpec chanProg chanBytes chanWalk chanLoops chanLoad chanRep chanOps chanKernel
Libs
  preamble wordsLib blastLib gpuTacsLib chanTacsLib chanRepLib proofManagerLib

(* ---- The operation the words name, and the clock it needs ---- *)

(* The words kh, ng, gs, nh, then the nh buffers and the bounds, as chan_args reads them. *)
Definition dsp_op_def:
  dsp_op (ws : word32 list) =
    Dispatch (w2n (EL 0 ws)) (w2n (EL 1 ws)) (w2n (EL 2 ws)) (MAP w2n (TAKE (w2n (EL 3 ws)) (DROP 4 ws)))
             (MAP w2n (DROP (w2n (EL 3 ws)) (DROP 4 ws)))
End

(* The clock chan_dispatch takes: its own walk over the words, the kernel's rank, and the interpreter's dclk. *)
Definition dsp_clk_def:
  dsp_clk gr (g : gpu) (ws : word32 list) =
    10 * LENGTH ws + gr.max_kernel_cells + 100 +
    (case dsp_op ws of
       Dispatch kh ng gs hs bs =>
         if kh < LENGTH g.kernels then
           dclk (denv (EL kh g.kernels) g.bufs hs bs ng gs) (EL kh g.kernels).body (snr (EL kh g.kernels).body)
         else 0
     | _ => 0)
End

(* ---- Facts about the kernel ---- *)

Theorem stmt_ok_loops_small:
  !s nr. stmt_ok nr s ==> loops_small s
Proof
  Induct >> rw[stmt_ok_def, loops_small_def] >> metis_tac[]
QED

(* ---- The calls: prep and dispatch ---- *)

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

val prep_lookup = prove(``load_in c ==>
  FLOOKUP c «prep» = SOME ([(«k», One); («L», One); («ar», One); («asz», One); («gs», One); («ng», One)], prep_body, One)``,
  rw[load_in_def] >> first_x_assum irule >> simp[load_code_def]);

val dispatch_lookup = prove(``gpu_in c ==> FLOOKUP c «dispatch» = SOME ([(«k», One)], dispatch_body, One)``,
  rw[gpu_in_def] >> first_x_assum irule >> simp[gpu_code_def]);

Theorem call_prep:
  load_in t.code /\ eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord L) /\ eval t e3 = SOME (ValWord ar) /\
  eval t e4 = SOME (ValWord (n2w asz)) /\ eval t e5 = SOME (ValWord (n2w gs)) /\ eval t e6 = SOME (ValWord (n2w ng)) /\
  (!c. c < 25 ==> ix k c IN (t : (64, 'ffi) panSem$state).memaddrs) /\ ix L 4 IN t.memaddrs /\ ix L 5 IN t.memaddrs /\
  ix L 6 IN t.memaddrs /\ ix L 7 IN t.memaddrs /\ (!c i. c < 25 /\ 4 <= i /\ i < 8 ==> ix k c <> ix L i) /\
  t.memory (ix L 4) = Word (n2w nr) /\ t.memory (ix L 5) = Word ba /\ t.memory (ix L 6) = Word (n2w d) /\
  t.memory (ix L 7) = Word (n2w sh) /\ nr < 2 ** 64 /\ d < 2 ** 64 /\ sh < 2 ** 32 /\ gs < 2 ** 64 /\ ng < 2 ** 64 /\
  asz < 2 ** 64 /\ t.clock <> 0 ==>
  ?rv M'. evaluate (DecCall rt One «prep» [e1; e2; e3; e4; e5; e6] p1, t) =
            (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
              (evaluate (p1, set_var rt (ValWord rv) (t with <|memory := M'; clock := t.clock - 1|>))) /\
          if 0 < gs /\ 0 < ng /\ gs < 2 ** 24 /\ nr < 2 ** 24 /\ d < 2 ** 24 /\ gs * nr + gs * d * 5 + gs + sh <= asz then
            rv = 1w /\ M' = prep_mem t.memory k ar nr d ba sh gs ng
          else rv = 0w /\ M' = t.memory
Proof
  strip_tac >> drule prep_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («k», ValWord k) |+ («L», ValWord L) |+ («ar», ValWord ar) |+
                 («asz», ValWord (n2w asz)) |+ («gs», ValWord (n2w gs)) |+ («ng», ValWord (n2w ng))`]
    mp_tac (Q.GEN `t` prep_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> qexistsl_tac [`rv`, `M'`] >> conj_tac
  >- (irule fcall_mem >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
      fs[dec_clock_def, state_component_equality]) >>
  fs[dec_clock_def]
QED

Theorem call_dispatch:
  dkernel WS = SOME kern /\ scells kern.body + 8 <= cap /\ load_at t.memory L kern /\
  prep_at t.memory k ar (snr kern.body) (sdepth kern.body) (ix L 8) kern.shared gs ngroups /\
  0 < gs /\ gs < 2 ** 24 /\ 0 < ngroups /\ ngroups < 2 ** 64 /\ snr kern.body < 2 ** 24 /\ sdepth kern.body < 2 ** 24 /\
  gs * snr kern.body + gs * sdepth kern.body * 5 + gs + kern.shared <= asz /\
  env = denv kern bufs handles bounds ngroups gs /\
  dgeom t.memaddrs k L cap ar asz bt bd baddr env /\ (!c. c < 25 ==> ix k c IN t.memaddrs) /\ (!i. i < cap ==> ix L i IN t.memaddrs) /\
  gmem_at t.memory t.memaddrs k env bt baddr (ix ar (gs * snr kern.body + gs * sdepth kern.body * 5 + gs)) 0 mi /\
  (!h i. mi (G h i) = buf_mem bufs (G h i)) /\ bounds_at t.memory t.memaddrs k env bd /\
  gpu_in t.code /\ ops_in t.code /\ eval t e1 = SOME (ValWord k) /\
  dclk env kern.body (snr kern.body) + 1 <= (t : (64, 'ffi) panSem$state).clock ==>
  ?ck M'. evaluate (DecCall rt One «dispatch» [e1] p1, t) =
            (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
              (evaluate (p1, set_var rt (ValWord 0w) (t with <|memory := M'; clock := ck|>))) /\
          (!b i. b < LENGTH handles /\ i < buf_size bufs (EL b handles) ==>
                 M' (baddr (EL b handles) + n2w (8 * i)) =
                 Word (w2w (EL i (EL (EL b handles) (dispatch kern bufs handles bounds ngroups gs))))) /\
          !x. ~ac ar asz x /\ ~kc k x /\ ~wc baddr env x ==> M' x = t.memory x
Proof
  strip_tac >> drule dispatch_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («k», ValWord k)`] mp_tac (Q.GEN `t` loaded_dispatch_dclk) >>
  impl_tac >- (qpat_x_assum `env = _` SUBST_ALL_TAC >> simp_tac (srw_ss()) [dec_clock_def] >> rpt conj_tac >>
                TRY (first_assum ACCEPT_TAC) >> fs[]) >>
  strip_tac >> qexistsl_tac [`ck`, `M'`] >> rpt conj_tac
  >- (irule fcall_mem >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
      fs[dec_clock_def, state_component_equality])
  >- fs[]
  >- fs[dec_clock_def]
QED

(* ---- Tactics, as chanKernel's ---- *)

val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flatten_def];
fun has_c c tm = can (find_term (fn x => same_const x c)) tm;
fun eval_hyp ttac = first_assum (fn th => if is_forall (concl th) andalso has_c ``panSem$eval`` (concl th) andalso
                                             not (has_c ``panSem$evaluate`` (concl th)) then ttac th else NO_TAC);
fun ih_x ttac = first_x_assum (fn th => if is_forall (concl th) andalso has_c ``panSem$evaluate`` (concl th) then ttac th else NO_TAC);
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

(* ---- Dispatch against chan_step ---- *)

val sub4 = prove(``4 <= n /\ n < 2 ** 61 ==> (n2w (n + 18446744073709551612) : word64) = n2w (n - 4)``,
  strip_tac >> `n + 18446744073709551612 = (n - 4) + 18446744073709551616` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac[GSYM word_add_n2w] >> simp[]);
val w2w_n2w = prove(``(w2w (x : word32) : word64) = n2w (w2n x)``, simp[w2w_def]);
val w32_lt = prove(``w2n (x : word32) < 4294967296``, `w2n x < dimword (:32)` by simp[w2n_lt] >> fs[]);
val w32_mod = prove(``w2n (x : word32) MOD 18446744073709551616 = w2n x``,
  irule LESS_MOD >> assume_tac w32_lt >> decide_tac);
val ws_el = prove(``i < n ==> EL i (words_of m a n) = get_word m (a + 4 * i)``, simp[words_of_def, EL_GENLIST]);
val clk0 = prove(``dsp_clk gr g ws <= c ==> 10 * LENGTH ws + gr.max_kernel_cells + 100 <= c``, rw[dsp_clk_def]);
fun rdw_tac x q =
  DEP_ONCE_REWRITE_TAC [Q.INST [`f` |-> `(h : host).mem`, `q` |-> [QUOTE q], `x` |-> x] call_rdw] >>
  conj_tac >- (rpt conj_tac >| [fs[], simp evs2, fs[], rpt strip_tac >> rewrite_tac[add_assoc_n2w] >>
     asm_with ["in_gpu", "h.mem"] (fn th => mp_tac (Q.SPEC [QUOTE (q ^ " + i")] th)) >> simp[]]) >> simp evs2;
val spec_ss = [chan_step_def, dsp_op_def, ws_el, reply_word_def, gframe_refl];
fun ev_eq th = let val c = snd (dest_imp (concl (SPEC_ALL th)))
                   val c = if is_exists c then snd (strip_exists c) else c
                   val cs = strip_conj c
               in hd (List.filter (fn x => is_eq x andalso (case strip_comb (lhs x) of (f, [_]) => same_const f ``panSem$evaluate`` | _ => false)) cs) end;
fun at_state th (asl, w) =
  let val th0 = SPEC_ALL th
      val pat = fst (pairSyntax.dest_pair (rand (lhs (ev_eq th0))))
      val ev = hd (find_terms (fn x => (case strip_comb x of (f, [p]) => same_const f ``panSem$evaluate`` andalso
                    can (match_term pat) (fst (pairSyntax.dest_pair p)) | _ => false)) w)
      val (c, s) = pairSyntax.dest_pair (rand ev)
      val (sub, tys) = match_term pat c
      val tv = hd (List.filter (fn v => fst (dest_var v) = "t") (free_vars (concl th0)))
  in mp_tac (INST ((tv |-> s) :: sub) (INST_TYPE tys th0)) (asl, w) end;
val hk_inst = Q.INST [`iv` |-> `«j»`, `nv` |-> `«nh»`, `bv` |-> `«nb»`, `nb` |-> `n2w (LENGTH (g : gpu).bufs)`, `f` |-> `(h : host).mem`,
   `A` |-> `\c. pa + n2w (a + 4 * (c + 4))`, `Q` |-> `\c. a + 4 * (c + 4)`]
   (Q.SPECL [`w2n (get_word (h : host).mem (a + 12))`, `0`] hk_loop);
val hk_addr = prove(``(pa:word64) + n2w a + n2w x << 2 = pa + n2w (a + 4 * x)``,
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w, GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp[]);
val tdg = prove(``m + 4 <= n ==> MAP w2n (TAKE m (DROP 4 (GENLIST g n))) = GENLIST (\i. w2n (g (i + 4))) m``,
  strip_tac >> simp[LIST_EQ_REWRITE, EL_MAP, EL_TAKE, EL_DROP, EL_GENLIST, LENGTH_TAKE_EQ]);
val hs_ok = prove(``m + 4 <= n /\ nb < dimword (:64) ==>
  (EXISTS ($~ o (\x. x < nb)) (MAP w2n (TAKE m (DROP 4 (words_of f a n)))) <=>
   ~!c. c < m ==> (w2w (get_word f (a + 4 * (c + 4))) : word64) <+ n2w nb)``,
  strip_tac >> simp[words_of_def, tdg, EXISTS_MEM, MEM_GENLIST, PULL_EXISTS] >>
  fs[w2w_def, word_lo_n2w, LEFT_ADD_DISTRIB, w32_mod]);
val nbd_eq = prove(``4 <= n /\ x <= n - 4 /\ n < 2 ** 61 ==> -1w * n2w x + (n2w (n + 18446744073709551612) : word64) = n2w (0 + (n - 4 - x))``,
  strip_tac >> `n + 18446744073709551612 = ((n - 4 - x) + x) + 18446744073709551616` by decide_tac >> pop_assum SUBST1_TAC >>
  rewrite_tac[GSYM word_add_n2w] >> `(n2w 18446744073709551616 : word64) = 0w` by simp[] >> pop_assum SUBST1_TAC >>
  rewrite_tac [WORD_ADD_0, ADD_CLAUSES] >> srw_tac [wordsLib.WORD_ARITH_ss] []);
val rd_inst = Q.INST [`iv` |-> `«j»`, `nv` |-> `«nbd»`, `dv` |-> `«bd»`, `wv` |-> `«v»`,
   `ae` |-> `Op Add [Var Local «a»; Shift Lsl (Op Add [Const 4w; Var Local «nh»; Var Local «j»]) (Const 2w)]`,
   `d` |-> `ly.cbd`, `A` |-> `\c. pa + n2w (a + 4 * (4 + w2n (get_word (h : host).mem (a + 12)) + c))`, `f` |-> `(h : host).mem`,
   `Q` |-> `\c. a + 4 * (4 + w2n (get_word (h : host).mem (a + 12)) + c)`]
   (Q.SPECL [`n - 4 - w2n (get_word (h : host).mem (a + 12))`, `0`] rd_loop);
val dsp_goal = ``chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ gr.max_words < 2 ** 32 /\
  chan_in t.code /\ load_in t.code /\ gpu_in t.code /\ ops_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  t.locals = FEMPTY |+ («g», ValWord gb) |+ («a», ValWord (pa + n2w a)) |+ («n», ValWord (n2w n)) /\
  a + 4 * n <= h.size /\ 4 <= n /\ n <= ly.nsw /\ n < 2 ** 32 /\ w2n (EL 3 (words_of h.mem a n)) <= n - 4 /\
  dsp_clk gr g (words_of h.mem a n) <= t.clock ==>
  ?ck M'. evaluate (chan_dispatch_body, (t : (64, 'ffi) panSem$state)) =
            (SOME (Return (ValWord (reply_word (FST (chan_step gr (dsp_op (words_of h.mem a n)) (h, g)))))),
             t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
          FST (SND (chan_step gr (dsp_op (words_of h.mem a n)) (h, g))) = h /\
          chan_rep gr (SND (SND (chan_step gr (dsp_op (words_of h.mem a n)) (h, g)))) M' gb ly /\
          gframe gr ly gb t.memory M' /\ M' (ix gb 0) = t.memory (ix gb 0)``;

(* The layout facts the dispatch call needs: the arena apart (dgeom), the table and the workgroup words (gmem_at), and the buffers it
   leaves (disp_rep2). *)
fun tprove (t, tac) = prove (t, tac);
fun apart_of p q = snd (valOf (List.find (fn (k, _) => k = (p, q)) chanRepLib.apart_tab));
fun reg_of p = List.nth (chanRepLib.reg_tab, p);
val ix_nz = tprove(``0 < w2n (b:word64) /\ w2n b + 8 * n < 2 ** 64 /\ i < n ==> ix b i <> 0w``,
  strip_tac >> `w2n b + 8 * i < 18446744073709551616` by (rpt (qpat_x_assum `0 < _` kall_tac) >> fs[]) >>
  `ix b i = n2w (w2n b + 8 * i)` by rewrite_tac [ix_def, GSYM word_add_n2w, n2w_w2n] >> pop_assum SUBST1_TAC >>
  simp_tac std_ss [n2w_11, dimword_64, ZERO_LT_dimword, wordsTheory.word_0_n2w] >>
  `(w2n b + 8 * i) MOD 18446744073709551616 = w2n b + 8 * i` by (irule LESS_MOD >> first_assum ACCEPT_TAC) >>
  asm_rewrite_tac [] >> qpat_x_assum `0 < w2n b` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac);
val apart_gen = tprove(``(!x. P x ==> ?i. i < n1 /\ x = ix (b1:word64) i) /\ (!x. Q x ==> ?j. j < n2 /\ x = ix (b2:word64) j) /\
   (!i j. i < n1 /\ j < n2 ==> (ix b1 i = ix b2 j <=> F)) ==> apart P Q``,
  rw[gpuLayoutTheory.apart_def] >> metis_tac[]);
val c_ac = tprove(``!x. ac ar asz x ==> ?i. i < asz /\ x = ix ar i``, rw[gpuLayoutTheory.ac_def] >> metis_tac[]);
val c_kc = tprove(``!x. kc k x ==> ?i. i < 25 /\ x = ix k i``, rw[gpuLayoutTheory.kc_def] >> metis_tac[]);
val c_lc = tprove(``ko + cap <= N ==> !x. lc (ix kr ko) cap x ==> ?i. i < N /\ x = ix kr i``,
  rw[gpuLayoutTheory.lc_def] >> qexists_tac `ko + i` >> rewrite_tac [ix_ix] >> decide_tac);
val c_tc = tprove(``n <= nsw ==> !x. tc bt n x ==> ?i. i < 2 * nsw /\ x = ix bt i``,
  rw[gpuLayoutTheory.tc_def]
  >- (qexists_tac `2 * b` >> conj_tac >- decide_tac >> rewrite_tac [ix_def, MULT_ASSOC] >> simp_tac arith_ss [])
  >- (qexists_tac `2 * b + 1` >> conj_tac >- decide_tac >> rewrite_tac [ix_def, LEFT_ADD_DISTRIB, MULT_ASSOC, GSYM word_add_n2w, WORD_ADD_ASSOC] >> simp_tac arith_ss []));
val c_bc = tprove(``n <= nsw ==> !x. bc bd n x ==> ?i. i < nsw /\ x = ix bd i``,
  rw[gpuLayoutTheory.bc_def] >> qexists_tac `b` >> rewrite_tac [ix_def] >> decide_tac);
val ix_add8 = tprove(``ix b a + n2w (8 * i) = ix b (a + i)``,
  rewrite_tac[ix_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB]);
val ix_add8c = tprove(``n2w (8 * i) + ix b a = ix b (i + a)``, once_rewrite_tac [WORD_ADD_COMM] >> rewrite_tac [ix_add8] >> simp_tac arith_ss []);
val c_wc = tprove(``SUM (MAP LENGTH bufs) <= mw ==> !x. wc (\h. ix bw (boff bufs h)) (denv k bufs hs bs ng gs) x ==> ?i. i < mw /\ x = ix bw i``,
  rw[gpuLayoutTheory.wc_def, denv_def, buf_size_def] >> qexists_tac `i + boff bufs h` >> rewrite_tac [ix_add8c] >>
  qspecl_then [`bufs`, `h`] mp_tac boff_le >> Cases_on `h < LENGTH bufs` >> fs[]);
val denv_fs = tprove(``(denv k bufs hs bs ng gs).handles = hs /\ (denv k bufs hs bs ng gs).bounds = bs /\
   (denv k bufs hs bs ng gs).sizes = buf_size bufs``, simp_tac (srw_ss()) [denv_def]);
val dg_stmt = ``gpu_geom gr ly gb dm /\ LENGTH hs <= ly.nsw /\ LENGTH bs <= ly.nsw /\ ko + cap <= gr.max_kernel_cells + ly.sl /\
   SUM (MAP LENGTH bufs) <= gr.max_words ==>
   dgeom dm ly.cb (ix ly.kr ko) cap ly.sr gr.max_scratch ly.cbt ly.cbd (\h. ix ly.bw (boff bufs h)) (denv k bufs hs bs ng gs)``;
val [hG, hH, hB, hK, hW] = strip_conj (fst (dest_imp dg_stmt));
val G = ASSUME hG;
fun fld s = rand (rator (valOf (List.find (fn t => term_to_string t = s) (find_terms (fn t => true) dg_stmt))))
  handle _ => raise Fail s;
val AC = INST [``ar:word64`` |-> ``ly.sr``, ``asz:num`` |-> ``gr.max_scratch``] c_ac;
val KC = INST [``k:word64`` |-> ``ly.cb``] c_kc;
val LC = MP (INST [``kr:word64`` |-> ``ly.kr``, ``N:num`` |-> ``gr.max_kernel_cells + ly.sl``] c_lc) (ASSUME hK);
val TC = MP (INST [``n:num`` |-> ``LENGTH (hs:num list)``, ``nsw:num`` |-> ``ly.nsw``, ``bt:word64`` |-> ``ly.cbt``] c_tc) (ASSUME hH);
val BC = MP (INST [``n:num`` |-> ``LENGTH (bs:num list)``, ``nsw:num`` |-> ``ly.nsw``, ``bd:word64`` |-> ``ly.cbd``] c_bc) (ASSUME hB);
val WC = MP (INST [``mw:num`` |-> ``gr.max_words``, ``bw:word64`` |-> ``ly.bw``] c_wc) (ASSUME hW);
val cells = [(AC, 10), (KC, 6), (LC, 4), (TC, 7), (BC, 8), (WC, 2)];
val aparts = List.concat (map (fn (P, p) => List.mapPartial (fn (Q, q) => if p = q then NONE else
   SOME (MATCH_MP apart_gen (LIST_CONJ [P, Q, MATCH_MP (apart_of p q) G]))) cells) cells);
val R2 = MATCH_MP (reg_of 2) G; val R10 = MATCH_MP (reg_of 10) G;
val _ = print (Int.toString (length aparts) ^ " aparts\n");
val RINJ2 = CONJUNCT2 (CONJUNCT2 (CONJUNCT2 R2));
val bnd_tac = `h < LENGTH bufs /\ i < LENGTH (EL h bufs)` by (qpat_x_assum `i < buf_size _ _` mp_tac >> rw[buf_size_def]) >>
   `boff bufs h + i < gr.max_words` by (mp_tac (Q.SPECL [`bufs`, `h`] boff_le) >> qpat_assum `SUM _ <= _` mp_tac >>
      qpat_assum `h < LENGTH bufs` mp_tac >> qpat_assum `i < LENGTH _` mp_tac >> rpt (pop_assum kall_tac) >> rpt strip_tac >> fs[]);
val dgeom_disp = tprove(dg_stmt,
  strip_tac >> rewrite_tac [gpuLayoutTheory.dgeom_def, denv_fs] >> rpt conj_tac >> TRY (FIRST (map ACCEPT_TAC aparts) >> NO_TAC)
  >- (mp_tac (List.nth (CONJUNCTS (REWRITE_RULE [chanRepTheory.gpu_geom_def] G), 3)) >> rpt (pop_assum kall_tac) >> simp_tac arith_ss [])
  >- (rw[gpuLayoutTheory.ac_def] >- metis_tac[R10] >> qspecl_then [`ly.sr`, `gr.max_scratch`, `i`] mp_tac (Q.GENL [`b`, `n`, `i`] ix_nz) >> impl_tac >- metis_tac[R10] >> disch_then ACCEPT_TAC)
  >- (rpt gen_tac >> BETA_TAC >> rewrite_tac [ix_add8] >> strip_tac >> bnd_tac >>
      `h' < LENGTH bufs /\ i' < LENGTH (EL h' bufs)` by (qpat_x_assum `i' < buf_size _ _` mp_tac >> rw[buf_size_def]) >>
      `boff bufs h' + i' < gr.max_words` by (mp_tac (Q.SPECL [`bufs`, `h'`] boff_le) >> qpat_assum `SUM _ <= _` mp_tac >>
         qpat_assum `h' < LENGTH bufs` mp_tac >> qpat_assum `i' < LENGTH _` mp_tac >> rpt (pop_assum kall_tac) >> rpt strip_tac >> fs[]) >>
      `boff bufs h + i = boff bufs h' + i'` by metis_tac[RINJ2] >>
      Cases_on `h = h'` >- (fs[]) >> metis_tac[boff_disj])
  >- (rpt gen_tac >> BETA_TAC >> rewrite_tac [ix_add8] >> strip_tac >> bnd_tac >> qspecl_then [`ly.bw`, `gr.max_words`, `boff bufs h + i`] mp_tac (Q.GENL [`b`, `n`, `i`] ix_nz) >> impl_tac >- metis_tac[R2] >> disch_then ACCEPT_TAC));
val denv_ws = tprove(``(denv k bufs hs bs ng gs).wsize = k.shared``, simp_tac (srw_ss()) [denv_def]);
val cb_lits = tprove(``(c:word64) + 48w = ix c 6 /\ c + 56w = ix c 7 /\ c + 64w = ix c 8 /\ c + 72w = ix c 9``, rewrite_tac [ix_def] >> EVAL_TAC);
val bt_ix = tprove(``(bt:word64) + n2w (16 * b) = ix bt (2 * b) /\ bt + n2w (16 * b + 8) = ix bt (2 * b + 1)``,
  rewrite_tac [ix_def, LEFT_ADD_DISTRIB, MULT_ASSOC] >> simp_tac arith_ss []);
val gm_stmt = ``gpu_geom gr ly gb dm /\
  M (ly.cb + 48w) = Word ly.cbt /\ M (ly.cb + 56w) = Word (n2w (LENGTH hs)) /\ M (ly.cb + 64w) = Word (ix ly.sr X) /\
  M (ly.cb + 72w) = Word (n2w k.shared) /\
  LENGTH hs <= ly.nsw /\ LENGTH hs < 2 ** 32 /\ k.shared < 2 ** 32 /\ gr.max_words < 2 ** 32 /\ X + k.shared <= gr.max_scratch /\
  SUM (MAP LENGTH bufs) <= gr.max_words /\
  (!b. b < LENGTH hs ==> EL b hs < LENGTH bufs /\ M (ly.cbt + n2w (16 * b)) = Word (ix ly.bw (boff bufs (EL b hs))) /\
        M (ly.cbt + n2w (16 * b + 8)) = Word (n2w (LENGTH (EL (EL b hs) bufs)))) /\
  (!b i. b < LENGTH bufs /\ i < LENGTH (EL b bufs) ==> M (ix ly.bw (boff bufs b + i)) = Word (w2w (EL i (EL b bufs)))) ==>
  gmem_at M dm ly.cb (denv k bufs hs bs ng gs) ly.cbt (\h. ix ly.bw (boff bufs h)) (ix ly.sr X) 0 (buf_mem bufs)``;
val gG = ASSUME (hd (strip_conj (fst (dest_imp gm_stmt))));
val R2g = MATCH_MP (reg_of 2) gG; val R6g = MATCH_MP (reg_of 6) gG; val R7g = MATCH_MP (reg_of 7) gG; val R10g = MATCH_MP (reg_of 10) gG;
val gmG_tac = `h < LENGTH bufs /\ i < LENGTH (EL h bufs)` by (qpat_x_assum `i < buf_size _ _` mp_tac >> rw[buf_size_def]) >>
          `boff bufs h + i < gr.max_words` by (mp_tac (Q.SPECL [`bufs`, `h`] boff_le) >> qpat_assum `SUM _ <= _` mp_tac >>
             qpat_assum `h < LENGTH bufs` mp_tac >> qpat_assum `i < LENGTH _` mp_tac >> rpt (pop_assum kall_tac) >> rpt strip_tac >> fs[]) >>
          rpt conj_tac >- metis_tac[R2g]
          >- (qspecl_then [`ly.bw`, `gr.max_words`, `boff bufs h + i`] mp_tac (Q.GENL [`b`, `n`, `i`] ix_nz) >> impl_tac >- metis_tac[R2g] >> disch_then ACCEPT_TAC)
          >- (strip_tac >> rewrite_tac [buf_mem_def] >> asm_rewrite_tac [] >> first_x_assum irule >> conj_tac >> first_assum ACCEPT_TAC);
val gmS_tac = `X + i < gr.max_scratch` by (qpat_x_assum `i < _` mp_tac >> qpat_x_assum `X + _ <= _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
          rpt conj_tac >- metis_tac[R10g]
          >- (qspecl_then [`ly.sr`, `gr.max_scratch`, `X + i`] mp_tac (Q.GENL [`b`, `n`, `i`] ix_nz) >> impl_tac >- metis_tac[R10g] >> disch_then ACCEPT_TAC)
          >- (simp_tac (srw_ss()) []);
val gmem_disp = tprove(gm_stmt,
  strip_tac >> RULE_ASSUM_TAC (REWRITE_RULE [cb_lits, bt_ix]) >> rewrite_tac [gpuSwpTheory.gmem_at_def, denv_fs, denv_ws] >> BETA_TAC >> rewrite_tac [cb_lits, bt_ix] >>
  `!c. c < 25 ==> ix ly.cb c IN dm` by metis_tac[R6g] >>
  `!b. b < LENGTH bufs ==> LENGTH (EL b bufs) < 2 ** 32` by (rpt strip_tac >> drule boff_le >> qpat_x_assum `SUM _ <= _` mp_tac >> qpat_x_assum `gr.max_words < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >> TRY (first_assum irule >> simp_tac arith_ss [] >> NO_TAC)
  >- (gen_tac >> strip_tac >> qpat_x_assum `!b. b < LENGTH hs ==> _` (qspec_then `b` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      strip_tac >> asm_rewrite_tac [buf_size_def] >>
      `2 * b < 2 * ly.nsw /\ 2 * b + 1 < 2 * ly.nsw` by (qpat_x_assum `b < LENGTH hs` mp_tac >> qpat_x_assum `LENGTH hs <= _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
      rpt conj_tac >> TRY (metis_tac[R7g] >> NO_TAC) >> res_tac)
  >- (gen_tac >> rewrite_tac [gpuRepTheory.vloc_def, denv_fs, denv_ws] >> strip_tac >> rveq >> rewrite_tac [gpuRepTheory.addr_def] >> BETA_TAC >> rewrite_tac [ix_add8]
      >- gmG_tac >- gmS_tac));
val prep_cells = tprove(``prep_mem M k ar nr d ba sh gs ng (k + 48w) = M (k + 48w) /\ prep_mem M k ar nr d ba sh gs ng (k + 56w) = M (k + 56w) /\
   prep_mem M k ar nr d ba sh gs ng (k + 64w) = Word (ix ar (gs * nr + gs * d * 5 + gs)) /\
   prep_mem M k ar nr d ba sh gs ng (k + 72w) = Word (n2w sh)``,
  rewrite_tac [gpuLoadTheory.prep_mem_def, combinTheory.APPLY_UPDATE_THM, ix_def] >>
  simp_tac (srw_ss()) [WORD_EQ_ADD_LCANCEL, blastLib.BBLAST_PROVE ``!k:word64. (k = k + 48w <=> F) /\ (k = k + 56w <=> F) /\ (k = k + 64w <=> F) /\ (k = k + 72w <=> F)``]);
val len_pairs = tprove(``!n. LENGTH (FLAT (GENLIST (\c. [f c; g c]) n)) = 2 * n``,
  Induct >> simp[GENLIST, rich_listTheory.FLAT_SNOC]);
val el_pairs = tprove(``!n b. b < n ==> EL (2 * b) (FLAT (GENLIST (\c. [f c; g c]) n)) = f b /\
   EL (2 * b + 1) (FLAT (GENLIST (\c. [f c; g c]) n)) = g b``,
  Induct >- simp[] >> rpt gen_tac >> strip_tac >> rewrite_tac [GENLIST, rich_listTheory.FLAT_SNOC] >> BETA_TAC >> Cases_on `b < n`
  >- (`2 * b < LENGTH (FLAT (GENLIST (\c. [f c; g c]) n)) /\ 2 * b + 1 < LENGTH (FLAT (GENLIST (\c. [f c; g c]) n))` by simp[len_pairs] >>
      simp[EL_APPEND1])
  >- (`b = n` by decide_tac >> rveq >> simp[EL_APPEND2, len_pairs]));
val wlen_d = tprove(``LENGTH (words_of m a n) = n``, simp[words_of_def]);
fun nrator n c = if n = 0 then c else RATOR_CONV (nrator (n - 1) c);
val hs_el = tprove(``m + 4 <= n /\ j < m ==> EL j (MAP w2n (TAKE m (DROP 4 (words_of f a n)))) = w2n (get_word f (a + 4 * (j + 4)))``,
  strip_tac >> `j < LENGTH (TAKE m (DROP 4 (words_of f a n)))` by simp[LENGTH_TAKE, wlen_d] >>
  simp[EL_MAP, EL_TAKE] >> `j + 4 < LENGTH (words_of f a n)` by simp[wlen_d] >>
  simp[rich_listTheory.EL_DROP, ws_el, wlen_d]);
val lo_conv = tprove(``L < 2 ** 32 ==> (w2w (x:word32) <+ (n2w L : word64) <=> w2n x < L)``,
  strip_tac >> `w2n x < 2 ** 32` by (assume_tac (INST_TYPE [alpha |-> ``:32``] w2n_lt) >> fs[]) >>
  rw[w2w_def, word_lo_n2w] >> fs[]);
val cb_lits2 = tprove(``(c:word64) + 48w = ix c 6 /\ c + 56w = ix c 7 /\ c + 80w = ix c 10 /\ c + 88w = ix c 11``, rewrite_tac [ix_def] >> EVAL_TAC);
val w32b = REWRITE_RULE [dimword_32] (INST_TYPE [alpha |-> ``:32``] w2n_lt);
val nh4 = ``w2n (get_word (h : host).mem (a + 12)) + 4 <= n``;
val disp_len = tprove(``LENGTH (dispatch k bufs hs bs ng gs) = LENGTH bufs /\
   !b. b < LENGTH bufs ==> LENGTH (EL b (dispatch k bufs hs bs ng gs)) = LENGTH (EL b bufs)``,
  rw[dispatch_def, write_back_def, EL_MAPi]);
val disp_maplen = tprove(``MAP LENGTH (dispatch k bufs hs bs ng gs) = MAP LENGTH bufs``,
  rw[LIST_EQ_REWRITE, EL_MAP, disp_len]);
val disp_boff = tprove(``boff (dispatch k bufs hs bs ng gs) b = boff bufs b``, rw[boff_def, MAP_TAKE, disp_maplen]);
val dr_stmt = ``chan_rep gr g M gb ly /\ gpu_geom gr ly gb dm /\
  (!x. in_gpu gr ly gb x /\ x <> ix gb 0 /\ (!b i. b < LENGTH g.bufs /\ i < LENGTH (EL b g.bufs) ==> x <> ix ly.bw (boff g.bufs b + i)) ==> M' x = M x) /\
  (!b i. b < LENGTH g.bufs /\ i < LENGTH (EL b g.bufs) ==> M' (ix ly.bw (boff g.bufs b + i)) = Word (w2w (EL i (EL b (dispatch k g.bufs hs bs ng gs))))) ==>
  chan_rep gr (g with bufs := dispatch k g.bufs hs bs ng gs) M' gb ly``;
val disp_rep = tprove(dr_stmt,
  strip_tac >> drule geom_regs1 >> drule geom_apart1 >> rpt strip_tac >>
  qpat_x_assum `chan_rep _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [chan_rep_def]) >>
  `!b i. b < LENGTH g.bufs /\ i < LENGTH (EL b g.bufs) ==> boff g.bufs b + i < gr.max_words` by
     (rpt strip_tac >> drule boff_le >> qpat_x_assum `buf_words g <= _` mp_tac >> rewrite_tac [buf_words_def] >> decide_tac) >>
  `!k. 0 < k /\ k < 26 ==> M' (ix gb k) = M (ix gb k)` by (rpt strip_tac >> first_x_assum irule >> simp[in_gpu_regs] >> rpt strip_tac >> res_tac >> clash_tac) >>
  `(!i. i < 2 * gr.max_buffers ==> M' (ix ly.bt i) = M (ix ly.bt i)) /\
   (!i. i < gr.max_kernels ==> M' (ix ly.kt i) = M (ix ly.kt i)) /\
   (!i. i < gr.max_kernel_cells + ly.sl ==> M' (ix ly.kr i) = M (ix ly.kr i)) /\
   (!i. i < gr.max_words ==> M' (ix ly.fw i) = M (ix ly.fw i))` by
    (rpt conj_tac >> rpt strip_tac >> first_x_assum irule >> simp[in_gpu_regs] >> rpt strip_tac >> TRY (res_tac >> clash_tac) >> clash_tac) >>
  rewrite_tac [chan_rep_def] >> simp_tac (srw_ss()) [buf_words_def, disp_maplen, disp_len, disp_boff, kernels_cells_def] >>
  fs[buf_words_def, kernels_cells_def] >> rpt conj_tac >> TRY (first_x_assum (qspec_then `0` mp_tac) >> NO_TAC)
  >- (rpt strip_tac >> irule load_at_frame >> qexists_tac `M` >> reverse conj_tac >- fs[] >> imp_res_tac koff_le >> fs[kernels_cells_def] >> rw[ix_ix])
  >- (irule frame_rep_frame >> qexists_tac `M` >> rw[] >> res_tac >> fs[]));
val dr2_stmt = ``chan_rep gr g M gb ly /\ gpu_geom gr ly gb dm /\
  (!k. 0 < k /\ k < 26 ==> M' (ix gb k) = M (ix gb k)) /\
  (!i. i < 2 * gr.max_buffers ==> M' (ix ly.bt i) = M (ix ly.bt i)) /\
  (!i. i < gr.max_kernels ==> M' (ix ly.kt i) = M (ix ly.kt i)) /\
  (!i. i < gr.max_kernel_cells + ly.sl ==> M' (ix ly.kr i) = M (ix ly.kr i)) /\
  (!i. i < gr.max_words ==> M' (ix ly.fw i) = M (ix ly.fw i)) /\
  (!b i. b < LENGTH g.bufs /\ i < LENGTH (EL b g.bufs) ==> M' (ix ly.bw (boff g.bufs b + i)) = Word (w2w (EL i (EL b (dispatch k g.bufs hs bs ng gs))))) ==>
  chan_rep gr (g with bufs := dispatch k g.bufs hs bs ng gs) M' gb ly``;
val disp_rep2 = tprove(dr2_stmt,
  strip_tac >> drule geom_regs1 >> drule geom_apart1 >> rpt strip_tac >>
  qpat_x_assum `chan_rep _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [chan_rep_def]) >>
  rewrite_tac [chan_rep_def] >> simp_tac (srw_ss()) [buf_words_def, disp_maplen, disp_len, disp_boff, kernels_cells_def] >>
  fs[buf_words_def, kernels_cells_def] >> rpt conj_tac >> TRY (first_x_assum (qspec_then `0` mp_tac) >> NO_TAC)
  >- (rpt strip_tac >> irule load_at_frame >> qexists_tac `M` >> reverse conj_tac >- fs[] >> imp_res_tac koff_le >> fs[kernels_cells_def] >> rw[ix_ix])
  >- (irule frame_rep_frame >> qexists_tac `M` >> rw[] >> res_tac >> fs[]));

val _ = g `^dsp_goal`;
val _ = e (strip_tac >> drule geom_regs1 >> strip_tac >> fs[host_rep_def] >>
  `ly.nsw < 2 ** 61 /\ gr.max_kernel_cells + ly.sl < 2 ** 61 /\ gr.max_kernels < 2 ** 61 /\ n < 2 ** 61` by fs[] >>
  unfold_rep >> simp([chan_dispatch_body_def] @ evs2));
val _ = e (`10 * n + gr.max_kernel_cells + 100 <= t.clock` by (drule clk0 >> simp[words_of_def]));
val _ = e (rdw_tac `pa + n2w a` "a");
val _ = e (rdw_tac `pa + n2w a + 4w` "a + 4");
val _ = e (rdw_tac `pa + n2w a + 8w` "a + 8");
val _ = e (rdw_tac `pa + n2w a + 12w` "a + 12");
val _ = e (`w2n (get_word (h : host).mem (a + 12)) <= n - 4` by
             (qpat_x_assum `w2n (EL 3 _) <= _` mp_tac >> simp[words_of_def, EL_GENLIST]) >>
           `n - 4 < 2 ** 64` by fs[] >> simp[sub4, w2w_n2w, word_lo_n2w] >>
           `w2n (get_word (h : host).mem (a + 12)) < 18446744073709551616` by (assume_tac (Q.INST [`x` |-> `get_word h.mem (a + 12)`] w32_lt) >> decide_tac) >>
           simp evs2);
val _ = e (simp [w32_mod] >> Cases_on `w2n (get_word (h : host).mem a) < LENGTH g.kernels` >> simp evs2 >>
           TRY (`t.clock - 4 <> 0` by decide_tac >> simp (CONJUNCTS tail_refused_codes @ evs2) >>
                simp ([state_component_equality] @ spec_ss) >> NO_TAC));
val _ = e (at_state hk_inst >> impl_tac);
val _ = e (simp [FLOOKUP_UPDATE] >> rpt conj_tac);
val _ = e (rpt strip_tac >> simp (FLOOKUP_UPDATE :: evs2) >> rewrite_tac [hk_addr]);
val _ = e (rpt strip_tac >> rewrite_tac[add_assoc_n2w] >>
     asm_with ["in_gpu", "h.mem"] (fn th => mp_tac (Q.SPEC `a + (q + 4 * (c + 4))` th)) >> simp[]);
val _ = e (disch_then (qx_choose_then `ck1` strip_assume_tac) >> pop_assum SUBST1_TAC >> IF_CASES_TAC);
val _ = r 1;
val _ = e (simp evs2 >> simp ([state_component_equality] @ spec_ss) >> DEP_REWRITE_TAC [hs_ok] >>
  qpat_x_assum `~!c. _` (assume_tac o SIMP_RULE (srw_ss()) []) >> asm_simp_tac (srw_ss()) [reply_word_def, refusal_code_def, gframe_refl]);
val _ = e (conj_tac >- decide_tac >> qpat_x_assum `LENGTH g.bufs <= gr.max_buffers` mp_tac >> qpat_x_assum `16 * gr.max_buffers + _ < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac);
val _ = e (simp evs2);
val _ = e (`n2w (8 * w2n (get_word (h : host).mem a)) + ly.kt IN t.memaddrs` by
     (qpat_x_assum `!i. i < gr.max_kernels ==> ix ly.kt i IN _` (qspec_then `w2n (get_word h.mem a)` mp_tac) >> simp[ix_def]) >>
   simp evs2);
val _ = e (DEP_REWRITE_TAC [nbd_eq] >> conj_tac >- simp[]);
val rd_side = [
  simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC,
  simp_tac (srw_ss()) [] >> decide_tac,
  rpt strip_tac >> simp_tac (srw_ss()) [] >> rewrite_tac[add_assoc_n2w] >>
     asm_with ["in_gpu", "h.mem"] (fn th => mp_tac (Q.SPEC `a + 4 * (4 + w2n (get_word (h : host).mem (a + 12)) + c) + q` th)) >> simp[],
  rpt strip_tac >> simp_tac (srw_ss()) [] >> qpat_x_assum `!i. i < ly.nsw ==> ix ly.cbd i IN _` (qspec_then `c` mp_tac) >>
     simp[ix_def],
  simp_tac (srw_ss()) [] >> decide_tac];
fun step1 () = e (FIRST (map (fn t => t >> NO_TAC) rd_side));
val _ = e (DEP_ONCE_REWRITE_TAC [rd_inst] >> conj_tac);
val _ = e (rpt conj_tac >> TRY (simp_tac (srw_ss()) [FLOOKUP_UPDATE] >> NO_TAC));
val _ = step1 ();
val _ = step1 ();
val _ = e (rpt strip_tac >> asm_simp_tac (srw_ss()) (FLOOKUP_UPDATE :: evs2));
val _ = e (rewrite_tac [hk_addr] >> AP_TERM_TAC >> AP_TERM_TAC >> decide_tac);
val _ = step1 ();
val _ = e (rpt strip_tac >> qpat_x_assum `byte_align _ = _` (assume_tac o REWRITE_RULE [add_assoc_n2w] o BETA_RULE) >>
     asm_with ["in_gpu", "h.mem"] (fn th => mp_tac (Q.SPEC `a + 4 * (4 + w2n (get_word (h : host).mem (a + 12)) + c) + q` th)) >>
     impl_tac >- decide_tac >> strip_tac);
val _ = e (qpat_x_assum `~in_gpu _ _ _ _` mp_tac >> qpat_x_assum `byte_align _ = _` SUBST1_TAC >>
     `ly.cbd + n2w (8 * c') = ix ly.cbd c'` by simp[ix_def] >> pop_assum SUBST1_TAC >> simp[in_gpu_regs] >> decide_tac);
val _ = step1 ();
val _ = step1 ();
val _ = e (simp (evs2 @ [put_cells_def]));
val _ = e (asm_with ["dec_kernel"] (qspec_then `w2n (get_word (h : host).mem a)` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
   strip_tac >> qpat_x_assum `dec_kernel _ = _` (fn th => assume_tac th >> strip_assume_tac (MATCH_MP dkernel_ok (REWRITE_RULE [GSYM dkernel_eq] th))));
val _ = e (qmatch_goalsub_abbrev_tac `put_cells ly.cbd 0 VS t.memory` >> qabbrev_tac `M1 = put_cells ly.cbd 0 VS t.memory` >>
  `!x. (!i. i < LENGTH VS ==> x <> ix ly.cbd i) ==> M1 x = t.memory x` by
    (rpt strip_tac >> qunabbrev_tac `M1` >> `ly.cbd = ix ly.cbd 0` by simp[ix_def] >> pop_assum (fn th => once_rewrite_tac[th]) >>
     irule put_cells_ix_other >> fs[]) >>
  `LENGTH VS <= ly.nsw` by simp[Abbr `VS`]);
fun m1_ix b i = let val q = [QUOTE ("M1 (ix " ^ b ^ " " ^ Int.toString i ^ ") = t.memory (ix " ^ b ^ " " ^ Int.toString i ^ ")")] in
  q by (qpat_x_assum `!x. _ ==> M1 x = t.memory x` irule >> rpt strip_tac >> clash_tac) end;
val _ = e (MAP_EVERY (m1_ix "gb") [2, 10, 17, 18, 24, 25] >>
  `koff g.kernels (w2n (get_word (h : host).mem a)) + kernel_cells (EL (w2n (get_word h.mem a)) g.kernels) <= gr.max_kernel_cells` by
     (qspecl_then [`g.kernels`, `w2n (get_word h.mem a)`] mp_tac koff_le >> impl_tac >- first_assum ACCEPT_TAC >>
      qpat_x_assum `kernels_cells g <= _` mp_tac >> simp_tac (srw_ss()) [kernels_cells_def] >> decide_tac) >>
  `n2w (8 * koff g.kernels (w2n (get_word (h : host).mem a))) + ly.kr = ix ly.kr (koff g.kernels (w2n (get_word h.mem a)))` by simp[ix_def] >>
  `!j. j < kernel_cells (EL (w2n (get_word (h : host).mem a)) g.kernels) ==>
       M1 (ix ly.kr (koff g.kernels (w2n (get_word h.mem a)) + j)) = t.memory (ix ly.kr (koff g.kernels (w2n (get_word h.mem a)) + j))` by
     (rpt strip_tac >> qpat_x_assum `!x. _ ==> M1 x = t.memory x` irule >> rpt strip_tac >> clash_tac));
val _ = e (sg `load_at M1 (ix ly.kr (koff g.kernels (w2n (get_word (h : host).mem a)))) (EL (w2n (get_word h.mem a)) g.kernels)`);
val _ = e (irule load_at_frame >> qexists_tac `t.memory` >> conj_tac);
val _ = e (rewrite_tac[ix_ix] >> first_assum ACCEPT_TAC);
val _ = e (qpat_x_assum `n2w _ + ly.kr = _` (fn th => assume_tac th >> SUBST1_TAC (SYM th)) >> first_assum ACCEPT_TAC);
val _ = e (rpt (qpat_x_assum `M1 (ix gb _) = _` (assume_tac o SIMP_RULE (srw_ss()) [ix_def])));
val _ = e (simp evs2);
val kht = ``w2n (get_word (h : host).mem (a:num))``;
val Kt = ``EL ^kht (g:gpu).kernels``;
val sr_th = SPEC_ALL call_srank;
fun fv s th = hd (List.filter (fn v => fst (dest_var v) = s) (free_vars (concl th)));
fun gv s = hd (List.filter (fn v => fst (dest_var v) = s) (free_varsl (snd (top_goal ()) :: fst (top_goal ()))));
val lyv = gv "ly"; val grv = gv "gr";
val Lt = ``n2w (8 * koff (g:gpu).kernels ^kht) + ^lyv.kr``;
val sr_inst = INST [fv "ro" sr_th |-> ``nodes ^Lt 0 (scells ^Kt.body)``, fv "bd" sr_th |-> ``^lyv.cbd``,
   fv "c" sr_th |-> ``^grv.max_work + 1``, fv "s" sr_th |-> ``^Kt.body``,
   fv "env" sr_th |-> ``denv ^Kt (g:gpu).bufs (MAP w2n (TAKE (w2n (get_word h.mem ((a:num) + 12))) (DROP 4 (words_of h.mem a n)))) (MAP w2n (DROP (w2n (get_word h.mem (a + 12))) (DROP 4 (words_of h.mem a n)))) (w2n (get_word h.mem (a + 4))) (w2n (get_word h.mem (a + 8)))``,
   fv "a" sr_th |-> ``^Lt + 64w``] sr_th;
val sr_side = [
  simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC,
  irule stmt_ok_loops_small >> first_assum (irule_at Any),
  qpat_x_assum `gpu_geom _ _ _ _` mp_tac >> simp_tac (srw_ss()) [gpu_geom_def] >> rpt strip_tac >> decide_tac,
  simp_tac (srw_ss()) (FLOOKUP_UPDATE :: denv_def :: LENGTH_MAP :: LENGTH_DROP :: words_of_def :: LENGTH_GENLIST :: evs2) >> NO_TAC,
  simp_tac (srw_ss()) (FLOOKUP_UPDATE :: denv_def :: LENGTH_MAP :: LENGTH_DROP :: words_of_def :: LENGTH_GENLIST :: evs2) >>
     DEP_REWRITE_TAC [nbd_eq] >> simp[],
  simp_tac (srw_ss()) [] >> qpat_x_assum `load_at M1 _ _` mp_tac >> simp_tac (srw_ss()) [load_at_def, ix_def] >> strip_tac >> first_assum ACCEPT_TAC,
  simp_tac (srw_ss()) [] >> qpat_x_assum `koff _ _ + kernel_cells _ <= _` mp_tac >> simp_tac (srw_ss()) [kernel_cells_def] >> decide_tac];
val bs_el = prove(``m + 4 <= n /\ j < n - (m + 4) ==>
   EL j (MAP w2n (DROP m (DROP 4 (words_of f a n)))) = w2n (get_word f (a + 4 * (j + (m + 4))))``,
  strip_tac >> simp[words_of_def, EL_MAP, EL_DROP, EL_GENLIST]);
val bs_len = prove(``LENGTH (MAP w2n (DROP m (DROP 4 (words_of f a n)))) = n - (m + 4)``, simp[words_of_def]);
val _ = e (at_state sr_inst >> impl_tac);
val _ = e (rpt conj_tac >> TRY (FIRST (map (fn t => t >> NO_TAC) sr_side)));
val _ = e (simp_tac (srw_ss()) [SUBSET_DEF, nodes_def, PULL_EXISTS] >> rpt strip_tac >>
     qpat_assum `n2w _ + ly.kr = _` SUBST1_TAC >> rewrite_tac [ix_ix] >>
     qpat_x_assum `!i. i < ly.sl + gr.max_kernel_cells ==> ix ly.kr i IN _` irule >>
     qpat_x_assum `koff _ _ + kernel_cells _ <= _` mp_tac >> qpat_x_assum `i < 8 + _` mp_tac >> simp_tac (srw_ss()) [kernel_cells_def, scells_eq] >> decide_tac);
val _ = e (simp_tac (srw_ss()) [bnds_at_def, denv_def, bs_len] >> conj_tac >- (qpat_x_assum `n < 4294967296` mp_tac >> simp_tac (srw_ss()) [] >> decide_tac) >> rpt strip_tac);
val _ = e (qpat_x_assum `!i. i < ly.nsw ==> ix ly.cbd i IN _` (qspec_then `j` mp_tac) >> simp_tac (srw_ss()) [ix_def] >> disch_then irule >> decide_tac);
val _ = e (qunabbrev_tac `M1` >> once_rewrite_tac [WORD_ADD_COMM] >>
   qspecl_then [`VS`, `0`, `j`, `t.memory`] mp_tac (Q.GEN `b` put_cells_at |> Q.SPEC `ly.cbd`) >>
   impl_tac >- (simp[Abbr `VS`] >> decide_tac) >> simp_tac (srw_ss()) [] >> disch_then SUBST1_TAC >>
   DEP_REWRITE_TAC [bs_el] >> conj_tac >- decide_tac >> simp[Abbr `VS`, EL_GENLIST, w2w_def]);
val _ = e (DEP_REWRITE_TAC [bs_el] >> conj_tac >- decide_tac >> rewrite_tac [w32_lt]);
val cap_if = prove(``FLOOKUP s.locals cv = SOME (ValWord cw) /\ FLOOKUP s.locals xv = SOME (ValWord xw) ==>
   evaluate (If (Cmp Lower (Var Local cv) (Var Local xv)) (Seq (Annot l1 l1') (Assign Local xv (Var Local cv))) (Seq (Annot l2 l2') Skip), (s : (64, 'ffi) panSem$state)) =
   (NONE, s with locals := s.locals |+ (xv, ValWord (n2w (MIN (w2n xw) (w2n (cw : word64))))))``,
  strip_tac >> simp evs2 >> rw[MIN_DEF, WORD_LO] >> simp evs2 >> simp[state_component_equality] >>
  Cases_on `w2n cw < w2n xw` >> fs[] >> TRY decide_tac >> TRY (`cw = xw` by (`w2n cw = w2n xw` by decide_tac >> fs[w2n_11])) >> rw[] >>
  irule EQ_SYM >> irule FUPDATE_ELIM >> fs[FLOOKUP_DEF]);
val ev_core3 = LIST_CONJ (filter (fn th => not (has_con "If" th)) (CONJUNCTS ev_core2));
val evs3 = cap_if :: ev_core3 :: tl evs2;
val mw1 = prove(``m < 2 ** 31 ==> (m + 1) MOD 18446744073709551616 = m + 1``, strip_tac >> irule LESS_MOD >> fs[]);
val _ = e (`gr.max_work < 2 ** 31` by (qpat_x_assum `gpu_geom _ _ _ _` mp_tac >> simp_tac (srw_ss()) [gpu_geom_def] >> rpt strip_tac) >>
   disch_then (qx_choose_then `ck2` strip_assume_tac) >> pop_assum SUBST1_TAC);
val _ = e (qmatch_goalsub_abbrev_tac `MIN (srank ENV _) _` >> qmatch_goalsub_abbrev_tac `MIN SR0 (gr.max_work + 1)` >>
   `MIN SR0 (gr.max_work + 1) < 18446744073709551616` by (rw[MIN_DEF] >> fs[]) >>
   qabbrev_tac `SR = MIN SR0 (gr.max_work + 1)` >>
   `!x:word32. w2n x MOD 18446744073709551616 = w2n x` by (gen_tac >> MATCH_ACCEPT_TAC w32_mod) >>
   `(gr.max_work + 1) MOD 18446744073709551616 = gr.max_work + 1` by (irule mw1 >> first_assum ACCEPT_TAC));
val _ = e (simp_tac (srw_ss()) ([set_var_def, FLOOKUP_UPDATE] @ evs3) >> asm_rewrite_tac []);
val cap_pat = lhs (snd (dest_imp (concl (SPEC_ALL cap_if))));
fun cap_tac (asl, w) =
  let val ev = hd (find_terms (fn x => can (match_term cap_pat) x) w)
      val th = PART_MATCH (lhs o snd o dest_imp) cap_if ev
      val (h1, h2) = dest_conj (fst (dest_imp (concl th)))
      fun value h = rand (rand (rand (rhs (concl (SIMP_CONV (srw_ss()) [FLOOKUP_UPDATE] (lhs h))))))
      val cwv = rand (rand (rand (rhs h1))) val xwv = rand (rand (rand (rhs h2)))
      val th1 = INST [cwv |-> value h1, xwv |-> value h2] th
      val th2 = MP th1 (EQT_ELIM (SIMP_CONV (srw_ss()) [FLOOKUP_UPDATE] (fst (dest_imp (concl th1)))))
  in PURE_ONCE_REWRITE_TAC [th2] (asl, w) end;
val cap_step = cap_tac >> simp_tac (srw_ss()) ([set_var_def, FLOOKUP_UPDATE, w32_mod, mw1, word_mul_n2w] @ evs3);
val _ = e cap_step;
val _ = e cap_step;
val _ = e cap_step;
val _ = e cap_step;
val min_mul64 = prove(``c <= 2147483649 ==> MIN a c * MIN b c < 18446744073709551616``,
  strip_tac >> `MIN a c <= c /\ MIN b c <= c` by rw[MIN_DEF] >>
  `MIN a c * MIN b c <= c * c` by (irule LESS_MONO_MULT2 >> simp[]) >>
  `c * c <= 2147483649 * 2147483649` by (irule LESS_MONO_MULT2 >> simp[]) >> decide_tac);
val minmul_mod = prove(``c <= 2147483649 ==> (MIN a c * MIN b c) MOD 18446744073709551616 = MIN a c * MIN b c``,
  strip_tac >> irule LESS_MOD >> irule min_mul64 >> first_assum ACCEPT_TAC);
val _ = e (`(gr.max_work + 1) MOD 18446744073709551616 = gr.max_work + 1` by (irule mw1 >> first_assum ACCEPT_TAC) >>
   pop_assum (fn th => rewrite_tac [th]) >> DEP_REWRITE_TAC [minmul_mod] >> conj_tac);
val _ = e (qpat_x_assum `gr.max_work < _` mp_tac >> rewrite_tac [EVAL ``2n ** 31``] >> decide_tac);
val _ = e (`SR MOD 18446744073709551616 = SR` by (irule LESS_MOD >> first_assum ACCEPT_TAC) >> pop_assum SUBST1_TAC >>
   qunabbrev_tac `SR` >> DEP_REWRITE_TAC [minmul_mod] >>
   conj_tac >- (qpat_x_assum `gr.max_work < _` mp_tac >> rewrite_tac [EVAL ``2n ** 31``] >> decide_tac) >>
   rewrite_tac [GSYM min_fuel]);
val fuel_eq = prove(``c < 18446744073709551616 ==> ((n2w (MIN x c) = (n2w c : word64)) <=> c <= x)``,
  strip_tac >> `MIN x c < 18446744073709551616` by rw[MIN_DEF] >> simp[] >> rw[MIN_DEF]);
val _ = e (`gr.max_work + 1 < 18446744073709551616` by (qpat_x_assum `gr.max_work < _` mp_tac >> rewrite_tac [EVAL ``2n ** 31``] >> decide_tac) >>
   simp ([fuel_eq] @ evs2));
val _ = e (qmatch_goalsub_abbrev_tac `gr.max_work + 1 <= FU` >> Cases_on `gr.max_work + 1 <= FU` >> asm_rewrite_tac [] >> simp_tac (srw_ss()) []);
val _ = e (qpat_x_assum `_ <= ck2` (assume_tac o SIMP_RULE (srw_ss()) []) >>
   qpat_x_assum `koff _ _ + kernel_cells _ <= _` (assume_tac o SIMP_RULE (srw_ss()) [kernel_cells_def]) >>
   `ck2 <> 0` by decide_tac);
val _ = e (simp (CONJUNCTS tail_refused_codes @ evs2) >>
   simp ([state_component_equality] @ spec_ss) >> DEP_REWRITE_TAC [hs_ok] >>
   simp_tac (srw_ss()) [dispatch_fuel_def, denv_def]);
val _ = e (qpat_x_assum `!c. _ ==> _ <+ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
   qpat_x_assum `gr.max_work + 1 <= FU` mp_tac >> simp_tac (srw_ss()) [Abbr `FU`, denv_def] >> strip_tac >>
   conj_tac >- (conj_tac >- decide_tac >> qpat_x_assum `LENGTH g.bufs <= gr.max_buffers` mp_tac >> qpat_x_assum `16 * gr.max_buffers + _ < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
   asm_simp_tac (srw_ss()) [reply_word_def, refusal_code_def]);
fun nobuf_tac (asl, w) =
  let val cands = filter (fn x => String.isSubstring "<₊ n2w (LENGTH" (term_to_string x)) (find_terms is_exists w)
      val tm = hd (Listsort.sort (fn (x, y) => Int.compare (term_size x, term_size y)) cands)
      val asm = valOf (List.find (fn a => is_forall a andalso String.isSubstring "<₊ n2w (LENGTH" (term_to_string a)) asl)
      val th = prove (mk_eq (tm, F), assume_tac (ASSUME asm) >> simp_tac bool_ss [] >> metis_tac[])
  in rewrite_tac [th] (asl, w) end;
val fuel_fac = prove(``mw + 1 <= s * x * y ==> ~(x * y * s <= mw:num)``,
  `x * y * s = s * x * y` by (CONV_TAC (LHS_CONV (REWR_CONV MULT_COMM)) >> rewrite_tac [MULT_ASSOC]) >>
  pop_assum SUBST1_TAC >> qspec_tac (`s * x * y`, `p`) >> rpt strip_tac >> decide_tac);
fun env_fields asl =
  let val envab = valOf (List.find (fn a => markerSyntax.is_abbrev a andalso term_to_string (lhs (rand a)) = "ENV") asl)
  in MP (prove (mk_imp (envab, ``ENV.ngroups = w2n (get_word (h:host).mem (a + 4)) /\ ENV.gs = w2n (get_word h.mem (a + 8))``),
          rewrite_tac [markerTheory.Abbrev_def] >> disch_then SUBST1_TAC >> simp_tac (srw_ss()) [denv_def])) (ASSUME envab) end;
fun fuel_tac (asl, w) =
  let val asm = valOf (List.find (fn a => String.isPrefix "gr.max_work + 1 ≤" (term_to_string a)) asl)
  in (rewrite_tac [env_fields asl] >> rewrite_tac [EQF_INTRO (MATCH_MP fuel_fac (ASSUME asm))]) (asl, w) end;
val _ = e (nobuf_tac >> fuel_tac >> simp_tac (srw_ss()) [] >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [gframe_refl]);
val m1_rep_tac =
  `chan_rep gr g M1 gb ly` by (irule chan_rep_reads >> qexists_tac `t.memory` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     rpt strip_tac >> qpat_x_assum `!x. _ ==> M1 x = t.memory x` irule >> rpt strip_tac >> clash_tac) >>
  `gframe gr ly gb t.memory M1` by (rw[gframe_def] >> qpat_x_assum `!x. _ ==> M1 x = t.memory x` irule >> rpt strip_tac >>
     qpat_x_assum `~in_gpu _ _ _ _` mp_tac >> simp[in_gpu_regs] >> decide_tac) >>
  `M1 (ix gb 0) = t.memory (ix gb 0)` by (qpat_x_assum `!x. _ ==> M1 x = t.memory x` irule >> rpt strip_tac >> clash_tac);
val _ = e (m1_rep_tac >> asm_simp_tac (srw_ss()) [reply_word_def, refusal_code_def]);
val _ = e (qpat_assum `load_at M1 _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [load_at_def, ix_def]) >>
   MAP_EVERY (fn j => [QUOTE ("ix (ix ly.kr (koff g.kernels (w2n (get_word (h : host).mem a)))) " ^ Int.toString j ^ " IN t.memaddrs")] by
      (rewrite_tac [ix_ix] >> qpat_x_assum `!i. i < ly.sl + gr.max_kernel_cells ==> ix ly.kr i IN _` irule >>
       qpat_x_assum `koff _ _ + kernel_cells _ <= _` mp_tac >> simp_tac (srw_ss()) [kernel_cells_def] >> rpt (pop_assum kall_tac) >> decide_tac)) [4, 6, 7] >>
   rpt (qpat_x_assum `ix (ix ly.kr _) _ IN _` (assume_tac o SIMP_RULE (srw_ss()) [ix_def])));
val _ = e (qpat_assum `n2w _ + ly.kr = _` (fn th => rewrite_tac [GSYM th]) >> simp evs2);
val _ = e (rewrite_tac [w32_mod] >> Cases_on `w2n (get_word (h : host).mem (a + 8)) = 0` >> asm_rewrite_tac [] >> simp evs2);
val fuel_ok_fac = prove(``~(mw + 1 <= s * x * y) ==> (x * y * s <= mw:num)``,
  `x * y * s = s * x * y` by (CONV_TAC (LHS_CONV (REWR_CONV MULT_COMM)) >> rewrite_tac [MULT_ASSOC]) >>
  pop_assum SUBST1_TAC >> qspec_tac (`s * x * y`, `p`) >> rpt strip_tac >> decide_tac);
val fuel_ok_fac2 = prove(``~(mw + 1 <= s * x * y) ==> (s * x * y <= mw:num)``, qspec_tac (`s * x * y`, `p`) >> decide_tac);
fun fuel_ok_byte (asl, w) =
  let val asm = valOf (List.find (fn a => String.isPrefix "¬(gr.max_work + 1 ≤" (term_to_string a)) asl)
      val ths = [MATCH_MP fuel_ok_fac2 (ASSUME asm), MATCH_MP fuel_ok_fac (ASSUME asm)]
      val r1 = map (REWRITE_RULE [gpuChannelTheory.get_word_def]) ths
      val r2 = map (SIMP_RULE (srw_ss()) [gpuChannelTheory.get_word_def, GSYM arithmeticTheory.ADD_ASSOC]) ths
  in rewrite_tac (map EQT_INTRO (r1 @ r2)) (asl, w) end;
fun fuel_ok_tac (asl, w) =
  let val asm = valOf (List.find (fn a => String.isPrefix "¬(gr.max_work + 1 ≤" (term_to_string a)) asl)
  in (rewrite_tac [env_fields asl] >> rewrite_tac [EQT_INTRO (MATCH_MP fuel_ok_fac (ASSUME asm))]) (asl, w) end;
val sh_mod = prove(``(x:num) < 4294967296 ==> x MOD 18446744073709551616 = x``, strip_tac >> irule LESS_MOD >> decide_tac);
val _ = e (qunabbrev_tac `FU` >> `(EL (w2n (get_word (h : host).mem a)) g.kernels).shared MOD 18446744073709551616 = (EL (w2n (get_word h.mem a)) g.kernels).shared` by
     (irule sh_mod >> qpat_x_assum `_.shared < _` mp_tac >> simp_tac (srw_ss()) []) >> pop_assum (fn th => rewrite_tac [th]) >>
   Cases_on `gr.max_scratch < (EL (w2n (get_word (h : host).mem a)) g.kernels).shared` >> asm_rewrite_tac [] >> simp evs2);
val ck2_tac = qpat_x_assum `_ <= ck2` (assume_tac o SIMP_RULE (srw_ss()) []) >>
   qpat_x_assum `koff _ _ + kernel_cells _ <= _` (assume_tac o SIMP_RULE (srw_ss()) [kernel_cells_def]) >>
   `ck2 <> 0` by decide_tac;
val spec_pre = simp ([state_component_equality] @ spec_ss) >> DEP_REWRITE_TAC [hs_ok] >>
   simp_tac (srw_ss()) [dispatch_fuel_def, denv_def] >>
   qpat_x_assum `!c. _ ==> _ <+ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
   conj_tac >- (conj_tac >- decide_tac >> qpat_x_assum `LENGTH g.bufs <= gr.max_buffers` mp_tac >> qpat_x_assum `16 * gr.max_buffers + _ < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
   nobuf_tac;
val _ = e (ck2_tac >> simp (CONJUNCTS tail_refused_codes @ evs2) >> spec_pre);
val _ = e (asm_simp_tac (srw_ss()) [scratch_cells_def] >> m1_rep_tac >> asm_simp_tac (srw_ss()) [reply_word_def, refusal_code_def]);
val _ = e (`~((EL (w2n (get_word (h : host).mem a)) g.kernels).shared <= gr.max_scratch)` by (qpat_x_assum `gr.max_scratch < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
   asm_simp_tac (srw_ss()) [reply_word_def, refusal_code_def]);
val or1 = blastLib.BBLAST_PROVE ``((w : word64) || 1w = 0w) <=> F``;
val or1b = blastLib.BBLAST_PROVE ``((1w : word64) || w = 0w) <=> F``;
val gs0_tac = `get_word (h : host).mem (a + 8) = 0w` by (qpat_x_assum `w2n (get_word _ (a + 8)) = 0` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac (srw_ss()) []) >>
   pop_assum (fn th => rewrite_tac [th]) >> qpat_assum `n2w _ + ly.kr = _` (fn th => rewrite_tac [GSYM th]) >> simp (or1 :: or1b :: evs2) >>
   `(EL (w2n (get_word (h : host).mem a)) g.kernels).shared MOD 18446744073709551616 = (EL (w2n (get_word h.mem a)) g.kernels).shared` by
     (irule sh_mod >> qpat_x_assum `_.shared < _` mp_tac >> simp_tac (srw_ss()) []) >> pop_assum (fn th => rewrite_tac [th]) >>
   asm_rewrite_tac [] >> simp (CONJUNCTS tail_refused_codes @ evs2);
val _ = e (gs0_tac >> qexistsl_tac [`ck2 - 1`, `M1`] >> m1_rep_tac >> asm_simp_tac (srw_ss()) [reply_word_def, refusal_code_def]);
val _ = e (gs0_tac >> spec_pre >> asm_simp_tac (srw_ss()) [scratch_cells_def, dispatch_no_threads]);
val _ = e (`(EL (w2n (get_word (h : host).mem a)) g.kernels).shared <= gr.max_scratch` by (qpat_x_assum `~(gr.max_scratch < _)` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
   `g with bufs := g.bufs = g` by simp[gpuChannelTheory.gpu_component_equality] >>
   m1_rep_tac >> asm_simp_tac (srw_ss()) [reply_word_def]);
val sdepth_le = prove(``!s. sdepth s <= scells s``, Induct >> simp[sdepth_def, scells_def]);
val or_flag = prove(``((if b1 then 1w else 0w) || (if b2 then 1w else 0w) : word64) = if b1 \/ b2 then 1w else 0w``, Cases_on `b1` >> Cases_on `b2` >> simp[] >> blastLib.BBLAST_TAC);
val _ = e (sg `snr (EL (w2n (get_word (h : host).mem a)) g.kernels).body MOD 18446744073709551616 = snr (EL (w2n (get_word h.mem a)) g.kernels).body /\
            sdepth (EL (w2n (get_word (h : host).mem a)) g.kernels).body MOD 18446744073709551616 = sdepth (EL (w2n (get_word h.mem a)) g.kernels).body`);
val _ = e (qspec_then `(EL (w2n (get_word (h : host).mem a)) g.kernels).body` assume_tac sdepth_le >>
      qpat_x_assum `koff _ _ + kernel_cells _ <= _` mp_tac >> qpat_x_assum `snr _ <= _` mp_tac >>
      qpat_x_assum `gr.max_kernel_cells + ly.sl < 2 ** 61` mp_tac >> pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
      simp_tac (srw_ss()) [kernel_cells_def, scells_eq] >> rpt strip_tac);
val _ = e (decide_tac);
val _ = e (decide_tac);
val _ = e (asm_rewrite_tac [w32_mod, or_flag] >> simp_tac (srw_ss()) []);
val le_mul = prove(``0 < (g:num) ==> x <= g * x``, Cases_on `g` >> simp[MULT_CLAUSES]);
val sc_big = prove(``0 < gs /\ ms < 16777216 /\ ~(gs < 16777216 /\ nr < 16777216 /\ d < 16777216) ==>
   ~(gs * nr + gs * d * 5 + gs + sh <= (ms:num))``,
  strip_tac >> `nr <= gs * nr` by simp[le_mul] >> `d <= gs * d` by simp[le_mul] >> `gs * d <= gs * d * 5` by simp[] >>
  qpat_x_assum `~(_ /\ _)` mp_tac >> simp_tac bool_ss [DE_MORGAN_THM] >> strip_tac >> decide_tac);
val _ = e (Cases_on `w2n (get_word (h : host).mem (a + 8)) < 16777216 /\ snr (EL (w2n (get_word h.mem a)) g.kernels).body < 16777216 /\
                     sdepth (EL (w2n (get_word h.mem a)) g.kernels).body < 16777216` >> asm_rewrite_tac [] >> simp evs2);
val _ = rotate 1;
val _ = e (`gr.max_scratch < 16777216` by (qpat_x_assum `gpu_geom _ _ _ _` mp_tac >> simp_tac (srw_ss()) [gpu_geom_def] >> rpt strip_tac) >>
   ck2_tac >> simp (CONJUNCTS tail_refused_codes @ evs2) >> spec_pre);
val _ = e (sg `~(scratch_cells (EL (w2n (get_word (h : host).mem a)) g.kernels) (w2n (get_word h.mem (a + 8))) <= gr.max_scratch)`);
val _ = e (simp_tac (srw_ss()) [scratch_cells_def, GSYM snr_eq, GSYM sdepth_eq] >> irule sc_big);
val _ = e (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qpat_x_assum `w2n (get_word _ (a + 8)) <> 0` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac);
val _ = e (pop_assum (assume_tac o SIMP_RULE (srw_ss()) [scratch_cells_def, GSYM snr_eq, GSYM sdepth_eq]) >>
   simp_tac (srw_ss()) [scratch_cells_def, GSYM snr_eq, GSYM sdepth_eq] >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >>
   m1_rep_tac >> asm_simp_tac (srw_ss()) [reply_word_def, refusal_code_def]);
val _ = e (qunabbrev_tac `FU` >> fuel_ok_tac >> asm_simp_tac (srw_ss()) [reply_word_def, refusal_code_def]);
val gsn_tac = `get_word (h : host).mem (a + 8) <> 0w` by (qpat_x_assum `w2n (get_word _ (a + 8)) <> 0` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac (srw_ss()) []) >>
   pop_assum (fn th => rewrite_tac [th]) >> qpat_assum `n2w _ + ly.kr = _` (fn th => rewrite_tac [GSYM th]) >> simp evs2;
val or3_ne = prove(``~(a /\ b /\ c) ==> ((if ~c then 1w else 0w) || (if ~b then 1w else 0w) || (if ~a then 1w else 0w) : word64) <> 0w``,
  Cases_on `a` >> Cases_on `b` >> Cases_on `c` >> simp_tac (srw_ss()) [] >> blastLib.BBLAST_TAC);
fun or3_tac (asl, w) =
  let val asm = valOf (List.find (fn x => is_neg x andalso is_conj (dest_neg x) andalso String.isSubstring "16777216" (term_to_string x)) asl)
  in rewrite_tac [EQT_INTRO (MATCH_MP or3_ne (ASSUME asm))] (asl, w) end;
val noroom_close = qexistsl_tac [`ck2 - 1`, `M1`] >> m1_rep_tac >> asm_simp_tac (srw_ss()) [reply_word_def, refusal_code_def];
val _ = e (gsn_tac >> or3_tac >> simp (CONJUNCTS tail_refused_codes @ evs2) >> noroom_close);
val sc_fits = prove(``gs < 16777216 /\ nr < 16777216 /\ d < 16777216 /\ sh < 4294967296 ==>
   (gs * nr + gs * d * 5 + gs + sh) MOD 18446744073709551616 = gs * nr + gs * d * 5 + gs + sh``,
  strip_tac >> irule LESS_MOD >> `gs * nr <= 16777215 * 16777215 /\ gs * d <= 16777215 * 16777215` by (conj_tac >> irule LESS_MONO_MULT2 >> decide_tac) >> decide_tac);
val _ = e (gsn_tac >> simp ([word_mul_n2w] @ evs2));
val _ = e (`(EL (w2n (get_word (h : host).mem a)) g.kernels).shared < 4294967296` by (qpat_x_assum `_.shared < _` mp_tac >> simp_tac (srw_ss()) []) >>
   qspecl_then [`w2n (get_word (h : host).mem (a + 8))`, `snr (EL (w2n (get_word h.mem a)) g.kernels).body`,
                `sdepth (EL (w2n (get_word h.mem a)) g.kernels).body`, `(EL (w2n (get_word h.mem a)) g.kernels).shared`]
     mp_tac (Q.GENL [`gs`, `nr`, `d`, `sh`] sc_fits) >> impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
   disch_then (fn th => let val th' = SIMP_RULE (srw_ss()) [] th in rewrite_tac [th'] end) >>
   `scratch_cells (EL (w2n (get_word (h : host).mem a)) g.kernels) (w2n (get_word h.mem (a + 8))) =
    w2n (get_word h.mem (a + 8)) * snr (EL (w2n (get_word h.mem a)) g.kernels).body + w2n (get_word h.mem (a + 8)) * sdepth (EL (w2n (get_word h.mem a)) g.kernels).body * 5 + w2n (get_word h.mem (a + 8)) + (EL (w2n (get_word h.mem a)) g.kernels).shared` by
     simp_tac (srw_ss()) [scratch_cells_def, snr_eq, sdepth_eq] >>
   pop_assum (assume_tac o SIMP_RULE (srw_ss()) []));
val N64 = ``18446744073709551616n``;
fun scmod_tac (asl, w) =
  let val tm = find_term (fn x => (case strip_comb x of (f, [a, n]) => same_const f ``$MOD`` andalso aconv n N64 andalso String.isSubstring "snr" (term_to_string a) | _ => false)) w
      val a = rand (rator tm)
      val gsT = ``w2n (get_word (h : host).mem (a + 8))``
      val kT = ``EL (w2n (get_word (h : host).mem a)) (g : gpu).kernels``
      val E = ``^gsT * snr ^kT.body + ^gsT * sdepth ^kT.body * 5 + ^gsT + ^kT.shared``
      val goal = mk_eq (tm, a)
      val th = TAC_PROOF ((asl, goal),
        `^a = ^E` by (simp_tac (srw_ss()) [] >> decide_tac) >> pop_assum SUBST1_TAC >>
        irule sc_fits >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[])
  in rewrite_tac [th] (asl, w) end;
val _ = e scmod_tac;
fun sccase_tac (asl, w) =
  let val tm = find_term (fn x => numSyntax.is_less x andalso String.isSubstring "max_scratch" (term_to_string (rand (rator x))) andalso String.isSubstring "snr" (term_to_string (rand x))) w
  in (Cases_on `^tm` >> asm_rewrite_tac [] >> simp evs2) (asl, w) end;
val _ = e sccase_tac;
val _ = e (ck2_tac >> simp (CONJUNCTS tail_refused_codes @ evs2) >> spec_pre >> qunabbrev_tac `FU` >> fuel_ok_tac >>
   qpat_x_assum `scratch_cells _ _ = _` (fn th => rewrite_tac [th]) >> asm_simp_tac (srw_ss()) [] >> TRY fuel_ok_byte >>
   m1_rep_tac >> asm_simp_tac (srw_ss()) [reply_word_def, refusal_code_def] >> TRY (simp_tac (srw_ss()) [reply_word_def, refusal_code_def] >> EVAL_TAC >> NO_TAC));
val _ = e (fuel_ok_tac >> m1_rep_tac >> asm_simp_tac (srw_ss()) [reply_word_def, refusal_code_def] >> TRY (simp_tac (srw_ss()) [reply_word_def, refusal_code_def] >> EVAL_TAC >> NO_TAC));
val _ = e (rewrite_tac [w32_mod] >> Cases_on `w2n (get_word (h : host).mem (a + 4)) = 0` >> asm_rewrite_tac [] >> simp (or1 :: or1b :: evs2));
val _ = e (simp ([state_component_equality] @ spec_ss));
val _ = e (DEP_REWRITE_TAC [hs_ok] >>
   simp_tac (srw_ss()) [dispatch_fuel_def, denv_def, dispatch_no_threads] >>
   qpat_x_assum `!c. _ ==> _ <+ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
   conj_tac >- (conj_tac >- decide_tac >> qpat_x_assum `LENGTH g.bufs <= gr.max_buffers` mp_tac >> qpat_x_assum `16 * gr.max_buffers + _ < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
   nobuf_tac >> simp_tac (srw_ss()) [] >>
   `g with bufs := g.bufs = g` by simp[gpuChannelTheory.gpu_component_equality] >>
   m1_rep_tac >> asm_simp_tac (srw_ss()) [reply_word_def]);
val ng0_tac = `get_word (h : host).mem (a + 4) = 0w` by (qpat_x_assum `w2n (get_word _ (a + 4)) = 0` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac (srw_ss()) []) >>
   pop_assum (fn th => rewrite_tac [th]) >> simp (or1 :: or1b :: evs2);
val _ = e (ng0_tac >> qexistsl_tac [`ck2`, `M1`] >> m1_rep_tac >> asm_simp_tac (srw_ss()) []);
val ngn_tac = `get_word (h : host).mem (a + 4) <> 0w` by (qpat_x_assum `w2n (get_word _ (a + 4)) <> 0` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac (srw_ss()) []) >>
   pop_assum (fn th => rewrite_tac [th]) >> simp (or1 :: or1b :: evs2);
val _ = e ngn_tac;
val tb_th = SPEC_ALL (Q.SPECL [`w2n (get_word (h : host).mem (a + 12))`, `0`] tb_loop);
val tb_inst = INST [fv "iv" tb_th |-> ``«j»``, fv "nv" tb_th |-> ``«nh»``, fv "btv" tb_th |-> ``«bt»``, fv "tbv" tb_th |-> ``«tb»``,
   fv "bt" tb_th |-> ``^lyv.cbt``, fv "tb" tb_th |-> ``^lyv.bt``, fv "f" tb_th |-> ``(h : host).mem``,
   fv "ae" tb_th |-> ``Op Add [Var Local «a»; Shift Lsl (Op Add [Const 4w; Var Local «j»]) (Const (2w : word64))]``,
   fv "A" tb_th |-> ``\c. (pa : word64) + n2w ((a:num) + 4 * (c + 4))``, fv "Q" tb_th |-> ``\c. (a:num) + 4 * (c + 4)``,
   fv "E0" tb_th |-> ``\c. ix ^lyv.bw (boff (g:gpu).bufs (w2n (get_word (h : host).mem ((a:num) + 4 * (c + 4)))))``,
   fv "E1" tb_th |-> ``\c. (n2w (LENGTH (EL (w2n (get_word (h : host).mem ((a:num) + 4 * (c + 4)))) (g:gpu).bufs)) : word64)``] tb_th;
val _ = e (DEP_ONCE_REWRITE_TAC [tb_inst] >> conj_tac);
val _ = e (rpt conj_tac >> TRY (simp_tac (srw_ss()) [FLOOKUP_UPDATE] >> NO_TAC));
val shl4w = prove(``((w2w (x:word32) : word64) << 4) = n2w (16 * w2n x)``, rewrite_tac [WORD_MUL_LSL, w2w_def, word_mul_n2w] >> simp[]);
val hh_lt = prove(``(w2w (x:word32) : word64) <+ n2w nb /\ nb < 18446744073709551616 ==> w2n x < nb``,
  rw[w2w_def, word_lo_n2w] >> fs[w32_mod]);
val mlb_frame = prove(``M' (byte_align x) = M (byte_align x) ==> mem_load_byte M' dm be x = mem_load_byte M dm be x``,
  rw[mem_load_byte_def]);
val tb_side = [
  simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC,
  simp_tac (srw_ss()) [] >> qpat_x_assum `n < 4294967296` mp_tac >> qpat_x_assum `w2n (get_word _ (a + 12)) <= n - 4` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac,
  rpt strip_tac >> asm_simp_tac (srw_ss()) (FLOOKUP_UPDATE :: evs2) >> rewrite_tac [hk_addr] >> AP_TERM_TAC >> AP_TERM_TAC >> decide_tac,
  simp_tac (srw_ss()) [] >> rpt strip_tac >> decide_tac];
fun step4 () = (e (FIRST (map (fn t => t >> NO_TAC) tb_side)); print ("count " ^ Int.toString (length (top_goals ())) ^ "\n"))
  handle _ => (print "STUCK\n"; rotate 1; ());
val _ = List.app (fn _ => step4 ()) (List.tabulate (8, I));
val _ = e (rpt strip_tac >> simp_tac (srw_ss()) [] >> rewrite_tac [add_assoc_n2w]);
val host_byte_tac2 =
  `a + 4 * (c + 4) + q = q + (a + 4 * (c + 4))` by decide_tac >> pop_assum SUBST1_TAC >>
  asm_with ["in_gpu", "h.mem"] (fn th => mp_tac (Q.SPEC `q + (a + 4 * (c + 4))` th)) >> impl_tac >- decide_tac >> strip_tac >>
  irule EQ_TRANS >> qexists_tac `mem_load_byte t.memory t.memaddrs t.be (pa + n2w (q + (a + 4 * (c + 4))))` >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  irule mlb_frame >> qpat_x_assum `!x. _ ==> M1 x = t.memory x` irule >> rpt strip_tac >>
  qpat_x_assum `~in_gpu _ _ _ _` mp_tac >> pop_assum SUBST1_TAC >> simp[in_gpu_regs] >> decide_tac;
val _ = e host_byte_tac2;
val _ = e (rpt strip_tac >> simp_tac (srw_ss()) [LET_THM, shl4w]);
val _ = e (sg `w2n (get_word (h : host).mem (a + 4 * (c + 4))) < LENGTH g.bufs`);
val _ = e (irule hh_lt >> conj_tac);
val _ = e (qpat_x_assum `LENGTH g.bufs <= gr.max_buffers` mp_tac >> qpat_x_assum `16 * gr.max_buffers + _ < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac);
val _ = e (qpat_assum `!c. _ ==> _ <+ n2w (LENGTH g.bufs)` (fn th => irule (SIMP_RULE (srw_ss()) [] th)) >> decide_tac);
val _ = e (qabbrev_tac `HH = w2n (get_word (h : host).mem (a + 4 * (c + 4)))` >>
  `ix ly.bt (2 * HH) IN t.memaddrs /\ ix ly.bt (2 * HH + 1) IN t.memaddrs` by
     (conj_tac >> qpat_x_assum `!i. i < 2 * gr.max_buffers ==> ix ly.bt i IN _` irule >> qpat_x_assum `LENGTH g.bufs <= _` mp_tac >> qpat_x_assum `HH < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  `M1 (ix ly.bt (2 * HH)) = t.memory (ix ly.bt (2 * HH)) /\ M1 (ix ly.bt (2 * HH + 1)) = t.memory (ix ly.bt (2 * HH + 1))` by
     (conj_tac >> qpat_x_assum `!x. _ ==> M1 x = t.memory x` irule >> rpt strip_tac >> clash_tac) >>
  qpat_x_assum `!b. b < LENGTH g.bufs ==> _` (qspec_then `HH` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  rpt (qpat_x_assum `_ (ix ly.bt _)` (assume_tac o SIMP_RULE (srw_ss()) [ix_def])) >>
  rpt (qpat_x_assum `ix ly.bt _ IN _` (assume_tac o SIMP_RULE (srw_ss()) [ix_def])) >>
  asm_simp_tac (srw_ss()) [ix_def]);
val _ = e (`n2w (16 * HH) + ly.bt + 8w = n2w (8 * (2 * HH + 1)) + ly.bt` by
     (`8 * (2 * HH + 1) = 16 * HH + 8` by decide_tac >> pop_assum SUBST1_TAC >> rewrite_tac [GSYM word_add_n2w] >> srw_tac [wordsLib.WORD_ARITH_ss] []) >>
   `n2w (16 * HH) + ly.bt = n2w (8 * (2 * HH)) + ly.bt` by (`8 * (2 * HH) = 16 * HH` by decide_tac >> pop_assum SUBST1_TAC >> rewrite_tac []) >>
   asm_rewrite_tac [] >>
   rpt (qpat_x_assum `M1 (ix ly.bt _) = _` (assume_tac o ONCE_REWRITE_RULE [WORD_ADD_COMM] o REWRITE_RULE [ix_def])) >>
   asm_rewrite_tac []);
val _ = e (rpt gen_tac >> strip_tac >> simp_tac (srw_ss()) [LET_THM, shl4w]);
val _ = e (sg `w2n (get_word (h : host).mem (a + 4 * (c + 4))) < LENGTH g.bufs`);
val _ = e (irule hh_lt >> conj_tac);
val _ = e (qpat_x_assum `LENGTH g.bufs <= gr.max_buffers` mp_tac >> qpat_x_assum `16 * gr.max_buffers + _ < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac);
val _ = e (qpat_assum `!c. _ ==> _ <+ n2w (LENGTH g.bufs)` (fn th => irule (SIMP_RULE (srw_ss()) [] th)) >> decide_tac);
val _ = e (qabbrev_tac `HH = w2n (get_word (h : host).mem (a + 4 * (c + 4)))` >>
   `n2w (16 * HH) + ly.bt = ix ly.bt (2 * HH)` by simp[ix_def] >>
   `n2w (16 * HH) + ly.bt + 8w = ix ly.bt (2 * HH + 1)` by
     (simp_tac (srw_ss()) [ix_def] >> `8 * (2 * HH + 1) = 16 * HH + 8` by decide_tac >> pop_assum SUBST1_TAC >> rewrite_tac [GSYM word_add_n2w] >> srw_tac [wordsLib.WORD_ARITH_ss] []) >>
   `n2w (8 * c') + ly.cbt = ix ly.cbt c'` by simp[ix_def] >>
   asm_rewrite_tac [] >> rpt conj_tac
   >- (strip_tac >> clash_tac)
   >- (strip_tac >> clash_tac) >>
   rpt strip_tac >> rewrite_tac [add_assoc_n2w] >> pop_assum mp_tac >> rewrite_tac [add_assoc_n2w] >> strip_tac >>
   asm_with ["in_gpu", "h.mem"] (fn th => mp_tac (Q.SPEC `q + (a + 4 * (c + 4))` th)) >> impl_tac >- decide_tac >> strip_tac >>
   qpat_x_assum `~in_gpu _ _ _ _` mp_tac >> qpat_x_assum `byte_align _ = _` SUBST1_TAC >> simp[in_gpu_regs] >> decide_tac);
val _ = e (rpt strip_tac >> simp_tac (srw_ss()) [] >> qpat_x_assum `!i. i < 2 * ly.nsw ==> ix ly.cbt i IN _` (qspec_then `c'` mp_tac) >>
   simp_tac (srw_ss()) [ix_def] >> disch_then irule >> decide_tac);
val _ = e (qpat_x_assum `_ <= ck2` (assume_tac o SIMP_RULE (srw_ss()) []) >>
   qpat_x_assum `koff _ _ + kernel_cells _ <= _` (assume_tac o SIMP_RULE (srw_ss()) [kernel_cells_def]) >>
   simp_tac (srw_ss()) [] >> decide_tac);
val _ = e (simp evs2);
val _ = e (qpat_assum `!i. i < 25 ==> ix ly.cb i IN _` (fn th => MAP_EVERY (fn i => assume_tac (SIMP_RULE (srw_ss()) [ix_def] (Q.SPEC [QUOTE (Int.toString i)] th))) [6, 7, 10, 11]) >>
   simp evs2);
val _ = e (qmatch_goalsub_abbrev_tac `evaluate (DecCall «p» One «prep» _ _, t with <| locals := LC; memory := M2; clock := CK |>)` >>
   qmatch_asmsub_abbrev_tac `put_cells ly.cbt 0 VS2 M1`);
val _ = e (sg `!x. (!i. i < LENGTH VS2 ==> x <> ix ly.cbt i) /\ (!i. i < 25 ==> x <> ix ly.cb i) ==> M2 x = M1 x`);
val _ = e (rpt strip_tac >> qunabbrev_tac `M2` >> simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM]);
val _ = e (MAP_EVERY (fn (i, off) => [QUOTE ("ly.cb + " ^ off ^ "w <> x")] by
       (qpat_assum `!i. i < 25 ==> x <> ix ly.cb i` (qspec_then [QUOTE i] mp_tac) >> simp_tac (srw_ss()) [ix_def] >> metis_tac[]))
     [("11", "88"), ("10", "80"), ("7", "56"), ("6", "48")] >>
   asm_rewrite_tac [] >> `ly.cbt = ix ly.cbt 0` by simp[ix_def] >> pop_assum (fn th => once_rewrite_tac[th]) >>
   irule put_cells_ix_other >> fs[]);
val flat_len2 = prove(``!m (f : num -> 'a) (g' : num -> 'a). LENGTH (FLAT (GENLIST (\c. [f c; g' c]) m)) = 2 * m``,
  Induct >> simp[GENLIST, FLAT_SNOC, SNOC_APPEND, FLAT_APPEND] >> simp[]);
val _ = e (`LENGTH VS2 = 2 * w2n (get_word (h : host).mem (a + 12))` by simp[Abbr `VS2`, flat_len2]);
val _ = e (`koff g.kernels (w2n (get_word (h : host).mem a)) + 8 <= gr.max_kernel_cells` by (qpat_x_assum `koff _ _ + kernel_cells _ <= _` mp_tac >> simp_tac (srw_ss()) [kernel_cells_def] >> decide_tac));
val _ = e (sg `M2 (ix gb 25) = M1 (ix gb 25)`);
val _ = e (qpat_x_assum `!x. _ /\ _ ==> M2 x = M1 x` irule >> conj_tac >> rpt strip_tac);
val _ = e (TRY (`i < 2 * ly.nsw` by decide_tac) >> clash_tac);
val _ = e (clash_tac);
val _ = e (`!j. j < 8 ==> M2 (ix ly.kr (koff g.kernels (w2n (get_word (h : host).mem a)) + j)) = M1 (ix ly.kr (koff g.kernels (w2n (get_word h.mem a)) + j))` by
     (rpt strip_tac >> qpat_x_assum `!x. _ /\ _ ==> M2 x = M1 x` irule >> conj_tac >> rpt strip_tac >> TRY (`i < 2 * ly.nsw` by decide_tac) >> clash_tac));
val Lix = ``ix ^lyv.kr (koff (g:gpu).kernels ^kht)``;
val cp_th = SPEC_ALL call_prep;
val cp_inst = INST [fv "k" cp_th |-> ``^lyv.cb``, fv "L" cp_th |-> Lix, fv "ar" cp_th |-> ``^lyv.sr``,
   fv "asz" cp_th |-> ``^grv.max_scratch``, fv "gs" cp_th |-> ``w2n (get_word (h : host).mem ((a:num) + 8))``,
   fv "ng" cp_th |-> ``w2n (get_word (h : host).mem ((a:num) + 4))``, fv "nr" cp_th |-> ``snr ^Kt.body``,
   fv "ba" cp_th |-> ``ix ^Lix 8``, fv "d" cp_th |-> ``sdepth ^Kt.body``, fv "sh" cp_th |-> ``^Kt.shared``] cp_th;
val _ = e (at_state cp_inst >> impl_tac);
val _ = e (rpt conj_tac >> TRY (simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC >> NO_TAC));
val w32_64 = prove(``w2n (x : word32) < 18446744073709551616``, assume_tac w32_lt >> decide_tac);
val la1 = `load_at M1 (ix ly.kr (koff g.kernels (w2n (get_word (h : host).mem a)))) (EL (w2n (get_word h.mem a)) g.kernels)`;
val cp_side = [
  simp_tac (srw_ss()) ([Abbr `LC`, FLOOKUP_UPDATE] @ evs2) >> NO_TAC,
  simp_tac (srw_ss()) ([Abbr `LC`, FLOOKUP_UPDATE] @ evs2) >> qpat_assum `n2w _ + ly.kr = _` (fn th => rewrite_tac [th]),
  simp_tac (srw_ss()) [] >> rewrite_tac [ix_ix] >> qpat_x_assum `!i. i < ly.sl + gr.max_kernel_cells ==> ix ly.kr i IN _` irule >> decide_tac,
  rpt strip_tac >> pop_assum mp_tac >> rewrite_tac [ix_ix] >> strip_tac >>
     `koff g.kernels (w2n (get_word (h : host).mem a)) + i < ly.sl + gr.max_kernel_cells` by decide_tac >> clash_tac,
  simp_tac (srw_ss()) [] >> rewrite_tac [ix_ix] >>
     qpat_x_assum `!j. j < 8 ==> M2 _ = M1 _` (fn th => rewrite_tac [SIMP_RULE (srw_ss()) [] (Q.SPEC `4` th), SIMP_RULE (srw_ss()) [] (Q.SPEC `5` th), SIMP_RULE (srw_ss()) [] (Q.SPEC `6` th), SIMP_RULE (srw_ss()) [] (Q.SPEC `7` th)] >> assume_tac th) >>
     qpat_assum `load_at M1 (ix _ _) _` (strip_assume_tac o REWRITE_RULE [load_at_def, ix_ix]) >> asm_rewrite_tac [ix_ix],
  simp_tac (srw_ss()) [] >> qpat_x_assum `snr _ <= _` mp_tac >> simp_tac (srw_ss()) [] >> decide_tac,
  simp_tac (srw_ss()) [] >> qspec_then `(EL (w2n (get_word (h : host).mem a)) g.kernels).body` assume_tac sdepth_le >>
     qpat_x_assum `koff _ _ + kernel_cells _ <= _` mp_tac >> qpat_x_assum `gr.max_kernel_cells + ly.sl < 2 ** 61` mp_tac >> pop_assum mp_tac >>
     rpt (pop_assum kall_tac) >> simp_tac (srw_ss()) [kernel_cells_def, scells_eq] >> decide_tac,
  simp_tac (srw_ss()) [w32_64],
  qpat_x_assum `gr.max_scratch < 16777216` mp_tac >> simp_tac (srw_ss()) []];
fun step5 () = (e (FIRST (map (fn t => t >> NO_TAC) cp_side)); print ("count " ^ Int.toString (length (top_goals ())) ^ "\n"))
  handle _ => (print "STUCK\n"; rotate 1; ());
val _ = List.app (fn _ => step5 ()) (List.tabulate (22, I));
val _ = e (qpat_x_assum `_ <= ck2` (assume_tac o SIMP_RULE (srw_ss()) []) >>
   qpat_x_assum `koff _ _ + kernel_cells _ <= _` (assume_tac o SIMP_RULE (srw_ss()) [kernel_cells_def]) >>
   simp_tac (srw_ss()) [Abbr `CK`] >> decide_tac);
val _ = e (`M2 (gb + 200w) = Word ly.sr` by
     (qpat_x_assum `M2 (ix gb 25) = _` (fn th => rewrite_tac [SIMP_RULE (srw_ss()) [ix_def] th]) >> asm_rewrite_tac []) >>
   simp_tac (srw_ss()) ([Abbr `LC`, FLOOKUP_UPDATE] @ evs2) >> asm_simp_tac (srw_ss()) []);
val _ = e (disch_then (qx_choosel_then [`rv`, `M3`] strip_assume_tac));
val _ = e (sg `w2n (get_word (h : host).mem (a + 8)) * snr (EL (w2n (get_word h.mem a)) g.kernels).body +
    w2n (get_word h.mem (a + 8)) * sdepth (EL (w2n (get_word h.mem a)) g.kernels).body * 5 + w2n (get_word h.mem (a + 8)) +
    (EL (w2n (get_word h.mem a)) g.kernels).shared <= gr.max_scratch`);
val sc_le = prove(``~((m:num) < sh + (g + (5 * (d * g) + nr * g))) ==> g * nr + g * d * 5 + g + sh <= m``,
  strip_tac >> `g * nr = nr * g /\ g * d * 5 = 5 * (d * g)` by (conj_tac >> simp[]) >> decide_tac);
val _ = e (qpat_x_assum `~(gr.max_scratch < _)` mp_tac >> rpt (pop_assum kall_tac) >> MATCH_ACCEPT_TAC sc_le);
val _ = e (sg `0 < w2n (get_word (h : host).mem (a + 8)) /\ 0 < w2n (get_word h.mem (a + 4)) /\ w2n (get_word h.mem (a + 8)) < 2 ** 24 /\
            snr (EL (w2n (get_word h.mem a)) g.kernels).body < 2 ** 24 /\ sdepth (EL (w2n (get_word h.mem a)) g.kernels).body < 2 ** 24`);
val _ = e (rewrite_tac [EVAL ``2n ** 24``] >> qpat_x_assum `w2n (get_word _ (a + 8)) <> 0` mp_tac >> qpat_x_assum `w2n (get_word _ (a + 4)) <> 0` mp_tac >>
      qpat_x_assum `_ < 16777216 /\ _` mp_tac >> rpt (pop_assum kall_tac) >> rpt strip_tac >> decide_tac);
val _ = e (qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac);
val _ = e (qpat_x_assum `evaluate (DecCall «p» _ _ _ _, _) = _` SUBST1_TAC >> simp (set_var_def :: evs2));
val ix_lit = prove(``(b + 8w = ix b 1) /\ (b + 16w = ix b 2) /\ (b + 24w = ix b 3) /\ (b + 32w = ix b 4) /\
   (b + 40w = ix b 5) /\ (b + 48w = ix b 6) /\ (b + 56w = ix b 7) /\ (b + 64w = ix b 8) /\ (b + n2w (8 * j) = ix b j) /\
   ix (ix b i) j = ix b (i + j) /\ ix b 0 = b /\ b + ix c j = ix (b + c) j``,
  rewrite_tac[ix_def, GSYM WORD_ADD_ASSOC, word_add_n2w, LEFT_ADD_DISTRIB, WORD_ADD_0, MULT_CLAUSES] >> EVAL_TAC >> simp[WORD_ADD_ASSOC]);
val ix_lit2 = prove(``(b + 72w = ix b 9) /\ (b + 80w = ix b 10) /\ (b + 88w = ix b 11) /\ (b + 96w = ix b 12) /\
   (b + 104w = ix b 13) /\ (b + 112w = ix b 14) /\ (b + 120w = ix b 15) /\ (b + 128w = ix b 16) /\ (b + 136w = ix b 17) /\
   (b + 144w = ix b 18) /\ (b + 152w = ix b 19) /\ (b + 160w = ix b 20) /\ (b + 168w = ix b 21) /\ (b + 176w = ix b 22) /\
   (b + 184w = ix b 23) /\ (b + 192w = ix b 24)``, rewrite_tac[ix_def] >> EVAL_TAC);
val ix_inj = prove(``i < 2 ** 61 /\ j < 2 ** 61 ==> (ix b i = ix b j <=> i = j) /\ (ix b i = b <=> i = 0) /\ (b = ix b i <=> i = 0)``,
  strip_tac >> `8 * i < 18446744073709551616 /\ 8 * j < 18446744073709551616` by fs[] >>
  simp[ix_def, WORD_EQ_ADD_LCANCEL, n2w_11] >> rpt conj_tac >>
  TRY (`!a. (b + a = b <=> a = 0w) /\ (b = b + a <=> a = 0w)` by metis_tac[WORD_ADD_INV_0_EQ] >> simp[n2w_11]) >> simp[]);
val prep_mem_at = prove(``prep_at (prep_mem M k ar nr d ba sh gs ng) k ar nr d ba sh gs ng``,
  rewrite_tac[prep_at_def, prep_mem_def, ix_lit, ix_lit2] >> simp[combinTheory.APPLY_UPDATE_THM, ix_inj]);
val prep_mem_other = prove(``(!c. c < 25 ==> x <> ix k c) ==> prep_mem M k ar nr d ba sh gs ng x = M x``,
  strip_tac >> map_every (fn c => qpat_assum `!c. _` (assume_tac o SIMP_RULE arith_ss [ix_lit] o Q.SPEC c))
     [`0`, `1`, `2`, `3`, `4`, `5`, `8`, `9`, `12`, `13`] >>
  rewrite_tac[prep_mem_def, combinTheory.APPLY_UPDATE_THM] >> rpt (IF_CASES_TAC >- (rveq >> fs[])) >> rewrite_tac[]);
val wsv = gv "ws";
val hsT = ``MAP w2n (TAKE (w2n (get_word (h : host).mem ((a:num) + 12))) (DROP 4 (words_of h.mem a n)))``;
val bsT = ``MAP w2n (DROP (w2n (get_word (h : host).mem ((a:num) + 12))) (DROP 4 (words_of h.mem a n)))``;
val NGt = ``w2n (get_word (h : host).mem ((a:num) + 4))``;
val GSt = ``w2n (get_word (h : host).mem ((a:num) + 8))``;
val cd_th = SPEC_ALL call_dispatch;
val cd_inst = INST [fv "WS" cd_th |-> wsv, fv "kern" cd_th |-> Kt, fv "cap" cd_th |-> ``scells ^Kt.body + 8``,
   fv "L" cd_th |-> Lix, fv "k" cd_th |-> ``^lyv.cb``, fv "ar" cd_th |-> ``^lyv.sr``, fv "asz" cd_th |-> ``^grv.max_scratch``,
   fv "gs" cd_th |-> GSt, fv "ngroups" cd_th |-> NGt, fv "bufs" cd_th |-> ``(g:gpu).bufs``, fv "handles" cd_th |-> hsT,
   fv "bounds" cd_th |-> bsT, fv "env" cd_th |-> ``denv ^Kt (g:gpu).bufs ^hsT ^bsT ^NGt ^GSt``,
   fv "bt" cd_th |-> ``^lyv.cbt``, fv "bd" cd_th |-> ``^lyv.cbd``, fv "baddr" cd_th |-> ``\h. ix ^lyv.bw (boff (g:gpu).bufs h)``,
   fv "mi" cd_th |-> ``buf_mem (g:gpu).bufs``] cd_th;
val _ = e (at_state cd_inst >> impl_tac);
val _ = e (rpt conj_tac >> TRY (simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC >> NO_TAC));
val cd_side = [
  rewrite_tac [dkernel_eq] >> first_assum ACCEPT_TAC,
  simp_tac (srw_ss()) [] >> rewrite_tac [prep_mem_at],
  rewrite_tac [EVAL ``2n ** 24``] >> qpat_x_assum `_ < 16777216 /\ _` mp_tac >> rpt (pop_assum kall_tac) >> rpt strip_tac >> decide_tac,
  simp_tac (srw_ss()) [w32_64],
  simp_tac (srw_ss()) ([set_var_def, FLOOKUP_UPDATE] @ evs2) >> simp_tac (srw_ss()) [Abbr `LC`, FLOOKUP_UPDATE],
  rpt strip_tac >> rewrite_tac [ix_ix] >> qpat_x_assum `!i. i < ly.sl + gr.max_kernel_cells ==> ix ly.kr i IN _` irule >>
     qpat_x_assum `koff _ _ + kernel_cells _ <= _` mp_tac >> pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
     simp_tac (srw_ss()) [kernel_cells_def, scells_eq] >> decide_tac];
fun step6 () = (e (FIRST (map (fn t => t >> NO_TAC) cd_side)); print ("count " ^ Int.toString (length (top_goals ())) ^ "\n"))
  handle _ => (print "STUCK\n"; rotate 1; ());
val _ = List.app (fn _ => step6 ()) (List.tabulate (14, I));
val _ = rotate 1;
val _ = e (rpt strip_tac >> simp_tac (srw_ss()) [] >> rewrite_tac [ix_ix] >> qpat_x_assum `!i. i < ly.sl + gr.max_kernel_cells ==> ix ly.kr i IN _` irule >>
     qpat_x_assum `koff _ _ + kernel_cells _ <= _` mp_tac >> qpat_x_assum `i < _` mp_tac >> rpt (pop_assum kall_tac) >>
     simp_tac (srw_ss()) [kernel_cells_def, scells_eq] >> decide_tac);
fun goto s = let fun go k = if k > 12 then () else if String.isPrefix s (term_to_string (snd (top_goal ()))) then () else (rotate 1; go (k + 1)) in go 0 end;
val _ = goto "load_at";
val _ = e (simp_tac (srw_ss()) [] >> irule load_at_frame >> qexists_tac `t.memory` >> conj_tac);
val _ = e (rpt strip_tac >> rewrite_tac [ix_ix] >>
   `koff g.kernels (w2n (get_word (h : host).mem a)) + j < ly.sl + gr.max_kernel_cells` by decide_tac);
val _ = e (`!x. (!c. c < 25 ==> x <> ix ly.cb c) ==> prep_mem M2 ly.cb ly.sr (snr (EL (w2n (get_word (h : host).mem a)) g.kernels).body) (sdepth (EL (w2n (get_word h.mem a)) g.kernels).body)
      (ix ly.kr (koff g.kernels (w2n (get_word h.mem a)) + 8)) (EL (w2n (get_word h.mem a)) g.kernels).shared
      (w2n (get_word h.mem (a + 8))) (w2n (get_word h.mem (a + 4))) x = M2 x` by (rpt strip_tac >> irule prep_mem_other >> first_assum ACCEPT_TAC) >>
   pop_assum (fn th => DEP_REWRITE_TAC [th]) >> conj_tac >- (rpt strip_tac >> clash_tac) >>
   `M2 (ix ly.kr (koff g.kernels (w2n (get_word (h : host).mem a)) + j)) = M1 (ix ly.kr (koff g.kernels (w2n (get_word h.mem a)) + j))` by
     (qpat_x_assum `!x. _ /\ _ ==> M2 x = M1 x` irule >> conj_tac >> rpt strip_tac >> TRY (`i < 2 * ly.nsw` by decide_tac) >> clash_tac) >>
   pop_assum SUBST1_TAC >> qpat_x_assum `!j. j < kernel_cells _ ==> M1 _ = t.memory _` irule >> first_assum ACCEPT_TAC);
val _ = e (qpat_x_assum `n2w _ + ly.kr = _` (fn th => assume_tac th >> qpat_x_assum `load_at t.memory _ _` (assume_tac o REWRITE_RULE [th])) >> first_assum ACCEPT_TAC);
(* The clock: dsp_clk's dclk term against what the walks left. *)
val _ = rotate 3;
val wsx = prove(``4 <= n ==> EL 0 (words_of m a n) = get_word m a /\ EL 1 (words_of m a n) = get_word m (a + 4) /\
   EL 2 (words_of m a n) = get_word m (a + 8) /\ EL 3 (words_of m a n) = get_word m (a + 12)``,
  strip_tac >> rpt conj_tac >> DEP_REWRITE_TAC [ws_el] >> simp_tac (srw_ss()) [] >> decide_tac);
val wlen_d = prove(``LENGTH (words_of m a n) = n``, simp[words_of_def]);
fun fasm p asl = valOf (List.find (fn a => String.isPrefix p (term_to_string a)) asl);
fun dsp_rw (asl, w) =
  let val n4 = ASSUME (fasm "4 ≤ n" asl)
      val kl = ASSUME (fasm "w2n (get_word h.mem a) < LENGTH g.kernels" asl)
      val dc = ASSUME (fasm "dsp_clk gr g" asl)
      val th = SIMP_RULE (srw_ss()) [kl] (REWRITE_RULE [dsp_clk_def, dsp_op_def, MATCH_MP wsx n4, wlen_d] dc)
  in assume_tac th (asl, w) end;
val _ = e (dsp_rw >> qpat_x_assum `_ - stmt_cells _ - 1 <= ck2` (assume_tac o SIMP_RULE (srw_ss()) []) >>
   qpat_x_assum `koff _ _ + kernel_cells _ <= _` (assume_tac o SIMP_RULE (srw_ss()) [kernel_cells_def]) >>
   CONV_TAC (RAND_CONV (SIMP_CONV (srw_ss()) [])) >> simp_tac bool_ss [Abbr `CK`] >>
   qpat_x_assum `_ + dclk _ _ _ <= _` mp_tac >> qpat_x_assum `t.clock <= _ + (_ + (1 + ck2))` mp_tac >>
   qpat_x_assum `koff _ _ + (stmt_cells _ + 8) <= _` mp_tac >>
   qpat_x_assum `w2n (get_word _ (a + 12)) <= n - 4` mp_tac >> qpat_x_assum `4 <= n` mp_tac >> rpt (pop_assum kall_tac) >> rpt strip_tac >> decide_tac);
(* bounds_at: the control block's two words from M2's stores, the bounds from M1 through prep and the table's stores. *)
val _ = rotate 2;
val k80 = blastLib.BBLAST_PROVE ``((k:word64) = k + 80w <=> F) /\ ((k:word64) = k + 88w <=> F)``;
val prep_80 = prove(``prep_mem M k ar nr d ba sh gs ng (k + 80w) = M (k + 80w) /\ prep_mem M k ar nr d ba sh gs ng (k + 88w) = M (k + 88w)``,
  rewrite_tac [prep_mem_def, combinTheory.APPLY_UPDATE_THM, ix_def] >> simp_tac (srw_ss()) [WORD_EQ_ADD_LCANCEL, k80]);
val _ = e (CONV_TAC (RATOR_CONV (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV (SIMP_CONV (srw_ss()) [])))))) >>
   CONV_TAC (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV (SIMP_CONV (srw_ss()) []))))) >>
   rewrite_tac [bounds_at_def] >> simp_tac (srw_ss()) [denv_def, bs_len, prep_80]);
val _ = e (rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC));
val m2_cb = qunabbrev_tac `M2` >> simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM, WORD_EQ_ADD_LCANCEL];
val _ = e m2_cb;
val _ = e m2_cb;
val _ = e (qpat_x_assum `n < 4294967296` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac);
val _ = e (gen_tac >> strip_tac >>
   `n2w (8 * b) + ly.cbd = ix ly.cbd b` by (rewrite_tac [ix_def] >> MATCH_ACCEPT_TAC WORD_ADD_COMM) >> pop_assum SUBST1_TAC >>
   `b < ly.nsw` by (qpat_assum `n <= ly.nsw` mp_tac >> qpat_assum `b < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
   rpt conj_tac);
val _ = e (qpat_assum `!i. i < ly.nsw ==> ix ly.cbd i IN t.memaddrs` irule >> first_assum ACCEPT_TAC);
fun keep_tac (asl, w) =
  let fun ok a = let val s = term_to_string a in
        String.isPrefix "gpu_geom" s orelse
        (term_size a < 80 andalso (numSyntax.is_less a orelse numSyntax.is_leq a orelse (is_eq a andalso (type_of (lhs a) = numSyntax.num orelse String.isPrefix "ix " s)))) end
      val ks = filter ok asl
  in (rpt (pop_assum kall_tac) >> MAP_EVERY (assume_tac o ASSUME) (rev ks)) (asl, w) end;
val small_clash = keep_tac >> clash_tac;
val _ = e (DEP_REWRITE_TAC [prep_mem_other] >> conj_tac >- (rpt strip_tac >> small_clash));
val _ = e (`M2 (ix ly.cbd b) = M1 (ix ly.cbd b)` by (qpat_assum `!x. _ /\ _ ==> M2 x = M1 x` irule >> rpt strip_tac >> small_clash) >> pop_assum SUBST1_TAC);
val ixc = prove(``ix (c:word64) b = c + n2w (8 * (0 + b))``, rewrite_tac [ix_def, arithmeticTheory.ADD] >> MATCH_ACCEPT_TAC WORD_ADD_COMM ORELSE rewrite_tac []);
val _ = e (rewrite_tac [ixc] >> qpat_assum `Abbrev (M1 = _)` (fn th => rewrite_tac [REWRITE_RULE [markerTheory.Abbrev_def] th]));
val _ = e (`LENGTH VS = n - (w2n (get_word (h : host).mem (a + 12)) + 4)` by (qpat_assum `Abbrev (VS = _)` (fn th => rewrite_tac [REWRITE_RULE [markerTheory.Abbrev_def] th]) >> rewrite_tac [rich_listTheory.LENGTH_GENLIST]));
val _ = e (qspecl_then [`VS`, `0`, `b`, `t.memory`] mp_tac (Q.GEN `b` put_cells_at |> Q.SPEC `ly.cbd`) >> impl_tac);
val _ = e (qpat_x_assum `LENGTH VS = _` mp_tac >> qpat_assum `LENGTH VS <= ly.nsw` mp_tac >> qpat_assum `b < n - _` mp_tac >>
     qpat_assum `8 * ly.nsw + _ < _` mp_tac >> rpt (pop_assum kall_tac) >> rewrite_tac [wordsTheory.dimword_64]);
val _ = e (qspec_tac (`w2n (get_word (h:host).mem (a + 12))`, `m`) >> qspec_tac (`w2n ly.cbd`, `c`) >> qspec_tac (`LENGTH VS`, `L`) >> rpt strip_tac >> decide_tac);
val nh4_tac = `w2n (get_word (h : host).mem (a + 12)) + 4 <= n` by (qpat_assum `w2n (get_word _ (a + 12)) <= n - 4` mp_tac >> qpat_assum `4 <= n` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
   qpat_assum `b < n - _` (fn th => rewrite_tac [MATCH_MP bs_el (CONJ (ASSUME ``w2n (get_word (h : host).mem (a + 12)) + 4 <= n``) th)]);
val _ = e (disch_then SUBST1_TAC >> qpat_assum `Abbrev (VS = _)` (fn th => rewrite_tac [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
   qpat_assum `b < n - _` (fn th => rewrite_tac [MATCH_MP listTheory.EL_GENLIST th]) >> BETA_TAC >> nh4_tac >> rewrite_tac [w2w_def]);
val _ = e (nh4_tac >> rewrite_tac [w32_lt]);
val _ = e (CONV_TAC (nrator 9 (RAND_CONV (SIMP_CONV (srw_ss()) []))) >> irule dgeom_disp);
val _ = e (rpt conj_tac);
val len_tac = rewrite_tac [LENGTH_MAP, LENGTH_DROP, wlen_d, LENGTH_TAKE_EQ] >>
   qpat_assum `w2n (get_word _ (a + 12)) <= n - 4` mp_tac >> qpat_assum `n <= ly.nsw` mp_tac >> qpat_assum `4 <= n` mp_tac >> rpt (pop_assum kall_tac) >>
   rpt strip_tac >> TRY IF_CASES_TAC >> fs[];
val _ = e len_tac;
val _ = e len_tac;
val _ = e (qpat_assum `buf_words g <= _` mp_tac >> rewrite_tac [buf_words_def]);
val _ = e (qpat_assum `koff _ _ + kernel_cells _ <= gr.max_kernel_cells` mp_tac >> rewrite_tac [kernel_cells_def, GSYM chanLoadTheory.scells_eq] >> rpt (pop_assum kall_tac) >> strip_tac >> fs[]);
val _ = e (qexists_tac `gb` >> first_assum ACCEPT_TAC);
val _ = e (CONV_TAC (nrator 8 (RAND_CONV (SIMP_CONV (srw_ss()) [])) THENC nrator 7 (RAND_CONV (SIMP_CONV (srw_ss()) []))) >> irule gmem_disp);
val _ = e (rpt conj_tac);
val gm_buf_tac = rpt gen_tac >> strip_tac >>
  `boff g.bufs b + i < gr.max_words` by (mp_tac (Q.SPECL [`g.bufs`, `b`] boff_le) >> qpat_assum `buf_words g <= _` mp_tac >> qpat_assum `b < LENGTH g.bufs` mp_tac >>
     qpat_assum `i < LENGTH _` mp_tac >> rewrite_tac [buf_words_def] >> rpt (pop_assum kall_tac) >> rpt strip_tac >> fs[]) >>
  DEP_REWRITE_TAC [prep_mem_other] >> conj_tac >- (rpt strip_tac >> small_clash) >>
  `M2 (ix ly.bw (boff g.bufs b + i)) = M1 (ix ly.bw (boff g.bufs b + i))` by (qpat_assum `!x. _ /\ _ ==> M2 x = M1 x` irule >> rpt strip_tac >> small_clash) >> pop_assum SUBST1_TAC >>
  `M1 (ix ly.bw (boff g.bufs b + i)) = t.memory (ix ly.bw (boff g.bufs b + i))` by (qpat_assum `!x. (!i. i < LENGTH VS ==> _) ==> M1 x = t.memory x` irule >> rpt strip_tac >> small_clash) >> pop_assum SUBST1_TAC >>
  qpat_assum `!b. b < LENGTH g.bufs ==> t.memory _ = _ /\ _` (qspec_then `b` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> qpat_x_assum `!i. i < LENGTH _ ==> t.memory _ = _` (qspec_then `i` mp_tac) >> rewrite_tac [ix_n1] >> disch_then irule >> first_assum ACCEPT_TAC;
val _ = e gm_buf_tac;
val _ = e (gen_tac >> rewrite_tac [LENGTH_MAP, LENGTH_TAKE_EQ, LENGTH_DROP, wlen_d] >>
  qpat_assum `w2n (get_word _ (a + 12)) <= n - 4` (fn th => rewrite_tac [th]) >> strip_tac >>
  `^nh4` by (qpat_assum `w2n (get_word _ (a + 12)) <= n - 4` mp_tac >> qpat_assum `4 <= n` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
  qpat_assum `b < w2n _` (fn th => rewrite_tac [MATCH_MP hs_el (CONJ (ASSUME nh4) th)]) >>
  `2 * b < 2 * ly.nsw /\ 2 * b + 1 < 2 * ly.nsw` by (qpat_assum `b < w2n _` mp_tac >> qpat_assum `w2n (get_word _ (a + 12)) <= n - 4` mp_tac >> qpat_assum `n <= ly.nsw` mp_tac >> rpt (pop_assum kall_tac) >> rpt strip_tac >> fs[]) >>
  rewrite_tac [bt_ix] >> conj_tac
  >- (qpat_assum `!c. 0 <= c /\ c < _ ==> _` (qspec_then `b` mp_tac) >> impl_tac >- (simp_tac arith_ss [] >> first_assum ACCEPT_TAC) >> BETA_TAC >>
      `LENGTH g.bufs < 2 ** 32` by (qpat_assum `LENGTH g.bufs <= gr.max_buffers` mp_tac >> qpat_assum `gpu_geom _ _ _ _` (mp_tac o REWRITE_RULE [chanRepTheory.gpu_geom_def]) >> rpt (pop_assum kall_tac) >> rpt strip_tac >> fs[]) >>
      pop_assum (fn th => rewrite_tac [MATCH_MP lo_conv th])));
val ht_tac =
  DEP_REWRITE_TAC [prep_mem_other] >> conj_tac >- (rpt strip_tac >> small_clash) >>
  qpat_assum `Abbrev (M2 = _)` (fn th => rewrite_tac [REWRITE_RULE [markerTheory.Abbrev_def] th]) >> rewrite_tac [cb_lits2, combinTheory.APPLY_UPDATE_THM] >>
  rpt (IF_CASES_TAC >- small_clash) >> rewrite_tac [ixc] >>
  qmatch_goalsub_abbrev_tac `put_cells ly.cbt 0 VS2 M1 (ly.cbt + n2w (8 * (0 + PP)))` >>
  qspecl_then [`VS2`, `0`, `PP`, `M1`] mp_tac (Q.GEN `b` put_cells_at |> Q.SPEC `ly.cbt`) >> impl_tac
  >- (qunabbrev_tac `PP` >> qpat_assum `LENGTH VS2 = _` mp_tac >> qpat_assum `b < w2n _` mp_tac >> qpat_assum `w2n (get_word _ (a + 12)) <= n - 4` mp_tac >>
      qpat_assum `n <= ly.nsw` mp_tac >> qpat_assum `16 * ly.nsw + _ < _` mp_tac >> rpt (pop_assum kall_tac) >> rewrite_tac [wordsTheory.dimword_64] >>
      qspec_tac (`w2n (get_word (h:host).mem (a + 12))`, `m`) >> qspec_tac (`w2n ly.cbt`, `c`) >> qspec_tac (`LENGTH VS2`, `L`) >> rpt strip_tac >> fs[]) >>
  disch_then SUBST1_TAC >> qunabbrev_tac `PP` >> qpat_assum `Abbrev (VS2 = _)` (fn th => rewrite_tac [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  BETA_TAC >> rewrite_tac [ixc] >> qpat_assum `b < w2n _` (fn th => simp_tac std_ss [GEN_ALL (MATCH_MP el_pairs th)]);
val _ = e (conj_tac >- ht_tac >> ht_tac);
val lenrw_tac = rewrite_tac [LENGTH_MAP, LENGTH_TAKE_EQ, LENGTH_DROP, wlen_d] >>
  qpat_assum `w2n (get_word _ (a + 12)) <= n - 4` (fn th => rewrite_tac [th]);
val cell_m2_tac = rewrite_tac [prep_cells] >>
  qpat_assum `Abbrev (M2 = _)` (fn th => rewrite_tac [REWRITE_RULE [markerTheory.Abbrev_def] th]) >> rewrite_tac [cb_lits2, combinTheory.APPLY_UPDATE_THM] >>
  rpt (IF_CASES_TAC >- (TRY small_clash >> pop_assum mp_tac >> rewrite_tac [ix_def, WORD_EQ_ADD_LCANCEL] >> EVAL_TAC)) >> rewrite_tac [] >> lenrw_tac;
val _ = e (lenrw_tac >> CONV_TAC (RAND_CONV EVAL) >> MATCH_ACCEPT_TAC w32b);
val _ = e (first_assum ACCEPT_TAC);
val _ = e (lenrw_tac >> qpat_assum `w2n (get_word _ (a + 12)) <= n - 4` mp_tac >> qpat_assum `n <= ly.nsw` mp_tac >> rpt (pop_assum kall_tac) >> rpt strip_tac >> fs[]);
val _ = e (rewrite_tac [prep_cells]);
val _ = e cell_m2_tac;
val _ = e (rewrite_tac [prep_cells]);
val _ = e cell_m2_tac;
val gm_ex_tac = qexistsl_tac [`gb`, `gr`] >> rpt conj_tac
  >- (qpat_assum `gr.max_words < 4294967296` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac arith_ss [])
  >- (qpat_assum `buf_words g <= _` mp_tac >> rewrite_tac [buf_words_def])
  >- (first_assum ACCEPT_TAC)
  >- (first_assum ACCEPT_TAC);
val _ = e gm_ex_tac;
val _ = e (disch_then (qx_choosel_then [`ckd`, `Md`] strip_assume_tac) >> qpat_x_assum `evaluate (DecCall _ _ _ _ _, _) = _` (fn th => rewrite_tac [th]));
val _ = e (simp_tac (srw_ss()) evs2);
val _ = e (qexistsl_tac [`ckd`, `Md`] >> simp ([state_component_equality] @ spec_ss));
val _ = e (DEP_REWRITE_TAC [hs_ok] >> simp_tac (srw_ss()) [dispatch_fuel_def] >>
   qpat_x_assum `!c. _ ==> _ <+ _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
   conj_tac >- (conj_tac >- decide_tac >> qpat_x_assum `LENGTH g.bufs <= gr.max_buffers` mp_tac >> qpat_x_assum `16 * gr.max_buffers + _ < _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
   nobuf_tac);
val _ = e (qunabbrev_tac `FU` >> qpat_assum `Abbrev (SR0 = _)` (fn th => rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >> fuel_ok_tac);
val _ = e (conj_tac >> TRY (asm_simp_tac (srw_ss()) [reply_word_def]));
val _ = e (simp_tac (srw_ss()) [Abbr `LC`, FLOOKUP_UPDATE, res_var_def]);
val _ = e (qpat_x_assum `!x. ~ac _ _ x /\ _ ==> Md x = _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `!x. ~ac ly.sr gr.max_scratch x /\ ~kc ly.cb x /\
       ~wc (\h. ix ly.bw (boff g.bufs h)) (denv (EL (w2n (get_word (h : host).mem a)) g.kernels) g.bufs
          (MAP w2n (TAKE (w2n (get_word h.mem (a + 12))) (DROP 4 (words_of h.mem a n))))
          (MAP w2n (DROP (w2n (get_word h.mem (a + 12))) (DROP 4 (words_of h.mem a n)))) (w2n (get_word h.mem (a + 4))) (w2n (get_word h.mem (a + 8)))) x /\
       (!i. i < 2 * ly.nsw ==> x <> ix ly.cbt i) /\ (!i. i < ly.nsw ==> x <> ix ly.cbd i) ==> Md x = t.memory x` by
   (rpt strip_tac >> qpat_assum `!x. ~ac _ _ x /\ _ ==> Md x = _` (fn th => rewrite_tac [UNDISCH_ALL (SPEC_ALL (REWRITE_RULE [GSYM AND_IMP_INTRO] th))]) >>
    DEP_REWRITE_TAC [prep_mem_other] >> conj_tac >- (qpat_x_assum `~kc _ _` mp_tac >> rewrite_tac [gpuLayoutTheory.kc_def] >> metis_tac[]) >>
    `M2 x = M1 x` by (qpat_assum `!x. _ /\ _ ==> M2 x = M1 x` irule >> conj_tac >> rpt strip_tac
        >- (qpat_x_assum `!i. i < 2 * ly.nsw ==> x <> _` (qspec_then `i` mp_tac) >> asm_rewrite_tac [] >>
            qpat_assum `LENGTH VS2 = _` mp_tac >> qpat_assum `i < LENGTH VS2` mp_tac >> qpat_assum `w2n (get_word _ (a + 12)) <= n - 4` mp_tac >> qpat_assum `n <= ly.nsw` mp_tac >>
            rpt (pop_assum kall_tac) >> rpt strip_tac >> fs[])
        >- (qpat_x_assum `~kc _ _` mp_tac >> rewrite_tac [gpuLayoutTheory.kc_def] >> metis_tac[])) >> pop_assum SUBST1_TAC >>
    qpat_assum `!x. (!i. i < LENGTH VS ==> _) ==> M1 x = t.memory x` irule >> rpt strip_tac >>
    qpat_x_assum `!i. i < ly.nsw ==> x <> _` (qspec_then `i` mp_tac) >> asm_rewrite_tac [] >>
    qpat_assum `LENGTH VS <= ly.nsw` mp_tac >> qpat_assum `i < LENGTH VS` mp_tac >> rpt (pop_assum kall_tac) >> rpt strip_tac >> fs[]));
val keyc_tac = qpat_assum `!x. ~ac _ _ x /\ ~kc _ x /\ _ ==> Md x = t.memory x` irule >> rpt conj_tac >>
  FIRST [
    strip_tac >> qpat_x_assum `ac _ _ _` (strip_assume_tac o MATCH_MP c_ac) >> small_clash,
    strip_tac >> qpat_x_assum `kc _ _` (strip_assume_tac o MATCH_MP c_kc) >> small_clash,
    strip_tac >> qpat_assum `buf_words g <= _` (fn sth => qpat_x_assum `wc _ _ _` (strip_assume_tac o MATCH_MP (MATCH_MP c_wc (REWRITE_RULE [buf_words_def] sth)))) >> small_clash,
    rpt strip_tac >> small_clash];
val _ = e conj_tac;
val _ = e (irule disp_rep2);
val _ = e (rpt conj_tac);
val _ = rotate 1;
val _ = e (qexists_tac `t.memaddrs` >> first_assum ACCEPT_TAC);
val _ = e (qexists_tac `t.memory` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> rpt strip_tac >> keyc_tac);
val _ = e (rpt strip_tac >> qabbrev_tac `HS = MAP w2n (TAKE (w2n (get_word (h : host).mem (a + 12))) (DROP 4 (words_of h.mem a n)))` >> Cases_on `MEM b HS`);
val _ = e (qpat_x_assum `MEM b HS` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >> qpat_x_assum `b = _` SUBST_ALL_TAC >>
  qpat_assum `!b i. b < LENGTH HS /\ _ ==> _` (qspecl_then [`n'`, `i`] mp_tac) >> impl_tac
  >- (conj_tac >- first_assum ACCEPT_TAC >> rewrite_tac [buf_size_def] >> qpat_assum `EL n' HS < LENGTH g.bufs` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
  BETA_TAC >> rewrite_tac [ix_add8]);
val _ = e (DEP_REWRITE_TAC [dispatch_frame] >> conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  `boff g.bufs b + i < gr.max_words` by (mp_tac (Q.SPECL [`g.bufs`, `b`] boff_le) >> qpat_assum `buf_words g <= _` mp_tac >> qpat_assum `b < LENGTH g.bufs` mp_tac >>
     qpat_assum `i < LENGTH _` mp_tac >> rewrite_tac [buf_words_def] >> rpt (pop_assum kall_tac) >> rpt strip_tac >> fs[]) >>
  Q.SUBGOAL_THEN `Md (ix ly.bw (boff g.bufs b + i)) = t.memory (ix ly.bw (boff g.bufs b + i))` assume_tac);
val _ = e (qpat_assum `!x. ~ac _ _ x /\ ~kc _ x /\ _ ==> Md x = t.memory x` irule >> rpt conj_tac);
val _ = e (rpt strip_tac >> small_clash);
val _ = e (rpt strip_tac >> small_clash);
val _ = e (strip_tac >> qpat_x_assum `kc _ _` (strip_assume_tac o MATCH_MP c_kc) >> small_clash);
val _ = e (strip_tac >> qpat_x_assum `ac _ _ _` (strip_assume_tac o MATCH_MP c_ac) >> small_clash);
val _ = e (strip_tac >> qpat_x_assum `wc _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [gpuLayoutTheory.wc_def, denv_def]));
val _ = e (`h' < LENGTH g.bufs /\ i' < LENGTH (EL h' g.bufs)` by (qpat_x_assum `i' < buf_size _ _` mp_tac >> rw[buf_size_def]) >>
        `i' + boff g.bufs h' < gr.max_words` by (mp_tac (Q.SPECL [`g.bufs`, `h'`] boff_le) >> qpat_assum `buf_words g <= _` mp_tac >> qpat_assum `h' < LENGTH g.bufs` mp_tac >>
           qpat_assum `i' < LENGTH _` mp_tac >> rewrite_tac [buf_words_def] >> rpt (pop_assum kall_tac) >> rpt strip_tac >> fs[]) >>
        qpat_x_assum `ix ly.bw _ = _` (mp_tac o REWRITE_RULE [ix_add8c]) >>
        qpat_assum `gpu_geom _ _ _ _` (fn gth => rewrite_tac [MATCH_MP (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 (MATCH_MP (reg_of 2) gth)))) (CONJ (ASSUME ``boff g.bufs b + i < gr.max_words``) (ASSUME ``i' + boff g.bufs h' < gr.max_words``))]) >>
        strip_tac >> Cases_on `b = h'` >- (rveq >> qpat_x_assum `~MEM _ _` mp_tac >> qpat_x_assum `MEM _ _` mp_tac >> rpt (pop_assum kall_tac) >> simp_tac bool_ss []) >>
        mp_tac (Q.GENL [`b1`, `bufs`, `b2`, `i1`, `i2`] boff_disj |> Q.SPECL [`b`, `g.bufs`, `h'`, `i`, `i'`]) >> asm_rewrite_tac [] >> 
        qpat_x_assum `boff _ _ + _ = _` mp_tac >> rpt (pop_assum kall_tac) >> decide_tac);
val _ = e (pop_assum SUBST1_TAC >>
  qpat_assum `!b. b < LENGTH g.bufs ==> t.memory _ = _ /\ _` (qspec_then `b` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> qpat_x_assum `!i. i < LENGTH _ ==> t.memory _ = _` (qspec_then `i` mp_tac) >> rewrite_tac [ix_n1] >> disch_then irule >> first_assum ACCEPT_TAC);
fun ingpu p = qpat_x_assum `~in_gpu _ _ _ _` mp_tac >> qpat_x_assum `x = _` SUBST1_TAC >> rewrite_tac [] >>
  irule (List.nth (CONJUNCTS chanOpsTheory.in_gpu_regs, p)) >> first_assum ACCEPT_TAC;
val gf_tac = rewrite_tac [gframe_def] >> rpt strip_tac >>
  qpat_assum `!x. ~ac _ _ x /\ ~kc _ x /\ _ ==> Md x = t.memory x` irule >> rpt conj_tac >>
  FIRST [
    strip_tac >> qpat_x_assum `ac _ _ _` (strip_assume_tac o MATCH_MP c_ac) >> ingpu 10,
    strip_tac >> qpat_x_assum `kc _ _` (strip_assume_tac o MATCH_MP c_kc) >> ingpu 6,
    strip_tac >> qpat_assum `buf_words g <= _` (fn sth => qpat_x_assum `wc _ _ _` (strip_assume_tac o MATCH_MP (MATCH_MP c_wc (REWRITE_RULE [buf_words_def] sth)))) >> ingpu 2,
    rpt strip_tac >> TRY (ingpu 7) >> ingpu 8];
val _ = e (conj_tac >- gf_tac >> keyc_tac);

val chan_dispatch_correct = save_thm ("chan_dispatch_correct", top_thm ());

(* Words too few for a dispatch, or naming more buffers than they hold, are refused as chan_io refuses them, and nothing changes. *)
val short_goal = ``chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\
  chan_in t.code /\ host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  t.locals = FEMPTY |+ («g», ValWord gb) |+ («a», ValWord (pa + n2w a)) |+ («n», ValWord (n2w n)) /\
  a + 4 * n <= h.size /\ n < 2 ** 32 /\ (n < 4 \/ 4 <= n /\ n - 4 < w2n (EL 3 (words_of h.mem a n))) /\
  dsp_clk gr g (words_of h.mem a n) <= t.clock ==>
  ?ck. evaluate (chan_dispatch_body, (t : (64, 'ffi) panSem$state)) =
         (SOME (Return (ValWord (reply_word (Refused BadShape)))), t with <|locals := FEMPTY; clock := ck|>)``;
val short_start =
  `10 * n + gr.max_kernel_cells + 100 <= t.clock` by (drule clk0 >> simp[words_of_def]) >>
  `n MOD 18446744073709551616 = n` by (irule LESS_MOD >> fs[]) >>
  unfold_rep >> simp([chan_dispatch_body_def, word_lo_n2w] @ evs2);
val _ = g `^short_goal`;
val _ = e (strip_tac >> drule geom_regs1 >> strip_tac >> fs[host_rep_def] >>
  `ly.nsw < 2 ** 61 /\ gr.max_kernel_cells + ly.sl < 2 ** 61 /\ gr.max_kernels < 2 ** 61 /\ n < 2 ** 61` by fs[]);
val _ = e short_start;
val _ = e (`t.clock <> 0` by decide_tac >> simp (CONJUNCTS tail_refused_codes @ evs2) >> simp[state_component_equality, reply_word_def, refusal_code_def]);
val _ = e short_start;
val _ = e (rdw_tac `pa + n2w a` "a");
val _ = e (rdw_tac `pa + n2w a + 4w` "a + 4");
val _ = e (rdw_tac `pa + n2w a + 8w` "a + 8");
val _ = e (rdw_tac `pa + n2w a + 12w` "a + 12");
val _ = e (`3 < n` by decide_tac >>
  `n - 4 < w2n (get_word (h : host).mem (a + 12))` by
    (qpat_x_assum `n < w2n (EL 3 _) + 4` (mp_tac o REWRITE_RULE [MATCH_MP (Q.INST [`i` |-> `3`] ws_el) (ASSUME ``3 < (n:num)``)]) >>
     simp_tac arith_ss [] >> decide_tac) >>
  `n - 4 < 2 ** 64` by fs[] >> simp[sub4, w2w_n2w, word_lo_n2w] >>
  `w2n (get_word (h : host).mem (a + 12)) < 18446744073709551616` by MATCH_ACCEPT_TAC w32_64 >>
  simp evs2);
val _ = e (rewrite_tac [w32_mod] >>
  `n < w2n (get_word (h : host).mem (a + 12)) + 4 /\ 0 < w2n (get_word h.mem (a + 12))` by decide_tac >> asm_rewrite_tac [] >>
  simp evs2 >> `t.clock - 4 <> 0` by decide_tac >> simp (CONJUNCTS tail_refused_codes @ evs2) >> simp[state_component_equality, reply_word_def, refusal_code_def]);
val dispatch_short = save_thm ("dispatch_short", top_thm ());

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanDisp");
