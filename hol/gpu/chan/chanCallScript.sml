(* The call: chan.pnk's gpu_chan against chan_args and chan_step, as gpuSys's gpu_hostio reads a hostio on the GPU capability. r5's
   low byte picks the operation, the input's words name it, and the operation runs on the instance's memory and the GPU; cell 0 of
   the block is left holding how many bytes were answered. A call chan_args does not name is refused with BadShape. *)
Theory chanCall
Ancestors
  panSem panLang panProps gpuProg gpuMachine gpuRep gpuLoad gpuLoadProg gpuChannel gpuSys gpuChanSpec chanProg chanBytes chanWalk
  chanLoops chanLoad chanRep chanOps chanKernel chanDisp
Libs
  preamble wordsLib blastLib gpuTacsLib chanTacsLib chanRepLib proofManagerLib

(* ---- What the call answers ---- *)

(* The reply, host and GPU after a call: chan_step on the operation chan_args names, or BadShape. *)
Definition gchan_def:
  gchan gr (x : word64) xa xl ya yl (h : host, g : gpu) =
    case chan_args (call_fields x) (words_of h.mem xa (xl DIV 4)) xa xl ya yl of
      NONE => (Refused BadShape, h, g)
    | SOME op => chan_step gr op (h, g)
End

(* How many bytes the call answers. *)
Definition gout_def:
  gout gr (x : word64) xa xl ya yl (h : host, g : gpu) =
    case chan_args (call_fields x) (words_of h.mem xa (xl DIV 4)) xa xl ya yl of
      NONE => 0
    | SOME op => out_len op (FST (chan_step gr op (h, g)))
End

(* The clock gpu_chan takes: enough for any of the operations, and the call. *)
Definition gchan_clk_def:
  gchan_clk gr g (h : host) (x : word64) xa xl yl =
    w2n (x >>> 8) + 2 * (xl DIV 4) + 2 * (yl DIV 4) + 30 * (xl DIV 4) + 50 +
    w2n (get_word h.mem xa) * w2n (get_word h.mem (xa + 4)) + dsp_clk gr g (words_of h.mem xa (xl DIV 4))
End

(* ---- The host's bytes ---- *)

(* The host's bytes stay as they were when only the GPU's cells change. *)
Theorem host_rep_gframe:
  host_rep gr ly gb M dm be pa h /\ gframe gr ly gb M M' ==> host_rep gr ly gb M' dm be pa h
Proof
  rw[host_rep_def, gframe_def] >> res_tac >> fs[mem_load_byte_def] >>
  first_x_assum (qspec_then `byte_align (pa + n2w j)` mp_tac) >> simp[]
QED

(* ---- The operations' calls ---- *)

(* A call of a function returning one word, whose body ends with locals emptied, the memory M' and the clock at ck. *)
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

fun lookup_tac (g as (asl, w)) = (rw[chan_in_def] >> first_x_assum irule >> simp[chan_code_def]) g;

val create_lookup = prove(``chan_in c ==> FLOOKUP c «chan_create» = SOME ([(«g», One); («n», One)], chan_create_body, One)``,
  lookup_tac);
val upload_lookup = prove(``chan_in c ==>
  FLOOKUP c «chan_upload» = SOME ([(«g», One); («b», One); («off», One); («a», One); («len», One)], chan_upload_body, One)``,
  lookup_tac);
val download_lookup = prove(``chan_in c ==>
  FLOOKUP c «chan_download» = SOME ([(«g», One); («b», One); («off», One); («y», One); («len», One)], chan_download_body, One)``,
  lookup_tac);
val load_lookup = prove(``chan_in c ==> FLOOKUP c «chan_load» = SOME ([(«g», One); («a», One); («n», One)], chan_load_body, One)``,
  lookup_tac);
val dispatch_lookup = prove(``chan_in c ==>
  FLOOKUP c «chan_dispatch» = SOME ([(«g», One); («a», One); («n», One)], chan_dispatch_body, One)``,
  lookup_tac);
val present_lookup = prove(``chan_in c ==>
  FLOOKUP c «chan_present» = SOME ([(«g», One); («b», One); («a», One)], chan_present_body, One)``,
  lookup_tac);

(* Each call lemma: the operation's theorem on the callee's state, through fcall_mem. *)
fun call_tac lookup correct locs =
  strip_tac >> drule lookup >> strip_tac >>
  mp_tac (ISPEC ``dec_clock (t : (64, 'ffi) panSem$state) with locals := ^(inst [alpha |-> ``:64``] locs)`` (Q.GEN `t` correct)) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> qexistsl_tac [`ck`, `M'`] >> rpt conj_tac >>
  TRY (irule fcall_mem >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
       fs[dec_clock_def, state_component_equality] >> NO_TAC) >>
  fs[dec_clock_def];

val ret = ``λ(res' : 64 result option, st' : (64, 'ffi) panSem$state). (res', st' with locals := res_var st'.locals (rt, FLOOKUP (t : (64, 'ffi) panSem$state).locals rt))``;

Theorem call_create:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  eval t e1 = SOME (ValWord gb) /\ eval t e2 = SOME (ValWord (n2w n)) /\ n < 2 ** 56 /\ n + 2 <= t.clock ==>
  ?ck M'. FST (SND (chan_step gr (Create n) (h, g))) = h /\
          chan_rep gr (SND (SND (chan_step gr (Create n) (h, g)))) M' gb ly /\ gframe gr ly gb t.memory M' /\
          M' (ix gb 0) = t.memory (ix gb 0) /\
          evaluate (DecCall rt One «chan_create» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
            ^ret (evaluate (p1, set_var rt (ValWord (reply_word (FST (chan_step gr (Create n) (h, g))))) (t with <|memory := M'; clock := ck|>)))
Proof
  call_tac create_lookup create_correct ``FEMPTY |+ («g», ValWord gb) |+ («n», ValWord (n2w n))``
QED

Theorem call_upload:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  eval t e1 = SOME (ValWord gb) /\ eval t e2 = SOME (ValWord (n2w b)) /\ eval t e3 = SOME (ValWord (n2w off)) /\
  eval t e4 = SOME (ValWord (pa + n2w a)) /\ eval t e5 = SOME (ValWord (n2w len)) /\
  b < 2 ** 24 /\ off < 2 ** 32 /\ a + 4 * len <= h.size /\ 2 * len + 3 <= t.clock ==>
  ?ck M'. FST (SND (chan_step gr (Upload b off a len) (h, g))) = h /\
          chan_rep gr (SND (SND (chan_step gr (Upload b off a len) (h, g)))) M' gb ly /\ gframe gr ly gb t.memory M' /\
          M' (ix gb 0) = t.memory (ix gb 0) /\
          evaluate (DecCall rt One «chan_upload» [e1; e2; e3; e4; e5] p1, (t : (64, 'ffi) panSem$state)) =
            ^ret (evaluate (p1, set_var rt (ValWord (reply_word (FST (chan_step gr (Upload b off a len) (h, g)))))
                                  (t with <|memory := M'; clock := ck|>)))
Proof
  call_tac upload_lookup upload_correct
    ``FEMPTY |+ («g», ValWord gb) |+ («b», ValWord (n2w b)) |+ («off», ValWord (n2w off)) |+ («a», ValWord (pa + n2w a)) |+
      («len», ValWord (n2w len))``
QED

Theorem call_download:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  eval t e1 = SOME (ValWord gb) /\ eval t e2 = SOME (ValWord (n2w b)) /\ eval t e3 = SOME (ValWord (n2w off)) /\
  eval t e4 = SOME (ValWord (pa + n2w a)) /\ eval t e5 = SOME (ValWord (n2w len)) /\
  b < 2 ** 24 /\ off < 2 ** 32 /\ a + 4 * len <= h.size /\ 2 * len + 3 <= t.clock ==>
  ?ck M'. chan_rep gr (SND (SND (chan_step gr (Download b off a len) (h, g)))) M' gb ly /\
          host_rep gr ly gb M' t.memaddrs t.be pa (FST (SND (chan_step gr (Download b off a len) (h, g)))) /\
          (FST (chan_step gr (Download b off a len) (h, g)) = Ok ==> M' gb = Word (n2w (4 * len))) /\
          (FST (chan_step gr (Download b off a len) (h, g)) <> Ok ==> M' gb = t.memory gb) /\
          (!x. ~in_gpu gr ly gb x /\ (!j. j < h.size ==> x <> byte_align (pa + n2w j)) ==> M' x = t.memory x) /\
          evaluate (DecCall rt One «chan_download» [e1; e2; e3; e4; e5] p1, (t : (64, 'ffi) panSem$state)) =
            ^ret (evaluate (p1, set_var rt (ValWord (reply_word (FST (chan_step gr (Download b off a len) (h, g)))))
                                  (t with <|memory := M'; clock := ck|>)))
Proof
  call_tac download_lookup download_correct
    ``FEMPTY |+ («g», ValWord gb) |+ («b», ValWord (n2w b)) |+ («off», ValWord (n2w off)) |+ («y», ValWord (pa + n2w a)) |+
      («len», ValWord (n2w len))``
QED

Theorem call_load:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\ load_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  eval t e1 = SOME (ValWord gb) /\ eval t e2 = SOME (ValWord (pa + n2w a)) /\ eval t e3 = SOME (ValWord (n2w n)) /\
  a + 4 * n <= h.size /\ n <= ly.nsw /\ 30 * n + 41 <= t.clock ==>
  ?ck M'. FST (SND (chan_step gr (LoadKernel a (4 * n)) (h, g))) = h /\
          chan_rep gr (SND (SND (chan_step gr (LoadKernel a (4 * n)) (h, g)))) M' gb ly /\ gframe gr ly gb t.memory M' /\
          M' (ix gb 0) = t.memory (ix gb 0) /\
          evaluate (DecCall rt One «chan_load» [e1; e2; e3] p1, (t : (64, 'ffi) panSem$state)) =
            ^ret (evaluate (p1, set_var rt (ValWord (reply_word (FST (chan_step gr (LoadKernel a (4 * n)) (h, g)))))
                                  (t with <|memory := M'; clock := ck|>)))
Proof
  call_tac load_lookup loadkernel_correct
    ``FEMPTY |+ («g», ValWord gb) |+ («a», ValWord (pa + n2w a)) |+ («n», ValWord (n2w n))``
QED

Theorem call_dispatch_ok:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ gr.max_words < 2 ** 32 /\
  chan_in t.code /\ load_in t.code /\ gpu_in t.code /\ ops_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  eval t e1 = SOME (ValWord gb) /\ eval t e2 = SOME (ValWord (pa + n2w a)) /\ eval t e3 = SOME (ValWord (n2w n)) /\
  a + 4 * n <= h.size /\ 4 <= n /\ n <= ly.nsw /\ n < 2 ** 32 /\ w2n (EL 3 (words_of h.mem a n)) <= n - 4 /\
  dsp_clk gr g (words_of h.mem a n) + 1 <= t.clock ==>
  ?ck M'. FST (SND (chan_step gr (dsp_op (words_of h.mem a n)) (h, g))) = h /\
          chan_rep gr (SND (SND (chan_step gr (dsp_op (words_of h.mem a n)) (h, g)))) M' gb ly /\
          gframe gr ly gb t.memory M' /\ M' (ix gb 0) = t.memory (ix gb 0) /\
          evaluate (DecCall rt One «chan_dispatch» [e1; e2; e3] p1, (t : (64, 'ffi) panSem$state)) =
            ^ret (evaluate (p1, set_var rt (ValWord (reply_word (FST (chan_step gr (dsp_op (words_of h.mem a n)) (h, g)))))
                                  (t with <|memory := M'; clock := ck|>)))
Proof
  call_tac dispatch_lookup chan_dispatch_correct
    ``FEMPTY |+ («g», ValWord gb) |+ («a», ValWord (pa + n2w a)) |+ («n», ValWord (n2w n))``
QED

Theorem call_dispatch_short:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  eval t e1 = SOME (ValWord gb) /\ eval t e2 = SOME (ValWord (pa + n2w a)) /\ eval t e3 = SOME (ValWord (n2w n)) /\
  a + 4 * n <= h.size /\ n < 2 ** 32 /\ (n < 4 \/ 4 <= n /\ n - 4 < w2n (EL 3 (words_of h.mem a n))) /\
  dsp_clk gr g (words_of h.mem a n) + 1 <= t.clock ==>
  ?ck. evaluate (DecCall rt One «chan_dispatch» [e1; e2; e3] p1, (t : (64, 'ffi) panSem$state)) =
         ^ret (evaluate (p1, set_var rt (ValWord (reply_word (Refused BadShape))) (t with <|memory := t.memory; clock := ck|>)))
Proof
  rpt strip_tac >> drule dispatch_lookup >> strip_tac >>
  mp_tac (ISPEC ``dec_clock (t : (64, 'ffi) panSem$state) with
                    locals := FEMPTY |+ («g», ValWord (gb : word64)) |+ («a», ValWord (pa + n2w a)) |+ («n», ValWord (n2w n))``
                 (Q.GEN `t` dispatch_short)) >>
  (impl_tac >- simp[dec_clock_def]) >> disch_then (qx_choose_then `ck` assume_tac) >> qexists_tac `ck` >>
  irule fcall_mem >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >>
  fs[dec_clock_def, state_component_equality]
QED

Theorem call_present:
  chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ chan_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  eval t e1 = SOME (ValWord gb) /\ eval t e2 = SOME (ValWord (n2w b)) /\ eval t e3 = SOME (ValWord (pa + n2w a)) /\
  b < 2 ** 24 /\ a + 8 <= h.size /\ w2n (get_word h.mem a) * w2n (get_word h.mem (a + 4)) + 5 <= t.clock ==>
  ?ck M'. FST (SND (chan_step gr (Present b (w2n (get_word h.mem a)) (w2n (get_word h.mem (a + 4)))) (h, g))) = h /\
          chan_rep gr (SND (SND (chan_step gr (Present b (w2n (get_word h.mem a)) (w2n (get_word h.mem (a + 4)))) (h, g)))) M' gb ly /\
          gframe gr ly gb t.memory M' /\ M' (ix gb 0) = t.memory (ix gb 0) /\
          evaluate (DecCall rt One «chan_present» [e1; e2; e3] p1, (t : (64, 'ffi) panSem$state)) =
            ^ret (evaluate (p1, set_var rt (ValWord (reply_word (FST (chan_step gr (Present b (w2n (get_word h.mem a))
                                  (w2n (get_word h.mem (a + 4)))) (h, g))))) (t with <|memory := M'; clock := ck|>)))
Proof
  call_tac present_lookup present_correct
    ``FEMPTY |+ («g», ValWord gb) |+ («b», ValWord (n2w b)) |+ («a», ValWord (pa + n2w a))``
QED

(* ---- r5's fields and the input's length, as gpu_chan computes them ---- *)

Theorem and3_n2w:
  ((n2w xl : word64) && 3w = 0w <=> xl MOD 4 = 0)
Proof
  rewrite_tac [Q.SPECL [`2`, `xl`] WORD_AND_EXP_SUB1 |> SIMP_RULE arith_ss []] >>
  `xl MOD 4 < 4` by simp[] >> `xl MOD 4 < 18446744073709551616` by decide_tac >> simp[]
QED

Theorem lsr2_n2w:
  xl < 18446744073709551616 ==> (n2w xl : word64) >>> 2 = n2w (xl DIV 4)
Proof
  strip_tac >> `xl DIV 4 <= xl` by simp[DIV_LESS_EQ] >> `xl DIV 4 < 18446744073709551616` by decide_tac >>
  rewrite_tac [GSYM w2n_11, w2n_lsr, w2n_n2w] >> simp[]
QED

Theorem field_c:
  w2n ((x : word64) && 255w) < 256
Proof
  `x && 255w = (w2w (w2w x : word8) : word64)` by BBLAST_TAC >> pop_assum SUBST1_TAC >>
  rewrite_tac [w2n_w2w] >> simp[] >> mp_tac (ISPECL [``7:num``, ``0:num``, ``x:word64``] WORD_BITS_LT) >> simp[]
QED

Theorem field_b:
  w2n ((x : word64) && 16777215w) < 16777216
Proof
  `x && 16777215w = (w2w (w2w x : 24 word) : word64)` by BBLAST_TAC >> pop_assum SUBST1_TAC >>
  rewrite_tac [w2n_w2w] >> simp[] >> mp_tac (ISPECL [``23:num``, ``0:num``, ``x:word64``] WORD_BITS_LT) >> simp[]
QED

Theorem field_off:
  w2n ((x : word64) >>> 32) < 4294967296
Proof
  simp[w2n_lsr, DIV_LT_X] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:64``] w2n_lt))
QED

Theorem field_n:
  w2n ((x : word64) >>> 8) < 72057594037927936
Proof
  simp[w2n_lsr, DIV_LT_X] >> MATCH_ACCEPT_TAC (SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:64``] w2n_lt))
QED

(* chan_args for a Dispatch, its words read as dsp_op reads them, and for a Present, its two. *)
Theorem args4:
  chan_args (4, b, off, n) ws a len ya lim =
    if len MOD 4 = 0 /\ 4 <= LENGTH ws /\ w2n (EL 3 ws) <= LENGTH ws - 4 then SOME (dsp_op ws) else NONE
Proof
  rewrite_tac [chan_args_def] >> simp_tac arith_ss [] >> Cases_on `len MOD 4 = 0` >> asm_rewrite_tac [] >>
  Cases_on `ws` >- simp[] >> Cases_on `t` >- simp[] >> Cases_on `t'` >- simp[] >> Cases_on `t` >- simp[] >>
  rw[dsp_op_def]
QED

Theorem args6:
  chan_args (6, b, off, n) ws a len ya lim =
    if len MOD 4 = 0 /\ LENGTH ws = 2 then SOME (Present b (w2n (EL 0 ws)) (w2n (EL 1 ws))) else NONE
Proof
  rewrite_tac [chan_args_def] >> simp_tac arith_ss [] >> Cases_on `len MOD 4 = 0` >> asm_rewrite_tac [] >>
  Cases_on `ws` >- simp[] >> Cases_on `t` >- simp[] >> Cases_on `t'` >> simp[]
QED

Theorem div4_le[local]:
  4 * (n DIV 4) <= n
Proof
  `0 < 4n` by simp[] >> drule DIVISION >> disch_then (qspec_then `n` mp_tac) >> decide_tac
QED

Theorem and3c[local]:
  ((3w : word64) && n2w xl = 0w <=> xl MOD 4 = 0)
Proof
  ONCE_REWRITE_TAC [WORD_AND_COMM] >> rewrite_tac [and3_n2w]
QED

Theorem wlen[local]:
  LENGTH (words_of m a n) = n
Proof
  simp[words_of_def]
QED

Theorem ws2[local]:
  words_of m a 2 = [get_word m a; get_word m (a + 4)]
Proof
  simp[words_of_def] >> `2 = SUC (SUC 0)` by simp[] >> pop_assum SUBST1_TAC >> rewrite_tac [GENLIST] >> simp[SNOC]
QED

(* ---- gpu_chan against chan_args and chan_step ---- *)

val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flatten_def];
val ev_core2 = LIST_CONJ (filter (fn th => not (has_con "While" th orelse has_con "DecCall" th orelse has_con "Call" th))
                                 (CONJUNCTS evaluate_def));
val evs2 = (ev_core2 :: tl run_ss) @ [panSemTheory.eval_def, mem_load_def, flatten_def] @
           [LET_THM, pairTheory.UNCURRY_DEF, mem_stores_def, mem_store_def, word_add_n2w, word_lo_n2w, word_ls_n2w, FLOOKUP_UPDATE];
val geom_regs1 = DISCH ``gpu_geom gr ly gb dm`` (LIST_CONJ (map UNDISCH (CONJUNCTS geom_regs)));

(* A call: the call lemma instantiated at the call in the goal, its hypotheses discharged, and the state after it; then the facts
   the result needs, for an operation that changes only the GPU's cells, and for a refusal by refused(). *)
fun call_at lem (g as (asl, w)) = mp_tac (inst_call2 asl [lsr2_n2w] (hd (find_terms is_dc w)) lem) g;
val call_side = simp (lsr2_n2w :: evs2) >> TRY (rpt conj_tac >> (decide_tac ORELSE fs[]));
val call_post = disch_then (qx_choosel_then [`ck1`, `M1`] (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >> asm_rewrite_tac [] >> simp evs2;
val fin_gf = qexistsl_tac [`ck1`, `M1`] >> simp[out_len_def, dsp_op_def] >> rpt conj_tac
  >- (irule host_rep_gframe >> qexists_tac `t.memory⦇gb ↦ Word 0w⦈` >> simp[])
  >- (qpat_x_assum `M1 (ix gb 0) = _` SUBST1_TAC >> simp[ix_def, combinTheory.APPLY_UPDATE_THM])
  >> rpt strip_tac >> qpat_x_assum `gframe _ _ _ _ M1` mp_tac >> rewrite_tac [gframe_def] >>
     disch_then (qspec_then `y` mp_tac) >> simp[combinTheory.APPLY_UPDATE_THM] >> rw[] >> fs[];
val fin_ref = `t.clock <> 0` by decide_tac >> simp (CONJUNCTS tail_refused_codes @ evs2) >>
  qexistsl_tac [`t.clock - 1`, `t.memory⦇gb ↦ Word 0w⦈`] >> simp[ix_def, combinTheory.APPLY_UPDATE_THM, out_len_def] >>
  rw[] >> metis_tac[];

(* The cell at g is set to 0, r5's fields are named, and each operation code is a branch: Create, Upload, LoadKernel, Dispatch,
   Download, Present, and the codes chan_args does not name. A call the input's length or words do not fit is refused with BadShape
   (OutOfRange for LoadKernel), as chan_args and chan_step say. *)
val main_goal = ``chan_rep gr g t.memory gb ly /\ gpu_geom gr ly gb t.memaddrs /\ gr.max_words < 2 ** 32 /\
  chan_in t.code /\ load_in t.code /\ gpu_in t.code /\ ops_in t.code /\
  host_rep gr ly gb t.memory t.memaddrs t.be pa h /\
  t.locals = FEMPTY |+ («g», ValWord gb) |+ («x5», ValWord x) |+ («m», ValWord pa) |+ («xa», ValWord (n2w xa)) |+
             («xl», ValWord (n2w xl)) |+ («ya», ValWord (n2w ya)) |+ («yl», ValWord (n2w yl)) /\
  xa + xl <= h.size /\ ya + yl <= h.size /\ xl <= 4 * ly.nsw /\ xl < 2 ** 32 /\ gchan_clk gr g h x xa xl yl <= t.clock ==>
  ?ck M'. evaluate (gpu_chan_body, (t : (64, 'ffi) panSem$state)) =
            (SOME (Return (ValWord (reply_word (FST (gchan gr x xa xl ya yl (h, g)))))),
             t with <|locals := FEMPTY; memory := M'; clock := ck|>) /\
          chan_rep gr (SND (SND (gchan gr x xa xl ya yl (h, g)))) M' gb ly /\
          host_rep gr ly gb M' t.memaddrs t.be pa (FST (SND (gchan gr x xa xl ya yl (h, g)))) /\
          M' (ix gb 0) = Word (n2w (gout gr x xa xl ya yl (h, g))) /\
          !y. ~in_gpu gr ly gb y /\ (!j. j < h.size ==> y <> byte_align (pa + n2w j)) ==> M' y = t.memory y``;
val _ = g `^main_goal`;
val _ = e (strip_tac >> drule geom_regs1 >> strip_tac >> `h.size < 2 ** 62` by fs[host_rep_def] >>
  `gb IN t.memaddrs /\ in_gpu gr ly gb gb` by
    (qpat_x_assum `!i. i < 26 ==> ix gb i IN _` (qspec_then `0` mp_tac) >> mp_tac (Q.SPEC `0` (CONJUNCT1 in_gpu_regs)) >>
     simp[ix_def]) >>
  sg `chan_rep gr g t.memory⦇gb ↦ Word 0w⦈ gb ly`
  >- (irule chan_rep_agree >> conj_tac >- (qexists_tac `t.memaddrs` >> first_assum ACCEPT_TAC) >> qexists_tac `t.memory` >>
      conj_tac >- (rw[combinTheory.APPLY_UPDATE_THM] >> fs[ix_def]) >> first_assum ACCEPT_TAC) >>
  `gframe gr ly gb t.memory t.memory⦇gb ↦ Word 0w⦈` by (rw[gframe_def, combinTheory.APPLY_UPDATE_THM] >> metis_tac[]) >>
  `host_rep gr ly gb t.memory⦇gb ↦ Word 0w⦈ t.memaddrs t.be pa h` by metis_tac[host_rep_gframe]);
val _ = e (qpat_x_assum `gchan_clk _ _ _ _ _ _ _ <= _` (assume_tac o REWRITE_RULE [gchan_clk_def]) >>
  qabbrev_tac `PW = w2n (get_word h.mem xa) * w2n (get_word h.mem (xa + 4))` >>
  qabbrev_tac `DC = dsp_clk gr g (words_of h.mem xa (xl DIV 4))` >>
  `x && 255w = n2w (w2n (x && 255w)) /\ (x >>> 8) && 16777215w = n2w (w2n ((x >>> 8) && 16777215w)) /\
   x >>> 32 = n2w (w2n (x >>> 32)) /\ x >>> 8 = n2w (w2n (x >>> 8))` by simp[] >>
  assume_tac field_c >> assume_tac (Q.INST [`x` |-> `x >>> 8`] field_b) >> assume_tac field_off >> assume_tac field_n >>
  `call_fields x = (w2n (x && 255w), w2n ((x >>> 8) && 16777215w), w2n (x >>> 32), w2n (x >>> 8))` by simp[call_fields_def] >>
  qabbrev_tac `c = w2n (x && 255w)` >> qabbrev_tac `bb = w2n ((x >>> 8) && 16777215w)` >> qabbrev_tac `off = w2n (x >>> 32)` >>
  qabbrev_tac `nn = w2n (x >>> 8)`);
val _ = e (`(0xFFFFFFw && n2w nn : word64) = n2w bb` by
    (qpat_assum `x >>> 8 = n2w nn` (SUBST1_TAC o SYM) >> ONCE_REWRITE_TAC [WORD_AND_COMM] >> first_assum ACCEPT_TAC) >>
  `c < 18446744073709551616 /\ xl < 18446744073709551616 /\ xa < 18446744073709551616 /\ ya < 18446744073709551616 /\
   yl < 18446744073709551616` by fs[] >>
  assume_tac (Q.INST [`n` |-> `xl`] div4_le) >> assume_tac (Q.INST [`n` |-> `yl`] div4_le) >>
  simp[gchan_def, gout_def] >> simp([gpu_chan_body_def, lsr2_n2w, and3_n2w, and3c] @ evs2));
val _ = print (Int.toString (length (top_goals ())) ^ " GOALS\n");
val _ = app (fn t => let val s = term_to_string t in if String.isSubstring "t.clock" s then print (s ^ "\n---\n") else () end) (fst (top_goal ()));
val _ = e (Cases_on `c = 1` >- (pop_assum SUBST_ALL_TAC >> simp([chan_args_def] @ evs2) >>
  call_at call_create >> (impl_tac >- call_side) >> call_post >> fin_gf));
val _ = e (Cases_on `c = 2` >- (pop_assum SUBST_ALL_TAC >> simp([chan_args_def] @ evs2) >> Cases_on `xl MOD 4 = 0` >>
  simp([and3c] @ evs2) >- (call_at call_upload >> (impl_tac >- call_side) >> call_post >> fin_gf) >> fin_ref));
val _ = e (Cases_on `c = 3` >- (pop_assum SUBST_ALL_TAC >> simp([chan_args_def] @ evs2) >> Cases_on `xl MOD 4 = 0` >>
  simp([and3c] @ evs2) >-
   (`4 * (xl DIV 4) = xl` by (`0 < 4n` by simp[] >> drule DIVISION >> disch_then (qspec_then `xl` mp_tac) >> decide_tac) >>
    `xl DIV 4 <= ly.nsw` by decide_tac >> call_at call_load >> (impl_tac >- call_side) >> call_post >>
    qpat_x_assum `4 * (xl DIV 4) = xl` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >> fin_gf) >>
  simp[chan_step_def] >> fin_ref));
val _ = e (Cases_on `c = 4` >- (pop_assum SUBST_ALL_TAC >> simp([args4, wlen] @ evs2) >> Cases_on `xl MOD 4 = 0` >> simp([and3c] @ evs2)
  >- (qunabbrev_tac `DC` >> `xl DIV 4 < 4294967296 /\ xl DIV 4 <= ly.nsw /\ gr.max_words < 4294967296` by fs[] >>
      Cases_on `4 <= xl DIV 4 /\ w2n (EL 3 (words_of h.mem xa (xl DIV 4))) <= xl DIV 4 - 4` >> simp evs2
      >- (call_at call_dispatch_ok >> (impl_tac >- call_side) >> call_post >> fin_gf) >>
      call_at call_dispatch_short >> (impl_tac >- simp (lsr2_n2w :: evs2)) >>
      disch_then (qx_choose_then `ck1` strip_assume_tac) >> asm_rewrite_tac [] >> simp evs2 >>
      qexistsl_tac [`ck1`, `t.memory⦇gb ↦ Word 0w⦈`] >> simp[ix_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> metis_tac[]) >>
  fin_ref));
val _ = e (Cases_on `c = 5` >- (pop_assum SUBST_ALL_TAC >> simp([chan_args_def] @ evs2) >>
  call_at call_download >> (impl_tac >- call_side) >>
  disch_then (qx_choosel_then [`ck1`, `M1`] (strip_assume_tac o SIMP_RULE (srw_ss()) [])) >> asm_rewrite_tac [] >> simp evs2 >>
  qexistsl_tac [`ck1`, `M1`] >> simp[out_len_def, ix_def] >>
  conj_tac >- (IF_CASES_TAC >> res_tac >> fs[combinTheory.APPLY_UPDATE_THM]) >>
  rw[combinTheory.APPLY_UPDATE_THM] >> metis_tac[]));
val _ = e (Cases_on `c = 6` >- (pop_assum SUBST_ALL_TAC >> simp([args6, wlen] @ evs2) >> Cases_on `xl = 8` >> simp evs2
  >- (simp[ws2] >> qunabbrev_tac `PW` >> call_at call_present >> (impl_tac >- call_side) >> call_post >> fin_gf) >>
  `~(xl MOD 4 = 0 /\ xl DIV 4 = 2)` by
    (strip_tac >> `0 < 4n` by simp[] >> drule DIVISION >> disch_then (qspec_then `xl` mp_tac) >> decide_tac) >>
  simp evs2 >> fin_ref));
val _ = e (simp([chan_args_def] @ evs2) >> fin_ref);
val gpu_chan_correct = save_thm ("gpu_chan_correct", top_thm ());

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanCall");
