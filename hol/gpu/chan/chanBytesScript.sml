(* chan.pnk's bytes: rdw reads the little-endian word at a byte address as gpuChannel's get_word does, wrw writes a word's four
   bytes as put_bytes does (byte), and refused gives a refusal's reply word. Against Pancake's byte loads and stores, whatever the
   memory's byte order, since every byte is read and written one at a time. And each as its callers meet it: rdw and wrw by a call
   whose result is named, refused by a tail call, one lemma for each code. *)
Theory chanBytes
Ancestors
  panSem panLang gpuChannel gpuSys chanProg misc alignment
Libs
  preamble wordsLib blastLib gpuTacsLib chanTacsLib

val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flatten_def];

Theorem bytes_lookup:
  chan_in c ==>
  FLOOKUP c «rdw» = SOME ([(«a», One)], rdw_body, One) /\
  FLOOKUP c «wrw» = SOME ([(«a», One); («v», One)], wrw_body, One) /\
  FLOOKUP c «refused» = SOME ([(«c», One)], refused_body, One)
Proof
  rw[chan_in_def] >> first_x_assum irule >> simp[chan_code_def]
QED

(* ---- What a byte store does ---- *)

Theorem store_byte_load:
  mem_store_byte (M : word64 -> 64 word_lab) dm be a b = SOME M' ==>
  mem_load_byte M' dm be x = if x = a then SOME b else mem_load_byte M dm be x
Proof
  strip_tac >> `good_dimindex (:64)` by simp[good_dimindex_def] >>
  fs[mem_store_byte_def] >> Cases_on `M (byte_align a)` >> fs[] >> rveq >>
  Cases_on `x = a` >- simp[mem_load_byte_def, APPLY_UPDATE_THM, good_dimindex_get_byte_set_byte] >>
  Cases_on `byte_align x = byte_align a` >- simp[mem_load_byte_def, APPLY_UPDATE_THM, get_byte_set_byte_diff] >>
  simp[mem_load_byte_def, APPLY_UPDATE_THM]
QED

Theorem store_byte_other:
  mem_store_byte (M : word64 -> 64 word_lab) dm be a b = SOME M' /\ y <> byte_align a ==> M' y = M y
Proof
  rw[mem_store_byte_def] >> gvs[AllCaseEqs(), APPLY_UPDATE_THM]
QED

Theorem store_byte_some:
  byte_align a IN dm /\ (?w. (M : word64 -> 64 word_lab) (byte_align a) = Word w) ==> ?M'. mem_store_byte M dm be a b = SOME M'
Proof
  rw[mem_store_byte_def] >> simp[]
QED

(* ---- rdw ---- *)

Theorem bytes_word[local]:
  ((w2w (b0 : word8) || (w2w (b1 : word8) << 8) || (w2w (b2 : word8) << 16) || (w2w (b3 : word8) << 24)) : word64) =
  w2w ((b3 @@ ((b2 @@ ((b1 @@ b0) : word16)) : 24 word)) : word32)
Proof
  BBLAST_TAC
QED

Theorem rdw_correct:
  t.locals = FEMPTY |+ («a», ValWord a) /\
  (!i. i < 4 ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w i) = SOME (f (q + i))) ==>
  evaluate (rdw_body, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord (w2w (get_word f q)))), t with locals := FEMPTY)
Proof
  strip_tac >>
  `mem_load_byte t.memory t.memaddrs t.be a = SOME (f q) /\
   mem_load_byte t.memory t.memaddrs t.be (a + 1w) = SOME (f (q + 1)) /\
   mem_load_byte t.memory t.memaddrs t.be (a + 2w) = SOME (f (q + 2)) /\
   mem_load_byte t.memory t.memaddrs t.be (a + 3w) = SOME (f (q + 3))` by
     (rpt conj_tac >| map (fn i => first_x_assum (qspec_then i mp_tac) >> simp[]) [`0`, `1`, `2`, `3`]) >>
  simp([rdw_body_def] @ pss) >>
  simp[get_word_def, GSYM bytes_word, wordLangTheory.word_sh_def] >> BBLAST_TAC
QED

Theorem store_byte_word:
  mem_store_byte (M : word64 -> 64 word_lab) dm be a b = SOME M' /\ M y = Word w ==> ?w'. M' y = Word w'
Proof
  rw[mem_store_byte_def] >> Cases_on `M (byte_align a)` >> gvs[] >> rw[APPLY_UPDATE_THM]
QED

Theorem store_byte_dm:
  mem_store_byte (M : word64 -> 64 word_lab) dm be a b = SOME M' ==> byte_align a IN dm
Proof
  rw[mem_store_byte_def] >> gvs[AllCaseEqs()]
QED

(* ---- wrw ---- *)

Definition words_at_def:
  words_at (M : word64 -> 64 word_lab) dm a n <=> !i. i < n ==> byte_align (a + n2w i) IN dm /\ ?w. M (byte_align (a + n2w i)) = Word w
End

Theorem byte_shift[local]:
  (w2w ((v : word64) >>> 8) : word8) = byte (w2w v) 1 /\ (w2w (v >>> 16) : word8) = byte (w2w v) 2 /\
  (w2w (v >>> 24) : word8) = byte (w2w v) 3 /\ (w2w v : word8) = byte (w2w v) 0
Proof
  rw[byte_def] >> BBLAST_TAC
QED

Theorem add_ne[local]:
  (a : word64) <> a + 1w /\ a <> a + 2w /\ a <> a + 3w /\ a + 1w <> a + 2w /\ a + 1w <> a + 3w /\ a + 2w <> a + 3w
Proof
  rw[] >> BBLAST_TAC
QED

fun st1 m a b n = qspecl_then [m, `t.memaddrs`, `t.be`, a, b] mp_tac (Q.GENL [`M`, `dm`, `be`, `a`, `b`] store_byte_some) >>
  impl_tac >- (simp[] >> metis_tac[store_byte_word]) >> disch_then (qx_choose_then n assume_tac);
fun four q = qpat_x_assum q (fn th => map_every (fn i => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC i th))) [`0`, `1`, `2`, `3`]);

Theorem wrw_correct:
  t.locals = FEMPTY |+ («a», ValWord a) |+ («v», ValWord v) /\ words_at t.memory t.memaddrs a 4 ==>
  ?M'. evaluate (wrw_body, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; memory := M'|>) /\
       (!i. i < 4 ==> mem_load_byte M' t.memaddrs t.be (a + n2w i) = SOME (byte (w2w v) i)) /\
       (!x. (!i. i < 4 ==> x <> a + n2w i) ==> mem_load_byte M' t.memaddrs t.be x = mem_load_byte t.memory t.memaddrs t.be x) /\
       (!y. (!i. i < 4 ==> y <> byte_align (a + n2w i)) ==> M' y = t.memory y) /\
       words_at M' t.memaddrs a 4
Proof
  strip_tac >> fs[words_at_def] >>
  map_every (fn i => first_assum (qspec_then i (strip_assume_tac o SIMP_RULE (srw_ss()) []))) [`0`, `1`, `2`, `3`] >>
  st1 `t.memory` `a` `w2w v` `M1` >> st1 `M1` `a + 1w` `w2w (v >>> 8)` `M2` >>
  st1 `M2` `a + 2w` `w2w (v >>> 16)` `M3` >> st1 `M3` `a + 3w` `w2w (v >>> 24)` `M4` >>
  qexists_tac `M4` >> simp([wrw_body_def] @ pss) >>
  imp_res_tac store_byte_load >> rpt conj_tac
  >- (rpt strip_tac >> `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` by decide_tac >> rveq >> simp[add_ne, byte_shift])
  >- (gen_tac >> strip_tac >> four `!i. i < 4 ==> x <> _` >> asm_simp_tac std_ss [])
  >- (gen_tac >> strip_tac >> four `!i. i < 4 ==> y <> _` >> imp_res_tac store_byte_other >> asm_simp_tac std_ss [])
  >- (rpt strip_tac >> metis_tac[store_byte_word])
QED

(* ---- refused ---- *)

Theorem refused_correct:
  t.locals = FEMPTY |+ («c», ValWord (n2w (refusal_code e))) ==>
  evaluate (refused_body, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord (reply_word (Refused e)))), t with locals := FEMPTY)
Proof
  strip_tac >> simp([refused_body_def, reply_word_def] @ pss) >> Cases_on `e` >> simp[refusal_code_def] >> EVAL_TAC
QED

Theorem tail_refused:
  chan_in t.code /\ t.clock <> 0 /\ w = n2w (refusal_code e) ==>
  evaluate (TailCall «refused» [Const w], (t : (64, 'ffi) panSem$state)) =
    (SOME (Return (ValWord (reply_word (Refused e)))), t with <|locals := FEMPTY; clock := t.clock - 1|>)
Proof
  rpt strip_tac >> drule bytes_lookup >> strip_tac >>
  simp[Once evaluate_def, lookup_code_def, OPT_MMAP_def, eval_def, FUPDATE_LIST_THM, shape_of_def] >>
  qspec_then `dec_clock t with locals := FEMPTY |+ («c», ValWord w)` mp_tac (Q.GENL [`t`] refused_correct) >>
  simp[dec_clock_def] >> strip_tac >> simp[fix_clock_def, shape_of_def, empty_locals_def, state_component_equality]
QED

Theorem tail_refused_codes =
  LIST_CONJ (map (fn e => Q.GEN `t` (SIMP_RULE (srw_ss()) [refusal_code_def]
                    (INST [``e : refusal`` |-> e, ``w : word64`` |-> ``n2w (refusal_code ^e) : word64``] tail_refused)))
             [``NoBuffer``, ``NoKernel``, ``NoRoom``, ``OutOfRange``, ``BadKernel``, ``TooMuchWork``, ``BadShape``]);

(* ---- Calls ---- *)

(* A call of a function returning one word, whose body ends with locals emptied and the clock at ck. *)
Theorem fcall_ret:
  FLOOKUP t.code f = SOME (ps, body, One) /\ OPT_MMAP (eval t) es = SOME args /\
  ALL_DISTINCT (MAP FST ps) /\ LIST_REL (\p a. SND p = shape_of a) ps args /\ t.clock <> 0 /\
  evaluate (body, dec_clock t with locals := FEMPTY |++ ZIP (MAP FST ps, args)) =
    (SOME (Return (ValWord v)), (dec_clock t with locals := FEMPTY |++ ZIP (MAP FST ps, args)) with <|locals := FEMPTY; clock := ck|>) /\
  ck < t.clock ==>
  evaluate (DecCall rt One f es p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord v) (t with <|clock := ck|>)))
Proof
  rpt strip_tac >> simp[Once evaluate_def, lookup_code_def, shape_of_def] >>
  fs[fix_clock_def, dec_clock_def, shape_of_def] >>
  `t with <|locals := t.locals; clock := ck|> = t with <|clock := ck|>` by simp[state_component_equality] >>
  simp[]
QED

Theorem call_rdw:
  chan_in t.code /\ eval t e = SOME (ValWord x) /\ t.clock <> 0 /\
  (!i. i < 4 ==> mem_load_byte t.memory t.memaddrs t.be (x + n2w i) = SOME (f (q + i))) ==>
  evaluate (DecCall rt One «rdw» [e] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (w2w (get_word f q))) (t with <|clock := t.clock - 1|>)))
Proof
  rpt strip_tac >> drule bytes_lookup >> strip_tac >> irule fcall_ret >>
  simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def] >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («a», ValWord x)`, `x`, `f`, `q`] mp_tac (Q.GENL [`t`, `a`, `f`, `q`] rdw_correct) >>
  simp[dec_clock_def] >> strip_tac >> simp[state_component_equality]
QED

Theorem call_wrw:
  chan_in t.code /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord v) /\ t.clock <> 0 /\
  words_at t.memory t.memaddrs x 4 ==>
  ?M'. evaluate (DecCall rt One «wrw» [e1; e2] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w) (t with <|clock := t.clock - 1; memory := M'|>))) /\
       (!i. i < 4 ==> mem_load_byte M' t.memaddrs t.be (x + n2w i) = SOME (byte (w2w v) i)) /\
       (!y. (!i. i < 4 ==> y <> x + n2w i) ==> mem_load_byte M' t.memaddrs t.be y = mem_load_byte t.memory t.memaddrs t.be y) /\
       (!y. (!i. i < 4 ==> y <> byte_align (x + n2w i)) ==> M' y = t.memory y) /\
       words_at M' t.memaddrs x 4
Proof
  rpt strip_tac >> drule bytes_lookup >> strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («a», ValWord x) |+ («v», ValWord v)`, `x`, `v`] mp_tac (Q.GENL [`t`, `a`, `v`] wrw_correct) >>
  simp[dec_clock_def] >> strip_tac >> qexists_tac `M'` >> simp[] >>
  simp[Once evaluate_def, lookup_code_def, OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def, fix_clock_def] >>
  `t with <|locals := t.locals; memory := M'; clock := t.clock - 1|> = t with <|memory := M'; clock := t.clock - 1|>` by
    simp[state_component_equality] >>
  simp[]
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanBytes");
