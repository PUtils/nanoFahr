(* chan.pnk's bytes: rdw reads the little-endian word at a byte address as gpuChannel's get_word does, wrw writes a word's four
   bytes as put_bytes does (byte), and refused gives a refusal's reply word. Against Pancake's byte loads and stores, whatever the
   memory's byte order, since every byte is read and written one at a time. *)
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
  byte_align a IN dm /\ (M : word64 -> 64 word_lab) (byte_align a) = Word w ==> ?M'. mem_store_byte M dm be a b = SOME M'
Proof
  rw[mem_store_byte_def]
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

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanBytes");
