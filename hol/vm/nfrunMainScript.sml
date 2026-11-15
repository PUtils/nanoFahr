(* main in nfrun.pnk: what it lays out in memory, and from there what it runs and reports. Every region is an offset from @base, which
   is aligned, and every address main uses is @base plus a number below 2 ** 64, so each fact about addresses is one about offsets. *)
Theory nfrunMain
Ancestors
  panSem panLang vmProg machine helpers calls nfrunProg file funs vmStep vmHost nfrunFuns alignment
Libs
  preamble blastLib intLib

(* ---- Offsets ---- *)

Theorem div8f[local]:
  !x. 8 * (x DIV 8) <= x /\ x < 8 * (x DIV 8) + 8
Proof
  gen_tac >> qspec_then `x` strip_assume_tac (MATCH_MP DIVISION (DECIDE ``0n < 8``)) >>
  qabbrev_tac `q = x DIV 8` >> qabbrev_tac `r = x MOD 8` >> decide_tac
QED

Theorem lt64[local]:
  x < 18446744073709551616 ==> 8 * (x DIV 8) < 18446744073709551616
Proof
  strip_tac >> irule LESS_EQ_LESS_TRANS >> qexists_tac `x` >> simp[div8f]
QED

Theorem ba_n2w[local]:
  x < 18446744073709551616 ==> byte_align (n2w x : word64) = n2w (8 * (x DIV 8))
Proof
  strip_tac >> `(n2w x : word64) = n2w (8 * (x DIV 8)) + n2w (x MOD 8)` by
    (rewrite_tac[word_add_n2w] >> AP_TERM_TAC >> qspec_then `x` strip_assume_tac (MATCH_MP DIVISION (DECIDE ``0n < 8``)) >>
     simp[]) >> pop_assum SUBST1_TAC >>
  `8 * (x DIV 8) < 18446744073709551616` by simp[lt64] >>
  `aligned 3 (n2w (8 * (x DIV 8)) : word64)` by (simp[aligned_w2n] >> simp[MULT_COMM, MOD_EQ_0]) >>
  simp[byte_align_def] >> `LOG2 (dimindex (:64) DIV 8) = 3` by EVAL_TAC >> simp[] >>
  irule align_add_aligned >> simp[] >> `x MOD 8 < 8` by simp[] >> simp[]
QED

(* The word an offset's byte is in, when the base is aligned. *)
Theorem ba_off:
  aligned 3 (B : word64) /\ x < 18446744073709551616 ==> byte_align (B + n2w x) = B + n2w (8 * (x DIV 8))
Proof
  strip_tac >> `LOG2 (dimindex (:64) DIV 8) = 3` by EVAL_TAC >> drule ba_n2w >> simp[byte_align_def, align_add_aligned_gen]
QED

Theorem shl3n[local]:
  (n2w i << 3) = (n2w (8 * i) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

Theorem addr_ne2[local]:
  ((a:word64) = a + c <=> c = 0w) /\ (a + c = a <=> c = 0w)
Proof
  BBLAST_TAC
QED

(* Arithmetic over the hypotheses that are arithmetic, each x DIV 8 a fresh q with 8q <= x < 8q + 8; Omega when the plain decision
   procedure gives up, since a region ending short of a multiple of 8 is apart from the next only over the integers. *)
fun arith_tm t = not (can (find_term (fn x => type_of x = ``:word64`` orelse is_forall x orelse is_exists x)) t);
fun divs t = op_mk_set aconv (find_terms (fn x => can (match_term ``(x:num) DIV 8``) x) t);
fun adiv (g as (asl, w)) =
  let val ds = divs (list_mk_conj (w :: asl))
  in (map_every (fn d => assume_tac (SPEC (lhand d) div8f)) ds >>
      POP_ASSUM_LIST (fn ths => MAP_EVERY mp_tac (filter (arith_tm o concl) ths)) >>
      map_every (fn d => SPEC_TAC (d, genvar ``:num``)) ds >> (decide_tac ORELSE intLib.ARITH_TAC)) g end;
(* An offset below 2 ** 64 is its own residue. *)
fun mods t = op_mk_set aconv (find_terms (fn x => can (match_term ``(x:num) MOD 18446744073709551616``) x) t);
fun mod_tac (g as (asl, w)) =
  let fun fix m = SUBGOAL_THEN (mk_eq (m, lhand m)) (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> REWRITE_TAC [th]) >-
                    (irule LESS_MOD >> adiv)
  in map_every (fn m => TRY (fix m)) (mods (list_mk_conj (w :: asl))) g end;
(* byte_align of each offset, its bound proved first: simp cannot chain the hypotheses that give it. *)
fun ba_tac (g as (asl, w)) =
  let val pat = ``byte_align ((B:word64) + n2w x)``
      val ts = op_mk_set aconv (find_terms (can (match_term pat)) (list_mk_conj (w :: asl)))
      fun one t = let val (s, _) = match_term pat t
                  in mp_tac (INST s ba_off) >> impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> adiv) >>
                     disch_then (fn eq => RULE_ASSUM_TAC (REWRITE_RULE [eq]) >> REWRITE_TAC [eq]) end
  in map_every one ts g end;
val in_tac = qpat_assum `!y. _ ==> _ IN dm` irule >> simp[] >> adiv;
val b0_tac = qpat_assum `!y. _ ==> _ IN dm` (qspec_then `0` mp_tac) >> impl_tac >- (simp[] >> adiv) >>
  rewrite_tac[WORD_ADD_0] >> disch_then ACCEPT_TAC;
val lay_tac = rpt strip_tac >> ba_tac >>
  TRY (in_tac >> NO_TAC) >>
  TRY (simp[EVERY_DEF] >> b0_tac >> NO_TAC) >>
  TRY (fs[WORD_EQ_ADD_LCANCEL, n2w_11, addr_ne2] >> rpt strip_tac >> mod_tac >> adiv);

(* ---- The layout ---- *)

(* main's regions, in units of 8 bytes past @base + 320: the allow table (ra), the file (rl), the capability table (c words), the two
   scratch buffers (rs, ro) and the VM's memory. The control block is at @base, the registers at @base + 128. dm holds every word below
   8 * nw. *)
Theorem layout_regions:
  aligned 3 (B : word64) /\ (!y. y < 8 * nw /\ y MOD 8 = 0 ==> B + n2w y IN dm) /\ 8 * nw < 18446744073709551616 /\
  LENGTH h.caps = c /\ h.tb = B + n2w (320 + 8 * ra + 8 * rl) /\ h.sb = B + n2w (320 + 8 * ra + 8 * rl + 8 * c) /\
  h.ob = B + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs) /\
  56 + 4 * c + 8 * p.code_len <= 8 * rl /\ 24 + p.io_cap <= 8 * rs /\ 16 + p.io_cap <= 8 * ro /\
  320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro + p.mem_size <= 8 * nw ==>
  layout B (B + 128w) (B + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro)) (B + n2w (320 + 8 * ra + 56 + 4 * c)) h dm p
Proof
  strip_tac >> rewrite_tac[layout_def, scratch_apart_def, ctrl_def] >> asm_rewrite_tac[] >>
  rewrite_tac[shl3n, GSYM WORD_ADD_ASSOC, word_add_n2w] >> rpt conj_tac >> lay_tac
QED

(* ---- Words from bytes ---- *)

Theorem mm8[local]:
  x MOD 18446744073709551616 MOD 8 = x MOD 8
Proof
  mp_tac (Q.SPECL [`2305843009213693952`, `8`] MOD_MULT_MOD) >> simp[]
QED

(* Little endian, the byte at an aligned a + j is bits 8j up. *)
Theorem bi_off[local]:
  aligned 3 (a : word64) /\ j < 8 ==> byte_index (a + n2w j) F = 8 * j
Proof
  rw[byteTheory.byte_index_def, aligned_w2n] >>
  `w2n (a + n2w j) = (w2n a + j) MOD 18446744073709551616` by simp[word_add_def, w2n_n2w] >>
  pop_assum SUBST1_TAC >> rewrite_tac[mm8] >>
  qspec_then `w2n a` strip_assume_tac (MATCH_MP DIVISION (DECIDE ``0n < 8``)) >>
  qabbrev_tac `q = w2n a DIV 8` >> `w2n a = 8 * q` by fs[] >> simp[] >> once_rewrite_tac[ADD_COMM] >> simp[MOD_TIMES]
QED

(* A word is its eight bytes, low first. *)
Theorem word_bytes:
  aligned 3 (a : word64) /\ (!j. j < 8 ==> get_byte (a + n2w j) w F = bs j) ==> w = load_le bs 0 8
Proof
  strip_tac >> rewrite_tac[EVAL ``load_le bs 0 8``] >>
  qpat_x_assum `!j. _` (fn th => rewrite_tac (map (fn j => GSYM (SIMP_RULE arith_ss [] (Q.SPEC j th)))
                                                [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`])) >>
  `!j. j < 8 ==> byte_index (a + n2w j) F = 8 * j` by (rpt strip_tac >> irule bi_off >> simp[]) >>
  pop_assum (fn th => rewrite_tac (byteTheory.get_byte_def ::
                                   map (fn j => SIMP_RULE arith_ss [] (Q.SPEC j th)) [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`])) >>
  simp[] >> BBLAST_TAC
QED

Theorem ba_in[local]:
  aligned 3 (w0 : word64) /\ j < 8 ==> byte_align (w0 + n2w j) = w0
Proof
  strip_tac >> `j < 18446744073709551616` by simp[] >> drule_all ba_off >> simp[] >> disch_then kall_tac >>
  `j DIV 8 = 0` by simp[LESS_DIV_EQ_ZERO] >> simp[]
QED

(* The word lds reads where a foreign call left eight bytes. *)
Theorem load_word:
  aligned 3 (w0 : word64) /\ (!j. j < 8 ==> mem_load_byte M dm F (w0 + n2w j) = SOME (bs j)) ==>
  w0 IN dm /\ M w0 = Word (load_le bs 0 8)
Proof
  strip_tac >> `!j. j < 8 ==> byte_align (w0 + n2w j) = w0` by (rpt strip_tac >> irule ba_in >> simp[]) >>
  `byte_align w0 = w0` by (qpat_assum `!j. _ ==> byte_align _ = _` (qspec_then `0` mp_tac) >> rewrite_tac[WORD_ADD_0] >> simp[]) >>
  qpat_assum `!j. _ ==> mem_load_byte _ _ _ _ = _` (qspec_then `0` mp_tac) >> rewrite_tac[WORD_ADD_0] >>
  simp[panSemTheory.mem_load_byte_def] >>
  Cases_on `M w0` >> simp[] >> strip_tac >> irule word_bytes >> qexists_tac `w0` >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!j. _ ==> mem_load_byte _ _ _ _ = _` (qspec_then `j` mp_tac) >> simp[panSemTheory.mem_load_byte_def]
QED

(* ---- What the host answers ---- *)

(* The host fills nm's buffer with bs, whatever was in it and whatever state it is in. *)
Definition fills_def:
  fills (orc : 'ffi oracle) nm bs <=> !f buf. LENGTH buf = LENGTH bs ==> ?f'. orc (ExtCall nm) f [] buf = Oracle_return f' bs
End

Theorem rb_some[local]:
  (!j. j < n ==> mem_load_byte M dm be ((q:word64) + n2w j) <> NONE) ==>
  ?buf. read_bytearray q n (mem_load_byte M dm be) = SOME buf /\ LENGTH buf = n
Proof
  strip_tac >> qexists_tac `GENLIST (\j. THE (mem_load_byte M dm be (q + n2w j))) n` >> simp[] >>
  irule read_bytearray_bytes >> rpt strip_tac >> res_tac >> Cases_on `mem_load_byte M dm be (q + n2w i)` >> fs[]
QED

(* A call that sends nothing and gets bs back: the buffer holds bs after it, and the oracle is as it was. *)
Theorem ext_fill:
  eval (t : (64, 'ffi) panSem$state) e1 = SOME (ValWord p) /\ eval t e2 = SOME (ValWord 0w) /\ eval t e3 = SOME (ValWord q) /\
  eval t e4 = SOME (ValWord (n2w (LENGTH bs))) /\ LENGTH bs < 18446744073709551616 /\
  (!j. j < LENGTH bs ==> mem_load_byte t.memory t.memaddrs t.be (q + n2w j) <> NONE) /\ fills t.ffi.oracle nm bs /\ nm <> «» ==>
  ?st'. st'.oracle = t.ffi.oracle /\
    evaluate (ExtCall nm e1 e2 e3 e4, t) = (NONE, t with <| memory := write_bytearray q bs t.memory t.memaddrs t.be; ffi := st' |>)
Proof
  strip_tac >> qpat_assum `!j. _` (strip_assume_tac o MATCH_MP rb_some) >>
  qpat_x_assum `fills _ _ _` (mp_tac o REWRITE_RULE [fills_def]) >> disch_then (qspecl_then [`t.ffi.ffi_state`, `buf`] mp_tac) >>
  simp[] >> strip_tac >>
  simp[evaluate_def, miscTheory.read_bytearray_def, ffiTheory.call_FFI_def] >>
  qexists_tac `t.ffi with <| ffi_state := f'; io_events := t.ffi.io_events ++ [IO_event (ExtCall nm) [] (ZIP (buf, bs))] |>` >> simp[]
QED

(* Word i of a buffer the host filled, as lds reads it. *)
Theorem fill_word:
  aligned 3 (a : word64) /\ LENGTH bs < 18446744073709551616 /\ 8 * i + 8 <= LENGTH bs /\
  (!j. j < LENGTH bs ==> mem_load_byte M dm F (a + n2w j) <> NONE) ==>
  a + n2w (8 * i) IN dm /\ write_bytearray a bs M dm F (a + n2w (8 * i)) = Word (n2w (le64 bs (8 * i)))
Proof
  strip_tac >> `8 * i < 18446744073709551616` by simp[] >>
  `aligned 3 (a + n2w (8 * i))` by (fs[aligned_w2n] >> simp[word_add_def, w2n_n2w] >>
     qspec_then `w2n a` strip_assume_tac (MATCH_MP DIVISION (DECIDE ``0n < 8``)) >> qabbrev_tac `q = w2n a DIV 8` >>
     `w2n a = 8 * q` by fs[] >> simp[mm8] >> simp[GSYM LEFT_ADD_DISTRIB] >> once_rewrite_tac[MULT_COMM] >> simp[MOD_EQ_0]) >>
  `!j. j < 8 ==> mem_load_byte (write_bytearray a bs M dm F) dm F (a + n2w (8 * i) + n2w j) = SOME ((\j. EL (8 * i + j) bs) j)` by
    (rpt strip_tac >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac std_ss [] >> irule write_bytearray_inside >> simp[]) >>
  drule_all load_word >>
  strip_tac >> simp[] >> irule le64_load >> simp[]
QED
