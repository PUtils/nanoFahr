(* main in nfrun.pnk: what it lays out in memory, and from there what it runs and reports. Every region is an offset from @base, which
   is aligned, and every address main uses is @base plus a number below 2 ** 64, so each fact about addresses is one about offsets. *)
Theory nfrunMain
Ancestors
  panSem panLang vmProg machine helpers calls nfrunProg file funs vmStep vmHost hostFuns nfrunFuns alignment vmLoop vmStepAll floatSpec
  panProps vmSys fastProg fastSpec fastLoop fastGo
Libs
  preamble blastLib intLib vmTacsLib vmLookupLib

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

(* Arithmetic over the hypotheses that are arithmetic, each x DIV 8 a fresh q with 8q <= x < 8q + 8, by Omega: the plain decision
   procedure is incomplete here, since a region ending short of a multiple of 8 is apart from the next only over the integers, and
   takes minutes over a dozen hypotheses. *)
fun num_rel t = if is_conj t then num_rel (fst (dest_conj t)) andalso num_rel (snd (dest_conj t)) else
                let val t = if is_neg t then dest_neg t else t
                in numSyntax.is_less t orelse numSyntax.is_leq t orelse numSyntax.is_greater t orelse numSyntax.is_geq t orelse
                   (is_eq t andalso type_of (lhs t) = numSyntax.num) end;
fun nonlinear x = numSyntax.is_mult x andalso
                  not (numSyntax.is_numeral (fst (numSyntax.dest_mult x)) orelse numSyntax.is_numeral (snd (numSyntax.dest_mult x)));
fun arith_tm t = num_rel t andalso
                 not (can (find_term (fn x => type_of x = ``:word64`` orelse is_forall x orelse is_exists x orelse nonlinear x)) t);
fun divs t = op_mk_set aconv (find_terms (fn x => can (match_term ``(x:num) DIV 8``) x) t);
fun adiv (g as (asl, w)) =
  let val ds = divs (list_mk_conj (w :: asl))
  in (map_every (fn d => assume_tac (SPEC (lhand d) div8f)) ds >>
      POP_ASSUM_LIST (fn ths => MAP_EVERY (mp_tac o CONV_RULE (DEPTH_CONV (CHANGED_CONV numLib.REDUCE_CONV))) (filter (arith_tm o concl) ths)) >>
      map_every (fn d => SPEC_TAC (d, genvar ``:num``)) ds >> intLib.ARITH_TAC) g end;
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
  320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro + p.mem_size <= 8 * nw /\ ~word_bit 2 p.modules ==>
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

(* ---- The calls main makes ---- *)

val lookup_parse = lookup_from nfrun_in_def nfrun_code_def "parse";
val lookup_grant = lookup_from nfrun_in_def nfrun_code_def "grant";
val lookup_report = lookup_from nfrun_in_def nfrun_code_def "report";
val lookup_vm_run = lookup_from core_in_def core_code_def "vm_run";

Theorem locals_same[local]:
  ((t : ('a, 'b) panSem$state) with <| locals := t.locals; clock := c |>) = (t with clock := c) /\
  ((t : ('a, 'b) panSem$state) with <| locals := t.locals; memory := m; clock := c |>) = (t with <| memory := m; clock := c |>) /\
  ((t : ('a, 'b) panSem$state) with <| locals := t.locals; clock := c; memory := m |>) = (t with <| memory := m; clock := c |>)
Proof
  simp[state_component_equality]
QED

Theorem call_parse:
  nfrun_in t.code /\ core_in t.code /\ t.clock <> 0 /\ 3 * LENGTH fb + 20 <= t.clock - 1 /\
  eval t e1 = SOME (ValWord f) /\ eval t e2 = SOME (ValWord (n2w (LENGTH fb))) /\ eval t e3 = SOME (ValWord l) /\
  LENGTH fb < 2 ** 56 /\ file_at t.memory t.memaddrs t.be f fb /\
  l + 8w IN t.memaddrs /\ l + 16w IN t.memaddrs /\ l + 24w IN t.memaddrs /\ l + 32w IN t.memaddrs /\ l + 40w IN t.memaddrs /\
  t.memory (l + 8w) = Word w1 /\ t.memory (l + 16w) = Word w2 /\ t.memory (l + 24w) = Word w3 /\ t.memory (l + 32w) = Word w4 /\
  t.memory (l + 40w) = Word w5 ==>
  ?ck. t.clock - 1 - (3 * LENGTH fb + 20) <= ck /\
    evaluate (DecCall rt One «parse» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (parse_code (parse (lims w1 w2 w3 w4 w5) fb))) (t with clock := ck)))
Proof
  strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («f», ValWord f) |+ («len», ValWord (n2w (LENGTH fb))) |+ («l», ValWord l)`]
    mp_tac (Q.GEN `t` (Q.INST [`fb` |-> `fb`] parse_correct)) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >>
  qexists_tac `ck` >> fs[dec_clock_def] >>
  simp[evaluate_def, OPT_MMAP_def, FUPDATE_LIST_THM, fix_clock_def, shape_of_def] >>
  drule_then (fn th => simp[th]) lookup_parse >> simp[dec_clock_def] >>
  `ck <= t.clock - 1` by (imp_res_tac evaluate_clock >> fs[]) >> simp[locals_same, shape_of_def]
QED

Theorem call_grant:
  nfrun_in t.code /\ core_in t.code /\ t.clock <> 0 /\ 2 * c <= t.clock - 1 /\
  eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord (n2w c)) /\ eval t e3 = SOME (ValWord al) /\
  eval t e4 = SOME (ValWord (n2w alen)) /\ eval t e5 = SOME (ValWord tb) /\
  c < 2 ** 60 /\ alen < 2 ** 64 /\
  (!j. j < 4 * c ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w j) = SOME (bs j)) /\
  (!j. j < alen ==> mem_load_byte t.memory t.memaddrs t.be (al + n2w j) = SOME (ab j)) /\
  (!k. k < c ==> tb + n2w (8 * k) IN t.memaddrs /\
                 (!j. j < 4 * c ==> byte_align (a + n2w j) <> tb + n2w (8 * k)) /\
                 (!j. j < alen ==> byte_align (al + n2w j) <> tb + n2w (8 * k))) ==>
  ?M'. (!k. k < c ==> M' (tb + n2w (8 * k)) = Word (capw bs k)) /\
       (!x. (!k. k < c ==> x <> tb + n2w (8 * k)) ==> M' x = t.memory x) /\
    evaluate (DecCall rt One «grant» [e1; e2; e3; e4; e5] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (if granted_upto bs ab alen c then 1w else 0w))
                       (t with <| clock := t.clock - 1 - 2 * c; memory := M' |>)))
Proof
  strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («a», ValWord a) |+ («c», ValWord (n2w c)) |+ («al», ValWord al) |+
                («alen», ValWord (n2w alen)) |+ («tb», ValWord tb)`] mp_tac
    (Q.GEN `t` (Q.INST [`bs` |-> `bs`, `ab` |-> `ab`] grant_correct)) >>
  impl_tac >- (simp[dec_clock_def] >> metis_tac[]) >> strip_tac >>
  qexists_tac `M'` >> fs[dec_clock_def] >>
  simp[evaluate_def, OPT_MMAP_def, FUPDATE_LIST_THM, fix_clock_def, shape_of_def] >>
  drule_then (fn th => simp[th]) lookup_grant >> simp[dec_clock_def, locals_same, shape_of_def]
QED

val eqs_tac = rpt AP_TERM_TAC >> simp[state_component_equality];
fun dc_tac lk = ONCE_REWRITE_TAC[evaluate_def] >> simp[OPT_MMAP_def, FUPDATE_LIST_THM] >>
   drule_then (fn th => simp[th]) lk >> simp[dec_clock_def, fix_clock_def, shape_of_def, empty_locals_def];

Theorem call_report:
  nfrun_in t.code /\ core_in t.code /\ t.clock <> 0 /\ 4 <= t.clock - 1 /\
  eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord kd) /\ eval t e3 = SOME (ValWord x) /\
  eval t e4 = SOME (ValWord y) /\ eval t e5 = SOME (ValWord pc) /\
  (!j. j < 32 ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w j) <> NONE) ==>
  evaluate (DecCall rt One «report» [e1; e2; e3; e4; e5] p1, (t : (64, 'ffi) panSem$state)) =
    case call_FFI t.ffi (ExtCall «done») (le8 kd ++ le8 x ++ le8 y ++ le8 pc) [] of
      FFI_return st' bs' =>
        (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
          (evaluate (p1, set_var rt (ValWord 0w)
             (t with <| clock := t.clock - 5; memory := report_mem t.memory t.memaddrs t.be a kd x y pc; ffi := st' |>)))
    | FFI_final out => (SOME (FinalFFI out),
         t with <| locals := FEMPTY; clock := t.clock - 5; memory := report_mem t.memory t.memaddrs t.be a kd x y pc |>)
Proof
  strip_tac >>
  qspecl_then [`dec_clock t with locals := FEMPTY |+ («a», ValWord a) |+ («kind», ValWord kd) |+ («x», ValWord x) |+
                («y», ValWord y) |+ («pc», ValWord pc)`] mp_tac (Q.GEN `t` report_correct) >>
  impl_tac >- simp[dec_clock_def] >>
  PURE_REWRITE_TAC[dec_clock_def] >> SIMP_TAC (srw_ss()) [] >>
  Cases_on `call_FFI t.ffi (ExtCall «done») (le8 kd ++ le8 x ++ le8 y ++ le8 pc) []` >>
  PURE_REWRITE_TAC[TypeBase.case_def_of ``:'a ffi_result``] >> BETA_TAC >> strip_tac >> dc_tac lookup_report >> TRY eqs_tac
QED

(* vm_run_implements_run, with x ticks left over for what follows. *)
Theorem vm_run_spare:
  rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\
  layout k r m c h t.memaddrs p /\ s.stat = Running /\ core_in t.code /\ float_in t.code /\ t.locals = FEMPTY |+ («k», ValWord k) /\
  host_ok t.ffi.oracle /\ (step_clock h p + 3) * (s.fuel + 1) + x <= t.clock ==>
  ?ck M'. x <= ck /\ evaluate (vm_run_body, t) =
      (SOME (Return (ValWord (stat_code (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat))),
       t with <|locals := FEMPTY; clock := ck; memory := M'; ffi := SND (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)|>) /\
    rep k r m c h M' t.memaddrs t.be p (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)) /\
    (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat <> Running
Proof
  strip_tac >>
  qspecl_then [`k`, `r`, `m`, `c`, `h`, `t with clock := t.clock - x`, `p`, `s`] mp_tac
    (Q.GENL [`k`, `r`, `m`, `c`, `h`, `t`, `p`, `s`] vm_run_implements_run) >>
  impl_tac >- (simp[] >> first_assum ACCEPT_TAC) >> simp[] >> strip_tac >>
  drule (INST_TYPE [alpha |-> ``:64``] panPropsTheory.evaluate_add_clock_eq) >> simp[] >>
  disch_then (qspec_then `x` mp_tac) >>
  `(t with clock := t.clock - x + x) = t` by simp[state_component_equality] >> simp[] >> strip_tac >>
  qexistsl_tac [`ck + x`, `M'`] >> simp[] >>
  `(t with clock := t.clock) = t` by simp[state_component_equality] >> fs[]
QED

Theorem call_vm_run:
  rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\
  core_in t.code /\ float_in t.code /\ eval t e1 = SOME (ValWord k) /\ t.clock <> 0 /\
  host_ok t.ffi.oracle /\ (step_clock h p + 3) * (s.fuel + 1) + x <= t.clock - 1 ==>
  ?ck M'. x <= ck /\ rep k r m c h M' t.memaddrs t.be p (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)) /\
    (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat <> Running /\
    evaluate (DecCall rt One «vm_run» [e1] p1, (t : (64, 'ffi) panSem$state)) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (stat_code (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat))
                       (t with <| clock := ck; memory := M'; ffi := SND (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi) |>)))
Proof
  strip_tac >>
  qspecl_then [`k`, `r`, `m`, `c`, `h`, `dec_clock t with locals := FEMPTY |+ («k», ValWord k)`, `p`, `s`, `x`] mp_tac
    (Q.GENL [`k`, `r`, `m`, `c`, `h`, `t`, `p`, `s`, `x`] (Q.INST [`fo` |-> `fo`] vm_run_spare)) >>
  impl_tac >- (simp[dec_clock_def] >> first_assum ACCEPT_TAC) >>
  PURE_REWRITE_TAC[dec_clock_def] >> SIMP_TAC (srw_ss()) [] >> strip_tac >>
  qexistsl_tac [`ck`, `M'`] >> simp[] >> dc_tac lookup_vm_run >>
  `ck <= t.clock - 1` by (imp_res_tac evaluate_clock >> fs[]) >> TRY eqs_tac
QED

(* ---- The register loop ---- *)

val is_while = fn th => (let val l = lhs (concl (SPEC_ALL th))
                          in can (find_term (fn t => is_const t andalso fst (dest_const t) = "While")) l end) handle _ => false;
val while_def = LIST_CONJ (filter is_while (CONJUNCTS evaluate_def));
fun loop_of def = find_term (fn t => (let val (f, _) = strip_comb t in is_const f andalso fst (dest_const f) = "While" end)
                                     handle _ => false) (rhs (concl def));
fun def_loop name def = new_definition (name ^ "_def", mk_eq (mk_var (name, type_of (loop_of def)), loop_of def));
val regs_loop_def = def_loop "regs_loop" main_body_def;
val loop_ss = [mem_stores_def, mem_store_def, flatten_def, bytes_in_word_def, flag,
               ev_core, eval_def, FLOOKUP_UPDATE, shape_of_def, asmTheory.word_cmp_def, wordLangTheory.word_op_def,
               wordLangTheory.word_sh_def, fix_clock_def, is_wf_shape_def, size_of_sh_with_ctxt_def, is_valid_value_def,
               lookup_kvar_def, set_kvar_def, set_var_def, res_var_def, empty_locals_def, pan_op_def, dec_clock_def];

(* The register words from n on, zeroed. *)
Definition zr_def:
  zr (a : word64) n (M : word64 -> 64 word_lab) x = if (?j. n <= j /\ j < 16 /\ x = a + n2w (8 * j)) then Word 0w else M x
End

Theorem zr_16[local]:
  zr a 16 M = M
Proof
  simp[FUN_EQ_THM, zr_def] >> rw[] >> fs[]
QED

Theorem zr_step[local]:
  n < 16 ==> zr a (n + 1) ((M : word64 -> 64 word_lab)⦇a + n2w (8 * n) ↦ Word 0w⦈) = zr a n M
Proof
  rw[FUN_EQ_THM, zr_def, combinTheory.APPLY_UPDATE_THM] >> Cases_on `x = a + n2w (8 * n)` >> simp[]
  >- (IF_CASES_TAC >> simp[] >> fs[] >> first_x_assum (qspec_then `n` mp_tac) >> simp[]) >>
  `!j. (n <= j /\ j < 16 /\ x = a + n2w (8 * j)) <=> (n + 1 <= j /\ j < 16 /\ x = a + n2w (8 * j))` by
    (rw[EQ_IMP_THM] >> Cases_on `j = n` >> fs[]) >> simp[]
QED

Theorem shl3[local]:
  (n2w p << 3) = (n2w (8 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

(* The loop zeroing the registers: sixteen ticks, and the words from r on are 0. *)
Theorem regs_loop_correct:
  !d (s : (64, 'ffi) panSem$state) n. n + d = 16 /\ d <= s.clock /\ FLOOKUP s.locals «i» = SOME (ValWord (n2w n)) /\
   (!j. j < 16 ==> s.base_addr + 128w + n2w (8 * j) IN s.memaddrs) ==>
   evaluate (regs_loop, s) =
     (NONE, s with <| locals := s.locals |+ («i», ValWord 16w); clock := s.clock - d; memory := zr (s.base_addr + 128w) n s.memory |>)
Proof
  Induct
  >- (rpt strip_tac >> gvs[] >> simp[regs_loop_def] >> simp[Once while_def] >> simp loop_ss >> simp[zr_16] >>
      simp[state_component_equality] >> irule (GSYM FUPDATE_ELIM) >> fs[FLOOKUP_DEF]) >>
  rpt strip_tac >> `n < 16 /\ s.clock <> 0` by fs[ADD1] >> `(n2w n : word64) <+ 16w` by fs[WORD_LO] >>
  `s.base_addr + n2w (8 * n) + 128w IN s.memaddrs` by
     (`s.base_addr + n2w (8 * n) + 128w = s.base_addr + 128w + n2w (8 * n)` by metis_tac[WORD_ADD_ASSOC, WORD_ADD_COMM] >>
      pop_assum SUBST1_TAC >> first_x_assum irule >> simp[]) >>
  simp[regs_loop_def] >> simp[Once while_def] >> simp (shl3 :: loop_ss) >>
  qmatch_goalsub_abbrev_tac `adr IN s.memaddrs` >>
  `adr = s.base_addr + 128w + n2w (8 * n)` by (qunabbrev_tac `adr` >> metis_tac[WORD_ADD_ASSOC, WORD_ADD_COMM]) >>
  `adr IN s.memaddrs` by (pop_assum SUBST1_TAC >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `adr = _` (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]) >>
  simp[] >> rewrite_tac[GSYM regs_loop_def] >>
  simp[shape_of_def, word_add_n2w] >>
  qmatch_goalsub_abbrev_tac `evaluate (regs_loop, s1)` >>
  first_x_assum (qspecl_then [`s1`, `n + 1`] mp_tac) >> impl_tac
  >- (simp[Abbr`s1`, FLOOKUP_UPDATE] >> rpt strip_tac >> qmatch_goalsub_abbrev_tac `adr2 IN _` >>
      `adr2 = s.base_addr + 128w + n2w (8 * j)` by (qunabbrev_tac `adr2` >> metis_tac[WORD_ADD_ASSOC, WORD_ADD_COMM]) >>
      pop_assum SUBST1_TAC >> qpat_assum `!j. j < 16 ==> _ IN _` irule >> simp[]) >>
  simp[Abbr`s1`] >> strip_tac >> simp[state_component_equality, FUPDATE_EQ] >>
  qpat_x_assum `Abbrev (adr = s.base_addr + 128w + _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  simp[zr_step]
QED

(* ---- What runs the program ---- *)

(* main leaves the run to two functions, vm_prep(k, pt) and vm_fast(k, pt). All it needs of them, for the program p from the state s:
   vm_prep returns 0, keeping the state, and may leave at pt something for vm_fast, which prepd describes; vm_fast then returns the
   status the machine's run ends with, its memory and its FFI state those of that run. rc is what vm_fast spends for each unit of fuel
   beyond vm_step's own ticks. fast.pnk's pair is one such (fast_runner), translated code another (hol/tr/pan). *)
Definition runner_ok_def:
  runner_ok (:'ffi) prepd rc code p s <=>
    (!k r m c h pt (t : (64, 'ffi) panSem$state) x e1 e2 rt p1.
       t.code = code /\ rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
       tbl_ok k r m c h pt t.memaddrs p /\ eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord pt) /\ t.clock <> 0 /\
       3 * p.code_len + x <= t.clock - 1 ==>
       ?ck M'. x <= ck /\ prepd pt p M' /\ rep k r m c h M' t.memaddrs t.be p s /\
         evaluate (DecCall rt One «vm_prep» [e1; e2] p1, t) =
         (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
           (evaluate (p1, set_var rt (ValWord 0w) (t with <| clock := ck; memory := M' |>)))) /\
    (!k r m c h pt (t : (64, 'ffi) panSem$state) x e1 e2 rt p1.
       t.code = code /\ rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ prepd pt p t.memory /\
       tbl_ok k r m c h pt t.memaddrs p /\ s.stat = Running /\ eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord pt) /\
       t.clock <> 0 /\ host_ok t.ffi.oracle /\ (step_clock h p + rc) * (s.fuel + 1) + x <= t.clock - 1 ==>
       ?ck M'. x <= ck /\ rep k r m c h M' t.memaddrs t.be p (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)) /\
         (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat <> Running /\
         evaluate (DecCall rt One «vm_fast» [e1; e2] p1, t) =
         (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
           (evaluate (p1, set_var rt (ValWord (stat_code (FST (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi)).stat))
                            (t with <| clock := ck; memory := M'; ffi := SND (run ieee_ops ffi_hosts (SUC s.fuel) p s t.ffi) |>))))
End

Theorem fast_runner:
  core_in code /\ float_in code /\ fast_in code ==> runner_ok (:'ffi) tbl 12 code p s
Proof
  strip_tac >> simp_tac std_ss [runner_ok_def] >> conj_tac >> rpt strip_tac
  >- (qspecl_then [`k`, `r`, `m`, `c`, `h`, `pt`, `t`, `p`, `s`, `x`, `e1`, `e2`, `rt`, `p1`] mp_tac
        (Q.GENL [`k`, `r`, `m`, `c`, `h`, `pt`, `t`, `p`, `s`, `x`, `e1`, `e2`, `rt`, `p1`] call_vm_prep) >>
      impl_tac >- (asm_rewrite_tac[] >> gvs[]) >> strip_tac >> qexistsl_tac [`ck`, `M'`] >> asm_rewrite_tac[]) >>
  qspecl_then [`k`, `r`, `m`, `c`, `h`, `pt`, `t`, `p`, `s`, `x`, `e1`, `e2`, `rt`, `p1`] mp_tac
    (Q.GENL [`k`, `r`, `m`, `c`, `h`, `pt`, `t`, `p`, `s`, `x`, `e1`, `e2`, `rt`, `p1`] call_vm_fast) >>
  impl_tac >- (asm_rewrite_tac[] >> gvs[]) >> strip_tac >> qexistsl_tac [`ck`, `M'`] >> asm_rewrite_tac[]
QED

(* The two calls, in the form the proofs below use. *)
val call_prep = runner_ok_def |> SPEC_ALL |> EQ_IMP_RULE |> fst |> UNDISCH |> CONJUNCT1 |> SPEC_ALL |> DISCH_ALL;
val call_fast = runner_ok_def |> SPEC_ALL |> EQ_IMP_RULE |> fst |> UNDISCH |> CONJUNCT2 |> SPEC_ALL |> DISCH_ALL;
Theorem call_prep[local] = REWRITE_RULE [AND_IMP_INTRO] call_prep;
Theorem call_fast[local] = REWRITE_RULE [AND_IMP_INTRO] call_fast;

(* ---- From the register loop to @done ---- *)

(* What @done is given, and what main ends with: 0 when the host returns, else the host's final outcome. *)
Definition done_call_def:
  done_call (ffi : 'ffi ffi_state) (kd, x, y, pc) = call_FFI ffi (ExtCall «done») (le8 kd ++ le8 x ++ le8 y ++ le8 pc) []
End

Definition outcome_def:
  outcome (ffi : 'ffi ffi_state) (FFI_return st' bs) = (SOME (Return (ValWord 0w)) : 64 result option, st') /\
  outcome ffi (FFI_final out) = (SOME (FinalFFI out), ffi)
End

Definition halt_val_def:
  halt_val st = case st of Halted v => v | _ => 0w
End

(* The four @done words for a program that ran. *)
Definition run_out_def:
  run_out (s : machine$state) = (0w : word64, stat_code s.stat, halt_val s.stat, (n2w s.pc : word64))
End

(* The words from k + 32 on, which report writes after vm_run, are among those rep keeps. *)
Theorem ctrl32_readable:
  aligned 3 k /\ rep k r m c h M dm be p s /\ layout k r m c h dm p ==>
  !j. j < 32 ==> mem_load_byte M dm be (k + 32w + n2w j) <> NONE
Proof
  rpt strip_tac >> `k + 32w + n2w j = k + n2w (32 + j)` by rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  pop_assum SUBST_ALL_TAC >> qpat_x_assum `mem_load_byte _ _ _ _ = _` mp_tac >>
  simp[mem_load_byte_def, ba_off] >>
  `(32 + j) DIV 8 = 4 \/ (32 + j) DIV 8 = 5 \/ (32 + j) DIV 8 = 6 \/ (32 + j) DIV 8 = 7` by
    (`(32 + j) DIV 8 < 8 /\ 4 <= (32 + j) DIV 8` by simp[DIV_LT_X, X_LE_DIV] >> decide_tac) >>
  fs[rep_def, layout_def, ctrl_def]
QED

fun sub_from name = let val nm = Term [QUOTE ("«" ^ name ^ "»")] in
  find_term (fn t => (let val (f, args) = strip_comb t
       in fst (dest_const f) = "Dec" andalso aconv (hd args) nm end) handle _ => false) (rhs (concl main_body_def)) end;
fun def_sub name dname = let val tm = sub_from name
  in new_definition (dname ^ "_def", mk_eq (mk_var (dname, type_of tm), tm)) end;
val main_go_def = def_sub "i" "main_go";

val regs0 = REWRITE_RULE [ADD_CLAUSES] (Q.INST [`n` |-> `0`] (SPEC_ALL (Q.SPEC `16` regs_loop_correct)));
val fin_tac = simp[done_call_def, run_out_def, halt_val_def, stat_code_def] >>
   qmatch_goalsub_abbrev_tac `call_FFI r _ bytes []` >> Cases_on `call_FFI r (ExtCall «done») bytes []` >> simp[outcome_def];

(* From the register loop: memory that, once the registers are zeroed, represents st, with room at pt for the table, runs st by
   vm_prep and vm_fast and hands @done what it ends as. *)
Theorem go_correct:
  FLOOKUP (s : (64, 'ffi) panSem$state).locals «k» = SOME (ValWord s.base_addr) /\ FLOOKUP s.locals «pt» = SOME (ValWord pt) /\
  aligned 3 s.base_addr /\
  rep s.base_addr (s.base_addr + 128w) m c h (zr (s.base_addr + 128w) 0 s.memory) s.memaddrs s.be p st /\
  layout s.base_addr (s.base_addr + 128w) m c h s.memaddrs p /\ tbl_ok s.base_addr (s.base_addr + 128w) m c h pt s.memaddrs p /\
  st.stat = Running /\ core_in s.code /\ runner_ok (:'ffi) prepd rc s.code p st /\ nfrun_in s.code /\ host_ok s.ffi.oracle /\
  (step_clock h p + rc) * (st.fuel + 1) + 3 * p.code_len + 40 <= s.clock ==>
  ?s'. evaluate (main_go, s) =
         (FST (outcome (SND (run ieee_ops ffi_hosts (SUC st.fuel) p st s.ffi))
                (done_call (SND (run ieee_ops ffi_hosts (SUC st.fuel) p st s.ffi)) (run_out (FST (run ieee_ops ffi_hosts (SUC st.fuel) p st s.ffi))))),
          s') /\
       s'.ffi = SND (outcome (SND (run ieee_ops ffi_hosts (SUC st.fuel) p st s.ffi))
                (done_call (SND (run ieee_ops ffi_hosts (SUC st.fuel) p st s.ffi)) (run_out (FST (run ieee_ops ffi_hosts (SUC st.fuel) p st s.ffi)))))
Proof
  strip_tac >> rewrite_tac[main_go_def, GSYM regs_loop_def] >> simp run_ss >>
  `!j. j < 16 ==> s.base_addr + 128w + n2w (8 * j) IN s.memaddrs` by (fs[layout_def, shl3]) >>
  (* metis_tac here took the whole context and an hour *)
  `!j. j < 16 ==> n2w (8 * j) + s.base_addr + 128w IN s.memaddrs` by (rpt strip_tac >>
    `n2w (8 * j) + s.base_addr + 128w = s.base_addr + 128w + n2w (8 * j)` by simp[] >> pop_assum SUBST1_TAC >>
    qpat_x_assum `!j. j < 16 ==> s.base_addr + 128w + n2w (8 * j) IN s.memaddrs` irule >> simp[]) >>
  DEP_REWRITE_TAC [regs0] >> conj_tac >- simp[FLOOKUP_UPDATE] >> simp[] >>
  (* vm_prep *)
  qmatch_goalsub_abbrev_tac `evaluate (DecCall «z» One «vm_prep» [Var Local «k»; Var Local «pt»] rest0, s2)` >>
  qspecl_then [`s.base_addr`, `s.base_addr + 128w`, `m`, `c`, `h`, `pt`, `s2`, `p`, `st`,
               `(step_clock h p + rc) * (st.fuel + 1) + 11`, `Var Local «k»`, `Var Local «pt»`, `«z»`, `rest0`,
               `s.code`]
    mp_tac (Q.GENL [`k`, `r`, `m`, `c`, `h`, `pt`, `t`, `p`, `s`, `x`, `e1`, `e2`, `rt`, `p1`, `code`] call_prep) >>
  impl_tac >- (simp[Abbr`s2`, FLOOKUP_UPDATE, eval_def] >> fs[]) >>
  disch_then (qx_choosel_then [`ck1`, `M1`] strip_assume_tac) >>
  qpat_x_assum `evaluate (DecCall _ _ «vm_prep» _ _, _) = _` (fn th => rewrite_tac[th]) >>
  qunabbrev_tac `rest0` >> simp (Abbr`s2` :: run_ss) >>
  (* vm_fast *)
  qmatch_goalsub_abbrev_tac `evaluate (DecCall «s» One «vm_fast» [Var Local «k»; Var Local «pt»] rest, s3)` >>
  qspecl_then [`s.base_addr`, `s.base_addr + 128w`, `m`, `c`, `h`, `pt`, `s3`, `p`, `st`, `10`, `Var Local «k»`, `Var Local «pt»`,
               `«s»`, `rest`, `s.code`]
    mp_tac (Q.GENL [`k`, `r`, `m`, `c`, `h`, `pt`, `t`, `p`, `s`, `x`, `e1`, `e2`, `rt`, `p1`, `code`] call_fast) >>
  impl_tac >- (simp[Abbr`s3`, FLOOKUP_UPDATE, eval_def] >> fs[]) >>
  simp[Abbr`s3`] >> strip_tac >> simp[] >>
  Cases_on `run ieee_ops ffi_hosts (SUC st.fuel) p st s.ffi` >> fs[] >>
  `EVERY (\a. a IN s.memaddrs) (ctrl s.base_addr)` by fs[layout_def] >> fs[ctrl_def] >>
  qpat_assum `rep _ _ _ _ _ M' _ _ _ _` (strip_assume_tac o REWRITE_RULE [rep_def]) >>
  simp[Abbr`rest`] >> simp (mem_load_def :: run_ss) >>
  `!v. q.stat = Halted v ==> M' (s.base_addr + 24w) = Word v` by fs[] >>
  `!j. j < 32 ==> mem_load_byte M' s.memaddrs s.be (s.base_addr + 32w + n2w j) <> NONE` by
    (qpat_x_assum `rep _ _ _ _ _ M' _ _ _ _` (fn th => assume_tac th >>
       mp_tac (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] ctrl32_readable)
                 (ASSUME ``aligned 3 (s:(64,'ffi) panSem$state).base_addr``) |> C MATCH_MP th)) >>
     impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  Cases_on `q.stat` >> fs[stat_code_def] >> TRY (rename1 `Trapped tr` >> Cases_on `tr`) >> fs[stat_code_def] >>
  simp (mem_load_def :: run_ss) >> call_tac [call_report] [] >> fin_tac >> simp run_ss
QED

(* ---- The loaded program, from the file's words ---- *)

Theorem parse_fields:
  parse l f = Accepted i ==>
  56 <= LENGTH f /\ le64 f 8 = i.i_code_len /\ le64 f 16 = i.i_mem_size /\ le64 f 24 = i.i_io_cap /\ le64 f 32 = i.i_cap_count /\
  le64 f 40 = i.i_data_len /\ i.i_modules = n2w (le64 f 48)
Proof
  simp[parse_def, header_bytes_def] >> rw[] >> simp[]
QED

Theorem every_caps_from[local]:
  !n k. EVERY P (caps_from f k n) <=> !j. j < n ==> P (cap_at f (k + j))
Proof
  Induct >> rw[caps_from_def, EQ_IMP_THM]
  >- (Cases_on `j` >> fs[] >> first_x_assum (qspec_then `n'` mp_tac) >> simp[ADD1])
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp[])
  >> first_x_assum (qspec_then `j + 1` mp_tac) >> simp[ADD1]
QED

Theorem mem_caps_from[local]:
  !n k. MEM x (caps_from f k n) <=> ?j. j < n /\ x = cap_at f (k + j)
Proof
  Induct >> rw[caps_from_def, EQ_IMP_THM]
  >- (qexists_tac `0` >> simp[])
  >- (qexists_tac `j + 1` >> simp[])
  >> Cases_on `j` >> fs[] >> disj2_tac >> qexists_tac `n'` >> simp[ADD1]
QED

Theorem cap_at_lt[local]:
  cap_at f k < 4294967296
Proof
  rw[cap_at_def] >> metis_tac[le32_lt]
QED

(* grant's answer is grant_ok, and its table holds what the file requested. *)
Theorem granted_ok:
  56 + 4 * c <= LENGTH fb /\ c = i.i_cap_count ==>
  (granted_upto (\j. EL (56 + j) fb) (\j. EL j allow) (LENGTH allow) c <=> grant_ok allow fb i)
Proof
  strip_tac >>
  `!k. k < i.i_cap_count ==> capw (\j. EL (56 + j) fb) k = n2w (cap_at fb k)` by (rpt strip_tac >> irule capw_file >> decide_tac) >>
  qabbrev_tac `bs = \j. EL (56 + j) fb` >>
  rw[granted_upto_def, grant_ok_def, every_caps_from, allowed_def, byte_at_def] >>
  `!k. cap_at fb k < 18446744073709551616` by (rw[] >> `cap_at fb k < 4294967296` by simp[cap_at_lt] >> decide_tac) >>
  rw[EQ_IMP_THM] >> res_tac >> fs[] >> rfs[] >> metis_tac[]
QED

Theorem requested_table:
  56 + 4 * i.i_cap_count <= LENGTH fb /\ cap < 4294967296 ==>
  (requested fb i cap <=> MEM (n2w cap) (GENLIST (capw (\j. EL (56 + j) fb)) i.i_cap_count))
Proof
  strip_tac >>
  `!k. k < i.i_cap_count ==> capw (\j. EL (56 + j) fb) k = n2w (cap_at fb k)` by (rpt strip_tac >> irule capw_file >> decide_tac) >>
  qabbrev_tac `bs = \j. EL (56 + j) fb` >>
  rw[requested_def, mem_caps_from, MEM_GENLIST] >>
  `!k. cap_at fb k < 18446744073709551616` by (rw[] >> `cap_at fb k < 4294967296` by simp[cap_at_lt] >> decide_tac) >>
  `cap < 18446744073709551616` by decide_tac >> rw[EQ_IMP_THM] >> res_tac >> fs[LESS_MOD]
  >- (qexists_tac `j` >> fs[]) >>
  `cap_at fb m < 18446744073709551616` by simp[] >> qexists_tac `m` >>
  qpat_x_assum `_ MOD _ = _ MOD _` mp_tac >> ASM_REWRITE_TAC[] >> simp[LESS_MOD]
QED

(* A size rounded up to whole words, as main computes it. *)
Theorem round_w:
  x + k < 18446744073709551616 ==> ((n2w x + n2w k : word64) >>> 3) << 3 = n2w (8 * ((x + k) DIV 8))
Proof
  strip_tac >> rewrite_tac[word_add_n2w, WORD_MUL_LSL, word_mul_n2w] >>
  `(n2w (x + k) : word64) >>> 3 = n2w ((x + k) DIV 8)` by
    (once_rewrite_tac[GSYM w2n_11] >> rewrite_tac[w2n_lsr, w2n_n2w] >> `(x + k) DIV 8 < 18446744073709551616` by simp[DIV_LT_X] >>
     fs[]) >>
  simp[word_mul_n2w]
QED

(* What the layout lemma does not say, for loading: the capability table is addressable and apart from the file and allow bytes, which
   grant reads, and the file's bytes are apart from the VM's memory, which copy and zero write. *)
Theorem load_regions:
  aligned 3 (B : word64) /\ (!y. y < 8 * nw /\ y MOD 8 = 0 ==> B + n2w y IN dm) /\ 8 * nw < 18446744073709551616 /\
  alen <= 8 * ra /\ L <= 8 * rl /\ 320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro + m <= 8 * nw ==>
  (!k. k < c ==> B + n2w (320 + 8 * ra + 8 * rl + 8 * k) IN dm) /\
  (!k j. k < c /\ j < L ==> byte_align (B + n2w (320 + 8 * ra + j)) <> B + n2w (320 + 8 * ra + 8 * rl + 8 * k)) /\
  (!k j. k < c /\ j < alen ==> byte_align (B + n2w (320 + j)) <> B + n2w (320 + 8 * ra + 8 * rl + 8 * k)) /\
  (!j j'. j < L /\ j' < m ==> B + n2w (320 + 8 * ra + j) <> B + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro + j'))
Proof
  strip_tac >> rpt conj_tac >> lay_tac
QED

(* Every word the VM reads is @base plus an offset below the end of the VM's memory, rounded up to whole words. *)
Theorem rd_below:
  aligned 3 (B : word64) /\ 8 * nw < 18446744073709551616 /\
  LENGTH h.caps = c /\ h.tb = B + n2w (320 + 8 * ra + 8 * rl) /\ h.sb = B + n2w (320 + 8 * ra + 8 * rl + 8 * c) /\
  h.ob = B + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs) /\
  56 + 4 * c + 8 * p.code_len <= 8 * rl /\ 24 + p.io_cap <= 8 * rs /\ 16 + p.io_cap <= 8 * ro /\ p.mem_size <= 8 * rm /\
  320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro + 8 * rm + 16 * p.code_len <= 8 * nw /\
  rd B (B + 128w) (B + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro)) (B + n2w (320 + 8 * ra + 56 + 4 * c)) h p a ==>
  ?y. y < 320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro + 8 * rm /\ a = B + n2w y
Proof
  strip_tac >> qpat_x_assum `rd _ _ _ _ _ _ _` mp_tac >> rewrite_tac[rd_def] >> strip_tac
  >- (qpat_x_assum `MEM _ _` mp_tac >> rewrite_tac[ctrl_def, listTheory.MEM] >> rpt strip_tac >> asm_rewrite_tac[] >>
      TRY (qexists_tac `0` >> simp[] >> NO_TAC) >> irule_at (Pos last) EQ_REFL >> simp[]) >>
  TRY (first_x_assum (CHOOSE_THEN strip_assume_tac)) >>
  qpat_x_assum `a = _` SUBST1_TAC >> asm_rewrite_tac[] >>
  rewrite_tac[shl3n, GSYM WORD_ADD_ASSOC, word_add_n2w] >> TRY ba_tac >> irule_at (Pos last) EQ_REFL >> adiv
QED

Theorem mul8_mod[local]:
  (8 * x) MOD 8 = 0n
Proof
  metis_tac[MOD_EQ_0, MULT_COMM, DECIDE ``0 < 8n``]
QED

Theorem n2w_inj[local]:
  a < 18446744073709551616 /\ b < 18446744073709551616 ==> ((n2w a : word64) = n2w b <=> a = b)
Proof
  simp[n2w_11]
QED

(* Arithmetic over only the facts named: over every hypothesis the decision procedure takes minutes. *)
fun tb_ar qs = map_every (fn q => qpat_assum q mp_tac) qs >> rpt (WEAKEN_TAC (K true)) >> DECIDE_TAC;
val tb_T = ``320 + 8 * (ra:num) + 8 * rl + 8 * c + 8 * rs + 8 * ro + 8 * rm``;
val tb_A0 = ``^tb_T + 16 * i``;
val tb_A8 = ``^tb_T + (16 * i + 8)``;
val tb_hyps = [`i < p.code_len`, `_ + 16 * p.code_len <= 8 * nw`];
fun tb_in a q = qpat_assum `!y. _ ==> B + n2w y IN dm` irule >> conj_tac >- tb_ar tb_hyps >>
   `^a = 8 * (40 + ra + rl + c + rs + ro + rm + 2 * i + ^q)` by (rpt (WEAKEN_TAC (K true)) >> DECIDE_TAC) >>
   pop_assum SUBST1_TAC >> rewrite_tac[mul8_mod];
fun tb_nrd a = strip_tac >>
   mp_tac (INST [``a:word64`` |-> ``B + n2w ^a : word64``] rd_below) >>
   impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
   qpat_x_assum `B + _ = B + _` mp_tac >> rewrite_tac[WORD_EQ_ADD_LCANCEL] >>
   `^a < 18446744073709551616` by tb_ar (tb_hyps @ [`8 * nw < _`]) >>
   `y < 18446744073709551616` by tb_ar [`y < _ + 8 * rm`, `_ + 16 * p.code_len <= 8 * nw`, `8 * nw < _`] >>
   asm_simp_tac std_ss [n2w_inj] >> tb_ar [`y < _ + 8 * rm`];

(* The table vm_prep writes, after the VM's memory rounded up to whole words: addressable, and apart from every word the VM reads. *)
Theorem tbl_regions:
  aligned 3 (B : word64) /\ (!y. y < 8 * nw /\ y MOD 8 = 0 ==> B + n2w y IN dm) /\ 8 * nw < 18446744073709551616 /\
  LENGTH h.caps = c /\ h.tb = B + n2w (320 + 8 * ra + 8 * rl) /\ h.sb = B + n2w (320 + 8 * ra + 8 * rl + 8 * c) /\
  h.ob = B + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs) /\
  56 + 4 * c + 8 * p.code_len <= 8 * rl /\ 24 + p.io_cap <= 8 * rs /\ 16 + p.io_cap <= 8 * ro /\ p.mem_size <= 8 * rm /\
  320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro + 8 * rm + 16 * p.code_len <= 8 * nw ==>
  tbl_ok B (B + 128w) (B + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro)) (B + n2w (320 + 8 * ra + 56 + 4 * c)) h
    (B + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro + 8 * rm)) dm p
Proof
  strip_tac >> rewrite_tac[tbl_ok_def] >> conj_tac
  >- (CONV_TAC (DEPTH_CONV (CHANGED_CONV numLib.REDUCE_CONV)) >> tb_ar [`_ + 16 * p.code_len <= 8 * nw`, `8 * nw < _`]) >>
  qx_gen_tac `i` >> strip_tac >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  rpt conj_tac >| [tb_in tb_A0 ``0n``, tb_in tb_A8 ``1n``, tb_nrd tb_A0, tb_nrd tb_A8]
QED

(* ---- From the file's header words to the register loop ---- *)

Definition main_end_def:
  main_end (out, (ffi : 'ffi ffi_state)) = outcome ffi (done_call ffi out)
End

(* What main hands @done for an accepted file, and the FFI state it is called in. *)
Definition load_out_def:
  load_out fo fuel allow fb i (ffi : 'ffi ffi_state) =
    if grant_ok allow fb i then
      (run_out (FST (run fo ffi_hosts (SUC fuel) (loaded_prog fb i) (loaded_state fb i fuel) ffi)),
       SND (run fo ffi_hosts (SUC fuel) (loaded_prog fb i) (loaded_state fb i fuel) ffi))
    else ((1w, 8w, 0w, 0w), ffi)
End

fun sub_call name = let val nm = Term [QUOTE ("«" ^ name ^ "»")] in
  find_term (fn t => (let val (f, args) = strip_comb t
       in fst (dest_const f) = "DecCall" andalso aconv (hd args) nm end) handle _ => false) (rhs (concl main_body_def)) end;
val main_load_tm = sub_call "n";
val main_load_def = new_definition ("main_load_def", mk_eq (mk_var ("main_load", type_of main_load_tm), main_load_tm));

(* ---- What main leaves in memory before vm_run ---- *)

(* A byte stays readable when its word is left alone or given a word. *)
Theorem rd_keep:
  (!x. M' x = M x \/ ?w. M' x = Word w) /\ mem_load_byte M dm be u <> NONE ==> mem_load_byte M' dm be u <> NONE
Proof
  rw[mem_load_byte_def] >> first_x_assum (qspec_then `byte_align u` strip_assume_tac) >> gvs[] >>
  Cases_on `M (byte_align u)` >> gvs[] >> rw[] >> fs[]
QED

Theorem mlb_word[local]:
  M' (byte_align u) = M (byte_align u) ==> mem_load_byte M' dm be u = mem_load_byte M dm be u
Proof
  rw[mem_load_byte_def]
QED

Theorem zr_low[local]:
  x < 128 ==> zr (B + 128w) 0 M (B + n2w x) = M (B + n2w x) /\ zr (B + 128w) 0 M B = M B
Proof
  rw[zr_def] >> rpt strip_tac >> CCONTR_TAC >> fs[] >>
  qpat_x_assum `_ = _` mp_tac >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w, WORD_EQ_ADD_LCANCEL, addr_ne2, n2w_11] >>
  simp[]
QED

Theorem zr_words[local]:
  !x. zr r n M x = M x \/ ?w. zr r n M x = Word w
Proof
  rw[zr_def]
QED

Theorem upd_words[local]:
  (!x. (M⦇a ↦ Word v⦈) x = M x \/ ?w. (M⦇a ↦ Word v⦈) x = Word w)
Proof
  rw[combinTheory.APPLY_UPDATE_THM]
QED

Theorem rd_upd[local]:
  mem_load_byte M dm be u <> NONE ==> mem_load_byte (M⦇a ↦ Word v⦈) dm be u <> NONE
Proof
  strip_tac >> irule rd_keep >> qexists_tac `M` >> simp[upd_words]
QED

Theorem rd_zr[local]:
  mem_load_byte M dm be u <> NONE ==> mem_load_byte (zr r n M) dm be u <> NONE
Proof
  strip_tac >> irule rd_keep >> qexists_tac `M` >> simp[zr_words]
QED

val dw64 = EVAL ``dimword (:64)``;
val red_tac = CONV_TAC (DEPTH_CONV (CHANGED_CONV numLib.REDUCE_CONV)) >> adiv;
val unab = map_every (fn v => TRY (qunabbrev_tac v)) [`CODE`, `ZD`, `MM`, `OB`, `SB`, `TB`];
val anorm = unab >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss [];
val ctl_tac = simp[Abbr`M7`, zr_low, combinTheory.APPLY_UPDATE_THM];
val mod_tac3 = drule parse_fields >> strip_tac >> simp[Abbr`M7`, zr_low, combinTheory.APPLY_UPDATE_THM];
val reg_tac = rpt strip_tac >> simp[zr_def] >> IF_CASES_TAC >> simp[] >> fs[] >> first_x_assum (qspec_then `i'` mp_tac) >> simp[];
val req_tac = rpt strip_tac >> qspecl_then [`fb`, `i`, `cap`] mp_tac (Q.GENL [`fb`, `i`, `cap`] requested_table) >>
   impl_tac >- (simp[] >> adiv) >> simp[];
val rd4_tac = gen_tac >> strip_tac >> rewrite_tac[bytes_st_readable] >> unab >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
   qpat_assum `!y. y < 8 * nw ==> mem_load_byte M4 dm F (B + n2w y) <> NONE` irule >> adiv;
val rd4b_tac = gen_tac >> strip_tac >> unab >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
   qpat_assum `!y. y < 8 * nw ==> mem_load_byte M4 dm F (B + n2w y) <> NONE` irule >> adiv;
fun ne_tac jt jt' = gen_tac >> strip_tac >> qpat_assum `!j j'. j < LENGTH fb /\ j' < m ==> _` (qspecl_then [jt, jt'] mp_tac) >>
   impl_tac >- adiv >> anorm;
val apart_tac = gen_tac >> strip_tac >> unab >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> strip_tac >>
   qpat_x_assum `_ = _` mp_tac >> rewrite_tac[WORD_EQ_ADD_LCANCEL, n2w_11, dw64] >> mod_tac >> adiv;
val rd7_tac = `!y. y < 8 * nw ==> mem_load_byte (zr (B + 128w) 0 M7) dm F (B + n2w y) <> NONE` by
   (qunabbrev_tac `M7` >> gen_tac >> strip_tac >> irule rd_zr >> rpt (irule rd_upd) >> rewrite_tac[bytes_st_readable] >>
    qpat_assum `!y. y < 8 * nw ==> mem_load_byte M4 dm F (B + n2w y) <> NONE` irule >> first_assum ACCEPT_TAC);
fun sbob_tac v = rd7_tac >> gen_tac >> strip_tac >> qunabbrev_tac v >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
   qpat_assum `!y. y < 8 * nw ==> mem_load_byte (zr (B + 128w) 0 M7) dm F (B + n2w y) <> NONE` irule >> adiv;
fun peel_tac q = irule EQ_TRANS >>
   qexists_tac (QUOTE "mem_load_byte (bytes_st (bytes_st M4 dm F MM cb d) dm F ZD (K 0w) (m - d)) dm F " :: q) >>
   conj_tac >- (irule mlb_word >> simp[Abbr`M7`, zr_def, combinTheory.APPLY_UPDATE_THM] >> IF_CASES_TAC >> simp[] >> fs[] >> res_tac);
val code_tac = gen_tac >> strip_tac >>
  qpat_assum `!j. j < 8 * i.i_code_len ==> _` (qspec_then `j` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  peel_tac `(CODE + n2w j)` >>
  irule EQ_TRANS >> qexists_tac `mem_load_byte (bytes_st M4 dm F MM cb d) dm F (CODE + n2w j)` >> conj_tac
  >- (irule bytes_st_other >> conj_tac >- ne_tac `56 + 4 * c + j` `d + j'` >> rd4_tac) >>
  irule EQ_TRANS >> qexists_tac `mem_load_byte M4 dm F (CODE + n2w j)` >> conj_tac
  >- (irule bytes_st_other >> conj_tac >- ne_tac `56 + 4 * c + j` `j'` >> rd4_tac) >>
  `CODE + n2w j = B + n2w (320 + 8 * ra + (56 + 4 * c + j))` by anorm >> pop_assum SUBST1_TAC >>
  qpat_assum `!j. j < LENGTH fb ==> mem_load_byte M4 dm F _ = _` (qspec_then `56 + 4 * c + j` mp_tac) >> impl_tac >- adiv >>
  rw[byte_at_def, code_off_def, header_bytes_def] >> fs[] >> adiv;
val mem_tac = gen_tac >> strip_tac >>
  qpat_assum `!j. j < i.i_mem_size ==> _` (qspec_then `j` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  peel_tac `(MM + n2w j)` >> Cases_on `j < d`
  >- (irule EQ_TRANS >> qexists_tac `mem_load_byte (bytes_st M4 dm F MM cb d) dm F (MM + n2w j)` >> conj_tac
      >- (irule bytes_st_other >> conj_tac >- apart_tac >> rd4_tac) >>
      irule EQ_TRANS >> qexists_tac `SOME (cb j)` >> conj_tac
      >- (irule bytes_st_inside >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (red_tac >> NO_TAC) >> rd4b_tac) >>
      qpat_assum `!j. j < d ==> cb j = _` (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      simp[load_mem_def, byte_at_def, data_off_def, code_off_def, header_bytes_def] >> rw[] >> fs[] >> adiv) >>
  `MM + n2w j = ZD + n2w (j - d)` by (unab >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> AP_TERM_TAC >> AP_TERM_TAC >> adiv) >>
  pop_assum SUBST1_TAC >>
  irule EQ_TRANS >> qexists_tac `SOME (K 0w (j - d))` >> conj_tac
  >- (irule bytes_st_inside >> rpt conj_tac >> TRY (red_tac >> NO_TAC) >>
      gen_tac >> strip_tac >> rewrite_tac[bytes_st_readable] >> unab >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
      qpat_assum `!y. y < 8 * nw ==> mem_load_byte M4 dm F (B + n2w y) <> NONE` irule >> adiv) >>
  simp[load_mem_def] >> fs[];
val tb_tac = gen_tac >> strip_tac >>
  qpat_assum `!i'. i' < c ==> TB + _ IN dm /\ _` (qspec_then `i'` mp_tac) >> impl_tac >- simp[] >> strip_tac >>
  simp[zr_def] >> IF_CASES_TAC >- (fs[] >> res_tac) >>
  simp[Abbr`M7`, combinTheory.APPLY_UPDATE_THM] >>
  irule EQ_TRANS >> qexists_tac `bytes_st M4 dm F MM cb i.i_data_len (TB + n2w (8 * i'))` >> conj_tac
  >- (irule bytes_st_word >> gen_tac >> strip_tac >> qunabbrev_tac `ZD` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
      qpat_assum `!j. j < i.i_mem_size ==> byte_align (MM + n2w j) <> TB + n2w (8 * i')` irule >> adiv) >>
  irule EQ_TRANS >> qexists_tac `M4 (TB + n2w (8 * i'))` >> conj_tac
  >- (irule bytes_st_word >> gen_tac >> strip_tac >>
      qpat_assum `!j. j < i.i_mem_size ==> byte_align (MM + n2w j) <> TB + n2w (8 * i')` irule >> adiv) >>
  qunabbrev_tac `TB` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  qpat_assum `!k. k < c ==> M4 _ = _` (qspec_then `i'` mp_tac) >> impl_tac >- simp[] >> simp[];

(* The memory main leaves for vm_run, once the registers are zeroed, represents the loaded program's initial state, laid out as
   layout requires: the stores give the control block, copy and zero the instance's memory, grant the table, and the code is the
   file's, which nothing after @file writes. *)
Theorem loaded_ok:

  aligned 3 (B : word64) /\ 8 * nw < 18446744073709551616 /\ (!y. y < 8 * nw /\ y MOD 8 = 0 ==> B + n2w y IN dm) /\
  (!y. y < 8 * nw ==> mem_load_byte M4 dm F (B + n2w y) <> NONE) /\
  (!j. j < LENGTH fb ==> mem_load_byte M4 dm F (B + n2w (320 + 8 * ra + j)) = SOME (EL j fb)) /\
  (!k. k < c ==> M4 (B + n2w (320 + 8 * ra + 8 * rl + 8 * k)) = Word (capw (\j. EL (56 + j) fb) k)) /\
  parse l fb = Accepted i /\ ~word_bit 2 i.i_modules /\ c = i.i_cap_count /\ n = i.i_code_len /\ io = i.i_io_cap /\ m = i.i_mem_size /\ d = i.i_data_len /\
  56 + 4 * c + 8 * n + d = LENGTH fb /\ d <= m /\ io < 4294967296 /\ fuel < 18446744073709551616 /\
  LENGTH fb <= 8 * rl /\ 24 + io <= 8 * rs /\ 16 + io <= 8 * ro /\ 320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro + m <= 8 * nw /\
  TB = B + n2w (320 + 8 * ra + 8 * rl) /\ SB = B + n2w (320 + 8 * ra + 8 * rl + 8 * c) /\
  OB = B + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs) /\ MM = B + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro) /\
  ZD = MM + n2w d /\ CODE = B + n2w (320 + 8 * ra + 56 + 4 * c) /\ (!j. j < d ==> cb j = EL (56 + 4 * c + 8 * n + j) fb) /\
  M7 = (bytes_st (bytes_st M4 dm F MM cb d) dm F ZD (K 0w) (m - d))⦇
         B + 112w ↦ Word OB; B + 104w ↦ Word SB; B + 96w ↦ Word (n2w io); B + 88w ↦ Word (n2w c); B + 80w ↦ Word TB;
         B + 72w ↦ Word (n2w (le64 fb 48)); B + 64w ↦ Word (n2w n); B + 56w ↦ Word CODE; B + 48w ↦ Word (n2w m);
         B + 40w ↦ Word MM; B + 32w ↦ Word (B + 128w); B + 24w ↦ Word 0w; B + 16w ↦ Word 0w; B + 8w ↦ Word (n2w fuel);
         B ↦ Word 0w⦈ ==>
  layout B (B + 128w) MM CODE <| tb := TB; caps := GENLIST (capw (\j. EL (56 + j) fb)) c; sb := SB; ob := OB |> dm
    (loaded_prog fb i) /\
  rep B (B + 128w) MM CODE <| tb := TB; caps := GENLIST (capw (\j. EL (56 + j) fb)) c; sb := SB; ob := OB |>
    (zr (B + 128w) 0 M7) dm F (loaded_prog fb i) (loaded_state fb i fuel)
Proof
  strip_tac >>
  sg `layout B (B + 128w) MM CODE <| tb := TB; caps := GENLIST (capw (\j. EL (56 + j) fb)) c; sb := SB; ob := OB |> dm
      (loaded_prog fb i)`
  >- (rpt (qpat_x_assum `_ = B + _` SUBST_ALL_TAC) >> qpat_x_assum `MM = _` SUBST_ALL_TAC >> qpat_x_assum `CODE = _` SUBST_ALL_TAC >>
      irule layout_regions >> simp[loaded_prog_def] >> TRY (qexists_tac `nw`) >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      fs[] >> adiv) >>
  qspecl_then [`B`, `nw`, `dm`, `0`, `ra`, `LENGTH fb`, `rl`, `c`, `rs`, `ro`, `m`] mp_tac
    (Q.GENL [`B`, `nw`, `dm`, `alen`, `ra`, `L`, `rl`, `c`, `rs`, `ro`, `m`] load_regions) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> adiv) >> strip_tac >>
  map_every (fn q => qpat_x_assum q (assume_tac o ONCE_REWRITE_RULE [GSYM markerTheory.Abbrev_def]))
    [`TB = _`, `SB = _`, `OB = _`, `MM = _`, `ZD = _`, `CODE = _`, `M7 = _`] >>
  qpat_assum `layout _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [layout_def, scratch_apart_def, ctrl_def, shl3, loaded_prog_def]) >>
  simp[rep_def, loaded_state_def, loaded_prog_def, stat_code_def, shl3] >> rpt conj_tac >>
  TRY (FIRST [ctl_tac >> NO_TAC, mod_tac3 >> NO_TAC, reg_tac >> NO_TAC, req_tac >> NO_TAC, red_tac >> NO_TAC,
              code_tac >> NO_TAC, mem_tac >> NO_TAC, tb_tac >> NO_TAC, sbob_tac `SB` >> NO_TAC, sbob_tac `OB` >> NO_TAC])
QED

(* ---- From the file's header words to vm_run's result ---- *)

Theorem shl2[local]:
  (n2w p << 2) = (n2w (4 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED
Theorem shl4[local]:
  (n2w p << 4) = (n2w (16 * p) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED
Theorem sub_n2w[local]:
  d <= m ==> (-1w * n2w d + n2w m : word64) = n2w (m - d) /\ (n2w m + -1w * n2w d : word64) = n2w (m - d)
Proof
  strip_tac >> `n2w m + -1w * n2w d = (n2w (m - d) : word64)` by
    (rewrite_tac[GSYM WORD_NEG_MUL, GSYM word_sub_def] >> irule (GSYM n2w_sub) >> first_assum ACCEPT_TAC) >>
  simp[] >> metis_tac[WORD_ADD_COMM]
QED
fun step_tac lems = rpt (CHANGED_TAC (simp run_ss) ORELSE call_tac lems []);
fun inst0 lem (g as (asl, w)) = tryfind (fn tm => inst_call [] [] tm lem) (find_terms is_dc w);
val be_tac = FIRST [qpat_assum `~ _.be` (fn th => rewrite_tac [EQF_INTRO th]), qpat_assum `_.be <=> F` (fn th => rewrite_tac [th])];
val ld_pre = strip_tac >> drule parse_fields >> strip_tac >> drule parse_accepted >> strip_tac >>
   qpat_x_assum `LENGTH fb = _` (assume_tac o GSYM o SIMP_RULE std_ss [data_off_def, code_off_def, header_bytes_def]) >>
   map_every (fn q => qpat_x_assum q kall_tac) [`_ <= l.max_code`, `_ <= l.max_mem`, `_ <= l.max_io`, `_ <= l.max_caps`,
     `!k. k + 1 < _ ==> _`, `_ && _ = _`] >>
   qpat_x_assum `ra = _` (assume_tac o SYM) >> qpat_x_assum `rl = _` (assume_tac o SYM) >>
   qabbrev_tac `B = s.base_addr` >> qabbrev_tac `c = i.i_cap_count` >> qabbrev_tac `n = i.i_code_len` >>
   qabbrev_tac `io = i.i_io_cap` >> qabbrev_tac `m = i.i_mem_size` >> qabbrev_tac `d = i.i_data_len` >>
   qabbrev_tac `fa = B + n2w (320 + 8 * ra)` >> qabbrev_tac `al = B + 320w` >> qabbrev_tac `aa = B + 256w` >>
   `320 + 8 * ra + 8 * rl + 8 * c + 8 * ((io + 31) DIV 8) + 8 * ((io + 23) DIV 8) + m <= 8 * nw` by adiv >>
   (* the regions *)
   qspecl_then [`B`, `nw`, `s.memaddrs`, `LENGTH allow`, `ra`, `LENGTH fb`, `rl`, `c`, `(io + 31) DIV 8`, `(io + 23) DIV 8`, `m`]
     mp_tac (Q.GENL [`B`, `nw`, `dm`, `alen`, `ra`, `L`, `rl`, `c`, `rs`, `ro`, `m`] load_regions) >>
   impl_tac >- (simp[] >> qspec_then `LENGTH allow + 7` mp_tac div8f >> qspec_then `LENGTH fb + 7` mp_tac div8f >> simp[] >> decide_tac) >>
   strip_tac >>
   rewrite_tac[main_load_def, GSYM main_go_def] >> step_tac [call_file64] >>
   `(n2w io : word64) <+ 0x100000000w /\ (n2w m : word64) <+ 0x100000000000000w` by fs[WORD_LO, Abbr`io`, Abbr`m`] >>
   simp run_ss >>
   qmatch_goalsub_abbrev_tac `if (if X <+ Y then 1w else 0w) <> 0w then _ else _` >>
   `~(X <+ Y)` by (
     qunabbrev_tac `X` >> qunabbrev_tac `Y` >> DEP_REWRITE_TAC [round_w] >> conj_tac >- (fs[Abbr`io`, Abbr`m`] >> decide_tac) >>
     rewrite_tac[shl3, shl4, GSYM WORD_NEG_MUL, GSYM word_sub_def, word_add_n2w] >>
     DEP_REWRITE_TAC [GSYM n2w_sub] >> conj_tac >- adiv >>
     simp[WORD_LO] >> mod_tac >> adiv) >>
   simp run_ss;
val grant_i = Q.INST [`e1` |-> `Op Add [Var Local «f»; Const 56w]`, `e2` |-> `Var Local «c»`, `e3` |-> `Var Local «al»`,
   `e4` |-> `Var Local «alen»`, `e5` |-> `Var Local «tb»`, `rt` |-> `«g»`,
   `bs` |-> `\j. EL (56 + j) (fb : word8 list)`, `ab` |-> `\j. EL j (allow : word8 list)`, `alen` |-> `LENGTH (allow : word8 list)`] call_grant;
val red_tac = CONV_TAC (DEPTH_CONV (CHANGED_CONV numLib.REDUCE_CONV)) >> adiv;
fun norm_tac q = qpat_x_assum q mp_tac >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss [];
val grant_side =
  rpt conj_tac >>
  FIRST [simp (run_ss @ [Abbr`s1`]) >> NO_TAC,
         red_tac >> NO_TAC,
         gen_tac >> strip_tac >> qunabbrev_tac `s1` >> simp[] >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
           qpat_assum `file_at _ _ _ _ _` (mp_tac o REWRITE_RULE [file_at_def]) >> disch_then irule >> adiv >> NO_TAC,
         qunabbrev_tac `s1` >> simp[] >> qunabbrev_tac `fa` >> qunabbrev_tac `al` >> rpt strip_tac >>
           rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w]
           >- (qpat_assum `!k. k < c ==> B + _ IN _` (qspec_then `k` mp_tac) >> simp[])
           >- (qpat_assum `!k j. k < c /\ j < LENGTH fb ==> _` (qspecl_then [`k`, `56 + j`] mp_tac) >> impl_tac >- adiv >>
               norm_tac `byte_align _ = _`)
           >> qpat_assum `!k j. k < c /\ j < LENGTH allow ==> _` (qspecl_then [`k`, `j`] mp_tac) >> impl_tac >- adiv >>
              norm_tac `byte_align _ = _`];

(* grant, then the facts about the memory it leaves *)
val grant_tac =
  qmatch_goalsub_abbrev_tac `evaluate (DecCall «g» One «grant» args rest, s1)` >>
  qspecl_then [`s1`, `fa + 56w`, `c`, `al`, `fa + n2w (8 * rl)`, `rest`] mp_tac (Q.GENL [`t`, `a`, `c`, `al`, `tb`, `p1`] grant_i) >>
  impl_tac >- grant_side >>
  disch_then (qx_choose_then `M4` strip_assume_tac) >> qunabbrev_tac `args` >>
  qpat_x_assum `evaluate (DecCall _ _ «grant» _ _, _) = _` (fn th => rewrite_tac[th]) >>
  qunabbrev_tac `s1` >> qpat_x_assum `!x. _ ==> M4 x = _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `!x. M4 x = s.memory x \/ ?w. M4 x = Word w` by
     (gen_tac >> Cases_on `?k. k < c /\ x = fa + n2w (8 * rl) + n2w (8 * k)` >> fs[] >> metis_tac[]) >>
  `!y. y < 8 * nw ==> mem_load_byte M4 s.memaddrs F (B + n2w y) <> NONE` by
     (gen_tac >> strip_tac >> irule rd_keep >> qexists_tac `s.memory` >> conj_tac >- first_assum ACCEPT_TAC >> fs[]) >>
  sg `!j. j < LENGTH fb ==> mem_load_byte M4 s.memaddrs F (fa + n2w j) = SOME (EL j fb)`
  >- (gen_tac >> strip_tac >> irule EQ_TRANS >> qexists_tac `mem_load_byte s.memory s.memaddrs F (fa + n2w j)` >> conj_tac
      >- (irule mlb_word >> qpat_x_assum `!x. _ ==> M4 x = s.memory x` irule >> rpt strip_tac >>
          qpat_assum `!k j. k < c /\ j < LENGTH fb ==> _` (qspecl_then [`k`, `j`] mp_tac) >> impl_tac >- adiv >>
          qpat_x_assum `byte_align _ = _` mp_tac >> qunabbrev_tac `fa` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
          simp_tac arith_ss []) >>
      qpat_assum `file_at _ _ _ _ _` (mp_tac o REWRITE_RULE [file_at_def]) >> disch_then irule >> first_assum ACCEPT_TAC) >>
  rewrite_tac[load_out_def] >> Cases_on `grant_ok allow fb i` >> asm_rewrite_tac[];
val ok_tac0 =
  sg `granted_upto (\j. EL (56 + j) fb) (\j. EL j allow) (LENGTH allow) c`
  >- (irule (iffRL granted_ok) >> conj_tac >- adiv >> qexists_tac `i` >> simp[Abbr`c`]) >>
  pop_assum (fn th => rewrite_tac[th]) >>
  `(n2w io + 31w) >>> 3 << 3 = (n2w (8 * ((io + 31) DIV 8)) : word64) /\
   (n2w io + 23w) >>> 3 << 3 = (n2w (8 * ((io + 23) DIV 8)) : word64) /\
   (n2w m + 7w) >>> 3 << 3 = (n2w (8 * ((m + 7) DIV 8)) : word64)` by (rpt conj_tac >> irule round_w >> adiv) >>
  qabbrev_tac `rs = (io + 31) DIV 8` >> qabbrev_tac `ro = (io + 23) DIV 8` >> qabbrev_tac `rm = (m + 7) DIV 8` >>
  qunabbrev_tac `rest` >> simp (shl2 :: shl3 :: run_ss);
(* copy *)
val copy_side = FIRST [
  simp run_ss >> NO_TAC,
  red_tac >> NO_TAC,
  qabbrev_tac `P = (300 + rc + c + 3 * io) * (fuel + 1)` >> simp[] >> adiv >> NO_TAC,
  gen_tac >> strip_tac >> simp_tac (srw_ss()) [] >> be_tac >> qunabbrev_tac `fa` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
    qpat_x_assum `!y. y < 8 * nw ==> mem_load_byte M4 _ _ _ <> NONE` irule >> adiv >> NO_TAC,
  gen_tac >> strip_tac >> simp_tac (srw_ss()) [] >> be_tac >> rewrite_tac[shl3, GSYM WORD_ADD_ASSOC, word_add_n2w] >>
    qpat_assum `!j. j < LENGTH fb ==> mem_load_byte M4 _ _ _ = _` (qspec_then `56 + 4 * c + 8 * n + j` mp_tac) >>
    impl_tac >- adiv >> simp_tac arith_ss [] >> NO_TAC,
  rpt gen_tac >> strip_tac >> qpat_assum `!j j'. j < LENGTH fb /\ j' < m ==> _` (qspecl_then [`56 + 4 * c + 8 * n + j`, `j'`] mp_tac) >>
    impl_tac >- adiv >> qunabbrev_tac `fa` >> rewrite_tac[shl3, GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss [] >> NO_TAC];
val copy_tac = fn g =>
  (mp_tac (INST [``cbs : num -> word8`` |-> ``\j. EL (56 + 4 * c + 8 * n + j) (fb : word8 list)``]
             (inst0 (Q.INST [`n` |-> `cn`, `bs` |-> `cbs`] call_copy) g)) >>
   impl_tac >- (rpt conj_tac >> copy_side) >>
   disch_then (fn th => rewrite_tac[th]) >> simp run_ss) g;
(* zero *)
val sub_tac = rewrite_tac[GSYM WORD_NEG_MUL, GSYM word_sub_def] >> DEP_REWRITE_TAC [GSYM n2w_sub] >> adiv;
val zero_side = FIRST [
  simp run_ss >> NO_TAC,
  simp run_ss >> irule (CONJUNCT1 (UNDISCH sub_n2w) |> DISCH_ALL) >> adiv >> NO_TAC,
  red_tac >> NO_TAC,
  qabbrev_tac `P = (300 + rc + c + 3 * io) * (fuel + 1)` >> simp[] >> adiv >> NO_TAC,
  gen_tac >> strip_tac >> simp_tac (srw_ss()) [] >> be_tac >> rewrite_tac[bytes_st_readable] >> qunabbrev_tac `fa` >>
    rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
    qpat_x_assum `!y. y < 8 * nw ==> mem_load_byte M4 _ _ _ <> NONE` irule >> adiv >> NO_TAC];
val zero_tac = fn g =>
  (mp_tac (INST [``zn:num`` |-> ``m - d : num``] (inst0 (Q.INST [`n` |-> `zn`] call_zero) g)) >>
   impl_tac >- (rpt conj_tac >> zero_side) >>
   disch_then (fn th => rewrite_tac[th]) >> simp run_ss) g;
(* the control block *)
fun ctrl_in k =
  let val q = [QUOTE ("B + " ^ Int.toString k ^ "w IN s.memaddrs")]
  in q by (qpat_assum `!y. y < 8 * nw /\ y MOD 8 = 0 ==> _` irule >> simp[] >> adiv) end;
val stores_tac =
  `B IN s.memaddrs` by (ONCE_REWRITE_TAC [GSYM WORD_ADD_0] >> qpat_assum `!y. y < 8 * nw /\ y MOD 8 = 0 ==> _` irule >> simp[] >> adiv) >>
  map_every ctrl_in [8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112] >> simp loop_ss;

fun gen_nl (g as (asl, w)) =
  let val ps = op_mk_set aconv (find_terms nonlinear w)
  in map_every (fn p => SPEC_TAC (p, genvar ``:num``)) ps g end;
val lo_i = Q.GENL [`B`, `nw`, `dm`, `M4`, `fb`, `ra`, `rl`, `c`, `l`, `i`, `n`, `io`, `m`, `d`, `fuel`, `rs`, `ro`, `TB`, `SB`, `OB`, `MM`, `ZD`,
                   `CODE`, `cb`, `M7`] loaded_ok;
val go_i = Q.GENL [`s`, `pt`, `m`, `c`, `h`, `p`, `st`] (Q.INST [`fo` |-> `fo`] go_correct);
val lo_side = FIRST [
  first_assum ACCEPT_TAC,
  simp[Abbr`c`, Abbr`n`, Abbr`io`, Abbr`m`, Abbr`d`] >> NO_TAC,
  red_tac >> NO_TAC,
  simp[Abbr`rs`, Abbr`ro`] >> adiv >> NO_TAC,
  qunabbrev_tac `fa` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss [] >> NO_TAC,
  rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss [] >> NO_TAC,
  simp[] >> NO_TAC,
  simp[Abbr`s7`] >> NO_TAC,
  gen_tac >> strip_tac >> `s.base_addr + n2w (320 + 8 * ra + j) = fa + n2w j` by
    (qunabbrev_tac `fa` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss []) >>
    pop_assum SUBST1_TAC >> qpat_assum `!j. j < LENGTH fb ==> mem_load_byte M4 _ _ (fa + _) = _` irule >> first_assum ACCEPT_TAC,
  gen_tac >> strip_tac >> `s.base_addr + n2w (320 + 8 * ra + 8 * rl + 8 * k) = fa + n2w (8 * rl) + n2w (8 * k)` by
    (qunabbrev_tac `fa` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss []) >>
    pop_assum SUBST1_TAC >> qpat_assum `!k. k < c ==> M4 (fa + _ + _) = _` irule >> first_assum ACCEPT_TAC];
val rl_tac = fn pat => qpat_assum pat mp_tac >> qunabbrev_tac `s7` >> SIMP_TAC (srw_ss()) [] >>
   TRY (qpat_assum `_.be <=> F` (fn th => rewrite_tac [th])) >> rewrite_tac[];
val clock_tac = qpat_x_assum `_ * (fuel + 1) + _ + _ + _ + _ <= s.clock` mp_tac >>
   simp[Abbr`s7`, step_clock_def, loaded_prog_def, loaded_state_def] >> gen_nl >> intLib.ARITH_TAC;
val go_side = FIRST [simp[Abbr`s7`, FLOOKUP_UPDATE] >> NO_TAC, simp[loaded_state_def] >> NO_TAC, first_assum ACCEPT_TAC,
                     simp[Abbr`s7`] >> first_assum ACCEPT_TAC, rl_tac `rep _ _ _ _ _ _ _ _ _ _` >> NO_TAC,
                     rl_tac `layout _ _ _ _ _ _ _` >> NO_TAC, rl_tac `tbl_ok _ _ _ _ _ _ _ _` >> NO_TAC, clock_tac >> NO_TAC];
(* The table at pt, after the VM's memory: tbl_regions, its words rewritten from fa. *)
val fa_eq = qunabbrev_tac `fa` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss [];
val tbl_side = SIMP_TAC (srw_ss()) [loaded_prog_def] >> rpt conj_tac >> TRY (qexists_tac `nw`) >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  TRY (qunabbrev_tac `rm` >> qunabbrev_tac `m` >> adiv >> NO_TAC) >> TRY (qunabbrev_tac `ro` >> qunabbrev_tac `io` >> adiv >> NO_TAC) >>
  TRY (qunabbrev_tac `rs` >> qunabbrev_tac `io` >> adiv >> NO_TAC) >> fs[Abbr`c`, Abbr`n`, Abbr`m`, Abbr`io`] >> adiv;
val tbl_tac =
  sg `tbl_ok s.base_addr (s.base_addr + 128w) (fa + n2w (8 * c) + n2w (8 * rl) + n2w (8 * ro) + n2w (8 * rs)) (fa + n2w (4 * c) + 56w)
     <| tb := fa + n2w (8 * rl); caps := GENLIST (capw (\j. EL (56 + j) fb)) c; sb := fa + n2w (8 * c) + n2w (8 * rl);
        ob := fa + n2w (8 * c) + n2w (8 * rl) + n2w (8 * rs) |>
     (fa + n2w (8 * c) + n2w (8 * rl) + n2w (8 * rm) + n2w (8 * ro) + n2w (8 * rs)) s.memaddrs (loaded_prog fb i)`
  >- (`fa + n2w (8 * c) + n2w (8 * rl) + n2w (8 * rm) + n2w (8 * ro) + n2w (8 * rs) =
         s.base_addr + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro + 8 * rm) /\
       fa + n2w (8 * c) + n2w (8 * rl) + n2w (8 * ro) + n2w (8 * rs) = s.base_addr + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs + 8 * ro) /\
       fa + n2w (4 * c) + 56w = s.base_addr + n2w (320 + 8 * ra + 56 + 4 * c) /\
       fa + n2w (8 * rl) = s.base_addr + n2w (320 + 8 * ra + 8 * rl) /\
       fa + n2w (8 * c) + n2w (8 * rl) = s.base_addr + n2w (320 + 8 * ra + 8 * rl + 8 * c) /\
       fa + n2w (8 * c) + n2w (8 * rl) + n2w (8 * rs) = s.base_addr + n2w (320 + 8 * ra + 8 * rl + 8 * c + 8 * rs)` by
         (rpt conj_tac >> fa_eq) >>
      asm_rewrite_tac[] >> irule tbl_regions >> tbl_side);
val go_tac =
  qunabbrev_tac `B` >> tbl_tac >> qmatch_goalsub_abbrev_tac `evaluate (main_go, s7)` >>
  qspecl_then [`s.base_addr`, `nw`, `s.memaddrs`, `M4`, `fb`, `ra`, `rl`, `c`, `l`, `i`, `n`, `io`, `m`, `d`, `fuel`, `rs`, `ro`,
    `fa + n2w (8 * rl)`, `fa + n2w (8 * c) + n2w (8 * rl)`, `fa + n2w (8 * c) + n2w (8 * rl) + n2w (8 * rs)`,
    `fa + n2w (8 * c) + n2w (8 * rl) + n2w (8 * ro) + n2w (8 * rs)`,
    `fa + n2w d + n2w (8 * c) + n2w (8 * rl) + n2w (8 * ro) + n2w (8 * rs)`,
    `fa + n2w (4 * c) + 56w`, `\j. EL (4 * c + (j + (8 * n + 56))) fb`, `s7.memory`] mp_tac lo_i >>
  impl_tac >- (rpt conj_tac >> lo_side) >> strip_tac >>
  qspecl_then [`s7`, `fa + n2w (8 * c) + n2w (8 * rl) + n2w (8 * rm) + n2w (8 * ro) + n2w (8 * rs)`,
    `fa + n2w (8 * c) + n2w (8 * rl) + n2w (8 * ro) + n2w (8 * rs)`, `fa + n2w (4 * c) + 56w`,
    `<| tb := fa + n2w (8 * rl); caps := GENLIST (capw (\j. EL (56 + j) fb)) c; sb := fa + n2w (8 * c) + n2w (8 * rl);
        ob := fa + n2w (8 * c) + n2w (8 * rl) + n2w (8 * rs) |>`, `loaded_prog fb i`, `loaded_state fb i fuel`] mp_tac go_i >>
  impl_tac >- (rpt conj_tac >> go_side) >>
  disch_then (qx_choose_then `s8` strip_assume_tac) >> qpat_x_assum `evaluate (main_go, _) = _` (fn th => rewrite_tac[th]) >>
  `s7.ffi = s.ffi` by simp[Abbr`s7`] >> fs[main_end_def, loaded_state_def];
val clk2_tac = qpat_x_assum `_ * (fuel + 1) + _ + _ + _ + _ <= s.clock` mp_tac >> simp[] >> gen_nl >> intLib.ARITH_TAC;
val refused_tac =
  `~granted_upto (\j. EL (56 + j) fb) (\j. EL j allow) (LENGTH allow) c` by
    (qspecl_then [`c`, `fb`, `i`, `allow`] mp_tac (Q.GENL [`c`, `fb`, `i`, `allow`] granted_ok) >>
     impl_tac >- (simp[Abbr`c`] >> adiv) >> asm_rewrite_tac[]) >>
  pop_assum (fn th => rewrite_tac[th]) >>
  `!j. j < 32 ==> mem_load_byte M4 s.memaddrs F (aa + n2w j) <> NONE` by
    (gen_tac >> strip_tac >> qunabbrev_tac `aa` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
     qpat_assum `!y. y < 8 * nw ==> mem_load_byte M4 _ _ _ <> NONE` irule >> adiv) >>
  qunabbrev_tac `rest` >> simp run_ss >>
  (fn g => (mp_tac (INST [``a:word64`` |-> ``aa:word64``] (inst0 call_report g)) >> impl_tac) g)
  >- (rpt conj_tac >> FIRST [simp run_ss >> NO_TAC, clk2_tac >> NO_TAC,
        gen_tac >> strip_tac >> simp_tac (srw_ss()) [] >> be_tac >> first_x_assum irule >> first_assum ACCEPT_TAC]) >>
  disch_then (fn th => rewrite_tac[th]) >> simp[main_end_def, done_call_def] >>
  qmatch_goalsub_abbrev_tac `call_FFI _ _ bytes []` >> Cases_on `call_FFI s.ffi (ExtCall «done») bytes []` >>
  simp (outcome_def :: run_ss);

(* From the header loads to @done: an accepted file in a memory it fits is granted, copied, zeroed and run, or refused with error 8. *)
Theorem load_correct:

  aligned 3 (s : (64, 'ffi) panSem$state).base_addr /\ 8 * nw < 18446744073709551616 /\
  (!y. y < 8 * nw /\ y MOD 8 = 0 ==> s.base_addr + n2w y IN s.memaddrs) /\ s.be = F /\
  (!y. y < 8 * nw ==> mem_load_byte s.memory s.memaddrs F (s.base_addr + n2w y) <> NONE) /\
  FLOOKUP s.locals «k» = SOME (ValWord s.base_addr) /\ FLOOKUP s.locals «a» = SOME (ValWord (s.base_addr + 256w)) /\
  FLOOKUP s.locals «f» = SOME (ValWord (s.base_addr + n2w (320 + 8 * ra))) /\
  FLOOKUP s.locals «al» = SOME (ValWord (s.base_addr + 320w)) /\ FLOOKUP s.locals «alen» = SOME (ValWord (n2w (LENGTH allow))) /\
  FLOOKUP s.locals «avail» = SOME (ValWord (n2w (8 * nw - 320))) /\ FLOOKUP s.locals «ra» = SOME (ValWord (n2w (8 * ra))) /\
  FLOOKUP s.locals «rl» = SOME (ValWord (n2w (8 * rl))) /\ FLOOKUP s.locals «fuel» = SOME (ValWord (n2w fuel)) /\
  ra = (LENGTH allow + 7) DIV 8 /\ rl = (LENGTH fb + 7) DIV 8 /\ LENGTH allow < 2 ** 56 /\ LENGTH fb < 2 ** 56 /\
  parse l fb = Accepted i /\ ~word_bit 2 i.i_modules /\ i.i_io_cap < 2 ** 32 /\ i.i_mem_size < 2 ** 56 /\
  320 + 8 * ra + 8 * rl + 8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) + 8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) + 16 * i.i_code_len <= 8 * nw /\
  file_at s.memory s.memaddrs F (s.base_addr + n2w (320 + 8 * ra)) fb /\
  (!j. j < LENGTH allow ==> mem_load_byte s.memory s.memaddrs F (s.base_addr + 320w + n2w j) = SOME (EL j allow)) /\
  core_in s.code /\ runner_ok (:'ffi) prepd rc s.code (loaded_prog fb i) (loaded_state fb i fuel) /\ nfrun_in s.code /\
  host_ok s.ffi.oracle /\ fuel < 2 ** 64 /\
  (300 + rc + i.i_cap_count + 3 * i.i_io_cap) * (fuel + 1) + 2 * i.i_cap_count + i.i_mem_size + 3 * i.i_code_len + 110 <= s.clock ==>
  ?s'. evaluate (main_load, s) = (FST (main_end (load_out ieee_ops fuel allow fb i s.ffi)), s') /\
       s'.ffi = SND (main_end (load_out ieee_ops fuel allow fb i s.ffi))
Proof
  ld_pre >> grant_tac
  >- (ok_tac0 >> copy_tac >> zero_tac >> stores_tac >> go_tac) >>
  refused_tac
QED

(* ---- main ---- *)

(* The limits, from the @args words. *)
Definition args_lims_def:
  args_lims (ab : word8 list) = lims (n2w (le64 ab 8)) (n2w (le64 ab 16)) (n2w (le64 ab 24)) (n2w (le64 ab 32)) (n2w (le64 ab 40))
End

(* What main hands @done, given @args, @allow and @file, and the FFI state it calls @done in. *)
Definition nfrun_out_def:
  nfrun_out fo ab allow fb (ffi : 'ffi ffi_state) =
    case parse (args_lims ab) fb of
      Rejected e => ((1w, n2w (err_num e), 0w, 0w), ffi)
    | Accepted i => load_out fo (le64 ab 0) allow fb i ffi
End

(* Every byte below the top is readable when every word there holds a word. *)
Theorem init_rd:
  aligned 3 (B : word64) /\ 8 * nw < 18446744073709551616 /\ (!y. y < 8 * nw /\ y MOD 8 = 0 ==> B + n2w y IN dm) /\
  (!x. x IN dm ==> ?w. M x = Word w) ==>
  !y. y < 8 * nw ==> mem_load_byte M dm F (B + n2w y) <> NONE
Proof
  rpt strip_tac >> qpat_x_assum `mem_load_byte _ _ _ _ = _` mp_tac >>
  `y < 18446744073709551616` by decide_tac >> simp[mem_load_byte_def, ba_off] >>
  `B + n2w (8 * (y DIV 8)) IN dm` by (first_x_assum irule >> conj_tac >- (qspec_then `y` mp_tac div8f >> decide_tac) >>
                                       simp[MULT_COMM, MOD_EQ_0]) >>
  first_x_assum drule >> strip_tac >> simp[]
QED

(* The @args words, the allow table and the file are apart. *)
Theorem prefix_regions:
  aligned 3 (B : word64) /\ 8 * nw < 18446744073709551616 /\ alen <= 8 * ra /\ L <= 8 * rl /\ 320 + 8 * ra + 8 * rl <= 8 * nw ==>
  (!i j. i < 8 /\ j < alen ==> byte_align (B + n2w (320 + j)) <> B + n2w (256 + 8 * i)) /\
  (!i j. i < 8 /\ j < L ==> byte_align (B + n2w (320 + 8 * ra + j)) <> B + n2w (256 + 8 * i)) /\
  (!j j'. j < alen /\ j' < L ==> B + n2w (320 + j) <> B + n2w (320 + 8 * ra + j'))
Proof
  strip_tac >> rpt conj_tac >> lay_tac
QED

Theorem lo_off:
  w2n (B : word64) + x < 18446744073709551616 /\ y <= x ==> ~(B + n2w x <+ B + n2w y) /\ B + n2w x - (B + n2w y) = n2w (x - y)
Proof
  Cases_on `B` >> simp[word_add_n2w] >> strip_tac >> conj_tac
  >- (simp[WORD_LO] >> `n + y < 18446744073709551616` by decide_tac >> simp[])
  >> `n + y <= n + x` by decide_tac >> rewrite_tac[GSYM WORD_NEG_MUL, GSYM word_sub_def] >>
     `n + x - (n + y) = x - y` by decide_tac >> pop_assum (SUBST1_TAC o SYM) >> irule (GSYM n2w_sub) >> first_assum ACCEPT_TAC
QED


val ev_noext = LIST_CONJ (filter (fn th => not (has_con "While" th orelse has_con "DecCall" th orelse has_con "ExtCall" th))
                                (CONJUNCTS evaluate_def));
val run_ss2 = ev_noext :: tl run_ss;
fun is_ext t = (let val (f, args) = strip_comb t
                    val (c, _) = pairSyntax.dest_pair (hd args)
                in fst (dest_const f) = "evaluate" andalso fst (dest_const (fst (strip_comb c))) = "ExtCall" end) handle _ => false;
fun inst_ext lem (g as (asl, w)) = tryfind (fn tm => inst_call [] [] tm lem) (find_terms is_ext w);
val be_tac2 = FIRST [qpat_assum `~ _.be` (fn th => rewrite_tac [EQF_INTRO th]), qpat_assum `_.be <=> F` (fn th => rewrite_tac [th]), ALL_TAC];
fun rd_tac0 rdpat = gen_tac >> strip_tac >> simp_tac (srw_ss()) [] >> be_tac2 >>
   TRY (rewrite_tac[write_bytearray_readable]) >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
   qpat_assum rdpat irule >> adiv;
fun ext_side rdpat = FIRST [simp run_ss2 >> NO_TAC, red_tac >> NO_TAC, rd_tac0 rdpat >> NO_TAC, simp[] >> NO_TAC, EVAL_TAC];
(* A host fill: ext_fill with the bytes the host gives, then the call rewritten. *)
fun ext_tac bs rdpat st = (fn g =>
  (mp_tac (inst_ext (Q.INST [`bs` |-> bs] ext_fill) g) >> impl_tac >- (rpt conj_tac >> ext_side rdpat) >>
   disch_then (qx_choose_then st strip_assume_tac) >>
   qpat_x_assum `evaluate (ExtCall _ _ _ _ _, _) = _` (fn th => rewrite_tac[th])) g);
val al_tac = fn k => mp_tac (ISPECL [``3n``, ``B : word64``, k] alignmentTheory.aligned_add_sub_cor) >>
   impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> EVAL_TAC) >> simp[];
fun aw k = qpat_assum `!i. i < 8 ==> B + 256w + _ IN _ /\ _` (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC k th)));
val rd0p = `!y. y < 8 * nw ==> mem_load_byte t.memory t.memaddrs F (B + n2w y) <> NONE`;
val fa_rw = qpat_assum `fa = _` (fn th => rewrite_tac[th]);
val rdx_tac = gen_tac >> strip_tac >> rewrite_tac[write_bytearray_readable] >> TRY fa_rw >>
   rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> qpat_assum rd0p irule >> adiv;
val ne3_tac = gen_tac >> strip_tac >> qpat_assum `!j j'. j < LENGTH allow /\ j' < LENGTH fb ==> _` (qspecl_then [`j`, `i`] mp_tac) >>
   impl_tac >- adiv >> fa_rw >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss [];
fun ba_ne pat = gen_tac >> strip_tac >> rename1 `byte_align (_ + n2w k)` >>
   qpat_assum pat (qspecl_then [`i`, `k`] mp_tac) >> impl_tac >- adiv >>
   TRY fa_rw >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss [];
fun aw3 k = qpat_assum `!i. i < 8 ==> M3 _ = _` (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC k th))) >>
            qpat_assum `!i. i < 8 ==> B + 256w + _ IN _ /\ _` (fn th => assume_tac (CONJUNCT1 (SIMP_RULE (srw_ss()) [] (Q.SPEC k th))));
val parse_side = FIRST [simp run_ss2 >> NO_TAC, red_tac >> NO_TAC, first_assum ACCEPT_TAC,
                        rewrite_tac[file_at_def] >> SIMP_TAC (srw_ss()) [] >> qpat_assum `_.be <=> F` (fn th => rewrite_tac[th]) >>
                          first_assum ACCEPT_TAC,
                        simp[] >> NO_TAC, simp[] >> adiv >> NO_TAC];
val clk3_tac = qpat_x_assum `_ <= ck` mp_tac >> qpat_x_assum `3 * LENGTH fb + 100 <= t.clock` mp_tac >> simp[] >> intLib.ARITH_TAC;
val rep_rd_tac = gen_tac >> strip_tac >> SIMP_TAC (srw_ss()) [] >> qpat_assum `_.be <=> F` (fn th => rewrite_tac[th]) >>
   `B + n2w j + 256w = B + n2w (256 + j)` by (rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss []) >>
   pop_assum SUBST1_TAC >> qpat_assum `!y. y < 8 * nw ==> mem_load_byte M3 _ _ _ <> NONE` irule >> adiv;
val acc_hyp = fn (g as (asl, w)) =>
  let val pa = hd (filter (fn t => (is_eq t andalso same_const (fst (strip_comb (lhs t))) ``parse``) handle _ => false) asl)
      val iv = rand (rhs pa)
      val h = hd (filter (fn t => is_forall t andalso can (find_term (fn x => same_const x ``Accepted``)) t ) asl)
  in mp_tac (SPEC iv (ASSUME h)) g end;
val lc_side = FIRST [
  first_assum ACCEPT_TAC,
  simp[Abbr`sl`, FLOOKUP_UPDATE] >> NO_TAC,
  simp[Abbr`sl`] >> first_assum ACCEPT_TAC,
  simp[Abbr`ra`, Abbr`rl`] >> NO_TAC,
  simp[le64_lt] >> NO_TAC,
  simp[Abbr`sl`] >> NO_TAC];
val fld_tac = TRY (qunabbrev_tac `B`) >> qunabbrev_tac `sl` >> REWRITE_TAC [state_accfupds, combinTheory.K_THM];
val lc_sides = FIRST [
  TRY (qunabbrev_tac `B`) >> lc_side >> NO_TAC,
  fld_tac >> first_assum ACCEPT_TAC,
  fld_tac >> qpat_assum `fa = _` (fn th => rewrite_tac [SYM th]) >> rewrite_tac[file_at_def] >> first_assum ACCEPT_TAC,
  qpat_x_assum `_ <= ck` mp_tac >> qpat_x_assum `_ * (le64 ab 0 + 1) + _ + _ + _ + _ + _ <= t.clock` mp_tac >>
    qunabbrev_tac `sl` >> SIMP_TAC (srw_ss()) [] >> gen_nl >> intLib.ARITH_TAC];

(* main, from the state the program starts in: it reads @args, @allow and @file, and hands @done what nfrun_out says, in the FFI
   state the three fills leave. It assumes the host fills each buffer with the bytes it names, whatever the buffer held; that the
   lengths in @args are those of the allow table and the file; that memory runs from @base to TOPADDR without wrapping, every word
   in it holding a word; that it fits what main lays out; and that the clock covers the run. The machine's float functions are IEEE's.
   vm_prep and vm_fast are any pair that runs the program the file holds, as runner_ok says. *)
Theorem main_runs:

  (t : (64, 'ffi) panSem$state).locals = FEMPTY /\ aligned 3 t.base_addr /\ t.top_addr = t.base_addr + n2w (8 * nw) /\
  w2n t.base_addr + 8 * nw < 18446744073709551616 /\ (!y. y < 8 * nw /\ y MOD 8 = 0 ==> t.base_addr + n2w y IN t.memaddrs) /\
  (!x. x IN t.memaddrs ==> ?w. t.memory x = Word w) /\ t.be = F /\
  core_in t.code /\ nfrun_in t.code /\ host_ok t.ffi.oracle /\
  LENGTH ab = 64 /\ fills t.ffi.oracle «args» ab /\ fills t.ffi.oracle «allow» allow /\ fills t.ffi.oracle «file» fb /\
  le64 ab 48 = LENGTH fb /\ le64 ab 56 = LENGTH allow /\ LENGTH allow < 2 ** 56 /\ LENGTH fb < 2 ** 56 /\
  320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) <= 8 * nw /\ 3 * LENGTH fb + 100 <= t.clock /\
  (!i. parse (args_lims ab) fb = Accepted i ==>
       runner_ok (:'ffi) prepd rc t.code (loaded_prog fb i) (loaded_state fb i (le64 ab 0)) /\
       ~word_bit 2 i.i_modules /\ i.i_io_cap < 2 ** 32 /\ i.i_mem_size < 2 ** 56 /\
       320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) + 8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) +
         8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) + 16 * i.i_code_len <= 8 * nw /\
       (300 + rc + i.i_cap_count + 3 * i.i_io_cap) * (le64 ab 0 + 1) + 2 * i.i_cap_count + i.i_mem_size + 3 * i.i_code_len + 3 * LENGTH fb + 210 <= t.clock) ==>
  ?ffi0 t'. ffi0.oracle = t.ffi.oracle /\
    evaluate (main_body, t) = (FST (main_end (nfrun_out ieee_ops ab allow fb ffi0)), t') /\
    t'.ffi = SND (main_end (nfrun_out ieee_ops ab allow fb ffi0))
Proof
  strip_tac >> qabbrev_tac `B = t.base_addr` >>
  `8 * nw < 18446744073709551616` by (qpat_x_assum `w2n _ + _ < _` mp_tac >> intLib.ARITH_TAC) >>
  qspecl_then [`B`, `nw`, `t.memaddrs`, `t.memory`] mp_tac (Q.GENL [`B`, `nw`, `dm`, `M`] init_rd) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rewrite_tac[main_body_def, GSYM main_load_def] >>
  qmatch_goalsub_abbrev_tac `Seq (Seq _ (ExtCall «args» _ _ _ _)) rest1` >> simp run_ss2 >>
  (* @args *)
  ext_tac `ab : word8 list` `!y. y < 8 * nw ==> mem_load_byte t.memory t.memaddrs F (B + n2w y) <> NONE` `st1` >>
  `aligned 3 (B + 256w)` by al_tac ``256w : word64`` >>
  qpat_assum `_.be <=> F` (fn th => rewrite_tac [th]) >>
  `!i. i < 8 ==> B + 256w + n2w (8 * i) IN t.memaddrs /\
         write_bytearray (B + 256w) ab t.memory t.memaddrs F (B + 256w + n2w (8 * i)) = Word (n2w (le64 ab (8 * i)))` by
    (gen_tac >> strip_tac >> irule fill_word >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp[] >> NO_TAC) >>
     gen_tac >> strip_tac >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
     qpat_assum `!y. y < 8 * nw ==> mem_load_byte t.memory _ _ _ <> NONE` irule >> fs[] >> adiv) >>
  map_every aw [`0`, `6`, `7`] >>
  qunabbrev_tac `rest1` >> qmatch_goalsub_abbrev_tac `Seq (Seq _ (ExtCall «allow» _ _ _ _)) rest2` >>
  simp (mem_load_def :: run_ss2) >>
  (* the checks *)
  qspecl_then [`B`, `8 * nw`, `320`] mp_tac (Q.GENL [`B`, `x`, `y`] lo_off) >>
  impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> adiv) >> simp_tac std_ss [] >> strip_tac >>
  `(n2w (LENGTH fb) : word64) <+ 0x100000000000000w /\ (n2w (LENGTH allow) : word64) <+ 0x100000000000000w` by
    (simp[WORD_LO] >> fs[]) >>
  simp (mem_load_def :: run_ss2) >>
  `B + n2w (8 * nw) + -1w * (B + 320w) = n2w (8 * nw - 320)` by
    (rewrite_tac[GSYM WORD_NEG_MUL, GSYM word_sub_def] >> first_assum ACCEPT_TAC) >>
  `(n2w (LENGTH allow) + 7w) >>> 3 << 3 = (n2w (8 * ((LENGTH allow + 7) DIV 8)) : word64) /\
   (n2w (LENGTH fb) + 7w) >>> 3 << 3 = (n2w (8 * ((LENGTH fb + 7) DIV 8)) : word64)` by (conj_tac >> irule round_w >> adiv) >>
  `~((n2w (8 * nw - 320) : word64) <+ n2w (8 * ((LENGTH allow + 7) DIV 8)) + n2w (8 * ((LENGTH fb + 7) DIV 8)))` by
    (rewrite_tac[word_add_n2w] >> simp[WORD_LO] >> mod_tac >> adiv) >>
  simp (mem_load_def :: run_ss2) >>
  (* @allow and @file *)
  ext_tac `allow : word8 list` `!y. y < 8 * nw ==> mem_load_byte t.memory t.memaddrs F (B + n2w y) <> NONE` `st2` >>
  qunabbrev_tac `rest2` >> qmatch_goalsub_abbrev_tac `Seq (Seq _ (ExtCall «file» _ _ _ _)) rest3` >> simp run_ss2 >>
  ext_tac `fb : word8 list` `!y. y < 8 * nw ==> mem_load_byte t.memory t.memaddrs F (B + n2w y) <> NONE` `st3` >>
  qunabbrev_tac `rest3` >> simp run_ss2 >>
  (* what the fills leave *)
  qabbrev_tac `ra = (LENGTH allow + 7) DIV 8` >> qabbrev_tac `rl = (LENGTH fb + 7) DIV 8` >>
  qabbrev_tac `fa = B + n2w (8 * ra) + 320w` >>
  qabbrev_tac `M3 = write_bytearray fa fb (write_bytearray (B + 320w) allow
                      (write_bytearray (B + 256w) ab t.memory t.memaddrs F) t.memaddrs F) t.memaddrs F` >>
  `fa = B + n2w (320 + 8 * ra)` by (qunabbrev_tac `fa` >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >> simp_tac arith_ss []) >>
  `LENGTH allow <= 8 * ra /\ LENGTH fb <= 8 * rl` by (simp[Abbr`ra`, Abbr`rl`] >> adiv) >>
  qspecl_then [`B`, `nw`, `LENGTH allow`, `ra`, `LENGTH fb`, `rl`] mp_tac (Q.GENL [`B`, `nw`, `alen`, `ra`, `L`, `rl`] prefix_regions) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[Abbr`ra`, Abbr`rl`]) >> strip_tac >>
  `!y. y < 8 * nw ==> mem_load_byte M3 t.memaddrs F (B + n2w y) <> NONE` by
    (qunabbrev_tac `M3` >> rewrite_tac[write_bytearray_readable] >> first_assum ACCEPT_TAC) >>
  `!j. j < LENGTH fb ==> mem_load_byte M3 t.memaddrs F (fa + n2w j) = SOME (EL j fb)` by
    (gen_tac >> strip_tac >> qunabbrev_tac `M3` >> irule write_bytearray_inside >> rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC) >> TRY (red_tac >> NO_TAC) >> rdx_tac) >>
  `!j. j < LENGTH allow ==> mem_load_byte M3 t.memaddrs F (B + 320w + n2w j) = SOME (EL j allow)` by
    (gen_tac >> strip_tac >> qunabbrev_tac `M3` >> irule EQ_TRANS >>
     qexists_tac `mem_load_byte (write_bytearray (B + 320w) allow (write_bytearray (B + 256w) ab t.memory t.memaddrs F) t.memaddrs F)
                    t.memaddrs F (B + 320w + n2w j)` >> conj_tac
     >- (irule write_bytearray_other >> conj_tac >> FIRST [rdx_tac >> NO_TAC, ne3_tac]) >>
     irule write_bytearray_inside >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (red_tac >> NO_TAC) >> rdx_tac) >>
  `!i. i < 8 ==> M3 (B + 256w + n2w (8 * i)) = Word (n2w (le64 ab (8 * i)))` by
    (gen_tac >> strip_tac >> qunabbrev_tac `M3` >>
     irule EQ_TRANS >> qexists_tac `write_bytearray (B + 320w) allow (write_bytearray (B + 256w) ab t.memory t.memaddrs F) t.memaddrs F
                                      (B + 256w + n2w (8 * i))` >> conj_tac
     >- (irule write_bytearray_word >> ba_ne `!i j. i < 8 /\ j < LENGTH fb ==> _`) >>
     irule EQ_TRANS >> qexists_tac `write_bytearray (B + 256w) ab t.memory t.memaddrs F (B + 256w + n2w (8 * i))` >> conj_tac
     >- (irule write_bytearray_word >> ba_ne `!i j. i < 8 /\ j < LENGTH allow ==> _`) >>
     qpat_assum `!i. i < 8 ==> B + 256w + _ IN _ /\ _` (qspec_then `i` mp_tac) >> simp[]) >>
  (* parse *)
  map_every aw3 [`1`, `2`, `3`, `4`, `5`] >>
  (fn g => (mp_tac (INST [``w1:word64`` |-> ``n2w (le64 ab 8) : word64``, ``w2:word64`` |-> ``n2w (le64 ab 16) : word64``,
                         ``w3:word64`` |-> ``n2w (le64 ab 24) : word64``, ``w4:word64`` |-> ``n2w (le64 ab 32) : word64``,
                         ``w5:word64`` |-> ``n2w (le64 ab 40) : word64``] (inst0 call_parse g)) >> impl_tac) g)
  >- (rpt conj_tac >> parse_side) >>
  disch_then (qx_choose_then `ck` strip_assume_tac) >>
  qpat_x_assum `evaluate (DecCall _ _ «parse» _ _, _) = _` (fn th => rewrite_tac[th]) >>
  rewrite_tac[GSYM args_lims_def] >> simp[nfrun_out_def] >>
  Cases_on `parse (args_lims ab) fb` >> simp[parse_code_def]
  >- (rename1 `Rejected er` >> `(n2w (err_num er) : word64) <> 0w` by (Cases_on `er` >> EVAL_TAC) >> simp run_ss2 >>
      `!j. j < 32 ==> mem_load_byte M3 t.memaddrs F (B + 256w + n2w j) <> NONE` by
        (gen_tac >> strip_tac >> rewrite_tac[GSYM WORD_ADD_ASSOC, word_add_n2w] >>
         qpat_assum `!y. y < 8 * nw ==> mem_load_byte M3 _ _ _ <> NONE` irule >> adiv) >>
      (fn g => (mp_tac (INST [``a:word64`` |-> ``B + 256w : word64``] (inst0 call_report g)) >> impl_tac) g)
      >- (rpt conj_tac >> FIRST [simp run_ss2 >> NO_TAC, clk3_tac >> NO_TAC, rep_rd_tac]) >>
      disch_then (fn th => rewrite_tac[th]) >> simp[main_end_def, done_call_def] >>
      qexists_tac `st3` >> simp[] >>
      qmatch_goalsub_abbrev_tac `call_FFI _ _ bytes []` >> Cases_on `call_FFI st3 (ExtCall «done») bytes []` >>
      simp (outcome_def :: run_ss)) >>
  simp run_ss2 >> qmatch_goalsub_abbrev_tac `evaluate (main_load, sl)` >>
  acc_hyp >> impl_tac >- REWRITE_TAC [] >> strip_tac >>
  qspecl_then [`sl`, `nw`, `ra`, `allow`, `le64 ab 0`, `rl`, `fb`, `args_lims ab`, `i`] mp_tac
    (Q.GENL [`s`, `nw`, `ra`, `allow`, `fuel`, `rl`, `fb`, `l`, `i`] (Q.INST [`fo` |-> `fo`] load_correct)) >>
  impl_tac >- (rpt conj_tac >> lc_sides) >>
  disch_then (qx_choose_then `s9` strip_assume_tac) >> qpat_x_assum `evaluate (main_load, _) = _` (fn th => rewrite_tac[th]) >>
  `sl.ffi = st3` by simp[Abbr`sl`] >> qexists_tac `st3` >> fs[]
QED

(* main with fast.pnk, as nfrun runs it. *)
Theorem main_correct:

  (t : (64, 'ffi) panSem$state).locals = FEMPTY /\ aligned 3 t.base_addr /\ t.top_addr = t.base_addr + n2w (8 * nw) /\
  w2n t.base_addr + 8 * nw < 18446744073709551616 /\ (!y. y < 8 * nw /\ y MOD 8 = 0 ==> t.base_addr + n2w y IN t.memaddrs) /\
  (!x. x IN t.memaddrs ==> ?w. t.memory x = Word w) /\ t.be = F /\
  core_in t.code /\ float_in t.code /\ fast_in t.code /\ nfrun_in t.code /\ host_ok t.ffi.oracle /\
  LENGTH ab = 64 /\ fills t.ffi.oracle «args» ab /\ fills t.ffi.oracle «allow» allow /\ fills t.ffi.oracle «file» fb /\
  le64 ab 48 = LENGTH fb /\ le64 ab 56 = LENGTH allow /\ LENGTH allow < 2 ** 56 /\ LENGTH fb < 2 ** 56 /\
  320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) <= 8 * nw /\ 3 * LENGTH fb + 100 <= t.clock /\
  (!i. parse (args_lims ab) fb = Accepted i ==>
       ~word_bit 2 i.i_modules /\ i.i_io_cap < 2 ** 32 /\ i.i_mem_size < 2 ** 56 /\
       320 + 8 * ((LENGTH allow + 7) DIV 8) + 8 * ((LENGTH fb + 7) DIV 8) + 8 * i.i_cap_count + 8 * ((i.i_io_cap + 31) DIV 8) +
         8 * ((i.i_io_cap + 23) DIV 8) + 8 * ((i.i_mem_size + 7) DIV 8) + 16 * i.i_code_len <= 8 * nw /\
       (312 + i.i_cap_count + 3 * i.i_io_cap) * (le64 ab 0 + 1) + 2 * i.i_cap_count + i.i_mem_size + 3 * i.i_code_len + 3 * LENGTH fb + 210 <= t.clock) ==>
  ?ffi0 t'. ffi0.oracle = t.ffi.oracle /\
    evaluate (main_body, t) = (FST (main_end (nfrun_out ieee_ops ab allow fb ffi0)), t') /\
    t'.ffi = SND (main_end (nfrun_out ieee_ops ab allow fb ffi0))
Proof
  strip_tac >>
  qspecl_then [`t`, `nw`, `ab`, `allow`, `fb`, `tbl`, `12`] mp_tac
    (Q.GENL [`t`, `nw`, `ab`, `allow`, `fb`, `prepd`, `rc`] main_runs) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC)
      >- (irule fast_runner >> rpt conj_tac >> first_assum ACCEPT_TAC) >> fs[]) >>
  rewrite_tac[]
QED
