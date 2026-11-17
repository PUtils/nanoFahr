(* float.pnk's operations at the Pancake level: each body computes its mirror in floatOps, by a path-wise run that names every value
   a local is given, opens only the next If or call, and proves the semantics' shift bounds where they arise. *)
Theory floatPan
Ancestors
  panSem panLang vmFloatProg floatWord floatOps floatFuns calls machine real arithmetic words integer
Libs
  preamble wordsLib realLib intLib blastLib vmTacsLib vmLookupLib floatPanLib

val _ = Parse.reveal "abs"; val _ = Parse.temp_clear_overloads_on "abs"; val _ = Parse.temp_overload_on ("abs", ``realax$abs``);
val _ = Parse.temp_clear_overloads_on "**"; val _ = Parse.temp_overload_on ("**", ``arithmetic$EXP``);
val rveq = rpt BasicProvers.VAR_EQ_TAC; val mul_ac = CONV_TAC (AC_CONV (REAL_MUL_ASSOC, REAL_MUL_COMM));
fun show_goal (asl, w) = (print "\n=== FAILED GOAL ===\n"; List.app (fn a => print ("  " ^ term_to_string a ^ "\n")) (rev asl); print ("  ----\n  " ^ term_to_string w ^ "\n"));
fun D tac g = tac g handle e => (show_goal g; raise e);
fun is_real_rel t = (let val (_, args) = strip_comb (dest_neg t handle _ => t) in
  length args = 2 andalso type_of (hd args) = realSyntax.real_ty end) handle _ => false;
val keep_real = rpt (qpat_x_assum `_` (fn th => if is_real_rel (concl th) then NO_TAC else kall_tac th)) ;
val keep_real = fn (asl, w) => ([(filter is_real_rel asl, w)], fn [th] => itlist (fn a => fn th => ADD_ASSUM a th) asl th | _ => raise Match);
val real_cast = RULE_ASSUM_TAC (REWRITE_RULE [GSYM REAL_OF_NUM_LT, GSYM REAL_OF_NUM_LE, GSYM REAL_ADD, GSYM REAL_MUL]) >>
  REWRITE_TAC [GSYM REAL_ADD, GSYM REAL_MUL];
val lin_tac = D (real_cast >> keep_real >> rpt (pop_assum mp_tac) >> REAL_ARITH_TAC);
fun is_num_rel t = (let val t' = dest_neg t handle _ => t in
  (let val (_, args) = strip_comb t' in length args = 2 andalso type_of (hd args) = numSyntax.num andalso
     not (can (find_term (fn x => numSyntax.is_exp x orelse numSyntax.is_mod x orelse numSyntax.is_div x)) t') end)
  orelse (is_disj t' andalso List.all is_num_rel (strip_disj t')) end) handle _ => false;
val keep_num = fn (asl, w) => ([(filter is_num_rel asl, w)], fn [th] => itlist (fn a => fn th => ADD_ASSUM a th) asl th | _ => raise Match);
val nat_tac = D (keep_num >> decide_tac);
val mul_ac2 = simp_tac (srw_ss()) [AC REAL_MUL_ASSOC REAL_MUL_COMM];
val intro = DISCH_THEN (MAP_EVERY assume_tac o CONJUNCTS);
val red_conv = DEPTH_CONV (CHANGED_CONV numLib.REDUCE_CONV);
val nat_tac = D (RULE_ASSUM_TAC (fn th => CONV_RULE red_conv th handle _ => th) >> TRY (CONV_TAC red_conv) >> keep_num >> decide_tac);
(* Linear arithmetic over the natural-number facts, with each nonlinear subterm (a power with a variable exponent, a DIV or MOD
   by a non-numeral, a product of two non-numerals) treated as an opaque variable. *)
fun is_nonlin x =
  (numSyntax.is_exp x andalso not (numSyntax.is_numeral (rand x))) orelse
  ((numSyntax.is_div x orelse numSyntax.is_mod x) andalso not (numSyntax.is_numeral (rand x))) orelse
  (numSyntax.is_mult x andalso not (numSyntax.is_numeral (rand x)) andalso not (numSyntax.is_numeral (rand (rator x))));
fun is_num_rel2 t = (let val t' = dest_neg t handle _ => t in
  (let val (_, args) = strip_comb t' in length args = 2 andalso type_of (hd args) = numSyntax.num end)
  orelse ((is_disj t' orelse is_conj t') andalso List.all is_num_rel2 (strip_disj t' @ strip_conj t')) end) handle _ => false;
val keep_num2 = fn (asl, w) => ([(filter is_num_rel2 asl, w)], fn [th] => itlist (fn a => fn th => ADD_ASSUM a th) asl th | _ => raise Match);
val gen_nonlin = fn (asl, w) =>
  let val ts = op_mk_set aconv (find_terms is_nonlin w)
      val ts = Listsort.sort (fn (a, b) => Int.compare (term_size b, term_size a)) ts
  in MAP_EVERY (fn t => SPEC_TAC (t, genvar numSyntax.num)) ts (asl, w) end;
val nat_tac = D (RULE_ASSUM_TAC (fn th => CONV_RULE red_conv th handle _ => th) >> TRY (CONV_TAC red_conv) >> keep_num2 >>
  rpt (pop_assum mp_tac) >> gen_nonlin >> rpt gen_tac >> decide_tac);


Theorem mant_lt53:
  w2n (mant_w x) < 2 ** 53
Proof
  `mant_w x <+ 1w << 53` by (rw[mant_w_def] >> BBLAST_TAC) >> fs[WORD_LO]
QED

Theorem top_lt:
  0 < k /\ w2n h < 2 ** k /\ k <= 64 ==> w2n (top_w h) < k
Proof
  strip_tac >> Cases_on `h = 0w`
  >- (`top_w 0w = 0w` by EVAL_TAC >> fs[])
  >> drule top_w_log2 >> disch_then SUBST1_TAC >> `0 < w2n h` by (Cases_on `h` >> fs[]) >>
  drule log2_bounds >> strip_tac >> `LOG 2 (w2n h) < k` by (CCONTR_TAC >> `2 ** k <= 2 ** LOG 2 (w2n h)` by (irule EXP_BASE_LEQ_MONO_IMP >> nat_tac) >> nat_tac) >>
  `LOG 2 (w2n h) < 2 ** 64` by nat_tac >> simp[]
QED

(* fmul's high word is below 2^42, so its top bit is at most 41 and the funnel shift's amounts lie in 2..63. *)
Theorem fmul_hi_bounds:
  let H = (n2w ((w2n (mant_w x) * w2n (mant_w y)) DIV 2 ** 64) : word64) in
  ~(64 <= w2n (top_w H + 2w)) /\ ~(64 <= w2n (64w - (top_w H + 2w))) /\ w2n (top_w H) < 42
Proof
  rewrite_tac[LET_THM] >> BETA_TAC >> qabbrev_tac `H = (n2w ((w2n (mant_w x) * w2n (mant_w y)) DIV 2 ** 64) : word64)` >>
  `w2n H < 2 ** 42` by
    (qunabbrev_tac `H` >> assume_tac (Q.INST [`x` |-> `x`] mant_lt53) >> assume_tac (Q.INST [`x` |-> `y`] mant_lt53) >>
     qabbrev_tac `A = w2n (mant_w x)` >> qabbrev_tac `B = w2n (mant_w y)` >>
     `A * B <= (2 ** 53 - 1) * (2 ** 53 - 1)` by (irule LESS_MONO_MULT2 >> nat_tac) >>
     `A * B < 2 ** 106` by (pop_assum mp_tac >> CONV_TAC (LAND_CONV (RAND_CONV EVAL)) >> nat_tac) >>
     `(A * B) DIV 2 ** 64 < 2 ** 42` by (simp_tac (srw_ss()) [DIV_LT_X] >> nat_tac) >>
     `(A * B) DIV 2 ** 64 < 2 ** 64` by nat_tac >>
     `w2n (n2w ((A * B) DIV 2 ** 64) : word64) = (A * B) DIV 2 ** 64` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
     asm_rewrite_tac[]) >>
  `w2n (top_w H) < 42` by (irule top_lt >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp_tac (srw_ss()) []) >>
  qabbrev_tac `L = w2n (top_w H)` >> `top_w H = n2w L` by simp[Abbr `L`] >> pop_assum SUBST1_TAC >> rewrite_tac[word_add_n2w] >>
  `w2n (n2w (L + 2) : word64) = L + 2` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  `(64w : word64) - n2w (L + 2) = n2w (64 - (L + 2))` by (irule wl_sub >> nat_tac) >>
  `w2n (n2w (64 - (L + 2)) : word64) = 64 - (L + 2)` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >>
  asm_rewrite_tac[] >> nat_tac
QED

Theorem sh62:
  (l : word64) <+ 63w ==> ~(64 <= w2n (62w - l))
Proof
  Cases_on `l` >> rename1 `n < dimword _` >> strip_tac >> `n < 63` by (fs[dimword_64] >> rfs[WORD_LO]) >>
  `(62w : word64) - n2w n = n2w (62 - n)` by (irule wl_sub >> nat_tac) >>
  `w2n (n2w (62 - n) : word64) = 62 - n` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> nat_tac) >> asm_rewrite_tac[] >> nat_tac
QED

Definition lowbits_def:
  lowbits (v : word64) (n : num) = v && ((1w << n) - 1w)
End

(* The mask test in simp's normal form, as one opaque term: simp's word arithmetic grinds on it otherwise. *)
Theorem lowbits_intro:
  v && 1w << n + -1w = lowbits v n
Proof
  rewrite_tac[lowbits_def] >> simp_tac (srw_ss()) []
QED

Theorem alu_mulhu:
  alu_eval Mulhu x y = n2w ((w2n x * w2n y) DIV 2 ** 64)
Proof
  rewrite_tac[machineTheory.alu_eval_def]
QED

(* The call lemmas with their arguments renamed, so that none is taken for a variable of the caller. *)
val rn = fn th => fn vs => INST (map (fn (a, b) => mk_var (a, ``:word64``) |-> mk_var (b, ``:word64``)) vs) th;
val c_mant = rn call_mant [("x", "za0")]; val c_expo = rn call_expo [("x", "za0")]; val c_top = rn call_top [("x", "za0")];
val c_shr = rn call_shr_jam [("v", "za0"), ("d", "za1")]; val c_mulhu = rn call_mulhu [("x", "za0"), ("y", "za1")];
val c_rnd64 = rn call_rnd_64 [("s", "za0"), ("j", "za1"), ("yb", "za2")];

val fin_tac = simp[panSemTheory.state_component_equality] >> unabbrev_all_tac >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [alu_mulhu, lowbits_def]) >>
  simp[fmul_w_def, LET_THM, alu_mulhu, lowbits_def] >> split_tac [alu_mulhu, lowbits_def] >> TRY decide_tac >>
  TRY (fs[WORD_LS, WORD_LO] >> NO_TAC) >> TRY (imp_res_tac sh62 >> fs[GREATER_EQ] >> NO_TAC);

Theorem fmul_correct:
  float_in t.code /\ core_in t.code /\ 9 <= t.clock /\ t.locals = FEMPTY |+ («x», ValWord x) |+ («y», ValWord y) ==>
   ?ck. evaluate (fmul_body, t) = (SOME (Return (ValWord (fmul_w x y))), t with <| locals := FEMPTY; clock := ck |>) /\
        t.clock <= ck + 9 /\ ck <= t.clock
Proof
  rpt strip_tac >> rewrite_tac[fmul_body_def] >> qabbrev_tac `FW = fmul_w x y` >>
  prun_tac [c_mant, c_expo, c_mulhu, c_top, c_shr, c_rnd64] [alu_mulhu, lowbits_intro]
    [sh62, alu_mulhu, lowbits_intro, SIMP_RULE (srw_ss()) [] (SIMP_RULE std_ss [LET_THM] fmul_hi_bounds)] >>
  fin_tac
QED

val lookup_fmul = save_thm ("lookup_fmul", lookup_from float_in_def float_code_def "fmul");

Theorem call_fmul:
  float_in t.code /\ core_in t.code /\ 10 <= t.clock /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord y) ==>
  ?ck. ck < t.clock /\ t.clock <= ck + 10 /\
    evaluate (DecCall rt One «fmul» [e1; e2] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (fmul_w x y)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («x», ValWord x) |+ («y», ValWord y)`] fmul_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >> qexists_tac `ck` >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_fmul >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

(* ---- The other loop-free operations ---- *)

Theorem sh_msb:
  ~word_msb (m : word64) ==> ~(64 <= w2n (62w - top_w m))
Proof
  strip_tac >> irule sh62 >> `w2n (top_w m) < 63` by (irule top_lt >> `m <+ 1w << 63` by (pop_assum mp_tac >> BBLAST_TAC) >> fs[WORD_LO]) >> fs[WORD_LO]
QED

Theorem ftos_sh:
  ~(64 <= w2n (62w - top_w (mant_w x)))
Proof
  irule sh_msb >> rw[mant_w_def] >> BBLAST_TAC
QED

Theorem ftoi_sh1:
  (e : word64) <+ 1075w /\ ~(e <+ 1023w) ==> ~(64 <= w2n (1075w - e))
Proof
  strip_tac >> `1075w - e <+ 64w` by (rpt (pop_assum mp_tac) >> BBLAST_TAC) >> fs[WORD_LO]
QED

Theorem ftoi_sh2:
  ~((e : word64) <+ 1075w) /\ e <+ 1086w ==> ~(64 <= w2n (e - 1075w))
Proof
  strip_tac >> `e - 1075w <+ 64w` by (rpt (pop_assum mp_tac) >> BBLAST_TAC) >> fs[WORD_LO]
QED

Theorem fadd_sh:
  (jj : word64) <+ 1w << 54 ==> ~(64 <= w2n (62w - top_w jj))
Proof
  strip_tac >> irule sh62 >> `w2n (top_w jj) < 54` by (irule top_lt >> fs[WORD_LO]) >> fs[WORD_LO]
QED

Theorem lsl52:
  (1w : word64) << (k + 52) = 0x10000000000000w << k
Proof
  ONCE_REWRITE_TAC[ADD_COMM] >> rewrite_tac[GSYM LSL_ADD] >> EVAL_TAC
QED

Theorem stof_mask:
  ((x : word64) << k && 0x7FFFFFw << k) && 0xFFFFFFFFw << k = x << k && 0x7FFFFFw << k
Proof
  rewrite_tac[LSL_BITWISE, WORD_AND_ASSOC] >> `0x7FFFFFw && 0xFFFFFFFFw = 0x7FFFFFw : word64` by EVAL_TAC >> asm_rewrite_tac[]
QED

val c_rnd32 = rn call_rnd_32 [("s", "za0"), ("j", "za1"), ("yb", "za2")];
val lems = [c_mant, c_expo, c_top, c_shr, c_rnd64, c_rnd32];
fun norm th = SIMP_RULE (srw_ss()) [] th;
val facts = [lowbits_intro, sh62, norm ftos_sh, norm ftoi_sh1, norm ftoi_sh2, norm fadd_sh];
(* A shift check is proved from the facts, or, for a value with its top bit clear, by bit-blasting. *)
val prover = (shb_prove facts >> NO_TAC) ORELSE (expand_tac >> fs[GREATER_EQ] >> (irule sh_msb ORELSE irule (norm sh_msb)) >> BBLAST_TAC);
fun run_body body mirror defs = rpt strip_tac >> rewrite_tac[body] >> qabbrev_tac `FW = ^mirror` >>
  prun_gen lems [lowbits_intro] prover >>
  simp[panSemTheory.state_component_equality] >> unabbrev_all_tac >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [lowbits_def]) >>
  simp(LET_THM :: lowbits_def :: lsl52 :: defs) >> split_tac [lowbits_def, lsl52] >> TRY decide_tac >>
  TRY (fs[WORD_LS, WORD_LO] >> NO_TAC) >> TRY (imp_res_tac sh62 >> fs[GREATER_EQ] >> NO_TAC);

Theorem fadd_correct:
  float_in t.code /\ core_in t.code /\ 9 <= t.clock /\ t.locals = FEMPTY |+ («x», ValWord x) |+ («y», ValWord y) ==>
   ?ck. evaluate (fadd_body, t) = (SOME (Return (ValWord (fadd_w x y))), t with <| locals := FEMPTY; clock := ck |>) /\
        t.clock <= ck + 9 /\ ck <= t.clock
Proof
  run_body fadd_body_def ``fadd_w x y`` [fadd_w_def, fadd_core_w_def]
QED

Theorem fitof_correct:
  float_in t.code /\ core_in t.code /\ 9 <= t.clock /\ t.locals = FEMPTY |+ («x», ValWord x) ==>
   ?ck. evaluate (fitof_body, t) = (SOME (Return (ValWord (fitof_w x))), t with <| locals := FEMPTY; clock := ck |>) /\
        t.clock <= ck + 9 /\ ck <= t.clock
Proof
  run_body fitof_body_def ``fitof_w x`` [fitof_w_def]
QED

Theorem ftos_correct:
  float_in t.code /\ core_in t.code /\ 9 <= t.clock /\ t.locals = FEMPTY |+ («x», ValWord x) ==>
   ?ck. evaluate (ftos_body, t) = (SOME (Return (ValWord (ftos_w x))), t with <| locals := FEMPTY; clock := ck |>) /\
        t.clock <= ck + 9 /\ ck <= t.clock
Proof
  run_body ftos_body_def ``ftos_w x`` [ftos_w_def]
QED

Theorem stof_correct:
  float_in t.code /\ core_in t.code /\ 9 <= t.clock /\ t.locals = FEMPTY |+ («x», ValWord x) ==>
   ?ck. evaluate (stof_body, t) = (SOME (Return (ValWord (stof_w x))), t with <| locals := FEMPTY; clock := ck |>) /\
        t.clock <= ck + 9 /\ ck <= t.clock
Proof
  run_body stof_body_def ``stof_w x`` [stof_w_def, stof_mask]
QED

Theorem fcmp_correct:
  float_in t.code /\ core_in t.code /\ 9 <= t.clock /\ t.locals = FEMPTY |+ («op», ValWord op) |+ («x», ValWord x) |+ («y», ValWord y) ==>
   ?ck. evaluate (fcmp_body, t) = (SOME (Return (ValWord (fcmp_w op x y))), t with <| locals := FEMPTY; clock := ck |>) /\
        t.clock <= ck + 9 /\ ck <= t.clock
Proof
  run_body fcmp_body_def ``fcmp_w op x y`` [fcmp_w_def]
QED

Theorem ftoi_correct:
  float_in t.code /\ core_in t.code /\ 9 <= t.clock /\ t.locals = FEMPTY |+ («x», ValWord x) ==>
   ?ck. evaluate (ftoi_body, t) = (SOME (Return (ValWord (ftoi_w x))), t with <| locals := FEMPTY; clock := ck |>) /\
        t.clock <= ck + 9 /\ ck <= t.clock
Proof
  run_body ftoi_body_def ``ftoi_w x`` [ftoi_w_def]
QED

val lookup_fadd = save_thm ("lookup_fadd", lookup_from float_in_def float_code_def "fadd");

Theorem call_fadd:
  float_in t.code /\ core_in t.code /\ 10 <= t.clock /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord y) ==>
  ?ck. ck < t.clock /\ t.clock <= ck + 10 /\
    evaluate (DecCall rt One «fadd» [e1; e2] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (fadd_w x y)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («x», ValWord x) |+ («y», ValWord y)`] fadd_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >> qexists_tac `ck` >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_fadd >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

val lookup_fitof = save_thm ("lookup_fitof", lookup_from float_in_def float_code_def "fitof");

Theorem call_fitof:
  float_in t.code /\ core_in t.code /\ 10 <= t.clock /\ eval t e1 = SOME (ValWord x) ==>
  ?ck. ck < t.clock /\ t.clock <= ck + 10 /\
    evaluate (DecCall rt One «fitof» [e1] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (fitof_w x)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («x», ValWord x)`] fitof_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >> qexists_tac `ck` >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_fitof >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

val lookup_ftos = save_thm ("lookup_ftos", lookup_from float_in_def float_code_def "ftos");

Theorem call_ftos:
  float_in t.code /\ core_in t.code /\ 10 <= t.clock /\ eval t e1 = SOME (ValWord x) ==>
  ?ck. ck < t.clock /\ t.clock <= ck + 10 /\
    evaluate (DecCall rt One «ftos» [e1] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (ftos_w x)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («x», ValWord x)`] ftos_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >> qexists_tac `ck` >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_ftos >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

val lookup_stof = save_thm ("lookup_stof", lookup_from float_in_def float_code_def "stof");

Theorem call_stof:
  float_in t.code /\ core_in t.code /\ 10 <= t.clock /\ eval t e1 = SOME (ValWord x) ==>
  ?ck. ck < t.clock /\ t.clock <= ck + 10 /\
    evaluate (DecCall rt One «stof» [e1] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (stof_w x)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («x», ValWord x)`] stof_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >> qexists_tac `ck` >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_stof >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

val lookup_fcmp = save_thm ("lookup_fcmp", lookup_from float_in_def float_code_def "fcmp");

Theorem call_fcmp:
  float_in t.code /\ core_in t.code /\ 10 <= t.clock /\ eval t e1 = SOME (ValWord op) /\ eval t e2 = SOME (ValWord x) /\ eval t e3 = SOME (ValWord y) ==>
  ?ck. ck < t.clock /\ t.clock <= ck + 10 /\
    evaluate (DecCall rt One «fcmp» [e1; e2; e3] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (fcmp_w op x y)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («op», ValWord op) |+ («x», ValWord x) |+ («y», ValWord y)`] fcmp_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >> qexists_tac `ck` >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_fcmp >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

val lookup_ftoi = save_thm ("lookup_ftoi", lookup_from float_in_def float_code_def "ftoi");

Theorem call_ftoi:
  float_in t.code /\ core_in t.code /\ 10 <= t.clock /\ eval t e1 = SOME (ValWord x) ==>
  ?ck. ck < t.clock /\ t.clock <= ck + 10 /\
    evaluate (DecCall rt One «ftoi» [e1] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (ftoi_w x)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («x», ValWord x)`] ftoi_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >> qexists_tac `ck` >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_ftoi >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

(* ---- The loops of fdiv and fsqrt, and the two operations ---- *)

val is_while = fn th => (let val l = lhs (concl (SPEC_ALL th))
                          in can (find_term (fn t => is_const t andalso fst (dest_const t) = "While")) l end) handle _ => false;
val while_def = LIST_CONJ (filter is_while (CONJUNCTS evaluate_def));
val ev_nowhile = LIST_CONJ (filter (not o is_while) (CONJUNCTS evaluate_def));
val loop_ss = ev_nowhile :: tl run_ss;
fun loop_of def = find_term (fn t => (let val (f, _) = strip_comb t in is_const f andalso fst (dest_const f) = "While" end) handle _ => false)
                    (rhs (concl def));
val qdiv_while_def = new_definition ("qdiv_while_def", mk_eq (mk_var ("qdiv_while", type_of (loop_of qdiv_body_def)), loop_of qdiv_body_def));
Theorem suc_m1:
  n2w (SUC n) + -1w = (n2w n : word64)
Proof
  simp[ADD1, GSYM word_add_n2w]
QED
(* The induction hypothesis, for the state the loop is next run in. *)
fun ih_tac loopc (g as (asl, w)) =
  let val e = find_term (fn t => (let val (f, a) = dest_comb t
                                  in fst (dest_const f) = "evaluate" andalso fst (pairSyntax.dest_pair a) ~~ loopc end) handle _ => false) w
  in first_x_assum (qspec_then [ANTIQUOTE (snd (pairSyntax.dest_pair (rand e)))] mp_tac) g end;
Theorem qdiv_while_correct:
  !n s q rm. n <= 62 /\ n <= s.clock /\
   FLOOKUP s.locals «i» = SOME (ValWord (n2w n)) /\ FLOOKUP s.locals «my» = SOME (ValWord my) /\
   FLOOKUP s.locals «q» = SOME (ValWord q) /\ FLOOKUP s.locals «rem» = SOME (ValWord rm) ==>
   ?lc. evaluate (qdiv_while, s) = (NONE, s with <| locals := lc; clock := s.clock - n |>) /\
        FLOOKUP lc «q» = SOME (ValWord (FST (qdiv_loop n q rm my))) /\ FLOOKUP lc «rem» = SOME (ValWord (SND (qdiv_loop n q rm my))) /\
        (!v. v <> «i» /\ v <> «rem» /\ v <> «q» ==> FLOOKUP lc v = FLOOKUP s.locals v)
Proof
  Induct_on `n`
  >- (rpt strip_tac >> simp[qdiv_while_def] >> simp[Once while_def] >> simp loop_ss >>
      qexists_tac `s.locals` >> simp[panSemTheory.state_component_equality, qdiv_loop_def]) >>
  rpt strip_tac >> `n2w (SUC n) <> (0w : word64) /\ s.clock <> 0` by simp[] >>
  simp[qdiv_while_def] >> simp[Once while_def] >> simp (dec_clock_def :: suc_m1 :: loop_ss) >> rewrite_tac[GSYM qdiv_while_def] >>
  simp[qdiv_loop_def] >> Cases_on `my <=+ rm` >> fs[WORD_HIGHER_EQ] >>
  simp (dec_clock_def :: flag :: GSYM WORD_NOT_LOWER_EQUAL :: loop_ss) >> ih_tac ``qdiv_while`` >> simp[FLOOKUP_UPDATE] >>
  TRY (disch_then (qspecl_then [`(q << 1) || 1w`, `(rm - my) << 1`] mp_tac)) >>
  TRY (disch_then (qspecl_then [`q << 1`, `rm << 1`] mp_tac)) >> simp[] >>
  disch_then (qx_choose_then `lc'` strip_assume_tac) >> qexists_tac `lc'` >>
  fs[panSemTheory.state_component_equality, FLOOKUP_UPDATE, ADD1]
QED

fun find_eval loopc w = find_term (fn t => (let val (f, a) = dest_comb t
                                  in fst (dest_const f) = "evaluate" andalso fst (pairSyntax.dest_pair a) ~~ loopc end) handle _ => false) w;
fun loop_tac lemma n rest loopc (g as (asl, w)) =
  let val st = snd (pairSyntax.dest_pair (rand (find_eval loopc w)))
  in (mp_tac (SPECL (n :: st :: rest) lemma) >> impl_tac >- simp[FLOOKUP_UPDATE] >> disch_then (qx_choose_then `lc` strip_assume_tac)) g end;
Theorem qdiv_correct:
  t.locals = FEMPTY |+ («mx», ValWord mx) |+ («my», ValWord my) /\ 62 <= t.clock ==>
  evaluate (qdiv_body, t) = (SOME (Return (ValWord (qdiv_w mx my))), t with <| locals := FEMPTY; clock := t.clock - 62 |>)
Proof
  strip_tac >> rewrite_tac[qdiv_body_def, GSYM qdiv_while_def] >> simp loop_ss >>
  loop_tac qdiv_while_correct ``62:num`` [``0w:word64``, ``mx:word64``] ``qdiv_while`` >>
  qpat_x_assum `evaluate (qdiv_while, _) = _` (fn th => rewrite_tac[th]) >> simp (flag :: loop_ss) >>
  Cases_on `qdiv_loop 62 0w mx my` >> fs[qdiv_w_def] >> rw[] >> simp (flag :: panSemTheory.state_component_equality :: loop_ss)
QED

val qsqrt_while_def = new_definition ("qsqrt_while_def", mk_eq (mk_var ("qsqrt_while", type_of (loop_of qsqrt_body_def)), loop_of qsqrt_body_def));
Theorem qsqrt_sh:
  !n. n < 60 ==> 33w <=+ (n2w n : word64) ==> ~(w2n ((n2w n << 1) - 66w : word64) >= 64)
Proof
  rpt (CONV_TAC (numLib.BOUNDED_FORALL_CONV EVAL) >> rewrite_tac[]) >> simp[]
QED
Theorem flookup_res_var:
  FLOOKUP (res_var l (n, x)) k = if k = n then x else FLOOKUP l k
Proof
  Cases_on `x` >> rw[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
QED
Theorem qsqrt_while_correct:
  !n s rm root. n <= 60 /\ n <= s.clock /\
   FLOOKUP s.locals «i» = SOME (ValWord (n2w n)) /\ FLOOKUP s.locals «m» = SOME (ValWord m) /\
   FLOOKUP s.locals «rem» = SOME (ValWord rm) /\ FLOOKUP s.locals «root» = SOME (ValWord root) ==>
   ?lc. evaluate (qsqrt_while, s) = (NONE, s with <| locals := lc; clock := s.clock - n |>) /\
        FLOOKUP lc «rem» = SOME (ValWord (FST (qsqrt_loop n rm root m))) /\ FLOOKUP lc «root» = SOME (ValWord (SND (qsqrt_loop n rm root m))) /\
        (!v. v <> «i» /\ v <> «rem» /\ v <> «root» ==> FLOOKUP lc v = FLOOKUP s.locals v)
Proof
  Induct_on `n`
  >- (rpt strip_tac >> simp[qsqrt_while_def] >> simp[Once while_def] >> simp loop_ss >>
      qexists_tac `s.locals` >> simp[panSemTheory.state_component_equality, qsqrt_loop_def]) >>
  rpt strip_tac >> `n2w (SUC n) <> (0w : word64) /\ s.clock <> 0 /\ n < 60` by simp[] >>
  drule qsqrt_sh >> strip_tac >>
  simp[qsqrt_while_def] >> simp[Once while_def] >> simp (dec_clock_def :: suc_m1 :: loop_ss) >> rewrite_tac[GSYM qsqrt_while_def] >>
  simp[qsqrt_loop_def, LET_THM] >> Cases_on `33w <=+ (n2w n : word64)` >> fs[WORD_HIGHER_EQ] >>
  simp (dec_clock_def :: flag :: GSYM WORD_NOT_LOWER_EQUAL :: loop_ss) >> small_if_tac >>
  simp (dec_clock_def :: flag :: GSYM WORD_NOT_LOWER_EQUAL :: loop_ss) >> ih_tac ``qsqrt_while`` >> simp[FLOOKUP_UPDATE, flookup_res_var] >>
  disch_then (qx_choose_then `lc'` strip_assume_tac) >> qexists_tac `lc'` >>
  fs[panSemTheory.state_component_equality, FLOOKUP_UPDATE, flookup_res_var, ADD1] >> rw[]
QED

Theorem qsqrt_correct:
  t.locals = FEMPTY |+ («m», ValWord m) /\ 60 <= t.clock ==>
  evaluate (qsqrt_body, t) = (SOME (Return (ValWord (qsqrt_w m))), t with <| locals := FEMPTY; clock := t.clock - 60 |>)
Proof
  strip_tac >> rewrite_tac[qsqrt_body_def, GSYM qsqrt_while_def] >> simp loop_ss >>
  loop_tac qsqrt_while_correct ``60:num`` [``0w:word64``, ``0w:word64``] ``qsqrt_while`` >>
  qpat_x_assum `evaluate (qsqrt_while, _) = _` (fn th => rewrite_tac[th]) >> simp (flag :: loop_ss) >>
  Cases_on `qsqrt_loop 60 0w 0w m` >> fs[qsqrt_w_def] >> rw[] >> simp (flag :: panSemTheory.state_component_equality :: loop_ss)
QED
val lookup_qdiv = save_thm ("lookup_qdiv", lookup_from float_in_def float_code_def "qdiv");
val lookup_qsqrt = save_thm ("lookup_qsqrt", lookup_from float_in_def float_code_def "qsqrt");
Theorem call_qdiv:
  float_in t.code /\ 63 <= t.clock /\ eval t e1 = SOME (ValWord za0) /\ eval t e2 = SOME (ValWord za1) ==>
  evaluate (DecCall rt One «qdiv» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (qdiv_w za0 za1)) (t with clock := t.clock - 63)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («mx», ValWord za0) |+ («my», ValWord za1)`, `mx` |-> `za0`, `my` |-> `za1`] qdiv_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_qdiv >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED
Theorem call_qsqrt:
  float_in t.code /\ 61 <= t.clock /\ eval t e = SOME (ValWord za0) ==>
  evaluate (DecCall rt One «qsqrt» [e] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (qsqrt_w za0)) (t with clock := t.clock - 61)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («m», ValWord za0)`, `m` |-> `za0`] qsqrt_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_qsqrt >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

Theorem sh52l:
  (l : word64) <+ 53w ==> ~(64 <= w2n (52w - l))
Proof
  Cases_on `l` >> rename1 `n < dimword _` >> strip_tac >> `n < 53` by (fs[dimword_64] >> rfs[WORD_LO]) >>
  `(52w : word64) - n2w n = n2w (52 - n)` by (irule wl_sub >> simp[]) >>
  `w2n (n2w (52 - n) : word64) = 52 - n` by (rewrite_tac[w2n_n2w] >> irule LESS_MOD >> simp_tac (srw_ss()) [] >> decide_tac) >> asm_rewrite_tac[] >> decide_tac
QED
Theorem sh52:
  ~(64 <= w2n (52w - top_w (mant_w x)))
Proof
  irule sh52l >> `w2n (top_w (mant_w x)) < 53` by (irule top_lt >> simp[mant_lt53]) >> fs[WORD_LO]
QED
val c_qdiv = rn call_qdiv []; val c_qsqrt = rn call_qsqrt [];
val lems = lems @ [c_qdiv, c_qsqrt];
val facts = facts @ [norm sh52];
val prover = (shb_prove facts >> NO_TAC) ORELSE (expand_tac >> fs[GREATER_EQ] >> (irule sh_msb ORELSE irule (norm sh_msb)) >> BBLAST_TAC);
fun run_body0 defs = prun_gen lems [lowbits_intro] prover >>
  simp[panSemTheory.state_component_equality] >> unabbrev_all_tac >>
  RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) [lowbits_def]) >>
  simp(LET_THM :: lowbits_def :: lsl52 :: defs) >> split_tac [lowbits_def, lsl52] >> TRY decide_tac >>
  TRY (fs[WORD_LS, WORD_LO] >> NO_TAC) >> TRY (imp_res_tac sh62 >> fs[GREATER_EQ] >> NO_TAC);
Theorem fdiv_correct:
  float_in t.code /\ core_in t.code /\ 75 <= t.clock /\ t.locals = FEMPTY |+ («x», ValWord x) |+ («y», ValWord y) ==>
   ?ck. evaluate (fdiv_body, t) = (SOME (Return (ValWord (fdiv_w x y))), t with <| locals := FEMPTY; clock := ck |>) /\
        t.clock <= ck + 75 /\ ck <= t.clock
Proof
  rpt strip_tac >> rewrite_tac[fdiv_body_def] >> qabbrev_tac `FW = fdiv_w x y` >> run_body0 [fdiv_w_def]
QED
Theorem fsqrt_correct:
  float_in t.code /\ core_in t.code /\ 70 <= t.clock /\ t.locals = FEMPTY |+ («x», ValWord x) ==>
   ?ck. evaluate (fsqrt_body, t) = (SOME (Return (ValWord (fsqrt_w x))), t with <| locals := FEMPTY; clock := ck |>) /\
        t.clock <= ck + 70 /\ ck <= t.clock
Proof
  rpt strip_tac >> rewrite_tac[fsqrt_body_def] >> qabbrev_tac `FW = fsqrt_w x` >> run_body0 [fsqrt_w_def]
QED

val lookup_fdiv = save_thm ("lookup_fdiv", lookup_from float_in_def float_code_def "fdiv");
val lookup_fsqrt = save_thm ("lookup_fsqrt", lookup_from float_in_def float_code_def "fsqrt");

Theorem call_fdiv:
  float_in t.code /\ core_in t.code /\ 76 <= t.clock /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord y) ==>
  ?ck. ck < t.clock /\ t.clock <= ck + 76 /\
    evaluate (DecCall rt One «fdiv» [e1; e2] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (fdiv_w x y)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («x», ValWord x) |+ («y», ValWord y)`] fdiv_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >> qexists_tac `ck` >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_fdiv >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

Theorem call_fsqrt:
  float_in t.code /\ core_in t.code /\ 71 <= t.clock /\ eval t e1 = SOME (ValWord x) ==>
  ?ck. ck < t.clock /\ t.clock <= ck + 71 /\
    evaluate (DecCall rt One «fsqrt» [e1] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (fsqrt_w x)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («x», ValWord x)`] fsqrt_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> fs[dec_clock_def] >> qexists_tac `ck` >> simp[] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[listTheory.OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_fsqrt >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED
