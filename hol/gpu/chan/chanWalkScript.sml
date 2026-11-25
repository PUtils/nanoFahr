(* chan.pnk's walks over a loaded kernel's tree: ecells and scells count its cells (gpuChannel's exp_cells and stmt_cells), and
   srank its rank under the dispatch's bounds, held at a cap (gpuMachine's srank). Each by induction on the tree, as gpuRep's exp_at
   and stmt_at lay it out. *)
Theory chanWalk
Ancestors
  panSem panLang gpuMachine gpuRep gpuChannel gpuChanSpec chanProg
Libs
  preamble wordsLib gpuTacsLib chanTacsLib

val pss = run_ss @ [panSemTheory.eval_def, mem_load_def, flatten_def];

Theorem chan_lookup:
  chan_in c ==>
  FLOOKUP c «ecells» = SOME ([(«a», One)], ecells_body, One) /\
  FLOOKUP c «scells» = SOME ([(«a», One)], scells_body, One) /\
  FLOOKUP c «srank» = SOME ([(«a», One); («bd», One); («nb», One); («c», One)], srank_body, One)
Proof
  rw[chan_in_def] >> first_x_assum irule >> simp[chan_code_def]
QED

Theorem fcall_ret[local]:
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

(* ---- ecells ---- *)

Definition ecells_pre_def:
  ecells_pre ro a e (t : (64, 'ffi) panSem$state) <=>
    exp_at t.memory ro a e /\ ro SUBSET t.memaddrs /\ chan_in t.code /\ t.locals = FEMPTY |+ («a», ValWord a) /\
    exp_cells e <= t.clock
End

Definition ecells_post_def:
  ecells_post e (t : (64, 'ffi) panSem$state) res t' <=>
    ?ck. t.clock - exp_cells e <= ck /\ ck <= t.clock /\
         res = SOME (Return (ValWord (n2w (exp_cells e)))) /\ t' = t with <|locals := FEMPTY; clock := ck|>
End

Theorem call_ecells_of:
  (!a (t : (64, 'ffi) panSem$state). ecells_pre ro a e t ==> ecells_post e t (FST (evaluate (ecells_body, t))) (SND (evaluate (ecells_body, t)))) ==>
  !a (t : (64, 'ffi) panSem$state) e1 rt p1.
    exp_at t.memory ro a e /\ ro SUBSET t.memaddrs /\ chan_in t.code /\ eval t e1 = SOME (ValWord a) /\ exp_cells e < t.clock ==>
    ?ck. t.clock - exp_cells e - 1 <= ck /\ ck < t.clock /\
      evaluate (DecCall rt One «ecells» [e1] p1, t) =
        (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
          (evaluate (p1, set_var rt (ValWord (n2w (exp_cells e))) (t with <|clock := ck|>)))
Proof
  rpt strip_tac >> drule chan_lookup >> strip_tac >>
  first_x_assum (qspecl_then [`a`, `dec_clock t with locals := FEMPTY |+ («a», ValWord a)`] mp_tac) >>
  impl_tac >- fs[ecells_pre_def, dec_clock_def] >>
  Cases_on `evaluate (ecells_body, dec_clock t with locals := FEMPTY |+ («a», ValWord a))` >>
  simp[ecells_post_def] >> strip_tac >> qexists_tac `ck` >> fs[dec_clock_def] >>
  irule fcall_ret >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >> gvs[]
QED

val css = [SUBSET_DEF, mem_load_def, flatten_def] @ pss;

Theorem ecells_correct:
  !e a (t : (64, 'ffi) panSem$state). ecells_pre ro a e t ==> ecells_post e t (FST (evaluate (ecells_body, t))) (SND (evaluate (ecells_body, t)))
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  rpt (first_x_assum (fn th => if is_forall (concl th) then assume_tac (MATCH_MP call_ecells_of th) else NO_TAC)) >>
  qpat_x_assum `ecells_pre _ _ _ _` (strip_assume_tac o REWRITE_RULE [ecells_pre_def, exp_at_def, cell_def, SUBSET_DEF]) >>
  fs[exp_cells_def] >> simp([ecells_body_def] @ pss) >>
  TRY (simp[ecells_post_def, exp_cells_def] >> qexists_tac `t.clock` >> simp[state_component_equality] >> NO_TAC) >>
  ctac [] css >> simp[ecells_post_def, exp_cells_def, word_add_n2w, state_component_equality]
QED

Theorem call_ecells = GEN_ALL (MATCH_MP call_ecells_of (Q.SPEC `e` ecells_correct));

(* ---- scells ---- *)

Definition scells_pre_def:
  scells_pre ro a s (t : (64, 'ffi) panSem$state) <=>
    stmt_at t.memory ro a s /\ ro SUBSET t.memaddrs /\ chan_in t.code /\ t.locals = FEMPTY |+ («a», ValWord a) /\
    stmt_cells s <= t.clock
End

Definition scells_post_def:
  scells_post s (t : (64, 'ffi) panSem$state) res t' <=>
    ?ck. t.clock - stmt_cells s <= ck /\ ck <= t.clock /\
         res = SOME (Return (ValWord (n2w (stmt_cells s)))) /\ t' = t with <|locals := FEMPTY; clock := ck|>
End

Theorem call_scells_of:
  (!a (t : (64, 'ffi) panSem$state). scells_pre ro a s t ==> scells_post s t (FST (evaluate (scells_body, t))) (SND (evaluate (scells_body, t)))) ==>
  !a (t : (64, 'ffi) panSem$state) e1 rt p1.
    stmt_at t.memory ro a s /\ ro SUBSET t.memaddrs /\ chan_in t.code /\ eval t e1 = SOME (ValWord a) /\ stmt_cells s < t.clock ==>
    ?ck. t.clock - stmt_cells s - 1 <= ck /\ ck < t.clock /\
      evaluate (DecCall rt One «scells» [e1] p1, t) =
        (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
          (evaluate (p1, set_var rt (ValWord (n2w (stmt_cells s))) (t with <|clock := ck|>)))
Proof
  rpt strip_tac >> drule chan_lookup >> strip_tac >>
  first_x_assum (qspecl_then [`a`, `dec_clock t with locals := FEMPTY |+ («a», ValWord a)`] mp_tac) >>
  impl_tac >- fs[scells_pre_def, dec_clock_def] >>
  Cases_on `evaluate (scells_body, dec_clock t with locals := FEMPTY |+ («a», ValWord a))` >>
  simp[scells_post_def] >> strip_tac >> qexists_tac `ck` >> fs[dec_clock_def] >>
  irule fcall_ret >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >> gvs[]
QED

Theorem scells_correct:
  !s a (t : (64, 'ffi) panSem$state). scells_pre ro a s t ==> scells_post s t (FST (evaluate (scells_body, t))) (SND (evaluate (scells_body, t)))
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  rpt (first_x_assum (fn th => if is_forall (concl th) then assume_tac (MATCH_MP call_scells_of th) else NO_TAC)) >>
  qpat_x_assum `scells_pre _ _ _ _` (strip_assume_tac o REWRITE_RULE [scells_pre_def, stmt_at_def, cell_def, SUBSET_DEF]) >>
  fs[stmt_cells_def] >> simp([scells_body_def] @ pss) >>
  TRY (simp[scells_post_def, stmt_cells_def] >> qexists_tac `t.clock` >> simp[state_component_equality] >> NO_TAC) >>
  ctac [call_ecells] css >> simp[scells_post_def, stmt_cells_def, word_add_n2w, state_component_equality]
QED

Theorem call_scells = GEN_ALL (MATCH_MP call_scells_of (Q.SPEC `s` scells_correct));

(* ---- srank ---- *)

(* The loop bounds, one cell each from bd. *)
Definition bnds_at_def:
  bnds_at (M : word64 -> 64 word_lab) dm bd (bs : num list) <=>
    LENGTH bs < 2 ** 32 /\
    !j. j < LENGTH bs ==> bd + n2w (8 * j) IN dm /\ M (bd + n2w (8 * j)) = Word (n2w (EL j bs)) /\ EL j bs < 2 ** 32
End

(* Every loop names a bound below 2^32, as one read from a word does. *)
Definition loops_small_def:
  loops_small (Seq s1 s2) = (loops_small s1 /\ loops_small s2) /\
  loops_small (If e s1 s2) = (loops_small s1 /\ loops_small s2) /\
  loops_small (Loop r k s) = (k < 2 ** 32 /\ loops_small s) /\
  loops_small _ = T
End

Definition srank_pre_def:
  srank_pre ro a bd bs c s (t : (64, 'ffi) panSem$state) <=>
    stmt_at t.memory ro a s /\ ro SUBSET t.memaddrs /\ chan_in t.code /\ bnds_at t.memory t.memaddrs bd bs /\
    loops_small s /\ c <= 2 ** 31 /\
    t.locals = FEMPTY |+ («a», ValWord a) |+ («bd», ValWord bd) |+ («nb», ValWord (n2w (LENGTH bs))) |+ («c», ValWord (n2w c)) /\
    stmt_cells s <= t.clock
End

Definition srank_post_def:
  srank_post env c s (t : (64, 'ffi) panSem$state) res t' <=>
    ?ck. t.clock - stmt_cells s <= ck /\ ck <= t.clock /\
         res = SOME (Return (ValWord (n2w (MIN (srank env s) c)))) /\ t' = t with <|locals := FEMPTY; clock := ck|>
End

Theorem call_srank_of:
  (!a (t : (64, 'ffi) panSem$state). srank_pre ro a bd env.bounds c s t ==>
     srank_post env c s t (FST (evaluate (srank_body, t))) (SND (evaluate (srank_body, t)))) ==>
  !a (t : (64, 'ffi) panSem$state) e1 e2 e3 e4 rt p1.
    stmt_at t.memory ro a s /\ ro SUBSET t.memaddrs /\ chan_in t.code /\ bnds_at t.memory t.memaddrs bd env.bounds /\
    loops_small s /\ c <= 2 ** 31 /\
    eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord bd) /\ eval t e3 = SOME (ValWord (n2w (LENGTH env.bounds))) /\
    eval t e4 = SOME (ValWord (n2w c)) /\ stmt_cells s < t.clock ==>
    ?ck. t.clock - stmt_cells s - 1 <= ck /\ ck < t.clock /\
      evaluate (DecCall rt One «srank» [e1; e2; e3; e4] p1, t) =
        (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
          (evaluate (p1, set_var rt (ValWord (n2w (MIN (srank env s) c))) (t with <|clock := ck|>)))
Proof
  rpt strip_tac >> drule chan_lookup >> strip_tac >>
  first_x_assum (qspecl_then [`a`, `dec_clock t with locals := FEMPTY |+ («a», ValWord a) |+ («bd», ValWord bd) |+
                                 («nb», ValWord (n2w (LENGTH env.bounds))) |+ («c», ValWord (n2w c))`] mp_tac) >>
  impl_tac >- fs[srank_pre_def, dec_clock_def] >>
  qmatch_goalsub_abbrev_tac `evaluate (srank_body, t0)` >>
  Cases_on `evaluate (srank_body, t0)` >>
  simp[srank_post_def] >> strip_tac >> qexists_tac `ck` >> fs[Abbr `t0`, dec_clock_def] >>
  irule fcall_ret >> simp[OPT_MMAP_def, FUPDATE_LIST_THM, shape_of_def, dec_clock_def] >> gvs[]
QED

(* Words compared as the numbers they hold: the rank's sums and products stay below 2^64 while each part is held at c <= 2^31. *)
val lo_n2w = prove(``a < 2 ** 64 /\ b < 2 ** 64 ==> (n2w a <+ (n2w b : word64) <=> a < b)``, simp[word_lo_n2w]);
val shl3 = prove(``(n2w p << 3) = (n2w (8 * p) : word64)``, rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]);
val flag = prove(``((if c then 1w else 0w) = (0w : word64) <=> ~c) /\ ((if c then 1w else 0w) <> (0w : word64) <=> c)``, rw[]);
val min_le = prove(``MIN x (c : num) <= c``, rw[MIN_DEF]);
val mul_lt = prove(``(a : num) <= 2147483650 /\ b < 4294967296 ==> a * b < 9223372045444710400``,
  strip_tac >> `a * b <= 2147483650 * 4294967295` by (irule LESS_MONO_MULT2 >> decide_tac) >> decide_tac);
val lo64 = prove(``a < 18446744073709551616 /\ b < 18446744073709551616 ==> (n2w a <+ (n2w b : word64) <=> a < b)``, simp[word_lo_n2w]);
val lo_seq = prove(``X <= c /\ Y <= c /\ c <= 2147483648 ==> ((n2w c <+ (n2w (X + (Y + 1)) : word64)) <=> c < X + (Y + 1))``,
  strip_tac >> irule lo64 >> decide_tac);
val lo_lc = prove(``X <= c /\ c <= 2147483648 ==> ((n2w c <+ (n2w (c * (X + 2) + 2) : word64)) <=> T)``,
  strip_tac >> `(X + 2) * c < 9223372045444710400` by (irule mul_lt >> decide_tac) >>
  `c * 1 <= c * (X + 2)` by (irule LESS_MONO_MULT2 >> decide_tac) >>
  `c * (X + 2) = (X + 2) * c` by rw[MULT_COMM] >>
  `c < c * (X + 2) + 2 /\ c * (X + 2) + 2 < 18446744073709551616` by decide_tac >> simp[lo64]);
val lo_lb = prove(``X <= c /\ c <= 2147483648 /\ b < 4294967296 ==> ((n2w c <+ (n2w ((X + 2) * b + 2) : word64)) <=> c < (X + 2) * b + 2)``,
  strip_tac >> `(X + 2) * b < 9223372045444710400` by (irule mul_lt >> decide_tac) >> irule lo64 >> decide_tac);
val lo_b = prove(``b < 4294967296 /\ c <= 2147483648 ==> ((n2w c <+ (n2w b : word64)) <=> c < b)``,
  strip_tac >> irule lo64 >> decide_tac);
val nl1 = prove(``z <= y ==> ~((x + 2) * y + 2 < (z : num))``,
  strip_tac >> `1 * y <= (x + 2) * y` by (irule LESS_MONO_MULT2 >> decide_tac) >> decide_tac);
val rss = css @ [lo_n2w, word_add_n2w, word_mul_n2w, shl3, flag, lo_seq, lo_lc, lo_lb, lo_b, min_le];

Theorem srank_correct:
  !s a (t : (64, 'ffi) panSem$state). srank_pre ro a bd env.bounds c s t ==>
    srank_post env c s t (FST (evaluate (srank_body, t))) (SND (evaluate (srank_body, t)))
Proof
Induct >> rpt gen_tac >> strip_tac >>
  rpt (first_x_assum (fn th => if is_forall (concl th) then assume_tac (MATCH_MP call_srank_of th) else NO_TAC)) >>
  qpat_x_assum `srank_pre _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [srank_pre_def, stmt_at_def, cell_def, SUBSET_DEF]) >>
  fs[stmt_cells_def, loops_small_def, bnds_at_def] >> `c < 2 ** 64` by fs[] >> simp([srank_body_def] @ pss) >>
  ctac [] rss >> simp[srank_post_def, state_component_equality] >>
  ONCE_REWRITE_TAC[srank_def] >> TRY (ONCE_REWRITE_TAC[min_seq]) >> TRY (ONCE_REWRITE_TAC[min_loop]) >>
  rw[bound_def, MIN_DEF, stmt_cells_def] >> fs[MIN_DEF] >> rw[] >> fs[] >> fs[nl1]
QED

Theorem call_srank = GEN_ALL (MATCH_MP call_srank_of (Q.SPEC `s` srank_correct));

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        (DB.thms "chanWalk");
