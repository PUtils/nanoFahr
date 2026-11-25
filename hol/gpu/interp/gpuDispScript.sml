(* dispatch, the interpreter's entry: every workgroup in turn, started and swept until all its threads have finished. Proved against
   tgroups, and so, by gpuSim, against FahrGPU's dispatch. *)
Theory gpuDisp
Ancestors
  panSem panLang gpuProg gpuMachine gpuSched gpuSweep gpuRep gpuEv gpuThr gpuStep gpuSeg gpuGrp gpuSwp gpuSim gpuOps
Libs
  preamble wordsLib gpuTacsLib

Theorem lookup_start:
  gpu_in c ==> FLOOKUP c «start» = SOME ([(«k», One)], start_body, One)
Proof
  rw[gpu_in_def] >> first_x_assum irule >> simp[gpu_code_def]
QED

Theorem lookup_sweep:
  gpu_in c ==> FLOOKUP c «sweep» = SOME ([(«k», One)], sweep_body, One)
Proof
  rw[gpu_in_def] >> first_x_assum irule >> simp[gpu_code_def]
QED

(* A call of start. *)
Theorem call_start:
  (!c. c < 25 ==> k + n2w (8 * c) IN (t : (64, 'ffi) panSem$state).memaddrs) /\
  t.memory k = Word RB /\ t.memory (k + 8w) = Word (n2w nr) /\ t.memory (k + 16w) = Word FB /\
  t.memory (k + 24w) = Word SB /\ t.memory (k + 32w) = Word (n2w d) /\ t.memory (k + 40w) = Word ba /\
  t.memory (k + 96w) = Word (n2w env.gs) /\ t.memory (k + 104w) = Word (n2w env.ngroups) /\
  t.memory (k + 144w) = Word (w2w (n2w env.gs : word32)) /\ t.memory (k + 152w) = Word (w2w (n2w env.ngroups : word32)) /\
  t.memory (k + 176w) = Word (n2w g) /\ 0 < env.gs /\ env.gs < dimword (:64) /\ env.gs * nr < dimword (:64) /\ 8 * nr < 2 ** 64 /\ 40 * d < 2 ** 64 /\
  (!c. c < env.gs * nr ==> RB + n2w (8 * c) IN t.memaddrs) /\ (!j. j < env.gs ==> tsp SB j IN t.memaddrs) /\
  (!j i c. j < env.gs /\ i < d /\ c < 5 ==> tfb FB d j + n2w (40 * i + 8 * c) IN t.memaddrs) /\
  stmt_at t.memory ro ba kern.body /\ sdepth kern.body <= d /\ stmt_ok nr kern.body /\
  gmem_at t.memory t.memaddrs k env bt baddr w g' m0 /\ bounds_at t.memory t.memaddrs k env bd /\
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\
  (!h i. m (G h i) = m0 (G h i)) /\ (!i. m (S g i) = 0w) /\
  gpu_in t.code /\ eval t e1 = SOME (ValWord k) /\ env.wsize + env.gs * nr + env.gs + 1 <= t.clock ==>
  ?M'. grp_at M' t.memaddrs ro k env nr d RB FB SB g (init_thread kern) /\ mem_at M' t.memaddrs k env bt baddr w g m /\
       bounds_at M' t.memaddrs k env bd /\
       (!x. (!j. j < env.gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
            (!a. vloc env g a ==> x <> addr baddr w a) ==> M' x = t.memory x) /\
       !rt p1. evaluate (DecCall rt One «start» [e1] p1, t) =
                 (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
                   (evaluate (p1, set_var rt (ValWord 0w)
                                    (t with <|clock := t.clock - (env.wsize + env.gs * nr + env.gs + 1); memory := M'|>)))
Proof
  strip_tac >> qspecl_then [`dec_clock t with locals := FEMPTY |+ («k», ValWord k)`] mp_tac (Q.GEN `t` start_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> qexists_tac `M'` >> fs[dec_clock_def] >> rpt gen_tac >>
  drule lookup_start >> strip_tac >>
  fs[evaluate_def, OPT_MMAP_def, lookup_code_def, FUPDATE_LIST_THM, shape_of_def, fix_clock_def, dec_clock_def] >>
  `!X. t with <|locals := t.locals; memory := M'; clock := X|> = t with <|memory := M'; clock := X|>`
    by simp[state_component_equality] >> simp[]
QED

(* A call of sweep. *)
Theorem call_sweep:
  grp_at (t : (64, 'ffi) panSem$state).memory t.memaddrs ro k env nr d RB FB SB g ls /\
  mem_at t.memory t.memaddrs k env bt baddr w g m /\ bounds_at t.memory t.memaddrs k env bd /\
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ ro SUBSET t.memaddrs /\
  gpu_in t.code /\ ops_ok t.code (:'ffi) /\ env.gs < dimword (:64) /\ eval t e1 = SOME (ValWord k) /\
  (!j. j < env.gs ==> trank env (ls (g * env.gs + j)) < n) /\ swclk env n g 0 env.gs ls m + 1 <= t.clock ==>
  ?ck M'. t.clock - (swclk env n g 0 env.gs ls m + 1) <= ck /\ ck < t.clock /\
          (!x. (!j. j < env.gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
               (!a. vloc env g a ==> x <> addr baddr w a) /\ ~vcell k x ==> M' x = t.memory x) /\
          grp_at M' t.memaddrs ro k env nr d RB FB SB g (FST (tsweep env n g 0 env.gs ls m)) /\
          mem_at M' t.memaddrs k env bt baddr w g (SND (tsweep env n g 0 env.gs ls m)) /\
          bounds_at M' t.memaddrs k env bd /\
          !rt p1. evaluate (DecCall rt One «sweep» [e1] p1, t) =
                    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
                      (evaluate (p1, set_var rt (ValWord 0w) (t with <|clock := ck; memory := M'|>)))
Proof
  strip_tac >> qspecl_then [`dec_clock t with locals := FEMPTY |+ («k», ValWord k)`] mp_tac (Q.GEN `t` sweep_correct) >>
  impl_tac >- fs[dec_clock_def] >> strip_tac >> qexistsl_tac [`ck`, `M'`] >> fs[dec_clock_def] >> rpt gen_tac >>
  drule lookup_sweep >> strip_tac >>
  fs[evaluate_def, OPT_MMAP_def, lookup_code_def, FUPDATE_LIST_THM, shape_of_def, fix_clock_def, dec_clock_def] >>
  `t with <|locals := t.locals; memory := M'; clock := ck|> = t with <|memory := M'; clock := ck|>`
    by simp[state_component_equality] >> simp[]
QED

(* grp_at reads only workgroup g's threads. *)
Theorem grp_at_cong:
  grp_at M dm ro k env nr d RB FB SB g ls /\ (!j. j < env.gs ==> ls' (g * env.gs + j) = ls (g * env.gs + j)) ==>
  grp_at M dm ro k env nr d RB FB SB g ls'
Proof
  rw[grp_at_def] >> res_tac >> fs[]
QED

(* ---- The phase loop: sweep and live until no thread of the workgroup is live ---- *)
open proofManagerLib;
val ss = [panSemTheory.eval_def, mem_load_def, set_var_def, word_add_n2w] @ gpuTacsLib.run_ss;
val phclk_def = Define `
  (phclk env n g 0 ls m = 0) /\
  (phclk env n g (SUC p) ls m =
     if glive env g ls env.gs then
       swclk env n g 0 env.gs ls m + env.gs + 3 + phclk env n g p (FST (tsweep env n g 0 env.gs ls m)) (SND (tsweep env n g 0 env.gs ls m))
     else 0)`;
val phase_while = find_term (fn t => (case strip_comb t of
                                         (c, [g, _]) => fst (dest_const c) = "While" andalso
                                                        String.isSubstring "NotEqual" (term_to_string g)
                                       | _ => false) handle _ => false)
                            (rhs (concl dispatch_body_def));
val _ = g `!p ls m (t : (64, 'ffi) panSem$state).
    grp_at t.memory t.memaddrs ro k env nr d RB FB SB g ls /\ mem_at t.memory t.memaddrs k env bt baddr w g m /\
    bounds_at t.memory t.memaddrs k env bd /\ glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ ro SUBSET t.memaddrs /\
    gpu_in t.code /\ ops_ok t.code (:'ffi) /\ env.gs < dimword (:64) /\
    FLOOKUP t.locals «k» = SOME (ValWord k) /\ FLOOKUP t.locals «l» = SOME (ValWord (if glive env g ls env.gs then 1w else 0w)) /\
    FLOOKUP t.locals «y» = NONE /\ FLOOKUP t.locals «m» = NONE /\
    (!u. trank env (ls u) <= fk /\ (ls u).tid = u) /\ fk < n /\
    ~glive env g (FST (tphases env n g p ls m)) env.gs /\ phclk env n g p ls m <= t.clock ==>
    ?ck M'. evaluate (^phase_while, t) = (NONE, t with <|locals := t.locals |+ («l», ValWord 0w); clock := ck; memory := M'|>) /\
            t.clock - phclk env n g p ls m <= ck /\ ck <= t.clock /\
            (!x. (!j. j < env.gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
                 (!a. vloc env g a ==> x <> addr baddr w a) /\ ~vcell k x ==> M' x = t.memory x) /\
            grp_at M' t.memaddrs ro k env nr d RB FB SB g (FST (tphases env n g p ls m)) /\
            mem_at M' t.memaddrs k env bt baddr w g (SND (tphases env n g p ls m)) /\
            bounds_at M' t.memaddrs k env bd`;
val _ = e (`!ls m (t : (64, 'ffi) panSem$state). ~glive env g ls env.gs /\ FLOOKUP t.locals «l» = SOME (ValWord 0w) ==>
      evaluate (^phase_while, t) = (NONE, t with locals := t.locals |+ («l», ValWord 0w))`
     by (rpt strip_tac >> simp[Once evaluate_def] >> fs ss >> simp[state_component_equality] >> fs[FLOOKUP_DEF] >>
         metis_tac[FUPDATE_ELIM]));
val _ = e (Induct >> rpt gen_tac >> strip_tac);
val base_tac = fs[tphases_def, phclk_def] >>
  qpat_x_assum `!ls t. _` (qspecl_then [`ls`, `t`] mp_tac) >> (impl_tac >- fs[]) >> strip_tac >>
  `t.locals |+ («l», ValWord 0w) = t.locals` by (irule FUPDATE_ELIM >> fs[FLOOKUP_DEF]) >>
  qexistsl_tac [`t.clock`, `t.memory`] >> asm_rewrite_tac[] >> simp[state_component_equality];
val _ = e (base_tac);
val _ = e (reverse (Cases_on `glive env g ls env.gs`) >- base_tac);
val _ = e (fs[tphases_def, phclk_def] >> simp[Once evaluate_def] >> fs ss);
val _ = e (qspecl_then [`dec_clock t`, `Var Local «k»`] mp_tac (Q.GENL [`t`, `e1`] call_sweep) >>
   impl_tac >- (fs ([dec_clock_def] @ ss) >> rpt strip_tac >>
                qpat_x_assum `!u. trank env (ls u) <= fk /\ _` (qspec_then `j + g * env.gs` strip_assume_tac) >> decide_tac) >>
   strip_tac >> qpat_x_assum `!rt p1. _` (fn th => ONCE_REWRITE_TAC [th]) >>
   fs (ss @ [dec_clock_def, is_valid_value_def, shape_of_def]));
val _ = e (qspecl_then [`t with <|locals := t.locals |+ («y», ValWord 0w); memory := M'; clock := ck|>`, `Var Local «k»`,
                `FST (tsweep env n g 0 env.gs ls m)`] mp_tac (Q.GENL [`t`, `e1`, `ls`] call_live) >>
   (impl_tac >- (fs ss >> decide_tac)) >>
   disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
   fs (ss @ [is_valid_value_def, shape_of_def, res_var_def, FLOOKUP_UPDATE]));
val _ = e (`t.locals \\ «m» \\ «y» = t.locals` by fs[DOMSUB_NOT_IN_DOM, FLOOKUP_DEF] >> pop_assum SUBST1_TAC >>
   qmatch_goalsub_abbrev_tac `evaluate (While _ _, t3)` >>
   first_x_assum (qspecl_then [`FST (tsweep env n g 0 env.gs ls m)`, `SND (tsweep env n g 0 env.gs ls m)`, `t3`] mp_tac) >>
   impl_tac >- (simp[Abbr `t3`, FLOOKUP_UPDATE] >> rpt conj_tac >> TRY (irule tsweep_inv >> simp[] >> NO_TAC) >> fs[]) >>
   strip_tac >> qexistsl_tac [`ck'`, `M''`] >> fs[Abbr `t3`, FUPDATE_EQ]);
val phase_loop = save_thm ("phase_loop", top_thm ());
val _ = drop ();

(* ---- The group loop ---- *)

(* The control block's cells that stay put through a dispatch. *)
Definition ctrl_at_def:
  ctrl_at (M : word64 -> 64 word_lab) k env RB nr FB SB d ba <=>
    M k = Word RB /\ M (k + 8w) = Word (n2w nr) /\ M (k + 16w) = Word FB /\ M (k + 24w) = Word SB /\
    M (k + 32w) = Word (n2w d) /\ M (k + 40w) = Word ba /\ M (k + 96w) = Word (n2w env.gs) /\
    M (k + 104w) = Word (n2w env.ngroups) /\ M (k + 144w) = Word (w2w (n2w env.gs : word32)) /\
    M (k + 152w) = Word (w2w (n2w env.ngroups : word32))
End

(* Every thread's cells are memory. *)
Definition taddrs_def:
  taddrs dm env RB nr FB d SB <=>
    env.gs * nr < dimword (:64) /\ 8 * nr < 2 ** 64 /\ 40 * d < 2 ** 64 /\
    (!c. c < env.gs * nr ==> RB + n2w (8 * c) IN dm) /\ (!j. j < env.gs ==> tsp SB j IN dm) /\
    (!j i c. j < env.gs /\ i < d /\ c < 5 ==> tfb FB d j + n2w (40 * i + 8 * c) IN dm)
End

(* The control cells dispatch itself writes. *)
Definition wcell_def:
  wcell k x <=> x = k + 144w \/ x = k + 152w \/ x = k + 176w
End

(* Every workgroup laid out, and dispatch's own cells apart from the kernel, the buffer table and the bounds. *)
Definition dlayout_def:
  dlayout rd k ro env bt bd baddr w RB nr FB d SB <=>
    (!g. g < env.ngroups ==> glayout rd k ro env bt bd baddr w g RB nr FB d SB) /\
    (!x. wcell k x ==> ~(x IN ro) /\
                       (!b. b < LENGTH env.handles ==> x <> bt + n2w (16 * b) /\ x <> bt + n2w (16 * b + 8)) /\
                       (!b. b < LENGTH env.bounds ==> x <> bd + n2w (8 * b)))
End

(* The clock workgroups g, g + 1, ... take, r of them, from the threads ls and memory m. *)
Definition grclk_def:
  grclk env n fk nr g 0 ls m = 0 /\
  grclk env n fk nr g (SUC r) ls m =
    env.wsize + env.gs * nr + 2 * env.gs + 4 + phclk env n g fk ls m +
    grclk env n fk nr (g + 1) r (FST (tphases env n g fk ls m)) (SND (tphases env n g fk ls m))
End

val group_while = find_term (fn t => (case strip_comb t of
                                         (c, [g, _]) => fst (dest_const c) = "While" andalso
                                                        String.isSubstring "«ng»" (term_to_string g)
                                       | _ => false) handle _ => false)
                            (rhs (concl dispatch_body_def));

(* A cell the interpreter only reads is no thread's and no word's of memory. *)
Theorem rd_frame:
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ 0 < env.gs /\ x IN rd ==>
  (!j. j < env.gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\ (!a. vloc env g a ==> x <> addr baddr w a)
Proof
  strip_tac >> conj_tac
  >- (rpt strip_tac >> `layout rd k ro env bt bd baddr w g (trg RB nr j) nr (tfb FB d j) d (tsp SB j)` by fs[glayout_def] >>
      fs[layout_def] >> res_tac) >>
  rpt strip_tac >> `layout rd k ro env bt bd baddr w g (trg RB nr 0) nr (tfb FB d 0) d (tsp SB 0)` by fs[glayout_def] >>
  fs[layout_def] >> res_tac >> rfs[]
QED

(* What the loop needs of the control block and the kernel holds while the cells read are kept. *)
Theorem keep_rd:
  glayout rd k ro env bt bd baddr w g RB nr FB d SB /\ dlayout rd k ro env bt bd baddr w RB nr FB d SB /\ 0 < env.gs /\
  (!x. x IN rd /\ ~vcell k x /\ x <> k + 176w ==> M' x = M x) /\
  ctrl_at M k env RB nr FB SB d ba /\ stmt_at M ro ba body ==>
  ctrl_at M' k env RB nr FB SB d ba /\ stmt_at M' ro ba body
Proof
  strip_tac >>
  `layout rd k ro env bt bd baddr w g (trg RB nr 0) nr (tfb FB d 0) d (tsp SB 0)` by fs[glayout_def] >>
  `!c. c < 25 ==> k + n2w (8 * c) IN rd` by fs[layout_def] >>
  `!c. c < 25 /\ c <> 14 /\ c <> 15 /\ c <> 16 /\ c <> 17 /\ c <> 20 /\ c <> 21 /\ c <> 22 ==>
       M' (k + n2w (8 * c)) = M (k + n2w (8 * c))`
    by (rpt strip_tac >> qpat_x_assum `!x. x IN rd /\ _ ==> _` irule >> simp[vcell_def, WORD_EQ_ADD_LCANCEL]) >>
  conj_tac
  >- (map_every (fn c => qpat_assum `!c. c < 25 /\ c <> 14 /\ _ ==> _` (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC c))
        [`0`, `1`, `2`, `3`, `4`, `5`, `12`, `13`, `18`, `19`] >> fs[ctrl_at_def]) >>
  `!x. x IN ro ==> M' x = M x` suffices_by metis_tac[stmt_at_same] >>
  rpt strip_tac >> qpat_x_assum `!x. x IN rd /\ _ ==> _` irule >>
  fs[layout_def, SUBSET_DEF, glayout_def, dlayout_def, wcell_def] >> metis_tac[]
QED

(* dispatch's own stores leave memory, the bounds and the kernel as they were. *)
Theorem wcell_keep:
  dlayout rd k ro env bt bd baddr w RB nr FB d SB /\ g < env.ngroups /\ 0 < env.gs /\ wcell k x /\
  mem_at M dm k env bt baddr w g m /\ bounds_at M dm k env bd /\ stmt_at M ro a s ==>
  mem_at ((x =+ v) M) dm k env bt baddr w g m /\ bounds_at ((x =+ v) M) dm k env bd /\ stmt_at ((x =+ v) M) ro a s
Proof
  strip_tac >> `glayout rd k ro env bt bd baddr w g RB nr FB d SB` by fs[dlayout_def] >>
  `x IN rd` by (`layout rd k ro env bt bd baddr w g (trg RB nr 0) nr (tfb FB d 0) d (tsp SB 0)` by fs[glayout_def] >>
                fs[layout_def, wcell_def] >> rw[] >| map (fn c => qpat_x_assum `!c. c < 25 ==> _` (qspec_then c mp_tac) >> simp[]) [`18`, `19`, `22`]) >>
  `(!a. vloc env g a ==> x <> addr baddr w a)` by metis_tac[rd_frame] >>
  `~(x IN ro) /\ (!b. b < LENGTH env.handles ==> x <> bt + n2w (16 * b) /\ x <> bt + n2w (16 * b + 8)) /\
   (!b. b < LENGTH env.bounds ==> x <> bd + n2w (8 * b))` by fs[dlayout_def] >>
  `x <> k + 48w /\ x <> k + 56w /\ x <> k + 64w /\ x <> k + 72w /\ x <> k + 80w /\ x <> k + 88w`
    by (fs[wcell_def] >> simp[WORD_EQ_ADD_LCANCEL]) >>
  rpt conj_tac
  >- (fs[mem_at_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> res_tac >> fs[])
  >- (fs[bounds_at_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> res_tac >> fs[]) >>
  `stmt_at ((x =+ v) M) ro a s <=> stmt_at M ro a s` suffices_by simp[] >>
  irule stmt_at_same >> rw[combinTheory.APPLY_UPDATE_THM] >> fs[]
QED

Theorem wcell_gkeep:
  dlayout rd k ro env bt bd baddr w RB nr FB d SB /\ g < env.ngroups /\ 0 < env.gs /\ wcell k x /\
  gmem_at M dm k env bt baddr w g m /\ bounds_at M dm k env bd /\ stmt_at M ro a s ==>
  gmem_at ((x =+ v) M) dm k env bt baddr w g m /\ bounds_at ((x =+ v) M) dm k env bd /\ stmt_at ((x =+ v) M) ro a s
Proof
  strip_tac >> `glayout rd k ro env bt bd baddr w g RB nr FB d SB` by fs[dlayout_def] >>
  `x IN rd` by (`layout rd k ro env bt bd baddr w g (trg RB nr 0) nr (tfb FB d 0) d (tsp SB 0)` by fs[glayout_def] >>
                fs[layout_def, wcell_def] >> rw[] >| map (fn c => qpat_x_assum `!c. c < 25 ==> _` (qspec_then c mp_tac) >> simp[]) [`18`, `19`, `22`]) >>
  `(!a. vloc env g a ==> x <> addr baddr w a)` by metis_tac[rd_frame] >>
  `~(x IN ro) /\ (!b. b < LENGTH env.handles ==> x <> bt + n2w (16 * b) /\ x <> bt + n2w (16 * b + 8)) /\
   (!b. b < LENGTH env.bounds ==> x <> bd + n2w (8 * b))` by fs[dlayout_def] >>
  `x <> k + 48w /\ x <> k + 56w /\ x <> k + 64w /\ x <> k + 72w /\ x <> k + 80w /\ x <> k + 88w`
    by (fs[wcell_def] >> simp[WORD_EQ_ADD_LCANCEL]) >>
  rpt conj_tac
  >- (fs[gmem_at_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> res_tac >> fs[])
  >- (fs[bounds_at_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> res_tac >> fs[]) >>
  `stmt_at ((x =+ v) M) ro a s <=> stmt_at M ro a s` suffices_by simp[] >>
  irule stmt_at_same >> rw[combinTheory.APPLY_UPDATE_THM] >> fs[]
QED

Theorem ctrl_176:
  ctrl_at M k env RB nr FB SB d ba ==> ctrl_at ((k + 176w =+ v) M) k env RB nr FB SB d ba
Proof
  simp[ctrl_at_def, combinTheory.APPLY_UPDATE_THM, WORD_EQ_ADD_LCANCEL]
QED

val ss2 = ss @ [mem_store_def, mem_stores_def, flatten_def, shl3, word_mul_n2w];
val add_comm_in = METIS_PROVE [WORD_ADD_COMM] ``!a b (s : word64 set). a + b IN s ==> b + a IN s``;
val _ = g `!r g (t : (64, 'ffi) panSem$state) g' mp.
    g + r = env.ngroups /\ env.ngroups < dimword (:64) /\ 0 < env.gs /\ env.gs < dimword (:64) /\
    (!c. c < 25 ==> k + n2w (8 * c) IN t.memaddrs) /\ ctrl_at t.memory k env RB nr FB SB d ba /\
    taddrs t.memaddrs env RB nr FB d SB /\ stmt_at t.memory ro ba kern.body /\ sdepth kern.body <= d /\ stmt_ok nr kern.body /\
    g' < env.ngroups /\ gmem_at t.memory t.memaddrs k env bt baddr w g' mp /\ bounds_at t.memory t.memaddrs k env bd /\
    dlayout rd k ro env bt bd baddr w RB nr FB d SB /\ ro SUBSET t.memaddrs /\ gpu_in t.code /\ ops_ok t.code (:'ffi) /\
    FLOOKUP t.locals «k» = SOME (ValWord k) /\ FLOOKUP t.locals «ng» = SOME (ValWord (n2w env.ngroups)) /\
    FLOOKUP t.locals «g» = SOME (ValWord (n2w g)) /\ FLOOKUP t.locals «z» = NONE /\ FLOOKUP t.locals «l» = NONE /\
    FLOOKUP t.locals «y» = NONE /\ FLOOKUP t.locals «m» = NONE /\
    (!u. trank env (init_thread kern u) <= fk) /\ fk < n /\ (!g'' x. m0 (S g'' x) = 0w) /\
    (!h i. mp (G h i) = SND (tgroups env n fk 0 g (init_thread kern) m0) (G h i)) /\
    (!g''. g <= g'' /\ g'' < env.ngroups ==> ~glive env g'' (FST (tgroups env n fk 0 (SUC g'') (init_thread kern) m0)) env.gs) /\
    grclk env n fk nr g r (FST (tgroups env n fk 0 g (init_thread kern) m0)) (SND (tgroups env n fk 0 g (init_thread kern) m0))
      <= t.clock ==>
    ?ck M' g1 m1. evaluate (^group_while, t) =
                    (NONE, t with <|locals := t.locals |+ («g», ValWord (n2w env.ngroups)); clock := ck; memory := M'|>) /\
                  gmem_at M' t.memaddrs k env bt baddr w g1 m1 /\
                  (!h i. m1 (G h i) = SND (tgroups env n fk 0 env.ngroups (init_thread kern) m0) (G h i)) /\
                  !x. (!j. j < env.gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
                      (!g2 a. vloc env g2 a ==> x <> addr baddr w a) /\ ~vcell k x /\ x <> k + 176w ==> M' x = t.memory x`;
val _ = e (Induct >> rpt gen_tac >> strip_tac);
val _ = e (`g = env.ngroups` by decide_tac >> pop_assum SUBST_ALL_TAC >>
   simp[Once evaluate_def] >> fs ss >>
   `t.locals |+ («g», ValWord (n2w env.ngroups)) = t.locals` by (irule FUPDATE_ELIM >> fs[FLOOKUP_DEF]) >>
   qexistsl_tac [`t.clock`, `t.memory`, `g'`, `mp`] >> simp[state_component_equality]);
val _ = e (`g < env.ngroups /\ n2w g <+ (n2w env.ngroups : word64)` by (`g < dimword (:64)` by decide_tac >> fs[word_lo_n2w]) >>
   `k + 176w IN t.memaddrs` by (qpat_x_assum `!c. c < 25 ==> _` (qspec_then `22` mp_tac) >> simp[]) >>
   fs[grclk_def] >> `t.clock <> 0` by decide_tac >>
   simp[Once evaluate_def] >> fs (ss2 @ [dec_clock_def]) >>
   qabbrev_tac `M1 = (k + 176w =+ Word (n2w g)) t.memory` >>
   `glayout rd k ro env bt bd baddr w g RB nr FB d SB` by fs[dlayout_def] >>
   `gmem_at M1 t.memaddrs k env bt baddr w g' mp /\ bounds_at M1 t.memaddrs k env bd /\ stmt_at M1 ro ba kern.body`
     by (qunabbrev_tac `M1` >> irule wcell_gkeep >> simp[wcell_def] >> metis_tac[]) >>
   `ctrl_at M1 k env RB nr FB SB d ba` by (qunabbrev_tac `M1` >> irule ctrl_176 >> simp[]) >>
   qabbrev_tac `TG = tgroups env n fk 0 g (init_thread kern) m0` >>
   `!i. SND TG (S g i) = 0w` by (qunabbrev_tac `TG` >>
      qspecl_then [`g`, `0`, `init_thread kern`, `m0`] mp_tac (Q.INST [`p` |-> `fk:num`] tgroups_local) >>
      simp[init_thread_def]));
val _ = e (`M1 (k + 176w) = Word (n2w g)` by simp[Abbr `M1`] >>
   qspecl_then [`t with <|memory := M1; clock := t.clock - 1|>`, `Var Local «k»`, `SND TG`, `mp`, `g'`] mp_tac
     (Q.GENL [`t`, `e1`, `m`, `m0`, `g'`] call_start) >>
   impl_tac);
val _ = e (simp_tac (srw_ss()) [panSemTheory.eval_def] >>
   qpat_assum `ctrl_at M1 _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ctrl_at_def]) >>
   qpat_assum `taddrs _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [taddrs_def]) >>
   rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >| [
     qpat_x_assum `env.gs * nr < _` mp_tac >> simp_tac (srw_ss()) [],
     qpat_x_assum `8 * nr < _` mp_tac >> simp_tac (srw_ss()) [],
     qpat_x_assum `40 * d < _` mp_tac >> simp_tac (srw_ss()) [],
     rpt strip_tac >> irule add_comm_in >> qpat_x_assum `!j i c. _ ==> tfb _ _ _ + _ IN _` irule >> simp[],
     simp[],
     decide_tac]);
val _ = e (strip_tac >> qpat_x_assum `!rt p1. _` (fn th => ONCE_REWRITE_TAC [th]) >> fs (ss2 @ [is_valid_value_def, shape_of_def]) >>
   `grp_at M' t.memaddrs ro k env nr d RB FB SB g (FST TG)`
     by (irule grp_at_cong >> qexists_tac `init_thread kern` >> simp[] >> rpt strip_tac >> qunabbrev_tac `TG` >>
         qspecl_then [`g`, `0`, `init_thread kern`, `m0`] mp_tac (Q.INST [`p` |-> `fk:num`] tgroups_local) >>
         simp[init_thread_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (DecCall «l» One «live» _ _, t2)` >>
   qspecl_then [`t2`, `Var Local «k»`, `FST TG`] mp_tac (Q.GENL [`t`, `e1`, `ls`] call_live) >>
   (impl_tac >- (fs (Abbr `t2` :: ss) >> decide_tac)) >>
   disch_then (fn th => ONCE_REWRITE_TAC [th]) >> fs (ss @ [is_valid_value_def, shape_of_def, FLOOKUP_UPDATE]));
val _ = e (`tgroups env n fk 0 (SUC g) (init_thread kern) m0 = tphases env n g fk (FST TG) (SND TG)`
     by simp[Abbr `TG`, tgroups_snoc] >>
   `!u. trank env (FST TG u) <= fk /\ (FST TG u).tid = u`
     by (qunabbrev_tac `TG` >> irule tgroups_inv >> simp[init_thread_def]) >>
   qmatch_goalsub_abbrev_tac `evaluate (While _ _, t3)` >>
   qspecl_then [`fk`, `FST TG`, `SND TG`, `t3`] mp_tac phase_loop >>
   impl_tac);
val _ = e (simp[Abbr `t3`, Abbr `t2`, FLOOKUP_UPDATE] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
   qpat_x_assum `!g''. g <= g'' /\ _ ==> _` (qspec_then `g` mp_tac) >> simp[]);
val _ = e (strip_tac >> qpat_x_assum `evaluate (While _ _, t3) = _` (fn th => REWRITE_TAC [th]) >>
   simp ([Abbr `t3`, Abbr `t2`, FLOOKUP_UPDATE, res_var_def, is_valid_value_def, shape_of_def] @ ss));
val _ = e (`t.locals \\ «l» \\ «z» = t.locals` by fs[DOMSUB_NOT_IN_DOM, FLOOKUP_DEF] >> pop_assum SUBST1_TAC >>
   RULE_ASSUM_TAC (SIMP_RULE (srw_ss()) []) >>
   qpat_x_assum `!g t g' mp. _` (qspecl_then [`g + 1`, `t with <|locals := t.locals |+ («g», ValWord (n2w (g + 1))); memory := M''; clock := ck|>`,
                                             `g`, `SND (tphases env n g fk (FST TG) (SND TG))`] mp_tac) >>
   impl_tac);
val _ = e (`!x. x IN rd /\ ~vcell k x /\ x <> k + 176w ==> M'' x = t.memory x`
     by (rpt strip_tac >>
         `(!j. j < env.gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\ (!a. vloc env g a ==> x <> addr baddr w a)`
           by (irule rd_frame >> metis_tac[]) >>
         `M'' x = M' x` by (qpat_x_assum `!x. _ /\ _ /\ ~vcell k x ==> M'' x = _` irule >> simp[]) >>
         `M' x = M1 x` by (qpat_x_assum `!x. _ /\ _ ==> M' x = _` irule >> simp[]) >>
         simp[Abbr `M1`, combinTheory.APPLY_UPDATE_THM]) >>
   `ctrl_at M'' k env RB nr FB SB d ba /\ stmt_at M'' ro ba kern.body` by (irule keep_rd >> metis_tac[]) >>
   simp[FLOOKUP_UPDATE] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (irule mem_gmem >> first_assum ACCEPT_TAC));
val _ = e (`tgroups env n fk 0 (g + 1) (init_thread kern) m0 = tphases env n g fk (FST TG) (SND TG)` by simp[GSYM ADD1] >>
   asm_rewrite_tac[]);
val _ = e (`tgroups env n fk 0 (g + 1) (init_thread kern) m0 = tphases env n g fk (FST TG) (SND TG)` by simp[GSYM ADD1] >>
   asm_rewrite_tac[] >> decide_tac);
val _ = e (strip_tac >> qexistsl_tac [`ck'`, `M'''`, `g1`, `m1`] >> fs[FUPDATE_EQ] >> rpt strip_tac >>
   `M''' x = M'' x` by (qpat_x_assum `!x. _ ==> M''' x = _` irule >> simp[] >> metis_tac[]) >>
   `M'' x = M' x` by (qpat_x_assum `!x. _ ==> M'' x = _` irule >> simp[] >> metis_tac[]) >>
   `M' x = M1 x` by (qpat_x_assum `!x. _ ==> M' x = _` irule >> simp[] >> metis_tac[]) >>
   simp[Abbr `M1`, combinTheory.APPLY_UPDATE_THM]);
val group_loop = save_thm ("group_loop", top_thm ());
val _ = drop ();

(* ---- dispatch ---- *)
val _ = g `t.locals = FEMPTY |+ («k», ValWord k) /\
   (!c. c < 25 ==> k + n2w (8 * c) IN (t : (64, 'ffi) panSem$state).memaddrs) /\
   t.memory k = Word RB /\ t.memory (k + 8w) = Word (n2w nr) /\ t.memory (k + 16w) = Word FB /\ t.memory (k + 24w) = Word SB /\
   t.memory (k + 32w) = Word (n2w d) /\ t.memory (k + 40w) = Word ba /\ t.memory (k + 96w) = Word (n2w env.gs) /\
   t.memory (k + 104w) = Word (n2w env.ngroups) /\
   taddrs t.memaddrs env RB nr FB d SB /\ stmt_at t.memory ro ba kern.body /\ sdepth kern.body <= d /\ stmt_ok nr kern.body /\
   gmem_at t.memory t.memaddrs k env bt baddr w 0 mi /\ (!h i. mi (G h i) = m0 (G h i)) /\ bounds_at t.memory t.memaddrs k env bd /\
   dlayout rd k ro env bt bd baddr w RB nr FB d SB /\ ro SUBSET t.memaddrs /\ gpu_in t.code /\ ops_ok t.code (:'ffi) /\
   0 < env.ngroups /\ env.ngroups < dimword (:64) /\ 0 < env.gs /\ env.gs < dimword (:64) /\
   (!u. trank env (init_thread kern u) <= fk) /\ fk < n /\ (!g x. m0 (S g x) = 0w) /\
   (!g. g < env.ngroups ==> ~glive env g (FST (tgroups env n fk 0 (SUC g) (init_thread kern) m0)) env.gs) /\
   grclk env n fk nr 0 env.ngroups (init_thread kern) m0 <= t.clock ==>
   ?ck M' g1 m1. evaluate (dispatch_body, t) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
                 gmem_at M' t.memaddrs k env bt baddr w g1 m1 /\
                 (!h i. m1 (G h i) = SND (tgroups env n fk 0 env.ngroups (init_thread kern) m0) (G h i)) /\
                 !x. (!j. j < env.gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
                     (!g a. vloc env g a ==> x <> addr baddr w a) /\ ~vcell k x /\ ~wcell k x ==> M' x = t.memory x`;
val _ = e (strip_tac >>
   map_every (fn c => qpat_assum `!c. c < 25 ==> _` (assume_tac o SIMP_RULE (srw_ss()) [] o Q.SPEC c)) [`12`, `13`, `18`, `19`] >>
   simp[dispatch_body_def] >> fs (ss2 @ [mask_n2w, combinTheory.APPLY_UPDATE_THM, WORD_EQ_ADD_LCANCEL]));
val wk = fn x => fn v => fn M => fn m => mp_tac (Q.INST [`g` |-> `0`, `x` |-> x, `v` |-> v, `M` |-> M, `m` |-> m,
      `dm` |-> `(t : (64, 'ffi) panSem$state).memaddrs`, `a` |-> `ba`, `s` |-> `kern.body`] wcell_gkeep) >>
      (impl_tac >- (simp[wcell_def] >> metis_tac[])) >> strip_tac;
val _ = e (wk `k + 144w` `Word (w2w (n2w env.gs : word32))` `(t : (64, 'ffi) panSem$state).memory` `mi` >>
   wk `k + 152w` `Word (w2w (n2w env.ngroups : word32))`
      `(k + 144w =+ Word (w2w (n2w env.gs : word32))) (t : (64, 'ffi) panSem$state).memory` `mi` >>
   qabbrev_tac `M0 = (k + 152w =+ Word (w2w (n2w env.ngroups : word32))) ((k + 144w =+ Word (w2w (n2w env.gs : word32))) t.memory)` >>
   `ctrl_at M0 k env RB nr FB SB d ba` by simp[Abbr `M0`, ctrl_at_def, combinTheory.APPLY_UPDATE_THM, WORD_EQ_ADD_LCANCEL] >>
   qmatch_goalsub_abbrev_tac `evaluate (While _ _, t1)` >>
   qspecl_then [`env.ngroups`, `0`, `t1`, `0`, `mi`] mp_tac group_loop >>
   impl_tac);
val _ = e (simp[Abbr `t1`, FLOOKUP_UPDATE, tgroups_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC));
val _ = e (strip_tac >> qpat_x_assum `evaluate (While _ _, t1) = _` (fn th => REWRITE_TAC [th]) >>
   simp (Abbr `t1` :: ss) >> qexistsl_tac [`ck`, `M'`, `g1`, `m1`] >> fs[state_component_equality] >> rpt strip_tac >>
   `M' x = M0 x` by (qpat_x_assum `!x. _ ==> M' x = _` irule >> fs[wcell_def] >> metis_tac[]) >>
   fs[Abbr `M0`, combinTheory.APPLY_UPDATE_THM, wcell_def]);
val dispatch_correct = save_thm ("dispatch_correct", top_thm ());
val _ = drop ();

(* ---- The interpreter computes FahrGPU's dispatch ----
   Started on a laid-out control block with clock enough, and with gpu.pnk and gpuops.pnk in the code table, dispatch returns, and
   every word of every buffer the dispatch names holds what FahrGPU's dispatch says it does. *)
val _ = g `env = denv kern bufs handles bounds ngroups gs /\ 0 < ngroups /\ ngroups < dimword (:64) /\ 0 < gs /\ gs < dimword (:64) /\
   t.locals = FEMPTY |+ («k», ValWord k) /\ (!c. c < 25 ==> k + n2w (8 * c) IN (t : (64, 'ffi) panSem$state).memaddrs) /\
   t.memory k = Word RB /\ t.memory (k + 8w) = Word (n2w nr) /\ t.memory (k + 16w) = Word FB /\ t.memory (k + 24w) = Word SB /\
   t.memory (k + 32w) = Word (n2w d) /\ t.memory (k + 40w) = Word ba /\ t.memory (k + 96w) = Word (n2w gs) /\
   t.memory (k + 104w) = Word (n2w ngroups) /\
   taddrs t.memaddrs env RB nr FB d SB /\ stmt_at t.memory ro ba kern.body /\ sdepth kern.body <= d /\ stmt_ok nr kern.body /\
   gmem_at t.memory t.memaddrs k env bt baddr w 0 mi /\ (!h i. mi (G h i) = buf_mem bufs (G h i)) /\
   bounds_at t.memory t.memaddrs k env bd /\ dlayout rd k ro env bt bd baddr w RB nr FB d SB /\ ro SUBSET t.memaddrs /\
   gpu_in t.code /\ ops_in t.code /\
   grclk env (dispatch_fuel env kern + 1) (dispatch_fuel env kern) nr 0 ngroups (init_thread kern) (buf_mem bufs) <= t.clock ==>
   ?ck M'. evaluate (dispatch_body, t) = (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; clock := ck; memory := M'|>) /\
           (!b i. b < LENGTH handles /\ i < buf_size bufs (EL b handles) ==>
                  M' (baddr (EL b handles) + n2w (8 * i)) =
                  Word (w2w (EL i (EL (EL b handles) (dispatch kern bufs handles bounds ngroups gs))))) /\
           !x. (!j. j < gs ==> ~tcell (trg RB nr j) nr (tfb FB d j) d (tsp SB j) x) /\
               (!g a. vloc env g a ==> x <> addr baddr w a) /\ ~vcell k x /\ ~wcell k x ==> M' x = t.memory x`;
val _ = e (strip_tac >> drule ops_in_ok >> strip_tac >> mp_tac (Q.INST [`kern` |-> `kern`] dispatch_tgroups) >> (impl_tac >- simp[]) >> strip_tac >>
   mp_tac init_ok >> (impl_tac >- simp[]) >> strip_tac >>
   `env.gs = gs /\ env.ngroups = ngroups /\ env.handles = handles /\ env.sizes = buf_size bufs` by simp[denv_def] >>
   qabbrev_tac `fk = dispatch_fuel env kern` >>
   mp_tac (Q.INST [`n` |-> `fk + 1`, `m0` |-> `buf_mem bufs`] dispatch_correct) >>
   impl_tac);
val _ = e (simp[buf_mem_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >| [
     qpat_x_assum `ngroups < _` mp_tac >> simp[],
     qpat_x_assum `gs < _` mp_tac >> simp[],
     qpat_x_assum `grclk _ _ _ _ _ _ _ _ <= _` mp_tac >> simp[]]);
val _ = e (strip_tac >> qexistsl_tac [`ck`, `M'`] >> simp[] >> reverse conj_tac
   >- (rpt strip_tac >> qpat_x_assum `!x. _ ==> M' x = _` irule >> qpat_x_assum `env = _` SUBST_ALL_TAC >> rpt conj_tac >> fs[]) >>
   rpt strip_tac >>
   `MEM (EL b handles) handles` by simp[EL_MEM] >>
   `vloc env g1 (G (EL b handles) i)` by (simp[vloc_def] >> fs[]) >>
   qpat_x_assum `gmem_at M' _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [gmem_at_def]) >>
   first_x_assum drule >> simp[addr_def] >> strip_tac >>
   `EL b handles < LENGTH bufs` by (fs[buf_size_def] >> pop_assum mp_tac >> rw[]) >>
   simp[write_back_def, EL_MAPi, EL_GENLIST] >> fs[buf_size_def]);
val interp_dispatch = save_thm ("interp_dispatch", top_thm ());
val _ = drop ();
