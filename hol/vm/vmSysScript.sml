(* Several instances in one Pancake memory: vm_sys_run, in sys.pnk, against the machine's sys_run. Each instance keeps the
   single-instance layout; what is added is that no instance writes a word another reads, nor the arrays naming the instances and the
   schedule. Then each entry of the schedule is one call of vm_step, which changes only its own instance (vm_step's frame), so every
   other instance's rep survives it (rep_frame). *)
Theory vmSys
Ancestors
  panSem panLang vmProg vmFloatProg vmSysProg machine theorems calls vmStep vmLoop vmStepAll
Libs
  preamble vmTacsLib vmLookupLib

(* The words rep reads: the control block, the registers, the code and memory bytes' words, the capability table and the scratch
   buffers. *)
Definition rd_def:
  rd k r m c (h : hblk) p a <=> MEM a (ctrl k) \/ (?i. i < 16 /\ a = r + (n2w i << 3)) \/
    (?j. j < 8 * p.code_len /\ a = byte_align (c + n2w j)) \/ (?j. j < p.mem_size /\ a = byte_align (m + n2w j)) \/
    (?i. i < LENGTH h.caps /\ a = h.tb + (n2w i << 3)) \/
    (?j. j < 24 + p.io_cap /\ a = byte_align (h.sb + n2w j)) \/ (?j. j < 16 + p.io_cap /\ a = byte_align (h.ob + n2w j))
End

Theorem mlb_cong[local]:
  M' (byte_align x) = M (byte_align x) ==> mem_load_byte M' dm be x = mem_load_byte M dm be x
Proof
  rw[mem_load_byte_def]
QED

(* rep depends on memory only at the words rd names. *)
Theorem rep_frame:
  rep k r m c h M dm be p s /\ (!a. rd k r m c h p a ==> M' a = M a) ==> rep k r m c h M' dm be p s
Proof
  strip_tac >>
  `(!a. MEM a (ctrl k) ==> M' a = M a) /\ (!i. i < 16 ==> M' (r + (n2w i << 3)) = M (r + (n2w i << 3))) /\
   (!i. i < LENGTH h.caps ==> M' (h.tb + (n2w i << 3)) = M (h.tb + (n2w i << 3))) /\
   (!j. j < 8 * p.code_len ==> mem_load_byte M' dm be (c + n2w j) = mem_load_byte M dm be (c + n2w j)) /\
   (!j. j < p.mem_size ==> mem_load_byte M' dm be (m + n2w j) = mem_load_byte M dm be (m + n2w j)) /\
   (!j. j < 24 + p.io_cap ==> mem_load_byte M' dm be (h.sb + n2w j) = mem_load_byte M dm be (h.sb + n2w j)) /\
   (!j. j < 16 + p.io_cap ==> mem_load_byte M' dm be (h.ob + n2w j) = mem_load_byte M dm be (h.ob + n2w j))`
     by (rpt conj_tac >> rpt strip_tac >> TRY (irule mlb_cong) >> first_x_assum irule >> rewrite_tac[rd_def] >> metis_tac[]) >>
  `!a. MEM a (ctrl k) ==> M' a = M a` by simp[] >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) [ctrl_def, DISJ_IMP_THM, FORALL_AND_THM]) >>
  fs[rep_def]
QED

(* Instance i of n has its control block at kf i, registers at rf i, memory at mf i, code at cf i and host block hf i; word i from ks
   holds kf i. *)
Definition sys_rep_def:
  sys_rep ks (n:num) kf rf mf cf hf (M : word64 -> 64 word_lab) dm be progs ss <=>
    !i. i < n ==> M (ks + (n2w i << 3)) = Word (kf i) /\ rep (kf i) (rf i) (mf i) (cf i) (hf i) M dm be (progs i) (ss i)
End

(* The words some instance's step may write. *)
Definition sys_wr_def:
  sys_wr (n:num) kf rf mf hf progs a <=> ?i:num. i < n /\ wr (kf i) (rf i) (mf i) (hf i) (progs i) a
End

(* Each instance is laid out as one alone; no instance writes a word another reads; and the instance and schedule arrays are
   addressable and written by none. Instances may share what they only read, such as code or a capability table. *)
Definition sys_layout_def:
  sys_layout ks (n:num) kf rf mf cf hf dm progs sp (len:num) <=>
    n < 2 ** 64 /\ len < 2 ** 64 /\
    (!i. i < n ==> layout (kf i) (rf i) (mf i) (cf i) (hf i) dm (progs i)) /\
    (!i j a. i < n /\ j < n /\ i <> j /\ wr (kf i) (rf i) (mf i) (hf i) (progs i) a ==>
             ~rd (kf j) (rf j) (mf j) (cf j) (hf j) (progs j) a) /\
    (!i. i < n ==> ks + (n2w i << 3) IN dm /\ ~sys_wr n kf rf mf hf progs (ks + (n2w i << 3))) /\
    (!j. j < len ==> sp + (n2w j << 3) IN dm /\ ~sys_wr n kf rf mf hf progs (sp + (n2w j << 3)))
End

(* The schedule array holds the schedule. *)
Definition sched_at_def:
  sched_at (M : word64 -> 64 word_lab) sp sched <=> !j. j < LENGTH sched ==> M (sp + (n2w j << 3)) = Word (n2w (EL j sched))
End

Theorem res_var_other[local]:
  x <> y ==> FLOOKUP (res_var l (x, v)) y = FLOOKUP l y
Proof
  Cases_on `v` >> rw[res_var_def, FLOOKUP_UPDATE, DOMSUB_FLOOKUP_THM]
QED

Theorem seq_annot[local]:
  evaluate (Seq (Annot a b) X, s) = evaluate (X, s)
Proof
  simp[evaluate_def]
QED

val is_con = fn c => fn t => (fst (dest_const (fst (strip_comb t))) = c) handle _ => false;
val W = find_term (is_con "While") (rhs (concl vm_sys_run_body_def));
val CONT = rand (find_term (is_con "DecCall") W);
val mem_ss = [mem_load_def, mem_stores_def, mem_store_def, flatten_def, combinTheory.APPLY_UPDATE_THM, flag];
val cvs = Q.INST [`rt` |-> `«z»`] (SPEC_ALL call_vm_step)
  |> (fn th => INST [valOf (List.find (fn v => fst (dest_var v) = "p1") (free_vars (concl th))) |-> CONT] th);

(* The loop, from entry j of the schedule: each entry costs its instance's step_clock and 3 ticks, the loop's, the call's and
   vm_step's. *)
Theorem sys_loop:
  !d j ss (t : (64, 'ffi) panSem$state). vm_step_ok fo (:'ffi) /\ j + d = LENGTH sched /\
    sys_rep ks n kf rf mf cf hf t.memory t.memaddrs t.be progs ss /\ sys_layout ks n kf rf mf cf hf t.memaddrs progs sp (LENGTH sched) /\
    sched_at t.memory sp sched /\ EVERY (\i. i < n) sched /\ core_in t.code /\ float_in t.code /\ host_ok t.ffi.oracle /\
    FLOOKUP t.locals «j» = SOME (ValWord (n2w j)) /\ FLOOKUP t.locals «len» = SOME (ValWord (n2w (LENGTH sched))) /\
    FLOOKUP t.locals «sp» = SOME (ValWord sp) /\ FLOOKUP t.locals «ks» = SOME (ValWord ks) /\
    FLOOKUP t.locals «n» = SOME (ValWord (n2w n)) /\
    SUM (MAP (\i. step_clock (hf i) (progs i) + 3) (DROP j sched)) <= t.clock ==>
    ?ck M' lc. evaluate (^W, t) =
        (NONE, t with <|locals := lc; clock := ck; memory := M'; ffi := SND (sys_run fo ffi_hosts progs (DROP j sched) ss t.ffi)|>) /\
      (!a. ~sys_wr n kf rf mf hf progs a ==> M' a = t.memory a) /\
      sys_rep ks n kf rf mf cf hf M' t.memaddrs t.be progs (FST (sys_run fo ffi_hosts progs (DROP j sched) ss t.ffi))
Proof
  Induct >> rpt strip_tac
  (* The schedule is done: the loop is left with nothing changed. *)
  >- (ONCE_REWRITE_TAC [evaluate_def] >> fs[eval_def, asmTheory.word_cmp_def] >> rpt BasicProvers.VAR_EQ_TAC >> simp[] >>
      qexistsl_tac [`t.clock`, `t.memory`, `t.locals`] >>
      simp[panSemTheory.state_component_equality, sys_run_def, rich_listTheory.DROP_LENGTH_NIL]) >>
  (* Entry j names instance e: read it and its control block. *)
  `j < LENGTH sched /\ LENGTH sched < 2 ** 64 /\ n < 2 ** 64` by fs[sys_layout_def] >>
  `DROP j sched = EL j sched :: DROP (SUC j) sched` by simp[rich_listTheory.DROP_EL_CONS, arithmeticTheory.ADD1] >>
  `EL j sched < n` by fs[listTheory.EVERY_EL] >>
  qabbrev_tac `e = EL j sched` >> fs[] >>
  `sp + (n2w j << 3) IN t.memaddrs /\ ks + (n2w e << 3) IN t.memaddrs` by fs[sys_layout_def] >>
  `t.memory (sp + (n2w j << 3)) = Word (n2w e) /\ t.memory (ks + (n2w e << 3)) = Word (kf e)`
     by fs[sched_at_def, sys_rep_def, Abbr `e`] >>
  ONCE_REWRITE_TAC [evaluate_def] >> simp[eval_def, asmTheory.word_cmp_def, wordsTheory.word_lo_n2w] >>
  simp (mem_ss @ run_ss @ [wordsTheory.word_lo_n2w, dec_clock_def]) >>
  (* One vm_step on instance e. *)
  simp[seq_annot] >> qmatch_goalsub_abbrev_tac `evaluate (DecCall _ _ _ _ _, T1)` >>
  mp_tac (Q.INST [`t` |-> `T1`, `k` |-> `kf (e:num)`, `r` |-> `rf (e:num)`, `m` |-> `mf (e:num)`, `c` |-> `cf (e:num)`,
                  `h` |-> `hf (e:num)`, `p` |-> `progs (e:num)`, `s` |-> `ss (e:num)`] cvs) >>
  impl_tac >- (fs[Abbr `T1`, FLOOKUP_UPDATE, listTheory.SUM] >> fs[sys_rep_def, sys_layout_def]) >>
  strip_tac >> simp[] >>
  fs[Abbr `T1`] >> simp (run_ss @ mem_ss @ [seq_annot]) >> simp[sys_run_def, sys_step_def] >>
  Cases_on `step fo ffi_hosts (progs e) (ss e) t.ffi` >> rename1 `_ = (s1, w1)` >> fs[] >>
  (* The rest of the schedule, by the induction hypothesis. *)
  qmatch_goalsub_abbrev_tac `evaluate (_, st2)` >>
  `w1.oracle = t.ffi.oracle` by metis_tac[step_oracle, pairTheory.SND] >>
  `!a. ~wr (kf e) (rf e) (mf e) (hf e) (progs e) a ==> M' a = t.memory a` by fs[frame_def] >>
  `!a. ~sys_wr n kf rf mf hf progs a ==> M' a = t.memory a` by (rw[sys_wr_def] >> metis_tac[]) >>
  first_x_assum (qspecl_then [`SUC j`, `(e =+ s1) ss`, `st2`] mp_tac) >>
  impl_tac
  >- (simp[Abbr `st2`, res_var_other, FLOOKUP_UPDATE, arithmeticTheory.ADD1, wordsTheory.word_add_n2w] >>
      qpat_assum `sys_layout _ _ _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [sys_layout_def]) >>
      qpat_assum `sys_rep _ _ _ _ _ _ _ _ _ _ _ _` (assume_tac o REWRITE_RULE [sys_rep_def]) >> rpt conj_tac
      (* Every other instance is where it was: e wrote nothing it reads. *)
      >- (rw[sys_rep_def, combinTheory.APPLY_UPDATE_THM] >>
          Cases_on `e = i` >> fs[] >>
          irule rep_frame >> qexists_tac `t.memory` >> reverse conj_tac >- metis_tac[] >>
          rpt strip_tac >> qpat_x_assum `!a. ~wr _ _ _ _ _ a ==> _` irule >> metis_tac[])
      >- (rw[sched_at_def] >> `~sys_wr n kf rf mf hf progs (sp + (n2w j' << 3))` by metis_tac[] >> fs[sched_at_def])
      >> fs[listTheory.SUM, arithmeticTheory.ADD1]) >>
  strip_tac >> qexistsl_tac [`ck'`, `M''`, `lc`] >> fs[Abbr `st2`, panSemTheory.state_component_equality]
QED

(* vm_sys_run, with nothing assumed of vm_step: from instances rep relates to the machines ss of progs, laid out apart, with a
   schedule naming only instances and clock for every entry, it returns 0 with memory representing what sys_run gives, the FFI state
   the host's world after it, and every word no instance may write unchanged. *)
Theorem vm_sys_run_correct:
  sys_rep ks n kf rf mf cf hf (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be progs ss /\
  sys_layout ks n kf rf mf cf hf t.memaddrs progs sp (LENGTH sched) /\ sched_at t.memory sp sched /\ EVERY (\i. i < n) sched /\
  core_in t.code /\ float_in t.code /\ host_ok t.ffi.oracle /\
  FLOOKUP t.locals «ks» = SOME (ValWord ks) /\ FLOOKUP t.locals «n» = SOME (ValWord (n2w n)) /\
  FLOOKUP t.locals «sp» = SOME (ValWord sp) /\ FLOOKUP t.locals «len» = SOME (ValWord (n2w (LENGTH sched))) /\
  FLOOKUP t.locals «j» = NONE /\ SUM (MAP (\i. step_clock (hf i) (progs i) + 3) sched) <= t.clock ==>
  ?ck M'. evaluate (vm_sys_run_body, t) =
      (SOME (Return (ValWord 0w)),
       t with <|locals := FEMPTY; clock := ck; memory := M'; ffi := SND (sys_run ieee_ops ffi_hosts progs sched ss t.ffi)|>) /\
    (!a. ~sys_wr n kf rf mf hf progs a ==> M' a = t.memory a) /\
    sys_rep ks n kf rf mf cf hf M' t.memaddrs t.be progs (FST (sys_run ieee_ops ffi_hosts progs sched ss t.ffi))
Proof
  rpt strip_tac >> simp (vm_sys_run_body_def :: seq_annot :: run_ss) >>
  qspecl_then [`LENGTH sched`, `0`, `ss`, `t with locals := t.locals |+ («j», ValWord 0w)`] mp_tac
    (Q.GENL [`d`, `j`, `ss`, `t`] (Q.INST [`fo` |-> `ieee_ops`] (SPEC_ALL sys_loop))) >>
  simp[FLOOKUP_UPDATE, vm_step_correct] >> strip_tac >>
  simp (run_ss @ [size_of_shape_def, seq_annot]) >> qexistsl_tac [`ck`, `M'`] >> simp[panSemTheory.state_component_equality]
QED

val vsr = Q.GENL [`t`, `progs`, `ss`] (SPEC_ALL vm_sys_run_correct);

(* Non-interference, for the Pancake: two systems laid out alike, agreeing on instance i, whose other instances hold no capability,
   leave instance i in the same machine state and the host's world the same, whatever else they hold. *)
Theorem vm_sys_non_interference:
  sys_rep ks n kf rf mf cf hf (t1 : (64, 'ffi) panSem$state).memory t1.memaddrs t1.be progs1 ss1 /\
  sys_rep ks n kf rf mf cf hf (t2 : (64, 'ffi) panSem$state).memory t2.memaddrs t2.be progs2 ss2 /\
  sys_layout ks n kf rf mf cf hf t1.memaddrs progs1 sp (LENGTH sched) /\ sys_layout ks n kf rf mf cf hf t2.memaddrs progs2 sp (LENGTH sched) /\
  sched_at t1.memory sp sched /\ sched_at t2.memory sp sched /\ EVERY (\i. i < n) sched /\
  core_in t1.code /\ float_in t1.code /\ core_in t2.code /\ float_in t2.code /\ host_ok t1.ffi.oracle /\ t2.ffi = t1.ffi /\
  t1.locals = t2.locals /\
  FLOOKUP t1.locals «ks» = SOME (ValWord ks) /\ FLOOKUP t1.locals «n» = SOME (ValWord (n2w n)) /\
  FLOOKUP t1.locals «sp» = SOME (ValWord sp) /\ FLOOKUP t1.locals «len» = SOME (ValWord (n2w (LENGTH sched))) /\
  FLOOKUP t1.locals «j» = NONE /\
  SUM (MAP (\i. step_clock (hf i) (progs1 i) + 3) sched) <= t1.clock /\
  SUM (MAP (\i. step_clock (hf i) (progs2 i) + 3) sched) <= t2.clock /\
  i < n /\ progs1 i = progs2 i /\ ss1 i = ss2 i /\
  (!j c. j <> i ==> ~(progs1 j).granted c) /\ (!j c. j <> i ==> ~(progs2 j).granted c) ==>
  ?ck1 M1 ck2 M2 s w.
    evaluate (vm_sys_run_body, t1) = (SOME (Return (ValWord 0w)), t1 with <|locals := FEMPTY; clock := ck1; memory := M1; ffi := w|>) /\
    evaluate (vm_sys_run_body, t2) = (SOME (Return (ValWord 0w)), t2 with <|locals := FEMPTY; clock := ck2; memory := M2; ffi := w|>) /\
    rep (kf i) (rf i) (mf i) (cf i) (hf i) M1 t1.memaddrs t1.be (progs1 i) s /\
    rep (kf i) (rf i) (mf i) (cf i) (hf i) M2 t2.memaddrs t2.be (progs1 i) s
Proof
  rpt strip_tac >>
  qspecl_then [`t1`, `progs1`, `ss1`] mp_tac vsr >> impl_tac >- fs[] >> strip_tac >>
  qspecl_then [`t2`, `progs2`, `ss2`] mp_tac vsr >> impl_tac >- (qpat_x_assum `t1.locals = t2.locals` (fn th => fs[SYM th])) >>
  strip_tac >>
  qspecl_then [`ieee_ops`, `ffi_hosts`, `sched`, `progs1`, `progs2`, `ss1`, `ss2`, `t1.ffi`] mp_tac
    (Q.GENL [`fo`, `host`] non_interference) >>
  impl_tac >- fs[] >> strip_tac >>
  qexistsl_tac [`ck`, `M'`, `ck'`, `M''`, `FST (sys_run ieee_ops ffi_hosts progs1 sched ss1 t1.ffi) i`,
                `SND (sys_run ieee_ops ffi_hosts progs1 sched ss1 t1.ffi)`] >>
  fs[sys_rep_def] >> metis_tac[]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("rep_frame", rep_frame), ("sys_loop", sys_loop), ("vm_sys_run_correct", vm_sys_run_correct),
           ("vm_sys_non_interference", vm_sys_non_interference)];
