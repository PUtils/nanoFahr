(* vm_step against step for every state: the stopped, out-of-fuel and bad-pc cases, then the opcode byte. A byte decode knows has its own
   theorem, as do 0 and 103; every other byte lies in one of six ranges between them, each with its theorem. With it, vm_run is proved
   against run with nothing assumed of vm_step. *)
Theory vmStepAll
Ancestors
  panSem panLang vmProg machine theorems calls vmStep vmLoop rich_list
  vmOpT0 vmOpT1 vmOpT2 vmOpT3 vmOpT4 vmOpT5 vmOpT6 vmOpT7 vmOpT16 vmOpT17 vmOpT18 vmOpT19 vmOpT20 vmOpT21 vmOpT22 vmOpT23 vmOpT24
  vmOpT25 vmOpT26 vmOpT27 vmOpT28 vmOpT29 vmOpT30 vmOpT31 vmOpT32 vmOpT33 vmOpT34 vmOpT35 vmOpT36 vmOpT37 vmOpT38 vmOpT39 vmOpT48
  vmOpT49 vmOpT50 vmOpT51 vmOpT64 vmOpT65 vmOpT80 vmOpT81 vmOpT82 vmOpT83 vmOpT96 vmOpT97 vmOpT98 vmOpT99 vmOpT100 vmOpT101
  vmOpT102 vmOpT103 vmOpT104 vmOpT105 vmOpT106 vmOpT107 vmOpT108
  vmOpIll8 vmOpIll40 vmOpIll52 vmOpIll66 vmOpIll84 vmOpIll109
Libs
  preamble

val ops = [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 48,
           49, 50, 51, 64, 65, 80, 81, 82, 83, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108];
val op_thms = map (fn n => (n, DB.fetch ("vmOpT" ^ Int.toString n) ("vm_step_op" ^ Int.toString n))) ops;
val ranges = [(8, 15), (40, 47), (52, 63), (66, 79), (84, 95), (109, 255)];
val ill_thms = map (fn (lo, _) => DB.fetch ("vmOpIll" ^ Int.toString lo) ("vm_step_ill" ^ Int.toString lo)) ranges;
val nt = numSyntax.term_of_int;
val known = listSyntax.mk_list (map nt ops, ``:num``);
val split_tm = list_mk_disj (``MEM n ^known`` ::
  map (fn (lo, hi) => ``^(nt lo) <= n /\ n <= ^(nt hi)``) ranges);

(* Every byte is one decode knows, 0 or 103, or lies in a range between them: checked for each of the 256. *)
Theorem byte_split[local]:
  !n. n < 256 ==> ^split_tm
Proof
  rpt (CHANGED_TAC (CONV_TAC (numLib.BOUNDED_FORALL_CONV EVAL))) >> simp[]
QED

(* srw_ss leaves most bytes as w2n b = N and turns a few into b = Nw: bring each to b = n2w N. *)
val norm_byte = pop_assum (fn th => assume_tac (if is_eq (concl th) andalso wordsSyntax.is_w2n (lhs (concl th))
                  then REWRITE_RULE [wordsTheory.n2w_w2n] (AP_TERM ``n2w : num -> word8`` th) else th));

(* A theorem for an instruction that leaves the host alone, in vm_step_ok's form: the hosts are the oracle's, the world the FFI state,
   and its 200 ticks are within step_clock. *)
Theorem lift_old[local]:
  (?ck M'. evaluate (vm_step_body, t) = (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; clock := ck; memory := M' |>) /\
     t.clock <= ck + 200 /\ ck <= t.clock /\ rep k r m c h M' t.memaddrs t.be p (FST (step fo ffi_hosts p s t.ffi)) /\
     SND (step fo ffi_hosts p s t.ffi) = t.ffi) ==>
  ?ck M'. evaluate (vm_step_body, t) =
      (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; clock := ck; memory := M'; ffi := SND (step fo ffi_hosts p s t.ffi) |>) /\
    t.clock <= ck + (300 + LENGTH h.caps + 3 * p.io_cap) /\ ck <= t.clock /\
    rep k r m c h M' t.memaddrs t.be p (FST (step fo ffi_hosts p s t.ffi))
Proof
  rw[] >> qexistsl_tac [`ck`, `M'`] >> simp[panSemTheory.state_component_equality]
QED

(* The opcode's own theorem, picked by the byte the assumptions give; the two host calls are already in vm_step_ok's form. rw would
   reorder the record update in the goal so that no opcode theorem matches it, hence rewrite_tac below. *)
fun pick_tac (asl, w) =
  let fun num_of a = let val (l, r) = dest_eq a
                         val _ = if l ~~ ``p.code_byte (8 * s.pc)`` then () else raise ERR "pick" ""
                     in numSyntax.int_of_term (fst (wordsSyntax.dest_n2w r)) end
      val n = tryfind num_of asl
      val th = snd (valOf (List.find (fn (m, _) => m = n) op_thms))
  in (if n = 64 orelse n = 65 then irule th >> simp[] else irule lift_old >> irule th >> simp[]) (asl, w) end;

Theorem vm_step_correct:
  vm_step_ok fo (:'ffi)
Proof
  rewrite_tac[vm_step_ok_def, step_clock_def] >> rpt strip_tac >>
  Cases_on `s.stat = Running`
  >- (Cases_on `s.fuel = 0` >- (irule lift_old >> irule vm_step_no_fuel >> simp[]) >>
      Cases_on `s.pc < p.code_len` >- (
        `w2n (p.code_byte (8 * s.pc)) < 256` by (mp_tac (Q.ISPEC `p.code_byte (8 * s.pc)` wordsTheory.w2n_lt) >> simp[]) >>
        drule byte_split >> rpt strip_tac
        >- (pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
            norm_byte >> pick_tac) >>
        FIRST (map (fn th => irule lift_old >> irule th >> simp[] >> NO_TAC) ill_thms)) >>
      irule lift_old >> irule vm_step_bad_pc >> simp[]) >>
  drule_all vm_step_stopped >> strip_tac >>
  qexistsl_tac [`t.clock`, `t.memory`] >> simp[panSemTheory.state_component_equality] >> simp[step_def]
QED

(* vm_run, with nothing assumed of vm_step: from a running machine with clock for every step it can take, it returns the status of the
   stopped machine run gives, its memory representing that machine and the FFI state the host's world after it. The hosts are what the
   oracle answers to @host and @hostio, and host_ok is all that is assumed of the oracle. *)
Theorem vm_run_implements_run:
  rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\
  layout k r m c h t.memaddrs p /\ s.stat = Running /\ t.code = vm_code /\ t.locals = FEMPTY |+ («k», ValWord k) /\
  host_ok t.ffi.oracle /\ (!pc i. fetch p pc = SOME i ==> implemented i) /\ (step_clock h p + 3) * (s.fuel + 1) <= t.clock ==>
  ?ck M'. evaluate (vm_run_body, t) =
      (SOME (Return (ValWord (stat_code (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)).stat))),
       t with <|locals := FEMPTY; clock := ck; memory := M'; ffi := SND (run fo ffi_hosts (SUC s.fuel) p s t.ffi)|>) /\
    rep k r m c h M' t.memaddrs t.be p (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)) /\
    (FST (run fo ffi_hosts (SUC s.fuel) p s t.ffi)).stat <> Running
Proof
  rpt strip_tac >> irule vm_run_correct >> simp[vm_step_correct] >> metis_tac[]
QED
