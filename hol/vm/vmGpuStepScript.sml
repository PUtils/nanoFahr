(* One pass of vm_gpu_step, in gpurun.pnk, down to what it calls: a step that is not on the GPU capability, or is refused, is vm_step's;
   a word call on it answers 0; and a byte call on it is the one call of gpu_chan, its reply and length put in registers 0 and 1. What
   gpu_chan does is gpu/run's. *)
Theory vmGpuStep
Ancestors
  panSem panLang vmProg vmFloatProg machine arith helpers calls funs hostFuns vmStep vmLoop vmStepAll vmHost vmHostIo vmGpuProg
Libs
  preamble wordsLib vmTacsLib vmLookupLib vmOpsLib vmHostLib

(* ---- The instruction, from its bytes ---- *)

Theorem cond_some[local]:
  ((if q then u else v) = SOME y) <=> (q /\ u = SOME y \/ ~q /\ v = SOME y)
Proof
  rw[]
QED
Theorem decode_host[local]:
  (decode op a b c imm = SOME (Host cap) ==> op = 64 /\ a = 0 /\ b = 0 /\ c = 0) /\
  (decode op a b c imm = SOME (HostIo cap) ==> op = 65 /\ a = 0 /\ b = 0 /\ c = 0)
Proof
  conj_tac >> rewrite_tac[decode_def, LET_THM] >> BETA_TAC >> simp_tac (srw_ss()) [cond_some] >> Cases_on `alu_of_opcode op` >> simp_tac (srw_ss()) [cond_some] >> strip_tac >>
  asm_rewrite_tac[]
QED
Theorem fetch_host_inv:
  (fetch p i = SOME (Host cap) ==>
     p.code_byte (8 * i) = 64w /\ p.code_byte (8 * i + 1) = 0w /\ p.code_byte (8 * i + 2) = 0w /\ p.code_byte (8 * i + 3) = 0w) /\
  (fetch p i = SOME (HostIo cap) ==>
     p.code_byte (8 * i) = 65w /\ p.code_byte (8 * i + 1) = 0w /\ p.code_byte (8 * i + 2) = 0w /\ p.code_byte (8 * i + 3) = 0w)
Proof
  `!k. i * 8 + k = 8 * i + k` by simp[] >>
  simp_tac std_ss [fetch_def, LET_THM, cond_some] >> rpt strip_tac >> imp_res_tac decode_host >> fs[] >>
  Cases_on `p.code_byte (8 * i)` >> Cases_on `p.code_byte (8 * i + 1)` >> Cases_on `p.code_byte (8 * i + 2)` >>
  Cases_on `p.code_byte (8 * i + 3)` >> fs[]
QED

(* What the evaluation reads, in the forms it reads it. *)
Theorem step_reads:
  rep k r m c h M dm be p s /\ layout k r m c h dm p ==>
  k IN dm /\ k + 8w IN dm /\ k + 16w IN dm /\ k + 32w IN dm /\ k + 40w IN dm /\ k + 48w IN dm /\ k + 56w IN dm /\ k + 64w IN dm /\
  k + 80w IN dm /\ k + 88w IN dm /\ k + 96w IN dm /\
  M k = Word (n2w s.pc) /\ M (k + 8w) = Word (n2w s.fuel) /\ M (k + 16w) = Word (stat_code s.stat) /\ M (k + 32w) = Word r /\
  M (k + 40w) = Word m /\ M (k + 48w) = Word (n2w p.mem_size) /\ M (k + 56w) = Word c /\ M (k + 64w) = Word (n2w p.code_len) /\
  M (k + 80w) = Word h.tb /\ M (k + 88w) = Word (n2w (LENGTH h.caps)) /\ M (k + 96w) = Word (n2w p.io_cap) /\
  r IN dm /\ r + 8w IN dm /\ r + 16w IN dm /\ r + 24w IN dm /\ r + 32w IN dm /\ r + 40w IN dm /\
  M (r + 8w) = Word (s.regs 1) /\ M (r + 16w) = Word (s.regs 2) /\ M (r + 24w) = Word (s.regs 3) /\ M (r + 32w) = Word (s.regs 4) /\
  M (r + 40w) = Word (s.regs 5) /\ ~MEM r (ctrl k) /\ ~MEM (r + 8w) (ctrl k) /\ ~MEM (r + 16w) (ctrl k) /\ ~MEM (r + 24w) (ctrl k) /\
  ~MEM (r + 32w) (ctrl k) /\ ~MEM (r + 40w) (ctrl k) /\
  (!j. j < LENGTH h.caps ==> h.tb + (n2w j << 3) IN dm /\ M (h.tb + (n2w j << 3)) = Word (EL j h.caps)) /\
  LENGTH h.caps < 2 ** 64 /\ p.mem_size < 2 ** 64 /\ p.io_cap < 2 ** 64 /\ p.code_len < 2 ** 64 /\ s.pc < 2 ** 64 /\ s.fuel < 2 ** 64
Proof
  strip_tac >>
  `!i. i < 16 ==> r + (n2w i << 3) IN dm /\ ~MEM (r + (n2w i << 3)) (ctrl k) /\ M (r + (n2w i << 3)) = Word (s.regs i)`
     by fs[rep_def, layout_def] >>
  pop_assum (fn th => map_every (fn i => mp_tac (SIMP_RULE (bool_ss ++ numSimps.REDUCE_ss) [] (Q.SPEC i th)))
                        [`0`, `1`, `2`, `3`, `4`, `5`]) >>
  rewrite_tac[] >> simp_tac (srw_ss()) [] >> rpt strip_tac >> fs[rep_def, layout_def, ctrl_def]
QED
Theorem step_bytes[local]:
  rep k r m c h M dm be p s /\ layout k r m c h dm p /\ s.pc < p.code_len ==>
  mem_load_byte M dm be (c + (n2w s.pc << 3)) = SOME (p.code_byte (8 * s.pc)) /\
  mem_load_byte M dm be (c + (n2w s.pc << 3) + 1w) = SOME (p.code_byte (8 * s.pc + 1)) /\
  mem_load_byte M dm be (c + (n2w s.pc << 3) + 2w) = SOME (p.code_byte (8 * s.pc + 2)) /\
  mem_load_byte M dm be (c + (n2w s.pc << 3) + 3w) = SOME (p.code_byte (8 * s.pc + 3)) /\
  mem_load_byte M dm be (c + (n2w s.pc << 3) + 4w) = SOME (p.code_byte (8 * s.pc + 4)) /\
  mem_load_byte M dm be (c + (n2w s.pc << 3) + 5w) = SOME (p.code_byte (8 * s.pc + 5)) /\
  mem_load_byte M dm be (c + (n2w s.pc << 3) + 6w) = SOME (p.code_byte (8 * s.pc + 6)) /\
  mem_load_byte M dm be (c + (n2w s.pc << 3) + 7w) = SOME (p.code_byte (8 * s.pc + 7))
Proof
  strip_tac >>
  `!j. j < 8 ==> mem_load_byte M dm be (c + (n2w s.pc << 3) + n2w j) = SOME (p.code_byte (8 * s.pc + j))` by metis_tac[code_bytes] >>
  pop_assum (fn th => map_every (fn j => mp_tac (Q.SPEC j th)) [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`]) >> simp[]
QED
val immw = ``(n2w (w2n (p.code_byte (8 * s.pc + 4))) || n2w (w2n (p.code_byte (8 * s.pc + 5))) << 8 ||
             n2w (w2n (p.code_byte (8 * s.pc + 6))) << 16 || n2w (w2n (p.code_byte (8 * s.pc + 7))) << 24) : word64``;

(* ---- One construct at a time ---- *)

(* Each construct's evaluation from what its expressions evaluate to, so nothing is unfolded before it is reached. *)
Theorem s_dec[local]:
  eval t e = SOME (ValWord w) ==>
  evaluate (Dec x One e p, (t : (64, 'ffi) panSem$state)) =
    (\(res, st). (res, st with locals := res_var st.locals (x, FLOOKUP t.locals x)))
      (evaluate (p, t with locals := t.locals |+ (x, ValWord w)))
Proof
  rw[evaluate_def, shape_of_def]
QED
Theorem s_if[local]:
  eval t e = SOME (ValWord w) ==> evaluate (If e p q, (t : (64, 'ffi) panSem$state)) = evaluate (if w <> 0w then p else q, t)
Proof
  rw[evaluate_def]
QED
Theorem s_store[local]:
  eval t e1 = SOME (ValWord a) ==> eval t e2 = SOME (ValWord w) ==> a IN t.memaddrs ==>
  evaluate (Store e1 e2, (t : (64, 'ffi) panSem$state)) = (NONE, t with memory := (a =+ Word w) t.memory)
Proof
  rw[evaluate_def, mem_stores_def, mem_store_def, flatten_def]
QED
Theorem s_ret[local]:
  eval t e = SOME (ValWord w) ==>
  evaluate (Return e, (t : (64, 'ffi) panSem$state)) = (SOME (Return (ValWord w)), t with locals := FEMPTY)
Proof
  strip_tac >> asm_simp_tac (srw_ss()) (size_of_shape_def :: run_ss)
QED
Theorem s_seq[local]:
  evaluate (Seq a b, (t : (64, 'ffi) panSem$state)) =
    (\(res, s1). if res = NONE then evaluate (b, s1) else (res, s1)) (evaluate (a, t))
Proof
  simp[evaluate_def] >> pairarg_tac >> simp[]
QED
Theorem s_annot[local]:
  evaluate (Seq (Annot a b) X, (s : (64, 'ffi) panSem$state)) = evaluate (X, s) /\ evaluate (panLang$Skip, s) = (NONE, s)
Proof
  simp[evaluate_def]
QED

val ERR = mk_HOL_ERR "vmGpuStep";
val ev_ss = mem_ss0 @ tl run_ss;
(* The evaluation reached: one whose state has no bound variable, innermost. *)
fun is_ev t = (let val (f, args) = strip_comb t in fst (dest_const f) = "evaluate" andalso length args = 1 end) handle _ => false;
fun reached (asl, w) =
  let val fvs = free_varsl (w :: asl)
  in List.filter (fn tm => List.all (fn v => op_mem aconv v fvs) (free_vars tm)) (find_terms is_ev w) end;
fun step_eq asl tm =
  let val (pr, st) = pairSyntax.dest_pair (rand tm)
      val (hd_c, args) = strip_comb pr
      val facts = map ASSUME asl
      fun ev e = SIMP_CONV (srw_ss()) (facts @ ev_ss) (list_mk_icomb (``eval : (64, 'ffi) panSem$state -> 64 panLang$exp -> 64 v option``, [st, e]))
      fun pv e = EQT_ELIM (SIMP_CONV (srw_ss()) (facts @ ev_ss) e)
  in case fst (dest_const hd_c) of
       "Dec" => PART_MATCH lhs (MATCH_MP s_dec (ev (List.nth (args, 2)))) tm
     | "If" => PART_MATCH lhs (MATCH_MP s_if (ev (hd args))) tm
     | "Return" => PART_MATCH lhs (MATCH_MP s_ret (ev (hd args))) tm
     | "Store" => let val th = MATCH_MP (MATCH_MP s_store (ev (hd args))) (ev (List.nth (args, 1)))
                  in PART_MATCH lhs (MP th (pv (fst (dest_imp (concl th))))) tm end
     | "Seq" => (REWR_CONV (CONJUNCT1 s_annot) tm handle HOL_ERR _ => REWR_CONV s_seq tm)
     | "Skip" => REWR_CONV (CONJUNCT2 s_annot) tm
     | c => raise ERR "step_eq" c
  end;
(* Removing a variable, by cases and not by an if: the if has the rest of the map in both branches, twice the work at each variable. *)
val domsub_ne = prove(``k1 <> k2 ==> (fm |+ (k1, v)) \\ k2 = (fm \\ k2) |+ (k1, v)``, rw[finite_mapTheory.DOMSUB_FUPDATE_THM]);
val loc_ss = [res_var_def, FLOOKUP_UPDATE, finite_mapTheory.DOMSUB_FUPDATE, domsub_ne, finite_mapTheory.DOMSUB_FEMPTY,
              finite_mapTheory.DOMSUB_FLOOKUP_THM];
(* The locals t starts with, so that a finished block's locals are worked out at once. *)
fun loc_th asl = map ASSUME (List.filter (fn a => is_eq a andalso can (match_term ``(t : (64, 'ffi) panSem$state).locals``) (lhs a)) asl);
(* A block that has ended gives its result to the one around it. From the inside out: all at once, each level copies the one inside. *)
fun unwind ths tm =
  if is_comb tm andalso pairSyntax.is_pair (rand tm) andalso pairSyntax.is_pabs (rator tm)
  then (pairLib.GEN_BETA_CONV THENC SIMP_CONV (srw_ss()) ths) tm else raise ERR "unwind" "";
fun pstep (g as (asl, w)) =
  let val th = tryfind (step_eq asl) (reached g)
      val ths = loc_th asl @ loc_ss
  in (PURE_ONCE_REWRITE_TAC [th] >> TRY (CONV_TAC (DEPTH_CONV (unwind ths))) >> simp_tac (srw_ss()) ths) g end;

val pcall = host_call_tac [call_has_cap, call_fits, call_reg, call_goto, call_next] mem_ss0 >> simp_tac (srw_ss()) [set_var_def];
val prun = rpt (pstep ORELSE pcall);

(* The io limit, in the form the program tests it. *)
val hs64 = prove(``b < 2 ** 64 /\ w2n (x : word64) <= b ==> n2w b >=+ x /\ ~(n2w b <+ x) /\ x <=+ n2w b``, rw[WORD_HS, WORD_LO, WORD_LS]);
val bounds_tac =
  `p.mem_size MOD 18446744073709551616 = p.mem_size` by fs[] >>
  map_every (fn x => TRY (mp_tac (Q.INST [`b` |-> `p.io_cap`, `x` |-> x] hs64) >> impl_tac >- asm_simp_tac std_ss [] >> strip_tac))
    [`s.regs 2`, `s.regs 4`] >> fs[in_bounds_def];

(* gpu_chan's call, its body's evaluation given. *)
fun var_of nm th = hd (List.filter (fn v => fst (dest_var v) = nm) (free_vars (concl th)));
fun gpu_chan_tac (g as (asl, w)) =
  let val tm = hd (List.filter is_dc (reached g))
      val dw = PART_MATCH (lhs o snd o dest_imp) (SPEC_ALL deccall_word) tm
      val lk = valOf (List.find (fn a => can (find_term (fn t => is_const t andalso fst (dest_const t) = "lookup_code")) a) asl)
      val ev = valOf (List.find (fn a => is_eq a andalso is_ev (lhs a)) asl)
      val args = rand (lhs lk)
      val (res, t1) = pairSyntax.dest_pair (rhs ev)
      val v = ev |> rhs |> pairSyntax.dest_pair |> fst |> rand |> rand |> rand |> rand
      val (bd, rest) = pairSyntax.dest_pair (optionSyntax.dest_some (rhs lk))
      val nl = fst (pairSyntax.dest_pair rest)
      val th = INST [var_of "args" dw |-> args, var_of "body" dw |-> bd, var_of "nl" dw |-> nl, var_of "v" dw |-> v, var_of "t1" dw |-> t1] dw
  in (mp_tac th >> impl_tac >- (`n2w s.fuel + (-1w : word64) = n2w (s.fuel - 1)` by simp[dec1] >> pop_assum (fn th => REWRITE_TAC [th]) >>
        asm_simp_tac (srw_ss()) ([OPT_MMAP_def, dec_clock_def] @ filter (fn th => not (aconv (concl th) (concl dec1))) ev_ss) >> asm_simp_tac (srw_ss() ++ ARITH_ss) []) >>
      disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >> simp_tac (srw_ss()) [set_var_def]) g end;

fun call_setup fh = strip_tac >> drule_all step_reads >> strip_tac >> drule_all step_bytes >> strip_tac >> imp_res_tac fetch_host_inv >>
  mp_tac fh >> impl_tac >- simp[] >> strip_tac >>
  `gc = ^cap_tm` by fs[] >> `^immw = n2w gc` by simp[GSYM imm64] >> pop_assum (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `gc < 2 ** 32` by simp[imm32_lt] >> `MEM (n2w gc : word64) h.caps` by metis_tac[rep_def] >>
  `n2w s.fuel <> (0w : word64) /\ (n2w s.pc : word64) <+ n2w p.code_len` by simp[nums] >>
  qpat_x_assum `gc = _` kall_tac >> qpat_x_assum `rep _ _ _ _ _ _ _ _ _ _` kall_tac >> qpat_x_assum `layout _ _ _ _ _ _ _` kall_tac >>
  rpt (qpat_x_assum `fetch _ _ = _` kall_tac) >> `t.memory (k + 16w) = Word 0w` by asm_simp_tac std_ss [stat_code_def] >>
  qpat_x_assum `~MEM r (ctrl k)` (strip_assume_tac o SIMP_RULE (srw_ss()) []);
val fin = simp (tl run_ss) >> simp[word_add_n2w, dec1];

(* ---- A byte call on the GPU capability ---- *)

(* Not refused, it is one call of gpu_chan, with the fuel spent first, and its reply and the bytes it answers in registers 0 and 1. *)
Theorem vm_gpu_step_call:
  rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\
  s.pc < p.code_len /\ fetch p s.pc = SOME (HostIo gc) /\ p.granted gc /\ core_in t.code /\
  in_bounds p (w2n (s.regs 1)) (w2n (s.regs 2)) /\ in_bounds p (w2n (s.regs 3)) (w2n (s.regs 4)) /\
  w2n (s.regs 2) <= p.io_cap /\ w2n (s.regs 4) <= p.io_cap /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («gc», ValWord (n2w gc)) |+ («g», ValWord gb) /\ LENGTH h.caps + 12 <= t.clock /\
  lookup_code t.code «gpu_chan» [ValWord gb; ValWord (s.regs 5); ValWord m; ValWord (s.regs 1); ValWord (s.regs 2);
                                 ValWord (s.regs 3); ValWord (s.regs 4)] = SOME (body, nl, One) /\
  evaluate (body, t with <|locals := nl; memory := (k + 8w =+ Word (n2w (s.fuel - 1))) t.memory; clock := t.clock - (LENGTH h.caps + 9)|>) =
    (SOME (Return (ValWord ret)), t with <|locals := FEMPTY; memory := M2; clock := ck|>) /\ 1 <= ck /\
  gb IN t.memaddrs /\ M2 gb = Word len /\ M2 (k + 32w) = Word r /\ M2 (k + 64w) = Word (n2w p.code_len) ==>
  evaluate (vm_gpu_step_body, t) =
    (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; clock := ck - 1;
       memory := goto_mem k (n2w (s.pc + 1)) (n2w p.code_len) ((r + 8w =+ Word len) ((r =+ Word ret) M2))|>)
Proof
  call_setup (Q.INST [`pc` |-> `s.pc`] fetch_hostio) >> bounds_tac >> rewrite_tac [vm_gpu_step_body_def] >>
  `ck <= t.clock - (LENGTH h.caps + 9)` by (imp_res_tac evaluate_clock >> fs[]) >>
  prun >> gpu_chan_tac >> prun >> fin
QED

(* ---- A word call on it ---- *)

Theorem vm_gpu_step_host:
  rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\
  s.pc < p.code_len /\ fetch p s.pc = SOME (Host gc) /\ p.granted gc /\ core_in t.code /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («gc», ValWord (n2w gc)) |+ («g», ValWord gb) /\ LENGTH h.caps + 12 <= t.clock ==>
  evaluate (vm_gpu_step_body, (t : (64, 'ffi) panSem$state)) =
    (SOME (Return (ValWord 0w)), t with <|locals := FEMPTY; clock := t.clock - (LENGTH h.caps + 3);
       memory := goto_mem k (n2w (s.pc + 1)) (n2w p.code_len) ((r =+ Word 0w) ((k + 8w =+ Word (n2w (s.fuel - 1))) t.memory))|>)
Proof
  call_setup (Q.INST [`pc` |-> `s.pc`] fetch_host) >> rewrite_tac [vm_gpu_step_body_def] >> prun >> fin
QED

(* ---- Every other step ---- *)

(* The branch is not taken, for whichever test fails, and nothing but the clock has changed when vm_step is called. *)
val call_vm_step' = REWRITE_RULE [vm_step_correct] (Q.INST [`fo` |-> `ieee_ops`] (SPEC_ALL call_vm_step));
fun vm_step_tac (g as (asl, w)) =
  let val tm = hd (List.filter is_dc (reached g))
      val (s1, ty) = match_term (lhs (hd (strip_conj (snd (strip_exists (snd (dest_imp (concl call_vm_step')))))))) tm
      (* The lemma names the instance as the goal does, so only the state, the result and what follows are its own. *)
  in (mp_tac (INST s1 (INST_TYPE ty call_vm_step')) >> impl_tac >- (simp (tl run_ss) >> fs[]) >>
      disch_then (qx_choosel_then [`ck`, `M1`] strip_assume_tac) >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [set_var_def]) g end;
val pcall2 = (host_call_tac [call_has_cap, call_fits, call_reg] mem_ss0 >> simp_tac (srw_ss()) [set_var_def]);

val other_concl = ``?ck M'. evaluate (vm_gpu_step_body, (t : (64, 'ffi) panSem$state)) =
      (SOME (Return (ValWord 0w)),
       t with <| locals := FEMPTY; clock := ck; memory := M'; ffi := SND (step ieee_ops ffi_hosts p s t.ffi) |>) /\
    frame k r m h p M' t.memory /\ t.clock <= ck + (step_clock h p + LENGTH h.caps + 12) /\ ck <= t.clock /\
    rep k r m c h M' t.memaddrs t.be p (FST (step ieee_ops ffi_hosts p s t.ffi))``;
val other_hyp = ``rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
  core_in t.code /\ float_in t.code /\ host_ok t.ffi.oracle /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («gc», ValWord (n2w gc)) |+ («g», ValWord gb) /\ step_clock h p + LENGTH h.caps + 12 <= t.clock``;
val fin2 = simp (tl run_ss) >> qexistsl_tac [`ck`, `M1`] >> simp[panSemTheory.state_component_equality] >> fs[];

(* A test that fails, shown to by tac from what it says. *)
fun fails_tac tac (g as (asl, w)) =
  let val tm = hd (List.filter (fn t => is_cond (fst (pairSyntax.dest_pair (rand t)))) (reached g))
      val (b, _, _) = dest_cond (fst (pairSyntax.dest_pair (rand tm)))
      val c = #1 (dest_cond (lhs (dest_neg b)))
      val th = TAC_PROOF ((asl, mk_neg c), strip_tac >> tac)
  in (REWRITE_TAC [EQF_INTRO th] >> simp_tac (srw_ss()) []) g end;
val byte8 = prove(``(w2n (b : word8) = 64 <=> b = 64w) /\ (w2n b = 65 <=> b = 65w)``, Cases_on `b` >> simp[]);
val flag1 = prove(``((if c then 1w else 0w) = (1w : word64)) <=> c``, rw[]);
val lo64 = prove(``~(n2w b <+ (x : word64)) ==> b < 2 ** 64 ==> w2n x <= b``,
  rpt strip_tac >> `b MOD 18446744073709551616 = b` by fs[] >> fs[WORD_LO]);
val prun3 = rpt (pstep ORELSE pcall2);
val start = rewrite_tac [vm_gpu_step_body_def] >> prun3;
val finish = prun3 >> vm_step_tac >> rpt pstep >> fin2;
val other_byte_hyp = ``~((p.code_byte (8 * s.pc) = 64w \/ p.code_byte (8 * s.pc) = 65w) /\ p.code_byte (8 * s.pc + 1) = 0w /\
     p.code_byte (8 * s.pc + 2) = 0w /\ p.code_byte (8 * s.pc + 3) = 0w /\ ^immw = n2w gc)``;
val run_setup = strip_tac >> drule_all step_reads >> strip_tac >> drule_all step_bytes >> strip_tac >>
  `n2w s.fuel <> (0w : word64) /\ (n2w s.pc : word64) <+ n2w p.code_len` by simp[nums] >>
  `t.memory (k + 16w) = Word 0w` by asm_simp_tac std_ss [stat_code_def];

Theorem other_stopped[local]:
  ^other_hyp /\ ~(s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len) ==> ^other_concl
Proof
  strip_tac >> drule_all step_reads >> strip_tac >>
  `((stat_code s.stat = 0w) <=> (s.stat = Running)) /\ (((n2w s.fuel : word64) = 0w) <=> (s.fuel = 0)) /\
   ((n2w s.pc : word64) <+ n2w p.code_len <=> s.pc < p.code_len)` by simp[stat_code_0, nums] >>
  Cases_on `s.stat = Running` >> Cases_on `s.fuel = 0` >> Cases_on `s.pc < p.code_len` >>
  TRY (qpat_x_assum `~(_ /\ _)` mp_tac >> asm_rewrite_tac [] >> NO_TAC) >> qpat_x_assum `~(_ /\ _)` kall_tac >>
  start >> finish
QED

Theorem other_bytes[local]:
  ^other_hyp /\ s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\ ^other_byte_hyp ==> ^other_concl
Proof
  run_setup >> start >> fails_tac (qpat_x_assum `~(_ /\ _)` mp_tac >> fs[byte8]) >> finish
QED

(* A call on the GPU capability the machine refuses: not granted, or a byte call out of bounds or over the io limit. *)
val on_gc = ``(p.code_byte (8 * s.pc) = 64w \/ p.code_byte (8 * s.pc) = 65w) /\ p.code_byte (8 * s.pc + 1) = 0w /\
     p.code_byte (8 * s.pc + 2) = 0w /\ p.code_byte (8 * s.pc + 3) = 0w /\ ^immw = n2w gc``;
Theorem other_ungranted[local]:
  ^other_hyp /\ s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\ ^on_gc /\ ~p.granted gc /\ gc < 2 ** 32 ==> ^other_concl
Proof
  run_setup >> qpat_x_assum `_ = n2w gc` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `~MEM (n2w gc : word64) h.caps` by metis_tac[rep_def] >> start >> finish
QED

Theorem other_bounds[local]:
  ^other_hyp /\ s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\ p.code_byte (8 * s.pc) = 65w /\ p.code_byte (8 * s.pc + 1) = 0w /\
  p.code_byte (8 * s.pc + 2) = 0w /\ p.code_byte (8 * s.pc + 3) = 0w /\ ^immw = n2w gc /\ p.granted gc /\ gc < 2 ** 32 /\
  ~(in_bounds p (w2n (s.regs 1)) (w2n (s.regs 2)) /\ in_bounds p (w2n (s.regs 3)) (w2n (s.regs 4)) /\
    w2n (s.regs 2) <= p.io_cap /\ w2n (s.regs 4) <= p.io_cap) ==> ^other_concl
Proof
  run_setup >> qpat_x_assum `_ = n2w gc` (assume_tac o SIMP_RULE (srw_ss()) []) >>
  `MEM (n2w gc : word64) h.caps` by metis_tac[rep_def] >>
  `p.mem_size MOD 18446744073709551616 = p.mem_size /\ p.io_cap MOD 18446744073709551616 = p.io_cap` by fs[] >> start >>
  fails_tac (rpt (qpat_x_assum `(if _ then _ else _) = _` (assume_tac o REWRITE_RULE [flag1])) >>
     rpt (qpat_x_assum `~(n2w p.io_cap <+ _)` (mp_tac o MATCH_MP lo64)) >> asm_rewrite_tac [] >> rpt strip_tac >>
     qpat_x_assum `~(_ /\ _)` mp_tac >> asm_rewrite_tac [in_bounds_def]) >> finish
QED

(* The immediate is gc's word only if it is gc. *)
val imm_gc = prove(``gc < 2 ** 64 /\ ^immw = n2w gc ==> gc = ^cap_tm``,
  rewrite_tac [GSYM imm64] >> strip_tac >>
  qabbrev_tac `x = imm_of_bytes (p.code_byte (8 * s.pc + 4)) (p.code_byte (8 * s.pc + 5)) (p.code_byte (8 * s.pc + 6)) (p.code_byte (8 * s.pc + 7))` >>
  `w2n x < 4294967296` by simp[imm32_lt] >>
  `w2n x MOD 18446744073709551616 = w2n x /\ gc MOD 18446744073709551616 = gc` by fs[] >>
  qpat_x_assum `n2w _ = n2w gc` mp_tac >> simp[]);

(* Everything but a call on the GPU capability the machine does not refuse is vm_step's, to the end. *)
Theorem vm_gpu_step_other:
  ^other_hyp /\ gc < 2 ** 64 /\
  ~(s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\ p.granted gc /\
    (fetch p s.pc = SOME (Host gc) \/
     fetch p s.pc = SOME (HostIo gc) /\ in_bounds p (w2n (s.regs 1)) (w2n (s.regs 2)) /\
     in_bounds p (w2n (s.regs 3)) (w2n (s.regs 4)) /\ w2n (s.regs 2) <= p.io_cap /\ w2n (s.regs 4) <= p.io_cap)) ==> ^other_concl
Proof
  strip_tac >> Cases_on `s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len`
  >- (Cases_on `^on_gc`
      >- (`gc = ^cap_tm` by (irule imm_gc >> asm_rewrite_tac []) >>
          `gc < 2 ** 32` by (pop_assum SUBST1_TAC >> simp[imm32_lt]) >>
          reverse (Cases_on `p.granted gc`) >- (irule other_ungranted >> metis_tac[]) >>
          `(p.code_byte (8 * s.pc) = 64w ==> fetch p s.pc = SOME (Host gc)) /\
           (p.code_byte (8 * s.pc) = 65w ==> fetch p s.pc = SOME (HostIo gc))` by metis_tac[fetch_host, fetch_hostio] >>
          irule other_bounds >> metis_tac[]) >>
      irule other_bytes >> metis_tac[]) >>
  irule other_stopped >> metis_tac[]
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
        [("vm_gpu_step_call", vm_gpu_step_call), ("vm_gpu_step_host", vm_gpu_step_host), ("vm_gpu_step_other", vm_gpu_step_other)];
