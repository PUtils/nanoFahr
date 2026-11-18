(* The tactics for the host calls, opcodes 64 and 65: the opcode setup with the registers and scratch bytes a host call names by constant,
   and a call tactic that uses only calls the evaluation has reached, trying each lemma in full. *)
structure vmHostLib =
struct
open HolKernel Parse boolLib bossLib preamble wordsLib blastLib vmTacsLib
     panSemTheory panLangTheory vmProgTheory machineTheory arithTheory helpersTheory callsTheory funsTheory vmStepTheory vmOpsLib
     hostFunsTheory vmHostTheory;

val ERR = mk_HOL_ERR "vmHostLib";

val off_add = prove(``(a:word64) + n2w d + n2w k = n2w (k + d) + a``,
  SRW_TAC [wordsLib.WORD_ARITH_ss] [GSYM wordsTheory.word_add_n2w]);

val scratch_off = prove(``(!j. j < N ==> mem_load_byte M dm be (n2w j + (a:word64)) <> NONE) /\ d + 8 <= N ==>
     !k. k < 8 ==> mem_load_byte M dm be (a + n2w d + n2w k) <> NONE``,
  rpt strip_tac >> qpat_x_assum `!j. _` (qspec_then `k + d` mp_tac) >> fs[off_add]);

val host_lems = call_has_cap :: call_zero :: call_copy :: callsTheory.call_load_le :: call_lems;

(* Only calls the evaluation has reached: one under a binder, in code not yet run, has a state that is a bound variable. And each lemma
   is tried in full, side conditions included: several lemmas match a call to store_le, and the first that matches need not hold. *)
fun host_call_tac lems extra (g as (asl, w)) =
  let val fvs = free_varsl (w :: asl)
      val reached = List.filter (fn tm => List.all (fn v => op_mem aconv v fvs) (free_vars tm)) (find_terms is_dc w)
      fun use th = mp_tac th >> impl_tac >- (simp (extra @ run_ss) >> TRY (rpt conj_tac >> decide_tac) >> NO_TAC) >>
        disch_then (fn th0 => REPEAT_TCL CHOOSE_THEN (fn th =>
          let val cs = CONJUNCTS th
              val eqn = last cs
              val side = map (SIMP_RULE (srw_ss()) []) (List.take (cs, length cs - 1))
          in map_every assume_tac side >> once_rewrite_tac [eqn] end) th0)
      (* A variable the lemma leaves free, such as the pc next reads, comes out of simplifying its hypotheses as term = variable. *)
      fun fix th =
        let val hyp = fst (dest_imp (concl th))
            val r = case fst (simp (extra @ run_ss) (asl, hyp)) of [] => T | (g :: _) => snd g
            val loose = filter (fn v => not (op_mem aconv v fvs)) (free_vars hyp)
            fun pick e = let val (l, rr) = dest_eq e
                         in if op_mem aconv rr loose then SOME (rr |-> l) else if op_mem aconv l loose then SOME (l |-> rr) else NONE end
                         handle _ => NONE
            val sub = List.mapPartial pick (strip_conj r)
        in if null sub then th else INST sub th end handle _ => th
      fun cands tm = List.mapPartial (fn lem => SOME (inst_call asl extra tm lem) handle _ => NONE) lems
      val tacs = List.concat (map (fn tm => List.concat (map (fn th => [use th, use (fix th)]) (cands tm))) reached)
  in FIRST tacs g end;
fun host_run_tac lems defs = rpt (CHANGED_TAC (simp (defs @ run_ss)) ORELSE host_call_tac lems defs ORELSE IF_CASES_TAC);

val host_setup_tac =
  rpt strip_tac >> drule_then assume_tac sb_ob_apart >>
  `!j. j < 8 ==> mem_load_byte t.memory t.memaddrs t.be (c + (n2w s.pc << 3) + n2w j) = SOME (p.code_byte (8 * s.pc + j)) /\
                 ~MEM (byte_align (c + (n2w s.pc << 3) + n2w j)) (ctrl k) /\
                 (!i. i < 16 ==> byte_align (c + (n2w s.pc << 3) + n2w j) <> r + (n2w i << 3))` by metis_tac[code_bytes] >>
  qpat_x_assum `!j. j < 8 ==> _` (fn th =>
    map_every (fn j => mp_tac (Q.SPEC j th) >> simp_tac (srw_ss()) [] >> strip_tac) [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`]) >>
  fs[rep_def, layout_def, ctrl_def, stat_code_def] >>
  qpat_assum `!i. i < 16 ==> t.memory (r + (n2w i << 3)) = _` (mp_tac o Q.SPEC `0`) >> simp_tac (srw_ss()) [] >> strip_tac >>
  qpat_assum `!i. i < 16 ==> r + (n2w i << 3) IN _ /\ _` (mp_tac o Q.SPEC `0`) >> simp_tac (srw_ss()) [] >> strip_tac >>
  (* A host call names r1 to r5 as constants, which simp turns into r + 8w, ..., before the general fact can match. *)
  map_every (fn i => qpat_assum `!i. i < 16 ==> t.memory (r + (n2w i << 3)) = _` (mp_tac o Q.SPEC i) >> simp_tac (srw_ss()) [] >>
                     strip_tac >>
                     qpat_assum `!i. i < 16 ==> r + (n2w i << 3) IN _ /\ _` (mp_tac o Q.SPEC i) >> simp_tac (srw_ss()) [] >> strip_tac)
    [`1`, `2`, `3`, `4`, `5`] >>
  `p.code_len < 2 ** 64` by fs[] >>
  `n2w s.fuel <> (0w : word64) /\ (n2w s.pc : word64) <+ n2w p.code_len` by simp[nums] >>
  (* The scratch bytes the word stores write, at offsets 8 and 16, in the form the evaluation leaves their addresses. *)
  map_every (fn off => `!k. k < 8 ==> mem_load_byte t.memory t.memaddrs t.be (h.sb + n2w ^(numSyntax.term_of_int off) + n2w k) <> NONE` by
     (match_mp_tac (Q.INST [`N` |-> `p.io_cap + 24`] scratch_off) >> simp[]) >>
     pop_assum (assume_tac o SIMP_RULE (srw_ss()) [])) [8, 16] >>
  fs[scratch_apart_def] >>
  simp[vm_step_body_def] >> host_run_tac host_lems mem_ss;

(* One call lemma, instantiated by hand, applied as call_tac applies one. *)
fun use_call extra th = mp_tac th >> impl_tac >- (simp (extra @ run_ss) >> TRY (rpt conj_tac >> decide_tac) >> NO_TAC) >>
  disch_then (fn th0 => REPEAT_TCL CHOOSE_THEN (fn th =>
    let val cs = CONJUNCTS th
        val side = map (SIMP_RULE (srw_ss()) []) (List.take (cs, length cs - 1))
    in map_every assume_tac side >> once_rewrite_tac [last cs] end) th0);

val word_args = SIMP_RULE std_ss [LET_THM] host_word_args;
val stores_pat = ``stores (stores (stores (stores M dm be sb v1 0 8) dm be (sb + 8w) v2 0 8) dm be (sb + 16w) v3 0 8) dm be ob 0w 0 8``;

(* The foreign call of a word call: what it reads, then the oracle's answer, named. *)
fun host_ext_tac (asl, w) =
  let val mm = find_term (fn t => can (match_term stores_pat) t) w
      val (s1, _) = match_term stores_pat mm
      val th = INST s1 (INST_TYPE [] word_args)
  in (mp_tac th >> impl_tac >- (simp (mem_ss @ run_ss) >> NO_TAC) >> strip_tac >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >>
      (fn (asl', w') =>
         let val cf = find_term (fn t => can (match_term ``call_FFI st (ExtCall nm) conf buf``) t) w'
             val (s2, _) = match_term ``call_FFI (st : 'ffi ffi_state) (ExtCall nm) conf buf`` cf
             val th2 = INST s2 (INST_TYPE (snd (match_term ``call_FFI (st : 'ffi ffi_state) (ExtCall nm) conf buf`` cf)) host_ffi)
         in (mp_tac th2 >> impl_tac >- simp[] >> strip_tac >> asm_rewrite_tac [] >> simp_tac (srw_ss()) []) (asl', w') end))
     (asl, w) end
  handle Empty => raise ERR "host_ext_tac" "no host call reached";

val le8_len = prove(``LENGTH (le8 v) = 8``, simp[le8_def]);
(* write_bytearray_inside with its additions in the order simp leaves addresses. *)
val wb_in = ONCE_REWRITE_RULE [WORD_ADD_COMM] write_bytearray_inside;

(* The name of the function a reached call calls. *)
fun callee tm = let val (dc, _) = pairSyntax.dest_pair (rand tm)
                    val (_, args) = strip_comb dc
                in term_to_string (List.nth (args, 2)) end handle _ => "";

val host_ss = host_word_frame :: le8_len :: wb_in :: mem_ss;

(* load_le from the answer buffer: its bytes are the oracle's, as write_bytearray leaves them. *)
fun ans_load_tac (asl, w) =
  let val fvs = free_varsl (w :: asl)
      val reached = List.filter (fn tm => List.all (fn v => op_mem aconv v fvs) (free_vars tm) andalso
                                         String.isSubstring "load_le" (callee tm)) (find_terms is_dc w)
      val tm = hd reached
      val bs' = hd (List.filter (fn v => fst (dest_var v) = "bs'") fvs)
      val th = inst_call asl mem_ss tm callsTheory.call_load_le
      val th' = INST [mk_var ("bs", ``:num -> word8``) |-> mk_abs (mk_var ("i", ``:num``), ``EL i ^bs'``)] th
  in use_call (le8_len :: wb_in :: mem_ss) th' (asl, w) end
  handle Empty => raise ERR "ans_load_tac" "no load_le reached";

(* What a step may cost: the old 200, the table scan, and the byte loops, each at most the io limit. *)
val host_clock = ``300 + LENGTH h.caps + 3 * p.io_cap``;

fun host_hyp n = ``rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\
  s.pc < p.code_len /\ p.code_byte (8 * s.pc) = n2w ^(numSyntax.term_of_int n) /\
  t.locals = FEMPTY |+ («k», ValWord k) /\ core_in t.code /\ ^host_clock <= t.clock /\
  host_ok t.ffi.oracle``;

val host_concl = ``?ck M'. evaluate (vm_step_body, t) =
     (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; clock := ck; memory := M'; ffi := SND (step fo ffi_hosts p s t.ffi) |>) /\
    frame k r m h p M' t.memory /\ t.clock <= ck + ^host_clock /\ ck <= t.clock /\
    rep k r m c h M' t.memaddrs t.be p (FST (step fo ffi_hosts p s t.ffi))``;
(* A word call, from the setup to the end of the evaluation. *)
val host_word_tac = host_setup_tac >>
  TRY (host_ext_tac >> host_run_tac host_lems host_ss >> ans_load_tac >> host_run_tac host_lems host_ss);

(* ---- Closing a word call: the machine's step, then rep ---- *)

val imm64 = prove(``(n2w (w2n (imm_of_bytes b4 b5 b6 b7)) : word64) =
     n2w (w2n (b4:word8)) || n2w (w2n (b5:word8)) << 8 || n2w (w2n (b6:word8)) << 16 || n2w (w2n (b7:word8)) << 24``,
  mp_tac imm_forms >> simp_tac std_ss [] >> strip_tac >> pop_assum (fn th => rewrite_tac [th]) >> simp[]);
val imm32_lt = prove(``w2n (x : word32) < 4294967296``, mp_tac (Q.ISPEC `x : word32` w2n_lt) >> simp[]);
(* Facts about every register address hold of r0's, which appears as r itself. *)
val reg0_ne = prove(``(!i. i < 16 ==> x <> (r:word64) + (n2w i << 3)) ==> x <> r /\ r <> x``,
  strip_tac >> first_x_assum (qspec_then `0` mp_tac) >> simp[]);
val reg0_eq = prove(``i < 16 ==> ((r:word64) + (n2w i << 3) = r <=> i = 0) /\ (r = r + (n2w i << 3) <=> i = 0)``,
  strip_tac >> simp[addr_ne, WORD_MUL_LSL, word_mul_n2w] >> `8 * i < 18446744073709551616` by decide_tac >> simp[]);

val cap_tm = ``w2n (imm_of_bytes (p.code_byte (8 * s.pc + 4)) (p.code_byte (8 * s.pc + 5)) (p.code_byte (8 * s.pc + 6))
                                 (p.code_byte (8 * s.pc + 7)))``;
val host_step_i = INST [mk_var ("cap", ``:num``) |-> cap_tm] host_step;

(* The machine's step for a well-formed word call, the granted test decided by the table, and the host's answer matched to the call
   the VM made; then rep of what is left. *)
val host_close_tac =
  `fetch p s.pc = SOME (Host ^cap_tm)` by (irule fetch_host >> simp[]) >>
  DEP_REWRITE_TAC [host_step_i] >> conj_tac >- simp[] >> simp[imm64, imm32_lt] >>
  simp[ffi_hosts_def, GSYM le8_0, imm64];

val host_rep_tac =
  simp[panSemTheory.state_component_equality, PULL_EXISTS] >>
  simp[goto_def, set_reg_def, goto_mem_def, WORD_LO, w2n_n2w, n2w_w2n, arithmeticTheory.LESS_MOD] >>
  TRY (`s.pc + 1 < 2 ** 64` by fs[]) >> TRY (simp[word_add_n2w, nums]) >> rw[] >>
  simp[combinTheory.APPLY_UPDATE_THM, addr_ne, stat_code_def, mlb_upd, reg_eq, reg0_eq, reg0_ne, host_word_frame, host_word_bytes,
       le8_len, write_bytearray_readable] >>
  rw[] >> fs[reg0_eq] >> TRY (frame_with [host_word_frame] [le8_len]);

(* opcode 64: a well-formed call closes by the host closer; the rest, with a field that is not zero, by the opcodes' own. *)
val host_word_thm = (``^(host_hyp 64) ==> ^host_concl``,
  host_word_tac >> FIRST [host_close_tac >> host_rep_tac >> NO_TAC, leaf_tac >> NO_TAC]);
end
