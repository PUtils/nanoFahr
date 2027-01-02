(* The VM functions that call others or touch the control block: cmul, goto, next, reg, is_alu, is_op and alu. *)
Theory funs
Ancestors
  panSem panLang vmProg machine arith helpers calls
Libs
  preamble wordsLib blastLib

(* evaluate_def without its While and DecCall clauses: loops are unfolded by hand, calls through the call lemmas. *)
val has_con = fn c => fn th => (let val l = lhs (concl (SPEC_ALL th))
                          in can (find_term (fn t => is_const t andalso fst (dest_const t) = c)) l end) handle _ => false;
val ev_core = LIST_CONJ (filter (fn th => not (has_con "While" th orelse has_con "DecCall" th)) (CONJUNCTS evaluate_def));
val run_ss = [ev_core, eval_def, FLOOKUP_UPDATE, shape_of_def, asmTheory.word_cmp_def, wordLangTheory.word_op_def,
              wordLangTheory.word_sh_def, fix_clock_def, is_wf_shape_def, size_of_sh_with_ctxt_def, is_valid_value_def,
              lookup_kvar_def, set_kvar_def, set_var_def, res_var_def, empty_locals_def, pan_op_def,
              DOMSUB_FUPDATE_THM, DOMSUB_FEMPTY, DOMSUB_FLOOKUP_THM];

Theorem flag[local]:
  ((if c then 1w else 0w) = (0w : word64) <=> ~c) /\ ((if c then 1w else 0w) <> (0w : word64) <=> c)
Proof
  rw[]
QED

Theorem or01[local]:
  ((if a then 1w else 0w) || (if b then 1w else 0w) : word64) <> 0w <=> a \/ b
Proof
  rw[]
QED

(* A call: find the first DecCall in the goal, work out its arguments' values, instantiate the call lemma for that callee with them,
   prove the lemma's other hypotheses with simp, and rewrite. *)
fun is_dc t = (let val (f, args) = strip_comb t
                   val (c, _) = pairSyntax.dest_pair (hd args)
               in fst (dest_const f) = "evaluate" andalso fst (dest_const (fst (strip_comb c))) = "DecCall" end) handle _ => false;
fun inst_call asl extra tm lem =
  let val lem0 = SPEC_ALL lem
      val (hyp, eqn) = dest_imp (concl lem0)
      val (s1, ty) = match_term (lhs (last (strip_conj (snd (strip_exists eqn))))) tm
      val lem1 = INST s1 (INST_TYPE ty lem0)
      val gvs = free_varsl (tm :: asl)
      (* A variable the call does not determine, such as a word read from memory, is fixed by working out the left side of the
         hypothesis that names it. Several passes, since one such word can give the address of the next. *)
      fun pass th =
        let val hs = strip_conj (fst (dest_imp (concl th)))
            fun unknown h = List.exists (fn v => not (op_mem aconv v gvs)) (free_vars (rhs h))
            fun try1 h = let val v = rhs (concl (SIMP_CONV (srw_ss()) (extra @ run_ss @ map ASSUME asl) (lhs h)))
                         in fst (match_term (rhs h) v) end
            val cands = filter (fn h => is_eq h andalso unknown h) hs
        in case List.mapPartial (fn h => SOME (try1 h) handle _ => NONE) cands of
             [] => th
           | (sub :: _) => pass (INST sub th)
        end
  in pass lem1 end;
fun call_tac lems extra (g as (asl, w)) =
  let val th = tryfind (fn tm => tryfind (inst_call asl extra tm) lems) (find_terms is_dc w)
  in (mp_tac th >> impl_tac >- simp (extra @ run_ss) >> disch_then strip_assume_tac >>
      pop_assum (fn th => once_rewrite_tac [th])) g end;

fun body_tac defs = simp (defs @ run_ss) >> rpt (IF_CASES_TAC >> simp (defs @ run_ss)) >> simp[flag];
fun run_tac lems defs = rpt (CHANGED_TAC (simp (defs @ run_ss)) ORELSE call_tac lems defs ORELSE IF_CASES_TAC);

Theorem u_word[local]:
  ((1w : word64) << 63) = 0x8000000000000000w
Proof
  EVAL_TAC
QED

Theorem cmul_correct:
  core_in t.code /\ t.clock <> 0 /\ t.locals = FEMPTY |+ («x», ValWord x) |+ («y», ValWord y) ==>
  ?ck. evaluate (cmul_body, t) = (SOME (Return (ValWord (alu_eval Cmul x y))), t with <| locals := FEMPTY; clock := ck |>) /\
       t.clock <= ck + 1 /\ ck <= t.clock
Proof
  rw[cmul_body_def] >> run_tac [call_mulhu] [flag, or01] >> rewrite_tac[GSYM cmul_spec] >>
  simp[LET_THM, panSemTheory.state_component_equality, u_word]
QED

(* The control block's pc and status after a jump to tt: inside the code, the pc; outside, a bad pc trap. *)
Definition goto_mem_def:
  goto_mem (k:word64) tt clen (m:word64 -> 64 word_lab) =
    if tt <+ clen then (k =+ Word tt) m else (k + 16w =+ Word 2w) m
End

Theorem goto_correct:
  t.locals = FEMPTY |+ («k», ValWord k) |+ («t», ValWord tt) /\ k + 64w IN t.memaddrs /\ t.memory (k + 64w) = Word clen /\
  k IN t.memaddrs /\ k + 16w IN t.memaddrs ==>
  evaluate (goto_body, t) = (SOME (Return (ValWord 0w)), t with <| locals := FEMPTY; memory := goto_mem k tt clen t.memory |>)
Proof
  rw[goto_body_def] >> body_tac [mem_load_def, mem_stores_def, mem_store_def, flatten_def] >>
  fs[flag, goto_mem_def, panSemTheory.state_component_equality]
QED

Theorem reg_correct:
  t.locals = FEMPTY |+ («k», ValWord k) |+ («i», ValWord i) /\ k + 32w IN t.memaddrs /\ t.memory (k + 32w) = Word r /\
  r + (i << 3) IN t.memaddrs /\ t.memory (r + (i << 3)) = Word v ==>
  evaluate (reg_body, t) = (SOME (Return (ValWord v)), t with locals := FEMPTY)
Proof
  rw[reg_body_def] >> body_tac [mem_load_def]
QED

Theorem is_alu_word[local]:
  ((16w <=+ op /\ op <=+ 25w) \/ op = 28w \/ op = 29w \/ (80w <=+ op /\ op <=+ (83w : word64))) <=>
  IS_SOME (alu_of_opcode (w2n op))
Proof
  Cases_on `op` >> simp[WORD_LS, alu_of_opcode_def] >> rw[] >> decide_tac
QED

Theorem is_alu_correct:
  t.locals = FEMPTY |+ («op», ValWord op) ==>
  evaluate (is_alu_body, t) = (SOME (Return (ValWord (if IS_SOME (alu_of_opcode (w2n op)) then 1w else 0w))), t with locals := FEMPTY)
Proof
  rw[is_alu_body_def, GSYM is_alu_word] >> body_tac [] >> fs[flag, or01, WORD_HIGHER_EQ, GSYM WORD_NOT_LOWER] >>
  rw[] >> gvs[WORD_NOT_LOWER_EQUAL, GSYM WORD_NOT_LOWER] >> rpt (pop_assum mp_tac) >> rw[] >> fs[]
QED

fun scall_tac lk helper =
  rpt strip_tac >> irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lk >>
  simp[FUPDATE_LIST_THM, helper, dec_clock_def] >>
  rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality];

Theorem call_goto:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord tt) /\
  k + 64w IN t.memaddrs /\ t.memory (k + 64w) = Word clen /\ k IN t.memaddrs /\ k + 16w IN t.memaddrs ==>
  evaluate (DecCall rt One «goto» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w) (t with <| clock := t.clock - 1; memory := goto_mem k tt clen t.memory |>)))
Proof
  rpt strip_tac >> irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_goto >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> qmatch_goalsub_abbrev_tac `evaluate (goto_body, t0)` >>
  `evaluate (goto_body, t0) = (SOME (Return (ValWord 0w)), t0 with <| locals := FEMPTY; memory := goto_mem k tt clen t0.memory |>)`
    by (irule goto_correct >> simp[Abbr`t0`]) >>
  simp[Abbr`t0`] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

Theorem call_reg:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord i) /\
  k + 32w IN t.memaddrs /\ t.memory (k + 32w) = Word r /\ r + (i << 3) IN t.memaddrs /\ t.memory (r + (i << 3)) = Word v ==>
  evaluate (DecCall rt One «reg» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord v) (t with clock := t.clock - 1)))
Proof
  rpt strip_tac >> irule deccall_pure >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_reg >>
  simp[FUPDATE_LIST_THM] >> irule EQ_TRANS >> irule_at Any reg_correct >> simp[dec_clock_def] >> metis_tac[]
QED

Theorem call_is_alu:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord op) ==>
  evaluate (DecCall rt One «is_alu» [e1] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (if IS_SOME (alu_of_opcode (w2n op)) then 1w else 0w)) (t with clock := t.clock - 1)))
Proof
  rpt strip_tac >> irule deccall_pure >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_is_alu >>
  simp[FUPDATE_LIST_THM] >> irule EQ_TRANS >> irule_at Any is_alu_correct >> simp[dec_clock_def] >> metis_tac[]
QED

(* ---- is_op: the opcode bytes decode knows ---- *)

Definition known_ops_def:
  known_ops = [1n; 2; 3; 4; 5; 6; 7; 16; 17; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27; 28; 29; 30; 31; 32; 33; 34; 35; 36; 37; 38; 39; 40;
               48; 49; 50; 51; 64; 65; 80; 81; 82; 83; 96; 97; 98; 99; 100; 101; 102; 104; 105; 106; 107; 108; 128; 129; 130; 131;
               132; 133]
End

(* is_op's test, as the evaluation leaves it. *)
Definition is_known_def:
  is_known (op : word64) <=>
    (1w <=+ op /\ op <=+ 7w) \/ (16w <=+ op /\ op <=+ 40w) \/ (48w <=+ op /\ op <=+ 51w) \/ (64w <=+ op /\ op <=+ 65w) \/
    (80w <=+ op /\ op <=+ 83w) \/ (96w <=+ op /\ op <=+ 102w) \/ (104w <=+ op /\ op <=+ 108w) \/
    (128w <=+ op /\ op <=+ 133w)
End

(* For a byte, the test is membership: checked for each of the 256. *)
Theorem is_known_256[local]:
  !n. n < 256 ==> (is_known (n2w n) <=> MEM n known_ops)
Proof
  rpt (CHANGED_TAC (CONV_TAC (numLib.BOUNDED_FORALL_CONV EVAL))) >> simp[]
QED

Theorem is_known_byte:
  !b : word8. is_known (w2w b) <=> MEM (w2n b) known_ops
Proof
  Cases >> fs[w2w_def, w2n_n2w, is_known_256]
QED

(* The vector decoder knows only its six opcodes. Shown without unfolding its cases, which would multiply out. *)
Theorem vdecode_other[local]:
  op <> 128 /\ op <> 129 /\ op <> 130 /\ op <> 131 /\ op <> 132 /\ op <> 133 ==> vdecode op a b c imm = NONE
Proof
  strip_tac >> rewrite_tac[vdecode_def, LET_THM] >> BETA_TAC >> asm_rewrite_tac[] >> rw[]
QED

(* Any other byte decodes to nothing, whatever its fields. *)
Theorem decode_unknown:
  ~MEM op known_ops ==> decode op a b c imm = NONE
Proof
  rewrite_tac[known_ops_def, listTheory.MEM, DE_MORGAN_THM] >> strip_tac >>
  `vdecode op a b c imm = NONE` by (irule vdecode_other >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[decode_def, LET_THM, alu_of_opcode_def] >> BETA_TAC >> asm_rewrite_tac[] >>
  (* Plain rewriting: rw[] would hand the sixty inequalities and 128 <= op to the arithmetic decision procedure. *)
  rewrite_tac[optionTheory.option_case_def, COND_ID]
QED

Theorem fetch_unknown:
  ~MEM (w2n (p.code_byte (8 * pc))) known_ops ==> fetch p pc = NONE
Proof
  strip_tac >> rewrite_tac[fetch_def, LET_THM] >> CONV_TAC (REDEPTH_CONV BETA_CONV) >> rewrite_tac[arithmeticTheory.ADD_CLAUSES] >>
  COND_CASES_TAC >> rewrite_tac[] >> irule decode_unknown >> metis_tac[arithmeticTheory.MULT_COMM]
QED

Theorem is_op_correct:
  t.locals = FEMPTY |+ («op», ValWord op) ==>
  evaluate (is_op_body, t) = (SOME (Return (ValWord (if is_known op then 1w else 0w))), t with locals := FEMPTY)
Proof
  rw[is_op_body_def, is_known_def] >> body_tac [] >> fs[flag, or01, WORD_HIGHER_EQ, GSYM WORD_NOT_LOWER] >>
  rw[] >> gvs[WORD_NOT_LOWER_EQUAL, GSYM WORD_NOT_LOWER] >> rpt (pop_assum mp_tac) >> rw[] >> fs[]
QED

Theorem call_is_op:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord op) ==>
  evaluate (DecCall rt One «is_op» [e1] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (if is_known op then 1w else 0w)) (t with clock := t.clock - 1)))
Proof
  rpt strip_tac >> irule deccall_pure >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_is_op >>
  simp[FUPDATE_LIST_THM] >> irule EQ_TRANS >> irule_at Any is_op_correct >> simp[dec_clock_def] >> metis_tac[]
QED

(* Register a gets v, then the pc moves on by one. The register's word must not be the pc's or the code length's. *)
Theorem next_correct:
  core_in t.code /\ t.clock <> 0 /\ t.locals = FEMPTY |+ («k», ValWord k) |+ («a», ValWord a) |+ («v», ValWord v) /\
  k + 32w IN t.memaddrs /\ t.memory (k + 32w) = Word r /\ r + (a << 3) IN t.memaddrs /\ r + (a << 3) <> k /\
  r + (a << 3) <> k + 64w /\ k IN t.memaddrs /\ t.memory k = Word pc /\ k + 64w IN t.memaddrs /\ t.memory (k + 64w) = Word clen /\
  k + 16w IN t.memaddrs ==>
  evaluate (next_body, t) =
    (SOME (Return (ValWord 0w)),
     t with <| locals := FEMPTY; clock := t.clock - 1; memory := goto_mem k (pc + 1w) clen ((r + (a << 3) =+ Word v) t.memory) |>)
Proof
  rw[next_body_def] >> run_tac [call_goto] [mem_load_def, mem_stores_def, mem_store_def, flatten_def, combinTheory.APPLY_UPDATE_THM] >>
  simp[panSemTheory.state_component_equality]
QED

Theorem call_next:
  core_in t.code /\ 2 <= t.clock /\ eval t e1 = SOME (ValWord k) /\ eval t e2 = SOME (ValWord a) /\ eval t e3 = SOME (ValWord v) /\
  k + 32w IN t.memaddrs /\ t.memory (k + 32w) = Word r /\ r + (a << 3) IN t.memaddrs /\ r + (a << 3) <> k /\
  r + (a << 3) <> k + 64w /\ k IN t.memaddrs /\ t.memory k = Word pc /\ k + 64w IN t.memaddrs /\ t.memory (k + 64w) = Word clen /\
  k + 16w IN t.memaddrs ==>
  evaluate (DecCall rt One «next» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w)
         (t with <| clock := t.clock - 2; memory := goto_mem k (pc + 1w) clen ((r + (a << 3) =+ Word v) t.memory) |>)))
Proof
  rpt strip_tac >> irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_next >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> qmatch_goalsub_abbrev_tac `evaluate (next_body, t0)` >>
  `evaluate (next_body, t0) = (SOME (Return (ValWord 0w)),
     t0 with <| locals := FEMPTY; clock := t0.clock - 1; memory := goto_mem k (pc + 1w) clen ((r + (a << 3) =+ Word v) t0.memory) |>)`
    by (irule next_correct >> simp[Abbr`t0`]) >>
  simp[Abbr`t0`] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

Theorem call_cmul:
  core_in t.code /\ 2 <= t.clock /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord y) ==>
  ?ck. t.clock <= ck + 2 /\ ck <= t.clock /\
    evaluate (DecCall rt One «cmul» [e1; e2] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (alu_eval Cmul x y)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («x», ValWord x) |+ («y», ValWord y)`] cmul_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> qexists_tac `ck` >> fs[dec_clock_def] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_cmul >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

Theorem alu_op[local]:
  alu_of_opcode (w2n (op : word64)) = SOME f ==> op = n2w (alu_opcode f)
Proof
  rw[alu_of_opcode_def] >> gvs[alu_opcode_def] >> metis_tac[n2w_w2n]
QED

Theorem and63[local]:
  w2n (y && 63w : word64) = w2n y MOD 64
Proof
  `63w = n2w (2 ** 6 - 1) : word64` by simp[] >> pop_assum SUBST1_TAC >> Cases_on `y` >> simp[WORD_AND_EXP_SUB1] >>
  `n MOD 64 < 64` by simp[] >> `n MOD 64 < dimword (:64)` by (irule LESS_TRANS >> qexists_tac `64` >> simp[]) >> fs[]
QED

Theorem and63c[local]:
  w2n (63w && y : word64) = w2n y MOD 64 /\ w2n (63w && y : word64) < 64 /\ ((63w && y : word64) = 0w <=> w2n y MOD 64 = 0)
Proof
  `63w && y = y && 63w` by MATCH_ACCEPT_TAC WORD_AND_COMM >> pop_assum SUBST1_TAC >>
  rewrite_tac[GSYM w2n_eq_0, and63] >> simp[]
QED

Theorem mod64[local]:
  n MOD 64 < 64 /\ ~(64 <= n MOD 64) /\ ~(n MOD 64 >= 64)
Proof
  `n MOD 64 < 64` by simp[] >> decide_tac
QED

(* The ALU, for any opcode that names an ALU operation. At most two clock ticks: cmul calls mulhu. *)
Theorem alu_correct:
  core_in t.code /\ 2 <= t.clock /\ t.locals = FEMPTY |+ («op», ValWord op) |+ («x», ValWord x) |+ («y», ValWord y) /\
  alu_of_opcode (w2n op) = SOME f ==>
  ?ck. evaluate (alu_body, t) = (SOME (Return (ValWord (alu_eval f x y))), t with <| locals := FEMPTY; clock := ck |>) /\
       t.clock <= ck + 2 /\ ck <= t.clock
Proof
  rpt strip_tac >> rw[alu_body_def] >> run_tac [call_mulhu, call_cadd, call_csub, call_cmul] [flag, and63, and63c] >>
  imp_res_tac alu_op >> Cases_on `f` >> gvs[alu_opcode_def, alu_eval_def, panSemTheory.state_component_equality, and63, and63c] >>
  fs[mod64]
QED

Theorem call_alu:
  core_in t.code /\ 3 <= t.clock /\ eval t e1 = SOME (ValWord op) /\ eval t e2 = SOME (ValWord x) /\ eval t e3 = SOME (ValWord y) /\
  alu_of_opcode (w2n op) = SOME f ==>
  ?ck. t.clock <= ck + 3 /\ ck <= t.clock /\
    evaluate (DecCall rt One «alu» [e1; e2; e3] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (alu_eval f x y)) (t with clock := ck)))
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`t` |-> `dec_clock t with locals := FEMPTY |+ («op», ValWord op) |+ («x», ValWord x) |+ («y», ValWord y)`]
            alu_correct) >>
  impl_tac >- simp[dec_clock_def] >> strip_tac >> qexists_tac `ck` >> fs[dec_clock_def] >>
  irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_alu >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

Theorem call_udiv:
  core_in t.code /\ 65 <= t.clock /\ eval t e1 = SOME (ValWord x) /\ eval t e2 = SOME (ValWord y) /\
  eval t e3 = SOME (ValWord wr) /\ y <> 0w ==>
  evaluate (DecCall rt One «udiv» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (if wr <> 0w then word_mod x y else x // y)) (t with clock := t.clock - 65)))
Proof
  rpt strip_tac >> irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >> drule_then (fn th => rewrite_tac[th]) lookup_udiv >>
  simp[FUPDATE_LIST_THM, dec_clock_def] >> qmatch_goalsub_abbrev_tac `evaluate (udiv_body, t0)` >>
  `evaluate (udiv_body, t0) = (SOME (Return (ValWord (if wr <> 0w then word_mod x y else x // y))),
     t0 with <| locals := FEMPTY; clock := t0.clock - 64 |>)` by (irule udiv_correct >> simp[Abbr`t0`]) >>
  simp[Abbr`t0`] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

Theorem call_store_le:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord n) /\ eval t e3 = SOME (ValWord v) /\
  (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\
  (!k. k < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w k) <> NONE) ==>
  evaluate (DecCall rt One «store_le» [e1; e2; e3] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord 0w)
         (t with <| clock := t.clock - 1; memory := stores t.memory t.memaddrs t.be a v 0 (w2n n) |>)))
Proof
  rpt strip_tac >> irule EQ_TRANS >> irule_at Any deccall_word >> asm_rewrite_tac[] >> simp[OPT_MMAP_def] >>
  drule_then (fn th => rewrite_tac[th]) lookup_store_le >> simp[FUPDATE_LIST_THM, dec_clock_def] >> qmatch_goalsub_abbrev_tac `evaluate (store_le_body, t0)` >>
  `evaluate (store_le_body, t0) = (SOME (Return (ValWord 0w)),
     t0 with <| locals := FEMPTY; memory := stores t0.memory t0.memaddrs t0.be a v 0 (w2n n) |>)`
    by (irule store_le_correct >> qunabbrev_tac `t0` >> gvs[]) >>
  simp[Abbr`t0`] >> rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >> simp[panSemTheory.state_component_equality]
QED

(* The forms vm_step uses: the ALU operation named by the opcode, and the bytes memory holds. *)
Theorem call_alu_op:
  core_in t.code /\ 3 <= t.clock /\ eval t e1 = SOME (ValWord op) /\ eval t e2 = SOME (ValWord x) /\ eval t e3 = SOME (ValWord y) /\
  IS_SOME (alu_of_opcode (w2n op)) ==>
  ?ck. t.clock <= ck + 3 /\ ck <= t.clock /\
    evaluate (DecCall rt One «alu» [e1; e2; e3] p1, t) =
      (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
        (evaluate (p1, set_var rt (ValWord (alu_eval (THE (alu_of_opcode (w2n op))) x y)) (t with clock := ck)))
Proof
  rpt strip_tac >> Cases_on `alu_of_opcode (w2n op)` >> fs[] >> irule call_alu >> simp[]
QED

Theorem call_load_mem:
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord n) /\
  (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\
  (!k. k < w2n n ==> mem_load_byte t.memory t.memaddrs t.be (a + n2w k) <> NONE) ==>
  evaluate (DecCall rt One «load_le» [e1; e2] p1, t) =
    (λ(res', st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (load_le (λk. THE (mem_load_byte t.memory t.memaddrs t.be (a + n2w k))) 0 (w2n n)))
                   (t with clock := t.clock - 1)))
Proof
  rpt strip_tac >> qpat_x_assum `n = _` SUBST_ALL_TAC >> irule call_load_le >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (EVAL_TAC >> NO_TAC) >> qexists_tac `a` >> conj_tac >> TRY (first_assum ACCEPT_TAC) >> BETA_TAC >> rpt strip_tac >> res_tac >>
  Cases_on `mem_load_byte t.memory t.memaddrs t.be (a + n2w k)` >> fs[]
QED
