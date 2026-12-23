(* fast.pnk's fast_loop against the machine, one pass of its loop body at a time: from a state rep relates to the machine, with the
   table vm_prep writes, a pass either breaks with nothing changed, so that vm_step takes the step, or takes exactly the machine's step
   and leaves the machine running inside the code. One theorem per opcode with an entry, evaluated with the opcode known; every other
   opcode has entry (0, 0), and a pass breaks at once. *)
Theory fastLoop
Ancestors
  panSem panLang vmProg fastProg machine arith helpers calls funs vmStep vmSys fastSpec fastPrep
Libs
  preamble wordsLib blastLib vmTacsLib vmOpsLib

(* The table at pt: instruction i's two words at pt + 16 i. *)
Definition tbl_def:
  tbl pt p (M : word64 -> 64 word_lab) <=>
    !i. i < p.code_len ==> M (pt + n2w (16 * i)) = Word (FST (prep_entry p i)) /\ M (pt + n2w (16 * i) + 8w) = Word (SND (prep_entry p i))
End

(* Where the table is: addressable, and none of its words one rep reads, so no step, which writes only words rep reads, changes it. *)
Definition tbl_ok_def:
  tbl_ok k r m c h pt dm p <=> 16 * p.code_len < 2 ** 64 /\
    !i. i < p.code_len ==> pt + n2w (16 * i) IN dm /\ pt + n2w (16 * i) + 8w IN dm /\
                           ~rd k r m c h p (pt + n2w (16 * i)) /\ ~rd k r m c h p (pt + n2w (16 * i) + 8w)
End

(* What one pass of the loop body may do: break with the state as it was, or continue having taken the machine's step, with the pc and
   the fuel in the locals and the control block alike, the machine still running and its pc inside the code. Either way it spends at
   most three clock ticks, on the calls it makes. *)
Definition body_ok_def:
  body_ok fo host p s w k r m c h (t : (64, 'ffi) panSem$state) res <=>
    (?ck. res = (SOME Break, t with clock := ck) /\ ck <= t.clock /\ t.clock <= ck + 3) \/
    (?M' ck. res = (SOME Continue, t with <| locals := t.locals |+ («pc», ValWord (n2w (FST (step fo host p s w)).pc))
                                                   |+ («fuel», ValWord (n2w (FST (step fo host p s w)).fuel)); memory := M';
                                             clock := ck |>) /\
          ck <= t.clock /\ t.clock <= ck + 3 /\
          rep k r m c h M' t.memaddrs t.be p (FST (step fo host p s w)) /\ frame k r m h p M' t.memory /\
          (FST (step fo host p s w)).stat = Running /\ (FST (step fo host p s w)).pc < p.code_len /\
          SND (step fo host p s w) = w)
End

val fl_gen = prove(``!wa wb wc wk : word64. wa <+ 16w /\ wb <+ 16w /\ wc <+ 16w /\ wk <+ 256w ==>
   ((wk || wa << 11 || wb << 19 || wc << 27) && 255w = wk) /\ (((wk || wa << 11 || wb << 19 || wc << 27) >>> 8) && 255w = wa << 3) /\
   (((wk || wa << 11 || wb << 19 || wc << 27) >>> 16) && 255w = wb << 3) /\ ((wk || wa << 11 || wb << 19 || wc << 27) >>> 24 = wc << 3)``,
  BBLAST_TAC);

(* An entry's fields, as the loop extracts them. *)
Theorem fl_fields:
  a < 16 /\ b < 16 /\ c < 16 /\ kk < 256 ==>
   (fl kk a b c && 255w = n2w kk) /\ ((fl kk a b c >>> 8) && 255w = n2w a << 3) /\
   ((fl kk a b c >>> 16) && 255w = n2w b << 3) /\ (fl kk a b c >>> 24 = n2w c << 3)
Proof
  strip_tac >> rewrite_tac[fl_def] >> irule fl_gen >> simp[word_lo_n2w]
QED

Theorem fl_fields2:
  a < 16 /\ b < 16 /\ c < 16 /\ kk < 256 ==>
   (255w && fl kk a b c = n2w kk) /\ (255w && (fl kk a b c >>> 8) = n2w a << 3) /\ (255w && (fl kk a b c >>> 16) = n2w b << 3)
Proof
  strip_tac >> imp_res_tac fl_fields >> metis_tac[WORD_AND_COMM]
QED

Theorem shl4:
  ((n2w (i:num) : word64) << 4) = n2w (16 * i)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

val is_con = fn c => fn t => (fst (dest_const (fst (strip_comb t))) = c) handle _ => false;
val LW = find_term (is_con "While") (rhs (concl fast_loop_body_def));
val LB = rand LW;

val loop_hyp = ``rep k r m c h (t : (64, 'ffi) panSem$state).memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\
  tbl pt p t.memory /\ tbl_ok k r m c h pt t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\ s.pc < p.code_len /\
  core_in t.code /\ 3 <= t.clock /\
  t.locals = FEMPTY |+ («k», ValWord k) |+ («pt», ValWord pt) |+ («r», ValWord r) |+ («m», ValWord m) |+
             («msz», ValWord (n2w p.mem_size)) |+ («clen», ValWord (n2w p.code_len)) |+
             («pc», ValWord (n2w s.pc)) |+ («fuel», ValWord (n2w s.fuel))``;
val loop_concl = ``body_ok fo host p s w k r m c h (t : (64, 'ffi) panSem$state) (evaluate (^LB, t))``;
fun op_lgoal n = ``^loop_hyp /\ p.code_byte (8 * s.pc) = n2w ^(numSyntax.term_of_int n) ==> ^loop_concl``;

(* Word facts for the shifts, the bounds compares and the jr target; the register slots never meet the table's address. *)
val and63 = prove(``w2n (y && 63w : word64) = w2n y MOD 64``,
  `63w = n2w (2 ** 6 - 1) : word64` by simp[] >> pop_assum SUBST1_TAC >> Cases_on `y` >> simp[WORD_AND_EXP_SUB1] >>
  `n MOD 64 < 64` by simp[] >> `n MOD 64 < dimword (:64)` by (irule LESS_TRANS >> qexists_tac `64` >> simp[]) >> fs[]);
val and63c = prove(``w2n (63w && y : word64) = w2n y MOD 64 /\ w2n (63w && y : word64) < 64 /\
                     ((63w && y : word64) = 0w <=> w2n y MOD 64 = 0)``,
  `63w && y = y && 63w` by MATCH_ACCEPT_TAC WORD_AND_COMM >> pop_assum SUBST1_TAC >>
  rewrite_tac[GSYM w2n_eq_0, and63] >> simp[]);
val mod64 = prove(``n MOD 64 < 64 /\ ~(64 <= n MOD 64) /\ ~(n MOD 64 >= 64)``, `n MOD 64 < 64` by simp[] >> decide_tac);
val lo_w2n = prove(``n < 2 ** 64 ==> ((x <+ (n2w n : word64)) <=> w2n x < n)``, Cases_on `x` >> simp[word_lo_n2w]);
val ls_w2n = prove(``n < 2 ** 64 ==> (((n2w n : word64) <=+ x) <=> n <= w2n x)``, Cases_on `x` >> simp[word_ls_n2w]);
val ea_comm = prove(``!x (y:word32). (x : word64) + sw2sw y = sw2sw y + x``, rw[WORD_ADD_COMM]);
val reg_tbl = prove(``~rd k r m c h p a ==> !i. i < 16 ==> r + (n2w i << 3) <> a /\ a <> r + (n2w i << 3)``,
  rw[rd_def] >> metis_tac[]);
val bnd_lem = prove(``layout k r m c h dm p ==> p.mem_size < 2 ** 64 /\ p.code_len < 2 ** 64``, rw[layout_def] >> decide_tac);

(* The entry at the pc, worked out from the opcode and the fields as prep_entry gives it; rep and layout unfolded for the loads; the
   pass run; then the machine's step, rep after it, and the frame. *)
val lsetup = rpt strip_tac >>
   `16 * p.code_len < 2 ** 64` by fs[tbl_ok_def] >>
   `(n2w s.pc : word64) <+ n2w p.code_len /\ p.code_len < 2 ** 64` by fs[word_lo_n2w] >>
   qpat_assum `s.pc < p.code_len` (fn lt =>
     qpat_assum `tbl_ok _ _ _ _ _ _ _ _` (fn th => strip_assume_tac (MP (Q.SPEC `s.pc` (CONJUNCT2 (REWRITE_RULE [tbl_ok_def] th))) lt)) >>
     qpat_assum `tbl _ _ _` (fn th => mp_tac (MP (Q.SPEC `s.pc` (REWRITE_RULE [tbl_def] th)) lt))) >>
   imp_res_tac reg_tbl >>
   simp[prep_entry_def, fetch_def, LET_THM, module_on_def, decode_def, is_reg_def, alu_of_opcode_def, entry_of_def, alu_kind_def,
        ld_kind_def, st_kind_def] >>
   rpt (IF_CASES_TAC >> simp[alu_kind_def]) >> rw[] >> fs[alu_kind_def];
val rep_unfold = qpat_assum `layout _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP bnd_lem) >>
  qpat_assum `rep _ _ _ _ _ _ _ _ _ _` mp_tac >> qpat_assum `layout _ _ _ _ _ _ _` mp_tac >>
  simp_tac std_ss [rep_def, layout_def, ctrl_def] >> rpt strip_tac >> fs[stat_code_def] >>
  qpat_assum `layout _ _ _ _ _ _ _` (strip_assume_tac o MATCH_MP bnd_lem);
val lss = mod64 :: ld_kind_def :: st_kind_def :: and63 :: and63c :: fl_fields :: fl_fields2 :: shl4 :: mem_ss;
val rep_leaf = rw[rep_def] >>
  simp[combinTheory.APPLY_UPDATE_THM, addr_ne, stat_code_def, mlb_upd, reg_eq, n2w_w2n] >> rw[] >> fs[n2w_w2n] >>
  rpt (first_x_assum (drule_then strip_assume_tac)) >> fs[combinTheory.APPLY_UPDATE_THM, mlb_upd, addr_ne, reg_eq, n2w_w2n];
val mach_leaf = simp[step_def, step_cost_1, fetch_def, LET_THM, module_on_def, decode_def, is_reg_def, alu_of_opcode_def] >>
  simp[exec_def, goto_def, set_reg_def, alu_eval_def, in_bounds_def, width_bytes_def, ea_comm] >> `s.pc + 1 < 2 ** 64` by fs[] >>
  fs[word_add_n2w, WORD_NOT_LOWER_EQUAL, WORD_NOT_LOWER, WORD_HIGHER_EQ, lo_w2n, ls_w2n, n2w_w2n, and63, and63c, mod64, ea_comm];
val jr_bound = TRY (`w2n (s.regs (w2n (p.code_byte (8 * s.pc + 1)))) < p.code_len` by
                      (qpat_x_assum `_ <+ n2w p.code_len` mp_tac >> simp[lo_w2n]));
val fast_leaf = simp[body_ok_def, panSemTheory.state_component_equality] >>
  TRY (jr_bound >> mach_leaf >> conj_tac >- rep_leaf >> frame_tac);

(* The memory kinds call fits, load_le and store_le, met with the machine's memory; the call to store_le is met with the control
   block's fuel word as it was. *)
val call_load_m = prove(``
  FLOOKUP t.locals «m» = SOME (ValWord mb) /\
  core_in t.code /\ t.clock <> 0 /\ eval t e1 = SOME (ValWord a) /\ eval t e2 = SOME (ValWord n) /\
  (n = 1w \/ n = 2w \/ n = 4w \/ n = 8w) /\
  (!j. j < msz ==> mem_load_byte t.memory t.memaddrs t.be (mb + n2w j) = SOME (sm j)) /\ w2n (a - mb) + w2n n <= msz ==>
  evaluate (DecCall rt One «load_le» [e1; e2] p1, t) =
    (\(res',st'). (res', st' with locals := res_var st'.locals (rt, FLOOKUP t.locals rt)))
      (evaluate (p1, set_var rt (ValWord (load_le sm (w2n (a - mb)) (w2n n))) (t with clock := t.clock - 1)))``,
  rpt strip_tac >> mp_tac (Q.INST [`ea` |-> `a - mb`] (SPEC_ALL call_load_rep)) >> simp[]);
val call_store_rep = call_store_upd |> Q.INST [`M0` |-> `t.memory`, `ka` |-> `kk + 8w`, `wv` |-> `t.memory (kk + 8w)`]
  |> SIMP_RULE std_ss [combinTheory.APPLY_UPDATE_ID];
val call_load_mm = Q.INST [`mb` |-> `m`, `msz` |-> `p.mem_size`, `sm` |-> `s.mem`] call_load_m;
val call_store_mm = Q.INST [`mb` |-> `m`, `msz` |-> `p.mem_size`, `sm` |-> `s.mem`, `kk` |-> `k`, `rr` |-> `r`, `cc` |-> `c`,
                            `cl` |-> `p.code_len`] call_store_rep;
val llems = [call_fits, call_load_mm, call_store_mm];
(* A branch the pass decides on a fact already assumed leaves its negation doubled; it is cleaned so the fact rewrites. *)
fun lrun_tac lems defs = rpt (CHANGED_TAC (simp (defs @ run_ss)) ORELSE call_tac lems defs ORELSE
                              (IF_CASES_TAC >> RULE_ASSUM_TAC (REWRITE_RULE [])));
val op_ltac = lsetup >> Cases_on `s.pc + 1 < p.code_len` >> fs[] >> rpt strip_tac >> rep_unfold >> lrun_tac llems lss >> fast_leaf;

val loop_ops = [2, 3, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 40, 48, 49, 50, 51];

val _ = List.app (fn n => ignore (save_thm ("fast_body_op" ^ Int.toString n, prove (op_lgoal n, op_ltac)))) loop_ops;
