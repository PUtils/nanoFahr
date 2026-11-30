(* The hand-over: the registers, the pc and the fuel written back to the control block, one pass of vm_step, and the machine read back
   into the locals; then the loop goes on if the machine still runs and ends if it stopped. *)
Theory ntlPanHand
Ancestors
  panSem panLang vmProg machine theorems vmStep vmLoop ntl ntlMerge ntlPan ntlPanOps
Libs
  preamble wordsLib blastLib vmTacsLib

Theorem shl3:
  (n2w i << 3) = (n2w (8 * i) : word64)
Proof
  rewrite_tac[WORD_MUL_LSL, word_mul_n2w] >> simp[]
QED

val addr_ne = prove(``((a:word64) = a + c <=> c = 0w) /\ (a + c = a <=> c = 0w)``, BBLAST_TAC);

Theorem seqs_cons:
  evaluate (seqs (c :: cs), t) = (\(res, t1). if res = NONE then evaluate (seqs cs, t1) else (res, t1)) (evaluate (c, t))
Proof
  Cases_on `evaluate (c, t)` >> rename1 `_ = (res, t1)` >> `t1.clock <= t.clock` by metis_tac[evaluate_clock] >>
  `t1 with clock := t1.clock = t1` by simp[panSemTheory.state_component_equality] >>
  Cases_on `cs` >> simp[seqs_def, evaluate_def, fix_clock_def] >> rw[] >> simp[evaluate_def]
QED

Theorem fix_clock_eval:
  fix_clock t (evaluate (c, t)) = evaluate (c, t)
Proof
  Cases_on `evaluate (c, t)` >> imp_res_tac evaluate_clock >> simp[fix_clock_def] >>
  simp[panSemTheory.state_component_equality]
QED

Theorem seq_eval:
  evaluate (Seq c1 c2, t) = case evaluate (c1, t) of (NONE, t1) => evaluate (c2, t1) | r => r
Proof
  simp[Once evaluate_def, fix_clock_eval] >> Cases_on `evaluate (c1, t)` >> simp[] >> Cases_on `q` >> simp[]
QED

(* ---- The registers, written back and read again ---- *)

Definition reg_mem_def:
  reg_mem r (R : num -> word64) (M : word64 -> 64 word_lab) [] = M /\
  reg_mem r R M (i :: l) = reg_mem r R ((r + n2w (8 * i) =+ Word (R i)) M) l
End

Theorem reg_addr_ne:
  i < 16 /\ j < 16 ==> ((r : word64) + n2w (8 * i) = r + n2w (8 * j) <=> i = j)
Proof
  rpt strip_tac >> `8 * i < 18446744073709551616 /\ 8 * j < 18446744073709551616` by decide_tac >>
  simp[WORD_EQ_ADD_LCANCEL]
QED

Theorem reg_mem_other:
  !l M a. (!i. MEM i l ==> a <> r + n2w (8 * i)) ==> reg_mem r R M l a = M a
Proof
  Induct >> rw[reg_mem_def] >> simp[combinTheory.APPLY_UPDATE_THM]
QED

Theorem reg_mem_at:
  !l M i. MEM i l /\ (!j. MEM j l ==> j < 16) /\ i < 16 ==> reg_mem r R M l (r + n2w (8 * i)) = Word (R i)
Proof
  Induct >> simp[reg_mem_def] >> rpt gen_tac >> Cases_on `MEM i l` >- (strip_tac >> first_x_assum irule >> metis_tac[]) >>
  disch_tac >> `i = h /\ h < 16 /\ !j. MEM j l ==> j < 16` by metis_tac[] >> qpat_x_assum `i = h` SUBST_ALL_TAC >>
  `reg_mem r R ((r + n2w (8 * h) =+ Word (R h)) M) l (r + n2w (8 * h)) = ((r + n2w (8 * h) =+ Word (R h)) M) (r + n2w (8 * h))`
    by (irule reg_mem_other >> rpt strip_tac >> `i < 16` by metis_tac[] >> `i <> h` by (strip_tac >> fs[]) >> metis_tac[reg_addr_ne]) >>
  simp[combinTheory.APPLY_UPDATE_THM]
QED

Theorem mlb_reg_mem:
  (!i. MEM i l ==> byte_align u <> r + n2w (8 * i)) ==> mem_load_byte (reg_mem r R M l) dm be u = mem_load_byte M dm be u
Proof
  rw[mem_load_byte_def, reg_mem_other]
QED

Theorem readable_reg_mem:
  !l M. mem_load_byte M dm be u <> NONE ==> mem_load_byte (reg_mem r R M l) dm be u <> NONE
Proof
  Induct >> rw[reg_mem_def] >> first_x_assum irule >> simp[]
QED

Theorem reg_mem_ctrl:
  layout k r m c h dm p /\ MEM a (ctrl k) ==> reg_mem r R M (COUNT_LIST 16) a = M a
Proof
  rpt strip_tac >> irule reg_mem_other >> rw[MEM_COUNT_LIST] >>
  qpat_x_assum `layout _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def, shl3]) >> metis_tac[]
QED

(* The memory flush leaves represents the machine, whatever the control block said of the registers, the pc and the fuel before. *)
Theorem rep_flush:
  rep k r m c h M dm be p (s with <| regs := R0; pc := P; fuel := F0 |>) /\ layout k r m c h dm p /\ s.pc < 2 ** 64 /\ s.fuel < 2 ** 64 ==>
  rep k r m c h ((k + 8w =+ Word (n2w s.fuel)) ((k =+ Word (n2w s.pc)) (reg_mem r s.regs M (COUNT_LIST 16)))) dm be p s
Proof
  rpt strip_tac >> qpat_x_assum `layout _ _ _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [layout_def, shl3] th)) >>
  fs[rep_def, shl3] >> rpt conj_tac >>
  TRY (simp[combinTheory.APPLY_UPDATE_THM, addr_ne, reg_mem_ctrl] >> NO_TAC) >>
  TRY (rpt strip_tac >> qpat_x_assum `mem_load_byte _ _ _ _ = NONE` mp_tac >> simp[] >>
       rpt (irule readable_upd) >> irule readable_reg_mem >> res_tac >> simp[] >> NO_TAC) >>
  rpt strip_tac >> res_tac >>
  simp[combinTheory.APPLY_UPDATE_THM, addr_ne, reg_mem_ctrl, mlb_upd, mlb_reg_mem, reg_mem_at, MEM_COUNT_LIST, reg_mem_other,
       readable_reg_mem]
QED

Theorem store_one:
  FLOOKUP t.locals «r» = SOME (ValWord r) /\ FLOOKUP t.locals (reg_nm h) = SOME (ValWord v) /\ r + n2w (8 * h) IN t.memaddrs ==>
  evaluate (panLang$Store (ra h) (rv h), t) = (NONE, t with memory := (r + n2w (8 * h) =+ Word v) t.memory)
Proof
  simp ([ra_def, rv_def, lv_def, mem_stores_def, mem_store_def, flatten_def] @ run_ss)
QED

Theorem store_regs_eval:
  !l M. (!i. MEM i l ==> i < 16) /\ FLOOKUP t.locals «r» = SOME (ValWord r) /\
    (!i. i < 16 ==> FLOOKUP t.locals (reg_nm i) = SOME (ValWord (R i)) /\ r + n2w (8 * i) IN t.memaddrs) ==>
    evaluate (seqs (MAP (\i. panLang$Store (ra i) (rv i)) l ++ rest), t with memory := M) =
    evaluate (seqs rest, t with memory := reg_mem r R M l)
Proof
  Induct >> rpt strip_tac >> simp[reg_mem_def, seqs_cons] >>
  `h < 16` by fs[] >> `FLOOKUP t.locals (reg_nm h) = SOME (ValWord (R h)) /\ r + n2w (8 * h) IN t.memaddrs` by fs[] >>
  mp_tac (Q.INST [`t` |-> `t with memory := M`, `v` |-> `R h`] (SPEC_ALL store_one)) >> simp[]
QED

Definition reg_loc_def:
  reg_loc (R : num -> word64) (L : mlstring |-> 64 v) [] = L /\
  reg_loc R L (i :: l) = reg_loc R (L |+ (reg_nm i, ValWord (R i))) l
End

Theorem reg_loc_other:
  !l L. (!i. MEM i l ==> reg_nm i <> x) ==> FLOOKUP (reg_loc R L l) x = FLOOKUP L x
Proof
  Induct >> rw[reg_loc_def] >> simp[FLOOKUP_UPDATE]
QED

Theorem reg_loc_at:
  !l L i. MEM i l /\ (!j. MEM j l ==> j < 16) /\ i < 16 ==> FLOOKUP (reg_loc R L l) (reg_nm i) = SOME (ValWord (R i))
Proof
  Induct >> simp[reg_loc_def] >> rpt gen_tac >> Cases_on `MEM i l` >- (strip_tac >> first_x_assum irule >> metis_tac[]) >>
  disch_tac >> `i = h /\ h < 16 /\ !j. MEM j l ==> j < 16` by metis_tac[] >> qpat_x_assum `i = h` SUBST_ALL_TAC >>
  `FLOOKUP (reg_loc R (L |+ (reg_nm h, ValWord (R h))) l) (reg_nm h) = FLOOKUP (L |+ (reg_nm h, ValWord (R h))) (reg_nm h)`
    by (irule reg_loc_other >> rpt strip_tac >> `i < 16` by metis_tac[] >> `i <> h` by (strip_tac >> fs[]) >> metis_tac[reg_nm_inj]) >>
  simp[FLOOKUP_UPDATE]
QED

Theorem load_one:
  FLOOKUP L «r» = SOME (ValWord r) /\ FLOOKUP L (reg_nm h) = SOME (ValWord w) /\
  t.memory (r + n2w (8 * h)) = Word v /\ r + n2w (8 * h) IN t.memaddrs ==>
  evaluate (Assign Local (reg_nm h) (panLang$Load One (ra h)), t with locals := L) = (NONE, t with locals := L |+ (reg_nm h, ValWord v))
Proof
  simp ([ra_def, lv_def, mem_load_def] @ run_ss)
QED

Theorem load_regs_eval:
  !l L. (!i. MEM i l ==> i < 16) /\ FLOOKUP L «r» = SOME (ValWord r) /\
    (!i. i < 16 ==> (?w. FLOOKUP L (reg_nm i) = SOME (ValWord w)) /\ t.memory (r + n2w (8 * i)) = Word (R i) /\
                    r + n2w (8 * i) IN t.memaddrs) ==>
    evaluate (seqs (MAP (\i. Assign Local (reg_nm i) (panLang$Load One (ra i))) l ++ rest), t with locals := L) =
    evaluate (seqs rest, t with locals := reg_loc R L l)
Proof
  Induct >> rpt strip_tac >> simp[reg_loc_def, seqs_cons] >>
  `h < 16` by fs[] >>
  `(?w. FLOOKUP L (reg_nm h) = SOME (ValWord w)) /\ t.memory (r + n2w (8 * h)) = Word (R h) /\ r + n2w (8 * h) IN t.memaddrs` by fs[] >>
  `evaluate (Assign Local (reg_nm h) (panLang$Load One (ra h)), t with locals := L) = (NONE, t with locals := L |+ (reg_nm h, ValWord (R h)))`
    by (irule load_one >> simp[] >> metis_tac[]) >>
  simp[] >> first_x_assum (qspec_then `L |+ (reg_nm h, ValWord (R h))` mp_tac) >> impl_tac
  >- (simp[FLOOKUP_UPDATE, reg_nm_other] >> rw[] >> fs[] >> metis_tac[]) >> simp[]
QED

(* ---- The flush ---- *)

Theorem with_memory_same[local]:
  (t : ('a, 'b) panSem$state) with memory := t.memory = t
Proof
  simp[panSemTheory.state_component_equality]
QED

Theorem flush_correct:
  trel k r m c h p s t /\ (!M. eval (t with memory := M) pcx = SOME (ValWord (n2w s.pc))) /\ s.pc < 2 ** 64 ==>
  ?M1. evaluate (flush pcx, t) = (NONE, t with memory := M1) /\ rep k r m c h M1 t.memaddrs t.be p s /\
    frame k r m h p M1 t.memory
Proof
  rpt strip_tac >> imp_res_tac trel_locals >>
  `?R P F. rep k r m c h t.memory t.memaddrs t.be p (s with <|regs := R; pc := P; fuel := F|>) /\ layout k r m c h t.memaddrs p /\
     s.fuel < 2 ** 64 /\ !a. a < 16 ==> FLOOKUP t.locals (reg_nm a) = SOME (ValWord (s.regs a))` by (fs[trel_def] >> metis_tac[]) >>
  `(!i. i < 16 ==> r + n2w (8 * i) IN t.memaddrs) /\ k IN t.memaddrs /\ k + 8w IN t.memaddrs`
    by (qpat_x_assum `layout _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [layout_def, shl3, ctrl_def, EVERY_DEF]) >> fs[]) >>
  qexists_tac `(k + 8w =+ Word (n2w s.fuel)) ((k =+ Word (n2w s.pc)) (reg_mem r s.regs t.memory (COUNT_LIST 16)))` >>
  rpt conj_tac
  >- (simp[flush_def] >>
      mp_tac (Q.INST [`l` |-> `COUNT_LIST 16`, `M` |-> `t.memory`, `R` |-> `s.regs`,
        `rest` |-> `[panLang$Store (lv «k») pcx; panLang$Store (Op asm$Add [lv «k»; Const 8w]) (lv «fuel»)]`] (SPEC_ALL store_regs_eval)) >>
      simp[with_memory_same, MEM_COUNT_LIST] >> disch_then kall_tac >>
      simp ([seqs_def, lv_def, mem_stores_def, mem_store_def, flatten_def] @ run_ss) >>
      simp[panSemTheory.state_component_equality])
  >- (irule rep_flush >> metis_tac[]) >>
  rw[frame_def] >> imp_res_tac wr_facts >> fs[shl3] >> simp[combinTheory.APPLY_UPDATE_THM] >>
  irule reg_mem_other >> simp[MEM_COUNT_LIST]
QED

(* ---- One pass of the loop's body ---- *)

(* What a pass leaves: the machine some steps on, the memory changed only where the VM writes, no more clock than bc spent; and either
   the machine still runs, with its registers, pc and fuel in the locals, and the loop goes on, or it stopped, with memory representing
   it, and the loop ends. *)
Definition iter_ok_def:
  iter_ok fo k r m c h p bc s (t : (64, 'ffi) panSem$state) (res : 64 result option # (64, 'ffi) panSem$state) <=>
    ?L M ck n s' w'. SND res = t with <| locals := L; memory := M; clock := ck; ffi := w' |> /\
      ck <= t.clock /\ t.clock <= ck + bc /\ frame k r m h p M t.memory /\ 0 < n /\
      run fo ffi_hosts n p s t.ffi = (s', w') /\
      ((FST res = SOME Continue /\ s'.stat = Running /\ n + s'.fuel <= s.fuel /\ s'.pc < 2 ** 64 /\ trel k r m c h p s' (SND res) /\
        FLOOKUP L «pc» = SOME (ValWord (n2w s'.pc))) \/
       (FST res = SOME Break /\ s'.stat <> Running /\ n <= s.fuel + 1 /\ rep k r m c h M t.memaddrs t.be p s'))
End

Theorem iter_ok_mono:
  iter_ok fo k r m c h p bc s t res /\ bc <= bc' ==> iter_ok fo k r m c h p bc' s t res
Proof
  rw[iter_ok_def] >> qexistsl_tac [`L`, `M`, `ck`, `n`, `s'`, `w'`] >> fs[]
QED

Theorem run_one:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac[ONE, run_def] >> Cases_on `step fo host p s w` >> simp[run_def]
QED

Theorem step_fuel_le:
  (FST (step fo host p s w)).fuel <= s.fuel
Proof
  Cases_on `s.stat = Running` >- (Cases_on `s.fuel < step_cost p s.pc` >- simp[step_def] >> simp[fuel_decreases]) >>
  simp[step_def]
QED

(* ---- The hand-over ---- *)

val cvs = Q.INST [`rt` |-> `«z»`] (SPEC_ALL call_vm_step);

Theorem handover_correct:
  vm_step_ok fo (:'ffi) /\ trel k r m c h p s (t : (64, 'ffi) panSem$state) /\ core_in t.code /\ float_in t.code /\
  host_ok t.ffi.oracle /\ step_clock h p + 1 <= t.clock /\
  (!M. eval (t with memory := M) pcx = SOME (ValWord (n2w s.pc))) /\ s.pc < 2 ** 64 ==>
  iter_ok fo k r m c h p (step_clock h p + 1) s t (evaluate (handover pcx, t))
Proof
  rpt strip_tac >> drule_all flush_correct >> strip_tac >> imp_res_tac trel_locals >>
  `layout k r m c h t.memaddrs p /\ s.stat = Running /\ (?v. FLOOKUP t.locals «pc» = SOME (ValWord v)) /\
   !a. a < 16 ==> FLOOKUP t.locals (reg_nm a) = SOME (ValWord (s.regs a))` by fs[trel_def] >>
  simp[handover_def, seq_eval, lv_def] >>
  mp_tac (Q.INST [`t` |-> `t with memory := M1`, `p1` |-> `reload`] cvs) >> simp[] >> strip_tac >>
  simp[] >>
  Cases_on `step fo ffi_hosts p s t.ffi` >> rename1 `step fo ffi_hosts p s t.ffi = (s1, w1)` >> fs[] >>
  `w1.oracle = t.ffi.oracle` by metis_tac[step_oracle, pairTheory.SND] >>
  `layout k r m c h t.memaddrs p` by simp[] >>
  qpat_x_assum `rep k r m c h M' _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [rep_def, shl3] th)) >>
  qpat_x_assum `layout _ _ _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [layout_def, shl3] th)) >>
  simp[reload_def, set_var_def] >>
  DEP_REWRITE_TAC [Q.INST [`R` |-> `(s1 : machine$state).regs`] (SPEC_ALL load_regs_eval)] >>
  conj_tac >- (simp[MEM_COUNT_LIST, FLOOKUP_UPDATE, reg_nm_other] >> rw[] >> fs[ctrl_def]) >>
  `!x. x <> «z» /\ (!i. i < 16 ==> reg_nm i <> x) ==>
       FLOOKUP (reg_loc s1.regs (t.locals |+ («z», ValWord 0w)) (COUNT_LIST 16)) x = FLOOKUP t.locals x`
    by (rpt strip_tac >> DEP_REWRITE_TAC [reg_loc_other] >> simp[MEM_COUNT_LIST, FLOOKUP_UPDATE]) >>
  `!i. i < 16 ==> FLOOKUP (reg_loc s1.regs (t.locals |+ («z», ValWord 0w)) (COUNT_LIST 16)) (reg_nm i) = SOME (ValWord (s1.regs i))`
    by (rpt strip_tac >> irule reg_loc_at >> simp[MEM_COUNT_LIST]) >>
  `k IN t.memaddrs /\ k + 8w IN t.memaddrs /\ k + 16w IN t.memaddrs` by fs[ctrl_def] >>
  simp ([seqs_def, kw_def, lv_def, mem_load_def, reg_nm_other] @ run_ss) >>
  simp[stat_code_0] >> Cases_on `s1.stat = Running` >> simp run_ss >>
  simp[iter_ok_def, panSemTheory.state_component_equality] >> qexists_tac `1` >> simp[run_one] >>
  rpt conj_tac >>
  TRY (irule frame_trans >> qexists_tac `M1` >> simp[] >> NO_TAC) >>
  TRY (`s1.fuel < s.fuel` by (qspecl_then [`fo`, `ffi_hosts`, `p`, `s`, `t.ffi`] mp_tac step_progress >> simp[]) >> simp[] >> NO_TAC) >>
  TRY (simp[res_var_other, FLOOKUP_UPDATE] >> NO_TAC) >>
  TRY (fs[] >> NO_TAC) >>
  simp[trel_def, res_var_other, FLOOKUP_UPDATE, reg_nm_other] >> rpt conj_tac >>
  TRY (qexistsl_tac [`s1.regs`, `s1.pc`, `s1.fuel`] >> `s1 with <|regs := s1.regs; pc := s1.pc; fuel := s1.fuel|> = s1`
         by simp[machineTheory.state_component_equality] >> simp[] >> NO_TAC) >>
  rw[] >> simp[res_var_other, FLOOKUP_UPDATE, reg_nm_other]
QED
