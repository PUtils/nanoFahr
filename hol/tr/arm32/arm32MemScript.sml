(* The NTL backend for 32-bit ARM (docs/design/translator-armv6k.md): loads and stores at r5 + r12, after the bounds check has left
   the address in r12. The model steps ldrh, ldr, strh and str only at aligned addresses, so an access of more than one byte is
   preceded by a test of the address that branches to the hand-over when it is not aligned; the memory base r5 is 8-aligned. *)
Theory arm32Mem
Ancestors
  machine ntl arm32Step arm32Ops arm32Check
Libs
  wordsLib blastLib

(* ---- Alignment ---- *)

Theorem al_more[local]:
  aligned 3 (a + b : word32) ==> aligned 2 (a + b) /\ aligned 2 (a + 4w + b) /\ aligned 2 (a + b + 4w) /\ aligned 2 (b + a + 4w)
Proof
  simp_tac std_ss [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

val _ = augment_srw_ss [rewrites [combinTheory.APPLY_UPDATE_THM]];

(* One instruction's step, as in arm32OpsScript, with the alignments of the accesses among the side conditions. *)
fun step lem (asl, g) =
  let val count_conv = QUANT_CONV (LAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.num_CONV))))
      val al = [arm32_ok_def, aligned4, aligned_add, aligned_lits, alignmentTheory.aligned_0, al_more]
      fun go (asl, g) =
        let val X = rand (find_term (fn t => is_comb t andalso is_const (rator t) andalso
                                             fst (dest_const (rator t)) = "NextStateARM") g) in
          (mp_tac (lem X) >> impl_tac
           >- (rpt conj_tac >> ((fs al >> NO_TAC) ORELSE (fs (COND_RAND :: al) >> NO_TAC))) >>
           strip_tac >> asm_simp_tac (srw_ss()) []) (asl, g)
        end
  in (TRY (CONV_TAC count_conv) >>
      rewrite_tac [arithmeticTheory.NRC, arm32_next_def] >> simp_tac bool_ss [PULL_EXISTS] >> go) (asl, g) end;

fun at th = fn X => SPEC X th;

fun head_is c (asl, g) =
  (let val h = fst (strip_comb g) in
     if is_const h andalso fst (dest_const h) = c then ALL_TAC else NO_TAC end) (asl, g);

fun bound_is v (asl, g) =
  (if is_forall g andalso fst (dest_var (fst (dest_forall g))) = v then ALL_TAC else NO_TAC) (asl, g);

(* log2 of an access's width. *)
Definition wlog_def:
  wlog W8 = 0n /\ wlog W16 = 1 /\ wlog W32 = 2 /\ wlog W64 = 3
End

(* tst r12, #n-1; bne to the hand-over. An access of one byte needs no test. *)
Definition align_code_def:
  align_code W8 (w : word24) = [] /\
  align_code W16 w = [(14w : word4, Data (TestCompareImmediate (0w, 12w, 1w))); (1w, Branch (BranchTarget ((sw2sw w : word32) << 2)))] /\
  align_code W32 w = [(14w : word4, Data (TestCompareImmediate (0w, 12w, 3w))); (1w, Branch (BranchTarget ((sw2sw w : word32) << 2)))] /\
  align_code W64 w = [(14w : word4, Data (TestCompareImmediate (0w, 12w, 7w))); (1w, Branch (BranchTarget ((sw2sw w : word32) << 2)))]
End

Theorem tst_al[local]:
  ((1w && x = 0w) <=> aligned 1 (x : word32)) /\ ((3w && x = 0w) <=> aligned 2 x) /\ ((7w && x = 0w) <=> aligned 3 x)
Proof
  simp_tac std_ss [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

Theorem br_al3[local]:
  !x : word32. aligned 2 x ==> aligned 2 (x + (sw2sw (w : word24) : word32) << 2 + 12w) /\ aligned 2 (x + 8w)
Proof
  simp_tac std_ss [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

val upd = SIMP_TAC (std_ss ++ simpLib.type_ssfrag ``:RName``)
  [armTheory.arm_state_accfupds, armTheory.PSR_accfupds, combinTheory.K_THM, combinTheory.APPLY_UPDATE_THM];

fun align_goal wd = ``!ms. arm32_st cx p s ms /\ code_at ms.MEM (ms.REG RName_PC) (align_code ^wd w) ==>
  ?ms'. NRC arm32_next 2 ms ms' /\ arm32_st cx p s ms' /\ ms'.MEM = ms.MEM /\ fuel_of ms' = fuel_of ms /\
        ms'.REG RName_12usr = ms.REG RName_12usr /\
        ms'.REG RName_PC = if aligned (wlog ^wd) (ms.REG RName_12usr) then ms.REG RName_PC + 8w
                           else ms.REG RName_PC + (sw2sw (w : word24) : word32) << 2 + 12w``;

fun align_tac tst =
  rpt gen_tac >> rewrite_tac [align_code_def, code_at_def, wlog_def] >> strip_tac >>
  `arm32_ok ms` by fs [arm32_st_def] >>
  map_every step [at tst, at step_bne] >>
  rpt conj_tac >> upd
  >- (qpat_x_assum `arm32_st _ _ _ _` (fn th => match_mp_tac (MATCH_MP st_frame' th)) >> upd >>
      fs [arm32_ok_def] >> rw [br_al3, scratch_def])
  >- (rewrite_tac [fuel_of_def] >> upd)
  >> rewrite_tac [tst_al] >> rw [] >> simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w];

Theorem align16_correct = prove (align_goal ``W16``, align_tac step_tst12_1);
Theorem align32_correct = prove (align_goal ``W32``, align_tac step_tst12_3);
Theorem align64_correct = prove (align_goal ``W64``, align_tac step_tst12_7);

(* ---- The accesses ---- *)

Overload rf = ``register_form1 (12w, SRType_LSL, 0)``

(* A load into r0:r1, then into the VM's register a. Eight bytes are one ldrd, which wants them 8-aligned. *)
Definition load_code_def:
  load_code W8 a = [(14w : word4, Load (LoadByte (T, T, T, F, 0w, 5w, rf))); (14w, Data (Move (F, F, 1w, 0w))); strd0 a] /\
  load_code W16 a = [(14w : word4, Load (LoadHalf (T, T, T, F, 0w, 5w, rf))); (14w, Data (Move (F, F, 1w, 0w))); strd0 a] /\
  load_code W32 a = [(14w : word4, Load (LoadWord (T, T, F, 0w, 5w, rf))); (14w, Data (Move (F, F, 1w, 0w))); strd0 a] /\
  load_code W64 a = [(14w : word4, Load (LoadDual (T, T, F, 0w, 1w, 5w, register_form2 12w))); strd0 a]
End

(* The VM's register a into r0:r1, then a store. *)
Definition store_code_def:
  store_code W8 a = [ldrd0 a; (14w, Store (StoreByte (T, T, F, 0w, 5w, rf)))] /\
  store_code W16 a = [ldrd0 a; (14w, Store (StoreHalf (T, T, F, 0w, 5w, rf)))] /\
  store_code W32 a = [ldrd0 a; (14w, Store (StoreWord (T, T, F, 0w, 5w, rf)))] /\
  store_code W64 a = [ldrd0 a; (14w, Store (StoreDual (T, T, F, 0w, 1w, 5w, register_form2 12w)))]
End

Theorem load_le_num[local]:
  0 < n ==> load_le m x n = w2w (m x) + 256w * load_le m (x + 1) (n - 1)
Proof
  Cases_on `n` >> simp [machineTheory.load_le_def]
QED

Theorem regs_at_imp[local]:
  x = y ==> regs_at m base ((a =+ x) r) ==> regs_at m base ((a =+ y) r)
Proof
  rpt strip_tac >> BasicProvers.VAR_EQ_TAC >> first_assum ACCEPT_TAC
QED

(* The bytes the access reads, one equation each. *)
fun mem_hyps n = map_every (fn k => first_assum (qspec_then [QUOTE (Int.toString k)] mp_tac) >> simp_tac (srw_ss()) [] >> strip_tac)
  (List.tabulate (n, I));

fun load_goal wd = ``!ms s a m x.
  a < 16 /\ arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr) /\
  aligned (wlog ^wd) (ms.REG RName_12usr + ms.REG RName_5usr) /\
  (!k. k < width_bytes ^wd ==> ms.MEM (ms.REG RName_12usr + ms.REG RName_5usr + n2w k) = m (x + k)) /\
  code_at ms.MEM (ms.REG RName_PC) (load_code ^wd a) ==>
  ?ms'. NRC arm32_next (LENGTH (load_code ^wd a)) ms ms' /\
        ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * LENGTH (load_code ^wd a)) /\
        arm32_keeps (ms.REG RName_4usr) ms ms' /\
        regs_at ms'.MEM (ms.REG RName_4usr) (set_reg s.regs a (load_le m x (width_bytes ^wd)))``;

val load_vtac = asm_simp_tac (srw_ss()) [load_le_num, machineTheory.load_le_def, GSYM arithmeticTheory.ADD_ASSOC] >> rpt (pop_assum kall_tac) >> BBLAST_TAC;

val ld0 = at (Q.INST [`r` |-> `s.regs`, `b` |-> `a`] ldrd0_pair);
val st = at (Q.INST [`r` |-> `s.regs`] strd0_pair);

fun load_tac n steps =
  rpt gen_tac >> rewrite_tac [load_code_def, wlog_def, machineTheory.width_bytes_def, code_at_def] >> strip_tac >>
  mem_hyps n >> map_every step steps >>
  simp [arithmeticTheory.NRC] >> rpt conj_tac >>
  TRY (head_is "regs_at" >> qpat_x_assum `regs_at m' _ _` mp_tac >> simp [machineTheory.set_reg_def] >>
       match_mp_tac regs_at_imp >> load_vtac >> NO_TAC) >>
  TRY (head_is "arm32_keeps" >>
       rw [arm32_keeps_def] >> fs [arm32_ok_def, aligned4, aligned_add, aligned_lits, combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  TRY (head_is "=" >> simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> NO_TAC) >>
  NO_TAC;

Theorem load8_body = prove (load_goal ``W8``, load_tac 1 [at step_ldrb0, at step_mov1_0, st]);
Theorem load16_body = prove (load_goal ``W16``, load_tac 2 [at step_ldrh0, at step_mov1_0, st]);
Theorem load32_body = prove (load_goal ``W32``, load_tac 4 [at step_ldr0, at step_mov1_0, st]);
Theorem load64_body = prove (load_goal ``W64``, load_tac 8 [at step_ldrd12, st]);

fun store_goal wd = ``!ms s a.
  a < 16 /\ arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr) /\
  aligned (wlog ^wd) (ms.REG RName_12usr + ms.REG RName_5usr) /\
  code_at ms.MEM (ms.REG RName_PC) (store_code ^wd a) ==>
  ?ms'. NRC arm32_next (LENGTH (store_code ^wd a)) ms ms' /\
        ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * LENGTH (store_code ^wd a)) /\ arm32_ok ms' /\
        (!n. n <> RName_PC /\ n <> RName_0usr /\ n <> RName_1usr /\ n <> RName_12usr ==> ms'.REG n = ms.REG n) /\
        (!k. k < width_bytes ^wd ==> ms'.MEM (ms.REG RName_12usr + ms.REG RName_5usr + n2w k) = byte_of (s.regs a) k) /\
        (!z. (!k. k < width_bytes ^wd ==> z <> ms.REG RName_12usr + ms.REG RName_5usr + n2w k) ==> ms'.MEM z = ms.MEM z)``;

fun cases_lt n = Q.SUBGOAL_THEN [QUOTE (String.concatWith " \\/ " (List.tabulate (n, fn k => "k = " ^ Int.toString k)))]
  strip_assume_tac >- decide_tac;

fun store_tac n steps =
  rpt gen_tac >> rewrite_tac [store_code_def, wlog_def, machineTheory.width_bytes_def, code_at_def] >> strip_tac >>
  CONV_TAC (DEPTH_CONV listLib.LENGTH_CONV) >> map_every step steps >>
  simp [arithmeticTheory.NRC] >> rpt conj_tac >>
  TRY (head_is "arm32_ok" >> fs [arm32_ok_def, aligned4, aligned_add, aligned_lits] >> NO_TAC) >>
  TRY (head_is "=" >> simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> NO_TAC) >>
  TRY (bound_is "n" >> rw [combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  TRY (bound_is "k" >> gen_tac >> strip_tac >> cases_lt n >> rpt BasicProvers.VAR_EQ_TAC >>
       simp [combinTheory.APPLY_UPDATE_THM, machineTheory.byte_of_def] >> BBLAST_TAC >> NO_TAC) >>
  TRY (bound_is "z" >> gen_tac >> strip_tac >> TRY (mem_hyps n) >> fs [combinTheory.APPLY_UPDATE_THM] >> NO_TAC) >>
  TRY (simp [combinTheory.APPLY_UPDATE_THM, machineTheory.byte_of_def] >> BBLAST_TAC >> NO_TAC) >>
  NO_TAC;

Theorem store8_body = prove (store_goal ``W8``, store_tac 1 [ld0, at step_strb0]);
Theorem store16_body = prove (store_goal ``W16``, store_tac 2 [ld0, at step_strh0]);
Theorem store32_body = prove (store_goal ``W32``, store_tac 4 [ld0, at step_str0]);
Theorem store64_body = prove (store_goal ``W64``, store_tac 8 [ld0, at step_strd12]);

Theorem load_body:
  !wd ms s a m x.
    a < 16 /\ arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr) /\
    aligned (wlog wd) (ms.REG RName_12usr + ms.REG RName_5usr) /\
    (!k. k < width_bytes wd ==> ms.MEM (ms.REG RName_12usr + ms.REG RName_5usr + n2w k) = m (x + k)) /\
    code_at ms.MEM (ms.REG RName_PC) (load_code wd a) ==>
    ?ms'. NRC arm32_next (LENGTH (load_code wd a)) ms ms' /\
          ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * LENGTH (load_code wd a)) /\
          arm32_keeps (ms.REG RName_4usr) ms ms' /\
          regs_at ms'.MEM (ms.REG RName_4usr) (set_reg s.regs a (load_le m x (width_bytes wd)))
Proof
  Cases >> rpt strip_tac >>
  FIRST (map (fn th => drule_all th >> disch_then ACCEPT_TAC) [load8_body, load16_body, load32_body, load64_body])
QED

Theorem store_body:
  !wd ms s a.
    a < 16 /\ arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr) /\
    aligned (wlog wd) (ms.REG RName_12usr + ms.REG RName_5usr) /\
    code_at ms.MEM (ms.REG RName_PC) (store_code wd a) ==>
    ?ms'. NRC arm32_next (LENGTH (store_code wd a)) ms ms' /\
          ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * LENGTH (store_code wd a)) /\ arm32_ok ms' /\
          (!n. n <> RName_PC /\ n <> RName_0usr /\ n <> RName_1usr /\ n <> RName_12usr ==> ms'.REG n = ms.REG n) /\
          (!k. k < width_bytes wd ==> ms'.MEM (ms.REG RName_12usr + ms.REG RName_5usr + n2w k) = byte_of (s.regs a) k) /\
          (!z. (!k. k < width_bytes wd ==> z <> ms.REG RName_12usr + ms.REG RName_5usr + n2w k) ==> ms'.MEM z = ms.MEM z)
Proof
  Cases >> rpt strip_tac >>
  FIRST (map (fn th => drule_all th >> disch_then ACCEPT_TAC) [store8_body, store16_body, store32_body, store64_body])
QED

(* ---- With the whole state relation ---- *)

Theorem addr_norm[local]:
  (n2w x + r + n2w k : word32) = r + n2w (x + k)
Proof
  simp [GSYM wordsTheory.word_add_n2w]
QED

Theorem width_pow[local]:
  !wd. width_bytes wd = 2 ** wlog wd
Proof
  Cases >> simp [machineTheory.width_bytes_def, wlog_def]
QED

(* An access at a multiple of its width from an 8-aligned base is aligned. *)
Theorem al_at[local]:
  aligned 3 (r : word32) /\ x MOD width_bytes wd = 0 ==> aligned (wlog wd) (n2w x + r)
Proof
  strip_tac >> `aligned (wlog wd) r` by (Cases_on `wd` >> fs [wlog_def] >> metis_tac [alignmentTheory.aligned_imp, DECIDE ``0n < 3 /\ 1n < 3 /\ 2n < 3``]) >>
  `aligned (wlog wd) (n2w x : word32)` by (irule alignmentTheory.MOD_0_aligned >> fs [width_pow]) >>
  metis_tac [alignmentTheory.aligned_add_sub_cor]
QED

(* The bytes of the access are the VM's. *)
Theorem mem_at[local]:
  arm32_st cx p s ms /\ ms.REG RName_12usr = n2w x /\ x + n <= p.mem_size ==>
  !k. k < n ==> ms.MEM (ms.REG RName_12usr + ms.REG RName_5usr + n2w k) = s.mem (x + k)
Proof
  rewrite_tac [arm32_st_def, arm32_mem_def] >> rpt strip_tac >> asm_rewrite_tac [addr_norm] >>
  qpat_x_assum `!k. k < p.mem_size ==> _` (qspec_then `x + k` mp_tac) >> simp []
QED

Theorem addr_11[local]:
  a < dimword (:32) /\ b < dimword (:32) ==> ((r + n2w a = r + n2w b : word32) <=> a = b)
Proof
  simp [wordsTheory.WORD_EQ_ADD_LCANCEL]
QED

(* NLoad wd a b imm, once the check has left the address, in bounds and aligned, in r12. *)
Theorem load_correct:
  !wd ms s a x.
    a < 16 /\ arm32_st cx p s ms /\ aligned 3 (ms.REG RName_5usr) /\ ms.REG RName_12usr = n2w x /\
    x + width_bytes wd <= p.mem_size /\ x MOD width_bytes wd = 0 /\ code_at ms.MEM (ms.REG RName_PC) (load_code wd a) ==>
    ?ms'. NRC arm32_next (LENGTH (load_code wd a)) ms ms' /\
          ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * LENGTH (load_code wd a)) /\
          arm32_st cx p (set_r s a (load_le s.mem x (width_bytes wd))) ms' /\ fuel_of ms' = fuel_of ms /\
          !z. ~in_block (ms.REG RName_4usr) z ==> ms'.MEM z = ms.MEM z
Proof
  rpt strip_tac >> mp_tac (Q.INST [`n` |-> `width_bytes wd`] mem_at) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  `arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr)` by fs [arm32_st_def] >>
  `aligned (wlog wd) (ms.REG RName_12usr + ms.REG RName_5usr)`
    by (qpat_x_assum `ms.REG RName_12usr = _` (fn th => rewrite_tac [th]) >> match_mp_tac al_at >> conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.SPECL [`wd`, `ms`, `s`, `a`, `s.mem`, `x`] load_body) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qexists_tac `ms'` >> asm_rewrite_tac [ntlTheory.set_r_def] >>
  mp_tac (Q.INST [`r` |-> `set_reg s.regs a (load_le s.mem x (width_bytes wd))`] st_keeps) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp [] >> fs [arm32_keeps_def]
QED

(* NStore wd a b imm, likewise. The store writes the instance's memory and nothing else. *)
Theorem store_correct:
  !wd ms s a x.
    a < 16 /\ arm32_st cx p s ms /\ aligned 3 (ms.REG RName_5usr) /\ ms.REG RName_12usr = n2w x /\
    x + width_bytes wd <= p.mem_size /\ x MOD width_bytes wd = 0 /\ code_at ms.MEM (ms.REG RName_PC) (store_code wd a) ==>
    ?ms'. NRC arm32_next (LENGTH (store_code wd a)) ms ms' /\
          ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * LENGTH (store_code wd a)) /\
          arm32_st cx p (s with mem := mem_write s.mem x (width_bytes wd) (s.regs a)) ms' /\ fuel_of ms' = fuel_of ms /\
          !z. (!k. k < width_bytes wd ==> z <> ms.REG RName_5usr + n2w (x + k)) ==> ms'.MEM z = ms.MEM z
Proof
  rpt strip_tac >>
  `arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr)` by fs [arm32_st_def] >>
  `aligned (wlog wd) (ms.REG RName_12usr + ms.REG RName_5usr)`
    by (qpat_x_assum `ms.REG RName_12usr = _` (fn th => rewrite_tac [th]) >> match_mp_tac al_at >> conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.SPECL [`wd`, `ms`, `s`, `a`] store_body) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `ms.REG RName_12usr = _` (fn th => rewrite_tac [th, addr_norm]) >> strip_tac >>
  qexists_tac `ms'` >> asm_rewrite_tac [] >>
  `!n. n = RName_4usr \/ n = RName_5usr \/ n = RName_6usr \/ n = RName_7usr \/ n = RName_8usr \/ n = RName_10usr \/
       n = RName_11usr \/ n = RName_LRusr \/ n = RName_SPusr \/ n = RName_9usr ==> ms'.REG n = ms.REG n`
    by (rpt strip_tac >> first_x_assum irule >> fs []) >>
  `ms'.REG RName_4usr = ms.REG RName_4usr /\ ms'.REG RName_5usr = ms.REG RName_5usr /\ ms'.REG RName_6usr = ms.REG RName_6usr /\
   ms'.REG RName_7usr = ms.REG RName_7usr /\ ms'.REG RName_SPusr = ms.REG RName_SPusr /\ ms'.REG RName_9usr = ms.REG RName_9usr`
    by metis_tac [] >>
  reverse conj_tac >- asm_rewrite_tac [fuel_of_def] >>
  `!k. k < width_bytes wd ==> ~in_block (ms.REG RName_4usr) (ms.REG RName_5usr + n2w (x + k))`
    by (rpt strip_tac >> qpat_x_assum `arm32_st _ _ _ _` (strip_assume_tac o REWRITE_RULE [arm32_st_def, arm32_mem_def]) >>
        qpat_x_assum `!k. k < p.mem_size ==> _` (qspec_then `x + k` mp_tac) >> impl_tac >- decide_tac >> simp []) >>
  qpat_x_assum `arm32_st _ _ _ _` (strip_assume_tac o REWRITE_RULE [arm32_st_def, arm32_mem_def]) >>
  rewrite_tac [arm32_st_def, arm32_mem_def, machineTheory.state_accfupds, combinTheory.K_THM] >>
  rpt (qpat_x_assum `ms'.REG _ = ms.REG _` (fn th => rewrite_tac [th])) >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  TRY (head_is "regs_at" >> rewrite_tac [regs_at_def] >> rpt strip_tac >>
       `ms'.MEM (ms.REG RName_4usr + n2w (8 * j + k)) = ms.MEM (ms.REG RName_4usr + n2w (8 * j + k))`
         suffices_by (disch_then SUBST1_TAC >> qpat_assum `regs_at ms.MEM _ _` (mp_tac o REWRITE_RULE [regs_at_def]) >>
                      disch_then match_mp_tac >> conj_tac >> first_assum ACCEPT_TAC) >>
       qpat_x_assum `!z. _ ==> ms'.MEM z = ms.MEM z` irule >> rpt strip_tac >> pop_assum (assume_tac o GSYM) >>
       rename1 `kk < width_bytes wd` >>
       qpat_x_assum `!k. k < width_bytes wd ==> ~in_block _ _` (qspec_then `kk` mp_tac) >> asm_rewrite_tac [in_block_def] >>
       qexists_tac `8 * j + k` >> simp [] >> NO_TAC) >>
  TRY (bound_is "k" >> gen_tac >> strip_tac >>
       qpat_assum `!k. k < p.mem_size ==> _` (qspec_then `k` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
       reverse conj_tac >- first_assum ACCEPT_TAC >>
       simp_tac std_ss [machineTheory.mem_write_def] >> IF_CASES_TAC
       >- (`x + (k - x) = k /\ k - x < width_bytes wd` by decide_tac >>
           qpat_x_assum `!k. k < width_bytes wd ==> ms'.MEM _ = _` (qspec_then `k - x` mp_tac) >> asm_rewrite_tac [])
       >> `ms'.MEM (ms.REG RName_5usr + n2w k) = ms.MEM (ms.REG RName_5usr + n2w k)`
            suffices_by (disch_then SUBST1_TAC >> first_assum ACCEPT_TAC) >>
       qpat_x_assum `!z. _ ==> ms'.MEM z = ms.MEM z` irule >> rpt strip_tac >> rename1 `kk < width_bytes wd` >>
       pop_assum mp_tac >> `k < dimword (:32) /\ x + kk < dimword (:32)` by decide_tac >>
       asm_simp_tac std_ss [addr_11] >> decide_tac) >>
  TRY (bound_is "wd" >> Cases >> rewrite_tac [lim_reg_def] >> metis_tac [lim_reg_def] >> NO_TAC) >>
  metis_tac []
QED
