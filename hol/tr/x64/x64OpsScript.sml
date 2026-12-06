(* Backend B on x86-64 (docs/design/translator.md): where the VM's registers live in an x86-64 state, the code of each straight-line
   integer operation, and one lemma for each, that its code, run from a state holding the VM state, ends holding the state the operation
   leaves (nop_eval in ntlScript.sml).

   VM register j lives at vloc j, a register or a slot of the stack frame, chosen per program: the lemmas hold for any vloc that
   vloc_ok accepts. An operation reads its operands into rax, rcx or rdx, computes there, and writes its result from there. *)
Theory x64Ops
Ancestors
  machine ntl x64Step
Libs
  wordsLib blastLib

(* ---- Where the VM's registers live ---- *)

Definition vloc_ok_def:
  vloc_ok (vloc : num -> loc) <=>
    (!j. j < 16 ==> loc_ok (vloc j)) /\ (!i j. i < 16 /\ j < 16 /\ vloc i = vloc j ==> i = j)
End

Definition x64_regs_def:
  x64_regs vloc (s : state) (ms : x64_state) <=> !j. j < 16 ==> loc_val ms (vloc j) = s.regs j
End

(* The slots: 128 bytes from the stack pointer. *)
Definition in_slots_def:
  in_slots (ms : x64_state) (a : word64) <=> w2n (a - ms.REG RSP) < 128
End

(* What an operation's code leaves alone: the stack pointer, the floating-point state, every register that holds no VM register but
   the scratch rax, rcx and rdx, and the memory outside the slots. *)
Definition x64_keeps_def:
  x64_keeps vloc ms ms' <=>
    x64_ok ms' /\ ms'.REG RSP = ms.REG RSP /\ ms'.MXCSR = ms.MXCSR /\ ms'.XMM_REG = ms.XMM_REG /\
    (!r. r <> RAX /\ r <> RCX /\ r <> RDX /\ (!j. j < 16 ==> vloc j <> LReg r) ==> ms'.REG r = ms.REG r) /\
    (!a. ~in_slots ms a ==> ms'.MEM a = ms.MEM a)
End

(* ---- Code ---- *)

Definition code_at_def:
  code_at m a [] = T /\
  code_at m a (i :: is) = (bytes_at m a (encode i) /\ code_at m (a + n2w (LENGTH (encode i))) is)
End

Definition code_len_def:
  code_len [] = 0 /\
  code_len (i :: is) = LENGTH (encode i) + code_len is
End

Definition x64_next_def:
  x64_next ms ms' <=> NextStateX64 ms = SOME ms'
End

Definition ld_def:
  ld t l = Zmov (Z_ALWAYS, Z64, Zr_rm (t, loc_rm l))
End

Definition st_def:
  st l t = Zmov (Z_ALWAYS, Z64, Zrm_r (loc_rm l, t))
End

(* ---- Slots ---- *)

Theorem slot_ne[local]:
  j < 16 /\ k < 16 /\ j <> k /\ i < 8 /\ i' < 8 ==>
  (rsp + n2w (8 * j) + n2w i = (rsp : word64) + n2w (8 * k) + n2w i' <=> F)
Proof
  rw [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11] >>
  `8 * j + i < 18446744073709551616 /\ 8 * k + i' < 18446744073709551616` by decide_tac >> simp [] >> decide_tac
QED

Theorem slot_ne0[local]:
  j < 16 /\ k < 16 /\ j <> k /\ i < 8 /\ i' < 8 ==>
  (rsp + n2w (8 * j) = (rsp : word64) + n2w (8 * k) + n2w i' <=> F) /\
  (rsp + n2w (8 * j) + n2w i = (rsp : word64) + n2w (8 * k) <=> F) /\
  (rsp + n2w (8 * j) = (rsp : word64) + n2w (8 * k) <=> F)
Proof
  rpt strip_tac >> (fn g => (mp_tac (Q.INST [`i` |-> `0`] slot_ne) >> mp_tac (Q.INST [`i'` |-> `0`] slot_ne) >>
                             mp_tac (Q.INST [`i` |-> `0`, `i'` |-> `0`] slot_ne)) g) >> simp []
QED

Theorem read_write_same:
  read_mem64 (write_mem64 m a v) a = v
Proof
  rw [x64_stepTheory.read_mem64_def, x64_stepTheory.write_mem64_def, combinTheory.APPLY_UPDATE_THM] >> BBLAST_TAC
QED

Theorem read_write_slot:
  j < 16 /\ k < 16 /\ j <> k ==>
  read_mem64 (write_mem64 m (rsp + n2w (8 * j)) v) (rsp + n2w (8 * k)) = read_mem64 m (rsp + n2w (8 * k))
Proof
  strip_tac >>
  `!i i'. i < 8 /\ i' < 8 ==> (rsp + n2w (8 * j) + n2w i = (rsp : word64) + n2w (8 * k) + n2w i' <=> F) /\
                              (rsp + n2w (8 * j) = (rsp : word64) + n2w (8 * k) + n2w i' <=> F) /\
                              (rsp + n2w (8 * j) + n2w i = (rsp : word64) + n2w (8 * k) <=> F) /\
                              (rsp + n2w (8 * j) = (rsp : word64) + n2w (8 * k) <=> F)` by metis_tac [slot_ne, slot_ne0] >>
  simp [x64_stepTheory.read_mem64_def, x64_stepTheory.write_mem64_def, combinTheory.APPLY_UPDATE_THM]
QED

(* A write to a slot changes no byte outside the slots. *)
Theorem write_slot_out:
  j < 16 /\ w2n (a - rsp) >= 128 ==> write_mem64 m (rsp + n2w (8 * j)) v a = m a
Proof
  rw [x64_stepTheory.write_mem64_def, combinTheory.APPLY_UPDATE_THM] >> rpt (IF_CASES_TAC >- (
    qpat_x_assum `_ = a` (SUBST_ALL_TAC o SYM) >>
    fs [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_SUB2] >> rfs [])) >> simp []
QED

(* ---- What one step does to the relation ---- *)

Theorem loc_ok_not[local]:
  loc_ok l ==> l <> LReg RAX /\ l <> LReg RCX /\ l <> LReg RDX /\ l <> LReg RSP
Proof
  Cases_on `l` >> rw [loc_ok_def, pool_def] >> fs []
QED

(* A write to a scratch register, the flags or rip leaves every place's value. *)
Theorem loc_val_scratch:
  loc_ok l /\ (r = RAX \/ r = RCX \/ r = RDX) ==>
  loc_val (ms with <| EFLAGS := fl ; REG := (r =+ v) ms.REG ; RIP := pc |>) l = loc_val ms l /\
  loc_val (ms with <| REG := (r =+ v) ms.REG ; RIP := pc |>) l = loc_val ms l /\
  loc_val (ms with <| EFLAGS := fl ; RIP := pc |>) l = loc_val ms l
Proof
  Cases_on `l` >> rw [loc_val_def, loc_ok_def, slot_def, pool_def, combinTheory.APPLY_UPDATE_THM] >> fs []
QED

Theorem regs_scratch[local]:
  vloc_ok vloc /\ x64_regs vloc s ms /\ (r = RAX \/ r = RCX \/ r = RDX) ==>
  x64_regs vloc s (ms with <| EFLAGS := fl ; REG := (r =+ v) ms.REG ; RIP := pc |>) /\
  x64_regs vloc s (ms with <| REG := (r =+ v) ms.REG ; RIP := pc |>) /\
  x64_regs vloc s (ms with <| EFLAGS := fl ; RIP := pc |>)
Proof
  rw [x64_regs_def, vloc_ok_def] >> metis_tac [loc_val_scratch]
QED

(* The write of a VM register's place. *)
Theorem regs_set:
  vloc_ok vloc /\ a < 16 /\ x64_regs vloc s ms ==>
  x64_regs vloc (set_r s a v) (loc_set ms (vloc a) v with RIP := pc)
Proof
  rw [x64_regs_def, vloc_ok_def, set_r_def, set_reg_def, combinTheory.APPLY_UPDATE_THM] >>
  Cases_on `j = a` >> fs []
  >- (Cases_on `vloc a` >> simp [loc_val_def, loc_set_def, slot_def, combinTheory.APPLY_UPDATE_THM, read_write_same]) >>
  `vloc j <> vloc a` by metis_tac [] >>
  `loc_ok (vloc j) /\ loc_ok (vloc a)` by metis_tac [] >>
  first_x_assum (qspec_then `j` (SUBST1_TAC o SYM o UNDISCH)) >> simp [] >>
  Cases_on `vloc a` >> Cases_on `vloc j` >> fs [loc_val_def, loc_set_def, slot_def, combinTheory.APPLY_UPDATE_THM, loc_ok_def] >>
  TRY (fs [pool_def] >> rw [] >> fs [] >> NO_TAC) >>
  irule read_write_slot >> simp []
QED

Theorem keeps_set[local]:
  vloc_ok vloc /\ a < 16 ==> x64_ok ms ==> x64_keeps vloc ms (loc_set ms (vloc a) v with RIP := pc)
Proof
  rw [x64_keeps_def, vloc_ok_def] >> `loc_ok (vloc a)` by metis_tac [] >>
  Cases_on `vloc a` >> fs [loc_set_def, loc_ok_def, x64_ok_def, combinTheory.APPLY_UPDATE_THM, in_slots_def, slot_def]
  >- (rw [] >> fs [pool_def] >> metis_tac [])
  >- (rw [] >> fs [pool_def])
  >> irule write_slot_out >> simp []
QED

(* ---- Runs that change only the scratch registers ---- *)

(* ms' differs from ms in rax, rcx, rdx, the flags and rip at most. *)
Definition sdiff_def:
  sdiff ms ms' <=>
    x64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.MXCSR = ms.MXCSR /\ ms'.XMM_REG = ms.XMM_REG /\
    (!r. r <> RAX /\ r <> RCX /\ r <> RDX ==> ms'.REG r = ms.REG r)
End

Theorem sdiff_refl[local]:
  x64_ok ms ==> sdiff ms ms
Proof
  rw [sdiff_def]
QED

Theorem sdiff_trans[local]:
  sdiff ms ms1 /\ sdiff ms1 ms2 ==> sdiff ms ms2
Proof
  rw [sdiff_def]
QED

Theorem sdiff_upd[local]:
  x64_ok ms /\ (r = RAX \/ r = RCX \/ r = RDX) ==>
  sdiff ms (ms with <| EFLAGS := fl ; REG := (r =+ v) ms.REG ; RIP := pc |>) /\
  sdiff ms (ms with <| REG := (r =+ v) ms.REG ; RIP := pc |>) /\
  sdiff ms (ms with <| EFLAGS := fl ; RIP := pc |>) /\
  sdiff ms (ms with <| EFLAGS := fl ; REG := (RDX =+ v) ((RAX =+ v') ms.REG) ; RIP := pc |>)
Proof
  rw [sdiff_def, x64_ok_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem loc_val_sdiff:
  loc_ok l /\ sdiff ms ms' ==> loc_val ms' l = loc_val ms l
Proof
  Cases_on `l` >> rw [sdiff_def, loc_val_def, loc_ok_def, slot_def, pool_def] >> fs []
QED

Theorem sdiff_regs[local]:
  vloc_ok vloc /\ x64_regs vloc s ms /\ sdiff ms ms' ==> x64_regs vloc s ms'
Proof
  rw [x64_regs_def, vloc_ok_def] >> metis_tac [loc_val_sdiff]
QED

Theorem sdiff_keeps[local]:
  sdiff ms ms' ==> x64_keeps vloc ms ms'
Proof
  rw [sdiff_def, x64_keeps_def]
QED

Theorem keeps_trans[local]:
  x64_keeps vloc ms ms1 /\ x64_keeps vloc ms1 ms2 ==> x64_keeps vloc ms ms2
Proof
  rw [x64_keeps_def, in_slots_def] >> metis_tac []
QED

Theorem nrc_one[local]:
  NextStateX64 ms = SOME ms1 /\ NRC x64_next n ms1 ms2 ==> NRC x64_next (SUC n) ms ms2
Proof
  rw [arithmeticTheory.NRC] >> metis_tac [x64_next_def]
QED

Theorem ld_next[local]:
  loc_ok l /\ (t = RAX \/ t = RCX) /\ x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (ld t l)) ==>
  NextStateX64 ms = SOME (ms with <| REG := (t =+ loc_val ms l) ms.REG ; RIP := ms.RIP + n2w (LENGTH (encode (ld t l))) |>)
Proof
  rw [ld_def] >> irule step_load >> simp []
QED

Theorem st_next[local]:
  loc_ok l /\ (t = RAX \/ t = RDX) /\ x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode (st l t)) ==>
  NextStateX64 ms = SOME (loc_set ms l (ms.REG t) with RIP := ms.RIP + n2w (LENGTH (encode (st l t))))
Proof
  rw [st_def] >> irule step_store >> simp []
QED

(* The last instruction of an operation's code: it writes the result to a's place. *)
Theorem set_last[local]:
  vloc_ok vloc /\ a < 16 /\ x64_regs vloc s ms /\ x64_ok ms /\
  NextStateX64 ms = SOME (loc_set ms (vloc a) v with RIP := pc) ==>
  ?ms'. NRC x64_next 1 ms ms' /\ ms'.RIP = pc /\ x64_keeps vloc ms ms' /\ x64_regs vloc (set_r s a v) ms'
Proof
  strip_tac >> qexists_tac `loc_set ms (vloc a) v with RIP := pc` >> rpt conj_tac
  >- simp [arithmeticTheory.NRC_1, x64_next_def]
  >- simp []
  >- (irule keeps_set >> simp [])
  >> irule regs_set >> simp []
QED

(* The code mid, from any state, ends after itself with t holding g of the state it started from, having changed only the scratch
   registers. *)
Definition run_to_def:
  run_to mid t g <=>
    !ms. x64_ok ms /\ code_at ms.MEM ms.RIP mid ==>
         ?ms'. NRC x64_next (LENGTH mid) ms ms' /\ ms'.RIP = ms.RIP + n2w (code_len mid) /\ sdiff ms ms' /\ ms'.REG t = g ms
End

Theorem run_to_nil[local]:
  run_to [] t (\ms. ms.REG t)
Proof
  rw [run_to_def, code_len_def] >> qexists_tac `ms` >> simp [sdiff_refl]
QED

(* One instruction. *)
Theorem run_to_one[local]:
  (!ms. x64_ok ms /\ bytes_at ms.MEM ms.RIP (encode i) ==>
        ?ms'. NextStateX64 ms = SOME ms' /\ ms'.RIP = ms.RIP + n2w (LENGTH (encode i)) /\ sdiff ms ms' /\ ms'.REG t = g ms) ==>
  run_to [i] t g
Proof
  rw [run_to_def, code_at_def, code_len_def] >> first_x_assum drule_all >> strip_tac >>
  qexists_tac `ms'` >> simp [arithmeticTheory.NRC_1, x64_next_def]
QED

Theorem code_at_append:
  !xs a. code_at m a (xs ++ ys) <=> code_at m a xs /\ code_at m (a + n2w (code_len xs)) ys
Proof
  Induct >> rw [code_at_def, code_len_def] >>
  simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, AC CONJ_ASSOC CONJ_COMM]
QED

Theorem code_len_append:
  !xs. code_len (xs ++ ys) = code_len xs + code_len ys
Proof
  Induct >> rw [code_len_def]
QED

(* mov rax, b; then mid, which leaves its result in t; then mov a, t. *)
Theorem op_correct:
  vloc_ok vloc /\ a < 16 /\ b < 16 /\ x64_regs vloc s ms /\ x64_ok ms /\ run_to mid t g /\ (t = RAX \/ t = RDX) /\
  code_at ms.MEM ms.RIP (ld RAX (vloc b) :: mid ++ [st (vloc a) t]) ==>
  ?ms'. NRC x64_next (LENGTH mid + 2) ms ms' /\
        ms'.RIP = ms.RIP + n2w (code_len (ld RAX (vloc b) :: mid ++ [st (vloc a) t])) /\ x64_keeps vloc ms ms' /\
        x64_regs vloc
          (set_r s a (g (ms with <| REG := (RAX =+ s.regs b) ms.REG ;
                                    RIP := ms.RIP + n2w (LENGTH (encode (ld RAX (vloc b)))) |>))) ms'
Proof
  rw [code_at_def, code_at_append, code_len_def, code_len_append] >>
  `loc_ok (vloc a) /\ loc_ok (vloc b)` by fs [vloc_ok_def] >>
  `loc_val ms (vloc b) = s.regs b` by fs [x64_regs_def] >>
  qabbrev_tac `ms1 = ms with <| REG := (RAX =+ s.regs b) ms.REG ; RIP := ms.RIP + n2w (LENGTH (encode (ld RAX (vloc b)))) |>` >>
  `NextStateX64 ms = SOME ms1` by (unabbrev_all_tac >> metis_tac [ld_next]) >>
  `sdiff ms ms1 /\ ms1.MEM = ms.MEM /\ ms1.RIP = ms.RIP + n2w (LENGTH (encode (ld RAX (vloc b))))`
    by (unabbrev_all_tac >> simp [sdiff_upd]) >>
  `x64_ok ms1 /\ x64_regs vloc s ms1` by metis_tac [sdiff_def, sdiff_regs] >>
  fs [run_to_def] >> first_x_assum (qspec_then `ms1` mp_tac) >> impl_tac >- fs [] >> strip_tac >>
  rename1 `NRC x64_next (LENGTH mid) ms1 ms2` >>
  `x64_ok ms2 /\ x64_regs vloc s ms2 /\ ms2.MEM = ms.MEM` by metis_tac [sdiff_def, sdiff_regs] >>
  `NextStateX64 ms2 = SOME (loc_set ms2 (vloc a) (g ms1) with RIP := ms2.RIP + n2w (LENGTH (encode (st (vloc a) t))))`
    by (qpat_x_assum `ms2.REG t = _` (SUBST1_TAC o SYM) >> irule st_next >>
        fs [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]) >>
  drule_at (Pos last) set_last >> disch_then (qspecl_then [`vloc`, `s`] mp_tac) >> simp [] >> strip_tac >>
  qexists_tac `ms'` >> rpt conj_tac
  >- (`LENGTH mid + 2 = SUC (LENGTH mid + 1)` by simp [] >> pop_assum SUBST1_TAC >> irule nrc_one >>
      qexists_tac `ms1` >> simp [] >> irule arithmeticTheory.NRC_ADD_I >> metis_tac [])
  >- simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]
  >> metis_tac [keeps_trans, sdiff_keeps]
QED

(* ---- The middles of the operations ---- *)

(* One step to a state that changes only scratch registers, given by the step lemma's equation in the assumptions. *)
val one_run_tac =
  rpt strip_tac >> irule run_to_one >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  qpat_x_assum `NextStateX64 _ = SOME _` (fn th => exists_tac (rand (rhs (concl th))) >> assume_tac th) >>
  simp [sdiff_upd, combinTheory.APPLY_UPDATE_THM, enc_lens];

Theorem run_binop[local]:
  MEM op [Zadd; Zsub; Zand; Zor; Zxor] /\ loc_ok l ==>
  run_to [Zbinop (op, Z64, Zr_rm (RAX, loc_rm l))] RAX (\ms. binop_val op (ms.REG RAX) (loc_val ms l))
Proof
  strip_tac >> irule run_to_one >> rpt strip_tac >> drule_all step_binop >> strip_tac >>
  qpat_x_assum `NextStateX64 _ = SOME _` (fn th => exists_tac (rand (rhs (concl th))) >> assume_tac th) >>
  simp [sdiff_upd, combinTheory.APPLY_UPDATE_THM]
QED

Theorem run_imul[local]:
  loc_ok l ==> run_to [Zimul2 (Z64, RAX, loc_rm l)] RAX (\ms. ms.REG RAX * loc_val ms l)
Proof
  strip_tac >> irule run_to_one >> rpt strip_tac >> drule_all step_imul >> strip_tac >>
  qpat_x_assum `NextStateX64 _ = SOME _` (fn th => exists_tac (rand (rhs (concl th))) >> assume_tac th) >>
  simp [sdiff_upd, combinTheory.APPLY_UPDATE_THM]
QED

Theorem run_mul[local]:
  loc_ok l ==> run_to [Zmul (Z64, loc_rm l)] RDX (\ms. n2w ((w2n (ms.REG RAX) * w2n (loc_val ms l)) DIV 2 ** 64))
Proof
  strip_tac >> irule run_to_one >> rpt strip_tac >> drule_all step_mul >> strip_tac >>
  qpat_x_assum `NextStateX64 _ = SOME _` (fn th => exists_tac (rand (rhs (concl th))) >> assume_tac th) >>
  simp [sdiff_upd, combinTheory.APPLY_UPDATE_THM]
QED

Theorem run_shift[local]:
  MEM op [Zshl; Zshr; Zsar] /\ loc_ok l ==>
  run_to [ld RCX l; Zbinop (op, Z64, Zrm_r (Zr RAX, RCX))] RAX (\ms. shift_val op (ms.REG RAX) (w2n (loc_val ms l) MOD 64))
Proof
  rw [run_to_def, code_at_def, code_len_def] >>
  qabbrev_tac `ms1 = ms with <| REG := (RCX =+ loc_val ms l) ms.REG ; RIP := ms.RIP + n2w (LENGTH (encode (ld RCX l))) |>` >>
  `NextStateX64 ms = SOME ms1` by (unabbrev_all_tac >> irule ld_next >> simp []) >>
  `x64_ok ms1 /\ ms1.MEM = ms.MEM /\ ms1.RIP = ms.RIP + n2w (LENGTH (encode (ld RCX l))) /\ ms1.REG RCX = loc_val ms l /\
   ms1.REG RAX = ms.REG RAX /\ sdiff ms ms1`
    by (unabbrev_all_tac >> simp [sdiff_upd, x64_ok_def, combinTheory.APPLY_UPDATE_THM]) >>
  `bytes_at ms1.MEM ms1.RIP (encode (Zbinop (op, Z64, Zrm_r (Zr RAX, RCX))))` by fs [] >>
  `?fl. NextStateX64 ms1 = SOME (ms1 with <| EFLAGS := fl ;
          REG := (RAX =+ shift_val op (ms1.REG RAX) (w2n (ms1.REG RCX) MOD 64)) ms1.REG ; RIP := ms1.RIP + 3w |>)`
    by (irule step_shift >> simp []) >>
  qexists_tac `ms1 with <| EFLAGS := fl ; REG := (RAX =+ shift_val op (ms1.REG RAX) (w2n (ms1.REG RCX) MOD 64)) ms1.REG ;
                           RIP := ms1.RIP + 3w |>` >>
  rpt conj_tac
  >- (rewrite_tac [arithmeticTheory.TWO] >> irule nrc_one >> qexists_tac `ms1` >> simp [arithmeticTheory.NRC_1, x64_next_def])
  >- simp [enc_lens, GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]
  >- metis_tac [sdiff_trans, sdiff_upd]
  >> simp [combinTheory.APPLY_UPDATE_THM]
QED

(* The value set and movzx leave for each compare. *)
Definition cmp_val_def:
  cmp_val Z_B (x : word64) y = (if x <+ y then 1w else 0w : word64) /\
  cmp_val Z_E x y = (if x = y then 1w else 0w) /\
  cmp_val Z_L x y = (if x < y then 1w else 0w) /\
  cmp_val _ x y = 0w
End

Definition cmp_mid_def:
  cmp_mid cnd l = [Zbinop (Zcmp, Z64, Zr_rm (RAX, loc_rm l)); Zset (cnd, F, Zr RAX); Zmovzx (Z8 F, Zr_rm (RAX, Zr RAX), Z32)]
End

Theorem set_zx[local]:
  !b x : word64. (v2w [b] || (0xFFFFFFFFFFFFFF00w && x)) && 255w = if b then 1w else 0w
Proof
  Cases >> simp [] >> CONV_TAC (DEPTH_CONV bitstringLib.v2w_n2w_CONV) >> BBLAST_TAC
QED

Theorem cmp_conds[local]:
  !x y : word64. ((x - y = 0w) <=> x = y) /\
    (((x - y) ' 63 <=/=> (word_bit 63 x <=/=> word_bit 63 y) /\ (word_bit 63 (x - y) <=/=> word_bit 63 x)) <=> x < y)
Proof
  rpt gen_tac >> simp [wordsTheory.word_bit_def] >> BBLAST_TAC
QED

Theorem run_cmp[local]:
  MEM cnd [Z_B; Z_E; Z_L] /\ loc_ok l ==> run_to (cmp_mid cnd l) RAX (\ms. cmp_val cnd (ms.REG RAX) (loc_val ms l))
Proof
  rw [run_to_def, cmp_mid_def, code_at_def, code_len_def] >>
  qabbrev_tac `x = ms.REG RAX` >> qabbrev_tac `y = loc_val ms l` >>
  qabbrev_tac `ms1 = ms with <| EFLAGS := cmp_flags ms.EFLAGS x y ;
                                RIP := ms.RIP + n2w (LENGTH (encode (Zbinop (Zcmp, Z64, Zr_rm (RAX, loc_rm l))))) |>` >>
  `NextStateX64 ms = SOME ms1` by (unabbrev_all_tac >> irule step_cmp >> simp []) >>
  `x64_ok ms1 /\ ms1.MEM = ms.MEM /\ ms1.REG = ms.REG /\ sdiff ms ms1 /\
   ms1.RIP = ms.RIP + n2w (LENGTH (encode (Zbinop (Zcmp, Z64, Zr_rm (RAX, loc_rm l))))) /\
   ms1.EFLAGS Z_CF = SOME (x <+ y) /\ ms1.EFLAGS Z_ZF = SOME (x - y = 0w) /\ ms1.EFLAGS Z_SF = SOME ((x - y) ' 63) /\
   ms1.EFLAGS Z_OF = SOME ((word_bit 63 x <=/=> word_bit 63 y) /\ (word_bit 63 (x - y) <=/=> word_bit 63 x))`
    by (unabbrev_all_tac >> simp [sdiff_upd, x64_ok_def, cmp_flags_def, combinTheory.APPLY_UPDATE_THM]) >>
  `?b. NextStateX64 ms1 = SOME (ms1 with <| REG := (RAX =+ (v2w [b] || (0xFFFFFFFFFFFFFF00w && ms1.REG RAX))) ms1.REG ;
                                           RIP := ms1.RIP + 3w |>) /\ (b <=> cmp_val cnd x y = 1w)`
    by (qpat_x_assum `MEM _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >> gvs [] >> FIRST [
          qexists_tac `x <+ y` >> conj_tac >- (irule step_setb >> fs []) >> rw [cmp_val_def] >> NO_TAC,
          qexists_tac `x - y = 0w` >> conj_tac >- (irule step_sete >> fs []) >> rw [cmp_val_def, cmp_conds] >> NO_TAC,
          qexists_tac `(x - y) ' 63 <=/=> (word_bit 63 x <=/=> word_bit 63 y) /\ (word_bit 63 (x - y) <=/=> word_bit 63 x)` >>
          conj_tac >- (irule step_setl >> fs []) >> rw [cmp_val_def, cmp_conds] >> NO_TAC]) >>
  qabbrev_tac `ms2 = ms1 with <| REG := (RAX =+ (v2w [b] || (0xFFFFFFFFFFFFFF00w && ms1.REG RAX))) ms1.REG ;
                                 RIP := ms1.RIP + 3w |>` >>
  `x64_ok ms2 /\ ms2.MEM = ms.MEM /\ sdiff ms1 ms2 /\ ms2.RIP = ms1.RIP + 3w`
    by (unabbrev_all_tac >> simp [sdiff_upd, x64_ok_def]) >>
  qabbrev_tac `ms3 = ms2 with <| REG := (RAX =+ (ms2.REG RAX && 255w)) ms2.REG ; RIP := ms2.RIP + 3w |>` >>
  `NextStateX64 ms2 = SOME ms3`
    by (unabbrev_all_tac >> irule step_movzx8 >> fs [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]) >>
  qexists_tac `ms3` >> rpt conj_tac
  >- (`3 = SUC (SUC (SUC 0))` by simp [] >> pop_assum SUBST1_TAC >>
      asm_simp_tac (srw_ss()) [arithmeticTheory.NRC, x64_next_def])
  >- (unabbrev_all_tac >> simp [enc_lens, GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w])
  >- (`sdiff ms2 ms3` by (unabbrev_all_tac >> simp [sdiff_upd]) >> metis_tac [sdiff_trans])
  >> unabbrev_all_tac >> simp [combinTheory.APPLY_UPDATE_THM, set_zx] >>
     qpat_x_assum `MEM _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) []) >> gvs [cmp_val_def] >> rw []
QED
