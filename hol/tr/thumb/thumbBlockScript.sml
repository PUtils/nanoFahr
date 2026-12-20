(* Backend T, NTL to Thumb (docs/design/translator-thumb.md): a block of code for each pc, and what it does.

   The block at pc i charges the fuel, runs the instruction's operations, and jumps to the block of each target. Every test that
   fails (the fuel, a bounds check, jr's target) branches over the rest to a hand-over: the pc in r0 and a jump to the shared exit,
   with the VM's state as it was. A pc whose instruction the backend does not run itself is a block that only hands over. *)
Theory thumbBlock
Ancestors
  machine ntl thumbStep thumbLower thumbMul thumbArith thumbAlu thumbData thumbJump thumbExit
Libs
  wordsLib blastLib thumbLowerLib

(* ---- What the code writes ---- *)

(* No instruction of the list writes r8 to r11. *)
Definition no_hi_def:
  no_hi is <=> EVERY (\i. !k m. i <> TMovToHi k m) is
End

Theorem no_hi_trun:
  !is ts. no_hi is ==> (trun is ts).h = ts.h
Proof
  Induct >> rw [no_hi_def, trun_def] >> fs [GSYM no_hi_def] >>
  Cases_on `h` >> fs [tsem_def, tset_def, tadd_def, tcmp_def, tshift_def, LET_THM]
QED

Theorem no_hi_append:
  no_hi (xs ++ ys) <=> no_hi xs /\ no_hi ys
Proof
  rw [no_hi_def]
QED

Theorem tcode_no_hi:
  (alu_tcode f a b c = SOME is ==> no_hi is) /\ no_hi (mov_tcode a b) /\ no_hi (ext_tcode e a b) /\ no_hi (li_tcode a imm) /\
  no_hi (load_tcode wd a b imm) /\ no_hi (store_tcode wd a b imm) /\ no_hi (check_ops b imm n)
Proof
  rpt conj_tac >> TRY (Cases_on `f` >> simp_tac (srw_ss()) [alu_tcode_def] >> strip_tac >> BasicProvers.VAR_EQ_TAC) >>
  TRY (Cases_on `e`) >> TRY (Cases_on `wd`) >>
  simp_tac (srw_ss()) [no_hi_def, bin_def, ld2_def, st2_def, ltu_ops_def, shl_ops_def, shr_ops_def, sra_ops_def, mul_ops_def,
    umull_ops_def, mulhu_ops_def, cadd_ops_def, csub_ops_def, cmul_fix_ops_def, mulc_ops_def, cmul_end_ops_def, cmul_ops_def,
    mov_tcode_def, ext_tcode_def, li_tcode_def, li_ops_def, load_tcode_def, store_tcode_def, ea_ops_def, ldb_ops_def,
    stb_ops_def, lw_ops_def, sw_ops_def, check_ops_def] >>
  rw []
QED

Theorem sel_no_hi:
  no_hi (sel_tcode a b c d)
Proof
  simp_tac (srw_ss()) [no_hi_def, sel_tcode_def, ld2_def, st2_def]
QED

(* ---- Code that stays in place ---- *)

Theorem code_at_keep:
  !is a. (!y. y < 2 * LENGTH is ==> m' (a + n2w y) = m (a + n2w y)) ==> (code_at m' a is <=> code_at m a is)
Proof
  Induct >> rw [code_at_def, half_at_def] >>
  `m' a = m a /\ m' (a + 1w) = m (a + 1w)` by (rpt conj_tac >>
     TRY (first_x_assum (qspec_then `0` mp_tac) >> simp [] >> NO_TAC) >> first_x_assum (qspec_then `1` mp_tac) >> simp []) >>
  `!y. y < 2 * LENGTH is ==> m' (a + 2w + n2w y) = m (a + 2w + n2w y)`
    by (rpt strip_tac >> first_x_assum (qspec_then `y + 2` mp_tac) >> simp [GSYM wordsTheory.word_add_n2w] >>
        metis_tac [wordsTheory.WORD_ADD_ASSOC, wordsTheory.WORD_ADD_COMM]) >>
  res_tac >> asm_rewrite_tac []
QED

(* ---- The VM's state in the abstract state ---- *)

(* The registers at r7, the memory at r8, the fuel in r9:r6. *)
Definition trel_def:
  trel p (s : state) ts <=>
    thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ mem_ok p s ts /\ s.fuel < 2 ** 64 /\ ((ts.h 1w @@ ts.r 6w) : word64) = n2w s.fuel
End

(* Only the register file changes; r8 to r11 are as they were. *)
Theorem mem_ok_regs:
  mem_ok p s ts /\ ts'.h = ts.h /\ ts'.r 7w = ts.r 7w /\
  (!y. ts'.mem y <> ts.mem y ==> ?k. k < 128 /\ y = ts.r 7w + n2w k) /\ s'.mem = s.mem ==>
  mem_ok p s' ts'
Proof
  rewrite_tac [mem_ok_def] >> strip_tac >> asm_rewrite_tac [] >> rpt strip_tac >>
  Cases_on `ts'.mem (ts.h 0w + n2w k) = ts.mem (ts.h 0w + n2w k)` >> metis_tac []
QED

(* ---- Exits by position: halfwords from the code's base ---- *)

Definition far_to_def:
  far_to (h : num) (t : num) = far_ops (n2w (2 * t) - n2w (2 * h + 18))
End

Definition hand_to_def:
  hand_to (h : num) i (x : num) = hand_ops i (n2w (2 * x) - n2w (2 * h + 2 * LENGTH (li_ops 0w (n2w i : word32)) + 18))
End

Definition charge_to_def:
  charge_to (h : num) i (x : num) =
    charge_ops 1w i (n2w (2 * x) - n2w (2 * h + 12 + 2 * LENGTH (li_ops 0w (n2w i : word32)) + 18))
End

Theorem even_and:
  aligned 1 (base : word32) ==> (base + n2w (2 * t)) && ~1w = base + n2w (2 * t)
Proof
  rewrite_tac [alignmentTheory.aligned_extract, GSYM wordsTheory.word_mul_n2w] >> BBLAST_TAC
QED

Theorem sub_back[local]:
  (!x y (a:num) b. (x + n2w a + n2w b + (y - n2w (a + b)) : word32) = x + y) /\
  (!x y (a:num) b c. (x + n2w a + n2w b + n2w c + (y - n2w (a + b + c)) : word32) = x + y) /\
  (!x y (a:num) b c d. (x + n2w a + n2w b + n2w c + n2w d + (y - n2w (a + b + c + d)) : word32) = x + y)
Proof
  rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.word_sub_def, wordsTheory.WORD_NEG_ADD] >>
  rpt strip_tac >> qspec_tac (`n2w a : word32`, `u`) >> qspec_tac (`n2w b : word32`, `v`) >>
  TRY (qspec_tac (`n2w c : word32`, `w`)) >> TRY (qspec_tac (`n2w d : word32`, `z`)) >> rpt gen_tac >>
  metis_tac [wordsTheory.WORD_ADD_ASSOC, wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_RINV, wordsTheory.WORD_ADD_0]
QED

Theorem far_to_block:
  code_at ts.mem ts.pc (far_to h t) /\ ts.pc = base + n2w (2 * h) /\ aligned 1 base ==>
  truns (far_to h t) ts /\ (trun (far_to h t) ts).pc = base + n2w (2 * t) /\
  (trun (far_to h t) ts).r 6w = ts.r 6w /\ (trun (far_to h t) ts).r 7w = ts.r 7w /\ (trun (far_to h t) ts).r 0w = ts.r 0w /\
  (trun (far_to h t) ts).h = ts.h /\ (trun (far_to h t) ts).r12 = ts.r12 /\ (trun (far_to h t) ts).mem = ts.mem
Proof
  rewrite_tac [far_to_def] >> strip_tac >> drule far_block >> strip_tac >>
  drule even_and >> strip_tac >> asm_rewrite_tac [sub_back, combinTheory.APPLY_UPDATE_THM] >> simp_tac (srw_ss()) []
QED

Theorem hand_to_block:
  code_at ts.mem ts.pc (hand_to h i x) /\ ts.pc = base + n2w (2 * h) /\ aligned 1 base ==>
  truns (hand_to h i x) ts /\ (trun (hand_to h i x) ts).pc = base + n2w (2 * x) /\ (trun (hand_to h i x) ts).r 0w = n2w i /\
  (trun (hand_to h i x) ts).r 6w = ts.r 6w /\ (trun (hand_to h i x) ts).r 7w = ts.r 7w /\
  (trun (hand_to h i x) ts).h = ts.h /\ (trun (hand_to h i x) ts).r12 = ts.r12 /\ (trun (hand_to h i x) ts).mem = ts.mem
Proof
  rewrite_tac [hand_to_def] >> strip_tac >> drule hand_block >> strip_tac >> asm_rewrite_tac [] >>
  `base + n2w (2 * h) + n2w (2 * LENGTH (li_ops 0w (n2w i : word32))) + 18w +
   (n2w (2 * x) - n2w (2 * h + 2 * LENGTH (li_ops 0w (n2w i : word32)) + 18)) = base + n2w (2 * x)`
    by rewrite_tac [sub_back] >>
  asm_rewrite_tac [] >> irule even_and >> asm_rewrite_tac []
QED

Theorem charge_to_block:
  code_at ts.mem ts.pc (charge_to h i x) /\ ts.pc = base + n2w (2 * h) /\ aligned 1 base ==>
  ?ts'. treach ts ts' /\ ts'.r 7w = ts.r 7w /\ ts'.mem = ts.mem /\ ts'.r12 = ts.r12 /\
        ts'.h 0w = ts.h 0w /\ ts'.h 2w = ts.h 2w /\ ts'.h 3w = ts.h 3w /\
        if 1w <=+ ((ts.h 1w @@ ts.r 6w) : word64) then
          ts'.pc = base + n2w (2 * (h + LENGTH (charge_to h i x))) /\
          ((ts'.h 1w @@ ts'.r 6w) : word64) = (ts.h 1w @@ ts.r 6w) - 1w
        else
          ts'.pc = base + n2w (2 * x) /\ ts'.r 0w = n2w i /\ ts'.h 1w = ts.h 1w /\ ts'.r 6w = ts.r 6w
Proof
  rewrite_tac [charge_to_def] >> strip_tac >> drule charge_block >> strip_tac >>
  qexists_tac `ts'` >> asm_rewrite_tac [] >>
  `w2w (1w : word8) = 1w : word64` by EVAL_TAC >> pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  drule even_and >> strip_tac >>
  qpat_x_assum `if _ then _ else _` mp_tac >> IF_CASES_TAC >> strip_tac >>
  asm_rewrite_tac [sub_back] >>
  rewrite_tac [GSYM wordsTheory.word_add_n2w, arithmeticTheory.LEFT_ADD_DISTRIB, wordsTheory.WORD_ADD_ASSOC]
QED

(* The fuel test's own hand-over: six instructions in, and the same jump to the exit as a hand-over block there. *)
Theorem charge_split:
  ?pre. charge_to h i x = pre ++ hand_to (h + 6) i x ++ [TMovToHi 1w 4w] /\ LENGTH pre = 6
Proof
  rw [charge_to_def, charge_ops_def, hand_to_def, arithmeticTheory.LEFT_ADD_DISTRIB] >>
  qexists_tac `[TSubsI 6w 1w; TBcc T (n2w (LENGTH (hand_ops i (n2w (2 * x) -
    n2w (2 * h + 12 + 2 * LENGTH (li_ops 0w (n2w i : word32)) + 18))) + 4)); TMovFromHi 4w 1w; TSubsI 4w 1w;
    TBcc T (n2w (LENGTH (hand_ops i (n2w (2 * x) - n2w (2 * h + 12 + 2 * LENGTH (li_ops 0w (n2w i : word32)) + 18)))));
    TAddsI 6w 1w]` >> simp []
QED

(* ---- One step of the VM ---- *)

Theorem run_one:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac [arithmeticTheory.ONE, run_def] >> Cases_on `step fo host p s w` >> asm_rewrite_tac [] >>
  simp_tac (srw_ss()) [run_def, LET_THM]
QED

Theorem step_one:
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\ 1 <= s.fuel ==>
  run fo host 1 p s w = exec fo host p (s with fuel := s.fuel - 1) w ins
Proof
  rewrite_tac [run_one] >> strip_tac >> `s.fuel <> 0` by decide_tac >>
  asm_simp_tac (srw_ss()) [step_def, step_cost_def, cost_def, opcode_cost_def, LET_THM]
QED

Theorem run_zero:
  run fo host 0 p s w = (s, w)
Proof
  rw [run_def]
QED

Theorem trel_with:
  (trel p (s with pc := k) ts <=> trel p s ts) /\ (trel p (s with stat := st) ts <=> trel p s ts) /\
  (trel p (s with <| regs := r ; mem := m ; pc := k ; stat := st |>) ts <=> trel p (s with <| regs := r ; mem := m |>) ts)
Proof
  rw [trel_def, thumb_regs_def, mem_ok_def]
QED

Theorem fuel_le[local]:
  f < 2 ** 64 ==> ((1w : word64) <=+ n2w f <=> 1 <= f) /\ (1 <= f ==> (n2w f : word64) - 1w = n2w (f - 1))
Proof
  strip_tac >> full_simp_tac (srw_ss()) [wordsTheory.word_ls_n2w] >> strip_tac >>
  asm_simp_tac (srw_ss()) [wordsTheory.n2w_sub]
QED

(* ---- Where a block ends ---- *)

Definition tarrive_def:
  tarrive p base loc s ts <=> trel p s ts /\ s.stat = Running /\ s.pc < p.code_len /\ ts.pc = base + n2w (2 * loc s.pc)
End

(* At the exit with the pc in r0, the VM's state as it was. *)
Definition thand_def:
  thand p base x s ts <=> trel p s ts /\ s.stat = Running /\ s.pc < p.code_len /\ ts.pc = base + n2w (2 * x) /\ ts.r 0w = n2w s.pc
End

(* What the code writes: the register file and the VM's memory. *)
Definition twrites_def:
  twrites p ts ts' <=>
    ts'.r 7w = ts.r 7w /\ ts'.h 0w = ts.h 0w /\
    !y. ts'.mem y <> ts.mem y ==> (?k. k < 128 /\ y = ts.r 7w + n2w k) \/ (?k. k < p.mem_size /\ y = ts.h 0w + n2w k)
End

Theorem twrites_refl:
  twrites p ts ts
Proof
  rw [twrites_def]
QED

Theorem twrites_trans:
  twrites p ts1 ts2 /\ twrites p ts2 ts3 ==> twrites p ts1 ts3
Proof
  rw [twrites_def] >> metis_tac []
QED

Definition tpost_def:
  tpost fo host p base loc x s (w : 'w) ts <=>
    ?j s' ts'. treach ts ts' /\ twrites p ts ts' /\ run fo host j p s w = (s', w) /\
               (0 < j /\ tarrive p base loc s' ts' \/ thand p base x s' ts')
End

(* The code and the 512 bytes after it have no byte of the register file or of the VM's memory. *)
Definition tsafe_def:
  tsafe p ts (a : word32) (len : num) <=>
    !j. j < len ==> (!k. k < 128 ==> ts.r 7w + n2w k <> a + n2w j) /\ (!k. k < p.mem_size ==> ts.h 0w + n2w k <> a + n2w j)
End

Theorem tsafe_apart:
  tsafe p ts a len /\ y + 512 <= len ==> apart (ts.r 7w) (a + n2w y) /\ mem_apart p (ts.h 0w) (a + n2w y)
Proof
  rw [tsafe_def, apart_def, mem_apart_def] >> rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  first_x_assum (qspec_then `y + y'` mp_tac) >> simp []
QED

Theorem tsafe_keep:
  tsafe p ts a len /\ twrites p ts ts' /\ 2 * LENGTH is <= len ==> (code_at ts'.mem a is <=> code_at ts.mem a is)
Proof
  rpt strip_tac >> irule code_at_keep >> rpt strip_tac >> CCONTR_TAC >>
  qpat_x_assum `twrites _ _ _` (strip_assume_tac o REWRITE_RULE [twrites_def]) >>
  qpat_x_assum `tsafe _ _ _ _` (qspec_then `y` mp_tac o REWRITE_RULE [tsafe_def]) >>
  impl_tac >- decide_tac >> strip_tac >>
  qpat_x_assum `!y. ts'.mem y <> _ ==> _` drule >> strip_tac >> metis_tac []
QED

(* ---- The fuel test against the VM ---- *)

Theorem trel_same[local]:
  trel p s ts /\ ts'.mem = ts.mem /\ ts'.r 7w = ts.r 7w /\ ts'.h 0w = ts.h 0w /\ ts'.h 2w = ts.h 2w /\
  ((ts'.h 1w @@ ts'.r 6w) : word64) = n2w f /\ f < 2 ** 64 ==>
  trel p (s with fuel := f) ts'
Proof
  rw [trel_def, thumb_regs_def, mem_ok_def] >> metis_tac []
QED

Theorem charge_rel:
  trel p s ts /\ ts.pc = base + n2w (2 * h) /\ aligned 1 base /\ code_at ts.mem ts.pc (charge_to h i x) ==>
  ?ts1. treach ts ts1 /\ twrites p ts ts1 /\ ts1.mem = ts.mem /\ ts1.r 7w = ts.r 7w /\ ts1.h 0w = ts.h 0w /\
        if 1 <= s.fuel then trel p (s with fuel := s.fuel - 1) ts1 /\ ts1.pc = base + n2w (2 * (h + LENGTH (charge_to h i x)))
        else trel p s ts1 /\ ts1.pc = base + n2w (2 * x) /\ ts1.r 0w = n2w i
Proof
  strip_tac >> drule_all charge_to_block >> strip_tac >> qexists_tac `ts'` >> asm_rewrite_tac [] >>
  `twrites p ts ts'` by fs [twrites_def] >> asm_rewrite_tac [] >>
  `s.fuel < 2 ** 64 /\ ((ts.h 1w @@ ts.r 6w) : word64) = n2w s.fuel` by fs [trel_def] >>
  drule fuel_le >> strip_tac >> qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac [] >>
  IF_CASES_TAC >> strip_tac >> asm_rewrite_tac [] >>
  qpat_x_assum `trel _ _ _` mp_tac >> rewrite_tac [trel_def, thumb_regs_def, mem_ok_def] >>
  simp_tac (srw_ss()) [] >> strip_tac >> asm_rewrite_tac [] >> fs []
QED

(* ---- A block that charges, runs a body and jumps ---- *)

(* What the code of a body does: the VM's state s' from s, writing only the register file and the VM's memory. *)
Definition body_ok_def:
  body_ok p s s' body <=>
    s'.fuel = s.fuel /\
    !ts. thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ mem_ok p s ts /\ code_at ts.mem ts.pc body /\
         tsafe p ts ts.pc (2 * LENGTH body + 512) ==>
      truns body ts /\ thumb_regs s' (trun body ts) /\ mem_ok p s' (trun body ts) /\
      (trun body ts).pc = ts.pc + n2w (2 * LENGTH body) /\ (trun body ts).r 6w = ts.r 6w /\ (trun body ts).h = ts.h /\
      twrites p ts (trun body ts)
End

Theorem tsafe_sub:
  tsafe p ts a len /\ ts'.r 7w = ts.r 7w /\ ts'.h 0w = ts.h 0w /\ y <= len ==> tsafe p ts' (a + n2w y) (len - y)
Proof
  rw [tsafe_def] >> rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  first_x_assum (qspec_then `y + j` mp_tac) >> simp []
QED

Theorem body_op:
  no_hi body /\ (!ts. op_pre s ts body ==> op_post s a v ts body) ==> body_ok p s (set_r s a v) body
Proof
  rpt strip_tac >> rewrite_tac [body_ok_def] >> conj_tac >- simp [set_r_def] >>
  rpt gen_tac >> strip_tac >> `apart (ts.r 7w) ts.pc`
    by (drule tsafe_apart >> disch_then (qspec_then `0` mp_tac) >> simp_tac (srw_ss()) [] >> rpt strip_tac >> fs []) >>
  `op_post s a v ts body` by (first_x_assum irule >> asm_rewrite_tac [op_pre_def]) >>
  `(trun body ts).h = ts.h` by metis_tac [no_hi_trun] >>
  `mem_ok p (set_r s a v) (trun body ts)`
    by (irule mem_ok_regs >> qexists_tac `s` >> qexists_tac `ts` >> fs [set_r_def, op_post_def]) >>
  fs [op_post_def, twrites_def] >> metis_tac []
QED

Theorem body_nil:
  body_ok p s s []
Proof
  rw [body_ok_def, trun_def, truns_def, twrites_def]
QED

Theorem thumb_regs_fuel[local]:
  thumb_regs (s with fuel := f) ts = thumb_regs s ts
Proof
  rw [thumb_regs_def]
QED

Theorem mem_ok_fuel[local]:
  mem_ok p (s with fuel := f) ts = mem_ok p s ts
Proof
  rw [mem_ok_def]
QED

Theorem tsafe_mono:
  tsafe p ts a len /\ len' <= len ==> tsafe p ts a len'
Proof
  rw [tsafe_def]
QED

Definition simple_def:
  simple h i x body t = charge_to h i x ++ body ++ far_to (h + LENGTH (charge_to h i x) + LENGTH body) t
End

Theorem simple_correct:
  trel p s ts /\ ts.pc = base + n2w (2 * h) /\ aligned 1 base /\ code_at ts.mem ts.pc (simple h i x body t) /\
  tsafe p ts ts.pc (2 * LENGTH (simple h i x body t) + 512) /\ body_ok p s s' body ==>
  ?ts'. treach ts ts' /\ twrites p ts ts' /\
        if 1 <= s.fuel then trel p (s' with fuel := s.fuel - 1) ts' /\ ts'.pc = base + n2w (2 * t)
        else trel p s ts' /\ ts'.pc = base + n2w (2 * x) /\ ts'.r 0w = n2w i
Proof
  strip_tac >>
  `code_at ts.mem ts.pc (charge_to h i x) /\ code_at ts.mem (ts.pc + n2w (2 * LENGTH (charge_to h i x))) body /\
   code_at ts.mem (ts.pc + n2w (2 * LENGTH (charge_to h i x)) + n2w (2 * LENGTH body))
     (far_to (h + LENGTH (charge_to h i x) + LENGTH body) t)`
    by (qpat_x_assum `code_at _ _ (simple _ _ _ _ _)` mp_tac >>
        rewrite_tac [simple_def, code_at_append, listTheory.LENGTH_APPEND, arithmeticTheory.LEFT_ADD_DISTRIB,
          GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >> strip_tac >>
        rpt conj_tac >> first_assum ACCEPT_TAC) >>
  drule_all charge_rel >> strip_tac >>
  reverse (Cases_on `1 <= s.fuel`) >> qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac
  >- (qexists_tac `ts1` >> asm_rewrite_tac []) >>
  `ts1.pc = ts.pc + n2w (2 * LENGTH (charge_to h i x))`
    by asm_rewrite_tac [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  qpat_x_assum `ts1.pc = base + _` kall_tac >>
  `LENGTH (simple h i x body t) = LENGTH (charge_to h i x) + LENGTH body + 8`
    by simp [simple_def, far_to_def, li7_len] >>
  `mem_ok p s ts1 /\ thumb_regs s ts1 /\ aligned 2 (ts1.r 7w) /\ ((ts1.h 1w @@ ts1.r 6w) : word64) = n2w (s.fuel - 1) /\
   s.fuel < 2 ** 64`
    by (qpat_x_assum `trel _ (s with fuel := _) ts1` mp_tac >> qpat_x_assum `trel _ s ts` mp_tac >>
        rewrite_tac [trel_def, mem_ok_fuel, thumb_regs_fuel] >> simp_tac (srw_ss()) [] >> rpt strip_tac >> asm_rewrite_tac []) >>
  qpat_x_assum `body_ok _ _ _ _` (fn th => strip_assume_tac (REWRITE_RULE [body_ok_def] th)) >>
  first_x_assum (qspec_then `ts1` mp_tac) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >- metis_tac [] >>
      irule tsafe_mono >> qexists_tac `2 * LENGTH (simple h i x body t) + 512 - 2 * LENGTH (charge_to h i x)` >>
      conj_tac >- (asm_rewrite_tac [] >> decide_tac) >>
      qpat_x_assum `ts1.pc = ts.pc + _` SUBST1_TAC >> irule tsafe_sub >>
      conj_tac >- (asm_rewrite_tac [] >> decide_tac) >> qexists_tac `ts` >> asm_rewrite_tac []) >>
  strip_tac >> qabbrev_tac `ts2 = trun body ts1` >>
  `twrites p ts ts2` by (irule twrites_trans >> qexists_tac `ts1` >> asm_rewrite_tac []) >>
  `ts2.r 7w = ts.r 7w /\ ts2.h 0w = ts.h 0w` by fs [twrites_def] >>
  `2 * LENGTH (simple h i x body t) <= 2 * LENGTH (simple h i x body t) + 512` by decide_tac >>
  `code_at ts2.mem ts.pc (simple h i x body t)` by metis_tac [tsafe_keep] >>
  `code_at ts2.mem (ts.pc + n2w (2 * LENGTH (charge_to h i x)) + n2w (2 * LENGTH body))
     (far_to (h + LENGTH (charge_to h i x) + LENGTH body) t)`
    by (qpat_x_assum `code_at ts2.mem _ _` mp_tac >>
        rewrite_tac [simple_def, code_at_append, listTheory.LENGTH_APPEND, arithmeticTheory.LEFT_ADD_DISTRIB,
          GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >> strip_tac) >>
  `ts2.pc = base + n2w (2 * (h + LENGTH (charge_to h i x) + LENGTH body))`
    by (asm_rewrite_tac [] >> rewrite_tac [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w,
          wordsTheory.WORD_ADD_ASSOC]) >>
  qspecl_then [`ts2`, `h + LENGTH (charge_to h i x) + LENGTH body`, `t`, `base`] mp_tac
    (Q.GENL [`ts`, `h`, `t`, `base`] far_to_block) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qpat_x_assum `ts2.pc = ts1.pc + _` SUBST1_TAC >>
               qpat_x_assum `ts1.pc = ts.pc + _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  strip_tac >>
  qexists_tac `trun (far_to (h + LENGTH (charge_to h i x) + LENGTH body) t) ts2` >> asm_rewrite_tac [] >> rpt conj_tac
  >- (irule treach_trans >> qexists_tac `ts2` >> conj_tac >- (irule treach_trans >> qexists_tac `ts1` >>
        asm_rewrite_tac [] >> qunabbrev_tac `ts2` >> irule truns_reach >> asm_rewrite_tac []) >>
      irule truns_reach >> asm_rewrite_tac [])
  >- (irule twrites_trans >> qexists_tac `ts2` >> asm_rewrite_tac [twrites_def] >> metis_tac []) >>
  asm_rewrite_tac [trel_def, thumb_regs_fuel, mem_ok_fuel] >> simp_tac (srw_ss()) [] >>
  qpat_x_assum `thumb_regs s' ts2` mp_tac >> qpat_x_assum `mem_ok p s' ts2` mp_tac >>
  rewrite_tac [thumb_regs_def, mem_ok_def] >> asm_rewrite_tac [] >> rpt strip_tac >> asm_rewrite_tac [] >>
  fs [trel_def, mem_ok_def] >> metis_tac [wordsTheory.WORD_ADD_COMM]
QED

Theorem body_load:
  a < 16 /\ b < 16 /\ in_bounds p (ea s b imm) (width_bytes wd) ==>
  body_ok p s (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) (load_tcode wd a b imm)
Proof
  rpt strip_tac >> rewrite_tac [body_ok_def] >> conj_tac >- simp [set_r_def] >> rpt gen_tac >> strip_tac >>
  `apart (ts.r 7w) (ts.pc + n2w (2 * LENGTH (ea_ops b imm)))`
    by (drule tsafe_apart >> disch_then (qspec_then `2 * LENGTH (ea_ops b imm)` mp_tac) >>
        simp_tac (srw_ss()) [load_tcode_def, listTheory.LENGTH_APPEND] >> rpt strip_tac >> fs []) >>
  drule_all load_correct >> strip_tac >>
  `mem_ok p (set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))) (trun (load_tcode wd a b imm) ts)`
    by (irule mem_ok_regs >> qexists_tac `s` >> qexists_tac `ts` >> fs [set_r_def, op_post_def]) >>
  fs [op_post_def, twrites_def] >> metis_tac []
QED

Theorem body_store:
  a < 16 /\ b < 16 /\ in_bounds p (ea s b imm) (width_bytes wd) ==>
  body_ok p s (s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (s.regs a)) (store_tcode wd a b imm)
Proof
  rpt strip_tac >> rewrite_tac [body_ok_def] >> conj_tac >- simp [] >> rpt gen_tac >> strip_tac >>
  `mem_apart p (ts.h 0w) ts.pc`
    by (drule tsafe_apart >> disch_then (qspec_then `0` mp_tac) >> simp_tac (srw_ss()) [] >> rpt strip_tac >> fs []) >>
  drule_all store_correct >> strip_tac >> asm_rewrite_tac [twrites_def] >>
  qpat_x_assum `thumb_regs s (trun _ _)` mp_tac >> rewrite_tac [thumb_regs_def] >> simp_tac (srw_ss()) [] >>
  rpt strip_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac [wordsTheory.WORD_ADD_COMM]
QED

(* ---- A test before the charge: when it fails, a bcc to the charge's own hand-over ---- *)

Theorem bcc_block:
  code_at ts.mem ts.pc [TBcc c (n2w v)] /\ ts.c_ok /\ v < 128 ==>
  truns [TBcc c (n2w v)] ts /\
  trun [TBcc c (n2w v)] ts = ts with pc := if ts.c = c then ts.pc + n2w (2 * v + 4) else ts.pc + 2w
Proof
  rw [code_at_def, truns_def, trun_def, tsem_def, tok_def, small_sw] >>
  simp [GSYM wordsTheory.word_add_n2w] >> metis_tac [wordsTheory.WORD_ADD_COMM, wordsTheory.WORD_ADD_ASSOC]
QED

Definition guarded_def:
  guarded h i x test body t = test ++ [TBcc F 5w] ++ simple (h + LENGTH test + 1) i x body t
End

Theorem guarded_correct:
  trel p s ts /\ ts.pc = base + n2w (2 * h) /\ aligned 1 base /\ code_at ts.mem ts.pc (guarded h i x test body t) /\
  tsafe p ts ts.pc (2 * LENGTH (guarded h i x test body t) + 512) /\
  truns test ts /\ (trun test ts).c_ok /\ ((trun test ts).c <=> ok) /\
  (trun test ts).pc = ts.pc + n2w (2 * LENGTH test) /\ (trun test ts).mem = ts.mem /\
  (trun test ts).r 6w = ts.r 6w /\ (trun test ts).r 7w = ts.r 7w /\ (trun test ts).h = ts.h /\
  (ok ==> body_ok p s s' body) ==>
  ?ts'. treach ts ts' /\ twrites p ts ts' /\
        if ok /\ 1 <= s.fuel then trel p (s' with fuel := s.fuel - 1) ts' /\ ts'.pc = base + n2w (2 * t)
        else trel p s ts' /\ ts'.pc = base + n2w (2 * x) /\ ts'.r 0w = n2w i
Proof
  strip_tac >>
  `code_at ts.mem ts.pc test /\ code_at ts.mem (ts.pc + n2w (2 * LENGTH test)) [TBcc F 5w] /\
   code_at ts.mem (ts.pc + n2w (2 * LENGTH test) + 2w) (simple (h + LENGTH test + 1) i x body t)`
    by (qpat_x_assum `code_at _ _ (guarded _ _ _ _ _ _)` mp_tac >>
        simp_tac (srw_ss()) [guarded_def, code_at_append, arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w]) >>
  qabbrev_tac `t0 = trun test ts` >>
  `trel p s t0` by (qpat_x_assum `trel _ _ ts` mp_tac >> rewrite_tac [trel_def, thumb_regs_def, mem_ok_def] >> asm_rewrite_tac []) >>
  qspecl_then [`t0`, `F`, `5`] mp_tac (Q.GENL [`ts`, `c`, `v`] bcc_block) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac >> metis_tac []) >> strip_tac >>
  qabbrev_tac `t1 = trun [TBcc F 5w] t0` >>
  `t1.mem = ts.mem /\ t1.r = t0.r /\ t1.h = ts.h`
    by (qunabbrev_tac `t1` >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> metis_tac []) >>
  qspecl_then [`h + LENGTH test + 1`, `i`, `x`] strip_assume_tac (Q.GENL [`h`, `i`, `x`] charge_split) >>
  reverse (Cases_on `ok`) >> asm_rewrite_tac []
  >- (`t1.pc = base + n2w (2 * (h + LENGTH test + 1 + 6))`
        by (qunabbrev_tac `t1` >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >>
            simp_tac (srw_ss()) [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]) >>
      `code_at t1.mem t1.pc (hand_to (h + LENGTH test + 1 + 6) i x)`
        by (qpat_x_assum `code_at _ (_ + 2w) (simple _ _ _ _ _)` mp_tac >>
            asm_rewrite_tac [simple_def, code_at_append, listTheory.LENGTH_APPEND] >> strip_tac >>
            qpat_x_assum `code_at _ _ (hand_to _ _ _)` mp_tac >>
            simp_tac (srw_ss()) [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]) >>
      qspecl_then [`t1`, `h + LENGTH test + 1 + 6`, `i`, `x`, `base`] mp_tac
        (Q.GENL [`ts`, `h`, `i`, `x`, `base`] hand_to_block) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      qexists_tac `trun (hand_to (h + LENGTH test + 1 + 6) i x) t1` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
      >- (irule treach_trans >> qexists_tac `t1` >> conj_tac >- (irule treach_trans >> qexists_tac `t0` >>
            conj_tac >- (qunabbrev_tac `t0` >> irule truns_reach >> first_assum ACCEPT_TAC) >>
            qunabbrev_tac `t1` >> irule truns_reach >> first_assum ACCEPT_TAC) >>
          irule truns_reach >> first_assum ACCEPT_TAC)
      >- (rewrite_tac [twrites_def] >> asm_rewrite_tac [] >> metis_tac [])
      >> qpat_x_assum `trel _ _ ts` mp_tac >> rewrite_tac [trel_def, thumb_regs_def, mem_ok_def] >> asm_rewrite_tac []) >>
  `t1.pc = base + n2w (2 * (h + LENGTH test + 1))`
    by (qunabbrev_tac `t1` >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >>
        simp_tac (srw_ss()) [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]) >>
  `code_at t1.mem t1.pc (simple (h + LENGTH test + 1) i x body t)`
    by (qpat_x_assum `code_at _ (_ + 2w) (simple _ _ _ _ _)` mp_tac >> asm_rewrite_tac [] >>
        simp_tac (srw_ss()) [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]) >>
  `trel p s t1` by (qpat_x_assum `trel _ _ t0` mp_tac >> rewrite_tac [trel_def, thumb_regs_def, mem_ok_def] >>
                    asm_rewrite_tac [] >> metis_tac []) >>
  `LENGTH (guarded h i x test body t) = LENGTH test + 1 + LENGTH (simple (h + LENGTH test + 1) i x body t)`
    by simp [guarded_def] >>
  `tsafe p t1 t1.pc (2 * LENGTH (simple (h + LENGTH test + 1) i x body t) + 512)`
    by (irule tsafe_mono >>
        qexists_tac `2 * LENGTH (guarded h i x test body t) + 512 - (2 * LENGTH test + 2)` >>
        conj_tac >- (asm_rewrite_tac [] >> decide_tac) >>
        `t1.pc = ts.pc + n2w (2 * LENGTH test + 2)`
          by (asm_rewrite_tac [] >> simp_tac (srw_ss()) [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w,
                wordsTheory.WORD_ADD_ASSOC]) >>
        pop_assum SUBST1_TAC >> irule tsafe_sub >> conj_tac >- (asm_rewrite_tac [] >> decide_tac) >>
        qexists_tac `ts` >> asm_rewrite_tac [] >> metis_tac []) >>
  qspecl_then [`p`, `s`, `t1`, `base`, `h + LENGTH test + 1`, `i`, `x`, `body`, `t`, `s'`] mp_tac
    (Q.GENL [`p`, `s`, `ts`, `base`, `h`, `i`, `x`, `body`, `t`, `s'`] simple_correct) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs []) >> strip_tac >>
  qexists_tac `ts'` >> asm_rewrite_tac [] >> conj_tac
  >- (irule treach_trans >> qexists_tac `t1` >> conj_tac >- (irule treach_trans >> qexists_tac `t0` >>
        conj_tac >- (qunabbrev_tac `t0` >> irule truns_reach >> first_assum ACCEPT_TAC) >>
        qunabbrev_tac `t1` >> irule truns_reach >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  irule twrites_trans >> qexists_tac `t1` >> conj_tac >- (rewrite_tac [twrites_def] >> metis_tac []) >>
  first_assum ACCEPT_TAC
QED

(* ---- From a block's outcome to the VM ---- *)

Theorem trel_cong:
  s1.regs = s2.regs /\ s1.mem = s2.mem /\ s1.fuel = s2.fuel ==> (trel p s1 ts <=> trel p s2 ts)
Proof
  rw [trel_def, thumb_regs_def, mem_ok_def]
QED

Theorem post_go:
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\ 1 <= s.fuel /\
  exec fo host p (s with fuel := s.fuel - 1) w ins = (s'', w) /\ s''.stat = Running /\ s''.pc < p.code_len /\
  treach ts ts' /\ twrites p ts ts' /\ trel p s'' ts' /\ ts'.pc = base + n2w (2 * loc s''.pc) ==>
  tpost fo host p base loc x s w ts
Proof
  strip_tac >> rewrite_tac [tpost_def] >> qexists_tac `1` >> qexists_tac `s''` >> qexists_tac `ts'` >>
  `run fo host 1 p s w = (s'', w)` by metis_tac [step_one] >> asm_rewrite_tac [tarrive_def] >> simp []
QED

Theorem post_hand:
  s.stat = Running /\ s.pc < p.code_len /\ treach ts ts' /\ twrites p ts ts' /\ trel p s ts' /\
  ts'.pc = base + n2w (2 * x) /\ ts'.r 0w = n2w s.pc ==>
  tpost fo host p base loc x s w ts
Proof
  strip_tac >> rewrite_tac [tpost_def] >> qexists_tac `0` >> qexists_tac `s` >> qexists_tac `ts'` >>
  asm_rewrite_tac [run_zero, thand_def]
QED

Theorem sw_small[local]:
  k < 2 ** 31 ==> sw2sw (n2w k : word32) = n2w k : word64
Proof
  rw [wordsTheory.sw2sw_def, wordsTheory.w2n_n2w, bitTheory.SIGN_EXTEND_def, LET_THM] >>
  spose_not_then strip_assume_tac >> `k < 2 ** 31` by simp [] >> metis_tac [bitTheory.NOT_BIT_GT_TWOEXP]
QED

Theorem simple_post:
  trel p s ts /\ s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\
  ts.pc = base + n2w (2 * loc s.pc) /\ aligned 1 base /\
  code_at ts.mem ts.pc (simple (loc s.pc) s.pc x body (loc t)) /\
  tsafe p ts ts.pc (2 * LENGTH (simple (loc s.pc) s.pc x body (loc t)) + 512) /\ body_ok p s s' body /\
  (1 <= s.fuel ==> ?s''. exec fo host p (s with fuel := s.fuel - 1) w ins = (s'', w) /\ s''.regs = s'.regs /\
     s''.mem = s'.mem /\ s''.fuel = s.fuel - 1 /\ s''.pc = t /\ s''.stat = Running /\ t < p.code_len) ==>
  tpost fo host p base loc x s w ts
Proof
  strip_tac >> drule_all simple_correct >> strip_tac >> Cases_on `1 <= s.fuel` >>
  qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac
  >- (qpat_x_assum `_ ==> ?s''. _` mp_tac >> asm_rewrite_tac [] >> strip_tac >> irule post_go >>
      asm_rewrite_tac [] >> qexists_tac `ins` >> qexists_tac `s''` >> qexists_tac `ts'` >> asm_rewrite_tac [] >>
      qpat_x_assum `trel _ (s' with fuel := _) _` mp_tac >>
      match_mp_tac (DECIDE ``(a <=> b) ==> a ==> b``) >> irule trel_cong >> simp []) >>
  irule post_hand >> asm_rewrite_tac [] >> qexists_tac `ts'` >> asm_rewrite_tac []
QED

Theorem guarded_post:
  trel p s ts /\ s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\
  ts.pc = base + n2w (2 * loc s.pc) /\ aligned 1 base /\
  code_at ts.mem ts.pc (guarded (loc s.pc) s.pc x test body (loc t)) /\
  tsafe p ts ts.pc (2 * LENGTH (guarded (loc s.pc) s.pc x test body (loc t)) + 512) /\
  truns test ts /\ (trun test ts).c_ok /\ ((trun test ts).c <=> ok) /\
  (trun test ts).pc = ts.pc + n2w (2 * LENGTH test) /\ (trun test ts).mem = ts.mem /\
  (trun test ts).r 6w = ts.r 6w /\ (trun test ts).r 7w = ts.r 7w /\ (trun test ts).h = ts.h /\
  (ok ==> body_ok p s s' body) /\
  (ok /\ 1 <= s.fuel ==> ?s''. exec fo host p (s with fuel := s.fuel - 1) w ins = (s'', w) /\ s''.regs = s'.regs /\
     s''.mem = s'.mem /\ s''.fuel = s.fuel - 1 /\ s''.pc = t /\ s''.stat = Running /\ t < p.code_len) ==>
  tpost fo host p base loc x s w ts
Proof
  strip_tac >> drule_all guarded_correct >> strip_tac >> Cases_on `ok /\ 1 <= s.fuel` >>
  qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac
  >- (qpat_x_assum `_ ==> ?s''. _` mp_tac >> asm_rewrite_tac [] >> strip_tac >> irule post_go >>
      asm_rewrite_tac [] >> qexists_tac `ins` >> qexists_tac `s''` >> qexists_tac `ts'` >> asm_rewrite_tac [] >>
      qpat_x_assum `trel _ (s' with fuel := _) _` mp_tac >>
      match_mp_tac (DECIDE ``(a <=> b) ==> a ==> b``) >> irule trel_cong >> simp []) >>
  irule post_hand >> asm_rewrite_tac [] >> qexists_tac `ts'` >> asm_rewrite_tac []
QED

(* ---- Each native instruction ---- *)

Definition blk_pre_def:
  blk_pre p base loc s ts code <=>
    trel p s ts /\ s.stat = Running /\ s.pc < p.code_len /\ ts.pc = base + n2w (2 * loc s.pc) /\ aligned 1 base /\
    code_at ts.mem ts.pc code /\ tsafe p ts ts.pc (2 * LENGTH code + 512)
End

Theorem hand_post:
  blk_pre p base loc s ts (hand_to (loc s.pc) s.pc x) ==> tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >> drule_all hand_to_block >> strip_tac >> irule post_hand >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `trun (hand_to (loc s.pc) s.pc x) ts` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (irule truns_reach >> first_assum ACCEPT_TAC)
  >- (qpat_x_assum `trel _ _ _` mp_tac >> rewrite_tac [trel_def, thumb_regs_def, mem_ok_def] >> asm_rewrite_tac []) >>
  asm_rewrite_tac [twrites_def]
QED

Theorem op_step[local]:
  s.pc + 1 < p.code_len ==>
  goto p (set_reg (s with fuel := s.fuel - 1).regs a v) (s with fuel := s.fuel - 1).mem (s with fuel := s.fuel - 1)
       ((s with fuel := s.fuel - 1).pc + 1) =
  set_r s a v with <| fuel := s.fuel - 1 ; pc := s.pc + 1 ; stat := Running |>
Proof
  rw [goto_def, set_r_def] >> simp [state_component_equality]
QED

Theorem li_post:
  fetch p s.pc = SOME (Li a imm) /\ a < 16 /\ s.pc + 1 < p.code_len /\
  blk_pre p base loc s ts (simple (loc s.pc) s.pc x (li_tcode a imm) (loc (s.pc + 1))) ==>
  tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >> irule simple_post >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `li_tcode a imm` >> qexists_tac `Li a imm` >> qexists_tac `set_r s a (sw2sw imm)` >> qexists_tac `s.pc + 1` >>
  rpt conj_tac >> TRY (fs [] >> NO_TAC) >> TRY (strip_tac >> simp [exec_def, LET_THM, op_step, set_r_def] >> NO_TAC) >>
  irule body_op >> metis_tac [li_correct, tcode_no_hi]
QED

Theorem mov_post:
  fetch p s.pc = SOME (Mov a b) /\ a < 16 /\ b < 16 /\ s.pc + 1 < p.code_len /\
  blk_pre p base loc s ts (simple (loc s.pc) s.pc x (mov_tcode a b) (loc (s.pc + 1))) ==>
  tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >> irule simple_post >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `mov_tcode a b` >> qexists_tac `Mov a b` >> qexists_tac `set_r s a (s.regs b)` >> qexists_tac `s.pc + 1` >>
  rpt conj_tac >> TRY (fs [] >> NO_TAC) >> TRY (strip_tac >> simp [exec_def, LET_THM, op_step, set_r_def] >> NO_TAC) >>
  irule body_op >> metis_tac [mov_correct, tcode_no_hi]
QED

Theorem ext_post:
  fetch p s.pc = SOME (Ext f a b) /\ a < 16 /\ b < 16 /\ s.pc + 1 < p.code_len /\
  blk_pre p base loc s ts (simple (loc s.pc) s.pc x (ext_tcode f a b) (loc (s.pc + 1))) ==>
  tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >> irule simple_post >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `ext_tcode f a b` >> qexists_tac `Ext f a b` >> qexists_tac `set_r s a (ext_eval f (s.regs b))` >>
  qexists_tac `s.pc + 1` >>
  rpt conj_tac >> TRY (fs [] >> NO_TAC) >> TRY (strip_tac >> simp [exec_def, LET_THM, op_step, set_r_def] >> NO_TAC) >>
  irule body_op >> metis_tac [ext_correct, tcode_no_hi]
QED

Theorem alu_post:
  fetch p s.pc = SOME (Alu f a b c) /\ a < 16 /\ b < 16 /\ c < 16 /\ s.pc + 1 < p.code_len /\
  blk_pre p base loc s ts (simple (loc s.pc) s.pc x (THE (alu_tcode f a b c)) (loc (s.pc + 1))) ==>
  tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >> `?is. alu_tcode f a b c = SOME is` by (Cases_on `f` >> simp [alu_tcode_def]) >> fs [] >>
  irule simple_post >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `is` >> qexists_tac `Alu f a b c` >> qexists_tac `set_r s a (alu_eval f (s.regs b) (s.regs c))` >>
  qexists_tac `s.pc + 1` >>
  rpt conj_tac >> TRY (fs [] >> NO_TAC) >> TRY (strip_tac >> simp [exec_def, LET_THM, op_step, set_r_def] >> NO_TAC) >>
  irule body_op >> metis_tac [alu_tcode_correct, tcode_no_hi]
QED

Theorem sel_post:
  fetch p s.pc = SOME (Sel a b c d) /\ a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ s.pc + 1 < p.code_len /\
  blk_pre p base loc s ts (simple (loc s.pc) s.pc x (sel_tcode a b c d) (loc (s.pc + 1))) ==>
  tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >> irule simple_post >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `sel_tcode a b c d` >> qexists_tac `Sel a b c d` >>
  qexists_tac `set_r s a (if s.regs b <> 0w then s.regs c else s.regs d)` >> qexists_tac `s.pc + 1` >>
  rpt conj_tac >> TRY (fs [] >> NO_TAC) >> TRY (strip_tac >> simp [exec_def, LET_THM, op_step, set_r_def] >> NO_TAC) >>
  irule body_op >> TRY (rewrite_tac [sel_no_hi] >> NO_TAC) >> rpt conj_tac >> TRY (rewrite_tac [sel_no_hi] >> NO_TAC) >>
  rpt strip_tac >> pop_assum mp_tac >> rewrite_tac [sel_tcode_def] >> strip_tac >> match_mp_tac sel_correct >>
  asm_rewrite_tac []
QED

Theorem jmp_post:
  fetch p s.pc = SOME (Jmp t) /\ t < p.code_len /\
  blk_pre p base loc s ts (simple (loc s.pc) s.pc x [] (loc t)) ==>
  tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >> irule simple_post >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `[]` >> qexists_tac `Jmp t` >> qexists_tac `s` >> qexists_tac `t` >>
  rpt conj_tac >> TRY (fs [body_nil] >> NO_TAC) >> strip_tac >> simp [exec_def, LET_THM, goto_def]
QED

Theorem jal_post:
  fetch p s.pc = SOME (Jal a t) /\ a < 16 /\ t < p.code_len /\ s.pc + 1 < 2 ** 31 /\
  blk_pre p base loc s ts (simple (loc s.pc) s.pc x (li_tcode a (n2w (s.pc + 1))) (loc t)) ==>
  tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >> irule simple_post >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `li_tcode a (n2w (s.pc + 1))` >> qexists_tac `Jal a t` >>
  qexists_tac `set_r s a (sw2sw (n2w (s.pc + 1) : word32))` >> qexists_tac `t` >>
  rpt conj_tac >> TRY (fs [] >> NO_TAC)
  >- (strip_tac >> simp [exec_def, LET_THM, goto_def, set_r_def, sw_small])
  >> irule body_op >> metis_tac [li_correct, tcode_no_hi]
QED

Theorem width_small[local]:
  width_bytes wd < 256
Proof
  Cases_on `wd` >> simp [width_bytes_def]
QED

Theorem load_post:
  fetch p s.pc = SOME (Load wd a b imm) /\ a < 16 /\ b < 16 /\ s.pc + 1 < p.code_len /\
  blk_pre p base loc s ts
    (guarded (loc s.pc) s.pc x (check_ops b imm (width_bytes wd)) (load_tcode wd a b imm) (loc (s.pc + 1))) ==>
  tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >>
  `code_at ts.mem ts.pc (check_ops b imm (width_bytes wd))`
    by (qpat_x_assum `code_at _ _ (guarded _ _ _ _ _ _)` mp_tac >> rewrite_tac [guarded_def, code_at_append] >> rw []) >>
  `thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ mem_ok p s ts` by fs [trel_def] >>
  `width_bytes wd < 256` by rewrite_tac [width_small] >>
  drule_all check_block >> strip_tac >>
  irule guarded_post >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `load_tcode wd a b imm` >> qexists_tac `Load wd a b imm` >>
  qexists_tac `in_bounds p (ea s b imm) (width_bytes wd)` >>
  qexists_tac `set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))` >>
  qexists_tac `s.pc + 1` >> qexists_tac `check_ops b imm (width_bytes wd)` >>
  rpt conj_tac >> TRY (fs [] >> NO_TAC) >- metis_tac [body_load] >>
  rpt strip_tac >> fs [ea_def] >> simp [exec_def, LET_THM, op_step, set_r_def]
QED

Theorem store_post:
  fetch p s.pc = SOME (Store wd a b imm) /\ a < 16 /\ b < 16 /\ s.pc + 1 < p.code_len /\
  blk_pre p base loc s ts
    (guarded (loc s.pc) s.pc x (check_ops b imm (width_bytes wd)) (store_tcode wd a b imm) (loc (s.pc + 1))) ==>
  tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >>
  `code_at ts.mem ts.pc (check_ops b imm (width_bytes wd))`
    by (qpat_x_assum `code_at _ _ (guarded _ _ _ _ _ _)` mp_tac >> rewrite_tac [guarded_def, code_at_append] >> rw []) >>
  `thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ mem_ok p s ts` by fs [trel_def] >>
  `width_bytes wd < 256` by rewrite_tac [width_small] >>
  drule_all check_block >> strip_tac >>
  irule guarded_post >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `store_tcode wd a b imm` >> qexists_tac `Store wd a b imm` >>
  qexists_tac `in_bounds p (ea s b imm) (width_bytes wd)` >>
  qexists_tac `s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (s.regs a)` >>
  qexists_tac `s.pc + 1` >> qexists_tac `check_ops b imm (width_bytes wd)` >>
  rpt conj_tac >> TRY (fs [] >> NO_TAC) >- metis_tac [body_store] >>
  rpt strip_tac >> fs [ea_def] >> simp [exec_def, LET_THM, goto_def]
QED

(* ---- bnz: a test of the register for zero into the carry, then a far jump to either target ---- *)

Theorem zero_test:
  a < 16 /\ thumb_regs s ts /\ aligned 2 (ts.r 7w) /\
  code_at ts.mem ts.pc (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) ==>
  truns (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) ts /\
  ((trun (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) ts).c <=> (s.regs a = 0w)) /\
  (trun (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) ts).c_ok /\
  (trun (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) ts).r 6w = ts.r 6w /\
  (trun (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) ts).r 7w = ts.r 7w /\
  (trun (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) ts).h = ts.h /\
  (trun (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) ts).mem = ts.mem /\
  (trun (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) ts).pc = ts.pc + 8w
Proof
  strip_tac >>
  `mword ts.mem (ts.r 7w + n2w (8 * a)) = (31 >< 0) (s.regs a) /\ mword ts.mem (ts.r 7w + n2w (8 * a + 4)) = (63 >< 32) (s.regs a) /\
   aligned 2 (ts.r 7w + n2w (8 * a)) /\ aligned 2 (ts.r 7w + n2w (8 * a + 4))`
    by (rpt conj_tac >> TRY (full_simp_tac std_ss [thumb_regs_def] >> NO_TAC) >> metis_tac [reg_aligned]) >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE run_ss [ld2_def, code_at_append, code_at_def,
    listTheory.LENGTH, addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [ld2_def, listTheory.APPEND] >> run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  simp_tac std_ss awc_rws >>
  SPEC_TAC (``s.regs a``, ``X : word64``) >> BBLAST_TAC
QED

Theorem far_post:
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\ 1 <= s.fuel /\ aligned 1 base /\
  exec fo host p (s with fuel := s.fuel - 1) w ins = (s'', w) /\ s''.stat = Running /\ s''.pc < p.code_len /\
  s''.regs = s.regs /\ s''.mem = s.mem /\ s''.fuel = s.fuel - 1 /\
  treach ts t /\ twrites p ts t /\ trel p (s with fuel := s.fuel - 1) t /\ t.pc = base + n2w (2 * q) /\
  code_at t.mem t.pc (far_to q (loc s''.pc)) ==> tpost fo host p base loc x s w ts
Proof
  strip_tac >> qspecl_then [`t`, `q`, `loc s''.pc`, `base`] mp_tac (Q.GENL [`ts`, `h`, `t`, `base`] far_to_block) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  irule post_go >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `ins` >> qexists_tac `s''` >> qexists_tac `trun (far_to q (loc s''.pc)) t` >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (irule treach_trans >> qexists_tac `t` >> conj_tac >- first_assum ACCEPT_TAC >> irule truns_reach >> first_assum ACCEPT_TAC)
  >- (`trel p (s with fuel := s.fuel - 1) (trun (far_to q (loc s''.pc)) t)`
         by (qpat_x_assum `trel _ _ t` mp_tac >> rewrite_tac [trel_def, thumb_regs_def, mem_ok_def] >> asm_rewrite_tac []) >>
      pop_assum mp_tac >> match_mp_tac (DECIDE ``(a <=> b) ==> a ==> b``) >> irule trel_cong >> simp []) >>
  irule twrites_trans >> qexists_tac `t` >> conj_tac >- first_assum ACCEPT_TAC >> asm_rewrite_tac [twrites_def]
QED

Definition bnz_blk_def:
  bnz_blk h i x a t n1 =
    charge_to h i x ++ (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) ++ [TBcc T 7w] ++
    far_to (h + LENGTH (charge_to h i x) + 5) t ++ far_to (h + LENGTH (charge_to h i x) + 13) n1
End

Theorem bnz_post:
  fetch p s.pc = SOME (Bnz a t) /\ a < 16 /\ t < p.code_len /\ s.pc + 1 < p.code_len /\
  blk_pre p base loc s ts (bnz_blk (loc s.pc) s.pc x a (loc t) (loc (s.pc + 1))) ==>
  tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >> qabbrev_tac `hc = loc s.pc + LENGTH (charge_to (loc s.pc) s.pc x)` >>
  `code_at ts.mem ts.pc (charge_to (loc s.pc) s.pc x) /\
   code_at ts.mem (base + n2w (2 * hc)) (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) /\
   code_at ts.mem (base + n2w (2 * hc) + 8w) [TBcc T 7w] /\
   code_at ts.mem (base + n2w (2 * (hc + 5))) (far_to (hc + 5) (loc t)) /\
   code_at ts.mem (base + n2w (2 * (hc + 13))) (far_to (hc + 13) (loc (s.pc + 1)))`
    by (qpat_x_assum `code_at _ _ (bnz_blk _ _ _ _ _ _)` mp_tac >>
        asm_rewrite_tac [bnz_blk_def, code_at_append, listTheory.LENGTH_APPEND] >>
        simp_tac (srw_ss()) [ld2_def, far_to_def, li7_len, Abbr `hc`, arithmeticTheory.LEFT_ADD_DISTRIB,
          GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >> strip_tac >> asm_rewrite_tac []) >>
  drule_all charge_rel >> strip_tac >>
  reverse (Cases_on `1 <= s.fuel`) >> qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac
  >- (irule post_hand >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qexists_tac `ts1` >> asm_rewrite_tac []) >>
  `ts1.pc = base + n2w (2 * hc)` by (asm_rewrite_tac [] >> simp [Abbr `hc`]) >>
  `thumb_regs s ts1 /\ aligned 2 (ts1.r 7w)`
    by (qpat_x_assum `trel _ (s with fuel := _) ts1` mp_tac >> rewrite_tac [trel_def, thumb_regs_fuel] >> strip_tac >>
        asm_rewrite_tac []) >>
  qspecl_then [`a`, `s`, `ts1`] mp_tac (Q.GENL [`a`, `s`, `ts`] zero_test) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac []) >> strip_tac >>
  qabbrev_tac `t2 = trun (ld2 a 0w 1w ++ [TOrrs 0w 1w; TRsbs 0w 0w]) ts1` >>
  qspecl_then [`t2`, `T`, `7`] mp_tac (Q.GENL [`ts`, `c`, `v`] bcc_block) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY decide_tac >> metis_tac []) >> strip_tac >>
  qabbrev_tac `t3 = trun [TBcc T 7w] t2` >>
  `t3.mem = ts.mem /\ t3.r 6w = ts1.r 6w /\ t3.r 7w = ts.r 7w /\ t3.h = ts1.h /\ t2.pc = ts1.pc + 8w`
    by (asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> metis_tac []) >>
  `trel p (s with fuel := s.fuel - 1) t3`
    by (qpat_x_assum `trel _ (s with fuel := _) ts1` mp_tac >> rewrite_tac [trel_def, thumb_regs_def, mem_ok_def] >>
        strip_tac >> asm_rewrite_tac [] >> fs [trel_def, thumb_regs_def, mem_ok_def]) >>
  `treach ts t3`
    by (irule treach_trans >> qexists_tac `t2` >> conj_tac
        >- (irule treach_trans >> qexists_tac `ts1` >> conj_tac >- first_assum ACCEPT_TAC >>
            qunabbrev_tac `t2` >> irule truns_reach >> first_assum ACCEPT_TAC) >>
        qunabbrev_tac `t3` >> irule truns_reach >> first_assum ACCEPT_TAC) >>
  `twrites p ts t3` by (rewrite_tac [twrites_def] >> metis_tac []) >>
  `?s''. exec fo host p (s with fuel := s.fuel - 1) w (Bnz a t) = (s'', w) /\ s''.regs = s.regs /\ s''.mem = s.mem /\
         s''.fuel = s.fuel - 1 /\ s''.pc = (if s.regs a = 0w then s.pc + 1 else t) /\ s''.stat = Running`
    by (rw [exec_def, goto_def, LET_THM] >> fs []) >>
  Cases_on `s.regs a = 0w`
  >- (`t3.pc = base + n2w (2 * (hc + 13))`
        by (asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >>
            simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w]) >>
      irule far_post >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      qexists_tac `Bnz a t` >> qexists_tac `hc + 13` >> qexists_tac `s''` >> qexists_tac `t3` >> fs []) >>
  `t3.pc = base + n2w (2 * (hc + 5))`
    by (asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >>
        simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w]) >>
  irule far_post >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexists_tac `Bnz a t` >> qexists_tac `hc + 5` >> qexists_tac `s''` >> qexists_tac `t3` >> fs []
QED

(* ---- jr: the test and the charge of a guarded block, then a jump through the table ---- *)

Theorem low_w[local]:
  w2n (X : word64) < 2 ** 32 ==> (31 >< 0) X = n2w (w2n X) : word32
Proof
  strip_tac >> `(31 >< 0) X = w2w X : word32` by BBLAST_TAC >> asm_rewrite_tac [wordsTheory.w2w_def]
QED

Theorem entry_al:
  aligned 2 (t : word32) ==> (t + n2w (8 * i)) && ~1w = t + n2w (8 * i) /\ aligned 2 (t + n2w (8 * i))
Proof
  rewrite_tac [alignmentTheory.aligned_extract, GSYM wordsTheory.word_mul_n2w] >> BBLAST_TAC
QED

Definition jr_disp7_def:
  jr_disp7 (off : word32) = [TLslI 0w 0w 3w] ++ li7_ops 3w off ++ [TAdds 0w 0w 3w; TAddPc 0w]
End

(* The jump into the table with the index in r0: its distance by the long form, so that its length does not depend on it. *)
Theorem jr_disp7_block:
  code_at ts.mem ts.pc (jr_disp7 off) /\ ts.r 0w = n2w k ==>
  truns (jr_disp7 off) ts /\
  (trun (jr_disp7 off) ts).pc = (ts.pc + 22w + off + n2w (8 * k)) && ~1w /\
  (trun (jr_disp7 off) ts).r 6w = ts.r 6w /\ (trun (jr_disp7 off) ts).r 7w = ts.r 7w /\
  (trun (jr_disp7 off) ts).h = ts.h /\ (trun (jr_disp7 off) ts).mem = ts.mem
Proof
  strip_tac >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE run_ss [jr_disp7_def, code_at_append, code_at_def,
    listTheory.LENGTH, listTheory.LENGTH_APPEND, li7_len, addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [jr_disp7_def, trun_append, truns_append] >>
  `truns [TLslI 0w 0w 3w] ts /\ (trun [TLslI 0w 0w 3w] ts).r = (0w =+ n2w (8 * k)) ts.r /\
   (trun [TLslI 0w 0w 3w] ts).pc = ts.pc + 2w /\ (trun [TLslI 0w 0w 3w] ts).mem = ts.mem /\
   (trun [TLslI 0w 0w 3w] ts).h = ts.h /\ (trun [TLslI 0w 0w 3w] ts).r12 = ts.r12`
    by (run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
        simp_tac (srw_ss()) [wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w]) >>
  qabbrev_tac `t0 = trun [TLslI 0w 0w 3w] ts` >>
  `code_at t0.mem t0.pc (li7_ops 3w off)` by asm_rewrite_tac [] >>
  drule li7_block >> strip_tac >> qabbrev_tac `t1 = trun (li7_ops 3w off) t0` >>
  `t1.pc = ts.pc + 16w` by (asm_rewrite_tac [] >> simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) []) >>
  `t1.mem = ts.mem /\ t1.h = ts.h /\ t1.r 0w = n2w (8 * k) /\ t1.r 3w = off /\ t1.r 6w = ts.r 6w /\ t1.r 7w = ts.r 7w`
    by (asm_rewrite_tac [] >> simp [combinTheory.APPLY_UPDATE_THM]) >>
  `half_at t1.mem t1.pc (tenc (TAdds 0w 0w 3w)) /\ half_at t1.mem (t1.pc + 2w) (tenc (TAddPc 0w))`
    by (qpat_x_assum `t1.pc = t0.pc + _` kall_tac >> asm_rewrite_tac [] >> fs [wordsTheory.WORD_ADD_ASSOC]) >>
  `truns [TLslI 0w 0w 3w] ts /\ truns (li7_ops 3w off) t0` by asm_rewrite_tac [] >> asm_rewrite_tac [] >>
  qpat_x_assum `t1.pc = t0.pc + _` kall_tac >> qpat_x_assum `Abbrev (t1 = _)` kall_tac >>
  run_tac >> simp_tac std_ss awc_rws >> simp_tac (srw_ss()) [combinTheory.APPLY_UPDATE_THM] >> fs [] >>
  simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [] >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws)
QED

Theorem ldr_reg:
  a < 16 /\ thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ code_at ts.mem ts.pc [TLdr 0w 7w (n2w (2 * a))] ==>
  truns [TLdr 0w 7w (n2w (2 * a))] ts /\ (trun [TLdr 0w 7w (n2w (2 * a))] ts).r 0w = (31 >< 0) (s.regs a) /\
  (trun [TLdr 0w 7w (n2w (2 * a))] ts).r 6w = ts.r 6w /\ (trun [TLdr 0w 7w (n2w (2 * a))] ts).r 7w = ts.r 7w /\
  (trun [TLdr 0w 7w (n2w (2 * a))] ts).h = ts.h /\ (trun [TLdr 0w 7w (n2w (2 * a))] ts).mem = ts.mem /\
  (trun [TLdr 0w 7w (n2w (2 * a))] ts).pc = ts.pc + 2w
Proof
  strip_tac >>
  `mword ts.mem (ts.r 7w + n2w (8 * a)) = (31 >< 0) (s.regs a) /\ aligned 2 (ts.r 7w + n2w (8 * a))`
    by (rpt conj_tac >> TRY (full_simp_tac std_ss [thumb_regs_def] >> NO_TAC) >> metis_tac [reg_aligned]) >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE run_ss [code_at_def]) >>
  run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >> simp_tac std_ss awc_rws >> fs []
QED

Definition jr_q_def:
  jr_q h i x a n = h + LENGTH (guarded h i x (jr_chk_ops a n) [] 0)
End

Theorem guarded_len_t:
  LENGTH (guarded h i x test body t) = LENGTH (guarded h i x test body 0)
Proof
  simp [guarded_def, simple_def, far_to_def, li7_len]
QED

(* jr: the test and the charge of a guarded block whose far jump goes to the next instruction, then the index again into r0
   and the jump into the table, at tb. *)
Definition jr_blk_def:
  jr_blk h i x tb a n =
    guarded h i x (jr_chk_ops a n) [] (jr_q h i x a n) ++ [TLdr 0w 7w (n2w (2 * a))] ++
    jr_disp7 (n2w (2 * tb) - n2w (2 * jr_q h i x a n + 24))
End

(* The table: an entry for each pc, 8 bytes, aligned, apart from the register file and the VM's memory. *)
Definition jr_tab_def:
  jr_tab p base loc tb ts <=>
    p.code_len < 2 ** 32 /\ aligned 2 (base + n2w (2 * tb)) /\ tsafe p ts (base + n2w (2 * tb)) (8 * p.code_len) /\
    table_at ts.mem (base + n2w (2 * tb)) (GENLIST (\j. n2w (2 * loc j) - n2w (2 * tb + 8 * j + 6)) p.code_len)
End

Theorem mem_keep[local]:
  tsafe p ts a len /\ twrites p ts ts' /\ j < len ==> ts'.mem (a + n2w j) = ts.mem (a + n2w j)
Proof
  rpt strip_tac >> CCONTR_TAC >>
  qpat_x_assum `twrites _ _ _` (strip_assume_tac o REWRITE_RULE [twrites_def]) >>
  qpat_x_assum `tsafe _ _ _ _` (qspec_then `j` mp_tac o REWRITE_RULE [tsafe_def]) >>
  impl_tac >- decide_tac >> strip_tac >>
  qpat_x_assum `!y. ts'.mem y <> _ ==> _` drule >> strip_tac >> metis_tac []
QED

Theorem tab_keep:
  jr_tab p base loc tb ts /\ twrites p ts ts' ==> jr_tab p base loc tb ts'
Proof
  rewrite_tac [jr_tab_def, table_at_def] >> strip_tac >>
  `tsafe p ts' (base + n2w (2 * tb)) (8 * p.code_len)` by fs [tsafe_def, twrites_def] >>
  asm_rewrite_tac [] >> rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
  `!d. d < 8 ==> ts'.mem (base + n2w (2 * tb) + n2w (8 * i + d)) = ts.mem (base + n2w (2 * tb) + n2w (8 * i + d))`
    by (rpt strip_tac >> irule mem_keep >> qexists_tac `8 * p.code_len` >> qexists_tac `p` >>
        fs [listTheory.LENGTH_GENLIST]) >>
  conj_tac
  >- (qpat_x_assum `code_at _ _ entry_ops` mp_tac >> match_mp_tac (DECIDE ``(a <=> b) ==> b ==> a``) >>
      irule code_at_keep >> rw [entry_ops_def] >>
      first_x_assum (qspec_then `y` mp_tac) >> simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]) >>
  qpat_x_assum `mword ts.mem _ = _` (SUBST1_TAC o SYM) >> rewrite_tac [mword_def] >>
  qabbrev_tac `X = base + n2w (2 * tb) + n2w (8 * i)` >>
  `!d. d < 8 ==> ts'.mem (X + n2w d) = ts.mem (X + n2w d)`
    by (rpt strip_tac >> first_x_assum drule >> simp [Abbr `X`, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]) >>
  pop_assum (fn th => map_every (fn n => assume_tac (SIMP_RULE (srw_ss()) [] (SPEC (numSyntax.term_of_int n) th))) [4, 5, 6, 7]) >>
  `X + 4w + 1w = X + 5w /\ X + 4w + 2w = X + 6w /\ X + 4w + 3w = X + 7w`
    by simp_tac (srw_ss() ++ wordsLib.WORD_ARITH_ss) [] >>
  asm_rewrite_tac []
QED

Theorem tab_addr:
  (base:word32) + n2w (2 * q) + 2w + 22w + (n2w (2 * tb) - n2w (2 * q + 24)) + n2w (8 * k) = base + n2w (2 * tb) + n2w (8 * k)
Proof
  rewrite_tac [GSYM wordsTheory.word_add_n2w] >>
  SPEC_TAC (``n2w (2 * q) : word32``, ``Q : word32``) >> SPEC_TAC (``n2w (2 * tb) : word32``, ``T0 : word32``) >>
  SPEC_TAC (``n2w (8 * k) : word32``, ``K0 : word32``) >> rpt gen_tac >>
  rewrite_tac [wordsTheory.WORD_SUB_PLUS] >> simp_tac (srw_ss() ++ wordsLib.WORD_ss) []
QED


Theorem tab_tgt:
  (base:word32) + n2w (2 * tb) + n2w (8 * k) + 6w + (n2w (2 * l) - n2w (2 * tb + 8 * k + 6)) = base + n2w (2 * l)
Proof
  rewrite_tac [GSYM wordsTheory.word_add_n2w] >>
  SPEC_TAC (``n2w (2 * l) : word32``, ``L0 : word32``) >> SPEC_TAC (``n2w (2 * tb) : word32``, ``T0 : word32``) >>
  SPEC_TAC (``n2w (8 * k) : word32``, ``K0 : word32``) >> rpt gen_tac >>
  rewrite_tac [wordsTheory.WORD_SUB_PLUS] >> simp_tac (srw_ss() ++ wordsLib.WORD_ss) []
QED


Theorem jr_post:
  fetch p s.pc = SOME (Jr a) /\ a < 16 /\ jr_tab p base loc tb ts /\
  blk_pre p base loc s ts (jr_blk (loc s.pc) s.pc x tb a p.code_len) ==> tpost fo host p base loc x s w ts
Proof
  rw [blk_pre_def] >>
  `p.code_len < 2 ** 32` by fs [jr_tab_def] >>
  qabbrev_tac `q = jr_q (loc s.pc) s.pc x a p.code_len` >>
  qabbrev_tac `g = guarded (loc s.pc) s.pc x (jr_chk_ops a p.code_len) [] q` >>
  `q = loc s.pc + LENGTH g` by (simp [Abbr `q`, Abbr `g`, jr_q_def] >> once_rewrite_tac [guarded_len_t] >> rewrite_tac []) >>
  `code_at ts.mem ts.pc g /\ code_at ts.mem (base + n2w (2 * q)) [TLdr 0w 7w (n2w (2 * a))] /\
   code_at ts.mem (base + n2w (2 * (q + 1))) (jr_disp7 (n2w (2 * tb) - n2w (2 * q + 24)))`
    by (qpat_x_assum `code_at _ _ (jr_blk _ _ _ _ _ _)` mp_tac >>
        rewrite_tac [jr_blk_def, code_at_append, listTheory.LENGTH_APPEND, listTheory.LENGTH] >>
        qpat_x_assum `Abbrev (q = _)` (fn th => rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)] >> assume_tac th) >>
        qpat_x_assum `Abbrev (g = _)` (fn th => rewrite_tac [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)] >> assume_tac th) >>
        qpat_x_assum `q = _` (fn th => rewrite_tac [th] >> assume_tac th) >> qpat_x_assum `ts.pc = _` SUBST1_TAC >>
        simp_tac (srw_ss()) [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]) >>
  `thumb_regs s ts /\ aligned 2 (ts.r 7w)` by fs [trel_def] >>
  `code_at ts.mem ts.pc (jr_chk_ops a p.code_len)`
    by (qpat_x_assum `code_at _ _ g` mp_tac >> simp [Abbr `g`, guarded_def, code_at_append] >> metis_tac []) >>
  qspecl_then [`a`, `p.code_len`, `s`, `ts`] mp_tac (Q.GENL [`a`, `n`, `s`, `ts`] jr_check) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `LENGTH (jr_blk (loc s.pc) s.pc x tb a p.code_len) = LENGTH g + 11`
    by simp [Abbr `g`, Abbr `q`, jr_blk_def, jr_disp7_def, li7_len] >>
  qspecl_then [`p`, `s`, `ts`, `base`, `loc s.pc`, `s.pc`, `x`, `jr_chk_ops a p.code_len`, `[]`, `q`,
               `w2n (s.regs a) < p.code_len`, `s`]
    mp_tac (Q.GENL [`p`, `s`, `ts`, `base`, `h`, `i`, `x`, `test`, `body`, `t`, `ok`, `s'`] guarded_correct) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (fs [Abbr `g`] >> NO_TAC) >> TRY (rw [body_nil] >> NO_TAC) >>
      irule tsafe_mono >> qexists_tac `2 * LENGTH (jr_blk (loc s.pc) s.pc x tb a p.code_len) + 512` >>
      conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
      qpat_x_assum `LENGTH (jr_blk _ _ _ _ _ _) = _` SUBST1_TAC >> qunabbrev_tac `g` >> decide_tac) >>
  strip_tac >> reverse (Cases_on `w2n (s.regs a) < p.code_len /\ 1 <= s.fuel`) >>
  qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac
  >- (irule post_hand >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> qexists_tac `ts'` >> asm_rewrite_tac []) >>
  qabbrev_tac `off = n2w (2 * tb) - n2w (2 * q + 24) : word32` >>
  `ts.pc + n2w (2 * LENGTH g) = base + n2w (2 * q)`
    by (asm_rewrite_tac [] >> simp_tac (srw_ss()) [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]) >>
  `tsafe p ts (base + n2w (2 * q)) (22 + 512)`
    by (qpat_x_assum `_ = base + n2w (2 * q)` (SUBST1_TAC o SYM) >> irule tsafe_mono >>
        qexists_tac `2 * LENGTH (jr_blk (loc s.pc) s.pc x tb a p.code_len) + 512 - 2 * LENGTH g` >>
        conj_tac >- (asm_rewrite_tac [] >> decide_tac) >>
        irule tsafe_sub >> conj_tac >- (asm_rewrite_tac [] >> decide_tac) >> qexists_tac `ts` >> asm_rewrite_tac []) >>
  `code_at ts.mem (base + n2w (2 * q)) ([TLdr 0w 7w (n2w (2 * a))] ++ jr_disp7 off)`
    by (rewrite_tac [code_at_append, listTheory.LENGTH] >> conj_tac >- first_assum ACCEPT_TAC >>
        qpat_x_assum `code_at _ (base + n2w (2 * (q + 1))) _` mp_tac >>
        simp_tac (srw_ss()) [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]) >>
  `code_at ts'.mem ts'.pc ([TLdr 0w 7w (n2w (2 * a))] ++ jr_disp7 off)`
    by (qpat_x_assum `ts'.pc = _` SUBST1_TAC >> qpat_x_assum `code_at ts.mem (base + n2w (2 * q)) (_ ++ _)` mp_tac >>
        qpat_x_assum `q = _` (fn th => rewrite_tac [GSYM th] >> assume_tac th) >>
        match_mp_tac (DECIDE ``(a <=> b) ==> b ==> a``) >> irule tsafe_keep >> qexists_tac `22 + 512` >>
        asm_rewrite_tac [listTheory.LENGTH_APPEND, listTheory.LENGTH, jr_disp7_def, li7_len] >> simp [] >>
        qexists_tac `p` >> conj_tac >- first_assum ACCEPT_TAC >>
        qpat_x_assum `q = _` (fn th => rewrite_tac [GSYM th] >> assume_tac th) >>
        qpat_x_assum `tsafe _ _ (base + _) _` mp_tac >> simp_tac arith_ss []) >>
  `thumb_regs (s with fuel := s.fuel - 1) ts' /\ aligned 2 (ts'.r 7w)` by fs [trel_def] >>
  `code_at ts'.mem ts'.pc [TLdr 0w 7w (n2w (2 * a))] /\ code_at ts'.mem (ts'.pc + 2w) (jr_disp7 off)`
    by (qpat_x_assum `code_at ts'.mem ts'.pc (_ ++ _)` mp_tac >> rewrite_tac [code_at_append, listTheory.LENGTH] >> simp []) >>
  qspecl_then [`a`, `s with fuel := s.fuel - 1`, `ts'`] mp_tac (Q.GENL [`a`, `s`, `ts`] ldr_reg) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qabbrev_tac `t4 = trun [TLdr 0w 7w (n2w (2 * a))] ts'` >>
  `t4.r 0w = n2w (w2n (s.regs a))` by (asm_rewrite_tac [] >> simp [] >> irule low_w >> fs []) >>
  `code_at t4.mem t4.pc (jr_disp7 off)` by (qpat_x_assum `code_at ts'.mem (ts'.pc + 2w) _` mp_tac >> asm_rewrite_tac []) >>
  qspecl_then [`t4`, `off`, `w2n (s.regs a)`] mp_tac (Q.GENL [`ts`, `off`, `k`] jr_disp7_block) >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qabbrev_tac `t5 = trun (jr_disp7 off) t4` >>
  qabbrev_tac `k = w2n (s.regs a)` >>
  `t5.pc = base + n2w (2 * tb) + n2w (8 * k)`
    by (asm_rewrite_tac [] >> qunabbrev_tac `off` >>
        qpat_x_assum `q = _` (fn th => rewrite_tac [GSYM th] >> assume_tac th) >>
        rewrite_tac [tab_addr] >> irule (CONJUNCT1 (UNDISCH entry_al) |> DISCH_ALL) >> fs [jr_tab_def]) >>
  `jr_tab p base loc tb ts'` by metis_tac [tab_keep] >>
  `k < p.code_len` by fs [Abbr `k`] >>
  qpat_x_assum `jr_tab p base loc tb ts'` (strip_assume_tac o REWRITE_RULE [jr_tab_def, table_at_def]) >>
  pop_assum (qspec_then `k` mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  `t5.mem = ts'.mem` by asm_rewrite_tac [] >>
  qspecl_then [`t5`, `EL k (GENLIST (\j. n2w (2 * loc j) - n2w (2 * tb + 8 * j + 6)) p.code_len) : word32`]
    mp_tac (Q.GENL [`ts`, `e`] jr_entry) >>
  impl_tac >- (asm_rewrite_tac [] >> metis_tac [entry_al]) >> strip_tac >>
  qabbrev_tac `t6 = trun entry_ops t5` >>
  `t6.pc = base + n2w (2 * loc k)`
    by (`t5.pc + 6w + EL k (GENLIST (\j. n2w (2 * loc j) - n2w (2 * tb + 8 * j + 6)) p.code_len) = base + n2w (2 * loc k)`
          by (qpat_x_assum `t5.pc = _` SUBST1_TAC >> asm_simp_tac std_ss [listTheory.EL_GENLIST, tab_tgt]) >>
        asm_rewrite_tac [] >> irule even_and >> first_assum ACCEPT_TAC) >>
`?s''. exec fo host p (s with fuel := s.fuel - 1) w (Jr a) = (s'', w) /\ s''.regs = s.regs /\ s''.mem = s.mem /\
         s''.fuel = s.fuel - 1 /\ s''.pc = k /\ s''.stat = Running`
    by (qunabbrev_tac `k` >> rw [exec_def, goto_def, LET_THM]) >>
  `t6.mem = ts'.mem /\ t6.r 6w = ts'.r 6w /\ t6.r 7w = ts'.r 7w /\ t6.h = ts'.h` by asm_rewrite_tac [] >>
  `treach ts t6`
    by (irule treach_trans >> qexists_tac `ts'` >> asm_rewrite_tac [] >>
        irule treach_trans >> qexists_tac `t4` >> conj_tac >- (qunabbrev_tac `t4` >> irule truns_reach >> first_assum ACCEPT_TAC) >>
        irule treach_trans >> qexists_tac `t5` >> conj_tac >- (qunabbrev_tac `t5` >> irule truns_reach >> first_assum ACCEPT_TAC) >>
        qunabbrev_tac `t6` >> irule truns_reach >> first_assum ACCEPT_TAC) >>
  `twrites p ts t6` by (irule twrites_trans >> qexists_tac `ts'` >> asm_rewrite_tac [twrites_def]) >>
  `trel p (s with fuel := s.fuel - 1) t6`
    by (qpat_x_assum `trel _ (s with fuel := _) ts'` mp_tac >> rewrite_tac [trel_def, thumb_regs_def, mem_ok_def] >>
        asm_rewrite_tac []) >>
  irule post_go >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (fs [] >> NO_TAC) >>
  qexists_tac `Jr a` >> qexists_tac `s''` >> qexists_tac `t6` >> asm_rewrite_tac [] >>
  qpat_x_assum `trel _ (s with fuel := _) t6` mp_tac >> match_mp_tac (DECIDE ``(a <=> b) ==> a ==> b``) >>
  irule trel_cong >> simp []
QED

(* ---- The block of a pc ---- *)

(* The instructions the backend runs itself; the rest hand over. *)
Definition ok_t_def:
  ok_t n i ins <=>
    case ins of
    | Li a imm => a < 16 /\ i + 1 < n
    | Mov a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Ext f a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ i + 1 < n
    | Load wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Store wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Jmp t => t < n
    | Bnz a t => a < 16 /\ t < n /\ i + 1 < n
    | Jr a => a < 16
    | Jal a t => a < 16 /\ t < n /\ i + 1 < 2 ** 31
    | _ => F
End

(* loc: each pc's place in halfwords from the code's base; x: the exit's. *)
Definition tblk_def:
  tblk loc x tb n h i ins =
    case ins of
    | Li a imm => simple h i x (li_tcode a imm) (loc (i + 1))
    | Mov a b => simple h i x (mov_tcode a b) (loc (i + 1))
    | Ext f a b => simple h i x (ext_tcode f a b) (loc (i + 1))
    | Alu f a b c => simple h i x (THE (alu_tcode f a b c)) (loc (i + 1))
    | Sel a b c d => simple h i x (sel_tcode a b c d) (loc (i + 1))
    | Load wd a b imm => guarded h i x (check_ops b imm (width_bytes wd)) (load_tcode wd a b imm) (loc (i + 1))
    | Store wd a b imm => guarded h i x (check_ops b imm (width_bytes wd)) (store_tcode wd a b imm) (loc (i + 1))
    | Jmp t => simple h i x [] (loc t)
    | Bnz a t => bnz_blk h i x a (loc t) (loc (i + 1))
    | Jr a => jr_blk h i x tb a n
    | Jal a t => simple h i x (li_tcode a (n2w (i + 1))) (loc t)
    | _ => hand_to h i x
End

Definition tblock_def:
  tblock loc x tb p i =
    case fetch p i of
    | SOME ins => if ok_t p.code_len i ins then tblk loc x tb p.code_len (loc i) i ins else hand_to (loc i) i x
    | NONE => hand_to (loc i) i x
End

(* Each block runs its pc's instruction and arrives at the next block, or hands over with the VM's state as it was. *)
Theorem block_correct:
  blk_pre p base loc s ts (tblock loc x tb p s.pc) /\ jr_tab p base loc tb ts ==> tpost fo host p base loc x s w ts
Proof
  strip_tac >> Cases_on `fetch p s.pc` >- (fs [tblock_def] >> metis_tac [hand_post]) >>
  rename1 `fetch p s.pc = SOME ins` >>
  reverse (Cases_on `ok_t p.code_len s.pc ins`) >- (fs [tblock_def] >> metis_tac [hand_post]) >>
  `blk_pre p base loc s ts (tblk loc x tb p.code_len (loc s.pc) s.pc ins)` by fs [tblock_def] >>
  Cases_on `ins` >> fs [ok_t_def, tblk_def] >|
  map (fn th => metis_tac [SIMP_RULE arith_ss [] th])
    [li_post, mov_post, ext_post, alu_post, sel_post, load_post, store_post, jmp_post, bnz_post, jal_post, jr_post]
QED
