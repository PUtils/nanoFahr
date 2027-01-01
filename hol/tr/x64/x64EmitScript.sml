(* Backend B on x86-64 (docs/design/translator.md): the bytes of the function for a program, to be written out and run.

   x64_bytes_eval is x64_bytes with the places of the blocks computed once (locs), so that evaluating it for a program costs about two
   passes over its blocks; emit/x64EmitLib.sml evaluates it for a .nfb file. x64_vloc is a choice of places for the VM's registers, the
   first ten in the ten registers of the pool and the other six in slots, and x64_vloc_ok says x64_run_correct holds for it. *)
Theory x64Emit
Ancestors
  list rich_list indexedLists machine ntlLoop x64Step x64Ops x64Block x64Loop x64Run
Libs
  wordsLib

(* chain with its existential as a case, so that evaluation decides it. *)
Theorem chain_compute:
  chain p [] h c = F /\
  chain p [q] h c = (q < p.code_len /\ fetch p q = SOME (Bnz c h) /\ q + 1 < p.code_len /\ h < p.code_len) /\
  chain p (q :: q' :: qs) h c =
    (q < p.code_len /\
     (case fetch p q of NONE => F | SOME ins => (straight ins /\ q' = q + 1) \/ ins = Jmp q') /\ chain p (q' :: qs) h c)
Proof
  rw [ntlLoopTheory.chain_def] >> Cases_on `fetch p q` >> simp []
QED

Definition x64_vloc_def:
  x64_vloc j = if j < 10 then LReg (EL j pool) else LSlot j
End

Triviality below16:
  !P. (!j. j < 16 ==> P j) <=> EVERY P (COUNT_LIST 16)
Proof
  simp [EVERY_MEM, MEM_COUNT_LIST]
QED

Triviality below16_2:
  !Q. (!i j. i < 16 /\ j < 16 /\ Q i j ==> i = j) <=>
      EVERY (\i. EVERY (\j. Q i j ==> i = j) (COUNT_LIST 16)) (COUNT_LIST 16)
Proof
  simp [EVERY_MEM, MEM_COUNT_LIST] >> metis_tac []
QED

Theorem x64_vloc_ok:
  vloc_ok x64_vloc
Proof
  rewrite_tac [vloc_ok_def, BETA_RULE (ISPEC ``\j. loc_ok (x64_vloc j)`` below16),
               BETA_RULE (ISPEC ``\i j. x64_vloc i = x64_vloc j`` below16_2)] >> EVAL_TAC
QED

Definition locs_def:
  locs (a : num) [] = [a] /\ locs a (x :: xs) = a :: locs (a + x) xs
End

Theorem locs_len:
  !xs a. LENGTH (locs a xs) = LENGTH xs + 1
Proof
  Induct >> simp [locs_def]
QED

Theorem locs_el:
  !xs a i. i <= LENGTH xs ==> EL i (locs a xs) = a + SUM (TAKE i xs)
Proof
  Induct >> simp [locs_def] >> rpt strip_tac >> Cases_on `i` >> simp [locs_def]
QED

Definition locf_def:
  locf vloc cov p l i = if i < LENGTH l then EL i l else bloc T vloc cov p i
End

Theorem locf_bloc:
  locf vloc cov p (locs (b_pos vloc p.code_len) (GENLIST (blen T vloc cov p) p.code_len)) = bloc T vloc cov p
Proof
  simp [FUN_EQ_THM, locf_def, locs_len] >> rpt strip_tac >> rw [] >>
  `x <= p.code_len` by decide_tac >> simp [locs_el, bloc_def, listTheory.TAKE_GENLIST, arithmeticTheory.MIN_DEF] >>
  Cases_on `x < p.code_len` >> simp [] >> `x = p.code_len` by decide_tac >> simp []
QED

Theorem x64_bytes_eval:
  x64_bytes T vloc cov p =
    let l = locf vloc cov p (locs (b_pos vloc p.code_len) (GENLIST (blen T vloc cov p) p.code_len)) in
      if l p.code_len < 2 ** 31 then
        shared vloc p p.code_len l ++ FLAT (GENLIST (\i. lblock vloc l cov p (l i) i) p.code_len)
      else shared vloc p 0 (K 0)
Proof
  rewrite_tac [locf_bloc, LET_THM] >> BETA_TAC >>
  `blk_bytes T vloc cov p = \i. lblock vloc (bloc T vloc cov p) cov p (bloc T vloc cov p i) i` by simp [FUN_EQ_THM, blk_bytes_def, xblock_def] >>
  asm_rewrite_tac [x64_bytes_def, fits_def] >> simp []
QED

(* Places chosen for a program: the VM registers in order, the first ten of the order in the pool, the rest in slots (by their own
   number, so that every slot is below 16). fib_order puts in the pool the nine registers bench/programs/fib.nfahr uses. *)
Definition vloc_by_def:
  vloc_by order j =
    if findi j order < 10 then LReg (EL (findi j order) pool) else LSlot j
End

Definition fib_order_def:
  fib_order = [0; 1; 2; 8; 10; 12; 13; 14; 15; 3; 4; 5; 6; 7; 9; 11] : num list
End

Theorem fib_vloc_ok:
  vloc_ok (vloc_by fib_order)
Proof
  rewrite_tac [vloc_ok_def, BETA_RULE (ISPEC ``\j. loc_ok (vloc_by fib_order j)`` below16),
               BETA_RULE (ISPEC ``\i j. vloc_by fib_order i = vloc_by fib_order j`` below16_2)] >> EVAL_TAC
QED
