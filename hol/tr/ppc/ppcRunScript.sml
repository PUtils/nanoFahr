(* Backend P, NTL to 32-bit PowerPC (docs/design/translator-ppc.md): the body of the function for a program, and what a run of it does.

   ppc_words is the body: the shared code first, which finds the block for the pc and calls vm_step for a hand-over; then the table
   of blocks; then a block for every pc. A program too large for the branches' reach gets the shared code alone, which then runs
   every instruction by vm_step. The body starts with the control block in r3 and vm_step's address in r4, and leaves by a branch to
   the word after it. The function around it, the prologue that saves the caller's registers r14 to r31 and the epilogue after the
   body that restores them and returns, is outside the model, which has no stwu, stmw or lmw.

   ppc_run_correct: a run of the body, with a control block that holds a machine state, reaches its end with one that holds the
   state the machine stops in and the world that leaves, and with r1, r2 and r13 as they were. It is for any program and any fuel.
   The steps are the model's own, PPC_NEXT. The one thing assumed is vm_call_ok: that a call of vm_step runs one machine step on the
   control block, under the platform's calling convention. *)
Theory ppcRun
Ancestors
  list rich_list machine theorems ppcOps ppcSl ppcStep ppcEnc ppcBlock ppcCode
Libs
  wordsLib blastLib

val upd = combinTheory.APPLY_UPDATE_THM;

(* ---- The shared code ----

   r31 holds the control block, r29 vm_step, r26 the address of position 3, which the table's offsets count from. The control block
   is hol/vm's, each field a big-endian 64-bit word: the pc at 0, the fuel at 8, the status at 16, the halt value at 24, and the
   addresses of the registers, at 32, and of the memory, at 40, the low word of each the address. *)

(* 0: the control block and vm_step to their registers; r26 from a bl to the next word. *)
Definition enter_code_def:
  enter_code = [Por rk 3w 3w; Por rfn 4w 4w; Pbl 1w; Pmflr rtab]
End

(* 4: out, to l, when the status is not Running (0). *)
Definition status_code_def:
  status_code (l : num) = [Plwz t0 16w rk; Plwz t1 20w rk; Por t0 t0 t1; Pcmpwi t0 0w; bc_to 12w 2w 8 10; b_to 9 l]
End

(* 10: the register block's address, the fuel and the pc; to the hand-over's call, 33, unless the pc is below n. *)
Definition reload_code_def:
  reload_code (n : num) =
    [Plwz rr 36w rk; Plwz rfh 8w rk; Plwz rfl 12w rk; Plwz t0 0w rk; Plwz t1 4w rk] ++ li32 t2 (n2w n) ++
    [Pcmpwi t0 0w; bc_to 4w 2w 18 33; Pcmplw t1 t2; bc_to 4w 0w 20 33]
End

(* 21: to the block of pc t1, by the table at 37. *)
Definition jump_code_def:
  jump_code = [Padd t1 t1 t1; Padd t1 t1 t1; Padd t1 t1 rtab; Plwz t2 136w t1; Padd t2 t2 rtab; Pmtctr t2; Pbctr]
End

(* 28, the blocks' hand-over, with the pc in t0: the pc and the fuel back to the control block. *)
Definition hand_code_def:
  hand_code = [Paddi t1 0w 0w; Pstw t1 0w rk; Pstw t0 4w rk; Pstw rfh 8w rk; Pstw rfl 12w rk]
End

(* 33: the call of vm_step, and back to the status. *)
Definition call_code_def:
  call_code = [Por 3w rk rk; Pmtctr rfn; Pbctrl; b_to 36 4]
End

Definition shared_def:
  shared n l = enter_code ++ status_code l ++ reload_code n ++ jump_code ++ hand_code ++ call_code
End

(* ---- The body ---- *)

Definition blen_def:
  blen p i = LENGTH (block (K 0) 28 p 0 i)
End

(* Where the block for pc i starts: after the shared code and the table. *)
Definition loc_def:
  loc p i = 37 + p.code_len + SUM (GENLIST (blen p) i)
End

(* Whether every branch reaches. *)
Definition fits_def:
  fits p <=> loc p p.code_len < 2 ** 23
End

(* Entry i of the table: the offset of block i from position 3. *)
Definition tab_def:
  tab p i : word32 = n2w (4 * (loc p i - 3))
End

Definition blk_words_def:
  blk_words p i = MAP enc (block (loc p) 28 p (loc p i) i)
End

Definition ppc_words_def:
  ppc_words p =
    if fits p then
      MAP enc (shared p.code_len (loc p p.code_len)) ++ GENLIST (tab p) p.code_len ++ FLAT (GENLIST (blk_words p) p.code_len)
    else MAP enc (shared 0 37)
End

(* The pcs the shared code dispatches to a block. *)
Definition dn_def:
  dn p = if fits p then p.code_len else 0
End

(* ---- Memory ---- *)

Definition words_at_def:
  (words_at m a [] <=> T) /\
  (words_at m a (w :: ws) <=> word_at m a w /\ words_at m (a + 4w) ws)
End

Definition in_rng_def:
  in_rng (a : word32) n z <=> w2n (z - a) < n
End

Definition apart_def:
  apart a n b k <=> !z. ~(in_rng a n z /\ in_rng b k z)
End

(* A 64-bit word, big-endian: its high word at a, its low word at a + 4. *)
Definition dw_at_def:
  dw_at m (a : word32) (v : word64) <=> word_at m a ((63 >< 32) v) /\ word_at m (a + 4w) ((31 >< 0) v)
End

(* Where things are: the control block, the register block, the VM's memory and vm_step. *)
Datatype:
  pcx = <| ck : word32 ; cr : word32 ; cm : word32 ; cfn : word32 |>
End

(* The machine state s, as hol/vm's rep has it, with the status by its code sc; cb_rest is all of it but the pc and the fuel. *)
Definition cb_rest_def:
  cb_rest sc cx p s M <=>
    dw_at M (cx.ck + 16w) (sc s.stat) /\ (!v. s.stat = Halted v ==> dw_at M (cx.ck + 24w) v) /\
    dw_at M (cx.ck + 32w) (w2w cx.cr) /\ dw_at M (cx.ck + 40w) (w2w cx.cm) /\ dw_at M (cx.ck + 48w) (n2w p.mem_size) /\
    regs_in M cx.cr s.regs /\ !j. j < p.mem_size ==> M (cx.cm + n2w j) = SOME (s.mem j)
End

Definition cb_def:
  cb sc cx p s M <=>
    dw_at M cx.ck (n2w s.pc) /\ dw_at M (cx.ck + 8w) (n2w s.fuel) /\ cb_rest sc cx p s M /\
    s.pc < dimword (:64) /\ s.fuel < dimword (:64)
End

(* Addresses are aligned, nothing wraps, and nothing overlaps: the control block, the registers, the memory and the body. *)
Definition lay_ok_def:
  lay_ok cx p base (ws : word32 list) <=>
    al4 base /\ al4 cx.ck /\ al4 cx.cr /\ al4 cx.cfn /\
    w2n base + 4 * LENGTH ws < dimword (:32) /\ w2n cx.ck + 56 < dimword (:32) /\ w2n cx.cr + 128 < dimword (:32) /\
    apart cx.ck 56 cx.cr 128 /\ apart cx.ck 56 cx.cm p.mem_size /\ apart cx.ck 56 base (4 * LENGTH ws) /\
    apart cx.cr 128 cx.cm p.mem_size /\ apart cx.cr 128 base (4 * LENGTH ws) /\ apart cx.cm p.mem_size base (4 * LENGTH ws)
End

(* Inv is whatever else vm_step needs of memory, and it holds of any memory that differs only where the body writes: the pc and
   fuel in the control block, and the registers. *)
Definition inv_ok_def:
  inv_ok cx Inv <=> !M M'. Inv M /\ (!z. ~in_rng cx.ck 16 z /\ ~in_rng cx.cr 128 z ==> M' z = M z) ==> Inv M'
End

(* ---- Steps of the processor and of the host's world ---- *)

Definition sys_def:
  sys ext (a : ((ppc_reg -> word32) # (ppc_bit -> bool option) # (word32 -> word8 option)) # 'w) b <=>
    (pnext (FST a) (FST b) /\ SND b = SND a) \/ ext a b
End

Theorem sys_lift:
  RTC pnext x y ==> !w. RTC (sys ext) (x, w) (y, w)
Proof
  qid_spec_tac `y` >> qid_spec_tac `x` >> ho_match_mp_tac relationTheory.RTC_INDUCT >> rw [relationTheory.RTC_REFL] >>
  irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `(x', w)` >> simp [sys_def]
QED

Theorem sys_trans:
  RTC (sys ext) a b /\ RTC (sys ext) b c ==> RTC (sys ext) a c
Proof
  metis_tac [relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED

Theorem sys_preach:
  preach (g, st, m) g' m' ==> ?st'. RTC (sys ext) ((g, st, m), w) ((g', st', m'), w)
Proof
  rw [preach_def] >> metis_tac [sys_lift]
QED

(* The registers a call may change, under the PowerPC EABI, and those the body and its calls may change. *)
Definition volat_def:
  volat = [0w; 3w; 4w; 5w; 6w; 7w; 8w; 9w; 10w; 11w; 12w] : word5 list
End

Definition clob_def:
  clob = volat ++ GENLIST (\j. n2w (14 + j)) 18 : word5 list
End

(* The assumption. From a call with the control block holding a running state s, the processor and the world reach the return with
   it holding the state one step leaves, and the world that step leaves; the registers the convention keeps are kept, and so is the
   body. *)
Definition vm_call_ok_def:
  vm_call_ok ext sc fo host cx p base ws Inv <=>
    !g st m s (w : 'w).
      cb sc cx p s m /\ s.stat = Running /\ Inv m /\ words_at m base ws /\ g PPC_PC = cx.cfn /\ g (PPC_IR 3w) = cx.ck /\
      al4 (g PPC_LR) ==>
      ?g' st' m'. RTC (sys ext) ((g, st, m), w) ((g', st', m'), SND (step fo host p s w)) /\ g' PPC_PC = g PPC_LR /\
                  kept volat g g' /\ cb sc cx p (FST (step fo host p s w)) m' /\ Inv m' /\
                  !z. in_rng base (4 * LENGTH ws) z ==> m' z = m z
End

(* ---- Memory facts ---- *)

Theorem code_words:
  !is a. code_at m a is <=> words_at m a (MAP enc is)
Proof
  Induct >> simp [code_at_def, words_at_def]
QED

Theorem words_append:
  !xs a. words_at m a (xs ++ ys) <=> words_at m a xs /\ words_at m (a + n2w (4 * LENGTH xs)) ys
Proof
  Induct >> simp [words_at_def] >> rpt gen_tac >>
  `a + 4w + n2w (4 * LENGTH xs) = a + n2w (4 * SUC (LENGTH xs))`
    by simp [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  pop_assum (SUBST1_TAC o SYM) >> rewrite_tac [CONJ_ASSOC] >>
  `a + n2w (4 * LENGTH xs) + 4w = a + 4w + n2w (4 * LENGTH xs)` by metis_tac [wordsTheory.WORD_ADD_ASSOC, wordsTheory.WORD_ADD_COMM] >>
  asm_rewrite_tac []
QED

Theorem words_el:
  !ws a j. words_at m a ws /\ j < LENGTH ws ==> word_at m (a + n2w (4 * j)) (EL j ws)
Proof
  Induct >> simp [words_at_def] >> rpt strip_tac >> Cases_on `j` >> fs [] >>
  first_x_assum drule_all >>
  `a + 4w + n2w (4 * n) = a + n2w (4 * SUC n)`
    by simp [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >> simp []
QED

Theorem word_frame:
  word_at m a v /\ (!j. j < 4 ==> m' (a + n2w j) = m (a + n2w j)) ==> word_at m' a v
Proof
  rw [word_at_def] >> first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >>
  first_assum (qspec_then `2` mp_tac) >> first_x_assum (qspec_then `3` mp_tac) >> simp []
QED

Theorem words_frame:
  !ws a. words_at m a ws /\ (!j. j < 4 * LENGTH ws ==> m' (a + n2w j) = m (a + n2w j)) ==> words_at m' a ws
Proof
  Induct >> simp [words_at_def] >> rpt strip_tac
  >- (irule word_frame >> qexists_tac `m` >> rpt strip_tac >> fs [] >> first_x_assum (qspec_then `j` mp_tac) >> simp [])
  >> first_x_assum irule >> simp [] >> rpt strip_tac >>
  `a + n2w j + 4w = a + n2w (j + 4)` by simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  asm_rewrite_tac [] >> first_x_assum (qspec_then `j + 4` mp_tac) >> simp [arithmeticTheory.MULT_SUC]
QED

Theorem in_rng_at:
  q < n ==> in_rng a n (a + n2w q)
Proof
  rw [in_rng_def] >> irule arithmeticTheory.LESS_EQ_LESS_TRANS >> qexists_tac `q` >> simp [arithmeticTheory.MOD_LESS_EQ]
QED

Theorem not_in_rng:
  n <= q /\ q < dimword (:32) ==> ~in_rng a n (a + n2w q)
Proof
  rw [in_rng_def]
QED

Theorem apart_sub:
  apart a n b k /\ n' <= n /\ k' <= k ==> apart a n' b k'
Proof
  rw [apart_def, in_rng_def] >> first_x_assum (qspec_then `z` mp_tac) >> simp []
QED

Theorem apart_sym:
  apart a n b k ==> apart b k a n
Proof
  rw [apart_def] >> metis_tac []
QED

(* What a write outside a range leaves of a range apart from it. *)
Theorem out_apart:
  apart a n b k /\ j < k /\ (!z. ~in_rng a n z ==> m' z = m z) ==> m' (b + n2w j) = m (b + n2w j)
Proof
  rw [apart_def] >> first_x_assum irule >> metis_tac [in_rng_at]
QED

Theorem word_out:
  word_at m (b + n2w o') v /\ o' + 4 <= k /\ apart a n b k /\ (!z. ~in_rng a n z ==> m' z = m z) ==>
  word_at m' (b + n2w o') v
Proof
  strip_tac >> irule word_frame >> qexists_tac `m` >> reverse conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
  `b + n2w o' + n2w j = b + n2w (o' + j)` by simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  pop_assum SUBST1_TAC >> `o' + j < k` by decide_tac >> metis_tac [out_apart]
QED

Theorem dw_out:
  dw_at m (b + n2w o') v /\ o' + 8 <= k /\ apart a n b k /\ (!z. ~in_rng a n z ==> m' z = m z) ==>
  dw_at m' (b + n2w o') v
Proof
  rw [dw_at_def] >- (`o' + 4 <= k` by decide_tac >> metis_tac [word_out]) >>
  `b + n2w o' + 4w = b + n2w (o' + 4)` by simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  fs [] >> `o' + 4 + 4 <= k` by decide_tac >> metis_tac [word_out]
QED

Theorem regs_out:
  regs_in m r rg /\ apart a n r 128 /\ (!z. ~in_rng a n z ==> m' z = m z) ==> regs_in m' r rg
Proof
  rw [regs_in_def] >> first_x_assum drule >> strip_tac >> `8 * j + 4 <= 128 /\ 8 * j + 4 + 4 <= 128` by decide_tac >>
  metis_tac [word_out]
QED

Theorem mem_out:
  (!j. j < sz ==> m (c + n2w j) = SOME (f j)) /\ apart a n c sz /\ (!z. ~in_rng a n z ==> m' z = m z) ==>
  !j. j < sz ==> m' (c + n2w j) = SOME (f j)
Proof
  rpt strip_tac >> `m' (c + n2w j) = m (c + n2w j)` by (irule out_apart >> metis_tac []) >> simp []
QED

Theorem code_out:
  words_at m base ws /\ apart a n base (4 * LENGTH ws) /\ (!z. ~in_rng a n z ==> m' z = m z) ==> words_at m' base ws
Proof
  strip_tac >> irule words_frame >> qexists_tac `m` >> simp [] >> rpt strip_tac >> metis_tac [out_apart]
QED

(* The blocks write the register block only, and keep the rest of the control block. *)
Theorem block_frame:
  (!x. (!q. q < 128 ==> x <> r + n2w q) ==> m' x = m x) ==> !z. ~in_rng r 128 z ==> m' z = m z
Proof
  metis_tac [in_rng_at]
QED

Theorem out_apart_c:
  apart a n b k /\ j < k /\ (!z. ~in_rng a n z ==> m' z = m z) ==> m' (n2w j + b) = m (n2w j + b)
Proof
  metis_tac [out_apart, wordsTheory.WORD_ADD_COMM]
QED

Theorem cb_rest_regs:
  cb_rest sc cx p s M /\ lay_ok cx p base ws /\ (!z. ~in_rng cx.cr 128 z ==> M' z = M z) /\ regs_in M' cx.cr s'.regs /\
  s'.stat = s.stat /\ s'.mem = s.mem ==> cb_rest sc cx p s' M'
Proof
  rw [cb_rest_def, lay_ok_def] >> `apart cx.cr 128 cx.ck 56` by metis_tac [apart_sym] >>
  TRY (irule (Q.INST [`k` |-> `56`, `a` |-> `cx.cr`, `n` |-> `128`] dw_out) >> simp [] >> qexistsl_tac [`cx`, `M`] >> simp [] >> NO_TAC) >>
  metis_tac [out_apart, out_apart_c]
QED

(* ---- The layout of the body ---- *)

Theorem block_len:
  LENGTH (block lc hs p h i) = LENGTH (block lc' hs' p h' i)
Proof
  simp [block_def] >> Cases_on `fetch p i` >> simp [stub_def, li32_def] >> rw [fuel_code_def] >> metis_tac [ins_len]
QED

Theorem flat_split[local]:
  !n i. i < n ==> ?rest. FLAT (GENLIST f n) = FLAT (GENLIST f i) ++ f i ++ rest
Proof
  Induct >> rw [GENLIST, SNOC_APPEND, FLAT_APPEND] >> Cases_on `i = n` >> fs [] >>
  `i < n` by decide_tac >> res_tac >> qexists_tac `rest ++ f n` >> simp []
QED

Theorem flat_len[local]:
  !n. LENGTH (FLAT (GENLIST f n)) = SUM (GENLIST (\i. LENGTH (f i)) n)
Proof
  Induct >> simp [GENLIST, SNOC_APPEND, FLAT_APPEND, SUM_APPEND]
QED

Theorem sum_mono[local]:
  !n i. i < n ==> SUM (GENLIST f i) + f i <= SUM (GENLIST f n)
Proof
  Induct >> rw [GENLIST, SUM_SNOC] >> Cases_on `i = n` >> fs [] >> `i < n` by decide_tac >> res_tac >> decide_tac
QED

Theorem blk_len[local]:
  (\i. LENGTH (blk_words p i)) = blen p
Proof
  rw [FUN_EQ_THM, blk_words_def, blen_def] >> metis_tac [block_len]
QED

Theorem shared_len:
  LENGTH (shared n l) = 37
Proof
  simp [shared_def, enter_code_def, status_code_def, reload_code_def, jump_code_def, hand_code_def, call_code_def, li32_def]
QED

Theorem words_len:
  LENGTH (ppc_words p) = if fits p then loc p p.code_len else 37
Proof
  rw [ppc_words_def, shared_len, loc_def, flat_len, blk_len]
QED

Theorem words_small:
  LENGTH (ppc_words p) < 2 ** 23
Proof
  rw [words_len] >> fs [fits_def]
QED

Theorem words_shared:
  ?rest. ppc_words p = MAP enc (shared (dn p) (LENGTH (ppc_words p))) ++ rest
Proof
  Cases_on `fits p` >> simp [words_len, dn_def] >> simp [ppc_words_def]
QED

Theorem loc_bounds:
  fits p /\ i < p.code_len ==>
  37 + p.code_len <= loc p i /\ loc p i + blen p i <= loc p p.code_len /\ loc p p.code_len < 2 ** 23
Proof
  strip_tac >> fs [fits_def, loc_def] >> `SUM (GENLIST (blen p) i) + blen p i <= SUM (GENLIST (blen p) p.code_len)`
    by metis_tac [sum_mono] >> decide_tac
QED

Theorem words_tab:
  fits p /\ i < p.code_len ==> EL (37 + i) (ppc_words p) = tab p i
Proof
  rw [ppc_words_def, EL_APPEND_EQN, shared_len]
QED

Theorem words_block:
  fits p /\ i < p.code_len ==>
  ?a rest. ppc_words p = a ++ MAP enc (block (loc p) 28 p (loc p i) i) ++ rest /\ LENGTH a = loc p i
Proof
  rw [ppc_words_def] >>
  `?rest. FLAT (GENLIST (blk_words p) p.code_len) = FLAT (GENLIST (blk_words p) i) ++ blk_words p i ++ rest`
    by metis_tac [flat_split] >>
  qexistsl_tac [`MAP enc (shared p.code_len (loc p p.code_len)) ++ GENLIST (tab p) p.code_len ++
                 FLAT (GENLIST (blk_words p) i)`, `rest`] >>
  asm_rewrite_tac [GSYM blk_words_def] >> simp [shared_len, flat_len, blk_len, loc_def]
QED

(* The body's bytes, as the blocks' lemmas want them protected. *)
Theorem prot_at:
  h + k <= L /\ w2n base + 4 * L < dimword (:32) ==> prot_rng (in_rng base (4 * L)) (at base h) (4 * k)
Proof
  rw [prot_rng_def, in_rng_def, at_def] >> `j + 4 * h < 4294967296` by fs [] >>
  simp [wordsTheory.word_add_n2w]
QED

Theorem words_code:
  words_at m base (a ++ MAP enc is ++ rest) ==> code_at m (at base (LENGTH a)) is
Proof
  rw [words_append, code_words, at_def]
QED

(* ---- Runs of the machine ---- *)

Theorem run_add:
  !m n s w. run fo host (m + n) p s w = let (s', w') = run fo host m p s w in run fo host n p s' w'
Proof
  Induct >> simp [run_def, arithmeticTheory.ADD_CLAUSES] >> rpt gen_tac >> pairarg_tac >> simp []
QED

Theorem run_1r[local]:
  run fo host 1 p s w = step fo host p s w
Proof
  rewrite_tac [arithmeticTheory.ONE, run_def] >> Cases_on `step fo host p s w` >> simp [run_def]
QED

Theorem run_long:
  s.fuel < n ==> run fo host n p s w = run fo host (SUC s.fuel) p s w
Proof
  strip_tac >> `?d. n = SUC s.fuel + d` by (qexists_tac `n - SUC s.fuel` >> decide_tac) >> asm_rewrite_tac [run_add] >>
  Cases_on `run fo host (SUC s.fuel) p s w` >> simp [] >>
  `q.stat <> Running` by metis_tac [termination, pairTheory.FST] >> simp [run_stopped]
QED

Theorem run_fuel[local]:
  !j s w s' w'. run fo host j p s w = (s', w') /\ s'.stat = Running ==> s'.fuel + j <= s.fuel
Proof
  Induct >> rw [run_def] >> pairarg_tac >> fs [] >>
  `s.stat = Running` by (CCONTR_TAC >> fs [step_stopped] >> gvs [run_stopped]) >>
  `s''.stat = Running` by (CCONTR_TAC >> fs [run_stopped] >> gvs []) >>
  res_tac >>
  `0 < step_cost p s.pc` by (rw [step_cost_def] >> CASE_TAC >> simp [cost_def, opcode_cost_def]) >>
  `step_cost p s.pc <= s.fuel` by (CCONTR_TAC >> fs [step_def, arithmeticTheory.NOT_LESS_EQUAL] >> gvs []) >>
  `s''.fuel = s.fuel - step_cost p s.pc` by metis_tac [fuel_decreases, pairTheory.FST] >> decide_tac
QED

(* ---- One instruction after another ---- *)

Theorem al4_lit:
  al4 x /\ c MOD 4 = 0 ==> al4 (x + n2w c)
Proof
  strip_tac >> `c = 4 * (c DIV 4)` by (mp_tac (Q.SPEC `c` (MATCH_MP arithmeticTheory.DIVISION (DECIDE ``0 < 4n``))) >> simp []) >>
  pop_assum SUBST1_TAC >> irule al4_add >> simp [al4_n2w4]
QED

Theorem at_lit:
  c MOD 4 = 0 ==> at base h + n2w c = at base (h + c DIV 4)
Proof
  strip_tac >> `c = 4 * (c DIV 4)` by (mp_tac (Q.SPEC `c` (MATCH_MP arithmeticTheory.DIVISION (DECIDE ``0 < 4n``))) >> simp []) >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >> rewrite_tac [at_add] >>
  AP_TERM_TAC >> AP_TERM_TAC >> simp [arithmeticTheory.MULT_DIV, arithmeticTheory.MULT_COMM]
QED

Theorem sw14_small:
  n < 8192 ==> sw2sw (n2w n : 14 word) : word32 = n2w n
Proof
  strip_tac >> `!x : word32. x <+ 0x2000w ==> sw2sw (w2w x : 14 word) = x` by (rpt strip_tac >> FULL_BBLAST_TAC) >>
  pop_assum (qspec_then `n2w n` mp_tac) >> impl_tac >- fs [wordsTheory.WORD_LO] >>
  `w2w (n2w n : word32) = n2w n : 14 word` by (rw [wordsTheory.w2w_def] >> `n < dimword (:32)` by fs [] >> simp []) >>
  simp []
QED

Theorem exec_lwz_get:
  al4 (ea r a k) /\ mapped m (ea r a k) ==>
  ppc_exec_instr ii (Plwz d k a) (r, st, m) =
  SOME ((), ((PPC_PC =+ r PPC_PC + 4w) ((PPC_IR d =+ get_word m (ea r a k)) r), st, m))
Proof
  rw [al4_def] >> irule exec_lwz >> simp [mapped_word_at]
QED

val regs = [rk_def, rr_def, rfn_def, rtab_def, rfh_def, rfl_def, t0_def, t1_def, t2_def, t3_def, t4_def];
val ss = [dec_ok_thms, exec_lwz_get, exec_stw, exec_b, exec_bl, exec_mflr, exec_mtctr, exec_bctr, exec_bctrl, exec_cmpwi,
          exec_cmplw, bc_cmp0, bc_cmp2, bcond4, bcond12, upd, ea_def, rz_def, sw16_small, sw14_small, at_lit, al4_lit, al4_at,
          alu_def];

fun pe tm = MATCH_MP_TAC (Q.SPEC tm preach_exec) >> asm_simp_tac (srw_ss ()) ss;
fun pa tm = MATCH_MP_TAC (Q.SPEC tm preach_alu2) >> asm_simp_tac (srw_ss ()) ss >> gen_tac;

(* ---- 0: in ---- *)

Theorem enter_run:
  g PPC_PC = at base 0 /\ al4 base /\ code_at m (at base 0) enter_code ==>
  ?g'. (!st. preach (g, st, m) g' m) /\ kept [rk; rfn; rtab] g g' /\ g' PPC_PC = at base 4 /\
       g' (PPC_IR rk) = g (PPC_IR 3w) /\ g' (PPC_IR rfn) = g (PPC_IR 4w) /\ g' (PPC_IR rtab) = at base 3
Proof
  rewrite_tac [enter_code_def, code_at_def] >> strip_tac >> fs (at_lit :: regs) >>
  qexists_tac `(PPC_PC =+ at base 4) ((PPC_IR 26w =+ at base 3) ((PPC_LR =+ at base 3)
                ((PPC_IR 29w =+ g (PPC_IR 4w)) ((PPC_IR 31w =+ g (PPC_IR 3w)) g))))` >>
  simp [kept_def, upd] >> rpt strip_tac >> TRY (rw [] >> fs [] >> NO_TAC) >>
  pa `Por 31w 3w 3w` >> pa `Por 29w 4w 4w` >> pe `Pbl 1w` >> pe `Pmflr 26w` >> irule preach_refl >> simp [FUN_EQ_THM, upd] >> rw []
QED

(* ---- 4: the status ---- *)

Theorem status_run:
  g PPC_PC = at base 4 /\ al4 base /\ code_at m (at base 4) (status_code l) /\ l < 2 ** 23 /\
  g (PPC_IR rk) = k /\ al4 k /\ dw_at m (k + 16w) v ==>
  ?g'. (!st. preach (g, st, m) g' m) /\ kept [t0; t1] g g' /\ g' PPC_PC = if v = 0w then at base 10 else at base l
Proof
  rewrite_tac [status_code_def, code_at_def, dw_at_def, bc_to_def] >> strip_tac >> imp_res_tac word_at_get >> fs (at_lit :: regs) >>
  qexists_tac `(PPC_PC =+ if v = 0w then at base 10 else at base l)
                ((PPC_IR 20w =+ (63 >< 32) v || (31 >< 0) v) ((PPC_IR 21w =+ (31 >< 0) v) ((PPC_IR 20w =+ (63 >< 32) v) g)))` >>
  simp [kept_def, upd] >> rpt strip_tac >> TRY (rw [] >> fs [] >> NO_TAC) >>
  `al4 (k + 16w) /\ al4 (k + 20w)` by simp [al4_lit] >>
  pe `Plwz 20w 16w 31w` >> pe `Plwz 21w 20w 31w` >> pa `Por 20w 20w 21w` >> pe `Pcmpwi 20w 0w` >> pe `Pbc 12w 2w 2w` >>
  `((63 >< 32) v || (31 >< 0) v = 0w : word32) <=> v = 0w` by BBLAST_TAC >> Cases_on `v = 0w` >> fs []
  >- (irule preach_refl >> simp [FUN_EQ_THM, upd] >> rw []) >>
  MATCH_MP_TAC (Q.INST [`h` |-> `9`, `t` |-> `l`] preach_b) >> simp [] >> rpt strip_tac >>
  irule preach_refl >> simp [FUN_EQ_THM, upd] >> rw []
QED

(* ---- 10: the VM's fuel and pc, and the dispatch ---- *)

Theorem preach_li32:
  g PPC_PC = at base h /\ al4 base /\ code_at m (at base h) (li32 d v) /\
  (!st1. preach ((PPC_PC =+ at base (h + 2)) ((PPC_IR d =+ v) g), st1, m) g' m') ==> preach (g, st, m) g' m'
Proof
  strip_tac >> MATCH_MP_TAC (Q.INST [`G1` |-> `(PPC_IR d =+ v) g`, `M1` |-> `m`, `is` |-> `li32 d v`, `prot` |-> `K T`] preach_sl) >>
  simp [alus_sl, li32_ok, run_sl_alus, li32_run, prot_rng_def, al4_at] >> fs [li32_def, at_add]
QED

Theorem pc_split:
  pc < dimword (:64) /\ n < 2 ** 32 ==>
  (((63 >< 32) (n2w pc : word64) = 0w : word32 /\ (31 >< 0) (n2w pc : word64) <+ (n2w n : word32)) <=> pc < n)
Proof
  strip_tac >>
  `!(x : word64) (y : word32). ((63 >< 32) x = 0w : word32 /\ (31 >< 0) x <+ y) <=> x <+ w2w y` by BBLAST_TAC >>
  `w2w (n2w n : word32) = n2w n : word64` by (`n < dimword (:32)` by fs [] >> simp [wordsTheory.w2w_def]) >>
  simp [wordsTheory.WORD_LO] >> `n < 18446744073709551616` by fs [] >> simp []
QED

Theorem lo_small:
  pc < 2 ** 32 ==> (31 >< 0) (n2w pc : word64) = n2w pc : word32 /\ (0w : word32) @@ (n2w pc : word32) = n2w pc : word64
Proof
  strip_tac >> `n2w pc = w2w (n2w pc : word32) : word64` by (`pc < dimword (:32)` by fs [] >> simp [wordsTheory.w2w_def]) >>
  pop_assum SUBST1_TAC >> conj_tac >> BBLAST_TAC
QED

Theorem reload_run:
  g PPC_PC = at base 10 /\ al4 base /\ code_at m (at base 10) (reload_code n) /\
  g (PPC_IR rk) = k /\ al4 k /\ dw_at m k pc /\ dw_at m (k + 8w) fu /\ dw_at m (k + 32w) rv ==>
  ?g'. (!st. preach (g, st, m) g' m) /\ kept [rr; rfh; rfl; t0; t1; t2] g g' /\
       g' (PPC_IR rr) = (31 >< 0) rv /\ fuel_of g' = fu /\ g' (PPC_IR t1) = (31 >< 0) pc /\
       g' PPC_PC = if (63 >< 32) pc = 0w : word32 /\ (31 >< 0) pc <+ (n2w n : word32) then at base 21 else at base 33
Proof
  rewrite_tac [reload_code_def, code_at_append, code_at_def, dw_at_def, bc_to_def] >> strip_tac >> imp_res_tac word_at_get >>
  fs ([LENGTH, li32_def, at_lit] @ regs) >> fs [GSYM li32_def] >>
  qabbrev_tac `G = (PPC_IR 22w =+ n2w n) ((PPC_IR 21w =+ (31 >< 0) pc) ((PPC_IR 20w =+ (63 >< 32) pc)
                     ((PPC_IR 28w =+ (31 >< 0) fu) ((PPC_IR 27w =+ (63 >< 32) fu) ((PPC_IR 30w =+ (31 >< 0) rv) g)))))` >>
  qexists_tac `(PPC_PC =+ if (63 >< 32) pc = 0w : word32 /\ (31 >< 0) pc <+ (n2w n : word32) then at base 21 else at base 33) G` >>
  simp ([kept_def, upd, Abbr `G`, fuel_of_def, hl_join] @ regs) >> rpt strip_tac >> TRY (rw [] >> fs [] >> NO_TAC) >>
  `al4 (k + 4w) /\ al4 (k + 8w) /\ al4 (k + 12w) /\ al4 (k + 36w)` by simp [al4_lit] >>
  `k + 32w + 4w = k + 36w /\ k + 8w + 4w = k + 12w` by simp [] >> fs [] >>
  pe `Plwz 30w 36w 31w` >> pe `Plwz 27w 8w 31w` >> pe `Plwz 28w 12w 31w` >> pe `Plwz 20w 0w 31w` >> pe `Plwz 21w 4w 31w` >>
  MATCH_MP_TAC (Q.INST [`h` |-> `15`, `d` |-> `22w`, `v` |-> `n2w n`] preach_li32) >> simp [] >> gen_tac >>
  pe `Pcmpwi 20w 0w` >> pe `Pbc 4w 2w 15w` >>
  Cases_on `(63 >< 32) pc = 0w : word32` >> fs []
  >- (pe `Pcmplw 21w 22w` >> pe `Pbc 4w 0w 13w` >> Cases_on `(31 >< 0) pc <+ (n2w n : word32)` >> fs [] >>
      irule preach_refl >> simp [FUN_EQ_THM, upd] >> rw [])
  >> irule preach_refl >> simp [FUN_EQ_THM, upd] >> rw []
QED

Theorem add_n2w_assoc:
  (b : word32) + n2w x + n2w c = b + n2w (x + c)
Proof
  simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

(* 21: on to the block whose offset from position 3 is at 37 + i. *)
Theorem jump_run:
  g PPC_PC = at base 21 /\ al4 base /\ code_at m (at base 21) jump_code /\ g (PPC_IR rtab) = at base 3 /\
  g (PPC_IR t1) = n2w i /\ word_at m (at base (37 + i)) (n2w (4 * (d - 3))) /\ 3 <= d ==>
  ?g'. (!st. preach (g, st, m) g' m) /\ kept [t1; t2] g g' /\ g' PPC_PC = at base d
Proof
  rewrite_tac [jump_code_def, code_at_def] >> strip_tac >> imp_res_tac word_at_get >> fs (at_lit :: regs) >>
  `4w * n2w i + at base 3 = at base (i + 3)`
    by (simp [at_def, wordsTheory.word_add_n2w, wordsTheory.word_mul_n2w, arithmeticTheory.LEFT_ADD_DISTRIB] >>
        simp [add_n2w_assoc]) >>
  `n2w (4 * (d - 3)) + at base 3 = at base d /\ at base 3 + n2w (4 * (d - 3)) = at base d`
    by (`4 * (d - 3) + 12 = 4 * d` by decide_tac >> simp [at_def] >> simp [add_n2w_assoc]) >>
  `word_at m (at base (i + 37)) (n2w (4 * (d - 3))) /\ al4 (at base (i + 37))` by fs [al4_at] >>
  `mapped m (at base (i + 37)) /\ get_word m (at base (i + 37)) = n2w (4 * (d - 3))` by metis_tac [word_at_get] >>
  `at base (i + 3) + 136w = at base (i + 37)`
    by (simp [at_def, arithmeticTheory.LEFT_ADD_DISTRIB] >> simp [add_n2w_assoc]) >>
  qexists_tac `(PPC_PC =+ at base d) ((PPC_CTR =+ at base d) ((PPC_IR 22w =+ at base d) ((PPC_IR 21w =+ at base (i + 3)) g)))` >>
  simp [kept_def, upd] >> rpt strip_tac >> TRY (rw [] >> fs [] >> NO_TAC) >>
  pa `Padd 21w 21w 21w` >> pa `Padd 21w 21w 21w` >> pa `Padd 21w 21w 26w` >> pe `Plwz 22w 136w 21w` >>
  pa `Padd 22w 22w 26w` >> pe `Pmtctr 22w` >> pe `Pbctr` >>
  irule preach_refl >> simp [FUN_EQ_THM, upd] >> rw []
QED

(* ---- 28: the hand-over ---- *)

val kdisj = rpt gen_tac >> strip_tac >> rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
            simp [wordsTheory.WORD_EQ_ADD_LCANCEL];

Theorem hand_run:
  g PPC_PC = at base 28 /\ al4 base /\ code_at m (at base 28) hand_code /\ prot_rng prot (at base 28) 20 /\
  g (PPC_IR rk) = k /\ al4 k /\ mapped m k /\ mapped m (k + 4w) /\ mapped m (k + 8w) /\ mapped m (k + 12w) /\
  (!j. j < 16 ==> ~prot (k + n2w j)) /\ w2n k + 16 < dimword (:32) ==>
  ?g' m'. (!st. preach (g, st, m) g' m') /\ kept [t1] g g' /\ g' PPC_PC = at base 33 /\
          dw_at m' k ((0w : word32) @@ g (PPC_IR t0)) /\ dw_at m' (k + 8w) (fuel_of g) /\ (!z. ~in_rng k 16 z ==> m' z = m z)
Proof
  strip_tac >>
  qpat_x_assum `!j. j < 16 ==> _` (fn th => map_every (fn c => assume_tac (SIMP_RULE (srw_ss ()) [] (Q.SPEC c th)))
    [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`, `8`, `9`, `10`, `11`, `12`, `13`, `14`, `15`]) >>
  qabbrev_tac `M = put_word (put_word (put_word (put_word m k 0w) (k + 4w) (g (PPC_IR t0))) (k + 8w) (g (PPC_IR rfh)))
                            (k + 12w) (g (PPC_IR rfl))` >>
  qexistsl_tac [`(PPC_PC =+ at base 33) ((PPC_IR t1 =+ 0w) g)`, `M`] >>
  `run_sl prot hand_code (g, m) = SOME ((PPC_IR t1 =+ 0w) g, M)`
    by (fs regs >> simp ([hand_code_def, run_sl_def, sl_def, alu_def, ea_def, rz_def, upd, mapped_put, al4_lit, sw16_small,
                          Abbr `M`] @ regs)) >>
  `!z. ~in_rng k 16 z ==> M z = m z`
    by (rpt strip_tac >> `!j. j < 16 ==> k + n2w j <> z` by metis_tac [in_rng_at] >>
        `k <> z` by (first_x_assum (qspec_then `0` mp_tac) >> simp []) >>
        simp [Abbr `M`, put_word_def, upd] >> rw [] >> fs [] >>
        TRY (first_x_assum (qspec_then `0` mp_tac) >> simp [] >> NO_TAC) >>
        rpt (qpat_x_assum `!j. _` (fn th => assume_tac th >> mp_tac (Q.SPEC `1` th) >> mp_tac (Q.SPEC `2` th) >>
                mp_tac (Q.SPEC `3` th) >> mp_tac (Q.SPEC `5` th) >> mp_tac (Q.SPEC `6` th) >> mp_tac (Q.SPEC `7` th) >>
                mp_tac (Q.SPEC `9` th) >> mp_tac (Q.SPEC `10` th) >> mp_tac (Q.SPEC `11` th) >> mp_tac (Q.SPEC `13` th) >>
                mp_tac (Q.SPEC `14` th) >> mp_tac (Q.SPEC `15` th)) >> simp [] >> NO_TAC)) >>
  `dw_at M k ((0w : word32) @@ g (PPC_IR t0)) /\ dw_at M (k + 8w) (fuel_of g)`
    by (qunabbrev_tac `M` >> `k + 8w + 4w = k + 12w` by simp [] >>
        pop_assum (fn th => simp_tac std_ss [dw_at_def, fuel_of_def, hl_parts, th]) >> rpt conj_tac >>
        rpt (FIRST [MATCH_ACCEPT_TAC put_word_at, MATCH_MP_TAC word_at_put_other >> reverse conj_tac >- kdisj])) >>
  simp [kept_def, upd] >> rpt strip_tac >> TRY (rw [] >> fs [] >> NO_TAC) >>
  MATCH_MP_TAC (Q.INST [`G1` |-> `(PPC_IR t1 =+ 0w) g`, `M1` |-> `M`, `is` |-> `hand_code`] preach_sl) >>
  `EVERY sl_ok hand_code` by simp [hand_code_def, sl_ok_def, dec_ok_thms, alu_def] >>
  `LENGTH hand_code = 5` by simp [hand_code_def] >>
  simp [al4_at, at_lit] >> rpt strip_tac >> irule preach_refl >> simp [FUN_EQ_THM, upd] >> rw []
QED

(* ---- 33: the call ---- *)

Theorem call_run:
  g PPC_PC = at base 33 /\ al4 base /\ (!M. words_at M base ws ==> code_at M (at base 33) call_code) /\
  g (PPC_IR rk) = cx.ck /\ g (PPC_IR rfn) = cx.cfn /\
  cb sc cx p s m /\ s.stat = Running /\ Inv m /\ words_at m base ws /\ vm_call_ok ext sc fo host cx p base ws Inv ==>
  ?g' st' m'. RTC (sys ext) ((g, st, m), (w : 'w)) ((g', st', m'), SND (step fo host p s w)) /\ g' PPC_PC = at base 4 /\
              kept volat g g' /\ cb sc cx p (FST (step fo host p s w)) m' /\ Inv m' /\ words_at m' base ws
Proof
  strip_tac >> `code_at m (at base 33) call_code` by metis_tac [] >> pop_assum mp_tac >>
  rewrite_tac [call_code_def, code_at_def] >> strip_tac >> fs (at_lit :: regs) >>
  qabbrev_tac `G = (PPC_LR =+ at base 36) ((PPC_PC =+ cx.cfn) ((PPC_CTR =+ cx.cfn) ((PPC_IR 3w =+ cx.ck) g)))` >>
  `!st. preach (g, st, m) G m`
    by (gen_tac >> pa `Por 3w 31w 31w` >> pe `Pmtctr 29w` >> pe `Pbctrl` >>
        irule preach_refl >> simp [Abbr `G`, FUN_EQ_THM, upd] >> rw []) >>
  `?st'. RTC (sys ext) ((g, st, m), w) ((G, st', m), w)` by (irule sys_preach >> simp []) >> pop_assum strip_assume_tac >>
  qpat_x_assum `vm_call_ok _ _ _ _ _ _ _ _ _` (mp_tac o Q.SPECL [`G`, `st'`, `m`, `s`, `w`] o REWRITE_RULE [vm_call_ok_def]) >>
  impl_tac >- simp [Abbr `G`, upd, al4_at] >> strip_tac >>
  `words_at m' base ws` by (irule words_frame >> qexists_tac `m` >> conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
                            rpt strip_tac >> first_x_assum irule >> irule in_rng_at >> simp []) >>
  `code_at m' (at base 33) call_code` by metis_tac [] >> pop_assum mp_tac >>
  rewrite_tac [call_code_def, code_at_def] >> strip_tac >> fs (at_lit :: regs) >>
  `!st. preach (g', st, m') ((PPC_PC =+ at base 4) g') m'`
    by (gen_tac >> MATCH_MP_TAC (Q.INST [`h` |-> `36`, `t` |-> `4`] preach_b) >>
        fs [Abbr `G`, upd] >> rpt strip_tac >> irule preach_refl >> simp []) >>
  `?st3. RTC (sys ext) ((g', st'', m'), SND (step fo host p s w)) (((PPC_PC =+ at base 4) g', st3, m'), SND (step fo host p s w))`
    by metis_tac [sys_preach] >>
  `RTC (sys ext) ((g, st, m), w) ((g', st'', m'), SND (step fo host p s w))`
    by (irule sys_trans >> qexists_tac `((G, st', m), w)` >> asm_rewrite_tac []) >>
  qexistsl_tac [`(PPC_PC =+ at base 4) g'`, `st3`, `m'`] >> rpt conj_tac
  >- (irule sys_trans >> qexists_tac `((g', st'', m'), SND (step fo host p s w))` >> asm_rewrite_tac [])
  >- simp [upd]
  >- (fs [kept_def, upd, volat_def, Abbr `G`] >> rw [] >> fs [])
  >> simp []
QED

(* ---- The control block through the run ---- *)

Theorem kept_trans:
  kept ds g1 g2 /\ kept ds g2 g3 ==> kept ds g1 g3
Proof
  rw [kept_def]
QED

Theorem kept_mono:
  kept ds g g' /\ (!w. MEM w ds ==> MEM w ds') ==> kept ds' g g'
Proof
  rw [kept_def] >> metis_tac []
QED

Theorem word_self:
  word_at m (a + n2w o') v /\ n <= o' /\ o' + 4 < dimword (:32) /\ (!z. ~in_rng a n z ==> m' z = m z) ==>
  word_at m' (a + n2w o') v
Proof
  strip_tac >> irule word_frame >> qexists_tac `m` >> reverse conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
  `a + n2w o' + n2w j = a + n2w (o' + j)` by simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  pop_assum SUBST1_TAC >> first_x_assum irule >>
  `n <= o' + j /\ o' + j < dimword (:32)` by fs [] >> metis_tac [not_in_rng]
QED

Theorem dw_self:
  dw_at m (a + n2w o') v /\ n <= o' /\ o' + 8 < dimword (:32) /\ (!z. ~in_rng a n z ==> m' z = m z) ==>
  dw_at m' (a + n2w o') v
Proof
  rewrite_tac [dw_at_def] >> strip_tac >>
  `a + n2w o' + 4w = a + n2w (o' + 4)` by simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  fs [] >> `o' + 4 < dimword (:32) /\ n <= o' + 4 /\ o' + 4 + 4 < dimword (:32)` by simp [] >>
  metis_tac [word_self]
QED

(* The hand-over's writes keep the rest of the control block. *)
Theorem cb_rest_ck:
  cb_rest sc cx p s M /\ lay_ok cx p base ws /\ (!z. ~in_rng cx.ck 16 z ==> M' z = M z) ==> cb_rest sc cx p s M'
Proof
  rw [cb_rest_def, lay_ok_def] >>
  `apart cx.ck 16 cx.cr 128 /\ apart cx.ck 16 cx.cm p.mem_size`
    by (conj_tac >> irule apart_sub >> metis_tac [DECIDE ``16 <= 56n /\ x <= (x : num)``]) >>
  FIRST [MATCH_MP_TAC (Q.INST [`n` |-> `16`, `m` |-> `M`] dw_self) >> rw [] >> fs [] >> NO_TAC,
         MATCH_MP_TAC (Q.INST [`a` |-> `cx.ck`, `n` |-> `16`, `m` |-> `M`] regs_out) >> simp [] >> NO_TAC,
         `M' (n2w j + cx.cm) = M (n2w j + cx.cm)`
           by (MATCH_MP_TAC (Q.INST [`a` |-> `cx.ck`, `n` |-> `16`, `m` |-> `M`, `b` |-> `cx.cm`, `k` |-> `p.mem_size`] out_apart_c) >>
               simp []) >> simp []]
QED

Theorem lay_rblock:
  lay_ok cx p base ws ==> rblock_ok (in_rng base (4 * LENGTH ws)) cx.cr
Proof
  rw [lay_ok_def, rblock_ok_def] >> fs [apart_def] >> metis_tac [in_rng_at, wordsTheory.WORD_ADD_COMM]
QED

Theorem part_lens:
  LENGTH enter_code = 4 /\ LENGTH (status_code l) = 6 /\ LENGTH (reload_code n) = 11 /\ LENGTH jump_code = 7 /\
  LENGTH hand_code = 5
Proof
  simp [enter_code_def, status_code_def, reload_code_def, jump_code_def, hand_code_def, li32_def]
QED

Theorem words_parts:
  words_at m base (ppc_words p) ==>
  code_at m (at base 0) enter_code /\ code_at m (at base 4) (status_code (LENGTH (ppc_words p))) /\
  code_at m (at base 10) (reload_code (dn p)) /\ code_at m (at base 21) jump_code /\ code_at m (at base 28) hand_code /\
  code_at m (at base 33) call_code
Proof
  strip_tac >> strip_assume_tac words_shared >>
  qabbrev_tac `L = LENGTH (ppc_words p)` >>
  `code_at m (at base 0) (shared (dn p) L)` by (fs [] >> fs [words_append, GSYM code_words, at_def]) >>
  pop_assum mp_tac >> rewrite_tac [shared_def, GSYM APPEND_ASSOC] >> rewrite_tac [code_at_append] >>
  simp [part_lens, at_lit]
QED

(* ---- The blocks ---- *)

Theorem blocks_run:
  !f s g m (w : 'w).
    s.fuel = f /\ fits p /\ s.stat = Running /\ s.pc < p.code_len /\ g PPC_PC = at base (loc p s.pc) /\
    g (PPC_IR rr) = cx.cr /\ regs_in m cx.cr s.regs /\ fuel_of g = n2w s.fuel /\ s.fuel < dimword (:64) /\
    g (PPC_IR rtab) = at base 3 /\ words_at m base (ppc_words p) /\ lay_ok cx p base (ppc_words p) ==>
    ?j s' g' m'. run fo host j p s w = (s', w) /\ (!st. preach (g, st, m) g' m') /\ kept (rfh :: rfl :: scratch) g g' /\
                 (!z. ~in_rng cx.cr 128 z ==> m' z = m z) /\ g' PPC_PC = at base 28 /\ g' (PPC_IR t0) = n2w s'.pc /\
                 fuel_of g' = n2w s'.fuel /\ regs_in m' cx.cr s'.regs /\ s'.stat = Running /\ s'.mem = s.mem /\
                 s'.pc < p.code_len /\ s'.fuel <= s.fuel
Proof
  completeInduct_on `f` >> rpt strip_tac >>
  qpat_assum `lay_ok _ _ _ _` (strip_assume_tac o REWRITE_RULE [lay_ok_def]) >>
  `LENGTH (ppc_words p) = loc p p.code_len` by simp [words_len] >>
  drule_all loc_bounds >> strip_tac >>
  `LENGTH (block (loc p) 28 p (loc p s.pc) s.pc) = blen p s.pc` by (simp [blen_def] >> metis_tac [block_len]) >>
  `?a rest. ppc_words p = a ++ MAP enc (block (loc p) 28 p (loc p s.pc) s.pc) ++ rest /\ LENGTH a = loc p s.pc`
    by metis_tac [words_block] >>
  `code_at m (at base (loc p s.pc)) (block (loc p) 28 p (loc p s.pc) s.pc)` by metis_tac [words_code] >>
  `!j. j < p.code_len ==> loc p j < 2 ** 23` by (rpt strip_tac >> mp_tac (Q.INST [`i` |-> `j`] loc_bounds) >> impl_tac >- simp [] >> strip_tac >> decide_tac) >>
  `jt_ok base p.code_len (loc p) m (at base 3)` by (
    rw [jt_ok_def] >>
    `word_at m (at base (37 + j)) (n2w (4 * (loc p j - 3)))`
      by (drule_all words_tab >> strip_tac >> drule_then (qspec_then `37 + j` mp_tac) words_el >>
          simp [at_def, tab_def]) >>
    `code_at m (at base 21) jump_code` by (drule words_parts >> simp []) >>
    `37 + p.code_len <= loc p j` by metis_tac [loc_bounds] >>
    mp_tac (Q.INST [`g` |-> `G`, `i` |-> `j`, `d` |-> `loc p j`] jump_run) >> impl_tac >- fs [lay_ok_def] >> simp []) >>
  mp_tac (INST [mk_var ("loc", ``:num -> num``) |-> ``loc p``]
           (Q.INST [`prot` |-> `in_rng base (4 * LENGTH (ppc_words p))`, `hs` |-> `28`, `h` |-> `loc p s.pc`, `r` |-> `cx.cr`]
             (INST_TYPE [alpha |-> ``:'w``] block_correct))) >>
  impl_tac
  >- (`rblock_ok (in_rng base (4 * LENGTH (ppc_words p))) cx.cr` by metis_tac [lay_rblock] >>
      fs [] >> irule prot_at >> fs []) >>
  disch_then (qx_choosel_then [`g1`, `m1`] strip_assume_tac) >> imp_res_tac block_frame
  >- (qexistsl_tac [`0`, `s`, `g1`, `m1`] >> simp [run_def]) >>
  qabbrev_tac `s1 = FST (step fo host p s w)` >>
  `step fo host p s w = (s1, w)` by (simp [Abbr `s1`] >> metis_tac [pairTheory.PAIR]) >>
  `s1.fuel + 1 <= s.fuel` by metis_tac [run_fuel, run_1r] >>
  `words_at m1 base (ppc_words p)` by metis_tac [code_out] >>
  `g1 (PPC_IR rr) = cx.cr` by (`~MEM rr (rfh :: rfl :: scratch)` by simp ([scratch_def, sbh_def, sbl_def, sch_def, scl_def, sah_def, sal_def] @ regs) >> metis_tac [kept_def]) >>
  `g1 (PPC_IR rtab) = at base 3` by (`~MEM rtab (rfh :: rfl :: scratch)` by simp ([scratch_def, sbh_def, sbl_def, sch_def, scl_def, sah_def, sal_def] @ regs) >> metis_tac [kept_def]) >>
  qpat_x_assum `!m. m < f ==> _` (qspec_then `s1.fuel` mp_tac) >> impl_tac >- simp [] >>
  disch_then (qspecl_then [`s1`, `g1`, `m1`, `w`] mp_tac) >> impl_tac >- fs [] >>
  disch_then (qx_choosel_then [`j`, `s2`, `g2`, `m2`] strip_assume_tac) >>
  qexistsl_tac [`1 + j`, `s2`, `g2`, `m2`] >> rpt conj_tac
  >- asm_simp_tac std_ss [run_add, run_1r, LET_THM]
  >- metis_tac [preach_trans]
  >- metis_tac [kept_trans]
  >> simp []
QED

(* ---- The loop ---- *)

Theorem clob_mem:
  (!w. MEM w [t0; t1] ==> MEM w clob) /\ (!w. MEM w [rr; rfh; rfl; t0; t1; t2] ==> MEM w clob) /\
  (!w. MEM w [t1; t2] ==> MEM w clob) /\ (!w. MEM w [t1] ==> MEM w clob) /\ (!w. MEM w (rfh :: rfl :: scratch) ==> MEM w clob) /\
  (!w. MEM w volat ==> MEM w clob) /\ (!w. MEM w [rk; rfn; rtab] ==> MEM w clob) /\
  ~MEM rk volat /\ ~MEM rfn volat /\ ~MEM rtab volat /\ ~MEM rk [t0; t1] /\ ~MEM rfn [t0; t1] /\
  ~MEM rtab [t0; t1] /\ ~MEM 1w clob /\ ~MEM 2w clob /\ ~MEM 13w clob
Proof
  simp ([clob_def, volat_def, scratch_def] @ regs) >> rw [] >> EVAL_TAC
QED

Theorem pc_bound:
  fits p /\ i < p.code_len ==> i < 2 ** 32 /\ 37 + i < LENGTH (ppc_words p) /\ 3 <= loc p i
Proof
  strip_tac >> drule_all loc_bounds >> simp [words_len]
QED

Theorem dn_small:
  dn p < 2 ** 32 /\ (s < dn p ==> fits p /\ s < p.code_len)
Proof
  rw [dn_def] >> fs [fits_def, loc_def]
QED

(* From the status check with the control block holding s: the body's end, with the control block holding the state the
   machine stops in. *)
Theorem kept3:
  kept ds g g' ==> ~MEM rk ds /\ ~MEM rfn ds /\ ~MEM rtab ds ==>
  g' (PPC_IR rk) = g (PPC_IR rk) /\ g' (PPC_IR rfn) = g (PPC_IR rfn) /\ g' (PPC_IR rtab) = g (PPC_IR rtab)
Proof
  rw [kept_def]
QED

(* rk, rfn and rtab after a step that keeps them, from their values before it *)
fun kr gn =
  first_assum (fn th =>
    case strip_comb (concl th) of
      (c, [_, _, g']) =>
        if is_const c andalso fst (dest_const c) = "kept" andalso term_to_string g' = gn then
          mp_tac (MATCH_MP kept3 th) >>
          simp ([scratch_def, volat_def, sbh_def, sbl_def, sch_def, scl_def, sah_def, sal_def] @ regs) >>
          strip_tac >> fs [] >> NO_TAC
        else NO_TAC
    | _ => NO_TAC);

(* A word of one range is not in a range apart from it, the offset on either side. *)
Theorem apart_in:
  apart a n b k /\ j < n ==> ~in_rng b k (a + n2w j) /\ ~in_rng b k (n2w j + a)
Proof
  strip_tac >> `in_rng a n (a + n2w j)` by (irule in_rng_at >> simp []) >> fs [apart_def] >>
  metis_tac [wordsTheory.WORD_ADD_COMM]
QED

Theorem loop_run:
  !f s g st m (w : 'w).
    s.fuel = f /\ g PPC_PC = at base 4 /\ g (PPC_IR rk) = cx.ck /\ g (PPC_IR rfn) = cx.cfn /\ g (PPC_IR rtab) = at base 3 /\
    cb sc cx p s m /\ Inv m /\ words_at m base (ppc_words p) /\ lay_ok cx p base (ppc_words p) /\ inv_ok cx Inv /\
    sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) /\ vm_call_ok ext sc fo host cx p base (ppc_words p) Inv ==>
    ?g' st' m'. RTC (sys ext) ((g, st, m), w) ((g', st', m'), SND (run fo host (SUC s.fuel) p s w)) /\
                g' PPC_PC = at base (LENGTH (ppc_words p)) /\ kept clob g g' /\
                cb sc cx p (FST (run fo host (SUC s.fuel) p s w)) m' /\ Inv m' /\ words_at m' base (ppc_words p)
Proof
  completeInduct_on `f` >> rpt strip_tac >> qpat_x_assum `s.fuel = f` (SUBST_ALL_TAC o SYM) >>
  drule words_parts >> strip_tac >>
  `al4 base /\ al4 cx.ck /\ w2n base + 4 * LENGTH (ppc_words p) < dimword (:32)` by fs [lay_ok_def] >>
  `LENGTH (ppc_words p) < 2 ** 23` by simp [words_small] >>
  (* the status *)
  mp_tac (Q.INST [`k` |-> `cx.ck`, `v` |-> `sc s.stat`, `l` |-> `LENGTH (ppc_words p)`] status_run) >>
  impl_tac >- fs [cb_def, cb_rest_def] >> disch_then (qx_choose_then `g1` strip_assume_tac) >>
  `g1 (PPC_IR rk) = cx.ck /\ g1 (PPC_IR rfn) = cx.cfn /\ g1 (PPC_IR rtab) = at base 3` by kr "g1" >>
  reverse (Cases_on `s.stat = Running`)
  >- (`sc s.stat <> 0w` by metis_tac [] >> fs [] >>
      `?st'. RTC (sys ext) ((g, st, m), w) ((g1, st', m), w)` by (irule sys_preach >> simp []) >> pop_assum strip_assume_tac >>
      qexistsl_tac [`g1`, `st'`, `m`] >> simp [run_stopped] >> metis_tac [kept_mono, clob_mem]) >>
  fs [] >>
  (* to the call, 33, with the control block holding the state the blocks stop in *)
  `?j s1 g3 m3. run fo host j p s w = (s1, w) /\ (!st. preach (g, st, m) g3 m3) /\ g3 PPC_PC = at base 33 /\
                g3 (PPC_IR rk) = cx.ck /\ g3 (PPC_IR rfn) = cx.cfn /\ g3 (PPC_IR rtab) = at base 3 /\ kept clob g g3 /\ cb sc cx p s1 m3 /\ s1.stat = Running /\ Inv m3 /\ words_at m3 base (ppc_words p)`
    by (mp_tac (Q.INST [`g` |-> `g1`, `k` |-> `cx.ck`, `n` |-> `dn p`, `pc` |-> `n2w s.pc`, `fu` |-> `n2w s.fuel`,
                        `rv` |-> `w2w cx.cr`] reload_run) >>
        impl_tac >- fs [cb_def, cb_rest_def] >> disch_then (qx_choose_then `g2` strip_assume_tac) >>
        `s.pc < dimword (:64) /\ s.fuel < dimword (:64)` by fs [cb_def] >>
        `(31 >< 0) (w2w cx.cr : word64) = cx.cr` by BBLAST_TAC >>
        `g2 PPC_PC = if s.pc < dn p then at base 21 else at base 33` by metis_tac [pc_split, dn_small] >>
        `kept clob g g2` by metis_tac [kept_mono, kept_trans, clob_mem] >>
        `!st. preach (g, st, m) g2 m` by metis_tac [preach_trans] >>
        `g2 (PPC_IR rk) = cx.ck /\ g2 (PPC_IR rfn) = cx.cfn /\ g2 (PPC_IR rtab) = at base 3` by kr "g2" >>
        reverse (Cases_on `s.pc < dn p`)
        >- (qexistsl_tac [`0`, `s`, `g2`, `m`] >> fs [run_def]) >>
        `fits p /\ s.pc < p.code_len` by metis_tac [dn_small] >> drule_all pc_bound >> strip_tac >>
        `g2 (PPC_IR t1) = n2w s.pc` by fs [lo_small] >>
        `word_at m (at base (37 + s.pc)) (n2w (4 * (loc p s.pc - 3)))`
          by (drule_all words_tab >> strip_tac >> drule_then (qspec_then `37 + s.pc` mp_tac) words_el >>
              simp [at_def, tab_def]) >>
        mp_tac (Q.INST [`g` |-> `g2`, `i` |-> `s.pc`, `d` |-> `loc p s.pc`] jump_run) >> impl_tac >- fs [] >>
        disch_then (qx_choose_then `g4` strip_assume_tac) >>
        `g4 (PPC_IR rk) = cx.ck /\ g4 (PPC_IR rfn) = cx.cfn /\ g4 (PPC_IR rtab) = at base 3` by kr "g4" >>
        `g4 (PPC_IR rr) = cx.cr /\ fuel_of g4 = n2w s.fuel`
          by (fs ([kept_def, fuel_of_def] @ regs) >> fs regs) >>
        mp_tac (Q.SPECL [`s.fuel`, `s`, `g4`, `m`, `w`] (Q.INST [`cx` |-> `cx`] blocks_run)) >>
        impl_tac >- fs [cb_def, cb_rest_def] >>
        disch_then (qx_choosel_then [`j`, `s1`, `g5`, `m5`] strip_assume_tac) >>
        `g5 (PPC_IR rk) = cx.ck /\ g5 (PPC_IR rfn) = cx.cfn /\ g5 (PPC_IR rtab) = at base 3` by kr "g5" >>
        `cb_rest sc cx p s1 m5`
          by (MATCH_MP_TAC (Q.INST [`M` |-> `m`, `s` |-> `s`, `ws` |-> `ppc_words p`] cb_rest_regs) >> fs [cb_def]) >>
        `dw_at m5 cx.ck (n2w s.pc) /\ dw_at m5 (cx.ck + 8w) (n2w s.fuel)`
          by (fs [cb_def, lay_ok_def] >>
              `apart cx.cr 128 cx.ck 56` by (irule apart_sym >> simp []) >> conj_tac
              >- (MATCH_MP_TAC (SIMP_RULE (srw_ss ()) []
                    (Q.INST [`b` |-> `cx.ck`, `o'` |-> `0`, `a` |-> `cx.cr`, `n` |-> `128`, `k` |-> `56`, `m` |-> `m`] dw_out)) >>
                  simp [])
              >> MATCH_MP_TAC (Q.INST [`b` |-> `cx.ck`, `o'` |-> `8`, `a` |-> `cx.cr`, `n` |-> `128`, `k` |-> `56`, `m` |-> `m`] dw_out) >>
              simp []) >>
        `words_at m5 base (ppc_words p)`
          by (MATCH_MP_TAC (Q.INST [`m` |-> `m`, `a` |-> `cx.cr`, `n` |-> `128`] code_out) >> fs [lay_ok_def]) >>
        `code_at m5 (at base 28) hand_code` by (drule words_parts >> simp []) >>
        mp_tac (Q.INST [`g` |-> `g5`, `m` |-> `m5`, `k` |-> `cx.ck`, `prot` |-> `in_rng base (4 * LENGTH (ppc_words p))`]
                  hand_run) >>
        impl_tac
        >- (`apart cx.ck 56 base (4 * LENGTH (ppc_words p)) /\ w2n cx.ck + 56 < 4294967296` by fs [lay_ok_def] >>
            fs [dw_at_def] >> imp_res_tac word_at_get >> fs [] >> rpt conj_tac >>
            FIRST [simp [] >> NO_TAC,
                   irule (SIMP_RULE (srw_ss ()) [] (Q.INST [`h` |-> `28`, `k` |-> `5`] prot_at)) >> simp [] >> NO_TAC,
                   simp [Q.INST [`a` |-> `cx.ck`, `n` |-> `56`, `b` |-> `base`, `k` |-> `4 * LENGTH (ppc_words p)`] apart_in] >>
                   NO_TAC,
                   rpt (qpat_x_assum `word_at m5 (cx.ck + 8w + 4w) _` mp_tac) >> simp [] >> rpt strip_tac >>
                   imp_res_tac word_at_get >> fs [] >> NO_TAC])
        >> disch_then (qx_choosel_then [`g3`, `m3`] strip_assume_tac) >>
        `s1.pc < 2 ** 32` by (qspecl_then [`p`, `s1.pc`] mp_tac (Q.GENL [`p`, `i`] pc_bound) >> simp []) >>
        qexistsl_tac [`j`, `s1`, `g3`, `m3`] >> rpt conj_tac
        >- simp []
        >- (gen_tac >> MATCH_MP_TAC (Q.INST [`g1` |-> `g5`, `m1` |-> `m5`] preach_trans) >> simp [] >>
            MATCH_MP_TAC (Q.INST [`g1` |-> `g4`, `m1` |-> `m`] preach_trans) >> simp [] >>
            MATCH_MP_TAC (Q.INST [`g1` |-> `g2`, `m1` |-> `m`] preach_trans) >> simp [])
        >- simp []
        >- kr "g3"
        >- kr "g3"
        >- kr "g3"
        >- (MATCH_MP_TAC (Q.INST [`g2` |-> `g5`] kept_trans) >> conj_tac
            >- (MATCH_MP_TAC (Q.INST [`g2` |-> `g4`] kept_trans) >> conj_tac
                >- (MATCH_MP_TAC (Q.INST [`g2` |-> `g2`] kept_trans) >> conj_tac >- simp [] >>
                    MATCH_MP_TAC (Q.INST [`ds` |-> `[t1; t2]`] kept_mono) >> simp [clob_mem])
                >> MATCH_MP_TAC (Q.INST [`ds` |-> `rfh :: rfl :: scratch`] kept_mono) >> simp [clob_mem])
            >> MATCH_MP_TAC (Q.INST [`ds` |-> `[t1]`] kept_mono) >> simp [clob_mem])
        >- (`s1.fuel < dimword (:64) /\ s1.pc < dimword (:64)` by fs [] >>
            qpat_x_assum `dw_at m3 cx.ck _` mp_tac >> qpat_x_assum `dw_at m3 (cx.ck + 8w) _` mp_tac >>
            simp [lo_small] >> rpt strip_tac >>
            simp [cb_def] >> fs [lo_small] >> rpt conj_tac >>
            FIRST [MATCH_MP_TAC (Q.INST [`M` |-> `m5`, `ws` |-> `ppc_words p`] cb_rest_ck) >> simp [] >> NO_TAC,
                   fs [] >> NO_TAC])
        >- simp []
        >- (qpat_x_assum `inv_ok cx Inv` (fn th => MATCH_MP_TAC (Q.SPEC `m` (REWRITE_RULE [inv_ok_def] th))) >>
            simp [] >> rpt strip_tac >> res_tac >> fs [])
        >> MATCH_MP_TAC (Q.INST [`m` |-> `m5`, `a` |-> `cx.ck`, `n` |-> `16`] code_out) >> fs [lay_ok_def] >>
        MATCH_MP_TAC (Q.INST [`n` |-> `56`, `k` |-> `4 * LENGTH (ppc_words p)`] apart_sub) >> simp []) >>
  (* the call *)
  `?st'. RTC (sys ext) ((g, st, m), w) ((g3, st', m3), w)` by (irule sys_preach >> simp []) >> pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`g` |-> `g3`, `st` |-> `st'`, `m` |-> `m3`, `s` |-> `s1`, `ws` |-> `ppc_words p`] call_run) >>
  impl_tac >- (simp [] >> rpt strip_tac >> imp_res_tac words_parts >> fs []) >>
  disch_then (qx_choosel_then [`g4`, `st4`, `m4`] strip_assume_tac) >>
  `?s2 w2. step fo host p s1 w = (s2, w2)` by (Cases_on `step fo host p s1 w` >> simp []) >> fs [] >>
  `run fo host (SUC s.fuel) p s w = run fo host (SUC s.fuel) p s2 w2`
    by (`s.fuel < j + (1 + SUC s.fuel)` by decide_tac >>
        `run fo host (SUC s.fuel) p s w = run fo host (j + (1 + SUC s.fuel)) p s w`
          by (CONV_TAC (REWR_CONV EQ_SYM_EQ) >> irule run_long >> simp []) >>
        pop_assum SUBST1_TAC >> once_rewrite_tac [run_add] >> asm_simp_tac std_ss [LET_THM] >>
        once_rewrite_tac [run_add] >> asm_simp_tac std_ss [run_1r, LET_THM]) >>
  `RTC (sys ext) ((g, st, m), w) ((g4, st4, m4), w2)`
    by (MATCH_MP_TAC (Q.INST [`b` |-> `((g3, st', m3), w)`] sys_trans) >> fs []) >>
  `kept clob g g4`
    by (MATCH_MP_TAC (Q.INST [`g2` |-> `g3`, `g3` |-> `gz`] kept_trans) >> simp [] >>
        MATCH_MP_TAC (Q.INST [`ds` |-> `volat`] kept_mono) >> simp [clob_mem]) >>
  `g4 (PPC_IR rk) = cx.ck /\ g4 (PPC_IR rfn) = cx.cfn /\ g4 (PPC_IR rtab) = at base 3` by kr "g4" >>
  imp_res_tac run_fuel >>
  reverse (Cases_on `s2.stat = Running`)
  >- (`run fo host (SUC s.fuel) p s2 w2 = (s2, w2)` by simp [run_stopped] >> `sc s2.stat <> 0w` by metis_tac [] >>
      drule words_parts >> strip_tac >>
      mp_tac (Q.INST [`g` |-> `g4`, `m` |-> `m4`, `k` |-> `cx.ck`, `v` |-> `sc s2.stat`, `l` |-> `LENGTH (ppc_words p)`]
                status_run) >>
      impl_tac >- fs [cb_def, cb_rest_def] >> disch_then (qx_choose_then `g5` strip_assume_tac) >>
      `?st5. RTC (sys ext) ((g4, st4, m4), w2) ((g5, st5, m4), w2)` by (irule sys_preach >> simp []) >> pop_assum strip_assume_tac >>
      qexistsl_tac [`g5`, `st5`, `m4`] >> fs [] >> rpt conj_tac >>
      FIRST [MATCH_MP_TAC (Q.INST [`b` |-> `((g4, st4, m4), w2)`] sys_trans) >> simp [] >> NO_TAC,
             MATCH_MP_TAC (Q.INST [`g2` |-> `g4`] kept_trans) >> simp [] >>
             MATCH_MP_TAC (Q.INST [`ds` |-> `[t0; t1]`] kept_mono) >> simp [clob_mem] >> NO_TAC,
             fs [] >> NO_TAC]) >>
  `s2.fuel + 1 <= s1.fuel` by (qspecl_then [`1`, `s1`, `w`, `s2`, `w2`] mp_tac run_fuel >> simp [run_1r]) >>
  `s2.fuel < s.fuel /\ s2.fuel < SUC s.fuel` by (fs [] >> decide_tac) >>
  `run fo host (SUC s.fuel) p s2 w2 = run fo host (SUC s2.fuel) p s2 w2` by (irule run_long >> simp []) >>
  first_x_assum (qspec_then `s2.fuel` mp_tac) >> impl_tac >- simp [] >>
  disch_then (qspecl_then [`s2`, `g4`, `st4`, `m4`, `w2`] mp_tac) >> impl_tac >- simp [] >>
  disch_then (qx_choosel_then [`g5`, `st5`, `m5`] strip_assume_tac) >>
  qexistsl_tac [`g5`, `st5`, `m5`] >> fs [] >> rpt conj_tac >>
  FIRST [MATCH_MP_TAC (Q.INST [`b` |-> `((g4, st4, m4), w2)`] sys_trans) >> fs [] >> NO_TAC,
         MATCH_MP_TAC (Q.INST [`g2` |-> `g4`] kept_trans) >> fs [] >> NO_TAC,
         fs [] >> NO_TAC]
QED

(* ---- The body ---- *)

(* A run of the body, from its first word with the control block in r3 and vm_step's address in r4, on a control block that
   holds any machine state, for any program and fuel, reaches the word after the body: the control block holds the state the
   machine stops in, the world is the one it leaves, the body is in place, and r1, r2 and r13 are as they were. *)
(* The status codes in the control block: hol/vm's stat_code, which web/nf_vm.h uses too. *)
Definition st_code_def:
  st_code Running = 0w : word64 /\ st_code (Halted v) = 1w /\ st_code (Trapped BadPc) = 2w /\
  st_code (Trapped Illegal) = 3w /\ st_code (Trapped MemFault) = 4w /\ st_code (Trapped DivZero) = 5w /\
  st_code (Trapped BadCap) = 6w /\ st_code OutOfFuel = 7w /\ st_code (Trapped IoTooLarge) = 8w /\
  st_code (Trapped HostFault) = 9w
End

Theorem st_code_ok:
  st_code Running = 0w /\ !st. st <> Running ==> st_code st <> 0w
Proof
  simp [st_code_def] >> Cases >> simp [st_code_def] >> TRY (Cases_on `t`) >> simp [st_code_def]
QED

Theorem ppc_run_correct:
  g PPC_PC = base /\ g (PPC_IR 3w) = cx.ck /\ g (PPC_IR 4w) = cx.cfn /\ cb st_code cx p s m /\ Inv m /\
  words_at m base (ppc_words p) /\ lay_ok cx p base (ppc_words p) /\ inv_ok cx Inv /\
  vm_call_ok ext st_code fo host cx p base (ppc_words p) Inv ==>
  ?g' st' m'. RTC (sys ext) ((g, st, m), (w : 'w)) ((g', st', m'), SND (run fo host (SUC s.fuel) p s w)) /\
              g' PPC_PC = base + n2w (4 * LENGTH (ppc_words p)) /\ cb st_code cx p (FST (run fo host (SUC s.fuel) p s w)) m' /\
              Inv m' /\ words_at m' base (ppc_words p) /\ !j. MEM j [1w; 2w; 13w] ==> g' (PPC_IR j) = g (PPC_IR j)
Proof
  strip_tac >> drule words_parts >> strip_tac >> `al4 base` by fs [lay_ok_def] >>
  mp_tac (Q.INST [`g` |-> `g`] enter_run) >> impl_tac >- simp [at_def] >>
  disch_then (qx_choose_then `g1` strip_assume_tac) >>
  `?st'. RTC (sys ext) ((g, st, m), w) ((g1, st', m), w)` by (irule sys_preach >> simp []) >> pop_assum strip_assume_tac >>
  mp_tac (Q.SPECL [`s.fuel`, `s`, `g1`, `st'`, `m`, `w`] (Q.INST [`sc` |-> `st_code`] loop_run)) >>
  impl_tac >- simp [st_code_ok] >>
  disch_then (qx_choosel_then [`g2`, `st2`, `m2`] strip_assume_tac) >>
  qexistsl_tac [`g2`, `st2`, `m2`] >> fs [at_def] >> conj_tac
  >- (MATCH_MP_TAC (Q.INST [`b` |-> `((g1, st', m), w)`] sys_trans) >> simp []) >>
  `kept clob g g2`
    by (MATCH_MP_TAC (Q.INST [`g2` |-> `g1`, `g1` |-> `ga`, `g3` |-> `gz`] kept_trans) >> simp [] >>
        MATCH_MP_TAC (Q.INST [`ds` |-> `[rk; rfn; rtab]`] kept_mono) >> simp [clob_mem]) >>
  fs [kept_def] >> rw [] >> fs [clob_mem]
QED

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
