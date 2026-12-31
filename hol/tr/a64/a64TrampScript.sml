(* The C-ABI entry and return path of the compiled C API, as words in the logic (docs/design/capi-reentry-discharge.md, piece T).

   CakeML's exporter writes the path into the assembly file as text: a stub per exported name, then cake_enter, which saves the caller's
   registers, checks and clears can_enter, loads CakeML's three base registers and jumps to the export's compiled body; and cml_return,
   which saves the base registers back, sets can_enter and returns to C. Here the same path is a list of instructions, so that it has a
   meaning in the ARMv8 model, and these theorems say what it does.

   It differs from the exporter's text in three ways, none of which the compiled body sees:
   - the caller's x19 to x30 go into one 96-byte frame below SP, a word each, rather than twelve 32-byte pushes;
   - the four words can_enter, ret_base, ret_stack and ret_stackend are one block at rb, reached by one adr;
   - the return address the body is given, in x30, is a parameter (r): the exporter's cake_return, or a label of the compiled code.

   stub_correct and enter_correct: from a C call of the stub, the model reaches the export's label with the caller's registers in the
   frame, can_enter cleared, the base registers loaded from the block and the argument registers x0 to x3 as C passed them.
   return_correct: from the return path, the model reaches the caller's return address with x19 to x30 and SP as they were on entry,
   can_enter set and the base registers saved in the block. *)
Theory a64Tramp
Ancestors
  list arm8_step a64Step a64Lower a64Data a64Check a64Ins a64Mem
Libs
  wordsLib blastLib a64ChainLib

(* Rewrites the goal with the one assumption q names. *)
fun pa q = qpat_assum q (fn th => rewrite_tac [th]);
(* Closes A ==> A once the address arithmetic in A is reduced. *)
val fin = CONV_TAC numLib.REDUCE_CONV >> rewrite_tac [wordsTheory.WORD_ADD_0] >> disch_then ACCEPT_TAC;

(* ---- The words ---- *)

(* x19 to x30, all that AAPCS64 asks a callee to keep and CakeML's code does not. *)
Definition saved12_def:
  saved12 = [19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w; 29w; 30w : word5]
End

Definition sub_sp_def:
  sub_sp = Data (AddSubImmediate@64 (1w, T, F, w2w (96w : word12), 31w, 31w))
End

Definition add_sp_def:
  add_sp = Data (AddSubImmediate@64 (1w, F, F, w2w (96w : word12), 31w, 31w))
End

Definition x16_sp_def:
  x16_sp = Data (AddSubImmediate@64 (1w, F, F, w2w (0w : word12), 31w, 16w))
End

(* adr xa, the pc plus d. *)
Definition adr_def:
  adr (ra : word5) (d : 21 word) = Address (F, sw2sw d, ra)
End

(* Per export: x10 := the export's label, then to cake_enter. *)
Definition stub_code_def:
  stub_code l b = [adr 10w l; Branch (BranchImmediate (off26 b, BranchType_JMP))]
End

(* 0: the frame, 2: the caller's registers in it. *)
Definition push_code_def:
  push_code = [sub_sp; x16_sp] ++ strs 16w 0 saved12
End

(* 14: rb; can_enter, out to e when it is clear; clear it; the base registers; x30 := the return path; to the label. *)
Definition guard_code_def:
  guard_code d e r =
    [adr 9w d; ldri 11w 9w 0; Branch (CompareAndBranch@64 (1w, T, off19 e, 11w));
     Data (AddSubShiftedRegister@64 (1w, T, F, ShiftType_LSL, 11w, 0w, 11w, 11w)); stri 11w 9w 0;
     ldri 28w 9w 1; ldri 25w 9w 2; ldri 27w 9w 3; adr 30w r; Branch (BranchRegister (10w, BranchType_JMP))]
End

Definition enter_code_def:
  enter_code d e r = push_code ++ guard_code d e r
End

(* 0: rb; the base registers into the block; can_enter set; 6: the caller's registers back, the frame gone, return. *)
Definition return_code_def:
  return_code d =
    [adr 9w d; stri 28w 9w 1; stri 25w 9w 2; stri 27w 9w 3; Data (MoveWide@64 (1w, MoveWideOp_Z, 0w, 1w, 11w)); stri 11w 9w 0;
     x16_sp] ++ ldrs 16w 0 saved12 ++ [add_sp; Branch (BranchRegister (30w, BranchType_RET))]
End

Theorem tramp_lens:
  LENGTH saved12 = 12 /\ LENGTH (stub_code l b) = 2 /\ LENGTH push_code = 14 /\ LENGTH (guard_code d e r) = 10 /\
  LENGTH (enter_code d e r) = 24 /\ LENGTH (return_code d) = 21
Proof
  simp [saved12_def, stub_code_def, push_code_def, guard_code_def, enter_code_def, return_code_def, ldrs_len]
QED

(* ---- Code in memory ---- *)

val upd = combinTheory.APPLY_UPDATE_THM;

Theorem code_at_at:
  code_at m (at p h) (i :: is) <=> word_at m (at p h) (enc i) /\ code_at m (at p (h + 1)) is
Proof
  rewrite_tac [code_at_def, at_add]
QED

Theorem code_at_app:
  code_at m (at p h) (xs ++ ys) <=> code_at m (at p h) xs /\ code_at m (at p (h + LENGTH xs)) ys
Proof
  rewrite_tac [code_at_append, at_add]
QED

Theorem at_0:
  at p 0 = p
Proof
  simp [at_def]
QED

Theorem w2n_addk[local]:
  w2n (x : word64) + k < dimword (:64) ==> w2n (x + n2w k) = w2n x + k
Proof
  strip_tac >> `x + n2w k = n2w (w2n x + k)` by simp [GSYM wordsTheory.word_add_n2w] >>
  asm_rewrite_tac [wordsTheory.w2n_n2w] >> irule arithmeticTheory.LESS_MOD >> asm_rewrite_tac []
QED

Theorem w2n_add4[local]:
  w2n (x : word64) < m /\ m + 4 < dimword (:64) ==> w2n (x + 4w) = w2n x + 4
Proof
  strip_tac >> irule w2n_addk >> decide_tac
QED

(* Code is kept by any change of memory off it. *)
Theorem code_keep:
  !is a. (!z. in_rng a (4 * LENGTH is) z ==> M' z = M z) /\ 4 * LENGTH is < dimword (:64) /\ code_at M a is ==>
         code_at M' a is
Proof
  Induct >- (simp [code_at_def]) >> (rewrite_tac [code_at_def, word_at_def, LENGTH]) >>
  (rpt gen_tac >> strip_tac) >>
  `!off. off < 4 ==> M' (a + n2w off) = M (a + n2w off)`
    by (rpt strip_tac >> (qpat_x_assum `!z. in_rng a _ z ==> _` irule) >> (irule in_rng_at) >>
        (fs [arithmeticTheory.MULT_SUC] >> decide_tac)) >>
  (rpt conj_tac)
  >- (first_x_assum (qspec_then `0` mp_tac) >> simp [])
  >- (first_x_assum (qspec_then `1` mp_tac) >> simp [])
  >- (first_x_assum (qspec_then `2` mp_tac) >> simp [])
  >- (first_x_assum (qspec_then `3` mp_tac) >> simp [])
  >> (qpat_x_assum `!a. _ /\ _ /\ code_at _ _ _ ==> _` (qspec_then `a + 4w` mp_tac) >> impl_tac)
  >- (rpt conj_tac
      >- (rpt strip_tac >> (qpat_x_assum `!z. in_rng a _ z ==> _` irule) >> rewrite_tac [in_rng_def] >>
          (`z - a = (z - (a + 4w)) + 4w` by (rewrite_tac [wordsTheory.WORD_SUB_PLUS, wordsTheory.WORD_SUB_ADD] ORELSE BBLAST_TAC)) >> pop_assum SUBST1_TAC >>
          (`w2n (z - (a + 4w) + 4w) = w2n (z - (a + 4w)) + 4`
            by (ex_tac w2n_add4 [`4 * LENGTH is`] >> fs [in_rng_def, arithmeticTheory.MULT_SUC] >> decide_tac)) >>
          (pop_assum SUBST1_TAC >> fs [in_rng_def, arithmeticTheory.MULT_SUC] >> decide_tac))
      >- (fs [arithmeticTheory.MULT_SUC] >> decide_tac)
      >> (asm_rewrite_tac []))
  >> simp []
QED

Theorem code_keep_apart:
  code_at M a is /\ apart w n a (4 * LENGTH is) /\ 4 * LENGTH is < dimword (:64) /\
  (!z. ~in_rng w n z ==> M' z = M z) ==> code_at M' a is
Proof
  strip_tac >> ex_tac code_keep [`M`] >> asm_rewrite_tac [] >> rpt strip_tac >> first_x_assum irule >>
  fs [apart_def] >> metis_tac []
QED

(* ---- Ranges ---- *)


Theorem rng_sub:
  k + m' <= m /\ m < dimword (:64) /\ in_rng (b + n2w k) m' z ==> in_rng b m z
Proof
  rewrite_tac [in_rng_def] >> strip_tac >> `z - b = (z - (b + n2w k)) + n2w k` by (rewrite_tac [wordsTheory.WORD_SUB_PLUS, wordsTheory.WORD_SUB_ADD] ORELSE BBLAST_TAC) >> asm_rewrite_tac [] >>
  `w2n (z - (b + n2w k) + n2w k) = w2n (z - (b + n2w k)) + k` by (irule w2n_addk >> decide_tac) >>
  asm_rewrite_tac [] >> decide_tac
QED

Theorem apart_in:
  apart a n b m /\ k + m' <= m /\ m < dimword (:64) ==> apart a n (b + n2w k) m'
Proof
  rewrite_tac [apart_def] >> rpt strip_tac >> metis_tac [rng_sub]
QED

Theorem apart_shrink:
  apart a n b m /\ m' <= m ==> apart a n b m'
Proof
  rewrite_tac [apart_def, in_rng_def] >> rpt strip_tac >> first_x_assum (qspec_then `z` mp_tac) >> decide_tac
QED

Theorem apart_shrink_l:
  apart a n b m /\ n' <= n ==> apart a n' b m
Proof
  rewrite_tac [apart_def, in_rng_def] >> rpt strip_tac >> first_x_assum (qspec_then `z` mp_tac) >> decide_tac
QED

Theorem apart_sym:
  apart a n b m ==> apart b m a n
Proof
  rewrite_tac [apart_def] >> metis_tac []
QED

(* ---- Memory words ---- *)

Theorem lt_w2n[local]:
  w2n (x : word64) < n /\ n < dimword (:64) <=> x <+ n2w n /\ n < dimword (:64)
Proof
  eq_tac >> strip_tac >> fs [wordsTheory.WORD_LO]
QED

Theorem rng_lo[local]:
  n < dimword (:64) ==> (in_rng a n z <=> z - a <+ n2w n)
Proof
  rw [in_rng_def, wordsTheory.WORD_LO]
QED

(* The block's four words are apart, and inside the block. *)
Theorem slot_apart:
  i < 4 /\ j < 4 /\ i <> j ==> apart (a + n2w (8 * i)) 8 (a + n2w (8 * j)) 8
Proof
  rw [apart_def] >> `8 < dimword (:64)` by simp [] >> asm_simp_tac std_ss [rng_lo] >>
  `i = 0 \/ i = 1 \/ i = 2 \/ i = 3` by decide_tac >> `j = 0 \/ j = 1 \/ j = 2 \/ j = 3` by decide_tac >> fs [] >>
  BBLAST_TAC
QED

Theorem slot_in:
  i < 4 /\ in_rng (a + n2w (8 * i)) 8 z ==> in_rng a 32 z
Proof
  strip_tac >> ex_tac rng_sub [`8 * i`, `8`] >> asm_rewrite_tac [] >> simp []
QED

Theorem dword_other:
  apart a 8 b 8 /\ (!z. ~in_rng b 8 z ==> M' z = M z) ==> mem_dword M' a = mem_dword M a
Proof
  strip_tac >> mp_tac (Q.INST [`n` |-> `8`, `m` |-> `8`, `off` |-> `0`] dword_apart) >> simp []
QED

Theorem aligned_sub96[local]:
  aligned 3 (x : word64) ==> aligned 3 (x - 96w)
Proof
  simp_tac std_ss [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

Theorem aligned_add96[local]:
  aligned 3 (x : word64) ==> aligned 3 (x + 96w)
Proof
  simp_tac std_ss [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

(* ---- One instruction ---- *)

Theorem adr_run:
  ra <> 31w /\ a64_ok ms /\ word_at ms.MEM ms.PC (enc (adr ra d)) ==> ?ms'. rrun ms ms' ((ra =+ ms.PC + sw2sw d) ms.REG) 1
Proof
  rewrite_tac [adr_def] >> strip_tac >> drule_all step_adr >> strip_tac >> drule_all set_x_run >> metis_tac []
QED

Theorem x16_run:
  a64_ok ms /\ word_at ms.MEM ms.PC (enc x16_sp) ==> ?ms'. rrun ms ms' ((16w =+ ms.SP_EL0) ms.REG) 1
Proof
  rewrite_tac [x16_sp_def] >> strip_tac >> inst_mp step_from_sp [`ra` |-> `16w`, `i` |-> `0w`] >> asm_simp_tac (srw_ss()) [] >>
  strip_tac >> drule_all set_x_run >> metis_tac []
QED

Theorem zero_run:
  a64_ok ms /\ word_at ms.MEM ms.PC (enc (Data (AddSubShiftedRegister@64 (1w, T, F, ShiftType_LSL, 11w, 0w, 11w, 11w)))) ==>
  ?ms'. rrun ms ms' ((11w =+ 0w) ms.REG) 1
Proof
  strip_tac >> inst_mp step_sub [`ra` |-> `11w`, `rb` |-> `11w`, `rc` |-> `11w`] >> asm_simp_tac (srw_ss()) [] >>
  strip_tac >> drule_all set_x_run >> metis_tac []
QED

Theorem movz1_val[local]:
  bit_field_insert (w2n (((0w : word2) @@ (0w : word4)) : word6) + 15) (w2n (((0w : word2) @@ (0w : word4)) : word6)) (1w : word16)
    (0w : word64) = 1w
Proof
  EVAL_TAC
QED

Theorem one_run:
  a64_ok ms /\ word_at ms.MEM ms.PC (enc (Data (MoveWide@64 (1w, MoveWideOp_Z, 0w, 1w, 11w)))) ==>
  ?ms'. rrun ms ms' ((11w =+ 1w) ms.REG) 1
Proof
  strip_tac >> inst_mp step_movz [`ra` |-> `11w`, `hw` |-> `0w`, `i` |-> `1w`] >> rewrite_tac [movz1_val] >>
  asm_simp_tac (srw_ss()) [] >> strip_tac >> drule_all set_x_run >> metis_tac []
QED

Theorem cbz_fall:
  rt <> 31w /\ a64_ok ms /\ low (ms.PC + off19 e) /\ ms.REG rt <> 0w /\
  word_at ms.MEM ms.PC (enc (Branch (CompareAndBranch@64 (1w, T, off19 e, rt)))) ==>
  rrun ms (next_pc ms) ms.REG 1
Proof
  strip_tac >> drule_all step_cbz >> asm_rewrite_tac [] >> strip_tac >> rewrite_tac [rrun_def] >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (fs [a64_ok_def, next_pc_def] >> metis_tac [aligned_off])
  >> simp [next_pc_def]
QED

Theorem sub_sp_run:
  a64_ok ms /\ word_at ms.MEM ms.PC (enc sub_sp) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.REG = ms.REG /\ ms'.SP_EL0 = ms.SP_EL0 - 96w /\
        ms'.PC = ms.PC + 4w
Proof
  rewrite_tac [sub_sp_def] >> strip_tac >> drule_all step_sub_sp >> strip_tac >>
  qexists_tac `ms with <| PC := ms.PC + 4w ; SP_EL0 := ms.SP_EL0 - w2w (96w : word12) ; branch_hint := NONE |>` >>
  rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (fs [a64_ok_def] >> metis_tac [aligned_off])
  >> simp [] >> EVAL_TAC
QED

Theorem add_sp_run:
  a64_ok ms /\ word_at ms.MEM ms.PC (enc add_sp) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.REG = ms.REG /\ ms'.SP_EL0 = ms.SP_EL0 + 96w /\
        ms'.PC = ms.PC + 4w
Proof
  rewrite_tac [add_sp_def] >> strip_tac >> drule_all step_add_sp >> strip_tac >>
  qexists_tac `ms with <| PC := ms.PC + 4w ; SP_EL0 := ms.SP_EL0 + w2w (96w : word12) ; branch_hint := NONE |>` >>
  rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (fs [a64_ok_def] >> metis_tac [aligned_off])
  >> simp [] >> EVAL_TAC
QED

(* A jump through a register, to an aligned low address. *)
Theorem jmp_run:
  rb <> 31w /\ a64_ok ms /\ low (ms.REG rb) /\ aligned 2 (ms.REG rb) /\
  word_at ms.MEM ms.PC (enc (Branch (BranchRegister (rb, BranchType_JMP)))) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.REG = ms.REG /\ ms'.SP_EL0 = ms.SP_EL0 /\
        ms'.PC = ms.REG rb
Proof
  strip_tac >> drule_all step_br >> strip_tac >> qexists_tac `goto_pc ms (ms.REG rb)` >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- fs [a64_ok_def, goto_pc_def]
  >> simp [goto_pc_def]
QED

Theorem ret_run:
  rb <> 31w /\ a64_ok ms /\ low (ms.REG rb) /\ aligned 2 (ms.REG rb) /\
  word_at ms.MEM ms.PC (enc (Branch (BranchRegister (rb, BranchType_RET)))) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.REG = ms.REG /\ ms'.SP_EL0 = ms.SP_EL0 /\
        ms'.PC = ms.REG rb
Proof
  strip_tac >> drule_all step_ret >> strip_tac >>
  qexists_tac `ms with <| PC := ms.REG rb ; branch_hint := SOME BranchType_RET |>` >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- fs [a64_ok_def]
  >> simp []
QED

Theorem b_run:
  a64_ok ms /\ low (ms.PC + off26 b) /\ word_at ms.MEM ms.PC (enc (Branch (BranchImmediate (off26 b, BranchType_JMP)))) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.REG = ms.REG /\ ms'.SP_EL0 = ms.SP_EL0 /\
        ms'.PC = ms.PC + off26 b
Proof
  strip_tac >> drule_all step_b >> strip_tac >> qexists_tac `goto_pc ms (ms.PC + off26 b)` >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def])
  >- (`aligned 2 (ms.PC + off26 b)` by metis_tac [aligned_off, a64_ok_def] >> fs [a64_ok_def, goto_pc_def])
  >> simp [goto_pc_def]
QED

(* Runs one instruction by its rrun lemma, naming the state nm, and puts the pc at pc. *)
fun rr th insts nm pc = (
  inst_mp th insts >>
  impl_tac >- (asm_rewrite_tac [at_add] >> asm_simp_tac (srw_ss()) [upd, at_0]) >>
  disch_then (qx_choose_then nm (strip_assume_tac o REWRITE_RULE [rrun_def])) >>
  subgoal pc >- (asm_rewrite_tac [at_add] >> simp_tac std_ss []));

(* ---- The stub ---- *)

Theorem stub_correct:
  a64_ok ms /\ code_at ms.MEM ms.PC (stub_code l b) /\ low (ms.PC + 4w + off26 b) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.SP_EL0 = ms.SP_EL0 /\
        ms'.REG = (10w =+ ms.PC + sw2sw l) ms.REG /\ ms'.PC = ms.PC + 4w + off26 b
Proof
  rewrite_tac [stub_code_def, code_at_def] >> strip_tac >>
  inst_mp adr_run [`ra` |-> `10w`, `d` |-> `l`] >> impl_tac >- asm_simp_tac (srw_ss()) [] >>
  disch_then (qx_choose_then `ms1` (strip_assume_tac o REWRITE_RULE [rrun_def])) >>
  inst_mp b_run [`ms` |-> `ms1`, `b` |-> `b`] >> impl_tac >- fs [] >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qexists_tac `ms2` >> rpt conj_tac >- chain_tac rtc_trans [] >> fs []
QED

Theorem saved12_el:
  j < 12 ==> EL j saved12 <> 10w /\ EL j saved12 <> 16w /\ EL j saved12 <> 31w /\ 10w <> EL j saved12 /\
             16w <> EL j saved12
Proof
  strip_tac >> `MEM (EL j saved12) saved12` by (irule EL_MEM >> simp [tramp_lens]) >> pop_assum mp_tac >>
  rewrite_tac [saved12_def, MEM] >> strip_tac >> asm_rewrite_tac [] >> EVAL_TAC
QED

Theorem saved12_facts:
  ALL_DISTINCT saved12 /\ ~MEM 16w saved12 /\ ~MEM 31w saved12 /\ ~MEM 9w saved12 /\ ~MEM 10w saved12 /\
  EL 11 saved12 = 30w
Proof
  EVAL_TAC
QED

(* Runs tac only on a goal free of instruction encodings: the simplifier would evaluate the encoder. *)
fun nocode tac (g as (_, w)) =
  if can (find_term (fn t => is_const t andalso mem (fst (dest_const t)) ["word_at", "code_at", "enc"])) w then NO_TAC g
  else tac g;

(* Closes a run lemma's side conditions: literals, assumptions, and facts one assumption rewrites to another. *)
val gimpl = rpt conj_tac >> TRY (nocode (simp [saved12_facts, tramp_lens]) >> NO_TAC) >> TRY (first_assum ACCEPT_TAC) >>
  TRY (FIRST_ASSUM (fn th => rewrite_tac [th] >> first_assum ACCEPT_TAC) >> NO_TAC) >> asm_rewrite_tac [];

(* ---- cake_enter: the frame ---- *)

Theorem push_correct:
  a64_ok ms /\ aligned 3 ms.SP_EL0 /\ code_at ms.MEM (at p 0) push_code /\ ms.PC = at p 0 /\
  apart (ms.SP_EL0 - 96w) 96 p 56 ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.PC = at p 14 /\ ms'.SP_EL0 = ms.SP_EL0 - 96w /\
        ms'.REG = (16w =+ ms.SP_EL0 - 96w) ms.REG /\
        (!j. j < 12 ==> mem_dword ms'.MEM (ms.SP_EL0 - 96w + n2w (8 * j)) = ms.REG (EL j saved12)) /\
        !z. ~in_rng (ms.SP_EL0 - 96w) 96 z ==> ms'.MEM z = ms.MEM z
Proof
  strip_tac >> `apart (ms.SP_EL0 - 96w) 96 (at p 0) 56` by asm_rewrite_tac [at_0] >>
  `!M. (!z. ~in_rng (ms.SP_EL0 - 96w) 96 z ==> M z = ms.MEM z) ==>
       word_at M (at p 0) (enc sub_sp) /\ word_at M (at p 1) (enc x16_sp) /\ code_at M (at p 2) (strs 16w 0 saved12)`
    by (rpt gen_tac >> strip_tac >>
        `code_at M (at p 0) push_code`
          by (ex_tac code_keep_apart [`ms.MEM`, `96`, `ms.SP_EL0 - 96w`] >> rewrite_tac [tramp_lens] >>
              CONV_TAC numLib.REDUCE_CONV >> asm_rewrite_tac [] >> nocode (simp [])) >>
        pop_assum mp_tac >> rewrite_tac [push_code_def, APPEND, code_at_at] >> simp_tac std_ss []) >>
  first_assum (qspec_then `ms.MEM` mp_tac) >> impl_tac >- (simp []) >> strip_tac >>
  inst_mp sub_sp_run [] >> impl_tac >- (asm_rewrite_tac []) >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.PC = at p 1` by (asm_rewrite_tac [at_add] >> simp_tac std_ss []) >>
  rr x16_run [`ms` |-> `ms1`] `ms2` `ms2.PC = at p 2` >>
  `ms2.REG 16w = ms.SP_EL0 - 96w` by (asm_simp_tac (srw_ss()) [upd]) >>
  mp_tac (Q.SPECL [`saved12`, `0`, `ms2`] (Q.INST [`rn` |-> `16w`] strs_correct)) >>
  impl_tac
  >- (rpt conj_tac
      >- EVAL_TAC >- EVAL_TAC >- first_assum ACCEPT_TAC
      >- (qpat_assum `ms2.REG 16w = _` (fn th => rewrite_tac [th]) >> irule aligned_sub96 >> first_assum ACCEPT_TAC)
      >- EVAL_TAC
      >> rpt strip_tac >> qpat_x_assum `!M. _ ==> _ /\ _ /\ code_at _ _ _` (qspec_then `M` mp_tac) >>
      impl_tac
      >- (rpt strip_tac >> first_x_assum (qspec_then `z` mp_tac) >>
            qpat_assum `ms2.REG 16w = _` (fn th => rewrite_tac [th, saved12_def, LENGTH]) >>
            CONV_TAC numLib.REDUCE_CONV >> asm_rewrite_tac [wordsTheory.WORD_ADD_0])
      >> (strip_tac >> asm_rewrite_tac [])) >>
  disch_then (qx_choose_then `ms3` strip_assume_tac) >>
  qexists_tac `ms3` >> rpt conj_tac
  >- (chain_tac rtc_trans [])
  >- (asm_rewrite_tac [])
  >- (asm_rewrite_tac [tramp_lens, at_add] >> simp_tac std_ss [])
  >- (fs [])
  >- (fs [])
  >- (rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >> drule saved12_el >> asm_simp_tac (srw_ss()) [upd, tramp_lens])
  >> (rpt strip_tac >> `ms3.MEM z = ms2.MEM z` suffices_by fs [] >> first_x_assum irule >> fs [tramp_lens])
QED

(* ---- cake_enter: the guard and the jump ---- *)

Theorem guard_correct:
  a64_ok ms /\ ms.PC = at p 0 /\ code_at ms.MEM (at p 0) (guard_code d e r) /\ rb = p + sw2sw d /\ aligned 3 rb /\
  apart rb 32 p 40 /\ mem_dword ms.MEM rb <> 0w /\ low (p + 8w + off19 e) /\ low (ms.REG 10w) /\ aligned 2 (ms.REG 10w) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.PC = ms.REG 10w /\ ms'.SP_EL0 = ms.SP_EL0 /\
        ms'.REG 9w = rb /\ ms'.REG 11w = 0w /\ ms'.REG 28w = mem_dword ms.MEM (rb + 8w) /\
        ms'.REG 25w = mem_dword ms.MEM (rb + 16w) /\ ms'.REG 27w = mem_dword ms.MEM (rb + 24w) /\
        ms'.REG 30w = p + 32w + sw2sw r /\
        (!x. ~MEM x [9w; 11w; 25w; 27w; 28w; 30w] ==> ms'.REG x = ms.REG x) /\
        mem_dword ms'.MEM rb = 0w /\ !z. ~in_rng rb 8 z ==> ms'.MEM z = ms.MEM z
Proof
  strip_tac >> qpat_x_assum `rb = _` (assume_tac o SYM) >>
  `!M. (!z. ~in_rng rb 8 z ==> M z = ms.MEM z) ==>
       word_at M (at p 0) (enc (adr 9w d)) /\ word_at M (at p 1) (enc (ldri 11w 9w 0)) /\
       word_at M (at p 2) (enc (Branch (CompareAndBranch@64 (1w, T, off19 e, 11w)))) /\
       word_at M (at p 3) (enc (Data (AddSubShiftedRegister@64 (1w, T, F, ShiftType_LSL, 11w, 0w, 11w, 11w)))) /\
       word_at M (at p 4) (enc (stri 11w 9w 0)) /\ word_at M (at p 5) (enc (ldri 28w 9w 1)) /\
       word_at M (at p 6) (enc (ldri 25w 9w 2)) /\ word_at M (at p 7) (enc (ldri 27w 9w 3)) /\
       word_at M (at p 8) (enc (adr 30w r)) /\ word_at M (at p 9) (enc (Branch (BranchRegister (10w, BranchType_JMP))))`
    by (rpt gen_tac >> strip_tac >>
        `apart rb 8 (at p 0) 40` by (rewrite_tac [at_0] >> ex_tac apart_shrink_l [`32`] >> asm_rewrite_tac [] >> simp []) >>
        `code_at M (at p 0) (guard_code d e r)`
          by (ex_tac code_keep_apart [`ms.MEM`, `8`, `rb`] >> rewrite_tac [tramp_lens] >>
              CONV_TAC numLib.REDUCE_CONV >> asm_rewrite_tac [] >> nocode (simp [])) >>
        pop_assum mp_tac >> rewrite_tac [guard_code_def, code_at_at] >> simp_tac std_ss [code_at_def]) >>
  first_assum (qspec_then `ms.MEM` mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  rr adr_run [`ra` |-> `9w`, `d` |-> `d`] `ms1` `ms1.PC = at p 1` >>
  `ms1.REG 9w = rb` by (asm_simp_tac (srw_ss()) [upd, at_0]) >>
  rr ldri_correct [`rt` |-> `11w`, `rn` |-> `9w`, `i` |-> `0`, `ms` |-> `ms1`] `ms2` `ms2.PC = at p 2` >>
  `ms2.REG 11w = mem_dword ms.MEM rb` by asm_simp_tac (srw_ss()) [upd] >>
  `low (at p 2 + off19 e)` by (`at p 2 = p + 8w` by simp [at_def] >> asm_rewrite_tac []) >>
  inst_mp cbz_fall [`rt` |-> `11w`, `e` |-> `e`, `ms` |-> `ms2`] >> impl_tac >- gimpl >>
  strip_tac >> qabbrev_tac `ms3 = next_pc ms2` >>
  qpat_x_assum `rrun ms2 ms3 _ _` (strip_assume_tac o REWRITE_RULE [rrun_def]) >>
  `ms3.PC = at p 3` by (asm_rewrite_tac [] >> simp [at_def]) >>
  rr zero_run [`ms` |-> `ms3`] `ms4` `ms4.PC = at p 4` >>
  `ms4.REG 9w = rb /\ ms4.REG 11w = 0w` by (asm_simp_tac (srw_ss()) [upd, at_0]) >>
  mp_tac (Q.INST [`rt` |-> `11w`, `rn` |-> `9w`, `i` |-> `0`, `ms` |-> `ms4`] stri_correct) >>
  impl_tac >- gimpl >>
  disch_then (qx_choose_then `ms5` strip_assume_tac) >>
  `ms5.PC = at p 5` by (asm_rewrite_tac [at_add] >> simp_tac std_ss []) >>
  `!z. ~in_rng rb 8 z ==> ms5.MEM z = ms.MEM z` by (rpt strip_tac >> fs []) >>
  first_assum (qspec_then `ms5.MEM` mp_tac) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  `mem_dword ms5.MEM (rb + 8w) = mem_dword ms.MEM (rb + 8w) /\ mem_dword ms5.MEM (rb + 16w) = mem_dword ms.MEM (rb + 16w) /\
   mem_dword ms5.MEM (rb + 24w) = mem_dword ms.MEM (rb + 24w)`
    by (rpt conj_tac >> ex_tac dword_after [`8`] >> asm_rewrite_tac [] >> simp []) >>
  `ms5.REG 9w = rb` by (qpat_assum `ms5.REG = _` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
  `mem_dword ms5.MEM rb = 0w`
    by (qpat_assum `mem_dword ms5.MEM (ms4.REG 9w + _) = _` mp_tac >> pa `ms4.REG 9w = rb` >> pa `ms4.REG 11w = _` >> fin) >>
  rr ldri_correct [`rt` |-> `28w`, `rn` |-> `9w`, `i` |-> `1`, `ms` |-> `ms5`] `ms6` `ms6.PC = at p 6` >>
  rr ldri_correct [`rt` |-> `25w`, `rn` |-> `9w`, `i` |-> `2`, `ms` |-> `ms6`] `ms7` `ms7.PC = at p 7` >>
  rr ldri_correct [`rt` |-> `27w`, `rn` |-> `9w`, `i` |-> `3`, `ms` |-> `ms7`] `ms8` `ms8.PC = at p 8` >>
  rr adr_run [`ra` |-> `30w`, `d` |-> `r`, `ms` |-> `ms8`] `ms9` `ms9.PC = at p 9` >>
  `ms9.REG 10w = ms.REG 10w` by asm_simp_tac (srw_ss()) [upd] >>
  inst_mp jmp_run [`rb` |-> `10w`, `ms` |-> `ms9`] >> impl_tac >- gimpl >>
  disch_then (qx_choose_then `ms10` strip_assume_tac) >>
  qexists_tac `ms10` >> rpt conj_tac
  >- chain_tac rtc_trans []
  >> (asm_rewrite_tac [] >> asm_simp_tac (srw_ss()) [upd, at_def, at_0] >> rpt strip_tac >> fs [upd])
QED

(* ---- cake_enter, from the stub ---- *)

Theorem enter_correct:
  a64_ok ms /\ code_at ms.MEM ms.PC (stub_code l b) /\ ms.PC + 4w + off26 b = tb /\ low tb /\
  code_at ms.MEM tb (enter_code d e r) /\ aligned 3 ms.SP_EL0 /\ rb = tb + 56w + sw2sw d /\ aligned 3 rb /\
  apart (ms.SP_EL0 - 96w) 96 tb 96 /\ apart rb 32 tb 96 /\ apart (ms.SP_EL0 - 96w) 96 rb 32 /\
  mem_dword ms.MEM rb <> 0w /\ low (tb + 64w + off19 e) /\ lbl = ms.PC + sw2sw l /\ low lbl /\ aligned 2 lbl ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.PC = lbl /\ ms'.SP_EL0 = ms.SP_EL0 - 96w /\
        (!j. j < 12 ==> mem_dword ms'.MEM (ms.SP_EL0 - 96w + n2w (8 * j)) = ms.REG (EL j saved12)) /\
        mem_dword ms'.MEM rb = 0w /\ ms'.REG 28w = mem_dword ms.MEM (rb + 8w) /\
        ms'.REG 25w = mem_dword ms.MEM (rb + 16w) /\ ms'.REG 27w = mem_dword ms.MEM (rb + 24w) /\
        ms'.REG 30w = tb + 88w + sw2sw r /\ (!k. k < 4 ==> ms'.REG (n2w k) = ms.REG (n2w k)) /\
        !z. ~in_rng (ms.SP_EL0 - 96w) 96 z /\ ~in_rng rb 8 z ==> ms'.MEM z = ms.MEM z
Proof
  strip_tac >> qpat_x_assum `rb = _` (assume_tac o SYM) >> qpat_x_assum `lbl = _` (assume_tac o SYM) >>
  inst_mp stub_correct [`ms` |-> `ms`, `l` |-> `l`, `b` |-> `b`] >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `ms1.PC = at tb 0` by asm_rewrite_tac [at_0] >>
  `at tb 14 = tb + 56w` by simp [at_def] >>
  `code_at ms1.MEM (at tb 0) push_code /\ code_at ms1.MEM (at tb 14) (guard_code d e r)`
    by (qpat_x_assum `code_at ms.MEM tb (enter_code _ _ _)` mp_tac >>
        asm_rewrite_tac [enter_code_def, code_at_append, tramp_lens, at_0] >> simp []) >>
  `apart (ms.SP_EL0 - 96w) 96 tb 56` by (ex_tac apart_shrink [`96`] >> asm_rewrite_tac [] >> simp []) >>
  inst_mp push_correct [`ms` |-> `ms1`, `p` |-> `tb`] >> impl_tac >- asm_rewrite_tac [at_0] >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `apart (ms.SP_EL0 - 96w) 96 (at tb 14) 40` by (asm_rewrite_tac [] >> ex_tac apart_in [`96`] >> asm_rewrite_tac [] >> simp []) >>
  `apart rb 32 (at tb 14) 40` by (asm_rewrite_tac [] >> ex_tac apart_in [`96`] >> asm_rewrite_tac [] >> simp []) >>
  `code_at ms2.MEM (at tb 14) (guard_code d e r)`
    by (ex_tac code_keep_apart [`ms1.MEM`, `96`, `ms.SP_EL0 - 96w`] >> rewrite_tac [tramp_lens] >>
        CONV_TAC numLib.REDUCE_CONV >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (nocode (simp []) >> NO_TAC) >>
        rpt strip_tac >> qpat_x_assum `!z. ~in_rng (ms1.SP_EL0 - 96w) 96 z ==> _` irule >> asm_rewrite_tac []) >>
  `!off. off + 8 <= 32 ==> mem_dword ms2.MEM (rb + n2w off) = mem_dword ms.MEM (rb + n2w off)`
    by (rpt strip_tac >> ex_tac dword_apart [`ms.SP_EL0 - 96w`, `96`, `32`] >> rpt conj_tac
        >- (irule apart_sym >> first_assum ACCEPT_TAC)
        >- (rpt strip_tac >> qpat_x_assum `!z. ~in_rng (ms1.SP_EL0 - 96w) 96 z ==> _` (qspec_then `z` mp_tac) >>
              asm_rewrite_tac [])
        >> (asm_rewrite_tac [] >> simp [])) >>
  `mem_dword ms2.MEM rb = mem_dword ms.MEM rb /\ mem_dword ms2.MEM (rb + 8w) = mem_dword ms.MEM (rb + 8w) /\
   mem_dword ms2.MEM (rb + 16w) = mem_dword ms.MEM (rb + 16w) /\ mem_dword ms2.MEM (rb + 24w) = mem_dword ms.MEM (rb + 24w)`
    by (rpt conj_tac
        >- (first_x_assum (qspec_then `0` mp_tac) >> simp [])
        >- (first_x_assum (qspec_then `8` mp_tac) >> simp [])
        >- (first_x_assum (qspec_then `16` mp_tac) >> simp [])
        >> first_x_assum (qspec_then `24` mp_tac) >> simp []) >>
  `ms2.REG 10w = lbl` by asm_simp_tac (srw_ss()) [upd] >>
  inst_mp guard_correct [`ms` |-> `ms2`, `p` |-> `at tb 14`, `rb` |-> `rb`, `d` |-> `d`, `e` |-> `e`, `r` |-> `r`] >>
  `code_at ms2.MEM (tb + 56w) (guard_code d e r)`
    by (qpat_assum `code_at ms2.MEM (at tb 14) _` mp_tac >> simp_tac std_ss [at_def]) >>
  impl_tac
  >- (asm_rewrite_tac [at_0] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
      TRY (qpat_x_assum `tb + 56w + sw2sw d = rb` (SUBST1_TAC o SYM) >> rewrite_tac [] >> NO_TAC) >>
      TRY (qpat_x_assum `low (tb + 64w + _)` mp_tac >> simp [] >> NO_TAC))
  >> disch_then (qx_choose_then `ms3` strip_assume_tac) >>
  `apart (ms.SP_EL0 - 96w) 96 rb 8` by (ex_tac apart_shrink [`32`] >> asm_rewrite_tac [] >> simp []) >>
  qexists_tac `ms3` >> rpt conj_tac
  >- chain_tac rtc_trans []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- fs []
  >- (rpt strip_tac >>
      `mem_dword ms3.MEM (ms.SP_EL0 - 96w + n2w (8 * j)) = mem_dword ms2.MEM (ms.SP_EL0 - 96w + n2w (8 * j))`
        by (ex_tac dword_apart [`rb`, `8`, `96`] >> asm_rewrite_tac [] >> simp []) >>
      asm_rewrite_tac [] >> qpat_x_assum `!j. j < 12 ==> mem_dword ms2.MEM _ = _` (qspec_then `j` mp_tac) >>
      drule saved12_el >> asm_simp_tac (srw_ss()) [upd])
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- asm_rewrite_tac []
  >- (asm_rewrite_tac [] >> simp [])
  >- (rpt strip_tac >> `k = 0 \/ k = 1 \/ k = 2 \/ k = 3` by decide_tac >> fs [upd])
  >> rpt strip_tac >> fs []
QED

(* ---- The return path ---- *)

Theorem return_correct:
  a64_ok ms /\ ms.PC = at p 0 /\ code_at ms.MEM (at p 0) (return_code d) /\ rb = p + sw2sw d /\ aligned 3 rb /\
  aligned 3 ms.SP_EL0 /\ apart rb 32 p 84 /\ apart ms.SP_EL0 96 rb 32 /\
  low (mem_dword ms.MEM (ms.SP_EL0 + 88w)) /\ aligned 2 (mem_dword ms.MEM (ms.SP_EL0 + 88w)) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ ms'.SP_EL0 = ms.SP_EL0 + 96w /\ ms'.PC = mem_dword ms.MEM (ms.SP_EL0 + 88w) /\
        (!j. j < 12 ==> ms'.REG (EL j saved12) = mem_dword ms.MEM (ms.SP_EL0 + n2w (8 * j))) /\
        mem_dword ms'.MEM rb = 1w /\ mem_dword ms'.MEM (rb + 8w) = ms.REG 28w /\ mem_dword ms'.MEM (rb + 16w) = ms.REG 25w /\
        mem_dword ms'.MEM (rb + 24w) = ms.REG 27w /\ !z. ~in_rng rb 32 z ==> ms'.MEM z = ms.MEM z
Proof
  strip_tac >> qpat_x_assum `rb = _` (assume_tac o SYM) >>
  `!M. (!z. ~in_rng rb 32 z ==> M z = ms.MEM z) ==>
       word_at M (at p 0) (enc (adr 9w d)) /\ word_at M (at p 1) (enc (stri 28w 9w 1)) /\
       word_at M (at p 2) (enc (stri 25w 9w 2)) /\ word_at M (at p 3) (enc (stri 27w 9w 3)) /\
       word_at M (at p 4) (enc (Data (MoveWide@64 (1w, MoveWideOp_Z, 0w, 1w, 11w)))) /\
       word_at M (at p 5) (enc (stri 11w 9w 0)) /\ word_at M (at p 6) (enc x16_sp) /\
       code_at M (at p 7) (ldrs 16w 0 saved12) /\ word_at M (at p 19) (enc add_sp) /\
       word_at M (at p 20) (enc (Branch (BranchRegister (30w, BranchType_RET))))`
    by (rpt gen_tac >> strip_tac >>
        `apart rb 32 (at p 0) 84` by asm_rewrite_tac [at_0] >>
        `code_at M (at p 0) (return_code d)`
          by (ex_tac code_keep_apart [`ms.MEM`, `32`, `rb`] >> rewrite_tac [tramp_lens] >>
              CONV_TAC numLib.REDUCE_CONV >> asm_rewrite_tac [] >> nocode (simp [])) >>
        pop_assum mp_tac >> rewrite_tac [return_code_def, APPEND, code_at_at] >> simp_tac std_ss [] >>
        rewrite_tac [code_at_app, ldrs_len, tramp_lens] >> simp_tac std_ss [code_at_at, code_at_def]) >>
  first_assum (qspec_then `ms.MEM` mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  `!z. (in_rng (rb + 8w) 8 z ==> in_rng rb 32 z) /\ (in_rng (rb + 16w) 8 z ==> in_rng rb 32 z) /\
       (in_rng (rb + 24w) 8 z ==> in_rng rb 32 z) /\ (in_rng rb 8 z ==> in_rng rb 32 z)`
    by (gen_tac >> rpt conj_tac >> strip_tac
        >- (ex_tac slot_in [`1`] >> asm_simp_tac (srw_ss()) [])
        >- (ex_tac slot_in [`2`] >> asm_simp_tac (srw_ss()) [])
        >- (ex_tac slot_in [`3`] >> asm_simp_tac (srw_ss()) [])
        >> ex_tac slot_in [`0`] >> asm_simp_tac (srw_ss()) []) >>
  `apart (rb + 8w) 8 (rb + 16w) 8 /\ apart (rb + 8w) 8 (rb + 24w) 8 /\ apart (rb + 8w) 8 rb 8 /\
   apart (rb + 16w) 8 (rb + 24w) 8 /\ apart (rb + 16w) 8 rb 8 /\ apart (rb + 24w) 8 rb 8`
    by (rpt conj_tac
        >- (mp_tac (Q.INST [`a` |-> `rb`, `i` |-> `1`, `j` |-> `2`] slot_apart) >> simp [])
        >- (mp_tac (Q.INST [`a` |-> `rb`, `i` |-> `1`, `j` |-> `3`] slot_apart) >> simp [])
        >- (mp_tac (Q.INST [`a` |-> `rb`, `i` |-> `1`, `j` |-> `0`] slot_apart) >> simp [])
        >- (mp_tac (Q.INST [`a` |-> `rb`, `i` |-> `2`, `j` |-> `3`] slot_apart) >> simp [])
        >- (mp_tac (Q.INST [`a` |-> `rb`, `i` |-> `2`, `j` |-> `0`] slot_apart) >> simp [])
        >> mp_tac (Q.INST [`a` |-> `rb`, `i` |-> `3`, `j` |-> `0`] slot_apart) >> simp []) >>
  rr adr_run [`ra` |-> `9w`, `d` |-> `d`] `ms1` `ms1.PC = at p 1` >>
  `ms1.REG 9w = rb` by (asm_simp_tac (srw_ss()) [upd, at_0]) >>
  `ms1.REG 28w = ms.REG 28w /\ ms1.REG 25w = ms.REG 25w /\ ms1.REG 27w = ms.REG 27w` by asm_simp_tac (srw_ss()) [upd] >>
  (* 1: x28 *)
  mp_tac (Q.INST [`rt` |-> `28w`, `rn` |-> `9w`, `i` |-> `1`, `ms` |-> `ms1`] stri_correct) >>
  impl_tac >- gimpl >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `ms2.REG 9w = rb` by (qpat_assum `ms2.REG = _` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
  `ms2.PC = at p 2` by (asm_rewrite_tac [at_add] >> simp_tac std_ss []) >>
  `mem_dword ms2.MEM (rb + 8w) = ms.REG 28w` by (qpat_x_assum `mem_dword ms2.MEM _ = _` mp_tac >> asm_simp_tac (srw_ss()) []) >>
  `!z. ~in_rng (rb + 8w) 8 z ==> ms2.MEM z = ms1.MEM z`
    by (qpat_x_assum `!z. ~in_rng _ 8 z ==> ms2.MEM z = _` mp_tac >> asm_simp_tac (srw_ss()) []) >>
  `!z. ~in_rng rb 32 z ==> ms2.MEM z = ms.MEM z` by (rpt strip_tac >> fs [] >> metis_tac []) >>
  first_assum (qspec_then `ms2.MEM` mp_tac) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  (* 2: x25 *)
  mp_tac (Q.INST [`rt` |-> `25w`, `rn` |-> `9w`, `i` |-> `2`, `ms` |-> `ms2`] stri_correct) >>
  impl_tac >- gimpl >> disch_then (qx_choose_then `ms3` strip_assume_tac) >>
  `ms3.REG 9w = rb` by (qpat_assum `ms3.REG = _` (fn th => rewrite_tac [th]) >> first_assum ACCEPT_TAC) >>
  `ms3.PC = at p 3` by (asm_rewrite_tac [at_add] >> simp_tac std_ss []) >>
  `mem_dword ms3.MEM (rb + 16w) = ms.REG 25w` by (qpat_x_assum `mem_dword ms3.MEM _ = _` mp_tac >> pa `ms2.REG 9w = rb` >> pa `ms2.REG = _` >> pa `ms1.REG 25w = _` >> fin) >>
  `!z. ~in_rng (rb + 16w) 8 z ==> ms3.MEM z = ms2.MEM z`
    by (qpat_x_assum `!z. ~in_rng _ 8 z ==> ms3.MEM z = _` mp_tac >> pa `ms2.REG 9w = rb` >> fin) >>
  `!z. ~in_rng rb 32 z ==> ms3.MEM z = ms.MEM z` by (rpt strip_tac >> metis_tac []) >>
  first_assum (qspec_then `ms3.MEM` mp_tac) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  (* 3: x27 *)
  mp_tac (Q.INST [`rt` |-> `27w`, `rn` |-> `9w`, `i` |-> `3`, `ms` |-> `ms3`] stri_correct) >>
  impl_tac >- gimpl >> disch_then (qx_choose_then `ms4` strip_assume_tac) >>
  `ms4.PC = at p 4` by (asm_rewrite_tac [at_add] >> simp_tac std_ss []) >>
  `mem_dword ms4.MEM (rb + 24w) = ms.REG 27w` by (qpat_x_assum `mem_dword ms4.MEM _ = _` mp_tac >> pa `ms3.REG 9w = rb` >> pa `ms3.REG = _` >> pa `ms2.REG = _` >> pa `ms1.REG 27w = _` >> fin) >>
  `!z. ~in_rng (rb + 24w) 8 z ==> ms4.MEM z = ms3.MEM z`
    by (qpat_x_assum `!z. ~in_rng _ 8 z ==> ms4.MEM z = _` mp_tac >> pa `ms3.REG 9w = rb` >> fin) >>
  `!z. ~in_rng rb 32 z ==> ms4.MEM z = ms.MEM z` by (rpt strip_tac >> metis_tac []) >>
  first_assum (qspec_then `ms4.MEM` mp_tac) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  (* 4: x11 := 1; 5: can_enter *)
  rr one_run [`ms` |-> `ms4`] `ms5` `ms5.PC = at p 5` >>
  `ms5.REG 9w = rb /\ ms5.REG 11w = 1w`
    by (pa `ms5.REG = _` >> simp_tac (srw_ss()) [upd] >> pa `ms4.REG = _` >> pa `ms3.REG 9w = rb`) >>
  mp_tac (Q.INST [`rt` |-> `11w`, `rn` |-> `9w`, `i` |-> `0`, `ms` |-> `ms5`] stri_correct) >>
  impl_tac >- gimpl >> disch_then (qx_choose_then `ms6` strip_assume_tac) >>
  `ms6.PC = at p 6` by (asm_rewrite_tac [at_add] >> simp_tac std_ss []) >>
  `mem_dword ms6.MEM rb = 1w` by (qpat_x_assum `mem_dword ms6.MEM _ = _` mp_tac >> pa `ms5.REG 9w = rb` >> pa `ms5.REG 11w = _` >> fin) >>
  `!z. ~in_rng rb 8 z ==> ms6.MEM z = ms5.MEM z` by (qpat_x_assum `!z. ~in_rng _ 8 z ==> ms6.MEM z = _` mp_tac >> pa `ms5.REG 9w = rb` >> fin) >>
  `!z. ~in_rng rb 32 z ==> ms6.MEM z = ms.MEM z` by (rpt strip_tac >> fs [] >> metis_tac []) >>
  first_assum (qspec_then `ms6.MEM` mp_tac) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  (* the block's words *)
  `mem_dword ms6.MEM (rb + 8w) = ms.REG 28w`
    by (`mem_dword ms6.MEM (rb + 8w) = mem_dword ms5.MEM (rb + 8w)` by (ex_tac dword_other [`rb`] >> fs []) >>
        `mem_dword ms4.MEM (rb + 8w) = mem_dword ms3.MEM (rb + 8w)` by (ex_tac dword_other [`rb + 24w`] >> fs []) >>
        `mem_dword ms3.MEM (rb + 8w) = mem_dword ms2.MEM (rb + 8w)` by (ex_tac dword_other [`rb + 16w`] >> fs []) >>
        fs []) >>
  `mem_dword ms6.MEM (rb + 16w) = ms.REG 25w`
    by (`mem_dword ms6.MEM (rb + 16w) = mem_dword ms5.MEM (rb + 16w)` by (ex_tac dword_other [`rb`] >> fs []) >>
        `mem_dword ms4.MEM (rb + 16w) = mem_dword ms3.MEM (rb + 16w)` by (ex_tac dword_other [`rb + 24w`] >> fs []) >>
        fs []) >>
  `mem_dword ms6.MEM (rb + 24w) = ms.REG 27w`
    by (`mem_dword ms6.MEM (rb + 24w) = mem_dword ms5.MEM (rb + 24w)` by (ex_tac dword_other [`rb`] >> fs []) >>
        fs []) >>
  `!off. off + 8 <= 96 ==> mem_dword ms6.MEM (ms.SP_EL0 + n2w off) = mem_dword ms.MEM (ms.SP_EL0 + n2w off)`
    by (rpt strip_tac >> ex_tac dword_apart [`rb`, `32`, `96`] >> asm_rewrite_tac [] >> simp []) >>
  `ms6.SP_EL0 = ms.SP_EL0` by fs [] >>
  (* 6: x16; 7: the caller's registers; 19: the frame gone; 20: return *)
  rr x16_run [`ms` |-> `ms6`] `ms7` `ms7.PC = at p 7` >>
  `ms7.REG 16w = ms.SP_EL0` by asm_simp_tac (srw_ss()) [upd] >>
  mp_tac (Q.SPECL [`saved12`, `0`, `ms7`] (Q.INST [`rn` |-> `16w`] ldrs_correct)) >>
  impl_tac >- gimpl >>
  disch_then (qx_choose_then `ms8` strip_assume_tac) >>
  `ms8.PC = at p 19` by (asm_rewrite_tac [at_add, tramp_lens] >> simp_tac std_ss []) >>
  `!j. j < 12 ==> ms8.REG (EL j saved12) = mem_dword ms.MEM (ms.SP_EL0 + n2w (8 * j))`
    by (rpt strip_tac >>
        `mem_dword ms6.MEM (ms.SP_EL0 + n2w (8 * j)) = mem_dword ms.MEM (ms.SP_EL0 + n2w (8 * j))`
          by (qpat_assum `!off. off + 8 <= 96 ==> _` (qspec_then `8 * j` mp_tac) >> impl_tac >- decide_tac >>
                disch_then ACCEPT_TAC) >>
        qpat_assum `!j. j < LENGTH saved12 ==> _` (qspec_then `j` mp_tac) >> rewrite_tac [tramp_lens, arithmeticTheory.ADD] >>
        pa `ms7.MEM = _` >> pa `ms7.REG 16w = _` >> asm_rewrite_tac []) >>
  inst_mp add_sp_run [`ms` |-> `ms8`] >> impl_tac >- gimpl >>
  disch_then (qx_choose_then `ms9` strip_assume_tac) >>
  `ms9.PC = at p 20` by (asm_rewrite_tac [at_add] >> simp_tac std_ss []) >>
  `ms9.REG 30w = mem_dword ms.MEM (ms.SP_EL0 + 88w)`
    by (`ms9.REG 30w = ms8.REG (EL 11 saved12)` by asm_rewrite_tac [saved12_facts] >> asm_rewrite_tac [] >> simp []) >>
  inst_mp ret_run [`rb` |-> `30w`, `ms` |-> `ms9`] >> impl_tac >- gimpl >>
  disch_then (qx_choose_then `ms10` strip_assume_tac) >>
  qexists_tac `ms10` >> rpt conj_tac
  >- (chain_tac rtc_trans [])
  >> (fs [])
QED

val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("stub_correct", stub_correct), ("push_correct", push_correct), ("guard_correct", guard_correct),
           ("enter_correct", enter_correct), ("return_correct", return_correct), ("code_keep", code_keep)];
