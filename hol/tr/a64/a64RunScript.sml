(* Backend B, NTL to Arm64 (docs/design/translator.md): the whole function for a program, and what a call of it does.

   a64_words is the function: the shared code first, which saves the caller's registers, loads the VM's, finds the block for the pc, and
   calls vm_step for a hand-over; then the table for jr; then a block for every pc. A program too large for the branches' reach gets the
   shared code alone, which then runs every instruction by vm_step.

   a64_run_correct: a call of it, with a control block that holds a machine state, returns with one that holds the state the machine
   stops in, the same world, and the caller's registers as they were. It is for any program, any fuel, any choice of blocks (cov) and of
   likely jr targets (lk). The steps are the model's own, NextStateARM8. The one thing assumed is vm_call_ok: that a call of the address
   in x1 runs one machine step on the control block, as vm_step does, under the platform's calling convention. *)
Theory a64Run
Ancestors
  list rich_list machine theorems ntl arm8_step a64Step a64Lower a64Data a64Check a64Ops a64Ins a64Block a64Mem
Libs
  wordsLib blastLib a64ChainLib

(* ---- The shared code ---- *)

(* x19 to x28 and the return address. x29 is never touched. *)
Definition saved_def:
  saved = [19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w; 28w; 30w : word5]
End

Definition vregs_def:
  vregs = GENLIST vreg 16
End

Definition mv_def:
  mv rd rs = Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, rs, 31w, rd))
End

(* 0: room on the stack, the caller's registers in it, and the hand-over's address in x7. *)
Definition enter_code_def:
  enter_code =
    [Data (AddSubImmediate@64 (1w, T, F, w2w (96w : word12), 31w, 31w));
     Data (AddSubImmediate@64 (1w, F, F, w2w (0w : word12), 31w, 16w))] ++ strs 16w 0 saved ++ [mv 7w 1w]
End

(* 14: out when the status is not Running. *)
Definition status_code_def:
  status_code = [ldri 16w 0w 2; Branch (CompareAndBranch@64 (1w, F, off19 55w, 16w))]
End

(* One more bounds limit: max(size - i, 0), from the size in x16. *)
Definition lim_code_def:
  lim_code r i = [Data (AddSubImmediate@64 (1w, T, T, w2w (i : word12), 16w, r));
                  Data (ConditionalSelect@64 (1w, F, F, 2w, 31w, r, r))]
End

(* 16: the VM's registers, its fuel and pc, the memory and the limits; then 84, the dispatch. *)
Definition reload_code_def:
  reload_code =
    [ldri 16w 0w 4] ++ ldrs 16w 0 vregs ++
    [ldri 15w 0w 1; ldri 17w 0w 0; ldri 1w 0w 5; ldri 16w 0w 6;
     Data (AddSubImmediate@64 (1w, F, F, w2w (0w : word12), 16w, 2w))] ++
    lim_code 3w 1w ++ lim_code 4w 3w ++ lim_code 5w 7w ++ goto_at 44 84
End

(* 45, p_step: the VM's registers, fuel and pc, the last from x17, back to the control block; the call; and to 14. *)
Definition step_code_def:
  step_code =
    [ldri 16w 0w 4] ++ strs 16w 0 vregs ++ [stri 17w 0w 0; stri 15w 0w 1] ++
    [mv 19w 0w; mv 20w 7w; Branch (BranchRegister (7w, BranchType_CALL)); mv 0w 19w; mv 7w 20w] ++ goto_at 69 14
End

(* 70: the caller's registers back, and return. *)
Definition leave_code_def:
  leave_code =
    [Data (AddSubImmediate@64 (1w, F, F, w2w (0w : word12), 31w, 16w))] ++ ldrs 16w 0 saved ++
    [Data (AddSubImmediate@64 (1w, F, F, w2w (96w : word12), 31w, 31w)); Branch (BranchRegister (30w, BranchType_RET))]
End

(* 84, with the pc in x17: to the block of a pc inside the code, else to the hand-over. 88 is p_jump, and the table is at 93. *)
Definition dispatch_code_def:
  dispatch_code n = cmpi_code 17w (n2w n) 2w 5w ++ jump_code 20w ++ goto_at 92 p_step
End

(* ---- The function ---- *)

Definition shared_def:
  shared = enter_code ++ status_code ++ reload_code ++ step_code ++ leave_code
End

(* Whether the whole function is under 1 MB with near branches, which then reach anywhere in it. *)
Definition near_def:
  near lk cov p <=> 93 + p.code_len + SUM (GENLIST (\i. LENGTH (block T (K 0) lk cov p 0 i)) p.code_len) < 2 ** 18
End

Definition blen_def:
  blen lk cov p i = LENGTH (block (near lk cov p) (K 0) lk cov p 0 i)
End

(* Where the block for pc i starts. *)
Definition loc_def:
  loc lk cov p i = 93 + p.code_len + SUM (GENLIST (blen lk cov p) i)
End

(* Whether every branch reaches. *)
Definition fits_def:
  fits lk cov p <=> loc lk cov p p.code_len < 2 ** 25 /\ EVERY (\i. blen lk cov p i < 2 ** 18) (GENLIST I p.code_len)
End

Definition tab_def:
  tab lk cov p i : word32 = n2w (4 * (loc lk cov p i - 93))
End

Definition blk_words_def:
  blk_words lk cov p i = MAP enc (block (near lk cov p) (loc lk cov p) lk cov p (loc lk cov p i) i)
End

Definition a64_words_def:
  a64_words lk cov p =
    if fits lk cov p then
      MAP enc (shared ++ dispatch_code p.code_len) ++ GENLIST (tab lk cov p) p.code_len ++
      FLAT (GENLIST (blk_words lk cov p) p.code_len)
    else MAP enc (shared ++ goto_at 84 p_step)
End

(* ---- The control block, in memory ---- *)

(* The machine state s, as hol/vm's rep has it: the pc, the fuel, the status by its code sc, the halt value, where the registers, the
   memory and its size are, and the registers and the memory themselves. *)
Definition cb_def:
  cb sc cx p (s : state) M <=>
    mem_dword M cx.cx_k = n2w s.pc /\ mem_dword M (cx.cx_k + 8w) = n2w s.fuel /\ mem_dword M (cx.cx_k + 16w) = sc s.stat /\
    (!v. s.stat = Halted v ==> mem_dword M (cx.cx_k + 24w) = v) /\
    mem_dword M (cx.cx_k + 32w) = cx.cx_r /\ mem_dword M (cx.cx_k + 40w) = cx.cx_m /\
    mem_dword M (cx.cx_k + 48w) = n2w p.mem_size /\
    (!j. j < 16 ==> mem_dword M (cx.cx_r + n2w (8 * j)) = s.regs j) /\
    (!j. j < p.mem_size ==> M (cx.cx_m + n2w j) = s.mem j) /\
    s.pc < dimword (:64) /\ s.fuel < dimword (:64)
End

(* What of it the blocks leave alone. *)
Definition ctl_def:
  ctl cx p M <=>
    mem_dword M (cx.cx_k + n2w 16) = 0w /\ mem_dword M (cx.cx_k + n2w 32) = cx.cx_r /\
    mem_dword M (cx.cx_k + n2w 40) = cx.cx_m /\ mem_dword M (cx.cx_k + n2w 48) = n2w p.mem_size
End

(* Addresses are aligned, the code and the hand-over are below 2^55, and nothing overlaps: the control block, the registers, the memory, this function's 96 bytes of stack, and its code. *)
Definition lay_ok_def:
  lay_ok cx p base (ws : word32 list) <=>
    aligned 3 cx.cx_k /\ aligned 3 cx.cx_r /\ aligned 3 cx.cx_m /\ aligned 3 cx.cx_sp /\ aligned 2 base /\
    aligned 2 cx.cx_stp /\ low cx.cx_stp /\ w2n base + 2 ** 27 < 2 ** 55 /\
    w2n cx.cx_m + p.mem_size <= dimword (:64) /\ p.mem_size + 1 < dimword (:64) /\
    apart cx.cx_k 56 cx.cx_r 128 /\ apart cx.cx_k 56 cx.cx_m p.mem_size /\ apart cx.cx_k 56 cx.cx_sp 96 /\
    apart cx.cx_k 56 base (4 * LENGTH ws) /\ apart cx.cx_r 128 cx.cx_m p.mem_size /\ apart cx.cx_r 128 cx.cx_sp 96 /\
    apart cx.cx_r 128 base (4 * LENGTH ws) /\ apart cx.cx_m p.mem_size cx.cx_sp 96 /\
    apart cx.cx_m p.mem_size base (4 * LENGTH ws) /\ apart cx.cx_sp 96 base (4 * LENGTH ws)
End

(* What this function writes: the pc and fuel, the registers, the memory and its stack. Inv is whatever else vm_step needs of memory, the
   program's bytecode, its capabilities and so on, and it holds of any memory that differs only there. *)
Definition own_def:
  own cx (p : prog) z <=>
    in_rng cx.cx_k 16 z \/ in_rng cx.cx_r 128 z \/ in_rng cx.cx_m p.mem_size z \/ in_rng cx.cx_sp 96 z
End

Definition inv_ok_def:
  inv_ok cx p Inv <=> !M M'. Inv M /\ (!z. ~own cx p z ==> M' z = M z) ==> Inv M'
End

(* What holds of memory all through the run: the code, the caller's registers on the stack, and Inv. *)
Definition keep_def:
  keep cx base ws Inv sav M <=>
    words_at M base ws /\ Inv M /\ !j. j < 11 ==> mem_dword M (cx.cx_sp + n2w (8 * j)) = EL j sav
End

(* ---- Steps of the processor and of the host's world ---- *)

(* A step is the processor's, or ext's: whatever the host does to both when vm_step calls it. *)
Definition sys_def:
  sys ext (a : arm8_state # 'w) (b : arm8_state # 'w) <=> (a64_next (FST a) (FST b) /\ SND b = SND a) \/ ext a b
End

Theorem sys_lift:
  RTC a64_next ms ms' ==> !w. RTC (sys ext) (ms, w) (ms', w)
Proof
  qid_spec_tac `ms'` >> qid_spec_tac `ms` >> ho_match_mp_tac relationTheory.RTC_INDUCT >> rw [relationTheory.RTC_REFL] >>
  irule (CONJUNCT2 (SPEC_ALL relationTheory.RTC_RULES)) >> qexists_tac `(ms', w)` >> simp [sys_def]
QED

Theorem sys_trans:
  RTC (sys ext) a b /\ RTC (sys ext) b c ==> RTC (sys ext) a c
Proof
  metis_tac [relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED

(* The assumption. From a call with the control block holding a running state s, the processor and the world reach the return with it
   holding the state one step leaves, and the world that step leaves. x19 to x29 and the stack pointer are kept, and so are this
   function's stack and code. *)
Definition vm_call_ok_def:
  vm_call_ok ext sc fo host cx p base ws Inv <=>
    !ms s (w : 'w).
      cb sc cx p s ms.MEM /\ s.stat = Running /\ Inv ms.MEM /\ a64_ok ms /\ ms.PC = cx.cx_stp /\ ms.REG 0w = cx.cx_k /\
      ms.SP_EL0 = cx.cx_sp /\ aligned 2 (ms.REG 30w) /\ low (ms.REG 30w) ==>
      ?ms'. RTC (sys ext) (ms, w) (ms', SND (step fo host p s w)) /\ a64_ok ms' /\ ms'.PC = ms.REG 30w /\
            ms'.SP_EL0 = ms.SP_EL0 /\ (!j. 19 <= j /\ j < 30 ==> ms'.REG (n2w j) = ms.REG (n2w j)) /\
            cb sc cx p (FST (step fo host p s w)) ms'.MEM /\ Inv ms'.MEM /\
            !z. in_rng cx.cx_sp 96 z \/ in_rng base (4 * LENGTH ws) z ==> ms'.MEM z = ms.MEM z
End

(* ---- Memory facts through the run ---- *)

Theorem in_im_rng[local]:
  in_im cx p z <=> in_rng cx.cx_m p.mem_size z
Proof
  rw [in_im_def, in_rng_def]
QED

Theorem safe[local]:
  lay_ok cx p base ws /\ LENGTH ws < 2 ** 26 ==> code_safe cx p base ws
Proof
  rw [code_safe_def, in_im_rng, lay_ok_def] >> fs [apart_def] >> `in_rng base (4 * LENGTH ws) (base + n2w j)` by
    (irule in_rng_at >> fs []) >> metis_tac []
QED

Theorem lay_low[local]:
  lay_ok cx p base ws ==> low_base base
Proof
  rw [lay_ok_def, low_base_def, low_def, at_def, wordsTheory.WORD_LO] >> Cases_on `base` >> fs [wordsTheory.word_add_n2w]
QED

(* Code kept by any write outside it. *)
Theorem words_keep:
  words_at M base ws /\ LENGTH ws < 2 ** 26 /\ (!z. in_rng base (4 * LENGTH ws) z ==> M' z = M z) ==> words_at M' base ws
Proof
  rw [words_at_def, word_at_def, at_def] >> first_x_assum (qspec_then `i` mp_tac) >> simp [] >> strip_tac >>
  `!j. j < 4 ==> M' (base + n2w (4 * i) + n2w j) = M (base + n2w (4 * i) + n2w j)`
    by (rpt strip_tac >> first_x_assum irule >>
        `base + n2w (4 * i) + n2w j = base + n2w (4 * i + j)`
          by rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
        asm_rewrite_tac [] >> irule in_rng_at >> fs []) >>
  first_assum (qspec_then `0` mp_tac) >> first_assum (qspec_then `1` mp_tac) >> first_assum (qspec_then `2` mp_tac) >>
  first_x_assum (qspec_then `3` mp_tac) >> simp []
QED

(* A write to part of what this function owns, off the stack, keeps the code, the saved registers and Inv. *)
Theorem keep_write:
  keep cx base ws Inv sav M /\ lay_ok cx p base ws /\ inv_ok cx p Inv /\ LENGTH ws < 2 ** 26 /\
  (!z. ~(in_rng cx.cx_k 16 z \/ in_rng cx.cx_r 128 z \/ in_rng cx.cx_m p.mem_size z) ==> M' z = M z) ==>
  keep cx base ws Inv sav M'
Proof
  strip_tac >>
  `!z. in_rng cx.cx_k 16 z ==> in_rng cx.cx_k 56 z` by (rw [in_rng_def] >> decide_tac) >>
  fs [keep_def] >> rpt conj_tac
  >- (ex_tac words_keep [`M`] >> simp [] >> rpt strip_tac >> first_x_assum irule >>
      fs [lay_ok_def, apart_def] >> metis_tac [])
  >- (fs [inv_ok_def] >> first_x_assum irule >> qexists_tac `M` >> asm_rewrite_tac [own_def] >> metis_tac [])
  >> rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >> asm_rewrite_tac [] >> disch_then (SUBST1_TAC o SYM) >>
  irule dword_same >> rpt strip_tac >> first_x_assum irule >>
  `cx.cx_sp + n2w (8 * j) + n2w j' = cx.cx_sp + n2w (8 * j + j')`
    by rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
  `in_rng cx.cx_sp 96 (cx.cx_sp + n2w (8 * j + j'))` by (irule in_rng_at >> fs []) >>
  asm_rewrite_tac [] >> fs [lay_ok_def, apart_def] >> metis_tac []
QED

(* The blocks write the instance's memory only. *)
Theorem keep_out:
  keep cx base ws Inv sav ms.MEM /\ lay_ok cx p base ws /\ inv_ok cx p Inv /\ LENGTH ws < 2 ** 26 /\ out cx p ms ms' ==>
  keep cx base ws Inv sav ms'.MEM
Proof
  strip_tac >> ex_tac keep_write [`ms.MEM`, `p`] >> asm_rewrite_tac [] >> asm_rewrite_tac [] >>
  fs [out_def, in_im_rng]
QED

Theorem ctl_out:
  ctl cx p ms.MEM /\ lay_ok cx p base ws /\ out cx p ms ms' ==> ctl cx p ms'.MEM
Proof
  strip_tac >> fs [out_def, in_im_rng, ctl_def, lay_ok_def] >>
  `!off. off + 8 <= 56 ==> mem_dword ms'.MEM (cx.cx_k + n2w off) = mem_dword ms.MEM (cx.cx_k + n2w off)`
    by (rpt strip_tac >> ex_tac dword_apart [`cx.cx_m`, `p.mem_size`, `56`] >> simp []) >>
  rpt conj_tac
  >- (first_x_assum (qspec_then `16` mp_tac) >> simp [])
  >- (first_x_assum (qspec_then `32` mp_tac) >> simp [])
  >- (first_x_assum (qspec_then `40` mp_tac) >> simp [])
  >> first_x_assum (qspec_then `48` mp_tac) >> simp []
QED

(* ---- Positions of the shared code's parts ---- *)

Theorem code_app[local]:
  (code_at m (at base h) (xs ++ ys) <=> code_at m (at base h) xs /\ code_at m (at base (h + LENGTH xs)) ys) /\
  (code_at m (at base h) (i :: is) <=> word_at m (at base h) (enc i) /\ code_at m (at base (h + 1)) is)
Proof
  rewrite_tac [code_at_append, at_add, code_at_def]
QED

Theorem shared_lens[local]:
  LENGTH enter_code = 14 /\ LENGTH status_code = 2 /\ LENGTH reload_code = 29 /\ LENGTH step_code = 25 /\
  LENGTH leave_code = 14 /\ LENGTH shared = 84 /\ LENGTH saved = 11 /\ LENGTH vregs = 16
Proof
  simp [shared_def, enter_code_def, status_code_def, reload_code_def, step_code_def, leave_code_def, ldrs_len, saved_def,
        vregs_def, lim_code_def, goto_at_def, goto_code_def]
QED

Definition parts_def:
  parts M base <=>
    code_at M (at base 0) enter_code /\ code_at M (at base 14) status_code /\ code_at M (at base 16) reload_code /\
    code_at M (at base 45) step_code /\ code_at M (at base 70) leave_code
End

Theorem words_parts:
  words_at M base ws /\ sub_at ws 0 (MAP enc shared) ==> parts M base
Proof
  strip_tac >> drule_all code_of_sub >> rewrite_tac [shared_def, code_app, parts_def, shared_lens, LENGTH_APPEND] >>
  simp_tac std_ss []
QED

(* ---- One instruction after another ---- *)

val upd = combinTheory.APPLY_UPDATE_THM;

Theorem addi_run[local]:
  ra <> 31w /\ rb <> 31w /\ a64_ok ms /\
  word_at ms.MEM ms.PC (enc (Data (AddSubImmediate@64 (1w, F, F, w2w (i:word12), rb, ra)))) ==>
  ?ms'. rrun ms ms' ((ra =+ ms.REG rb + w2w i) ms.REG) 1
Proof
  strip_tac >> drule_all step_addi >> strip_tac >> drule_all set_x_run >> metis_tac []
QED

Theorem from_sp_run[local]:
  ra <> 31w /\ a64_ok ms /\ word_at ms.MEM ms.PC (enc (Data (AddSubImmediate@64 (1w, F, F, w2w (i:word12), 31w, ra)))) ==>
  ?ms'. rrun ms ms' ((ra =+ ms.SP_EL0 + w2w i) ms.REG) 1
Proof
  strip_tac >> drule_all step_from_sp >> strip_tac >> drule_all set_x_run >> metis_tac []
QED

Theorem mv_run[local]:
  rd <> 31w /\ rs <> 31w /\ a64_ok ms /\ word_at ms.MEM ms.PC (enc (mv rd rs)) ==>
  ?ms'. rrun ms ms' ((rd =+ ms.REG rs) ms.REG) 1
Proof
  rewrite_tac [mv_def] >> strip_tac >> inst_mp step_mov [`ra` |-> `rd`, `rb` |-> `rs`] >> asm_rewrite_tac [] >>
  strip_tac >> drule_all set_x_run >> metis_tac []
QED

Theorem lim_run[local]:
  r <> 31w /\ r <> 16w /\ a64_ok ms /\ code_at ms.MEM ms.PC (lim_code r i) ==>
  ?ms'. rrun ms ms' ((r =+ if w2w i <=+ ms.REG 16w then ms.REG 16w - w2w i else 0w) ms.REG) 2
Proof
  rewrite_tac [lim_code_def, code_at_def] >> strip_tac >>
  inst_mp step_subsi [`ra` |-> `r`, `rb` |-> `16w`] >> impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >>
  strip_tac >>
  qabbrev_tac `ms1 = ms with <| PC := ms.PC + 4w ; PSTATE := sub_flags ms.PSTATE (ms.REG 16w) (w2w i) ;
                                REG := (r =+ ms.REG 16w - w2w i) ms.REG ; branch_hint := NONE |>` >>
  `a64_ok ms1 /\ ms1.MEM = ms.MEM /\ ms1.SP_EL0 = ms.SP_EL0 /\ ms1.PC = ms.PC + 4w /\
   ms1.REG = (r =+ ms.REG 16w - w2w i) ms.REG /\ ms1.PSTATE = sub_flags ms.PSTATE (ms.REG 16w) (w2w i)`
    by (qunabbrev_tac `ms1` >> fs [a64_ok_def, sub_flags_def] >> metis_tac [aligned_off]) >>
  inst_mp step_csel [`ra` |-> `r`, `rb` |-> `r`, `cnd` |-> `2w`, `ms` |-> `ms1`] >> impl_tac >- asm_rewrite_tac [] >>
  asm_simp_tac (srw_ss()) [arm8_stepTheory.ConditionTest, sub_flags_def, upd] >> strip_tac >>
  qexists_tac `THE (NextStateARM8 ms1)` >> asm_rewrite_tac [optionTheory.THE_DEF, rrun_def] >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> conj_tac >> irule relationTheory.RTC_SINGLE >> asm_simp_tac std_ss [a64_next_def])
  >- (irule ok_set_x >> asm_rewrite_tac [])
  >- asm_simp_tac (srw_ss()) [set_x_def]
  >- asm_simp_tac (srw_ss()) [set_x_def]
  >- asm_simp_tac (srw_ss()) [set_x_def, combinTheory.UPDATE_EQ]
  >> asm_simp_tac (srw_ss()) [set_x_def]
QED

(* What holds of the code in any memory with the parts in place, an assumption, for the memory the assumption pat is about. *)
fun code_from pat = qpat_assum pat (fn p => first_assum (fn th => strip_assume_tac (MATCH_MP th p)));

(* Runs one instruction by its lemma, from the state the assumptions call from, to one named nm, and says where the pc is. *)
fun rr th insts nm pc =
  inst_mp th insts >>
  impl_tac >- (asm_rewrite_tac [at_add] >> asm_simp_tac (srw_ss()) [upd, lay_ok_def]) >>
  disch_then (qx_choose_then nm (strip_assume_tac o REWRITE_RULE [rrun_def])) >>
  subgoal pc >- (asm_rewrite_tac [at_add] >> simp_tac std_ss []);

(* ---- 14: the status ---- *)

Definition at_status_def:
  at_status sc cx p base ws Inv sav s ms <=>
    cb sc cx p s ms.MEM /\ keep cx base ws Inv sav ms.MEM /\ a64_ok ms /\ ms.PC = at base 14 /\ ms.REG 0w = cx.cx_k /\
    ms.REG 7w = cx.cx_stp /\ ms.SP_EL0 = cx.cx_sp /\ ms.REG 29w = cx.cx_fp
End

Theorem status_correct[local]:
  at_status sc cx p base ws Inv sav s ms /\ lay_ok cx p base ws /\ parts ms.MEM base ==>
  ?ms'. RTC a64_next ms ms' /\ ms'.MEM = ms.MEM /\ a64_ok ms' /\ ms'.SP_EL0 = ms.SP_EL0 /\
        (!r. r <> 16w ==> ms'.REG r = ms.REG r) /\
        ms'.PC = if sc s.stat = 0w then at base 16 else at base 70
Proof
  rewrite_tac [at_status_def, parts_def, status_code_def, code_app] >> simp_tac std_ss [] >> strip_tac >> imp_res_tac lay_low >>
  `aligned 3 cx.cx_k` by fs [lay_ok_def] >>
  rr ldri_correct [`rt` |-> `16w`, `rn` |-> `0w`, `i` |-> `2`] `ms1` `ms1.PC = at base 15` >>
  `ms1.REG 16w = sc s.stat` by (asm_simp_tac (srw_ss()) [upd] >> fs [cb_def]) >>
  `low (at base 15 + off19 55w)`
    by (inst_mp at_off19 [`h` |-> `15`, `t` |-> `70`] >> simp_tac std_ss [] >> disch_then SUBST1_TAC >> fs [low_base_def]) >>
  inst_mp step_cbnz [`rt` |-> `16w`, `ms` |-> `ms1`, `d` |-> `55w`] >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >> asm_rewrite_tac [] >>
  `at base 15 + off19 55w = at base 70`
    by (inst_mp at_off19 [`h` |-> `15`, `t` |-> `70`] >> simp_tac std_ss []) >>
  asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `THE (NextStateARM8 ms1)` >> asm_rewrite_tac [optionTheory.THE_DEF] >>
  `aligned 2 (at base 70) /\ aligned 2 ms1.PC`
    by (conj_tac >- (`aligned 2 base` by fs [lay_ok_def] >> simp [at_def] >> fs [alignmentTheory.aligned_extract] >>
                     FULL_BBLAST_TAC) >> qpat_x_assum `a64_ok ms1` mp_tac >> simp_tac std_ss [a64_ok_def]) >>
  `a64_same ms1 (if sc s.stat <> 0w then goto_pc ms1 (at base 70) else next_pc ms1)`
    by (COND_CASES_TAC >- (irule same_goto >> asm_rewrite_tac []) >> irule same_next >> asm_rewrite_tac []) >>
  imp_res_tac same_ok >>
  rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [] >> irule relationTheory.RTC_SINGLE >>
      asm_rewrite_tac [a64_next_def])
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- (rpt strip_tac >> COND_CASES_TAC >> simp [goto_pc_def, next_pc_def] >> fs [upd])
  >> Cases_on `sc s.stat = 0w` >> asm_simp_tac (srw_ss()) [goto_pc_def, next_pc_def, at_add]
QED

(* ---- 16: the VM's state into registers ---- *)

Theorem vregs_mem[local]:
  (MEM r vregs <=> ?j. j < 16 /\ r = vreg j) /\ ALL_DISTINCT vregs /\ (j < 16 ==> EL j vregs = vreg j)
Proof
  rewrite_tac [vregs_def, MEM_GENLIST, ALL_DISTINCT_GENLIST] >> conj_tac >- metis_tac [vreg_11] >> strip_tac >>
  irule EL_GENLIST >> asm_rewrite_tac []
QED

Theorem vregs_not[local]:
  ~MEM 31w vregs /\ ~MEM 16w vregs /\ ~MEM 0w vregs /\ ~MEM 7w vregs /\ ~MEM 15w vregs /\ ~MEM 17w vregs /\ ~MEM 1w vregs /\
  ~MEM 29w vregs
Proof
  rw [vregs_mem] >> metis_tac [vreg_not]
QED

Theorem lims[local]:
  n + 1 < dimword (:64) ==>
  (if 1w <=+ (n2w n : word64) then n2w n - 1w else 0w) = n2w (n + 1 - 2) : word64 /\
  (if 3w <=+ (n2w n : word64) then n2w n - 3w else 0w) = n2w (n + 1 - 4) : word64 /\
  (if 7w <=+ (n2w n : word64) then n2w n - 7w else 0w) = n2w (n + 1 - 8) : word64
Proof
  strip_tac >> `n < dimword (:64)` by decide_tac >>
  `!i. i < 8 ==> ((if n2w i <=+ (n2w n : word64) then n2w n - n2w i else 0w) = n2w (n + 1 - (i + 1)) : word64)`
    by (rpt strip_tac >> `i < dimword (:64)` by fs [] >> `n + 1 - (i + 1) = n - i` by decide_tac >> pop_assum SUBST1_TAC >>
        asm_simp_tac std_ss [wordsTheory.WORD_LS, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
        Cases_on `i <= n` >> asm_simp_tac std_ss [wordsTheory.n2w_sub] >>
        `n - i = 0` by decide_tac >> asm_rewrite_tac []) >>
  rpt conj_tac
  >- (first_x_assum (qspec_then `1` mp_tac) >> simp_tac std_ss [])
  >- (first_x_assum (qspec_then `3` mp_tac) >> simp_tac std_ss [])
  >> first_x_assum (qspec_then `7` mp_tac) >> simp_tac std_ss []
QED

Theorem reload_correct[local]:
  cb sc cx p s ms.MEM /\ a64_ok ms /\ ms.PC = at base 16 /\ ms.REG 0w = cx.cx_k /\ ms.REG 7w = cx.cx_stp /\
  ms.SP_EL0 = cx.cx_sp /\ ms.REG 29w = cx.cx_fp /\ lay_ok cx p base ws /\ parts ms.MEM base ==>
  ?ms'. RTC a64_next ms ms' /\ ms'.MEM = ms.MEM /\ a64_rel cx p s ms' /\ ms'.PC = at base 84 /\ ms'.REG 17w = n2w s.pc
Proof
  rewrite_tac [parts_def, reload_code_def, code_app, shared_lens, ldrs_len, LENGTH_APPEND, LENGTH] >>
  simp_tac std_ss [lim_code_def, LENGTH, code_app] >> strip_tac >> imp_res_tac lay_low >>
  `aligned 3 cx.cx_k /\ aligned 3 cx.cx_r /\ aligned 3 cx.cx_m /\ p.mem_size + 1 < dimword (:64) /\
   w2n cx.cx_m + p.mem_size <= dimword (:64)` by fs [lay_ok_def] >>
  qpat_assum `cb _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [cb_def]) >>
  rr ldri_correct [`rt` |-> `16w`, `rn` |-> `0w`, `i` |-> `4`] `ms1` `ms1.PC = at base 17` >>
  `ms1.REG 16w = cx.cx_r` by (asm_simp_tac (srw_ss()) [upd]) >>
  mp_tac (Q.SPECL [`vregs`, `0`, `ms1`] (Q.INST [`rn` |-> `16w`] ldrs_correct)) >>
  impl_tac >- (asm_rewrite_tac [vregs_mem, vregs_not, shared_lens] >> simp_tac (srw_ss()) [] >> asm_rewrite_tac [vregs_not]) >>
  rewrite_tac [shared_lens, arithmeticTheory.ADD_CLAUSES] >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `ms2.PC = at base 33` by (asm_rewrite_tac [at_add] >> simp_tac std_ss []) >>
  `!j. j < 16 ==> ms2.REG (vreg j) = s.regs j`
    by (rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >> asm_simp_tac std_ss [vregs_mem] >> metis_tac []) >>
  `ms2.REG 0w = cx.cx_k /\ ms2.REG 7w = cx.cx_stp /\ ms2.REG 29w = cx.cx_fp`
    by (first_assum (qspec_then `0w` mp_tac) >> first_assum (qspec_then `29w` mp_tac) >> first_x_assum (qspec_then `7w` mp_tac) >> rewrite_tac [vregs_not] >>
        asm_simp_tac (srw_ss()) [upd]) >>
  `ms2.MEM = ms.MEM /\ ms2.SP_EL0 = cx.cx_sp` by asm_rewrite_tac [] >>
  rr ldri_correct [`rt` |-> `15w`, `rn` |-> `0w`, `i` |-> `1`, `ms` |-> `ms2`] `ms3` `ms3.PC = at base 34` >>
  rr ldri_correct [`rt` |-> `17w`, `rn` |-> `0w`, `i` |-> `0`, `ms` |-> `ms3`] `ms4` `ms4.PC = at base 35` >>
  rr ldri_correct [`rt` |-> `1w`, `rn` |-> `0w`, `i` |-> `5`, `ms` |-> `ms4`] `ms5` `ms5.PC = at base 36` >>
  rr ldri_correct [`rt` |-> `16w`, `rn` |-> `0w`, `i` |-> `6`, `ms` |-> `ms5`] `ms6` `ms6.PC = at base 37` >>
  rr addi_run [`ra` |-> `2w`, `rb` |-> `16w`, `i` |-> `0w`, `ms` |-> `ms6`] `ms7` `ms7.PC = at base 38` >>
  rr (REWRITE_RULE [lim_code_def, code_at_def, GSYM CONJ_ASSOC] lim_run) [`r` |-> `3w`, `i` |-> `1w`, `ms` |-> `ms7`]
     `ms8` `ms8.PC = at base 40` >>
  rr (REWRITE_RULE [lim_code_def, code_at_def, GSYM CONJ_ASSOC] lim_run) [`r` |-> `4w`, `i` |-> `3w`, `ms` |-> `ms8`]
     `ms9` `ms9.PC = at base 42` >>
  rr (REWRITE_RULE [lim_code_def, code_at_def, GSYM CONJ_ASSOC] lim_run) [`r` |-> `5w`, `i` |-> `7w`, `ms` |-> `ms9`]
     `ms10` `ms10.PC = at base 44` >>
  inst_mp goto_at_correct [`h` |-> `44`, `t` |-> `84`, `ms` |-> `ms10`] >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac std_ss []) >> disch_then (qx_choose_then `ms11` strip_assume_tac) >>
  imp_res_tac same_ok >>
  `ms6.REG 16w = n2w p.mem_size` by asm_simp_tac (srw_ss()) [upd] >>
  `ms11.REG 15w = n2w s.fuel /\ ms11.REG 17w = n2w s.pc /\ ms11.REG 1w = cx.cx_m /\ ms11.REG 0w = cx.cx_k /\
   ms11.REG 7w = cx.cx_stp /\ ms11.REG 29w = cx.cx_fp /\ ms11.REG 2w = n2w p.mem_size /\
   ms11.REG 3w = n2w (p.mem_size + 1 - 2) /\ ms11.REG 4w = n2w (p.mem_size + 1 - 4) /\ ms11.REG 5w = n2w (p.mem_size + 1 - 8)`
    by (inst_mp lims [`n` |-> `p.mem_size`] >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
        rpt conj_tac >> asm_simp_tac (srw_ss()) [upd] >> fs []) >>
  `!j. j < 16 ==> ms11.REG (vreg j) = s.regs j`
    by (rpt strip_tac >>
        `vreg j <> 15w /\ vreg j <> 17w /\ vreg j <> 1w /\ vreg j <> 16w /\ vreg j <> 2w /\ vreg j <> 3w /\ vreg j <> 4w /\
         vreg j <> 5w` by metis_tac [vreg_not] >> asm_simp_tac std_ss [upd]) >>
  `ms11.MEM = ms.MEM /\ ms11.SP_EL0 = cx.cx_sp` by asm_rewrite_tac [] >>
  qpat_x_assum `ms11.REG = _` kall_tac >>
  qexists_tac `ms11` >> rpt conj_tac
  >- chain_tac rtc_trans []
  >- asm_rewrite_tac []
  >- (asm_rewrite_tac [a64_rel_def, a64_st_def, a64_regs_def, a64_mem_def] >> rpt strip_tac >>
      Cases_on `wd` >> asm_rewrite_tac [lim_reg_def, lim_def, width_bytes_def] >> simp_tac std_ss [])
  >- asm_rewrite_tac []
  >> asm_rewrite_tac []
QED

(* ---- 45: the hand-over ---- *)

(* Stores to a range off the code leave the code in place, whatever they write. *)
Theorem code_stays[local]:
  words_at M base ws /\ LENGTH ws < 2 ** 26 /\ sub_at ws 0 (MAP enc shared) /\ apart a n base (4 * LENGTH ws) /\
  (!z. ~in_rng a n z ==> M' z = M z) ==> words_at M' base ws /\ parts M' base
Proof
  strip_tac >> `words_at M' base ws` by (ex_tac words_keep [`M`] >> asm_rewrite_tac [] >> asm_rewrite_tac [] >>
                                         fs [apart_def] >> metis_tac []) >>
  metis_tac [words_parts]
QED

Theorem apart_sub[local]:
  apart a n b m /\ n' <= n ==> apart a n' b m
Proof
  rw [apart_def, in_rng_def] >> first_x_assum (qspec_then `z` mp_tac) >> strip_tac >> fs [] >> decide_tac
QED

Theorem apart_sym[local]:
  apart a n b m ==> apart b m a n
Proof
  rw [apart_def] >> metis_tac []
QED

Theorem flush_correct[local]:
  hand cx p base s ms /\ s.pc < dimword (:64) /\ sc Running = 0w /\ ctl cx p ms.MEM /\ keep cx base ws Inv sav ms.MEM /\
  lay_ok cx p base ws /\ inv_ok cx p Inv /\ LENGTH ws < 2 ** 26 /\ sub_at ws 0 (MAP enc shared) ==>
  ?ms'. RTC a64_next ms ms' /\ a64_ok ms' /\ cb sc cx p s ms'.MEM /\ keep cx base ws Inv sav ms'.MEM /\
        ms'.PC = at base 64 /\ ms'.REG 0w = cx.cx_k /\ ms'.REG 7w = cx.cx_stp /\ ms'.SP_EL0 = cx.cx_sp /\
        ms'.REG 29w = cx.cx_fp
Proof
  strip_tac >> qpat_assum `hand _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [hand_def, p_step_def]) >>
  `words_at ms.MEM base ws` by fs [keep_def] >>
  `parts ms.MEM base` by metis_tac [words_parts] >>
  `aligned 3 cx.cx_k /\ aligned 3 cx.cx_r` by fs [lay_ok_def] >>
  `a64_ok ms /\ ms.REG 0w = cx.cx_k /\ ms.REG 7w = cx.cx_stp /\ ms.SP_EL0 = cx.cx_sp /\ ms.REG 29w = cx.cx_fp /\ ms.REG 15w = n2w s.fuel /\
   s.fuel < dimword (:64) /\ (!j. j < 16 ==> ms.REG (vreg j) = s.regs j) /\ ms.REG 1w = cx.cx_m /\
   !j. j < p.mem_size ==> ms.MEM (cx.cx_m + n2w j) = s.mem j`
    by (fs [a64_rel_def, a64_st_def, a64_regs_def, a64_mem_def] >> metis_tac []) >>
  qpat_assum `ctl _ _ _` (strip_assume_tac o REWRITE_RULE [ctl_def]) >>
  `!M. parts M base ==> word_at M (at base 45) (enc (ldri 16w 0w 4)) /\ code_at M (at base 46) (strs 16w 0 vregs) /\
                        word_at M (at base 62) (enc (stri 17w 0w 0)) /\ word_at M (at base 63) (enc (stri 15w 0w 1))`
    by (rewrite_tac [parts_def, step_code_def, code_app, ldrs_len, shared_lens, LENGTH_APPEND, LENGTH] >> simp_tac std_ss []) >>
  `word_at ms.MEM (at base 45) (enc (ldri 16w 0w 4))` by metis_tac [] >>
  rr ldri_correct [`rt` |-> `16w`, `rn` |-> `0w`, `i` |-> `4`] `ms1` `ms1.PC = at base 46` >>
  `ms1.REG 16w = cx.cx_r` by (asm_simp_tac (srw_ss()) [upd] >> fs []) >>
  `!r. r <> 16w ==> ms1.REG r = ms.REG r` by asm_simp_tac std_ss [upd] >>
  mp_tac (Q.SPECL [`vregs`, `0`, `ms1`] (Q.INST [`rn` |-> `16w`] strs_correct)) >>
  impl_tac
  >- (asm_rewrite_tac [vregs_not, shared_lens] >> simp_tac (srw_ss()) [] >> rpt strip_tac >>
      `words_at M base ws /\ parts M base`
        by (ex_tac code_stays [`ms.MEM`, `cx.cx_r`, `128`] >> asm_rewrite_tac [] >> fs [lay_ok_def]) >>
      metis_tac []) >>
  asm_rewrite_tac [shared_lens, arithmeticTheory.ADD_CLAUSES] >> simp_tac (srw_ss()) [] >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `ms2.PC = at base 62` by (inst_mp (CONJUNCT1 at_add) [`h` |-> `46`, `k` |-> `16`] >> asm_simp_tac std_ss []) >>
  `words_at ms2.MEM base ws /\ parts ms2.MEM base`
    by (ex_tac code_stays [`ms.MEM`, `cx.cx_r`, `128`] >> asm_rewrite_tac [] >> fs [lay_ok_def]) >>
  inst_mp stri_correct [`rt` |-> `17w`, `rn` |-> `0w`, `i` |-> `0`, `ms` |-> `ms2`] >>
  impl_tac >- (asm_rewrite_tac [] >> asm_simp_tac (srw_ss()) [upd]) >>
  `ms2.REG 0w = cx.cx_k /\ ms2.REG 17w = n2w s.pc /\ ms2.REG 15w = n2w s.fuel /\ ms2.REG 7w = cx.cx_stp`
    by asm_simp_tac (srw_ss()) [upd] >>
  asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> disch_then (qx_choose_then `ms3` strip_assume_tac) >>
  `ms3.PC = at base 63` by (asm_rewrite_tac [at_add] >> simp_tac std_ss []) >>
  `words_at ms3.MEM base ws /\ parts ms3.MEM base`
    by (ex_tac code_stays [`ms2.MEM`, `cx.cx_k`, `8`] >> asm_rewrite_tac [] >> asm_rewrite_tac [] >>
        ex_tac apart_sub [`56`] >> fs [lay_ok_def]) >>
  inst_mp stri_correct [`rt` |-> `15w`, `rn` |-> `0w`, `i` |-> `1`, `ms` |-> `ms3`] >>
  impl_tac >- (asm_rewrite_tac [] >> asm_simp_tac (srw_ss()) [upd]) >>
  asm_rewrite_tac [] >> asm_simp_tac (srw_ss()) [upd] >> disch_then (qx_choose_then `ms4` strip_assume_tac) >>
  `!z. ~in_rng cx.cx_k 16 z ==> ms4.MEM z = ms2.MEM z`
    by (rpt strip_tac >> inst_mp rng_split [`a` |-> `cx.cx_k`, `n` |-> `8`] >> asm_simp_tac std_ss [] >> strip_tac >>
        metis_tac []) >>
  qexists_tac `ms4` >> rpt conj_tac
  >- chain_tac rtc_trans []
  >- asm_rewrite_tac []
  >- (rewrite_tac [cb_def] >>
      `!off. 16 <= off /\ off + 8 <= 56 ==> mem_dword ms4.MEM (cx.cx_k + n2w off) = mem_dword ms.MEM (cx.cx_k + n2w off)`
        by (rpt strip_tac >> irule EQ_TRANS >> qexists_tac `mem_dword ms2.MEM (cx.cx_k + n2w off)` >> conj_tac
            >- (ex_tac dword_after [`16`] >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> decide_tac)
            >> ex_tac dword_apart [`cx.cx_r`, `128`, `56`] >> fs [lay_ok_def]) >>
      `mem_dword ms4.MEM cx.cx_k = mem_dword ms3.MEM cx.cx_k`
        by (ex_tac dword_before [`1`] >> simp_tac std_ss [] >> first_assum ACCEPT_TAC) >>
      rpt conj_tac
      >- asm_simp_tac (srw_ss()) [upd]
      >- asm_simp_tac (srw_ss()) [upd]
      >- (first_x_assum (qspec_then `16` mp_tac) >> fs [])
      >- fs []
      >- (first_x_assum (qspec_then `32` mp_tac) >> fs [])
      >- (first_x_assum (qspec_then `40` mp_tac) >> fs [])
      >- (first_x_assum (qspec_then `48` mp_tac) >> fs [])
      >- (rpt strip_tac >>
          `mem_dword ms4.MEM (cx.cx_r + n2w (8 * j)) = mem_dword ms2.MEM (cx.cx_r + n2w (8 * j))`
            by (ex_tac dword_apart [`cx.cx_k`, `16`, `128`] >> asm_simp_tac (srw_ss()) [upd] >>
                conj_tac >- (irule apart_sym >> ex_tac apart_sub [`56`] >> fs [lay_ok_def]) >> decide_tac) >>
          `vreg j <> 16w /\ 16w <> vreg j` by metis_tac [vreg_not] >>
          first_x_assum (qspec_then `j` mp_tac) >> asm_simp_tac std_ss [vregs_mem, upd] >> fs [vregs_mem, upd])
      >- (rpt strip_tac >>
          `in_rng cx.cx_m p.mem_size (cx.cx_m + n2w j)` by (irule in_rng_at >> fs [lay_ok_def]) >>
          `~in_rng cx.cx_r 128 (cx.cx_m + n2w j) /\ ~in_rng cx.cx_k 56 (cx.cx_m + n2w j)`
            by (fs [lay_ok_def, apart_def] >> metis_tac []) >>
          `~in_rng cx.cx_k 16 (cx.cx_m + n2w j)` by (fs [in_rng_def]) >>
          res_tac >> metis_tac [])
      >- asm_rewrite_tac []
      >> asm_rewrite_tac [])
  >- (ex_tac keep_write [`ms.MEM`, `p`] >> asm_rewrite_tac [] >> asm_rewrite_tac [] >> metis_tac [])
  >- (asm_rewrite_tac [at_add] >> simp_tac std_ss [])
  >> asm_simp_tac (srw_ss()) [upd]
QED

Theorem call_correct[local]:
  hand cx p base s ms /\ s.pc < dimword (:64) /\ sc Running = 0w /\ ctl cx p ms.MEM /\ keep cx base ws Inv sav ms.MEM /\
  lay_ok cx p base ws /\ inv_ok cx p Inv /\ LENGTH ws < 2 ** 26 /\ sub_at ws 0 (MAP enc shared) /\
  vm_call_ok ext sc fo host cx p base ws Inv ==>
  ?ms'. RTC (sys ext) (ms, w : 'w) (ms', SND (step fo host p s w)) /\
        at_status sc cx p base ws Inv sav (FST (step fo host p s w)) ms'
Proof
  strip_tac >> imp_res_tac lay_low >> `s.stat = Running` by fs [hand_def] >>
  drule_all flush_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  `parts ms1.MEM base` by (fs [keep_def] >> metis_tac [words_parts]) >>
  `!M. parts M base ==> word_at M (at base 64) (enc (mv 19w 0w)) /\ word_at M (at base 65) (enc (mv 20w 7w)) /\
                        word_at M (at base 66) (enc (Branch (BranchRegister (7w, BranchType_CALL)))) /\
                        word_at M (at base 67) (enc (mv 0w 19w)) /\ word_at M (at base 68) (enc (mv 7w 20w)) /\
                        code_at M (at base 69) (goto_at 69 14)`
    by (rewrite_tac [parts_def, step_code_def, code_app, ldrs_len, shared_lens, LENGTH_APPEND, LENGTH] >> simp_tac std_ss []) >>
  code_from `parts ms1.MEM base` >>
  rr mv_run [`rd` |-> `19w`, `rs` |-> `0w`, `ms` |-> `ms1`] `ms2` `ms2.PC = at base 65` >>
  rr mv_run [`rd` |-> `20w`, `rs` |-> `7w`, `ms` |-> `ms2`] `ms3` `ms3.PC = at base 66` >>
  `low (ms3.REG 7w)` by (`low cx.cx_stp` by fs [lay_ok_def] >> asm_simp_tac (srw_ss()) [upd]) >>
  inst_mp step_blr [`rb` |-> `7w`, `ms` |-> `ms3`] >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >> strip_tac >>
  qabbrev_tac `ms4 = ms3 with <| PC := ms3.REG 7w ; REG := (30w =+ ms3.PC + 4w) ms3.REG ; branch_hint := SOME BranchType_CALL |>` >>
  `ms4.MEM = ms1.MEM /\ ms4.SP_EL0 = cx.cx_sp /\ ms4.PC = cx.cx_stp /\ ms4.REG 0w = cx.cx_k /\ ms4.REG 19w = cx.cx_k /\
   ms4.REG 20w = cx.cx_stp /\ ms4.REG 29w = cx.cx_fp /\ ms4.REG 30w = at base 67`
    by (`ms4.MEM = ms3.MEM /\ ms4.SP_EL0 = ms3.SP_EL0 /\ ms4.PC = ms3.REG 7w /\ ms4.REG = (30w =+ ms3.PC + 4w) ms3.REG`
          by (qunabbrev_tac `ms4` >> simp []) >>
        `ms3.PC + 4w = at base 67` by (asm_rewrite_tac [at_add] >> simp_tac std_ss []) >>
        rpt conj_tac >> asm_simp_tac (srw_ss()) [upd]) >>
  `aligned 2 (at base 67)`
    by (`aligned 2 base` by fs [lay_ok_def] >> simp [at_def] >> fs [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC) >>
  `RTC a64_next ms3 ms4` by (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def]) >>
  `a64_ok ms4`
    by (`aligned 2 cx.cx_stp /\ ms3.REG 7w = cx.cx_stp`
          by (conj_tac >- fs [lay_ok_def] >> asm_simp_tac (srw_ss()) [upd]) >>
        qunabbrev_tac `ms4` >> qpat_x_assum `a64_ok ms3` mp_tac >> asm_simp_tac (srw_ss()) [a64_ok_def]) >>
  qpat_assum `vm_call_ok _ _ _ _ _ _ _ _ _` (mp_tac o Q.SPECL [`ms4`, `s`, `w`] o REWRITE_RULE [vm_call_ok_def]) >>
  impl_tac >- (asm_rewrite_tac [] >> fs [keep_def, low_base_def]) >> disch_then (qx_choose_then `ms5` strip_assume_tac) >>
  `ms5.PC = at base 67` by asm_rewrite_tac [] >>
  `ms5.REG 19w = cx.cx_k /\ ms5.REG 20w = cx.cx_stp /\ ms5.REG 29w = cx.cx_fp`
    by (first_assum (mp_tac o Q.SPEC `19`) >> first_assum (mp_tac o Q.SPEC `29`) >> first_x_assum (mp_tac o Q.SPEC `20`) >> asm_simp_tac std_ss []) >>
  `keep cx base ws Inv sav ms5.MEM`
    by (qpat_x_assum `keep _ _ _ _ _ ms1.MEM` mp_tac >> rewrite_tac [keep_def] >> strip_tac >> rpt conj_tac
        >- (ex_tac words_keep [`ms1.MEM`] >> asm_rewrite_tac [] >> asm_rewrite_tac [] >> metis_tac [])
        >- asm_rewrite_tac []
        >> rpt strip_tac >> first_x_assum (qspec_then `j` mp_tac) >> asm_rewrite_tac [] >> disch_then (SUBST1_TAC o SYM) >>
        irule dword_same >> rpt strip_tac >>
        `cx.cx_sp + n2w (8 * j) + n2w j' = cx.cx_sp + n2w (8 * j + j')`
          by rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >>
        `in_rng cx.cx_sp 96 (cx.cx_sp + n2w (8 * j + j'))` by (irule in_rng_at >> fs []) >>
        asm_rewrite_tac [] >> metis_tac []) >>
  `parts ms5.MEM base` by (fs [keep_def] >> metis_tac [words_parts]) >>
  code_from `parts ms5.MEM base` >>
  rr mv_run [`rd` |-> `0w`, `rs` |-> `19w`, `ms` |-> `ms5`] `ms6` `ms6.PC = at base 68` >>
  rr mv_run [`rd` |-> `7w`, `rs` |-> `20w`, `ms` |-> `ms6`] `ms7` `ms7.PC = at base 69` >>
  inst_mp goto_at_correct [`h` |-> `69`, `t` |-> `14`, `ms` |-> `ms7`] >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac std_ss []) >> disch_then (qx_choose_then `ms8` strip_assume_tac) >>
  imp_res_tac same_ok >> qexists_tac `ms8` >> conj_tac
  >- (irule sys_trans >> qexists_tac `(ms4, w)` >> conj_tac >- (irule sys_lift >> chain_tac rtc_trans []) >>
      irule sys_trans >> qexists_tac `(ms5, SND (step fo host p s w))` >> asm_rewrite_tac [] >>
      irule sys_lift >> chain_tac rtc_trans [])
  >> rewrite_tac [at_status_def] >>
  `ms8.MEM = ms5.MEM` by asm_rewrite_tac [] >> asm_rewrite_tac [] >> asm_simp_tac (srw_ss()) [upd]
QED

(* ---- 0 and 70: in and out ---- *)

Theorem saved_facts[local]:
  ALL_DISTINCT saved /\ ~MEM 16w saved /\ ~MEM 31w saved /\ ~MEM 0w saved /\ ~MEM 1w saved /\ ~MEM 29w saved
Proof
  simp [saved_def]
QED

(* Where a call starts: x0 is the control block, x1 the address of vm_step's call, and there is room on the stack. *)
Definition at_entry_def:
  at_entry sc cx p base ws Inv s ms <=>
    cb sc cx p s ms.MEM /\ words_at ms.MEM base ws /\ Inv ms.MEM /\ a64_ok ms /\ ms.PC = base /\ ms.REG 0w = cx.cx_k /\
    ms.REG 1w = cx.cx_stp /\ ms.SP_EL0 = cx.cx_sp + 96w /\ ms.REG 29w = cx.cx_fp /\ aligned 2 (ms.REG 30w) /\
    low (ms.REG 30w)
End

Theorem cb_stack[local]:
  cb sc cx p s M /\ lay_ok cx p base ws /\ (!z. ~in_rng cx.cx_sp 96 z ==> M' z = M z) ==> cb sc cx p s M'
Proof
  strip_tac >>
  `!j. j < 16 ==> mem_dword M' (cx.cx_r + n2w (8 * j)) = mem_dword M (cx.cx_r + n2w (8 * j))`
    by (rpt strip_tac >> ex_tac dword_apart [`cx.cx_sp`, `96`, `128`] >> fs [lay_ok_def]) >>
  `!j. j < p.mem_size ==> M' (cx.cx_m + n2w j) = M (cx.cx_m + n2w j)`
    by (rpt strip_tac >> first_x_assum irule >>
        `in_rng cx.cx_m p.mem_size (cx.cx_m + n2w j)` by (irule in_rng_at >> fs [lay_ok_def]) >>
        fs [lay_ok_def, apart_def] >> metis_tac []) >>
  `!off. off + 8 <= 56 ==> mem_dword M' (cx.cx_k + n2w off) = mem_dword M (cx.cx_k + n2w off)`
    by (rpt strip_tac >> ex_tac dword_apart [`cx.cx_sp`, `96`, `56`] >> fs [lay_ok_def]) >>
  first_assum (mp_tac o Q.SPEC `0`) >> first_assum (mp_tac o Q.SPEC `8`) >> first_assum (mp_tac o Q.SPEC `16`) >>
  first_assum (mp_tac o Q.SPEC `24`) >> first_assum (mp_tac o Q.SPEC `32`) >> first_assum (mp_tac o Q.SPEC `40`) >>
  first_x_assum (mp_tac o Q.SPEC `48`) >> simp_tac (srw_ss()) [] >> rpt strip_tac >> fs [cb_def]
QED

Theorem enter_correct[local]:
  at_entry sc cx p base ws Inv s ms /\ lay_ok cx p base ws /\ inv_ok cx p Inv /\ LENGTH ws < 2 ** 26 /\
  sub_at ws 0 (MAP enc shared) ==>
  ?ms'. RTC a64_next ms ms' /\ at_status sc cx p base ws Inv (MAP ms.REG saved) s ms'
Proof
  strip_tac >> qpat_x_assum `at_entry _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_entry_def]) >>
  `ms.PC = at base 0` by asm_simp_tac (srw_ss()) [at_def] >>
  `aligned 3 cx.cx_sp` by fs [lay_ok_def] >>
  `!M. parts M base ==>
       word_at M (at base 0) (enc (Data (AddSubImmediate@64 (1w, T, F, w2w (96w : word12), 31w, 31w)))) /\
       word_at M (at base 1) (enc (Data (AddSubImmediate@64 (1w, F, F, w2w (0w : word12), 31w, 16w)))) /\
       code_at M (at base 2) (strs 16w 0 saved) /\ word_at M (at base 13) (enc (mv 7w 1w))`
    by (rewrite_tac [parts_def, enter_code_def, code_app, ldrs_len, shared_lens, LENGTH_APPEND, LENGTH] >> simp_tac std_ss []) >>
  `parts ms.MEM base` by metis_tac [words_parts] >>
  code_from `parts ms.MEM base` >>
  inst_mp step_sub_sp [`i` |-> `96w`] >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `ms1 = ms with <| PC := ms.PC + 4w ; SP_EL0 := ms.SP_EL0 - w2w (96w : word12) ; branch_hint := NONE |>` >>
  `a64_ok ms1 /\ ms1.MEM = ms.MEM /\ ms1.SP_EL0 = cx.cx_sp /\ ms1.PC = at base 1 /\ ms1.REG = ms.REG`
    by (`at base 0 + 4w = at base 1` by (rewrite_tac [at_add] >> simp_tac std_ss []) >>
        qunabbrev_tac `ms1` >> rpt conj_tac
        >- (qpat_x_assum `a64_ok ms` mp_tac >> simp_tac (srw_ss()) [a64_ok_def] >> metis_tac [aligned_off])
        >> asm_simp_tac (srw_ss()) [upd] >> fs []) >>
  `RTC a64_next ms ms1` by (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def]) >>
  rr from_sp_run [`ra` |-> `16w`, `i` |-> `0w`, `ms` |-> `ms1`] `ms2` `ms2.PC = at base 2` >>
  `ms2.REG 16w = cx.cx_sp /\ ms2.MEM = ms.MEM` by (asm_simp_tac (srw_ss()) [upd]) >>
  `!r. r <> 16w ==> ms2.REG r = ms.REG r` by asm_simp_tac std_ss [upd] >>
  mp_tac (Q.SPECL [`saved`, `0`, `ms2`] (Q.INST [`rn` |-> `16w`] strs_correct)) >>
  impl_tac
  >- (asm_rewrite_tac [saved_facts, shared_lens] >> simp_tac (srw_ss()) [] >> rpt strip_tac >>
      `words_at M base ws /\ parts M base`
        by (ex_tac code_stays [`ms.MEM`, `cx.cx_sp`, `88`] >> asm_rewrite_tac [] >> asm_rewrite_tac [] >>
            ex_tac apart_sub [`96`] >> fs [lay_ok_def]) >>
      metis_tac []) >>
  asm_rewrite_tac [shared_lens, arithmeticTheory.ADD_CLAUSES] >> simp_tac (srw_ss()) [] >>
  disch_then (qx_choose_then `ms3` strip_assume_tac) >>
  `ms3.PC = at base 13` by (inst_mp (CONJUNCT1 at_add) [`h` |-> `2`, `k` |-> `11`] >> asm_simp_tac std_ss []) >>
  `!z. ~in_rng cx.cx_sp 96 z ==> ms3.MEM z = ms.MEM z`
    by (rpt strip_tac >> first_x_assum irule >> fs [in_rng_def]) >>
  `words_at ms3.MEM base ws /\ parts ms3.MEM base`
    by (ex_tac code_stays [`ms.MEM`, `cx.cx_sp`, `96`] >> asm_rewrite_tac [] >> fs [lay_ok_def]) >>
  code_from `parts ms3.MEM base` >>
  rr mv_run [`rd` |-> `7w`, `rs` |-> `1w`, `ms` |-> `ms3`] `ms4` `ms4.PC = at base 14` >>
  qexists_tac `ms4` >> conj_tac >- chain_tac rtc_trans [] >>
  rewrite_tac [at_status_def] >> `ms4.MEM = ms3.MEM` by asm_rewrite_tac [] >> asm_rewrite_tac [] >> rpt conj_tac
  >- (irule cb_stack >> metis_tac [])
  >- (rewrite_tac [keep_def] >> rpt conj_tac
      >- asm_rewrite_tac []
      >- (qpat_x_assum `inv_ok _ _ _` (irule o REWRITE_RULE [inv_ok_def]) >> qexists_tac `ms.MEM` >> asm_rewrite_tac [own_def] >>
          metis_tac [])
      >> rpt strip_tac >> `MEM (EL j saved) saved` by metis_tac [MEM_EL, shared_lens] >>
      `16w <> EL j saved` by metis_tac [saved_facts] >>
      first_x_assum (qspec_then `j` mp_tac) >> asm_simp_tac (srw_ss()) [EL_MAP, shared_lens, upd])
  >> asm_simp_tac (srw_ss()) [upd]
QED

Theorem leave_correct[local]:
  keep cx base ws Inv sav ms.MEM /\ parts ms.MEM base /\ lay_ok cx p base ws /\ a64_ok ms /\ ms.PC = at base 70 /\
  ms.SP_EL0 = cx.cx_sp /\ aligned 2 (EL 10 sav) /\ low (EL 10 sav) ==>
  ?ms'. RTC a64_next ms ms' /\ ms'.MEM = ms.MEM /\ a64_ok ms' /\ ms'.SP_EL0 = cx.cx_sp + 96w /\ ms'.PC = EL 10 sav /\
        ms'.REG 29w = ms.REG 29w /\ !j. j < 11 ==> ms'.REG (EL j saved) = EL j sav
Proof
  rewrite_tac [parts_def, leave_code_def, code_app, ldrs_len, shared_lens, LENGTH_APPEND, LENGTH] >> simp_tac std_ss [] >>
  strip_tac >> `aligned 3 cx.cx_sp` by fs [lay_ok_def] >>
  rr from_sp_run [`ra` |-> `16w`, `i` |-> `0w`] `ms1` `ms1.PC = at base 71` >>
  `ms1.REG 16w = cx.cx_sp` by (asm_simp_tac (srw_ss()) [upd]) >>
  mp_tac (Q.SPECL [`saved`, `0`, `ms1`] (Q.INST [`rn` |-> `16w`] ldrs_correct)) >>
  impl_tac >- (asm_rewrite_tac [saved_facts, shared_lens] >> simp_tac (srw_ss()) []) >>
  asm_rewrite_tac [shared_lens, arithmeticTheory.ADD_CLAUSES] >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `ms2.PC = at base 82` by (inst_mp (CONJUNCT1 at_add) [`h` |-> `71`, `k` |-> `11`] >> asm_simp_tac std_ss []) >>
  `!j. j < 11 ==> ms2.REG (EL j saved) = EL j sav` by (rpt strip_tac >> fs [keep_def]) >>
  `ms2.REG 29w = ms.REG 29w`
    by (qpat_x_assum `!r. ~MEM r saved ==> _` (qspec_then `29w` mp_tac) >> asm_simp_tac (srw_ss()) [saved_facts, upd]) >>
  inst_mp step_add_sp [`i` |-> `96w`, `ms` |-> `ms2`] >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qabbrev_tac `ms3 = ms2 with <| PC := ms2.PC + 4w ; SP_EL0 := ms2.SP_EL0 + w2w (96w : word12) ; branch_hint := NONE |>` >>
  `a64_ok ms3 /\ ms3.MEM = ms.MEM /\ ms3.SP_EL0 = cx.cx_sp + 96w /\ ms3.PC = at base 83 /\ ms3.REG = ms2.REG`
    by (`at base 82 + 4w = at base 83` by (rewrite_tac [at_add] >> simp_tac std_ss []) >>
        qunabbrev_tac `ms3` >> rpt conj_tac
        >- (qpat_x_assum `a64_ok ms2` mp_tac >> simp_tac (srw_ss()) [a64_ok_def] >> metis_tac [aligned_off])
        >> asm_simp_tac (srw_ss()) [upd] >> fs []) >>
  `RTC a64_next ms2 ms3` by (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [a64_next_def]) >>
  `ms3.REG 30w = EL 10 sav`
    by (`EL 10 saved = 30w` by EVAL_TAC >> `ms2.REG (EL 10 saved) = EL 10 sav` by (first_x_assum irule >> simp_tac std_ss []) >>
        qpat_x_assum `EL 10 saved = _` SUBST_ALL_TAC >> qpat_x_assum `ms3.REG = _` SUBST1_TAC >> first_assum ACCEPT_TAC) >>
  inst_mp step_ret [`rb` |-> `30w`, `ms` |-> `ms3`] >> impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) []) >>
  strip_tac >>
  qexists_tac `ms3 with <| PC := ms3.REG 30w ; branch_hint := SOME BranchType_RET |>` >> rpt conj_tac
  >- (irule rtc_trans >> qexists_tac `ms3` >> conj_tac >- chain_tac rtc_trans [] >> irule relationTheory.RTC_SINGLE >>
      asm_rewrite_tac [a64_next_def])
  >- simp []
  >- (qpat_x_assum `a64_ok ms3` mp_tac >> asm_simp_tac (srw_ss()) [a64_ok_def])
  >- simp []
  >- simp []
  >- simp []
  >> rpt strip_tac >> simp []
QED

(* ---- The layout of the function ---- *)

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

Theorem blk_len[local]:
  (\i. LENGTH (blk_words lk cov p i)) = blen lk cov p
Proof
  rw [FUN_EQ_THM, blk_words_def, blen_def] >> metis_tac [block_len]
QED

Theorem disp_len[local]:
  LENGTH (dispatch_code n) = 9
Proof
  simp [dispatch_code_def, cmpi_len, jump_code_def, goto_at_def, goto_code_def]
QED

Theorem words_len:
  LENGTH (a64_words lk cov p) = if fits lk cov p then loc lk cov p p.code_len else 85
Proof
  rw [a64_words_def, shared_lens, disp_len, loc_def, flat_len, blk_len] >> simp [goto_at_def, goto_code_def]
QED

Theorem words_small:
  LENGTH (a64_words lk cov p) < 2 ** 26
Proof
  rw [words_len] >> fs [fits_def]
QED

Theorem sub_shared:
  sub_at (a64_words lk cov p) 0 (MAP enc shared)
Proof
  rw [a64_words_def, sub_at_def] >> metis_tac [APPEND_ASSOC]
QED

Theorem sub_dispatch[local]:
  fits lk cov p ==>
  sub_at (a64_words lk cov p) 84 (MAP enc (dispatch_code p.code_len)) /\
  sub_at (a64_words lk cov p) 93 (GENLIST (tab lk cov p) p.code_len)
Proof
  rw [a64_words_def, sub_at_def]
  >- (qexistsl_tac [`MAP enc shared`, `GENLIST (tab lk cov p) p.code_len ++ FLAT (GENLIST (blk_words lk cov p) p.code_len)`] >>
      simp [shared_lens])
  >> qexistsl_tac [`MAP enc (shared ++ dispatch_code p.code_len)`, `FLAT (GENLIST (blk_words lk cov p) p.code_len)`] >>
  simp [shared_lens, disp_len]
QED

Theorem sub_block[local]:
  fits lk cov p /\ i < p.code_len ==>
  sub_at (a64_words lk cov p) (loc lk cov p i) (MAP enc (block (near lk cov p) (loc lk cov p) lk cov p (loc lk cov p i) i))
Proof
  rw [a64_words_def, sub_at_def] >>
  `?rest. FLAT (GENLIST (blk_words lk cov p) p.code_len) =
          FLAT (GENLIST (blk_words lk cov p) i) ++ blk_words lk cov p i ++ rest` by metis_tac [flat_split] >>
  qexistsl_tac [`MAP enc (shared ++ dispatch_code p.code_len) ++ GENLIST (tab lk cov p) p.code_len ++
                 FLAT (GENLIST (blk_words lk cov p) i)`, `rest`] >>
  asm_rewrite_tac [GSYM blk_words_def] >> simp [shared_lens, disp_len, flat_len, blk_len, loc_def]
QED

Theorem sum_mono[local]:
  !n i. i < n ==> SUM (GENLIST f i) + f i <= SUM (GENLIST f n)
Proof
  Induct >> rw [GENLIST, SUM_SNOC] >> Cases_on `i = n` >> fs [] >> `i < n` by decide_tac >> res_tac >> decide_tac
QED

Theorem loc_bounds[local]:
  fits lk cov p /\ i < p.code_len ==>
  93 <= loc lk cov p i /\ loc lk cov p i + blen lk cov p i < 2 ** 25 /\ blen lk cov p i < 2 ** 18 /\ p.code_len < 2 ** 25
Proof
  strip_tac >> fs [fits_def, EVERY_GENLIST] >> `SUM (GENLIST (blen lk cov p) i) + blen lk cov p i <= SUM (GENLIST (blen lk cov p) p.code_len)`
    by metis_tac [sum_mono] >> fs [loc_def]
QED

(* With near branches, the whole code is under 1 MB. *)
Theorem near_bounds[local]:
  near lk cov p /\ i <= p.code_len ==> loc lk cov p i < 2 ** 18 /\ (i < p.code_len ==> loc lk cov p i + blen lk cov p i < 2 ** 18)
Proof
  strip_tac >>
  `loc lk cov p p.code_len < 2 ** 18`
    by (`blen lk cov p = (\i. LENGTH (block T (K 0) lk cov p 0 i))` by (rw [FUN_EQ_THM, blen_def] >> fs []) >>
        fs [loc_def, near_def]) >>
  `!j. j < p.code_len ==> loc lk cov p j + blen lk cov p j <= loc lk cov p p.code_len`
    by (rw [loc_def] >>
        `SUM (GENLIST (blen lk cov p) j) + blen lk cov p j <= SUM (GENLIST (blen lk cov p) p.code_len)` by metis_tac [sum_mono] >>
        decide_tac) >>
  Cases_on `i = p.code_len` >- fs [] >> `i < p.code_len` by decide_tac >> res_tac >> fs []
QED

(* ---- 84: the dispatch ---- *)

Theorem table_ok[local]:
  fits lk cov p /\ words_at M base (a64_words lk cov p) ==> table_at M (at base 93) p.code_len (tab lk cov p)
Proof
  rw [table_at_def] >> imp_res_tac sub_dispatch >> fs [sub_at_def, words_at_def] >>
  first_x_assum (qspec_then `93 + i` mp_tac) >> qpat_x_assum `_ = u' ++ _ ++ _` (fn th => rewrite_tac [th]) >>
  simp [EL_APPEND1, EL_APPEND2] >>
  `at base 93 + n2w i << 2 = at base (i + 93)`
    by (simp [at_def, wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w] >> `4 * (i + 93) = 372 + 4 * i` by decide_tac >>
        asm_rewrite_tac [GSYM wordsTheory.word_add_n2w] >> simp []) >>
  asm_rewrite_tac []
QED

Theorem tab_dest[local]:
  fits lk cov p /\ i < p.code_len ==> at base 93 + sw2sw (tab lk cov p i) = at base (loc lk cov p i)
Proof
  strip_tac >> imp_res_tac loc_bounds >> qabbrev_tac `d = loc lk cov p i - 93` >>
  `loc lk cov p i = 93 + d /\ d < 2 ** 25` by (fs [Abbr `d`]) >>
  `!x : word64. x <+ 0x80000000w ==> sw2sw (w2w x : word32) = x` by (rpt strip_tac >> FULL_BBLAST_TAC) >>
  pop_assum (qspec_then `n2w (4 * d)` mp_tac) >> impl_tac >- fs [wordsTheory.WORD_LO] >>
  `w2w (n2w (4 * d) : word64) = n2w (4 * d) : word32` by (rw [wordsTheory.w2w_def] >> fs []) >>
  asm_rewrite_tac [tab_def] >> `93 + d - 93 = d` by decide_tac >> asm_rewrite_tac [] >> disch_then SUBST1_TAC >>
  rewrite_tac [at_add]
QED

Theorem aligned_at[local]:
  lay_ok cx p base ws ==> aligned 2 (at base h)
Proof
  strip_tac >> `aligned 2 base` by fs [lay_ok_def] >>
  `n2w (4 * h) = (n2w h : word64) << 2` by simp [wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w] >>
  asm_rewrite_tac [at_def] >> fs [alignmentTheory.aligned_extract] >> FULL_BBLAST_TAC
QED

(* At 88 with a pc inside the code in x17: on to its block. *)
Theorem table_jump[local]:
  fits lk cov p /\ words_at ms.MEM base (a64_words lk cov p) /\ lay_ok cx p base (a64_words lk cov p) /\ a64_rel cx p s ms /\
  s.pc < p.code_len /\ ms.PC = at base p_jump /\ ms.REG 17w = n2w s.pc ==>
  ?ms'. RTC a64_next ms ms' /\ a64_rel cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = at base (loc lk cov p s.pc)
Proof
  strip_tac >> imp_res_tac lay_low >> `a64_ok ms` by fs [a64_rel_def, a64_st_def] >>
  `code_at ms.MEM (at base 84) (dispatch_code p.code_len)` by metis_tac [sub_dispatch, code_of_sub] >>
  pop_assum mp_tac >> rewrite_tac [dispatch_code_def, code_app, cmpi_len, LENGTH_APPEND] >> simp_tac std_ss [] >> strip_tac >>
  fs [p_jump_def] >>
  inst_mp jump_correct [`t` |-> `20w`, `base` |-> `at base 93`, `n` |-> `p.code_len`, `tab` |-> `tab lk cov p`, `i` |-> `s.pc`,
                  `dest` |-> `at base (loc lk cov p s.pc)`] >>
  impl_tac
  >- (asm_rewrite_tac [] >> rpt conj_tac
      >- (simp [at_def])
      >- metis_tac [aligned_at]
      >- metis_tac [table_ok]
      >- metis_tac [tab_dest]
      >- metis_tac [aligned_at]
      >> imp_res_tac loc_bounds >> fs [low_base_def]) >>
  strip_tac >> imp_res_tac same_ok >> qexists_tac `ms'` >> asm_rewrite_tac [] >> metis_tac [rel_same]
QED

(* At 84 with the state's pc in x17: at its block, or at the hand-over. *)
Theorem dispatch_correct[local]:
  words_at ms.MEM base (a64_words lk cov p) /\ lay_ok cx p base (a64_words lk cov p) /\ a64_rel cx p s ms /\ s.stat = Running /\
  s.pc < dimword (:64) /\ ms.PC = at base 84 /\ ms.REG 17w = n2w s.pc ==>
  ?ms'. RTC a64_next ms ms' /\ ms'.MEM = ms.MEM /\
        (fits lk cov p /\ arrive cx p base (loc lk cov p) s ms' \/ hand cx p base s ms')
Proof
  strip_tac >> imp_res_tac lay_low >> `a64_ok ms` by fs [a64_rel_def, a64_st_def] >> reverse (Cases_on `fits lk cov p`)
  >- (`sub_at (a64_words lk cov p) 84 (MAP enc (goto_at 84 p_step))`
        by (rw [a64_words_def, sub_at_def] >> qexistsl_tac [`MAP enc shared`, `[]`] >> simp [shared_lens]) >>
      `code_at ms.MEM (at base 84) (goto_at 84 p_step)` by metis_tac [code_of_sub] >>
      inst_mp goto_at_correct [`h` |-> `84`, `t` |-> `p_step`] >>
      impl_tac >- (asm_rewrite_tac [p_step_def] >> simp_tac std_ss [] >> fs [p_step_def]) >> strip_tac >> imp_res_tac same_ok >>
      qexists_tac `ms'` >> asm_rewrite_tac [hand_def] >> metis_tac [rel_same]) >>
  `code_at ms.MEM (at base 84) (dispatch_code p.code_len)` by metis_tac [sub_dispatch, code_of_sub] >>
  pop_assum mp_tac >> rewrite_tac [dispatch_code_def, code_app, cmpi_len, LENGTH_APPEND] >>
  `LENGTH (jump_code 20w) = 4` by simp [jump_code_def] >> asm_simp_tac std_ss [] >> strip_tac >>
  `p.code_len < 2 ** 25` by fs [fits_def, loc_def] >>
  `low (at base 84 + 12w + off19 5w)`
    by (rewrite_tac [at_add] >> simp_tac std_ss [] >> inst_mp at_off19 [`h` |-> `87`, `t` |-> `92`] >> simp_tac std_ss [] >>
        disch_then SUBST1_TAC >> fs [low_base_def]) >>
  inst_mp cmpi_lt [`r` |-> `17w`, `n` |-> `p.code_len`, `d` |-> `5w`] >>
  impl_tac >- (asm_rewrite_tac [] >> simp_tac (srw_ss()) [] >> fs []) >>
  `at base 87 + off19 5w = at base 92` by (inst_mp at_off19 [`h` |-> `87`, `t` |-> `92`] >> simp_tac std_ss []) >>
  `w2n (n2w s.pc : word64) = s.pc` by asm_simp_tac std_ss [wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  asm_rewrite_tac [at_add] >> asm_simp_tac std_ss [] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >> imp_res_tac same_ok >>
  `a64_rel cx p s ms1` by metis_tac [rel_same] >>
  Cases_on `s.pc < p.code_len`
  >- (qexists_tac `ms1` >> asm_rewrite_tac [arrive_def, p_jump_def] >> fs []) >>
  inst_mp goto_at_correct [`h` |-> `92`, `t` |-> `p_step`, `ms` |-> `ms1`] >>
  impl_tac >- (asm_rewrite_tac [p_step_def] >> simp_tac std_ss [] >> fs [p_step_def]) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >> imp_res_tac same_ok >>
  qexists_tac `ms2` >> asm_rewrite_tac [hand_def] >> chain_tac rtc_trans [rel_same]
QED

(* ---- The run ---- *)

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

(* More steps than the fuel allows change nothing. *)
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

Theorem run_pc[local]:
  !n s w. (FST (run fo host n p s w)).pc = s.pc \/ (FST (run fo host n p s w)).pc < p.code_len
Proof
  Induct >> rw [run_def] >> pairarg_tac >> fs [] >>
  `s'.pc = s.pc \/ s'.pc < p.code_len` by metis_tac [step_pc_fuel, pairTheory.FST] >>
  first_x_assum (qspecl_then [`s'`, `w'`] mp_tac) >> strip_tac >> fs []
QED

(* From any pc's code to a hand-over, after some steps of the machine: every block on the way takes at least one, so it ends. *)
Theorem blocks_correct[local]:
  !f s ms (w : 'w).
    s.fuel = f /\ arrive cx p base (loc lk cov p) s ms /\ fits lk cov p /\ words_at ms.MEM base (a64_words lk cov p) /\
    lay_ok cx p base (a64_words lk cov p) ==>
    ?j s' ms'. RTC a64_next ms ms' /\ out cx p ms ms' /\ run fo host j p s w = (s', w) /\ hand cx p base s' ms'
Proof
  completeInduct_on `f` >> rpt strip_tac >> `s.stat = Running /\ s.pc < p.code_len` by fs [arrive_def] >>
  `?ms1. RTC a64_next ms ms1 /\ a64_rel cx p s ms1 /\ ms1.MEM = ms.MEM /\ ms1.PC = at base (loc lk cov p s.pc)`
    by (qpat_assum `arrive _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [arrive_def])
        >- (qexists_tac `ms` >> asm_rewrite_tac [relationTheory.RTC_REFL])
        >> irule table_jump >> metis_tac []) >>
  `code_safe cx p base (a64_words lk cov p) /\ low_base base` by metis_tac [safe, words_small, lay_low] >>
  inst_mp (INST_TYPE [alpha |-> ``:'w``] block_correct) [`ms` |-> `ms1`, `loc` |-> `loc lk cov p`, `ws` |-> `a64_words lk cov p`,
                                                     `nr` |-> `near lk cov p`] >>
  `near lk cov p ==> loc lk cov p s.pc + blen lk cov p s.pc < 2 ** 18 /\ !i. i < p.code_len ==> loc lk cov p i < 2 ** 18`
    by (strip_tac >> `s.pc <= p.code_len` by decide_tac >> conj_tac >- metis_tac [near_bounds] >>
        rpt strip_tac >> `i <= p.code_len` by decide_tac >> metis_tac [near_bounds]) >>
  impl_tac
  >- (rewrite_tac [GSYM blen_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (irule sub_block >> fs [] >> NO_TAC) >>
      rpt strip_tac >> imp_res_tac loc_bounds >> fs []) >>
  rewrite_tac [path_post_def] >> disch_then (qx_choosel_then [`j`, `s1`, `ms2`] strip_assume_tac)
  >- (`s1.stat = Running` by fs [arrive_def] >> imp_res_tac run_fuel >> `s1.fuel < f` by fs [] >>
      `out cx p ms ms2` by metis_tac [out_same, out_trans] >>
      `words_at ms2.MEM base (a64_words lk cov p)` by metis_tac [words_out] >>
      first_x_assum (qspec_then `s1.fuel` mp_tac) >> asm_rewrite_tac [] >>
      disch_then (qspecl_then [`s1`, `ms2`, `w`] mp_tac) >> asm_rewrite_tac [] >>
      disch_then (qx_choosel_then [`j2`, `s2`, `ms3`] strip_assume_tac) >>
      qexistsl_tac [`j + j2`, `s2`, `ms3`] >> asm_simp_tac std_ss [run_add, LET_THM] >>
      chain_tac rtc_trans [out_trans])
  >> qexistsl_tac [`j`, `s1`, `ms2`] >> asm_rewrite_tac [] >> chain_tac rtc_trans [out_same, out_trans]
QED

(* At the end of a call: the state the machine stopped in, and everything of the caller's back. *)
Definition at_end_def:
  at_end sc cx p Inv sav s ms <=>
    cb sc cx p s ms.MEM /\ Inv ms.MEM /\ a64_ok ms /\ ms.PC = EL 10 sav /\ ms.SP_EL0 = cx.cx_sp + 96w /\
    ms.REG 29w = cx.cx_fp /\ !j. j < 11 ==> ms.REG (EL j saved) = EL j sav
End

Theorem stopped_correct[local]:
  at_status sc cx p base ws Inv sav s ms /\ sc s.stat <> 0w /\ lay_ok cx p base ws /\ parts ms.MEM base /\
  aligned 2 (EL 10 sav) /\ low (EL 10 sav) ==>
  ?ms'. RTC a64_next ms ms' /\ at_end sc cx p Inv sav s ms'
Proof
  strip_tac >> drule_all status_correct >> asm_rewrite_tac [] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  qpat_x_assum `at_status _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_status_def]) >>
  inst_mp leave_correct [`ms` |-> `ms1`] >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> asm_rewrite_tac [at_end_def] >>
  conj_tac >- chain_tac rtc_trans [] >> fs [keep_def]
QED

Theorem loop_correct[local]:
  !f s ms (w : 'w).
    s.fuel = f /\ at_status sc cx p base ws Inv sav s ms /\ ws = a64_words lk cov p /\
    lay_ok cx p base ws /\ inv_ok cx p Inv /\ sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) /\
    aligned 2 (EL 10 sav) /\ low (EL 10 sav) /\ vm_call_ok ext sc fo host cx p base ws Inv ==>
    ?ms'. RTC (sys ext) (ms, w) (ms', SND (run fo host (SUC s.fuel) p s w)) /\
          at_end sc cx p Inv sav (FST (run fo host (SUC s.fuel) p s w)) ms'
Proof
  completeInduct_on `f` >> rpt strip_tac >> qpat_x_assum `s.fuel = f` (SUBST_ALL_TAC o SYM) >>
  `LENGTH ws < 2 ** 26 /\ sub_at ws 0 (MAP enc shared)` by metis_tac [words_small, sub_shared] >>
  qpat_x_assum `ws = _` (assume_tac o SYM) >>
  `keep cx base ws Inv sav ms.MEM /\ cb sc cx p s ms.MEM` by fs [at_status_def] >>
  `words_at ms.MEM base ws` by fs [keep_def] >> `parts ms.MEM base` by metis_tac [words_parts] >>
  reverse (Cases_on `s.stat = Running`)
  >- (`sc s.stat <> 0w` by metis_tac [] >> drule_all stopped_correct >> strip_tac >> qexists_tac `ms'` >>
      asm_simp_tac std_ss [run_stopped] >> irule sys_lift >> asm_rewrite_tac []) >>
  drule_all status_correct >> asm_rewrite_tac [] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  inst_mp reload_correct [`ms` |-> `ms1`] >>
  impl_tac >- (qpat_x_assum `at_status _ _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_status_def]) >>
               asm_rewrite_tac [] >> asm_simp_tac (srw_ss()) [upd]) >>
  disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  `s.pc < dimword (:64) /\ ms2.MEM = ms.MEM` by (conj_tac >- fs [cb_def] >> asm_rewrite_tac []) >>
  inst_mp dispatch_correct [`ms` |-> `ms2`] >> impl_tac >- (asm_rewrite_tac [] >> metis_tac []) >>
  disch_then (qx_choose_then `ms3` (map_every assume_tac o CONJUNCTS)) >>
  `ctl cx p ms3.MEM` by (asm_rewrite_tac [ctl_def] >> fs [cb_def]) >>
  `?j s1 ms4. RTC a64_next ms ms4 /\ keep cx base ws Inv sav ms4.MEM /\ ctl cx p ms4.MEM /\
              run fo host j p s w = (s1, w) /\ hand cx p base s1 ms4 /\ s1.pc < dimword (:64)`
    by (`RTC a64_next ms ms3 /\ keep cx base ws Inv sav ms3.MEM` by (conj_tac >- chain_tac rtc_trans [] >> asm_rewrite_tac []) >>
        qpat_x_assum `_ \/ _` strip_assume_tac
        >- (mp_tac (Q.SPECL [`s.fuel`, `s`, `ms3`, `w`] blocks_correct) >>
            impl_tac >- (asm_rewrite_tac [] >> metis_tac []) >>
            disch_then (qx_choosel_then [`j`, `s1`, `ms4`] strip_assume_tac) >> qexistsl_tac [`j`, `s1`, `ms4`] >>
            asm_rewrite_tac [] >> rpt conj_tac >- chain_tac rtc_trans [] >- metis_tac [keep_out] >- metis_tac [ctl_out] >>
            `s1.pc = s.pc \/ s1.pc < p.code_len` by metis_tac [run_pc, pairTheory.FST] >- asm_rewrite_tac [] >>
            `p.code_len < 2 ** 25` by fs [fits_def, loc_def] >> fs [])
        >> qexistsl_tac [`0`, `s`, `ms3`] >> asm_rewrite_tac [run_def]) >>
  `s1.stat = Running` by fs [hand_def] >> imp_res_tac run_fuel >>
  inst_mp call_correct [`s` |-> `s1`, `ms` |-> `ms4`] >> impl_tac >- asm_rewrite_tac [] >>
  `?s2 w2. step fo host p s1 w = (s2, w2)` by metis_tac [pairTheory.pair_CASES] >> asm_simp_tac std_ss [] >>
  disch_then (qx_choose_then `ms5` strip_assume_tac) >>
  `run fo host (SUC s.fuel) p s w = run fo host (SUC s.fuel) p s2 w2`
    by (`s.fuel < j + (1 + SUC s.fuel)` by decide_tac >>
        `run fo host (SUC s.fuel) p s w = run fo host (j + (1 + SUC s.fuel)) p s w` by metis_tac [run_long] >>
        pop_assum SUBST1_TAC >> once_rewrite_tac [run_add] >> asm_simp_tac std_ss [LET_THM] >>
        once_rewrite_tac [run_add] >> asm_simp_tac std_ss [run_1r, LET_THM]) >>
  `RTC (sys ext) (ms, w) (ms5, w2)`
    by (irule sys_trans >> qexists_tac `(ms4, w)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac []) >>
  reverse (Cases_on `s2.stat = Running`)
  >- (`run fo host (SUC s.fuel) p s2 w2 = (s2, w2)` by metis_tac [run_stopped] >>
      `sc s2.stat <> 0w` by metis_tac [] >>
      `parts ms5.MEM base` by (fs [at_status_def, keep_def] >> metis_tac [words_parts]) >>
      inst_mp stopped_correct [`s` |-> `s2`, `ms` |-> `ms5`] >> impl_tac >- asm_rewrite_tac [] >>
      disch_then (qx_choose_then `ms6` strip_assume_tac) >> qexists_tac `ms6` >> asm_simp_tac std_ss [] >>
      irule sys_trans >> qexists_tac `(ms5, w2)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac []) >>
  `s2.fuel + 1 <= s1.fuel` by metis_tac [run_fuel, run_1r] >>
  `s2.fuel < s.fuel /\ s2.fuel < SUC s.fuel` by decide_tac >>
  `run fo host (SUC s.fuel) p s2 w2 = run fo host (SUC s2.fuel) p s2 w2` by metis_tac [run_long] >>
  first_x_assum (qspec_then `s2.fuel` mp_tac) >> asm_rewrite_tac [] >>
  disch_then (qspecl_then [`s2`, `ms5`, `w2`] mp_tac) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choose_then `ms6` strip_assume_tac) >> qexists_tac `ms6` >> asm_rewrite_tac [] >>
  irule sys_trans >> qexists_tac `(ms5, w2)` >> asm_rewrite_tac []
QED

(* A call of the function, on a control block that holds any machine state, for any program and fuel, returns: the control block holds the
   state the machine stops in, the world is the one it leaves, and the caller has its registers and stack pointer back. A program whose
   last instruction runs off the end of its code is one of them: that instruction is handed over, and the machine traps BadPc on it. *)
Theorem a64_run_correct:
  at_entry sc cx p base (a64_words lk cov p) Inv s ms /\
  lay_ok cx p base (a64_words lk cov p) /\ inv_ok cx p Inv /\
  sc Running = 0w /\ (!st. st <> Running ==> sc st <> 0w) /\
  vm_call_ok ext sc fo host cx p base (a64_words lk cov p) Inv ==>
  ?ms'. RTC (sys ext) (ms, w : 'w) (ms', SND (run fo host (SUC s.fuel) p s w)) /\
        cb sc cx p (FST (run fo host (SUC s.fuel) p s w)) ms'.MEM /\ Inv ms'.MEM /\ a64_ok ms' /\
        ms'.PC = ms.REG 30w /\ ms'.SP_EL0 = ms.SP_EL0 /\ ms'.REG 29w = ms.REG 29w /\
        !r. MEM r saved ==> ms'.REG r = ms.REG r
Proof
  strip_tac >>
  inst_mp enter_correct [`ws` |-> `a64_words lk cov p`] >>
  impl_tac >- asm_rewrite_tac [words_small, sub_shared] >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
  qpat_x_assum `at_entry _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_entry_def]) >>
  `EL 10 (MAP ms.REG saved) = ms.REG 30w` by simp [saved_def] >>
  mp_tac (Q.SPECL [`s.fuel`, `s`, `ms1`, `w`]
            (Q.INST [`ws` |-> `a64_words lk cov p`, `sav` |-> `MAP ms.REG saved`] loop_correct)) >>
  impl_tac >- asm_rewrite_tac [] >> disch_then (qx_choose_then `ms2` strip_assume_tac) >>
  qpat_x_assum `at_end _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [at_end_def]) >>
  qexists_tac `ms2` >> asm_rewrite_tac [] >> conj_tac
  >- (irule sys_trans >> qexists_tac `(ms1, w)` >> asm_rewrite_tac [] >> irule sys_lift >> asm_rewrite_tac []) >>
  rewrite_tac [MEM_EL, shared_lens] >> rpt strip_tac >> asm_rewrite_tac [] >> res_tac >>
  asm_simp_tac std_ss [EL_MAP, shared_lens]
QED

(* ---- Off the end ---- *)

(* An instruction that would fall off the end of the code is never in a block, so its own block only hands it over. *)
Theorem last_falls_off:
  fetch p i = SOME ins /\ SND (tr_instr i ins) = XGoto t pc /\ p.code_len <= t ==>
  block nr at_pc lk cov p h i = li2_code 17w (n2w i) ++ goto_at (h + 2) p_step
Proof
  strip_tac >> `~ok_ins p.code_len i ins` by (Cases_on `ins` >> fs [tr_instr_def, ok_ins_def]) >>
  `!k. path p k i = []` by (Cases >> rw [path_def]) >> simp [block_def]
QED

(* And the machine runs it once: its effects, its charge, then BadPc on itself. *)
Theorem falls_off_step:
  s.stat = Running /\ s.pc + 1 = p.code_len /\ tr_block p s.pc = (ops, XGoto (s.pc + 1) s.pc) /\
  nops_eval fo host p ops s w = (INL s1, w1) ==>
  step fo host p s w = (s1 with <| pc := s.pc; stat := Trapped BadPc |>, w1)
Proof
  rpt strip_tac >>
  `SND (tr_block p s.pc) = XGoto (s.pc + 1) s.pc` by (qpat_x_assum `tr_block _ _ = _` (fn th => rewrite_tac [th]) >> simp []) >>
  drule tr_block_goto_fetch >> strip_tac >>
  `step fo host p s w = nstep fo host p (translate p) s w` by (irule (GSYM nstep_step_fetch) >> simp []) >>
  pop_assum SUBST1_TAC >>
  simp [nstep_def, translate_def, nexit_eval_def, jump_def, stop_def]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("a64_run_correct", a64_run_correct), ("last_falls_off", last_falls_off), ("falls_off_step", falls_off_step)];
