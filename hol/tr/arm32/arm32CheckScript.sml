(* The NTL backend for 32-bit ARM (docs/design/translator-armv6k.md): the whole state relation, and the code that can leave a block
   before its end. The fuel charge compares and branches: to the next instruction when the block goes on, and else to the hand-over.
   Each lemma says which of the two, by the condition nop_eval tests, and that the VM's whole state is in place either way. The charge
   takes the fuel first and compares after, so its hand-over gives some back first. *)
Theory arm32Check
Ancestors
  machine ntl arm32Step arm32Ops
Libs
  wordsLib blastLib

(* One instruction's step, as in arm32OpsScript. *)
fun step lem (asl, g) =
  let val count_conv = QUANT_CONV (LAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.num_CONV))))
      fun go (asl, g) =
        let val X = rand (find_term (fn t => is_comb t andalso is_const (rator t) andalso
                                             fst (dest_const (rator t)) = "NextStateARM") g) in
          (mp_tac (lem X) >> impl_tac
           >- (rpt conj_tac >> ((fs [arm32_ok_def, aligned4, aligned_add, aligned_lits] >> NO_TAC) ORELSE
                                (fs [arm32_ok_def, aligned4, aligned_add, aligned_lits, COND_RAND] >> NO_TAC))) >>
           strip_tac >> asm_simp_tac (srw_ss()) []) (asl, g)
        end
  in (TRY (CONV_TAC count_conv) >>
      rewrite_tac [arithmeticTheory.NRC, arm32_next_def] >> simp_tac bool_ss [PULL_EXISTS] >> go) (asl, g) end;

fun at th = fn X => SPEC X th;

(* ---- The whole state relation ---- *)

(* The register that holds the bounds limit for each width, and the limit: an access of n bytes at x is in bounds when x is less. *)
Definition lim_reg_def:
  lim_reg W8 = RName_8usr /\ lim_reg W16 = RName_10usr /\ lim_reg W32 = RName_11usr /\ lim_reg W64 = RName_LRusr
End

Definition lim_def:
  lim (p : prog) wd = p.mem_size + 1 - width_bytes wd
End

(* The fuel, in r7:r6. *)
Definition fuel_of_def:
  fuel_of (ms : arm_state) = ((ms.REG RName_7usr @@ ms.REG RName_6usr) : word64)
End

(* The instance's memory starts at the address in r5, lies wholly inside the address space, and apart from the register block. *)
Definition arm32_mem_def:
  arm32_mem p (s : state) ms <=>
    w2n (ms.REG RName_5usr) + p.mem_size <= dimword (:32) /\
    !k. k < p.mem_size ==> ms.MEM (ms.REG RName_5usr + n2w k) = s.mem k /\ ~in_block (ms.REG RName_4usr) (ms.REG RName_5usr + n2w k)
End

(* What the code keeps in registers for the whole run besides the VM's own state. *)
Datatype:
  arm32_ctx = <| cx_r : word32 ; cx_m : word32 ; cx_sp : word32 ; cx_r9 : word32 |>
End

(* Everything but the fuel. *)
Definition arm32_st_def:
  arm32_st cx p (s : state) ms <=>
    arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr) /\ arm32_mem p s ms /\
    p.mem_size + 1 < dimword (:32) /\ (!wd. ms.REG (lim_reg wd) = n2w (lim p wd)) /\
    ms.REG RName_4usr = cx.cx_r /\ ms.REG RName_5usr = cx.cx_m /\ ms.REG RName_SPusr = cx.cx_sp /\ ms.REG RName_9usr = cx.cx_r9
End

Definition arm32_rel_def:
  arm32_rel cx p (s : state) ms <=> arm32_st cx p s ms /\ s.fuel < dimword (:64) /\ fuel_of ms = n2w s.fuel
End

(* The registers an instruction may change without disturbing the relation, the fuel apart. *)
Definition scratch_def:
  scratch n <=> n = RName_PC \/ n = RName_0usr \/ n = RName_1usr \/ n = RName_2usr \/ n = RName_3usr \/ n = RName_12usr
End

Theorem st_frame:
  arm32_st cx p s ms /\ arm32_ok ms' /\ ms'.MEM = ms.MEM /\
  (!n. ~scratch n /\ n <> RName_6usr /\ n <> RName_7usr ==> ms'.REG n = ms.REG n) ==> arm32_st cx p s ms'
Proof
  rw [arm32_st_def, scratch_def] >>
  `!wd. ms'.REG (lim_reg wd) = ms.REG (lim_reg wd)` by (Cases >> rw [lim_reg_def]) >>
  `ms'.REG RName_4usr = ms.REG RName_4usr /\ ms'.REG RName_5usr = ms.REG RName_5usr /\
   ms'.REG RName_SPusr = ms.REG RName_SPusr /\ ms'.REG RName_9usr = ms.REG RName_9usr` by rw [] >>
  fs [arm32_mem_def]
QED

(* An operation's code keeps all but the register block and the scratch registers. *)
Theorem st_keeps:
  arm32_st cx p s ms /\ arm32_keeps (ms.REG RName_4usr) ms ms' /\ regs_at ms'.MEM (ms.REG RName_4usr) r ==>
  arm32_st cx p (s with regs := r) ms' /\ fuel_of ms' = fuel_of ms
Proof
  rw [arm32_st_def, arm32_keeps_def, fuel_of_def] >>
  `!n. ~scratch n ==> ms'.REG n = ms.REG n` by fs [scratch_def] >>
  `!wd. ms'.REG (lim_reg wd) = ms.REG (lim_reg wd)` by (Cases >> rw [lim_reg_def, scratch_def]) >>
  `ms'.REG RName_4usr = ms.REG RName_4usr /\ ms'.REG RName_5usr = ms.REG RName_5usr /\ ms'.REG RName_6usr = ms.REG RName_6usr /\
   ms'.REG RName_7usr = ms.REG RName_7usr /\ ms'.REG RName_SPusr = ms.REG RName_SPusr /\ ms'.REG RName_9usr = ms.REG RName_9usr`
    by rw [scratch_def] >>
  rfs [] >> fs [arm32_mem_def] >> metis_tac []
QED

(* ---- The fuel charge ---- *)

(* NCharge n, n < 256: subs r6, r6, #n; sbcs r7, r7, #0; bcc to the hand-over. *)
Definition charge_code_def:
  charge_code n w =
    [(14w : word4, Data (ArithLogicImmediate (2w, T, 6w, 6w, w2w (n2w n : word8))));
     (14w, Data (ArithLogicImmediate (6w, T, 7w, 7w, 0w)));
     (3w, Branch (BranchTarget ((sw2sw (w : word24) : word32) << 2)))]
End

(* What a hand-over gives back first: adds r6, r6, #n; adc r7, r7, #0. *)
Definition refund_code_def:
  refund_code n =
    [(14w : word4, Data (ArithLogicImmediate (4w, T, 6w, 6w, w2w (n2w n : word8))));
     (14w, Data (ArithLogicImmediate (5w, F, 7w, 7w, 0w)))]
End

Theorem carry_m1[local]:
  !a : word32 c. CARRY_OUT a (-1w) c <=> c \/ a <> 0w
Proof
  rpt gen_tac >> `(-1w : word32) = ~0w` by EVAL_TAC >> pop_assum SUBST1_TAC >> rewrite_tac [carry_sub] >>
  Cases_on `c` >> simp [] >> BBLAST_TAC
QED

Theorem sub_fuel[local]:
  !(h : word32) (l : word32) (i : word8).
    ((FST (add_with_carry (h, -1w, CARRY_OUT l (~w2w i) T)) @@ (-1w * w2w i + l)) : word64) = (h @@ l) - w2w i /\
    (CARRY_OUT h (-1w) (CARRY_OUT l (~w2w i) T) <=> (w2w i : word64) <=+ (h @@ l))
Proof
  rpt gen_tac >> rewrite_tac [carry_sub, carry_m1, awc_fst] >> rpt IF_CASES_TAC >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem add_fuel[local]:
  !(h : word32) (l : word32) (i : word8).
    ((FST (add_with_carry (h, 0w, CARRY_OUT l (w2w i) F)) @@ (w2w i + l)) : word64) = (h @@ l) + w2w i
Proof
  rpt gen_tac >> rewrite_tac [carry_add, awc_fst] >> rpt IF_CASES_TAC >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem byte_n2w[local]:
  n < 256 ==> (w2w (n2w n : word8) : word64) = n2w n /\ (w2w (n2w n : word8) : word32) = n2w n
Proof
  strip_tac >> `n MOD 256 = n` by simp [arithmeticTheory.LESS_MOD] >>
  asm_simp_tac std_ss [wordsTheory.w2w_def, wordsTheory.w2n_n2w, wordsTheory.dimword_8]
QED

Theorem fuel_lo[local]:
  s_fuel < dimword (:64) /\ n < 256 ==> ((n2w n : word64) <=+ n2w s_fuel <=> n <= s_fuel)
Proof
  rw [wordsTheory.word_ls_n2w] >> `n < dimword (:64)` by fs [wordsTheory.dimword_64] >> simp []
QED

Theorem st_frame':
  arm32_st cx p s ms ==>
  arm32_ok ms' /\ ms'.MEM = ms.MEM /\ (!n. ~scratch n /\ n <> RName_6usr /\ n <> RName_7usr ==> ms'.REG n = ms.REG n) ==>
  arm32_st cx p s ms'
Proof
  metis_tac [st_frame]
QED

Theorem br_al:
  !x : word32. aligned 2 x ==> aligned 2 (x + (sw2sw (w : word24) : word32) << 2 + 16w) /\ aligned 2 (x + 12w) /\
                                aligned 2 (x + 8w)
Proof
  simp_tac std_ss [alignmentTheory.aligned_extract] >> BBLAST_TAC
QED

(* Register updates and record fields, without the word simplifications srw_ss would make. *)
val upd = SIMP_TAC (std_ss ++ simpLib.type_ssfrag ``:RName``)
  [armTheory.arm_state_accfupds, armTheory.PSR_accfupds, combinTheory.K_THM, combinTheory.APPLY_UPDATE_THM];

val frame_tac = qpat_x_assum `arm32_st _ _ _ _` (fn th => match_mp_tac (MATCH_MP st_frame' th)) >> upd >>
  fs [arm32_ok_def] >> rw [br_al, scratch_def];

(* The branch is taken when the fuel does not cover the charge, with the charge taken off modulo 2^64 either way. *)
Theorem charge_correct:
  !ms. n < 256 /\ arm32_rel cx p s ms /\ code_at ms.MEM (ms.REG RName_PC) (charge_code n w) ==>
  ?ms'. NRC arm32_next 3 ms ms' /\ arm32_st cx p s ms' /\ ms'.MEM = ms.MEM /\ fuel_of ms' = n2w s.fuel - n2w n /\
        ms'.REG RName_PC = if s.fuel < n then ms.REG RName_PC + (sw2sw w : word32) << 2 + 16w else ms.REG RName_PC + 12w
Proof
  rpt gen_tac >> rewrite_tac [arm32_rel_def, charge_code_def, code_at_def] >> strip_tac >>
  `arm32_ok ms` by fs [arm32_st_def] >>
  map_every step [at (Q.INST [`i` |-> `n2w n : word8`] step_subs6), at step_sbcs7_0, at step_bcc] >>
  qpat_x_assum `fuel_of _ = _` (assume_tac o REWRITE_RULE [fuel_of_def]) >> rpt conj_tac
  >- frame_tac
  >- (rewrite_tac [fuel_of_def] >> upd >> rewrite_tac [sub_fuel] >> asm_simp_tac std_ss [byte_n2w] >> simp [])
  >> upd >> rewrite_tac [sub_fuel] >> asm_simp_tac std_ss [byte_n2w, fuel_lo] >>
  `n <= s.fuel <=> ~(s.fuel < n)` by decide_tac >> asm_simp_tac std_ss [] >> rw [] >>
  simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]
QED

(* The relation reads the VM state's registers and memory only. *)
Theorem st_vm:
  s'.regs = s.regs /\ s'.mem = s.mem ==> (arm32_st cx p s' ms <=> arm32_st cx p s ms)
Proof
  strip_tac >> asm_rewrite_tac [arm32_st_def, arm32_mem_def]
QED

(* When it does cover it, the state is the one NCharge leaves. *)
Theorem charge_done:
  ~(s.fuel < n) /\ s.fuel < dimword (:64) /\ arm32_st cx p s ms /\ fuel_of ms = n2w s.fuel - n2w n ==>
  arm32_rel cx p (s with fuel := s.fuel - n) ms
Proof
  rewrite_tac [arm32_rel_def] >> strip_tac >> `n <= s.fuel` by decide_tac >> rpt conj_tac
  >- (mp_tac (Q.INST [`s'` |-> `s with fuel := s.fuel - n`] st_vm) >> simp [])
  >- (rewrite_tac [machineTheory.state_accfupds, combinTheory.K_THM] >> decide_tac)
  >> rewrite_tac [machineTheory.state_accfupds, combinTheory.K_THM] >> asm_simp_tac std_ss [wordsTheory.n2w_sub]
QED

(* When it does not, or when a later instruction of the block is handed over, the refund gives the hand-over the fuel the machine has
   at that instruction: n is the cost of the instructions from it on, or of the whole block. *)
Theorem refund_correct:
  !ms. n < 256 /\ arm32_st cx p s ms /\ code_at ms.MEM (ms.REG RName_PC) (refund_code n) /\ s.fuel < dimword (:64) /\
       fuel_of ms = n2w s.fuel - n2w n ==>
  ?ms'. NRC arm32_next 2 ms ms' /\ arm32_rel cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.REG RName_PC = ms.REG RName_PC + 8w
Proof
  rpt gen_tac >> rewrite_tac [arm32_rel_def, refund_code_def, code_at_def] >> strip_tac >>
  `arm32_ok ms` by fs [arm32_st_def] >>
  map_every step [at (Q.INST [`i` |-> `n2w n : word8`] step_adds6), at step_adc7_0] >>
  qpat_x_assum `fuel_of _ = _` (assume_tac o REWRITE_RULE [fuel_of_def]) >> rpt conj_tac
  >- frame_tac
  >- (rewrite_tac [fuel_of_def] >> upd >> rewrite_tac [add_fuel] >>
      asm_simp_tac std_ss [byte_n2w, wordsTheory.WORD_SUB_ADD])
  >> simp [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]
QED
