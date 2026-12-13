(* Backend B, NTL to Arm64 (docs/design/translator.md): the code of one instruction's operations, and one lemma for all of them.

   ins_code is every instruction the backend translates, less its fuel charge and its exit. Positions are counted in instructions from
   the start of the code: h is where this code starts, and c where the hand-over for the same instruction does, always further on.
   ins_correct: the code ends after itself with the state the operations leave, or at the hand-over with the state it started from. *)
Theory a64Ins
Ancestors
  machine ntl a64Step a64Lower a64Data a64Check a64Ops
Libs
  wordsLib blastLib a64ChainLib

(* ---- Positions ---- *)

Definition at_def:
  at (base : word64) (h : num) = base + n2w (4 * h)
End

Theorem at_add:
  at base h + n2w (4 * k) = at base (h + k) /\ at base h + 4w = at base (h + 1) /\ at base h + 8w = at base (h + 2) /\
  at base h + 12w = at base (h + 3) /\ at base h + 16w = at base (h + 4) /\ at base h + 20w = at base (h + 5)
Proof
  `4 * (h + k) = 4 * h + 4 * k /\ 4 * (h + 1) = 4 * h + 4 /\ 4 * (h + 2) = 4 * h + 8 /\ 4 * (h + 3) = 4 * h + 12 /\
   4 * (h + 4) = 4 * h + 16 /\ 4 * (h + 5) = 4 * h + 20` by decide_tac >>
  asm_rewrite_tac [at_def, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem off19_n[local]:
  d < 2 ** 18 ==> off19 (n2w d) = n2w (4 * d)
Proof
  strip_tac >>
  `!x : word64. x <+ 0x40000w ==> off19 (w2w x) = 4w * x` by (rewrite_tac [off19_def] >> rpt strip_tac >> FULL_BBLAST_TAC) >>
  pop_assum (qspec_then `n2w d` mp_tac) >>
  impl_tac >- fs [wordsTheory.WORD_LO] >>
  `w2w (n2w d : word64) = n2w d : 19 word`
    by (rewrite_tac [wordsTheory.w2w_def, wordsTheory.w2n_n2w] >> `d < dimword (:64)` by fs [] >>
        asm_simp_tac std_ss [arithmeticTheory.LESS_MOD]) >>
  asm_rewrite_tac [wordsTheory.word_mul_n2w]
QED

Theorem at_off19:
  h <= t /\ t < h + 2 ** 18 ==> at base h + off19 (n2w (t - h)) = at base t
Proof
  strip_tac >> `t - h < 2 ** 18` by decide_tac >> `h + (t - h) = t` by decide_tac >>
  asm_simp_tac std_ss [off19_n, at_add]
QED

(* Every position the code can have is a low address. *)
Definition low_base_def:
  low_base base <=> !t. t <= 2 ** 25 ==> low (at base t)
End

Theorem low_off19:
  low_base base /\ h <= c + 1 /\ c < h + 2 ** 18 /\ c < 2 ** 25 ==> low (at base h + off19 (n2w (c - h)))
Proof
  strip_tac >> Cases_on `h <= c`
  >- (mp_tac (Q.INST [`t` |-> `c`] at_off19) >> asm_rewrite_tac [] >> disch_then SUBST1_TAC >>
      fs [low_base_def])
  >> `c - h = 0 /\ h <= 2 ** 25` by decide_tac >>
  `off19 0w = 0w` by (rewrite_tac [off19_def] >> EVAL_TAC) >> asm_rewrite_tac [wordsTheory.WORD_ADD_0] >> fs [low_base_def]
QED

(* ---- Which instructions, and their code ---- *)

(* n is the code's length, i the pc. The last instruction, when it would fall off the end, and a jump to outside the code are handed
   over, and so is everything that stops, calls the host or uses floats, and the checked cadd, csub and cmul. *)
Definition ok_ins_def:
  ok_ins n i ins <=>
    case ins of
    | Li a imm => a < 16 /\ i + 1 < n
    | Mov a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Ext f a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n /\ alu_code f a b c <> NONE
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ i + 1 < n
    | Divu a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Remu a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Divs a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Rems a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Load wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Store wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Jmp t => t < n
    | Bnz a t => a < 16 /\ t < n /\ i + 1 < n
    | Jal a t => a < 16 /\ t < n
    | Jr a => a < 16
    | _ => F
End

Definition guard_at_def:
  guard_at h c wd b imm = guard_code wd b imm (n2w (c - (h + LENGTH (addr_code b imm) + 1)))
End

Definition ins_code_def:
  ins_code h c (i : num) ins =
    case ins of
    | Li a imm => liv_code (vreg a) (sw2sw imm)
    | Mov a b => mov_code a b
    | Ext f a b => [ext_ins f a b]
    | Alu f a b d => THE (alu_code f a b d)
    | Sel a b c d => sel_code a b c d
    | Divu a b d => zero_code d (n2w (c - h)) ++ div_code T a b d
    | Divs a b d => zero_code d (n2w (c - h)) ++ div_code F a b d
    | Remu a b d => zero_code d (n2w (c - h)) ++ rem_code T a b d
    | Rems a b d => zero_code d (n2w (c - h)) ++ rem_code F a b d
    | Load wd a b imm => guard_at h c wd b imm ++ [load_ins wd a (ea_reg b imm)]
    | Store wd a b imm => guard_at h c wd b imm ++ [store_ins wd a (ea_reg b imm)]
    | Jal a t => liv_code (vreg a) (n2w (i + 1))
    | _ => []
End

(* ---- What the code may write ---- *)

(* The instance's memory, by its fixed place, and what else is left as it was. *)
Definition in_im_def:
  in_im cx (p : prog) (z : word64) <=> w2n (z - cx.cx_m) < p.mem_size
End

Definition out_def:
  out cx p ms ms' <=> !z. ~in_im cx p z ==> ms'.MEM z = ms.MEM z
End

Theorem out_same:
  ms'.MEM = ms.MEM ==> out cx p ms ms'
Proof
  rw [out_def]
QED

Theorem out_trans:
  out cx p ms ms1 /\ out cx p ms1 ms2 ==> out cx p ms ms2
Proof
  rw [out_def]
QED

(* ---- One lemma for all ---- *)

Definition ins_post_def:
  ins_post fo host cx p s w ops base e c ms <=>
    ?ms'. RTC a64_next ms ms' /\ out cx p ms ms' /\
          ((?s1. nops_eval fo host p ops s (w : 'w) = (INL s1, w) /\ a64_rel cx p s1 ms' /\ ms'.PC = at base e) \/
           (a64_rel cx p s ms' /\ ms'.PC = at base c))
End

(* The cases where the code goes straight through. *)
Theorem post_done[local]:
  RTC a64_next ms ms' /\ a64_rel cx p s1 ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = at base e /\
  nops_eval fo host p ops s w = (INL s1, w) ==> ins_post fo host cx p s w ops base e c ms
Proof
  rw [ins_post_def] >> qexists_tac `ms'` >> asm_rewrite_tac [] >> metis_tac [out_same]
QED

Theorem post_hand[local]:
  RTC a64_next ms ms' /\ a64_rel cx p s ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = at base c ==>
  ins_post fo host cx p s w ops base e c ms
Proof
  rw [ins_post_def] >> qexists_tac `ms'` >> asm_rewrite_tac [] >> metis_tac [out_same]
QED

val ops_ss = [nops_eval_def, nop_eval_def, LET_THM];

Theorem liv_post[local]:
  a < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\ code_at ms.MEM ms.PC (liv_code (vreg a) v) /\
  nops_eval fo host p ops s w = (INL (set_r s a v), w) ==>
  ins_post fo host cx p s w ops base (h + LENGTH (liv_code (vreg a) v)) c ms
Proof
  strip_tac >> drule_all liv_correct >> strip_tac >> ex_tac post_done [`ms'`, `set_r s a v`] >>
  asm_rewrite_tac [at_add]
QED

Theorem mov_post[local]:
  a < 16 /\ b < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\ code_at ms.MEM ms.PC (mov_code a b) ==>
  ins_post fo host cx p s w [NMov a b] base (h + 1) c ms
Proof
  strip_tac >> `a64_ok ms /\ a64_regs s ms` by fs [a64_rel_def, a64_st_def] >> drule_all mov_correct >> strip_tac >>
  ex_tac post_done [`ms'`, `set_r s a (s.regs b)`] >>
  `a64_rel cx p (set_r s a (s.regs b)) ms'` by (ex_tac rel_keeps [`ms`] >> asm_rewrite_tac []) >>
  asm_rewrite_tac [at_add] >> rpt conj_tac
  >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [])
  >- fs [a64_keeps_def]
  >> simp_tac (srw_ss()) ops_ss
QED

Theorem ext_post[local]:
  a < 16 /\ b < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\ code_at ms.MEM ms.PC [ext_ins f a b] ==>
  ins_post fo host cx p s w [NExt f a b] base (h + 1) c ms
Proof
  strip_tac >> drule_all ext_correct >> strip_tac >> ex_tac post_done [`ms'`, `set_r s a (ext_eval f (s.regs b))`] >> asm_rewrite_tac [at_add] >> simp_tac (srw_ss()) ops_ss
QED

Theorem alu_post[local]:
  a < 16 /\ b < 16 /\ d < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\ alu_code f a b d = SOME is /\
  code_at ms.MEM ms.PC is ==>
  ins_post fo host cx p s w [NAlu f a b d] base (h + LENGTH is) c ms
Proof
  strip_tac >> `a64_ok ms /\ a64_regs s ms` by fs [a64_rel_def, a64_st_def] >>
  inst_mp alu_code_correct [`c` |-> `d`] >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  ex_tac post_done [`ms'`, `set_r s a (alu_eval f (s.regs b) (s.regs d))`] >>
  `a64_rel cx p (set_r s a (alu_eval f (s.regs b) (s.regs d))) ms'`
    by (ex_tac rel_keeps [`ms`] >> asm_rewrite_tac []) >>
  asm_rewrite_tac [at_add] >> rpt conj_tac
  >- (irule arithmeticTheory.NRC_RTC >> goal_assum drule)
  >- fs [a64_keeps_def]
  >> simp_tac (srw_ss()) ops_ss
QED

Theorem sel_post[local]:
  a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\ code_at ms.MEM ms.PC (sel_code a b c d) ==>
  ins_post fo host cx p s w [NSel a b c d] base (h + 2) e ms
Proof
  strip_tac >> `a64_ok ms /\ a64_regs s ms` by fs [a64_rel_def, a64_st_def] >>
  drule_all sel_code_correct >> strip_tac >>
  ex_tac post_done [`ms'`, `set_r s a (if s.regs b <> 0w then s.regs c else s.regs d)`] >>
  `a64_rel cx p (set_r s a (if s.regs b <> 0w then s.regs c else s.regs d)) ms'`
    by (ex_tac rel_keeps [`ms`] >> asm_rewrite_tac []) >>
  asm_rewrite_tac [at_add] >> rpt conj_tac
  >- (irule arithmeticTheory.NRC_RTC >> goal_assum drule)
  >- fs [a64_keeps_def]
  >> simp_tac (srw_ss()) ops_ss
QED

(* The zero test, then a division's code. *)
Theorem zero_post[local]:
  d < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\ code_at ms.MEM ms.PC (zero_code d (n2w (c - h)) ++ code) /\
  h < c /\ c < h + 2 ** 18 /\ c < 2 ** 25 /\ low_base base /\ LENGTH code = len /\
  (!ms1. s.regs d <> 0w /\ a64_rel cx p s ms1 /\ ms1.PC = at base (h + 1) /\ code_at ms1.MEM ms1.PC code ==>
         ?ms2. RTC a64_next ms1 ms2 /\ a64_rel cx p s1 ms2 /\ ms2.MEM = ms1.MEM /\ ms2.PC = at base (h + 1 + len)) /\
  (s.regs d <> 0w ==> nops_eval fo host p ops s w = (INL s1, w)) ==>
  ins_post fo host cx p s w ops base (h + 1 + len) c ms
Proof
  simp_tac std_ss [code_at_append] >> strip_tac >>
  `low (at base h + off19 (n2w (c - h)))` by (irule low_off19 >> simp []) >>
  inst_mp zero_correct [`c` |-> `d`, `d` |-> `n2w (c - h)`] >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  Cases_on `s.regs d = 0w`
  >- (ex_tac post_hand [`ms'`] >> `h <= c` by decide_tac >>
      qpat_x_assum `ms'.PC = _` mp_tac >> asm_simp_tac std_ss [at_off19]) >>
  `LENGTH (zero_code d (n2w (c - h))) = 1` by simp [zero_code_def] >>
  `ms'.PC = at base (h + 1)` by (qpat_x_assum `ms'.PC = _` mp_tac >> asm_simp_tac std_ss [at_add]) >>
  first_x_assum (qspec_then `ms'` mp_tac) >>
  impl_tac >- (asm_rewrite_tac [] >> qpat_x_assum `code_at _ _ code` mp_tac >> asm_rewrite_tac [at_add]) >> strip_tac >>
  ex_tac post_done [`ms2`, `s1`] >> asm_simp_tac std_ss [] >> chain_tac rtc_trans []
QED

Theorem div_post[local]:
  a < 16 /\ b < 16 /\ d < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\
  code_at ms.MEM ms.PC (zero_code d (n2w (c - h)) ++ div_code u a b d) /\ h < c /\ c < h + 2 ** 18 /\ c < 2 ** 25 /\ low_base base /\
  (s.regs d <> 0w ==> nops_eval fo host p ops s w = (INL (set_r s a (div_val u (s.regs b) (s.regs d))), w)) ==>
  ins_post fo host cx p s w ops base (h + 2) c ms
Proof
  strip_tac >> `h + 2 = h + 1 + 1` by decide_tac >> pop_assum SUBST1_TAC >> ex_tac zero_post [`div_code u a b d`, `d`, `set_r s a (div_val u (s.regs b) (s.regs d))`] >> asm_rewrite_tac [] >>
  conj_tac >- simp [div_code_def] >> rpt strip_tac >>
  inst_mp div_correct [`c` |-> `d`, `ms` |-> `ms1`] >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `ms'` >> asm_rewrite_tac [at_add]
QED

Theorem rem_post[local]:
  a < 16 /\ b < 16 /\ d < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\
  code_at ms.MEM ms.PC (zero_code d (n2w (c - h)) ++ rem_code u a b d) /\ h < c /\ c < h + 2 ** 18 /\ c < 2 ** 25 /\ low_base base /\
  (s.regs d <> 0w ==> nops_eval fo host p ops s w = (INL (set_r s a (rem_val u (s.regs b) (s.regs d))), w)) ==>
  ins_post fo host cx p s w ops base (h + 3) c ms
Proof
  strip_tac >> `h + 3 = h + 1 + 2` by decide_tac >> pop_assum SUBST1_TAC >> ex_tac zero_post [`rem_code u a b d`, `d`, `set_r s a (rem_val u (s.regs b) (s.regs d))`] >> asm_rewrite_tac [] >>
  conj_tac >- simp [rem_code_def] >> rpt strip_tac >>
  inst_mp rem_correct [`c` |-> `d`, `ms` |-> `ms1`] >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  qexists_tac `ms'` >> asm_rewrite_tac [at_add]
QED

Theorem guard_len:
  LENGTH (guard_at h c wd b imm) = LENGTH (addr_code b imm) + 2
Proof
  simp [guard_at_def, guard_code_def, check_code_def]
QED

(* The branch of an access's guard, to c. *)
Theorem guard_low[local]:
  low_base base /\ ms.PC = at base h /\ h + LENGTH (guard_at h c wd b imm) <= c /\ c < h + 2 ** 18 /\ c < 2 ** 25 ==>
  low (ms.PC + n2w (4 * LENGTH (addr_code b imm)) + 4w + off19 (n2w (c - (h + LENGTH (addr_code b imm) + 1))))
Proof
  rewrite_tac [guard_len] >> strip_tac >> asm_rewrite_tac [at_add] >> irule low_off19 >> asm_rewrite_tac [] >> decide_tac
QED


(* The guard of an access out of bounds goes to the hand-over. *)
Theorem guard_hand[local]:
  b < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\ code_at ms.MEM ms.PC (guard_at h c wd b imm) /\
  h + LENGTH (guard_at h c wd b imm) <= c /\ c < h + 2 ** 18 /\ c < 2 ** 25 /\ low_base base /\
  ~in_bounds p (ea s b imm) (width_bytes wd) ==>
  ins_post fo host cx p s w ops base e c ms
Proof
  strip_tac >> drule_all guard_low >> strip_tac >> rpt (qpat_x_assum `ms.PC = _` mp_tac) >>
  qpat_x_assum `_ <= c` mp_tac >> qpat_x_assum `code_at _ _ _` mp_tac >> rewrite_tac [guard_len] >> rewrite_tac [guard_at_def] >>
  rpt strip_tac >>
  inst_mp guard_correct [`h` |-> `ms.PC + n2w (4 * LENGTH (addr_code b imm))`, `d` |-> `n2w (c - (h + LENGTH (addr_code b imm) + 1))`] >>
  impl_tac >- asm_rewrite_tac [] >> asm_rewrite_tac [at_add] >> qabbrev_tac `g = LENGTH (addr_code b imm)` >> strip_tac >>
  ex_tac post_hand [`ms'`] >> imp_res_tac same_ok >> asm_rewrite_tac [] >>
  `h + g + 1 <= c /\ c < h + g + 1 + 2 ** 18` by decide_tac >>
  inst_mp at_off19 [`h` |-> `h + g + 1`, `t` |-> `c`] >> asm_rewrite_tac []
QED

Theorem load_post[local]:
  a < 16 /\ b < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\
  code_at ms.MEM ms.PC (guard_at h c wd b imm ++ [load_ins wd a (ea_reg b imm)]) /\
  h + LENGTH (guard_at h c wd b imm) <= c /\ c < h + 2 ** 18 /\ c < 2 ** 25 /\ low_base base ==>
  ins_post fo host cx p s w [NCheck b imm (width_bytes wd) i; NLoad wd a b imm] base
    (h + LENGTH (guard_at h c wd b imm ++ [load_ins wd a (ea_reg b imm)])) c ms
Proof
  strip_tac >> drule_all guard_low >> strip_tac >>
  reverse (Cases_on `in_bounds p (ea s b imm) (width_bytes wd)`)
  >- (ex_tac guard_hand [`b`, `h`, `imm`, `wd`] >> asm_rewrite_tac [] >>
      qpat_x_assum `code_at _ _ _` mp_tac >> asm_simp_tac std_ss [code_at_append]) >>
  qpat_x_assum `code_at _ _ _` mp_tac >> rewrite_tac [guard_at_def] >> strip_tac >>
  drule_all checked_load_correct >> strip_tac >> ex_tac post_done [`ms'`, `set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))`] >> asm_rewrite_tac [at_add] >>
  asm_simp_tac (srw_ss()) ops_ss >> fs [ea_def]
QED

Theorem store_post[local]:
  a < 16 /\ b < 16 /\ a64_rel cx p s ms /\ ms.PC = at base h /\
  code_at ms.MEM ms.PC (guard_at h c wd b imm ++ [store_ins wd a (ea_reg b imm)]) /\
  h + LENGTH (guard_at h c wd b imm) <= c /\ c < h + 2 ** 18 /\ c < 2 ** 25 /\ low_base base ==>
  ins_post fo host cx p s w [NCheck b imm (width_bytes wd) i; NStore wd a b imm] base
    (h + LENGTH (guard_at h c wd b imm ++ [store_ins wd a (ea_reg b imm)])) c ms
Proof
  strip_tac >> drule_all guard_low >> strip_tac >>
  reverse (Cases_on `in_bounds p (ea s b imm) (width_bytes wd)`)
  >- (ex_tac guard_hand [`b`, `h`, `imm`, `wd`] >> asm_rewrite_tac [] >>
      qpat_x_assum `code_at _ _ _` mp_tac >> asm_simp_tac std_ss [code_at_append]) >>
  qpat_x_assum `code_at _ _ _` mp_tac >> rewrite_tac [guard_at_def] >> strip_tac >>
  drule_all checked_store_correct >> strip_tac >> rewrite_tac [ins_post_def] >> qexists_tac `ms'` >>
  `ms.REG 1w = cx.cx_m` by fs [a64_rel_def, a64_st_def] >>
  asm_rewrite_tac [at_add] >> conj_tac >- (rewrite_tac [out_def, in_im_def] >> fs [in_mem_def]) >> disj1_tac >>
  qexists_tac `s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (s.regs a)` >>
  asm_rewrite_tac [] >> asm_simp_tac (srw_ss()) ops_ss >> fs [ea_def]
QED

Theorem nil_post[local]:
  a64_rel cx p s ms /\ ms.PC = at base h ==> ins_post fo host cx p s w [] base h c ms
Proof
  strip_tac >> ex_tac post_done [`ms`, `s`] >> asm_rewrite_tac [relationTheory.RTC_REFL] >>
  simp_tac (srw_ss()) ops_ss
QED

(* ins_code, ok_ins and the operations, instruction by instruction. *)
Theorem ins_code_thm[local]:
  ins_code h c i (Li a imm) = liv_code (vreg a) (sw2sw imm) /\ ins_code h c i (Mov a b) = mov_code a b /\
  ins_code h c i (Ext f a b) = [ext_ins f a b] /\ ins_code h c i (Alu g a b d) = THE (alu_code g a b d) /\
  ins_code h c i (Sel a b d e) = sel_code a b d e /\
  ins_code h c i (Divu a b d) = zero_code d (n2w (c - h)) ++ div_code T a b d /\
  ins_code h c i (Divs a b d) = zero_code d (n2w (c - h)) ++ div_code F a b d /\
  ins_code h c i (Remu a b d) = zero_code d (n2w (c - h)) ++ rem_code T a b d /\
  ins_code h c i (Rems a b d) = zero_code d (n2w (c - h)) ++ rem_code F a b d /\
  ins_code h c i (Load wd a b imm) = guard_at h c wd b imm ++ [load_ins wd a (ea_reg b imm)] /\
  ins_code h c i (Store wd a b imm) = guard_at h c wd b imm ++ [store_ins wd a (ea_reg b imm)] /\
  ins_code h c i (Jal a t) = liv_code (vreg a) (n2w (i + 1)) /\
  ins_code h c i (Jmp t) = [] /\ ins_code h c i (Bnz a t) = [] /\ ins_code h c i (Jr a) = []
Proof
  simp [ins_code_def]
QED

Theorem tr_ops_thm[local]:
  FST (tr_instr i (Li a imm)) = [NLi a imm] /\ FST (tr_instr i (Mov a b)) = [NMov a b] /\
  FST (tr_instr i (Ext f a b)) = [NExt f a b] /\ FST (tr_instr i (Alu g a b d)) = [NAlu g a b d] /\
  FST (tr_instr i (Sel a b d e)) = [NSel a b d e] /\
  FST (tr_instr i (Divu a b d)) = [NZero d i; NDivu a b d] /\ FST (tr_instr i (Divs a b d)) = [NZero d i; NDivs a b d] /\
  FST (tr_instr i (Remu a b d)) = [NZero d i; NRemu a b d] /\ FST (tr_instr i (Rems a b d)) = [NZero d i; NRems a b d] /\
  FST (tr_instr i (Load wd a b imm)) = [NCheck b imm (width_bytes wd) i; NLoad wd a b imm] /\
  FST (tr_instr i (Store wd a b imm)) = [NCheck b imm (width_bytes wd) i; NStore wd a b imm] /\
  FST (tr_instr i (Jal a t)) = [NSetReg a (n2w (i + 1))] /\
  FST (tr_instr i (Jmp t)) = [] /\ FST (tr_instr i (Bnz a t)) = [] /\ FST (tr_instr i (Jr a)) = []
Proof
  simp [tr_instr_def]
QED

Theorem small_lens[local]:
  LENGTH (mov_code a b) = 1 /\ LENGTH (sel_code a b d e) = 2 /\ LENGTH (zero_code d o1 ++ div_code u a b d) = 2 /\ LENGTH (zero_code d o1 ++ rem_code u a b d) = 3 /\
  LENGTH [x] = 1 /\ h + 0 = h /\ LENGTH [] = 0n
Proof
  simp [mov_code_def, sel_code_def, zero_code_def, div_code_def, rem_code_def]
QED

val into = rewrite_tac [ins_code_thm, tr_ops_thm, small_lens, listTheory.LENGTH, arithmeticTheory.ADD_CLAUSES] >> strip_tac;
val ops_tac = simp_tac (srw_ss()) (div_val_def :: rem_val_def :: ops_ss);

(* Every instruction the backend translates, less its charge and its exit. *)
Theorem ins_correct:
  ok_ins n i ins /\ a64_rel cx p s ms /\ ms.PC = at base h /\ code_at ms.MEM ms.PC (ins_code h c i ins) /\
  h + LENGTH (ins_code h c i ins) <= c /\ c < h + 2 ** 18 /\ c < 2 ** 25 /\ low_base base ==>
  ins_post fo host cx p s w (FST (tr_instr i ins)) base (h + LENGTH (ins_code h c i ins)) c ms
Proof
  strip_tac >> qpat_x_assum `ok_ins _ _ _` mp_tac >> Cases_on `ins` >> simp_tac (srw_ss()) [ok_ins_def] >> rpt strip_tac
  >~ [`Li a imm`] >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule liv_post >> asm_rewrite_tac [] >> ops_tac)
  >~ [`Mov a b`] >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule mov_post >> asm_rewrite_tac [])
  >~ [`Ext f a b`] >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule ext_post >> asm_rewrite_tac [])
  >~ [`Alu f a b d`]
  >- (Cases_on `alu_code f a b d` >- fs [] >> rpt (pop_assum mp_tac) >> into >> rpt strip_tac >>
      qpat_x_assum `code_at _ _ _` mp_tac >> asm_rewrite_tac [optionTheory.THE_DEF] >> strip_tac >>
      irule alu_post >> asm_rewrite_tac [])
  >~ [`Sel a b d e`] >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule sel_post >> asm_rewrite_tac [])
  >~ [`Divu a b d`]
  >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> ex_tac div_post [`a`, `b`, `d`, `T`] >>
      asm_rewrite_tac [] >> `h < c` by decide_tac >> asm_rewrite_tac [] >> rpt strip_tac >> asm_simp_tac (srw_ss()) (div_val_def :: rem_val_def :: ops_ss))
  >~ [`Remu a b d`]
  >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> ex_tac rem_post [`a`, `b`, `d`, `T`] >>
      asm_rewrite_tac [] >> `h < c` by decide_tac >> asm_rewrite_tac [] >> rpt strip_tac >> asm_simp_tac (srw_ss()) (div_val_def :: rem_val_def :: ops_ss))
  >~ [`Divs a b d`]
  >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> ex_tac div_post [`a`, `b`, `d`, `F`] >>
      asm_rewrite_tac [] >> `h < c` by decide_tac >> asm_rewrite_tac [] >> rpt strip_tac >> asm_simp_tac (srw_ss()) (div_val_def :: rem_val_def :: ops_ss))
  >~ [`Rems a b d`]
  >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> ex_tac rem_post [`a`, `b`, `d`, `F`] >>
      asm_rewrite_tac [] >> `h < c` by decide_tac >> asm_rewrite_tac [] >> rpt strip_tac >> asm_simp_tac (srw_ss()) (div_val_def :: rem_val_def :: ops_ss))
  >~ [`Load wd a b imm`]
  >- (rpt (pop_assum mp_tac) >> rewrite_tac [ins_code_thm, tr_ops_thm] >> rpt strip_tac >> irule load_post >>
      asm_rewrite_tac [] >> qpat_x_assum `_ <= c` mp_tac >> simp_tac std_ss [listTheory.LENGTH_APPEND] >> decide_tac)
  >~ [`Store wd a b imm`]
  >- (rpt (pop_assum mp_tac) >> rewrite_tac [ins_code_thm, tr_ops_thm] >> rpt strip_tac >> irule store_post >>
      asm_rewrite_tac [] >> qpat_x_assum `_ <= c` mp_tac >> simp_tac std_ss [listTheory.LENGTH_APPEND] >> decide_tac)
  >~ [`Jal a t`] >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule liv_post >> asm_rewrite_tac [] >> ops_tac)
  >> rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule nil_post >> asm_rewrite_tac [arithmeticTheory.ADD_CLAUSES]
QED
