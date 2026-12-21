(* Backend MIPS64 (docs/design/translator-mips64.md): the code of one VM instruction, and what it does.

   A block is the fuel check, the instruction's own code, and a stub. An instruction the whitelist leaves out has only the stub:
   t9 := its pc, then a branch to the shared code at hs, which hands it to vm_step. *)
Theory m64Code
Ancestors
  machine ntl integer_word m64Step m64Ops m64Data m64Ins m64Block
Libs
  wordsLib intLib

(* ---- The whitelist, and the step it stands for ---- *)

Definition native_def:
  native f <=> MEM f [Add; Sub; And; Or; Xor; Ltu; Slt; Eq; Shl; Shr; Sra; Mul; Mulhu]
End

Definition nat_ok_def:
  nat_ok n (i : num) ins <=>
    case ins of
    | Li a imm => a < 16 /\ i + 1 < n
    | Mov a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Ext f a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Alu f a b c => native f /\ a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ i + 1 < n
    | Jmp t => t < n
    | Jal a t => a < 16 /\ t < n /\ i + 1 < 2 ** 31
    | _ => F
End

Definition nat_regs_def:
  nat_regs (i : num) ins (s : state) =
    case ins of
    | Jmp t => s.regs
    | Jal a t => set_reg s.regs a (n2w (i + 1))
    | _ => set_reg s.regs (dst ins) (body_val ins s)
End

Definition nat_pc_def:
  nat_pc (i : num) ins = case ins of Jmp t => t | Jal a t => t | _ => i + 1
End

Theorem nat_pc_lt:
  nat_ok n i ins ==> nat_pc i ins < n
Proof
  Cases_on `ins` >> simp [nat_ok_def, nat_pc_def]
QED

Theorem step_nat:
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\ nat_ok p.code_len s.pc ins /\ 0 < s.fuel ==>
  step fo host p s w = (s with <| regs := nat_regs s.pc ins s ; fuel := s.fuel - 1 ; pc := nat_pc s.pc ins |>, w)
Proof
  strip_tac >>
  `step_cost p s.pc = 1` by simp [step_cost_def, cost_def, opcode_cost_def] >>
  `~(s.fuel < 1)` by decide_tac >>
  Cases_on `ins` >> fs [nat_ok_def] >>
  simp [step_def, exec_def, goto_def, LET_THM, nat_regs_def, nat_pc_def, body_val_def, dst_def,
        machineTheory.state_component_equality]
QED

(* The body of a whitelisted instruction that is not a jump: there, it never touches register 0, and it is short. *)
Theorem nat_body:
  nat_ok n i ins /\ (!t. ins <> Jmp t) /\ (!a t. ins <> Jal a t) ==>
  ?c. body ins = SOME c /\ rok ins /\ EVERY nz c /\ LENGTH c <= 3 /\ !wd a b imm. ins <> Load wd a b imm
Proof
  Cases_on `ins` >> simp [nat_ok_def, body_def, rok_def] >> strip_tac >>
  imp_res_tac vreg_not >> TRY (Cases_on `a`) >> TRY (Cases_on `e`) >> fs [native_def] >>
  simp [li_code_def, mov_code_def, ext_code_def, alu_code_def, sel_code_def, nz_def]
QED

(* ---- The relations, past steps that keep the VM registers and a1 ---- *)

Theorem rel_frame:
  m64_regs s ms /\ m64_mem p s ms /\ ms'.MEM = ms.MEM /\ (!r. ~scratch r /\ r <> 6w ==> ms'.gpr r = ms.gpr r) ==>
  m64_regs s ms' /\ m64_mem p s ms'
Proof
  strip_tac >> `~scratch 5w` by simp [scratch_def] >>
  `ms'.gpr 5w = ms.gpr 5w` by (first_x_assum irule >> simp []) >>
  fs [m64_regs_def, m64_mem_def] >> rpt strip_tac >> imp_res_tac vreg_not >> metis_tac []
QED

Theorem mem_with:
  m64_mem p (s with <| regs := r ; fuel := f ; pc := c |>) ms = m64_mem p s ms /\
  m64_mem p (s with regs := r) ms = m64_mem p s ms
Proof
  simp [m64_mem_def]
QED

Theorem regs_with:
  m64_regs (s with <| regs := r ; fuel := f ; pc := c |>) ms = m64_regs (s with regs := r) ms /\
  m64_regs (s with regs := s.regs) ms = m64_regs s ms
Proof
  simp [m64_regs_def]
QED

(* A small number, through 32 bits and sign extension. *)
Theorem sx_small:
  i < 2 ** 31 ==> sw2sw (n2w i : word32) = n2w i : word64
Proof
  strip_tac >>
  `(n2w i : word32) = i2w (&i) /\ (n2w i : word64) = i2w (&i)` by simp [integer_wordTheory.i2w_pos] >>
  ntac 2 (pop_assum SUBST1_TAC) >> irule integer_wordTheory.sw2sw_i2w >> rpt (pop_assum mp_tac) >>
  simp_tac (srw_ss () ++ wordsLib.SIZES_ss) [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
    wordsTheory.INT_MIN_def, wordsTheory.INT_MAX_def, wordsTheory.UINT_MAX_def] >> intLib.ARITH_TAC
QED

Theorem rel_tock:
  (m64_regs s (tock ms pc) <=> m64_regs s ms) /\ (m64_mem p s (tock ms pc) <=> m64_mem p s ms)
Proof
  simp [m64_regs_def, m64_mem_def, tock_fields]
QED

(* ---- Straight-line code, then a branch ---- *)

Theorem xs_b:
  m64_ok ms /\ aligned 2 base /\ ms.PC = at base h /\ code_at ms.MEM ms.PC (c ++ [b_to (h + LENGTH c) t; nop]) /\
  EVERY nz c /\ xs c ms = SOME ms1 /\ h + LENGTH c + 2 < 16384 /\ t < 16384 ==>
  reach ms (tock ms1 (at base t)) /\ m64_ok (tock ms1 (at base t)) /\ (tock ms1 (at base t)).MEM = ms.MEM /\
  (tock ms1 (at base t)).gpr = ms1.gpr /\ (tock ms1 (at base t)).PC = at base t
Proof
  strip_tac >> qpat_x_assum `code_at _ _ (_ ++ _)` (strip_assume_tac o REWRITE_RULE [code_at_append]) >>
  drule_all reach_xs >> strip_tac >>
  `ms1.PC = at base (h + LENGTH c)` by fs [at_add] >>
  `code_at ms1.MEM ms1.PC [b_to (h + LENGTH c) t; nop]` by metis_tac [] >>
  mp_tac (Q.INST [`s` |-> `ms1`, `h` |-> `h + LENGTH (c : instruction list)`] b_to_reach) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >> strip_tac >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp [tock_fields] >> NO_TAC) >> metis_tac [reach_trans]
QED

(* ---- The stub ---- *)

Definition stub_def:
  stub (hs : num) (h : num) (i : num) = li_code 25w (n2w i) ++ [b_to (h + 2) hs; nop]
End

Theorem stub_len:
  LENGTH (stub hs h i) = 4
Proof
  simp [stub_def, li_code_def]
QED

Theorem stub_reach:
  m64_ok ms /\ aligned 2 base /\ ms.PC = at base h /\ code_at ms.MEM ms.PC (stub hs h i) /\ h + 4 < 16384 /\ hs < 16384 /\
  i < 2 ** 31 ==>
  ?ms'. reach ms ms' /\ m64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = at base hs /\ ms'.gpr 25w = n2w i /\
        !r. ~scratch r ==> ms'.gpr r = ms.gpr r
Proof
  rewrite_tac [stub_def] >> strip_tac >>
  `gives (li_code 25w (n2w i)) ms 25w (sw2sw (n2w i : word32))` by MATCH_ACCEPT_TAC li_correct >>
  fs [gives_def] >>
  `EVERY nz (li_code 25w (n2w i)) /\ LENGTH (li_code 25w (n2w i)) = 2` by simp [li_code_def, nz_def] >>
  mp_tac (Q.INST [`c` |-> `li_code 25w (n2w i)`, `ms1` |-> `s'`, `t` |-> `hs`] xs_b) >>
  impl_tac >- (rfs [] >> decide_tac) >> strip_tac >>
  qexists_tac `tock s' (at base hs)` >> rfs [sx_small, scratch_def] >> rpt strip_tac >>
  first_x_assum irule >> fs [scratch_def]
QED

(* ---- The code of an instruction ---- *)

Definition ins_code_def:
  ins_code loc (h : num) (i : num) ins =
    case ins of
    | Jmp t => [b_to h (loc t); nop]
    | Jal a t => li_code (vreg a) (n2w (i + 1)) ++ [b_to (h + 2) (loc t); nop]
    | _ => case body ins of SOME c => c ++ [b_to (h + LENGTH c) (loc (i + 1)); nop] | NONE => []
End

Theorem ins_len:
  LENGTH (ins_code loc h i ins) = LENGTH (ins_code loc' h' i' ins)
Proof
  Cases_on `ins` >> simp [ins_code_def, li_code_def] >> BasicProvers.EVERY_CASE_TAC >> simp []
QED

Theorem ins_len_small:
  nat_ok n i ins ==> LENGTH (ins_code loc h i ins) <= 5
Proof
  strip_tac >> Cases_on `?t. ins = Jmp t` >- (fs [] >> simp [ins_code_def]) >>
  Cases_on `?a t. ins = Jal a t` >- (fs [] >> simp [ins_code_def, li_code_def]) >>
  fs [] >> drule nat_body >> simp [] >> strip_tac >>
  `ins_code loc h i ins = c ++ [b_to (h + LENGTH c) (loc (i + 1)); nop]` by (Cases_on `ins` >> fs [ins_code_def]) >>
  simp []
QED

Theorem ins_len_big:
  nat_ok n i ins ==> 2 <= LENGTH (ins_code loc h i ins)
Proof
  strip_tac >> Cases_on `?t. ins = Jmp t` >- (fs [] >> simp [ins_code_def]) >>
  Cases_on `?a t. ins = Jal a t` >- (fs [] >> simp [ins_code_def, li_code_def]) >>
  fs [] >> drule nat_body >> simp [] >> strip_tac >>
  `ins_code loc h i ins = c ++ [b_to (h + LENGTH c) (loc (i + 1)); nop]` by (Cases_on `ins` >> fs [ins_code_def]) >>
  simp []
QED

Theorem ins_reach:
  nat_ok p.code_len s.pc ins /\ m64_ok ms /\ aligned 2 base /\ ms.PC = at base h /\
  code_at ms.MEM ms.PC (ins_code loc h s.pc ins) /\ h + 5 < 16384 /\ (!j. j < p.code_len ==> loc j < 16384) /\
  m64_regs s ms /\ m64_mem p s ms ==>
  ?ms'. reach ms ms' /\ m64_ok ms' /\ ms'.MEM = ms.MEM /\ ms'.PC = at base (loc (nat_pc s.pc ins)) /\
        m64_regs (s with regs := nat_regs s.pc ins s) ms' /\ m64_mem p s ms' /\
        !r. ~scratch r /\ (!j. j < 16 ==> r <> vreg j) ==> ms'.gpr r = ms.gpr r
Proof
  strip_tac >> drule nat_pc_lt >> strip_tac >> `loc (nat_pc s.pc ins) < 16384` by metis_tac [] >>
  Cases_on `?t. ins = Jmp t` >- (
    gvs [ins_code_def, nat_pc_def, nat_regs_def, regs_with] >>
    mp_tac (Q.INST [`s` |-> `ms`, `t` |-> `loc t`] b_to_reach) >> impl_tac >- (fs [] >> decide_tac) >> strip_tac >>
    qexists_tac `tock ms (at base (loc t))` >>
    fs [tock_fields, rel_tock]) >>
  Cases_on `?a t. ins = Jal a t` >- (
    gvs [ins_code_def, nat_pc_def, nat_regs_def, nat_ok_def] >>
    `gives (li_code (vreg a) (n2w (s.pc + 1))) ms (vreg a) (n2w (s.pc + 1))`
      by (`!d v. gives (li_code d v) ms d (sw2sw v)` by simp [li_correct] >>
          first_x_assum (qspecl_then [`vreg a`, `n2w (s.pc + 1)`] mp_tac) >> fs [sx_small]) >>
    mp_tac (Q.INST [`is` |-> `li_code (vreg a) (n2w (s.pc + 1))`, `v` |-> `n2w (s.pc + 1)`] gives_rel) >>
    impl_tac >- fs [] >> strip_tac >>
    `EVERY nz (li_code (vreg a) (n2w (s.pc + 1))) /\ LENGTH (li_code (vreg a) (n2w (s.pc + 1))) = 2`
      by (imp_res_tac vreg_not >> simp [li_code_def, nz_def]) >>
    mp_tac (Q.INST [`c` |-> `li_code (vreg a) (n2w (s.pc + 1))`, `ms1` |-> `ms'`, `t` |-> `loc t`] xs_b) >>
    impl_tac >- (rfs [] >> decide_tac) >> strip_tac >>
    qexists_tac `tock ms' (at base (loc t))` >> fs [tock_fields, rel_tock]) >>
  fs [] >> drule nat_body >> simp [] >> strip_tac >>
  `ins_code loc h s.pc ins = c ++ [b_to (h + LENGTH c) (loc (s.pc + 1)); nop] /\ nat_pc s.pc ins = s.pc + 1 /\
   nat_regs s.pc ins s = set_reg s.regs (dst ins) (body_val ins s)`
    by (Cases_on `ins` >> fs [ins_code_def, nat_pc_def, nat_regs_def]) >>
  fs [] >>
  mp_tac (Q.INST [`is` |-> `c`] body_correct) >> impl_tac >- fs [] >> strip_tac >>
  mp_tac (Q.INST [`ms1` |-> `ms'`, `t` |-> `loc (s.pc + 1)`] xs_b) >>
  impl_tac >- (rfs [] >> decide_tac) >> strip_tac >>
  qexists_tac `tock ms' (at base (loc (s.pc + 1)))` >> fs [tock_fields, rel_tock]
QED

(* The stub, with the relations: everything the hand-over needs. *)
Theorem stub_hand:
  m64_ok ms /\ m64_regs s ms /\ m64_mem p s ms /\ ms.gpr 6w = n2w s.fuel /\ aligned 2 base /\ ms.PC = at base h /\
  code_at ms.MEM ms.PC (stub hs h s.pc) /\ h + 4 < 16384 /\ hs < 16384 /\ s.pc < 2 ** 31 ==>
  ?ms'. reach ms ms' /\ m64_ok ms' /\ ms'.MEM = ms.MEM /\ (!r. ~scratch r ==> ms'.gpr r = ms.gpr r) /\
        ms'.PC = at base hs /\ ms'.gpr 25w = n2w s.pc /\ ms'.gpr 6w = n2w s.fuel /\ m64_regs s ms' /\ m64_mem p s ms'
Proof
  strip_tac >> mp_tac (Q.INST [`i` |-> `s.pc`] stub_reach) >> impl_tac >- fs [] >> strip_tac >>
  qexists_tac `ms'` >> `~scratch 6w` by simp [scratch_def] >>
  `m64_regs s ms' /\ m64_mem p s ms'` by (irule rel_frame >> qexists_tac `ms` >> fs []) >>
  fs []
QED

(* After the fuel check, when fuel is left: the instruction's code, and the step it stands for. *)
Theorem block_go:
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\ nat_ok p.code_len s.pc ins /\ 0 < s.fuel /\
  m64_ok s1 /\ m64_regs s s1 /\ m64_mem p s s1 /\ s1.gpr 6w = n2w (s.fuel - 1) /\ aligned 2 base /\
  s1.PC = at base (h + 4) /\ code_at s1.MEM s1.PC (ins_code loc (h + 4) s.pc ins) /\ h + 9 < 16384 /\
  (!j. j < p.code_len ==> loc j < 16384) ==>
  ?ms'. reach s1 ms' /\ m64_ok ms' /\ ms'.MEM = s1.MEM /\
        (!r. ~scratch r /\ (!j. j < 16 ==> r <> vreg j) ==> ms'.gpr r = s1.gpr r) /\
        SND (step fo host p s w) = w /\ (FST (step fo host p s w)).stat = Running /\
        (FST (step fo host p s w)).mem = s.mem /\ (FST (step fo host p s w)).pc < p.code_len /\
        (FST (step fo host p s w)).fuel = s.fuel - 1 /\ m64_regs (FST (step fo host p s w)) ms' /\
        m64_mem p (FST (step fo host p s w)) ms' /\ ms'.gpr 6w = n2w (s.fuel - 1) /\
        ms'.PC = at base (loc (FST (step fo host p s w)).pc)
Proof
  strip_tac >>
  mp_tac (Q.INST [`ms` |-> `s1`, `h` |-> `h + 4`] ins_reach) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> decide_tac) >> strip_tac >>
  `step fo host p s w = (s with <| regs := nat_regs s.pc ins s ; fuel := s.fuel - 1 ; pc := nat_pc s.pc ins |>, w)`
    by (irule step_nat >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `nat_pc s.pc ins < p.code_len` by (irule nat_pc_lt >> first_assum ACCEPT_TAC) >>
  `~scratch 6w /\ !j. j < 16 ==> 6w <> vreg j` by (simp [scratch_def] >> rpt strip_tac >> imp_res_tac vreg_not >> fs []) >>
  `ms'.gpr 6w = s1.gpr 6w` by (qpat_assum `!r. ~scratch r /\ _ ==> _` (qspec_then `6w` mp_tac) >>
                               impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp []) >>
  qexists_tac `ms'` >> asm_rewrite_tac [] >> simp [regs_with, mem_with] >>
  rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, asm_rewrite_tac [] >> NO_TAC]
QED

(* ---- The block ---- *)

Theorem n2w_split:
  at base h + n2w (4 * (x + y)) = at base h + n2w (4 * x) + n2w (4 * y)
Proof
  simp [arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem code3:
  code_at m (at base h) (a ++ b ++ c) <=>
  code_at m (at base h) a /\ code_at m (at base (h + LENGTH a)) b /\ code_at m (at base (h + LENGTH a + LENGTH b)) c
Proof
  rewrite_tac [code_at_append, listTheory.LENGTH_APPEND, at_add, n2w_split, GSYM CONJ_ASSOC]
QED

Definition block_def:
  block loc hs p h i =
    case fetch p i of
    | SOME ins =>
        if nat_ok p.code_len i ins then
          let c = ins_code loc (h + 4) i ins in fuel_code h (h + 4 + LENGTH c) ++ c ++ stub hs (h + 4 + LENGTH c) i
        else stub hs h i
    | NONE => stub hs h i
End

Theorem fuel_small:
  x < dimword (:64) ==> ((n2w x : word64) = 0w <=> x = 0)
Proof
  rw [wordsTheory.n2w_11]
QED

Theorem block_correct:
  s.stat = Running /\ s.pc < p.code_len /\ s.pc < 2 ** 31 /\ m64_ok ms /\ m64_regs s ms /\ m64_mem p s ms /\
  s.fuel < dimword (:64) /\ ms.gpr 6w = n2w s.fuel /\ aligned 2 base /\ ms.PC = at base h /\
  code_at ms.MEM ms.PC (block loc hs p h s.pc) /\ h + LENGTH (block loc hs p h s.pc) < 16384 /\ hs < 16384 /\
  (!j. j < p.code_len ==> loc j < 16384) ==>
  ?ms'. reach ms ms' /\ m64_ok ms' /\ ms'.MEM = ms.MEM /\
        (!r. ~scratch r /\ r <> 6w /\ (!j. j < 16 ==> r <> vreg j) ==> ms'.gpr r = ms.gpr r) /\
        ((ms'.PC = at base hs /\ ms'.gpr 25w = n2w s.pc /\ ms'.gpr 6w = n2w s.fuel /\ m64_regs s ms' /\ m64_mem p s ms') \/
         (SND (step fo host p s w) = w /\ (FST (step fo host p s w)).stat = Running /\
          (FST (step fo host p s w)).mem = s.mem /\ (FST (step fo host p s w)).pc < p.code_len /\
          (FST (step fo host p s w)).fuel = s.fuel - 1 /\ m64_regs (FST (step fo host p s w)) ms' /\
          m64_mem p (FST (step fo host p s w)) ms' /\ ms'.gpr 6w = n2w (s.fuel - 1) /\
          ms'.PC = at base (loc (FST (step fo host p s w)).pc)))
Proof
  strip_tac >> `~scratch 6w /\ !j. j < 16 ==> vreg j <> 6w` by (simp [scratch_def] >> metis_tac [vreg_not]) >>
  Cases_on `?ins. fetch p s.pc = SOME ins /\ nat_ok p.code_len s.pc ins` >| [
    fs [] >>
    qabbrev_tac `c = ins_code loc (h + 4) s.pc ins` >> qabbrev_tac `sp = h + 4 + LENGTH c` >>
    `block loc hs p h s.pc = fuel_code h sp ++ c ++ stub hs sp s.pc` by simp [block_def, Abbr `c`, Abbr `sp`] >>
    `LENGTH c <= 5 /\ 2 <= LENGTH c` by (simp [Abbr `c`] >> metis_tac [ins_len_small, ins_len_big]) >>
    `sp + 4 < 16384` by (qpat_x_assum `h + LENGTH (block _ _ _ _ _) < _` mp_tac >>
      asm_rewrite_tac [listTheory.LENGTH_APPEND, fuel_len, stub_len] >> simp [Abbr `sp`]) >>
    `code_at ms.MEM ms.PC (fuel_code h sp) /\ code_at ms.MEM (at base (h + 4)) c /\ code_at ms.MEM (at base sp) (stub hs sp s.pc)`
      by (qpat_x_assum `code_at _ _ (block _ _ _ _ _)` mp_tac >> asm_rewrite_tac [code3, fuel_len] >>
          simp [Abbr `sp`]) >>
    `h + 4 < 16384 /\ sp < 16384` by simp [Abbr `sp`] >>
    mp_tac (Q.INST [`s` |-> `ms`] fuel_reach) >> impl_tac >- fs [] >> strip_tac >>
    rename1 `reach ms s1` >>
    `m64_regs s s1 /\ m64_mem p s s1` by (irule rel_frame >> qexists_tac `ms` >> fs []) >>
    Cases_on `s.fuel = 0` >| [
      `ms.gpr 6w = 0w` by fs [] >>
      `s1.PC = at base sp /\ s1.gpr 6w = n2w s.fuel` by (qpat_x_assum `if _ then _ else _` mp_tac >> fs []) >>
      `code_at s1.MEM s1.PC (stub hs sp s.pc)` by fs [] >>
      mp_tac (Q.INST [`ms` |-> `s1`, `h` |-> `sp`] stub_hand) >> impl_tac >- fs [] >> strip_tac >>
      qexists_tac `ms'` >> rpt conj_tac >> TRY (disj1_tac >> fs [] >> NO_TAC) >>
      FIRST [first_assum ACCEPT_TAC, metis_tac [reach_trans], fs [] >> NO_TAC,
             rpt strip_tac >> `ms'.gpr r = s1.gpr r /\ s1.gpr r = ms.gpr r` by fs [] >> fs []],
      `ms.gpr 6w <> 0w` by (fs [] >> metis_tac [fuel_small]) >>
      `n2w s.fuel - 1w = n2w (s.fuel - 1) : word64` by simp [wordsTheory.n2w_sub] >>
      `s1.PC = at base (h + 4) /\ s1.gpr 6w = n2w (s.fuel - 1)` by (qpat_x_assum `if _ then _ else _` mp_tac >> fs []) >>
      `code_at s1.MEM s1.PC (ins_code loc (h + 4) s.pc ins)` by fs [Abbr `c`] >>
      `h + 9 < 16384` by fs [Abbr `sp`] >>
      `0 < s.fuel` by decide_tac >>
      mp_tac (Q.INST [`h` |-> `h`] block_go) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
      `reach ms ms'` by (irule reach_trans >> qexists_tac `s1` >> conj_tac >> first_assum ACCEPT_TAC) >>
      `!r. ~scratch r /\ r <> 6w /\ (!j. j < 16 ==> r <> vreg j) ==> ms'.gpr r = ms.gpr r`
        by (rpt strip_tac >>
            qpat_x_assum `!r. ~scratch r /\ (!j. j < 16 ==> r <> vreg j) ==> _` (qspec_then `r` mp_tac) >>
            qpat_x_assum `!r. r <> 6w /\ ~scratch r ==> _` (qspec_then `r` mp_tac) >>
            impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >>
            impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> simp []) >>
      qexists_tac `ms'` >> rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC, asm_rewrite_tac [] >> NO_TAC,
             disj2_tac >> rpt conj_tac >> first_assum ACCEPT_TAC]],
    `block loc hs p h s.pc = stub hs h s.pc` by (Cases_on `fetch p s.pc` >> fs [block_def]) >>
    `code_at ms.MEM ms.PC (stub hs h s.pc) /\ h + 4 < 16384` by fs [stub_len] >>
    mp_tac (Q.INST [`hs` |-> `hs`] stub_hand) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
    qexists_tac `ms'` >> rpt conj_tac >>
    FIRST [first_assum ACCEPT_TAC, disj1_tac >> rpt conj_tac >> first_assum ACCEPT_TAC,
           rpt strip_tac >> qpat_x_assum `!r. ~scratch r ==> _` irule >> first_assum ACCEPT_TAC]]
QED
