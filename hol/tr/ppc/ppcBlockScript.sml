(* Backend P, NTL to 32-bit PowerPC (docs/design/translator-ppc.md): a block of code for each pc, and what it does.

   The VM's registers stay in their block in memory, the one the control block points to, each a big-endian 64-bit word: its high
   word at r + 8j, its low word at r + 8j + 4. A block loads the registers its instruction reads, computes in scratch registers with
   the code of ppcOps, and stores the one it writes. The fuel lives in r27 (high word) and r28 (low word).

   A block runs one instruction. It first checks the fuel; then, for jr, that the target is a pc of the code. If either fails it
   hands the instruction over, untouched, to vm_step, through a stub of its own after it: the stub puts the pc in r4 and branches to
   the shared code. An instruction the blocks do not do natively (loads and stores of the VM's memory, multiplication, division,
   floats, host calls, halt and traps), or whose target is outside the code, has a block that is only the stub. *)
Theory ppcBlock
Ancestors
  machine ppcOps ppcSl ppcStep ppcEnc
Libs
  wordsLib blastLib

(* ---- Registers ---- *)

(* the control block *)
Definition rk_def:
  rk = 31w : word5
End
(* the VM's register block *)
Definition rr_def:
  rr = 30w : word5
End
(* vm_step *)
Definition rfn_def:
  rfn = 29w : word5
End
(* the table of blocks *)
Definition rtab_def:
  rtab = 26w : word5
End
(* fuel, high word *)
Definition rfh_def:
  rfh = 27w : word5
End
(* fuel, low word *)
Definition rfl_def:
  rfl = 28w : word5
End

(* Scratch: b in 14, 15; c in 16, 17; a in 18, 19; t0 to t4 in 20 to 24. *)
Definition sbh_def:
  sbh = 14w : word5
End
Definition sbl_def:
  sbl = 15w : word5
End
val sb_def = CONJ sbh_def sbl_def;
Definition sch_def:
  sch = 16w : word5
End
Definition scl_def:
  scl = 17w : word5
End
val sc_def = CONJ sch_def scl_def;
Definition sah_def:
  sah = 18w : word5
End
Definition sal_def:
  sal = 19w : word5
End
val sa_def = CONJ sah_def sal_def;
Definition t0_def:
  t0 = 20w : word5
End
Definition t1_def:
  t1 = 21w : word5
End
Definition t2_def:
  t2 = 22w : word5
End
Definition t3_def:
  t3 = 23w : word5
End
Definition t4_def:
  t4 = 24w : word5
End
val st_def = CONJ t0_def (CONJ t1_def (CONJ t2_def (CONJ t3_def t4_def)));

(* ---- Positions and branches ----

   Positions count instructions from the function's start, at base. A branch from position h to position t. *)

Definition at_def:
  at (base : word32) (h : num) = base + n2w (4 * h)
End

(* The offset, as a name: the simplifier would otherwise rewrite the subtraction into a form at_b does not match. *)
Definition rel24_def:
  rel24 (h : num) (t : num) : word24 = n2w t - n2w h
End

Definition b_to_def:
  b_to (h : num) (t : num) = Pb (rel24 h t)
End

Definition bc_to_def:
  bc_to bo bi (h : num) (t : num) = Pbc bo bi (n2w (t - h))
End

(* lis and ori: any 32-bit value. *)
Definition li32_def:
  li32 d (v : word32) = [Paddis d 0w ((31 >< 16) v); Pori d d ((15 >< 0) v)]
End

(* ---- Register block access ---- *)

Definition ld_def:
  ld d (j : num) (half : num) = Plwz d (n2w (8 * j + 4 * half)) rr
End

Definition sd_def:
  sd s (j : num) (half : num) = Pstw s (n2w (8 * j + 4 * half)) rr
End

Definition ld2_def:
  ld2 h l j = [ld h j 0; ld l j 1]
End

Definition ld4_def:
  ld4 b c = ld2 sbh sbl b ++ ld2 sch scl c
End

Definition sd2_def:
  sd2 h l j = [sd h j 0; sd l j 1]
End

(* ---- What a block does with its instruction ---- *)

(* The alu operations done natively, and their code: from b in sbh, sbl and c in sch, scl to the result in sah, sal. *)
Definition native_def:
  native f <=> MEM f [Add; Sub; And; Or; Xor; Ltu; Slt; Eq; Shl; Shr; Sra]
End

Definition alu_mc_def:
  alu_mc f =
    case f of
    | Add => add_code sah sal sbh sbl sch scl t0 t1 t2
    | Sub => sub_code sah sal sbh sbl sch scl t0 t1 t2
    | And => logic_code Pand_ sah sal sbh sbl sch scl t0 t1
    | Or => logic_code Por sah sal sbh sbl sch scl t0 t1
    | Xor => logic_code Pxor sah sal sbh sbl sch scl t0 t1
    | Ltu => ltu_code sah sal sbh sbl sch scl t0 t1 t2 t3 t4
    | Slt => slt_code sah sal sbh sbl sch scl t0 t1 t2 t3 t4
    | Eq => eq_code sah sal sbh sbl sch scl t0 t1
    | Shl => shl_code sah sal sbh sbl sch scl t0 t1 t2
    | Shr => shr_code sah sal sbh sbl sch scl t0 t1 t2
    | Sra => sra_code sah sal sbh sbl sch scl t0 t1 t2 t3
    | _ => []
End

Definition ext_mc_def:
  ext_mc f =
    case f of
    | Sext8 => sext_code Pextsb sah sal sbl t0 t1
    | Sext16 => sext_code Pextsh sah sal sbl t0 t1
    | Sext32 => sext_code (\d s. mr d s) sah sal sbl t0 t1
    | Zext32 => zext32_code sah sal sbl t0
End

(* Sel: b in sbh, sbl, c in sch, scl, d in sah, sal, the result in sah, sal. *)
Definition sel_mc_def:
  sel_mc = sel_code sah sal sbh sbl sch scl t0 t1 t2
End

(* The straight-line part of an instruction done natively: load its operands from the block, compute, store the result. *)
Definition body_def:
  body ins =
    case ins of
    | Li a imm => SOME (li_code sah sal imm ++ sd2 sah sal a)
    | Mov a b => SOME (ld2 sbh sbl b ++ sd2 sbh sbl a)
    | Ext f a b => SOME (ld2 sbh sbl b ++ ext_mc f ++ sd2 sah sal a)
    | Alu f a b c => if native f then SOME (ld4 b c ++ alu_mc f ++ sd2 sah sal a) else NONE
    | Sel a b c d => SOME (ld4 b c ++ ld2 sah sal d ++ sel_mc ++ sd2 sah sal a)
    | _ => NONE
End

(* What it does to the VM's registers. *)
Definition body_regs_def:
  body_regs ins (rg : num -> word64) =
    case ins of
    | Li a imm => set_reg rg a (sw2sw imm)
    | Mov a b => set_reg rg a (rg b)
    | Ext f a b => set_reg rg a (ext_eval f (rg b))
    | Alu f a b c => set_reg rg a (alu_eval f (rg b) (rg c))
    | Sel a b c d => set_reg rg a (if rg b <> 0w then rg c else rg d)
    | _ => rg
End

(* The scratch registers a block may change. *)
Definition scratch_def:
  scratch = [sbh; sbl; sch; scl; sah; sal; t0; t1; t2; t3; t4]
End

(* ---- Runs ---- *)

Definition pnext_def:
  pnext s s' <=> PPC_NEXT s = SOME s'
End

Theorem nexts_rtc:
  !n s s'. nexts n s = SOME s' ==> RTC pnext s s'
Proof
  Induct >> rw [nexts_def] >> TRY (simp [relationTheory.RTC_REFL] >> NO_TAC) >>
  Cases_on `PPC_NEXT s` >> fs [] >> metis_tac [relationTheory.RTC_RULES, pnext_def]
QED

Theorem step_rtc:
  PPC_NEXT s = SOME s' ==> RTC pnext s s'
Proof
  rw [] >> irule relationTheory.RTC_SINGLE >> simp [pnext_def]
QED

Theorem rtc_trans:
  RTC pnext a b /\ RTC pnext b c ==> RTC pnext a c
Proof
  metis_tac [relationTheory.RTC_TRANSITIVE, relationTheory.transitive_def]
QED

(* ---- The fuel ----

   At h, with c the cost: when the fuel is below c, to sp, the stub, with nothing changed but the pc and CR0; else on, at h + 6, with
   c taken from the fuel. 64-bit: below c when the high word is 0 and the low word is below c. *)

Definition fuel_code_def:
  fuel_code (c : num) (h : num) (sp : num) =
    [Pcmplwi rfl (n2w c); Pbc 4w 0w 4w; Pcmpwi rfh 0w; bc_to 12w 2w (h + 3) sp; Paddi rfh rfh 0xFFFFw;
     Paddi rfl rfl (n2w (65536 - c))]
End

Definition fuel_of_def:
  fuel_of (g : ppc_reg -> word32) : word64 = g (PPC_IR rfh) @@ g (PPC_IR rfl)
End

(* ---- Reaching a state, the status bits aside ---- *)

Definition preach_def:
  preach s (g' : ppc_reg -> word32) (m' : word32 -> word8 option) <=> ?st'. RTC pnext s (g', st', m')
End

Theorem preach_refl:
  g = g' ==> preach (g, st, m) g' m
Proof
  rw [preach_def] >> qexists_tac `st` >> simp [relationTheory.RTC_REFL]
QED

Theorem preach_next:
  PPC_NEXT s = SOME s1 /\ preach s1 g' m' ==> preach s g' m'
Proof
  rw [preach_def] >> qexists_tac `st'` >> irule rtc_trans >> qexists_tac `s1` >> simp [step_rtc]
QED

Theorem preach_trans:
  preach s g1 m1 /\ (!st1. preach (g1, st1, m1) g' m') ==> preach s g' m'
Proof
  rw [preach_def] >> first_x_assum (qspec_then `st'` strip_assume_tac) >> qexists_tac `st''` >>
  irule rtc_trans >> metis_tac []
QED

Theorem preach_exec:
  !i. dec_ok i /\ al4 (g PPC_PC) /\ word_at m (g PPC_PC) (enc i) /\
      (?s1. ppc_exec_instr iiid_dummy i (g, st, m) = SOME ((), s1) /\ preach s1 g' m') ==>
      preach (g, st, m) g' m'
Proof
  rw [] >> irule preach_next >> qexists_tac `s1` >> simp [] >> metis_tac [step_exec4]
QED

Theorem preach_alu:
  !i. alu i = SOME (d, f) /\ dec_ok i /\ al4 (g PPC_PC) /\ word_at m (g PPC_PC) (enc i) /\
      (!st1. preach ((PPC_PC =+ g PPC_PC + 4w) ((PPC_IR d =+ f g) g), st1, m) g' m') ==>
      preach (g, st, m) g' m'
Proof
  rw [] >> drule_all (REWRITE_RULE [GSYM ppcSlTheory.al4_def] step_alu) >> disch_then (qspec_then `st` strip_assume_tac) >>
  irule preach_next >> metis_tac []
QED

Theorem preach_alu2:
  !i. IS_SOME (alu i) /\ dec_ok i /\ al4 (g PPC_PC) /\ word_at m (g PPC_PC) (enc i) /\
      (!st1. preach ((PPC_PC =+ g PPC_PC + 4w) ((PPC_IR (FST (THE (alu i))) =+ SND (THE (alu i)) g) g), st1, m) g' m') ==>
      preach (g, st, m) g' m'
Proof
  rw [optionTheory.IS_SOME_EXISTS] >> PairCases_on `x` >>
  MATCH_MP_TAC (Q.INST [`d` |-> `x0`, `f` |-> `x1`] (Q.SPEC `i` preach_alu)) >> qpat_x_assum `!st1. _` mp_tac >> simp []
QED

(* ---- Positions ---- *)

Theorem al4_at:
  al4 base ==> al4 (at base h)
Proof
  rw [al4_def, at_def] >> pop_assum mp_tac >>
  `!(x : word32) (y : word32). x && 3w = 0w ==> (x + 4w * y) && 3w = 0w` by BBLAST_TAC >>
  pop_assum (qspecl_then [`base`, `n2w h`] mp_tac) >> simp [wordsTheory.word_mul_n2w]
QED

Theorem at_add:
  at base (h + j) = at base h + n2w (4 * j)
Proof
  simp [at_def, arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem code_at_el:
  !is a j. code_at m a is /\ j < LENGTH is ==> word_at m (a + n2w (4 * j)) (enc (EL j is))
Proof
  Induct >> rw [code_at_def] >> Cases_on `j` >> fs [wordsTheory.WORD_ADD_0] >>
  first_x_assum drule_all >>
  simp [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem code_at_at:
  code_at m (at base h) is /\ j < LENGTH is ==> word_at m (at base (h + j)) (enc (EL j is))
Proof
  metis_tac [code_at_el, at_add]
QED

Theorem code_at_append:
  !xs a. code_at m a (xs ++ ys) <=> code_at m a xs /\ code_at m (a + n2w (4 * LENGTH xs)) ys
Proof
  Induct >> rw [code_at_def, wordsTheory.WORD_ADD_0] >>
  simp [arithmeticTheory.MULT_SUC, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >> metis_tac []
QED

(* b: 2^23 instructions either way, so anywhere in code under 32 MB. *)
Theorem at_b:
  h < 2 ** 23 /\ t < 2 ** 23 ==> at base h + sw2sw (rel24 h t) * 4w = at base t
Proof
  strip_tac >> rewrite_tac [rel24_def] >>
  `!(x : word32) (y : word32). x <+ 0x800000w /\ y <+ 0x800000w ==> sw2sw (w2w x - w2w y : word24) * 4w = 4w * x - 4w * y`
    by (rpt strip_tac >> FULL_BBLAST_TAC) >>
  pop_assum (qspecl_then [`n2w t`, `n2w h`] mp_tac) >> impl_tac >- fs [wordsTheory.WORD_LO] >>
  `w2w (n2w t : word32) = n2w t : word24 /\ w2w (n2w h : word32) = n2w h : word24`
    by (rewrite_tac [wordsTheory.w2w_def, wordsTheory.w2n_n2w] >>
        `t < dimword (:32) /\ h < dimword (:32)` by fs [] >> asm_simp_tac std_ss [arithmeticTheory.LESS_MOD]) >>
  asm_rewrite_tac [] >> disch_then SUBST1_TAC >> rewrite_tac [at_def, wordsTheory.word_mul_n2w] >>
  rewrite_tac [wordsTheory.word_sub_def] >>
  `!(a : word32) (b : word32) (c : word32). a + b + (c + -b) = a + c` by BBLAST_TAC >> asm_rewrite_tac []
QED

(* bc, forward only: under 2^13 instructions on. *)
Theorem at_bc:
  h <= t /\ t < h + 8192 ==> at base h + sw2sw (n2w (t - h) : 14 word) * 4w = at base t
Proof
  strip_tac >>
  `!x : word32. x <+ 0x2000w ==> sw2sw (w2w x : 14 word) * 4w = 4w * x` by (rpt strip_tac >> FULL_BBLAST_TAC) >>
  pop_assum (qspec_then `n2w (t - h)` mp_tac) >> impl_tac >- fs [wordsTheory.WORD_LO] >>
  `w2w (n2w (t - h) : word32) = n2w (t - h) : 14 word`
    by (rewrite_tac [wordsTheory.w2w_def, wordsTheory.w2n_n2w] >>
        `t - h < dimword (:32)` by fs [] >> asm_simp_tac std_ss [arithmeticTheory.LESS_MOD]) >>
  asm_rewrite_tac [] >> disch_then SUBST1_TAC >>
  `t = h + (t - h)` by simp [] >> pop_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp [at_add, wordsTheory.word_mul_n2w]
QED

(* ---- Small facts on the instructions ---- *)

Theorem bcond4:
  ppc_branch_condition 4w b <=> ~b
Proof
  Cases_on `b` >> EVAL_TAC
QED

Theorem bcond12:
  ppc_branch_condition 12w b <=> b
Proof
  Cases_on `b` >> EVAL_TAC
QED

Theorem bc_cmp0:
  ppc_exec_instr ii (Pbc bo 0w bd) (r, cmp_st lt gt eq st, m) =
  SOME ((), ((PPC_PC =+ if ppc_branch_condition bo lt then r PPC_PC + sw2sw bd * 4w else r PPC_PC + 4w) r, cmp_st lt gt eq st, m))
Proof
  irule exec_bc >> simp [cmp_st_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem bc_cmp2:
  ppc_exec_instr ii (Pbc bo 2w bd) (r, cmp_st lt gt eq st, m) =
  SOME ((), ((PPC_PC =+ if ppc_branch_condition bo eq then r PPC_PC + sw2sw bd * 4w else r PPC_PC + 4w) r, cmp_st lt gt eq st, m))
Proof
  irule exec_bc >> simp [cmp_st_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem sw_lits:
  (sw2sw (4w : 14 word) : word32 = 4w) /\ (sw2sw (2w : 14 word) : word32 = 2w) /\ (sw2sw (0w : word16) : word32 = 0w)
Proof
  EVAL_TAC
QED

Theorem w2w_small:
  c < 65536 ==> (w2w (n2w c : word16) : word32) = n2w c
Proof
  rw [wordsTheory.w2w_def, wordsTheory.w2n_n2w]
QED

Theorem addi_m1:
  x + sw2sw (0xFFFFw : word16) = x - 1w : word32
Proof
  BBLAST_TAC
QED

Theorem addi_c:
  c <= 32768 ==> x + sw2sw (n2w (65536 - c) : word16) = x - n2w c : word32
Proof
  strip_tac >>
  `(65536w : word32) - n2w c = n2w (65536 - c)` by simp [wordsTheory.n2w_sub] >>
  `(n2w (65536 - c) : word16) = w2w ((65536w : word32) - n2w c)` by (pop_assum SUBST1_TAC >> simp [wordsTheory.w2w_n2w]) >>
  pop_assum SUBST1_TAC >>
  `!y : word32. y <=+ 0x8000w ==> x + sw2sw (w2w (65536w - y) : word16) = x - y` by (rpt strip_tac >> FULL_BBLAST_TAC) >>
  pop_assum (qspec_then `n2w c` mp_tac) >> simp [wordsTheory.WORD_LS]
QED

Theorem fuel_lt:
  c < 2 ** 32 ==> (fuel_of g <+ n2w c <=> g (PPC_IR rfh) = 0w /\ g (PPC_IR rfl) <+ n2w c)
Proof
  rw [fuel_of_def] >>
  `!(h : word32) (l : word32) (x : word32). ((h @@ l) : word64) <+ w2w x <=> h = 0w /\ l <+ x` by BBLAST_TAC >>
  pop_assum (qspecl_then [`g (PPC_IR rfh)`, `g (PPC_IR rfl)`, `n2w c`] mp_tac) >>
  simp [wordsTheory.w2w_def, wordsTheory.w2n_n2w]
QED

(* The fuel, c taken from it: the low word less c, the high word less the borrow. *)
Definition fuel_upd_def:
  fuel_upd (c : num) (g : ppc_reg -> word32) =
    (PPC_IR rfl =+ g (PPC_IR rfl) - n2w c)
      ((PPC_IR rfh =+ if g (PPC_IR rfl) <+ n2w c then g (PPC_IR rfh) - 1w else g (PPC_IR rfh)) g)
End

Theorem fuel_of_upd:
  c < 2 ** 32 ==> fuel_of (fuel_upd c g) = fuel_of g - n2w c
Proof
  strip_tac >>
  `PPC_IR rfl <> PPC_IR rfh /\ PPC_IR rfh <> PPC_IR rfl` by EVAL_TAC >>
  `(n2w c : word64) = w2w (n2w c : word32)` by
    (rewrite_tac [wordsTheory.w2w_def, wordsTheory.w2n_n2w] >> `c < dimword (:32)` by fs [] >>
     asm_simp_tac std_ss [arithmeticTheory.LESS_MOD]) >>
  pop_assum SUBST1_TAC >>
  asm_rewrite_tac [fuel_of_def, fuel_upd_def, combinTheory.APPLY_UPDATE_THM] >>
  `!(h : word32) (l : word32) (x : word32). (((if l <+ x then h - 1w else h) @@ (l - x)) : word64) = ((h @@ l) : word64) - w2w x`
    by (rpt gen_tac >> Cases_on `l <+ x` >> asm_rewrite_tac [] >> pop_assum mp_tac >> BBLAST_TAC) >>
  asm_rewrite_tac []
QED

Theorem fuel_upd_other:
  r <> PPC_IR rfl /\ r <> PPC_IR rfh ==> fuel_upd c g r = g r
Proof
  rw [fuel_upd_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem al4_n2w4:
  al4 (n2w (4 * k))
Proof
  rw [al4_def, GSYM wordsTheory.word_mul_n2w] >> BBLAST_TAC
QED


Theorem al4_add:
  al4 x /\ al4 y ==> al4 (x + y)
Proof
  rw [al4_def] >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED


(* ---- The fuel check ---- *)

val wadd = [] : thm list;

Theorem fuel_run:
  code_at m (at base h) (fuel_code c h sp) /\ al4 base /\ g PPC_PC = at base h /\ c <= 32768 /\
  h + 3 <= sp /\ sp < h + 3 + 8192 ==>
  preach (g, st, m)
    (if fuel_of g <+ n2w c then (PPC_PC =+ at base sp) g else fuel_upd c ((PPC_PC =+ at base (h + 6)) g)) m
Proof
  strip_tac >>
  `!j. j < 6 ==> word_at m (at base h + n2w (4 * j)) (enc (EL j (fuel_code c h sp)))`
    by (rpt strip_tac >> irule code_at_el >> simp [fuel_code_def]) >>
  pop_assum (fn th => map_every (fn j => assume_tac (REWRITE_RULE [bc_to_def]
    (SIMP_RULE (srw_ss ()) [fuel_code_def, wordsTheory.WORD_ADD_0] (Q.SPEC j th)))) [`0`, `1`, `2`, `3`, `4`, `5`]) >>
  `!j. al4 (at base h + n2w (4 * j))` by (gen_tac >> irule al4_add >> simp [al4_n2w4, al4_at]) >>
  pop_assum (fn th => map_every (fn j => assume_tac (SIMP_RULE (srw_ss ()) [wordsTheory.WORD_ADD_0] (Q.SPEC j th)))
    [`0`, `1`, `2`, `3`, `4`, `5`]) >>
  `at base h + 12w + sw2sw (n2w (sp - (h + 3)) : 14 word) * 4w = at base sp`
    by (`at base h + 12w = at base (h + 3)` by simp [at_add] >> pop_assum SUBST1_TAC >> irule at_bc >> simp []) >>
  pop_assum (assume_tac o SIMP_RULE (srw_ss ()) []) >>
  `at base (h + 6) = at base h + 24w` by simp [at_add] >>
  `c < 65536 /\ c < 2 ** 32` by simp [] >>
  asm_simp_tac std_ss [fuel_lt] >>
  MATCH_MP_TAC (Q.SPEC `Pcmplwi rfl (n2w c)` preach_exec) >> simp [exec_cmplwi, dec_ok_thms, w2w_small] >>
  MATCH_MP_TAC (Q.SPEC `Pbc 4w 0w 4w` preach_exec) >>
  simp ([bc_cmp0, dec_ok_thms, bcond4, sw_lits, combinTheory.APPLY_UPDATE_THM] @ wadd) >>
  Cases_on `g (PPC_IR rfl) <+ n2w c` >> simp ([combinTheory.APPLY_UPDATE_THM] @ wadd)
  >- (
    MATCH_MP_TAC (Q.SPEC `Pcmpwi rfh 0w` preach_exec) >> simp ([exec_cmpwi, dec_ok_thms, sw_lits] @ wadd) >>
    MATCH_MP_TAC (Q.SPEC `Pbc 12w 2w (n2w (sp - (h + 3)))` preach_exec) >>
    simp ([bc_cmp2, dec_ok_thms, bcond12, combinTheory.APPLY_UPDATE_THM] @ wadd) >>
    Cases_on `g (PPC_IR rfh) = 0w` >> simp ([combinTheory.APPLY_UPDATE_THM] @ wadd)
    >- (irule preach_refl >> simp [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw []) >>
    MATCH_MP_TAC (Q.SPEC `Paddi rfh rfh 0xFFFFw` preach_alu2) >>
    simp ([alu_def, dec_ok_thms, combinTheory.APPLY_UPDATE_THM] @ wadd) >> rpt strip_tac >>
    MATCH_MP_TAC (Q.SPEC `Paddi rfl rfl (n2w (65536 - c))` preach_alu2) >>
    simp ([alu_def, dec_ok_thms, combinTheory.APPLY_UPDATE_THM] @ wadd) >> rpt strip_tac >>
    irule preach_refl >>
    fs [rfl_def, rfh_def] >> simp [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM, fuel_upd_def, rz_def, rfl_def, rfh_def, addi_m1, addi_c] >> rw []) >>
  MATCH_MP_TAC (Q.SPEC `Paddi rfl rfl (n2w (65536 - c))` preach_alu2) >>
  simp ([alu_def, dec_ok_thms, combinTheory.APPLY_UPDATE_THM] @ wadd) >> rpt strip_tac >>
  irule preach_refl >>
  fs [rfl_def, rfh_def] >> simp [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM, fuel_upd_def, rz_def, rfl_def, rfh_def, addi_c] >> rw []
QED

(* ---- The VM's registers in memory ----

   Register j: its high word at r + 8j, its low word at r + 8j + 4. The block's 128 bytes hold no code, and do not wrap. *)

Definition regs_in_def:
  regs_in m (r : word32) (rg : num -> word64) <=>
    !j. j < 16 ==> word_at m (r + n2w (8 * j)) ((63 >< 32) (rg j)) /\ word_at m (r + n2w (8 * j + 4)) ((31 >< 0) (rg j))
End

Definition rblock_ok_def:
  rblock_ok prot (r : word32) <=> al4 r /\ w2n r + 128 < dimword (:32) /\ !q. q < 128 ==> ~prot (r + n2w q)
End

Theorem sw16_small:
  n < 32768 ==> sw2sw (n2w n : word16) : word32 = n2w n
Proof
  strip_tac >> `!x : word32. x <+ 0x8000w ==> sw2sw (w2w x : word16) = x` by (rpt strip_tac >> FULL_BBLAST_TAC) >>
  pop_assum (qspec_then `n2w n` mp_tac) >> simp [wordsTheory.WORD_LO, wordsTheory.w2w_n2w]
QED

Theorem rblock_prot:
  rblock_ok prot r /\ q < 128 ==> ~prot (r + n2w q)
Proof
  rw [rblock_ok_def]
QED

Theorem ea_rr:
  g (PPC_IR rr) = r /\ n < 32768 ==> ea g rr (n2w n) = r + n2w n
Proof
  rw [ea_def, rz_def, rr_def, sw16_small]
QED

Theorem ld_hi:
  g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg /\ j < 16 ==>
  sl prot (ld d j 0) (g, m) = SOME ((PPC_IR d =+ (63 >< 32) (rg j)) g, m)
Proof
  strip_tac >> `ea g rr (n2w (8 * j)) = r + n2w (8 * j)` by (irule ea_rr >> simp []) >>
  `word_at m (r + n2w (8 * j)) ((63 >< 32) (rg j))` by fs [regs_in_def] >>
  drule word_at_get >> strip_tac >>
  `al4 (r + n2w (8 * j))` by (irule al4_add >> fs [rblock_ok_def] >> `8 * j = 4 * (2 * j)` by simp [] >> pop_assum SUBST1_TAC >> rewrite_tac [al4_n2w4]) >>
  asm_simp_tac (srw_ss ()) [ld_def, sl_def, LET_THM]
QED

Theorem ld_lo:
  g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg /\ j < 16 ==>
  sl prot (ld d j 1) (g, m) = SOME ((PPC_IR d =+ (31 >< 0) (rg j)) g, m)
Proof
  strip_tac >> `ea g rr (n2w (8 * j + 4)) = r + n2w (8 * j + 4)` by (irule ea_rr >> simp []) >>
  `word_at m (r + n2w (8 * j + 4)) ((31 >< 0) (rg j))` by fs [regs_in_def] >>
  drule word_at_get >> strip_tac >>
  `al4 (r + n2w (8 * j + 4))` by (irule al4_add >> fs [rblock_ok_def] >> `8 * j + 4 = 4 * (2 * j + 1)` by simp [] >> pop_assum SUBST1_TAC >> rewrite_tac [al4_n2w4]) >>
  asm_simp_tac (srw_ss ()) [ld_def, sl_def, LET_THM]
QED

Theorem plus123:
  (x + n2w q + 1w = x + n2w (q + 1)) /\ (x + n2w q + 2w = x + n2w (q + 2)) /\ (x + n2w q + 3w = x + n2w (q + 3) : word32)
Proof
  rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]
QED

Theorem al4_8j4h:
  al4 (n2w (8 * j + 4 * h))
Proof
  `8 * j + 4 * h = 4 * (2 * j + h)` by simp [] >> pop_assum SUBST1_TAC >> rewrite_tac [al4_n2w4]
QED

Theorem sd_sl:
  g (PPC_IR rr) = r /\ rblock_ok prot r /\ mapped m (r + n2w (8 * j + 4 * h)) /\ j < 16 /\ h < 2 ==>
  sl prot (sd s j h) (g, m) = SOME (g, put_word m (r + n2w (8 * j + 4 * h)) (g (PPC_IR s)))
Proof
  strip_tac >> `ea g rr (n2w (8 * j + 4 * h)) = r + n2w (8 * j + 4 * h)` by (irule ea_rr >> simp []) >>
  `al4 (r + n2w (8 * j + 4 * h))` by
    (MATCH_MP_TAC (Q.INST [`x` |-> `r`, `y` |-> `n2w (8 * j + 4 * h)`] al4_add) >> rewrite_tac [al4_8j4h] >>
     fs [rblock_ok_def]) >>
  `!k. k < 4 ==> ~prot (r + n2w (8 * j + 4 * h) + n2w k)` by
    (rpt gen_tac >> disch_tac >> rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
     irule rblock_prot >> simp []) >>
  pop_assum (fn th => map_every (fn k => assume_tac (SIMP_RULE (srw_ss ()) [wordsTheory.WORD_ADD_0] (Q.SPEC k th)))
    [`0`, `1`, `2`, `3`]) >>
  fs [sd_def, sl_def, LET_THM]
QED

Theorem mapped_put:
  mapped m y ==> mapped (put_word m x v) y
Proof
  rw [mapped_def, put_word_def, combinTheory.APPLY_UPDATE_THM] >> rw []
QED

Theorem regs_mapped:
  regs_in m r rg /\ j < 16 ==> mapped m (r + n2w (8 * j)) /\ mapped m (r + n2w (8 * j + 4))
Proof
  rw [regs_in_def] >> first_x_assum drule >> metis_tac [word_at_get]
QED

Theorem put_word_at:
  word_at (put_word m x v) x v
Proof
  `x + 3w <> x /\ x + 2w <> x /\ x + 1w <> x /\ x + 3w <> x + 1w /\ x + 2w <> x + 1w /\ x + 3w <> x + 2w` by BBLAST_TAC >>
  simp [word_at_def, put_word_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem word_at_put_other:
  word_at m y v /\ (!q q'. q < 4 /\ q' < 4 ==> y + n2w q <> x + n2w q') ==> word_at (put_word m x w) y v
Proof
  strip_tac >>
  `!q. q < 4 ==> put_word m x w (y + n2w q) = m (y + n2w q)` by
    (rpt strip_tac >>
     first_x_assum (fn th => map_every (fn k => assume_tac (SIMP_RULE (srw_ss ()) [wordsTheory.WORD_ADD_0] (Q.SPECL [`q`, k] th)))
       [`0`, `1`, `2`, `3`]) >> fs [] >> irule put_word_out >> simp []) >>
  pop_assum (fn th => map_every (fn q => assume_tac (SIMP_RULE (srw_ss ()) [wordsTheory.WORD_ADD_0] (Q.SPEC q th)))
    [`0`, `1`, `2`, `3`]) >>
  fs [word_at_def]
QED

Theorem reg_addr_ne:
  w2n r + 128 < dimword (:32) /\ a < 128 /\ b < 128 /\ a <> b ==> r + n2w a <> r + n2w b : word32
Proof
  rw [wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11] >> fs [] >> simp [arithmeticTheory.LESS_MOD]
QED

Theorem hl_parts:
  (63 >< 32) ((hi @@ lo) : word64) = hi : word32 /\ (31 >< 0) ((hi @@ lo) : word64) = lo : word32
Proof
  BBLAST_TAC
QED

val disj_tac =
  rpt gen_tac >> strip_tac >> rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
  irule reg_addr_ne >> fs [rblock_ok_def];

Theorem regs_put:
  regs_in m r rg /\ rblock_ok prot r /\ a < 16 ==>
  regs_in (put_word (put_word m (r + n2w (8 * a)) hi) (r + n2w (8 * a + 4)) lo) r (set_reg rg a (hi @@ lo))
Proof
  strip_tac >> simp_tac std_ss [regs_in_def] >> gen_tac >> strip_tac >>
  simp_tac std_ss [machineTheory.set_reg_def, combinTheory.APPLY_UPDATE_THM] >>
  Cases_on `a = j` >> asm_simp_tac std_ss [hl_parts]
  >- (conj_tac
      >- (irule word_at_put_other >> rpt conj_tac >> TRY (disj_tac >> NO_TAC) >> simp [put_word_at])
      >> simp [put_word_at]) >>
  `word_at m (r + n2w (8 * j)) ((63 >< 32) (rg j)) /\ word_at m (r + n2w (8 * j + 4)) ((31 >< 0) (rg j))` by fs [regs_in_def] >>
  conj_tac >> rpt (irule word_at_put_other >> rpt conj_tac >> TRY (disj_tac >> NO_TAC)) >> first_assum ACCEPT_TAC
QED

Theorem hl_join:
  ((63 >< 32) (v : word64) : word32) @@ ((31 >< 0) v : word32) = v
Proof
  BBLAST_TAC
QED

Theorem ld2_run:
  g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg /\ j < 16 /\ h <> rr ==>
  run_sl prot (ld2 h l j) (g, m) = SOME ((PPC_IR l =+ (31 >< 0) (rg j)) ((PPC_IR h =+ (63 >< 32) (rg j)) g), m)
Proof
  strip_tac >> drule_all ld_hi >> disch_then (qspec_then `h` assume_tac) >>
  `((PPC_IR h =+ (63 >< 32) (rg j)) g) (PPC_IR rr) = r` by simp [combinTheory.APPLY_UPDATE_THM] >>
  drule_all ld_lo >> disch_then (qspec_then `l` assume_tac) >> simp [ld2_def, run_sl_def]
QED

Theorem keeps_reg:
  keeps ds g g' /\ ~MEM w ds ==> g' (PPC_IR w) = g (PPC_IR w)
Proof
  rw [keeps_def] >> first_x_assum irule >> rw [] >> metis_tac []
QED

(* The tail of a body: its code, then the result stored in a. *)
Theorem body_tail:
  EVERY alu_ok mc /\ keeps scr G (run_alu mc G) /\ ~MEM rr scr /\ G (PPC_IR rr) = r /\ rblock_ok prot r /\
  mapped m (r + n2w (8 * a)) /\ mapped m (r + n2w (8 * a + 4)) /\ a < 16 ==>
  run_sl prot (mc ++ sd2 ah al a) (G, m) =
  SOME (run_alu mc G, put_word (put_word m (r + n2w (8 * a)) (run_alu mc G (PPC_IR ah))) (r + n2w (8 * a + 4))
                                (run_alu mc G (PPC_IR al)))
Proof
  strip_tac >> `run_alu mc G (PPC_IR rr) = r` by metis_tac [keeps_reg] >>
  mp_tac (Q.INST [`g` |-> `run_alu mc G : ppc_reg -> word32`, `j` |-> `a`, `h` |-> `0`, `s` |-> `ah : word5`] sd_sl) >>
  impl_tac >- simp [] >> strip_tac >>
  mp_tac (Q.INST [`g` |-> `run_alu mc G : ppc_reg -> word32`, `j` |-> `a`, `h` |-> `1`, `s` |-> `al : word5`,
                  `m` |-> `put_word m (r + n2w (8 * (a : num) + 4 * 0)) (run_alu mc G (PPC_IR ah))`] sd_sl) >>
  impl_tac >- simp [mapped_put] >> strip_tac >>
  fs [run_sl_append, run_sl_alus, sd2_def, run_sl_def]
QED

(* A register that a body's code computes in, and the registers it reads: all apart. *)
Theorem regs_apart:
  rr <> sbh /\ rr <> sch /\ rr <> sah /\ rr <> sbl /\ rr <> scl /\ rr <> sal /\
  sbh <> rr /\ sch <> rr /\ sah <> rr /\ sbl <> rr /\ scl <> rr /\ sal <> rr /\
  sbh <> sbl /\ sbh <> sch /\ sbh <> scl /\ sbl <> sch /\ sbl <> scl /\ sch <> scl /\
  sbl <> sbh /\ sch <> sbh /\ scl <> sbh /\ sch <> sbl /\ scl <> sbl /\ scl <> sch /\
  ~MEM rr scratch /\ ~MEM rfh scratch /\ ~MEM rfl scratch /\ ~MEM rk scratch /\ ~MEM rfn scratch /\ ~MEM rtab scratch /\
  MEM sbh scratch /\ MEM sbl scratch /\ MEM sch scratch /\ MEM scl scratch /\ MEM sah scratch /\ MEM sal scratch
Proof
  EVAL_TAC
QED

Theorem keeps_mono:
  keeps ds g g' /\ (!w. MEM w ds ==> MEM w ds') ==> keeps ds' g g'
Proof
  rw [keeps_def] >> first_x_assum irule >> metis_tac []
QED

Theorem keeps_trans:
  keeps ds g1 g2 /\ keeps ds g2 g3 ==> keeps ds g1 g3
Proof
  rw [keeps_def]
QED

Theorem keeps_upd:
  MEM w ds ==> keeps ds g ((PPC_IR w =+ v) g)
Proof
  rw [keeps_def, combinTheory.APPLY_UPDATE_THM] >> metis_tac []
QED

Theorem keeps_refl:
  keeps ds g g
Proof
  rw [keeps_def]
QED

(* The codes: they decode, compute what the machine does, and change only scratch registers. *)
Theorem alu_mc_ok:
  native f ==>
  EVERY alu_ok (alu_mc f) /\
  !G. pv (run_alu (alu_mc f) G) sah sal = alu_eval f (pv G sbh sbl) (pv G sch scl) /\ keeps scratch G (run_alu (alu_mc f) G)
Proof
  `fresh sah sal [sbh; sbl; sch; scl] [t0; t1; t2] /\ fresh sah sal [sbh; sbl; sch; scl] [t0; t1] /\
   fresh sah sal [sbh; sbl; sch; scl] [t0; t1; t2; t3] /\ fresh sah sal [sbh; sbl; sch; scl] [t0; t1; t2; t3; t4]`
    by EVAL_TAC >>
  rw [native_def] >> simp [alu_mc_def, codes_ok, machineTheory.alu_eval_def] >> rpt strip_tac >>
  FIRST (map (fn th => (drule (SIMP_RULE std_ss [LET_THM] th) ORELSE NO_TAC) >>
                       disch_then (qspec_then `G` strip_assume_tac) >> simp [] >>
                       irule keeps_mono >> first_assum (irule_at Any) >> rw [scratch_def] >> NO_TAC)
    [add_ok, sub_ok, and_ok, or_ok, xor_ok, ltu_ok, slt_ok, eq_ok, shl_ok, shr_ok, sra_ok])
QED

Theorem ext_mc_ok:
  EVERY alu_ok (ext_mc f) /\
  !G. pv (run_alu (ext_mc f) G) sah sal = ext_eval f (pv G sbh sbl) /\ keeps scratch G (run_alu (ext_mc f) G)
Proof
  `fresh sah sal [sbh; sbl] [t0; t1] /\ fresh sah sal [sbh; sbl] [t0]` by EVAL_TAC >>
  Cases_on `f` >> simp [ext_mc_def, codes_ok, machineTheory.ext_eval_def] >> gen_tac >>
  FIRST (map (fn th => (drule (SIMP_RULE std_ss [LET_THM] th) >>
                        disch_then (qspec_then `G` strip_assume_tac) >> simp [] >>
                        irule keeps_mono >> first_assum (irule_at Any) >> rw [scratch_def]) >> NO_TAC)
    [sext8_ok, sext16_ok, sext32_ok, zext32_ok])
QED

Theorem li_mc_ok:
  EVERY alu_ok (li_code sah sal k) /\
  !G. pv (run_alu (li_code sah sal k) G) sah sal = sw2sw k /\ keeps scratch G (run_alu (li_code sah sal k) G)
Proof
  `sah <> sal` by EVAL_TAC >> simp [codes_ok] >> gen_tac >>
  drule (SIMP_RULE std_ss [LET_THM] li_ok) >> disch_then (qspecl_then [`k`, `G`] strip_assume_tac) >> simp [] >>
  irule keeps_mono >> first_assum (irule_at Any) >> rw [scratch_def]
QED

Theorem sel_mc_ok:
  EVERY alu_ok sel_mc /\
  !G. pv (run_alu sel_mc G) sah sal = (if pv G sbh sbl <> 0w then pv G sch scl else pv G sah sal) /\
      keeps scratch G (run_alu sel_mc G)
Proof
  `fresh sah sal [sbh; sbl; sch; scl] [t0; t1; t2]` by EVAL_TAC >> `sah <> scl /\ scl <> sah` by EVAL_TAC >>
  simp [sel_mc_def, codes_ok] >> gen_tac >>
  qpat_x_assum `fresh _ _ _ _` (fn th =>
    mp_tac (Q.INST [`g` |-> `G : ppc_reg -> word32`]
              (SIMP_RULE std_ss [LET_THM] (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] sel_ok) th)))) >>
  asm_rewrite_tac [] >> strip_tac >> simp [] >>
  irule keeps_mono >> first_assum (irule_at Any) >> rw [scratch_def]
QED

Theorem put_out_block:
  (!q. q < 128 ==> x <> r + n2w q) /\ off + 3 < 128 ==> put_word m (r + n2w off) v x = m x
Proof
  strip_tac >> irule put_word_out >> simp [plus123] >> rpt conj_tac >>
  TRY (first_x_assum (qspec_then `off` mp_tac) >> simp [] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `off + 1` mp_tac) >> simp [] >> NO_TAC) >>
  TRY (first_x_assum (qspec_then `off + 2` mp_tac) >> simp [] >> NO_TAC) >>
  first_x_assum (qspec_then `off + 3` mp_tac) >> simp []
QED

(* A body: operands loaded into G, code computing v into ah, al, then v stored into register a. *)
Theorem body_run:
  run_sl prot lds (g, m) = SOME (G, m) /\ keeps scratch g G /\ EVERY alu_ok mc /\ keeps scratch G (run_alu mc G) /\
  pv (run_alu mc G) ah al = v /\ g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg /\ a < 16 ==>
  ?g' m'. run_sl prot (lds ++ (mc ++ sd2 ah al a)) (g, m) = SOME (g', m') /\ regs_in m' r (set_reg rg a v) /\
          keeps scratch g g' /\ !x. (!q. q < 128 ==> x <> r + n2w q) ==> m' x = m x
Proof
  strip_tac >> `G (PPC_IR rr) = r` by metis_tac [keeps_reg, regs_apart] >>
  `mapped m (r + n2w (8 * a)) /\ mapped m (r + n2w (8 * a + 4))` by metis_tac [regs_mapped] >>
  `~MEM rr scratch` by simp [regs_apart] >>
  mp_tac (Q.INST [`scr` |-> `scratch`] body_tail) >> impl_tac >- simp [] >> strip_tac >>
  qpat_x_assum `run_sl prot lds _ = _` (fn th => once_rewrite_tac [run_sl_append] >> rewrite_tac [th]) >>
  simp_tac std_ss [optionTheory.option_case_def] >> asm_rewrite_tac [] >> simp_tac (srw_ss ()) [] >> rpt conj_tac
  >- (qpat_x_assum `pv _ _ _ = v` (SUBST1_TAC o SYM o REWRITE_RULE [pv_def]) >> irule regs_put >> metis_tac [])
  >- metis_tac [keeps_trans]
  >> rpt strip_tac >> `8 * a + 4 + 3 < 128 /\ 8 * a + 3 < 128` by simp [] >> simp [put_out_block]
QED

Theorem keeps_upd2:
  MEM h ds /\ MEM l ds ==> keeps ds g ((PPC_IR l =+ x) ((PPC_IR h =+ y) g))
Proof
  metis_tac [keeps_trans, keeps_upd]
QED

Theorem keeps_upd4:
  MEM h ds /\ MEM l ds /\ MEM h' ds /\ MEM l' ds ==>
  keeps ds g ((PPC_IR l' =+ x') ((PPC_IR h' =+ y') ((PPC_IR l =+ x) ((PPC_IR h =+ y) g))))
Proof
  metis_tac [keeps_trans, keeps_upd]
QED

val upd_ss = [combinTheory.APPLY_UPDATE_THM, regs_apart, pv_def, hl_join, listTheory.APPEND_ASSOC];

Theorem li_body:
  a < 16 /\ g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg ==>
  ?g' m'. run_sl prot (li_code sah sal k ++ sd2 sah sal a) (g, m) = SOME (g', m') /\ regs_in m' r (set_reg rg a (sw2sw k)) /\
          keeps scratch g g' /\ !x. (!q. q < 128 ==> x <> r + n2w q) ==> m' x = m x
Proof
  strip_tac >>
  mp_tac (Q.INST [`lds` |-> `[]`, `G` |-> `g`, `mc` |-> `li_code sah sal k`, `ah` |-> `sah`, `al` |-> `sal`,
                  `v` |-> `sw2sw (k : word32) : word64`] body_run) >>
  simp [run_sl_def, keeps_refl, li_mc_ok]
QED

Theorem mov_body:
  a < 16 /\ b < 16 /\ g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg ==>
  ?g' m'. run_sl prot (ld2 sbh sbl b ++ sd2 sbh sbl a) (g, m) = SOME (g', m') /\ regs_in m' r (set_reg rg a (rg b)) /\
          keeps scratch g g' /\ !x. (!q. q < 128 ==> x <> r + n2w q) ==> m' x = m x
Proof
  strip_tac >>
  mp_tac (Q.INST [`lds` |-> `ld2 sbh sbl b`, `G` |-> `(PPC_IR sbl =+ (31 >< 0) (rg b)) ((PPC_IR sbh =+ (63 >< 32) (rg b)) g)`,
                  `mc` |-> `[]`, `ah` |-> `sbh`, `al` |-> `sbl`, `v` |-> `rg b`] body_run) >>
  simp ([ld2_run, keeps_refl, keeps_upd2, run_alu_def] @ upd_ss)
QED

Theorem ext_body:
  a < 16 /\ b < 16 /\ g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg ==>
  ?g' m'. run_sl prot (ld2 sbh sbl b ++ ext_mc f ++ sd2 sah sal a) (g, m) = SOME (g', m') /\
          regs_in m' r (set_reg rg a (ext_eval f (rg b))) /\
          keeps scratch g g' /\ !x. (!q. q < 128 ==> x <> r + n2w q) ==> m' x = m x
Proof
  strip_tac >>
  mp_tac (Q.INST [`lds` |-> `ld2 sbh sbl b`, `G` |-> `(PPC_IR sbl =+ (31 >< 0) (rg b)) ((PPC_IR sbh =+ (63 >< 32) (rg b)) g)`,
                  `mc` |-> `ext_mc f`, `ah` |-> `sah`, `al` |-> `sal`, `v` |-> `ext_eval f (rg b)`] body_run) >>
  simp ([ld2_run, keeps_upd2, ext_mc_ok] @ upd_ss)
QED

Theorem alu_body:
  native f /\ a < 16 /\ b < 16 /\ c < 16 /\ g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg ==>
  ?g' m'. run_sl prot (ld4 b c ++ alu_mc f ++ sd2 sah sal a) (g, m) = SOME (g', m') /\
          regs_in m' r (set_reg rg a (alu_eval f (rg b) (rg c))) /\
          keeps scratch g g' /\ !x. (!q. q < 128 ==> x <> r + n2w q) ==> m' x = m x
Proof
  strip_tac >> drule alu_mc_ok >> strip_tac >>
  mp_tac (Q.INST [`h` |-> `sbh`, `l` |-> `sbl`, `j` |-> `b`] ld2_run) >> impl_tac >- simp [regs_apart] >> strip_tac >>
  qabbrev_tac `G1 = (PPC_IR sbl =+ (31 >< 0) (rg b)) ((PPC_IR sbh =+ (63 >< 32) (rg b)) g)` >>
  `G1 (PPC_IR rr) = r` by simp ([Abbr `G1`] @ upd_ss) >>
  mp_tac (Q.INST [`h` |-> `sch`, `l` |-> `scl`, `j` |-> `c`, `g` |-> `G1 : ppc_reg -> word32`] ld2_run) >>
  impl_tac >- simp [regs_apart] >> strip_tac >>
  `run_sl prot (ld4 b c) (g, m) =
   SOME ((PPC_IR scl =+ (31 >< 0) (rg c)) ((PPC_IR sch =+ (63 >< 32) (rg c)) G1), m)`
    by simp [ld4_def, run_sl_append] >>
  mp_tac (Q.INST [`lds` |-> `ld4 b c`, `G` |-> `(PPC_IR scl =+ (31 >< 0) (rg c)) ((PPC_IR sch =+ (63 >< 32) (rg c)) G1)`,
                  `mc` |-> `alu_mc f`, `ah` |-> `sah`, `al` |-> `sal`, `v` |-> `alu_eval f (rg b) (rg c)`] body_run) >>
  simp [listTheory.APPEND_ASSOC] >> disch_then irule >> simp ([Abbr `G1`, keeps_upd4] @ upd_ss)
QED

Theorem sel_regs[local]:
  sah <> rr /\ sal <> rr /\ sah <> sbh /\ sah <> sbl /\ sah <> sch /\ sah <> scl /\ sal <> sbh /\ sal <> sbl /\ sal <> sch /\
  sal <> scl /\ sah <> sal /\ sbh <> sah /\ sbl <> sah /\ sch <> sah /\ scl <> sah /\ sbh <> sal /\ sbl <> sal /\ sch <> sal /\
  scl <> sal /\ sal <> sah /\ MEM sah scratch /\ MEM sal scratch
Proof
  EVAL_TAC
QED

Theorem keeps_upd6[local]:
  MEM h ds /\ MEM l ds /\ MEM h' ds /\ MEM l' ds /\ MEM h'' ds /\ MEM l'' ds ==>
  keeps ds g ((PPC_IR l'' =+ x'') ((PPC_IR h'' =+ y'') ((PPC_IR l' =+ x') ((PPC_IR h' =+ y') ((PPC_IR l =+ x) ((PPC_IR h =+ y) g))))))
Proof
  rw [keeps_def, combinTheory.APPLY_UPDATE_THM] >> metis_tac []
QED

Theorem sel_body:
  a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg ==>
  ?g' m'. run_sl prot (ld4 b c ++ ld2 sah sal d ++ sel_mc ++ sd2 sah sal a) (g, m) = SOME (g', m') /\
          regs_in m' r (set_reg rg a (if rg b <> 0w then rg c else rg d)) /\
          keeps scratch g g' /\ !x. (!q. q < 128 ==> x <> r + n2w q) ==> m' x = m x
Proof
  strip_tac >>
  mp_tac (Q.INST [`h` |-> `sbh`, `l` |-> `sbl`, `j` |-> `b`] ld2_run) >> impl_tac >- simp [regs_apart] >> strip_tac >>
  qabbrev_tac `G1 = (PPC_IR sbl =+ (31 >< 0) (rg b)) ((PPC_IR sbh =+ (63 >< 32) (rg b)) g)` >>
  `G1 (PPC_IR rr) = r` by simp ([Abbr `G1`] @ upd_ss) >>
  mp_tac (Q.INST [`h` |-> `sch`, `l` |-> `scl`, `j` |-> `c`, `g` |-> `G1 : ppc_reg -> word32`] ld2_run) >>
  impl_tac >- simp [regs_apart] >> strip_tac >>
  qabbrev_tac `G2 = (PPC_IR scl =+ (31 >< 0) (rg c)) ((PPC_IR sch =+ (63 >< 32) (rg c)) G1)` >>
  `G2 (PPC_IR rr) = r` by simp ([Abbr `G2`] @ upd_ss) >>
  mp_tac (Q.INST [`h` |-> `sah`, `l` |-> `sal`, `j` |-> `d`, `g` |-> `G2 : ppc_reg -> word32`] ld2_run) >>
  impl_tac >- simp [sel_regs] >> strip_tac >>
  `run_sl prot (ld4 b c ++ ld2 sah sal d) (g, m) =
   SOME ((PPC_IR sal =+ (31 >< 0) (rg d)) ((PPC_IR sah =+ (63 >< 32) (rg d)) G2), m)`
    by simp [ld4_def, run_sl_append] >>
  mp_tac (Q.INST [`lds` |-> `ld4 b c ++ ld2 sah sal d`,
                  `G` |-> `(PPC_IR sal =+ (31 >< 0) (rg d)) ((PPC_IR sah =+ (63 >< 32) (rg d)) G2)`,
                  `mc` |-> `sel_mc`, `ah` |-> `sah`, `al` |-> `sal`, `v` |-> `if rg b <> 0w then rg c else rg d`] body_run) >>
  simp [listTheory.APPEND_ASSOC] >> disch_then irule >>
  simp ([Abbr `G1`, Abbr `G2`, keeps_upd6, sel_mc_ok, SIMP_RULE std_ss [pv_def] sel_mc_ok, sel_regs] @ upd_ss)
QED

Definition body_vars_def:
  body_vars ins <=>
    case ins of
    | Li a imm => a < 16
    | Mov a b => a < 16 /\ b < 16
    | Ext f a b => a < 16 /\ b < 16
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16
    | _ => T
End

Theorem body_correct:
  body ins = SOME code /\ body_vars ins /\ g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg ==>
  ?g' m'. run_sl prot code (g, m) = SOME (g', m') /\ regs_in m' r (body_regs ins rg) /\ keeps scratch g g' /\
          !x. (!q. q < 128 ==> x <> r + n2w q) ==> m' x = m x
Proof
  Cases_on `?a b c d. ins = Sel a b c d`
  >- (rpt strip_tac >> fs [] >> rpt BasicProvers.VAR_EQ_TAC >>
      fs [body_def, body_vars_def] >> rpt BasicProvers.VAR_EQ_TAC >> PURE_REWRITE_TAC [body_regs_def] >>
      simp_tac std_ss [TypeBase.case_def_of ``:instr``] >>
      FIRST [irule sel_body, irule (SIMP_RULE (srw_ss ()) [] sel_body)] >> simp []) >>
  Cases_on `ins` >> fs [] >> simp [body_def, body_vars_def, body_regs_def] >> rw [] >>
  FIRST [irule li_body, irule mov_body, irule ext_body, irule alu_body] >> simp []
QED

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
