(* Backend P, NTL to 32-bit PowerPC (docs/design/translator-ppc.md): the block for each pc, and block_correct.

   The block for pc i, at position h, when its instruction is one the blocks do natively: the fuel check (ppcBlock's fuel_code, for a
   cost of 1), the instruction's code, which ends in a branch to the block of the pc it goes to, and a stub. When the fuel does not
   cover the instruction the check goes to the stub, which puts i in t0 and branches to the hand-over at hs. Any other instruction has a
   block that is only the stub, and so does a pc with no instruction.

   block_correct: from the block of a running state's pc, the code either reaches the hand-over with the state as it was, or reaches
   the block of the pc the machine's step goes to, with the state that step gives. On the way it changes only the scratch and fuel
   registers and the VM's register block. *)
Theory ppcCode
Ancestors
  machine ppcOps ppcSl ppcStep ppcEnc ppcBlock
Libs
  wordsLib blastLib

(* ---- The code ---- *)

(* What the blocks do natively, and only when every pc it can go to is in the code. *)
Definition nat_ok_def:
  nat_ok n (i : num) ins <=>
    case ins of
    | Li a imm => a < 16 /\ i + 1 < n
    | Mov a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Ext f a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Alu f a b c => native f /\ a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ i + 1 < n
    | Jmp t => t < n
    | Bnz a t => a < 16 /\ t < n /\ i + 1 < n
    | Jal a t => a < 16 /\ t < n /\ i + 1 < 2 ** 31
    | _ => F
End

(* bnz: the register's words or-ed and compared with 0; to tz when it is 0, else to tn. *)
Definition bnz_code_def:
  bnz_code (h : num) a (tz : num) (tn : num) =
    ld2 sbh sbl a ++ [Por t0 sbh sbl; Pcmpwi t0 0w; Pbc 12w 2w 2w; b_to (h + 5) tn; b_to (h + 6) tz]
End

(* The code of instruction i at position h. *)
Definition ins_code_def:
  ins_code loc (h : num) (i : num) ins =
    case ins of
    | Jmp t => [b_to h (loc t)]
    | Bnz a t => bnz_code h a (loc (i + 1)) (loc t)
    | Jal a t => li_code sah sal (n2w (i + 1)) ++ sd2 sah sal a ++ [b_to (h + 5) (loc t)]
    | _ => case body ins of SOME c => c ++ [b_to (h + LENGTH c) (loc (i + 1))] | NONE => []
End

Definition stub_def:
  stub (hs : num) (h : num) (i : num) = li32 t0 (n2w i) ++ [b_to (h + 2) hs]
End

Definition block_def:
  block loc hs p h i =
    case fetch p i of
    | SOME ins =>
        if nat_ok p.code_len i ins then
          let c = ins_code loc (h + 6) i ins in fuel_code 1 h (h + 6 + LENGTH c) ++ c ++ stub hs (h + 6 + LENGTH c) i
        else stub hs h i
    | NONE => stub hs h i
End

Theorem ins_len:
  LENGTH (ins_code loc h i ins) = LENGTH (ins_code loc' h' i' ins)
Proof
  Cases_on `ins` >> simp [ins_code_def, bnz_code_def, li_code_def, sd2_def, ld2_def] >> BasicProvers.EVERY_CASE_TAC >> simp []
QED

(* ---- What the machine does ---- *)

Definition nat_regs_def:
  nat_regs (i : num) ins rg = case ins of Jal a t => set_reg rg a (n2w (i + 1)) | _ => body_regs ins rg
End

Definition nat_pc_def:
  nat_pc (i : num) ins (rg : num -> word64) =
    case ins of Jmp t => t | Bnz a t => (if rg a = 0w then i + 1 else t) | Jal a t => t | _ => i + 1
End

Theorem nat_pc_lt:
  nat_ok n i ins ==> nat_pc i ins rg < n
Proof
  Cases_on `ins` >> simp [nat_ok_def, nat_pc_def] >> rw []
QED

Theorem step_nat:
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\ nat_ok p.code_len s.pc ins /\ 0 < s.fuel ==>
  step fo host p s w =
    (s with <| regs := nat_regs s.pc ins s.regs ; fuel := s.fuel - 1 ; pc := nat_pc s.pc ins s.regs |>, w)
Proof
  strip_tac >>
  `step_cost p s.pc = 1` by simp [step_cost_def, cost_def, opcode_cost_def] >>
  `~(s.fuel < 1)` by decide_tac >>
  Cases_on `?a t. ins = Bnz a t`
  >- (fs [] >> rpt BasicProvers.VAR_EQ_TAC >> fs [nat_ok_def] >>
      simp [step_def, exec_def, LET_THM, nat_regs_def, nat_pc_def, body_regs_def] >>
      Cases_on `s.regs a = 0w` >> simp [goto_def, machineTheory.state_component_equality]) >>
  Cases_on `ins` >> fs [nat_ok_def] >>
  simp [step_def, exec_def, goto_def, LET_THM, nat_regs_def, nat_pc_def, body_regs_def,
        machineTheory.state_component_equality] >> rw [] >> fs []
QED

(* ---- Runs of code ---- *)

Theorem alu_sl:
  alu_ok i ==> sl_ok i
Proof
  rw [alu_ok_def, sl_ok_def]
QED

Theorem alus_sl:
  EVERY alu_ok is ==> EVERY sl_ok is
Proof
  metis_tac [listTheory.EVERY_MONOTONIC, alu_sl]
QED

Theorem lds_sl:
  EVERY sl_ok (ld2 h l j) /\ EVERY sl_ok (sd2 h l j)
Proof
  rw [ld2_def, sd2_def, ld_def, sd_def, sl_ok_def, dec_ok_thms]
QED

Theorem body_sl:
  body ins = SOME c ==> EVERY sl_ok c
Proof
  Cases_on `ins` >> rw [body_def] >> rw [listTheory.EVERY_APPEND, ld4_def, lds_sl] >>
  metis_tac [alus_sl, li_mc_ok, ext_mc_ok, alu_mc_ok, sel_mc_ok]
QED

Theorem prot_rng_app:
  prot_rng prot a (4 * LENGTH (xs ++ ys)) ==>
  prot_rng prot a (4 * LENGTH xs) /\ prot_rng prot (a + n2w (4 * LENGTH xs)) (4 * LENGTH ys)
Proof
  rw [prot_rng_def] >> first_x_assum (qspec_then `4 * LENGTH xs + j` mp_tac) >>
  simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

(* Code stays where memory changes only outside prot. *)
Theorem code_prot_at:
  code_at m (at base h) (xs ++ ys) /\ prot_rng prot (at base h) (4 * LENGTH (xs ++ ys)) ==>
  code_at m (at base h) xs /\ prot_rng prot (at base h) (4 * LENGTH xs) /\
  code_at m (at base (h + LENGTH xs)) ys /\ prot_rng prot (at base (h + LENGTH xs)) (4 * LENGTH ys)
Proof
  strip_tac >> drule prot_rng_app >> fs [code_at_append, at_add]
QED

Theorem code_at_frame:
  !is a. code_at m a is /\ prot_rng prot a (4 * LENGTH is) /\ (!x. prot x ==> m' x = m x) ==> code_at m' a is
Proof
  Induct >> rw [code_at_def] >| [
    fs [word_at_def, prot_rng_def] >>
    `!j. j < 4 ==> m' (a + n2w j) = m (a + n2w j)` by (rpt strip_tac >> first_x_assum irule >> first_x_assum irule >> simp []) >>
    pop_assum (fn th => map_every (fn j => assume_tac (SIMP_RULE (srw_ss ()) [wordsTheory.WORD_ADD_0] (Q.SPEC j th)))
      [`0`, `1`, `2`, `3`]) >> fs [],
    first_x_assum irule >> simp [] >> fs [prot_rng_def] >> rpt strip_tac >>
    first_x_assum (qspec_then `j + 4` mp_tac) >> simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]]
QED

Theorem preach_sl:
  EVERY sl_ok is /\ al4 (g PPC_PC) /\ code_at m (g PPC_PC) is /\ prot_rng prot (g PPC_PC) (4 * LENGTH is) /\
  run_sl prot is (g, m) = SOME (G1, M1) /\
  (!st1. preach ((PPC_PC =+ g PPC_PC + n2w (4 * LENGTH is)) G1, st1, M1) g' m') ==> preach (g, st, m) g' m'
Proof
  strip_tac >> drule_all nexts_sl >> disch_then (qspec_then `st` strip_assume_tac) >>
  `preach (g, st, m) ((PPC_PC =+ g PPC_PC + n2w (4 * LENGTH is)) G1) M1` by
    (rw [preach_def] >> qexists_tac `st'` >> irule nexts_rtc >> qexists_tac `LENGTH is` >> simp []) >>
  metis_tac [preach_trans]
QED

Theorem preach_b:
  g PPC_PC = at base h /\ al4 base /\ word_at m (at base h) (enc (b_to h t)) /\ h < 2 ** 23 /\ t < 2 ** 23 /\
  (!st1. preach ((PPC_PC =+ at base t) g, st1, m) g' m') ==> preach (g, st, m) g' m'
Proof
  strip_tac >> `4w * sw2sw (rel24 h t) + at base h = at base t` by (mp_tac at_b >> simp []) >>
  MATCH_MP_TAC (Q.SPEC `b_to h t` preach_exec) >>
  asm_simp_tac (srw_ss ()) [b_to_def, dec_ok_thms, exec_b, al4_at] >> fs [b_to_def]
QED

(* A straight-line run, then a branch. *)
Theorem preach_sl_b:
  EVERY sl_ok is /\ g PPC_PC = at base h /\ al4 base /\ code_at m (at base h) (is ++ [b_to (h + LENGTH is) t]) /\
  prot_rng prot (at base h) (4 * LENGTH (is ++ [b_to (h + LENGTH is) t])) /\ run_sl prot is (g, m) = SOME (G, M) /\
  (!x. prot x ==> M x = m x) /\ h + LENGTH is < 2 ** 23 /\ t < 2 ** 23 ==>
  preach (g, st, m) ((PPC_PC =+ at base t) G) M
Proof
  strip_tac >> drule prot_rng_app >> strip_tac >>
  qpat_x_assum `code_at m _ (_ ++ _)` (strip_assume_tac o REWRITE_RULE [code_at_append]) >>
  `code_at M (at base h + n2w (4 * LENGTH is)) [b_to (h + LENGTH is) t]` by (irule code_at_frame >> metis_tac []) >>
  `at base h + n2w (4 * LENGTH is) = at base (h + LENGTH is)` by simp [at_add] >>
  `al4 (at base h)` by simp [al4_at] >>
  `!st1. preach ((PPC_PC =+ at base (h + LENGTH is)) G, st1, M) ((PPC_PC =+ at base t) G) M` by (
    gen_tac >>
    mp_tac (Q.INST [`h` |-> `h + LENGTH (is : instruction list)`, `g` |-> `(PPC_PC =+ at base (h + LENGTH (is : instruction list))) (G : ppc_reg -> word32)`,
                    `m` |-> `M : word32 -> word8 option`, `st` |-> `st1 : ppc_bit -> bool option`,
                    `g'` |-> `(PPC_PC =+ at base t) (G : ppc_reg -> word32)`, `m'` |-> `M : word32 -> word8 option`] preach_b) >>
    impl_tac >- (
      fs [code_at_def, combinTheory.APPLY_UPDATE_THM, combinTheory.UPDATE_EQ] >> rpt strip_tac >> irule preach_refl >> simp []) >>
    simp []) >>
  mp_tac (Q.INST [`G1` |-> `G : ppc_reg -> word32`, `M1` |-> `M : word32 -> word8 option`,
                  `g'` |-> `(PPC_PC =+ at base t) (G : ppc_reg -> word32)`, `m'` |-> `M : word32 -> word8 option`] preach_sl) >>
  impl_tac >- rfs [] >> simp []
QED

(* ---- The stub ---- *)

Theorem li32_ok:
  EVERY alu_ok (li32 d v)
Proof
  simp [li32_def, alu_ok_def, alu_def, dec_ok_thms]
QED

Theorem li32_run:
  run_alu (li32 d v) g = (PPC_IR d =+ v) g
Proof
  `!v : word32. (sw2sw ((31 >< 16) v : word16) << 16 || w2w ((15 >< 0) v : word16)) = v /\
                (w2w ((15 >< 0) v : word16) || sw2sw ((31 >< 16) v : word16) << 16) = v` by BBLAST_TAC >>
  simp [li32_def, run_alu_def, alu_upd_def, alu_def, rz_def, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw []
QED

Theorem stub_run:
  g PPC_PC = at base h /\ al4 base /\ code_at m (at base h) (stub hs h i) /\ prot_rng prot (at base h) (4 * LENGTH (stub hs h i)) /\
  h + 2 < 2 ** 23 /\ hs < 2 ** 23 ==>
  preach (g, st, m) ((PPC_PC =+ at base hs) ((PPC_IR t0 =+ n2w i) g)) m
Proof
  rewrite_tac [stub_def] >> strip_tac >>
  `LENGTH (li32 t0 (n2w i)) = 2` by simp [li32_def] >>
  mp_tac (Q.INST [`is` |-> `li32 t0 (n2w i)`, `G` |-> `(PPC_IR t0 =+ n2w i) g`, `M` |-> `m`, `t` |-> `hs`] preach_sl_b) >>
  impl_tac >- (fs [alus_sl, li32_ok, run_sl_alus, li32_run]) >> simp []
QED

(* ---- The code of an instruction ---- *)

Definition kept_def:
  kept ds (g : ppc_reg -> word32) g' <=> !w. ~MEM w ds ==> g' (PPC_IR w) = g (PPC_IR w)
End

Theorem keeps_kept:
  keeps ds g g' ==> kept ds g g'
Proof
  rw [keeps_def, kept_def] >> first_x_assum irule >> rw [] >> metis_tac []
QED

Theorem kept_pc:
  (kept ds ((PPC_PC =+ x) g) g' <=> kept ds g g') /\ (kept ds g ((PPC_PC =+ x) g') <=> kept ds g g')
Proof
  rw [kept_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem sw_small:
  i < 2 ** 31 ==> sw2sw (n2w i : word32) : word64 = n2w i
Proof
  strip_tac >> `!x : word32. x <+ 0x80000000w ==> sw2sw x : word64 = w2w x` by (rpt strip_tac >> FULL_BBLAST_TAC) >>
  pop_assum (qspec_then `n2w i` mp_tac) >> simp [wordsTheory.WORD_LO, wordsTheory.w2w_def, wordsTheory.w2n_n2w] >>
  `i MOD 4294967296 = i` by (irule arithmeticTheory.LESS_MOD >> fs []) >> fs []
QED

(* Out of the register block, and so out of the code. *)
Theorem out_frame:
  rblock_ok prot r /\ (!x. (!q. q < 128 ==> x <> r + n2w q) ==> M x = m x) ==> !x. prot x ==> M x = m x
Proof
  rw [rblock_ok_def] >> first_x_assum irule >> rpt strip_tac >> metis_tac []
QED

(* A body, then a branch to t. *)
Theorem body_b_run:
  body ins = SOME c /\ body_vars ins /\ g PPC_PC = at base h /\ al4 base /\ code_at m (at base h) (c ++ [b_to (h + LENGTH c) t]) /\
  prot_rng prot (at base h) (4 * LENGTH (c ++ [b_to (h + LENGTH c) t])) /\ g (PPC_IR rr) = r /\ rblock_ok prot r /\
  regs_in m r rg /\ h + LENGTH c < 2 ** 23 /\ t < 2 ** 23 ==>
  ?g' m'. (!st. preach (g, st, m) g' m') /\ g' PPC_PC = at base t /\ regs_in m' r (body_regs ins rg) /\ kept scratch g g' /\
          !x. (!q. q < 128 ==> x <> r + n2w q) ==> m' x = m x
Proof
  strip_tac >> mp_tac (Q.INST [`code` |-> `c`] body_correct) >> impl_tac >- simp [] >> strip_tac >>
  qexistsl_tac [`(PPC_PC =+ at base t) g'`, `m'`] >>
  asm_simp_tac (srw_ss ()) [combinTheory.APPLY_UPDATE_THM, kept_pc, keeps_kept] >> gen_tac >>
  mp_tac (Q.INST [`is` |-> `c`, `G` |-> `g'`, `M` |-> `m'`] preach_sl_b) >> impl_tac >- (
    asm_rewrite_tac [] >> conj_tac >- metis_tac [body_sl] >> metis_tac [out_frame]) >>
  simp []
QED

Theorem bnz_len:
  LENGTH (bnz_code h a tz tn) = 7
Proof
  simp [bnz_code_def, ld2_def]
QED

Theorem at_lit_code[local]:
  c MOD 4 = 0 ==> at base h + n2w c = at base (h + c DIV 4)
Proof
  strip_tac >> `c = 4 * (c DIV 4)` by (mp_tac (Q.SPEC `c` (MATCH_MP arithmeticTheory.DIVISION (DECIDE ``0 < 4n``))) >> simp []) >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >> rewrite_tac [at_add] >>
  AP_TERM_TAC >> AP_TERM_TAC >> simp [arithmeticTheory.MULT_DIV, arithmeticTheory.MULT_COMM]
QED

(* A branch from block k to block t, as the last step of a run: the pc moves from k to t and nothing else changes. *)
Theorem preach_b_upd[local]:
  al4 base /\ word_at m (at base k) (enc (b_to k t)) /\ k < 2 ** 23 /\ t < 2 ** 23 ==>
  preach ((PPC_PC =+ at base k) G, st, m) ((PPC_PC =+ at base t) G) m
Proof
  rpt strip_tac >>
  `!st1. preach ((PPC_PC =+ at base t) ((PPC_PC =+ at base k) G), st1, m) ((PPC_PC =+ at base t) G) m`
    by (gen_tac >> irule preach_refl >> simp [combinTheory.UPDATE_EQ]) >>
  `((PPC_PC =+ at base k) G) PPC_PC = at base k` by simp [combinTheory.UPDATE_APPLY] >>
  metis_tac [preach_b]
QED

Theorem bnz_run:
  g PPC_PC = at base h /\ al4 base /\ code_at m (at base h) (bnz_code h a tz tn) /\
  prot_rng prot (at base h) (4 * LENGTH (bnz_code h a tz tn)) /\ g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg /\
  a < 16 /\ h + 7 < 2 ** 23 /\ tz < 2 ** 23 /\ tn < 2 ** 23 ==>
  ?g'. (!st. preach (g, st, m) g' m) /\ g' PPC_PC = at base (if rg a = 0w then tz else tn) /\ kept scratch g g'
Proof
  strip_tac >> fs [bnz_len] >>
  `!j. j < 7 ==> word_at m (at base (h + j)) (enc (EL j (bnz_code h a tz tn)))` by metis_tac [code_at_at, bnz_len] >>
  `EL 3 (bnz_code h a tz tn) = Pcmpwi t0 0w /\ EL 4 (bnz_code h a tz tn) = Pbc 12w 2w 2w /\
   EL 5 (bnz_code h a tz tn) = b_to (h + 5) tn /\ EL 6 (bnz_code h a tz tn) = b_to (h + 6) tz`
    by simp [bnz_code_def, ld2_def] >>
  `(3 : num) < 7 /\ (4 : num) < 7 /\ (5 : num) < 7 /\ (6 : num) < 7` by simp [] >>
  `word_at m (at base (h + 3)) (enc (Pcmpwi t0 0w)) /\ word_at m (at base (h + 4)) (enc (Pbc 12w 2w 2w)) /\
   word_at m (at base (h + 5)) (enc (b_to (h + 5) tn)) /\ word_at m (at base (h + 6)) (enc (b_to (h + 6) tz))`
    by metis_tac [] >>
  `code_at m (at base h) (ld2 sbh sbl a ++ [Por t0 sbh sbl])`
    by (qpat_x_assum `code_at m _ (bnz_code _ _ _ _)` mp_tac >> simp [bnz_code_def, code_at_append, code_at_def, ld2_def]) >>
  `prot_rng prot (at base h) 12`
    by (qpat_x_assum `prot_rng _ _ _` mp_tac >> simp [prot_rng_def] >> rpt strip_tac >> first_x_assum irule >> simp []) >>
  mp_tac (Q.INST [`h` |-> `sbh`, `l` |-> `sbl`, `j` |-> `a`] ld2_run) >> impl_tac >- simp [regs_apart] >> strip_tac >>
  qabbrev_tac `Ga = (PPC_IR sbl =+ (31 >< 0) (rg a)) ((PPC_IR sbh =+ (63 >< 32) (rg a)) g)` >>
  qabbrev_tac `Gb = run_alu [Por t0 sbh sbl] Ga` >>
  `run_sl prot (ld2 sbh sbl a ++ [Por t0 sbh sbl]) (g, m) = SOME (Gb, m)`
    by simp [run_sl_append, Abbr `Gb`, run_sl_alus, alu_ok_def, alu_def, dec_ok_thms] >>
  `MEM t0 scratch /\ MEM sbh scratch /\ MEM sbl scratch /\ sbh <> sbl /\ sbl <> sbh` by EVAL_TAC >>
  `Gb (PPC_IR t0) = (63 >< 32) (rg a) || (31 >< 0) (rg a) /\ kept scratch g Gb`
    by (simp [Abbr `Gb`, Abbr `Ga`, run_alu_def, alu_upd_def, alu_def, combinTheory.APPLY_UPDATE_THM, kept_def] >>
        rw [] >> fs []) >>
  `(((63 >< 32) (rg a) || (31 >< 0) (rg a) = 0w : word32) <=> rg a = 0w) /\
   (((31 >< 0) (rg a) || (63 >< 32) (rg a) = 0w : word32) <=> rg a = 0w)` by BBLAST_TAC >>
  qexists_tac `(PPC_PC =+ at base (if rg a = 0w then tz else tn)) Gb` >>
  simp [combinTheory.APPLY_UPDATE_THM, kept_pc] >> gen_tac >>
  MATCH_MP_TAC (Q.INST [`is` |-> `ld2 sbh sbl a ++ [Por t0 sbh sbl]`, `G1` |-> `Gb : ppc_reg -> word32`,
                        `M1` |-> `m : word32 -> word8 option`] preach_sl) >>
  `al4 (at base h)` by simp [al4_at] >>
  `at base h + n2w (4 * LENGTH (ld2 sbh sbl a ++ [Por t0 sbh sbl])) = at base (h + 3)` by simp [ld2_def, at_add] >>
  asm_rewrite_tac [] >> rpt conj_tac >>
  TRY (simp [listTheory.EVERY_APPEND, lds_sl, sl_ok_def, alu_def, dec_ok_thms, ld2_def] >> NO_TAC) >> gen_tac >>
  MATCH_MP_TAC (Q.SPEC `Pcmpwi t0 0w` preach_exec) >>
  asm_simp_tac (srw_ss ()) [dec_ok_thms, exec_cmpwi, combinTheory.APPLY_UPDATE_THM, al4_at, sw_lits] >>
  `at base (h + 3) + 4w = at base (h + 4)` by simp [at_lit_code] >> asm_rewrite_tac [] >>
  MATCH_MP_TAC (Q.SPEC `Pbc 12w 2w 2w` preach_exec) >>
  asm_simp_tac (srw_ss ()) [dec_ok_thms, bc_cmp2, bcond12, combinTheory.APPLY_UPDATE_THM, al4_at, sw_lits,
                            wordsTheory.word_mul_n2w] >>
  `at base (h + 4) + 8w = at base (h + 6) /\ at base (h + 4) + 4w = at base (h + 5)` by simp [at_lit_code] >>
  Cases_on `rg a = 0w` >> asm_simp_tac (srw_ss ()) [] >>
  irule preach_b_upd >> simp []
QED

Theorem ins_run:
  nat_ok n i ins /\ g PPC_PC = at base h /\ al4 base /\ code_at m (at base h) (ins_code loc h i ins) /\
  prot_rng prot (at base h) (4 * LENGTH (ins_code loc h i ins)) /\ g (PPC_IR rr) = r /\ rblock_ok prot r /\ regs_in m r rg /\
  h + LENGTH (ins_code loc h i ins) < 2 ** 23 /\ (!j. j < n ==> loc j < 2 ** 23) ==>
  ?g' m'. (!st. preach (g, st, m) g' m') /\ g' PPC_PC = at base (loc (nat_pc i ins rg)) /\ regs_in m' r (nat_regs i ins rg) /\
          kept scratch g g' /\ !x. (!q. q < 128 ==> x <> r + n2w q) ==> m' x = m x
Proof
  strip_tac >> Cases_on `?t. ins = Jmp t`
  >- (fs [] >> rpt BasicProvers.VAR_EQ_TAC >> fs [ins_code_def, nat_ok_def] >>
      qexistsl_tac [`(PPC_PC =+ at base (loc t)) g`, `m`] >>
      simp [nat_pc_def, nat_regs_def, body_regs_def, combinTheory.APPLY_UPDATE_THM, kept_def] >> gen_tac >>
      mp_tac (Q.INST [`t` |-> `loc t`, `g'` |-> `(PPC_PC =+ at base (loc t)) (g : ppc_reg -> word32)`,
                      `m'` |-> `m : word32 -> word8 option`] preach_b) >>
      impl_tac >- (fs [code_at_def] >> rpt strip_tac >> irule preach_refl >> simp [combinTheory.UPDATE_EQ]) >>
      simp []) >>
  Cases_on `?a t. ins = Bnz a t`
  >- (fs [] >> rpt BasicProvers.VAR_EQ_TAC >> fs [ins_code_def, nat_ok_def, bnz_len] >>
      mp_tac (Q.INST [`tz` |-> `(loc : num -> num) (i + 1 : num)`, `tn` |-> `(loc : num -> num) t`,
                      `r` |-> `(g : ppc_reg -> word32) (PPC_IR rr)`] bnz_run) >>
      impl_tac >- (fs [bnz_len] >> rpt conj_tac >> first_x_assum irule >> simp []) >>
      strip_tac >> qexistsl_tac [`g'`, `m`] >> simp [nat_pc_def, nat_regs_def, body_regs_def] >>
      Cases_on `rg a = 0w` >> fs []) >>
  Cases_on `?a t. ins = Jal a t`
  >- (fs [] >> rpt BasicProvers.VAR_EQ_TAC >> fs [ins_code_def, nat_ok_def] >>
      `body (Li a (n2w (i + 1))) = SOME (li_code sah sal (n2w (i + 1)) ++ sd2 sah sal a)` by simp [body_def] >>
      `LENGTH (li_code sah sal (n2w (i + 1)) ++ sd2 sah sal a) = 5` by simp [li_code_def, sd2_def] >>
      mp_tac (Q.INST [`ins` |-> `Li a (n2w (i + 1))`, `c` |-> `li_code sah sal (n2w (i + 1)) ++ sd2 sah sal a`,
                      `t` |-> `loc t`, `r` |-> `(g : ppc_reg -> word32) (PPC_IR rr)`] body_b_run) >>
      impl_tac >- fs [body_vars_def, li_code_def, sd2_def] >>
      strip_tac >> qexistsl_tac [`g'`, `m'`] >>
      `sw2sw (n2w (i + 1) : word32) : word64 = n2w (i + 1)` by (irule sw_small >> simp []) >>
      fs [nat_pc_def, nat_regs_def, body_regs_def]) >>
  `?c. body ins = SOME c /\ body_vars ins /\ ins_code loc h i ins = c ++ [b_to (h + LENGTH c) (loc (i + 1))] /\
       nat_pc i ins rg = i + 1 /\ nat_regs i ins rg = body_regs ins rg /\ i + 1 < n` by
    (Cases_on `ins` >> fs [nat_ok_def, body_def, body_vars_def, ins_code_def, nat_pc_def, nat_regs_def]) >>
  fs [] >> mp_tac (Q.INST [`t` |-> `(loc : num -> num) (i + 1 : num)`, `r` |-> `(g : ppc_reg -> word32) (PPC_IR rr)`] body_b_run) >>
  impl_tac >- (fs [] >> rpt conj_tac >>
    TRY (qpat_x_assum `code_at _ _ (ins_code _ _ _ _)` mp_tac >> asm_rewrite_tac [] >> NO_TAC) >>
    first_x_assum (qspec_then `i + 1` mp_tac) >> simp []) >>
  strip_tac >> qexistsl_tac [`g'`, `m'`] >> rpt BasicProvers.VAR_EQ_TAC >> fs []
QED

(* ---- The block ---- *)

Theorem body_len:
  body ins = SOME c ==> LENGTH c < 64
Proof
  Cases_on `ins` >> rw [body_def] >> TRY (rename1 `ext_mc e` >> Cases_on `e`) >> TRY (rename1 `alu_mc f` >> Cases_on `f`) >>
  fs [native_def] >> EVAL_TAC
QED

Theorem ins_len_small:
  nat_ok n i ins ==> LENGTH (ins_code loc h i ins) < 65
Proof
  strip_tac >> Cases_on `?t. ins = Jmp t` >- (fs [] >> simp [ins_code_def]) >>
  Cases_on `?a t. ins = Jal a t` >- (fs [] >> simp [ins_code_def, li_code_def, sd2_def]) >>
  Cases_on `?a t. ins = Bnz a t` >- (fs [] >> simp [ins_code_def, bnz_len]) >>
  `?c. body ins = SOME c /\ ins_code loc h i ins = c ++ [b_to (h + LENGTH c) (loc (i + 1))]` by
    (Cases_on `ins` >> fs [nat_ok_def, body_def, ins_code_def]) >>
  drule body_len >> simp []
QED

Theorem fuel_of_pc:
  fuel_of ((PPC_PC =+ x) g) = fuel_of g
Proof
  simp [fuel_of_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem hand_facts:
  let g' = (PPC_PC =+ at base hs) ((PPC_IR t0 =+ n2w i) g) in
  g' PPC_PC = at base hs /\ g' (PPC_IR t0) = n2w i /\ fuel_of g' = fuel_of g /\ kept (rfh :: rfl :: scratch) g g'
Proof
  `t0 <> rfh /\ t0 <> rfl /\ MEM t0 scratch` by EVAL_TAC >>
  simp [fuel_of_def, kept_def, combinTheory.APPLY_UPDATE_THM] >> rw [] >> fs []
QED

Theorem fuel_small:
  x < dimword (:64) ==> (n2w x <+ (1w : word64) <=> x = 0)
Proof
  rw [wordsTheory.WORD_LO]
QED

Theorem block_correct:
  s.stat = Running /\ s.pc < p.code_len /\ g (PPC_IR rr) = r /\ regs_in m r s.regs /\ s.fuel < dimword (:64) /\
  fuel_of g = n2w s.fuel /\ rblock_ok prot r /\ al4 base /\ g PPC_PC = at base h /\
  code_at m (at base h) (block loc hs p h s.pc) /\ prot_rng prot (at base h) (4 * LENGTH (block loc hs p h s.pc)) /\
  h + LENGTH (block loc hs p h s.pc) < 2 ** 23 /\ hs < 2 ** 23 /\ (!j. j < p.code_len ==> loc j < 2 ** 23) ==>
  ?g' m'. (!st. preach (g, st, m) g' m') /\ kept (rfh :: rfl :: scratch) g g' /\
          (!x. (!q. q < 128 ==> x <> r + n2w q) ==> m' x = m x) /\
          ((g' PPC_PC = at base hs /\ g' (PPC_IR t0) = n2w s.pc /\ fuel_of g' = n2w s.fuel /\ regs_in m' r s.regs) \/
           (SND (step fo host p s w) = w /\ (FST (step fo host p s w)).stat = Running /\
            (FST (step fo host p s w)).mem = s.mem /\ (FST (step fo host p s w)).pc < p.code_len /\
            (FST (step fo host p s w)).fuel = s.fuel - 1 /\ regs_in m' r (FST (step fo host p s w)).regs /\
            fuel_of g' = n2w (s.fuel - 1) /\ g' PPC_PC = at base (loc (FST (step fo host p s w)).pc)))
Proof
  strip_tac >>
  Cases_on `?ins. fetch p s.pc = SOME ins /\ nat_ok p.code_len s.pc ins` >| [
    fs [] >>
    qabbrev_tac `c = ins_code loc (h + 6) s.pc ins` >> qabbrev_tac `sp = h + 6 + LENGTH c` >>
    `block loc hs p h s.pc = fuel_code 1 h sp ++ c ++ stub hs sp s.pc` by simp [block_def, Abbr `c`, Abbr `sp`] >>
    `LENGTH c < 65` by (simp [Abbr `c`] >> metis_tac [ins_len_small]) >>
    `LENGTH (fuel_code 1 h sp) = 6 /\ LENGTH (stub hs sp s.pc) = 3` by simp [fuel_code_def, stub_def, li32_def] >>
    `code_at m (at base h) (fuel_code 1 h sp ++ (c ++ stub hs sp s.pc)) /\
     prot_rng prot (at base h) (4 * LENGTH (fuel_code 1 h sp ++ (c ++ stub hs sp s.pc)))` by
      (qpat_x_assum `code_at m _ _` mp_tac >> qpat_x_assum `prot_rng _ _ _` mp_tac >>
       asm_rewrite_tac [listTheory.APPEND_ASSOC] >> rpt strip_tac >> asm_rewrite_tac []) >>
    qpat_x_assum `code_at m (at base h) (_ ++ _)` (fn th =>
      qpat_x_assum `prot_rng _ (at base h) (4 * LENGTH (_ ++ _))` (fn th2 =>
        strip_assume_tac (MATCH_MP code_prot_at (CONJ th th2)))) >>
    qpat_x_assum `code_at m (at base (h + _)) (_ ++ _)` (fn th =>
      qpat_x_assum `prot_rng _ (at base (h + _)) (4 * LENGTH (_ ++ _))` (fn th2 =>
        strip_assume_tac (MATCH_MP code_prot_at (CONJ th th2)))) >>
    `at base (h + 6 + LENGTH c) = at base sp` by simp [Abbr `sp`] >>
    `h + LENGTH (fuel_code 1 h sp) = h + 6` by asm_rewrite_tac [] >>
    qpat_x_assum `h + LENGTH _ = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
    qpat_x_assum `at _ _ = at _ sp` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
    `h + 6 + LENGTH c + 3 < 2 ** 23` by (qpat_x_assum `h + LENGTH (block _ _ _ _ _) < _` mp_tac >>
      asm_rewrite_tac [listTheory.LENGTH_APPEND] >> rpt (pop_assum kall_tac) >> simp []) >>
    `!st. preach (g, st, m) (if fuel_of g <+ n2w 1 then (PPC_PC =+ at base sp) g
                             else fuel_upd 1 ((PPC_PC =+ at base (h + 6)) g)) m` by
      (gen_tac >> irule (Q.INST [`c` |-> `1`] fuel_run) >> simp [Abbr `sp`]) >>
    pop_assum mp_tac >>
    Cases_on `s.fuel = 0` >> asm_simp_tac (srw_ss ()) [fuel_small] >> strip_tac
    >- (
      `!st1. preach ((PPC_PC =+ at base sp) g, st1, m) ((PPC_PC =+ at base hs) ((PPC_IR t0 =+ n2w s.pc) g)) m` by (
        gen_tac >>
        mp_tac (Q.INST [`g` |-> `(PPC_PC =+ at base sp) (g : ppc_reg -> word32)`, `h` |-> `sp : num`, `i` |-> `s.pc`,
                        `st` |-> `st1 : ppc_bit -> bool option`] stub_run) >>
        impl_tac >- (simp [combinTheory.APPLY_UPDATE_THM, Abbr `sp`] >> rfs []) >>
        `(PPC_PC =+ at base hs) ((PPC_IR t0 =+ n2w s.pc) ((PPC_PC =+ at base sp) g)) =
         (PPC_PC =+ at base hs) ((PPC_IR t0 =+ n2w s.pc) g)` by (rw [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw []) >>
        simp []) >>
      qexistsl_tac [`(PPC_PC =+ at base hs) ((PPC_IR t0 =+ n2w s.pc) g)`, `m`] >>
      assume_tac (Q.INST [`i` |-> `s.pc`] hand_facts) >> fs [LET_THM] >> gen_tac >>
      MATCH_MP_TAC (Q.INST [`g1` |-> `(PPC_PC =+ at base sp) (g : ppc_reg -> word32)`, `m1` |-> `m : word32 -> word8 option`] preach_trans) >>
      simp []) >>
    qabbrev_tac `g1 = fuel_upd 1 ((PPC_PC =+ at base (h + 6)) g)` >>
    `PPC_PC <> PPC_IR rfl /\ PPC_PC <> PPC_IR rfh /\ PPC_IR rr <> PPC_IR rfl /\ PPC_IR rr <> PPC_IR rfh` by EVAL_TAC >>
    `g1 PPC_PC = at base (h + 6) /\ g1 (PPC_IR rr) = r` by simp [Abbr `g1`, fuel_upd_other, combinTheory.APPLY_UPDATE_THM] >>
    mp_tac (Q.INST [`g` |-> `g1 : ppc_reg -> word32`, `h` |-> `(h : num) + 6`, `i` |-> `s.pc`, `rg` |-> `s.regs`, `n` |-> `p.code_len`] ins_run) >>
    impl_tac >- (fs [Abbr `c`, Abbr `sp`] >> rfs []) >> strip_tac >>
    qexistsl_tac [`g'`, `m'`] >> asm_rewrite_tac [] >>
    `0 < s.fuel` by decide_tac >>
    drule_all step_nat >> disch_then (qspecl_then [`w`, `host`, `fo`] assume_tac) >>
    `fuel_of g' = fuel_of g1` by (fs [kept_def, fuel_of_def] >> `~MEM rfh scratch /\ ~MEM rfl scratch` by EVAL_TAC >> fs []) >>
    `fuel_of g1 = n2w (s.fuel - 1)` by
      (simp [Abbr `g1`, fuel_of_upd, fuel_of_pc] >> simp [wordsTheory.n2w_sub]) >>
    rpt conj_tac
    >- metis_tac [preach_trans]
    >- (fs [kept_def] >> rpt strip_tac >> fs [Abbr `g1`, fuel_upd_other, combinTheory.APPLY_UPDATE_THM])
    >> TRY (simp [] >> NO_TAC) >> disj2_tac >> simp [nat_pc_lt] >> metis_tac [nat_pc_lt],
    `block loc hs p h s.pc = stub hs h s.pc` by (Cases_on `fetch p s.pc` >> fs [block_def]) >>
    fs [] >> `LENGTH (stub hs h s.pc) = 3` by simp [stub_def, li32_def] >>
    `!st. preach (g, st, m) ((PPC_PC =+ at base hs) ((PPC_IR t0 =+ n2w s.pc) g)) m` by
      (gen_tac >> mp_tac (Q.INST [`i` |-> `s.pc`] stub_run) >> impl_tac >- fs [] >> simp []) >>
    qexistsl_tac [`(PPC_PC =+ at base hs) ((PPC_IR t0 =+ n2w s.pc) g)`, `m`] >>
    assume_tac (Q.INST [`i` |-> `s.pc`] hand_facts) >> fs [LET_THM]]
QED

(* No cheat and no oracle, for every theorem of this theory. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          (DB.thms "-");
