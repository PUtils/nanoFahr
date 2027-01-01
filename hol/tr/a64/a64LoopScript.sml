(* Backend B on Arm64 (docs/design/translator.md, "Optimisations, NTL to NTL", items 3 and 4):
   loops whose fuel and bounds are settled on entry.

   The block at the head of a loop that ntlLoop's loop_ok takes starts with a guard: the step is 1, i is below n,
   every access of the n - i trips is in bounds (range_ok, one test per access) and the fuel covers the trips.
   When all hold, the fuel for every trip is taken at once and the trips run with no charge and no check, the bnz
   going back to the first; after the last, a branch to the block of the exit. When any fails, the ordinary block
   that would otherwise be there runs, so fuel and traps stop exactly where `run` does. ntlLoop's guard_ok says what
   the guard settles, against `run`; lblock_correct is a64Block's block_correct for these blocks.

   This is the a64 port of hol/tr/x64/x64LoopScript.sml (on the x86-64 lane). Structure, piece for piece:
     x64 (vloc, RIP, x64_rel, SSE/ModRM)      a64 (fixed regs, PC, a64_rel, L3 arm8)
     ------------------------------------      ------------------------------------------
     fok / fcode (minus charge & check)        fok / fcode, via a64 li/mov/ext/alu/addr/load/store_code
     fast_ins / fast_seq                       fast_ins / fast_seq, via a64 *_correct + load_at/store_at_correct
     gp / gcond / glen / lay                   as here (a64 BranchConditional cond codes: ne=1w, hs=2w, lo=3w)
     g_head / g_chk / g_fuel / guard_ps        as here (a64 cmpi_code, AddSubShiftedRegister, MultiplyAddSub, umulh)
     adds / find_lp / ck_ok  (NTL-level)       COPIED VERBATIM — these reference only ntl/ntlLoop, no backend
     lp_ok / loop_at / lblock                  as here (a64 block params nr/lk instead of x64 vloc)
     chk_run / chks_run / fast_loop / fuel_run the proof body — PORT PENDING (see the plan at lblock_correct)
     lblock_at_correct / lblock_correct        as here (a64Block's path_post, as block_correct yields)

   STATUS — SCAFFOLD, NOT YET BUILT. It depends on hol/tr/ntlLoopScript.sml, which is on the x86-64 lane's branch and
   NOT on main; and on the a64 theory chain, which is not prebuilt. The definitions and the short lemmas are ported;
   the heavy proof body (lblock_at_correct and its helpers) is written as a documented port plan, not discharged.
   Nothing here is claimed proved until it is built green and tag-clean through hol-one.sh. No cheats, no new oracles
   are intended: everything reduces to ntlLoop's guard_run/guard_ok (proved, no oracle) and the existing a64 lemmas. *)

Theory a64Loop
Ancestors
  list rich_list machine ntl ntlLoop arm8_step a64Step a64Lower a64Data a64Check a64Ops a64Ins a64Block
Libs
  wordsLib blastLib arm8_stepLib a64ChainLib

(* ======================================================================================================
   1. The loop body, one instruction at a time, with no fuel charge and no bounds check
   ====================================================================================================== *)

(* The instructions a fast loop body may hold: exactly ntlLoop's `straight` ones for which the native code exists, plus
   the structural jmp/bnz that `chain` already allows. The Alu side condition is `alu_code f a b c <> NONE` (a64's own
   lowering is defined for this f — Div/Rem have none; its SOME-ness depends on f alone), which feeds alu_code_correct. *)
Definition fok_def:
  fok ins <=>
    case ins of
    | Li a imm => a < 16
    | Mov a b => a < 16 /\ b < 16
    | Ext f a b => a < 16 /\ b < 16
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16 /\ alu_code f a b c <> NONE
    | Load wd a b imm => a < 16 /\ b < 16
    | Store wd a b imm => a < 16 /\ b < 16
    | Jmp t => T
    | Bnz c t => T
    | _ => F
End

(* The native code for one body instruction: a64's ordinary lowering MINUS the charge and MINUS the bounds guard.
   Loads and stores compute the address into ea_reg (addr_code) then access it (the bare load_ins/store_ins) with NO
   check_code, because range_ok has settled every access of every trip on entry. This is a64Check's checked_load/store
   code MINUS its check_code: addr_code b imm ++ [load_ins/store_ins wd a (ea_reg b imm)]. alu_code returns SOME on
   every `alu_ok` f; Ext is the single ext_ins. (The earlier draft used load_code/store_code — the standalone 6-ins
   a64Data form with its own in_bounds+aligned hypotheses — which is NOT the no-check body form; corrected here.) *)
Definition fcode_def:
  fcode ins =
    case ins of
    | Li a imm => li_code (vreg a) (sw2sw imm)
    | Mov a b => mov_code a b
    | Ext f a b => [ext_ins f a b]
    | Alu f a b c => THE (alu_code f a b c)
    | Load wd a b imm => addr_code b imm ++ [load_ins wd a (ea_reg b imm)]
    | Store wd a b imm => addr_code b imm ++ [store_ins wd a (ea_reg b imm)]
    | _ => []
End

(* The VM state with registers and memory rm (ntlLoop's eff acts on (regs,mem)). *)
Definition with_rm_def:
  with_rm (s : state) rm = s with <| regs := FST rm ; mem := SND rm |>
End

Theorem with_rm_same[local]:
  with_rm s (s.regs, s.mem) = s
Proof
  simp [with_rm_def, state_component_equality]
QED

Theorem with_rm_rm[local]:
  with_rm (with_rm s x) y = with_rm s y
Proof
  simp [with_rm_def, state_component_equality]
QED

(* with_rm collapses to ntl's set_r (reg write, memory kept) or a plain memory update. *)
Theorem with_rm_set_r[local]:
  with_rm s (set_reg s.regs a v, s.mem) = set_r s a v
Proof
  simp [with_rm_def, set_r_def, state_component_equality]
QED

Theorem with_rm_mem[local]:
  with_rm s (s.regs, m) = s with mem := m
Proof
  simp [with_rm_def, state_component_equality]
QED

(* PC advance for an fcode of length (k+1): one word after the addr_code prefix of length k. Pure word
   arithmetic, proved on a minimal goal so no simp runs over the big per-case context (addr_code stays folded). *)
Theorem pc_step4[local]:
  !(pc:word64) n. pc + n2w (4 * n) + 4w = n2w (4 * (n + 1)) + pc
Proof
  rpt gen_tac >>
  `4 * (n + 1) = 4 * n + 4` by DECIDE_TAC >>
  asm_rewrite_tac [GSYM wordsTheory.word_add_n2w] >>
  metis_tac [wordsTheory.WORD_ADD_ASSOC, wordsTheory.WORD_ADD_COMM]
QED

(* One body instruction, no charge and no bounds check: from a64_rel and its fcode in memory, with its access (if any)
   in bounds (acc_ok — supplied for every trip by ntlLoop$guard_access from range_ok), it runs to a64_rel of
   with_rm s (eff (s.regs, s.mem) ins), the PC advanced by its 4-byte-per-word length. ms.PC counts bytes; at base h =
   base + 4h (a64Ins$at_def). Loads/stores: addr_correct then a64Check's bare load_at/store_at (a64_rel level, in-bounds
   their only numeric hypothesis, alignment internal). *)
Theorem fast_ins:
  fok ins /\ acc_ok p (s.regs, s.mem) ins /\ a64_rel cx p s ms /\ code_at ms.MEM ms.PC (fcode ins) ==>
  ?ms'. RTC a64_next ms ms' /\ out cx p ms ms' /\ ms'.PC = ms.PC + n2w (4 * LENGTH (fcode ins)) /\
        a64_rel cx p (with_rm s (eff (s.regs, s.mem) ins)) ms'
Proof
  strip_tac >>
  `a64_regs s ms /\ a64_ok ms` by fs [a64_rel_def, a64_st_def] >>
  Cases_on `ins` >> fs [fok_def]
  >~ [`Li a imm`]
  >- (fs [fcode_def, eff_def] >> drule_all li_correct >> strip_tac >> qexists_tac `ms'` >>
      `ms'.MEM = ms.MEM` by fs [a64_keeps_def] >> rpt conj_tac
      >- (irule arithmeticTheory.NRC_RTC >> goal_assum drule)
      >- simp [out_same]
      >- (asm_rewrite_tac [] >> simp [li_code_def])
      >> simp [with_rm_set_r] >> metis_tac [rel_keeps])
  >~ [`Mov a b`]
  >- (fs [fcode_def, eff_def] >> drule_all mov_correct >> strip_tac >> qexists_tac `ms'` >>
      `ms'.MEM = ms.MEM` by fs [a64_keeps_def] >> rpt conj_tac
      >- (irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [])
      >- simp [out_same]
      >- (asm_rewrite_tac [] >> simp [mov_code_def])
      >> simp [with_rm_set_r] >> metis_tac [rel_keeps])
  >~ [`Ext f a b`]
  >- (fs [fcode_def, eff_def] >> drule_all ext_correct >> strip_tac >> qexists_tac `ms'` >> rpt conj_tac
      >- asm_rewrite_tac []
      >- simp [out_same]
      >- (asm_rewrite_tac [] >> simp [])
      >> simp [with_rm_set_r] >> asm_rewrite_tac [])
  >~ [`Alu g a b c`]
  >- (`?is. alu_code g a b c = SOME is` by (Cases_on `alu_code g a b c` >> fs []) >>
      fs [fcode_def, eff_def] >> drule alu_code_correct >> rpt (disch_then drule) >> strip_tac >> qexists_tac `ms'` >>
      `ms'.MEM = ms.MEM` by fs [a64_keeps_def] >> rpt conj_tac
      >- (irule arithmeticTheory.NRC_RTC >> goal_assum drule)
      >- simp [out_same]
      >- (asm_rewrite_tac [] >> simp [])
      >> simp [with_rm_set_r] >> metis_tac [rel_keeps])
  >~ [`Load wd a b imm`]
  >- (fs [fcode_def, eff_def, acc_ok_def] >>
      qpat_x_assum `code_at _ _ _` mp_tac >> simp_tac std_ss [code_at_append, code_at_def] >> strip_tac >>
      drule_all addr_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
      `a64_rel cx p s ms1` by (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac []) >>
      `ms1.MEM = ms.MEM` by fs [a64_same_def] >>
      `ea_reg b imm <> 31w` by fs [ea_reg_not] >>
      `w2n (ms1.REG (ea_reg b imm)) + width_bytes wd <= p.mem_size` by (asm_rewrite_tac [] >> fs [in_bounds_def]) >>
      `word_at ms1.MEM ms1.PC (enc (load_ins wd a (ea_reg b imm)))` by asm_rewrite_tac [] >>
      mp_tac (Q.INST [`ms` |-> `ms1`, `r` |-> `ea_reg b imm`] load_at_correct) >> impl_tac >- asm_rewrite_tac [] >>
      disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- (irule out_same >> asm_rewrite_tac [])
      >- (asm_rewrite_tac [] >> rewrite_tac [pc_step4])
      >> `w2n (ms1.REG (ea_reg b imm)) = w2n (s.regs b + sw2sw imm)` by asm_rewrite_tac [] >>
         fs [with_rm_set_r])
  >~ [`Store wd a b imm`]
  >- (fs [fcode_def, eff_def, acc_ok_def] >>
      qpat_x_assum `code_at _ _ _` mp_tac >> simp_tac std_ss [code_at_append, code_at_def] >> strip_tac >>
      drule_all addr_correct >> disch_then (qx_choose_then `ms1` strip_assume_tac) >>
      `a64_rel cx p s ms1` by (irule rel_same >> qexists_tac `ms` >> asm_rewrite_tac []) >>
      `ms1.MEM = ms.MEM /\ ms1.REG 1w = ms.REG 1w` by fs [a64_same_def] >>
      `ms.REG 1w = cx.cx_m` by fs [a64_rel_def, a64_st_def] >>
      `ea_reg b imm <> 31w` by fs [ea_reg_not] >>
      `w2n (ms1.REG (ea_reg b imm)) + width_bytes wd <= p.mem_size` by (asm_rewrite_tac [] >> fs [in_bounds_def]) >>
      `word_at ms1.MEM ms1.PC (enc (store_ins wd a (ea_reg b imm)))` by asm_rewrite_tac [] >>
      mp_tac (Q.INST [`ms` |-> `ms1`, `r` |-> `ea_reg b imm`] store_at_correct) >> impl_tac >- asm_rewrite_tac [] >>
      disch_then (qx_choose_then `ms2` strip_assume_tac) >> qexists_tac `ms2` >> rpt conj_tac
      >- (irule rtc_trans >> qexists_tac `ms1` >> asm_rewrite_tac [])
      >- (rewrite_tac [out_def, in_im_def] >> fs [in_mem_def])
      >- (asm_rewrite_tac [] >> rewrite_tac [pc_step4])
      >> `w2n (ms1.REG (ea_reg b imm)) = w2n (s.regs b + sw2sw imm)` by asm_rewrite_tac [] >>
         fs [with_rm_mem])
  >~ [`Jmp t`] >- (fs [fcode_def, eff_def] >> qexists_tac `ms` >> simp [out_def, with_rm_same, relationTheory.RTC_REFL])
  >~ [`Bnz c t`] >- (fs [fcode_def, eff_def] >> qexists_tac `ms` >> simp [out_def, with_rm_same, relationTheory.RTC_REFL])
QED

(* PORT PENDING — fast_seq: FOLDL of fast_ins over a straight-line run. a64 idiom carries words_at ms.MEM base ws +
   sub_at (like a64Block$body_correct), re-deriving code_at per step via code_of_sub and words_at across out via
   words_out, so stores keep the code image. Written next, once fast_ins is green. *)

(* ======================================================================================================
   2. The guard's code  (a64 instruction forms; cond codes ne=1w, hs=2w, lo=3w)
   ====================================================================================================== *)

(* Pieces of straight-line a64 code, or a conditional branch to the fallback f.
   GB is : a straight-line block.  GNE/GHS/GLO : branch to f when, respectively, Z clear / unsigned >= / unsigned <. *)
Datatype:
  gp = GB (instruction list) | GNE | GHS | GLO
End

Definition gcond_def:
  gcond GNE = 1w /\ gcond GHS = 2w /\ gcond GLO = 3w /\ gcond (GB is) = 14w (* AL, unused: GB never branches *)
End

(* A straight-line GB is its own length; each conditional branch is one word. *)
Definition glen_def:
  glen (GB is) = LENGTH is /\ glen GNE = 1n /\ glen GHS = 1 /\ glen GLO = 1
End

Definition plen_def:
  plen ps = SUM (MAP glen ps)
End

(* Lay the guard out at word offset a, every conditional branch targeting the fallback word f (off19 relative). *)
Definition lay_def:
  lay a f [] = [] /\
  lay a f (g :: ps) =
    (case g of
       GB is => is
     | _ => [Branch (BranchConditional (off19 (n2w f - n2w (a + 1)), gcond g))]) ++ lay (a + glen g) f ps
End

Theorem lay_len:
  !ps a f. LENGTH (lay a f ps) = plen ps
Proof
  Induct >> simp [lay_def, plen_def] >> Cases >> simp [glen_def, gcond_def, GSYM plen_def]
QED

Theorem lay_append:
  !A B a. lay a f (A ++ B) = lay a f A ++ lay (a + plen A) f B
Proof
  Induct >> simp [lay_def, plen_def] >> Cases >> simp [GSYM plen_def, arithmeticTheory.ADD_ASSOC]
QED

(* x16 := n - i : sub x16, xln, xli  (AddSubShiftedRegister, sub, into scratch x16). *)
Definition nt_code_def:
  nt_code l = [Data (AddSubShiftedRegister@64 (1w, T, F, ShiftType_LSL, vreg l.li, 0w, vreg l.ln, 16w))]
End

(* The step is 1 (cmpi_code x?, 1, b.ne f); i is below n (cmp xli, xln; b.hs f). *)
Definition g_head_def:
  g_head l =
    [GB (li2_code 16w 1w ++ [Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, 16w, 0w, vreg l.ls, 31w))]); GNE;
     GB [Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, vreg l.ln, 0w, vreg l.li, 31w))]; GHS]
End

(* The check entry's width is a byte count (ntlLoop's acc_of stores width_bytes wd); map it back to the width
   descriptor for lim_reg.  ck_ok keeps n in {1,2,4,8}, so the else (W64) is the n = 8 case. *)
Definition wd_of_def:
  wd_of (n:num) = if n = 1 then W8 else if n = 2 then W16 else if n = 4 then W32 else W64
End

(* One access, over all the trips (ntlLoop's `checks` entry (b, eo, d, imm, n)):
   x17 := base + (nt - 1 + d) * step + imm with no overflow (umulh = 0, carries clear), then compare with the width's
   limit (a64's lim_reg) and branch to f when >= it.  nt is recomputed into x16 by nt_code. VERIFY on build: the exact
   umulh-overflow and add-carry encodings and their cond codes against a64Step's step_umulh / step_adds. *)
Definition g_chk_def:
  g_chk l (b, eo, d, im, n) =
    (case eo of
       NONE => [GB [Data (LogicalShiftedRegister@64 (1w, LogicalOp_ORR, F, F, ShiftType_LSL, 0, vreg b, 31w, 17w))]] (* x17 := base (orr) *)
     | SOME e =>
         [GB (nt_code l ++
              (if d then [] else [Data (AddSubImmediate@64 (1w, T, F, 1w, 16w, 16w))]) ++   (* x16 := nt - 1 + d *)
              [Data (MultiplyAddSub@64 (1w, F, 16w, 31w, vreg e, 17w));                      (* x17 := x16 * step *)
               Data (MultiplyHigh (F, 16w, vreg e, 16w))]);                                  (* umulh overflow into x16 *)
          GNE;                                                                               (* overflow: fall back *)
          GB [Data (AddSubShiftedRegister@64 (1w, F, T, ShiftType_LSL, vreg b, 0w, 17w, 17w))]; GLO]) ++ (* x17 += base, carry *)
    [GB (li2_code 16w (n2w im) ++ [Data (AddSubShiftedRegister@64 (1w, F, T, ShiftType_LSL, 16w, 0w, 17w, 17w))]); GLO;
     GB [Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, lim_reg (wd_of n), 0w, 17w, 31w))]; GHS]
End

(* The fuel for nt trips of L instructions, taken at once: x16 := nt * L (no overflow), cmp x15 (fuel), x16; b.lo f;
   then subtract: x15 := x15 - x16. *)
Definition g_fuel_def:
  g_fuel l L =
    [GB (nt_code l ++ [Data (MoveWide@64 (1w, MoveWideOp_Z, 0w, n2w L, 17w));
                       Data (MultiplyAddSub@64 (1w, F, 16w, 31w, 17w, 16w));
                       Data (MultiplyHigh (F, 17w, 16w, 17w))]); GNE;
     GB [Data (AddSubShiftedRegister@64 (1w, T, T, ShiftType_LSL, 16w, 0w, 15w, 31w))]; GLO;
     GB [Data (AddSubShiftedRegister@64 (1w, T, F, ShiftType_LSL, 16w, 0w, 15w, 15w))]]
End

Definition guard_ps_def:
  guard_ps l cks L = g_head l ++ FLAT (MAP (g_chk l) cks) ++ g_fuel l L
End

(* ======================================================================================================
   3. The static recogniser  (NTL-level; copied verbatim from x64Loop / ntlLoop — no backend here)
   ====================================================================================================== *)

Definition adds_def:
  adds is = FLAT (MAP (\i. case i of Alu Add a b e => if a = b then [(a, e)] else [] | _ => []) is)
End

Definition find_lp_def:
  find_lp is c =
    let ks = FILTER (\k. wr (EL k is) = SOME c) (COUNT_LIST (LENGTH is)) in
      if ks = [] then NONE
      else case EL (LAST ks) is of
           | Alu Ltu c' x y =>
               (let ind = FILTER (\xe. ind_ok is (FST xe) (SND xe)) (adds is) in
                  case ALOOKUP ind x of
                  | SOME e => SOME <| li := x ; ls := e ; ln := y ; lc := c ; lk := LAST ks ; lind := ind |>
                  | NONE => NONE)
           | _ => NONE
End

(* What the a64 guard needs of a check: base below 16, immediate below 2^31, step below 16, width 1/2/4/8. *)
Definition ck_ok_def:
  ck_ok ((b, eo, d, im, n) : num # num option # bool # num # num) <=>
    b < 16 /\ im < 2 ** 31 /\ (case eo of NONE => T | SOME e => e < 16) /\ (n = 1 \/ n = 2 \/ n = 4 \/ n = 8)
End

Definition lp_ok_def:
  lp_ok p qs i l <=>
    ntlLoop$chain p qs i l.lc /\ HD qs = i /\ loop_ok (MAP (ins_at p) qs) l /\ EVERY fok (MAP (ins_at p) qs) /\
    l.li < 16 /\ l.ls < 16 /\ l.ln < 16 /\ l.lc < 16 /\ LENGTH qs < 2 ** 31 /\
    EVERY ck_ok (checks l.lind [] (MAP (ins_at p) qs))
End

(* The loop at pc i, if the block's path is one: it ends in a bnz back to i. *)
Definition loop_at_def:
  loop_at p cov i =
    let qs = path p (MIN (cov i) 4095) i in
      if qs = [] then NONE
      else case fetch p (LAST qs) of
           | SOME (Bnz c t) =>
               if t <> i then NONE
               else (case find_lp (MAP (ins_at p) qs) c of
                     | SOME l => if lp_ok p qs i l then SOME (qs, l) else NONE
                     | NONE => NONE)
           | _ => NONE
End

(* ======================================================================================================
   4. The block
   ====================================================================================================== *)

(* At h: the guard, falling back to f; the trips, from q (fcode of each body ins, then the bnz back to q, or out to the
   exit block loc (LAST qs + 1)); then the ordinary a64 block at f.  a64 branch_code a d1 d2 = cbnz xa d1 ; b d2. *)
Definition lblock_def:
  lblock nr loc lk cov p h i =
    case loop_at p cov i of
    | NONE => block nr loc lk cov p h i
    | SOME (qs, l) =>
        let is = MAP (ins_at p) qs in
        let g = guard_ps l (checks l.lind [] is) (LENGTH qs) in
        let q = h + plen g in
        let fcs = FLAT (MAP fcode is) in
        let f = q + LENGTH fcs + 2 in
          lay h f g ++ fcs ++
          branch_code l.lc (n2w q - n2w (q + LENGTH fcs)) (n2w (loc (LAST qs + 1)) - n2w f) ++
          block nr loc lk cov p f i
End

(* ======================================================================================================
   5. The short lemmas  (ported; UNBUILT)
   ====================================================================================================== *)

(* Every instruction costs 1, so a trip's cost is its length (the machine's opcode_cost is 1 for all). *)
Theorem trip_cost_len:
  trip_cost p qs = LENGTH qs
Proof
  `!i. step_cost p i = 1` by (rw [step_cost_def] >> CASE_TAC >> simp [cost_def, opcode_cost_def]) >>
  simp [trip_cost_def] >> Induct_on `qs` >> simp []
QED

Theorem chain_last:
  !p qs h c. chain p qs h c ==> LAST qs + 1 < p.code_len
Proof
  ho_match_mp_tac ntlLoopTheory.chain_ind >> rw [ntlLoopTheory.chain_def] >> fs [listTheory.LAST_DEF]
QED

Theorem loop_at_ok:
  loop_at p cov i = SOME (qs, l) ==> lp_ok p qs i l
Proof
  rw [loop_at_def] >> gvs [AllCaseEqs ()]
QED

Theorem lblock_none:
  loop_at p cov i = NONE ==> lblock nr loc lk cov p h i = block nr loc lk cov p h i
Proof
  simp [lblock_def]
QED

(* The length does not depend on where the code is laid (needed, as for a64Block's block_len, to place blocks). *)
Theorem lblock_len:
  LENGTH (lblock nr loc lk cov p h i) = LENGTH (lblock nr (K 0) lk cov p 0 i)
Proof
  simp [lblock_def] >> CASE_TAC >- MATCH_ACCEPT_TAC block_len >>
  PairCases_on `x` >> simp [lay_len, branch_code_def] >> ONCE_REWRITE_TAC [block_len] >> REFL_TAC
QED

(* ======================================================================================================
   6. lblock_correct  (the goal — PORT PENDING)
   ====================================================================================================== *)

(* PORT PLAN for the proof body, in the a64 idiom (a64Block path_post / arrive / hand / body_correct — NOT x64's RTC
   `reach` + SML-probe tactics, which are x64_state-specific; a64 composes RTC a64_next through a64_same/a64_keeps).

   The target shape is a64Block$path_post:
     path_post fo host cx p base loc s w ms strict <=>
       ?j s' ms'. RTC a64_next ms ms' /\ out cx p ms ms' /\ run fo host j p s w = (s', w) /\
                  ((strict ==> 0 < j) /\ arrive cx p base loc s' ms' \/ hand cx p base s' ms')
   i.e. exactly block_correct's conclusion. On the fast path j = nt * LENGTH qs (the trips); on the fallback the whole
   obligation IS `block nr loc lk cov p f i`, so a64Block$block_correct discharges it verbatim.

   (a) Running the guard (chk_run, chks_run — a64 style: RTC a64_next, step by step through a64Step$step_* with
       a64_same carried by same_trans).  From a64_rel at the guard head h, the machine either reaches the fallback f
       with the VM state unchanged (a64_rel cx p s, a64_same ms), or reaches q (= h + plen g) having established, from
       the entry regs, the four guard facts of ntlLoop$guard_ok:
         l.ls (step) = 1,  l.li <+ l.ln,  range_ok p s.regs nt (checks l.lind [] is),  nt * LENGTH qs <= s.fuel,
       with fuel already cut by nt * LENGTH qs (g_fuel's subs), x16/x17 scratch only, every VM reg intact, a64_rel held.
       Per-piece: g_head via step_movz/step_cmpi/step_subsi(cmp)/step_bcond; g_chk via step_subs/step_mul/step_umulh/
       step_movw/step_cmp/step_bcond (the umulh-overflow + add-carry checks — VERIFY encodings on build); g_fuel via
       step_mul/step_umulh/step_cmp/step_subs. The arithmetic side-facts (no overflow, w2n of sub) are the a64Step
       flag defs (sub_flags_def, mulhu_extract) — ntlLoop-independent.

   (b) fast_loop: from a64_rel at q with the guard facts, the fast body (fcs ++ the cbnz/b back, a64Check$branch_code
       l.lc) runs the loop's nt trips. Each trip = fast_seq over `is` (no charge, no check) then the native branch
       taken back to q; by induction on nt using fast_seq and ntlLoop$trips_def. After the last trip the branch falls
       through to `b (loc (LAST qs + 1))`. ntlLoop$guard_run is discharged here on the machine side:
         FST (run fo host (nt * LENGTH qs) p s w) = the nt-trip state (its regs/mem = FOLDL eff .. over the trips).

   (c) fuel_run / lblock_at_correct: compose (a)+(b). Fast path: a64_rel of the nt-trip state at loc (LAST qs + 1) with
       fuel cut by exactly nt * LENGTH qs; guard_run gives run fo host (nt * LENGTH qs) p s w = (that state, w); so
       path_post holds with j = nt * LENGTH qs > 0, arrive-disjunct. Fallback path: control at `block ... f i`, close
       by block_correct (fuel/traps exactly where run stops) — no new obligation. Assemble with the same size/low_base
       hypotheses block_correct carries.

   (d) lblock_correct: the loop_at = SOME case of (c); the loop_at = NONE case is lblock_none + block_correct. Same
       statement as block_correct with `lblock` for `block`, so a64Run composes it exactly as it composes block_correct;
       the only a64Run change is to call lblock at loop heads (a64RunScript wiring, deferred until the SIMD branch lands
       and runtime-speed OKs the a64Run/nftr diff).

   Dependencies (all proved, no oracle): ntlLoop$guard_ok, guard_run, guard_access, trips_test; a64 fast_ins/fast_seq
   (above); a64Step step_* (step_subs, step_cmp, step_cmpi, step_mul, step_umulh, step_movz/movw, step_bcond, step_b,
   step_br — all present; any gap is a short arm8_stepLib lemma); a64Block body_correct/block_correct/path_post/
   arrive/hand/step_ins; a64Check branch_correct/goto_correct (the back-branch and exit). a64Check charge/refund are
   NOT on the fast path (the guard replaces the per-block charge) but ARE used by the fallback block, unchanged.

   Effort: a ~1000-line proof body, comparable to x64LoopScript's but re-expressed in a64's idiom. Build-and-iterate. *)

(* The goal, stated for reference (a64Block's path_post, exactly as block_correct yields). Left as a comment, not a
   live theorem, so this scaffold carries NO cheat and NO unproved QED: it is discharged in the build-and-iterate phase
   per the plan above, once ntlLoop is on main and the a64 chain is built.

   Theorem lblock_correct:
     s.stat = Running /\ s.pc < p.code_len /\ a64_rel cx p s ms /\ ms.PC = at base (loc s.pc) /\
     words_at ms.MEM base ws /\ code_safe cx p base ws /\ low_base base /\
     sub_at ws (loc s.pc) (MAP enc (lblock nr loc lk cov p (loc s.pc) s.pc)) /\
     LENGTH (lblock nr (K 0) lk cov p 0 s.pc) < 2 ** 18 /\
     loc s.pc + LENGTH (lblock nr (K 0) lk cov p 0 s.pc) < 2 ** 25 /\
     p.code_len < 2 ** 25 /\ (!i. i < p.code_len ==> loc i < 2 ** 25) /\
     (nr ==> loc s.pc + LENGTH (lblock nr (K 0) lk cov p 0 s.pc) < 2 ** 18 /\ !i. i < p.code_len ==> loc i < 2 ** 18) ==>
     path_post fo host cx p base loc s w ms T
*)

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("with_rm_same", with_rm_same), ("with_rm_rm", with_rm_rm), ("with_rm_set_r", with_rm_set_r),
           ("with_rm_mem", with_rm_mem), ("pc_step4", pc_step4), ("fast_ins", fast_ins), ("lay_len", lay_len),
           ("lay_append", lay_append), ("trip_cost_len", trip_cost_len), ("chain_last", chain_last),
           ("loop_at_ok", loop_at_ok), ("lblock_none", lblock_none), ("lblock_len", lblock_len)];
