(* The translator on ARMv6K (docs/design/translator-armv6k.md): the code of one instruction's operations, and one lemma for all of
   them, as backend B's a64InsScript.sml.

   ins_code is every instruction the backend translates, less its fuel charge and its exit. Positions are counted in instructions from
   the start of the code: h is where this code starts, and c where the hand-over for the same instruction does, always further on.
   ins_correct: the code ends after itself with the state the operations leave, or at the hand-over with the state it started from. *)
Theory arm32Ins
Ancestors
  machine ntl arm32Step arm32Ops arm32Check arm32Mem arm32Exit
Libs
  wordsLib blastLib

val _ = augment_srw_ss [rewrites [combinTheory.APPLY_UPDATE_THM]];

fun at_rel_k k = SIMP_RULE std_ss [] (Q.SPEC [QUOTE (Int.toString k)] at_rel);

(* ---- Which instructions, and their code ---- *)

(* n is the code's length, i the pc. The last instruction, when it would fall off the end, and a jump to outside the code are handed
   over, and so is everything that stops, calls the host or uses floats, the checked cadd, csub and cmul, mulhu, and the divisions,
   which ARMv6K has no instruction for. *)
Definition ok_ins_def:
  ok_ins n i ins <=>
    case ins of
    | Li a imm => a < 16 /\ i + 1 < n
    | Mov a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Ext f a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n /\ alu_code f a b c <> NONE
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ i + 1 < n
    | Load wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Store wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Jmp t => t < n
    | Bnz a t => a < 16 /\ t < n /\ i + 1 < n
    | Jal a t => a < 16 /\ t < n /\ i + 1 < 2147483648
    | Jr a => a < 16
    | _ => F
End

(* An access's guard: the bounds check, then the alignment test, both to c. *)
Definition guard_at_def:
  guard_at h c wd b imm = check_code b imm wd (rel24 (h + 10) c) ++ align_code wd (rel24 (h + 12) c)
End

Definition ins_code_def:
  ins_code h c (i : num) ins =
    case ins of
    | Li a imm => li_code a imm
    | Mov a b => mov_code a b
    | Ext f a b => ext_code f a b
    | Alu f a b d => THE (alu_code f a b d)
    | Sel a b c' d => sel_code a b c' d
    | Load wd a b imm => guard_at h c wd b imm ++ load_code wd a
    | Store wd a b imm => guard_at h c wd b imm ++ store_code wd a
    | Jal a t => li_code a (n2w (i + 1))
    | _ => []
End

(* ---- What the code may write ---- *)

(* The instance's memory, by its fixed place, and the register block: what else is left as it was. *)
Definition in_im_def:
  in_im cx (p : prog) (z : word32) <=> w2n (z - cx.cx_m) < p.mem_size \/ in_block cx.cx_r z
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
    ?ms'. RTC arm32_next ms ms' /\ out cx p ms ms' /\
          ((?s1. nops_eval fo host p ops s (w : 'w) = (INL s1, w) /\ arm32_rel cx p s1 ms' /\ ms'.REG RName_PC = at base e) \/
           (arm32_rel cx p s ms' /\ ms'.REG RName_PC = at base c))
End

val ops_ss = [nops_eval_def, nop_eval_def, LET_THM];

Theorem post_hand[local]:
  RTC arm32_next ms ms' /\ arm32_st cx p s ms' /\ arm32_rel cx p s ms /\ fuel_of ms' = fuel_of ms /\ ms'.MEM = ms.MEM /\
  ms'.REG RName_PC = at base c ==>
  ins_post fo host cx p s w ops base e c ms
Proof
  rw [ins_post_def] >> qexists_tac `ms'` >> fs [arm32_rel_def, out_same]
QED

(* An operation's code that writes VM register a. *)
Theorem data_post[local]:
  arm32_rel cx p s ms /\ ms.REG RName_PC = at base h /\
  NRC arm32_next k ms ms' /\ ms'.REG RName_PC = ms.REG RName_PC + n2w (4 * k) /\
  arm32_keeps (ms.REG RName_4usr) ms ms' /\ regs_at ms'.MEM (ms.REG RName_4usr) (set_reg s.regs a v) /\
  nops_eval fo host p ops s w = (INL (set_r s a v), w) ==>
  ins_post fo host cx p s w ops base (h + k) c ms
Proof
  strip_tac >> `arm32_st cx p s ms /\ s.fuel < dimword (:64) /\ fuel_of ms = n2w s.fuel` by fs [arm32_rel_def] >>
  mp_tac (Q.INST [`r` |-> `set_reg s.regs a v`] st_keeps) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  rewrite_tac [ins_post_def] >> qexists_tac `ms'` >> rpt conj_tac
  >- metis_tac [arithmeticTheory.NRC_RTC]
  >- (rw [out_def, in_im_def] >> `ms.REG RName_4usr = cx.cx_r` by fs [arm32_st_def] >> fs [arm32_keeps_def])
  >> disj1_tac >> qexists_tac `set_r s a v` >> asm_rewrite_tac [] >>
  fs [arm32_rel_def, set_r_def, at_add]
QED

val data_hyps = `arm32_ok ms /\ regs_at ms.MEM (ms.REG RName_4usr) s.regs /\ aligned 2 (ms.REG RName_4usr)`
  by fs [arm32_rel_def, arm32_st_def];

Theorem li_post[local]:
  a < 16 /\ arm32_rel cx p s ms /\ ms.REG RName_PC = at base h /\ code_at ms.MEM (ms.REG RName_PC) (li_code a imm) /\
  nops_eval fo host p ops s w = (INL (set_r s a (sw2sw imm)), w) ==>
  ins_post fo host cx p s w ops base (h + LENGTH (li_code a imm)) c ms
Proof
  strip_tac >> data_hyps >>
  mp_tac (Q.SPECL [`ms`, `s`, `a`, `0`] li_correct) >> impl_tac >- simp [] >> strip_tac >>
  match_mp_tac (Q.INST [`k` |-> `LENGTH (li_code a imm)`, `v` |-> `sw2sw (imm : word32) : word64`] data_post) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem mov_post[local]:
  a < 16 /\ b < 16 /\ arm32_rel cx p s ms /\ ms.REG RName_PC = at base h /\ code_at ms.MEM (ms.REG RName_PC) (mov_code a b) ==>
  ins_post fo host cx p s w [NMov a b] base (h + LENGTH (mov_code a b)) c ms
Proof
  strip_tac >> data_hyps >> drule_all mov_correct >> strip_tac >>
  match_mp_tac (Q.INST [`k` |-> `LENGTH (mov_code a b)`, `v` |-> `(s : state).regs b`] data_post) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp_tac (srw_ss()) ops_ss
QED

Theorem ext_post[local]:
  a < 16 /\ b < 16 /\ arm32_rel cx p s ms /\ ms.REG RName_PC = at base h /\ code_at ms.MEM (ms.REG RName_PC) (ext_code f a b) ==>
  ins_post fo host cx p s w [NExt f a b] base (h + LENGTH (ext_code f a b)) c ms
Proof
  strip_tac >> data_hyps >> drule_all ext_code_correct >> strip_tac >>
  match_mp_tac (Q.INST [`k` |-> `LENGTH (ext_code f a b)`, `v` |-> `ext_eval f ((s : state).regs b)`] data_post) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp_tac (srw_ss()) ops_ss
QED

Theorem alu_post[local]:
  a < 16 /\ b < 16 /\ d < 16 /\ arm32_rel cx p s ms /\ ms.REG RName_PC = at base h /\ IS_SOME (alu_code f a b d) /\
  code_at ms.MEM (ms.REG RName_PC) (THE (alu_code f a b d)) ==>
  ins_post fo host cx p s w [NAlu f a b d] base (h + LENGTH (THE (alu_code f a b d))) c ms
Proof
  strip_tac >> data_hyps >> mp_tac (Q.SPECL [`f`, `a`, `b`, `d`, `ms`, `s`] alu_code_correct) >>
  impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  match_mp_tac (Q.INST [`k` |-> `LENGTH (THE (alu_code f a b d))`, `v` |-> `alu_eval f ((s : state).regs b) (s.regs d)`] data_post) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp_tac (srw_ss()) ops_ss
QED

Theorem sel_post[local]:
  a < 16 /\ b < 16 /\ d < 16 /\ e < 16 /\ arm32_rel cx p s ms /\ ms.REG RName_PC = at base h /\
  code_at ms.MEM (ms.REG RName_PC) (sel_code a b d e) ==>
  ins_post fo host cx p s w [NSel a b d e] base (h + LENGTH (sel_code a b d e)) c ms
Proof
  strip_tac >> data_hyps >> drule_all sel_correct >> strip_tac >>
  match_mp_tac (Q.INST [`k` |-> `LENGTH (sel_code a b d e)`,
                        `v` |-> `if (s : state).regs b <> 0w then s.regs d else s.regs e`] data_post) >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp_tac (srw_ss()) ops_ss
QED

(* ---- An access's guard ---- *)

Theorem lo_w2n[local]:
  !v : word64. ((31 >< 0) v : word32) = n2w (w2n v)
Proof
  rewrite_tac [GSYM wordsTheory.w2w_def] >> BBLAST_TAC
QED

Theorem al_mod[local]:
  x < 4294967296 ==> (aligned k (n2w x : word32) <=> x MOD 2 ** k = 0)
Proof
  simp [alignmentTheory.aligned_w2n]
QED

Theorem width_wlog[local]:
  !wd. width_bytes wd = 2 ** wlog wd
Proof
  Cases >> simp [width_bytes_def, wlog_def]
QED

Theorem align_correct:
  !wd ms. arm32_st cx p s ms /\ code_at ms.MEM (ms.REG RName_PC) (align_code wd w) ==>
  ?ms'. NRC arm32_next (LENGTH (align_code wd w)) ms ms' /\ arm32_st cx p s ms' /\ ms'.MEM = ms.MEM /\
        fuel_of ms' = fuel_of ms /\ ms'.REG RName_12usr = ms.REG RName_12usr /\
        ms'.REG RName_PC = if aligned (wlog wd) (ms.REG RName_12usr) then ms.REG RName_PC + n2w (4 * LENGTH (align_code wd w))
                           else ms.REG RName_PC + (sw2sw w : word32) << 2 + 12w
Proof
  Cases >> rpt strip_tac
  >- (qexists_tac `ms` >> simp [align_code_def, wlog_def, alignmentTheory.aligned_0])
  >> FIRST (map (fn th => drule_all th >> strip_tac >> qexists_tac `ms'` >> fs [align_code_def] >> NO_TAC)
                [align16_correct, align32_correct, align64_correct])
QED

Theorem guard_len:
  LENGTH (guard_at h c wd b imm) = 11 + LENGTH (align_code wd (rel24 (h + 12) c)) /\
  LENGTH (align_code wd x) <= 2
Proof
  Cases_on `wd` >> simp [guard_at_def, check_code_def, align_code_def]
QED

(* The guard: on past itself with the address in r12 when the access is in bounds and aligned, else to the hand-over. *)
Theorem guard_correct:
  b < 16 /\ arm32_st cx p s ms /\ ms.REG RName_PC = at base h /\ code_at ms.MEM (ms.REG RName_PC) (guard_at h c wd b imm) /\
  h + LENGTH (guard_at h c wd b imm) <= c /\ c < 4194304 ==>
  ?ms'. RTC arm32_next ms ms' /\ arm32_st cx p s ms' /\ ms'.MEM = ms.MEM /\ fuel_of ms' = fuel_of ms /\
        (in_bounds p (ea s b imm) (width_bytes wd) /\ ea s b imm MOD width_bytes wd = 0 ==>
         ms'.REG RName_PC = at base (h + LENGTH (guard_at h c wd b imm)) /\ ms'.REG RName_12usr = n2w (ea s b imm)) /\
        (~(in_bounds p (ea s b imm) (width_bytes wd) /\ ea s b imm MOD width_bytes wd = 0) ==> ms'.REG RName_PC = at base c)
Proof
  strip_tac >> qpat_x_assum `code_at _ _ _` mp_tac >> rewrite_tac [guard_at_def, code_at_append] >> strip_tac >>
  `LENGTH (check_code b imm wd (rel24 (h + 10) c)) = 11` by simp [check_code_def] >>
  `h + 11 <= c` by (qpat_x_assum `h + _ <= c` mp_tac >> rewrite_tac [guard_len] >> decide_tac) >>
  drule_all check_correct >> strip_tac >>
  `at base h + (sw2sw (rel24 (h + 10) c) : word32) << 2 + 48w = at base c`
    by (mp_tac (Q.INST [`t` |-> `c`] (at_rel_k 10)) >> impl_tac >- decide_tac >> simp []) >>
  `p.mem_size + 1 < dimword (:32)` by fs [arm32_st_def] >>
  reverse (Cases_on `in_bounds p (ea s b imm) (width_bytes wd)`)
  >- (qexists_tac `ms'` >> asm_rewrite_tac [] >> rpt conj_tac
      >- metis_tac [arithmeticTheory.NRC_RTC]
      >> qpat_x_assum `ms'.REG RName_PC = _` mp_tac >> fs [in_bounds_def, ea_def]) >>
  `w2n (s.regs b + sw2sw imm) + width_bytes wd <= p.mem_size` by fs [in_bounds_def, ea_def] >>
  `ea s b imm < 4294967296` by (fs [ea_def] >> decide_tac) >>
  `ms'.REG RName_PC = at base (h + 11)` by (qpat_x_assum `ms'.REG RName_PC = _` mp_tac >> asm_simp_tac std_ss [GSYM at_add]) >>
  `ms'.REG RName_12usr = n2w (ea s b imm)` by asm_rewrite_tac [lo_w2n, ea_def] >>
  `code_at ms'.MEM (ms'.REG RName_PC) (align_code wd (rel24 (h + 12) c))`
    by (qpat_x_assum `code_at _ (_ + _) (align_code _ _)` mp_tac >> asm_rewrite_tac [at_add]) >>
  drule_all align_correct >> strip_tac >>
  `aligned (wlog wd) (n2w (ea s b imm) : word32) <=> ea s b imm MOD width_bytes wd = 0` by simp [al_mod, width_wlog] >>
  `at base (h + 11) + n2w (4 * LENGTH (align_code wd (rel24 (h + 12) c))) = at base (h + LENGTH (guard_at h c wd b imm))`
    by rewrite_tac [at_add, guard_len, arithmeticTheory.ADD_ASSOC] >>
  `ea s b imm MOD width_bytes wd <> 0 ==> at base (h + 11) + (sw2sw (rel24 (h + 12) c) : word32) << 2 + 12w = at base c`
    by (strip_tac >> Cases_on `wd` >> fs [width_bytes_def] >>
        mp_tac (Q.INST [`h` |-> `h + 11`, `t` |-> `c`] (at_rel_k 1)) >>
        (impl_tac >- (qpat_x_assum `h + LENGTH _ <= c` mp_tac >> simp [guard_len, align_code_def])) >> simp []) >>
  qexists_tac `ms''` >> asm_rewrite_tac [] >> rpt conj_tac
  >- metis_tac [arithmeticTheory.NRC_RTC, relationTheory.RTC_RTC]
  >> rw [] >> fs [guard_len]
QED

(* ---- Loads and stores ---- *)

Theorem load_post[local]:
  a < 16 /\ b < 16 /\ arm32_rel cx p s ms /\ ms.REG RName_PC = at base h /\ aligned 3 cx.cx_m /\
  code_at ms.MEM (ms.REG RName_PC) (guard_at h c wd b imm ++ load_code wd a) /\
  h + LENGTH (guard_at h c wd b imm) <= c /\ c < 4194304 ==>
  ins_post fo host cx p s w [NCheck b imm (width_bytes wd) i; NLoad wd a b imm] base
    (h + LENGTH (guard_at h c wd b imm ++ load_code wd a)) c ms
Proof
  strip_tac >> `arm32_st cx p s ms` by fs [arm32_rel_def] >>
  qpat_x_assum `code_at _ _ (_ ++ load_code _ _)` mp_tac >> rewrite_tac [code_at_append] >> strip_tac >>
  `code_at ms.MEM (at base (h + LENGTH (guard_at h c wd b imm))) (load_code wd a)`
    by (qpat_x_assum `code_at _ (_ + _) (load_code _ _)` mp_tac >> asm_rewrite_tac [at_add]) >>
  drule_all guard_correct >> strip_tac >>
  reverse (Cases_on `in_bounds p (ea s b imm) (width_bytes wd) /\ ea s b imm MOD width_bytes wd = 0`)
  >- (irule post_hand >> asm_rewrite_tac [] >> qexists_tac `ms'` >> fs []) >>
  fs [] >>
  `aligned 3 (ms'.REG RName_5usr)` by fs [arm32_st_def] >>
  `code_at ms'.MEM (ms'.REG RName_PC) (load_code wd a)`
    by (qpat_x_assum `code_at _ (at _ _) (load_code _ _)` mp_tac >> asm_rewrite_tac []) >>
  mp_tac (Q.SPECL [`wd`, `ms'`, `s`, `a`, `ea s b imm`] load_correct) >> impl_tac >- fs [in_bounds_def] >> strip_tac >>
  rewrite_tac [ins_post_def] >> qexists_tac `ms''` >> rpt conj_tac
  >- (match_mp_tac (REWRITE_RULE [relationTheory.transitive_def] relationTheory.RTC_TRANSITIVE) >> qexists_tac `ms'` >> asm_rewrite_tac [] >>
      metis_tac [arithmeticTheory.NRC_RTC])
  >- (rewrite_tac [out_def, in_im_def] >> rpt strip_tac >> `ms'.REG RName_4usr = cx.cx_r` by fs [arm32_st_def] >>
      qpat_x_assum `!z. ~in_block _ _ ==> _` (qspec_then `z` mp_tac) >> fs [])
  >> disj1_tac >> qexists_tac `set_r s a (load_le s.mem (ea s b imm) (width_bytes wd))` >> rpt conj_tac
  >- (simp_tac (srw_ss()) ops_ss >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [])
  >- (qpat_x_assum `arm32_rel _ _ _ ms` mp_tac >> rw [arm32_rel_def, set_r_def] >> fs [set_r_def])
  >> asm_rewrite_tac [at_add] >> simp []
QED

Theorem store_post[local]:
  a < 16 /\ b < 16 /\ arm32_rel cx p s ms /\ ms.REG RName_PC = at base h /\ aligned 3 cx.cx_m /\
  code_at ms.MEM (ms.REG RName_PC) (guard_at h c wd b imm ++ store_code wd a) /\
  h + LENGTH (guard_at h c wd b imm) <= c /\ c < 4194304 ==>
  ins_post fo host cx p s w [NCheck b imm (width_bytes wd) i; NStore wd a b imm] base
    (h + LENGTH (guard_at h c wd b imm ++ store_code wd a)) c ms
Proof
  strip_tac >> `arm32_st cx p s ms` by fs [arm32_rel_def] >>
  qpat_x_assum `code_at _ _ (_ ++ store_code _ _)` mp_tac >> rewrite_tac [code_at_append] >> strip_tac >>
  `code_at ms.MEM (at base (h + LENGTH (guard_at h c wd b imm))) (store_code wd a)`
    by (qpat_x_assum `code_at _ (_ + _) (store_code _ _)` mp_tac >> asm_rewrite_tac [at_add]) >>
  drule_all guard_correct >> strip_tac >>
  reverse (Cases_on `in_bounds p (ea s b imm) (width_bytes wd) /\ ea s b imm MOD width_bytes wd = 0`)
  >- (irule post_hand >> asm_rewrite_tac [] >> qexists_tac `ms'` >> fs []) >>
  fs [] >>
  `aligned 3 (ms'.REG RName_5usr) /\ ms'.REG RName_5usr = cx.cx_m` by fs [arm32_st_def] >>
  `code_at ms'.MEM (ms'.REG RName_PC) (store_code wd a)`
    by (qpat_x_assum `code_at _ (at _ _) (store_code _ _)` mp_tac >> asm_rewrite_tac []) >>
  mp_tac (Q.SPECL [`wd`, `ms'`, `s`, `a`, `ea s b imm`] store_correct) >> impl_tac >- fs [in_bounds_def] >> strip_tac >>
  rewrite_tac [ins_post_def] >> qexists_tac `ms''` >> rpt conj_tac
  >- (match_mp_tac (REWRITE_RULE [relationTheory.transitive_def] relationTheory.RTC_TRANSITIVE) >> qexists_tac `ms'` >> asm_rewrite_tac [] >>
      metis_tac [arithmeticTheory.NRC_RTC])
  >- (rewrite_tac [out_def, in_im_def] >> rpt strip_tac >>
      `ms''.MEM z = ms'.MEM z` suffices_by asm_rewrite_tac [] >>
      qpat_x_assum `!z. (!k. _) ==> _` irule >> rpt strip_tac >>
      qpat_x_assum `~(_ \/ _)` mp_tac >> asm_rewrite_tac [] >> simp [] >> disj1_tac >>
      `p.mem_size + 1 < dimword (:32)` by fs [arm32_st_def] >> fs [in_bounds_def] >>
      `k + ea s b imm < 4294967296 /\ k + ea s b imm < p.mem_size` by (fs [] >> decide_tac) >> simp [])
  >> disj1_tac >> qexists_tac `s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (s.regs a)` >> rpt conj_tac
  >- (simp_tac (srw_ss()) ops_ss >> asm_rewrite_tac [] >> simp_tac (srw_ss()) [])
  >- (qpat_x_assum `arm32_rel _ _ _ ms` mp_tac >> rw [arm32_rel_def] >> fs [])
  >> asm_rewrite_tac [at_add] >> simp []
QED

Theorem nil_post[local]:
  arm32_rel cx p s ms /\ ms.REG RName_PC = at base h ==> ins_post fo host cx p s w [] base h c ms
Proof
  rw [ins_post_def] >> qexists_tac `ms` >> simp [out_same] >> disj1_tac >> qexists_tac `s` >>
  asm_simp_tac (srw_ss()) ops_ss
QED

Theorem sw_small[local]:
  n < 2147483648 ==> (sw2sw (n2w n : word32) : word64) = n2w n
Proof
  strip_tac >> `(n2w n : word32) <+ 0x80000000w` by simp [wordsTheory.word_lo_n2w] >>
  `!x : word32. x <+ 0x80000000w ==> (sw2sw x : word64) = w2w x` by BBLAST_TAC >>
  res_tac >> asm_rewrite_tac [] >> simp [wordsTheory.w2w_def]
QED

(* ins_code, ok_ins and the operations, instruction by instruction. *)
Theorem ins_code_thm[local]:
  ins_code h c i (Li a imm) = li_code a imm /\ ins_code h c i (Mov a b) = mov_code a b /\
  ins_code h c i (Ext f a b) = ext_code f a b /\ ins_code h c i (Alu g a b d) = THE (alu_code g a b d) /\
  ins_code h c i (Sel a b d e) = sel_code a b d e /\
  ins_code h c i (Load wd a b imm) = guard_at h c wd b imm ++ load_code wd a /\
  ins_code h c i (Store wd a b imm) = guard_at h c wd b imm ++ store_code wd a /\
  ins_code h c i (Jal a t) = li_code a (n2w (i + 1)) /\
  ins_code h c i (Jmp t) = [] /\ ins_code h c i (Bnz a t) = [] /\ ins_code h c i (Jr a) = []
Proof
  simp [ins_code_def]
QED

Theorem tr_ops_thm[local]:
  FST (tr_instr i (Li a imm)) = [NLi a imm] /\ FST (tr_instr i (Mov a b)) = [NMov a b] /\
  FST (tr_instr i (Ext f a b)) = [NExt f a b] /\ FST (tr_instr i (Alu g a b d)) = [NAlu g a b d] /\
  FST (tr_instr i (Sel a b d e)) = [NSel a b d e] /\
  FST (tr_instr i (Load wd a b imm)) = [NCheck b imm (width_bytes wd) i; NLoad wd a b imm] /\
  FST (tr_instr i (Store wd a b imm)) = [NCheck b imm (width_bytes wd) i; NStore wd a b imm] /\
  FST (tr_instr i (Jal a t)) = [NSetReg a (n2w (i + 1))] /\
  FST (tr_instr i (Jmp t)) = [] /\ FST (tr_instr i (Bnz a t)) = [] /\ FST (tr_instr i (Jr a)) = []
Proof
  simp [tr_instr_def]
QED

val into = rewrite_tac [ins_code_thm, tr_ops_thm] >> strip_tac;

(* Every instruction the backend translates, less its charge and its exit. *)
Theorem ins_correct:
  ok_ins n i ins /\ arm32_rel cx p s ms /\ ms.REG RName_PC = at base h /\ aligned 3 cx.cx_m /\
  code_at ms.MEM (ms.REG RName_PC) (ins_code h c i ins) /\ h + LENGTH (ins_code h c i ins) <= c /\ c < 4194304 ==>
  ins_post fo host cx p s w (FST (tr_instr i ins)) base (h + LENGTH (ins_code h c i ins)) c ms
Proof
  strip_tac >> qpat_x_assum `ok_ins _ _ _` mp_tac >> Cases_on `ins` >> simp_tac (srw_ss()) [ok_ins_def] >> rpt strip_tac
  >~ [`Li a imm`]
  >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule li_post >> asm_rewrite_tac [] >> simp_tac (srw_ss()) ops_ss)
  >~ [`Mov a b`] >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule mov_post >> asm_rewrite_tac [])
  >~ [`Ext f a b`] >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule ext_post >> asm_rewrite_tac [])
  >~ [`Alu f a b d`]
  >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule alu_post >> fs [optionTheory.IS_SOME_EXISTS] >>
      Cases_on `alu_code f a b d` >> fs [])
  >~ [`Sel a b d e`] >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule sel_post >> asm_rewrite_tac [])
  >~ [`Load wd a b imm`]
  >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule load_post >> asm_rewrite_tac [] >>
      qpat_x_assum `_ <= c` mp_tac >> simp_tac std_ss [listTheory.LENGTH_APPEND] >> decide_tac)
  >~ [`Store wd a b imm`]
  >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule store_post >> asm_rewrite_tac [] >>
      qpat_x_assum `_ <= c` mp_tac >> simp_tac std_ss [listTheory.LENGTH_APPEND] >> decide_tac)
  >~ [`Jal a t`]
  >- (rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule li_post >> asm_rewrite_tac [] >>
      asm_simp_tac (srw_ss()) (sw_small :: ops_ss))
  >> rpt (pop_assum mp_tac) >> into >> rpt strip_tac >> irule nil_post >>
  asm_rewrite_tac [listTheory.LENGTH, arithmeticTheory.ADD_CLAUSES]
QED
