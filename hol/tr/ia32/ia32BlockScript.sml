(* NTL to IA-32 (docs/design/translator-ia32.md): the code of a block for each pc, and what it does on the abstract state.

   The block at pc i charges the instruction's fuel, runs its operations, and goes to the block of the next pc, or through the jr
   table. Each block ends with a stub, which gives the charge back and goes to the hand-over with the pc in EAX; an uncovered charge
   and a failed check jump to it. An instruction the backend does not code is a block that only goes to the hand-over. *)
Theory ia32Block
Ancestors
  words machine ntl ia32Ins ia32Ops ia32Data ia32Check
Libs
  wordsLib blastLib

(* ---- Runs of a piece of the code ---- *)

Definition pure_def:
  pure i <=> case i of StD _ _ _ => F | OpD _ _ _ _ => F | StX _ _ => F | StXB _ _ => F | Push _ => F | Call _ => F
                     | CallR _ => F | _ => T
End

Theorem aexec_perm:
  !i A A'. aexec i A = SOME A' ==> A'.RD = A.RD /\ A'.WR = A.WR /\ (pure i ==> A'.M = A.M)
Proof
  Cases >> rw [aexec_def, pure_def, bop_do_def, opd_do_def, put_def, wr4_def, wr1_def, AllCaseEqs ()] >> rw [] >> BasicProvers.EVERY_CASE_TAC >> rw []
QED

Theorem fetch_mem:
  !is off i. fetch is off = SOME i ==> MEM i is
Proof
  Induct >> rw [fetch_def] >> metis_tac []
QED

Theorem arun_perm:
  !n A A'. arun n base is A = SOME A' ==> A'.RD = A.RD /\ A'.WR = A.WR /\ (EVERY pure is ==> A'.M = A.M)
Proof
  Induct >> simp [arun_def, AllCaseEqs ()] >> rpt gen_tac >> strip_tac >> first_x_assum drule >>
  drule aexec_perm >> imp_res_tac fetch_mem >> fs [listTheory.EVERY_MEM]
QED

Definition code_has_def:
  code_has cs (h : num) is <=> ?pre post. cs = pre ++ is ++ post /\ LENGTH (bytes pre) = h
End

Theorem fetch_lt:
  fetch is off = SOME i ==> off < LENGTH (bytes is)
Proof
  strip_tac >> drule fetch_bytes >> qspec_then `i` assume_tac enc_pos >> strip_tac >> fs []
QED

Theorem fetch_prefix:
  !is post off i. fetch is off = SOME i ==> fetch (is ++ post) off = SOME i
Proof
  Induct >> rw [fetch_def] >> metis_tac []
QED

Theorem fetch_in:
  code_has cs h is /\ fetch is off = SOME i ==> fetch cs (h + off) = SOME i
Proof
  rw [code_has_def] >> rewrite_tac [GSYM listTheory.APPEND_ASSOC, fetch_append] >> irule fetch_prefix >> simp []
QED

Theorem sub_sub3:
  !a b c : word32. a - (b - c) = (a - b) + c
Proof
  rpt gen_tac >> BBLAST_TAC
QED

Theorem w2n_add_small:
  w2n (x : word32) + h < 4294967296 ==> w2n (x + n2w h) = w2n x + h
Proof
  Cases_on `x` >> simp [word_add_n2w]
QED
Theorem arun_in:
  !n A. arun n b0 is A = SOME A' /\ code_has cs h is /\ LENGTH (bytes cs) < 4294967296 ==>
        arun n (b0 - n2w h) cs A = SOME A'
Proof
  Induct >- simp [arun_def] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `arun _ _ _ _ = _` mp_tac >> simp_tac std_ss [arun_def] >>
  Cases_on `fetch is (w2n (A.E - b0))` >> simp_tac std_ss [] >> rename1 `fetch is _ = SOME i` >>
  Cases_on `aexec i A` >> simp_tac std_ss [] >> strip_tac >>
  `fetch cs (w2n (A.E - (b0 - n2w h))) = SOME i` by
    (drule fetch_lt >> strip_tac >> `h + LENGTH (bytes is) <= LENGTH (bytes cs)` by fs [code_has_def, bytes_append] >>
     rewrite_tac [sub_sub3] >> `w2n (A.E - b0) + h < 4294967296` by decide_tac >>
     drule w2n_add_small >> disch_then SUBST1_TAC >> once_rewrite_tac [arithmeticTheory.ADD_COMM] >> irule fetch_in >>
     metis_tac []) >>
  asm_simp_tac std_ss [] >> first_x_assum irule >> asm_rewrite_tac []
QED

Theorem aseq_append:
  !a b A. aseq (a ++ b) A = case aseq a A of NONE => NONE | SOME A1 => aseq b A1
Proof
  Induct >> rw [aseq_def] >> Cases_on `aexec h A` >> simp []
QED

Theorem seq_straight:
  EVERY (\i. ~is_je i) is /\ code_has cs h is /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\
  aseq is A = SOME A' ==>
  arun (LENGTH is) base cs A = SOME A' /\ A'.E = base + n2w (h + LENGTH (bytes is))
Proof
  rw [code_has_def] >> mp_tac (Q.SPECL [`is`, `pre`, `post`, `A`, `A'`] straight) >> impl_tac >- simp [] >>
  simp [bytes_append]
QED

Theorem seq_last:
  EVERY (\i. ~is_je i) is /\ code_has cs h (is ++ [j]) /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\
  aseq (is ++ [j]) A = SOME A' ==> arun (LENGTH is + 1) base cs A = SOME A'
Proof
  rw [code_has_def] >> fs [aseq_append] >> Cases_on `aseq is A` >> fs [aseq_def] >>
  Cases_on `aexec j x` >> fs [] >>
  mp_tac (Q.SPECL [`is`, `pre`, `[j] ++ post`, `A`, `x`] straight) >> impl_tac >- fs [] >> strip_tac >>
  rewrite_tac [arun_add] >> fs [] >>
  `pre ++ is ++ [j] ++ post = (pre ++ is) ++ j :: post` by simp [] >> pop_assum SUBST_ALL_TAC >>
  irule one_step >> fs []
QED

(* ---- What keeps the relation ---- *)

Theorem rel_regs:
  ia_rel p s A /\ keeps A A' /\ A'.RD = A.RD /\ A'.WR = A.WR /\ A'.M = A.M /\ vm_blk r A' ==> ia_rel p (s with regs := r) A'
Proof
  rewrite_tac [ia_rel_def] >> strip_tac >> asm_rewrite_tac [] >>
  `(!c. fuel_byte A' c <=> fuel_byte A c) /\ (!c. lim_byte A' c <=> lim_byte A c)` by
    fs [keeps_def, fuel_byte_def, lim_byte_def] >>
  `A'.R ESI = A.R ESI /\ vm_mem p s.mem A' /\ fuel_at A' (n2w s.fuel) /\ lims_at p A'` by
    fs [ia_st_def, keeps_def, vm_mem_def, fuel_at_def, lims_at_def, rd4_def, rd_ok4_def, wr_ok4_def] >>
  fs [ia_st_def]
QED

Theorem st_mem:
  ia_st p s A v /\ keeps A A' /\ A'.B = A.B /\ A'.RD = A.RD /\ A'.WR = A.WR /\ vm_mem p m A' /\
  (!c. fuel_byte A c \/ lim_byte A c ==> A'.M c = A.M c) ==> ia_st p (s with mem := m) A' v
Proof
  strip_tac >>
  `(!c. fuel_byte A' c <=> fuel_byte A c) /\ (!c. lim_byte A' c <=> lim_byte A c)` by
    fs [keeps_def, fuel_byte_def, lim_byte_def] >>
  `fuel_at A' v` by (irule fuel_frame >> qexists_tac `A` >> fs [ia_st_def, keeps_def]) >>
  fs [ia_st_def] >> rpt conj_tac
  >- fs [vm_blk_def]
  >> fs [lims_at_def, rd_ok4_def, keeps_def] >> gen_tac >> first_x_assum (qspec_then `wd` strip_assume_tac) >>
  asm_rewrite_tac [] >> qpat_x_assum `rd4 A _ = _` (SUBST1_TAC o SYM) >> irule rd4_same >> rpt strip_tac >>
  qpat_x_assum `!c. fuel_byte A c \/ lim_byte A c ==> _` irule >> disj2_tac >> rewrite_tac [lim_byte_def] >>
  qexists_tac `lim_d wd + k` >> conj_tac >- (irule lim_d_lt >> simp []) >>
  metis_tac [WORD_ADD_COMM, WORD_ADD_ASSOC, word_add_n2w]
QED

Theorem rel_store:
  ia_rel p s A /\ keeps A A' /\ A'.B = A.B /\ A'.RD = A.RD /\ A'.WR = A.WR /\ vm_mem p m A' /\
  (!c. (!y. y < p.mem_size ==> c <> A.R ESI + n2w y) ==> A'.M c = A.M c) ==> ia_rel p (s with mem := m) A'
Proof
  rw [ia_rel_def] >> irule st_mem >> asm_rewrite_tac [] >> qexists_tac `A` >> asm_rewrite_tac [] >>
  rpt strip_tac >> first_x_assum irule >> rpt strip_tac >> fs [ia_st_def] >> metis_tac [WORD_ADD_COMM]
QED

(* ---- The code of a block ---- *)

(* The instructions the backend codes itself; every other one is handed over whole. *)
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

(* jmp and jcc at byte h, to byte t. *)
Definition jmp_to_def:
  jmp_to (h : num) (t : num) = Jmp (n2w t - n2w (h + 5))
End

Definition jcc_to_def:
  jcc_to c (h : num) (t : num) = Jcc c (n2w t - n2w (h + 6))
End

(* The pc in EAX, then jmp to the hand-over at hp. *)
Definition hand_code_def:
  hand_code hp h (i : num) = [MovI EAX (n2w i); jmp_to (h + 5) hp]
End

(* The hand-over after an uncovered charge or a failed check: the charge back, then as hand_code. *)
Definition stub_def:
  stub hp c i = refund_code 1 ++ hand_code hp (c + 16) i
End

(* Instruction i's operations at h, with the stub at c. *)
Definition ins_code_def:
  ins_code h c i ins =
    case ins of
    | Li a imm => li_code a imm
    | Mov a b => mov_code a b
    | Ext f a b => ext_code f a b
    | Alu f a b c' => THE (alu_code f a b c')
    | Sel a b c' d => sel_code a b c' d
    | Load wd a b imm =>
        check_hi b imm (n2w c - n2w (h + 24)) ++ check_lo wd (n2w c - n2w (h + 24 + LENGTH (bytes (check_lo wd 0w)))) ++
        load_code wd a b imm
    | Store wd a b imm =>
        check_hi b imm (n2w c - n2w (h + 24)) ++ check_lo wd (n2w c - n2w (h + 24 + LENGTH (bytes (check_lo wd 0w)))) ++
        store_code wd a b imm
    | Jal a t => li_code a (n2w (i + 1))
    | _ => []
End

(* The exit at h: to the block of the target; for jr, to the stub unless the target is a pc, else to the table at jp. *)
Definition exit_code_def:
  exit_code loc jp n h c x =
    case x of
    | XGoto t pc => [jmp_to h (loc t)]
    | XBranch a t1 t2 pc => [Ld EAX (lo a); Op BOr EAX (hi a); jcc_to CE (h + 6) (loc t2); jmp_to (h + 12) (loc t1)]
    | XJump a pc =>
        [Ld EAX (hi a); OpI BCmp EAX 0w; jcc_to CNE (h + 9) c; Ld EAX (lo a); OpI BCmp EAX (n2w n); jcc_to CNB (h + 24) c;
         jmp_to (h + 30) jp]
    | _ => []
End

Definition block_def:
  block loc hp jp p h i =
    case fetch p i of
    | SOME ins =>
        if ok_ins p.code_len i ins then
          let x = SND (tr_instr i ins) in
          let h2 = h + 22 + LENGTH (bytes (ins_code 0 0 i ins)) in
          let c = h2 + LENGTH (bytes (exit_code loc jp p.code_len 0 0 x)) in
            charge_code 1 (n2w c - n2w (h + 22)) ++ ins_code (h + 22) c i ins ++ exit_code loc jp p.code_len h2 c x ++
            stub hp c i
        else hand_code hp h i
    | NONE => hand_code hp h i
End

(* ---- Lengths do not depend on where the code is ---- *)

val len_rw = [bytes_def, listTheory.FLAT, listTheory.MAP, listTheory.MAP_APPEND, listTheory.FLAT_APPEND, enc_length,
              listTheory.LENGTH_APPEND, jmp_to_def, jcc_to_def, check_hi_def, check_lo_def];

Theorem ins_len:
  LENGTH (bytes (ins_code h c i ins)) = LENGTH (bytes (ins_code 0 0 i ins))
Proof
  Cases_on `ins` >> simp (ins_code_def :: len_rw)
QED

Theorem exit_len:
  LENGTH (bytes (exit_code loc jp n h c x)) = LENGTH (bytes (exit_code loc jp n 0 0 x))
Proof
  Cases_on `x` >> simp (exit_code_def :: len_rw)
QED

(* ---- Where a block ends ---- *)

(* What the code may change: the scratch registers, the flags, eip, the register block, the fuel and the instance's memory. *)
Definition frame_def:
  frame p A A' <=>
    keeps A A' /\ A'.RD = A.RD /\ A'.WR = A.WR /\
    !c. ~fuel_byte A c /\ (!y. y < p.mem_size ==> c <> A.R ESI + n2w y) ==> A'.M c = A.M c
End

Theorem frame_refl:
  frame p A A
Proof
  rw [frame_def, keeps_def]
QED

Theorem frame_trans:
  frame p A A1 /\ frame p A1 A2 ==> frame p A A2
Proof
  rw [frame_def, keeps_def] >> fs [fuel_byte_def]
QED

Theorem frame_pure:
  keeps A A' /\ A'.RD = A.RD /\ A'.WR = A.WR /\ A'.M = A.M ==> frame p A A'
Proof
  rw [frame_def]
QED

(* At the hand-over, with the pc in EAX. *)
Definition hand_def:
  hand p base hp s A <=> ia_rel p s A /\ s.stat = Running /\ A.E = base + n2w hp /\ A.R EAX = n2w s.pc
End

(* The offsets of the jumps as atoms, so that the simplifier cancels them. *)
fun n2w_abbr_tac (asl, w) =
  let val ts = HOLset.listItems (HOLset.addList (HOLset.empty Term.compare,
                 find_terms (fn t => wordsSyntax.is_n2w t andalso is_var (rand t)) w))
  in MAP_EVERY (fn t => Q.ABBREV_TAC [ANTIQUOTE (mk_eq (mk_var ("N_" ^ fst (dest_var (rand t)), type_of t), t))]) ts (asl, w) end;

Theorem jmp_land:
  A.E = base + n2w h ==> A.E + n2w k + (n2w t - n2w (h + k)) = base + n2w t
Proof
  strip_tac >> asm_rewrite_tac [GSYM word_add_n2w] >> qabbrev_tac `H = (n2w h : word32)` >>
  qabbrev_tac `KK = (n2w k : word32)` >> qabbrev_tac `TT = (n2w t : word32)` >> simp [WORD_LEFT_ADD_DISTRIB]
QED

Theorem hand_code_correct:
  code_has cs h (hand_code hp h i) /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 ==>
  ?A'. arun 2 base cs A = SOME A' /\ A'.E = base + n2w hp /\ A'.R EAX = n2w i /\ frame p A A' /\ A'.B = A.B /\
       !s. ia_rel p s A ==> ia_rel p s A'
Proof
  strip_tac >> qexists_tac `A with <| R := (EAX =+ n2w i) A.R; E := base + n2w hp |>` >>
  `aseq ([MovI EAX (n2w i)] ++ [jmp_to (h + 5) hp]) A = SOME (A with <| R := (EAX =+ n2w i) A.R; E := base + n2w hp |>)` by
    (asm_rewrite_tac [jmp_to_def, GSYM word_add_n2w] >> n2w_abbr_tac >>
     simp [aseq_def, aexec_def, put_def, next_def, scratch_def, enc_length, ia32InsTheory.ast_component_equality,
           WORD_LEFT_ADD_DISTRIB]) >>
  drule_at (Pos last) seq_last >> disch_then (qspecl_then [`h`, `cs`, `base`] mp_tac) >>
  impl_tac >- fs [hand_code_def, is_je_def] >>
  simp_tac std_ss [listTheory.LENGTH] >> disch_tac >> asm_simp_tac (srw_ss ()) [combinTheory.APPLY_UPDATE_THM] >>
  conj_tac >- (irule frame_pure >> simp [keeps_def, combinTheory.APPLY_UPDATE_THM]) >>
  rpt strip_tac >> irule rel_frame >> qexists_tac `A` >> simp [keeps_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem code_split:
  code_has cs h (a ++ b) ==> code_has cs h a /\ code_has cs (h + LENGTH (bytes a)) b
Proof
  rw [code_has_def] >- (qexistsl_tac [`pre`, `b ++ post`] >> simp []) >>
  qexistsl_tac [`pre ++ a`, `post`] >> simp [bytes_append]
QED

(* The charge of 1 at h: on at h + 22, or at h + 22 + d when the fuel is 0. *)
Theorem charge_in:
  code_has cs h (charge_code 1 d) /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\ ia_rel p s A ==>
  ?A1. arun 5 base cs A = SOME A1 /\ ia_st p s A1 (n2w s.fuel - 1w) /\ frame p A A1 /\ A1.B = A.B /\
       A1.E = base + n2w (h + 22) + (if s.fuel < 1 then d else 0w)
Proof
  strip_tac >> mp_tac (Q.INST [`n` |-> `1`] charge_correct) >> impl_tac >- simp [] >>
  strip_tac >> qexists_tac `A'` >> drule charge_mem >> strip_tac >>
  `charge_code 1 d = [MovI EAX 1w; OpD BSub EDI 8 EAX; MovI EAX 0w; OpD BSbb EDI 12 EAX] ++ [Jcc CB d]` by
    simp [charge_code_def] >>
  qpat_x_assum `charge_code _ _ = _` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  drule_at (Pos last) seq_last >> disch_then (qspecl_then [`h`, `cs`, `base`] mp_tac) >>
  impl_tac >- (fs [is_je_def] >> metis_tac []) >> simp_tac std_ss [listTheory.LENGTH] >> disch_tac >>
  asm_rewrite_tac [frame_def] >> fs [bytes_def, enc_length] >> rewrite_tac [GSYM word_add_n2w, WORD_ADD_ASSOC] >>
  Cases_on `s.fuel = 0` >> simp []
QED

(* The stub at c, with the charge of 1 still taken: to the hand-over, the fuel given back. *)
Theorem stub_in:
  code_has cs c (stub hp c i) /\ A.E = base + n2w c /\ LENGTH (bytes cs) < 4294967296 /\ s.fuel < dimword (:64) /\
  ia_st p s A (n2w s.fuel - 1w) /\ s.pc = i /\ s.stat = Running ==>
  ?A'. arun 6 base cs A = SOME A' /\ hand p base hp s A' /\ frame p A A'
Proof
  strip_tac >> mp_tac (Q.INST [`n` |-> `1`] refund_correct) >> impl_tac >- simp [] >>
  strip_tac >> drule refund_mem >> strip_tac >> fs [stub_def] >> drule code_split >> strip_tac >>
  `LENGTH (bytes (refund_code 1)) = 16` by simp [refund_code_def, bytes_def, enc_length] >> fs [] >>
  drule_at (Pos last) seq_straight >> disch_then (qspecl_then [`c`, `cs`, `base`] mp_tac) >>
  impl_tac >- simp [refund_code_def, is_je_def] >> strip_tac >>
  `LENGTH (refund_code 1) = 4` by simp [refund_code_def] >> fs [] >>
  mp_tac (Q.INST [`h` |-> `c + 16`, `A` |-> `A'`] hand_code_correct) >> impl_tac >- simp [] >> strip_tac >>
  qexists_tac `A''` >> rewrite_tac [DECIDE ``(6:num) = 4 + 2``, arun_add] >> fs [hand_def] >>
  irule frame_trans >> qexists_tac `A'` >> asm_rewrite_tac [frame_def] >> fs []
QED

(* ---- One step of a coded instruction ---- *)

Theorem step_native:
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\ ~is_q64 ins /\ ~(s.fuel < 1) ==>
  step fo host p s w =
    case nops_eval fo host p (FST (tr_instr s.pc ins)) (s with fuel := s.fuel - 1) w of
    | (INL s', w') => (nexit_eval p s' (SND (tr_instr s.pc ins)), w')
    | (INR s', w') => (s', w')
Proof
  strip_tac >> Cases_on `tr_instr s.pc ins` >>
  `step fo host p s w = nstep fo host p (translate p) s w` by (irule (GSYM nstep_step_fetch) >> simp []) >>
  pop_assum SUBST1_TAC >>
  asm_simp_tac (srw_ss ()) [nstep_def, translate_def, tr_block_def, nops_eval_def, nop_eval_def, cost_def,
                            opcode_cost_def, LET_THM]
QED

(* ---- Exits ---- *)

Theorem one_in:
  code_has cs h [j] /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\ aexec j A = SOME A' ==>
  arun 1 base cs A = SOME A'
Proof
  strip_tac >> mp_tac (Q.INST [`is` |-> `[]`] seq_last) >> simp [aseq_def]
QED

Theorem goto_in:
  code_has cs h [jmp_to h t] /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 ==>
  arun 1 base cs A = SOME (A with E := base + n2w t)
Proof
  strip_tac >> irule one_in >> simp [] >> qexistsl_tac [`h`, `jmp_to h t`] >>
  asm_rewrite_tac [jmp_to_def, GSYM word_add_n2w] >> n2w_abbr_tac >>
  simp [aexec_def, next_def, enc_length, ia32InsTheory.ast_component_equality, WORD_LEFT_ADD_DISTRIB]
QED

Theorem or_zero:
  ((w2w (x : word64) : word32) || w2w (x >>> 32) = 0w <=> x = 0w)
Proof
  BBLAST_TAC
QED

Theorem branch_in:
  code_has cs h [Ld EAX (lo a); Op BOr EAX (hi a); jcc_to CE (h + 6) t2; jmp_to (h + 12) t1] /\
  A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\ vm_blk r A /\ a < 16 ==>
  ?m A'. arun (SUC m) base cs A = SOME A' /\ A'.E = base + n2w (if r a = 0w then t2 else t1) /\
         keeps A A' /\ A'.B = A.B /\ A'.M = A.M /\ A'.RD = A.RD /\ A'.WR = A.WR
Proof
  strip_tac >> drule vm_blk_slots >> disch_then (qspec_then `a` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
  `[Ld EAX (lo a); Op BOr EAX (hi a); jcc_to CE (h + 6) t2; jmp_to (h + 12) t1] =
   ([Ld EAX (lo a); Op BOr EAX (hi a)] ++ [jcc_to CE (h + 6) t2]) ++ [jmp_to (h + 12) t1]` by simp [] >>
  pop_assum SUBST_ALL_TAC >> drule code_split >> strip_tac >>
  `LENGTH (bytes ([Ld EAX (lo a); Op BOr EAX (hi a)] ++ [jcc_to CE (h + 6) t2])) = 12` by
    simp [bytes_def, enc_length, jcc_to_def] >> fs [] >>
  qabbrev_tac `A1 = A with <| R := (EAX =+ w2w (r a) || w2w (r a >>> 32)) A.R;
      F := logic_flags A.F (w2w (r a) || w2w (r a >>> 32));
      E := if r a = 0w then base + n2w t2 else base + n2w (h + 12) |>` >>
  `aseq ([Ld EAX (lo a); Op BOr EAX (hi a)] ++ [jcc_to CE (h + 6) t2]) A = SOME A1` by
    (asm_rewrite_tac [jcc_to_def, GSYM word_add_n2w] >> n2w_abbr_tac >>
     simp [Abbr `A1`, aseq_def, aexec_def, put_def, next_def, scratch_def, enc_length, lo_def, hi_def, bop_do_def,
           bop_ok_def, bop_res_def, bop_flags_def, logic_flags_def, pzs_def, cnd_ok_def, cnd_val_def,
           combinTheory.APPLY_UPDATE_THM, ia32InsTheory.ast_component_equality, WORD_LEFT_ADD_DISTRIB, or_zero] >>
     rw [] >> fs [markerTheory.Abbrev_def] >> rewrite_tac [GSYM word_add_n2w] >> simp []) >>
  drule_at (Pos last) seq_last >> disch_then (qspecl_then [`h`, `cs`, `base`] mp_tac) >>
  impl_tac >- fs [is_je_def] >> simp_tac std_ss [listTheory.LENGTH] >> strip_tac >>
  Cases_on `r a = 0w`
  >- (qexistsl_tac [`2`, `A1`] >> fs [Abbr `A1`, keeps_def, combinTheory.APPLY_UPDATE_THM]) >>
  `A1.E = base + n2w (h + 12)` by simp [Abbr `A1`] >>
  drule_at (Pos (el 2)) goto_in >> disch_then (qspecl_then [`t1`, `cs`] mp_tac) >> impl_tac >- fs [] >> strip_tac >>
  qexistsl_tac [`3`, `A1 with E := base + n2w t1`] >>
  rewrite_tac [DECIDE ``SUC 3 = 3 + 1``, arun_add] >> fs [Abbr `A1`, keeps_def, combinTheory.APPLY_UPDATE_THM] >> rfs []
QED

Theorem jr_fits:
  n < 4294967296 ==> (w2n (x : word64) < n <=> (w2w (x >>> 32) : word32) = 0w /\ (w2w x : word32) <+ n2w n)
Proof
  rw [high_zero] >> eq_tac >> strip_tac
  >- (`w2n x < 4294967296` by decide_tac >> simp [WORD_LO, w2w_def, w2n_n2w])
  >> fs [WORD_LO, w2w_def, w2n_n2w] >> rfs [arithmeticTheory.LESS_MOD]
QED

Theorem jr_in:
  code_has cs h [Ld EAX (hi a); OpI BCmp EAX 0w; jcc_to CNE (h + 9) c; Ld EAX (lo a); OpI BCmp EAX (n2w n);
                 jcc_to CNB (h + 24) c; jmp_to (h + 30) jp] /\
  A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\ vm_blk r A /\ a < 16 /\ n < 4294967296 ==>
  ?m A'. arun (SUC m) base cs A = SOME A' /\ keeps A A' /\ A'.B = A.B /\ A'.M = A.M /\ A'.RD = A.RD /\ A'.WR = A.WR /\
         if w2n (r a) < n then A'.E = base + n2w jp /\ A'.R EAX = n2w (w2n (r a)) else A'.E = base + n2w c
Proof
  strip_tac >> drule vm_blk_slots >> disch_then (qspec_then `a` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
  `[Ld EAX (hi a); OpI BCmp EAX 0w; jcc_to CNE (h + 9) c; Ld EAX (lo a); OpI BCmp EAX (n2w n);
    jcc_to CNB (h + 24) c; jmp_to (h + 30) jp] =
   (([Ld EAX (hi a); OpI BCmp EAX 0w] ++ [jcc_to CNE (h + 9) c]) ++
    ([Ld EAX (lo a); OpI BCmp EAX (n2w n)] ++ [jcc_to CNB (h + 24) c])) ++ [jmp_to (h + 30) jp]` by simp [] >>
  pop_assum SUBST_ALL_TAC >> drule code_split >> strip_tac >> drule code_split >> strip_tac >>
  `LENGTH (bytes ([Ld EAX (hi a); OpI BCmp EAX 0w] ++ [jcc_to CNE (h + 9) c])) = 15 /\
   LENGTH (bytes ([Ld EAX (lo a); OpI BCmp EAX (n2w n)] ++ [jcc_to CNB (h + 24) c])) = 15 /\
   LENGTH (bytes [Ld EAX (hi a); OpI BCmp EAX 0w; jcc_to CNE (h + 9) c; Ld EAX (lo a); OpI BCmp EAX (n2w n);
                  jcc_to CNB (h + 24) c]) = 30` by
    simp [bytes_def, enc_length, jcc_to_def] >> fs [] >>
  qabbrev_tac `hw = (w2w (r a >>> 32) : word32)` >> qabbrev_tac `lw = (w2w (r a) : word32)` >>
  qabbrev_tac `A1 = A with <| R := (EAX =+ hw) A.R; F := bop_flags BCmp A.F hw 0w;
                              E := if hw <> 0w then base + n2w c else base + n2w (h + 15) |>` >>
  `aseq ([Ld EAX (hi a); OpI BCmp EAX 0w] ++ [jcc_to CNE (h + 9) c]) A = SOME A1` by
    (asm_rewrite_tac [jcc_to_def, GSYM word_add_n2w] >> n2w_abbr_tac >>
     simp [Abbr `A1`, aseq_def, aexec_def, put_def, next_def, scratch_def, enc_length, lo_def, hi_def, bop_do_def,
           bop_ok_def, bop_res_def, bop_flags_def, arith_flags_def, pzs_def, cnd_ok_def, cnd_val_def,
           x86_opsemTheory.sub_with_borrow_out_def,
           combinTheory.APPLY_UPDATE_THM, ia32InsTheory.ast_component_equality, WORD_LEFT_ADD_DISTRIB] >>
     rw [] >> fs [markerTheory.Abbrev_def] >> rewrite_tac [GSYM word_add_n2w] >> simp []) >>
  drule_at (Pos last) seq_last >> disch_then (qspecl_then [`h`, `cs`, `base`] mp_tac) >>
  impl_tac >- fs [is_je_def] >> simp_tac std_ss [listTheory.LENGTH] >> strip_tac >>
  `w2n (r a) < n <=> hw = 0w /\ lw <+ n2w n` by (unabbrev_all_tac >> irule jr_fits >> simp []) >>
  Cases_on `hw <> 0w`
  >- (qexistsl_tac [`2`, `A1`] >> fs [Abbr `A1`, keeps_def, combinTheory.APPLY_UPDATE_THM]) >>
  fs [] >>
  qabbrev_tac `A2 = A1 with <| R := (EAX =+ lw) A1.R; F := bop_flags BCmp A1.F lw (n2w n);
                               E := if ~(lw <+ n2w n) then base + n2w c else base + n2w (h + 30) |>` >>
  `aseq ([Ld EAX (lo a); OpI BCmp EAX (n2w n)] ++ [jcc_to CNB (h + 24) c]) A1 = SOME A2` by
    (`A1.E = base + n2w (h + 15) /\ A1.B = A.B` by simp [Abbr `A1`] >>
     asm_rewrite_tac [jcc_to_def, GSYM word_add_n2w] >> n2w_abbr_tac >>
     simp [Abbr `A2`, aseq_def, aexec_def, put_def, next_def, scratch_def, enc_length, lo_def, hi_def, bop_do_def,
           bop_ok_def, bop_res_def, bop_flags_def, arith_flags_def, pzs_def, cnd_ok_def, cnd_val_def,
           x86_opsemTheory.sub_with_borrow_out_def,
           combinTheory.APPLY_UPDATE_THM, ia32InsTheory.ast_component_equality, WORD_LEFT_ADD_DISTRIB] >>
     rw [] >> fs [markerTheory.Abbrev_def] >> rewrite_tac [GSYM word_add_n2w] >> simp []) >>
  `A1.E = base + n2w (h + 15)` by simp [Abbr `A1`] >>
  drule_at (Pos last) seq_last >> disch_then (qspecl_then [`h + 15`, `cs`, `base`] mp_tac) >>
  impl_tac >- fs [is_je_def] >> simp_tac std_ss [listTheory.LENGTH] >> strip_tac >>
  Cases_on `~(lw <+ n2w n)`
  >- (qexistsl_tac [`5`, `A2`] >> rewrite_tac [DECIDE ``SUC 5 = 3 + 3``, arun_add] >>
      fs [Abbr `A2`, Abbr `A1`, keeps_def, combinTheory.APPLY_UPDATE_THM]) >>
  fs [] >> `A2.E = base + n2w (h + 30)` by simp [Abbr `A2`] >>
  drule_at (Pos (el 2)) goto_in >> disch_then (qspecl_then [`jp`, `cs`] mp_tac) >> impl_tac >- fs [] >> strip_tac >>
  qexistsl_tac [`6`, `A2 with E := base + n2w jp`] >>
  rewrite_tac [DECIDE ``SUC 6 = 3 + 3 + 1``, arun_add] >>
  fs [Abbr `A2`, Abbr `A1`, keeps_def, combinTheory.APPLY_UPDATE_THM] >>
  `w2n (r a) < 4294967296` by (fs [high_zero] >> rfs []) >> simp [Abbr `lw`, w2w_def, w2n_n2w] >> rfs []
QED

(* ---- The operations ---- *)

val code_defs = [op_code_def, alu_code_def, ext_code_def, li_code_def, mov_code_def, two_code_def, ltu_code_def,
                 slt_code_def, eq_code_def, mul_code_def, mulhu_code_def, shift_code_def, ladder_def, stage_def,
                 shl_step_def, shr_step_def, sra_step_def, bit_out_def, sel_code_def];

Theorem op_pure:
  op_code op = SOME is ==> EVERY pure is
Proof
  Cases_on `op` >> simp code_defs >> BasicProvers.every_case_tac >> rw code_defs >> simp [pure_def]
QED

(* An operation at h: on after its code, with the block holding the new registers. *)
Theorem op_in:
  op_code op = SOME is /\ op_ok op /\ code_has cs h is /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\
  ia_rel p s A ==>
  ?n A'. arun n base cs A = SOME A' /\ A'.E = base + n2w (h + LENGTH (bytes is)) /\
         ia_rel p (s with regs := op_regs op s.regs) A' /\ frame p A A'
Proof
  strip_tac >> `vm_blk s.regs A` by fs [ia_rel_def, ia_st_def] >> drule_all op_correct >> rewrite_tac [runs_to_def] >>
  strip_tac >> drule arun_perm >> drule op_pure >> rpt strip_tac >> fs [] >>
  drule_at (Pos (el 1)) arun_in >> disch_then (qspecl_then [`h`, `cs`] mp_tac) >> impl_tac >- simp [] >> strip_tac >>
  `A.E - n2w h = base` by asm_rewrite_tac [WORD_ADD_SUB] >> fs [] >> qexistsl_tac [`n`, `A'`] >> asm_rewrite_tac [] >> rpt conj_tac
  >- (rewrite_tac [GSYM word_add_n2w] >> simp [])
  >- (irule rel_regs >> simp [] >> qexists_tac `A` >> simp [])
  >> irule frame_pure >> simp []
QED

(* ---- Loads and stores ---- *)

Theorem check_lo_len:
  LENGTH (bytes (check_lo wd d)) = 10
Proof
  simp [check_lo_def, bytes_def, enc_length]
QED

Theorem bounds_small:
  ia_rel p s A /\ in_bounds p x n ==> x < dimword (:32)
Proof
  rw [ia_rel_def, ia_st_def, vm_mem_def, in_bounds_def] >> decide_tac
QED

Theorem neg_mod:
  (n2w ((4294967296 - x MOD 4294967296) MOD 4294967296) : word32) = - n2w x
Proof
  simp [word_2comp_n2w]
QED

(* The check at h, with the stub at c: on at h + 34 when the access is in bounds, else at c. *)
Theorem check_in:
  code_has cs h (check_hi b imm (n2w c - n2w (h + 24)) ++
                 check_lo wd (n2w c - n2w (h + 24 + LENGTH (bytes (check_lo wd 0w))))) /\
  A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\ ia_rel p s A /\ b < 16 ==>
  ?m A'. arun (SUC m) base cs A = SOME A' /\ ia_rel p s A' /\ frame p A A' /\ A'.B = A.B /\
         A'.E = base + n2w (if in_bounds p (ea s b imm) (width_bytes wd) then h + 34 else c)
Proof
  rewrite_tac [check_lo_len] >> strip_tac >>
  qabbrev_tac `d1 = (n2w c - n2w (h + 24) : word32)` >> qabbrev_tac `d2 = (n2w c - n2w (h + 24 + 10) : word32)` >>
  drule code_split >> strip_tac >>
  `LENGTH (bytes (check_hi b imm d1)) = 24` by simp [check_hi_def, bytes_def, enc_length] >> fs [] >>
  mp_tac (Q.INST [`d1` |-> `d1`] check_hi_correct) >> impl_tac >- simp [] >> strip_tac >>
  qpat_x_assum `aseq _ _ = _` mp_tac >>
  `check_hi b imm d1 = [Ld EAX (lo b); OpI BAdd EAX imm; Ld EDX (hi b); OpI BAdc EDX (sx imm)] ++ [Jcc CNE d1]` by
    simp [check_hi_def] >>
  pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> rewrite_tac [th]) >> strip_tac >>
  drule_at (Pos last) seq_last >> disch_then (qspecl_then [`h`, `cs`, `base`] mp_tac) >>
  impl_tac >- fs [is_je_def] >> simp_tac std_ss [listTheory.LENGTH] >> strip_tac >>
  drule arun_perm >> strip_tac >>
  `LENGTH (bytes ([Ld EAX (lo b); OpI BAdd EAX imm; Ld EDX (hi b); OpI BAdc EDX (sx imm)] ++ [Jcc CNE d1])) = 24` by
    simp [bytes_def, enc_length] >> fs [] >>
  Cases_on `ea s b imm < dimword (:32)` >> fs []
  >- (`A'.R EAX = w2w (s.regs b + sw2sw imm)` by metis_tac [WORD_ADD_COMM] >>
      `A'.E = base + n2w (h + 24)` by (rewrite_tac [GSYM word_add_n2w] >> simp []) >>
      mp_tac (Q.INST [`A` |-> `A'`, `d2` |-> `d2`] check_lo_correct) >> impl_tac >- fs [] >> strip_tac >>
      qpat_x_assum `aseq (check_lo _ _) _ = _` mp_tac >>
      `check_lo wd d2 = [OpS BCmp EAX ESP (lim_d wd)] ++ [Jcc CNB d2]` by simp [check_lo_def] >>
      pop_assum (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> rewrite_tac [th]) >> strip_tac >>
      drule_at (Pos last) seq_last >> disch_then (qspecl_then [`h + 24`, `cs`, `base`] mp_tac) >>
      impl_tac >- fs [is_je_def] >> simp_tac std_ss [listTheory.LENGTH] >> strip_tac >>
      drule arun_perm >> strip_tac >>
      qexistsl_tac [`6`, `A''`] >> rewrite_tac [DECIDE ``SUC 6 = 5 + 2``, arun_add] >> asm_rewrite_tac [] >>
      `LENGTH (bytes ([OpS BCmp EAX ESP (lim_d wd)] ++ [Jcc CNB d2])) = 10` by simp [bytes_def, enc_length] >>
      asm_rewrite_tac [] >> simp_tac (srw_ss ()) [] >> asm_rewrite_tac [] >>
      conj_tac >- (irule frame_pure >> fs [keeps_def]) >>
      Cases_on `in_bounds p (ea s b imm) (width_bytes wd)` >> asm_rewrite_tac [WORD_ADD_0]
      >- (rewrite_tac [GSYM word_add_n2w, GSYM WORD_ADD_ASSOC] >> simp []) >>
      qunabbrev_tac `d2` >> rewrite_tac [neg_mod, GSYM word_add_n2w] >> n2w_abbr_tac >> simp [WORD_LEFT_ADD_DISTRIB])
  >> qexistsl_tac [`4`, `A'`] >> asm_rewrite_tac [] >>
  `~in_bounds p (ea s b imm) (width_bytes wd)` by (strip_tac >> drule_all bounds_small >> fs []) >>
  asm_rewrite_tac [] >>
  conj_tac >- fs [] >> conj_tac >- (irule frame_pure >> simp []) >>
  qunabbrev_tac `d1` >> rewrite_tac [neg_mod, GSYM word_add_n2w] >> n2w_abbr_tac >> simp [WORD_LEFT_ADD_DISTRIB]
QED

Theorem load_in:
  code_has cs h (load_code wd a b imm) /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\ ia_rel p s A /\
  a < 16 /\ b < 16 /\ in_bounds p (ea s b imm) (width_bytes wd) ==>
  ?n A'. arun n base cs A = SOME A' /\ A'.E = base + n2w (h + LENGTH (bytes (load_code wd a b imm))) /\
         ia_rel p (s with regs := set_reg s.regs a (load_le s.mem (ea s b imm) (width_bytes wd))) A' /\ frame p A A'
Proof
  strip_tac >> `vm_blk s.regs A /\ vm_mem p s.mem A` by fs [ia_rel_def, ia_st_def] >>
  mp_tac (Q.INST [`r` |-> `s.regs`, `m` |-> `s.mem`] load_seq) >> impl_tac >- fs [ea_def] >> strip_tac >>
  drule_at (Pos last) seq_straight >> disch_then (qspecl_then [`h`, `cs`, `base`] mp_tac) >>
  impl_tac >- (Cases_on `wd` >> fs [load_code_def, ld_acc_def, is_je_def]) >> strip_tac >>
  qexistsl_tac [`LENGTH (load_code wd a b imm)`, `A'`] >> asm_rewrite_tac [] >> conj_tac
  >- (irule rel_regs >> fs [ea_def] >> qexists_tac `A` >> simp [])
  >> irule frame_pure >> simp []
QED

Theorem store_in:
  code_has cs h (store_code wd a b imm) /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\ ia_rel p s A /\
  a < 16 /\ b < 16 /\ in_bounds p (ea s b imm) (width_bytes wd) ==>
  ?n A'. arun n base cs A = SOME A' /\ A'.E = base + n2w (h + LENGTH (bytes (store_code wd a b imm))) /\
         ia_rel p (s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (s.regs a)) A' /\ frame p A A'
Proof
  strip_tac >> `vm_blk s.regs A /\ vm_mem p s.mem A` by fs [ia_rel_def, ia_st_def] >>
  mp_tac (Q.INST [`r` |-> `s.regs`, `m` |-> `s.mem`] store_seq) >> impl_tac >- fs [ea_def] >> strip_tac >>
  drule_at (Pos last) seq_straight >> disch_then (qspecl_then [`h`, `cs`, `base`] mp_tac) >>
  impl_tac >- (Cases_on `wd` >> fs [store_code_def, st_acc_def, is_je_def]) >> strip_tac >>
  qexistsl_tac [`LENGTH (store_code wd a b imm)`, `A'`] >> asm_rewrite_tac [] >> conj_tac
  >- (irule rel_store >> fs [ea_def] >> qexists_tac `A` >> simp [])
  >> fs [frame_def]
QED

(* ---- One block ---- *)

(* At the block of a running state's pc, or at the jr table with the pc in eax. *)
Definition arrive_def:
  arrive p base loc jp s A <=>
    ia_rel p s A /\ s.stat = Running /\ s.pc < p.code_len /\
    (A.E = base + n2w (loc s.pc) \/ A.E = base + n2w jp /\ A.R EAX = n2w s.pc)
End

(* The code holds every block at its place. *)
Definition codes_def:
  codes cs loc hp jp p <=>
    LENGTH (bytes cs) < 4294967296 /\ p.code_len < 4294967296 /\
    !i. i < p.code_len ==> code_has cs (loc i) (block loc hp jp p (loc i) i)
End

Theorem st_rm:
  s'.regs = s.regs /\ s'.mem = s.mem ==> (ia_st p s' A v <=> ia_st p s A v)
Proof
  simp [ia_st_def]
QED

Theorem rel_jump:
  t < p.code_len ==> (ia_rel p (jump p s t pc) A <=> ia_rel p s A) /\ (jump p s t pc).pc = t /\
                     (jump p s t pc).stat = Running
Proof
  simp [jump_def, ia_rel_def, ia_st_def]
QED

Theorem sw2sw_small:
  n < 2147483648 ==> sw2sw (n2w n : word32) = (n2w n : word64)
Proof
  strip_tac >> `~BIT 31 n` by (irule bitTheory.NOT_BIT_GT_TWOEXP >> simp []) >>
  simp [sw2sw_def, bitTheory.SIGN_EXTEND_def, LET_THM]
QED

Theorem arun_chain:
  arun m base cs A = SOME A1 /\ arun n base cs A1 = SOME A2 ==> arun (m + n) base cs A = SOME A2
Proof
  simp [arun_add]
QED

Theorem goto_arrive:
  code_has cs h [jmp_to h (loc t)] /\ A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\ ia_rel p s A /\
  t < p.code_len ==>
  ?A'. arun 1 base cs A = SOME A' /\ arrive p base loc jp (jump p s t pc) A' /\ frame p A A'
Proof
  strip_tac >> drule_all goto_in >> strip_tac >> qexists_tac `A with E := base + n2w (loc t)` >>
  simp [arrive_def, rel_jump] >> conj_tac
  >- (irule rel_frame >> qexists_tac `A` >> simp [keeps_def])
  >> irule frame_pure >> simp [keeps_def]
QED

(* An integer operation, then the goto. *)
Theorem op_goto:
  op_code op = SOME is /\ op_ok op /\ code_has cs h (is ++ [jmp_to (h + LENGTH (bytes is)) (loc t)]) /\
  A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\ ia_rel p s A /\ t < p.code_len ==>
  ?n A'. arun n base cs A = SOME A' /\ frame p A A' /\
         arrive p base loc jp (jump p (s with regs := op_regs op s.regs) t pc) A'
Proof
  strip_tac >> drule code_split >> strip_tac >> drule_all op_in >> strip_tac >>
  drule_all goto_arrive >> disch_then (qspecl_then [`pc`, `jp`] strip_assume_tac) >>
  qexistsl_tac [`n + 1`, `A''`] >> metis_tac [arun_chain, frame_trans]
QED

(* The operations of instruction i, then its exit. *)
Definition after_def:
  after fo host p i ins s (w : 'w) =
    case nops_eval fo host p (FST (tr_instr i ins)) s w of
    | (INL s', w') => (nexit_eval p s' (SND (tr_instr i ins)), w')
    | (INR s', w') => (s', w')
End

(* At the stub c with the state as it was, or arrived with the state the instruction gives. *)
Definition ends_def:
  ends p base loc jp c s r (w : 'w) A <=>
    A.E = base + n2w c /\ ia_rel p s A \/ ?s'. r = (s', w) /\ arrive p base loc jp s' A
End

val native_tm =
  ``ok_ins p.code_len s.pc ins /\
    code_has cs h (ins_code h c s.pc ins ++
                   exit_code loc jp p.code_len (h + LENGTH (bytes (ins_code h c s.pc ins))) c (SND (tr_instr s.pc ins))) /\
    A.E = base + n2w h /\ LENGTH (bytes cs) < 4294967296 /\ p.code_len < 4294967296 /\ ia_rel p s A ==>
    ?n A'. arun n base cs A = SOME A' /\ frame p A A' /\
           ends p base loc jp c s (after fo host p s.pc ins s w) w A'``;
fun native_goal ins = subst [``ins : instr`` |-> ins] native_tm;

fun op_tac0 pre o1 i1 t1 =
  strip_tac >> fs [ins_code_def, exit_code_def, tr_instr_def, ok_ins_def] >> pre >>
  mp_tac (Q.INST [`op` |-> o1, `is` |-> i1, `t` |-> t1, `pc` |-> `s.pc`] op_goto) >>
  simp [op_code_def, op_ok_def] >> strip_tac >>
  qexistsl_tac [`n`, `A'`] >> simp [ends_def, after_def, tr_instr_def, nops_eval_def, nop_eval_def, nexit_eval_def, set_r_def, LET_THM] >>
  fs [op_regs_def];
val op_tac = op_tac0 ALL_TAC;

val native_li = store_thm ("native_li", native_goal ``Li a imm``, op_tac `NLi a imm` `li_code a imm` `s.pc + 1`);
val native_mov = store_thm ("native_mov", native_goal ``Mov a b``, op_tac `NMov a b` `mov_code a b` `s.pc + 1`);
val native_ext = store_thm ("native_ext", native_goal ``Ext f a b``, op_tac `NExt f a b` `ext_code f a b` `s.pc + 1`);
val native_alu = store_thm ("native_alu", native_goal ``Alu f a b d``,
  op_tac0 (Cases_on `alu_code f a b d` >> fs []) `NAlu f a b d` `THE (alu_code f a b d)` `s.pc + 1`);
val native_sel = store_thm ("native_sel", native_goal ``Sel a b c' d``,
  op_tac `NSel a b c' d` `sel_code a b c' d` `s.pc + 1`);
val native_jal = store_thm ("native_jal", native_goal ``Jal a t``,
  op_tac `NLi a (n2w (s.pc + 1))` `li_code a (n2w (s.pc + 1))` `t` >>
  `sw2sw (n2w (s.pc + 1) : word32) = (n2w (s.pc + 1) : word64)` by (irule sw2sw_small >> simp []) >> fs []);

(* A load or a store: the check, the access, then the goto. *)
fun mem_tac ins code lemma st =
  strip_tac >> fs [ok_ins_def] >>
  qabbrev_tac `ck = check_hi b imm (n2w c - n2w (h + 24)) ++ check_lo wd (n2w c - n2w (h + 24 + LENGTH (bytes (check_lo wd 0w))))` >>
  `ins_code h c s.pc ^ins = ck ++ ^code` by simp [ins_code_def, Abbr `ck`] >>
  `LENGTH (bytes ck) = 34` by simp ([Abbr `ck`, check_lo_len] @ len_rw) >>
  qpat_x_assum `code_has _ _ _` mp_tac >>
  asm_rewrite_tac [tr_instr_def, exit_code_def, bytes_append, listTheory.LENGTH_APPEND, GSYM listTheory.APPEND_ASSOC] >>
  BETA_TAC >> simp_tac (srw_ss ()) [] >> strip_tac >>
  drule code_split >> asm_rewrite_tac [] >> strip_tac >>
  qpat_x_assum `code_has cs h (ck ++ _)` (strip_assume_tac o MATCH_MP code_split) >>
  RULE_ASSUM_TAC (REWRITE_RULE [bytes_append, listTheory.LENGTH_APPEND]) >> rfs [] >>
  mp_tac check_in >> impl_tac >- fs [Abbr `ck`] >> strip_tac >>
  rename1 `arun (SUC m) base cs A = SOME A1` >>
  Cases_on `in_bounds p (ea s b imm) (width_bytes wd)` >> fs []
  >- (mp_tac (Q.INST [`h` |-> `h + 34`, `A` |-> `A1`] lemma) >> impl_tac >- fs [] >> strip_tac >>
      rename1 `arun n base cs A1 = SOME A2` >>
      mp_tac (Q.INST [`h` |-> `h + (LENGTH (bytes ^code) + 34)`, `A` |-> `A2`, `t` |-> `s.pc + 1`, `pc` |-> `s.pc`, `s` |-> st]
                     goto_arrive) >>
      impl_tac >- fs [] >> strip_tac >>
      qexistsl_tac [`SUC m + n + 1`, `A'`] >> rpt conj_tac >- metis_tac [arun_chain] >- metis_tac [frame_trans] >>
      simp [ends_def, after_def, tr_instr_def, nops_eval_def, nop_eval_def, nexit_eval_def, set_r_def, LET_THM]) >>
  qexistsl_tac [`SUC m`, `A1`] >> simp [ends_def];

val native_load = store_thm ("native_load", native_goal ``Load wd a b imm``,
  mem_tac ``Load wd a b imm`` ``load_code wd a b imm`` load_in
    `s with regs := set_reg s.regs a (load_le s.mem (ea s b imm) (width_bytes wd))`);
val native_store = store_thm ("native_store", native_goal ``Store wd a b imm``,
  mem_tac ``Store wd a b imm`` ``store_code wd a b imm`` store_in
    `s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (s.regs a)`);


val native_jmp = store_thm ("native_jmp", native_goal ``machine$Jmp t``,
  strip_tac >> `bytes [] = []` by simp [bytes_def] >> fs [ok_ins_def, ins_code_def, exit_code_def, tr_instr_def] >>
  mp_tac (Q.INST [`pc` |-> `s.pc`] goto_arrive) >> impl_tac >- fs [] >> strip_tac >>
  qexistsl_tac [`1`, `A'`] >> simp [ends_def, after_def, tr_instr_def, nops_eval_def, nexit_eval_def]);

val native_bnz = store_thm ("native_bnz", native_goal ``Bnz a t``,
  strip_tac >> `bytes [] = []` by simp [bytes_def] >> fs [ok_ins_def, ins_code_def, exit_code_def, tr_instr_def] >>
  `vm_blk s.regs A` by fs [ia_rel_def, ia_st_def] >>
  mp_tac (Q.INST [`r` |-> `s.regs`, `t1` |-> `loc (t : num) : num`, `t2` |-> `loc (s.pc + 1)`] branch_in) >> impl_tac >- fs [] >>
  strip_tac >> qexistsl_tac [`SUC m`, `A'`] >>
  `ia_rel p s A'` by (irule rel_frame >> qexists_tac `A` >> simp []) >>
  simp [ends_def, after_def, tr_instr_def, nops_eval_def, nexit_eval_def, frame_pure] >>
  Cases_on `s.regs a = 0w` >> fs [arrive_def, rel_jump]);

val native_jr = store_thm ("native_jr", native_goal ``Jr a``,
  strip_tac >> `bytes [] = []` by simp [bytes_def] >> fs [ok_ins_def, ins_code_def, exit_code_def, tr_instr_def] >>
  `vm_blk s.regs A` by fs [ia_rel_def, ia_st_def] >>
  mp_tac (Q.INST [`r` |-> `s.regs`, `n` |-> `p.code_len`] jr_in) >> impl_tac >- fs [] >>
  strip_tac >> qexistsl_tac [`SUC m`, `A'`] >>
  `ia_rel p s A'` by (irule rel_frame >> qexists_tac `A` >> simp []) >>
  simp [ends_def, after_def, tr_instr_def, nops_eval_def, nexit_eval_def, frame_pure] >>
  Cases_on `w2n (s.regs a) < p.code_len` >> fs [arrive_def, rel_jump]);


val native_in = store_thm ("native_in", native_tm,
  Cases_on `ins` >> TRY (simp [ok_ins_def] >> NO_TAC) >>
  FIRST (map MATCH_ACCEPT_TAC [native_li, native_mov, native_ext, native_alu, native_sel, native_load, native_store, native_jmp,
                               native_bnz, native_jal, native_jr]));

Theorem charge_len:
  LENGTH (bytes (charge_code 1 d)) = 22
Proof
  simp [charge_code_def, bytes_def, enc_length]
QED

Theorem stub_land:
  base + n2w (h + 22) + (n2w c - n2w (h + 22)) = base + n2w c : word32
Proof
  rewrite_tac [GSYM WORD_ADD_ASSOC, WORD_SUB_ADD2]
QED


(* One block: from its pc, either to the hand-over with the state as it was, or arrived where the step goes. *)
Theorem block_correct:
  codes cs loc hp jp p /\ s.stat = Running /\ s.pc < p.code_len /\ ia_rel p s A /\ A.E = base + n2w (loc s.pc) ==>
  ?n A'. arun (SUC n) base cs A = SOME A' /\ frame p A A' /\
         (hand p base hp s A' \/ ?s'. step fo host p s w = (s', w) /\ arrive p base loc jp s' A')
Proof
  strip_tac >> fs [codes_def] >> first_x_assum (qspec_then `s.pc` mp_tac) >> asm_rewrite_tac [] >>
  qabbrev_tac `h = loc s.pc` >>
  `code_has cs h (hand_code hp h s.pc) ==> ?n A'. arun (SUC n) base cs A = SOME A' /\ frame p A A' /\ hand p base hp s A'` by
    (strip_tac >> mp_tac (Q.INST [`i` |-> `s.pc`] hand_code_correct) >> impl_tac >- fs [] >> strip_tac >>
     qexistsl_tac [`1`, `A'`] >> fs [hand_def, DECIDE ``SUC 1 = 2``]) >>
  Cases_on `fetch p s.pc` >- (simp [block_def] >> metis_tac []) >>
  rename1 `fetch p s.pc = SOME ins` >>
  reverse (Cases_on `ok_ins p.code_len s.pc ins`) >- (simp [block_def] >> metis_tac []) >>
  asm_rewrite_tac [block_def, optionTheory.option_case_def, LET_THM] >> BETA_TAC >>
  qabbrev_tac `x = SND (tr_instr s.pc ins)` >>
  qabbrev_tac `h2 = h + 22 + LENGTH (bytes (ins_code 0 0 s.pc ins))` >>
  qabbrev_tac `c = h2 + LENGTH (bytes (exit_code loc jp p.code_len 0 0 x))` >>
  strip_tac >>
qpat_x_assum `code_has cs h (if _ then _ else _)` mp_tac >> asm_rewrite_tac [GSYM listTheory.APPEND_ASSOC] >> strip_tac >>
  drule code_split >> rewrite_tac [charge_len] >> strip_tac >>
  qpat_x_assum `code_has cs (h + 22) _` mp_tac >> rewrite_tac [listTheory.APPEND_ASSOC] >> strip_tac >>
  drule code_split >> strip_tac >>
  `LENGTH (bytes (ins_code (h + 22) c s.pc ins)) = LENGTH (bytes (ins_code 0 0 s.pc ins))` by MATCH_ACCEPT_TAC ins_len >>
  `LENGTH (bytes (exit_code loc jp p.code_len h2 c x)) = LENGTH (bytes (exit_code loc jp p.code_len 0 0 x))` by
    MATCH_ACCEPT_TAC exit_len >>
  `h + 22 + LENGTH (bytes (ins_code (h + 22) c s.pc ins)) = h2` by simp [Abbr `h2`] >>
  `h + 22 + LENGTH (bytes (ins_code (h + 22) c s.pc ins ++ exit_code loc jp p.code_len h2 c x)) = c` by
    (rewrite_tac [bytes_append, listTheory.LENGTH_APPEND] >> simp [Abbr `c`, Abbr `h2`]) >>
  qpat_x_assum `code_has cs (h + 22 + _) (stub _ _ _)` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
mp_tac (Q.INST [`d` |-> `n2w c - n2w (h + 22)`] charge_in) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
  `s.fuel < dimword (:64)` by fs [ia_rel_def] >>
  Cases_on `s.fuel < 1`
  >- (`A1.E = base + n2w c` by asm_rewrite_tac [stub_land] >>
      mp_tac (Q.INST [`A` |-> `A1`, `i` |-> `s.pc`] stub_in) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
      qexistsl_tac [`10`, `A'`] >> rpt conj_tac
      >- (rewrite_tac [DECIDE ``SUC 10 = 5 + 6``] >> metis_tac [arun_chain])
      >- metis_tac [frame_trans]
      >> simp []) >>
  `A1.E = base + n2w (h + 22)` by asm_simp_tac std_ss [WORD_ADD_0] >>
  `ia_rel p (s with fuel := s.fuel - 1) A1` by (mp_tac (Q.INST [`n` |-> `1`, `A` |-> `A1`] charge_done) >> simp []) >>
  mp_tac (Q.INST [`s` |-> `s with fuel := s.fuel - 1`, `h` |-> `h + 22`, `A` |-> `A1`] native_in) >>
  simp_tac (srw_ss ()) [] >>
  impl_tac >- (asm_rewrite_tac [] >> qunabbrev_tac `x` >> asm_rewrite_tac []) >> strip_tac >>
  rename1 `arun n base cs A1 = SOME A2` >>
  `step fo host p s w = after fo host p s.pc ins (s with fuel := s.fuel - 1) w` by
    (rewrite_tac [after_def] >> irule step_native >> asm_rewrite_tac [] >>
     qpat_x_assum `ok_ins _ _ _` mp_tac >> Cases_on `ins` >> simp [ok_ins_def, isolationTheory.is_q64_def]) >>
  fs [ends_def]
  >- (`ia_st p s A2 (n2w s.fuel - 1w)` by
        (`ia_st p (s with fuel := s.fuel - 1) A2 (n2w (s.fuel - 1))` by fs [ia_rel_def] >>
         `n2w (s.fuel - 1) = n2w s.fuel - 1w : word64` by (irule n2w_sub >> decide_tac) >>
         `(s with fuel := s.fuel - 1).regs = s.regs /\ (s with fuel := s.fuel - 1).mem = s.mem` by simp [] >>
         metis_tac [st_rm]) >>
      mp_tac (Q.INST [`A` |-> `A2`, `i` |-> `s.pc`] stub_in) >> impl_tac >- fs [] >> strip_tac >>
      qexistsl_tac [`4 + n + 6`, `A'`] >> rpt conj_tac
      >- (rewrite_tac [DECIDE ``SUC (4 + n + 6) = 5 + n + 6``] >> metis_tac [arun_chain])
      >- metis_tac [frame_trans]
      >> simp []) >>
  qexistsl_tac [`4 + n`, `A2`] >> rpt conj_tac
  >- (rewrite_tac [DECIDE ``SUC (4 + n) = 5 + n``] >> metis_tac [arun_chain])
  >- metis_tac [frame_trans]
  >> metis_tac []
QED
