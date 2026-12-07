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
  s.stat = Running /\ s.pc < p.code_len /\ fetch p s.pc = SOME ins /\ ~(s.fuel < 1) ==>
  step fo host p s w =
    case nops_eval fo host p (FST (tr_instr s.pc ins)) (s with fuel := s.fuel - 1) w of
    | (INL s', w') => (nexit_eval p s' (SND (tr_instr s.pc ins)), w')
    | (INR s', w') => (s', w')
Proof
  strip_tac >> rewrite_tac [GSYM translate_step] >>
  Cases_on `tr_instr s.pc ins` >>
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
