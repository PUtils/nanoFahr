(* Backend B on x86-64 (docs/design/translator.md): the code of one instruction's operations, and one lemma for all of them.

   ins_code is every instruction the backend translates, less its fuel charge and its exit. Positions are counted in bytes from the
   start of the code: h is where this code starts, and c where the hand-over for the same instruction does, always further on.
   ins_correct: the code ends after itself with the state the operations leave, or at the hand-over with the state it started from. *)
Theory x64Ins
Ancestors
  machine ntl x64_step x64Step x64Ops x64Check
Libs
  wordsLib blastLib x64ChainLib

(* ---- Positions ---- *)

Definition at_def:
  at (base : word64) (h : num) = base + n2w h
End

Theorem at_add:
  at base h + n2w k = at base (h + k)
Proof
  rewrite_tac [at_def, GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

(* A branch that ends at q, to t: its 32-bit displacement. Both below 2^31, it reaches. *)
Definition rel_def:
  rel (q : num) (t : num) = (n2w t - n2w q) : word32
End

Theorem at_rel:
  q < 2 ** 31 /\ t < 2 ** 31 ==> at base q + sw2sw (rel q t) = at base t
Proof
  strip_tac >> rewrite_tac [at_def, rel_def] >>
  `!a b : word64. a <+ 0x80000000w /\ b <+ 0x80000000w ==>
                  sw2sw (w2w b - w2w a : word32) = b - a` by BBLAST_TAC >>
  pop_assum (qspecl_then [`n2w q`, `n2w t`] mp_tac) >> impl_tac >- fs [wordsTheory.word_lo_n2w] >>
  `w2w (n2w q : word64) = n2w q : word32 /\ w2w (n2w t : word64) = n2w t : word32`
    by simp [wordsTheory.w2w_n2w, bitTheory.BITS_ZERO3] >>
  asm_rewrite_tac [] >> disch_then SUBST1_TAC >>
  rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.WORD_SUB_ADD2]
QED

(* ---- Which instructions, and their code ---- *)

(* n is the code's length, i the pc. Handed over: the last instruction when it would fall off the end, a jump to outside the
   code, everything that stops, calls the host or uses floats, the checked cadd, csub and cmul, and the divisions. *)
Definition ok_ins_def:
  ok_ins n i ins <=>
    case ins of
    | Li a imm => a < 16 /\ i + 1 < n
    | Mov a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Ext f a b => a < 16 /\ b < 16 /\ i + 1 < n
    | Alu f a b c => a < 16 /\ b < 16 /\ c < 16 /\ i + 1 < n /\ alu_ok f
    | Sel a b c d => a < 16 /\ b < 16 /\ c < 16 /\ d < 16 /\ i + 1 < n
    | Load wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Store wd a b imm => a < 16 /\ b < 16 /\ i + 1 < n
    | Jmp t => t < n
    | Bnz a t => a < 16 /\ t < n /\ i + 1 < n
    | Jal a t => a < 16 /\ t < n /\ i + 1 < 2 ** 31
    | Jr a => a < 16
    | _ => F
End

(* The guard's jae ends 14 bytes after the address code. *)
Definition guard_at_def:
  guard_at vloc h c wd b imm = guard_code vloc wd b imm (rel (h + code_len (addr_code vloc b imm) + 14) c)
End

Definition ins_code_def:
  ins_code vloc h c (i : num) ins =
    case ins of
    | Li a imm => enc_all (li_code vloc a imm)
    | Mov a b => enc_all (mov_code vloc a b)
    | Ext f a b => enc_all (ext_code vloc f a b)
    | Alu f a b d => enc_all (alu_code vloc f a b d)
    | Sel a b c d => enc_all (sel_code vloc a b c d)
    | Load wd a b imm => guard_at vloc h c wd b imm ++ enc_all (load_code vloc wd a)
    | Store wd a b imm => guard_at vloc h c wd b imm ++ enc_all (store_code vloc wd a)
    | Jal a t => enc_all (li_code vloc a (n2w (i + 1)))
    | _ => []
End

(* ---- One lemma for all ---- *)

Definition ins_post_def:
  ins_post vloc fo host cx p s w ops base e c ms <=>
    ?ms'. RTC x64_next ms ms' /\ out cx p ms ms' /\
          ((?s1. nops_eval fo host p ops s (w : 'w) = (INL s1, w) /\ x64_rel vloc cx p s1 ms' /\ ms'.RIP = at base e) \/
           (x64_rel vloc cx p s ms' /\ ms'.RIP = at base c))
End

(* Straight-line code, as the operation lemmas give it, done. *)
Theorem post_ops[local]:
  x64_rel vloc cx p s ms /\ NRC x64_next k ms ms' /\ x64_keeps vloc ms ms' /\ x64_regs vloc s1 ms' /\
  s1.mem = s.mem /\ s1.fuel = s.fuel /\ nops_eval fo host p ops s w = (INL s1, w) /\
  ms.RIP = at base h /\ ms'.RIP = ms.RIP + n2w L /\ e = h + L ==>
  ins_post vloc fo host cx p s w ops base e c ms
Proof
  strip_tac >> rewrite_tac [ins_post_def] >> qexists_tac `ms'` >>
  `x64_rel vloc cx p s1 ms' /\ out cx p ms ms'` by metis_tac [rel_keeps] >> rpt conj_tac
  >- metis_tac [nrc_rtc]
  >- asm_rewrite_tac []
  >> disj1_tac >> qexists_tac `s1` >> asm_rewrite_tac [at_add]
QED

val ops_ss = [nops_eval_def, nop_eval_def, set_r_def];

Theorem ins_code_len[local]:
  (!a imm. LENGTH (enc_all (li_code vloc a imm)) = code_len (li_code vloc a imm)) /\
  (!l. LENGTH (enc_all l) = code_len l)
Proof
  simp [code_len_enc]
QED

Theorem guard_len14[local]:
  LENGTH (guard_code vloc wd b imm d) = code_len (addr_code vloc b imm) + 14
Proof
  simp [guard_code_def, check_len, code_len_enc]
QED

Theorem load_post[local]:
  a < 16 /\ b < 16 /\ x64_rel vloc cx p s ms /\ ms.RIP = at base h /\
  bytes_at ms.MEM ms.RIP (guard_at vloc h c wd b imm ++ enc_all (load_code vloc wd a)) /\
  h + LENGTH (guard_at vloc h c wd b imm ++ enc_all (load_code vloc wd a)) <= c /\ c < 2 ** 31 ==>
  ins_post vloc fo host cx p s w [NCheck b imm (width_bytes wd) i; NLoad wd a b imm] base
    (h + LENGTH (guard_at vloc h c wd b imm ++ enc_all (load_code vloc wd a))) c ms
Proof
  strip_tac >> rewrite_tac [ins_post_def] >>
  Cases_on `in_bounds p (ea s b imm) (width_bytes wd)`
  >- (qpat_x_assum `bytes_at _ _ _` mp_tac >> rewrite_tac [guard_at_def] >> strip_tac >>
      drule_all checked_load_correct >> strip_tac >> qexists_tac `ms'` >> asm_rewrite_tac [] >> disj1_tac >>
      simp [nops_eval_def, nop_eval_def, set_r_def] >> TRY (conj_tac >- fs [set_r_def]) >>
      once_rewrite_tac [wordsTheory.WORD_ADD_COMM] >> rewrite_tac [at_add])
  >> qpat_x_assum `bytes_at _ _ _` mp_tac >> rewrite_tac [guard_at_def, bytes_at_append] >> strip_tac >>
  drule_all guard_correct >> strip_tac >> qexists_tac `ms'` >> asm_rewrite_tac [] >>
  conj_tac >- (irule out_same >> fs [x64_same_def]) >> disj2_tac >>
  PURE_REWRITE_TAC [guard_len14] >> rewrite_tac [at_add, arithmeticTheory.ADD_ASSOC] >> irule at_rel >>
  qpat_x_assum `h + LENGTH _ <= c` mp_tac >> rewrite_tac [guard_at_def, guard_len14, listTheory.LENGTH_APPEND] >> decide_tac
QED

Theorem store_post[local]:
  a < 16 /\ b < 16 /\ x64_rel vloc cx p s ms /\ ms.RIP = at base h /\
  bytes_at ms.MEM ms.RIP (guard_at vloc h c wd b imm ++ enc_all (store_code vloc wd a)) /\
  h + LENGTH (guard_at vloc h c wd b imm ++ enc_all (store_code vloc wd a)) <= c /\ c < 2 ** 31 ==>
  ins_post vloc fo host cx p s w [NCheck b imm (width_bytes wd) i; NStore wd a b imm] base
    (h + LENGTH (guard_at vloc h c wd b imm ++ enc_all (store_code vloc wd a))) c ms
Proof
  strip_tac >> rewrite_tac [ins_post_def] >>
  Cases_on `in_bounds p (ea s b imm) (width_bytes wd)`
  >- (qpat_x_assum `bytes_at _ _ _` mp_tac >> rewrite_tac [guard_at_def] >> strip_tac >>
      drule_all checked_store_correct >> strip_tac >> qexists_tac `ms'` >> asm_rewrite_tac [] >> disj1_tac >>
      simp [nops_eval_def, nop_eval_def, set_r_def] >> TRY (conj_tac >- fs [set_r_def]) >>
      once_rewrite_tac [wordsTheory.WORD_ADD_COMM] >> rewrite_tac [at_add])
  >> qpat_x_assum `bytes_at _ _ _` mp_tac >> rewrite_tac [guard_at_def, bytes_at_append] >> strip_tac >>
  drule_all guard_correct >> strip_tac >> qexists_tac `ms'` >> asm_rewrite_tac [] >>
  conj_tac >- (irule out_same >> fs [x64_same_def]) >> disj2_tac >>
  PURE_REWRITE_TAC [guard_len14] >> rewrite_tac [at_add, arithmeticTheory.ADD_ASSOC] >> irule at_rel >>
  qpat_x_assum `h + LENGTH _ <= c` mp_tac >> rewrite_tac [guard_at_def, guard_len14, listTheory.LENGTH_APPEND] >> decide_tac
QED

(* The operation lemmas end in ms' with the VM state s1 in place, after k steps and code_len bytes: those are the witnesses. *)
val post_tac : tactic = fn (asl, w) =>
  let val regs = first (fn t => can (match_term ``x64_regs vloc (ss1 : state) ms'``) t andalso
                                 not (aconv (rand (rator t)) ``s : state``)) asl
      val s1 = rand (rator regs)
      val nrc = first (fn t => can (match_term ``NRC x64_next kk ms ms'``) t) asl
      val k = rand (rator (rator nrc))
      val rip = first (fn t => can (match_term ``(ms' : x64_state).RIP = ms.RIP + n2w LL``) t) asl
      val L = rand (rand (rhs rip))
  in (reverse conj_tac >- asm_rewrite_tac [] >>
      map_every exists_tac [L, ``h : num``, k, ``ms' : x64_state``, s1] >>
      asm_simp_tac (srw_ss()) [code_len_enc, nops_eval_def, nop_eval_def, set_r_def, imm31, LET_THM]) (asl, w)
  end;

Theorem ins_correct:
  ok_ins n i ins /\ x64_rel vloc cx p s ms /\ ms.RIP = at base h /\ bytes_at ms.MEM ms.RIP (ins_code vloc h c i ins) /\
  h + LENGTH (ins_code vloc h c i ins) <= c /\ c < 2 ** 31 ==>
  ins_post vloc fo host cx p s w (FST (tr_instr i ins)) base (h + LENGTH (ins_code vloc h c i ins)) c ms
Proof
  strip_tac >> `vloc_ok vloc /\ x64_regs vloc s ms /\ x64_ok ms` by fs [x64_rel_def, x64_st_def] >>
  qpat_x_assum `ok_ins _ _ _` mp_tac >> Cases_on `ins` >> simp_tac (srw_ss()) [ok_ins_def] >> strip_tac >>
  fs [ins_code_def, tr_instr_def, GSYM code_at_bytes, code_len_enc]
  >- (drule_all li_code_correct >> strip_tac >> irule post_ops >> post_tac)
  >- (drule_all mov_code_correct >> strip_tac >> irule post_ops >> post_tac)
  >- (drule_all ext_code_correct >> strip_tac >> irule post_ops >> post_tac)
  >- (drule_all alu_code_correct >> strip_tac >> irule post_ops >> post_tac)
  >- (drule_all sel_code_correct >> strip_tac >> irule post_ops >> post_tac)
  >- (`h + (LENGTH (enc_all (load_code vloc w' n')) + LENGTH (guard_at vloc h c w' n0 c')) =
       h + LENGTH (guard_at vloc h c w' n0 c' ++ enc_all (load_code vloc w' n'))` by simp [] >>
      pop_assum SUBST1_TAC >> irule load_post >> fs [code_at_bytes])
  >- (`h + (LENGTH (enc_all (store_code vloc w' n')) + LENGTH (guard_at vloc h c w' n0 c')) =
       h + LENGTH (guard_at vloc h c w' n0 c' ++ enc_all (store_code vloc w' n'))` by simp [] >>
      pop_assum SUBST1_TAC >> irule store_post >> fs [code_at_bytes])
  >> TRY (drule_all li_code_correct >> strip_tac >> irule post_ops >> post_tac >> NO_TAC)
  >> rewrite_tac [ins_post_def] >> qexists_tac `ms` >> simp [out_def] >> disj1_tac >> simp [nops_eval_def]
QED
