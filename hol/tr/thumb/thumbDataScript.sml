(* Backend T, NTL to Thumb (docs/design/translator-thumb.md): constants and memory accesses, on tsem's abstract state.

   A 32-bit constant is one movs when it or its complement fits in a byte (then mvns), else movs, and three lsls and adds by a byte.
   The instance's memory starts at r8 and is r10 bytes long (mem_ok). An access, already checked, computes its address into r4:
   r8 + the base register's low word + the offset; in bounds, that is r8 + ea. It then reads or writes byte by byte (ldrb, strb),
   since ARMv6-M faults on an unaligned ldr and a VM address can be any address. *)
Theory thumbData
Ancestors
  machine ntl thumbStep thumbLower thumbMul
Libs
  wordsLib blastLib dep_rewrite thumbLowerLib

(* ---- Where the instance's memory lives ---- *)

(* The memory, at r8, its size in r10, and no byte of it in the register file. *)
Definition mem_ok_def:
  mem_ok (p : prog) (s : state) ts <=>
    p.mem_size < 2 ** 32 /\ ts.h 2w = n2w p.mem_size /\
    (!k. k < p.mem_size ==> ts.mem (ts.h 0w + n2w k) = s.mem k) /\
    (!k x. k < p.mem_size /\ x < 128 ==> ts.h 0w + n2w k <> ts.r 7w + n2w x)
End

(* No byte of the memory in an operation's code, at most 512 bytes at pc. *)
Definition mem_apart_def:
  mem_apart (p : prog) (base : word32) (pc : word32) <=> !k y. k < p.mem_size /\ y < 512 ==> base + n2w k <> pc + n2w y
End

(* ---- The code ---- *)

Definition li_ops_def:
  li_ops d (v : word32) =
    if v <+ 256w then [TMovI d (w2w v)]
    else if ~v <+ 256w then [TMovI d (w2w (~v)); TMvns d d]
    else [TMovI d ((31 >< 24) v); TLslI d d 8w; TAddsI d ((23 >< 16) v); TLslI d d 8w; TAddsI d ((15 >< 8) v);
          TLslI d d 8w; TAddsI d ((7 >< 0) v)]
End

(* NLi a imm: the low word, then its sign above. *)
Definition li_tcode_def:
  li_tcode a imm = li_ops 0w imm ++ [TAsrI 1w 0w 31w] ++ st2 a
End

(* The address of an access into r4, with r5 as scratch. *)
Definition ea_ops_def:
  ea_ops b imm = [TLdr 4w 7w (n2w (2 * b))] ++ li_ops 5w imm ++ [TAdds 4w 4w 5w; TMovFromHi 5w 0w; TAdds 4w 4w 5w]
End

(* Four bytes from r4 + k into register d, little-endian, through r2. *)
Definition lw_ops_def:
  lw_ops d (k : word5) =
    [TLdrb d 4w k; TLdrb 2w 4w (k + 1w); TLslI 2w 2w 8w; TOrrs d 2w; TLdrb 2w 4w (k + 2w); TLslI 2w 2w 16w; TOrrs d 2w;
     TLdrb 2w 4w (k + 3w); TLslI 2w 2w 24w; TOrrs d 2w]
End

(* The value of a load into r0:r1. *)
Definition ldb_ops_def:
  ldb_ops W8 = [TLdrb 0w 4w 0w; TMovI 1w 0w] /\
  ldb_ops W16 = [TLdrb 0w 4w 0w; TLdrb 2w 4w 1w; TLslI 2w 2w 8w; TOrrs 0w 2w; TMovI 1w 0w] /\
  ldb_ops W32 = lw_ops 0w 0w ++ [TMovI 1w 0w] /\
  ldb_ops W64 = lw_ops 0w 0w ++ lw_ops 1w 4w
End

(* The four bytes of register r to r4 + k, through r2. *)
Definition sw_ops_def:
  sw_ops r (k : word5) =
    [TStrb r 4w k; TLsrI 2w r 8w; TStrb 2w 4w (k + 1w); TLsrI 2w r 16w; TStrb 2w 4w (k + 2w); TLsrI 2w r 24w;
     TStrb 2w 4w (k + 3w)]
End

(* The value in r0:r1 to memory. *)
Definition stb_ops_def:
  stb_ops W8 = [TStrb 0w 4w 0w] /\
  stb_ops W16 = [TStrb 0w 4w 0w; TLsrI 2w 0w 8w; TStrb 2w 4w 1w] /\
  stb_ops W32 = sw_ops 0w 0w /\
  stb_ops W64 = sw_ops 0w 0w ++ sw_ops 1w 4w
End

Definition load_tcode_def:
  load_tcode wd a b imm = ea_ops b imm ++ (ldb_ops wd ++ st2 a)
End

Definition store_tcode_def:
  store_tcode wd a b imm = ea_ops b imm ++ (ld2 a 0w 1w ++ stb_ops wd)
End

(* ---- Constants ---- *)

Theorem li_block:
  code_at ts.mem ts.pc (li_ops d v) ==>
  truns (li_ops d v) ts /\ (trun (li_ops d v) ts).r = (d =+ v) ts.r /\ (trun (li_ops d v) ts).h = ts.h /\
  (trun (li_ops d v) ts).r12 = ts.r12 /\ (trun (li_ops d v) ts).mem = ts.mem /\
  (trun (li_ops d v) ts).pc = ts.pc + n2w (2 * LENGTH (li_ops d v))
Proof
  rw [li_ops_def] >> fs [code_at_def] >> run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  simp_tac std_ss [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw [] >> simp (wordsTheory.w2n_n2w :: awc_rws) >>
  rpt (qpat_x_assum `_ <+ _` mp_tac) >> rpt (qpat_x_assum `~(_ <+ _)` mp_tac) >> BBLAST_TAC
QED

(* NLi a imm: sw2sw imm in register a. *)
val li_vtac =
  rpt (qpat_x_assum `_ <+ _` mp_tac) >> rpt (qpat_x_assum `~(_ <+ _)` mp_tac) >>
  simp (wordsTheory.w2n_n2w :: awc_rws) >> BBLAST_TAC;

Theorem li_correct:
  a < 16 /\ op_pre s ts (li_tcode a imm) ==> op_post s a (sw2sw imm) ts (li_tcode a imm)
Proof
  Cases_on `imm <+ 256w` >> Cases_on `~imm <+ 256w` >>
  asm_simp_tac std_ss [li_tcode_def, li_ops_def, listTheory.APPEND] >>
  op_tac_v li_vtac [``a : num``]
QED

(* ---- The address ---- *)

Theorem ea_block:
  b < 16 /\ thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ code_at ts.mem ts.pc (ea_ops b imm) ==>
  truns (ea_ops b imm) ts /\
  (trun (ea_ops b imm) ts).r 4w = ts.h 0w + ((31 >< 0) (s.regs b) + imm) /\
  (trun (ea_ops b imm) ts).r 6w = ts.r 6w /\ (trun (ea_ops b imm) ts).r 7w = ts.r 7w /\
  (trun (ea_ops b imm) ts).h = ts.h /\ (trun (ea_ops b imm) ts).r12 = ts.r12 /\
  (trun (ea_ops b imm) ts).mem = ts.mem /\ (trun (ea_ops b imm) ts).pc = ts.pc + n2w (2 * LENGTH (ea_ops b imm))
Proof
  strip_tac >>
  `mword ts.mem (ts.r 7w + n2w (8 * b)) = (31 >< 0) (s.regs b) /\ aligned 2 (ts.r 7w + n2w (8 * b))`
    by (conj_tac >- fs [thumb_regs_def] >> metis_tac [reg_aligned]) >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE run_ss [ea_ops_def, code_at_append, code_at_def, listTheory.LENGTH,
    addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [ea_ops_def, trun_append, truns_append] >>
  `truns [TLdr 4w 7w (n2w (2 * b))] ts /\
   (trun [TLdr 4w 7w (n2w (2 * b))] ts).r = (4w =+ (31 >< 0) (s.regs b)) ts.r /\
   (trun [TLdr 4w 7w (n2w (2 * b))] ts).pc = ts.pc + 2w /\ (trun [TLdr 4w 7w (n2w (2 * b))] ts).mem = ts.mem /\
   (trun [TLdr 4w 7w (n2w (2 * b))] ts).h = ts.h /\ (trun [TLdr 4w 7w (n2w (2 * b))] ts).r12 = ts.r12`
    by (run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws)) >>
  qabbrev_tac `t0 = trun [TLdr 4w 7w (n2w (2 * b))] ts` >>
  mp_tac (Q.INST [`ts` |-> `t0`, `d` |-> `5w`, `v` |-> `imm`] li_block) >> impl_tac >- asm_rewrite_tac [] >>
  strip_tac >> qabbrev_tac `t1 = trun (li_ops 5w imm) t0` >>
  `t1.pc = ts.pc + n2w (2 * LENGTH ([TLdr 4w 7w (n2w (2 * b))] ++ li_ops 5w imm))`
    by (asm_rewrite_tac [] >> simp_tac arith_ss [listTheory.LENGTH_APPEND, listTheory.LENGTH, GSYM wordsTheory.WORD_ADD_ASSOC,
          wordsTheory.word_add_n2w, arithmeticTheory.LEFT_ADD_DISTRIB]) >>
  qpat_x_assum `t1.pc = t0.pc + _` kall_tac >>
  asm_rewrite_tac [] >> run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  simp (listTheory.LENGTH_APPEND :: awc_rws) >>
  FIRST [simp_tac arith_ss [arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB] >> NO_TAC, BBLAST_TAC]
QED

(* In bounds, the address's low word is the base register's plus the offset. *)
Theorem ea_low:
  !(x : word64) (i : word32). (n2w (w2n (x + sw2sw i)) : word32) = (31 >< 0) x + i
Proof
  rewrite_tac [GSYM wordsTheory.w2w_def] >> BBLAST_TAC
QED

(* ---- Loads ---- *)

Theorem load_le_suc:
  0 < n ==> load_le m e n = w2w (m e) + 256w * load_le m (e + 1) (n - 1)
Proof
  Cases_on `n` >> rw [load_le_def]
QED

Theorem mul256[local]:
  !x : word64. 256w * x = x << 8
Proof
  rw [wordsTheory.WORD_MUL_LSL]
QED

Theorem w2w5[local]:
  (w2w (0w : word5) : word32) = 0w /\ (w2w (1w : word5) : word32) = 1w /\ (w2w (2w : word5) : word32) = 2w /\
  (w2w (3w : word5) : word32) = 3w /\ (w2w (4w : word5) : word32) = 4w /\ (w2w (5w : word5) : word32) = 5w /\
  (w2w (6w : word5) : word32) = 6w /\ (w2w (7w : word5) : word32) = 7w
Proof
  EVAL_TAC
QED

(* The bytes at r4, into r0:r1, then to register a. *)
val load_vtac =
  full_simp_tac std_ss [wordsTheory.WORD_ADD_0] >> simp_tac arith_ss [load_le_suc, load_le_def] >>
  simp_tac std_ss [mul256] >> BBLAST_TAC;

Theorem load_rest:
  a < 16 /\ op_pre s ts (ldb_ops wd ++ st2 a) /\ (!j. j < width_bytes wd ==> ts.mem (ts.r 4w + n2w j) = m (e + j)) ==>
  op_post s a (load_le m e (width_bytes wd)) ts (ldb_ops wd ++ st2 a) /\ (trun (ldb_ops wd ++ st2 a) ts).h = ts.h
Proof
  strip_tac >> assume_tac w2w5 >>
  MAP_EVERY (fn k => first_assum (qspec_then k assume_tac)) [`0`, `1`, `2`, `3`, `4`, `5`, `6`, `7`] >>
  qpat_x_assum `!j. _` kall_tac >>
  Cases_on `wd` >> full_simp_tac arith_ss [width_bytes_def, wordsTheory.WORD_ADD_0] >>
  full_simp_tac std_ss [ldb_ops_def, lw_ops_def, listTheory.APPEND, wordsTheory.word_add_n2w] >>
  op_tac_v load_vtac [``a : num``]
QED

(* NLoad wd a b imm, checked: the address, then the bytes. Only the register file changes. *)
Theorem load_correct:
  a < 16 /\ b < 16 /\ thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ code_at ts.mem ts.pc (load_tcode wd a b imm) /\
  apart (ts.r 7w) (ts.pc + n2w (2 * LENGTH (ea_ops b imm))) /\ mem_ok p s ts /\ in_bounds p (ea s b imm) (width_bytes wd) ==>
  op_post s a (load_le s.mem (ea s b imm) (width_bytes wd)) ts (load_tcode wd a b imm) /\
  (trun (load_tcode wd a b imm) ts).h = ts.h
Proof
  strip_tac >> qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE std_ss [load_tcode_def, code_at_append]) >>
  drule_all ea_block >> strip_tac >>
  mp_tac (Q.INST [`ts` |-> `trun (ea_ops b imm) ts`, `e` |-> `ea s b imm`, `m` |-> `s.mem`] load_rest) >>
  impl_tac
  >- (asm_rewrite_tac [op_pre_def, code_at_append] >> rpt conj_tac
      >- metis_tac [thumb_regs_cong]
      >> rpt strip_tac >>
      `ea s b imm + j < p.mem_size` by full_simp_tac arith_ss [in_bounds_def] >>
      `ts.mem (ts.h 0w + n2w (ea s b imm + j)) = s.mem (ea s b imm + j)`
        by (qpat_x_assum `mem_ok _ _ _` mp_tac >> rewrite_tac [mem_ok_def] >> strip_tac >> first_x_assum irule >>
            asm_rewrite_tac []) >>
      pop_assum (SUBST1_TAC o SYM) >>
      rewrite_tac [GSYM wordsTheory.word_add_n2w, ea_def, ea_low, wordsTheory.WORD_ADD_ASSOC]) >>
  strip_tac >> rewrite_tac [load_tcode_def] >> qabbrev_tac `rest = ldb_ops wd ++ st2 a` >>
  rewrite_tac [op_post_def, trun_append, truns_append] >>
  full_simp_tac std_ss [op_post_def] >> rpt conj_tac
  >- rewrite_tac [listTheory.LENGTH_APPEND, arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w,
       wordsTheory.WORD_ADD_ASSOC]
  >> qpat_x_assum `!x. (trun rest _).mem x <> _ ==> _` mp_tac >> asm_rewrite_tac []
QED

(* ---- Stores ---- *)

(* n bytes of v written at x. *)
Definition bwrite_def:
  bwrite (m : word32 -> word8) (x : word32) n (v : word64) = \y. if w2n (y - x) < n then byte_of v (w2n (y - x)) else m y
End

Theorem bwrite_0:
  bwrite m x 0 v = m
Proof
  rw [bwrite_def, FUN_EQ_THM]
QED

Theorem bwrite_num:
  0 < n /\ n <= 4294967296 ==> bwrite m x n v = (x + n2w (n - 1) =+ byte_of v (n - 1)) (bwrite m x (n - 1) v)
Proof
  strip_tac >> simp_tac std_ss [bwrite_def, FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> qx_gen_tac `y` >>
  `n - 1 < 4294967296` by decide_tac >>
  `(x + n2w (n - 1) = y) <=> (w2n (y - x) = n - 1)`
    by (`(x + n2w (n - 1) = y) <=> (y - x = n2w (n - 1))`
          by (simp_tac std_ss [wordsTheory.WORD_EQ_SUB_RADD] >> metis_tac [wordsTheory.WORD_ADD_COMM]) >>
        pop_assum SUBST1_TAC >> eq_tac >> strip_tac
        >- asm_simp_tac arith_ss [wordsTheory.w2n_n2w, wordsTheory.dimword_32]
        >> metis_tac [wordsTheory.n2w_w2n]) >>
  pop_assum SUBST1_TAC >> Cases_on `w2n (y - x) = n - 1` >- asm_simp_tac arith_ss [] >>
  `(w2n (y - x) < n) = (w2n (y - x) < n - 1)` by decide_tac >> asm_rewrite_tac []
QED

(* Away from the bytes written, memory is as it was. *)
Theorem bwrite_away:
  (!d. d < n ==> y <> x + n2w d) ==> bwrite m x n v y = m y
Proof
  rw [bwrite_def] >> first_x_assum (qspec_then `w2n (y - x)` mp_tac) >> simp [] >>
  simp [wordsTheory.WORD_SUB_ADD2] >> metis_tac [wordsTheory.WORD_SUB_ADD, wordsTheory.WORD_ADD_COMM]
QED

Theorem upd_cong[local]:
  v = v' /\ f = f' ==> (a =+ v) f = (a =+ v') f'
Proof
  rw []
QED

(* A byte written away from the code leaves it where it was. *)
Theorem half_upd[local]:
  x <> a /\ x <> a + 1w ==> (half_at ((x =+ b) m) a h <=> half_at m a h)
Proof
  rw [half_at_def, combinTheory.APPLY_UPDATE_THM]
QED

(* r0:r1 from register a, then its bytes to r4. *)
Theorem store_rest:
  a < 16 /\ thumb_regs s t /\ aligned 2 (t.r 7w) /\ code_at t.mem t.pc (ld2 a 0w 1w ++ stb_ops wd) /\
  (!j y. j < width_bytes wd /\ y < 64 ==> t.r 4w + n2w j <> t.pc + n2w y) ==>
  truns (ld2 a 0w 1w ++ stb_ops wd) t /\
  (trun (ld2 a 0w 1w ++ stb_ops wd) t).mem = bwrite t.mem (t.r 4w) (width_bytes wd) (s.regs a) /\
  (trun (ld2 a 0w 1w ++ stb_ops wd) t).pc = t.pc + n2w (2 * LENGTH (ld2 a 0w 1w ++ stb_ops wd)) /\
  (trun (ld2 a 0w 1w ++ stb_ops wd) t).r 6w = t.r 6w /\ (trun (ld2 a 0w 1w ++ stb_ops wd) t).r 7w = t.r 7w /\
  (trun (ld2 a 0w 1w ++ stb_ops wd) t).h = t.h
Proof
  strip_tac >> assume_tac w2w5 >> assume_tac (GEN_ALL half_upd) >>
  `mword t.mem (t.r 7w + n2w (8 * a)) = (31 >< 0) (s.regs a) /\ mword t.mem (t.r 7w + n2w (8 * a + 4)) = (63 >< 32) (s.regs a) /\
   aligned 2 (t.r 7w + n2w (8 * a)) /\ aligned 2 (t.r 7w + n2w (8 * a + 4))`
    by (rpt conj_tac >> TRY (full_simp_tac std_ss [thumb_regs_def] >> NO_TAC) >> metis_tac [reg_aligned]) >>
  `!y. y < 64 ==> t.r 4w <> t.pc + n2w y`
    by (rpt strip_tac >> `0 < width_bytes wd` by (Cases_on `wd` >> simp [width_bytes_def]) >>
        first_x_assum (qspecl_then [`0`, `y`] mp_tac) >> simp []) >>
  Cases_on `wd` >> full_simp_tac std_ss [width_bytes_def] >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o
    SIMP_RULE std_ss [code_at_def, ld2_def, stb_ops_def, sw_ops_def, listTheory.APPEND, addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [ld2_def, stb_ops_def, sw_ops_def, listTheory.APPEND] >> run_tac >>
  full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  simp_tac arith_ss [bwrite_num, bwrite_0, wordsTheory.WORD_ADD_0] >>
  rpt (irule upd_cong >> conj_tac >- (simp_tac std_ss [byte_of_def] >> BBLAST_TAC)) >> TRY REFL_TAC
QED

Theorem ea_len[local]:
  LENGTH (ea_ops b imm) <= 11
Proof
  rw [ea_ops_def, li_ops_def]
QED

(* An offset within the memory, against the address written. *)
Theorem sub_off[local]:
  k < N /\ e + n <= N /\ N < 2 ** 32 ==>
  (w2n ((n2w k : word32) - n2w e) < n <=> e <= k /\ k < e + n) /\
  (e <= k ==> w2n ((n2w k : word32) - n2w e) = k - e)
Proof
  strip_tac >> `N < 4294967296` by full_simp_tac arith_ss [] >> `e < 4294967296` by decide_tac >> Cases_on `e <= k`
  >- (`(n2w k : word32) - n2w e = n2w (k - e)` by asm_simp_tac std_ss [wordsTheory.n2w_sub] >>
      `k - e < 4294967296` by decide_tac >>
      asm_simp_tac arith_ss [wordsTheory.w2n_n2w, wordsTheory.dimword_32]) >>
  `(n2w k : word32) - n2w e = n2w (k + (4294967296 - e))`
    by asm_simp_tac arith_ss [wordsTheory.word_sub_def, wordsTheory.word_2comp_n2w, wordsTheory.word_add_n2w,
         wordsTheory.dimword_32] >>
  `k + (4294967296 - e) < 4294967296` by decide_tac >>
  asm_simp_tac arith_ss [wordsTheory.w2n_n2w, wordsTheory.dimword_32]
QED

Theorem mword_bwrite_away[local]:
  (!d k. d < n /\ k < 4 ==> a + n2w k <> x + n2w d) ==> mword (bwrite m x n v) a = mword m a
Proof
  strip_tac >> simp_tac std_ss [mword_def] >>
  `!k. k < 4 ==> bwrite m x n v (a + n2w k) = m (a + n2w k)` by (rpt strip_tac >> irule bwrite_away >> metis_tac []) >>
  pop_assum (fn th => MAP_EVERY (fn k => assume_tac (SIMP_RULE std_ss [wordsTheory.WORD_ADD_0] (Q.SPEC k th))) [`0`, `1`, `2`, `3`]) >>
  fs []
QED

(* NStore wd a b imm, checked: the address, then the bytes. Only the bytes of the access change. *)
(* The register file is apart from the memory's bytes. *)
Theorem regs_away[local]:
  mem_ok p s ts /\ e + n <= p.mem_size /\ y < 125 /\ d < n /\ k < 4 ==>
  ts.r 7w + n2w y + n2w k <> ts.h 0w + n2w e + n2w d
Proof
  rewrite_tac [mem_ok_def] >> strip_tac >>
  first_x_assum (qspecl_then [`e + d`, `y + k`] mp_tac) >> impl_tac >- decide_tac >>
  rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >> metis_tac []
QED

Theorem store_correct:
  a < 16 /\ b < 16 /\ thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ code_at ts.mem ts.pc (store_tcode wd a b imm) /\
  mem_ok p s ts /\ mem_apart p (ts.h 0w) ts.pc /\ in_bounds p (ea s b imm) (width_bytes wd) ==>
  truns (store_tcode wd a b imm) ts /\
  thumb_regs s (trun (store_tcode wd a b imm) ts) /\
  mem_ok p (s with mem := mem_write s.mem (ea s b imm) (width_bytes wd) (s.regs a)) (trun (store_tcode wd a b imm) ts) /\
  (trun (store_tcode wd a b imm) ts).pc = ts.pc + n2w (2 * LENGTH (store_tcode wd a b imm)) /\
  (trun (store_tcode wd a b imm) ts).r 6w = ts.r 6w /\ (trun (store_tcode wd a b imm) ts).r 7w = ts.r 7w /\
  (trun (store_tcode wd a b imm) ts).h = ts.h /\
  !x. (trun (store_tcode wd a b imm) ts).mem x <> ts.mem x ==> ?k. k < p.mem_size /\ x = ts.h 0w + n2w k
Proof
  strip_tac >> qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE std_ss [store_tcode_def, code_at_append]) >>
  drule_all ea_block >> strip_tac >>
  `ts.h 0w + ((31 >< 0) (s.regs b) + imm) = ts.h 0w + n2w (ea s b imm)` by rewrite_tac [ea_def, ea_low] >>
  `ea s b imm + width_bytes wd <= p.mem_size /\ p.mem_size < 2 ** 32` by fs [in_bounds_def, mem_ok_def] >>
  mp_tac (Q.INST [`t` |-> `trun (ea_ops b imm) ts`] store_rest) >>
  impl_tac
  >- (asm_rewrite_tac [code_at_append] >> conj_tac >- metis_tac [thumb_regs_cong] >>
      rpt strip_tac >> qpat_x_assum `mem_apart _ _ _` mp_tac >> rewrite_tac [mem_apart_def] >>
      disch_then (qspecl_then [`ea s b imm + j`, `2 * LENGTH (ea_ops b imm) + y`] mp_tac) >>
      `LENGTH (ea_ops b imm) <= 11` by rewrite_tac [ea_len] >>
      impl_tac >- decide_tac >> rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >> asm_rewrite_tac []) >>
  strip_tac >> rewrite_tac [store_tcode_def] >> qabbrev_tac `rest = ld2 a 0w 1w ++ stb_ops wd` >>
  rewrite_tac [trun_append, truns_append] >> asm_rewrite_tac [] >>
  qabbrev_tac `e = ea s b imm` >> qabbrev_tac `n = width_bytes wd` >>
  qabbrev_tac `t2 = trun rest (trun (ea_ops b imm) ts)` >>
  `t2.mem = bwrite ts.mem (ts.h 0w + n2w e) n (s.regs a) /\ t2.r 7w = ts.r 7w /\ t2.h = ts.h` by asm_rewrite_tac [] >>
  rpt conj_tac
  >- (* the register file is apart from the bytes written *)
     (rewrite_tac [thumb_regs_def] >> asm_rewrite_tac [] >> rpt strip_tac >>
      `8 * j < 125 /\ 8 * j + 4 < 125` by decide_tac >>
      DEP_REWRITE_TAC [mword_bwrite_away] >> rpt conj_tac >>
      TRY (rpt strip_tac >> metis_tac [regs_away] >> NO_TAC) >>
      full_simp_tac std_ss [thumb_regs_def])
  >- (qpat_x_assum `mem_ok _ _ _` mp_tac >> rewrite_tac [mem_ok_def] >> strip_tac >> asm_rewrite_tac [] >>
      simp_tac (srw_ss()) [mem_write_def] >> rpt strip_tac >> simp_tac std_ss [bwrite_def] >>
      `(n2w k + ts.h 0w) - (n2w e + ts.h 0w) = (n2w k : word32) - n2w e`
        by (rewrite_tac [wordsTheory.WORD_SUB_PLUS, wordsTheory.WORD_ADD_SUB] >> simp [wordsTheory.WORD_SUB_PLUS]) >>
      pop_assum SUBST1_TAC >>
      mp_tac (Q.INST [`N` |-> `p.mem_size`] sub_off) >> impl_tac >- asm_rewrite_tac [] >> strip_tac >>
      asm_rewrite_tac [] >> IF_CASES_TAC
      >- (pop_assum strip_assume_tac >> res_tac >> asm_rewrite_tac [])
      >> metis_tac [wordsTheory.WORD_ADD_COMM])
  >- rewrite_tac [listTheory.LENGTH_APPEND, arithmeticTheory.LEFT_ADD_DISTRIB, GSYM wordsTheory.word_add_n2w,
       wordsTheory.WORD_ADD_ASSOC]
  >> rpt strip_tac >> CCONTR_TAC >> qpat_x_assum `bwrite _ _ _ _ _ <> _` mp_tac >> simp_tac std_ss [] >>
  irule bwrite_away >> rpt strip_tac >>
  qpat_x_assum `~ ?k. _` mp_tac >> simp_tac std_ss [] >> qexists_tac `e + d` >>
  asm_rewrite_tac [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >> decide_tac
QED

(* ---- The bounds check ---- *)

(* NCheck b imm n, without its branch: the carry ends set exactly when the access is in bounds. x = r b + imm, 64-bit, in r0:r1;
   then r0 + n, whose carry goes into r1; then whether r10 >= r0 + n; the access is in bounds when r1 is 0 and that holds. *)
Definition check_ops_def:
  check_ops b imm (n : num) =
    ld2 b 0w 1w ++ li_ops 2w imm ++
    [TAsrI 3w 2w 31w; TAdds 0w 0w 2w; TAdcs 1w 3w;
     TAddsI 0w (n2w n); TMovI 2w 0w; TAdcs 2w 2w; TOrrs 1w 2w;
     TMovFromHi 3w 2w; TCmp 3w 0w; TMovI 2w 0w; TAdcs 2w 2w;
     TMovI 3w 1w; TEors 2w 3w; TOrrs 1w 2w; TRsbs 1w 1w]
End

(* In bounds, as the code tests it. *)
Theorem bounds_words[local]:
  N < 2 ** 32 /\ n < 256 ==>
  (w2n (X : word64) + n <= N <=>
   (63 >< 32) X = 0w : word32 /\ ~((31 >< 0) X + n2w n <+ (31 >< 0) X : word32) /\ (31 >< 0) X + n2w n <=+ (n2w N : word32))
Proof
  strip_tac >> `(((63 >< 32) X : word32) = 0w) <=> X <+ 0x100000000w` by BBLAST_TAC >> pop_assum SUBST1_TAC >>
  `((31 >< 0) X : word32) = w2w X` by BBLAST_TAC >> pop_assum SUBST1_TAC >>
  `N < 4294967296` by full_simp_tac arith_ss [] >>
  Cases_on `X` >>
  full_simp_tac std_ss [wordsTheory.word_lo_n2w, wordsTheory.word_ls_n2w, wordsTheory.w2w_n2w, wordsTheory.w2n_n2w,
    wordsTheory.word_add_n2w, wordsTheory.dimword_32, wordsTheory.dimword_64, wordsTheory.dimindex_32, wordsTheory.dimindex_64] >>
  Cases_on `n' < 4294967296` >> asm_simp_tac arith_ss [] >>
  `BITS 31 0 n' = n'` by asm_simp_tac arith_ss [bitTheory.BITS_ZERO3, arithmeticTheory.LESS_MOD] >>
  asm_simp_tac arith_ss [arithmeticTheory.LESS_MOD] >>
  Cases_on `n' + n < 4294967296` >> asm_simp_tac arith_ss [arithmeticTheory.LESS_MOD] >>
  `(n' + n) MOD 4294967296 = n' + n - 4294967296`
    by (`n' + n - 4294967296 < 4294967296` by decide_tac >>
        `(n' + n - 4294967296) MOD 4294967296 = (n' + n) MOD 4294967296` by asm_simp_tac arith_ss [arithmeticTheory.SUB_MOD] >>
        pop_assum (SUBST1_TAC o SYM) >> asm_simp_tac arith_ss [arithmeticTheory.LESS_MOD]) >>
  pop_assum (assume_tac o ONCE_REWRITE_RULE [arithmeticTheory.ADD_COMM]) >> asm_simp_tac arith_ss []
QED

(* The halves of a 64-bit base plus a sign-extended offset, as the code computes them. *)
Theorem sum_hi[local]:
  !(X : word64) (i : word32). ((63 >< 32) (sw2sw i + X) : word32) =
    (i >> 31) + (if i + ((31 >< 0) X : word32) <+ ((31 >< 0) X : word32) then 1w else 0w) + ((63 >< 32) X : word32)
Proof
  rpt gen_tac >> IF_CASES_TAC >> pop_assum mp_tac >> BBLAST_TAC
QED

Theorem sum_lo[local]:
  !(X : word64) (i : word32). ((31 >< 0) (sw2sw i + X) : word32) = i + ((31 >< 0) X : word32)
Proof
  BBLAST_TAC
QED

(* The carry the check leaves, with the high word and the low sum as variables; G and L2 are named so the
   bit-blaster sees two 32-bit adders and three comparisons. *)
Theorem check_words[local]:
  !(i : word32) (L : word32) (H : word32) (k : word8) (M : word32).
    (((~(i >> 31 + (if i + L <+ L then 1w else 0w) + H) &&
       ~((if M + ~(i + w2w k + L) + 1w <=+ M then 1w else 0w) ?? 1w)) &&
      ~(if i + w2w k + L <+ i + L then 1w else 0w)) + 1w <=+
     ((~(i >> 31 + (if i + L <+ L then 1w else 0w) + H) &&
       ~((if M + ~(i + w2w k + L) + 1w <=+ M then 1w else 0w) ?? 1w)) &&
      ~(if i + w2w k + L <+ i + L then 1w else 0w)) <=>
     i >> 31 + (if i + L <+ L then 1w else 0w) + H = 0w /\
     ~(w2w k + (i + L) <+ i + L) /\ w2w k + (i + L) <=+ M)
Proof
  rpt gen_tac >> `i + w2w k + L = w2w k + (i + L)` by simp [] >> pop_assum SUBST1_TAC >>
  SPEC_TAC (``i >> 31 + (if i + L <+ L then 1w else 0w) + H : word32``, ``G : word32``) >> gen_tac >>
  SPEC_TAC (``i + L : word32``, ``L2 : word32``) >> gen_tac >>
  rpt IF_CASES_TAC >> rpt (pop_assum mp_tac) >> BBLAST_TAC
QED

Theorem check_block:
  b < 16 /\ n < 256 /\ thumb_regs s ts /\ aligned 2 (ts.r 7w) /\ code_at ts.mem ts.pc (check_ops b imm n) /\ mem_ok p s ts ==>
  truns (check_ops b imm n) ts /\
  (trun (check_ops b imm n) ts).c = in_bounds p (ea s b imm) n /\ (trun (check_ops b imm n) ts).c_ok /\
  (trun (check_ops b imm n) ts).r 6w = ts.r 6w /\ (trun (check_ops b imm n) ts).r 7w = ts.r 7w /\
  (trun (check_ops b imm n) ts).h = ts.h /\ (trun (check_ops b imm n) ts).r12 = ts.r12 /\
  (trun (check_ops b imm n) ts).mem = ts.mem /\
  (trun (check_ops b imm n) ts).pc = ts.pc + n2w (2 * LENGTH (check_ops b imm n))
Proof
  strip_tac >>
  `mword ts.mem (ts.r 7w + n2w (8 * b)) = (31 >< 0) (s.regs b) /\ mword ts.mem (ts.r 7w + n2w (8 * b + 4)) = (63 >< 32) (s.regs b) /\
   aligned 2 (ts.r 7w + n2w (8 * b)) /\ aligned 2 (ts.r 7w + n2w (8 * b + 4))`
    by (rpt conj_tac >> TRY (full_simp_tac std_ss [thumb_regs_def] >> NO_TAC) >> metis_tac [reg_aligned]) >>
  `ts.h 2w = n2w p.mem_size /\ p.mem_size < 2 ** 32` by fs [mem_ok_def] >>
  `in_bounds p (ea s b imm) n <=>
   (63 >< 32) (s.regs b + sw2sw imm) = 0w : word32 /\
   ~((31 >< 0) (s.regs b + sw2sw imm) + n2w n <+ (31 >< 0) (s.regs b + sw2sw imm) : word32) /\
   (31 >< 0) (s.regs b + sw2sw imm) + n2w n <=+ (n2w p.mem_size : word32)`
    by (rewrite_tac [in_bounds_def, ea_def] >> irule bounds_words >> asm_rewrite_tac []) >>
  pop_assum SUBST1_TAC >>
  `(n2w n : word32) = w2w (n2w n : word8)` by (simp [wordsTheory.w2w_def, wordsTheory.w2n_n2w, wordsTheory.dimword_def]) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `code_at _ _ _` (strip_assume_tac o SIMP_RULE run_ss [check_ops_def, ld2_def, code_at_append, code_at_def,
    listTheory.LENGTH, addr_norm, wordsTheory.word_add_n2w]) >>
  rewrite_tac [check_ops_def, ld2_def, trun_append, truns_append] >>
  `truns [TLdr 0w 7w (n2w (2 * b)); TLdr 1w 7w (n2w (2 * b + 1))] ts /\
   (trun [TLdr 0w 7w (n2w (2 * b)); TLdr 1w 7w (n2w (2 * b + 1))] ts).r =
     (1w =+ (63 >< 32) (s.regs b)) ((0w =+ (31 >< 0) (s.regs b)) ts.r) /\
   (trun [TLdr 0w 7w (n2w (2 * b)); TLdr 1w 7w (n2w (2 * b + 1))] ts).pc = ts.pc + 4w /\
   (trun [TLdr 0w 7w (n2w (2 * b)); TLdr 1w 7w (n2w (2 * b + 1))] ts).mem = ts.mem /\
   (trun [TLdr 0w 7w (n2w (2 * b)); TLdr 1w 7w (n2w (2 * b + 1))] ts).h = ts.h /\
   (trun [TLdr 0w 7w (n2w (2 * b)); TLdr 1w 7w (n2w (2 * b + 1))] ts).r12 = ts.r12`
    by (run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws)) >>
  qabbrev_tac `t0 = trun [TLdr 0w 7w (n2w (2 * b)); TLdr 1w 7w (n2w (2 * b + 1))] ts` >>
  mp_tac (Q.INST [`ts` |-> `t0`, `d` |-> `2w`, `v` |-> `imm`] li_block) >> impl_tac >- asm_rewrite_tac [] >>
  strip_tac >> qabbrev_tac `t1 = trun (li_ops 2w imm) t0` >>
  `t1.pc = ts.pc + n2w (2 * LENGTH ([TLdr 0w 7w (n2w (2 * b)); TLdr 1w 7w (n2w (2 * b + 1))] ++ li_ops 2w imm))`
    by (asm_rewrite_tac [] >> simp_tac arith_ss [listTheory.LENGTH_APPEND, listTheory.LENGTH, GSYM wordsTheory.WORD_ADD_ASSOC,
          wordsTheory.word_add_n2w, arithmeticTheory.LEFT_ADD_DISTRIB]) >>
  qpat_x_assum `t1.pc = t0.pc + _` kall_tac >>
  asm_rewrite_tac [] >> run_tac >> full_simp_tac run_ss (wordsTheory.n2w_11 :: run_rws) >>
  simp (listTheory.LENGTH_APPEND :: awc_rws) >> rewrite_tac [sum_hi, sum_lo] >>
  conj_tac >- rewrite_tac [check_words] >>
  simp_tac arith_ss [arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB]
QED
