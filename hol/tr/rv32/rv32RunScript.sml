(* Backend RV32 (docs/design/translator-rv32.md): the whole function for a program, and what a call of it does.

   rv32_img is the function's code: the shared code first, which saves the caller's registers, loads the VM's from the control block,
   and jumps to the block of the pc; the code that leaves, which writes them back; then the jump table, and a block for every pc.

   rv32_run_correct: a call of it, with k in a0 and a control block at k that holds a machine state s (cb), returns to the caller
   with the control block holding the state the machine stops in, run as long as the fuel lasts. The world is unchanged, the
   caller's ra, s0 to s11, sp, gp and tp are as they were, and memory outside the control block, the register block, the instance's
   memory and the function's 64 bytes of stack is unchanged. It holds for any program prog_ok takes and any choice of resident
   pairs vp. *)
Theory rv32Run
Ancestors
  list rich_list machine theorems ntl rv32Spec rv32Ops rv32L3 rv32Data rv32Check rv32Ins rv32Block
Libs
  wordsLib blastLib

val _ = List.app (fn n => (Parse.temp_clear_overloads_on n; Parse.temp_overload_on (n, prim_mk_const {Thy = "rv32Spec", Name = n})))
  ["XORI", "XOR", "Store", "Shift", "SW", "SUB", "SRLI", "SRL", "SRAI", "SRA", "SLTU", "SLTIU", "SLTI", "SLT", "SLLI", "SLL", "SH",
   "SB", "REMU", "REM", "ORI", "OR", "MULHU", "MULHSU", "MULH", "MUL", "Load", "LW", "LHU", "LH", "LBU", "LB", "Jal", "DIVU",
   "Branch", "BNE", "BLTU", "BLT", "BGEU", "BGE", "BEQ", "ANDI", "AND", "ADDI", "ADD"];

Overload crun = ``RTC rv32_cstep``
Overload mfetch = ``machine$fetch``
Overload SP = ``2w : word5``
Overload RA = ``1w : word5``

(* ---- Words to and from memory, in a row ---- *)

(* The registers rs stored from b + q on, one word each. *)
Definition sts_def:
  sts b (q : num) rs = GENLIST (\j. Store SW b (EL j rs) (n2w (q + 4 * j))) (LENGTH rs)
End

(* And loaded. *)
Definition lds_def:
  lds b (q : num) rs = GENLIST (\j. Load LW (EL j rs) b (n2w (q + 4 * j))) (LENGTH rs)
End

Theorem sts_cons[local]:
  sts b q [] = [] /\ sts b q (r :: rs) = Store SW b r (n2w q) :: sts b (q + 4) rs
Proof
  rewrite_tac [sts_def, LENGTH, GENLIST_CONS] >> simp [combinTheory.o_DEF, GENLIST_FUN_EQ, arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB]
QED

Theorem lds_cons[local]:
  lds b q [] = [] /\ lds b q (r :: rs) = Load LW r b (n2w q) :: lds b (q + 4) rs
Proof
  rewrite_tac [lds_def, LENGTH, GENLIST_CONS] >> simp [combinTheory.o_DEF, GENLIST_FUN_EQ, arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB]
QED

Theorem imm12[local]:
  c < 2048 ==> sw2sw (n2w c : word12) = n2w c : word32
Proof
  strip_tac >>
  `(n2w c : word12 = i2w (&c)) /\ ((n2w c : word32) = i2w (&c))` by (rw [integer_wordTheory.i2w_def] >> simp []) >>
  asm_rewrite_tac [] >> irule integer_wordTheory.sw2sw_i2w >>
  simp [integer_wordTheory.INT_MAX_def, integer_wordTheory.INT_MIN_def, wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def] >>
  intLib.ARITH_TAC
QED

Theorem al4_add[local]:
  !a : word32. naturally_aligned a 4 /\ c MOD 4 = 0 ==> naturally_aligned (a + n2w c) 4
Proof
  rw [naturally_aligned_def] >> Cases_on `a` >> fs [wordsTheory.word_add_n2w] >>
  ONCE_REWRITE_TAC [SYM (EVAL ``4 * 1073741824n``)] >> simp_tac std_ss [arithmeticTheory.MOD_MULT_MOD] >>
  `0 < 4n` by simp [] >> metis_tac [arithmeticTheory.MOD_PLUS, arithmeticTheory.ADD_CLAUSES, arithmeticTheory.ZERO_MOD]
QED

Theorem rd_wr4[local]:
  !m a v. rd_mem (wr_mem m a 4 v) a 4 = v
Proof
  rpt gen_tac >> rewrite_tac [EVAL ``rd_mem m a 4``, EVAL ``wr_mem m a 4 v``] >>
  simp [combinTheory.APPLY_UPDATE_THM, GSYM wordsTheory.WORD_ADD_ASSOC] >> BBLAST_TAC
QED

Theorem rd_frame[local]:
  !n a m m'. (!k. k < n ==> m' (a + n2w k) = m (a + n2w k)) ==> rd_mem m' a n = rd_mem m a n
Proof
  Induct >> rpt strip_tac >> rewrite_tac [rd_mem_def] >>
  `m' a = m a` by (first_x_assum (qspec_then `0` mp_tac) >> simp []) >>
  `rd_mem m' (a + 1w) n = rd_mem m (a + 1w) n` by
     (first_x_assum irule >> rpt strip_tac >> first_x_assum (qspec_then `k + 1` mp_tac) >>
      simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC] >> simp [AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]) >>
  asm_rewrite_tac []
QED

Theorem add_assoc[local]:
  (a : word32) + n2w x + n2w y = a + n2w (x + y)
Proof
  simp [GSYM wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_ASSOC]
QED

Theorem ne_off[local]:
  c < 4294967296 /\ d < 4294967296 /\ c <> d ==> (a : word32) + n2w c <> a + n2w d
Proof
  simp [wordsTheory.WORD_EQ_ADD_LCANCEL]
QED

Theorem wr4_out[local]:
  (!j. j < 4 ==> x <> a + n2w j) ==> wr_mem m a 4 v x = m x
Proof
  strip_tac >> irule wr_mem_out >> rpt strip_tac >> res_tac >> fs []
QED

(* A row of loads: each register gets its word, and the rest are as they were. *)
Theorem lds_run:
  !rs q t C. ALL_DISTINCT rs /\ ~MEM b rs /\ ~MEM 0w rs /\ b IN C /\ naturally_aligned (rx t b) 4 /\ q MOD 4 = 0 /\
    q + 4 * LENGTH rs < 2048 /\ (!c. c < q + 4 * LENGTH rs ==> nov (rx t b) (n2w c)) ==>
    ?t'. lseq R C (lds b q rs) t = SOME t' /\ t'.mem = t.mem /\
         (!j. j < LENGTH rs ==> rx t' (EL j rs) = rd_mem t.mem (rx t b + n2w (q + 4 * j)) 4) /\
         (!r. ~MEM r rs ==> rx t' r = rx t r) /\ (!r. r IN C \/ MEM r rs ==> r IN FOLDL l3_upd C (lds b q rs))
Proof
  Induct >- (simp [lds_cons, lseq_def]) >>
  rpt gen_tac >> strip_tac >> fs [lds_cons, lseq_def] >>
  `nov (rx t b) (n2w q) /\ naturally_aligned (rx t b + n2w q) 4` by
     (conj_tac >- (first_x_assum irule >> simp []) >> irule al4_add >> simp []) >>
  `sw2sw (n2w q : word12) = n2w q : word32` by (irule imm12 >> simp []) >>
  qabbrev_tac `t1 = wx t h (rd_mem t.mem (rx t b + n2w q) 4)` >>
  `rv32_exec (Load LW h b (n2w q)) t = SOME t1` by
     (simp [rv32_exec_def, lop_bytes_def, lop_ext_def, LET_THM, Abbr `t1`] >> fs [Once wordsTheory.WORD_ADD_COMM]) >>
  simp [l3_ok_def, wr_out_def] >>
  `rx t1 b = rx t b /\ t1.mem = t.mem /\ rx t1 h = rd_mem t.mem (rx t b + n2w q) 4 /\ !r. r <> h ==> rx t1 r = rx t r` by
     (simp [Abbr `t1`, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM] >> rw [] >> fs []) >>
  first_x_assum (qspecl_then [`q + 4`, `t1`, `l3_upd C (Load LW h b (n2w q))`] mp_tac) >> impl_tac
  >- (asm_rewrite_tac [] >> simp [l3_upd_def, canon_out_def, wreg_def]) >>
  disch_then (qx_choose_then `t2` strip_assume_tac) >> qexists_tac `t2` >> asm_rewrite_tac [] >> rpt conj_tac
  >- (Cases >> rpt strip_tac
      >- (`rx t2 h = rx t1 h` by (first_x_assum irule >> fs []) >> fs [Once wordsTheory.WORD_ADD_COMM])
      >> fs [arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB] >>
      `4 * n + (q + 4) = 4 * n + 4 + q` by decide_tac >> fs [])
  >- (rpt strip_tac >> fs [])
  >> rpt strip_tac >> first_x_assum irule >> fs [l3_upd_def, canon_out_def, wreg_def]
QED

(* A row of stores: each word written, and nothing else. *)
Theorem sts_run:
  !rs q t C. b IN C /\ b <> 0w /\ naturally_aligned (rx t b) 4 /\ q MOD 4 = 0 /\ q + 4 * LENGTH rs < 2048 /\
    (!c. c < q + 4 * LENGTH rs ==> nov (rx t b) (n2w c)) /\ (!c. q <= c /\ c < q + 4 * LENGTH rs ==> ~R (rx t b + n2w c)) ==>
    ?t'. lseq R C (sts b q rs) t = SOME t' /\ t'.x = t.x /\
         (!j. j < LENGTH rs ==> rd_mem t'.mem (rx t b + n2w (q + 4 * j)) 4 = rx t (EL j rs)) /\
         (!x. (!c. q <= c /\ c < q + 4 * LENGTH rs ==> x <> rx t b + n2w c) ==> t'.mem x = t.mem x) /\
         (!r. r IN C /\ r <> 0w ==> r IN FOLDL l3_upd C (sts b q rs))
Proof
  Induct >- (simp [sts_cons, lseq_def]) >>
  rpt gen_tac >> strip_tac >> rewrite_tac [sts_cons, LENGTH, lseq_def] >>
  `nov (rx t b) (n2w q) /\ naturally_aligned (rx t b + n2w q) 4` by
     (conj_tac >- (qpat_x_assum `!c. c < _ ==> nov _ _` irule >> simp []) >> irule al4_add >> simp []) >>
  `sw2sw (n2w q : word12) = n2w q : word32` by (irule imm12 >> simp []) >>
  `!j. j < 4 ==> ~R (rx t b + n2w q + n2w j)` by
     (rpt gen_tac >> strip_tac >> rewrite_tac [add_assoc] >> qpat_x_assum `!c. q <= c /\ _ ==> ~R _` irule >> simp []) >>
  qabbrev_tac `t1 = t with <| mem := wr_mem t.mem (rx t b + n2w q) 4 (rx t h) ; pc := t.pc + 4w |>` >>
  `rv32_exec (Store SW b h (n2w q)) t = SOME t1` by
     (simp [rv32_exec_def, sop_bytes_def, LET_THM, Abbr `t1`] >> fs [Once wordsTheory.WORD_ADD_COMM]) >>
  simp [l3_ok_def, wr_out_def, sop_bytes_def] >>
  `rx t1 b = rx t b /\ t1.x = t.x` by simp [Abbr `t1`, rx_def] >>
  `!j. j < 4 ==> ~R (n2w j + n2w q + rx t b)` by
     (rpt gen_tac >> strip_tac >> rewrite_tac [wordsTheory.word_add_n2w] >> ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM] >>
      qpat_x_assum `!c. q <= c /\ _ ==> ~R _` irule >> simp []) >>
  first_x_assum (qspecl_then [`q + 4`, `t1`, `l3_upd C (Store SW b h (n2w q))`] mp_tac) >> impl_tac
  >- (asm_rewrite_tac [] >> fs [l3_upd_def, canon_out_def, wreg_def]) >>
  disch_then (qx_choose_then `t2` strip_assume_tac) >> qexists_tac `t2` >> asm_rewrite_tac [] >>
  `t1.mem = wr_mem t.mem (rx t b + n2w q) 4 (rx t h) /\ !r. rx t1 r = rx t r` by simp [Abbr `t1`, rx_def] >>
  `!x. (!k. k < 4 ==> x <> rx t b + n2w (q + k)) ==> t1.mem x = t.mem x` by
     (rpt strip_tac >> asm_rewrite_tac [] >> irule wr4_out >> rpt strip_tac >>
      qpat_x_assum `!k. _` (qspec_then `j` mp_tac) >> simp [add_assoc]) >>
  rpt conj_tac
  >- (Cases >> strip_tac
      >- (simp [] >> ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM] >>
          `rd_mem t2.mem (rx t b + n2w q) 4 = rd_mem t1.mem (rx t b + n2w q) 4` by
            (irule rd_frame >> rpt strip_tac >> qpat_x_assum `!x. (!c. q + 4 <= c /\ _ ==> _) ==> _` irule >>
             rpt strip_tac >> fs [add_assoc] >> fs [wordsTheory.WORD_EQ_ADD_RCANCEL] >>
             `k + q < 4294967296 /\ c < 4294967296` by simp [] >> fs [] >>
             qpat_x_assum `n2w _ + _ = _` mp_tac >> qpat_x_assum `!r. rx t1 r = _` (fn th => rewrite_tac [th]) >>
             simp [wordsTheory.WORD_EQ_ADD_RCANCEL]) >>
          asm_rewrite_tac [rd_wr4])
      >> fs [arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB] >>
      qpat_x_assum `!j. j < LENGTH rs ==> _` (qspec_then `n` mp_tac) >> simp [] >>
      `4 * n + (q + 4) = q + 4 + 4 * n` by decide_tac >> simp [Once wordsTheory.WORD_ADD_COMM])
  >- (rpt strip_tac >>
      `t2.mem x = t1.mem x` by
        (qpat_x_assum `!x. (!c. q + 4 <= c /\ _ ==> _) ==> _` irule >> rpt strip_tac >>
         qpat_x_assum `!c. q <= c /\ _ ==> x <> _` (qspec_then `c` mp_tac) >>
         qpat_x_assum `!r. rx t1 r = _` (fn th => rewrite_tac [th]) >> simp [Once wordsTheory.WORD_ADD_COMM]) >>
      `t1.mem x = t.mem x` by
        (qpat_x_assum `!x. (!k. k < 4 ==> _) ==> t1.mem x = _` irule >> rpt strip_tac >>
         qpat_x_assum `!c. q <= c /\ _ ==> x <> _` (qspec_then `q + k` mp_tac) >> simp [Once wordsTheory.WORD_ADD_COMM]) >>
      simp [])
  >> rpt strip_tac >> qpat_x_assum `!r. r IN l3_upd _ _ /\ _ ==> _` irule >> fs [l3_upd_def, canon_out_def, wreg_def]
QED

(* ---- The code ---- *)

(* ra and s0 to s11, saved in the function's frame. *)
Definition saved_def:
  saved = [1w; 8w; 9w; 18w; 19w; 20w; 21w; 22w; 23w; 24w; 25w; 26w; 27w : word5]
End

(* The resident pairs, as a row: pair j at 8j and 8j + 4 of the register block. *)
Definition prs_def:
  prs (vp : num -> word5 # word5) = GENLIST (\i. (if EVEN i then FST else SND) (vp (i DIV 2))) 16
End

(* 0: the frame and the caller's registers in it. 15: out, at 84, when the status is not Running. 18: the memory's base and size,
   the fuel's low word, the pairs, and the pc's words in t3, t4. 40: a pc outside the code goes to 48; else on to the table, at 101.
   48: the pc's own BadPc, which costs 1, or OutOfFuel at 59. 62: the code that leaves: the pc, the status, the halt value, the
   fuel's low word and the pairs back to the control block. 84: the caller's registers back, and return; sp is made canonical
   first, since the blocks do not keep track of it. *)
Definition enter_code_def:
  enter_code vp n =
    [OpImm ADDI SP SP (-64w); Shift SRAI SP SP 0w] ++ sts SP 0 saved ++
    [Load LW S1 A0 16w] ++ skip_jal BEQ S1 0w (jrel 17 84) ++
    [Load LW A1 A0 40w; Load LW A3 A0 48w; Load LW A2 A0 8w; Load LW S1 A0 32w] ++ lds S1 0 (prs vp) ++
    [Load LW T3 A0 0w; Load LW T4 A0 4w] ++
    skip_jal BEQ T4 0w (jrel 41 48) ++ li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1] ++
    skip_jal BNE S1 0w (jrel 46 48) ++ [Jal 0w (jrel 47 101)]
End

Definition bad_code_def:
  bad_code =
    charge_code 1 (jrel 52 59) ++ [OpImm ADDI S1 0w 2w; Load LW S2 A0 0w; Jal 0w (jrel 58 62)] ++
    [OpImm ADDI S1 0w 7w; Load LW S2 A0 0w; Jal 0w (jrel 61 62)]
End

Definition leave_code_def:
  leave_code vp =
    [Store SW A0 S2 0w; Store SW A0 S1 16w; Store SW A0 T3 24w; Store SW A0 T4 28w; Store SW A0 A2 8w;
     Load LW S1 A0 32w] ++ sts S1 0 (prs vp)
End

Definition ret_code_def:
  ret_code = [Shift SRAI SP SP 0w] ++ lds SP 0 saved ++ [OpImm ADDI SP SP 64w; Shift SRAI SP SP 0w; Jalr 0w RA 0w]
End

Definition shared_def:
  shared vp n = enter_code vp n ++ bad_code ++ leave_code vp ++ ret_code
End

Theorem shared_lens[local]:
  LENGTH (enter_code vp n) = 48 /\ LENGTH bad_code = 14 /\ LENGTH (leave_code vp) = 22 /\ LENGTH ret_code = 17 /\
  LENGTH (shared vp n) = 101
Proof
  simp [shared_def, enter_code_def, bad_code_def, leave_code_def, ret_code_def, sts_def, lds_def, saved_def, prs_def,
        skip_jal_def, li32_code_def, charge_code_def]
QED

(* Block i's length, which does not depend on where it is or where it jumps. *)
Definition blen_def:
  blen vp p i = LENGTH (block_code vp (K 0) 0 0 p i 0)
End

(* Where the block for pc i starts: after the shared code and the table. *)
Definition rloc_def:
  rloc vp p i = 115 + p.code_len + SUM (GENLIST (blen vp p) i)
End

Definition rv32_img_def:
  rv32_img vp p =
    shared vp p.code_len ++ jump_code p.code_len (rloc vp p) 101 62 ++
    FLAT (GENLIST (\i. block_code vp (rloc vp p) 101 62 p i (rloc vp p i)) p.code_len)
End

(* ---- The control block ---- *)

(* A 64-bit slot, as two words. *)
Definition dw_def:
  dw M a (v : word64) <=> rd_mem M a 4 = (31 >< 0) v /\ rd_mem M (a + 4w) 4 = (63 >< 32) v
End

(* The machine state s at k, as vm.pnk lays it out, with the register block at r and the instance's memory at m. *)
Definition cb_def:
  cb p (s : state) M k (r : word32) (m : word32) <=>
    dw M k (n2w s.pc) /\ dw M (k + 8w) (n2w s.fuel) /\ dw M (k + 16w) (n2w (st_num s.stat)) /\
    (!v. s.stat = Halted v ==> dw M (k + 24w) v) /\
    dw M (k + 32w) (w2w r) /\ dw M (k + 40w) (w2w m) /\ dw M (k + 48w) (n2w p.mem_size) /\
    (!j. j < 16 ==> dw M (r + n2w (8 * j)) (s.regs j)) /\
    (!j. j < p.mem_size ==> M (m + n2w j) = s.mem j) /\ s.pc < 2 ** 64 /\ s.fuel < 2 ** 64
End

Definition apart_def:
  apart a n b m <=> !x. ~(in_rng a n x /\ in_rng b m x)
End

(* Where things are: k, the register block r, the memory m, the frame below sp and the code at base; aligned, on one side of 2^31,
   and apart. *)
Definition lay_ok_def:
  lay_ok p base len k r m sp <=>
    naturally_aligned k 4 /\ naturally_aligned r 4 /\ naturally_aligned sp 4 /\
    (!c. c <= 56 ==> nov k (n2w c)) /\ (!c. c < 128 ==> nov r (n2w c)) /\ (!c. c <= 64 ==> nov (sp - 64w) (n2w c)) /\
    w2n m + p.mem_size <= 2 ** 32 /\ (2 ** 31 <= w2n m \/ w2n m + p.mem_size <= 2 ** 31) /\ p.mem_size < 2 ** 31 /\
    apart k 56 r 128 /\ apart k 56 m p.mem_size /\ apart k 56 (sp - 64w) 64 /\ apart k 56 base (4 * len) /\
    apart r 128 m p.mem_size /\ apart r 128 (sp - 64w) 64 /\ apart r 128 base (4 * len) /\
    apart m p.mem_size (sp - 64w) 64 /\ apart m p.mem_size base (4 * len) /\ apart (sp - 64w) 64 base (4 * len)
End

(* What the function writes. *)
Definition own_def:
  own p k r m sp x <=> in_rng k 56 x \/ in_rng r 128 x \/ in_rng m p.mem_size x \/ in_rng (sp - 64w) 64 x
End

(* ---- The image ---- *)

Theorem branch_len[local]:
  LENGTH (branch_code hl d1 d2) = 4
Proof
  PairCases_on `hl` >> simp [branch_code_def, skip_jal_def]
QED

Theorem exit_len[local]:
  LENGTH (exit_code vp loc J L h x) = LENGTH (exit_code vp (K 0) 0 0 0 x)
Proof
  Cases_on `x` >> simp [exit_code_def, jr_code_def, halt_code_def, stop_code_def, branch_len, skip_jal_def]
QED

Theorem block_len[local]:
  LENGTH (block_code vp loc J L p i h) = blen vp p i
Proof
  simp [blen_def, block_code_def, body_def, charge_code_def, skip_jal_def, stop_code_def, stop_pre_def, li32_code_def] >>
  Cases_on `mfetch p i` >> simp [LET_THM] >> once_rewrite_tac [exit_len] >> simp [ins_len]
QED

Theorem sub_flat[local]:
  !f n i. i < n ==> sub_at (FLAT (GENLIST f n)) (SUM (GENLIST (\j. LENGTH (f j)) i)) (f i)
Proof
  gen_tac >> Induct >> simp [GENLIST, FLAT_SNOC, SUM_SNOC] >> rpt strip_tac >> Cases_on `i = n`
  >- (simp [sub_at_def] >> qexistsl_tac [`FLAT (GENLIST f n)`, `[]`] >> simp [LENGTH_FLAT, MAP_GENLIST, combinTheory.o_DEF])
  >> `i < n` by simp [] >> first_x_assum drule >> rewrite_tac [sub_at_def] >> strip_tac >>
  qexistsl_tac [`u`, `v ++ f n`] >> asm_rewrite_tac [SNOC_APPEND, APPEND_ASSOC]
QED

Theorem sub_pre[local]:
  !pre img h xs. sub_at img h xs ==> sub_at (pre ++ img) (LENGTH pre + h) xs
Proof
  rw [sub_at_def] >> qexistsl_tac [`pre ++ u`, `v`] >> simp []
QED

Theorem img_parts[local]:
  rv32_img vp p = enter_code vp p.code_len ++ bad_code ++ leave_code vp ++ ret_code ++ jump_code p.code_len (rloc vp p) 101 62 ++
                  FLAT (GENLIST (\i. block_code vp (rloc vp p) 101 62 p i (rloc vp p i)) p.code_len)
Proof
  simp [rv32_img_def, shared_def]
QED

Theorem jump_len[local]:
  LENGTH (jump_code n loc J L) = 14 + n
Proof
  simp [jump_code_def, skip_jal_def, li32_code_def]
QED

Theorem img_len:
  LENGTH (rv32_img vp p) = rloc vp p p.code_len
Proof
  simp [rv32_img_def, shared_lens, jump_len, rloc_def, LENGTH_FLAT, MAP_GENLIST, combinTheory.o_DEF, block_len] >>
  simp [GSYM blen_def] >> `(\i. blen vp p i) = blen vp p` by simp [FUN_EQ_THM] >> simp []
QED

Theorem img_subs:
  sub_at (rv32_img vp p) 0 (enter_code vp p.code_len) /\ sub_at (rv32_img vp p) 48 bad_code /\
  sub_at (rv32_img vp p) 62 (leave_code vp) /\ sub_at (rv32_img vp p) 84 ret_code /\
  laid vp p (rv32_img vp p) (rloc vp p) 101 62
Proof
  rewrite_tac [img_parts, laid_def] >> rpt conj_tac
  >- (rewrite_tac [sub_at_def] >>
      qexistsl_tac [`[]`, `bad_code ++ leave_code vp ++ ret_code ++ jump_code p.code_len (rloc vp p) 101 62 ++
                     FLAT (GENLIST (\i. block_code vp (rloc vp p) 101 62 p i (rloc vp p i)) p.code_len)`] >> simp [])
  >- (rewrite_tac [sub_at_def] >>
      qexistsl_tac [`enter_code vp p.code_len`, `leave_code vp ++ ret_code ++ jump_code p.code_len (rloc vp p) 101 62 ++
                     FLAT (GENLIST (\i. block_code vp (rloc vp p) 101 62 p i (rloc vp p i)) p.code_len)`] >> simp [shared_lens])
  >- (rewrite_tac [sub_at_def] >>
      qexistsl_tac [`enter_code vp p.code_len ++ bad_code`, `ret_code ++ jump_code p.code_len (rloc vp p) 101 62 ++
                     FLAT (GENLIST (\i. block_code vp (rloc vp p) 101 62 p i (rloc vp p i)) p.code_len)`] >> simp [shared_lens])
  >- (rewrite_tac [sub_at_def] >>
      qexistsl_tac [`enter_code vp p.code_len ++ bad_code ++ leave_code vp`, `jump_code p.code_len (rloc vp p) 101 62 ++
                     FLAT (GENLIST (\i. block_code vp (rloc vp p) 101 62 p i (rloc vp p i)) p.code_len)`] >> simp [shared_lens])
  >- (rpt strip_tac >>
      qspecl_then [`\i. block_code vp (rloc vp p) 101 62 p i (rloc vp p i)`, `p.code_len`, `i`] mp_tac sub_flat >>
      simp [] >> strip_tac >>
      qspecl_then [`enter_code vp p.code_len ++ bad_code ++ leave_code vp ++ ret_code ++ jump_code p.code_len (rloc vp p) 101 62`]
        (drule_then mp_tac) sub_pre >>
      `(\j. LENGTH (block_code vp (rloc vp p) 101 62 p j (rloc vp p j))) = blen vp p` by simp [FUN_EQ_THM, block_len] >>
      simp [shared_lens, jump_len, rloc_def])
  >- (rewrite_tac [sub_at_def] >>
      qexistsl_tac [`enter_code vp p.code_len ++ bad_code ++ leave_code vp ++ ret_code`,
                    `FLAT (GENLIST (\i. block_code vp (rloc vp p) 101 62 p i (rloc vp p i)) p.code_len)`] >> simp [shared_lens])
  >> simp [shared_lens]
QED

(* ---- Words in memory ---- *)

Theorem in_off[local]:
  c < n /\ n <= 2 ** 32 ==> in_rng a n (a + n2w c)
Proof
  rw [in_rng_def] >> `c < 4294967296` by simp [] >> simp []
QED

Theorem apart_in[local]:
  apart a n b m /\ in_rng a n x ==> ~in_rng b m x
Proof
  rw [apart_def] >> metis_tac []
QED

Theorem apart_sym[local]:
  apart a n b m ==> apart b m a n
Proof
  rw [apart_def] >> metis_tac []
QED

(* A word in a region the memory keeps. *)
Theorem rd_keep[local]:
  (!x. in_rng a n x ==> M' x = M x) /\ c + 4 <= n /\ n <= 2 ** 32 ==> rd_mem M' (a + n2w c) 4 = rd_mem M (a + n2w c) 4
Proof
  strip_tac >> irule rd_frame >> rpt strip_tac >> first_x_assum irule >> rewrite_tac [add_assoc] >> irule in_off >> simp []
QED

Theorem lo_n2w[local]:
  (31 >< 0) (n2w x : word64) = (n2w x : word32)
Proof
  simp [wordsTheory.word_extract_n2w, bitTheory.BITS_THM] >> simp [GSYM wordsTheory.n2w_mod]
QED

Theorem hi_n2w[local]:
  x < 2 ** 64 ==> (63 >< 32) (n2w x : word64) = (n2w (x DIV 2 ** 32) : word32)
Proof
  simp [wordsTheory.word_extract_n2w, bitTheory.BITS_THM] >> strip_tac >>
  `x DIV 4294967296 < 4294967296` by simp [arithmeticTheory.DIV_LT_X] >> simp []
QED

Theorem pair_w2n[local]:
  w2n ((31 >< 0) (v : word64) : word32) + 2 ** 32 * w2n ((63 >< 32) v : word32) = w2n v
Proof
  Cases_on `v` >> rename1 `n2w x` >> `x < 2 ** 64` by fs [] >> drule hi_n2w >> simp [lo_n2w] >>
  strip_tac >> `x DIV 4294967296 < 4294967296` by fs [arithmeticTheory.DIV_LT_X] >> simp [] >>
  qspec_then `4294967296` mp_tac arithmeticTheory.DIVISION >> simp [] >> disch_then (qspec_then `x` mp_tac) >> simp []
QED

Theorem w2w_lo[local]:
  (31 >< 0) (w2w (r : word32) : word64) = r /\ (63 >< 32) (w2w (r : word32) : word64) = (0w : word32)
Proof
  BBLAST_TAC
QED

Theorem n2w_lo_hi[local]:
  x < 2 ** 32 ==> (31 >< 0) (n2w x : word64) = (n2w x : word32) /\ (63 >< 32) (n2w x : word64) = (0w : word32)
Proof
  strip_tac >> `x < 2 ** 64` by fs [] >> `x DIV 2 ** 32 = 0` by (irule arithmeticTheory.LESS_DIV_EQ_ZERO >> simp []) >>
  simp [lo_n2w] >> drule hi_n2w >> simp []
QED

(* ---- Into the function ---- *)

Theorem al_bits4[local]:
  !a : word32. naturally_aligned a 4 <=> (1 >< 0) a = (0w : word2)
Proof
  Cases >> simp [naturally_aligned_def, wordsTheory.word_extract_n2w, bitTheory.BITS_THM, wordsTheory.n2w_11]
QED

Theorem imms[local]:
  (!x : word32. x + sw2sw (-64w : word12) = x - 64w) /\ (!x : word32. x + sw2sw (64w : word12) = x + 64w) /\
  (!x : word32. x >> w2n (0w : word5) = x) /\ (!x : word32. x + sw2sw (0w : word12) = x) /\
  (!x : word32. naturally_aligned x 4 ==> naturally_aligned (x - 64w) 4)
Proof
  rewrite_tac [al_bits4] >> rpt conj_tac >> BBLAST_TAC
QED

val lrw = [lseq_def, l3_ok_def, wr_out_def, rv32_exec_def, iop_eval_def, shop_eval_def, lop_bytes_def, lop_ext_def, sop_bytes_def,
           l3_upd_def, canon_out_def, wreg_def, LET_THM, imms] @
          map (fn n => EVAL (mk_comb (``sw2sw : word12 -> word32``, wordsSyntax.mk_n2w (numSyntax.term_of_int n, ``:12``))))
            [0, 2, 4, 7, 8, 12, 16, 24, 28, 32, 40, 48];

(* 0: the frame, sp made canonical, and the caller's registers in it. *)
Theorem frame_correct[local]:
  img_ok R t.mem base img /\ sub_at img 0 ([OpImm ADDI SP SP (-64w); Shift SRAI SP SP 0w] ++ sts SP 0 saved) /\
  t.pc = at base 0 /\ naturally_aligned (rx t SP) 4 /\ (!c. c <= 64 ==> nov (rx t SP - 64w) (n2w c)) /\
  (!x. in_rng (rx t SP - 64w) 64 x ==> ~R x) ==>
  ?C1 t1. crun (C, t) (C1, t1) /\ t1.pc = at base 15 /\ rx t1 SP = rx t SP - 64w /\ (!r. r <> SP ==> rx t1 r = rx t r) /\
    (!j. j < 13 ==> rd_mem t1.mem (rx t SP - 64w + n2w (4 * j)) 4 = rx t (EL j saved)) /\
    (!x. ~in_rng (rx t SP - 64w) 64 x ==> t1.mem x = t.mem x) /\ SP IN C1 /\ (!r. r IN C /\ r <> 0w ==> r IN C1) /\
    img_ok R t1.mem base img
Proof
  strip_tac >>
  qabbrev_tac `t2 = wx (wx t SP (rx t SP - 64w)) SP (rx t SP - 64w)` >>
  `rx t2 SP = rx t SP - 64w /\ (!r. r <> SP ==> rx t2 r = rx t r) /\ t2.mem = t.mem` by
     (simp [Abbr `t2`, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM] >> rw [] >> fs []) >>
  `lseq R C [OpImm ADDI SP SP (-64w); Shift SRAI SP SP 0w] t = SOME t2` by
     (simp lrw >> simp [Abbr `t2`, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM]) >>
  qabbrev_tac `C2 = FOLDL l3_upd C [OpImm ADDI SP SP (-64w); Shift SRAI SP SP 0w]` >>
  `SP IN C2 /\ !r. r IN C /\ r <> SP ==> r IN C2` by simp ([Abbr `C2`] @ lrw) >>
  mp_tac (Q.SPECL [`saved`, `0`, `t2`, `C2`] (Q.INST [`b` |-> `SP`] sts_run)) >> impl_tac
  >- (asm_rewrite_tac [] >> simp [saved_def, imms] >> rpt strip_tac >>
      `n2w c + rx t SP + 0xFFFFFFC0w = rx t SP - 64w + n2w c` by simp [] >> pop_assum SUBST_ALL_TAC >>
      qpat_x_assum `!x. in_rng _ _ _ ==> _` (qspec_then `rx t SP - 64w + n2w c` mp_tac) >> impl_tac
      >- (irule in_off >> simp []) >> simp []) >>
  strip_tac >>
  mp_tac (Q.INST [`is` |-> `[OpImm ADDI SP SP (-64w); Shift SRAI SP SP 0w] ++ sts SP 0 saved`, `h` |-> `0`, `t1` |-> `t'`]
            lseq_at) >> impl_tac
  >- (rpt conj_tac >> TRY (asm_rewrite_tac [] >> NO_TAC)
      >- simp [EVERY_APPEND, sts_def, saved_def, flows_def, plain_def]
      >> qunabbrev_tac `C2` >> asm_rewrite_tac [lseq_append] >> simp []) >>
  strip_tac >> qexistsl_tac [`FOLDL l3_upd C ([OpImm ADDI SP SP (-64w); Shift SRAI SP SP 0w] ++ sts SP 0 saved)`, `t'`] >>
  `EVERY (\r. r <> SP) saved /\ LENGTH saved = 13` by simp [saved_def] >>
  `!j. j < 13 ==> EL j saved <> SP` by (rpt strip_tac >> fs [EVERY_EL] >> res_tac) >>
  rpt conj_tac >> TRY (simp [sts_def] >> NO_TAC)
  >- fs [rx_def]
  >- fs [rx_def]
  >- (rpt strip_tac >> qpat_x_assum `!j. j < LENGTH saved ==> _` (qspec_then `j` mp_tac) >> fs [rx_def, saved_def])
  >- (rpt strip_tac >>
      `t'.mem x = t2.mem x` by
        (qpat_x_assum `!x. (!c. 0 <= c /\ _ ==> _) ==> _` irule >> rpt strip_tac >>
         `in_rng (rx t SP - 64w) 64 (rx t SP - 64w + n2w c)` by (irule in_off >> fs []) >> gvs []) >>
      simp [])
  >- fs [FOLDL_APPEND]
  >> fs [FOLDL_APPEND] >> rpt strip_tac >> qpat_x_assum `!r. r IN C2 /\ _ ==> _` irule >> simp [] >>
  Cases_on `r = SP` >> simp []
QED

(* 15: the status. Running goes on at 18, anything else to 84. *)
Theorem status_correct[local]:
  img_ok R t.mem base img /\ sub_at img 15 ([Load LW S1 A0 16w] ++ skip_jal BEQ S1 0w (jrel 17 84)) /\ 84 < LENGTH img /\
  t.pc = at base 15 /\ A0 IN C /\ naturally_aligned (rx t A0) 4 /\ nov (rx t A0) 16w ==>
  ?C1 t1. crun (C, t) (C1, t1) /\ t1.mem = t.mem /\ (!r. r <> S1 ==> rx t1 r = rx t r) /\ (!r. r IN C /\ r <> 0w ==> r IN C1) /\
    t1.pc = if rd_mem t.mem (rx t A0 + 16w) 4 = 0w then at base 18 else at base 84
Proof
  strip_tac >> drule sub_split >> strip_tac >>
  qabbrev_tac `t2 = wx t S1 (rd_mem t.mem (rx t A0 + 16w) 4)` >>
  `naturally_aligned (rx t A0 + 16w) 4` by (`(16w : word32) = n2w 16` by simp [] >> pop_assum SUBST1_TAC >> irule al4_add >> simp []) >>
  `lseq R C [Load LW S1 A0 16w] t = SOME t2` by (simp lrw >> fs [Abbr `t2`] >> EVAL_TAC) >>
  mp_tac (Q.INST [`is` |-> `[Load LW S1 A0 16w]`, `h` |-> `15`, `t1` |-> `t2`] lseq_at) >> impl_tac
  >- simp [flows_def, plain_def] >> strip_tac >>
  mp_tac (Q.INST [`h` |-> `16`, `t` |-> `t2`, `k` |-> `84`, `C` |-> `FOLDL l3_upd C [Load LW S1 A0 16w]`, `f` |-> `BEQ`,
                  `a` |-> `S1`, `b` |-> `0w`] skip_at) >> impl_tac >- fs [] >> strip_tac >>
  qexistsl_tac [`FOLDL l3_upd C [Load LW S1 A0 16w] DELETE 0w`, `t2 with pc := if bop_eval BEQ (rx t2 S1) (rx t2 0w) then at base (16 + 2) else at base 84`] >>
  rpt conj_tac
  >- (irule relationTheory.RTC_RTC >> qexists_tac `(FOLDL l3_upd C [Load LW S1 A0 16w], t2)` >> asm_rewrite_tac [])
  >- simp [Abbr `t2`, wx_def]
  >- simp [Abbr `t2`, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM]
  >- simp lrw
  >> simp [Abbr `t2`, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM, bop_eval_def]
QED

Theorem prs_el[local]:
  j < 8 ==> EL (2 * j) (prs vp) = FST (vp j) /\ EL (2 * j + 1) (prs vp) = SND (vp j)
Proof
  strip_tac >> `2 * j < 16 /\ 2 * j + 1 < 16` by simp [] >>
  `(2 * j) DIV 2 = j /\ (2 * j + 1) DIV 2 = j /\ EVEN (2 * j) /\ ~EVEN (2 * j + 1)` by
    (rpt conj_tac >> TRY (simp [arithmeticTheory.EVEN_ADD, arithmeticTheory.EVEN_DOUBLE] >> NO_TAC) >>
     irule arithmeticTheory.DIV_UNIQUE >> simp []) >>
  rewrite_tac [prs_def] >> asm_simp_tac std_ss [EL_GENLIST]
QED

Theorem prs_list[local]:
  prs vp = [FST (vp 0); SND (vp 0); FST (vp 1); SND (vp 1); FST (vp 2); SND (vp 2); FST (vp 3); SND (vp 3);
            FST (vp 4); SND (vp 4); FST (vp 5); SND (vp 5); FST (vp 6); SND (vp 6); FST (vp 7); SND (vp 7)]
Proof
  simp [prs_def] >> EVAL_TAC
QED

Theorem vp_ok_parts[local]:
  vp_ok vp ==>
  !j. j < 8 ==> FST (vp j) <> 0w /\ SND (vp j) <> 0w /\ FST (vp j) <> SND (vp j) /\ ~scratch (FST (vp j)) /\ ~scratch (SND (vp j)) /\
     ~fixed (FST (vp j)) /\ ~fixed (SND (vp j)) /\
     !j'. j' < 8 /\ j' <> j ==> FST (vp j) <> FST (vp j') /\ FST (vp j) <> SND (vp j') /\ SND (vp j) <> FST (vp j') /\ SND (vp j) <> SND (vp j')
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  qpat_x_assum `vp_ok vp` (mp_tac o Q.SPEC `j` o REWRITE_RULE [vp_ok_def]) >> asm_rewrite_tac [] >> strip_tac >>
  Cases_on `vp j` >> fs [pr_ok_def, scratch_def] >> rpt strip_tac >>
  first_x_assum (qspec_then `j'` mp_tac) >> Cases_on `vp j'` >> simp [dis_def]
QED

Theorem prs_ok[local]:
  vp_ok vp ==> LENGTH (prs vp) = 16 /\ ALL_DISTINCT (prs vp) /\ (!r. MEM r (prs vp) ==> ~fixed r /\ ~scratch r /\ r <> 0w)
Proof
  strip_tac >> drule vp_ok_parts >> rewrite_tac [prs_list] >>
  CONV_TAC (LAND_CONV (numLib.BOUNDED_FORALL_CONV (SIMP_CONV (srw_ss()) []))) >> strip_tac >>
  simp [] >> rpt gen_tac >> strip_tac >> gvs []
QED

(* The VM's state, from the control block, the pairs and the registers loaded: vrel, with what is in place kept. *)
Theorem vrel_init[local]:
  cb p s t.mem k r m /\ lay_ok p base len k r m sp /\ vp_ok vp /\ A0 IN C /\ rx t A0 = k /\ rx t A1 = m /\
  rx t A3 = n2w p.mem_size /\ rx t A2 = (31 >< 0) (n2w s.fuel : word64) /\ (!j. j < 8 ==> holds t (vp j) (s.regs j)) /\
  (!x. R x ==> ~in_rng k 56 x /\ ~in_rng r 128 x /\ ~in_rng m p.mem_size x) ==>
  vrel vp ((\x. rx t x), (\c. rd_mem t.mem (k + n2w c) 4)) R p s (C, t)
Proof
  strip_tac >> qpat_x_assum `cb _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [cb_def, dw_def]) >>
  qpat_x_assum `lay_ok _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [lay_ok_def]) >>
  `blk t = r` by (asm_rewrite_tac [blk_def] >> rewrite_tac [w2w_lo]) >>
  `rd_mem t.mem (k + 12w) 4 = (63 >< 32) (n2w s.fuel : word64)` by
    (`k + 12w = k + 8w + 4w` by simp [GSYM wordsTheory.WORD_ADD_ASSOC] >> asm_rewrite_tac []) >>
  rewrite_tac [vrel_def] >> asm_rewrite_tac [] >> rpt conj_tac >>
  FIRST [simp [] >> NO_TAC,
         simp [blk_ok_def] >> qpat_x_assum `!c. c <= 56 ==> nov k _` (qspec_then `32` mp_tac) >> simp [] >> NO_TAC,
         rpt gen_tac >> strip_tac >> qpat_x_assum `!j. j < 16 ==> _ /\ _` (qspec_then `j` mp_tac) >> simp [add_assoc] >> NO_TAC,
         simp [rv32_mem_def] >> fs [] >> NO_TAC,
         simp [pair_w2n] >> fs [] >> NO_TAC,
         rpt strip_tac >> metis_tac [apart_in, apart_sym]]
QED

Theorem al_k[local]:
  naturally_aligned (k : word32) 4 ==> !c. c MOD 4 = 0 ==> naturally_aligned (k + n2w c) 4
Proof
  metis_tac [al4_add]
QED

Theorem lw_cons[local]:
  d <> 0w /\ b IN C /\ nov (rx t b) (n2w q) /\ naturally_aligned (rx t b + n2w q) 4 /\ q < 2048 ==>
  lseq R C (Load LW d b (n2w q) :: is) t = lseq R (d INSERT C) is (wx t d (rd_mem t.mem (rx t b + n2w q) 4))
Proof
  strip_tac >> `sw2sw (n2w q : word12) = n2w q : word32` by (irule imm12 >> simp []) >>
  `naturally_aligned (n2w q + rx t b) 4` by fs [Once wordsTheory.WORD_ADD_COMM] >>
  simp [lseq_def, l3_ok_def, wr_out_def, rv32_exec_def, lop_bytes_def, lop_ext_def, LET_THM, l3_upd_def, canon_out_def, wreg_def]
QED

Theorem rx_wx_other[local]:
  x <> y ==> rx (wx t x v) y = rx t y /\ (wx t x v).mem = t.mem
Proof
  rw [wx_def, rx_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem rx_wx_same[local]:
  x <> 0w ==> rx (wx t x v) x = v
Proof
  rw [wx_def, rx_def, combinTheory.APPLY_UPDATE_THM]
QED

Theorem wx_mem[local]:
  (wx t x v).mem = t.mem
Proof
  simp [wx_def]
QED

(* 18: the memory's base and size, the fuel's low word, the pairs, and the pc's words in t3, t4; vrel holds from here. *)
Theorem loads_correct[local]:
  img_ok R t.mem base img /\
  sub_at img 18 ([Load LW A1 A0 40w; Load LW A3 A0 48w; Load LW A2 A0 8w; Load LW S1 A0 32w] ++ lds S1 0 (prs vp) ++
                 [Load LW T3 A0 0w; Load LW T4 A0 4w]) /\
  t.pc = at base 18 /\ vp_ok vp /\ A0 IN C /\ cb p s t.mem (rx t A0) r m /\ lay_ok p base len (rx t A0) r m sp /\
  (!x. R x ==> ~in_rng (rx t A0) 56 x /\ ~in_rng r 128 x /\ ~in_rng m p.mem_size x) ==>
  ?C1 t1. crun (C, t) (C1, t1) /\ t1.pc = at base 40 /\ t1.mem = t.mem /\ rx t1 A0 = rx t A0 /\
    vrel vp ((\x. rx t1 x), (\c. rd_mem t1.mem (rx t A0 + n2w c) 4)) R p s (C1, t1) /\
    rx t1 T3 = (31 >< 0) (n2w s.pc : word64) /\ rx t1 T4 = (63 >< 32) (n2w s.pc : word64) /\ rx t1 A1 = m /\
    (!x. x <> A1 /\ x <> A2 /\ x <> A3 /\ x <> S1 /\ x <> T3 /\ x <> T4 /\ ~MEM x (prs vp) ==> rx t1 x = rx t x) /\
    (!x. x IN C ==> x IN C1)
Proof
  strip_tac >> qabbrev_tac `k = rx t A0` >>
  `naturally_aligned k 4 /\ (!c. c <= 56 ==> nov k (n2w c)) /\ naturally_aligned r 4 /\ (!c. c < 128 ==> nov r (n2w c))` by
    fs [lay_ok_def] >>
  `!c. c MOD 4 = 0 ==> naturally_aligned (k + n2w c) 4` by metis_tac [al_k] >>
  `LENGTH (prs vp) = 16 /\ ALL_DISTINCT (prs vp) /\ !x. MEM x (prs vp) ==> ~fixed x /\ ~scratch x /\ x <> 0w` by
    metis_tac [prs_ok] >>
  qabbrev_tac `t4 = wx (wx (wx (wx t A1 (rd_mem t.mem (k + 40w) 4)) A3 (rd_mem t.mem (k + 48w) 4)) A2 (rd_mem t.mem (k + 8w) 4))
                       S1 (rd_mem t.mem (k + 32w) 4)` >>
  `t4.mem = t.mem /\ rx t4 A1 = rd_mem t.mem (k + 40w) 4 /\ rx t4 A3 = rd_mem t.mem (k + 48w) 4 /\
   rx t4 A2 = rd_mem t.mem (k + 8w) 4 /\ rx t4 S1 = rd_mem t.mem (k + 32w) 4 /\ rx t4 A0 = k /\
   !x. x <> A1 /\ x <> A3 /\ x <> A2 /\ x <> S1 ==> rx t4 x = rx t x` by
    (simp [Abbr `t4`, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM, Abbr `k`] >> rw [] >> fs [rx_def]) >>
  `rd_mem t.mem (k + 32w) 4 = r /\ rd_mem t.mem (k + 40w) 4 = m /\
   rd_mem t.mem (k + 48w) 4 = n2w p.mem_size /\ rd_mem t.mem (k + 8w) 4 = (31 >< 0) (n2w s.fuel : word64)` by
    (fs [cb_def, dw_def, w2w_lo, lo_n2w]) >>
  qabbrev_tac `C4 = FOLDL l3_upd C [Load LW A1 A0 40w; Load LW A3 A0 48w; Load LW A2 A0 8w; Load LW S1 A0 32w]` >>
  `lseq R C [Load LW A1 A0 40w; Load LW A3 A0 48w; Load LW A2 A0 8w; Load LW S1 A0 32w] t = SOME t4` by
    (`!c. c <= 56 /\ c MOD 4 = 0 ==> nov (rx t A0) (n2w c) /\ naturally_aligned (rx t A0 + n2w c) 4` by fs [Abbr `k`] >>
     simp [lw_cons, rx_wx_other, lseq_def, Abbr `t4`] >> asm_simp_tac std_ss [wx_mem]) >>
  `S1 IN C4 /\ A0 IN C4 /\ !x. x IN C ==> x IN C4` by simp ([Abbr `C4`] @ lrw) >>
  mp_tac (Q.SPECL [`prs vp`, `0`, `t4`, `C4`] (Q.INST [`b` |-> `S1`] lds_run)) >> impl_tac
  >- (asm_rewrite_tac [] >> fs [scratch_def] >> metis_tac []) >>
  disch_then (qx_choose_then `t5` strip_assume_tac) >>
  qabbrev_tac `t6 = wx (wx t5 T3 (rd_mem t.mem (k + 0w) 4)) T4 (rd_mem t.mem (k + 4w) 4)` >>
  `rx t5 A0 = k` by (qpat_x_assum `!r. ~MEM r (prs vp) ==> _` (qspec_then `A0` mp_tac) >> impl_tac >- (strip_tac >> res_tac >> fs [fixed_def]) >> simp []) >>
  `lseq R (FOLDL l3_upd C4 (lds S1 0 (prs vp))) [Load LW T3 A0 0w; Load LW T4 A0 4w] t5 = SOME t6` by
    (`A0 IN FOLDL l3_upd C4 (lds S1 0 (prs vp)) /\ t5.mem = t.mem` by simp [] >>
     `nov k 0w /\ nov k 4w /\ naturally_aligned (k + 0w) 4 /\ naturally_aligned (k + 4w) 4` by
       (rpt conj_tac >> TRY (qpat_x_assum `!c. c <= 56 ==> nov k _` (qspec_then `4` mp_tac) >> simp [] >> NO_TAC) >>
        TRY (qpat_x_assum `!c. c <= 56 ==> nov k _` (qspec_then `0` mp_tac) >> simp [] >> NO_TAC) >>
        TRY (qpat_x_assum `!c. c MOD 4 = 0 ==> _` (qspec_then `4` mp_tac) >> simp [] >> NO_TAC) >>
        qpat_x_assum `!c. c MOD 4 = 0 ==> _` (qspec_then `0` mp_tac) >> simp []) >>
     `nov k (n2w 0) /\ naturally_aligned (k + n2w 0) 4` by fs [] >>
     simp [lw_cons, rx_wx_other, lseq_def, Abbr `t6`, wx_mem]) >>
  qabbrev_tac `is = [Load LW A1 A0 40w; Load LW A3 A0 48w; Load LW A2 A0 8w; Load LW S1 A0 32w] ++ lds S1 0 (prs vp) ++
                    [Load LW T3 A0 0w; Load LW T4 A0 4w]` >>
  `lseq R C is t = SOME t6` by
    (qunabbrev_tac `is` >> rewrite_tac [lseq_append, GSYM APPEND_ASSOC, FOLDL_APPEND] >>
     qpat_x_assum `lseq R C [_; _; _; _] t = _` SUBST1_TAC >>
     qpat_x_assum `Abbrev (C4 = _)` (fn th => rewrite_tac [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)] >> assume_tac th) >>
     BETA_TAC >> asm_simp_tac std_ss []) >>
  mp_tac (Q.INST [`h` |-> `18`, `t1` |-> `t6`] lseq_at) >> impl_tac
  >- (asm_rewrite_tac [] >> simp [Abbr `is`, lds_def, EVERY_GENLIST, flows_def, plain_def]) >>
  strip_tac >> `LENGTH is = 22` by simp [Abbr `is`, lds_def] >>
  `t6.mem = t.mem /\ rx t6 A0 = k /\ rx t6 T3 = rd_mem t.mem k 4 /\ rx t6 T4 = rd_mem t.mem (k + 4w) 4 /\
   !x. x <> T3 /\ x <> T4 ==> rx t6 x = rx t5 x` by
    (simp [Abbr `t6`, wx_mem, rx_wx_other, rx_wx_same]) >>
  `!x. MEM x (prs vp) ==> x <> T3 /\ x <> T4 /\ x <> A0 /\ x <> A1 /\ x <> A2 /\ x <> A3 /\ x <> S1` by
    (rpt strip_tac >> res_tac >> fs [fixed_def, scratch_def]) >>
  qexistsl_tac [`FOLDL l3_upd C is`, `t6`] >> asm_rewrite_tac [] >> simp [] >>
  `!j. j < 8 ==> holds t6 (vp j) (s.regs j)` by
    (rpt strip_tac >> drule_then (qspec_then `vp` strip_assume_tac) prs_el >>
     `MEM (FST (vp j)) (prs vp) /\ MEM (SND (vp j)) (prs vp)` by
       metis_tac [EL_MEM, DECIDE ``j < 8 ==> 2 * (j : num) < 16 /\ 2 * j + 1 < 16``] >>
     qpat_x_assum `!j. j < LENGTH (prs vp) ==> _` (fn th => map_every (fn q => mp_tac (Q.SPEC q th)) [`2 * j`, `2 * j + 1`]) >>
     asm_simp_tac std_ss [holds_def] >>
     `2 * j < 16 /\ 2 * j + 1 < 16 /\ 4 * (2 * j) = 8 * j /\ 4 * (2 * j + 1) = 8 * j + 4` by simp [] >> asm_rewrite_tac [] >>
     `rx t6 (FST (vp j)) = rx t5 (FST (vp j)) /\ rx t6 (SND (vp j)) = rx t5 (SND (vp j))` by metis_tac [] >>
     qpat_x_assum `cb _ _ _ _ _ _` (mp_tac o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [cb_def]) >>
     disch_then (qspec_then `j` mp_tac) >> rewrite_tac [dw_def] >> asm_rewrite_tac [] >>
     `r + n2w (8 * j + 4) = r + n2w (8 * j) + 4w` by simp [add_assoc] >> pop_assum SUBST1_TAC >>
     rpt strip_tac >> Cases_on `vp j` >> fs [holds_def]) >>
  `!x. fixed x /\ x <> T3 /\ x <> T4 ==> rx t6 x = rx t4 x` by
    (rpt strip_tac >> `~MEM x (prs vp)` by (strip_tac >> res_tac) >>
     qpat_x_assum `!x. x <> T3 /\ x <> T4 ==> rx t6 x = rx t5 x` (qspec_then `x` mp_tac) >>
     qpat_x_assum `!r. ~MEM r (prs vp) ==> rx t5 r = rx t4 r` (qspec_then `x` mp_tac) >> simp []) >>
  `rx t6 A3 = rx t4 A3 /\ rx t6 A2 = rx t4 A2 /\ rx t6 A1 = rx t4 A1` by simp [fixed_def] >>
  `!x. x IN C ==> x IN FOLDL l3_upd C is` by
    (rpt strip_tac >> qunabbrev_tac `is` >> rewrite_tac [FOLDL_APPEND] >>
     qpat_x_assum `Abbrev (C4 = _)` (fn th => rewrite_tac [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)] >> assume_tac th) >>
     simp [l3_upd_def, canon_out_def, wreg_def]) >>
  `rx t5 A1 = m` by
    (qpat_x_assum `!r. ~MEM r (prs vp) ==> rx t5 r = rx t4 r` (qspec_then `A1` mp_tac) >> impl_tac
     >- (strip_tac >> res_tac >> fs [fixed_def]) >> asm_rewrite_tac []) >>
  rpt conj_tac >> TRY (asm_rewrite_tac [] >> NO_TAC)
  >- (qpat_x_assum `t6.mem = t.mem` (fn th => SUBST1_TAC (SYM th) >> assume_tac th) >> irule vrel_init >>
      asm_rewrite_tac [] >> rpt conj_tac
      >- (qunabbrev_tac `is` >> rewrite_tac [FOLDL_APPEND] >>
          qpat_x_assum `Abbrev (C4 = _)` (fn th => rewrite_tac [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)] >> assume_tac th) >>
          simp [l3_upd_def, canon_out_def, wreg_def])
      >> qexistsl_tac [`base`, `len`, `m`, `r`, `sp`] >> fs [Abbr `k`])
  >> qpat_x_assum `cb _ _ _ _ _ _` mp_tac >> rewrite_tac [cb_def, dw_def] >> fs [Abbr `k`]
QED

Theorem li32_eq[local]:
  !w : word32. (w2w ((31 >< 12) (w - sw2sw ((11 >< 0) w : word12)) : 20 word) : word32) << 12 + sw2sw ((11 >< 0) w : word12) = w
Proof
  BBLAST_TAC
QED

Theorem cmp_run[local]:
  ?t1. rv32_seq (li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1]) t = SOME t1 /\ t1.mem = t.mem /\
       rx t1 S1 = (if rx t T3 <+ n2w n then 1w else 0w) /\ !q. q <> S1 ==> rx t1 q = rx t q
Proof
  simp [li32_code_def, rv32_seq_def, rv32_exec_def, iop_eval_def, rop_eval_def, wx_def, rx_def,
        combinTheory.APPLY_UPDATE_THM] >>
  qspec_tac (`n2w n : word32`, `w`) >> gen_tac >>
  `sw2sw ((11 >< 0) w : word12) + (w2w ((31 >< 12) (w + -1w * sw2sw ((11 >< 0) w : word12)) : 20 word) : word32) << 12 = w` by
    BBLAST_TAC >>
  asm_rewrite_tac []
QED

Theorem vrel_frame_at[local]:
  !C t C' t'. vrel vp kp R p s (C, t) /\ A0 IN C' /\ t'.mem = t.mem /\
    (!r. ~scratch r /\ r <> T3 /\ r <> T4 /\ r <> T5 /\ r <> T6 ==> rx t' r = rx t r) ==> vrel vp kp R p s (C', t')
Proof
  metis_tac [vrel_frame]
QED

Theorem sub_mid[local]:
  !xs ys zs h. sub_at img h (xs ++ ys ++ zs) ==> sub_at img (h + LENGTH xs) ys
Proof
  rw [sub_at_def] >> qexistsl_tac [`u ++ xs`, `zs ++ v`] >> simp []
QED

(* 40: a pc whose high word is not 0, or whose low word is not below n, to 48; else to the table at 101. *)
Theorem check_correct[local]:
  vrel vp kp R p s (C, t) /\ img_ok R t.mem base img /\
  sub_at img 40 (skip_jal BEQ T4 0w (jrel 41 48) ++ li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1] ++
                 skip_jal BNE S1 0w (jrel 46 48) ++ [Jal 0w (jrel 47 101)]) /\
  101 < LENGTH img /\ t.pc = at base 40 /\ n < 2 ** 32 ==>
  ?C1 t1. crun (C, t) (C1, t1) /\ t1.mem = t.mem /\ vrel vp kp R p s (C1, t1) /\ rx t1 T3 = rx t T3 /\ rx t1 T4 = rx t T4 /\
    t1.pc = if rx t T4 = 0w /\ w2n (rx t T3) < n then at base 101 else at base 48
Proof
  strip_tac >>
  `!xs ys zs h. sub_at img 40 (xs ++ ys ++ zs) /\ h = 40 + LENGTH xs ==> sub_at img h ys` by metis_tac [sub_mid] >>
  `sub_at img 40 (skip_jal BEQ T4 0w (jrel (40 + 1) 48)) /\ sub_at img 42 (li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1]) /\
   sub_at img 45 (skip_jal BNE S1 0w (jrel (45 + 1) 48)) /\ sub_at img 47 ([] ++ [Jal 0w (jrel (47 + LENGTH ([] : instr list)) 101)])` by
    (rpt conj_tac
     >- (first_x_assum (qspecl_then [`[]`, `skip_jal BEQ T4 0w (jrel 41 48)`, `li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1] ++ skip_jal BNE S1 0w (jrel 46 48) ++ [Jal 0w (jrel 47 101)]`, `40`] mp_tac) >> fs [skip_jal_def, li32_code_def])
     >- (first_x_assum (qspecl_then [`skip_jal BEQ T4 0w (jrel 41 48)`, `li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1]`, `skip_jal BNE S1 0w (jrel 46 48) ++ [Jal 0w (jrel 47 101)]`, `42`] mp_tac) >> fs [skip_jal_def, li32_code_def])
     >- (first_x_assum (qspecl_then [`skip_jal BEQ T4 0w (jrel 41 48) ++ li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1]`, `skip_jal BNE S1 0w (jrel 46 48)`, `[Jal 0w (jrel 47 101)]`, `45`] mp_tac) >> fs [skip_jal_def, li32_code_def])
     >> first_x_assum (qspecl_then [`skip_jal BEQ T4 0w (jrel 41 48) ++ li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1] ++ skip_jal BNE S1 0w (jrel 46 48)`, `[Jal 0w (jrel 47 101)]`, `[]`, `47`] mp_tac) >> fs [skip_jal_def, li32_code_def]) >>
  `A0 IN C` by fs [vrel_def] >>
  mp_tac (Q.INST [`h` |-> `40`, `k` |-> `48`, `f` |-> `BEQ`, `a` |-> `T4`, `b` |-> `0w`] skip_at) >> impl_tac >- simp [] >>
  strip_tac >> simp [bop_eval_def, rx_def] >>
  `vrel vp kp R p s (C DELETE 0w, t with pc := at base 48)` by (qspecl_then [`C`, `t`] match_mp_tac vrel_frame_at >> simp [rx_def]) >>
  reverse (Cases_on `rx t T4 = 0w`) >- (qexistsl_tac [`C DELETE 0w`, `t with pc := at base 48`] >> fs [rx_def, bop_eval_def]) >>
  fs [rx_def, bop_eval_def] >>
  qspecl_then [`n`, `t with pc := at base 42`] strip_assume_tac (Q.GEN `n` (Q.GEN `t` cmp_run)) >>
  `lseq R (C DELETE 0w) (li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1]) (t with pc := at base 42) = SOME t1` by
    (`EVERY simple (li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1])` by simp [li32_code_def, simple_def] >> simp [lseq_simple]) >>
  mp_tac (Q.INST [`h` |-> `42`, `t` |-> `t with pc := at base 42`, `C` |-> `C DELETE 0w`,
                  `is` |-> `li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1]`] lseq_at) >> impl_tac
  >- (simp [li32_code_def, flows_def, plain_def] >> irule img_agree >> qexists_tac `t.mem` >> simp []) >>
  strip_tac >>
  qabbrev_tac `C2 = FOLDL l3_upd (C DELETE 0w) (li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1])` >>
  `LENGTH (li32_code S1 (n2w n) ++ [Op SLTU S1 T3 S1]) = 3` by simp [li32_code_def] >> fs [] >>
  `A0 IN C2` by simp ([Abbr `C2`, li32_code_def] @ lrw) >>
  mp_tac (Q.INST [`h` |-> `45`, `t` |-> `t1`, `C` |-> `C2`, `k` |-> `48`, `f` |-> `BNE`, `a` |-> `S1`, `b` |-> `0w`] skip_at) >>
  impl_tac >- simp [] >> strip_tac >>
  `rx t1 T3 = rx t T3 /\ rx t1 T4 = 0w` by fs [rx_def] >>
  `vrel vp kp R p s (C2 DELETE 0w, t1 with pc := at base 48)` by
    (qspecl_then [`C`, `t`] match_mp_tac vrel_frame_at >> fs [rx_def] >> rpt strip_tac >> fs [scratch_def]) >>
  `w2n (rx t T3) < n <=> rx t T3 <+ n2w n` by simp [wordsTheory.WORD_LO] >>
  reverse (Cases_on `w2n (rx t T3) < n`)
  >- (qexistsl_tac [`C2 DELETE 0w`, `t1 with pc := at base 48`] >> fs [bop_eval_def, rx_def] >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C DELETE 0w, t with pc := at base 42)` >> asm_rewrite_tac [] >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C2, t1)` >> fs [] >>
      qpat_x_assum `crun (C2,t1) _` mp_tac >> asm_simp_tac std_ss []) >>
  `img_ok R (t1 with pc := at base 47).mem base img` by simp [] >>
  mp_tac (Q.INST [`h` |-> `47`, `t` |-> `t1 with pc := at base 47`, `C` |-> `C2 DELETE 0w`, `k` |-> `101`, `is` |-> `[]`,
                  `t1` |-> `t1 with pc := at base 47`] lseq_jal) >> impl_tac >- simp [lseq_def] >> strip_tac >>
  qexistsl_tac [`C2 DELETE 0w DELETE 0w`, `t1 with pc := at base 101`] >> fs [bop_eval_def, rx_def] >> rpt conj_tac
  >- (irule relationTheory.RTC_RTC >> qexists_tac `(C DELETE 0w, t with pc := at base 42)` >> asm_rewrite_tac [] >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C2, t1)` >> asm_rewrite_tac [] >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C2 DELETE 0w, t1 with pc := at base 47)` >> asm_rewrite_tac [] >>
      qpat_x_assum `crun (C2,t1) _` mp_tac >> asm_simp_tac std_ss [] >> simp [])
  >> qspecl_then [`C`, `t`] match_mp_tac vrel_frame_at >> fs [rx_def] >> rpt strip_tac >> fs [scratch_def]
QED

Theorem vrel_stat[local]:
  vrel vp kp R p (s with stat := b) X <=> vrel vp kp R p s X
Proof
  PairCases_on `X` >> simp [vrel_def]
QED

Theorem vrel_stat2[local]:
  vrel vp kp R p (s with <| fuel := f; stat := b |>) X <=> vrel vp kp R p (s with fuel := f) X
Proof
  PairCases_on `X` >> simp [vrel_def]
QED

(* A stop of the pc as it is in the control block: c in s1, the pc's low word in s2, and on to 62. *)
Theorem pcstop_correct[local]:
  vrel vp kp R p s (C, t) /\ img_ok R t.mem base img /\ c < 2048 /\
  sub_at img h ([OpImm ADDI S1 0w (n2w c); Load LW S2 A0 0w] ++ [Jal 0w (jrel (h + 2) 62)]) /\ 62 < LENGTH img /\
  t.pc = at base h ==>
  ?C1 t1. crun (C, t) (C1, t1) /\ (!x. R x ==> t1.mem x = t.mem x) /\ vrel vp kp R p s (C1, t1) /\ t1.pc = at base 62 /\
    rx t1 S1 = n2w c /\ rx t1 S2 = rd_mem t.mem (rx t A0) 4
Proof
  strip_tac >> `A0 IN C /\ blk_ok t` by fs [vrel_def] >>
  `naturally_aligned (rx t A0) 4` by fs [blk_ok_def] >>
  qabbrev_tac `t2 = wx (wx t S1 (n2w c)) S2 (rd_mem t.mem (rx t A0) 4)` >>
  `lseq R C [OpImm ADDI S1 0w (n2w c); Load LW S2 A0 0w] t = SOME t2` by
    (`sw2sw (n2w c : word12) = n2w c : word32` by (irule imm12 >> simp []) >>
     `nov (rx t A0) 0w` by simp [nov_def] >>
     simp [lseq_def, l3_ok_def, wr_out_def, rv32_exec_def, iop_eval_def, l3_upd_def, canon_out_def, wreg_def, LET_THM,
           rx_wx_other, lop_bytes_def, lop_ext_def] >>
     simp [Abbr `t2`, wx_mem, rx_def]) >>
  mp_tac (Q.INST [`is` |-> `[OpImm ADDI S1 0w (n2w c); Load LW S2 A0 0w]`, `k` |-> `62`, `t1` |-> `t2`] lseq_jal) >>
  impl_tac >- fs [flows_def, plain_def] >> strip_tac >>
  qexistsl_tac [`FOLDL l3_upd C [OpImm ADDI S1 0w (n2w c); Load LW S2 A0 0w] DELETE 0w`, `t2 with pc := at base 62`] >>
  asm_rewrite_tac [] >> simp [Abbr `t2`, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM] >>
  qspecl_then [`C`, `t`] match_mp_tac vrel_frame_at >> simp lrw >> simp [rx_def, combinTheory.APPLY_UPDATE_THM] >>
  rw [scratch_def] >> fs []
QED

(* 48: a running pc outside the code, as the machine steps it: BadPc, which costs 1, or OutOfFuel. *)
Theorem bad_entry[local]:
  vrel vp kp R p s (C, t) /\ img_ok R t.mem base img /\ sub_at img 48 bad_code /\ 62 < LENGTH img /\ t.pc = at base 48 /\
  s.stat = Running /\ ~(s.pc < p.code_len) /\ SND kp 0 = n2w s.pc ==>
  ?C1 t1. crun (C, t) (C1, t1) /\ (!x. R x ==> t1.mem x = t.mem x) /\
    arrive vp kp R p base loc 62 (FST (step fo host p s (w : 'w))) (C1, t1) /\ SND (step fo host p s w) = w
Proof
  strip_tac >> `step_cost p s.pc = 1` by simp [step_cost_def] >>
  `sub_at img 48 (charge_code 1 (jrel (48 + 4) 59)) /\
   sub_at img 56 ([OpImm ADDI S1 0w (n2w 2); Load LW S2 A0 0w] ++ [Jal 0w (jrel (56 + 2) 62)]) /\
   sub_at img 59 ([OpImm ADDI S1 0w (n2w 7); Load LW S2 A0 0w] ++ [Jal 0w (jrel (59 + 2) 62)])` by
    (`!xs ys zs h. sub_at img 48 (xs ++ ys ++ zs) /\ h = 48 + LENGTH xs ==> sub_at img h ys` by metis_tac [sub_mid] >>
     rpt conj_tac
     >- (first_x_assum (qspecl_then [`[]`, `charge_code 1 (jrel 52 59)`, `[OpImm ADDI S1 0w 2w; Load LW S2 A0 0w; Jal 0w (jrel 58 62)] ++ [OpImm ADDI S1 0w 7w; Load LW S2 A0 0w; Jal 0w (jrel 61 62)]`, `48`] mp_tac) >> fs [bad_code_def, charge_code_def, skip_jal_def])
     >- (first_x_assum (qspecl_then [`charge_code 1 (jrel 52 59)`, `[OpImm ADDI S1 0w 2w; Load LW S2 A0 0w; Jal 0w (jrel 58 62)]`, `[OpImm ADDI S1 0w 7w; Load LW S2 A0 0w; Jal 0w (jrel 61 62)]`, `56`] mp_tac) >> fs [bad_code_def, charge_code_def, skip_jal_def])
     >> first_x_assum (qspecl_then [`charge_code 1 (jrel 52 59) ++ [OpImm ADDI S1 0w 2w; Load LW S2 A0 0w; Jal 0w (jrel 58 62)]`, `[OpImm ADDI S1 0w 7w; Load LW S2 A0 0w; Jal 0w (jrel 61 62)]`, `[]`, `59`] mp_tac) >> fs [bad_code_def, charge_code_def, skip_jal_def]) >>
  mp_tac (Q.INST [`h` |-> `48`, `k` |-> `59`] charge_at) >> impl_tac >- simp [] >> strip_tac >>
  `rd_mem t'.mem (rx t' A0) 4 = n2w s.pc` by
    (Cases_on `s.fuel < 1` >> fs [vrel_def] >> rpt (qpat_x_assum `!c. kc c ==> _` (qspec_then `0` mp_tac)) >> simp [kc_def]) >>
  `img_ok R t'.mem base img` by (irule img_agree >> qexists_tac `t.mem` >> simp []) >>
  Cases_on `s.fuel < 1` >> fs []
  >- (mp_tac (Q.INST [`h` |-> `59`, `c` |-> `7`, `C` |-> `C'`, `t` |-> `t'`] pcstop_correct) >> impl_tac >- simp [] >>
      strip_tac >> qexistsl_tac [`C1`, `t1`] >> simp [step_def, arrive_def, vrel_stat, st_num_def] >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C', t')` >> asm_rewrite_tac [])
  >> mp_tac (Q.INST [`h` |-> `56`, `c` |-> `2`, `C` |-> `C'`, `t` |-> `t'`, `s` |-> `s with fuel := s.fuel - 1`] pcstop_correct) >>
  impl_tac >- simp [] >> strip_tac >> qexistsl_tac [`C1`, `t1`] >>
  simp [step_def, arrive_def, vrel_stat, st_num_def, LET_THM] >> rpt conj_tac
  >- (irule relationTheory.RTC_RTC >> qexists_tac `(C', t')` >> asm_rewrite_tac [])
  >> rewrite_tac [vrel_stat2] >> first_x_assum ACCEPT_TAC
QED

(* ---- Out of the function ---- *)

Theorem rd_wr_other[local]:
  (c + 4 <= d \/ d + 4 <= c) /\ c < 2 ** 31 /\ d < 2 ** 31 ==>
  rd_mem (wr_mem m (k + n2w c) 4 v) (k + n2w d) 4 = rd_mem m (k + n2w d) 4
Proof
  strip_tac >> irule rd_frame >> rpt strip_tac >> irule wr4_out >> rpt strip_tac >>
  pop_assum mp_tac >> rewrite_tac [add_assoc, wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.n2w_11] >> simp [] >>
  `d + k' < 4294967296 /\ c + j < 4294967296` by (fs [] >> decide_tac) >> simp []
QED

Theorem rd_wr_k[local]:
  c MOD 4 = 0 /\ d MOD 4 = 0 /\ c < 2 ** 31 /\ d < 2 ** 31 ==>
  rd_mem (wr_mem m (k + n2w c) 4 v) (k + n2w d) 4 = if c = d then v else rd_mem m (k + n2w d) 4
Proof
  strip_tac >> Cases_on `c = d` >> asm_rewrite_tac [rd_wr4] >>
  `c + 4 <= d \/ d + 4 <= c` by intLib.COOPER_TAC >> irule rd_wr_other >> asm_rewrite_tac []
QED

Theorem wr_k_out[local]:
  ~in_rng k 56 x /\ c + 4 <= 56 ==> wr_mem M (k + n2w c) 4 v x = M x
Proof
  strip_tac >> irule wr4_out >> rpt strip_tac >>
  `in_rng k 56 (k + n2w c + n2w j)` by (rewrite_tac [add_assoc] >> irule in_off >> simp []) >> metis_tac []
QED

Theorem in_off_iff[local]:
  c < 2 ** 32 ==> (in_rng a n (a + n2w c) <=> c < n)
Proof
  rw [in_rng_def]
QED

Theorem w2n32[local]:
  w2n (w : word32) < 2 ** 32
Proof
  assume_tac (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt) >> fs []
QED

Theorem st_num_small[local]:
  st_num (x : status) < 2 ** 32
Proof
  Cases_on `x` >> TRY (Cases_on `t`) >> simp [st_num_def]
QED

Theorem rx_with[local]:
  rx (t with mem := M) r = rx t r /\ rx (t with pc := P) r = rx t r
Proof
  simp [rx_def]
QED

Theorem sw_cons[local]:
  b IN C /\ b <> 0w /\ nov (rx t b) (n2w q) /\ naturally_aligned (rx t b + n2w q) 4 /\ q < 2048 /\
  ~R (rx t b + n2w q) /\ ~R (rx t b + n2w (q + 1)) /\ ~R (rx t b + n2w (q + 2)) /\ ~R (rx t b + n2w (q + 3)) ==>
  lseq R C (Store SW b r (n2w q) :: is) t =
  lseq R (l3_upd C (Store SW b r (n2w q))) is (t with <| mem := wr_mem t.mem (rx t b + n2w q) 4 (rx t r); pc := t.pc + 4w |>)
Proof
  strip_tac >> `sw2sw (n2w q : word12) = n2w q : word32` by (irule imm12 >> simp []) >>
  `!j. j < 4 ==> ~R (n2w j + n2w q + rx t b)` by
     (gen_tac >> strip_tac >> rewrite_tac [wordsTheory.word_add_n2w] >> ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM] >>
      `j = 0 \/ j = 1 \/ j = 2 \/ j = 3` by decide_tac >> fs []) >>
  `rv32_exec (Store SW b r (n2w q)) t = SOME (t with <| mem := wr_mem t.mem (rx t b + n2w q) 4 (rx t r); pc := t.pc + 4w |>)` by
     (simp [rv32_exec_def, sop_bytes_def, LET_THM] >> fs [Once wordsTheory.WORD_ADD_COMM]) >>
  rewrite_tac [lseq_def] >> simp [l3_ok_def, wr_out_def, sop_bytes_def]
QED

Theorem pair_n2w[local]:
  (31 >< 0) (n2w (w2n (a : word32) + 2 ** 32 * w2n (b : word32)) : word64) = a /\
  (63 >< 32) (n2w (w2n (a : word32) + 2 ** 32 * w2n (b : word32)) : word64) = b
Proof
  `n2w (w2n a + 2 ** 32 * w2n b) : word64 = (w2w b << 32) + w2w a` by
    simp [wordsTheory.word_add_n2w, wordsTheory.w2w_def, wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w] >>
  pop_assum SUBST1_TAC >> BBLAST_TAC
QED

(* 62: the pc's low word, the status, the halt value and the fuel's low word to the control block, then the pairs to the register
   block; the rest of the control block is as it was when the run began (kp). *)
Theorem n2w_lo32[local]:
  (n2w (w2n (a : word32) + 4294967296 * n) : word32) = a
Proof
  `w2n a < 4294967296` by (assume_tac (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt) >> fs []) >>
  `(w2n a + 4294967296 * n) MOD 4294967296 = w2n a` by
    (once_rewrite_tac [arithmeticTheory.ADD_COMM] >> once_rewrite_tac [arithmeticTheory.MULT_COMM] >>
     simp [arithmeticTheory.MOD_TIMES]) >>
  once_rewrite_tac [GSYM wordsTheory.n2w_mod] >> asm_rewrite_tac [wordsTheory.dimword_32, wordsTheory.n2w_w2n]
QED

(* Rewrite with the assumptions whose left side matches one of pats, and with ths. *)
fun sel_rw pats ths =
  ASSUM_LIST (fn asl =>
    rewrite_tac (ths @ List.filter (fn th =>
      let val l = lhs (concl th) in List.exists (fn p => can (match_term p) l) pats end
      handle HOL_ERR _ => false) (List.concat (map CONJUNCTS asl))));

Theorem leave_correct[local]:
  vrel vp kp R p s (C, t) /\ img_ok R t.mem base img /\ sub_at img 62 (leave_code vp) /\ t.pc = at base 62 /\
  rx t S1 = n2w (st_num s.stat) /\ rx t S2 = n2w s.pc /\
  (!v. s.stat = Halted v ==> rx t T3 = (31 >< 0) v /\ rx t T4 = (63 >< 32) v) /\ (!c. c <= 56 ==> nov (rx t A0) (n2w c)) /\
  SND kp 4 = (63 >< 32) (n2w s.pc : word64) /\ SND kp 20 = 0w /\ SND kp 32 = r /\ SND kp 36 = 0w /\ SND kp 40 = m /\
  SND kp 44 = 0w /\ SND kp 48 = n2w p.mem_size /\ SND kp 52 = 0w /\ FST kp A1 = m /\ s.pc < 2 ** 64 ==>
  ?C1 t1. crun (C, t) (C1, t1) /\ t1.pc = at base 84 /\ cb p s t1.mem (rx t A0) r m /\
    (!x. ~in_rng (rx t A0) 56 x /\ ~in_rng r 128 x ==> t1.mem x = t.mem x) /\ (!x. x <> S1 ==> rx t1 x = rx t x)
Proof
  strip_tac >> qabbrev_tac `k = rx t A0` >>
  qpat_x_assum `vrel _ _ _ _ _ _` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [vrel_def, blk_ok_def] th)) >>
  `!c. kc c ==> rd_mem t.mem (k + n2w c) 4 = SND kp c` by fs [Abbr `k`] >>
  `rx t A1 = m` by (qpat_x_assum `!r. kr r ==> _` (qspec_then `A1` mp_tac) >> simp [kr_def]) >>
  `rx t A0 = k` by simp [Abbr `k`] >>
  `rd_mem t.mem (k + 32w) 4 = r` by
    (qpat_x_assum `!c. kc c ==> rd_mem t.mem (k + _) _ = _` (qspec_then `32` mp_tac) >> simp [kc_def]) >>
  `blk t = r` by asm_simp_tac std_ss [blk_def] >>
  qpat_x_assum `blk t = r` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  qpat_x_assum `rx t A1 = m` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  `!c. c MOD 4 = 0 ==> naturally_aligned (k + n2w c) 4 /\ naturally_aligned (n2w c + k) 4` by
    (gen_tac >> strip_tac >> `naturally_aligned (k + n2w c) 4` by metis_tac [al_k] >> asm_rewrite_tac [] >>
     ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM] >> asm_rewrite_tac []) >>
  `!c. c < 56 ==> ~R (k + n2w c) /\ ~R (n2w c + k) /\ ~in_rng r 128 (k + n2w c)` by
    (gen_tac >> strip_tac >> `in_rng k 56 (k + n2w c)` by (irule in_off >> simp []) >>
     `~R (k + n2w c) /\ ~in_rng r 128 (k + n2w c)` by metis_tac [] >> asm_rewrite_tac [] >>
     ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM] >> asm_rewrite_tac []) >>
  `!c. c < 128 ==> ~R (r + n2w c) /\ ~in_rng k 56 (r + n2w c)` by
    (gen_tac >> strip_tac >> `in_rng r 128 (r + n2w c)` by (irule in_off >> simp []) >> metis_tac []) >>
  `~R k` by (qpat_x_assum `!c. c < 56 ==> ~R (k + _) /\ _` (qspec_then `0` mp_tac) >> simp []) >>
  `nov k 0w` by (qpat_x_assum `!c. c <= 56 ==> nov k _` (qspec_then `0` mp_tac) >> simp []) >>
  `naturally_aligned k 4` by (qpat_x_assum `!c. c MOD 4 = 0 ==> _` (qspec_then `0` mp_tac) >> simp []) >>
  qabbrev_tac `M5 = wr_mem (wr_mem (wr_mem (wr_mem (wr_mem t.mem (k + n2w 0) 4 (n2w s.pc)) (k + n2w 16) 4 (n2w (st_num s.stat)))
                      (k + n2w 24) 4 (rx t T3)) (k + n2w 28) 4 (rx t T4)) (k + n2w 8) 4 (rx t A2)` >>
  qabbrev_tac `t6 = wx (t with <| mem := M5; pc := t.pc + 20w |>) S1 (rd_mem M5 (k + 32w) 4)` >>
  qabbrev_tac `L6 = [Store SW A0 S2 0w; Store SW A0 S1 16w; Store SW A0 T3 24w; Store SW A0 T4 28w; Store SW A0 A2 8w;
                     Load LW S1 A0 32w]` >>
  `lseq R C L6 t = SOME t6` by
    (simp [Abbr `L6`, sw_cons, lw_cons, rx_with, lseq_def, l3_upd_def, canon_out_def, wreg_def] >>
     simp [Abbr `t6`, Abbr `M5`]) >>
  `rd_mem M5 (k + 32w) 4 = r` by
    (qunabbrev_tac `M5` >> asm_simp_tac arith_ss [rd_wr_k]) >>
  `rx t6 S1 = r` by (qunabbrev_tac `t6` >> asm_rewrite_tac [] >> irule rx_wx_same >> EVAL_TAC) >>
  `t6.mem = M5` by simp [Abbr `t6`, wx_mem] >>
  `!x. x <> S1 ==> rx t6 x = rx t x` by
    (rpt strip_tac >> `S1 <> x` by metis_tac [] >> simp [Abbr `t6`, rx_wx_other, rx_with]) >>
  `LENGTH (prs vp) = 16 /\ ALL_DISTINCT (prs vp) /\ !x. MEM x (prs vp) ==> ~fixed x /\ ~scratch x /\ x <> 0w` by
    metis_tac [prs_ok] >>
  `!x. MEM x (prs vp) ==> x <> S1` by (rpt strip_tac >> res_tac >> fs [fixed_def, scratch_def]) >>
  qabbrev_tac `C6 = FOLDL l3_upd C L6` >>
  `S1 IN C6` by simp ([Abbr `C6`, Abbr `L6`] @ lrw) >>
  mp_tac (Q.SPECL [`prs vp`, `0`, `t6`, `C6`] (Q.INST [`b` |-> `S1`] sts_run)) >> impl_tac
  >- (asm_rewrite_tac [] >> simp [] >> rpt strip_tac >> TRY (first_x_assum irule >> simp [] >> NO_TAC) >>
      qpat_x_assum `!c. c < 128 ==> ~R (r + _) /\ _` (qspec_then `c` mp_tac) >> simp []) >>
  disch_then (qx_choose_then `t7` strip_assume_tac) >>
  qpat_x_assum `rx t6 S1 = r` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  `lseq R C (leave_code vp) t = SOME t7` by
    (`leave_code vp = L6 ++ sts S1 0 (prs vp)` by simp [Abbr `L6`, leave_code_def] >>
     pop_assum SUBST1_TAC >> rewrite_tac [lseq_append] >>
     qpat_x_assum `lseq R C L6 t = _` SUBST1_TAC >>
     qpat_x_assum `Abbrev (C6 = _)` (fn th => rewrite_tac [SYM (REWRITE_RULE [markerTheory.Abbrev_def] th)] >> assume_tac th) >>
     asm_simp_tac std_ss []) >>
  mp_tac (Q.INST [`h` |-> `62`, `t1` |-> `t7`, `is` |-> `leave_code vp`] lseq_at) >> impl_tac
  >- (asm_rewrite_tac [] >> simp [leave_code_def, sts_def, EVERY_GENLIST, flows_def, plain_def]) >>
  strip_tac >>
  `!x. ~in_rng r 64 x ==> t7.mem x = M5 x` by
    (rpt strip_tac >> qpat_x_assum `t6.mem = M5` (SUBST1_TAC o SYM) >>
     qpat_x_assum `!x. (!c. 0 <= c /\ _ ==> _) ==> t7.mem x = _` irule >> rpt strip_tac >>
     `in_rng r 64 (r + n2w c)` by (irule in_off >> fs []) >> metis_tac []) >>
  `!x. ~in_rng k 56 x ==> M5 x = t.mem x` by
    (rpt strip_tac >> qunabbrev_tac `M5` >> asm_simp_tac arith_ss [wr_k_out]) >>
  `!x. ~in_rng k 56 x /\ ~in_rng r 64 x ==> t7.mem x = t.mem x` by metis_tac [] >>
  `!d. d MOD 4 = 0 /\ d + 4 <= 56 ==>
       rd_mem t7.mem (k + n2w d) 4 =
       if 8 = d then rx t A2 else if 28 = d then rx t T4 else if 24 = d then rx t T3 else
       if 16 = d then n2w (st_num s.stat) else if 0 = d then n2w s.pc else rd_mem t.mem (k + n2w d) 4` by
    (rpt strip_tac >>
     `rd_mem t7.mem (k + n2w d) 4 = rd_mem M5 (k + n2w d) 4` by
       (irule rd_frame >> rpt strip_tac >> first_x_assum irule >> rewrite_tac [add_assoc] >>
        qpat_x_assum `!c. c < 56 ==> ~R (k + _) /\ _` (qspec_then `d + k'` mp_tac) >> impl_tac >- simp [] >>
        rewrite_tac [in_rng_def] >> rpt strip_tac >> decide_tac) >>
     asm_rewrite_tac [] >> qunabbrev_tac `M5` >> asm_simp_tac arith_ss [rd_wr_k]) >>
  `!c. 64 <= c /\ c < 128 ==> t7.mem (r + n2w c) = t.mem (r + n2w c)` by
    (rpt strip_tac >> first_x_assum irule >> simp [in_off_iff]) >>
  qexistsl_tac [`FOLDL l3_upd C (leave_code vp)`, `t7`] >> asm_rewrite_tac [] >> rpt conj_tac
  >- simp [shared_lens]
  >- (rewrite_tac [cb_def, dw_def] >>
      qpat_x_assum `!d. d MOD 4 = 0 /\ _ ==> rd_mem t7.mem _ _ = _`
        (fn th => map_every (fn d => assume_tac (SIMP_RULE (srw_ss()) [] (SPEC (numSyntax.term_of_int d) th)))
                            [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52]) >>
      qpat_assum `!c. kc c ==> rd_mem t.mem (k + n2w c) 4 = SND kp c`
        (fn th => map_every (fn d => assume_tac (SIMP_RULE (srw_ss()) [kc_def] (SPEC (numSyntax.term_of_int d) th)))
                            [4, 20, 32, 36, 40, 44, 48, 52]) >>
      `s.fuel = w2n (rx t A2) + 2 ** 32 * w2n (rd_mem t.mem (k + 12w) 4)` by
        (qpat_x_assum `w2n (rx t A2) + _ = s.fuel` (SUBST1_TAC o SYM) >> qpat_x_assum `rx t A0 = k` (fn th => rewrite_tac [th])) >>
      `st_num s.stat < 2 ** 32` by rewrite_tac [st_num_small] >>
      `p.mem_size < 2 ** 32` by (qpat_x_assum `p.mem_size < 2 ** 31` mp_tac >> simp []) >>
      qpat_assum `st_num s.stat < 2 ** 32` (assume_tac o MATCH_MP n2w_lo_hi) >>
      qpat_assum `p.mem_size < 2 ** 32` (assume_tac o MATCH_MP n2w_lo_hi) >>
      rpt conj_tac >>
      TRY (rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >> TRY (CONV_TAC numLib.REDUCE_CONV) >>
           rpt strip_tac >> TRY (qpat_x_assum `!v. s.stat = Halted v ==> _` drule >> strip_tac) >>
           qpat_assum `s.fuel = _` (fn th =>
             sel_rw [``rd_mem M x 4``, ``SND f c``, ``rx a b``, ``(h >< l) (w : 'a word) : 'b word``]
               [CONV_RULE numLib.REDUCE_CONV th, n2w_lo32, lo_n2w, CONV_RULE numLib.REDUCE_CONV pair_n2w, w2w_lo]) >> NO_TAC)
      >- (gen_tac >> strip_tac >> Cases_on `j < 8`
          >- (drule_then (qspec_then `vp` strip_assume_tac) prs_el >>
              `MEM (FST (vp j)) (prs vp) /\ MEM (SND (vp j)) (prs vp)` by
                metis_tac [EL_MEM, DECIDE ``j < 8 ==> 2 * (j : num) < 16 /\ 2 * j + 1 < 16``] >>
              qpat_x_assum `!j. j < LENGTH (prs vp) ==> _` (fn th => map_every (fn q => mp_tac (Q.SPEC q th)) [`2 * j`, `2 * j + 1`]) >>
              asm_simp_tac std_ss [] >>
              `2 * j < 16 /\ 2 * j + 1 < 16 /\ 0 + 4 * (2 * j) = 8 * j /\ 0 + 4 * (2 * j + 1) = 8 * j + 4` by simp [] >>
              asm_rewrite_tac [] >> rpt strip_tac >>
              `holds t (vp j) (s.regs j)` by simp [] >> Cases_on `vp j` >> fs [holds_def] >>
              `r + n2w (8 * j) + 4w = r + n2w (8 * j + 4)` by
                rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
              `4 * (2 * j + 1) = 8 * j + 4 /\ 4 * (2 * j) = 8 * j` by decide_tac >>
              qpat_x_assum `r + n2w (8 * j) + 4w = _` SUBST1_TAC >>
              qpat_x_assum `rd_mem t7.mem (r + n2w (4 * (2 * j + 1))) 4 = _` mp_tac >>
              qpat_x_assum `4 * (2 * j + 1) = _` (fn th => rewrite_tac [th]) >> strip_tac >> asm_rewrite_tac [])
          >> `8 <= j` by simp [] >>
          `rd_mem t7.mem (r + n2w (8 * j)) 4 = rd_mem t.mem (r + n2w (8 * j)) 4 /\
           rd_mem t7.mem (r + n2w (8 * j + 4)) 4 = rd_mem t.mem (r + n2w (8 * j + 4)) 4` by
            (conj_tac >> irule rd_frame >> rpt strip_tac >> rewrite_tac [add_assoc] >> first_x_assum irule >> simp []) >>
          `r + n2w (8 * j) + 4w = r + n2w (8 * j + 4)` by
            rewrite_tac [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
          asm_rewrite_tac [] >> simp [])
      >- (rpt strip_tac >>
          `p.mem_size <= 2 ** 32` by fs [] >>
          `in_rng m p.mem_size (m + n2w j)` by (irule in_off >> asm_rewrite_tac []) >>
          `~in_rng k 56 (m + n2w j) /\ ~in_rng r 128 (m + n2w j)` by metis_tac [] >>
          `~in_rng r 64 (m + n2w j)` by (qpat_x_assum `~in_rng r 128 _` mp_tac >> rewrite_tac [in_rng_def] >>
                                          rpt strip_tac >> decide_tac) >>
          `t7.mem (m + n2w j) = t.mem (m + n2w j)` by
            (qpat_x_assum `!x. ~in_rng k 56 x /\ ~in_rng r 64 x ==> _` irule >> asm_rewrite_tac []) >>
          fs [rv32_mem_def])
      >- fs []
      >> `w2n (rx t A2) < 2 ** 32 /\ w2n (rd_mem t.mem (k + 12w) 4) < 2 ** 32` by simp [w2n32] >>
         qpat_x_assum `s.fuel = _` SUBST1_TAC >>
         `4294967296 * w2n (rd_mem t.mem (k + 12w) 4) <= 4294967296 * 4294967295` by fs [] >> fs [])
  >- (rpt strip_tac >> first_x_assum irule >> fs [in_rng_def])
  >> rpt strip_tac >> `rx t7 x = rx t6 x` by fs [rx_def] >> fs []
QED

(* 84: sp made canonical, the caller's registers back from the frame, sp back, and a return to ra. *)
Theorem ret_correct[local]:
  img_ok R t.mem base img /\ sub_at img 84 ret_code /\ t.pc = at base 84 /\
  (!j. j < 13 ==> rd_mem t.mem (rx t SP + n2w (4 * j)) 4 = sv j) /\ naturally_aligned (rx t SP) 4 /\
  (!c. c <= 64 ==> nov (rx t SP) (n2w c)) /\ (1 >< 0) (sv 0) = (0w : word2) ==>
  ?C1 t1. crun (C, t) (C1, t1) /\ t1.mem = t.mem /\ t1.pc = sv 0 /\ rx t1 SP = rx t SP + 64w /\ SP IN C1 /\
    (!j. j < 13 ==> rx t1 (EL j saved) = sv j) /\ (!x. x <> SP /\ ~MEM x saved ==> rx t1 x = rx t x)
Proof
  strip_tac >>
  qabbrev_tac `t2 = wx t SP (rx t SP)` >>
  `rx t2 SP = rx t SP /\ t2.mem = t.mem /\ !x. rx t2 x = rx t x` by
    (simp [Abbr `t2`, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM] >> rw [] >> fs [rx_def]) >>
  `lseq R C [Shift SRAI SP SP 0w] t = SOME t2` by simp (Abbr `t2` :: lrw) >>
  `ALL_DISTINCT saved /\ ~MEM SP saved /\ ~MEM 0w saved /\ LENGTH saved = 13` by simp [saved_def] >>
  mp_tac (Q.SPECL [`saved`, `0`, `t2`, `FOLDL l3_upd C [Shift SRAI SP SP 0w]`] (Q.INST [`b` |-> `SP`] lds_run)) >>
  impl_tac >- (simp lrw >> rpt strip_tac >> first_x_assum irule >> simp []) >>
  disch_then (qx_choose_then `t3` strip_assume_tac) >>
  qabbrev_tac `t4 = wx (wx t3 SP (rx t SP + 64w)) SP (rx t SP + 64w)` >>
  `rx t3 SP = rx t SP` by (first_x_assum (qspec_then `SP` mp_tac) >> simp []) >>
  `lseq R (FOLDL l3_upd (FOLDL l3_upd C [Shift SRAI SP SP 0w]) (lds SP 0 saved)) [OpImm ADDI SP SP 64w; Shift SRAI SP SP 0w] t3 =
   SOME t4` by (simp lrw >> simp [Abbr `t4`, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM]) >>
  qabbrev_tac `is = [Shift SRAI SP SP 0w] ++ lds SP 0 saved ++ [OpImm ADDI SP SP 64w; Shift SRAI SP SP 0w]` >>
  `lseq R C is t = SOME t4` by
    (qunabbrev_tac `is` >> rewrite_tac [lseq_append] >> BETA_TAC >>
     asm_rewrite_tac [optionTheory.option_case_def, FOLDL_APPEND] >> BETA_TAC >>
     asm_rewrite_tac [optionTheory.option_case_def, FOLDL_APPEND] >> BETA_TAC >> asm_rewrite_tac []) >>
  `is ++ [Jalr 0w RA 0w] = ret_code` by simp [Abbr `is`, ret_code_def] >>
  `sub_at img 84 (is ++ [Jalr 0w RA 0w])` by asm_rewrite_tac [] >>
  drule sub_split >> strip_tac >>
  mp_tac (Q.INST [`h` |-> `84`, `t1` |-> `t4`] lseq_at) >> impl_tac
  >- simp [Abbr `is`, lds_def, EVERY_GENLIST, flows_def, plain_def] >>
  strip_tac >> `LENGTH is = 16` by simp [Abbr `is`, lds_def, saved_def] >> fs [] >>
  `rx t4 RA = sv 0 /\ RA IN FOLDL l3_upd C is` by
    (`rx t4 RA = rx t3 RA` by simp [Abbr `t4`, wx_def, rx_def, combinTheory.APPLY_UPDATE_THM] >>
     qpat_x_assum `!j. j < LENGTH saved ==> _` (qspec_then `0` mp_tac) >> simp [saved_def] >>
     strip_tac >> conj_tac
     >- (qpat_x_assum `!j. j < 13 ==> rd_mem t.mem _ _ = sv j` (qspec_then `0` mp_tac) >> simp [])
     >> `RA IN FOLDL l3_upd (l3_upd C (Shift SRAI SP SP 0w)) (lds SP 0 saved)` by
          (qpat_x_assum `!r. r IN l3_upd C _ \/ MEM r saved ==> _` irule >> simp [saved_def]) >>
        pop_assum mp_tac >> simp [Abbr `is`, FOLDL_APPEND] >> simp lrw) >>
  `word_at t4.mem t4.pc (rv32_enc (Jalr 0w RA 0w)) /\ 100 < LENGTH img` by (drule_all sub_word >> simp []) >>
  `t4.pc <> 0x7FFFFFFCw` by (drule img_at >> disch_then (qspec_then `100` mp_tac) >> simp []) >>
  `0xFFFFFFFEw && sv 0 = sv 0` by (qpat_x_assum `(1 >< 0) (sv 0) = _` mp_tac >> BBLAST_TAC) >>
  `word_at t4.mem (at base 100) (rv32_enc (Jalr 0w RA 0w))` by
    (qpat_assum `word_at _ t4.pc _` mp_tac >> qpat_assum `t4.pc = _` (fn th => rewrite_tac [th])) >>
  `rv32_cstep (FOLDL l3_upd C is, t4) (FOLDL l3_upd C is DELETE 0w, t4 with pc := sv 0)` by
    (simp [rv32_cstep_def] >> qexists_tac `Jalr 0w RA 0w` >> asm_rewrite_tac [] >>
     simp [l3_ok_def, rv32_exec_def, jump_to_def, l3_upd_def, canon_out_def, wreg_def, wx_def, nov_def] >>
     simp [rv32_component_equality] >> asm_rewrite_tac []) >>
  `!x. x <> SP ==> rx t4 x = rx t3 x` by
    (rpt strip_tac >> `SP <> x` by metis_tac [] >> simp [Abbr `t4`, rx_wx_other]) >>
  `rx t4 SP = rx t SP + 64w /\ t4.mem = t.mem` by simp [Abbr `t4`, rx_wx_same, wx_mem] >>
  qexistsl_tac [`FOLDL l3_upd C is DELETE 0w`, `t4 with pc := sv 0`] >> rpt conj_tac
  >- (irule relationTheory.RTC_RTC >> qexists_tac `(FOLDL l3_upd C is, t4)` >> asm_rewrite_tac [] >>
      irule relationTheory.RTC_SINGLE >> asm_rewrite_tac [])
  >- simp []
  >- simp []
  >- simp [rx_with]
  >- (simp [Abbr `is`, FOLDL_APPEND] >> simp lrw)
  >- (rpt strip_tac >> simp [rx_with] >> `EL j saved <> SP` by metis_tac [EL_MEM] >> simp [] >>
      qpat_x_assum `!j. j < LENGTH saved ==> _` (qspec_then `j` mp_tac) >>
      qpat_x_assum `!j. j < 13 ==> rd_mem t.mem _ _ = sv j` (qspec_then `j` mp_tac) >> simp [])
  >> rpt strip_tac >> simp [rx_with]
QED

(* ---- The blocks, as long as the fuel lasts ---- *)

Theorem step_progress[local]:
  !fo host p s w. s.stat = Running /\ (FST (step fo host p s w)).stat = Running ==> (FST (step fo host p s w)).fuel < s.fuel
Proof
  rpt strip_tac >> Cases_on `s.fuel < step_cost p s.pc`
  >- (qpat_x_assum `(FST _).stat = _` mp_tac >> simp [step_def]) >>
  `1 <= step_cost p s.pc` by simp [step_cost_pos] >>
  `(FST (step fo host p s w)).fuel = s.fuel - step_cost p s.pc` by (irule fuel_decreases >> simp []) >>
  simp []
QED

(* From arrive at any state, the run reaches arrive at the state n steps of the machine leave, for n above the fuel. *)
Theorem loop_correct:
  !n s C t. s.fuel < n /\ arrive vp kp R p base loc L s (C, t) /\ prog_ok p /\ img_ok R t.mem base img /\
    laid vp p img loc J L ==>
    ?C' t'. crun (C, t) (C', t') /\ (!x. R x ==> t'.mem x = t.mem x) /\
            arrive vp kp R p base loc L (FST (run fo host n p s (w : 'w))) (C', t') /\ SND (run fo host n p s w) = w
Proof
  Induct >- simp [] >> rpt strip_tac >>
  reverse (Cases_on `s.stat = Running`)
  >- (qexistsl_tac [`C`, `t`] >> simp [run_stopped]) >>
  `s.pc < p.code_len /\ t.pc = at base (loc s.pc)` by fs [arrive_def] >>
  `vrel vp kp R p s (C, t)` by fs [arrive_def] >>
  mp_tac (Q.INST [`w` |-> `w : 'w`] block_correct) >> impl_tac >- asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`C1`, `t1`, `s1`] strip_assume_tac) >>
  `!qi. fetch p s.pc = SOME qi ==> ~is_q64 qi` by
    (rpt strip_tac >>
     `(?a. qi = Halt a /\ a < 16) \/ ok_ins p.code_len s.pc qi` by metis_tac [prog_ok_def] >>
     Cases_on `qi` >> gvs [ok_ins_def, isolationTheory.is_q64_def]) >>
  `nstep fo host p (translate p) s w = step fo host p s w` by (irule nstep_step >> metis_tac []) >>
  `step fo host p s w = (s1, w)` by metis_tac [] >>
  `run fo host (SUC n) p s w = run fo host n p s1 w` by (rewrite_tac [run_def] >> asm_rewrite_tac [] >> simp []) >>
  pop_assum SUBST1_TAC >>
  reverse (Cases_on `s1.stat = Running`)
  >- (qexistsl_tac [`C1`, `t1`] >> simp [run_stopped]) >>
  `s1.fuel < s.fuel` by (qspecl_then [`fo`, `host`, `p`, `s`, `w`] mp_tac step_progress >> asm_simp_tac (srw_ss()) []) >>
  first_x_assum (qspecl_then [`s1`, `C1`, `t1`] mp_tac) >> impl_tac
  >- (asm_rewrite_tac [] >> conj_tac >- simp [] >> irule img_agree >> qexists_tac `t.mem` >> simp []) >>
  strip_tac >> qexistsl_tac [`C'`, `t'`] >> asm_rewrite_tac [] >> conj_tac
  >- (irule relationTheory.RTC_RTC >> qexists_tac `(C1, t1)` >> asm_rewrite_tac [])
  >> rpt strip_tac >> res_tac >> simp []
QED

Theorem run_pc[local]:
  !n s w. (FST (run fo host n p s w)).pc = s.pc \/ (FST (run fo host n p s w)).pc < p.code_len
Proof
  Induct >> rw [run_def] >> pairarg_tac >> fs [] >>
  `s'.pc = s.pc \/ s'.pc < p.code_len` by metis_tac [step_pc_fuel, pairTheory.FST] >>
  first_x_assum (qspecl_then [`s'`, `w'`] mp_tac) >> strip_tac >> fs []
QED

(* The control block reads only k's 56 bytes, the register block and the instance's memory. *)
Theorem cb_frame[local]:
  cb p s M k r m /\ p.mem_size <= 2 ** 32 /\ (!x. in_rng k 56 x \/ in_rng r 128 x \/ in_rng m p.mem_size x ==> M' x = M x) ==> cb p s M' k r m
Proof
  rewrite_tac [cb_def, dw_def, add_assoc] >> TRY (CONV_TAC numLib.REDUCE_CONV) >> strip_tac >>
  `!c. c + 4 <= 56 ==> rd_mem M' (k + n2w c) 4 = rd_mem M (k + n2w c) 4` by
    (rpt strip_tac >> irule rd_keep >> qexists_tac `56` >> simp [] >> rpt strip_tac >>
     qpat_x_assum `!x. _ \/ _ \/ _ ==> M' x = M x` irule >> simp []) >>
  `!c. c + 4 <= 128 ==> rd_mem M' (r + n2w c) 4 = rd_mem M (r + n2w c) 4` by
    (rpt strip_tac >> irule rd_keep >> qexists_tac `128` >> simp [] >> rpt strip_tac >>
     qpat_x_assum `!x. _ \/ _ \/ _ ==> M' x = M x` irule >> simp []) >>
  `rd_mem M' k 4 = rd_mem M k 4` by
    (qpat_x_assum `!c. c + 4 <= 56 ==> _` (qspec_then `0` mp_tac) >> simp []) >>
  qpat_x_assum `!c. c + 4 <= 56 ==> _`
    (fn th => map_every (fn d => assume_tac (SIMP_RULE arith_ss [] (SPEC (numSyntax.term_of_int d) th)))
                        [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52]) >>
  asm_rewrite_tac [] >> rpt strip_tac
  >- (`rd_mem M' (r + n2w (8 * j)) 4 = rd_mem M (r + n2w (8 * j)) 4` by
        (qpat_x_assum `!c. c + 4 <= 128 ==> _` irule >> simp []) >>
      res_tac >> asm_rewrite_tac [])
  >- (`rd_mem M' (r + n2w (8 * j + 4)) 4 = rd_mem M (r + n2w (8 * j + 4)) 4` by
        (qpat_x_assum `!c. c + 4 <= 128 ==> _` irule >> simp []) >>
      res_tac >> asm_rewrite_tac [])
  >> `in_rng m p.mem_size (m + n2w j)` by (irule in_off >> fs []) >> res_tac >> asm_rewrite_tac []
QED

Theorem st_num_0[local]:
  st_num (x : status) = 0 <=> x = Running
Proof
  Cases_on `x` >> TRY (Cases_on `t`) >> simp [st_num_def]
QED

Theorem pc_split[local]:
  x < 2 ** 64 /\ n < 2 ** 32 ==>
  ((63 >< 32) (n2w x : word64) = (0w : word32) /\ w2n ((31 >< 0) (n2w x : word64) : word32) < n <=> x < n)
Proof
  strip_tac >> drule hi_n2w >> disch_then SUBST1_TAC >> rewrite_tac [lo_n2w] >>
  `x DIV 4294967296 < 4294967296` by fs [arithmeticTheory.DIV_LT_X] >>
  simp [wordsTheory.w2n_n2w, wordsTheory.n2w_11, arithmeticTheory.DIV_EQ_0] >>
  eq_tac >> strip_tac >>
  `x < 4294967296` by fs [] >> `x MOD 4294967296 = x` by (irule arithmeticTheory.LESS_MOD >> fs []) >> fs []
QED

Theorem bad_stop[local]:
  s.stat = Running /\ ~(s.pc < p.code_len) ==>
  (FST (step fo host p s w)).stat <> Running /\ (FST (step fo host p s w)).pc = s.pc /\ SND (step fo host p s w) = w
Proof
  rw [step_def]
QED

(* crun (C, t) (C', t') through the states ms, last first. *)
fun crun_chain [] = first_assum ACCEPT_TAC
  | crun_chain (m :: ms) =
      irule relationTheory.RTC_RTC >> qexists_tac m >> conj_tac >- crun_chain ms >> first_assum ACCEPT_TAC;

(* The function, called with k in a0: it returns to ra with the control block holding the state the machine stops in. *)
Theorem rv32_run_correct:
  prog_ok p /\ vp_ok vp /\ p.code_len < 2 ** 32 /\
  code_at t.mem base (rv32_img vp p) /\ zone base (4 * LENGTH (rv32_img vp p)) /\ LENGTH (rv32_img vp p) < 2 ** 18 /\
  t.pc = base /\ rx t A0 = k /\ A0 IN C /\ (1 >< 0) (rx t RA) = (0w : word2) /\
  cb p s t.mem k r m /\ lay_ok p base (LENGTH (rv32_img vp p)) k r m (rx t SP) ==>
  ?C' t'. crun (C, t) (C', t') /\ cb p (FST (run fo host (SUC s.fuel) p s w)) t'.mem k r m /\
    SND (run fo host (SUC s.fuel) p s (w : 'w)) = w /\ t'.pc = rx t RA /\ rx t' SP = rx t SP /\
    (!j. j < 13 ==> rx t' (EL j saved) = rx t (EL j saved)) /\ rx t' 3w = rx t 3w /\ rx t' 4w = rx t 4w /\
    (!x. ~own p k r m (rx t SP) x ==> t'.mem x = t.mem x)
Proof
  strip_tac >> strip_assume_tac img_subs >>
  `!xs ys zs. enter_code vp p.code_len = xs ++ ys ++ zs ==> sub_at (rv32_img vp p) (LENGTH xs) ys` by
    (rpt strip_tac >>
     `sub_at (rv32_img vp p) 0 (xs ++ ys ++ zs)` by
       (qpat_x_assum `enter_code _ _ = _` (SUBST1_TAC o SYM) >> rewrite_tac [img_subs]) >>
     drule sub_mid >> simp []) >>
  `sub_at (rv32_img vp p) 0 ([OpImm ADDI SP SP (-64w); Shift SRAI SP SP 0w] ++ sts SP 0 saved) /\
   sub_at (rv32_img vp p) 15 ([Load LW S1 A0 16w] ++ skip_jal BEQ S1 0w (jrel 17 84)) /\
   sub_at (rv32_img vp p) 18 ([Load LW A1 A0 40w; Load LW A3 A0 48w; Load LW A2 A0 8w; Load LW S1 A0 32w] ++ lds S1 0 (prs vp) ++
                 [Load LW T3 A0 0w; Load LW T4 A0 4w]) /\
   sub_at (rv32_img vp p) 40 (skip_jal BEQ T4 0w (jrel 41 48) ++ li32_code S1 (n2w p.code_len) ++ [Op SLTU S1 T3 S1] ++
                 skip_jal BNE S1 0w (jrel 46 48) ++ [Jal 0w (jrel 47 101)])` by
    (rpt conj_tac
     >- (qpat_assum `!xs ys zs. _` (qspecl_then [`[]`, `[OpImm ADDI SP SP (-64w); Shift SRAI SP SP 0w] ++ sts SP 0 saved`,
           `[Load LW S1 A0 16w] ++ skip_jal BEQ S1 0w (jrel 17 84) ++
            [Load LW A1 A0 40w; Load LW A3 A0 48w; Load LW A2 A0 8w; Load LW S1 A0 32w] ++ lds S1 0 (prs vp) ++
            [Load LW T3 A0 0w; Load LW T4 A0 4w] ++
            skip_jal BEQ T4 0w (jrel 41 48) ++ li32_code S1 (n2w p.code_len) ++ [Op SLTU S1 T3 S1] ++
            skip_jal BNE S1 0w (jrel 46 48) ++ [Jal 0w (jrel 47 101)]`] mp_tac) >>
         impl_tac >- simp [enter_code_def] >> simp [])
     >- (qpat_assum `!xs ys zs. _` (qspecl_then [`[OpImm ADDI SP SP (-64w); Shift SRAI SP SP 0w] ++ sts SP 0 saved`,
           `[Load LW S1 A0 16w] ++ skip_jal BEQ S1 0w (jrel 17 84)`,
           `[Load LW A1 A0 40w; Load LW A3 A0 48w; Load LW A2 A0 8w; Load LW S1 A0 32w] ++ lds S1 0 (prs vp) ++
            [Load LW T3 A0 0w; Load LW T4 A0 4w] ++
            skip_jal BEQ T4 0w (jrel 41 48) ++ li32_code S1 (n2w p.code_len) ++ [Op SLTU S1 T3 S1] ++
            skip_jal BNE S1 0w (jrel 46 48) ++ [Jal 0w (jrel 47 101)]`] mp_tac) >>
         impl_tac >- simp [enter_code_def] >> simp [sts_def, saved_def])
     >- (qpat_assum `!xs ys zs. _` (qspecl_then [`[OpImm ADDI SP SP (-64w); Shift SRAI SP SP 0w] ++ sts SP 0 saved ++
            [Load LW S1 A0 16w] ++ skip_jal BEQ S1 0w (jrel 17 84)`,
           `[Load LW A1 A0 40w; Load LW A3 A0 48w; Load LW A2 A0 8w; Load LW S1 A0 32w] ++ lds S1 0 (prs vp) ++
            [Load LW T3 A0 0w; Load LW T4 A0 4w]`,
           `skip_jal BEQ T4 0w (jrel 41 48) ++ li32_code S1 (n2w p.code_len) ++ [Op SLTU S1 T3 S1] ++
            skip_jal BNE S1 0w (jrel 46 48) ++ [Jal 0w (jrel 47 101)]`] mp_tac) >>
         impl_tac >- simp [enter_code_def] >> simp [sts_def, saved_def, skip_jal_def])
     >> qpat_assum `!xs ys zs. _` (qspecl_then [`[OpImm ADDI SP SP (-64w); Shift SRAI SP SP 0w] ++ sts SP 0 saved ++
            [Load LW S1 A0 16w] ++ skip_jal BEQ S1 0w (jrel 17 84) ++
            [Load LW A1 A0 40w; Load LW A3 A0 48w; Load LW A2 A0 8w; Load LW S1 A0 32w] ++ lds S1 0 (prs vp) ++
            [Load LW T3 A0 0w; Load LW T4 A0 4w]`,
           `skip_jal BEQ T4 0w (jrel 41 48) ++ li32_code S1 (n2w p.code_len) ++ [Op SLTU S1 T3 S1] ++
            skip_jal BNE S1 0w (jrel 46 48) ++ [Jal 0w (jrel 47 101)]`, `[]`] mp_tac) >>
     impl_tac >- simp [enter_code_def] >> simp [sts_def, saved_def, skip_jal_def, lds_def, prs_def]) >>
  `101 < LENGTH (rv32_img vp p)` by simp [img_len, rloc_def] >>
  qabbrev_tac `img = rv32_img vp p` >> qabbrev_tac `sp = rx t SP` >>
  `t.pc = at base 0` by simp [at_def] >>
  qabbrev_tac `R = \x. ~own p k r m sp x` >>
  qabbrev_tac `R' = \x. ~in_rng k 56 x /\ ~in_rng r 128 x /\ ~in_rng m p.mem_size x` >>
  qpat_x_assum `lay_ok _ _ _ _ _ _ _` (fn th => assume_tac th >> map_every assume_tac (CONJUNCTS (REWRITE_RULE [lay_ok_def] th))) >>
  `!x. in_rng base (4 * LENGTH img) x ==> R x /\ R' x` by
    (rpt strip_tac >> fs [Abbr `R`, Abbr `R'`, own_def, apart_def] >> metis_tac []) >>
  `!M. code_at M base img ==> img_ok R M base img /\ img_ok R' M base img` by
    (rpt strip_tac >> simp [img_ok_def, code_in_def] >> rpt strip_tac >>
     `in_rng base (4 * LENGTH img) (base + n2w k')` by (irule in_off >> fs []) >> metis_tac []) >>
  `!x. in_rng (sp - 64w) 64 x ==> ~R x /\ R' x` by
    (rpt strip_tac >> fs [Abbr `R`, Abbr `R'`, own_def, apart_def] >> metis_tac []) >>
  `!x. R x ==> R' x` by simp [Abbr `R`, Abbr `R'`, own_def] >>
  `!x. R' x ==> ~in_rng k 56 x /\ ~in_rng r 128 x /\ ~in_rng m p.mem_size x` by simp [Abbr `R'`] >>
  `img_ok R t.mem base img` by metis_tac [] >>
  (* 0: the frame *)
  `rx t SP = sp` by simp [Abbr `sp`] >>
  mp_tac frame_correct >> impl_tac >- (asm_rewrite_tac [] >> metis_tac []) >>
  disch_then (qx_choosel_then [`C1`, `t1`] strip_assume_tac) >>
  qpat_x_assum `rx t SP = sp` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  `rx t1 A0 = k /\ A0 IN C1 /\ code_at t1.mem base img` by (fs [img_ok_def] >> metis_tac []) >>
  `!x. in_rng k 56 x \/ in_rng r 128 x \/ in_rng m p.mem_size x ==> t1.mem x = t.mem x` by
    (rpt strip_tac >> first_x_assum irule >> metis_tac [apart_in, apart_sym]) >>
  `cb p s t1.mem k r m` by
    (irule cb_frame >> conj_tac >- fs [] >> qexists_tac `t.mem` >> asm_rewrite_tac []) >>
  (* 15: the status *)
  mp_tac (Q.INST [`R` |-> `R'`, `t` |-> `t1`, `C` |-> `C1`] status_correct) >> impl_tac
  >- (asm_rewrite_tac [] >> rpt conj_tac >- metis_tac [] >- simp [] >>
      qpat_x_assum `!c. c <= 56 ==> nov k _` (qspec_then `16` mp_tac) >> simp []) >>
  disch_then (qx_choosel_then [`C2`, `t2`] strip_assume_tac) >>
  `rd_mem t1.mem (k + 16w) 4 = n2w (st_num s.stat)` by
    (qpat_x_assum `cb p s t1.mem k r m` mp_tac >> simp [cb_def, dw_def, n2w_lo_hi, st_num_small]) >>
  `rx t2 SP = sp - 64w /\ rx t2 A0 = k /\ A0 IN C2 /\ t2.mem = t1.mem` by fs [] >>
  `!j. j < 13 ==> rd_mem t2.mem (rx t2 SP + n2w (4 * j)) 4 = rx t (EL j saved)` by fs [] >>
  `naturally_aligned (sp - 64w) 4` by fs [imms] >>
  `(1 >< 0) (rx t (EL 0 saved)) = (0w : word2)` by (qpat_assum `(1 >< 0) (rx t RA) = _` mp_tac >> simp [saved_def]) >>
  `(n2w (st_num s.stat) = (0w : word32)) <=> s.stat = Running` by
    (rewrite_tac [GSYM st_num_0] >> `st_num s.stat < 2 ** 32` by rewrite_tac [st_num_small] >> fs [wordsTheory.n2w_11]) >>
  `t2.pc = if s.stat = Running then at base 18 else at base 84` by
    (qpat_x_assum `t2.pc = _` mp_tac >> asm_rewrite_tac []) >>
  `!j. j < 13 ==> rd_mem t1.mem (sp - 64w + n2w (4 * j)) 4 = rx t (EL j saved)` by fs [] >>
  `!x. ~in_rng (sp - 64w) 64 x ==> t1.mem x = t.mem x` by fs [] >>
  `s.pc < 2 ** 64` by fs [cb_def] >>
  `!c. c + 4 <= 56 ==> rd_mem t1.mem (k + n2w c) 4 = rd_mem t.mem (k + n2w c) 4` by
    (rpt strip_tac >> irule rd_keep >> qexists_tac `56` >> simp []) >>
  qpat_x_assum `cb p s t.mem k r m` (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [cb_def, dw_def, add_assoc] th)) >>
  reverse (Cases_on `s.stat = Running`)
  >- ((* not running: straight out *)
  `t2.pc = at base 84` by (qpat_x_assum `t2.pc = if _ then _ else _` mp_tac >> asm_rewrite_tac []) >>
  mp_tac (Q.INST [`R` |-> `R'`, `t` |-> `t2`, `C` |-> `C2`, `sv` |-> `\j. rx t (EL j saved)`] ret_correct) >> impl_tac
  >- (asm_rewrite_tac [] >> simp [] >> qpat_x_assum `(1 >< 0) (rx t (EL 0 saved)) = _` mp_tac >> simp []) >>
  disch_then (qx_choosel_then [`C3`, `t3`] strip_assume_tac) >>
  qexistsl_tac [`C3`, `t3`] >> `run fo host (SUC s.fuel) p s w = (s, w)` by simp [run_stopped] >>
  asm_rewrite_tac [] >> rpt conj_tac
  >- (irule relationTheory.RTC_RTC >> qexists_tac `(C1, t1)` >> asm_rewrite_tac [] >>
      irule relationTheory.RTC_RTC >> qexists_tac `(C2, t2)` >> asm_rewrite_tac [])
  >- simp [saved_def]
  >- simp []
  >- (rpt strip_tac >> qpat_x_assum `!j. j < 13 ==> rx t3 _ = _` drule >> simp [])
  >- (qpat_x_assum `!x. x <> 2w /\ ~MEM x saved ==> rx t3 x = _` (qspec_then `3w` mp_tac) >>
      qpat_x_assum `!r. r <> 1w ==> rx t2 r = _` (qspec_then `3w` mp_tac) >>
      qpat_x_assum `!r. r <> 2w ==> rx t1 r = _` (qspec_then `3w` mp_tac) >> simp [saved_def])
  >- (qpat_x_assum `!x. x <> 2w /\ ~MEM x saved ==> rx t3 x = _` (qspec_then `4w` mp_tac) >>
      qpat_x_assum `!r. r <> 1w ==> rx t2 r = _` (qspec_then `4w` mp_tac) >>
      qpat_x_assum `!r. r <> 2w ==> rx t1 r = _` (qspec_then `4w` mp_tac) >> simp [saved_def])
  >> rpt strip_tac >> qpat_x_assum `!x. ~in_rng (sp - 64w) 64 x ==> _` irule >> fs [own_def]) >>
  (* running: 18, the VM's state into the registers *)
  `t2.pc = at base 18` by fs [] >>
  `cb p s t2.mem (rx t2 A0) r m /\ lay_ok p base (LENGTH img) (rx t2 A0) r m sp /\ img_ok R' t2.mem base img` by
    (asm_rewrite_tac [] >> metis_tac []) >>
  mp_tac (Q.INST [`R` |-> `R'`, `t` |-> `t2`, `C` |-> `C2`, `len` |-> `LENGTH img`] loads_correct) >> impl_tac
  >- (asm_rewrite_tac [] >> metis_tac []) >>
  disch_then (qx_choosel_then [`C3`, `t3`] strip_assume_tac) >>
  qpat_x_assum `vrel _ _ _ _ _ (C3, t3)` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
  qmatch_asmsub_abbrev_tac `vrel vp KP R' p s (C3, t3)` >>
  `t3.mem = t1.mem /\ img_ok R' t3.mem base img` by (asm_rewrite_tac [] >> metis_tac []) >>
  `!c. c + 4 <= 56 ==> SND KP c = rd_mem t.mem (k + n2w c) 4` by
    (rpt strip_tac >> simp [Abbr `KP`] >> asm_rewrite_tac [] >> first_x_assum irule >> asm_rewrite_tac []) >>
  `!x. kr x ==> FST KP x = rx t3 x` by simp [Abbr `KP`] >>
  (* 40: the pc against the code's length *)
  mp_tac (Q.INST [`R` |-> `R'`, `t` |-> `t3`, `C` |-> `C3`, `kp` |-> `KP`, `n` |-> `p.code_len`] check_correct) >> impl_tac
  >- asm_rewrite_tac [] >>
  disch_then (qx_choosel_then [`C4`, `t4`] strip_assume_tac) >>
  `img_ok R' t4.mem base img` by metis_tac [] >>
  `(63 >< 32) (n2w s.pc : word64) = (0w : word32) /\ w2n ((31 >< 0) (n2w s.pc : word64) : word32) < p.code_len <=>
   s.pc < p.code_len` by (irule pc_split >> asm_rewrite_tac []) >>
  `t4.pc = if s.pc < p.code_len then at base 101 else at base 48` by
    (qpat_x_assum `t4.pc = _` mp_tac >> asm_rewrite_tac []) >>
  `?C6 t6. crun (C4, t4) (C6, t6) /\ (!x. R' x ==> t6.mem x = t4.mem x) /\
     arrive vp KP R' p base (rloc vp p) 62 (FST (run fo host (SUC s.fuel) p s w)) (C6, t6) /\
     SND (run fo host (SUC s.fuel) p s w) = w /\
     ((63 >< 32) (n2w (FST (run fo host (SUC s.fuel) p s w)).pc : word64) : word32) = (63 >< 32) (n2w s.pc : word64) /\
     (FST (run fo host (SUC s.fuel) p s w)).stat <> Running /\ (FST (run fo host (SUC s.fuel) p s w)).pc < 2 ** 64` by
    (Cases_on `s.pc < p.code_len`
     >- ((* 101: the table, then the blocks *)
         `t4.pc = at base 101` by (qpat_x_assum `t4.pc = if _ then _ else _` mp_tac >> asm_rewrite_tac []) >>
         `sub_at img 101 (jump_code p.code_len (rloc vp p) 101 62) /\ 62 < LENGTH img` by
           (qpat_assum `laid _ _ _ _ _ _` mp_tac >> rewrite_tac [laid_def] >> strip_tac >> asm_rewrite_tac []) >>
         `!j. j < p.code_len ==> rloc vp p j < LENGTH img` by
           (rpt strip_tac >>
            qpat_assum `laid _ _ _ _ _ _` (fn th => irule (MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] laid_loc) th)) >>
            asm_rewrite_tac []) >>
         mp_tac (Q.INST [`R` |-> `R'`, `t` |-> `t4`, `C` |-> `C4`, `kp` |-> `KP`, `n` |-> `p.code_len`, `J` |-> `101`,
                         `L` |-> `62`, `loc` |-> `rloc vp p`] jump_correct) >> impl_tac
         >- asm_rewrite_tac [] >>
         disch_then (qx_choosel_then [`C5`, `t5`] strip_assume_tac) >>
         `w2n ((31 >< 0) (n2w s.pc : word64) : word32) = s.pc` by
           (rewrite_tac [lo_n2w, wordsTheory.w2n_n2w, wordsTheory.dimword_32] >> irule arithmeticTheory.LESS_MOD >>
            qpat_x_assum `s.pc < p.code_len` mp_tac >> qpat_x_assum `p.code_len < 2 ** 32` mp_tac >> simp []) >>
         `(63 >< 32) (n2w s.pc : word64) = (0w : word32)` by
           (qpat_assum `_ /\ _ <=> s.pc < p.code_len` (fn th => qpat_assum `s.pc < p.code_len`
              (fn th2 => strip_assume_tac (EQ_MP (SYM th) th2)))) >>
         `t5.pc = at base (rloc vp p s.pc)` by (qpat_x_assum `if _ then _ else _` mp_tac >> asm_rewrite_tac []) >>
         `img_ok R' t5.mem base img` by (irule img_agree >> qexists_tac `t4.mem` >> asm_rewrite_tac []) >>
         `arrive vp KP R' p base (rloc vp p) 62 s (C5, t5)` by asm_rewrite_tac [arrive_def] >>
         mp_tac (Q.SPECL [`SUC s.fuel`, `s`, `C5`, `t5`]
                   (Q.INST [`R` |-> `R'`, `kp` |-> `KP`, `loc` |-> `rloc vp p`, `L` |-> `62`, `J` |-> `101`] loop_correct)) >>
         impl_tac >- asm_rewrite_tac [DECIDE ``n < SUC n``] >>
         disch_then (qx_choosel_then [`C6`, `t6`] strip_assume_tac) >>
         qexistsl_tac [`C6`, `t6`] >> asm_rewrite_tac [] >> rpt conj_tac
         >- (irule relationTheory.RTC_RTC >> qexists_tac `(C5, t5)` >> asm_rewrite_tac [])
         >- (rpt strip_tac >> res_tac >> asm_rewrite_tac [])
         >- (qspecl_then [`SUC s.fuel`, `s`, `w`] strip_assume_tac run_pc
             >- asm_rewrite_tac [] >>
             `(FST (run fo host (SUC s.fuel) p s w)).pc < 2 ** 32 /\ s.pc < 2 ** 32` by
               (rpt (qpat_x_assum `_ < p.code_len` mp_tac) >> qpat_x_assum `p.code_len < 2 ** 32` mp_tac >> simp []) >>
             qspec_then `(FST (run fo host (SUC s.fuel) p s w)).pc` mp_tac (GEN_ALL n2w_lo_hi) >>
             qspec_then `s.pc` mp_tac (GEN_ALL n2w_lo_hi) >> asm_rewrite_tac [] >> rpt strip_tac >> asm_rewrite_tac [])
         >- (qspecl_then [`s.fuel`, `s`, `w`] mp_tac termination_le >> simp [])
         >> qspecl_then [`SUC s.fuel`, `s`, `w`] strip_assume_tac run_pc >> asm_rewrite_tac []
         >> rpt (qpat_x_assum `_ < p.code_len` mp_tac) >> qpat_x_assum `p.code_len < 2 ** 32` mp_tac >> simp [])
     >> (* 48: a pc outside the code *)
     `t4.pc = at base 48` by (qpat_x_assum `t4.pc = if _ then _ else _` mp_tac >> asm_rewrite_tac []) >>
     `SND KP 0 = n2w s.pc` by
       (qpat_x_assum `!c. c + 4 <= 56 ==> SND KP c = _` (qspec_then `0` mp_tac) >> simp [] >> simp [lo_n2w]) >>
     mp_tac (Q.INST [`R` |-> `R'`, `t` |-> `t4`, `C` |-> `C4`, `kp` |-> `KP`, `loc` |-> `rloc vp p`] bad_entry) >>
     impl_tac >- (asm_rewrite_tac [] >> qpat_x_assum `101 < LENGTH img` mp_tac >> simp []) >>
     disch_then (qx_choosel_then [`C5`, `t5`] strip_assume_tac) >>
     qspecl_then [`fo`, `host`, `w`] mp_tac (Q.GENL [`fo`, `host`, `w`] bad_stop) >> impl_tac >- asm_rewrite_tac [] >>
     Cases_on `step fo host p s w` >> simp [] >> strip_tac >>
     `run fo host (SUC s.fuel) p s w = (q, w)` by fs [run_def, run_stopped] >>
     qexistsl_tac [`C5`, `t5`] >> fs []) >>
  qabbrev_tac `s' = FST (run fo host (SUC s.fuel) p s w)` >>
  (* 62: out *)
  qpat_x_assum `arrive _ _ _ _ _ _ _ s' _` (strip_assume_tac o REWRITE_RULE [arrive_def]) >>
  qpat_x_assum `if s'.stat = Running then _ else _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
  `!x. kr x ==> rx t6 x = rx t3 x` by
    (qpat_x_assum `vrel vp KP R' p s' (C6, t6)` (strip_assume_tac o REWRITE_RULE [vrel_def]) >> rpt strip_tac >>
     res_tac >> asm_rewrite_tac [] >> simp [Abbr `KP`]) >>
  `!x. x <> A1 /\ x <> A2 /\ x <> A3 /\ x <> S1 /\ x <> T3 /\ x <> T4 /\ fixed x ==> rx t3 x = rx t2 x` by
    (rpt strip_tac >> qpat_x_assum `!x. x <> 11w /\ _ ==> rx t3 x = rx t2 x` irule >> asm_rewrite_tac [] >>
     strip_tac >> qpat_assum `vp_ok vp` (fn th => strip_assume_tac (MATCH_MP prs_ok th)) >> res_tac) >>
  `rx t6 A0 = k /\ rx t6 SP = sp - 64w /\ rx t6 3w = rx t 3w /\ rx t6 4w = rx t 4w` by
    (qpat_assum `!x. kr x ==> rx t6 x = _` (fn th => map_every (fn r => assume_tac (SIMP_RULE (srw_ss()) [kr_def] (SPEC r th)))
       [``10w : word5``, ``2w : word5``, ``3w : word5``, ``4w : word5``]) >>
     qpat_assum `!x. x <> A1 /\ _ ==> rx t3 x = _` (fn th => map_every (fn r => assume_tac (SIMP_RULE (srw_ss()) [fixed_def] (SPEC r th)))
       [``10w : word5``, ``2w : word5``, ``3w : word5``, ``4w : word5``]) >>
     qpat_assum `!r. r <> 1w ==> rx t2 r = _` (fn th => map_every (fn r => assume_tac (SIMP_RULE (srw_ss()) [] (SPEC r th)))
       [``3w : word5``, ``4w : word5``]) >>
     qpat_assum `!r. r <> 2w ==> rx t1 r = _` (fn th => map_every (fn r => assume_tac (SIMP_RULE (srw_ss()) [] (SPEC r th)))
       [``3w : word5``, ``4w : word5``]) >>
     asm_rewrite_tac []) >>
  `img_ok R' t6.mem base img` by (irule img_agree >> qexists_tac `t4.mem` >> asm_rewrite_tac []) >>
  mp_tac (Q.INST [`R` |-> `R'`, `t` |-> `t6`, `C` |-> `C6`, `kp` |-> `KP`, `s` |-> `s'`] leave_correct) >> impl_tac
  >- (`st_num s.stat < 2 ** 32` by rewrite_tac [st_num_small] >>
      `p.mem_size < 2 ** 32` by (qpat_x_assum `p.mem_size < 2 ** 31` mp_tac >> simp []) >>
      qpat_assum `st_num s.stat < 2 ** 32` (assume_tac o MATCH_MP n2w_lo_hi) >>
      qpat_assum `p.mem_size < 2 ** 32` (assume_tac o MATCH_MP n2w_lo_hi) >>
      qpat_assum `!c. c + 4 <= 56 ==> SND KP c = _` (fn th => map_every (fn n => assume_tac (SIMP_RULE arith_ss [] (SPEC (numSyntax.term_of_int n) th)))
        [4, 20, 32, 36, 40, 44, 48, 52]) >>
      qpat_assum `!x. kr x ==> FST KP x = _` (fn th => assume_tac (SIMP_RULE (srw_ss()) [kr_def] (SPEC ``11w : word5`` th))) >>
      asm_rewrite_tac [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      RULE_ASSUM_TAC (CONV_RULE (TRY_CONV numLib.REDUCE_CONV)) >>
      sel_rw [``rd_mem M x 4``, ``SND f c``, ``FST f x``, ``rx a b``, ``(h >< l) (w : 'a word) : 'b word``] [w2w_lo, lo_n2w]) >>
  disch_then (qx_choosel_then [`C7`, `t7`] strip_assume_tac) >>
  (* 84: back to the caller *)
  qpat_assum `rx t6 A0 = k` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  `!x. R' x ==> t7.mem x = t1.mem x` by
    (rpt strip_tac >>
     `~in_rng k 56 x /\ ~in_rng r 128 x` by (qpat_assum `!x. R' x ==> ~in_rng k 56 x /\ _` drule >> simp []) >>
     `t7.mem x = t6.mem x` by (qpat_assum `!x. ~in_rng k 56 x /\ ~in_rng r 128 x ==> t7.mem x = _` irule >> asm_rewrite_tac []) >>
     `t6.mem x = t4.mem x` by (qpat_assum `!x. R' x ==> t6.mem x = t4.mem x` irule >> asm_rewrite_tac []) >>
     asm_rewrite_tac []) >>
  `!x. in_rng (sp - 64w) 64 x ==> t7.mem x = t1.mem x` by
    (rpt strip_tac >> qpat_assum `!x. R' x ==> t7.mem x = _` irule >>
     qpat_assum `!x. in_rng (sp - 64w) 64 x ==> ~R x /\ R' x` drule >> simp []) >>
  `rx t7 SP = sp - 64w` by (qpat_assum `!x. x <> 1w ==> rx t7 x = rx t6 x` (qspec_then `2w` mp_tac) >> asm_rewrite_tac [] >> simp []) >>
  mp_tac (Q.INST [`R` |-> `R'`, `t` |-> `t7`, `C` |-> `C7`, `sv` |-> `\j. rx t (EL j saved)`] ret_correct) >> impl_tac
  >- (asm_rewrite_tac [] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      TRY (irule img_agree >> qexists_tac `t6.mem` >> asm_rewrite_tac [] >> rpt strip_tac >>
           qpat_assum `!x. ~in_rng k 56 x /\ ~in_rng r 128 x ==> t7.mem x = _` irule >>
           qpat_assum `!x. R' x ==> ~in_rng k 56 x /\ _` drule >> simp [] >> NO_TAC) >>
      TRY (rpt strip_tac >> BETA_TAC >>
           `rd_mem t7.mem (sp - 64w + n2w (4 * j)) 4 = rd_mem t1.mem (sp - 64w + n2w (4 * j)) 4` by
             (irule rd_keep >> qexists_tac `64` >> asm_rewrite_tac [] >> simp []) >>
           asm_rewrite_tac [] >> qpat_assum `!j. j < 13 ==> rd_mem t1.mem _ _ = _` irule >> asm_rewrite_tac [] >> NO_TAC) >>
      simp [saved_def] >> qpat_assum `(1 >< 0) (rx t RA) = _` ACCEPT_TAC) >>
  disch_then (qx_choosel_then [`C8`, `t8`] strip_assume_tac) >>
  qexistsl_tac [`C8`, `t8`] >> rpt conj_tac
  >- crun_chain [`(C7, t7)`, `(C6, t6)`, `(C4, t4)`, `(C3, t3)`, `(C2, t2)`, `(C1, t1)`]
  >- asm_rewrite_tac []
  >- (asm_rewrite_tac [] >> simp [saved_def])
  >- (asm_rewrite_tac [] >> simp [])
  >- (rpt strip_tac >> qpat_assum `!j. j < 13 ==> rx t8 _ = _` drule >> simp [])
  >- (qpat_assum `!x. x <> 2w /\ ~MEM x saved ==> rx t8 x = _` (qspec_then `3w` mp_tac) >>
      qpat_assum `!x. x <> 1w ==> rx t7 x = _` (qspec_then `3w` mp_tac) >> simp [saved_def] >> asm_rewrite_tac [])
  >- (qpat_assum `!x. x <> 2w /\ ~MEM x saved ==> rx t8 x = _` (qspec_then `4w` mp_tac) >>
      qpat_assum `!x. x <> 1w ==> rx t7 x = _` (qspec_then `4w` mp_tac) >> simp [saved_def] >> asm_rewrite_tac [])
  >> rpt strip_tac >>
  `R x` by simp [Abbr `R`] >>
  `t7.mem x = t1.mem x` by (qpat_assum `!x. R' x ==> t7.mem x = _` irule >> qpat_assum `!x. R x ==> R' x` irule >> asm_rewrite_tac []) >>
  `t1.mem x = t.mem x` by (qpat_assum `!x. ~in_rng (sp - 64w) 64 x ==> t1.mem x = _` irule >> fs [own_def]) >>
  asm_rewrite_tac []
QED
