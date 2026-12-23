(* Backend MIPS64 (docs/design/translator-mips64.md): m64_words in the operations CakeML's translator takes, for a program to run.

   menc encodes the instructions the code uses as sums of shifted fields, and menc_forms says it is enc on each of them. The
   ..._ml theorems restate the definitions that use integers, bit fields, GENLIST over EL, or EL. f_words is m64_words with the
   program's instructions given by a function, as nftr/ reads them from the file (f_words_thm). *)
Theory m64Emit
Ancestors
  list rich_list machine ntl integer_word m64Step m64Ops m64Data m64Ins m64Block m64Code m64Run
Libs
  wordsLib blastLib

Overload mfetch = ``machine$fetch``

(* ---- The encoding ---- *)

(* A register instruction: rs, rt, rd, the shift amount and the function field. *)
Definition rr_def:
  rr (rs : word5) (rt : word5) (rd : word5) (sa : word5) (f : num) : word32 =
    (w2w rs << 21) || (w2w rt << 16) || (w2w rd << 11) || (w2w sa << 6) || n2w f
End

(* An immediate instruction: the opcode, rs, rt and the immediate. *)
Definition ii_def:
  ii (op : num) (rs : word5) (rt : word5) (imm : word16) : word32 = (n2w op << 26) || (w2w rs << 21) || (w2w rt << 16) || w2w imm
End

Definition menc_def:
  menc i =
    case i of
    | Shift (SLL (rt, rd, sa)) => rr 0w rt rd sa 0
    | Shift (DSLL (rt, rd, sa)) => rr 0w rt rd sa 56
    | Shift (DSRL (rt, rd, sa)) => rr 0w rt rd sa 58
    | Shift (DSRA (rt, rd, sa)) => rr 0w rt rd sa 59
    | Shift (DSLL32 (rt, rd, sa)) => rr 0w rt rd sa 60
    | Shift (DSRL32 (rt, rd, sa)) => rr 0w rt rd sa 62
    | Shift (DSRA32 (rt, rd, sa)) => rr 0w rt rd sa 63
    | Shift (DSLLV (rs, rt, rd)) => rr rs rt rd 0w 20
    | Shift (DSRLV (rs, rt, rd)) => rr rs rt rd 0w 22
    | Shift (DSRAV (rs, rt, rd)) => rr rs rt rd 0w 23
    | ArithR (DADDU (rs, rt, rd)) => rr rs rt rd 0w 45
    | ArithR (DSUBU (rs, rt, rd)) => rr rs rt rd 0w 47
    | ArithR (AND (rs, rt, rd)) => rr rs rt rd 0w 36
    | ArithR (OR (rs, rt, rd)) => rr rs rt rd 0w 37
    | ArithR (XOR (rs, rt, rd)) => rr rs rt rd 0w 38
    | ArithR (NOR (rs, rt, rd)) => rr rs rt rd 0w 39
    | ArithR (SLT (rs, rt, rd)) => rr rs rt rd 0w 42
    | ArithR (SLTU (rs, rt, rd)) => rr rs rt rd 0w 43
    | ArithR (MOVN (rs, rt, rd)) => rr rs rt rd 0w 11
    | MultDiv (DMULTU (rs, rt)) => rr rs rt 0w 0w 29
    | MultDiv (MFHI rd) => rr 0w 0w rd 0w 16
    | MultDiv (MFLO rd) => rr 0w 0w rd 0w 18
    | Branch (JR rs) => rr rs 0w 0w 0w 8
    | Branch (JALR (rs, rd)) => rr rs 0w rd 0w 9
    | ArithI (DADDIU (rs, rt, imm)) => ii 25 rs rt imm
    | ArithI (SLTIU (rs, rt, imm)) => ii 11 rs rt imm
    | ArithI (ANDI (rs, rt, imm)) => ii 12 rs rt imm
    | ArithI (ORI (rs, rt, imm)) => ii 13 rs rt imm
    | ArithI (XORI (rs, rt, imm)) => ii 14 rs rt imm
    | ArithI (LUI (rt, imm)) => ii 15 0w rt imm
    | Load (LD (b, rt, off)) => ii 55 b rt off
    | Load (LWU (b, rt, off)) => ii 39 b rt off
    | Store (SD (b, rt, off)) => ii 63 b rt off
    | Branch (BEQ (rs, rt, off)) => ii 4 rs rt off
    | Branch (BNE (rs, rt, off)) => ii 5 rs rt off
    | _ => 0w
End

val enc_rw = [enc_def, mipsTheory.Encode_def, mipsTheory.form1_def, mipsTheory.form2_def, mipsTheory.form3_def,
              mipsTheory.form4_def, mipsTheory.form5_def, mipsTheory.form6_def, menc_def, rr_def, ii_def];

Theorem menc_forms:
  menc (Shift (SLL (a, b, c))) = enc (Shift (SLL (a, b, c))) /\
  menc (Shift (DSLL (a, b, c))) = enc (Shift (DSLL (a, b, c))) /\
  menc (Shift (DSRL (a, b, c))) = enc (Shift (DSRL (a, b, c))) /\
  menc (Shift (DSRA (a, b, c))) = enc (Shift (DSRA (a, b, c))) /\
  menc (Shift (DSLL32 (a, b, c))) = enc (Shift (DSLL32 (a, b, c))) /\
  menc (Shift (DSRL32 (a, b, c))) = enc (Shift (DSRL32 (a, b, c))) /\
  menc (Shift (DSRA32 (a, b, c))) = enc (Shift (DSRA32 (a, b, c))) /\
  menc (Shift (DSLLV (a, b, c))) = enc (Shift (DSLLV (a, b, c))) /\
  menc (Shift (DSRLV (a, b, c))) = enc (Shift (DSRLV (a, b, c))) /\
  menc (Shift (DSRAV (a, b, c))) = enc (Shift (DSRAV (a, b, c))) /\
  menc (ArithR (DADDU (a, b, c))) = enc (ArithR (DADDU (a, b, c))) /\
  menc (ArithR (DSUBU (a, b, c))) = enc (ArithR (DSUBU (a, b, c))) /\
  menc (ArithR (AND (a, b, c))) = enc (ArithR (AND (a, b, c))) /\
  menc (ArithR (OR (a, b, c))) = enc (ArithR (OR (a, b, c))) /\
  menc (ArithR (XOR (a, b, c))) = enc (ArithR (XOR (a, b, c))) /\
  menc (ArithR (NOR (a, b, c))) = enc (ArithR (NOR (a, b, c))) /\
  menc (ArithR (SLT (a, b, c))) = enc (ArithR (SLT (a, b, c))) /\
  menc (ArithR (SLTU (a, b, c))) = enc (ArithR (SLTU (a, b, c))) /\
  menc (ArithR (MOVN (a, b, c))) = enc (ArithR (MOVN (a, b, c))) /\
  menc (MultDiv (DMULTU (a, b))) = enc (MultDiv (DMULTU (a, b))) /\
  menc (MultDiv (MFHI a)) = enc (MultDiv (MFHI a)) /\
  menc (MultDiv (MFLO a)) = enc (MultDiv (MFLO a)) /\
  menc (Branch (JR a)) = enc (Branch (JR a)) /\
  menc (Branch (JALR (a, b))) = enc (Branch (JALR (a, b))) /\
  menc (ArithI (DADDIU (a, b, k))) = enc (ArithI (DADDIU (a, b, k))) /\
  menc (ArithI (SLTIU (a, b, k))) = enc (ArithI (SLTIU (a, b, k))) /\
  menc (ArithI (ANDI (a, b, k))) = enc (ArithI (ANDI (a, b, k))) /\
  menc (ArithI (ORI (a, b, k))) = enc (ArithI (ORI (a, b, k))) /\
  menc (ArithI (XORI (a, b, k))) = enc (ArithI (XORI (a, b, k))) /\
  menc (ArithI (LUI (a, k))) = enc (ArithI (LUI (a, k))) /\
  menc (Load (LD (a, b, k))) = enc (Load (LD (a, b, k))) /\
  menc (Load (LWU (a, b, k))) = enc (Load (LWU (a, b, k))) /\
  menc (Store (SD (a, b, k))) = enc (Store (SD (a, b, k))) /\
  menc (Branch (BEQ (a, b, k))) = enc (Branch (BEQ (a, b, k))) /\
  menc (Branch (BNE (a, b, k))) = enc (Branch (BNE (a, b, k)))
Proof
  rpt conj_tac >> simp_tac (srw_ss()) enc_rw >> BBLAST_TAC
QED

Theorem nop_menc[local]:
  menc nop = enc nop
Proof
  rewrite_tac [nop_def, menc_forms]
QED

(* Code the encoder takes as enc does. *)
Definition same_def:
  same c <=> MAP menc c = MAP enc c
End

Theorem same_simps[local]:
  same [] /\ (same (x :: c) <=> menc x = enc x /\ same c) /\ (same (c1 ++ c2) <=> same c1 /\ same c2)
Proof
  rw [same_def] >> eq_tac >> rw [] >> fs [listTheory.MAP_EQ_APPEND] >>
  imp_res_tac listTheory.LENGTH_MAP >> fs [] >> metis_tac [listTheory.APPEND_LENGTH_EQ, listTheory.LENGTH_MAP]
QED

val same_ss = [same_simps, menc_forms, nop_menc, b_to_def, li_code_def];

Theorem same_lds[local]:
  !rs q. same (lds b q rs) /\ same (sds b q rs)
Proof
  Induct >> simp ([lds_cons, sds_cons] @ same_ss) >> simp [lds_def, sds_def]
QED

Theorem same_shared:
  same (shared n)
Proof
  simp ([shared_def, enter_code_def, status_code_def, reload_code_def, dispatch_code_def, step_code_def, leave_code_def,
         same_lds] @ same_ss)
QED

Theorem same_body[local]:
  body ins = SOME c ==> (!wd a b imm. ins <> Load wd a b imm) ==> same c
Proof
  Cases_on `ins` >> simp [body_def] >> rw [] >>
  TRY (rename1 `ext_code f _ _` >> Cases_on `f`) >> TRY (rename1 `alu_code f _ _ _` >> Cases_on `f` >> fs [alu_code_def] >> rw []) >>
  simp ([ext_code_def, mov_code_def, sel_code_def] @ same_ss)
QED

Theorem same_block:
  same (block l hs p h i)
Proof
  simp [block_def] >> Cases_on `mfetch p i` >> simp ([stub_def] @ same_ss) >>
  rename1 `nat_ok _ _ ins` >> IF_CASES_TAC >> simp ([stub_def, fuel_code_def] @ same_ss) >>
  Cases_on `ins` >> fs [nat_ok_def, ins_code_def] >> simp same_ss >>
  BasicProvers.TOP_CASE_TAC >> simp same_ss >> drule same_body >> simp []
QED

(* ---- The code, restated ---- *)

Theorem boff_ml:
  boff h t = if h + 1 <= t then n2w (t - (h + 1)) else 0w - n2w ((h + 1) - t)
Proof
  Cases_on `h + 1 <= t` >> asm_rewrite_tac [boff_def]
  >- (`&t - &(h + 1) = &(t - (h + 1)) : int` by intLib.COOPER_TAC >> simp [integer_wordTheory.i2w_def])
  >> `&t - &(h + 1) = -&((h + 1) - t) : int /\ -&((h + 1) - t) < 0 : int` by intLib.COOPER_TAC >>
  asm_rewrite_tac [integer_wordTheory.i2w_def, integerTheory.INT_NEGNEG, integerTheory.NUM_OF_INT,
                   wordsTheory.WORD_SUB_LZERO]
QED

Theorem li_code_ml:
  li_code d v = [ArithI (LUI (d, w2w (v >>> 16))); ArithI (ORI (d, d, w2w v))]
Proof
  simp [li_code_def] >> conj_tac >> BBLAST_TAC
QED

(* vreg, total: the same below 16, which is all nat_ok lets through. *)
Definition f_vreg_def:
  f_vreg (j : num) : word5 =
    if j = 0 then 16w else if j = 1 then 17w else if j = 2 then 18w else if j = 3 then 19w else
    if j = 4 then 20w else if j = 5 then 21w else if j = 6 then 22w else if j = 7 then 23w else
    if j = 8 then 30w else if j = 9 then 2w else if j = 10 then 3w else if j = 11 then 8w else
    if j = 12 then 9w else if j = 13 then 10w else if j = 14 then 11w else 12w
End

Theorem f_vreg_eq:
  j < 16 ==> f_vreg j = vreg j
Proof
  strip_tac >> `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/ j = 10 \/ j = 11 \/
                 j = 12 \/ j = 13 \/ j = 14 \/ j = 15` by decide_tac >> gvs [f_vreg_def, vreg_def, vregs_def]
QED

Definition lds_r_def:
  lds_r b q [] = [] /\ lds_r b q (r :: rs) = Load (LD (b, r, n2w q)) :: lds_r b (q + 8) rs
End

Definition sds_r_def:
  sds_r b q [] = [] /\ sds_r b q (r :: rs) = Store (SD (b, r, n2w q)) :: sds_r b (q + 8) rs
End

Theorem lds_ml:
  !rs q. lds b q rs = lds_r b q rs /\ sds b q rs = sds_r b q rs
Proof
  Induct >> simp [lds_r_def, sds_r_def, lds_cons, sds_cons]
QED

(* ---- The image, from a fetch function ---- *)

(* body, without the case natives never take: a load. *)
Definition f_body_def:
  f_body ins =
    case ins of
    | Li a imm => SOME (li_code (f_vreg a) imm)
    | Mov a b => SOME (mov_code (f_vreg a) (f_vreg b))
    | Ext f a b => SOME (ext_code f (f_vreg a) (f_vreg b))
    | Alu f a b c => alu_code f (f_vreg a) (f_vreg b) (f_vreg c)
    | Sel a b c d => SOME (sel_code (f_vreg a) (f_vreg b) (f_vreg c) (f_vreg d))
    | _ => NONE
End

Definition f_ins_def:
  f_ins loc (h : num) (i : num) ins =
    case ins of
    | Jmp t => [b_to h (loc t); nop]
    | Jal a t => li_code (f_vreg a) (n2w (i + 1)) ++ [b_to (h + 2) (loc t); nop]
    | _ => case f_body ins of SOME c => c ++ [b_to (h + LENGTH c) (loc (i + 1)); nop] | NONE => []
End

Definition f_block_def:
  f_block loc hs ft n h i =
    case ft i of
    | SOME ins =>
        if nat_ok n i ins then
          let c = f_ins loc (h + 4) i ins in fuel_code h (h + 4 + LENGTH c) ++ c ++ stub hs (h + 4 + LENGTH c) i
        else stub hs h i
    | NONE => stub hs h i
End

Definition f_loc_def:
  f_loc ft n i = 92 + n + SUM (GENLIST (\j. LENGTH (f_block (K 0) 54 ft n 0 j)) i)
End

Definition f_words_def:
  f_words ft n =
    if f_loc ft n n < 16384 then
      MAP menc (shared n) ++ GENLIST (\i. n2w (4 * f_loc ft n i)) n ++
      FLAT (GENLIST (\i. MAP menc (f_block (f_loc ft n) 54 ft n (f_loc ft n i) i)) n)
    else MAP menc (shared 0)
End

Theorem f_ins_eq[local]:
  nat_ok n i ins /\ (!u. u < n ==> l1 u = l2 u) ==> f_ins l1 h i ins = ins_code l2 h i ins
Proof
  Cases_on `ins` >> rw [nat_ok_def, f_ins_def, ins_code_def, f_body_def, body_def, f_vreg_eq]
QED

Theorem block_eq[local]:
  ft i = mfetch p i /\ (!u. u < p.code_len ==> l1 u = l2 u) ==> f_block l1 hs ft p.code_len h i = block l2 hs p h i
Proof
  strip_tac >> asm_simp_tac std_ss [f_block_def, block_def] >> Cases_on `mfetch p i` >> simp [] >>
  rename1 `nat_ok _ _ ins` >> IF_CASES_TAC >> simp [] >>
  `!h. f_ins l1 h i ins = ins_code l2 h i ins` by (gen_tac >> irule f_ins_eq >> metis_tac []) >>
  simp [LET_THM]
QED

Theorem f_words_thm:
  n = p.code_len /\ (!i. i < n ==> ft i = mfetch p i) ==> f_words ft n = m64_words p
Proof
  strip_tac >> gvs [] >>
  `!i. i <= p.code_len ==> f_loc ft p.code_len i = loc p i`
    by (rpt strip_tac >> simp [f_loc_def, loc_def] >> AP_TERM_TAC >> irule GENLIST_CONG >> rpt strip_tac >>
        simp [blen_def] >> AP_TERM_TAC >> irule block_eq >> simp []) >>
  `!m. MAP menc (shared m) = MAP enc (shared m)` by simp [GSYM same_def, same_shared] >>
  simp [f_words_def, m64_words_def, fits_def] >> IF_CASES_TAC >> simp [] >> BINOP_TAC
  >- (irule GENLIST_CONG >> simp [tab_def])
  >> AP_TERM_TAC >> irule GENLIST_CONG >> simp [blk_words_def] >> qx_gen_tac `i` >> strip_tac >>
  `f_block (f_loc ft p.code_len) 54 ft p.code_len (loc p i) i = block (loc p) 54 p (loc p i) i`
    by (irule block_eq >> simp []) >>
  simp [GSYM same_def, same_block]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("f_words_thm", f_words_thm), ("menc_forms", menc_forms)];
