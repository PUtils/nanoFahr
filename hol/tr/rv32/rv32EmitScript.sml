(* Backend RV32 (docs/design/translator-rv32.md): rv32_img in the operations CakeML's translator takes, for a program to run.

   The encoding and the code are words of at most 32 bits, which the translator takes as they are, but for bit fields, sw2sw and
   negation, and THE and EL where the translator cannot see
   they are defined: the ..._ml theorems restate the definitions that use them, and f_ins is ins_code with alu_fn for THE. f_img is rv32_img with the program's instructions given
   by a function, as nftr/ reads them from the file (f_img_thm). *)
Theory rv32Emit
Ancestors
  list rich_list machine ntl rv32Spec rv32Ops rv32Data rv32Check rv32Ins rv32Block rv32Run
Libs
  wordsLib blastLib

Overload mfetch = ``machine$fetch``

(* ---- The encoding ---- *)

Theorem fields[local]:
  w2w ((19 >< 19) (d : word20) : word1) : word32 = (w2w d >>> 19) && 1w /\
  w2w ((9 >< 0) (d : word20) : word10) : word32 = w2w d && 0x3FFw /\
  w2w ((10 >< 10) (d : word20) : word1) : word32 = (w2w d >>> 10) && 1w /\
  w2w ((18 >< 11) (d : word20) : word8) : word32 = (w2w d >>> 11) && 0xFFw /\
  w2w ((11 >< 11) (e : word12) : word1) : word32 = (w2w e >>> 11) && 1w /\
  w2w ((9 >< 4) (e : word12) : word6) : word32 = (w2w e >>> 4) && 0x3Fw /\
  w2w ((3 >< 0) (e : word12) : word4) : word32 = w2w e && 0xFw /\
  w2w ((10 >< 10) (e : word12) : word1) : word32 = (w2w e >>> 10) && 1w /\
  w2w ((11 >< 5) (e : word12) : word7) : word32 = (w2w e >>> 5) && 0x7Fw /\
  w2w ((4 >< 0) (e : word12) : word5) : word32 = w2w e && 0x1Fw
Proof
  rpt conj_tac >> BBLAST_TAC
QED

Theorem rv32_enc_ml = REWRITE_RULE [fields] rv32_enc_def;

(* ---- The code ---- *)

Theorem upper[local]:
  (31 >< 12) ((v : word32) - sw2sw ((11 >< 0) v : word12)) : word20 = w2w ((v + 0x800w) >>> 12) /\
  (11 >< 0) v : word12 = w2w v
Proof
  conj_tac >> BBLAST_TAC
QED

Theorem li32_code_ml:
  li32_code r v = [Lui r (w2w ((v + 0x800w) >>> 12)); OpImm ADDI r r (w2w v)]
Proof
  rewrite_tac [li32_code_def, upper]
QED

Theorem li_code_ml:
  li_code (dl, dh) v = [Lui dl (w2w ((v + 0x800w) >>> 12)); OpImm ADDI dl dl (w2w v); Shift SRAI dh dl 31w]
Proof
  rewrite_tac [li_code_def, upper]
QED

Theorem neg[local]:
  -(n2w n : word12) = 0w - n2w n /\ -(1w : word12) = 0xFFFw /\ -(64w : word12) = 0xFC0w
Proof
  rpt conj_tac >> simp []
QED

Theorem charge_code_ml:
  charge_code n d =
    [OpImm SLTIU S1 A2 (n2w n); Branch BEQ S1 0w 12w; Load LW S2 A0 12w] ++ skip_jal BNE S2 0w d ++
    [OpImm ADDI S2 S2 0xFFFw; Store SW A0 S2 12w; OpImm ADDI A2 A2 (0w - n2w n)]
Proof
  rewrite_tac [charge_code_def, neg]
QED

Theorem bounds_code_ml:
  bounds_code hi lo n d1 d2 = skip_jal BEQ hi 0w d1 ++ [OpImm ADDI S1 A3 (0w - n2w n)] ++ skip_jal BGEU S1 lo d2
Proof
  rewrite_tac [bounds_code_def, neg]
QED

Theorem enter_code_ml = REWRITE_RULE [neg] enter_code_def;

(* THE and EL, which the translator takes only where it can show they are defined, are not used. *)

Definition alu_fn_def:
  alu_fn f = case alu_body f of SOME b => b | NONE => add_code
End

Definition f_ins_def:
  f_ins vp g (i : num) ins =
    case ins of
    | Li a iv => li_ins vp a iv
    | Mov a b => un_ins mov_code vp a b
    | Ext f a b => un_ins (ext_code f) vp a b
    | Alu f a b c => alu_ins (alu_fn f) vp a b c
    | Sel a b c d => sel_ins vp a b c d
    | FCmp f a b c => alu_ins (fcmp_code f) vp a b c
    | FUn f a b => un_ins ftoi_code vp a b
    | Load wd a b iv =>
        let m = LENGTH (acc_pre vp b iv) in load_ins vp wd a b iv (jd g (m + 1)) (jd g (m + 4))
    | Store wd a b iv =>
        let m = LENGTH (ld vp (28w, 29w) a ++ acc_pre vp b iv) in store_ins vp wd a b iv (jd g (m + 1)) (jd g (m + 4))
    | Jal a t => li_ins vp a (n2w (i + 1))
    | _ => []
End

Theorem f_ins_eq:
  (!f a b c. ins = Alu f a b c ==> alu_body f <> NONE) ==> f_ins vp g i ins = ins_code vp g i ins
Proof
  Cases_on `ins` >> simp [f_ins_def, ins_code_def, alu_fn_def] >> BasicProvers.EVERY_CASE_TAC >> fs []
QED

Definition sts_r_def:
  sts_r b q [] = [] /\ sts_r b q (r :: rs) = Store SW b r (n2w q) :: sts_r b (q + 4) rs
End

Definition lds_r_def:
  lds_r b q [] = [] /\ lds_r b q (r :: rs) = Load LW r b (n2w q) :: lds_r b (q + 4) rs
End

Theorem sts_ml:
  !rs q. sts b q rs = sts_r b q rs
Proof
  Induct >> rw [sts_r_def, sts_def] >> pop_assum (qspec_then `q + 4` (SUBST1_TAC o SYM)) >>
  simp [sts_def, GENLIST_CONS, GENLIST_FUN_EQ, arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB]
QED

Theorem lds_ml:
  !rs q. lds b q rs = lds_r b q rs
Proof
  Induct >> rw [lds_r_def, lds_def] >> pop_assum (qspec_then `q + 4` (SUBST1_TAC o SYM)) >>
  simp [lds_def, GENLIST_CONS, GENLIST_FUN_EQ, arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB]
QED

Theorem prs_ml:
  prs vp = GENLIST (\i. if i MOD 2 = 0 then FST (vp (i DIV 2)) else SND (vp (i DIV 2))) 16
Proof
  simp [prs_def, GENLIST_FUN_EQ, arithmeticTheory.EVEN_MOD2] >> rw []
QED

(* ---- The image, from a fetch function ---- *)

Definition f_body_def:
  f_body vp loc J L ft i h =
    case ft i of
    | NONE => exit_code vp loc J L h (XTrap Illegal i)
    | SOME ins =>
        let m = LENGTH (f_ins vp 0 i ins) ; x = SND (tr_instr i ins) in
        f_ins vp (m + LENGTH (exit_code vp loc J L (h + m) x) + 4) i ins ++ exit_code vp loc J L (h + m) x
End

Definition f_block_def:
  f_block vp loc J L ft i h =
    let b = f_body vp loc J L ft i (h + 8) in
    charge_code 1 (jrel (h + 4) (h + 8 + LENGTH b)) ++ b ++
    stop_code 7 i (h + 8 + LENGTH b) L ++ stop_code 4 i (h + 8 + LENGTH b + 4) L
End

Definition f_loc_def:
  f_loc vp ft n i = 115 + n + SUM (GENLIST (\j. LENGTH (f_block vp (K 0) 0 0 ft j 0)) i)
End

Definition f_img_def:
  f_img vp ft n =
    shared vp n ++ jump_code n (f_loc vp ft n) 101 62 ++
    FLAT (GENLIST (\i. f_block vp (f_loc vp ft n) 101 62 ft i (f_loc vp ft n i)) n)
End

(* Exits only go to pcs in the code, so the code does not depend on where anything else is. *)
Theorem exit_cong[local]:
  exit_ok n x /\ (!u. u < n ==> l1 u = l2 u) ==> exit_code vp l1 J L h x = exit_code vp l2 J L h x
Proof
  Cases_on `x` >> simp [exit_ok_def, exit_code_def]
QED

Theorem block_eq[local]:
  prog_ok p /\ i < p.code_len /\ ft i = mfetch p i /\ (!u. u < p.code_len ==> l1 u = l2 u) ==>
  f_block vp l1 J L ft i h = block_code vp l2 J L p i h
Proof
  strip_tac >>
  `!h. f_body vp l1 J L ft i h = body vp l2 J L p i h`
    by (gen_tac >> asm_simp_tac std_ss [f_body_def, body_def] >> Cases_on `mfetch p i` >- simp [exit_code_def] >>
        rename1 `mfetch p i = SOME ins` >>
        `(!f a b c. ins = Alu f a b c ==> alu_body f <> NONE) /\ exit_ok p.code_len (SND (tr_instr i ins))`
          by (qpat_x_assum `prog_ok p` (strip_assume_tac o REWRITE_RULE [prog_ok_def]) >>
              first_x_assum (qspecl_then [`i`, `ins`] mp_tac) >> asm_rewrite_tac [] >> strip_tac
              >- fs [tr_instr_def, exit_ok_def] >>
              conj_tac >- (rpt strip_tac >> gvs [ok_ins_def]) >>
              irule ok_exit >> first_assum ACCEPT_TAC) >>
        `!g. f_ins vp g i ins = ins_code vp g i ins` by (gen_tac >> irule f_ins_eq >> first_assum ACCEPT_TAC) >>
        `!h. exit_code vp l1 J L h (SND (tr_instr i ins)) = exit_code vp l2 J L h (SND (tr_instr i ins))`
          by (gen_tac >> irule exit_cong >> qexists_tac `p.code_len` >> asm_rewrite_tac []) >>
        asm_simp_tac std_ss [LET_THM]) >>
  asm_simp_tac std_ss [f_block_def, block_code_def]
QED

Theorem f_img_thm:
  prog_ok p /\ n = p.code_len /\ (!i. i < n ==> ft i = mfetch p i) ==> f_img vp ft n = rv32_img vp p
Proof
  strip_tac >> gvs [] >>
  `!i. i <= p.code_len ==> f_loc vp ft p.code_len i = rloc vp p i`
    by (rpt strip_tac >> simp [f_loc_def, rloc_def] >> AP_TERM_TAC >> irule GENLIST_CONG >> rpt strip_tac >>
        simp [blen_def] >> AP_TERM_TAC >> irule block_eq >> simp []) >>
  simp [f_img_def, rv32_img_def] >> BINOP_TAC
  >- (simp [jump_code_def] >> irule GENLIST_CONG >> simp [])
  >> AP_TERM_TAC >> irule GENLIST_CONG >> rpt strip_tac >> simp [] >> irule block_eq >> simp []
QED
