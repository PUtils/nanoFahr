(* Backend B on x86-64 (docs/design/translator.md): the bytes of x64Fbytes's functions, from functions CakeML's translator takes.

   The model's encode works on 2-, 3- and 4-bit words, which the translator does not. Here each instruction the code uses is written
   as its bytes, from the register's number, the location's slot and the immediate's bytes, and each is proved to be the model's
   encode of the instruction: by evaluation where nothing is left open, and for an open immediate or displacement by evaluation
   and the bit lemmas below. Locations are x64_vloc's: the first ten in registers, the rest in slots of the frame. z_bytes_thm: the
   bytes are f_bytes's for x64_vloc. *)
Theory x64Zenc
Ancestors
  list rich_list machine x64_step x64Step x64Ops x64Check x64Mem x64Ins x64Block x64Run x64Emit x64Fbytes
Libs
  wordsLib blastLib

(* ---- Evaluating encode ---- *)

val more = List.mapPartial (fn ((_, n), (th, _)) =>
  if String.isPrefix "e_" n andalso String.isSuffix "_def" n then SOME th else NONE) (DB.thy "x64");
val () = computeLib.add_funs ([x64Theory.encode_def, x64Theory.rex_prefix_def, x64Theory.not_byte_def, x64Theory.is_rax_def,
  x64Theory.xmm_mem_to_rm_def, x64Theory.encode_sse_binop_def, x64Theory.encode_sse_def, x64Theory.Zsize_width_def] @ more);

val encode_tm = prim_mk_const {Thy = "x64", Name = "encode"};
val jcc_tm = prim_mk_const {Thy = "x64", Name = "e_jcc_rel32"};
fun is_enc t = is_comb t andalso (same_const (rator t) encode_tm orelse same_const (rator t) jcc_tm);
fun ENCC thms =
  DEPTH_CONV (fn t => if is_enc t then (EVAL THENC SIMP_CONV (srw_ss()) (imm32_eqs :: thms) THENC EVAL) t else NO_CONV t);

(* j < 16, as sixteen cases. *)
val lt16 = DECIDE ``j < 16n ==> j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4 \/ j = 5 \/ j = 6 \/ j = 7 \/ j = 8 \/ j = 9 \/
                                j = 10 \/ j = 11 \/ j = 12 \/ j = 13 \/ j = 14 \/ j = 15``;
val J16_TAC = qpat_x_assum `j < 16` (strip_assume_tac o MATCH_MP lt16) >> rpt BasicProvers.VAR_EQ_TAC >> EVAL_TAC;

(* A table, one line per constructor, each the evaluation of f at it. *)
fun tdef name (cs : term list) (f : term -> term) =
  let val eqs = map (fn c => (c, rhs (concl (EVAL (f c))))) cs
      val (c0, r0) = hd eqs
      val v = mk_var (name, type_of c0 --> type_of r0)
  in Define [ANTIQUOTE (list_mk_conj (map (fn (c, r) => mk_eq (mk_comb (v, c), r)) eqs))] end;

(* A constant: the evaluation of tm. *)
fun cdef name tm =
  let val r = rhs (concl (EVAL tm)) in Define [ANTIQUOTE (mk_eq (mk_var (name, type_of r), r))] end;

(* ---- Bytes of words ---- *)

Definition b32_def:
  b32 (w : word32) = [w2w w; w2w (w >>> 8); w2w (w >>> 16); w2w (w >>> 24)] : word8 list
End

Definition b64_def:
  b64 (w : word64) =
    [w2w w; w2w (w >>> 8); w2w (w >>> 16); w2w (w >>> 24); w2w (w >>> 32); w2w (w >>> 40); w2w (w >>> 48); w2w (w >>> 56)]
    : word8 list
End

(* The top four bytes of a 32-bit word sign-extended to 64 bits. *)
Definition sx_def:
  sx (w : word32) : word8 list = if w2n w < 2147483648 then [0w; 0w; 0w; 0w] else [255w; 255w; 255w; 255w]
End

(* A 32-bit word that fits in a sign-extended byte. *)
Definition f8_def:
  f8 (w : word32) <=> w2n (w + 128w) < 256
End

Theorem w2w_ext32[local]:
  w2w (k : word32) = (7 >< 0) k : word8 /\ w2w (k >>> 8) = (15 >< 8) k : word8 /\ w2w (k >>> 16) = (23 >< 16) k : word8 /\
  w2w (k >>> 24) = (31 >< 24) k : word8
Proof
  rpt conj_tac >> BBLAST_TAC
QED

Theorem w2w_ext64[local]:
  w2w (w : word64) = (7 >< 0) w : word8 /\ w2w (w >>> 8) = (15 >< 8) w : word8 /\ w2w (w >>> 16) = (23 >< 16) w : word8 /\
  w2w (w >>> 24) = (31 >< 24) w : word8 /\ w2w (w >>> 32) = (39 >< 32) w : word8 /\ w2w (w >>> 40) = (47 >< 40) w : word8 /\
  w2w (w >>> 48) = (55 >< 48) w : word8 /\ w2w (w >>> 56) = (63 >< 56) w : word8
Proof
  rpt conj_tac >> BBLAST_TAC
QED

Theorem sx_ext[local]:
  sx k = [(39 >< 32) (sw2sw (k : word32) : word64); (47 >< 40) (sw2sw k : word64); (55 >< 48) (sw2sw k : word64);
          (63 >< 56) (sw2sw k : word64)] : word8 list
Proof
  `w2n k < 2147483648 <=> k <+ 0x80000000w` by simp [wordsTheory.WORD_LO] >> simp_tac std_ss [sx_def] >>
  pop_assum SUBST1_TAC >> IF_CASES_TAC >> pop_assum mp_tac >> simp_tac (srw_ss()) [] >> BBLAST_TAC
QED

Theorem imm8c[local]:
  (0xFFFFFFFFFFFFFF80w <= (sw2sw (k : word32) : word64) /\ (sw2sw k : word64) <= 127w) <=> f8 k
Proof
  `w2n (k + 128w) < 256 <=> k + 128w <+ 256w` by simp [wordsTheory.WORD_LO] >> simp [f8_def] >> BBLAST_TAC
QED

val bytes_rw = [b32_def, b64_def, w2w_ext32, w2w_ext64, sx_ext];
fun SHAPE_TAC defs = CONV_TAC (LAND_CONV (ENCC [imm8c])) >> rw (f8_def :: defs) >> gs bytes_rw;

(* ---- Instructions with an immediate or a displacement left open ---- *)

(* A branch by d: jcc with condition code cc, or jmp. *)
Definition zj_def:
  zj (cc : word8) d = [15w; cc] ++ b32 d
End

Definition zjmp_def:
  zjmp d = 233w :: b32 d
End

Theorem jcc_thm:
  jcc Z_B d = zj 130w d /\ jcc Z_NB d = zj 131w d /\ jcc Z_E d = zj 132w d /\ jcc Z_NE d = zj 133w d /\ jcc Z_ALWAYS d = zjmp d
Proof
  rewrite_tac [jcc_def] >> CONV_TAC (ENCC []) >> simp ([zj_def, zjmp_def] @ bytes_rw)
QED

Definition z_goto_def:
  z_goto h t = zjmp (rel (h + 5) t)
End

Theorem goto_thm:
  goto_at h t = z_goto h t
Proof
  simp [goto_at_def, z_goto_def, jcc_thm]
QED

(* add rax, k; cmp rax, k; sub r10, k; add r10, k: the sign-extended byte form when k fits, else the 32-bit one. *)
Definition z_addi_def:
  z_addi k = if f8 k then [72w; 131w; 192w; w2w k] else [72w; 5w] ++ b32 k
End

Definition zcmpi_def:
  zcmpi k = if f8 k then [72w; 131w; 248w; w2w k] else [72w; 61w] ++ b32 k
End

Definition z_sub10_def:
  z_sub10 k = if f8 k then [73w; 131w; 234w; w2w k] else [73w; 129w; 234w] ++ b32 k
End

Definition z_add10_def:
  z_add10 k = if f8 k then [73w; 131w; 194w; w2w k] else [73w; 129w; 194w] ++ b32 k
End

(* mov rax, w: the 64-bit immediate. *)
Definition z_mov64_def:
  z_mov64 w = [72w; 184w] ++ b64 w
End

Definition z_movi_def:
  z_movi k = [72w; 184w] ++ b32 k ++ sx k
End

Theorem addi_thm:
  encode (Zbinop (Zadd, Z64, Zrm_i (Zr RAX, sw2sw k))) = z_addi k
Proof
  SHAPE_TAC [z_addi_def]
QED

Theorem cmpk_thm[local]:
  encode (Zbinop (Zcmp, Z64, Zrm_i (Zr RAX, sw2sw k))) = zcmpi k
Proof
  SHAPE_TAC [zcmpi_def]
QED

Theorem cmpi_thm:
  encode (cmpi n) = zcmpi (n2w n)
Proof
  rewrite_tac [cmpi_def, cmpk_thm]
QED

Theorem sub10_thm:
  encode (Zbinop (Zsub, Z64, Zrm_i (Zr zR10, sw2sw k))) = z_sub10 k
Proof
  SHAPE_TAC [z_sub10_def]
QED

Theorem add10_thm:
  encode (Zbinop (Zadd, Z64, Zrm_i (Zr zR10, sw2sw k))) = z_add10 k
Proof
  SHAPE_TAC [z_add10_def]
QED

Theorem mov64_thm:
  encode (Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RAX, w))) = z_mov64 w
Proof
  SHAPE_TAC [z_mov64_def]
QED

Theorem movk_thm[local]:
  encode (Zmov (Z_ALWAYS, Z64, Zrm_i (Zr RAX, sw2sw k))) = z_movi k
Proof
  SHAPE_TAC [z_movi_def]
QED

Theorem movi_thm:
  encode (movi i) = z_movi (n2w i)
Proof
  rewrite_tac [movi_def, movk_thm]
QED

(* ---- Locations ---- *)

(* The number of x64_vloc's register j, for j < 10. *)
Definition pr_def:
  pr (j : num) =
    if j = 0 then 3n else if j = 1 then 5 else if j = 2 then 12 else if j = 3 then 13 else if j = 4 then 14 else
    if j = 5 then 15 else if j = 6 then 6 else if j = 7 then 7 else if j = 8 then 8 else 9
End

(* An instruction with reg field g and location j as r/m: REX.W, with R for g's top bit and B for the register's; the opcode bytes;
   modrm, and for a slot the SIB byte of rsp and the slot's byte offset. *)
Definition zop_def:
  zop (pre : word8 list) (op : word8) (g : num) (j : num) =
    if j < 10 then [n2w (72 + 4 * (g DIV 8) + pr j DIV 8)] ++ pre ++ [op; n2w (192 + 8 * (g MOD 8) + pr j MOD 8)]
    else [n2w (72 + 4 * (g DIV 8))] ++ pre ++ [op; n2w (68 + 8 * (g MOD 8)); 36w; n2w (8 * j)]
End

Theorem ld_thm:
  j < 16 ==> encode (ld RAX (x64_vloc j)) = zop [] 139w 0 j /\ encode (ld RCX (x64_vloc j)) = zop [] 139w 1 j
Proof
  strip_tac >> J16_TAC
QED

Theorem st_thm:
  j < 16 ==> encode (st (x64_vloc j) RAX) = zop [] 137w 0 j /\ encode (st (x64_vloc j) RDX) = zop [] 137w 2 j
Proof
  strip_tac >> J16_TAC
QED

Theorem st_out:
  j < 16 ==> encode (st (x64_vloc j) (alu_out f)) = zop [] 137w (if f = Mulhu then 2 else 0) j
Proof
  strip_tac >> Cases_on `f` >> simp [alu_out_def, st_thm]
QED

(* cmovne rax, location j. *)
Theorem cmov_thm:
  j < 16 ==> encode (Zmov (Z_NE, Z64, Zr_rm (RAX, loc_rm (x64_vloc j)))) = zop [15w] 69w 0 j
Proof
  strip_tac >> J16_TAC
QED

(* mov to a location, the immediate sign-extended: mov r, imm64 for a register, mov qword [rsp + 8j], imm32 for a slot. *)
Definition zli_def:
  zli j k =
    if j < 10 then [n2w (72 + pr j DIV 8); n2w (184 + pr j MOD 8)] ++ b32 k ++ sx k
    else [72w; 199w; 68w; 36w; n2w (8 * j)] ++ b32 k
End

Theorem li_thm:
  j < 16 ==> encode (Zmov (Z_ALWAYS, Z64, Zrm_i (loc_rm (x64_vloc j), sw2sw k))) = zli j k
Proof
  strip_tac >> qpat_x_assum `j < 16` (strip_assume_tac o MATCH_MP lt16) >> rpt BasicProvers.VAR_EQ_TAC >>
  CONV_TAC (LAND_CONV (ENCC [imm8c])) >> simp ([zli_def, pr_def] @ bytes_rw)
QED

(* The middle of an ALU instruction, its second operand at location j, as alu_mid. *)
Definition z_mid_def:
  z_mid f j =
    case f of
    | Add => zop [] 3w 0 j
    | Sub => zop [] 43w 0 j
    | And => zop [] 35w 0 j
    | Or => zop [] 11w 0 j
    | Xor => zop [] 51w 0 j
    | Mul => zop [15w] 175w 0 j
    | Mulhu => zop [] 247w 4 j
    | Shl => zop [] 139w 1 j ++ [72w; 211w; 224w]
    | Shr => zop [] 139w 1 j ++ [72w; 211w; 232w]
    | Sra => zop [] 139w 1 j ++ [72w; 211w; 248w]
    | Ltu => zop [] 59w 0 j ++ [15w; 146w; 192w; 15w; 182w; 192w]
    | Eq => zop [] 59w 0 j ++ [15w; 148w; 192w; 15w; 182w; 192w]
    | Slt => zop [] 59w 0 j ++ [15w; 156w; 192w; 15w; 182w; 192w]
    | _ => []
End

Theorem mid_thm:
  j < 16 ==> enc_all (alu_mid f (x64_vloc j)) = z_mid f j
Proof
  strip_tac >> Cases_on `f` >> J16_TAC
QED

(* ---- Instructions with nothing open, as tables ---- *)

val z_ext_def = tdef "z_ext" [``Sext8``, ``Sext16``, ``Sext32``, ``Zext32``] (fn c => ``encode (ext_ins ^c)``);
val z_ldi_def = tdef "z_ldi" [``W8``, ``W16``, ``W32``, ``W64``] (fn c => ``encode (load_ins ^c)``);
val z_sti_def = tdef "z_sti" [``W8``, ``W16``, ``W32``, ``W64``] (fn c => ``encode (store_ins ^c)``);
val z_lim_def = tdef "z_lim" [``W8``, ``W16``, ``W32``, ``W64``] (fn c => ``encode (cmp_lim ^c)``);
val z_stl_def = tdef "z_stl" [``W8``, ``W16``, ``W32``, ``W64``] (fn c => ``encode (stm RSP (n2w (lim_off ^c)) RAX)``);

Theorem tab_thm:
  encode (ext_ins f) = z_ext f /\ encode (load_ins wd) = z_ldi wd /\ encode (store_ins wd) = z_sti wd /\
  encode (cmp_lim wd) = z_lim wd /\ encode (stm RSP (n2w (lim_off wd)) RAX) = z_stl wd /\ encode test_ins = [72w; 133w; 192w]
Proof
  Cases_on `f` >> Cases_on `wd` >> EVAL_TAC
QED

Theorem test_thm:
  encode (Zbinop (Ztest, Z64, Zrm_r (Zr RAX, RAX))) = [72w; 133w; 192w]
Proof
  EVAL_TAC
QED

Theorem enc_nil:
  enc_all [] = []
Proof
  simp [enc_all_def]
QED

Theorem enc_cons:
  enc_all (x :: xs) = encode x ++ enc_all xs
Proof
  simp [enc_all_def]
QED

Theorem enc_app:
  enc_all (xs ++ ys) = enc_all xs ++ enc_all ys
Proof
  simp [enc_all_def]
QED

val enc_rw = [enc_nil, enc_cons, enc_app];

(* ---- An instruction's code ---- *)

Definition z_addr_def:
  z_addr b imm = zop [] 139w 0 b ++ if imm = 0w then [] else z_addi imm
End

Theorem addr_thm:
  b < 16 ==> enc_all (addr_code x64_vloc b imm) = z_addr b imm
Proof
  rw ([addr_code_def, z_addr_def, ld_thm, addi_thm] @ enc_rw)
QED

Definition z_guard_def:
  z_guard h c wd b imm = let ac = z_addr b imm in ac ++ z_lim wd ++ zj 131w (rel (h + LENGTH ac + 14) c)
End

Theorem guard_thm:
  b < 16 ==> guard_at x64_vloc h c wd b imm = z_guard h c wd b imm
Proof
  rw ([guard_at_def, guard_code_def, check_code_def, z_guard_def, code_len_enc, addr_thm, tab_thm, jcc_thm, LET_THM] @ enc_rw)
QED

Definition z_alu_def:
  z_alu f a b c = zop [] 139w 0 b ++ z_mid f c ++ zop [] 137w (if f = Mulhu then 2 else 0) a
End

Definition z_ins_def:
  z_ins h c (i : num) ins =
    case ins of
    | Li a imm => zli a imm
    | Mov a b => zop [] 139w 0 b ++ zop [] 137w 0 a
    | Ext f a b => zop [] 139w 0 b ++ z_ext f ++ zop [] 137w 0 a
    | Alu f a b d => z_alu f a b d
    | Sel a b c d => zop [] 139w 0 b ++ [72w; 133w; 192w] ++ zop [] 139w 0 d ++ zop [15w] 69w 0 c ++ zop [] 137w 0 a
    | Load wd a b imm => z_guard h c wd b imm ++ z_ldi wd ++ zop [] 137w 0 a
    | Store wd a b imm => z_guard h c wd b imm ++ zop [] 139w 1 a ++ z_sti wd
    | Jal a t => zli a (n2w (i + 1))
    | _ => []
End

Theorem z_ins_thm:
  ok_ins n i ins ==> z_ins h c i ins = ins_code x64_vloc h c i ins
Proof
  Cases_on `ins` >> simp [ok_ins_def, z_ins_def, ins_code_def] >> strip_tac >>
  simp ([li_code_def, mov_code_def, ext_code_def, alu_code_def, sel_code_def, sel_mid_def, load_code_def, store_code_def, z_alu_def,
         ld_thm, st_thm, st_out, li_thm, mid_thm, cmov_thm, test_thm, tab_thm, guard_thm] @ enc_rw)
QED

(* ---- A block's end ---- *)

Definition z_test_def:
  z_test a = zop [] 139w 0 a ++ [72w; 133w; 192w]
End

Definition z_jr_def:
  z_jr n h c a =
    let tc = zop [] 139w 0 a ++ zcmpi (n2w n) in
      tc ++ zj 131w (rel (h + LENGTH tc + 6) c) ++ z_goto (h + LENGTH tc + 6) p_jump
End

Definition z_exit_def:
  z_exit loc n h c x =
    case x of
    | XGoto t pc => z_goto h (loc t)
    | XBranch a t1 t2 pc =>
        let tl = LENGTH (z_test a) in
          z_test a ++ zj 133w (rel (h + tl + 6) (loc t1)) ++ zjmp (rel (h + tl + 11) (loc t2))
    | XJump a pc => z_jr n h c a
    | _ => []
End

Theorem z_exit_thm:
  ok_ins n i ins ==> z_exit loc n h c (f_exit i ins) = exit_code x64_vloc loc n h c (f_exit i ins)
Proof
  Cases_on `ins` >> simp [ok_ins_def, f_exit_def, z_exit_def, exit_code_def] >> strip_tac >>
  simp ([goto_thm, branch_code_def, test_code_def, jr_code_def, z_jr_def, z_test_def, ld_thm, tab_thm, cmpi_thm, jcc_thm,
         z_goto_def, LET_THM] @ enc_rw)
QED

(* ---- A block ---- *)

Definition z_charge_def:
  z_charge n d = z_sub10 (n2w n) ++ zj 130w d
End

Theorem charge_thm:
  z_charge n d = charge_code n d
Proof
  simp [z_charge_def, charge_code_def, sub10_thm, jcc_thm]
QED

Definition z_stub_def:
  z_stub c n i = let r = z_add10 (n2w n) ; m = z_movi (n2w i) in r ++ m ++ z_goto (c + LENGTH r + LENGTH m) p_step
End

Theorem z_stub_thm:
  z_stub c n i = stub c n i
Proof
  simp [z_stub_def, stub_def, refund_code_def, add10_thm, movi_thm, goto_thm]
QED

Definition z_stubs_def:
  z_stubs c [] = [] /\
  z_stubs c (i :: ps) = z_stub c (SUC (LENGTH ps)) i ++ z_stubs (c + LENGTH (z_stub c (SUC (LENGTH ps)) i)) ps
End

Theorem z_stubs_thm:
  !ps c. z_stubs c ps = stubs c ps
Proof
  Induct >> simp [z_stubs_def, stubs_def, z_stub_thm]
QED

Definition z_body_def:
  z_body loc ft n h c [] = [] /\
  z_body loc ft n h c (i :: ps) =
    let ins = f_get ft i in
    let ic = z_ins h c i ins in
      ic ++ (if ps = [] then z_exit loc n (h + LENGTH ic) c (f_exit i ins)
             else z_body loc ft n (h + LENGTH ic) (c + LENGTH (z_stub c (SUC (LENGTH ps)) i)) ps)
End

Theorem f_path_ok:
  !k i j. MEM j (f_path ft n k i) ==> ?ins. ft j = SOME ins /\ ok_ins n j ins
Proof
  Induct >> simp [f_path_def] >> rpt gen_tac >> rw [] >> BasicProvers.EVERY_CASE_TAC >> fs [] >> metis_tac []
QED

Theorem z_body_thm:
  !ps h c. (!j. MEM j ps ==> ?ins. ft j = SOME ins /\ ok_ins n j ins) ==>
           z_body loc ft n h c ps = f_body x64_vloc loc ft n h c ps
Proof
  Induct >- simp [z_body_def, f_body_def] >> rpt strip_tac >>
  `?ins. ft h = SOME ins /\ ok_ins n h ins` by metis_tac [MEM] >>
  `!h c. z_body loc ft n h c ps = f_body x64_vloc loc ft n h c ps` by metis_tac [MEM] >>
  `!h' c. z_ins h' c h ins = ins_code x64_vloc h' c h ins` by metis_tac [z_ins_thm] >>
  `!h' c. z_exit loc n h' c (f_exit h ins) = exit_code x64_vloc loc n h' c (f_exit h ins)` by metis_tac [z_exit_thm] >>
  simp [z_body_def, f_body_def, f_get_def, z_stub_thm, LET_THM]
QED

Definition z_block_def:
  z_block loc cov ft n h i =
    let ps = f_path ft n (MIN (cov i) 4095) i in
      if ps = [] then let m = z_movi (n2w i) in m ++ z_goto (h + LENGTH m) p_step
      else let lc = LENGTH (z_charge (LENGTH ps) 0w) in
           let c = h + lc + LENGTH (z_body loc ft n 0 0 ps) in
             z_charge (LENGTH ps) (rel (h + lc) c) ++ z_body loc ft n (h + lc) c ps ++ z_stubs c ps
End

Theorem z_block_thm:
  z_block loc cov ft n h i = f_block x64_vloc loc cov ft n h i
Proof
  `!h c. z_body loc ft n h c (f_path ft n (MIN (cov i) 4095) i) = f_body x64_vloc loc ft n h c (f_path ft n (MIN (cov i) 4095) i)`
    by (rpt gen_tac >> irule z_body_thm >> metis_tac [f_path_ok]) >>
  simp [z_block_def, f_block_def, LET_THM, movi_thm, goto_thm, charge_thm, z_stubs_thm]
QED

(* ---- The shared code ---- *)

Definition reload_pre_def:
  reload_pre vloc =
    [ldm RCX RSP 128w; ldm RDX RCX 32w] ++ FLAT (GENLIST (vload vloc) 16) ++ [ldm zR10 RCX 8w; ldm zR11 RCX 40w; ldm RAX RCX 0w]
End

val zc_enter_def = cdef "zc_enter" ``enc_all enter_ins``;
val zc_status_def = cdef "zc_status" ``enc_all status_ins``;
val zc_jump_def = cdef "zc_jump" ``enc_all jump_ins``;
val zc_reload_def = cdef "zc_reload" ``enc_all (reload_pre x64_vloc)``;
val zc_step_def = cdef "zc_step" ``enc_all (step_ins x64_vloc)``;
val zc_leave_def = cdef "zc_leave" ``enc_all leave_ins``;

Theorem const_thm[local]:
  enc_all enter_ins = zc_enter /\ enc_all status_ins = zc_status /\ enc_all jump_ins = zc_jump /\
  enc_all (reload_pre x64_vloc) = zc_reload /\ enc_all (step_ins x64_vloc) = zc_step /\ enc_all leave_ins = zc_leave
Proof
  EVAL_TAC
QED

Theorem reload_thm:
  enc_all (reload_ins x64_vloc n) = zc_reload ++ zcmpi (n2w n)
Proof
  `reload_ins x64_vloc n = reload_pre x64_vloc ++ [cmpi n]` by simp [reload_ins_def, reload_pre_def] >>
  simp ([const_thm, cmpi_thm] @ enc_rw)
QED

Definition z_lims_def:
  z_lims msz = FLAT (MAP (\wd. z_mov64 (n2w (msz + 1 - width_bytes wd)) ++ z_stl wd) [W8; W16; W32; W64])
End

Theorem lims_thm:
  enc_all (f_lims msz) = z_lims msz
Proof
  simp_tac std_ss ([f_lims_def, z_lims_def, MAP, FLAT, mov64_thm, tab_thm, APPEND_ASSOC, APPEND, APPEND_NIL] @ enc_rw)
QED

Definition z_spos_def:
  z_spos n = r_pos n + LENGTH zc_reload + LENGTH (zcmpi (n2w n)) + 11
End

Definition z_lpos_def:
  z_lpos n = z_spos n + LENGTH zc_step + 5
End

Definition z_bpos_def:
  z_bpos n = z_lpos n + LENGTH zc_leave
End

Theorem pos_thm:
  s_pos x64_vloc n = z_spos n /\ l_pos x64_vloc n = z_lpos n /\ b_pos x64_vloc n = z_bpos n
Proof
  simp [s_pos_def, l_pos_def, b_pos_def, z_spos_def, z_lpos_def, z_bpos_def, reload_thm, const_thm]
QED

Definition z_shared_def:
  z_shared msz n bl =
    zc_enter ++ z_lims msz ++ zc_status ++
    zj 133w (rel 127 (z_lpos n)) ++ z_goto 127 (r_pos n) ++ z_goto p_step (z_spos n) ++
    zc_jump ++ FLAT (GENLIST (\i. z_goto (t_pos + 8 * i) (bl i) ++ [0w; 0w; 0w]) n) ++
    zc_reload ++ zcmpi (n2w n) ++ zj 131w (rel (z_spos n - 5) p_step) ++ z_goto (z_spos n - 5) p_jump ++
    zc_step ++ z_goto (z_lpos n - 5) p_status ++
    zc_leave
End

Theorem z_shared_thm:
  z_shared msz n bl = f_shared x64_vloc msz n bl
Proof
  simp ([z_shared_def, f_shared_def, const_thm, lims_thm, reload_thm, pos_thm, jcc_thm, goto_thm, entry_def] @ enc_rw)
QED

(* ---- The bytes ---- *)

Definition z_bytes_def:
  z_bytes cov ft n msz =
    let bl = GENLIST (\i. LENGTH (z_block (\t. 0) cov ft n 0 i)) n ;
        l = f_loc (Vector (loc_list (z_bpos n) bl)) n in
      if l n < 2 ** 31 then z_shared msz n l ++ FLAT (GENLIST (\i. z_block l cov ft n (l i) i) n)
      else z_shared msz 0 (K 0)
End

Theorem z_bytes_thm:
  z_bytes cov ft n msz = f_bytes x64_vloc cov ft n msz
Proof
  simp [z_bytes_def, f_bytes_def, z_block_thm, z_shared_thm, pos_thm, LET_THM]
QED

(* No cheat and no oracle. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("z_bytes_thm", z_bytes_thm)];
