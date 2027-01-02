(* The encoding is a bijection: every well-formed instruction has an encoding, and any bytes that decode have exactly one meaning and are
   the only bytes with that meaning. Restates theories/Encoding.v.

   Proofs go opcode by opcode. Opcodes are bytes, so there are finitely many below the last one that means anything, and for a fixed
   opcode the decoder collapses to one branch at once. Splitting its 45 conditions symbolically instead takes minutes. *)
Theory encoding
Ancestors
  machine
Libs
  wordsLib

Definition encode_def:
  encode (Halt a) = (1n, a, 0n, 0n, 0w:word32) /\ encode (Li a imm) = (2, a, 0, 0, imm) /\ encode (Mov a b) = (3, a, b, 0, 0w) /\
  encode (Ext Sext8 a b) = (4, a, b, 0, 0w) /\ encode (Ext Sext16 a b) = (5, a, b, 0, 0w) /\
  encode (Ext Sext32 a b) = (6, a, b, 0, 0w) /\ encode (Ext Zext32 a b) = (7, a, b, 0, 0w) /\
  encode (Alu f a b c) = (alu_opcode f, a, b, c, 0w) /\ encode (Sel a b c d) = (40, a, b, c, n2w d) /\
  encode (Divu a b c) = (26, a, b, c, 0w) /\
  encode (Remu a b c) = (27, a, b, c, 0w) /\ encode (Divs a b c) = (30, a, b, c, 0w) /\ encode (Rems a b c) = (31, a, b, c, 0w) /\
  encode (FBin FAdd a b c) = (96, a, b, c, 0w) /\ encode (FBin FSub a b c) = (97, a, b, c, 0w) /\
  encode (FBin FMul a b c) = (98, a, b, c, 0w) /\ encode (FBin FDiv a b c) = (99, a, b, c, 0w) /\
  encode (FCmp FLt a b c) = (100, a, b, c, 0w) /\ encode (FCmp FLe a b c) = (101, a, b, c, 0w) /\
  encode (FCmp FEq a b c) = (102, a, b, c, 0w) /\ encode (FUn FSqrt a b) = (104, a, b, 0, 0w) /\
  encode (FUn IToF a b) = (105, a, b, 0, 0w) /\ encode (FUn FToI a b) = (106, a, b, 0, 0w) /\
  encode (FUn FToS a b) = (107, a, b, 0, 0w) /\ encode (FUn SToF a b) = (108, a, b, 0, 0w) /\
  encode (Load W8 a b imm) = (32, a, b, 0, imm) /\ encode (Load W64 a b imm) = (33, a, b, 0, imm) /\
  encode (Store W8 a b imm) = (34, a, b, 0, imm) /\ encode (Store W64 a b imm) = (35, a, b, 0, imm) /\
  encode (Load W16 a b imm) = (36, a, b, 0, imm) /\ encode (Load W32 a b imm) = (37, a, b, 0, imm) /\
  encode (Store W16 a b imm) = (38, a, b, 0, imm) /\ encode (Store W32 a b imm) = (39, a, b, 0, imm) /\
  encode (Jmp t) = (48, 0, 0, 0, n2w t) /\ encode (Bnz a t) = (49, a, 0, 0, n2w t) /\ encode (Jal a t) = (50, a, 0, 0, n2w t) /\
  encode (Jr a) = (51, a, 0, 0, 0w) /\ encode (Host cap) = (64, 0, 0, 0, n2w cap) /\ encode (HostIo cap) = (65, 0, 0, 0, n2w cap) /\
  encode (VInt f ln a b c n) = (128, a, b, c, n2w (viop_code f + 256 * lane_code ln + 65536 * n)) /\
  encode (VFlt f fl a b c) = (129, a, b, c, n2w (vfop_code f + 256 * flane_code fl)) /\
  encode (VBit f a b c) = (130, a, b, c, n2w (vbop_code f)) /\
  encode (VMov f ln a b c n) = (131, a, b, c, n2w (vmop_code f + 256 * lane_code ln + 65536 * n)) /\
  encode (VLoad a b imm) = (132, a, b, 0, imm) /\ encode (VStore a b imm) = (133, a, b, 0, imm)
End

(* Registers below 16, and a target or capability that fits the 32-bit immediate. Rocq's immediate is an unbounded integer, so its version
   needs no bound on those; here the field is a word, as in the file. *)
Definition instr_wf_def:
  instr_wf (Halt a) = is_reg a /\ instr_wf (Li a _) = is_reg a /\ instr_wf (Bnz a t) = (is_reg a /\ t < 2 ** 32) /\
  instr_wf (Jal a t) = (is_reg a /\ t < 2 ** 32) /\ instr_wf (Jr a) = is_reg a /\
  instr_wf (Mov a b) = (is_reg a /\ is_reg b) /\ instr_wf (Ext _ a b) = (is_reg a /\ is_reg b) /\
  instr_wf (FUn _ a b) = (is_reg a /\ is_reg b) /\ instr_wf (Load _ a b _) = (is_reg a /\ is_reg b) /\
  instr_wf (Store _ a b _) = (is_reg a /\ is_reg b) /\
  instr_wf (Alu _ a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\
  instr_wf (Sel a b c d) = (is_reg a /\ is_reg b /\ is_reg c /\ is_reg d) /\
  instr_wf (Divu a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\
  instr_wf (Remu a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\ instr_wf (Divs a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\
  instr_wf (Rems a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\ instr_wf (FBin _ a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\
  instr_wf (FCmp _ a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\
  instr_wf (Jmp t) = (t < 2 ** 32) /\ instr_wf (Host cap) = (cap < 2 ** 32) /\ instr_wf (HostIo cap) = (cap < 2 ** 32) /\
  instr_wf (VInt f ln a b c n) = vint_ok f ln a b c n /\ instr_wf (VFlt f fl a b c) = vflt_ok f a b c /\
  instr_wf (VBit f a b c) = (is_reg a /\ is_reg b /\ is_reg c) /\ instr_wf (VMov f ln a b c n) = vmov_ok f ln a b c n /\
  instr_wf (VLoad a b _) = (is_reg a /\ is_reg b) /\ instr_wf (VStore a b _) = (is_reg a /\ is_reg b)
End

Theorem alu_of_opcode_inv:
  alu_of_opcode op = SOME f ==> alu_opcode f = op
Proof
  rw[alu_of_opcode_def] >> simp[alu_opcode_def]
QED

Theorem w2n_32[local]:
  w2n (imm : word32) < 2 ** 32
Proof
  assume_tac (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt) >> fs[wordsTheory.dimword_def]
QED

(* ---- The v128 module's imm ---- *)

val D256 = MP (Q.SPEC `256` arithmeticTheory.DIVISION) (DECIDE ``0n < 256``);

Theorem imm_bytes_join[local]:
  imm_byte imm 3 = 0 ==> imm = n2w (imm_byte imm 0 + 256 * imm_byte imm 1 + 65536 * imm_byte imm 2)
Proof
  rw[imm_byte_def] >> qabbrev_tac `x = w2n imm` >>
  `x < 4294967296` by (unabbrev_all_tac >> assume_tac (INST_TYPE [alpha |-> ``:32``] wordsTheory.w2n_lt) >>
                       fs[wordsTheory.dimword_def]) >>
  `x DIV 16777216 < 256` by simp[arithmeticTheory.DIV_LT_X] >>
  `x DIV 16777216 = 0` by fs[] >>
  `x < 16777216` by fs[arithmeticTheory.DIV_EQ_0] >>
  `x DIV 65536 < 256` by simp[arithmeticTheory.DIV_LT_X] >>
  `imm = n2w x` by simp[Abbr`x`] >>
  pop_assum SUBST1_TAC >> AP_TERM_TAC >>
  `x DIV 65536 = x DIV 256 DIV 256` by simp[arithmeticTheory.DIV_DIV_DIV_MULT] >>
  assume_tac (CONJUNCT1 (Q.SPEC `x` D256)) >> assume_tac (CONJUNCT1 (Q.SPEC `x DIV 256` D256)) >>
  `(x DIV 65536) MOD 256 = x DIV 65536` by simp[] >>
  qpat_x_assum `x DIV 65536 = _` (fn th => fs[th]) >>
  decide_tac
QED

Theorem imm_bytes_split[local]:
  x0 < 256 /\ x1 < 256 /\ x2 < 256 ==>
  imm_byte (n2w (x0 + 256 * x1 + 65536 * x2) : word32) 0 = x0 /\ imm_byte (n2w (x0 + 256 * x1 + 65536 * x2) : word32) 1 = x1 /\
  imm_byte (n2w (x0 + 256 * x1 + 65536 * x2) : word32) 2 = x2 /\ imm_byte (n2w (x0 + 256 * x1 + 65536 * x2) : word32) 3 = 0
Proof
  strip_tac >> `x0 + 256 * x1 + 65536 * x2 < 4294967296` by decide_tac >>
  simp[imm_byte_def, wordsTheory.w2n_n2w, wordsTheory.dimword_def] >>
  `(x0 + (256 * x1 + 65536 * x2)) DIV 256 = x1 + 256 * x2` by (irule arithmeticTheory.DIV_UNIQUE >> qexists_tac `x0` >> simp[]) >>
  `(x1 + 256 * x2) MOD 256 = x1` by (irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `x2` >> simp[]) >>
  `(x0 + (256 * x1 + 65536 * x2)) DIV 65536 = x2` by
    (irule arithmeticTheory.DIV_UNIQUE >> qexists_tac `x0 + 256 * x1` >> simp[]) >>
  `(x0 + (256 * x1 + 65536 * x2)) DIV 16777216 = 0` by simp[arithmeticTheory.DIV_EQ_0] >>
  simp[]
QED

(* The same, with the sum in the order the simplifier leaves it. *)
fun imm_form t =
  prove (``(x0:num) < 256 /\ (x1:num) < 256 /\ x2 < 256 ==> imm_byte (n2w ^t : word32) 0 = x0 /\ imm_byte (n2w ^t : word32) 1 = x1 /\
                                                   imm_byte (n2w ^t : word32) 2 = x2 /\ imm_byte (n2w ^t : word32) 3 = 0``,
         strip_tac >> `^t = x0 + 256 * x1 + 65536 * x2` by decide_tac >> pop_assum SUBST1_TAC >>
         irule imm_bytes_split >> simp[]);
val imm_bytes_forms = [imm_form ``65536 * (x2:num) + (256 * (x1:num) + (x0:num))``,
                       SIMP_RULE (srw_ss()) [] (Q.INST [`x2` |-> `0`] (imm_form ``256 * (x1:num) + (x0:num) + 65536 * (x2:num)``)),
                       SIMP_RULE (srw_ss()) [] (Q.INST [`x2` |-> `0`, `x1` |-> `0`] (imm_form ``(x0:num) + 256 * (x1:num) + 65536 * (x2:num)``))];

Theorem lane_of_code[local]:
  (lane_of n = SOME ln ==> lane_code ln = n) /\ lane_of (lane_code ln) = SOME ln /\ lane_code ln < 256
Proof
  Cases_on `ln` >> rw[lane_of_def, lane_code_def] >> rw[]
QED

Theorem flane_of_code[local]:
  (flane_of n = SOME fl ==> flane_code fl = n) /\ flane_of (flane_code fl) = SOME fl /\ flane_code fl < 256
Proof
  Cases_on `fl` >> rw[flane_of_def, flane_code_def] >> rw[]
QED

Theorem viop_of_code[local]:
  (viop_of n = SOME f ==> viop_code f = n) /\ viop_of (viop_code f) = SOME f /\ viop_code f < 256
Proof
  Cases_on `f` >> rw[viop_of_def, viop_code_def] >> rw[]
QED

Theorem vfop_of_code[local]:
  (vfop_of n = SOME f ==> vfop_code f = n) /\ vfop_of (vfop_code f) = SOME f /\ vfop_code f < 256
Proof
  Cases_on `f` >> rw[vfop_of_def, vfop_code_def] >> rw[]
QED

Theorem vbop_of_code[local]:
  (vbop_of n = SOME f ==> vbop_code f = n) /\ vbop_of (vbop_code f) = SOME f /\ vbop_code f < 256
Proof
  Cases_on `f` >> rw[vbop_of_def, vbop_code_def] >> rw[]
QED

Theorem vmop_of_code[local]:
  (vmop_of n = SOME f ==> vmop_code f = n) /\ vmop_of (vmop_code f) = SOME f /\ vmop_code f < 256
Proof
  Cases_on `f` >> rw[vmop_of_def, vmop_code_def] >> rw[]
QED

val codes = [lane_of_code, flane_of_code, viop_of_code, vfop_of_code, vbop_of_code, vmop_of_code];

Theorem imm_byte_lt[local]:
  imm_byte imm k < 256
Proof
  simp[imm_byte_def]
QED

Theorem vint_ok_n[local]:
  vint_ok f ln a b c n ==> n < 256
Proof
  Cases_on `ln` >> rw[vint_ok_def, lane_bytes_def] >> simp[]
QED

Theorem vmov_ok_n[local]:
  vmov_ok f ln a b c n ==> n < 256
Proof
  Cases_on `ln` >> Cases_on `f` >> rw[vmov_ok_def, lanes_def, lane_bytes_def] >> simp[]
QED

Definition dec_ok_def:
  dec_ok op a b c imm <=> case decode op a b c imm of NONE => T | SOME x => encode x = (op, a, b, c, imm) /\ instr_wf x
End

Theorem vdec_ok[local]:
  128 <= op ==> case vdecode op a b c imm of NONE => T | SOME x => encode x = (op, a, b, c, imm) /\ instr_wf x
Proof
  rw[vdecode_def] >> BasicProvers.EVERY_CASE_TAC >> gvs[] >> imp_res_tac imm_bytes_join >>
  imp_res_tac lane_of_code >> imp_res_tac flane_of_code >> imp_res_tac viop_of_code >> imp_res_tac vfop_of_code >>
  imp_res_tac vbop_of_code >> imp_res_tac vmop_of_code >> gvs[encode_def, instr_wf_def] >>
  qpat_x_assum `imm = _` (fn th => simp[Once th])
QED

(* Each opcode below 109 by itself, as separate theorems: one simplification of all of them at once takes minutes. *)
val each = List.tabulate (109, fn k =>
  prove (``dec_ok ^(numSyntax.term_of_int k) a b c imm``,
         simp[dec_ok_def, decode_def, alu_of_opcode_def] >> rw[encode_def, instr_wf_def, alu_opcode_def, w2n_32, is_reg_def]));

Theorem decode_small[local]:
  !op. op < 109 ==> dec_ok op a b c imm
Proof
  rpt (CONV_TAC (numLib.BOUNDED_FORALL_CONV (SIMP_CONV bool_ss [])) >> rewrite_tac each) >> simp[]
QED

Theorem decode_large[local]:
  109 <= op ==> dec_ok op a b c imm
Proof
  strip_tac >> simp[dec_ok_def] >>
  Cases_on `op < 128` >- simp[decode_def, alu_of_opcode_def] >>
  Cases_on `op = 132` >- (rw[decode_def] >> rw[encode_def, instr_wf_def]) >>
  Cases_on `op = 133` >- (rw[decode_def] >> rw[encode_def, instr_wf_def]) >>
  `decode op a b c imm = vdecode op a b c imm` by simp[decode_def] >> simp[vdec_ok]
QED

(* Whatever decodes is the canonical encoding of the instruction it decodes to, so there is no second encoding. *)
Theorem encode_decode:
  decode op a b c imm = SOME i ==> encode i = (op, a, b, c, imm) /\ instr_wf i
Proof
  strip_tac >> `dec_ok op a b c imm` by (Cases_on `op < 109` >> simp[decode_small, decode_large]) >> gvs[dec_ok_def]
QED

(* The else register of a sel rides in the immediate; being a register it is below 16, so it survives the round trip. *)
Theorem w2n_n2w_reg[local]:
  d < 16 ==> w2n (n2w d : word32) = d
Proof
  rpt strip_tac >> `d < 4294967296` by decide_tac >> simp[]
QED

(* Every well-formed instruction decodes from its encoding. *)
Theorem decode_encode:
  instr_wf i /\ encode i = (op, a, b, c, imm) ==> decode op a b c imm = SOME i
Proof
  Cases_on `i` >> TRY (Cases_on `e`) >> TRY (Cases_on `f`) >> TRY (Cases_on `a'`) >> TRY (Cases_on `w`) >>
  rw[encode_def, instr_wf_def, is_reg_def] >> simp[decode_def, alu_of_opcode_def, alu_opcode_def, is_reg_def, w2n_n2w_reg] >>
  TRY (Cases_on `a'` >> simp[alu_opcode_def, alu_of_opcode_def] >> NO_TAC) >>
  imp_res_tac vint_ok_n >> imp_res_tac vmov_ok_n >>
  simp([vdecode_def, viop_of_code, lane_of_code, vfop_of_code, flane_of_code, vbop_of_code, vmop_of_code] @ imm_bytes_forms) >>
  gvs[vflt_ok_def, is_reg_def]
QED

Theorem decode_op:
  decode op a b c imm = SOME i ==> encode_op i = op
Proof
  strip_tac >> drule encode_decode >> Cases_on `i` >> TRY (Cases_on `e`) >> TRY (Cases_on `f`) >> TRY (Cases_on `w`) >>
  rw[encode_def, encode_op_def]
QED

(* No cheat and no oracle. DISK_THM only marks a theorem read back from a stored theory. *)
val _ = List.app (fn (n, th) =>
          let val (oracles, axioms) = Tag.dest_tag (Thm.tag th)
              val bad = List.filter (fn t => t <> "DISK_THM") oracles
          in if null bad andalso null axioms then () else raise Fail (n ^ " rests on " ^ String.concatWith ", " (bad @ axioms)) end)
          [("encode_decode", encode_decode), ("decode_encode", decode_encode), ("decode_op", decode_op)];
