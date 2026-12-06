(* NTL to IA-32 (docs/design/translator-ia32.md): what each instruction the backend uses does, as HOL4's IA-32 model
   (examples/machine-code/instruction-set-models/x86) has it.

   abs ebp s is the part of a model state the code works on: the registers, eip, the flags and the 32 words of the register block at
   EBP. ins_step: an instruction whose bytes are at eip steps, by the model's X86_NEXT, to a state whose abs is what aexec
   (ia32InsScript.sml) says, with the register block still readable and writable, and no byte outside it changed. x86_Lib's
   x86_step evaluates the model's decoder and semantics on each instruction's bytes, with displacements and immediates left as
   variables; each instance is proved from that, for every choice of registers. run_correct is the same for a run of n
   instructions of a code list placed at base. *)
Theory ia32Step
Ancestors
  words ia32Ins x86_ x86_icache x86_seq_monad x86_opsem x86_ast x86_coretypes bit_list
Libs
  wordsLib blastLib x86_Lib

Definition bytes_at_def:
  bytes_at s (a : word32) [] = T /\
  bytes_at s a (b :: bs) = (XREAD_INSTR a s = SOME b /\ bytes_at s (a + 1w) bs)
End
Definition blk_ok_def:
  blk_ok (ebp : word32) s <=> !k. k < 128 ==> CAN_XREAD_MEM (ebp + n2w k) s /\ CAN_XWRITE_MEM (ebp + n2w k) s
End
Definition xm_def:
  xm ((r,e,f,m,i) : x86_state) = m
End
Definition xi_def:
  xi ((r,e,f,m,i) : x86_state) = i
End
Definition frame_def:
  frame (ebp : word32) s t <=> (!a. (!k. k < 128 ==> a <> ebp + n2w k) ==> xm t a = xm s a) /\ xi t = xi s
End
Definition abs_def:
  abs ebp s = <| R := (\r. XREAD_REG r s) ; E := XREAD_EIP s ; F := (\f. XREAD_EFLAG f s) ;
                 B := (\j. if j < 32 then XREAD_MEM2_WORD (ebp + n2w (4 * j)) s else 0w) |>
End
Theorem sw2sw_small:
  k < 128 ==> sw2sw (n2w k : word8) = (n2w k : word32)
Proof
  strip_tac >>
  `!x : word8. x <+ 128w ==> sw2sw x = (w2w x : word32)` by BBLAST_TAC >>
  pop_assum (qspec_then `n2w k` mp_tac) >> simp [wordsTheory.WORD_LO, wordsTheory.w2w_def]
QED
Theorem addr_norm:
  (0w : word32) + a + n2w x + n2w y = a + n2w (x + y) /\ (0w : word32) + a + n2w x = a + n2w x /\
  (a : word32) + n2w x + n2w y = a + n2w (x + y)
Proof
  rewrite_tac [GSYM WORD_ADD_ASSOC, word_add_n2w, WORD_ADD_0]
QED
load "intLib";
Theorem slot_ne:
  j < 32 /\ j' < 32 /\ u < 4 /\ u' < 4 ==>
  ((ebp : word32) + n2w (4 * j + u) = ebp + n2w (4 * j' + u') <=> j = j' /\ u = u')
Proof
  strip_tac >> rewrite_tac [WORD_EQ_ADD_LCANCEL, n2w_11] >>
  `4 * j + u < dimword (:32) /\ 4 * j' + u' < dimword (:32)` by simp [dimword_def] >>
  simp [arithmeticTheory.LESS_MOD] >> intLib.COOPER_TAC
QED
Theorem read_write_word:
  j < 32 /\ j' < 32 ==>
  XREAD_MEM2_WORD ((ebp : word32) + n2w (4 * j)) (XWRITE_MEM2_WORD (ebp + n2w (4 * j')) w s) =
  if j = j' then w else XREAD_MEM2_WORD (ebp + n2w (4 * j)) s
Proof
  strip_tac >> rewrite_tac [XREAD_MEM2_WORD_def, XWRITE_MEM2_WORD_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >>
  asm_simp_tac std_ss [XREAD_CLAUSES, slot_ne] >> rw [] >>
  simp [word2bytes_thm, EL_thm, bit_listTheory.bytes2word_def] >> BBLAST_TAC
QED
Theorem frame_refl:
  frame ebp s s
Proof
  rw [frame_def]
QED
Theorem frame_trans:
  frame ebp s t /\ frame ebp t u ==> frame ebp s u
Proof
  rw [frame_def] >> metis_tac []
QED
Theorem frame_simple:
  frame ebp s (XWRITE_REG r w s) /\ frame ebp s (XWRITE_EIP e s) /\ frame ebp s (XWRITE_EFLAG f b s) /\
  (frame ebp s t ==> frame ebp s (XWRITE_REG r w t) /\ frame ebp s (XWRITE_EIP e t) /\ frame ebp s (XWRITE_EFLAG f b t))
Proof
  PairCases_on `s` >> PairCases_on `t` >> rw [frame_def, XWRITE_REG_def, XWRITE_EIP_def, XWRITE_EFLAG_def, xm_def, xi_def]
QED
Theorem frame_mem2:
  frame ebp s t /\ k < 128 ==> frame ebp s (XWRITE_MEM2 (ebp + n2w k) x t)
Proof
  PairCases_on `s` >> PairCases_on `t` >>
  rw [frame_def, XWRITE_MEM2_def, xm_def, xi_def, combinTheory.APPLY_UPDATE_THM] >> metis_tac []
QED
Theorem frame_word:
  frame ebp s t /\ j < 32 ==> frame ebp s (XWRITE_MEM2_WORD (ebp + n2w (4 * j)) w t)
Proof
  rewrite_tac [XWRITE_MEM2_WORD_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >> strip_tac >>
  rpt (match_mp_tac frame_mem2 >> reverse conj_tac >- decide_tac) >> first_assum ACCEPT_TAC
QED
Theorem frame_instr:
  frame ebp s t /\ (!k. k < 128 ==> a <> ebp + n2w k) ==> XREAD_INSTR a t = XREAD_INSTR a s
Proof
  PairCases_on `s` >> PairCases_on `t` >> rw [frame_def, XREAD_INSTR_def, xm_def, xi_def] >> metis_tac []
QED
Theorem blk_simple:
  blk_ok ebp t ==> blk_ok ebp (XWRITE_REG r w t) /\ blk_ok ebp (XWRITE_EIP e t) /\ blk_ok ebp (XWRITE_EFLAG f b t)
Proof
  rw [blk_ok_def] >> metis_tac [CAN_XREAD_XWRITE_THM]
QED
Theorem blk_mem2:
  blk_ok ebp t /\ k < 128 ==> blk_ok ebp (XWRITE_MEM2 (ebp + n2w k) x t)
Proof
  rw [blk_ok_def] >> metis_tac [CAN_XREAD_XWRITE_THM]
QED
Theorem blk_word:
  blk_ok ebp t /\ j < 32 ==> blk_ok ebp (XWRITE_MEM2_WORD (ebp + n2w (4 * j)) w t)
Proof
  rewrite_tac [XWRITE_MEM2_WORD_def, GSYM WORD_ADD_ASSOC, word_add_n2w] >> strip_tac >>
  rpt (match_mp_tac blk_mem2 >> reverse conj_tac >- decide_tac) >> first_assum ACCEPT_TAC
QED
Theorem blk_can:
  blk_ok ebp s /\ j < 32 /\ u < 4 ==> CAN_XREAD_MEM (ebp + n2w (4 * j + u)) s /\ CAN_XWRITE_MEM (ebp + n2w (4 * j + u)) s
Proof
  rw [blk_ok_def]
QED
Theorem blk_can2:
  blk_ok ebp s /\ j < 32 ==>
  (!u. u < 4 ==> CAN_XREAD_MEM (ebp + n2w (4 * j + u)) s /\ CAN_XWRITE_MEM (ebp + n2w (4 * j + u)) s) /\
  CAN_XREAD_MEM (ebp + n2w (4 * j)) s /\ CAN_XWRITE_MEM (ebp + n2w (4 * j)) s
Proof
  rw [blk_ok_def]
QED
Theorem read_word_simple:
  XREAD_MEM2_WORD a (XWRITE_REG r w s) = XREAD_MEM2_WORD a s /\ XREAD_MEM2_WORD a (XWRITE_EIP e s) = XREAD_MEM2_WORD a s /\
  XREAD_MEM2_WORD a (XWRITE_EFLAG f b s) = XREAD_MEM2_WORD a s
Proof
  rewrite_tac [XREAD_MEM2_WORD_def, XREAD_CLAUSES]
QED

Theorem blk_simple_eq:
  (blk_ok ebp (XWRITE_REG r w t) <=> blk_ok ebp t) /\ (blk_ok ebp (XWRITE_EIP e t) <=> blk_ok ebp t) /\
  (blk_ok ebp (XWRITE_EFLAG f b t) <=> blk_ok ebp t)
Proof
  PairCases_on `t` >>
  rw [blk_ok_def, XWRITE_REG_def, XWRITE_EIP_def, XWRITE_EFLAG_def, CAN_XREAD_MEM, CAN_XWRITE_MEM]
QED
Theorem frame_simple_eq:
  (frame ebp s (XWRITE_REG r w t) <=> frame ebp s t) /\ (frame ebp s (XWRITE_EIP e t) <=> frame ebp s t) /\
  (frame ebp s (XWRITE_EFLAG f b t) <=> frame ebp s t)
Proof
  PairCases_on `t` >> rw [frame_def, XWRITE_REG_def, XWRITE_EIP_def, XWRITE_EFLAG_def, xm_def, xi_def]
QED
val side_tac =
  rewrite_tac [blk_simple_eq, frame_simple_eq] >>
  rpt ((match_mp_tac blk_word ORELSE match_mp_tac frame_word) >> reverse conj_tac >- simp []) >>
  rewrite_tac [frame_refl] >> first_assum ACCEPT_TAC;
fun inst_goal ins = ``!s ebp A'. bytes_at s (XREAD_EIP s) (enc ^ins) /\ XREAD_REG EBP s = ebp /\ blk_ok ebp s /\
     aexec ^ins (abs ebp s) = SOME A' ==>
     ?t. X86_NEXT s = SOME t /\ abs ebp t = A' /\ blk_ok ebp t /\ frame ebp s t``;
val norm_rw = [GSYM WORD_ADD_ASSOC, word_add_n2w, WORD_ADD_0];
val flag_rw = [pzs_def, arith_flags_def, logic_flags_def, carry_flags_def, erased_def, add_with_carry_out_def,
  sub_with_borrow_out_def, word_signed_overflow_add_def, word_signed_overflow_sub_def, bool2num_def];

val ins_rw = [aexec_def, scratch_def, enc_def, bytes_at_def, imm_bytes_def, rnum_def, bop_rm_def, bop_n_def, sop_n_def,
  bop_do_def, bop_ok_def, bop_res_def, bop_flags_def, cf_def, sop_eval_def, LET_THM];
val my_ss = simpLib.remove_ssfrags ["word arith", "word subtract", "word shift", "normalizer", "Omega", "cooper", "int_arith",
                                     "INT_REDUCE", "intReduce", "integer"] (srw_ss ());
Theorem read_over_word:
  XREAD_REG r (XWRITE_MEM2_WORD a w s) = XREAD_REG r s /\ XREAD_EIP (XWRITE_MEM2_WORD a w s) = XREAD_EIP s /\
  XREAD_EFLAG f (XWRITE_MEM2_WORD a w s) = XREAD_EFLAG f s
Proof
  rewrite_tac [XWRITE_MEM2_WORD_def, XREAD_CLAUSES]
QED
val abs_rw = [abs_def, put_def, next_def, ast_component_equality, FUN_EQ_THM, XREAD_CLAUSES, read_word_simple,
              combinTheory.APPLY_UPDATE_THM, enc_length, read_write_word, read_over_word] @ flag_rw;


fun inst_tac split th =
  rpt gen_tac >> strip_tac >>
  full_simp_tac my_ss (abs_def :: AllCaseEqs () :: ins_rw) >>
  rpt (qpat_x_assum `?x. _` strip_assume_tac) >> full_simp_tac std_ss norm_rw >>
  qpat_x_assum `_ = A'` (SUBST1_TAC o SYM) >>
  mp_tac th >> impl_tac
  >- (asm_simp_tac arith_ss [sw2sw_small] >> rewrite_tac norm_rw >>
      TRY (drule_all blk_can2 >> strip_tac >> simp []) >> NO_TAC) >>
  strip_tac >> (if split then Cases_on `THE (XREAD_EFLAG X_ZF s)` else ALL_TAC) >>
  asm_simp_tac std_ss [] >> asm_simp_tac arith_ss [sw2sw_small] >> rewrite_tac norm_rw >>
  rpt conj_tac >>
  FIRST [asm_simp_tac my_ss abs_rw >> (if split then rewrite_tac norm_rw else ALL_TAC) >>
         rpt conj_tac >> TRY (Cases >> simp [] >> NO_TAC) >> rw [] >> fs [] >> NO_TAC,
         side_tac];

(* ---- Every instance ---- *)

fun hx n = let val s = Int.fmt StringCvt.HEX n in if size s = 1 then "0" ^ s else s end;
val i8 = ``imm8 : word8``;
val i32 = ``imm32 : word32``;
val slot = [i8 |-> ``n2w (4 * j) : word8``];
val imm = [i32 |-> ``w : word32``];
val regs = [(``EAX``, 0), (``ECX``, 1), (``EDX``, 2), (``EBX``, 3)];
val bops = [(``BAdd``, 0x03, 0), (``BAdc``, 0x13, 2), (``BSub``, 0x2B, 5), (``BSbb``, 0x1B, 3), (``BAnd``, 0x23, 4),
            (``BOr``, 0x0B, 1), (``BXor``, 0x33, 6), (``BCmp``, 0x3B, 7)];
val sops = [(``SShl``, 4), (``SShr``, 5), (``SSar``, 7)];
fun mk c args = list_mk_comb (c, args);
val j = ``j : num`` and w = ``w : word32`` and k = ``k : num``;
val instances =
  List.concat [
    map (fn (r, n) => (mk ``Ld`` [r, j], "8B" ^ hx (0x45 + 8 * n), slot, false)) regs,
    map (fn (r, n) => (mk ``St`` [j, r], "89" ^ hx (0x45 + 8 * n), slot, false)) regs,
    List.concat (map (fn (b, c, _) => map (fn (r, n) => (mk ``Op`` [b, r, j], hx c ^ hx (0x45 + 8 * n), slot, false)) regs) bops),
    List.concat (map (fn (b, c, _) => List.concat (map (fn (r1, n1) => map (fn (r2, n2) =>
      (mk ``OpR`` [b, r1, r2], hx c ^ hx (0xC0 + 8 * n1 + n2), [], false)) regs) regs)) bops),
    List.concat (map (fn (b, _, m) => map (fn (r, n) => (mk ``OpI`` [b, r, w], "81" ^ hx (0xC0 + 8 * m + n), imm, false)) regs) bops),
    List.concat (map (fn (r1, n1) => map (fn (r2, n2) => (mk ``MovR`` [r1, r2], "8B" ^ hx (0xC0 + 8 * n1 + n2), [], false)) regs) regs),
    map (fn (r, n) => (mk ``MovI`` [r, w], hx (0xB8 + n), imm, false)) regs,
    [(mk ``MulM`` [j], "F765", slot, false)],
    List.concat (map (fn (s, m) => map (fn (r, n) =>
      (mk ``Sh`` [s, r, k], "C1" ^ hx (0xC0 + 8 * m + n), [i8 |-> ``n2w k : word8``], false)) regs) sops),
    map (fn (r, n) => (mk ``TestI`` [r, w], "F7" ^ hx (0xC0 + n), imm, false)) regs,
    [(mk ``Je`` [k], "74", [i8 |-> ``n2w k : word8``], true)]];

val inst_thms = map (fn (ins, hex, sub, split) => GEN_ALL (prove (inst_goal ins, inst_tac split (INST sub (x86_step hex)))))
                    instances;

fun split_tac (g as (_, w)) =
  case List.filter (fn v => List.exists (fn ty => type_of v = ty) [``:Xreg``, ``:bop``, ``:sop``]) (free_vars w) of
    [] => NO_TAC g
  | v :: _ => STRUCT_CASES_TAC (ISPEC v (TypeBase.nchotomy_of (type_of v))) g;

(* ---- One lemma for every instruction ---- *)

Theorem ins_step:
  !i s ebp A'. bytes_at s (XREAD_EIP s) (enc i) /\ XREAD_REG EBP s = ebp /\ blk_ok ebp s /\
               aexec i (abs ebp s) = SOME A' ==>
               ?t. X86_NEXT s = SOME t /\ abs ebp t = A' /\ blk_ok ebp t /\ frame ebp s t
Proof
  Cases >> rpt split_tac >>
  FIRST [FIRST (map MATCH_ACCEPT_TAC inst_thms), simp [aexec_def, scratch_def]]
QED
