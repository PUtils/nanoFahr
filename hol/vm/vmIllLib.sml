(* The illegal opcode bytes, a range at a time. Stated as "not one of the valid opcodes", the hypothesis is 53 disequalities, and the
   arithmetic over them does not end; inside a range between valid opcodes, every test the VM and decode make is decided by the bounds. *)
structure vmIllLib =
struct
open HolKernel Parse boolLib bossLib vmTacsLib vmOpsLib vmFloatLib;

fun ill_hyp lo hi =
  let val b = ``w2n (p.code_byte (8 * s.pc))``
      val rng = ``^(numSyntax.term_of_int lo) <= ^b /\ ^b <= ^(numSyntax.term_of_int hi)``
  in ``rep k r m c h t.memory t.memaddrs t.be p s /\ layout k r m c h t.memaddrs p /\ s.stat = Running /\ s.fuel <> 0 /\
       s.pc < p.code_len /\ ^rng /\
       t.locals = FEMPTY |+ («k», ValWord k) /\ t.code = vm_code /\ 200 <= t.clock /\
       (!i. fetch p s.pc = SOME i ==> implemented i)`` end;

(* The VM's range tests reach the goal as w2n byte MOD 2 ** 64, which hides the bounds from the arithmetic. *)
val w2n8_mod = prove(``w2n (b : word8) MOD 18446744073709551616 = w2n b``,
  irule arithmeticTheory.LESS_MOD >> mp_tac (Q.ISPEC `b : word8` wordsTheory.w2n_lt) >> simp[]);

fun ill_thm lo hi = (``^(ill_hyp lo hi) ==> ^vm_concl``,
  setup_tac >> mods_tac >> keep_tac >> leaf_tac >> TRY (fs[w2n8_mod] >> NO_TAC) >> unimplemented_tac);
end
