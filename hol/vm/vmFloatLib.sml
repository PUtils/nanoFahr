(* What the opcodes the VM does not implement yet need beyond op_thm: floats and host calls trap Illegal in the VM, so their theorems hold
   because the machine's instruction is then not implemented, or decodes to nothing as well. *)
structure vmFloatLib =
struct
open HolKernel Parse boolLib bossLib wordsLib blastLib vmTacsLib vmOpsLib machineTheory vmStepTheory;

(* fetch reads the code at s.pc * 8 + k, the VM's assumptions say 8 * s.pc + k. *)
val mul8 = prove(``!n:num. n * 8 = 8 * n``, MATCH_ACCEPT_TAC arithmeticTheory.MULT_COMM);

(* The VM tests the f64 module as mods & 1, the machine as word_bit 0: mods_bit, in either operand order, makes them one fact. *)
val mods_tac = RULE_ASSUM_TAC (REWRITE_RULE [mods_bit, ONCE_REWRITE_RULE [wordsTheory.WORD_AND_COMM] mods_bit]);

(* The VM's test that the immediate is 0 is an OR of shifted code bytes, in whatever order simp leaves it: say instead that each byte
   is 0w, which the machine's imm_of_bytes reads at once. *)
fun is_cb t = can (match_term ``(pp : machine$prog).code_byte nn``) t;
fun split_zero th =
  let val (l, r) = dest_eq (concl th)
      val _ = if r ~~ ``0w : word64`` then () else raise ERR "split_zero" "not zero"
      val bs = op_mk_set aconv (find_terms is_cb l)
      val _ = if null bs then raise ERR "split_zero" "no bytes" else ()
      val goal = mk_eq (concl th, list_mk_conj (map (fn b => mk_eq (b, ``0w : word8``)) bs))
  in EQ_MP (prove (goal, REWRITE_TAC [GSYM wordsTheory.w2w_def] >> BBLAST_TAC)) th end;
val imm_split_tac = RULE_ASSUM_TAC (fn th => split_zero th handle _ => th);

(* leaf_tac uses the instruction hypothesis up before its own case splits decide the decode. A copy kept for after them shows that a
   float instruction the machine would execute is not implemented, which closes the branch. *)
val keep_tac = qpat_assum `!i. fetch _ _ = SOME _ ==> _` assume_tac;
val unimplemented_tac = imm_split_tac >>
  qpat_x_assum `!i. fetch _ _ = SOME _ ==> _` (fn th => fn (asl, w) =>
    ACCEPT_TAC (CONTR w (SIMP_RULE (srw_ss()) ([mul8, fetch_def, LET_THM, module_on_def, decode_def, is_reg_def, alu_of_opcode_def,
      imm_of_bytes_def, implemented_def] @ map ASSUME asl) th)) (asl, w));

val trap_tac = setup_tac >> mods_tac >> keep_tac >> leaf_tac >> unimplemented_tac;
fun trap_thm n = (``^(op_hyp n) ==> ^vm_concl``, trap_tac);
val illegal_trap_thm = (``^illegal_hyp ==> ^vm_concl``, trap_tac);
end
