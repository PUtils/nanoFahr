(* What the sign extensions need beyond op_thm: leaf_tac unfolds ext_eval, and the sw2sw it leaves sends simp into a search that does
   not end. The VM's sext8/16/32 are proved to give ext_eval, and the machine's Ext gives it too, so here ext_eval stays folded. *)
structure vmExtLib =
struct
open HolKernel Parse boolLib bossLib preamble wordsLib blastLib vmTacsLib
     panSemTheory panLangTheory vmProgTheory machineTheory arithTheory helpersTheory callsTheory funsTheory vmStepTheory vmOpsLib;

val ext_leaf_tac =
  qpat_x_assum `!i. fetch _ _ = SOME _ ==> _` (fn th => fn (asl, w) =>
    let val th' = SIMP_RULE (srw_ss()) ([fetch_def, LET_THM, module_on_def, decode_def, is_reg_def, alu_of_opcode_def, imm_forms,
                                         implemented_def] @ map ASSUME asl) th
    in if concl th' ~~ F then ACCEPT_TAC (CONTR w th') (asl, w) else ALL_TAC (asl, w) end) >>
  simp[panSemTheory.state_component_equality, PULL_EXISTS] >>
  simp[step_def, step_cost_1, fetch_def, LET_THM, module_on_def, decode_def, is_reg_def, alu_of_opcode_def, imm_forms] >>
  simp[exec_def, goto_def, set_reg_def, goto_mem_def, imm_forms, WORD_LO, w2n_n2w, n2w_w2n, arithmeticTheory.LESS_MOD,
       in_bounds_def, width_bytes_def, mem_write_def] >>
  TRY (`s.pc + 1 < 2 ** 64` by fs[]) >> TRY (simp[word_add_n2w, nums]) >> rw[] >>
  TRY (simp[combinTheory.APPLY_UPDATE_THM, addr_ne, stat_code_def, mlb_upd, reg_eq, imm_forms, WORD_LO, w2n_n2w, n2w_w2n, arithmeticTheory.LESS_MOD]) >>
  rw[] >> fs[imm_forms, WORD_LO, w2n_n2w, n2w_w2n, arithmeticTheory.LESS_MOD, in_bounds_def, width_bytes_def, mem_write_def];

(* Zext32: the VM masks with 0xFFFFFFFF, the machine goes through word32 and back. *)
val zext32 = BBLAST_PROVE ``(w2w (w2w (x : word64) : word32) : word64) = 0xFFFFFFFFw && x``;
fun zext_thm n = (``^(op_hyp n) ==> ^vm_concl``, setup_tac >> leaf_tac >> simp[zext32]);

fun ext_thm n = (``^(op_hyp n) ==> ^vm_concl``, setup_tac >> ext_leaf_tac);
end
