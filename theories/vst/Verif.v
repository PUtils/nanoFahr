(* Every function in src/nf_vm.c, proved against one shared list of specifications.
   Each function was proved in its own file, assuming only the specifications of the
   functions it calls. This checks those assumptions are all the same list, so no file
   relied on a promise another file did not keep. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple NanoFahr.vst.Arith NanoFahr.vst.Memory
               NanoFahr.vst.Decode NanoFahr.vst.Host NanoFahr.vst.Io NanoFahr.vst.Dispatch NanoFahr.vst.VmStep
               NanoFahr.vst.System NanoFahr.vst.SysRun.

Section Verif.

Variable W : Type.
Variable host : S.Hosts W.
Variable world_rep : val -> W -> mpred.

(* In the order the functions appear in the C, with a vacuous entry for each of
   CompCert's runtime externals, none of which nf_vm.c calls. *)
Definition all_specs : funspecs :=
  ltac:(old_with_library prog [ goto_spec; sext32_spec; in_bounds_spec; load_spec; store_spec; copy_in_spec; copy_out_spec; is_reg_spec; is_zero_spec; shape_a_spec; shape_a_imm_spec; shape_ab_spec; shape_abc_spec; shape_ab_imm_spec; shape_imm_spec; canonical_spec; mulhu_spec; ext_spec; alu_spec; div_eval_spec; cost_spec; halt_spec; li_spec; mov_spec; exec_ext_spec; exec_alu_spec; exec_div_spec; exec_load_spec; exec_store_spec; bnz_spec; jal_spec; jr_spec; exec_host_spec W host world_rep; exec_hostio_spec W host world_rep; low_spec; arith_spec; mem_spec; flow_spec W host world_rep; execute_spec W host world_rep; step_spec W host world_rep; sys_step_spec W host world_rep; sys_run_spec W host world_rep ]).

Lemma all_functions_correct {Espec : OracleKind} :
  semax_func Vprog all_specs (Genv.globalenv prog) (prog_funct prog) all_specs.
Proof.
  unfold all_specs.
  change (prog_funct prog) with (prog_funct' global_definitions).
  prove_semax_prog_setup_globalenv.
  cbv [global_definitions prog_funct'].
  semax_func_cons (body_nf_goto).
  semax_func_cons (body_nf_sext32).
  semax_func_cons (body_nf_in_bounds).
  semax_func_cons (body_nf_load).
  semax_func_cons (body_nf_store).
  semax_func_cons (body_nf_copy_in).
  semax_func_cons (body_nf_copy_out).
  semax_func_cons (body_nf_is_reg).
  semax_func_cons (body_nf_is_zero).
  semax_func_cons (body_nf_shape_a).
  semax_func_cons (body_nf_shape_a_imm).
  semax_func_cons (body_nf_shape_ab).
  semax_func_cons (body_nf_shape_abc).
  semax_func_cons (body_nf_shape_ab_imm).
  semax_func_cons (body_nf_shape_imm).
  semax_func_cons (body_nf_canonical).
  semax_func_cons (body_nf_mulhu).
  semax_func_cons (body_nf_ext).
  semax_func_cons (body_nf_alu).
  semax_func_cons (body_nf_div_eval).
  semax_func_cons (body_nf_cost).
  semax_func_cons (body_nf_exec_halt).
  semax_func_cons (body_nf_exec_li).
  semax_func_cons (body_nf_exec_mov).
  semax_func_cons (body_nf_exec_ext).
  semax_func_cons (body_nf_exec_alu).
  semax_func_cons (body_nf_exec_div).
  semax_func_cons (body_nf_exec_load).
  semax_func_cons (body_nf_exec_store).
  semax_func_cons (body_nf_exec_bnz).
  semax_func_cons (body_nf_exec_jal).
  semax_func_cons (body_nf_exec_jr).
  semax_func_cons (body_nf_exec_host W host world_rep).
  semax_func_cons (body_nf_exec_hostio W host world_rep).
  semax_func_cons (body_nf_exec_low W host world_rep).
  semax_func_cons (body_nf_exec_arith W host world_rep).
  semax_func_cons (body_nf_exec_mem W host world_rep).
  semax_func_cons (body_nf_exec_flow W host world_rep).
  semax_func_cons (body_nf_execute W host world_rep).
  semax_func_cons (body_nf_step W host world_rep).
  semax_func_cons (body_nf_sys_step W host world_rep).
  semax_func_cons (body_nf_sys_run W host world_rep).
Qed.

End Verif.
