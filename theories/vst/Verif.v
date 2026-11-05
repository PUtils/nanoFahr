(* Every function in src/nf_vm.c, proved against one shared list of specifications.
   Each function was proved in its own file, assuming only the specifications of the
   functions it calls. This checks those assumptions are all the same list, so no file
   relied on a promise another file did not keep. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple NanoFahr.vst.Arith NanoFahr.vst.Memory
               NanoFahr.vst.Decode NanoFahr.vst.Float NanoFahr.vst.Host NanoFahr.vst.Io NanoFahr.vst.Dispatch NanoFahr.vst.VmStep
               NanoFahr.vst.System NanoFahr.vst.SysRun.

Section Verif.

Variable W : Type.
Variable host : S.Hosts W.
Variable world_rep : val -> W -> mpred.

(* In the order the functions appear in the C, with a vacuous entry for each of
   CompCert's runtime externals, none of which nf_vm.c calls. *)
Definition all_specs : funspecs :=
  ltac:(old_with_library prog [ goto_spec; sext32_spec; in_bounds_spec; load_spec; store_spec; copy_in_spec; copy_out_spec; is_reg_spec; is_zero_spec; shape_a_spec; shape_a_imm_spec; shape_ab_spec; shape_abc_spec; shape_ab_imm_spec; shape_imm_spec; canonical_spec; mulhu_spec; ovadd_spec; ovsub_spec; mulhs_spec; cadd_spec; csub_spec; cmul_spec; ext_spec; alu_spec; div_eval_spec; canon64_spec; canon32_spec; fadd_spec; fsub_spec; fmul_spec; fdiv_spec; fbin_spec; is_nan_spec; fkey_spec; fcmp_spec; signed_as_spec; ftoi_spec; itof_spec; ftos_spec; stof_spec; sqrt_raw_spec; fsqrt_spec; fun1_spec; module_on_spec; cost_spec; halt_spec; li_spec; mov_spec; exec_ext_spec; exec_alu_spec; exec_div_spec; exec_fbin_spec; exec_fcmp_spec; exec_fun1_spec; exec_load_spec; exec_store_spec; bnz_spec; jal_spec; jr_spec; exec_host_spec W host world_rep; exec_hostio_spec W host world_rep; low_spec; arith_spec; mem_spec; flow_spec W host world_rep; float_spec; execute_spec W host world_rep; step_spec W host world_rep; sys_step_spec W host world_rep; sys_run_spec W host world_rep ]).

(* What is assumed of nf_sqrt.c, the one function here that is not proved. *)
Definition sqrt_raw_assumption (Espec : OracleKind) : Prop :=
  match snd sqrt_raw_spec with
  | mk_funspec _ _ A P Q _ _ =>
      semax_external (EF_external "nf_sqrt_raw" (mksignature (Xfloat :: nil) Xfloat cc_default)) A P Q
  end.

Lemma all_functions_correct {Espec : OracleKind} (Sqrt : sqrt_raw_assumption Espec) :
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
  semax_func_cons (body_nf_ovadd).
  semax_func_cons (body_nf_ovsub).
  semax_func_cons (body_nf_mulhs).
  semax_func_cons (body_nf_cadd).
  semax_func_cons (body_nf_csub).
  semax_func_cons (body_nf_cmul).
  semax_func_cons (body_nf_ext).
  semax_func_cons (body_nf_alu).
  semax_func_cons (body_nf_div_eval).
  semax_func_cons (body_nf_canon64).
  semax_func_cons (body_nf_canon32).
  semax_func_cons (body_nf_fadd).
  semax_func_cons (body_nf_fsub).
  semax_func_cons (body_nf_fmul).
  semax_func_cons (body_nf_fdiv).
  semax_func_cons (body_nf_fbin).
  semax_func_cons (body_nf_is_nan).
  semax_func_cons (body_nf_fkey).
  semax_func_cons (body_nf_fcmp).
  semax_func_cons (body_nf_signed_as).
  semax_func_cons (body_nf_ftoi).
  semax_func_cons (body_nf_itof).
  semax_func_cons (body_nf_ftos).
  semax_func_cons (body_nf_stof).
  hnf in Sqrt.
  eapply semax_func_cons_ext;
    [ reflexivity | reflexivity | left; reflexivity
    | semax_func_cons_ext_tc; apply (typecheck_return_value is_float); exact I
    | LookupID | LookupB | apply Sqrt | ].
  semax_func_cons (body_nf_fsqrt).
  semax_func_cons (body_nf_fun1).
  semax_func_cons (body_nf_module_on).
  semax_func_cons (body_nf_cost).
  semax_func_cons (body_nf_exec_halt).
  semax_func_cons (body_nf_exec_li).
  semax_func_cons (body_nf_exec_mov).
  semax_func_cons (body_nf_exec_ext).
  semax_func_cons (body_nf_exec_alu).
  semax_func_cons (body_nf_exec_div).
  semax_func_cons (body_nf_exec_fbin).
  semax_func_cons (body_nf_exec_fcmp).
  semax_func_cons (body_nf_exec_fun1).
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
  semax_func_cons (body_nf_exec_float W host world_rep).
  semax_func_cons (body_nf_execute W host world_rep).
  semax_func_cons (body_nf_step W host world_rep).
  semax_func_cons (body_nf_sys_step W host world_rep).
  semax_func_cons (body_nf_sys_run W host world_rep).
Qed.

End Verif.
