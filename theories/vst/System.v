(* nf_sys_step: one step of one instance. Other instances are not in the precondition,
   so by the frame rule they cannot be affected, which is isolation in C. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Host NanoFahr.vst.Io NanoFahr.vst.VmStep.
Import NanoFahr.Machine (Prog, State).

Section System.

Variable W : Type.
Variable host : S.Hosts W.
Variable world_rep : val -> W -> mpred.

Definition t_instance := Tstruct _nf_instance noattr.

Definition instance_vals (p : Prog) (l : layout) (st : State) : reptype t_instance :=
  (prog_vals p l, state_vals st).

Definition element (insts : val) (i : Z) : val :=
  offset_val (i * sizeof t_instance) insts.

Definition sys_step_spec :=
  DECLARE _nf_sys_step
  WITH insts : val, count : Z, i : Z, shc : share, shg : share,
       p : Prog, l : layout, st : State, w : W
  PRE [ tptr t_instance, tulong, tulong ]
    PROP (readable_share shc; readable_share shg; prog_ok p l; vm_step_pre st;
          is_pointer_or_null (l_ctx l); isptr insts;
          0 <= i < two64; 0 <= count < two64; i < count -> i <= Ptrofs.max_signed / sizeof t_instance)
    PARAMS (insts; Vlong (Int64.repr count); Vlong (Int64.repr i))
    SEP (if zlt i count
         then data_at Tsh t_instance (instance_vals p l st) (element insts i) *
              mem_rep p (l_mem l) st *
              data_at shc (tarray tuchar (M.code_len p * 8)) (code_vals p) (l_code l) *
              data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l) *
              func_ptr' (host_fn_spec W host world_rep) (l_host l) *
              data_at_ Tsh (tarray tuchar (M.io_cap p)) (l_io_buf l) *
              func_ptr' (host_io_fn_spec W host world_rep) (l_host_io l) * world_rep (l_ctx l) w
         else emp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (Int.repr (if zlt i count then 0 else 1)))
    SEP (if zlt i count
         then data_at Tsh t_instance (instance_vals p l (fst (S.step F host p st w))) (element insts i) *
              mem_rep p (l_mem l) (fst (S.step F host p st w)) *
              data_at shc (tarray tuchar (M.code_len p * 8)) (code_vals p) (l_code l) *
              data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l) *
              func_ptr' (host_fn_spec W host world_rep) (l_host l) *
              data_at_ Tsh (tarray tuchar (M.io_cap p)) (l_io_buf l) *
              func_ptr' (host_io_fn_spec W host world_rep) (l_host_io l) *
              world_rep (l_ctx l) (snd (S.step F host p st w))
         else emp).

Definition Gprog8 : funspecs :=
  ltac:(with_library prog [step_spec W host world_rep; sys_step_spec]).

Lemma instance_split : forall pv sv e,
  field_compatible t_instance [] e ->
  data_at Tsh t_instance (pv, sv) e =
  (data_at Tsh t_prog pv e * data_at Tsh t_state sv (offset_val (sizeof t_prog) e))%logic.
Proof.
  intros pv sv e FC.
  unfold_data_at (data_at _ _ _ e).
  rewrite (field_at_data_at Tsh t_instance (DOT _prog)).
  rewrite (field_at_data_at Tsh t_instance (DOT _state)).
  rewrite !field_address_offset by auto with field_compatible.
  assert (Ip : isptr e) by auto with field_compatible.
  replace (nested_field_offset t_instance (DOT _prog)) with 0 by reflexivity.
  replace (nested_field_offset t_instance (DOT _state)) with (sizeof t_prog) by reflexivity.
  rewrite isptr_offset_val_zero by assumption.
  reflexivity.
Qed.

Lemma body_nf_sys_step : semax_body Vprog Gprog8 f_nf_sys_step sys_step_spec.
Proof.
  start_function.
  forward_if.
  - rewrite ltu64 in H6 by assumption. apply Z.ltb_ge in H6.
    rewrite if_false by lia.
    forward.
    rewrite if_false by lia. rewrite if_false by lia. entailer!.
  - rewrite ltu64 in H6 by assumption. apply Z.ltb_lt in H6.
    rewrite if_true by lia.
    Intros.
    set (e := element insts i).
    assert_PROP (field_compatible t_instance [] e) by entailer!.
    unfold instance_vals.
    rewrite instance_split by assumption.
    Intros.
    fold (state_rep (offset_val (sizeof t_prog) e) st).
    forward_call (e, Tsh, shc, shg, p, l, offset_val (sizeof t_prog) e, st, w).
    { entailer!. unfold e, element, t_instance. simpl.
      destruct insts; try contradiction. simpl. rewrite ?Ptrofs.add_zero. rewrite (Z.mul_comm i). reflexivity. }
    forward.
    rewrite !if_true by lia.
    unfold instance_vals. fold e.
    rewrite instance_split by assumption.
    unfold state_rep.
    entailer!.
Qed.

End System.
