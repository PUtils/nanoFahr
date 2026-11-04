(* The capability boundary in C: nf_exec_host calls the host exactly when the model
   says it may, with exactly the capability and arguments the model names. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple.
Import NanoFahr.Machine (Prog, State).

Definition table_vals (l : layout) : list val :=
  map (fun x => Vint (Int.repr x)) (l_table l).

Section Host.

Variable W : Type.

(* What the embedder supplies: the model's host function, and how its world looks in C. *)
Variable host : S.Hosts W.
Variable world_rep : val -> W -> mpred.

(* The contract a C host function must meet. It sees only its world, the capability
   number and two words, and it leaves the instance's state alone by framing. *)
Definition host_fn_spec : funspec :=
  WITH ctx : val, cap : Z, a0 : Z, a1 : Z, w : W
  PRE [ tptr tvoid, tuint, tulong, tulong ]
    PROP (0 <= cap <= Int.max_unsigned; 0 <= a0 < two64; 0 <= a1 < two64)
    PARAMS (ctx; Vint (Int.repr cap); Vlong (Int64.repr a0); Vlong (Int64.repr a1))
    SEP (world_rep ctx w)
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (fst (S.h_word host cap a0 a1 w))))
    SEP (world_rep ctx (snd (S.h_word host cap a0 a1 w))).

Definition exec_host_spec :=
  DECLARE _nf_exec_host
  WITH pp : val, sh : share, shg : share, p : Prog, l : layout, s : val, st : State,
       imm : Z, w : W
  PRE [ tptr t_prog, tptr t_state, tuint ]
    PROP (readable_share sh; readable_share shg; prog_ok p l; running_ok p st;
          0 <= imm <= Int.max_unsigned; is_pointer_or_null (l_ctx l))
    PARAMS (pp; s; Vint (Int.repr imm))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st;
         data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l);
         func_ptr' host_fn_spec (l_host l); world_rep (l_ctx l) w)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp;
         state_rep s (fst (S.exec F host p st w (M.Host imm)));
         data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l);
         func_ptr' host_fn_spec (l_host l);
         world_rep (l_ctx l) (snd (S.exec F host p st w (M.Host imm)))).

Definition Gprog5 : funspecs := ltac:(with_library prog [goto_spec; exec_host_spec]).

Lemma exec_host_granted : forall p st w imm, M.granted p imm = true ->
  S.exec F host p st w (M.Host imm) =
    let (ret, w') := S.h_word host imm (M.regs st 1) (M.regs st 2) w in
    (S.goto p (S.set_reg (M.regs st) 0 ret) (M.mem st) st (M.pc st + 1), w').
Proof. intros p st w imm G. cbn. rewrite G. reflexivity. Qed.

Lemma exec_host_denied : forall p st w imm, M.granted p imm = false ->
  S.exec F host p st w (M.Host imm) = (S.with_stat st (M.Trapped M.BadCap), w).
Proof. intros p st w imm G. cbn. rewrite G. reflexivity. Qed.

Lemma Znth_table : forall (d : Inhabitant val) l i, 0 <= i < Zlength (l_table l) ->
  @Znth val d i (table_vals l) = Vint (Int.repr (Znth i (l_table l))).
Proof.
  intros d l i Hi. unfold table_vals. rewrite Znth_map by assumption. reflexivity.
Qed.

Lemma body_nf_exec_host : semax_body Vprog Gprog5 f_nf_exec_host exec_host_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W0 [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (reg_range st 1 W0) as R1.
  pose proof (reg_range st 2 W0) as R2.
  pose proof H as Hok. destruct H as [_ [_ [G0 [G1 [_ [G2 [G3 _]]]]]]].
  rewrite ptrofs_signed_bound in G0.
  assert (Hi : 0 <= imm < two64) by (apply imm_range64; assumption).
  assert (Hg : 0 <= l_granted_len l < two64) by (unfold two64; lia).
  unfold state_rep, state_vals, prog_vals.
  forward. forward. forward. forward.
  forward.
  forward.
  rewrite (Znth_regs _ _ 1), (Znth_regs _ _ 2) by lia.
  assert (Hu : Int.unsigned (Int.repr imm) = imm) by (apply Int.unsigned_repr; assumption).
  forward_if.
  - rewrite Hu in *.
    assert (D : M.granted p imm = false).
    { rewrite G3. replace (andb (0 <=? imm) (imm <? l_granted_len l)) with false; [reflexivity|].
      symmetry. apply andb_false_iff. right. apply Z.ltb_ge. lia. }
    forward.
    forward.
    rewrite exec_host_denied by assumption.
    entailer!.
    unfold state_rep, state_vals, S.with_stat, prog_vals.
    cbn [fst snd M.regs M.pc M.fuel M.stat]. rewrite R. cbn [halt_code status_code]. cancel.
  - rewrite Hu in *.
    assert (Hz : 0 <= Znth imm (l_table l) <= Byte.max_unsigned).
    { pose proof G2 as G2'. rewrite Forall_Znth in G2'. apply G2'. lia. }
    forward.
    { rewrite Znth_table by lia. entailer!. rep_lia. }
    rewrite Znth_table by lia.
    forward.
    rewrite zext8, Z.mod_small by rep_lia.
    forward_if.
    + assert (Zx : Znth imm (l_table l) = 0).
      { exact H0. }
      assert (D : M.granted p imm = false).
      { rewrite G3. replace (andb (0 <=? imm) (imm <? l_granted_len l)) with true.
        - rewrite Zx. reflexivity.
        - symmetry. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
      forward.
      forward.
      rewrite exec_host_denied by assumption.
      entailer!.
      unfold state_rep, state_vals, S.with_stat, prog_vals.
      cbn [fst snd M.regs M.pc M.fuel M.stat]. rewrite R. cbn [halt_code status_code]. cancel.
    + assert (Nx : Znth imm (l_table l) <> 0).
      { exact H0. }
      assert (D : M.granted p imm = true).
      { rewrite G3. replace (andb (0 <=? imm) (imm <? l_granted_len l)) with true.
        - replace (Znth imm (l_table l) =? 0) with false
            by (symmetry; apply Z.eqb_neq; exact Nx). reflexivity.
        - symmetry. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
      forward.
      forward.
      forward_call (l_ctx l, imm, M.regs st 1, M.regs st 2, w).
      forward.
      change (l_code l, (Vlong (Int64.repr (M.code_len p)), (l_mem l, (Vlong (Int64.repr (M.mem_size p)),
              (l_granted l, (Vlong (Int64.repr (l_granted_len l)), (l_host l, (l_ctx l, (l_host_io l, (l_io_buf l, (Vlong (Int64.repr (M.io_cap p)), Vlong (Int64.repr (M.modules p)))))))))))))
        with (prog_vals p l).
      assert (H00 : 0 <= 0 < 16) by lia.
      finish_write pp sh p l s st 0 (fst (S.h_word host imm (M.regs st 1) (M.regs st 2) w)) (M.pc st + 1).
      rewrite exec_host_granted by assumption.
      destruct (S.h_word host imm (M.regs st 1) (M.regs st 2) w) as [ret w'].
      cbn [fst snd]. rewrite goto_with_regs. entailer!.
Qed.

End Host.
