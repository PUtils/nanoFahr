(* nf_execute: given a decoded instruction, runs what Step.exec says. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple NanoFahr.vst.Arith NanoFahr.vst.Memory
               NanoFahr.vst.Host NanoFahr.vst.Io.
Require NanoFahr.Encoding.
Import NanoFahr.Machine (Prog, State).

Section Dispatch.

Variable W : Type.
Variable host : S.Hosts W.
Variable world_rep : val -> W -> mpred.

Definition execute_spec :=
  DECLARE _nf_execute
  WITH pp : val, sh : share, shg : share, p : Prog, l : layout, s : val, st : State,
       i : M.instr, op : Z, a : Z, b : Z, c : Z, imm : Z, w : W
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar, tuchar, tuint ]
    PROP (readable_share sh; readable_share shg; prog_ok p l; running_ok p st;
          is_pointer_or_null (l_ctx l);
          M.encode i = (op, a, b, c, imm); M.instr_wf i = true;
          0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned; 0 <= c <= Byte.max_unsigned;
          0 <= imm <= Int.max_unsigned)
    PARAMS (pp; s; Vint (Int.repr op); Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c);
            Vint (Int.repr imm))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st; mem_rep p (l_mem l) st;
         data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l);
         func_ptr' (host_fn_spec W host world_rep) (l_host l);
         data_at_ Tsh (tarray tuchar (M.io_cap p)) (l_io_buf l);
         func_ptr' (host_io_fn_spec W host world_rep) (l_host_io l); world_rep (l_ctx l) w)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp;
         state_rep s (fst (S.exec host p st w i));
         mem_rep p (l_mem l) (fst (S.exec host p st w i));
         data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l);
         func_ptr' (host_fn_spec W host world_rep) (l_host l);
         data_at_ Tsh (tarray tuchar (M.io_cap p)) (l_io_buf l);
         func_ptr' (host_io_fn_spec W host world_rep) (l_host_io l); world_rep (l_ctx l) (snd (S.exec host p st w i))).

Definition Gprog6 : funspecs :=
  ltac:(with_library prog [goto_spec; li_spec; mov_spec; bnz_spec; jal_spec; jr_spec; halt_spec;
                           exec_alu_spec; exec_div_spec; exec_load_spec; exec_store_spec;
                           exec_host_spec W host world_rep; exec_hostio_spec W host world_rep; execute_spec]).

(* Every instruction but a host call ignores the host and keeps the world. *)
Lemma exec_not_host : forall p st w i, (forall c, i <> M.Host c) -> (forall c, i <> M.HostIo c) ->
  S.exec host p st w i = (after p st i, w).
Proof.
  intros p st w i N N2. destruct i; try reflexivity.
  - unfold after. cbn. destruct (M.regs st c =? 0); reflexivity.
  - unfold after. cbn. destruct (M.regs st c =? 0); reflexivity.
  - unfold after. cbn. destruct (S.in_bounds _ _ _); reflexivity.
  - unfold after. cbn. destruct (S.in_bounds _ _ _); reflexivity.
  - exfalso. apply (N cap). reflexivity.
  - exfalso. apply (N2 cap). reflexivity.
Qed.

(* Only a store changes memory. *)
Lemma after_keeps_mem : forall p st i,
  (forall wd a b imm, i <> M.Store wd a b imm) -> (forall c, i <> M.HostIo c) ->
  M.mem (after p st i) = M.mem st.
Proof.
  intros p st i N N2. unfold after.
  destruct i; try (exfalso; first [ eapply N; reflexivity | eapply N2; reflexivity ]); cbn;
    repeat match goal with
    | |- context [if ?c then _ else _] => destruct c
    end; cbn; rewrite ?goto_mem; reflexivity.
Qed.

Lemma mem_rep_after : forall p memp st i,
  (forall wd a b imm, i <> M.Store wd a b imm) -> (forall c, i <> M.HostIo c) ->
  mem_rep p memp (after p st i) = mem_rep p memp st.
Proof.
  intros. unfold mem_rep. rewrite after_keeps_mem by assumption. reflexivity.
Qed.

Ltac clear_ne :=
  repeat match goal with H : Int.unsigned _ <> Int.unsigned _ |- _ => clear H end.

Lemma exec_host_mem : forall p st w imm,
  M.mem (fst (S.exec host p st w (M.Host imm))) = M.mem st.
Proof.
  intros. cbn. destruct (M.granted p imm); [|reflexivity].
  destruct (S.h_word host imm (M.regs st 1) (M.regs st 2) w). cbn. apply goto_mem.
Qed.

Ltac close_simple :=
  forward;
  rewrite exec_not_host by (intros; discriminate);
  cbn [fst snd];
  rewrite ?mem_rep_after by (intros; discriminate);
  entailer!.

Ltac regs_of WF :=
  cbn [M.instr_wf] in WF; unfold M.regs3 in WF;
  repeat rewrite andb_true_iff in WF;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : M.is_reg _ = true |- _ => apply is_reg_range in H
  end.

Lemma body_nf_execute : semax_body Vprog Gprog6 f_nf_execute execute_spec.
Proof.
  start_function.
  match goal with E : M.encode _ = _ |- _ => rename E into Enc end.
  match goal with E : M.instr_wf _ = true |- _ => rename E into WF end.
  destruct i;
    [ | | | destruct op0 | | | destruct w0 | destruct w0 | | | | | | ];
    cbn in Enc; inversion Enc; subst; clear Enc; regs_of WF;
    forward_if; try (exfalso; lia); clear_ne.
  - (* halt *) forward_call (s, p, st, a). close_simple.
  - (* li *) forward_call (pp, sh, p, l, s, st, a, imm). close_simple.
  - (* mov *) forward_call (pp, sh, p, l, s, st, a, b). close_simple.
  - (* Add *) forward_call (pp, sh, p, l, s, st, M.Add, a, b, c). close_simple.
  - (* Sub *) forward_call (pp, sh, p, l, s, st, M.Sub, a, b, c). close_simple.
  - (* Mul *) forward_call (pp, sh, p, l, s, st, M.Mul, a, b, c). close_simple.
  - (* And *) forward_call (pp, sh, p, l, s, st, M.And, a, b, c). close_simple.
  - (* Or *) forward_call (pp, sh, p, l, s, st, M.Or, a, b, c). close_simple.
  - (* Xor *) forward_call (pp, sh, p, l, s, st, M.Xor, a, b, c). close_simple.
  - (* Shl *) forward_call (pp, sh, p, l, s, st, M.Shl, a, b, c). close_simple.
  - (* Shr *) forward_call (pp, sh, p, l, s, st, M.Shr, a, b, c). close_simple.
  - (* Ltu *) forward_call (pp, sh, p, l, s, st, M.Ltu, a, b, c). close_simple.
  - (* Eq *) forward_call (pp, sh, p, l, s, st, M.Eq, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, 26, M.Divu a b c, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, 27, M.Remu a b c, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.W8, a, b, imm). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.W64, a, b, imm). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.W8, a, b, imm). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.W64, a, b, imm). close_simple.
  - forward_call (pp, sh, p, l, s, st, imm).
    { match goal with Hr : running_ok _ _ |- _ => destruct Hr as [_ [Rr [Pr _]]] end.
      split; [apply imm_range64; rep_lia | auto]. }
    forward.
    rewrite exec_not_host by (intros; discriminate).
    cbn [fst snd].
    rewrite mem_rep_after by (intros; discriminate).
    change (after p st (M.Jmp imm)) with (S.goto p (M.regs st) (M.mem st) st imm).
    entailer!.
  - forward_call (pp, sh, p, l, s, st, a, imm). close_simple.
  - forward_call (pp, sh, p, l, s, st, a, imm). close_simple.
  - forward_call (pp, sh, p, l, s, st, a). close_simple.
  - forward_call (pp, sh, shg, p, l, s, st, imm, w).
    forward.
    unfold mem_rep. rewrite exec_host_mem. entailer!.
  - forward_call (pp, sh, shg, p, l, s, st, imm, w).
    forward.
    entailer!.
Qed.

End Dispatch.
