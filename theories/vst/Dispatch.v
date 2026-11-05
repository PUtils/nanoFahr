(* nf_execute: given a decoded instruction, runs what Step.exec says. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple NanoFahr.vst.Arith NanoFahr.vst.Float NanoFahr.vst.Memory
               NanoFahr.vst.Host NanoFahr.vst.Io.
Require NanoFahr.Encoding.
Import NanoFahr.Machine (Prog, State).

Section Dispatch.

Variable W : Type.
Variable host : S.Hosts W.
Variable world_rep : val -> W -> mpred.

Definition in_low (i : M.instr) : bool :=
  match i with M.Halt _ | M.Li _ _ | M.Mov _ _ | M.Ext _ _ _ => true | _ => false end.

Definition in_arith (i : M.instr) : bool :=
  match i with M.Alu _ _ _ _ | M.Divu _ _ _ | M.Remu _ _ _ | M.Divs _ _ _ | M.Rems _ _ _ => true | _ => false end.

Definition in_mem (i : M.instr) : bool :=
  match i with M.Load _ _ _ _ | M.Store _ _ _ _ => true | _ => false end.

Definition in_flow (i : M.instr) : bool :=
  match i with
  | M.Jmp _ | M.Bnz _ _ | M.Jal _ _ | M.Jr _ | M.Host _ | M.HostIo _ | M.Alu _ _ _ _ => true
  | _ => false
  end.

Definition in_float (i : M.instr) : bool :=
  match i with M.FBin _ _ _ _ | M.FCmp _ _ _ _ | M.FUn _ _ _ => true | _ => false end.

Definition low_spec :=
  DECLARE _nf_exec_low
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       i : M.instr, op : Z, a : Z, b : Z, c : Z, imm : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar, tuint ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; in_low i = true;
          M.encode i = (op, a, b, c, imm); M.instr_wf i = true;
          0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned; 0 <= c <= Byte.max_unsigned;
          0 <= imm <= Int.max_unsigned)
    PARAMS (pp; s; Vint (Int.repr op); Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr imm))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st; mem_rep p (l_mem l) st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st i); mem_rep p (l_mem l) (after p st i)).

Definition arith_spec :=
  DECLARE _nf_exec_arith
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       i : M.instr, op : Z, a : Z, b : Z, c : Z, imm : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar, tuchar ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; in_arith i = true;
          M.encode i = (op, a, b, c, imm); M.instr_wf i = true;
          0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned; 0 <= c <= Byte.max_unsigned;
          0 <= imm <= Int.max_unsigned)
    PARAMS (pp; s; Vint (Int.repr op); Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st; mem_rep p (l_mem l) st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st i); mem_rep p (l_mem l) (after p st i)).

Definition mem_spec :=
  DECLARE _nf_exec_mem
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       i : M.instr, op : Z, a : Z, b : Z, c : Z, imm : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar, tuint ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; in_mem i = true;
          M.encode i = (op, a, b, c, imm); M.instr_wf i = true;
          0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned; 0 <= c <= Byte.max_unsigned;
          0 <= imm <= Int.max_unsigned)
    PARAMS (pp; s; Vint (Int.repr op); Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr imm))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st; mem_rep p (l_mem l) st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st i); mem_rep p (l_mem l) (after p st i)).

Definition float_spec :=
  DECLARE _nf_exec_float
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       i : M.instr, op : Z, a : Z, b : Z, c : Z, imm : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar, tuchar ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; in_float i = true;
          M.encode i = (op, a, b, c, imm); M.instr_wf i = true;
          0 <= a <= Byte.max_unsigned; 0 <= b <= Byte.max_unsigned; 0 <= c <= Byte.max_unsigned;
          0 <= imm <= Int.max_unsigned)
    PARAMS (pp; s; Vint (Int.repr op); Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr c))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st; mem_rep p (l_mem l) st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st i); mem_rep p (l_mem l) (after p st i)).

Definition flow_spec :=
  DECLARE _nf_exec_flow
  WITH pp : val, sh : share, shg : share, p : Prog, l : layout, s : val, st : State,
       i : M.instr, op : Z, a : Z, b : Z, c : Z, imm : Z, w : W
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuchar, tuchar, tuint ]
    PROP (readable_share sh; readable_share shg; prog_ok p l; running_ok p st;
          is_pointer_or_null (l_ctx l); in_flow i = true;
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
         state_rep s (fst (S.exec F host p st w i));
         mem_rep p (l_mem l) (fst (S.exec F host p st w i));
         data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l);
         func_ptr' (host_fn_spec W host world_rep) (l_host l);
         data_at_ Tsh (tarray tuchar (M.io_cap p)) (l_io_buf l);
         func_ptr' (host_io_fn_spec W host world_rep) (l_host_io l); world_rep (l_ctx l) (snd (S.exec F host p st w i))).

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
         state_rep s (fst (S.exec F host p st w i));
         mem_rep p (l_mem l) (fst (S.exec F host p st w i));
         data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l);
         func_ptr' (host_fn_spec W host world_rep) (l_host l);
         data_at_ Tsh (tarray tuchar (M.io_cap p)) (l_io_buf l);
         func_ptr' (host_io_fn_spec W host world_rep) (l_host_io l); world_rep (l_ctx l) (snd (S.exec F host p st w i))).

Definition Gprog6 : funspecs :=
  ltac:(with_library prog [goto_spec; li_spec; mov_spec; bnz_spec; jal_spec; jr_spec; halt_spec;
                           exec_ext_spec; exec_alu_spec; exec_div_spec; exec_fbin_spec; exec_fcmp_spec; exec_fun1_spec;
                           exec_load_spec; exec_store_spec;
                           exec_host_spec W host world_rep; exec_hostio_spec W host world_rep;
                           low_spec; arith_spec; mem_spec; flow_spec; float_spec; execute_spec]).

(* Every instruction but a host call ignores the host and keeps the world. *)
Lemma exec_not_host : forall p st w i, (forall c, i <> M.Host c) -> (forall c, i <> M.HostIo c) ->
  S.exec F host p st w i = (after p st i, w).
Proof.
  intros p st w i N N2. destruct i; try reflexivity.
  - unfold after. cbn. destruct (M.regs st c =? 0); reflexivity.
  - unfold after. cbn. destruct (M.regs st c =? 0); reflexivity.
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
  M.mem (fst (S.exec F host p st w (M.Host imm))) = M.mem st.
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

Ltac close_pure :=
  forward; rewrite ?mem_rep_after by (intros; discriminate); entailer!.

Lemma body_nf_exec_low : semax_body Vprog Gprog6 f_nf_exec_low low_spec.
Proof.
  start_function.
  match goal with E : M.encode _ = _ |- _ => rename E into Enc end.
  match goal with E : M.instr_wf _ = true |- _ => rename E into WF end.
  destruct i; try discriminate; [ | | | destruct f ];
    cbn in Enc; inversion Enc; subst; clear Enc; regs_of WF;
    forward_if; try (exfalso; lia); clear_ne.
  - forward_call (s, p, st, a). close_pure.
  - forward_call (pp, sh, p, l, s, st, a, imm). close_pure.
  - forward_call (pp, sh, p, l, s, st, a, b). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Sext8, a, b). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Sext16, a, b). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Sext32, a, b). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Zext32, a, b). close_pure.
Qed.

Lemma body_nf_exec_arith : semax_body Vprog Gprog6 f_nf_exec_arith arith_spec.
Proof.
  start_function.
  match goal with E : M.encode _ = _ |- _ => rename E into Enc end.
  match goal with E : M.instr_wf _ = true |- _ => rename E into WF end.
  destruct i; try discriminate; [ destruct op0 | | | | ];
    cbn in Enc; inversion Enc; subst; clear Enc; regs_of WF;
    forward_if; try (exfalso; lia); clear_ne.
  - forward_call (pp, sh, p, l, s, st, M.Add, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Sub, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Mul, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.And, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Or, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Xor, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Shl, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Shr, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Ltu, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Eq, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Slt, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Sra, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Mulhu, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Cadd, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Csub, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.Cmul, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, 26, M.Divu a b c, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, 27, M.Remu a b c, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, 30, M.Divs a b c, a, b, c). close_pure.
  - forward_call (pp, sh, p, l, s, st, 31, M.Rems a b c, a, b, c). close_pure.
Qed.

Lemma body_nf_exec_mem : semax_body Vprog Gprog6 f_nf_exec_mem mem_spec.
Proof.
  start_function.
  match goal with E : M.encode _ = _ |- _ => rename E into Enc end.
  match goal with E : M.instr_wf _ = true |- _ => rename E into WF end.
  destruct i; try discriminate; destruct w;
    cbn in Enc; inversion Enc; subst; clear Enc; regs_of WF;
    forward_if; try (exfalso; lia); clear_ne.
  - forward_call (pp, sh, p, l, s, st, M.W8, a, b, imm). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.W16, a, b, imm). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.W32, a, b, imm). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.W64, a, b, imm). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.W8, a, b, imm). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.W16, a, b, imm). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.W32, a, b, imm). close_pure.
  - forward_call (pp, sh, p, l, s, st, M.W64, a, b, imm). close_pure.
Qed.

Lemma body_nf_exec_flow : semax_body Vprog Gprog6 f_nf_exec_flow flow_spec.
Proof.
  start_function.
  match goal with E : M.encode _ = _ |- _ => rename E into Enc end.
  match goal with E : M.instr_wf _ = true |- _ => rename E into WF end.
  destruct i; try discriminate; [ destruct op0 | | | | | | ];
    cbn in Enc; inversion Enc; subst; clear Enc; regs_of WF;
    forward_if; try (exfalso; lia); clear_ne.
  - forward_call (pp, sh, p, l, s, st, M.Add, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Sub, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Mul, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.And, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Or, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Xor, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Shl, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Shr, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Ltu, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Eq, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Slt, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Sra, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Mulhu, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Cadd, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Csub, a, b, c). close_simple.
  - forward_call (pp, sh, p, l, s, st, M.Cmul, a, b, c). close_simple.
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

Lemma body_nf_exec_float : semax_body Vprog Gprog6 f_nf_exec_float float_spec.
Proof.
  start_function.
  match goal with E : M.encode _ = _ |- _ => rename E into Enc end.
  match goal with E : M.instr_wf _ = true |- _ => rename E into WF end.
  destruct i; try discriminate; destruct f;
    cbn in Enc; inversion Enc; subst; clear Enc; regs_of WF.
  - forward_if; [ | exfalso; rep_lia ]. forward_call (pp, sh, p, l, s, st, M.FAdd, a, b, c). close_pure.
  - forward_if; [ | exfalso; rep_lia ]. forward_call (pp, sh, p, l, s, st, M.FSub, a, b, c). close_pure.
  - forward_if; [ | exfalso; rep_lia ]. forward_call (pp, sh, p, l, s, st, M.FMul, a, b, c). close_pure.
  - forward_if; [ | exfalso; rep_lia ]. forward_call (pp, sh, p, l, s, st, M.FDiv, a, b, c). close_pure.
  - forward_if; [ exfalso; rep_lia | ]. forward_if; [ | exfalso; rep_lia ].
    forward_call (pp, sh, p, l, s, st, M.FLt, a, b, c). close_pure.
  - forward_if; [ exfalso; rep_lia | ]. forward_if; [ | exfalso; rep_lia ].
    forward_call (pp, sh, p, l, s, st, M.FLe, a, b, c). close_pure.
  - forward_if; [ exfalso; rep_lia | ]. forward_if; [ | exfalso; rep_lia ].
    forward_call (pp, sh, p, l, s, st, M.FEq, a, b, c). close_pure.
  - forward_if; [ exfalso; rep_lia | ]. forward_if; [ exfalso; rep_lia | ].
    forward_call (pp, sh, p, l, s, st, M.FSqrt, a, b). close_pure.
  - forward_if; [ exfalso; rep_lia | ]. forward_if; [ exfalso; rep_lia | ].
    forward_call (pp, sh, p, l, s, st, M.IToF, a, b). close_pure.
  - forward_if; [ exfalso; rep_lia | ]. forward_if; [ exfalso; rep_lia | ].
    forward_call (pp, sh, p, l, s, st, M.FToI, a, b). close_pure.
  - forward_if; [ exfalso; rep_lia | ]. forward_if; [ exfalso; rep_lia | ].
    forward_call (pp, sh, p, l, s, st, M.FToS, a, b). close_pure.
  - forward_if; [ exfalso; rep_lia | ]. forward_if; [ exfalso; rep_lia | ].
    forward_call (pp, sh, p, l, s, st, M.SToF, a, b). close_pure.
Qed.

(* Which range an opcode falls in says which dispatcher can run the instruction. *)
Lemma family_of : forall i op a b c imm,
  M.encode i = (op, a, b, c, imm) ->
  (op < 16 -> in_low i = true) /\
  (16 <= op < 32 -> in_arith i = true) /\
  (32 <= op < 48 -> in_mem i = true) /\
  (48 <= op < 96 -> in_flow i = true) /\
  (96 <= op -> in_float i = true) /\
  0 <= op <= Byte.max_unsigned.
Proof.
  intros i op a b c imm E.
  destruct i; try destruct w; try destruct f; try destruct op0; cbn in E; inversion E; subst;
    rep_lia || (repeat split; try reflexivity; try rep_lia; intros; try reflexivity; try lia).
Qed.

Lemma exec_pure : forall p st w i,
  in_low i = true \/ in_arith i = true \/ in_mem i = true \/ in_float i = true ->
  S.exec F host p st w i = (after p st i, w).
Proof.
  intros p st w i H. apply exec_not_host; intros c E; subst i; cbn in H; intuition discriminate.
Qed.

Lemma body_nf_execute : semax_body Vprog Gprog6 f_nf_execute execute_spec.
Proof.
  start_function.
  match goal with E : M.encode _ = _ |- _ => rename E into Enc end.
  match goal with E : M.instr_wf _ = true |- _ => rename E into WF end.
  destruct (family_of _ _ _ _ _ _ Enc) as [Fl [Fa [Fm [Ff [Fd Rop]]]]].
  forward_if.
  - rename H into Hlow. assert (Hl : in_low i = true) by (apply Fl; rep_lia).
    forward_call (pp, sh, p, l, s, st, i, op, a, b, c, imm).
    rewrite (exec_pure p st w i) by auto. cbn [fst snd]. entailer!.
  - forward_if.
    + assert (Ha : in_arith i = true) by (apply Fa; rep_lia).
      forward_call (pp, sh, p, l, s, st, i, op, a, b, c, imm).
      rewrite (exec_pure p st w i) by auto. cbn [fst snd]. entailer!.
    + forward_if.
      * assert (Hm : in_mem i = true) by (apply Fm; rep_lia).
        forward_call (pp, sh, p, l, s, st, i, op, a, b, c, imm).
        rewrite (exec_pure p st w i) by auto. cbn [fst snd]. entailer!.
      * forward_if.
        -- assert (Hf : in_flow i = true) by (apply Ff; rep_lia).
           forward_call (pp, sh, shg, p, l, s, st, i, op, a, b, c, imm, w).
           entailer!.
        -- assert (Hd : in_float i = true) by (apply Fd; rep_lia).
           forward_call (pp, sh, p, l, s, st, i, op, a, b, c, imm).
           rewrite (exec_pure p st w i) by auto. cbn [fst snd]. entailer!.
Qed.

End Dispatch.
