(* The instructions that touch only registers and the pc. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep.
Import NanoFahr.Machine (Prog, State).

Definition sext32_spec :=
  DECLARE _nf_sext32
  WITH imm : Z
  PRE [ tuint ]
    PROP (0 <= imm <= Int.max_unsigned)
    PARAMS (Vint (Int.repr imm))
    SEP ()
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (S.sext32 imm)))
    SEP ().

Definition goto_spec :=
  DECLARE _nf_goto
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State, t : Z
  PRE [ tptr t_prog, tptr t_state, tulong ]
    PROP (readable_share sh; prog_ok p l; 0 <= t < two64; M.stat st = M.Running;
          0 <= M.pc st < M.code_len p)
    PARAMS (pp; s; Vlong (Int64.repr t))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp;
         state_rep s (S.goto p (M.regs st) (M.mem st) st t)).

Definition li_spec :=
  DECLARE _nf_exec_li
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State, a : Z, imm : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuint ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; 0 <= a < 16;
          0 <= imm <= Int.max_unsigned)
    PARAMS (pp; s; Vint (Int.repr a); Vint (Int.repr imm))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st (M.Li a imm))).

Definition mov_spec :=
  DECLARE _nf_exec_mov
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State, a : Z, b : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; 0 <= a < 16; 0 <= b < 16)
    PARAMS (pp; s; Vint (Int.repr a); Vint (Int.repr b))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st (M.Mov a b))).

Definition bnz_spec :=
  DECLARE _nf_exec_bnz
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State, a : Z, imm : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuint ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; 0 <= a < 16; 0 <= imm <= Int.max_unsigned)
    PARAMS (pp; s; Vint (Int.repr a); Vint (Int.repr imm))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st (M.Bnz a imm))).

Definition jal_spec :=
  DECLARE _nf_exec_jal
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State, a : Z, imm : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuint ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; 0 <= a < 16; 0 <= imm <= Int.max_unsigned)
    PARAMS (pp; s; Vint (Int.repr a); Vint (Int.repr imm))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st (M.Jal a imm))).

Definition jr_spec :=
  DECLARE _nf_exec_jr
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State, a : Z
  PRE [ tptr t_prog, tptr t_state, tuchar ]
    PROP (readable_share sh; prog_ok p l; running_ok p st; 0 <= a < 16)
    PARAMS (pp; s; Vint (Int.repr a))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s (after p st (M.Jr a))).

Definition halt_spec :=
  DECLARE _nf_exec_halt
  WITH s : val, p : Prog, st : State, a : Z
  PRE [ tptr t_state, tuchar ]
    PROP (running_ok p st; 0 <= a < 16)
    PARAMS (s; Vint (Int.repr a))
    SEP (state_rep s st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (state_rep s (after p st (M.Halt a))).

Definition Gprog : funspecs := ltac:(with_library prog [sext32_spec; goto_spec; li_spec; mov_spec; bnz_spec; jal_spec; jr_spec; halt_spec]).

Lemma body_nf_sext32 : semax_body Vprog Gprog f_nf_sext32 sext32_spec.
Proof.
  start_function.
  forward.
  forward_if (PROP () LOCAL (temp _v (Vlong (Int64.repr (S.sext32 imm)))) SEP ()).
  - forward. entailer!. unfold S.sext32.
    assert (H9 : imm >= 2147483648) by exact H0.
    destruct (Z.ltb_spec imm 2147483648); [lia|]. reflexivity.
  - forward. entailer!. unfold S.sext32.
    assert (H9 : imm < 2147483648) by exact H0.
    destruct (Z.ltb_spec imm 2147483648); [reflexivity|lia].
  - forward.
Qed.

Ltac use_ltu E :=
  match goal with
  | H : Int64.ltu _ _ = _ |- _ => rewrite ltu64 in H by assumption; rename H into E
  end.

Lemma body_nf_goto : semax_body Vprog Gprog f_nf_goto goto_spec.
Proof.
  start_function.
  unfold state_rep.
  destruct H as [C0 [C1 _]].
  assert (Hlen : 0 <= M.code_len p < two64) by (unfold two64; lia).
  forward.
  forward_if.
  - forward.
    use_ltu E. apply Z.ltb_lt in E.
    entailer!.
    unfold state_rep, S.goto.
    replace (andb (0 <=? t) (t <? M.code_len p)) with true
      by (symmetry; apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    unfold state_vals. cbn [fst snd M.regs M.pc M.fuel M.stat]. rewrite H1.
    cbn [halt_code status_code]. apply derives_refl.
  - forward.
    use_ltu E. apply Z.ltb_ge in E.
    entailer!.
    unfold state_rep, S.goto.
    replace (andb (0 <=? t) (t <? M.code_len p)) with false
      by (symmetry; apply andb_false_iff; right; apply Z.ltb_ge; lia).
    unfold state_vals. cbn [fst snd M.regs M.pc M.fuel M.stat]. rewrite H1.
    cbn [halt_code status_code]. apply derives_refl.
Qed.

(* Stores r[a] := v, then the goto that ends every register instruction. *)
Ltac finish_write pp sh p l s st a v target :=
  rewrite (regs_write st a v) by assumption;
  fold (state_rep s (with_regs st (S.set_reg (M.regs st) a v)));
  forward_call (pp, sh, p, l, s, with_regs st (S.set_reg (M.regs st) a v), target);
  [ .. | forward ].

Lemma body_nf_exec_li : semax_body Vprog Gprog f_nf_exec_li li_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  unfold state_rep, state_vals.
  forward.
  forward.
  forward_call (imm).
  forward.
  finish_write pp sh p l s st a (S.sext32 imm) (M.pc st + 1).
Qed.

(* Reads r[i] from the C array as a Vlong. *)
Ltac read_reg st i :=
  forward; [ rewrite Znth_regs by assumption; entailer! | rewrite Znth_regs by assumption ].

Lemma body_nf_exec_mov : semax_body Vprog Gprog f_nf_exec_mov mov_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  unfold state_rep, state_vals.
  forward.
  forward.
  read_reg st b.
  forward.
  finish_write pp sh p l s st a (M.regs st b) (M.pc st + 1).
Qed.

Lemma body_nf_exec_jal : semax_body Vprog Gprog f_nf_exec_jal jal_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (imm_range64 imm H2) as Hi.
  unfold state_rep, state_vals.
  forward.
  forward.
  forward.
  change (Int.signed (Int.repr 1)) with 1. rewrite add64_repr.
  finish_write pp sh p l s st a (M.pc st + 1) imm.
Qed.

Lemma body_nf_exec_jr : semax_body Vprog Gprog f_nf_exec_jr jr_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P F]]].
  pose proof (reg_range st a W) as Hra.
  unfold state_rep, state_vals.
  read_reg st a.
  fold (state_vals st). fold (state_rep s st).
  forward_call (pp, sh, p, l, s, st, M.regs st a).
  forward.
Qed.

Lemma body_nf_exec_halt : semax_body Vprog Gprog f_nf_exec_halt halt_spec.
Proof.
  start_function.
  destruct H as [W [R [P F]]].
  unfold state_rep, state_vals. rewrite R.
  read_reg st a.
  forward.
  forward.
  entailer!.
Qed.

Lemma body_nf_exec_bnz : semax_body Vprog Gprog f_nf_exec_bnz bnz_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (reg_range st a W) as Hra.
  pose proof (imm_range64 imm H2) as Hi.
  unfold state_rep, state_vals.
  forward.
  forward.
  read_reg st a.
  fold (state_vals st). fold (state_rep s st).
  forward_if.
  - assert (E : M.regs st a = 0) by (apply repr64_zero; assumption).
    forward_call (pp, sh, p, l, s, st, M.pc st + 1).
    forward.
    rewrite after_bnz, E. cbn [Z.eqb]. entailer!.
  - assert (E : M.regs st a <> 0) by (intro Z0; apply H0; rewrite Z0; reflexivity).
    forward_call (pp, sh, p, l, s, st, imm).
    forward.
    rewrite after_bnz. replace (M.regs st a =? 0) with false by (symmetry; apply Z.eqb_neq; exact E).
    entailer!.
Qed.
