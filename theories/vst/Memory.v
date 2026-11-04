(* Bounds checks, and the loops that read and write memory. This is where the sandbox
   boundary is actually enforced in C. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple.
Import NanoFahr.Machine (Prog, State).

Definition in_bounds_spec :=
  DECLARE _nf_in_bounds
  WITH pp : val, sh : share, p : Prog, l : layout, ea : Z, n : Z
  PRE [ tptr t_prog, tulong, tulong ]
    PROP (readable_share sh; prog_ok p l; 0 <= ea < two64; 0 <= n < two64)
    PARAMS (pp; Vlong (Int64.repr ea); Vlong (Int64.repr n))
    SEP (data_at sh t_prog (prog_vals p l) pp)
  POST [ tint ]
    PROP ()
    RETURN (Vint (if S.in_bounds p ea n then Int.one else Int.zero))
    SEP (data_at sh t_prog (prog_vals p l) pp).

Definition load_spec :=
  DECLARE _nf_load
  WITH pp : val, sh : share, p : Prog, l : layout, st : State, ea : Z, n : Z
  PRE [ tptr t_prog, tulong, tulong ]
    PROP (readable_share sh; prog_ok p l; Invariants.state_wf st;
          S.in_bounds p ea n = true; n = 1 \/ n = 2 \/ n = 4 \/ n = 8)
    PARAMS (pp; Vlong (Int64.repr ea); Vlong (Int64.repr n))
    SEP (data_at sh t_prog (prog_vals p l) pp; mem_rep p (l_mem l) st)
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (S.load_le (M.mem st) ea (Z.to_nat n))))
    SEP (data_at sh t_prog (prog_vals p l) pp; mem_rep p (l_mem l) st).

Definition store_spec :=
  DECLARE _nf_store
  WITH pp : val, sh : share, p : Prog, l : layout, st : State, ea : Z, n : Z, v : Z
  PRE [ tptr t_prog, tulong, tulong, tulong ]
    PROP (readable_share sh; prog_ok p l; S.in_bounds p ea n = true; n = 1 \/ n = 2 \/ n = 4 \/ n = 8;
          0 <= v < two64)
    PARAMS (pp; Vlong (Int64.repr ea); Vlong (Int64.repr n); Vlong (Int64.repr v))
    SEP (data_at sh t_prog (prog_vals p l) pp; mem_rep p (l_mem l) st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp;
         data_at Tsh (tarray tuchar (M.mem_size p))
           (mem_vals (M.mem_size p) (S.mem_write (M.mem st) ea n v)) (l_mem l)).

Definition exec_load_spec :=
  DECLARE _nf_exec_load
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       wd : M.width, a : Z, b : Z, imm : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuint, tulong ]
    PROP (readable_share sh; prog_ok p l; running_ok p st;
          0 <= a < 16; 0 <= b < 16; 0 <= imm <= Int.max_unsigned)
    PARAMS (pp; s; Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr imm);
            Vlong (Int64.repr (S.width_bytes wd)))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st; mem_rep p (l_mem l) st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp;
         state_rep s (after p st (M.Load wd a b imm)); mem_rep p (l_mem l) st).

Definition exec_store_spec :=
  DECLARE _nf_exec_store
  WITH pp : val, sh : share, p : Prog, l : layout, s : val, st : State,
       wd : M.width, a : Z, b : Z, imm : Z
  PRE [ tptr t_prog, tptr t_state, tuchar, tuchar, tuint, tulong ]
    PROP (readable_share sh; prog_ok p l; running_ok p st;
          0 <= a < 16; 0 <= b < 16; 0 <= imm <= Int.max_unsigned)
    PARAMS (pp; s; Vint (Int.repr a); Vint (Int.repr b); Vint (Int.repr imm);
            Vlong (Int64.repr (S.width_bytes wd)))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st; mem_rep p (l_mem l) st)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp;
         state_rep s (after p st (M.Store wd a b imm));
         mem_rep p (l_mem l) (after p st (M.Store wd a b imm))).

Definition Gprog3 : funspecs :=
  ltac:(with_library prog [in_bounds_spec; load_spec; store_spec; sext32_spec; goto_spec;
                           exec_load_spec; exec_store_spec]).

Ltac norm_sub :=
  match goal with H : Int64.ltu (Int64.sub _ _) _ = _ |- _ => rewrite sub64_repr in H end.

Lemma body_nf_in_bounds : semax_body Vprog Gprog3 f_nf_in_bounds in_bounds_spec.
Proof.
  start_function.
  pose proof (mem_size_range p l H) as M0.
  assert (Hm : 0 <= M.mem_size p < two64) by (unfold two64; lia).
  assert (Hn : 0 <= n < two64) by assumption.
  forward.
  forward_if.
  - use_ltu Hl. apply Z.ltb_lt in Hl.
    assert (E : S.in_bounds p ea n = false).
    { unfold S.in_bounds. apply andb_false_iff. right. apply Z.leb_gt. lia. }
    forward. rewrite E. entailer!.
  - use_ltu Hl. apply Z.ltb_ge in Hl.
    forward.
    assert (Hd : 0 <= M.mem_size p - n < two64) by lia.
    forward_if.
    + norm_sub. use_ltu Hx. apply Z.ltb_lt in Hx.
      assert (E : S.in_bounds p ea n = false).
      { unfold S.in_bounds. apply andb_false_iff. right. apply Z.leb_gt. lia. }
      forward. rewrite E. entailer!.
    + norm_sub. use_ltu Hx. apply Z.ltb_ge in Hx.
      assert (E : S.in_bounds p ea n = true).
      { unfold S.in_bounds. apply andb_true_iff. split; [apply Z.leb_le|apply Z.leb_le]; lia. }
      forward. rewrite E. entailer!.
Qed.

Lemma body_nf_load : semax_body Vprog Gprog3 f_nf_load load_spec.
Proof.
  start_function.
  pose proof (in_bounds_true _ _ _ H1) as [EA0 EA1].
  pose proof (mem_size_range p l H) as M0.
  assert (Hn : 0 < n <= 8) by lia.
  assert (Hea : 0 <= ea < two64) by (unfold two64; lia).
  unfold mem_rep.
  destruct H0 as [W0 [W1 _]].
  forward.
  forward.
  forward_while (EX i : Z,
    PROP (0 <= i <= n)
    LOCAL (temp _v (Vlong (Int64.repr (S.load_le (M.mem st) (ea + i) (Z.to_nat (n - i)))));
           temp _i (Vlong (Int64.repr i));
           temp _p pp; temp _ea (Vlong (Int64.repr ea)); temp _n (Vlong (Int64.repr n)))
    SEP (data_at sh t_prog (prog_vals p l) pp;
         data_at Tsh (tarray tuchar (M.mem_size p)) (mem_vals (M.mem_size p) (M.mem st)) (l_mem l))).
  - Exists n. entailer!. replace (n - n) with 0 by lia. reflexivity.
  - entailer!.
  - forward.
    change (Int.signed (Int.repr 1)) with 1. rewrite sub64_repr.
    forward.
    assert (Hx : 0 <= ea + (i - 1) < M.mem_size p) by lia.
    forward.
    { rewrite Znth_mem by lia. entailer!. apply byte_tc. apply W1. }
    rewrite Znth_mem by lia.
    forward.
    forward.
    Exists (i - 1).
    entailer!.
    pose proof (W1 (ea + (i - 1))) as Wb.
    rewrite Int.unsigned_repr by rep_lia.
    replace (n - (i - 1)) with ((n - i) + 1) by lia.
    rewrite load_step by lia.
    replace (ea + (i - 1) + 1) with (ea + i) by lia.
    do 2 f_equal. lia.
  - assert (i = 0) by lia. subst i.
    rewrite Z.add_0_r, Z.sub_0_r.
    forward.
Qed.

Lemma body_nf_store : semax_body Vprog Gprog3 f_nf_store store_spec.
Proof.
  start_function.
  pose proof (in_bounds_true _ _ _ H0) as [EA0 EA1].
  pose proof (mem_size_range p l H) as M0.
  assert (Hn : 0 < n <= 8) by lia.
  unfold mem_rep.
  forward.
  forward_while (EX i : Z,
    PROP (0 <= i <= n)
    LOCAL (temp _i (Vlong (Int64.repr i));
           temp _p pp; temp _ea (Vlong (Int64.repr ea)); temp _n (Vlong (Int64.repr n));
           temp _v (Vlong (Int64.repr v)))
    SEP (data_at sh t_prog (prog_vals p l) pp;
         data_at Tsh (tarray tuchar (M.mem_size p))
           (mem_vals (M.mem_size p) (S.mem_write (M.mem st) ea i v)) (l_mem l))).
  - Exists 0. entailer!. rewrite mem_vals_write0. apply derives_refl.
  - entailer!.
  - assert (Hi64 : 0 <= i < two64) by (unfold two64; lia).
    assert (Hn64 : 0 <= n < two64) by (unfold two64; lia).
    use_ltu Hlt. apply Z.ltb_lt in Hlt.
    forward.
    assert (Hx : 0 <= ea + i < M.mem_size p) by lia.
    assert (Hi8 : 0 <= i < 8) by lia.
    forward.
    { entailer!. apply shift_tc. assumption. }
    rewrite store_byte by assumption.
    rewrite mem_vals_write_step by lia.
    forward.
    Exists (i + 1).
    entailer!.
  - assert (Hi64 : 0 <= i < two64) by (unfold two64; lia).
    assert (Hn64 : 0 <= n < two64) by (unfold two64; lia).
    use_ltu Hlt. apply Z.ltb_ge in Hlt.
    assert (i = n) by lia. subst i. forward.
  entailer!.
Qed.

Lemma width_cases : forall wd,
  S.width_bytes wd = 1 \/ S.width_bytes wd = 2 \/ S.width_bytes wd = 4 \/ S.width_bytes wd = 8.
Proof. destruct wd; cbn; auto. Qed.

Lemma width_nat_bytes : forall wd, Z.to_nat (S.width_bytes wd) = S.width_nat wd.
Proof. destruct wd; reflexivity. Qed.

Lemma wrap_range64 : forall v, 0 <= M.wrap v < two64.
Proof. intro v. apply Invariants.wrap_range. Qed.

Lemma after_load : forall p st wd a b imm,
  after p st (M.Load wd a b imm) =
  (if S.in_bounds p (M.wrap (M.regs st b + S.sext32 imm)) (S.width_bytes wd)
   then S.goto p (S.set_reg (M.regs st) a
          (S.load_le (M.mem st) (M.wrap (M.regs st b + S.sext32 imm)) (S.width_nat wd)))
          (M.mem st) st (M.pc st + 1)
   else S.with_stat st (M.Trapped M.MemFault)).
Proof.
  intros. unfold after. cbn. destruct (S.in_bounds _ _ _); reflexivity.
Qed.

Lemma body_nf_exec_load : semax_body Vprog Gprog3 f_nf_exec_load exec_load_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (width_cases wd) as Hw.
  set (ea := M.wrap (M.regs st b + S.sext32 imm)).
  assert (Hea : 0 <= ea < two64) by apply wrap_range64.
  unfold state_rep, state_vals.
  forward.
  forward.
  read_reg st b.
  forward_call (imm).
  forward.
  assert (Eea : Int64.add (Int64.repr (M.regs st b)) (Int64.repr (S.sext32 imm)) = Int64.repr ea).
  { rewrite add64_repr. unfold ea. rewrite repr_wrap. reflexivity. }
  rewrite Eea.
  assert (Hw8 : 0 <= S.width_bytes wd < two64) by (unfold two64; lia).
  forward_call (pp, sh, p, l, ea, S.width_bytes wd).
  destruct (S.in_bounds p ea (S.width_bytes wd)) eqn:B.
  - forward_if.
    + exfalso. apply Int.one_not_zero. assumption.
    + forward_call (pp, sh, p, l, st, ea, S.width_bytes wd).
      forward.
      finish_write pp sh p l s st a
        (S.load_le (M.mem st) ea (Z.to_nat (S.width_bytes wd))) (M.pc st + 1).
      rewrite after_load. fold ea. rewrite B, goto_with_regs, width_nat_bytes. cancel.
  - forward_if.
    + forward.
      forward.
      rewrite after_load. fold ea. rewrite B.
      entailer!.
      unfold state_rep, state_vals, S.with_stat. cbn [M.regs M.pc M.fuel M.stat fst snd].
      rewrite R. cbn [halt_code status_code]. apply derives_refl.
    + contradiction.
Qed.

Lemma after_store : forall p st wd a b imm,
  after p st (M.Store wd a b imm) =
  (if S.in_bounds p (M.wrap (M.regs st b + S.sext32 imm)) (S.width_bytes wd)
   then S.goto p (M.regs st)
          (S.mem_write (M.mem st) (M.wrap (M.regs st b + S.sext32 imm)) (S.width_bytes wd) (M.regs st a))
          st (M.pc st + 1)
   else S.with_stat st (M.Trapped M.MemFault)).
Proof.
  intros. unfold after. cbn. destruct (S.in_bounds _ _ _); reflexivity.
Qed.

Lemma body_nf_exec_store : semax_body Vprog Gprog3 f_nf_exec_store exec_store_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (width_cases wd) as Hw.
  pose proof (reg_range st a W) as Hra.
  set (ea := M.wrap (M.regs st b + S.sext32 imm)).
  assert (Hea : 0 <= ea < two64) by apply wrap_range64.
  unfold state_rep, state_vals.
  forward.
  forward.
  read_reg st b.
  read_reg st a.
  forward_call (imm).
  forward.
  assert (Eea : Int64.add (Int64.repr (M.regs st b)) (Int64.repr (S.sext32 imm)) = Int64.repr ea).
  { rewrite add64_repr. unfold ea. rewrite repr_wrap. reflexivity. }
  rewrite Eea.
  assert (Hw8 : 0 <= S.width_bytes wd < two64) by (unfold two64; lia).
  forward_call (pp, sh, p, l, ea, S.width_bytes wd).
  destruct (S.in_bounds p ea (S.width_bytes wd)) eqn:B.
  - forward_if.
    + exfalso. apply Int.one_not_zero. assumption.
    + forward_call (pp, sh, p, l, st, ea, S.width_bytes wd, M.regs st a).
      fold (state_vals st).
      rewrite <- (state_vals_mem st (S.mem_write (M.mem st) ea (S.width_bytes wd) (M.regs st a))).
      fold (state_rep s (with_mem st (S.mem_write (M.mem st) ea (S.width_bytes wd) (M.regs st a)))).
      forward_call (pp, sh, p, l, s,
        with_mem st (S.mem_write (M.mem st) ea (S.width_bytes wd) (M.regs st a)), M.pc st + 1).
      forward.
      rewrite after_store. fold ea. rewrite B.
      unfold mem_rep. rewrite goto_mem. cbn [with_mem M.regs M.mem]. unfold state_rep. cancel.
  - forward_if.
    + forward.
      forward.
      rewrite after_store. fold ea. rewrite B.
      entailer!.
      unfold state_rep, state_vals, S.with_stat. cbn [M.regs M.pc M.fuel M.stat fst snd].
      rewrite R. cbn [halt_code status_code]. unfold mem_rep. cbn [M.mem]. cancel.
    + contradiction.
Qed.
