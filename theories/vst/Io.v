(* hostio in C. The host never receives a pointer into an instance's memory: its
   specification mentions only its world, the I/O buffer and where it reports the output
   length, so by the frame rule it cannot reach anything else. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple NanoFahr.vst.Memory NanoFahr.vst.Host.
Import NanoFahr.Machine (Prog, State).

(* The buffer holding input in front and nothing meaningful after it. *)
Definition io_vals (input : list Z) (cap : Z) : list val :=
  map (fun k => if k <? Zlength input then Vint (Int.repr (Znth k input)) else Vundef)
      (upto (Z.to_nat cap)).

Lemma Zlength_io_vals : forall input cap, 0 <= cap -> Zlength (io_vals input cap) = cap.
Proof.
  intros. unfold io_vals. rewrite Zlength_map, Zlength_upto, Z2Nat.id by lia. reflexivity.
Qed.

Lemma Znth_io_vals : forall (d : Inhabitant val) input cap k, 0 <= k < cap ->
  @Znth val d k (io_vals input cap) =
  if k <? Zlength input then Vint (Int.repr (Znth k input)) else Vundef.
Proof.
  intros d input cap k Hk. unfold io_vals. rewrite Znth_map.
  - rewrite Znth_upto; [reflexivity | rewrite Z2Nat.id by lia; lia].
  - rewrite Zlength_upto, Z2Nat.id by lia. lia.
Qed.

Lemma Zlength_read : forall n m a, Zlength (S.read_bytes m a n) = Z.of_nat n.
Proof.
  induction n as [|n IH]; intros m a; [reflexivity|].
  cbn [S.read_bytes]. rewrite Zlength_cons, IH. lia.
Qed.

Lemma Znth_read : forall n m a k, 0 <= k < Z.of_nat n ->
  Znth k (S.read_bytes m a n) = m (a + k).
Proof.
  induction n as [|n IH]; intros m a k Hk; [lia|].
  cbn [S.read_bytes]. destruct (Z.eq_dec k 0) as [->|N].
  - rewrite Znth_0_cons. f_equal. lia.
  - rewrite Znth_pos_cons by lia. rewrite IH by lia. f_equal. lia.
Qed.

Lemma io_vals_step : forall m a i cap, 0 <= i < cap ->
  upd_Znth i (io_vals (S.read_bytes m a (Z.to_nat i)) cap) (Vint (Int.repr (m (a + i))))
  = io_vals (S.read_bytes m a (Z.to_nat (i + 1))) cap.
Proof.
  intros m a i cap Hi.
  apply Znth_eq_ext.
  - rewrite upd_Znth_Zlength by (rewrite Zlength_io_vals; lia). rewrite !Zlength_io_vals by lia. reflexivity.
  - intros k Hk. rewrite upd_Znth_Zlength in Hk by (rewrite Zlength_io_vals; lia).
    rewrite Zlength_io_vals in Hk by lia.
    rewrite (Znth_io_vals _ _ cap k) by lia.
    rewrite Zlength_read, Z2Nat.id by lia.
    destruct (Z.eq_dec k i) as [->|N].
    + rewrite upd_Znth_same by (rewrite Zlength_io_vals; lia).
      replace (i <? i + 1) with true by (symmetry; apply Z.ltb_lt; lia).
      rewrite Znth_read by (rewrite Z2Nat.id; lia). reflexivity.
    + rewrite upd_Znth_diff by (rewrite ?Zlength_io_vals; lia).
      rewrite Znth_io_vals by lia. rewrite Zlength_read, Z2Nat.id by lia.
      destruct (Z.ltb_spec k i); destruct (Z.ltb_spec k (i + 1)); try lia.
      * rewrite !Znth_read by (rewrite Z2Nat.id; lia). reflexivity.
      * reflexivity.
Qed.

Lemma io_vals_empty : forall cap, 0 <= cap ->
  io_vals [] cap = Zrepeat Vundef cap.
Proof.
  intros cap Hc. apply Znth_eq_ext.
  - rewrite Zlength_io_vals, Zlength_Zrepeat by lia. reflexivity.
  - intros k Hk. rewrite Zlength_io_vals in Hk by lia.
    rewrite Znth_io_vals by lia. rewrite Znth_Zrepeat by lia. rewrite Zlength_nil.
    replace (k <? 0) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma Znth_any : forall (d1 d2 : Inhabitant val) l i, 0 <= i < Zlength l ->
  @Znth val d1 i l = @Znth val d2 i l.
Proof.
  intros d1 d2 l i Hi. unfold Znth. destruct (Z_lt_dec i 0); [lia|].
  apply nth_indep. rewrite Zlength_correct in Hi. lia.
Qed.

Lemma write_bytes_at : forall m a bs x, a <= x < a + Zlength bs ->
  S.write_bytes m a bs x = Znth (x - a) bs mod 256.
Proof.
  intros m a bs x Hx. unfold S.write_bytes.
  rewrite <- Zlength_correct.
  replace (andb (a <=? x) (x <? a + Zlength bs)) with true
    by (symmetry; apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  unfold Znth. destruct (Z_lt_dec (x - a) 0); [lia|]. reflexivity.
Qed.

Lemma write_bytes_off : forall m a bs x, ~ (a <= x < a + Zlength bs) ->
  S.write_bytes m a bs x = m x.
Proof.
  intros m a bs x Hx. unfold S.write_bytes. rewrite <- Zlength_correct.
  replace (andb (a <=? x) (x <? a + Zlength bs)) with false; [reflexivity|].
  symmetry. apply andb_false_iff.
  destruct (Z.leb_spec a x); [right; apply Z.ltb_ge; lia | left; reflexivity].
Qed.

Lemma mem_vals_write_nil : forall size m a,
  mem_vals size (S.write_bytes m a []) = mem_vals size m.
Proof.
  intros. apply mem_vals_ext. intro x. apply write_bytes_off. rewrite Zlength_nil. lia.
Qed.

Lemma mem_vals_copy_step : forall size m a out i,
  0 <= a -> 0 <= i < Zlength out -> a + i < size ->
  Forall (fun x => 0 <= x < 256) out ->
  upd_Znth (a + i) (mem_vals size (S.write_bytes m a (sublist 0 i out)))
    (Vint (Int.repr (Znth i out)))
  = mem_vals size (S.write_bytes m a (sublist 0 (i + 1) out)).
Proof.
  intros size m a out i Ha Hi Hs Hb.
  assert (Hl : forall f, Zlength (mem_vals size f) = size) by (intro; apply Zlength_mem; lia).
  assert (L1 : Zlength (sublist 0 i out) = i) by (rewrite Zlength_sublist; lia).
  assert (L2 : Zlength (sublist 0 (i + 1) out) = i + 1) by (rewrite Zlength_sublist; lia).
  assert (Bk : forall k, 0 <= k < Zlength out -> 0 <= Znth k out < 256).
  { intros k Hk. rewrite Forall_Znth in Hb. apply Hb. exact Hk. }
  apply Znth_eq_ext.
  - rewrite upd_Znth_Zlength by (rewrite Hl; lia). rewrite !Hl. reflexivity.
  - intros k Hk. rewrite upd_Znth_Zlength in Hk by (rewrite Hl; lia). rewrite Hl in Hk.
    rewrite Znth_mem by lia.
    destruct (Z.eq_dec k (a + i)) as [->|N].
    + rewrite upd_Znth_same by (rewrite Hl; lia).
      rewrite write_bytes_at by lia.
      replace (a + i - a) with i by lia.
      rewrite Znth_sublist by lia. rewrite Z.add_0_r.
      rewrite Z.mod_small by (apply Bk; lia). reflexivity.
    + rewrite upd_Znth_diff by (rewrite ?Hl; lia).
      rewrite Znth_mem by lia.
      destruct (Z_lt_dec k a) as [Lo|Lo].
      * rewrite !write_bytes_off by lia. reflexivity.
      * destruct (Z_lt_dec k (a + i)) as [In|In].
        -- rewrite !write_bytes_at by lia. rewrite !Znth_sublist by lia. reflexivity.
        -- rewrite !write_bytes_off by lia. reflexivity.
Qed.

Definition copy_in_spec :=
  DECLARE _nf_copy_in
  WITH pp : val, sh : share, p : Prog, l : layout, st : State, ea : Z, n : Z
  PRE [ tptr t_prog, tulong, tulong ]
    PROP (readable_share sh; prog_ok p l; Invariants.state_wf st;
          S.in_bounds p ea n = true; 0 <= n <= M.io_cap p)
    PARAMS (pp; Vlong (Int64.repr ea); Vlong (Int64.repr n))
    SEP (data_at sh t_prog (prog_vals p l) pp; mem_rep p (l_mem l) st;
         data_at_ Tsh (tarray tuchar (M.io_cap p)) (l_io_buf l))
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp; mem_rep p (l_mem l) st;
         data_at Tsh (tarray tuchar (M.io_cap p))
           (io_vals (S.read_bytes (M.mem st) ea (Z.to_nat n)) (M.io_cap p)) (l_io_buf l)).

Definition copy_out_spec :=
  DECLARE _nf_copy_out
  WITH pp : val, sh : share, p : Prog, l : layout, m : Z -> Z, ea : Z, out : list Z, bv : list val
  PRE [ tptr t_prog, tulong, tulong ]
    PROP (readable_share sh; prog_ok p l; S.in_bounds p ea (Zlength out) = true;
          Zlength out <= M.io_cap p; Zlength bv = M.io_cap p;
          Forall (fun x => 0 <= x < 256) out;
          forall i, 0 <= i < Zlength out -> Znth i bv = Vint (Int.repr (Znth i out)))
    PARAMS (pp; Vlong (Int64.repr ea); Vlong (Int64.repr (Zlength out)))
    SEP (data_at sh t_prog (prog_vals p l) pp;
         data_at Tsh (tarray tuchar (M.mem_size p)) (mem_vals (M.mem_size p) m) (l_mem l);
         data_at Tsh (tarray tuchar (M.io_cap p)) bv (l_io_buf l))
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp;
         data_at Tsh (tarray tuchar (M.mem_size p))
           (mem_vals (M.mem_size p) (S.write_bytes m ea out)) (l_mem l);
         data_at Tsh (tarray tuchar (M.io_cap p)) bv (l_io_buf l)).

Definition Gprog9 : funspecs := ltac:(with_library prog [copy_in_spec; copy_out_spec]).

Lemma body_nf_copy_in : semax_body Vprog Gprog9 f_nf_copy_in copy_in_spec.
Proof.
  start_function.
  pose proof (in_bounds_true _ _ _ H1) as [EA0 EA1].
  pose proof (mem_size_range p l H) as M0.
  destruct H0 as [W0 [W1 _]].
  pose proof H as Hok. destruct H as [_ [_ [_ [_ [_ [_ [_ IOc]]]]]]].
  rewrite ptrofs_signed_bound in IOc.
  unfold mem_rep.
  forward.
  forward_while (EX i : Z,
    PROP (0 <= i <= n)
    LOCAL (temp _i (Vlong (Int64.repr i));
           temp _p pp; temp _ea (Vlong (Int64.repr ea)); temp _n (Vlong (Int64.repr n)))
    SEP (data_at sh t_prog (prog_vals p l) pp;
         data_at Tsh (tarray tuchar (M.mem_size p)) (mem_vals (M.mem_size p) (M.mem st)) (l_mem l);
         data_at Tsh (tarray tuchar (M.io_cap p))
           (io_vals (S.read_bytes (M.mem st) ea (Z.to_nat i)) (M.io_cap p)) (l_io_buf l))).
  - Exists 0. entailer!. cbn [Z.to_nat S.read_bytes].
    rewrite io_vals_empty by lia. rewrite data_at__eq. apply derives_refl.
  - entailer!.
  - assert (Hi64 : 0 <= i < two64) by (unfold two64; lia).
    assert (Hn64 : 0 <= n < two64) by (unfold two64; lia).
    use_ltu Hlt. apply Z.ltb_lt in Hlt.
    assert (Hx : 0 <= ea + i < M.mem_size p) by lia.
    forward.
    forward.
    { rewrite Znth_mem by lia. entailer!. pose proof (W1 (ea + i)). first [rep_lia | (rewrite Int.unsigned_repr by rep_lia; rep_lia)]. }
    rewrite Znth_mem by lia.
    pose proof (W1 (ea + i)) as Wb.
    forward.
    rewrite zext8, Z.mod_small by lia.
    forward.
    forward.
    rewrite zext8, Z.mod_small by lia.
    rewrite io_vals_step by lia.
    forward.
    Exists (i + 1).
    entailer!.
  - assert (Hi64 : 0 <= i < two64) by (unfold two64; lia).
    assert (Hn64 : 0 <= n < two64) by (unfold two64; lia).
    use_ltu Hlt. apply Z.ltb_ge in Hlt.
    assert (i = n) by lia. subst i.
    forward.
    entailer!.
Qed.

Lemma body_nf_copy_out : semax_body Vprog Gprog9 f_nf_copy_out copy_out_spec.
Proof.
  start_function.
  pose proof (in_bounds_true _ _ _ H0) as [EA0 EA1].
  pose proof (mem_size_range p l H) as M0.
  pose proof H as Hok. destruct H as [_ [_ [_ [_ [_ [_ [_ IOc]]]]]]].
  rewrite ptrofs_signed_bound in IOc.
  assert (Hlen : 0 <= Zlength out) by apply Zlength_nonneg.
  assert (Bk : forall k, 0 <= k < Zlength out -> 0 <= Znth k out < 256).
  { intros k Hk. match goal with Hb : Forall _ out |- _ => pose proof Hb as Hb'; rewrite Forall_Znth in Hb'; apply Hb'; exact Hk end. }
  forward.
  forward_while (EX i : Z,
    PROP (0 <= i <= Zlength out)
    LOCAL (temp _i (Vlong (Int64.repr i));
           temp _p pp; temp _ea (Vlong (Int64.repr ea)); temp _n (Vlong (Int64.repr (Zlength out))))
    SEP (data_at sh t_prog (prog_vals p l) pp;
         data_at Tsh (tarray tuchar (M.mem_size p))
           (mem_vals (M.mem_size p) (S.write_bytes m ea (sublist 0 i out))) (l_mem l);
         data_at Tsh (tarray tuchar (M.io_cap p)) bv (l_io_buf l))).
  - Exists 0. entailer!. rewrite sublist_nil. rewrite mem_vals_write_nil. apply derives_refl.
  - entailer!.
  - assert (Hi64 : 0 <= i < two64) by (unfold two64; lia).
    assert (Hn64 : 0 <= Zlength out < two64) by (unfold two64; lia).
    use_ltu Hlt. apply Z.ltb_lt in Hlt.
    assert (Hx : 0 <= ea + i < M.mem_size p) by lia.
    pose proof (Bk i ltac:(lia)) as Bi.
    assert (Vi : forall d, @Znth val d i bv = Vint (Int.repr (Znth i out))).
    { intro d. match goal with Hv : forall i, _ -> Znth i bv = _ |- _ =>
        rewrite <- (Hv i ltac:(lia)); apply Znth_any; lia end. }
    forward.
    forward.
    { rewrite Vi. entailer!. first [rep_lia | (rewrite Int.unsigned_repr by rep_lia; rep_lia)]. }
    rewrite Vi.
    forward.
    rewrite zext8, Z.mod_small by lia.
    forward.
    forward.
    rewrite zext8, Z.mod_small by lia.
    rewrite mem_vals_copy_step by (try assumption; lia).
    forward.
    Exists (i + 1).
    entailer!.
  - assert (Hi64 : 0 <= i < two64) by (unfold two64; lia).
    assert (Hn64 : 0 <= Zlength out < two64) by (unfold two64; lia).
    use_ltu Hlt. apply Z.ltb_ge in Hlt.
    assert (i = Zlength out) by lia. subst i.
    rewrite sublist_same by lia.
    forward.
    entailer!.
Qed.

Section Hostio.

Variable W : Type.
Variable host : S.Hosts W.
Variable world_rep : val -> W -> mpred.

(* The contract a C byte host must meet. Its footprint is its world, the buffer and the
   word it reports the length in. Nothing else exists as far as it is concerned, which
   is what keeps it out of the instance's memory. If it claims more than the limit its
   buffer contents are not relied on, and the VM traps. *)
Definition host_io_fn_spec : funspec :=
  WITH ctx : val, cap : Z, arg : Z, buf : val, input : list Z, limit : Z, iocap : Z, outp : val, w : W
  PRE [ tptr tvoid, tuint, tulong, tptr tuchar, tulong, tulong, tptr tulong ]
    PROP (0 <= cap <= Int.max_unsigned; 0 <= arg < two64;
          Zlength input <= iocap; 0 <= limit <= iocap; iocap <= Ptrofs.max_signed)
    PARAMS (ctx; Vint (Int.repr cap); Vlong (Int64.repr arg); buf;
            Vlong (Int64.repr (Zlength input)); Vlong (Int64.repr limit); outp)
    SEP (world_rep ctx w;
         data_at Tsh (tarray tuchar iocap) (io_vals input iocap) buf;
         data_at_ Tsh tulong outp)
  POST [ tulong ]
    EX bv : list val,
    PROP (Zlength bv = iocap;
          Zlength (snd (fst (S.h_bytes host cap arg input limit w))) < two64;
          Forall (fun x => 0 <= x < 256) (snd (fst (S.h_bytes host cap arg input limit w)));
          forall i, Zlength (snd (fst (S.h_bytes host cap arg input limit w))) <= limit ->
                    0 <= i < Zlength (snd (fst (S.h_bytes host cap arg input limit w))) ->
                    Znth i bv = Vint (Int.repr (Znth i (snd (fst (S.h_bytes host cap arg input limit w))))))
    RETURN (Vlong (Int64.repr (fst (fst (S.h_bytes host cap arg input limit w)))))
    SEP (world_rep ctx (snd (S.h_bytes host cap arg input limit w));
         data_at Tsh (tarray tuchar iocap) bv buf;
         data_at Tsh tulong
           (Vlong (Int64.repr (Zlength (snd (fst (S.h_bytes host cap arg input limit w)))))) outp).

Definition exec_hostio_spec :=
  DECLARE _nf_exec_hostio
  WITH pp : val, sh : share, shg : share, p : Prog, l : layout, s : val, st : State,
       imm : Z, w : W
  PRE [ tptr t_prog, tptr t_state, tuint ]
    PROP (readable_share sh; readable_share shg; prog_ok p l; running_ok p st;
          0 <= imm <= Int.max_unsigned; is_pointer_or_null (l_ctx l))
    PARAMS (pp; s; Vint (Int.repr imm))
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st; mem_rep p (l_mem l) st;
         data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l);
         data_at_ Tsh (tarray tuchar (M.io_cap p)) (l_io_buf l);
         func_ptr' host_io_fn_spec (l_host_io l); world_rep (l_ctx l) w)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp;
         state_rep s (fst (S.exec F host p st w (M.HostIo imm)));
         mem_rep p (l_mem l) (fst (S.exec F host p st w (M.HostIo imm)));
         data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l);
         data_at_ Tsh (tarray tuchar (M.io_cap p)) (l_io_buf l);
         func_ptr' host_io_fn_spec (l_host_io l);
         world_rep (l_ctx l) (snd (S.exec F host p st w (M.HostIo imm)))).

Definition Gprog10 : funspecs :=
  ltac:(with_library prog [goto_spec; in_bounds_spec; copy_in_spec; copy_out_spec; exec_hostio_spec]).

Lemma exec_io_denied : forall p st w imm, M.granted p imm = false ->
  S.exec F host p st w (M.HostIo imm) = (S.with_stat st (M.Trapped M.BadCap), w).
Proof. intros p st w imm G. cbn. rewrite G. reflexivity. Qed.

Lemma exec_io_oob : forall p st w imm, M.granted p imm = true ->
  andb (S.in_bounds p (M.regs st 1) (M.regs st 2)) (S.in_bounds p (M.regs st 3) (M.regs st 4)) = false ->
  S.exec F host p st w (M.HostIo imm) = (S.with_stat st (M.Trapped M.MemFault), w).
Proof. intros p st w imm G B. cbn. rewrite G. cbn. rewrite B. reflexivity. Qed.

Lemma exec_io_large : forall p st w imm, M.granted p imm = true ->
  S.in_bounds p (M.regs st 1) (M.regs st 2) = true ->
  S.in_bounds p (M.regs st 3) (M.regs st 4) = true ->
  (M.regs st 2 > M.io_cap p \/ M.regs st 4 > M.io_cap p) ->
  S.exec F host p st w (M.HostIo imm) = (S.with_stat st (M.Trapped M.IoTooLarge), w).
Proof.
  intros p st w imm G B1 B2 L. cbn. rewrite G, B1, B2. cbn.
  replace (andb (M.regs st 2 <=? M.io_cap p) (M.regs st 4 <=? M.io_cap p)) with false; [reflexivity|].
  symmetry. apply andb_false_iff. destruct L; [left|right]; apply Z.leb_gt; lia.
Qed.

Lemma exec_io_called : forall p st w imm ret out w',
  M.granted p imm = true ->
  S.in_bounds p (M.regs st 1) (M.regs st 2) = true ->
  S.in_bounds p (M.regs st 3) (M.regs st 4) = true ->
  M.regs st 2 <= M.io_cap p -> M.regs st 4 <= M.io_cap p ->
  S.h_bytes host imm (M.regs st 5) (S.read_bytes (M.mem st) (M.regs st 1) (Z.to_nat (M.regs st 2)))
    (M.regs st 4) w = (ret, out, w') ->
  S.exec F host p st w (M.HostIo imm) =
    (if M.regs st 4 <? Zlength out then (S.with_stat st (M.Trapped M.HostFault), w')
     else (S.goto p (S.set_reg (S.set_reg (M.regs st) 0 ret) 1 (Zlength out))
             (S.write_bytes (M.mem st) (M.regs st 3) out) st (M.pc st + 1), w')).
Proof.
  intros p st w imm ret out w' G B1 B2 L1 L2 Eh. cbn. rewrite G, B1, B2. cbn.
  replace (M.regs st 2 <=? M.io_cap p) with true by (symmetry; apply Z.leb_le; exact L1).
  replace (M.regs st 4 <=? M.io_cap p) with true by (symmetry; apply Z.leb_le; exact L2).
  cbn. rewrite Eh. rewrite Zlength_correct. reflexivity.
Qed.

Lemma in_bounds_shrink : forall p a lim n, S.in_bounds p a lim = true -> 0 <= n <= lim ->
  S.in_bounds p a n = true.
Proof.
  intros p a lim n B H. destruct (in_bounds_true _ _ _ B) as [A1 A2].
  unfold S.in_bounds. apply andb_true_iff. split; [apply Z.leb_le|apply Z.leb_le]; lia.
Qed.

(* Every trap path ends the same way: only the status word changed. *)
Ltac close_trap R :=
  entailer!;
  unfold state_rep, state_vals, S.with_stat, prog_vals, mem_rep;
  cbn [fst snd M.regs M.pc M.fuel M.stat M.mem];
  rewrite R; cbn [halt_code status_code];
  cancel.

Lemma body_nf_exec_hostio : semax_body Vprog Gprog10 f_nf_exec_hostio exec_hostio_spec.
Proof.
  start_function.
  pose proof H0 as Hr. destruct H0 as [W0 [R [P F]]].
  pose proof (running_next p l st H Hr) as Hn.
  pose proof (reg_range st 1 W0) as R1.
  pose proof (reg_range st 2 W0) as R2.
  pose proof (reg_range st 3 W0) as R3.
  pose proof (reg_range st 4 W0) as R4.
  pose proof (reg_range st 5 W0) as R5.
  pose proof H as Hok. destruct H as [_ [_ [G0 [G1 [_ [G2 [G3 IOc]]]]]]].
  rewrite ptrofs_signed_bound in G0, IOc.
  assert (Hi : 0 <= imm < two64) by (apply imm_range64; assumption).
  assert (Hg : 0 <= l_granted_len l < two64) by (unfold two64; lia).
  assert (Hc : 0 <= M.io_cap p < two64) by (unfold two64; lia).
  assert (Hu : Int.unsigned (Int.repr imm) = imm) by (apply Int.unsigned_repr; assumption).
  unfold state_rep, state_vals, prog_vals.
  forward. forward. forward. forward.
  forward. forward. forward. forward. forward.
  rewrite (Znth_regs _ _ 1), (Znth_regs _ _ 2), (Znth_regs _ _ 3), (Znth_regs _ _ 4), (Znth_regs _ _ 5) by lia.
  forward.
  forward_if.
  - rewrite Hu in *.
    assert (D : M.granted p imm = false).
    { rewrite G3. replace (andb (0 <=? imm) (imm <? l_granted_len l)) with false; [reflexivity|].
      symmetry. apply andb_false_iff. right. apply Z.ltb_ge. lia. }
    forward.
    forward.
    rewrite exec_io_denied by assumption.
    close_trap R.
  - rewrite Hu in *.
    assert (Hz : 0 <= Znth imm (l_table l) <= Byte.max_unsigned).
    { pose proof G2 as G2'. rewrite Forall_Znth in G2'. apply G2'. lia. }
    forward.
    { rewrite Znth_table by lia. entailer!. rep_lia. }
    rewrite Znth_table by lia.
    forward.
    rewrite zext8, Z.mod_small by rep_lia.
    forward_if.
    + assert (D : M.granted p imm = false).
      { rewrite G3. replace (andb (0 <=? imm) (imm <? l_granted_len l)) with true.
        - match goal with Hx : Znth imm (l_table l) = 0 |- _ => rewrite Hx end. reflexivity.
        - symmetry. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
      forward.
      forward.
      rewrite exec_io_denied by assumption.
      close_trap R.
    + assert (D : M.granted p imm = true).
      { rewrite G3. replace (andb (0 <=? imm) (imm <? l_granted_len l)) with true.
        - replace (Znth imm (l_table l) =? 0) with false
            by (symmetry; apply Z.eqb_neq; assumption). reflexivity.
        - symmetry. apply andb_true_iff. split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
      change (l_code l, (Vlong (Int64.repr (M.code_len p)), (l_mem l, (Vlong (Int64.repr (M.mem_size p)), (l_granted l, (Vlong (Int64.repr (l_granted_len l)), (l_host l, (l_ctx l, (l_host_io l, (l_io_buf l, (Vlong (Int64.repr (M.io_cap p)), Vlong (Int64.repr (M.modules p))))))))))))) with (prog_vals p l).
      forward_call (pp, sh, p, l, M.regs st 1, M.regs st 2).
      destruct (S.in_bounds p (M.regs st 1) (M.regs st 2)) eqn:B1.
      2: { forward_if; [ | contradiction ].
           forward. forward.
           rewrite exec_io_oob by (rewrite ?B1; auto).
           close_trap R. }
      forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
      forward_call (pp, sh, p, l, M.regs st 3, M.regs st 4).
      destruct (S.in_bounds p (M.regs st 3) (M.regs st 4)) eqn:B2.
      2: { forward_if; [ | contradiction ].
           forward. forward.
           rewrite exec_io_oob by (rewrite ?B1, ?B2; auto).
           close_trap R. }
      forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
      unfold prog_vals.
      forward_if.
      * use_ltu L. apply Z.ltb_lt in L.
        forward. forward.
        rewrite (exec_io_large p st w imm D B1 B2) by lia.
        close_trap R.
      * use_ltu L1. apply Z.ltb_ge in L1.
        forward_if.
        -- use_ltu L. apply Z.ltb_lt in L.
           forward. forward.
           rewrite (exec_io_large p st w imm D B1 B2) by lia.
           close_trap R.
        -- use_ltu L2. apply Z.ltb_ge in L2.
           pose proof (in_bounds_true _ _ _ B1) as [I0 I1].
           pose proof (in_bounds_true _ _ _ B2) as [O0 O1].
           change (l_code l, (Vlong (Int64.repr (M.code_len p)), (l_mem l, (Vlong (Int64.repr (M.mem_size p)), (l_granted l, (Vlong (Int64.repr (l_granted_len l)), (l_host l, (l_ctx l, (l_host_io l, (l_io_buf l, (Vlong (Int64.repr (M.io_cap p)), Vlong (Int64.repr (M.modules p))))))))))))) with (prog_vals p l).
           forward_call (pp, sh, p, l, st, M.regs st 1, M.regs st 2).
           assert_PROP (isptr (l_io_buf l)) by entailer!.
           unfold prog_vals.
           forward. forward. forward.
           set (input := S.read_bytes (M.mem st) (M.regs st 1) (Z.to_nat (M.regs st 2))) in *.
           assert (ZI : Zlength input = M.regs st 2).
           { unfold input. rewrite Zlength_read, Z2Nat.id by lia. reflexivity. }
           forward_call (l_ctx l, imm, M.regs st 5, l_io_buf l, input, M.regs st 4, M.io_cap p, v_out_len, w).
           { entailer!. rewrite ZI. reflexivity. }
           Intros bv.
           destruct (S.h_bytes host imm (M.regs st 5) input (M.regs st 4) w) as [[ret out] w'] eqn:Eh.
           cbn [fst snd] in *.
           assert (Zo : 0 <= Zlength out) by apply Zlength_nonneg.
           assert (Zo64 : 0 <= Zlength out < two64) by lia.
           assert (R4' : 0 <= M.regs st 4 < two64) by exact R4.
           forward.
           forward_if.
           ** use_ltu Lf. apply Z.ltb_lt in Lf.
              forward. forward.
              rewrite (exec_io_called p st w imm ret out w' D B1 B2) by (try exact Eh; lia).
              replace (M.regs st 4 <? Zlength out) with true by (symmetry; apply Z.ltb_lt; exact Lf).
              sep_apply (data_at_data_at_ Tsh (tarray tuchar (M.io_cap p)) bv (l_io_buf l)).
              sep_apply (data_at_data_at_ Tsh tulong (Vlong (Int64.repr (Zlength out))) v_out_len).
              close_trap R.
           ** use_ltu Lf. apply Z.ltb_ge in Lf.
              unfold mem_rep.
              change (l_code l, (Vlong (Int64.repr (M.code_len p)), (l_mem l, (Vlong (Int64.repr (M.mem_size p)), (l_granted l, (Vlong (Int64.repr (l_granted_len l)), (l_host l, (l_ctx l, (l_host_io l, (l_io_buf l, (Vlong (Int64.repr (M.io_cap p)), Vlong (Int64.repr (M.modules p))))))))))))) with (prog_vals p l).
              assert (Bo : S.in_bounds p (M.regs st 3) (Zlength out) = true)
                by (apply (in_bounds_shrink p (M.regs st 3) (M.regs st 4)); [exact B2 | lia]).
              forward_call (pp, sh, p, l, M.mem st, M.regs st 3, out, bv).
              forward.
              forward.
              rewrite (regs_vals_set (M.regs st) 0 ret) by lia.
              rewrite (regs_vals_set (S.set_reg (M.regs st) 0 ret) 1 (Zlength out)) by lia.
              set (r2 := S.set_reg (S.set_reg (M.regs st) 0 ret) 1 (Zlength out)).
              set (m2 := S.write_bytes (M.mem st) (M.regs st 3) out).
              set (st2 := M.mkState r2 m2 (M.pc st) (M.fuel st) (M.stat st)).
              change (regs_vals r2, (Vlong (Int64.repr (M.pc st)), (Vlong (Int64.repr (M.fuel st)),
                      (Vlong (Int64.repr (halt_code (M.stat st))), Vint (Int.repr (status_code (M.stat st)))))))
                with (state_vals st2).
              fold (state_rep s st2).
              forward_call (pp, sh, p, l, s, st2, M.pc st + 1).
              forward.
              rewrite (exec_io_called p st w imm ret out w' D B1 B2) by (try exact Eh; lia).
              replace (M.regs st 4 <? Zlength out) with false by (symmetry; apply Z.ltb_ge; exact Lf).
              change (S.goto p (M.regs st2) (M.mem st2) st2 (M.pc st + 1))
                with (S.goto p r2 m2 st (M.pc st + 1)).
              sep_apply (data_at_data_at_ Tsh (tarray tuchar (M.io_cap p)) bv (l_io_buf l)).
              sep_apply (data_at_data_at_ Tsh tulong (Vlong (Int64.repr (Zlength out))) v_out_len).
              unfold mem_rep. cbn [fst snd]. rewrite goto_mem.
              unfold r2, m2. cancel.
Qed.

End Hostio.
