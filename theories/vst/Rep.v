(* How C memory represents the Rocq machine. Everything proved about the C is stated
   through these definitions, so read them first: if they were wrong, the proofs would
   be about the wrong thing. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require NanoFahr.Machine NanoFahr.Step NanoFahr.Invariants NanoFahr.FloatSpec.

Module M := NanoFahr.Machine.
Module S := NanoFahr.Step.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

(* The C implements one set of float functions, IEEE 754 as CompCert defines it. *)
Definition F : S.FloatOps := NanoFahr.FloatSpec.ops.

Definition t_state := Tstruct _nf_state noattr.
Definition t_prog := Tstruct _nf_prog noattr.

Definition two64 : Z := 18446744073709551616.

Definition status_code (t : M.status) : Z :=
  match t with
  | M.Running => 0
  | M.Halted _ => 1
  | M.Trapped M.BadPc => 2
  | M.Trapped M.Illegal => 3
  | M.Trapped M.MemFault => 4
  | M.Trapped M.DivZero => 5
  | M.Trapped M.BadCap => 6
  | M.OutOfFuel => 7
  | M.Trapped M.IoTooLarge => 8
  | M.Trapped M.HostFault => 9
  end.

Definition halt_code (t : M.status) : Z :=
  match t with M.Halted c => c | _ => 0 end.

Definition regs_vals (r : Z -> Z) : list val :=
  map (fun i => Vlong (Int64.repr (r i))) (upto 16).

(* nf_state as the fields of a Rocq State. *)
Definition state_vals (st : M.State) : reptype t_state :=
  (regs_vals (M.regs st),
   (Vlong (Int64.repr (M.pc st)),
    (Vlong (Int64.repr (M.fuel st)),
     (Vlong (Int64.repr (halt_code (M.stat st))),
      Vint (Int.repr (status_code (M.stat st))))))).

Definition mem_vals (size : Z) (m : Z -> Z) : list val :=
  map (fun i => Vint (Int.repr (m i))) (upto (Z.to_nat size)).

Definition state_rep (s : val) (st : M.State) : mpred :=
  data_at Tsh t_state (state_vals st) s.

Definition mem_rep (p : M.Prog) (memp : val) (st : M.State) : mpred :=
  data_at Tsh (tarray tuchar (M.mem_size p)) (mem_vals (M.mem_size p) (M.mem st)) memp.

Definition code_vals (p : M.Prog) : list val :=
  map (fun i => Vint (Int.repr (M.code_byte p i))) (upto (Z.to_nat (M.code_len p * 8))).

(* Where a Prog lives in C. The capability table is granted_len bytes, and the model
   answers exactly as the table does. *)
Record layout : Type := mkLayout {
  l_code : val;
  l_mem : val;
  l_granted : val;
  l_granted_len : Z;
  l_table : list Z;
  l_host : val;
  l_ctx : val;
  l_host_io : val;
  l_io_buf : val
}.

Definition prog_vals (p : M.Prog) (l : layout) : reptype t_prog :=
  (l_code l,
   (Vlong (Int64.repr (M.code_len p)),
    (l_mem l,
     (Vlong (Int64.repr (M.mem_size p)),
      (l_granted l,
       (Vlong (Int64.repr (l_granted_len l)),
        (l_host l, (l_ctx l, (l_host_io l, (l_io_buf l,
         (Vlong (Int64.repr (M.io_cap p)), Vlong (Int64.repr (M.modules p))))))))))))).

(* What the model must satisfy for the C to represent it. *)
Definition prog_ok (p : M.Prog) (l : layout) : Prop :=
  0 <= M.code_len p <= 2305843009213693952 /\
  0 <= M.mem_size p <= Ptrofs.max_signed /\
  0 <= l_granted_len l <= Ptrofs.max_signed /\
  Zlength (l_table l) = l_granted_len l /\
  (forall i, 0 <= i < M.code_len p * 8 -> 0 <= M.code_byte p i <= Byte.max_unsigned) /\
  Forall (fun x => 0 <= x <= Byte.max_unsigned) (l_table l) /\
  (forall c, M.granted p c =
     if andb (0 <=? c) (c <? l_granted_len l)
     then negb (Znth c (l_table l) =? 0) else false) /\
  0 <= M.io_cap p <= Ptrofs.max_signed.

Definition running_ok (p : M.Prog) (st : M.State) : Prop :=
  Invariants.state_wf st /\ M.stat st = M.Running /\
  0 <= M.pc st < M.code_len p /\ M.fuel st < two64.

(* For any default element: the one Floyd uses inside a goal is not the one Rocq would
   pick by itself, and a rewrite that mismatched them would find nothing. *)
Lemma Znth_regs : forall (d : Inhabitant val) r i, 0 <= i < 16 ->
  @Znth val d i (regs_vals r) = Vlong (Int64.repr (r i)).
Proof.
  intros. unfold regs_vals. rewrite Znth_map.
  - rewrite Znth_upto; [reflexivity | simpl; lia].
  - rewrite Zlength_upto. simpl. lia.
Qed.

Lemma Zlength_regs : forall r, Zlength (regs_vals r) = 16.
Proof. intro. unfold regs_vals. rewrite Zlength_map, Zlength_upto. reflexivity. Qed.

Lemma repr_wrap : forall v, Int64.repr (M.wrap v) = Int64.repr v.
Proof.
  intro v. unfold M.wrap, M.word_mod. change (2 ^ 64) with Int64.modulus.
  apply Int64.eqm_samerepr. apply Zbits.eqmod_sym. apply Zbits.eqmod_mod.
  compute. reflexivity.
Qed.

Lemma regs_vals_set : forall r n v, 0 <= n < 16 ->
  upd_Znth n (regs_vals r) (Vlong (Int64.repr v)) = regs_vals (S.set_reg r n v).
Proof.
  intros r n v Hn.
  apply Znth_eq_ext.
  - rewrite upd_Znth_Zlength by (rewrite Zlength_regs; lia). rewrite !Zlength_regs. reflexivity.
  - intros i Hi. rewrite upd_Znth_Zlength in Hi by (rewrite Zlength_regs; lia).
    rewrite Zlength_regs in Hi.
    rewrite Znth_regs by lia. unfold S.set_reg.
    destruct (i =? n) eqn:E.
    + apply Z.eqb_eq in E. subst i. rewrite upd_Znth_same by (rewrite Zlength_regs; lia).
      rewrite repr_wrap. reflexivity.
    + apply Z.eqb_neq in E. rewrite upd_Znth_diff by (rewrite ?Zlength_regs; lia).
      apply Znth_regs. lia.
Qed.

Lemma unsigned64 : forall t, 0 <= t < two64 -> Int64.unsigned (Int64.repr t) = t.
Proof.
  intros t Ht. apply Int64.unsigned_repr.
  change Int64.max_unsigned with 18446744073709551615. unfold two64 in Ht. lia.
Qed.

Lemma ltu64 : forall x y, 0 <= x < two64 -> 0 <= y < two64 ->
  Int64.ltu (Int64.repr x) (Int64.repr y) = (x <? y).
Proof.
  intros x y Hx Hy. unfold Int64.ltu. rewrite !unsigned64 by assumption.
  destruct (zlt x y); symmetry; [apply Z.ltb_lt | apply Z.ltb_ge]; lia.
Qed.

Definition no_host : S.Hosts unit :=
  S.mkHosts (fun _ _ _ u => (0, u)) (fun _ _ _ _ u => (0, nil, u)).

(* What a register-only instruction leaves behind, with the fuel already charged. *)
Definition after (p : M.Prog) (st : M.State) (i : M.instr) : M.State :=
  fst (S.exec F no_host p st tt i).

(* The same state with new registers, the shape nf_goto is called on. *)
Definition with_regs (st : M.State) (r : Z -> Z) : M.State :=
  M.mkState r (M.mem st) (M.pc st) (M.fuel st) (M.stat st).

Lemma state_vals_regs : forall st a v, 0 <= a < 16 ->
  (upd_Znth a (regs_vals (M.regs st)) (Vlong (Int64.repr v)), snd (state_vals st))
  = state_vals (with_regs st (S.set_reg (M.regs st) a v)).
Proof.
  intros st a v Ha. unfold state_vals. cbn [fst snd with_regs M.regs M.pc M.fuel M.stat].
  rewrite regs_vals_set by exact Ha. reflexivity.
Qed.

Lemma goto_with_regs : forall p st r t,
  S.goto p (M.regs (with_regs st r)) (M.mem (with_regs st r)) (with_regs st r) t
  = S.goto p r (M.mem st) st t.
Proof. intros. reflexivity. Qed.

Lemma regs_write : forall st a v, 0 <= a < 16 ->
  (upd_Znth a (regs_vals (M.regs st)) (Vlong (Int64.repr v)),
   (Vlong (Int64.repr (M.pc st)),
    (Vlong (Int64.repr (M.fuel st)),
     (Vlong (Int64.repr (halt_code (M.stat st))),
      Vint (Int.repr (status_code (M.stat st)))))))
  = state_vals (with_regs st (S.set_reg (M.regs st) a v)).
Proof.
  intros st a v Ha. unfold state_vals. cbn [with_regs M.regs M.pc M.fuel M.stat].
  rewrite regs_vals_set by exact Ha. reflexivity.
Qed.

Lemma running_next : forall p l st,
  prog_ok p l -> running_ok p st -> 0 <= M.pc st + 1 < two64.
Proof.
  intros p l st [C _] [_ [_ [P _]]]. unfold two64. lia.
Qed.

Lemma reg_range : forall st i, Invariants.state_wf st -> 0 <= M.regs st i < two64.
Proof. intros st i [A _]. apply A. Qed.

Lemma with_regs_running : forall p st r,
  M.stat st = M.Running -> 0 <= M.pc st < M.code_len p ->
  M.stat (with_regs st r) = M.Running /\ 0 <= M.pc (with_regs st r) < M.code_len p.
Proof. intros. cbn. auto. Qed.

Lemma imm_range64 : forall t, 0 <= t <= Int.max_unsigned -> 0 <= t < two64.
Proof.
  intros t H. change Int.max_unsigned with 4294967295 in H. unfold two64. lia.
Qed.

Lemma repr64_zero : forall x, 0 <= x < two64 -> Int64.repr x = Int64.zero -> x = 0.
Proof.
  intros x Hx E. rewrite <- (unsigned64 x Hx), E. reflexivity.
Qed.

Lemma after_bnz : forall p st a t,
  after p st (M.Bnz a t) =
  S.goto p (M.regs st) (M.mem st) st (if M.regs st a =? 0 then M.pc st + 1 else t).
Proof. reflexivity. Qed.

Lemma ptrofs_signed_bound : Ptrofs.max_signed = 9223372036854775807.
Proof. reflexivity. Qed.

Lemma mem_size_range : forall p l, prog_ok p l ->
  0 <= M.mem_size p <= 9223372036854775807.
Proof. intros p l [_ [M _]]. rewrite ptrofs_signed_bound in M. exact M. Qed.

Lemma in_bounds_true : forall p a n,
  S.in_bounds p a n = true -> 0 <= a /\ a + n <= M.mem_size p.
Proof.
  intros p a n H. unfold S.in_bounds in H. apply andb_true_iff in H. destruct H as [A B].
  apply Z.leb_le in A. apply Z.leb_le in B. auto.
Qed.

Lemma Znth_mem : forall (d : Inhabitant val) size m i, 0 <= i < size ->
  @Znth val d i (mem_vals size m) = Vint (Int.repr (m i)).
Proof.
  intros d size m i Hi. unfold mem_vals. rewrite Znth_map.
  - rewrite Znth_upto; [reflexivity | rewrite Z2Nat.id by lia; lia].
  - rewrite Zlength_upto, Z2Nat.id by lia. lia.
Qed.

Lemma Zlength_mem : forall size m, 0 <= size -> Zlength (mem_vals size m) = size.
Proof.
  intros. unfold mem_vals. rewrite Zlength_map, Zlength_upto, Z2Nat.id by lia. reflexivity.
Qed.

Lemma load_step : forall k m a, 0 <= k ->
  S.load_le m a (Z.to_nat (k + 1)) = m a + 256 * S.load_le m (a + 1) (Z.to_nat k).
Proof.
  intros k m a Hk. rewrite Z2Nat.inj_add by lia.
  rewrite Nat.add_1_r. reflexivity.
Qed.

Lemma byte_tc : forall b, 0 <= b < 256 -> tc_val tuchar (Vint (Int.repr b)).
Proof.
  intros b H. cbn. rewrite Int.unsigned_repr by rep_lia. rep_lia.
Qed.

Lemma mem_vals_ext : forall size m1 m2, (forall i, m1 i = m2 i) ->
  mem_vals size m1 = mem_vals size m2.
Proof.
  intros size m1 m2 H. unfold mem_vals. apply map_ext. intro i. rewrite H. reflexivity.
Qed.

Lemma mem_vals_write0 : forall size m a v,
  mem_vals size (S.mem_write m a 0 v) = mem_vals size m.
Proof.
  intros. apply mem_vals_ext. intro x. unfold S.mem_write.
  replace (andb (a <=? x) (x <? a + 0)) with false; [reflexivity|].
  symmetry. apply andb_false_iff.
  destruct (Z.leb_spec a x); [right; apply Z.ltb_ge; lia | left; reflexivity].
Qed.

Lemma mem_vals_write_step : forall size m a i v,
  0 <= a -> 0 <= i -> a + i < size ->
  upd_Znth (a + i) (mem_vals size (S.mem_write m a i v))
    (Vint (Int.repr ((v / 2 ^ (8 * i)) mod 256)))
  = mem_vals size (S.mem_write m a (i + 1) v).
Proof.
  intros size m a i v Ha Hi Hs.
  assert (Hl : forall f, Zlength (mem_vals size f) = size) by (intro; apply Zlength_mem; lia).
  apply Znth_eq_ext.
  - rewrite upd_Znth_Zlength by (rewrite Hl; lia). rewrite !Hl. reflexivity.
  - intros k Hk. rewrite upd_Znth_Zlength in Hk by (rewrite Hl; lia). rewrite Hl in Hk.
    rewrite Znth_mem by lia.
    destruct (Z.eq_dec k (a + i)) as [->|N].
    + rewrite upd_Znth_same by (rewrite Hl; lia).
      unfold S.mem_write.
      replace (andb (a <=? a + i) (a + i <? a + (i + 1))) with true
        by (symmetry; apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
      replace (a + i - a) with i by lia. reflexivity.
    + rewrite upd_Znth_diff by (rewrite ?Hl; lia).
      rewrite Znth_mem by lia. unfold S.mem_write.
      replace (andb (a <=? k) (k <? a + (i + 1))) with (andb (a <=? k) (k <? a + i));
        [reflexivity|].
      destruct (Z.ltb_spec k (a + i)); destruct (Z.ltb_spec k (a + (i + 1))); try lia; reflexivity.
Qed.

Lemma zext8 : forall w, Int.zero_ext 8 (Int.repr w) = Int.repr (w mod 256).
Proof.
  intro w.
  rewrite <- (Int.repr_unsigned (Int.zero_ext 8 (Int.repr w))).
  rewrite Int.zero_ext_mod by (cbn; lia).
  rewrite Int.unsigned_repr_eq.
  change (two_p 8) with 256. change Int.modulus with 4294967296.
  rewrite <- Znumtheory.Zmod_div_mod; try lia; [reflexivity | exists 16777216; reflexivity].
Qed.

Lemma store_byte : forall v i, 0 <= v < two64 -> 0 <= i < 8 ->
  Int.zero_ext 8 (Int.zero_ext 8 (Int.repr
    (Int64.Z_mod_modulus (Z.shiftr (Int64.Z_mod_modulus v)
       (Int64.Z_mod_modulus (8 * Int64.Z_mod_modulus i))))))
  = Int.repr ((v / 2 ^ (8 * i)) mod 256).
Proof.
  intros v i Hv Hi.
  assert (Hm : forall x, 0 <= x < two64 -> Int64.Z_mod_modulus x = x).
  { intros x Hx. rewrite Int64.Z_mod_modulus_eq. apply Z.mod_small.
    unfold two64 in Hx. change Int64.modulus with 18446744073709551616. lia. }
  rewrite (Hm v Hv), (Hm i) by (unfold two64; lia).
  rewrite (Hm (8 * i)) by (unfold two64; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  assert (Hw : 0 <= v / 2 ^ (8 * i) < two64).
  { split.
    - apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia].
    - apply Z.le_lt_trans with v; [|lia]. apply Z.div_le_upper_bound.
      + apply Z.pow_pos_nonneg; lia.
      + assert (0 < 2 ^ (8 * i)) by (apply Z.pow_pos_nonneg; lia). nia. }
  rewrite (Hm _ Hw).
  rewrite !zext8. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma shift_tc : forall i, 0 <= i < 8 ->
  Int64.Z_mod_modulus (8 * Int64.Z_mod_modulus i) < 64.
Proof.
  intros i Hi. rewrite !Int64.Z_mod_modulus_eq.
  change Int64.modulus with 18446744073709551616.
  rewrite (Z.mod_small i) by lia. rewrite Z.mod_small by lia. lia.
Qed.

Definition with_mem (st : M.State) (m : Z -> Z) : M.State :=
  M.mkState (M.regs st) m (M.pc st) (M.fuel st) (M.stat st).

Lemma state_vals_mem : forall st m, state_vals (with_mem st m) = state_vals st.
Proof. reflexivity. Qed.

Lemma goto_mem : forall p r m s t, M.mem (S.goto p r m s t) = m.
Proof. intros. unfold S.goto. destruct (_ && _)%bool; reflexivity. Qed.

Lemma is_reg_range : forall r, M.is_reg r = true -> 0 <= r < 16.
Proof.
  intros r H. unfold M.is_reg in H. apply andb_true_iff in H. destruct H as [A B].
  apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
Qed.
