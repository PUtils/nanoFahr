(* The main result: running nf_step on memory that represents a State leaves memory
   representing exactly what Step.step computes. *)

Require Import VST.floyd.proofauto.
Require Import NanoFahrC.nf_vm_clight.
Require Import NanoFahr.vst.Rep NanoFahr.vst.Simple NanoFahr.vst.Decode NanoFahr.vst.Float NanoFahr.vst.Host
               NanoFahr.vst.Io NanoFahr.vst.Dispatch.
Require NanoFahr.Encoding NanoFahr.Isolation.
Import NanoFahr.Machine (Prog, State).

Section VmStep.

Variable W : Type.
Variable host : S.Hosts W.
Variable world_rep : val -> W -> mpred.

Definition vm_step_pre (st : State) : Prop :=
  Invariants.state_wf st /\ 0 <= M.pc st < two64 /\ M.fuel st < two64.

Definition step_spec :=
  DECLARE _nf_step
  WITH pp : val, sh : share, shc : share, shg : share, p : Prog, l : layout, s : val, st : State, w : W
  PRE [ tptr t_prog, tptr t_state ]
    PROP (readable_share sh; readable_share shc; readable_share shg; prog_ok p l;
          vm_step_pre st; is_pointer_or_null (l_ctx l))
    PARAMS (pp; s)
    SEP (data_at sh t_prog (prog_vals p l) pp; state_rep s st; mem_rep p (l_mem l) st;
         data_at shc (tarray tuchar (M.code_len p * 8)) (code_vals p) (l_code l);
         data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l);
         func_ptr' (host_fn_spec W host world_rep) (l_host l);
         data_at_ Tsh (tarray tuchar (M.io_cap p)) (l_io_buf l);
         func_ptr' (host_io_fn_spec W host world_rep) (l_host_io l); world_rep (l_ctx l) w)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at sh t_prog (prog_vals p l) pp;
         state_rep s (fst (S.step F host p st w));
         mem_rep p (l_mem l) (fst (S.step F host p st w));
         data_at shc (tarray tuchar (M.code_len p * 8)) (code_vals p) (l_code l);
         data_at shg (tarray tuchar (l_granted_len l)) (table_vals l) (l_granted l);
         func_ptr' (host_fn_spec W host world_rep) (l_host l);
         data_at_ Tsh (tarray tuchar (M.io_cap p)) (l_io_buf l);
         func_ptr' (host_io_fn_spec W host world_rep) (l_host_io l); world_rep (l_ctx l) (snd (S.step F host p st w))).

Definition Gprog7 : funspecs :=
  ltac:(with_library prog [canonical_spec; module_on_spec; cost_spec; execute_spec W host world_rep; step_spec]).

Lemma status_cases : forall t,
  (t = M.Running /\ status_code t = 0) \/ (t <> M.Running /\ 0 < status_code t <= 9).
Proof.
  destruct t as [|c|[]|]; cbn;
    first [ left; split; reflexivity | right; split; [discriminate | lia] ].
Qed.

Lemma step_stopped : forall p st w, M.stat st <> M.Running ->
  S.step F host p st w = (st, w).
Proof.
  intros p st w N. unfold S.step. destruct (M.stat st); try reflexivity. contradiction.
Qed.

Lemma Znth_code : forall (d : Inhabitant val) p i, 0 <= i < M.code_len p * 8 ->
  @Znth val d i (code_vals p) = Vint (Int.repr (M.code_byte p i)).
Proof.
  intros d p i Hi. unfold code_vals. rewrite Znth_map.
  - rewrite Znth_upto; [reflexivity | rewrite Z2Nat.id by lia; lia].
  - rewrite Zlength_upto, Z2Nat.id by lia. lia.
Qed.

Lemma step_no_fuel : forall p st w, M.stat st = M.Running -> M.fuel st = 0 ->
  S.step F host p st w = (S.with_stat st M.OutOfFuel, w).
Proof.
  intros p st w R F. unfold S.step. rewrite R, F.
  pose proof (S.step_cost_pos p (M.pc st)) as C.
  replace (0 <? S.step_cost p (M.pc st)) with true by (symmetry; apply Z.ltb_lt; lia).
  reflexivity.
Qed.

Lemma cost_bad_pc : forall p st, M.pc st >= M.code_len p -> S.step_cost p (M.pc st) = 1.
Proof.
  intros p st P. unfold S.step_cost.
  replace (andb (0 <=? M.pc st) (M.pc st <? M.code_len p)) with false; [reflexivity|].
  symmetry. apply andb_false_iff. right. apply Z.ltb_ge. lia.
Qed.

Lemma cost_fetched : forall p st,
  0 <= M.pc st < M.code_len p ->
  S.step_cost p (M.pc st) =
    match M.fetch p (M.pc st) with Some x => M.cost x | None => 1 end.
Proof.
  intros p st P. unfold S.step_cost.
  replace (andb (0 <=? M.pc st) (M.pc st <? M.code_len p)) with true; [reflexivity|].
  symmetry. apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma step_bad_pc : forall p st w, M.stat st = M.Running -> M.fuel st > 0 ->
  M.pc st >= M.code_len p ->
  S.step F host p st w = (S.with_stat (Isolation.charged p st) (M.Trapped M.BadPc), w).
Proof.
  intros p st w R F P. unfold S.step, Isolation.charged. rewrite R.
  rewrite (cost_bad_pc p st P).
  replace (M.fuel st <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (negb (andb (0 <=? M.pc st) (M.pc st <? M.code_len p))) with true.
  - reflexivity.
  - symmetry. apply negb_true_iff, andb_false_iff. right. apply Z.ltb_ge. lia.
Qed.

Lemma step_too_dear : forall p st w, M.stat st = M.Running ->
  M.fuel st < S.step_cost p (M.pc st) ->
  S.step F host p st w = (S.with_stat st M.OutOfFuel, w).
Proof.
  intros p st w R F. unfold S.step. rewrite R.
  replace (M.fuel st <? S.step_cost p (M.pc st)) with true by (symmetry; apply Z.ltb_lt; exact F).
  reflexivity.
Qed.

Lemma cost_of_encoded : forall i op a b c imm,
  M.encode i = (op, a, b, c, imm) -> M.cost i = M.opcode_cost op.
Proof. intros. unfold M.cost, M.opcode_of. rewrite H. reflexivity. Qed.

Lemma cost_range : forall op, 1 <= M.opcode_cost op < two64.
Proof.
  intro op. pose proof (M.opcode_cost_pos op). pose proof (M.opcode_cost_small op).
  unfold two64. lia.
Qed.

Lemma body_nf_step : semax_body Vprog Gprog7 f_nf_step step_spec.
Proof.
  start_function.
  destruct H0 as [Wf [Pc Fu]].
  pose proof Wf as [W1 [W2 [W3 W4]]].
  assert (Hf : 0 <= M.fuel st < two64) by lia.
  pose proof H as Hprog.
  destruct H as [C0 [C1 [C2 [C3 [C4 [C5 [C6 C7]]]]]]].
  assert (Hlen : 0 <= M.code_len p < two64) by (unfold two64; lia).
  destruct (status_cases (M.stat st)) as [[Rn Sc] | [Rn Sc]].
  - unfold state_rep, state_vals, prog_vals. rewrite Rn. cbn [halt_code status_code].
    forward.
    forward_if; [ exfalso; first [ lia | congruence ] | ].
    forward.
    forward_if.
    + assert (F0 : M.fuel st = 0) by (apply repr64_zero; assumption).
      forward.
      forward.
      rewrite step_no_fuel by assumption.
      entailer!.
      unfold state_rep, state_vals, S.with_stat, prog_vals, mem_rep.
      cbn [fst snd M.regs M.pc M.fuel M.stat M.mem halt_code status_code]. cancel.
    + assert (Fp : M.fuel st > 0).
      { assert (M.fuel st <> 0) by (intro Z0; match goal with Hx : Int64.repr _ <> _ |- _ => apply Hx; rewrite Z0; reflexivity end). lia. }
      forward.
      forward.
      forward_if.
      * use_ltu Hp. apply Z.ltb_ge in Hp.
        forward.
        change (Int.signed (Int.repr 1)) with 1. rewrite sub64_repr.
        forward.
        forward.
        rewrite step_bad_pc by (try assumption; lia).
        entailer!.
        unfold state_rep, state_vals, S.with_stat, Isolation.charged, prog_vals, mem_rep.
        rewrite (cost_bad_pc p st) by lia.
        cbn [fst snd M.regs M.pc M.fuel M.stat M.mem halt_code status_code]. cancel.
      * use_ltu Hp. apply Z.ltb_lt in Hp.
        forward.
        forward.
        pose proof (C4 (M.pc st * 8) ltac:(lia)) as B0.
        forward.
        { rewrite Znth_code by lia. entailer!. rep_lia. }
        rewrite Znth_code by lia.
        forward.
        rewrite zext8, Z.mod_small by rep_lia.
        pose proof (C4 (M.pc st * 8 + 1) ltac:(lia)) as B1.
        forward.
        { rewrite Znth_code by lia. entailer!. rep_lia. }
        rewrite Znth_code by lia.
        forward.
        rewrite zext8, Z.mod_small by rep_lia.
        pose proof (C4 (M.pc st * 8 + 2) ltac:(lia)) as B2.
        forward.
        { rewrite Znth_code by lia. entailer!. rep_lia. }
        rewrite Znth_code by lia.
        forward.
        rewrite zext8, Z.mod_small by rep_lia.
        pose proof (C4 (M.pc st * 8 + 3) ltac:(lia)) as B3.
        forward.
        { rewrite Znth_code by lia. entailer!. rep_lia. }
        rewrite Znth_code by lia.
        forward.
        rewrite zext8, Z.mod_small by rep_lia.
        pose proof (C4 (M.pc st * 8 + 4) ltac:(lia)) as B4.
        forward.
        { rewrite Znth_code by lia. entailer!. rep_lia. }
        rewrite Znth_code by lia.
        forward.
        rewrite zext8, Z.mod_small by rep_lia.
        pose proof (C4 (M.pc st * 8 + 5) ltac:(lia)) as B5.
        forward.
        { rewrite Znth_code by lia. entailer!. rep_lia. }
        rewrite Znth_code by lia.
        forward.
        rewrite zext8, Z.mod_small by rep_lia.
        pose proof (C4 (M.pc st * 8 + 6) ltac:(lia)) as B6.
        forward.
        { rewrite Znth_code by lia. entailer!. rep_lia. }
        rewrite Znth_code by lia.
        forward.
        rewrite zext8, Z.mod_small by rep_lia.
        pose proof (C4 (M.pc st * 8 + 7) ltac:(lia)) as B7.
        forward.
        { rewrite Znth_code by lia. entailer!. rep_lia. }
        rewrite Znth_code by lia.
        forward.
        rewrite zext8, Z.mod_small by rep_lia.
        forward.
        rewrite !mul_repr, !add_repr.
        set (imm := M.imm_of_bytes (M.code_byte p (M.pc st * 8 + 4)) (M.code_byte p (M.pc st * 8 + 5))
                      (M.code_byte p (M.pc st * 8 + 6)) (M.code_byte p (M.pc st * 8 + 7))).
        assert (Eimm : M.code_byte p (M.pc st * 8 + 4) + M.code_byte p (M.pc st * 8 + 5) * 256 +
                       M.code_byte p (M.pc st * 8 + 6) * 65536 + M.code_byte p (M.pc st * 8 + 7) * 16777216 = imm)
          by (unfold imm, M.imm_of_bytes; lia).
        rewrite Eimm.
        assert (Himm : 0 <= imm <= Int.max_unsigned).
        { pose proof (Encoding.imm_range (M.code_byte p (M.pc st * 8 + 4)) (M.code_byte p (M.pc st * 8 + 5))
            (M.code_byte p (M.pc st * 8 + 6)) (M.code_byte p (M.pc st * 8 + 7))) as R.
          unfold Encoding.is_byte in R. rep_lia. }
        change (l_code l, (Vlong (Int64.repr (M.code_len p)), (l_mem l, (Vlong (Int64.repr (M.mem_size p)),
                (l_granted l, (Vlong (Int64.repr (l_granted_len l)), (l_host l, (l_ctx l, (l_host_io l, (l_io_buf l, (Vlong (Int64.repr (M.io_cap p)), Vlong (Int64.repr (M.modules p)))))))))))))
          with (prog_vals p l).
        forward_call (pp, sh, p, l, M.code_byte p (M.pc st * 8)).
        assert (Hrange : 0 <= M.pc st < M.code_len p) by lia.
        pose proof (cost_fetched p st Hrange) as Ec.
        destruct (M.module_on (M.modules p) (M.code_byte p (M.pc st * 8))) eqn:Mo.
        2: {
          assert (Fe : M.fetch p (M.pc st) = None).
          { unfold M.fetch. cbv zeta. rewrite Z.add_0_r, Mo. reflexivity. }
          rewrite Fe in Ec.
          assert (Fp2 : M.fuel st >= S.step_cost p (M.pc st)) by lia.
          forward_if.
          - forward.
            change (Int.signed (Int.repr 1)) with 1. rewrite sub64_repr.
            forward.
            forward.
            rewrite (Isolation.step_running F W host p st w Rn Fp2 Hrange), Fe.
            entailer!.
            unfold state_rep, state_vals, S.with_stat, Isolation.charged, mem_rep.
            rewrite Ec.
            cbn [fst snd M.regs M.pc M.fuel M.stat M.mem halt_code status_code]. cancel.
          - contradiction. }
        forward_if; [ exfalso; apply Int.one_not_zero; assumption | ].
        forward_call (M.code_byte p (M.pc st * 8), M.code_byte p (M.pc st * 8 + 1),
                      M.code_byte p (M.pc st * 8 + 2), M.code_byte p (M.pc st * 8 + 3), imm).
        assert (Ef : M.fetch p (M.pc st) = M.decode (M.code_byte p (M.pc st * 8)) (M.code_byte p (M.pc st * 8 + 1))
                       (M.code_byte p (M.pc st * 8 + 2)) (M.code_byte p (M.pc st * 8 + 3)) imm).
        { unfold M.fetch. cbv zeta. rewrite Z.add_0_r, Mo. reflexivity. }
        unfold canonical_ok. rewrite <- Ef.
        destruct (M.fetch p (M.pc st)) as [i|] eqn:Fe.
        -- symmetry in Ef. destruct (Encoding.encode_decode _ _ _ _ _ _ Ef) as [Enc Wfi].
           rewrite (cost_of_encoded i _ _ _ _ _ Enc) in Ec.
           set (price := M.opcode_cost (M.code_byte p (M.pc st * 8))) in *.
           pose proof (cost_range (M.code_byte p (M.pc st * 8))) as Pr. fold price in Pr.
           assert (Pr0 : 0 <= price < two64) by lia.
           forward_if.
           ++ exfalso. apply Int.one_not_zero. assumption.
           ++ forward_call (M.code_byte p (M.pc st * 8)).
              fold price.
              forward_if.
              ** use_ltu Hl. apply Z.ltb_lt in Hl.
                 forward.
                 forward.
                 rewrite (step_too_dear p st w Rn) by lia.
                 entailer!.
                 unfold state_rep, state_vals, S.with_stat, mem_rep.
                 cbn [fst snd M.regs M.pc M.fuel M.stat M.mem halt_code status_code]. cancel.
              ** use_ltu Hl. apply Z.ltb_ge in Hl.
                 forward.
                 assert (Fp2 : M.fuel st >= S.step_cost p (M.pc st)) by lia.
                 assert (Hrun : running_ok p (Isolation.charged p st)).
                 { unfold running_ok, Isolation.charged. cbn [M.stat M.pc M.fuel].
                   split; [ | split; [reflexivity | split; [assumption | unfold two64 in *; lia]]].
                   unfold Invariants.state_wf. cbn [M.regs M.mem M.fuel M.stat].
                   refine (conj W1 (conj W2 (conj _ _))); [lia | intros c' E; discriminate E]. }
                 assert (Cv : state_vals (Isolation.charged p st) =
                         (regs_vals (M.regs st), (Vlong (Int64.repr (M.pc st)), (Vlong (Int64.repr (M.fuel st - price)),
                         (Vlong (Int64.repr 0), Vint (Int.repr 0)))))).
                 { unfold state_vals, Isolation.charged. cbn [M.regs M.pc M.fuel M.stat halt_code status_code].
                   rewrite Ec. reflexivity. }
                 rewrite sub64_repr.
                 rewrite <- Cv.
                 fold (state_rep s (Isolation.charged p st)).
                 change (mem_rep p (l_mem l) st) with (mem_rep p (l_mem l) (Isolation.charged p st)).
                 forward_call (pp, sh, shg, p, l, s, Isolation.charged p st, i,
                   M.code_byte p (M.pc st * 8), M.code_byte p (M.pc st * 8 + 1),
                   M.code_byte p (M.pc st * 8 + 2), M.code_byte p (M.pc st * 8 + 3), imm, w).
                 rewrite (Isolation.step_running F W host p st w Rn Fp2 Hrange), Fe.
                 entailer!.
        -- assert (Fp2 : M.fuel st >= S.step_cost p (M.pc st)) by lia.
           forward_if.
           ++ forward.
              change (Int.signed (Int.repr 1)) with 1. rewrite sub64_repr.
              forward.
              forward.
              rewrite (Isolation.step_running F W host p st w Rn Fp2 Hrange), Fe.
              entailer!.
              unfold state_rep, state_vals, S.with_stat, Isolation.charged, mem_rep.
              rewrite Ec.
              cbn [fst snd M.regs M.pc M.fuel M.stat M.mem halt_code status_code]. cancel.
           ++ contradiction.
  - unfold state_rep, state_vals, prog_vals.
    forward.
    forward_if.
    + forward.
      rewrite step_stopped by assumption.
      entailer!.
    + exfalso. lia.
Qed.

End VmStep.
