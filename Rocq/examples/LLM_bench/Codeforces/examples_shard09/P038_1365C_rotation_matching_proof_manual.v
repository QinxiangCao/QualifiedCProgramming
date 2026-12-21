From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P038_1365C_rotation_matching_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P038_1365C_rotation_matching_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P038_1365C_rotation_matching_lib.
Local Open Scope sac.
Module IntUndefBytes := ArrayUndefByteBridge(StoreIntAsElement).

Lemma proof_of_solver_safety_wit_3_split_goal_1 : solver_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold PositionTable in PreH9, PreH10.
  destruct PreH9 as [_ [_ [_ Hpa]]].
  destruct PreH10 as [_ [_ [_ Hpb]]].
  specialize (Hpa v ltac:(lia)).
  specialize (Hpb v ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_3_split_goal_2 : solver_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold PositionTable in PreH9, PreH10.
  destruct PreH9 as [_ [_ [_ Hpa]]].
  destruct PreH10 as [_ [_ [_ Hpb]]].
  specialize (Hpa v ltac:(lia)).
  specialize (Hpb v ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_6_split_goal_1 : solver_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RotationTallyPrefix in PreH13.
  destruct PreH13 as [_ [_ Hall]].
  specialize (Hall shift ltac:(lia)) as [_ Hbound].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_6_split_goal_2 : solver_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RotationTallyPrefix in PreH13.
  destruct PreH13 as [_ [_ Hall]].
  specialize (Hall shift ltac:(lia)) as [_ Hbound].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace n with (n - 1 + 1) at 1 by lia.
  rewrite (IntArray.undef_full_unfold cnt (n - 1) (@nil Z)) by lia.
  replace (cnt + 0 * sizeof(INT)) with cnt by lia.
  sep_apply_l_atomic (valid_undef_store_int cnt).
  Intros_p Hvalid.
  dump_pre_spatial.
  unfold valid_object in Hvalid.
  tauto.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_spatial : solver_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (sizeof(INT) * n) with (n * sizeof(INT)) by ring.
  apply IntUndefBytes.undef_full_to_uchar_full.
  - exact union_undef_int_to_uchar_full.
  - lia.
Qed.









Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold Pre in PreH1.
  destruct PreH1 as [Ha Hb].
  eapply position_table_from_permutation_inverse__setup_layout.
  - exact PreH7.
  - exact PreH10.
  - rewrite PreH7 in Hb. exact Hb.
  - exact PreH5.
  - intros i Hi. apply (proj2 (PreH11 i Hi)).
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold Pre in PreH1.
  destruct PreH1 as [Ha Hb].
  eapply position_table_from_permutation_inverse__setup_layout.
  - symmetry. exact PreH6.
  - exact PreH9.
  - rewrite <- PreH6 in Ha. exact Ha.
  - exact PreH4.
  - intros i Hi. apply (proj1 (PreH11 i Hi)).
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_spatial : solver_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hblock : forall p,
    aligned_4 p ->
    UCharArray.full p 4 (repeat 0 4%nat) |--
    IntArray.full p 1 (repeat 0 1%nat)).
{
    intros p Halign.
    sep_apply_l_atomic (uchar_full_to_store_integer 4 4 p
      (Vector.const 0 4) 0 ltac:(lia) Halign
      ltac:(reflexivity)
      ltac:(unfold valid_signed_value; vm_compute; split; congruence)).
    change ((p # Int |-> 0) |-- IntArray.full p 1 (0 :: nil)).
    rewrite (IntArray.full_unfold p 1 nil 0).
    rewrite (IntArray.seg_empty p 1 1).
    split_pure_spatial.
    - cancel.
    - split_pures; dump_pre_spatial; reflexivity.
  }
  assert (Harray : forall (k : nat) p,
    aligned_4 p ->
    UCharArray.full p (4 * Z.of_nat k) (repeat 0 (4 * k)%nat) |--
    IntArray.full p (Z.of_nat k) (repeat 0 k)).
  {
    induction k as [|k IH]; intros p Halign.
    - change (UCharArray.full p 0 nil |-- IntArray.full p 0 nil).
      rewrite UCharArray.full_empty, IntArray.full_empty.
      cancel.
    - replace (repeat 0 (4 * S k)%nat)
        with (repeat 0 4%nat ++ repeat 0 (4 * k)%nat).
      2:{ rewrite <- repeat_app. f_equal. lia. }
      replace (repeat 0 (S k)) with (0 :: repeat 0 k) by reflexivity.
      sep_apply_l_atomic
        (UCharArray.full_to_seg p (4 * Z.of_nat (S k))
          (repeat 0 4%nat ++ repeat 0 (4 * k)%nat)).
      sep_apply_l_atomic
        (UCharArray.seg_split_to_seg p 0 4 (4 * Z.of_nat (S k))
          (repeat 0 4%nat ++ repeat 0 (4 * k)%nat) ltac:(lia)).
      replace (4 - 0) with (Zlength (repeat 0 4%nat)) by
        (rewrite Zlength_correct, repeat_length; lia).
      rewrite sublist_app_exact1.
      rewrite (sublist_split_app_r (Zlength (repeat 0 4%nat))
        (4 * Z.of_nat (S k) - 0) 4
        (repeat 0 4%nat) (repeat 0 (4 * k)%nat)) by
          (rewrite Zlength_correct, repeat_length; lia).
      replace (4 * Z.of_nat (S k) - 4) with (4 * Z.of_nat k) by lia.
      rewrite sublist_self by
        (rewrite Zlength_correct, repeat_length; lia).
      sep_apply_l_atomic
        (UCharArray.seg_to_full p 0 4 (repeat 0 4%nat)).
      sep_apply_l_atomic
        (UCharArray.seg_to_full p 4 (4 * Z.of_nat (S k))
          (repeat 0 (4 * k)%nat)).
      replace (p + 0 * 1) with p by ring.
      change (p + 4 * sizeof(UCHAR)) with (p + 4).
      sep_apply_l_atomic (Hblock p Halign).
      assert (Halign4 : aligned_4 (p + 4)).
      {
        unfold aligned_4 in *.
        rewrite Z.add_mod by lia.
        rewrite Halign.
        reflexivity.
      }
      replace (4 * Z.of_nat (S k) - 4) with (4 * Z.of_nat k) by lia.
      sep_apply_l_atomic (IH (p + 4) Halign4).
      pose proof
        (IntArray.full_merge_to_full p 1 (Z.of_nat (S k))
          (repeat 0 1%nat) (repeat 0 k) ltac:(lia)) as Hmerge.
      change (p + 1 * sizeof(INT)) with (p + 4) in Hmerge.
      replace (Z.of_nat (S k) - 1) with (Z.of_nat k) in Hmerge by lia.
      sep_apply Hmerge.
      cbn. reflexivity.
  }
  pose proof (Harray (Z.to_nat n) cnt PreH8) as Hwhole.
  replace (Z.of_nat (Z.to_nat n)) with n in Hwhole by lia.
  unfold repeat_Z.
  replace (Z.to_nat (4 * n)) with (4 * Z.to_nat n)%nat by lia.
  exact Hwhole.
Qed.









Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RotationTallyPrefix.
  split.
  - unfold repeat_Z. rewrite Zlength_correct, repeat_length. lia.
  - split; [lia |].
    intros s Hs.
    unfold repeat_Z. rewrite Znth_repeat.
    split.
    + symmetry. apply set_card_empty__setup_layout.
      intros v [Hv _]. lia.
    + lia.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_4_1_split_goal_1 : solver_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PositionTable in PreH10, PreH11.
  destruct PreH10 as [_ [_ [_ Hpa]]].
  destruct PreH11 as [_ [_ [_ Hpb]]].
  specialize (Hpa v ltac:(lia)).
  specialize (Hpb v ltac:(lia)).
  symmetry.
  apply Z.rem_small.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_4_1_split_goal_2 : solver_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PositionTable in PreH10, PreH11.
  destruct PreH10 as [_ [_ [_ Hpa]]].
  destruct PreH11 as [_ [_ [_ Hpb]]].
  specialize (Hpa v ltac:(lia)).
  specialize (Hpb v ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_4_2_split_goal_1 : solver_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PositionTable in PreH10, PreH11.
  destruct PreH10 as [_ [_ [_ Hpa]]].
  destruct PreH11 as [_ [_ [_ Hpb]]].
  specialize (Hpa v ltac:(lia)).
  specialize (Hpb v ltac:(lia)).
  replace (Znth v pa_spec 0 - Znth v pb_spec 0 + n)
    with ((Znth v pa_spec 0 - Znth v pb_spec 0) + 1 * n) by ring.
  rewrite Z.rem_add by nia.
  symmetry.
  apply Z.rem_small.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_4_2_split_goal_2 : solver_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PositionTable in PreH10, PreH11.
  destruct PreH10 as [_ [_ [_ Hpa]]].
  destruct PreH11 as [_ [_ [_ Hpb]]].
  specialize (Hpa v ltac:(lia)).
  specialize (Hpb v ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply rotation_tally_prefix_step__tally_transitions; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_1 : solver_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RotationTallyPrefix in PreH11.
  destruct PreH11 as [Hlen _].
  unfold CountPrefixMaximum.
  split; [lia |].
  split; [lia |].
  split.
  - intros i Hi. lia.
  - split; intros; lia.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_2 : solver_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (v = n + 1) by lia.
  subst v.
  exact PreH11.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_7_1_split_goal_1 : solver_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RotationTallyPrefix in PreH12.
  destruct PreH12 as [Hlen _].
  eapply count_prefix_max_step_gt__tally_transitions; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_7_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_7_2_split_goal_1 : solver_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RotationTallyPrefix in PreH12.
  destruct PreH12 as [Hlen [_ Hall]].
  specialize (Hall s ltac:(lia)) as [_ Hnonneg].
  eapply count_prefix_max_step_le__tally_transitions; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_7_2_split_goal_1.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold PositionTable in PreH9, PreH10.
  destruct PreH9 as [_ [_ [Ha _]]].
  destruct PreH10 as [_ [_ [Hb _]]].
  intros i Hi.
  split.
  - exact (proj2 (Ha i Hi)).
  - exact (proj2 (Hb i Hi)).
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_2 : solver_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold PositionTable in PreH10.
  tauto.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_3 : solver_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold PositionTable in PreH9.
  tauto.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_4 : solver_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (s = n) by lia.
  subst s.
  apply (rotation_tally_max_implies_spec__final_result
    a b pa_spec pb_spec n counts best);
    assumption || lia.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_spatial : solver_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (IntArray.full_to_full_shape cnt n counts).
  cancel.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_2.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_3.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_4.
Qed.
