From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2001.P1025 Require Import p1025_goal.
From SimpleC.EE.LLM_bench.NOIP.y2001.P1025 Require Import p1025_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2001.P1025.p1025_lib.
Local Open Scope sac.

Lemma proof_of_count_partitions_safety_wit_18_split_goal_1 : count_partitions_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hk2 : 2 <= k) by lia.
  assert (Hnk0 : 0 <= n - k) by lia.
  assert (Hnk200 : n - k <= 200) by lia.
  assert (Hnm0 : 0 <= n - 1) by lia.
  assert (Hnm200 : n - 1 <= 200) by lia.
  assert (Hkm0 : 0 <= k - 1) by lia.
  assert (Hkm6 : k - 1 <= 6) by lia.
  pose proof (Spec_upper_200__recurrence_bound (n - k) k retval_2 Hnk0 Hnk200 PreH12 PreH13 PreH1) as Hub2.
  pose proof (Spec_upper_200__recurrence_bound (n - 1) (k - 1) retval Hnm0 Hnm200 Hkm0 Hkm6 PreH2) as Hub1.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_count_partitions_safety_wit_18_split_goal_2 : count_partitions_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (Spec_nonneg__recurrence_bound (n - k) k retval_2 PreH1) as Hlo2.
  pose proof (Spec_nonneg__recurrence_bound (n - 1) (k - 1) retval PreH2) as Hlo1.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_count_partitions_safety_wit_18 : count_partitions_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_partitions_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_count_partitions_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_count_partitions_return_wit_1_split_goal_1 : count_partitions_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hk2 : 2 <= k) by lia.
  assert (Hkn : k <= n) by lia.
  exact (Spec_recurrence__recurrence_bound n k retval_2 retval PreH10 Hk2 Hkn PreH1 PreH2).
Qed.

Lemma proof_of_count_partitions_return_wit_1 : count_partitions_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_partitions_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_partitions_return_wit_2_split_goal_1 : count_partitions_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PartitionCount.
  symmetry.
  apply finite_sum_empty__base_cases.
  intros parts Hparts.
  destruct Hparts as [[Hlen Hforall] [Hinc Hsum]].
  assert (Hle : Zlength parts <= ListLib.sum parts).
  {
    apply positive_length_le_sum__base_cases.
    apply Forall_forall.
    intros x Hx.
    pose proof (proj1 (Forall_forall _ parts) Hforall x Hx) as Hxbound.
    exact (proj2 Hxbound).
  }
  lia.
Qed.

Lemma proof_of_count_partitions_return_wit_2 : count_partitions_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_partitions_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_count_partitions_return_wit_3_split_goal_1 : count_partitions_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PartitionCount.
  symmetry.
  apply finite_sum_singleton__base_cases with (w := [n]).
  - simpl. repeat constructor; lia.
  - intros parts Hparts.
    destruct Hparts as [[Hlen Hforall] [Hinc Hsum]].
    destruct parts as [| x parts]; [rewrite Zlength_nil in Hlen; lia |].
    destruct parts as [| y parts].
    + unfold ListLib.sum in Hsum. simpl in Hsum.
      assert (Hxeq : x = n) by lia. subst x. reflexivity.
    + rewrite Zlength_cons, Zlength_cons in Hlen.
      pose proof (Zlength_nonneg parts) as Hznonneg. lia.
Qed.

Lemma proof_of_count_partitions_return_wit_3 : count_partitions_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_partitions_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_count_partitions_return_wit_4_split_goal_1 : count_partitions_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PartitionCount.
  symmetry.
  apply finite_sum_empty__base_cases.
  intros parts Hparts.
  destruct Hparts as [[Hlen Hforall] [Hinc Hsum]].
  assert (Hkpos : k > 0) by lia.
  assert (Hle : Zlength parts <= ListLib.sum parts).
  {
    apply positive_length_le_sum__base_cases.
    apply Forall_forall.
    intros x Hx.
    pose proof (proj1 (Forall_forall _ parts) Hforall x Hx) as Hxbound.
    exact (proj2 Hxbound).
  }
  lia.
Qed.

Lemma proof_of_count_partitions_return_wit_4 : count_partitions_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_partitions_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_count_partitions_return_wit_5_split_goal_1 : count_partitions_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PartitionCount.
  symmetry.
  apply finite_sum_empty__base_cases.
  intros parts Hparts.
  destruct Hparts as [[Hlen Hforall] [Hinc Hsum]].
  destruct parts as [| x parts].
  - unfold ListLib.sum in Hsum. simpl in Hsum. lia.
  - rewrite Zlength_cons in Hlen.
    pose proof (Zlength_nonneg parts) as Hznonneg. lia.
Qed.

Lemma proof_of_count_partitions_return_wit_5 : count_partitions_return_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_partitions_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_count_partitions_return_wit_6_split_goal_1 : count_partitions_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PartitionCount.
  symmetry.
  apply finite_sum_singleton__base_cases with (w := []).
  - simpl. repeat constructor; lia.
  - intros parts Hparts.
    destruct Hparts as [[Hlen Hforall] [Hinc Hsum]].
    destruct parts as [| x parts]; [reflexivity |].
    rewrite Zlength_cons in Hlen.
    pose proof (Zlength_nonneg parts) as Hznonneg. lia.
Qed.

Lemma proof_of_count_partitions_return_wit_6 : count_partitions_return_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_partitions_return_wit_6_split_goal_1.
Qed.

