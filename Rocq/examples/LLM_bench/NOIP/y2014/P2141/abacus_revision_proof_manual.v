From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2141 Require Import abacus_revision_goal.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2141 Require Import abacus_revision_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2141.abacus_revision_lib.
Local Open Scope sac.

Lemma proof_of_abacus_has_sum_safety_wit_5_split_goal_1 : abacus_has_sum_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  pose proof (abacus_values_nth__value_bounds l i PreH12 ltac:(lia)) as Hi.
  pose proof (abacus_values_nth__value_bounds l j PreH12 ltac:(lia)) as Hj.
  lia.
Qed.

Lemma proof_of_abacus_has_sum_safety_wit_5_split_goal_2 : abacus_has_sum_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  pose proof (abacus_values_nth__value_bounds l i PreH12 ltac:(lia)) as Hi.
  pose proof (abacus_values_nth__value_bounds l j PreH12 ltac:(lia)) as Hj.
  lia.
Qed.

Lemma proof_of_abacus_has_sum_safety_wit_5 : abacus_has_sum_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_has_sum_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_abacus_has_sum_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_abacus_has_sum_entail_wit_1_split_goal_1 : abacus_has_sum_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PairSumBefore.
  split.
  - intro Hfalse. lia.
  - intros (u & v & Hu & Huv & Hv & Hprefix & Hsum).
    destruct Hprefix as [Hprefix | [Hrow Hcol]]; lia.
Qed.

Lemma proof_of_abacus_has_sum_entail_wit_1 : abacus_has_sum_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_has_sum_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_abacus_has_sum_entail_wit_2_split_goal_1 : abacus_has_sum_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH12.
  unfold PairSumBefore.
  split; intros (u & v & Hu & Huv & Hv & Hprefix & Hsum);
    exists u, v; repeat split; try assumption; lia.
Qed.

Lemma proof_of_abacus_has_sum_entail_wit_2 : abacus_has_sum_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_has_sum_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_abacus_has_sum_entail_wit_3_1_split_goal_1 : abacus_has_sum_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  split.
  - intro Htrue. unfold PairSumBefore.
    exists i, j. repeat split; try assumption; lia.
  - intro Hpair. reflexivity.
Qed.

Lemma proof_of_abacus_has_sum_entail_wit_3_1 : abacus_has_sum_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_has_sum_entail_wit_3_1_split_goal_1.
Qed.

Lemma proof_of_abacus_has_sum_entail_wit_3_2_split_goal_1 : abacus_has_sum_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH15.
  unfold PairSumBefore.
  split.
  - intros (u & v & Hu & Huv & Hv & Hprefix & Hsum).
    exists u, v. repeat split; try assumption; lia.
  - intros (u & v & Hu & Huv & Hv & Hprefix & Hsum).
    exists u, v. repeat split; try assumption.
    destruct Hprefix as [Hrow | [Hrow Hcol]].
    + left. exact Hrow.
    + right. split; [exact Hrow |].
      destruct (Z_lt_ge_dec v j) as [Hlt | Hge]; [exact Hlt |].
      assert (v = j) by lia.
      subst u v. contradiction.
Qed.

Lemma proof_of_abacus_has_sum_entail_wit_3_2 : abacus_has_sum_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_has_sum_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_abacus_has_sum_entail_wit_4_split_goal_1 : abacus_has_sum_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH14.
  unfold PairSumBefore.
  split; intros (u & v & Hu & Huv & Hv & Hprefix & Hsum);
    exists u, v; repeat split; try assumption; lia.
Qed.

Lemma proof_of_abacus_has_sum_entail_wit_4 : abacus_has_sum_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_has_sum_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_abacus_has_sum_return_wit_1_split_goal_1 : abacus_has_sum_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = Zlength l) by lia.
  rewrite Hi in PreH12.
  rewrite PreH12.
  unfold PairSumBefore, HasTwoSum.
  split.
  - intros (u & v & Hu & Huv & Hv & Hprefix & Hsum).
    exists u, v. repeat split; assumption.
  - intros (u & v & Hu & Huv & Hv & Hsum).
    exists u, v. repeat split; try assumption.
    left. lia.
Qed.

Lemma proof_of_abacus_has_sum_return_wit_1 : abacus_has_sum_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_has_sum_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_abacus_entail_wit_1_split_goal_1 : abacus_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite abacus_count_zero__target_counting. lia.
Qed.

Lemma proof_of_abacus_entail_wit_1_split_goal_2 : abacus_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite abacus_count_zero__target_counting. lia.
Qed.

Lemma proof_of_abacus_entail_wit_1_split_goal_3 : abacus_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_abacus_entail_wit_1_split_goal_4 : abacus_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_abacus_entail_wit_1_split_goal_5 : abacus_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_abacus_entail_wit_1 : abacus_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_abacus_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_abacus_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_abacus_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_abacus_entail_wit_1_split_goal_5.
Qed.

Lemma proof_of_abacus_entail_wit_2_1_split_goal_1 : abacus_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsuccess : HasTwoSum l (Znth k l 0)).
  { apply (proj1 PreH5). lia. }
  rewrite abacus_count_step__target_counting by lia.
  destruct (Sum.prop_dec (HasTwoSum l (Znth k l 0))); [lia | contradiction].
Qed.

Lemma proof_of_abacus_entail_wit_2_1_split_goal_2 : abacus_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsuccess : HasTwoSum l (Znth k l 0)).
  { apply (proj1 PreH5). lia. }
  rewrite abacus_count_step__target_counting by lia.
  destruct (Sum.prop_dec (HasTwoSum l (Znth k l 0))); [lia | contradiction].
Qed.

Lemma proof_of_abacus_entail_wit_2_1_split_goal_3 : abacus_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsuccess : HasTwoSum l (Znth k l 0)).
  { apply (proj1 PreH5). lia. }
  rewrite abacus_count_step__target_counting by lia.
  destruct (Sum.prop_dec (HasTwoSum l (Znth k l 0))); [lia | contradiction].
Qed.

Lemma proof_of_abacus_entail_wit_2_1_split_goal_4 : abacus_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsuccess : HasTwoSum l (Znth k l 0)).
  { apply (proj1 PreH5). lia. }
  rewrite abacus_count_step__target_counting by lia.
  destruct (Sum.prop_dec (HasTwoSum l (Znth k l 0))); [lia | contradiction].
Qed.

Lemma proof_of_abacus_entail_wit_2_1_split_goal_5 : abacus_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hsuccess : HasTwoSum l (Znth k l 0)).
  { apply (proj1 PreH5). lia. }
  rewrite abacus_count_step__target_counting by lia.
  destruct (Sum.prop_dec (HasTwoSum l (Znth k l 0))); [lia | contradiction].
Qed.

Lemma proof_of_abacus_entail_wit_2_1 : abacus_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_abacus_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_abacus_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_abacus_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_abacus_entail_wit_2_1_split_goal_5.
Qed.

Lemma proof_of_abacus_entail_wit_2_2_split_goal_1 : abacus_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfailure : ~ HasTwoSum l (Znth k l 0)).
  { intro Hsuccess. apply (proj2 PreH5) in Hsuccess. lia. }
  rewrite abacus_count_step__target_counting by lia.
  destruct (Sum.prop_dec (HasTwoSum l (Znth k l 0))); [contradiction | lia].
Qed.

Lemma proof_of_abacus_entail_wit_2_2_split_goal_2 : abacus_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfailure : ~ HasTwoSum l (Znth k l 0)).
  { intro Hsuccess. apply (proj2 PreH5) in Hsuccess. lia. }
  rewrite abacus_count_step__target_counting by lia.
  destruct (Sum.prop_dec (HasTwoSum l (Znth k l 0))); [contradiction | lia].
Qed.

Lemma proof_of_abacus_entail_wit_2_2_split_goal_3 : abacus_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfailure : ~ HasTwoSum l (Znth k l 0)).
  { intro Hsuccess. apply (proj2 PreH5) in Hsuccess. lia. }
  rewrite abacus_count_step__target_counting by lia.
  destruct (Sum.prop_dec (HasTwoSum l (Znth k l 0))); [contradiction | lia].
Qed.

Lemma proof_of_abacus_entail_wit_2_2_split_goal_4 : abacus_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfailure : ~ HasTwoSum l (Znth k l 0)).
  { intro Hsuccess. apply (proj2 PreH5) in Hsuccess. lia. }
  rewrite abacus_count_step__target_counting by lia.
  destruct (Sum.prop_dec (HasTwoSum l (Znth k l 0))); [contradiction | lia].
Qed.

Lemma proof_of_abacus_entail_wit_2_2_split_goal_5 : abacus_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfailure : ~ HasTwoSum l (Znth k l 0)).
  { intro Hsuccess. apply (proj2 PreH5) in Hsuccess. lia. }
  rewrite abacus_count_step__target_counting by lia.
  destruct (Sum.prop_dec (HasTwoSum l (Znth k l 0))); [contradiction | lia].
Qed.

Lemma proof_of_abacus_entail_wit_2_2 : abacus_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_abacus_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_abacus_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_abacus_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_abacus_entail_wit_2_2_split_goal_5.
Qed.

Lemma proof_of_abacus_return_wit_1_split_goal_1 : abacus_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hk : k = n) by lia.
  rewrite <- Hk. exact PreH8.
Qed.

Lemma proof_of_abacus_return_wit_1 : abacus_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_abacus_partial_solve_wit_2_pure_split_goal_1 : abacus_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  pose proof (abacus_values_nth__value_bounds l k PreH16 ltac:(lia)) as Hk.
  lia.
Qed.

Lemma proof_of_abacus_partial_solve_wit_2_pure_split_goal_2 : abacus_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  pose proof (abacus_values_nth__value_bounds l k PreH16 ltac:(lia)) as Hk.
  lia.
Qed.

Lemma proof_of_abacus_partial_solve_wit_2_pure : abacus_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_abacus_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_abacus_partial_solve_wit_2_pure_split_goal_2.
Qed.
