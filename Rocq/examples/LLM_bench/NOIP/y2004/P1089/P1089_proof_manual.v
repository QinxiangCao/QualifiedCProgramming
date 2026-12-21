From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1089 Require Import P1089_goal.
From SimpleC.EE.LLM_bench.NOIP.y2004.P1089 Require Import P1089_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2004.P1089.P1089_lib.
Local Open Scope sac.

Lemma proof_of_savings_plan_safety_wit_5_split_goal_1 : savings_plan_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength budget 12 budgets).
  Intros_p Hlength.
  dump_pre_spatial.
  assert (Hmember : In (Znth month budgets 0) budgets).
  { unfold Znth. apply nth_In. apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia. rewrite <- Zlength_correct. lia. }
  rewrite Forall_forall in PreH8.
  specialize (PreH8 _ Hmember).
  int_auto.
Qed.

Lemma proof_of_savings_plan_safety_wit_5_split_goal_2 : savings_plan_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength budget 12 budgets).
  Intros_p Hlength.
  dump_pre_spatial.
  assert (Hmember : In (Znth month budgets 0) budgets).
  { unfold Znth. apply nth_In. apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia. rewrite <- Zlength_correct. lia. }
  rewrite Forall_forall in PreH9.
  specialize (PreH9 _ Hmember).
  int_auto.
Qed.

Lemma proof_of_savings_plan_safety_wit_5 : savings_plan_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_savings_plan_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_savings_plan_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_savings_plan_safety_wit_6_split_goal_1 : savings_plan_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength budget 12 budgets).
  Intros_p Hlength.
  dump_pre_spatial.
  assert (Hmember : In (Znth month budgets 0) budgets).
  { unfold Znth. apply nth_In. apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia. rewrite <- Zlength_correct. lia. }
  rewrite Forall_forall in PreH8.
  specialize (PreH8 _ Hmember).
  int_auto.
Qed.

Lemma proof_of_savings_plan_safety_wit_6_split_goal_2 : savings_plan_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength budget 12 budgets).
  Intros_p Hlength.
  dump_pre_spatial.
  assert (Hmember : In (Znth month budgets 0) budgets).
  { unfold Znth. apply nth_In. apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia. rewrite <- Zlength_correct. lia. }
  rewrite Forall_forall in PreH9.
  specialize (PreH9 _ Hmember).
  int_auto.
Qed.

Lemma proof_of_savings_plan_safety_wit_6 : savings_plan_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_savings_plan_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_savings_plan_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_savings_plan_safety_wit_14_split_goal_1 : savings_plan_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (savings_step_bounds__monthly_transition budgets month cash
    ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia)) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_savings_plan_safety_wit_14_split_goal_2 : savings_plan_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (savings_step_bounds__monthly_transition budgets month cash
    ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia)) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_savings_plan_safety_wit_14 : savings_plan_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_savings_plan_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_savings_plan_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_savings_plan_safety_wit_15_split_goal_1 : savings_plan_safety_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (savings_step_bounds__monthly_transition budgets month cash
    ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia)) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_savings_plan_safety_wit_15_split_goal_2 : savings_plan_safety_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (savings_step_bounds__monthly_transition budgets month cash
    ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia)) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_savings_plan_safety_wit_15 : savings_plan_safety_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_savings_plan_safety_wit_15_split_goal_1.
  - Goal_apply proof_of_savings_plan_safety_wit_15_split_goal_2.
Qed.

Lemma proof_of_savings_plan_safety_wit_16_split_goal_1 : savings_plan_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (savings_step_bounds__monthly_transition budgets month cash
    ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia)) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_savings_plan_safety_wit_16_split_goal_2 : savings_plan_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (savings_step_bounds__monthly_transition budgets month cash
    ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia)) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_savings_plan_safety_wit_16 : savings_plan_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_savings_plan_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_savings_plan_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_savings_plan_entail_wit_1_split_goal_1 : savings_plan_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply savings_prefix_empty.
Qed.

Lemma proof_of_savings_plan_entail_wit_1 : savings_plan_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_savings_plan_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_savings_plan_entail_wit_2_split_goal_1 : savings_plan_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (savings_step_bounds__monthly_transition budgets month cash
    ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia)) as Hbounds.
  cbv zeta in Hbounds.
  eapply savings_prefix_extend; [lia | eassumption | lia | lia | lia].
Qed.

Lemma proof_of_savings_plan_entail_wit_2_split_goal_2 : savings_plan_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (savings_step_bounds__monthly_transition budgets month cash
    ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia)) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_savings_plan_entail_wit_2_split_goal_3 : savings_plan_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (savings_step_bounds__monthly_transition budgets month cash
    ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia)) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_savings_plan_entail_wit_2_split_goal_4 : savings_plan_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (savings_step_bounds__monthly_transition budgets month cash
    ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia)) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_savings_plan_entail_wit_2_split_goal_5 : savings_plan_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (savings_step_bounds__monthly_transition budgets month cash
    ltac:(lia) ltac:(assumption) ltac:(lia) ltac:(lia)) as Hbounds.
  cbv zeta in Hbounds.
  lia.
Qed.

Lemma proof_of_savings_plan_entail_wit_2 : savings_plan_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_savings_plan_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_savings_plan_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_savings_plan_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_savings_plan_entail_wit_2_split_goal_4.
  - Goal_apply proof_of_savings_plan_entail_wit_2_split_goal_5.
Qed.

Lemma proof_of_savings_plan_return_wit_1_split_goal_1 : savings_plan_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (month = 12) by lia. subst month.
  right. exists cash, savings. split; [assumption | reflexivity].
Qed.

Lemma proof_of_savings_plan_return_wit_1 : savings_plan_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_savings_plan_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_savings_plan_return_wit_2_split_goal_1 : savings_plan_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  left. exists month, cash, savings.
  repeat split; try assumption; try reflexivity; lia.
Qed.

Lemma proof_of_savings_plan_return_wit_2 : savings_plan_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_savings_plan_return_wit_2_split_goal_1.
Qed.
