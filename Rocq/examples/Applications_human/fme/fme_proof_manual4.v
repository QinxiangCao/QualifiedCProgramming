From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.fme Require Import fme_goal.
Import naive_C_Rules.
From SimpleC.EE.Applications_human.fme Require Import fme_lib.
Import naive_C_Rules.
Local Open Scope sac.

From SimpleC.EE.Applications_human.fme Require Import fme_proof_manual1.
From SimpleC.EE.Applications_human.fme Require Import fme_proof_manual2.
From SimpleC.EE.Applications_human.fme Require Import fme_proof_manual3.

Lemma proof_of_real_shadow_entail_wit_1_split_goal_1 :
  real_shadow_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply InequList_Zeros_range_empty.
Qed.

Lemma proof_of_real_shadow_entail_wit_1_split_goal_2 :
  real_shadow_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply self_LP_implies.
Qed.

Lemma proof_of_real_shadow_entail_wit_1 : real_shadow_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_real_shadow_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_real_shadow_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_real_shadow_entail_wit_2_2_split_goal_1 :
  real_shadow_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (eliminate_keep_Zeros _ _ _ _ _ PreH9 PreH22
    (ltac:(lia)) (ltac:(lia)) _ _ _ PreH10) as Keep.
  pose proof (eliminate_add_Zeros _ _ _ _ _ PreH9 PreH22 PreH23
    (ltac:(lia)) (ltac:(lia)) _ _ _ PreH10) as Add.
  pose proof (generate_new_contraints_keep_Zeros _ _ _ _ _ _ PreH2
    (proj1 Keep) (proj1 (proj2 Keep)) (ltac:(lia)) (ltac:(lia))).
  pose proof (generate_new_contraints_add_Zeros _ _ _ _ (cnt + 1)
    (n + 1) PreH2 (ltac:(tauto)) (ltac:(tauto))
    (ltac:(lia)) (ltac:(lia))).
  replace (cnt - 1 + 1) with cnt in * by lia.
  apply InequList_Zeros_range_extend_left ; try auto.
  - subst l3. apply InequList_Zeros_app ; try tauto.
  - subst l3. apply InequList_nth_zero_app ; try tauto.
Qed.

Lemma proof_of_real_shadow_entail_wit_2_2_split_goal_2 :
  real_shadow_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply LP_implies_trans with (lp2:=l2); try tauto.
  apply FME_step_sound with cnt.
  rewrite PreH3.
  unfold form_BP in PreH10.
  destruct PreH10 as [BP1 [BP2 BP3]].
  rewrite BP3.
  rewrite BP1, BP2 in PreH2.
  constructor; tauto.
Qed.

Lemma proof_of_real_shadow_entail_wit_2_2 : real_shadow_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_real_shadow_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_real_shadow_entail_wit_2_2_split_goal_2.
Qed.

Lemma proof_of_real_shadow_entail_wit_2_1_split_goal_1 :
  real_shadow_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (eliminate_keep_Zeros _ _ _ _ _ PreH7 PreH20
    (ltac:(lia)) (ltac:(lia)) _ _ _ PreH8) as Keep.
  pose proof (eliminate_add_Zeros _ _ _ _ _ PreH7 PreH20 PreH21
    (ltac:(lia)) (ltac:(lia)) _ _ _ PreH8) as Add.
  pose proof (generate_new_contraints_keep_Zeros _ _ _ _ _ _ PreH2
    (proj1 Keep) (proj1 (proj2 Keep)) (ltac:(lia)) (ltac:(lia))).
  pose proof (generate_new_contraints_add_Zeros _ _ _ _ (cnt + 1)
    (n + 1) PreH2 (ltac:(tauto)) (ltac:(tauto))
    (ltac:(lia)) (ltac:(lia))).
  replace (cnt - 1 + 1) with cnt in * by lia.
  apply InequList_Zeros_range_extend_left ; try auto.
  - subst l3. apply InequList_Zeros_app ; try tauto.
  - subst l3. apply InequList_nth_zero_app ; try tauto.
Qed.

Lemma proof_of_real_shadow_entail_wit_2_1_split_goal_2 :
  real_shadow_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply LP_implies_trans with (lp2:=l2); try tauto.
  apply FME_step_sound with cnt.
  rewrite PreH3.
  unfold form_BP in PreH8.
  destruct PreH8 as [BP1 [BP2 BP3]].
  rewrite BP3.
  rewrite BP1, BP2 in PreH2.
  constructor; tauto.
Qed.

Lemma proof_of_real_shadow_entail_wit_2_1 : real_shadow_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_real_shadow_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_real_shadow_entail_wit_2_1_split_goal_2.
Qed.

Lemma proof_of_real_shadow_return_wit_1_split_goal_1 :
  real_shadow_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (cnt + 1) with 1 in * by lia.
  exact PreH7.
Qed.

Lemma proof_of_real_shadow_return_wit_1 : real_shadow_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_real_shadow_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_real_shadow_return_wit_3_split_goal_spatial :
  real_shadow_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  sep_apply inequlist_0_implies_nil.
  Intros_p Hnil.
  normalize.
  cancel.
Qed.

Lemma proof_of_real_shadow_return_wit_3 : real_shadow_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_real_shadow_return_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_real_shadow_return_wit_5_split_goal_spatial :
  real_shadow_return_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  sep_apply inequlist_0_implies_nil.
  Intros_p Hnil.
  normalize.
  cancel.
Qed.

Lemma proof_of_real_shadow_return_wit_5 : real_shadow_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_real_shadow_return_wit_5_split_goal_spatial.
Qed.

Lemma proof_of_real_shadow_return_wit_7_split_goal_1 :
  real_shadow_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  apply InequList_Zeros_nil.
Qed.

Lemma proof_of_real_shadow_return_wit_7_split_goal_2 :
  real_shadow_return_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  apply LP_implies_nil.
Qed.

Lemma proof_of_real_shadow_return_wit_7_split_goal_spatial :
  real_shadow_return_wit_7_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst BP0_upper_2 BP0_remain_2.
  repeat sep_apply inequlist_0_implies_nil.
  Intros.
  cancel.
Qed.

Lemma proof_of_real_shadow_return_wit_7 : real_shadow_return_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_real_shadow_return_wit_7_split_goal_spatial.
  - Goal_apply proof_of_real_shadow_return_wit_7_split_goal_1.
  - Goal_apply proof_of_real_shadow_return_wit_7_split_goal_2.
Qed.

Lemma proof_of_real_shadow_return_wit_6_split_goal_1 :
  real_shadow_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  apply InequList_Zeros_nil.
Qed.

Lemma proof_of_real_shadow_return_wit_6_split_goal_2 :
  real_shadow_return_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  apply LP_implies_nil.
Qed.

Lemma proof_of_real_shadow_return_wit_6_split_goal_spatial :
  real_shadow_return_wit_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst BP0_lower_2 BP0_remain_2.
  repeat sep_apply inequlist_0_implies_nil.
  Intros.
  cancel.
Qed.

Lemma proof_of_real_shadow_return_wit_6 : real_shadow_return_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_real_shadow_return_wit_6_split_goal_spatial.
  - Goal_apply proof_of_real_shadow_return_wit_6_split_goal_1.
  - Goal_apply proof_of_real_shadow_return_wit_6_split_goal_2.
Qed.


Lemma proof_of_lia_deduction_entail_wit_1_split_goal_1 :
  lia_deduction_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  hnf. intros.
  inversion H.
Qed.

Lemma proof_of_lia_deduction_entail_wit_1_split_goal_2 :
  lia_deduction_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_lia_deduction_entail_wit_1 : lia_deduction_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_lia_deduction_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_lia_deduction_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_lia_deduction_entail_wit_2 : lia_deduction_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (l21 ++ (x :: nil)) l0.
  split_pure_spatial.
  - sep_apply InequList_seg_append ; try (unfold NULL; lia).
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + rewrite <- app_assoc. simpl.
      subst. auto.
    + hnf. intros c Hin.
      apply in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      * apply PreH6 ; auto.
      * destruct Hin as [Heq | Hin]; try lia.
        subst. lia.
        inversion Hin.
Qed.

Lemma proof_of_lia_deduction_return_wit_2_split_goal_1 :
  lia_deduction_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply LP_Implies_UNSAT ; eauto.
  unfold UNSAT, satisfy_LP, satisfy_constraint, assignment.
  intros s Sat.
  assert (Hin : In x l2).
  {
    subst l2.
    apply in_app_iff.
    right. subst l22.
    left. auto.
  }
  specialize (Sat _ Hin).
  rewrite sum_prod_zeros in Sat.
  - unfold coef_Znth, Constraint_list in PreH2.
    rewrite Znth0_cons in PreH2.
    lia.
  - intros i Hi.
    apply (PreH13 x Hin i).
    lia.
Qed.

Lemma proof_of_lia_deduction_return_wit_2 : lia_deduction_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_lia_deduction_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_lia_deduction_return_wit_1 : lia_deduction_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists p2 l2 BP0.
  split_pure_spatial.
  - sep_apply InequList_seg_append_list; try (unfold NULL; lia).
    subst l2 l22.
    cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_lia_deduction_which_implies_wit_1 : lia_deduction_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (InequList_length l20 (n + 1) x p).
  Intros_p Hlen.
  split_pure_spatial.
  - sep_apply InequList_seg_app.
    cancel.
  - dump_pre_spatial.
    exact Hlen.
Qed.
