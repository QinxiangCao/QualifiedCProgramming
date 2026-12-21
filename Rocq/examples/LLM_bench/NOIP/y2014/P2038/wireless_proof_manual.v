From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2038 Require Import wireless_goal.
From SimpleC.EE.LLM_bench.NOIP.y2014.P2038 Require Import wireless_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P2038.wireless_lib.
Local Open Scope sac.

Lemma proof_of_wireless_score_safety_wit_7_split_goal_1 : wireless_score_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH13 i ltac:(lia)) as Hweight.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_wireless_score_safety_wit_7_split_goal_2 : wireless_score_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH13 i ltac:(lia)) as Hweight.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_wireless_score_safety_wit_7 : wireless_score_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_score_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_wireless_score_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_wireless_score_entail_wit_1_split_goal_1 : wireless_score_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite wireless_coverage_zero__score_setup; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_1_split_goal_2 : wireless_score_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite wireless_coverage_zero__score_setup; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_1_split_goal_3 : wireless_score_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite wireless_coverage_zero__score_setup; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_1_split_goal_4 : wireless_score_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite wireless_coverage_zero__score_setup; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_1_split_goal_5 : wireless_score_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite wireless_coverage_zero__score_setup; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_1 : wireless_score_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_score_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_wireless_score_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_wireless_score_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_wireless_score_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_wireless_score_entail_wit_1_split_goal_5.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_1_split_goal_1 : wireless_score_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_1_split_goal_2 : wireless_score_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_1_split_goal_3 : wireless_score_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_1_split_goal_4 : wireless_score_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_1_split_goal_5 : wireless_score_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_1 : wireless_score_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_score_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_wireless_score_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_wireless_score_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_wireless_score_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_wireless_score_entail_wit_2_1_split_goal_5.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_2_split_goal_1 : wireless_score_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_2_split_goal_2 : wireless_score_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_2_split_goal_3 : wireless_score_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_2_split_goal_4 : wireless_score_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_2_split_goal_5 : wireless_score_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_2 : wireless_score_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_score_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_wireless_score_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_wireless_score_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_wireless_score_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_wireless_score_entail_wit_2_2_split_goal_5.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_3_split_goal_1 : wireless_score_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH13 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_3_split_goal_2 : wireless_score_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH13 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_3_split_goal_3 : wireless_score_entail_wit_2_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH13 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_3_split_goal_4 : wireless_score_entail_wit_2_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH13 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_3_split_goal_5 : wireless_score_entail_wit_2_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH13 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_3 : wireless_score_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_score_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_wireless_score_entail_wit_2_3_split_goal_2.
  - Goal_apply proof_of_wireless_score_entail_wit_2_3_split_goal_3.
  - Goal_apply proof_of_wireless_score_entail_wit_2_3_split_goal_4.
  - Goal_apply proof_of_wireless_score_entail_wit_2_3_split_goal_5.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_4_split_goal_1 : wireless_score_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_4_split_goal_2 : wireless_score_entail_wit_2_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_4_split_goal_3 : wireless_score_entail_wit_2_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_4_split_goal_4 : wireless_score_entail_wit_2_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_4_split_goal_5 : wireless_score_entail_wit_2_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH14 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_4 : wireless_score_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_score_entail_wit_2_4_split_goal_1.
  - Goal_apply proof_of_wireless_score_entail_wit_2_4_split_goal_2.
  - Goal_apply proof_of_wireless_score_entail_wit_2_4_split_goal_3.
  - Goal_apply proof_of_wireless_score_entail_wit_2_4_split_goal_4.
  - Goal_apply proof_of_wireless_score_entail_wit_2_4_split_goal_5.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_5_split_goal_1 : wireless_score_entail_wit_2_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_5_split_goal_2 : wireless_score_entail_wit_2_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_5_split_goal_3 : wireless_score_entail_wit_2_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_5_split_goal_4 : wireless_score_entail_wit_2_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_5_split_goal_5 : wireless_score_entail_wit_2_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH16 i ltac:(lia)) as Hweight.
  rewrite wireless_coverage_succ__coverage_step by lia.
  repeat match goal with
  | |- context [Z.leb ?a ?b] =>
      let H := fresh "Hcmp" in destruct (Z.leb a b) eqn:H;
      [apply Z.leb_le in H | apply Z.leb_gt in H]
  end; simpl; lia.
Qed.

Lemma proof_of_wireless_score_entail_wit_2_5 : wireless_score_entail_wit_2_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_score_entail_wit_2_5_split_goal_1.
  - Goal_apply proof_of_wireless_score_entail_wit_2_5_split_goal_2.
  - Goal_apply proof_of_wireless_score_entail_wit_2_5_split_goal_3.
  - Goal_apply proof_of_wireless_score_entail_wit_2_5_split_goal_4.
  - Goal_apply proof_of_wireless_score_entail_wit_2_5_split_goal_5.
Qed.

Lemma proof_of_wireless_score_return_wit_1_split_goal_1 : wireless_score_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia. subst i. exact PreH18.
Qed.

Lemma proof_of_wireless_score_return_wit_1 : wireless_score_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_score_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_wireless_entail_wit_1_split_goal_1 : wireless_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  apply wireless_prefix_empty__scan_control.
Qed.

Lemma proof_of_wireless_entail_wit_1 : wireless_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_wireless_entail_wit_3_1_split_goal_1 : wireless_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval. rewrite <- PreH3 in *.
  eapply wireless_prefix_greater__prefix_step; eauto; lia.
Qed.

Lemma proof_of_wireless_entail_wit_3_1 : wireless_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_entail_wit_3_1_split_goal_1.
Qed.

Lemma proof_of_wireless_entail_wit_3_2_split_goal_1 : wireless_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply wireless_prefix_equal__prefix_step; eauto; try lia.
  rewrite PreH3. lia.
Qed.

Lemma proof_of_wireless_entail_wit_3_2 : wireless_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_wireless_entail_wit_3_3_split_goal_1 : wireless_entail_wit_3_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply wireless_prefix_less__prefix_step; eauto; try lia.
  rewrite PreH3. lia.
Qed.

Lemma proof_of_wireless_entail_wit_3_3 : wireless_entail_wit_3_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_entail_wit_3_3_split_goal_1.
Qed.

Lemma proof_of_wireless_entail_wit_4_split_goal_1 : wireless_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (y = 129) by lia. subst y. eapply wireless_prefix_row__scan_control; eauto; lia.
Qed.

Lemma proof_of_wireless_entail_wit_4 : wireless_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_wireless_return_wit_1_split_goal_1 : wireless_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (x = 129) by lia. subst x.
  eapply wireless_prefix_complete__final_result; eauto.
Qed.

Lemma proof_of_wireless_return_wit_1 : wireless_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_wireless_return_wit_1_split_goal_1.
Qed.
