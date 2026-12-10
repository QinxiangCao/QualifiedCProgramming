From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P021_602A_two_bases_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P021_602A_two_bases_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P021_602A_two_bases_lib.
Local Open Scope sac.

Lemma proof_of_numeral_value_safety_wit_5_split_goal_1 : numeral_value_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdigit : 0 <= Znth i digits 0 < b).
  { apply PreH7. lia. }
  assert (Hnext : v * b + Znth i digits 0 <= 40 ^ (i + 1) - 1).
  { apply pow40_successor_bound__numeral_arithmetic; lia. }
  assert (Hlimit : 40 ^ (i + 1) - 1 <= 9223372036854775807).
  { apply pow40_int64_bound__numeral_arithmetic. lia. }
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_numeral_value_safety_wit_5_split_goal_2 : numeral_value_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdigit : 0 <= Znth i digits 0 < b).
  { apply PreH7. lia. }
  dump_pre_spatial.
  nia.
Qed.

Lemma proof_of_numeral_value_safety_wit_5 : numeral_value_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_numeral_value_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_numeral_value_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_numeral_value_safety_wit_6_split_goal_1 : numeral_value_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnext : v * b + 0 <= 40 ^ (i + 1) - 1).
  { apply pow40_successor_bound__numeral_arithmetic; lia. }
  assert (Hlimit : 40 ^ (i + 1) - 1 <= 9223372036854775807).
  { apply pow40_int64_bound__numeral_arithmetic. lia. }
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_numeral_value_safety_wit_6_split_goal_2 : numeral_value_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_numeral_value_safety_wit_6 : numeral_value_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_numeral_value_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_numeral_value_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_numeral_value_entail_wit_1_split_goal_1 : numeral_value_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_numeral_value_entail_wit_1_split_goal_2 : numeral_value_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.





Lemma proof_of_numeral_value_entail_wit_1 : numeral_value_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_numeral_value_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_numeral_value_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_numeral_value_entail_wit_2_split_goal_1 : numeral_value_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdigit : 0 <= Znth i digits 0 < b).
  { apply PreH7. lia. }
  apply pow40_successor_bound__numeral_arithmetic; lia.
Qed.

Lemma proof_of_numeral_value_entail_wit_2_split_goal_2 : numeral_value_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite numeral_sublist_succ__numeral_arithmetic by lia.
  rewrite <- PreH10.
  reflexivity.
Qed.

Lemma proof_of_numeral_value_entail_wit_2 : numeral_value_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_numeral_value_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_numeral_value_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_numeral_value_return_wit_1_split_goal_1 : numeral_value_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  rewrite PreH6 in PreH10.
  rewrite numeral_sublist_full__numeral_endpoints in PreH10.
  exact PreH10.
Qed.

Lemma proof_of_numeral_value_return_wit_1 : numeral_value_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_numeral_value_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Spec.
  left.
  split; [reflexivity |].
  rewrite <- PreH3, <- PreH2.
  exact PreH1.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_return_wit_2_split_goal_1 : solver_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Spec.
  right; left.
  split; [reflexivity |].
  rewrite <- PreH4, <- PreH3.
  exact PreH1.
Qed.

Lemma proof_of_solver_return_wit_2 : solver_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_solver_return_wit_3_split_goal_1 : solver_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Spec.
  right; right.
  split; [reflexivity |].
  rewrite <- PreH4, <- PreH3.
  lia.
Qed.

Lemma proof_of_solver_return_wit_3 : solver_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_3_split_goal_1.
Qed.
