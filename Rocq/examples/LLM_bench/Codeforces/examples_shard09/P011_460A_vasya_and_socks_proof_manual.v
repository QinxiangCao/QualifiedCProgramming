From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P011_460A_vasya_and_socks_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P011_460A_vasya_and_socks_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P011_460A_vasya_and_socks_lib.
Local Open Scope sac.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_0_l by lia.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_2_1_split_goal_1 : solver_entail_wit_2_1_split_goal_1.
Proof.
  unfold solver_entail_wit_2_1_split_goal_1. intros.
  destruct (Z_le_gt_dec d days) as [Hle|Hgt].
  - apply PreH12; lia.
  - assert (d - 1 = days) as Heq by lia. rewrite Heq. lia.
Qed.

Lemma proof_of_solver_entail_wit_2_1_split_goal_2 : solver_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Z.quot_div_nonneg days m ltac:(lia) ltac:(lia)).
  rewrite (Z.quot_div_nonneg (days + 1) m ltac:(lia) ltac:(lia)).
  rewrite (Z.rem_mod_nonneg (days + 1) m ltac:(lia) ltac:(lia)) in PreH1.
  pose proof (Z.mod_pos_bound days m ltac:(lia)) as Hmod_days.
  pose proof (Z.div_mod (days + 1) m ltac:(lia)) as Hdiv_next.
  assert (Hquot : (days + 1) / m - 1 = days / m).
  { apply Z.div_unique_pos with (r := m - 1).
    - lia.
    - nia. }
  nia.
Qed.

Lemma proof_of_solver_entail_wit_2_1_split_goal_3 : solver_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Z.quot_div_nonneg days m ltac:(lia) ltac:(lia)) in PreH11.
  pose proof (Z.mod_pos_bound days m ltac:(lia)) as Hmod_days.
  pose proof (Z.div_mod days m ltac:(lia)) as Hdiv_days.
  pose proof (Z.div_pos days m ltac:(lia) ltac:(lia)) as Hdiv_nonneg.
  nia.
Qed.

Lemma proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_2_1_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_1 : solver_entail_wit_2_2_split_goal_1.
Proof.
  unfold solver_entail_wit_2_2_split_goal_1. intros.
  destruct (Z_le_gt_dec d days) as [Hle|Hgt].
  - apply PreH12; lia.
  - assert (d - 1 = days) as Heq by lia. rewrite Heq. lia.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_2 : solver_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Z.quot_div_nonneg days m ltac:(lia) ltac:(lia)).
  rewrite (Z.quot_div_nonneg (days + 1) m ltac:(lia) ltac:(lia)).
  rewrite (Z.rem_mod_nonneg (days + 1) m ltac:(lia) ltac:(lia)) in PreH1.
  pose proof (Z.mod_pos_bound days m ltac:(lia)) as Hmod_days.
  pose proof (Z.div_mod days m ltac:(lia)) as Hdiv_days.
  destruct (Z.eq_dec (days mod m + 1) m) as [Hwrap | Hnowrap].
  - assert (Hzero : (days + 1) mod m = 0).
    { symmetry. apply Z.mod_unique_pos with (q := days / m + 1).
      + lia.
      + nia. }
    contradiction.
  - assert (Hbound : 0 <= days mod m + 1 < m) by lia.
    assert (Hquot : days / m = (days + 1) / m).
    { apply Z.div_unique_pos with (r := days mod m + 1).
      + exact Hbound.
      + nia. }
    nia.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_3 : solver_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Z.quot_div_nonneg days m ltac:(lia) ltac:(lia)) in PreH11.
  pose proof (Z.mod_pos_bound days m ltac:(lia)) as Hmod_days.
  pose proof (Z.div_mod days m ltac:(lia)) as Hdiv_days.
  pose proof (Z.div_pos days m ltac:(lia) ltac:(lia)) as Hdiv_nonneg.
  nia.
Qed.

Lemma proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_2_2_split_goal_3.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hn : n_2 = 0) by lia.
  assert (Hquot : days ÷ m = days / m).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hdiv : 0 <= days / m).
  { apply Z_div_nonneg_nonneg; lia. }
  assert (Hdays : 1 <= days) by lia.
  unfold Spec.
  split.
  - lia.
  - split.
    + intros d Hd.
      rewrite <- Z.quot_div_nonneg by lia.
      apply PreH11.
      exact Hd.
    + rewrite Hquot in PreH10.
      lia.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_1_split_goal_1.
Qed.
