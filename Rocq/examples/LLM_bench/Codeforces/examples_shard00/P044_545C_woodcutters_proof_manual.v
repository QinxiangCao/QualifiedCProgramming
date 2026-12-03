From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P044_545C_woodcutters_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P044_545C_woodcutters_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib.
Local Open Scope sac.

Lemma proof_of_solver_safety_wit_7_split_goal_1 : solver_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH7 i ltac:(lia)) as [[Hxlo Hxhi] [Hhlo Hhhi]].
  pose proof (PreH9 i ltac:(lia)) as [Hx Hh].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_7_split_goal_2 : solver_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH7 i ltac:(lia)) as [[Hxlo Hxhi] [Hhlo Hhhi]].
  pose proof (PreH9 i ltac:(lia)) as [Hx Hh].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_10_split_goal_1 : solver_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH8 i ltac:(lia)) as [[Hxlo Hxhi] [Hhlo Hhhi]].
  pose proof (PreH10 i ltac:(lia)) as [Hx Hh].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_10_split_goal_2 : solver_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH8 i ltac:(lia)) as [[Hxlo Hxhi] [Hhlo Hhhi]].
  pose proof (PreH10 i ltac:(lia)) as [Hx Hh].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_13_split_goal_1 : solver_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH9 i ltac:(lia)) as [[Hxlo Hxhi] [Hhlo Hhhi]].
  pose proof (PreH11 i ltac:(lia)) as [Hx Hh].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_13_split_goal_2 : solver_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH9 i ltac:(lia)) as [[Hxlo Hxhi] [Hhlo Hhhi]].
  pose proof (PreH11 i ltac:(lia)) as [Hx Hh].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_13_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_13_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hd : Znth 0 trees inhabitant = Znth 0 trees (0, 0)).
  { unfold Znth. apply nth_indep.
    rewrite Zlength_correct in PreH2. simpl. lia. }
  pose proof (PreH9 0 ltac:(lia)) as [Hx Hh].
  rewrite Hd in Hx.
  rewrite <- Hx.
  apply PrefixFellingState_init__prefix_transitions; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH4; lia.
Qed.





Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_2_1_split_goal_1 : solver_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hd : forall j, 0 <= j < n ->
    Znth j trees inhabitant = Znth j trees (0, 0)).
  { intros j Hj. unfold Znth. apply nth_indep.
    assert (Hbound : 0 <= j < Zlength trees) by lia.
    rewrite Zlength_correct in Hbound. lia. }
  pose proof (PreH10 i ltac:(lia)) as [Hx Hh].
  rewrite Hd in Hx, Hh by lia.
  rewrite <- Hx.
  eapply PrefixFellingState_step_left__prefix_transitions; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_2_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_1 : solver_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hd : forall j, 0 <= j < n ->
    Znth j trees inhabitant = Znth j trees (0, 0)).
  { intros j Hj. unfold Znth. apply nth_indep.
    assert (Hbound : 0 <= j < Zlength trees) by lia.
    rewrite Zlength_correct in Hbound. lia. }
  pose proof (PreH11 i ltac:(lia)) as [Hx Hh].
  rewrite Hd in Hx, Hh by lia.
  pose proof (PreH11 (i + 1) ltac:(lia)) as [Hnext Hnext_h].
  rewrite Hd in Hnext by lia.
  rewrite <- Hx, <- Hh.
  eapply PrefixFellingState_step_right__prefix_transitions; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_2_3_split_goal_1 : solver_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hd : forall j, 0 <= j < n ->
    Znth j trees inhabitant = Znth j trees (0, 0)).
  { intros j Hj. unfold Znth. apply nth_indep.
    assert (Hbound : 0 <= j < Zlength trees) by lia.
    rewrite Zlength_correct in Hbound. lia. }
  pose proof (PreH11 i ltac:(lia)) as [Hx Hh].
  rewrite Hd in Hx, Hh by lia.
  pose proof (PreH11 (i + 1) ltac:(lia)) as [Hnext Hnext_h].
  rewrite Hd in Hnext by lia.
  rewrite <- Hx.
  eapply PrefixFellingState_step_stand__prefix_transitions; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_2_3_split_goal_1.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (PrefixFellingState_complete__final_general trees i occupied answer);
    [assumption | lia | assumption].
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_return_wit_2_split_goal_1 : solver_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n.
  apply Spec_small_trees__final_small; assumption.
Qed.

Lemma proof_of_solver_return_wit_2 : solver_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_2_split_goal_1.
Qed.

