From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P063_1977C_nikita_and_lcm_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P063_1977C_nikita_and_lcm_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.
Local Open Scope sac.

Lemma proof_of_solver_entail_wit_12_1_split_goal_1 : solver_entail_wit_12_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  repeat match goal with
  | H : Z.rem ?x ?y = 0 |- _ =>
      rewrite Z.rem_mod_nonneg in H by lia
  end.
  repeat match goal with
  | H : context [Z.quot ?x ?y] |- _ =>
      rewrite Z.quot_div_nonneg in H by lia
  end.
  try subst original.
  try subst mx_2.
  assert (Hperm : Permutation input_values sorted).
  { eapply copy_max_full_permutation__candidate_update; eauto. }
  assert (Hcandidate : DivisorCandidateCount input_values d count).
  { eapply (completed_scan_candidate__candidate_update
      input_values sorted d i_2 present count l).
    - exact Hperm.
    - lia.
    - exact PreH3.
    - exact PreH2.
    - exact PreH39. }
  apply (divisor_best_add_score__candidate_update
    input_values mx_5 q_3 z_2 d ans_3 count).
  - lia.
  - exact PreH17.
  - exact PreH16.
  - exact PreH20.
  - exact PreH38.
  - exact Hcandidate.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(first [assumption |
    (solve [try match goal with H : @eq (list Z) _ _ |- _ => rewrite H end; eapply (proof_of_solver_entail_wit_12_1_split_goal_1 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans a_4 mx_4 all_3 q_2 z ans_2 a_5 mx_5 all_4 q_3 z_2 d ans_3 i_2 present count l); first [eassumption | reflexivity | lia]]) | lia]).
Qed.

Lemma proof_of_solver_entail_wit_12_2_split_goal_1 : solver_entail_wit_12_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  repeat match goal with
  | H : Z.rem ?x ?y = 0 |- _ =>
      rewrite Z.rem_mod_nonneg in H by lia
  end.
  repeat match goal with
  | H : context [Z.quot ?x ?y] |- _ =>
      rewrite Z.quot_div_nonneg in H by lia
  end.
  try subst original.
  try subst mx_2.
  assert (Hperm : Permutation input_values sorted).
  { eapply copy_max_full_permutation__candidate_update; eauto. }
  assert (Hineligible : forall score,
    ~ DivisorCandidateCount input_values d score).
  { eapply (completed_scan_l_ineligible__candidate_update
      input_values sorted d i_2 present count l).
    - exact Hperm.
    - lia.
    - exact PreH2.
    - exact PreH1.
    - exact PreH38. }
  eapply (divisor_best_skip_score__candidate_update
    input_values mx_5 q_3 z_2 d ans_3).
  - lia.
  - exact PreH16.
  - exact PreH15.
  - exact PreH19.
  - exact PreH37.
  - intros score Hscore. exfalso. eapply Hineligible. exact Hscore.
Qed.

Lemma proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(first [assumption |
    (solve [try match goal with H : @eq (list Z) _ _ |- _ => rewrite H end; eapply (proof_of_solver_entail_wit_12_2_split_goal_1 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans a_4 mx_4 all_3 q_2 z ans_2 a_5 mx_5 all_4 q_3 z_2 d ans_3 i_2 present count l); first [eassumption | reflexivity | lia]]) | lia]).
Qed.

Lemma proof_of_solver_entail_wit_12_3_split_goal_1 : solver_entail_wit_12_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  repeat match goal with
  | H : Z.rem ?x ?y = 0 |- _ =>
      rewrite Z.rem_mod_nonneg in H by lia
  end.
  repeat match goal with
  | H : context [Z.quot ?x ?y] |- _ =>
      rewrite Z.quot_div_nonneg in H by lia
  end.
  try subst original.
  try subst mx_2.
  assert (Hperm : Permutation input_values sorted).
  { eapply copy_max_full_permutation__candidate_update; eauto. }
  assert (Hineligible : forall score,
    ~ DivisorCandidateCount input_values d score).
  { eapply (completed_scan_present_ineligible__candidate_update
      input_values sorted d i_2 present count l).
    - exact Hperm.
    - lia.
    - exact PreH1.
    - exact PreH37. }
  eapply (divisor_best_skip_score__candidate_update
    input_values mx_5 q_3 z_2 d ans_3).
  - lia.
  - exact PreH15.
  - exact PreH14.
  - exact PreH18.
  - exact PreH36.
  - intros score Hscore. exfalso. eapply Hineligible. exact Hscore.
Qed.

Lemma proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3.
Proof.
  LLM_pre_process ltac:(first [assumption |
    (solve [try match goal with H : @eq (list Z) _ _ |- _ => rewrite H end; eapply (proof_of_solver_entail_wit_12_3_split_goal_1 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans a_4 mx_4 all_3 q_2 z ans_2 a_5 mx_5 all_4 q_3 z_2 d ans_3 i_2 present count l); first [eassumption | reflexivity | lia]]) | lia]).
Qed.
