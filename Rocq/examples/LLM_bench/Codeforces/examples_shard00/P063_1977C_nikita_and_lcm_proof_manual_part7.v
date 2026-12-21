From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P063_1977C_nikita_and_lcm_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P063_1977C_nikita_and_lcm_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib.
Local Open Scope sac.

Lemma proof_of_solver_entail_wit_12_4_split_goal_1 : solver_entail_wit_12_4_split_goal_1.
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
  eapply (divisor_best_skip_score__candidate_update
    input_values mx_5 q_3 z_2 d ans_3).
  - lia.
  - exact PreH17.
  - exact PreH16.
  - exact PreH20.
  - exact PreH38.
  - intros score Hscore.
  assert (score = count).
  { eapply divisor_candidate_count_unique__candidate_update; eauto. }
  lia.
Qed.

Lemma proof_of_solver_entail_wit_12_4 : solver_entail_wit_12_4.
Proof.
  LLM_pre_process ltac:(first [assumption |
    (solve [try match goal with H : @eq (list Z) _ _ |- _ => rewrite H end; eapply (proof_of_solver_entail_wit_12_4_split_goal_1 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans a_4 mx_4 all_3 q_2 z ans_2 a_5 mx_5 all_4 q_3 z_2 d ans_3 i_2 present count l); first [eassumption | reflexivity | lia]]) | lia]).
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_1 : solver_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcopied : copied = original).
  {
    unfold CopyMaxState in PreH18.
    destruct PreH18 as [Hcopied _].
    rewrite (sublist_self original n PreH3) in Hcopied.
    exact Hcopied.
  }
  assert (Hfull : LeastCommonOfChosen original
    (fun idx : Z => 0 <= idx < Zlength original) mx_3).
  {
    unfold LcmPrefixState in PreH19.
    destruct PreH19 as [exact [Hlcm Hacc]].
    rewrite PreH10 in Hacc.
    destruct ((exact <=? mx_3)%Z) eqn:Hexact.
    - apply Z.leb_le in Hexact.
      assert (exact = mx_3) by lia.
      subst exact. rewrite Hcopied, PreH3 in Hlcm. exact Hlcm.
    - lia.
  }
  subst original.
  apply divisor_best_complete_implies_spec__final_result
    with (mx := mx_3) (q := q); assumption.
Qed.

Lemma proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Proof.
  LLM_pre_process ltac:(first [assumption | congruence |
    (solve [try match goal with H : @eq (list Z) _ _ |- _ => rewrite H end; eapply (proof_of_solver_entail_wit_13_split_goal_1 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans); first [eassumption | reflexivity | lia]]) | lia]).
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_1 : solver_entail_wit_14_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst original. subst mx_2.
  apply (divisor_best_advance_dividing__outer_transition
           input_values mx_4 q_2 z ans_2).
  - exact PreH11.
  - exact PreH13.
  - exact PreH14.
  - apply Z.ge_le. exact PreH1.
  - exact PreH24.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_2 : solver_entail_wit_14_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Proof.
  LLM_pre_process ltac:(first [assumption |
    (solve [try match goal with H : @eq (list Z) _ _ |- _ => rewrite H end; eapply (proof_of_solver_entail_wit_14_1_split_goal_1 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans a_4 mx_4 all_3 q_2 z ans_2); first [eassumption | reflexivity | lia]]) |
    (solve [try match goal with H : @eq (list Z) _ _ |- _ => rewrite H end; eapply (proof_of_solver_entail_wit_14_1_split_goal_2 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans a_4 mx_4 all_3 q_2 z ans_2); first [eassumption | reflexivity | lia]]) | lia]).
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_1 : solver_entail_wit_14_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst original. subst mx_2.
  apply (divisor_best_advance_nondividing__outer_transition
           input_values mx_3 q ans).
  - exact PreH12.
  - exact PreH1.
  - exact PreH22.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_2 : solver_entail_wit_14_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Proof.
  LLM_pre_process ltac:(first [assumption |
    (solve [try match goal with H : @eq (list Z) _ _ |- _ => rewrite H end; eapply (proof_of_solver_entail_wit_14_2_split_goal_1 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans); first [eassumption | reflexivity | lia]]) |
    (solve [try match goal with H : @eq (list Z) _ _ |- _ => rewrite H end; eapply (proof_of_solver_entail_wit_14_2_split_goal_2 input_values n original copied finished_i sorted retval a mx a_2 mx_2 i all a_3 mx_3 all_2 q ans); first [eassumption | reflexivity | lia]]) | lia]).
Qed.

Lemma proof_of_solver_partial_solve_wit_6_pure_split_goal_1 : solver_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CopyMaxState in PreH17.
  destruct PreH17 as [Hcopied _].
  dump_pre_spatial.
  rewrite Hcopied.
  rewrite Zlength_sublist0 by lia.
  reflexivity.
Qed.

Lemma proof_of_solver_partial_solve_wit_6_pure : solver_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_partial_solve_wit_6_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_8_pure_split_goal_1 : solver_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (copy_max_full_upper__lcm_prefix
       original copied n mx_2 i ltac:(lia) PreH23) as Hupper.
  dump_pre_spatial.
  exact Hupper.
Qed.

Lemma proof_of_solver_partial_solve_wit_8_pure : solver_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_partial_solve_wit_8_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_18_pure_split_goal_1 : solver_partial_solve_wit_18_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  specialize (PreH55 i_2 ltac:(lia)).
  destruct PreH55 as [Hvalue_pos _].
  pose proof (positive_divisor_le__divisor_scan
    (Znth i_2 sorted 0) d Hvalue_pos PreH42 PreH23) as [_ Hle].
  dump_pre_spatial.
  exact Hle.
Qed.

Lemma proof_of_solver_partial_solve_wit_18_pure : solver_partial_solve_wit_18_pure.
Proof.
  LLM_pre_process ltac:(assumption).
  specialize (PreH33 i_2 ltac:(lia)).
  destruct PreH33 as [Hvalue_pos _].
  pose proof (positive_divisor_le__divisor_scan
    (Znth i_2 sorted 0) d Hvalue_pos PreH20 PreH1) as [_ Hle].
  dump_pre_spatial.
  exact Hle.
Qed.
