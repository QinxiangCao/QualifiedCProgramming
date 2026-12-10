From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.LLM_bench.NOIP.y2015.P2678 Require Import P2678_goal.
From SimpleC.EE.LLM_bench.NOIP.y2015.P2678 Require Import P2678_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2015.P2678.P2678_lib.
Local Open Scope sac.

Lemma proof_of_feasible_safety_wit_6_split_goal_1 : feasible_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (nth_coordinate_bounds__arithmetic_and_exit rocks i PreH11 PreH12) as Hcoord.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_feasible_safety_wit_6_split_goal_2 : feasible_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (nth_coordinate_bounds__arithmetic_and_exit rocks i PreH11 PreH12) as Hcoord.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_feasible_safety_wit_6 : feasible_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_feasible_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_feasible_safety_wit_6_split_goal_2.
Qed. 

Lemma proof_of_feasible_entail_wit_1_split_goal_1 : feasible_entail_wit_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 apply chain_initial__greedy_transition. exact PreH8.
Qed.

Lemma proof_of_feasible_entail_wit_1 : feasible_entail_wit_1.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_feasible_entail_wit_1_split_goal_1.
Qed. 

Lemma proof_of_feasible_entail_wit_2_1_split_goal_1 : feasible_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_feasible_entail_wit_2_1 : feasible_entail_wit_2_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply_p (IntArray.full_Zlength a (n+2) rocks).
 Intros_p Hlength.
 assert (Hstep:EarliestLongestChain rocks distance (i+1) last (removed+1)).
 { eapply chain_reject_step__greedy_transition; eauto; lia. }
 split_pure_spatial.
 - cancel.
 - split_pures; dump_pre_spatial; first [assumption | lia].
Qed. 

Lemma proof_of_feasible_entail_wit_2_2_split_goal_1 : feasible_entail_wit_2_2_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 eapply chain_keep_step__greedy_transition; eauto; lia.
Qed.

Lemma proof_of_feasible_entail_wit_2_2_split_goal_2 : feasible_entail_wit_2_2_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 apply rock_upper__greedy_transition. exact PreH13.
Qed.

Lemma proof_of_feasible_entail_wit_2_2 : feasible_entail_wit_2_2.
Proof.
 aggressive_pre_process.
 - Goal_apply proof_of_feasible_entail_wit_2_2_split_goal_1.
 - Goal_apply proof_of_feasible_entail_wit_2_2_split_goal_2.
Qed. 

Lemma proof_of_feasible_return_wit_1_split_goal_1 : feasible_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_feasible_return_wit_1 : feasible_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength a (n + 2) rocks).
  Intros_p Hlen.
  assert (Hi : i = n + 2) by lia. subst i.
  pose proof (greedy_bank_equivalence__greedy_result rocks n budget distance last removed
    Hlen PreH3 ltac:(lia) PreH11 PreH10 ltac:(lia) PreH20 ltac:(lia)) as Hiff.
  apply _derivable1_andp_intros.
  - dump_pre_spatial. reflexivity.
  - apply _derivable1_andp_intros.
    + dump_pre_spatial. intro HC. apply Hiff in HC. lia.
    + cancel.
Qed. 

Lemma proof_of_feasible_return_wit_2_split_goal_1 : feasible_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_feasible_return_wit_2 : feasible_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength a (n + 2) rocks).
  Intros_p Hlen.
  assert (Hi : i = n + 2) by lia. subst i.
  pose proof (greedy_bank_equivalence__greedy_result rocks n budget distance last removed
    Hlen PreH3 ltac:(lia) PreH11 PreH10 ltac:(lia) PreH20 ltac:(lia)) as Hiff.
  apply _derivable1_andp_intros.
  - dump_pre_spatial. lia.
  - apply _derivable1_andp_intros.
    + dump_pre_spatial. apply Hiff. lia.
    + cancel.
Qed. 

Lemma proof_of_P2678_safety_wit_2_split_goal_1 : P2678_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (midpoint_bounds__arithmetic_and_exit lo hi ltac:(lia) ltac:(lia)) as Hmid.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_P2678_safety_wit_2_split_goal_2 : P2678_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (midpoint_bounds__arithmetic_and_exit lo hi ltac:(lia) ltac:(lia)) as Hmid.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_P2678_safety_wit_2 : P2678_safety_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2678_safety_wit_2_split_goal_1.
  - Goal_apply proof_of_P2678_safety_wit_2_split_goal_2.
Qed. 

Lemma proof_of_P2678_safety_wit_10_split_goal_1 : P2678_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (midpoint_bounds__arithmetic_and_exit lo hi ltac:(lia) ltac:(lia)) as Hmid.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_P2678_safety_wit_10_split_goal_2 : P2678_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (midpoint_bounds__arithmetic_and_exit lo hi ltac:(lia) ltac:(lia)) as Hmid.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_P2678_safety_wit_10 : P2678_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2678_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_P2678_safety_wit_10_split_goal_2.
Qed. 

Lemma proof_of_P2678_entail_wit_1 : P2678_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (IntArray.full_Zlength a (n+2) rocks).
  Intros_p Hlen.
  destruct (jump_optimum_exists__binary_optimum rocks n budget length
    Hlen PreH1 ltac:(lia) PreH5 PreH7 PreH8 PreH9)
    as [answer [Hbounds Hopt]].
  Exists answer.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed. 

Lemma proof_of_P2678_entail_wit_4_1 : P2678_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Z.quot_div_nonneg in * by lia.
  assert (Hhalf : 0 <= (hi-lo+1)/2) by (apply Z.div_pos; lia).
  pose proof PreH19 as Hopt.
  unfold JumpOptimum, max_value_of_subset, max_object_of_subset in PreH19.
  destruct PreH19 as [best [[Hmember Hmax] Ebest]].
  simpl in Ebest. subst best.
  assert (Hmid : lo+(hi-lo+1)/2 <= answer).
  { apply Hmax. split; [lia|exact PreH2]. }
  Exists answer.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed. 

Lemma proof_of_P2678_entail_wit_4_2 : P2678_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  rewrite Z.quot_div_nonneg in * by lia.
  pose proof PreH19 as Hopt.
  unfold JumpOptimum, max_value_of_subset, max_object_of_subset in PreH19.
  destruct PreH19 as [best [[[Hnonneg Hfeas] Hmax] Ebest]].
  simpl in Ebest. subst best.
  assert (Ha : answer < lo+(hi-lo+1)/2).
  { destruct (Z_lt_ge_dec answer (lo+(hi-lo+1)/2)); [assumption|].
    exfalso. apply PreH2.
    eapply jump_distance_downward__binary_optimum; [exact Hfeas|lia]. }
  assert (Hhalf : (hi-lo+1)/2 <= hi-lo) by (apply Z.div_le_upper_bound; lia).
  Exists answer.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed. 

Lemma proof_of_P2678_return_wit_1_split_goal_1 : P2678_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (lo = answer) by lia. subst lo. assumption.
Qed.

Lemma proof_of_P2678_return_wit_1 : P2678_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2678_return_wit_1_split_goal_1.
Qed. 

Lemma proof_of_P2678_partial_solve_wit_1_pure_split_goal_1 : P2678_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (midpoint_bounds__arithmetic_and_exit lo hi ltac:(lia) ltac:(lia)) as Hmid.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_P2678_partial_solve_wit_1_pure_split_goal_2 : P2678_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (midpoint_bounds__arithmetic_and_exit lo hi ltac:(lia) ltac:(lia)) as Hmid.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_P2678_partial_solve_wit_1_pure_split_goal_3 : P2678_partial_solve_wit_1_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  pose proof (midpoint_bounds__arithmetic_and_exit lo hi ltac:(lia) ltac:(lia)) as Hmid.
  dump_pre_spatial. int_auto.
Qed.

Lemma proof_of_P2678_partial_solve_wit_1_pure : P2678_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2678_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_P2678_partial_solve_wit_1_pure_split_goal_2.
  - Goal_apply proof_of_P2678_partial_solve_wit_1_pure_split_goal_3.
Qed. 

