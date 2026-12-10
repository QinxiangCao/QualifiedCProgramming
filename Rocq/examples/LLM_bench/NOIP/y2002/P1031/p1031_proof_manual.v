From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2002.P1031 Require Import p1031_goal.
From SimpleC.EE.LLM_bench.NOIP.y2002.P1031 Require Import p1031_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2002.P1031.p1031_lib.
Local Open Scope sac.

Lemma proof_of_min_moves_safety_wit_3_split_goal_1 : min_moves_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__sum_init cards i PreH9 PreH10).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_min_moves_safety_wit_3_split_goal_2 : min_moves_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__sum_init cards i PreH9 PreH10).
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_min_moves_safety_wit_3 : min_moves_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_min_moves_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_min_moves_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_min_moves_safety_wit_12_split_goal_1 : min_moves_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__scan_step cards i PreH18 PreH19) as Hobs.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_min_moves_safety_wit_12_split_goal_2 : min_moves_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__scan_step cards i PreH18 PreH19) as Hobs.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_min_moves_safety_wit_12 : min_moves_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_min_moves_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_min_moves_safety_wit_12_split_goal_2.
Qed.

Lemma proof_of_min_moves_safety_wit_13_split_goal_1 : min_moves_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__scan_step cards i PreH18 PreH19) as Hobs.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_min_moves_safety_wit_13_split_goal_2 : min_moves_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__scan_step cards i PreH18 PreH19) as Hobs.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_min_moves_safety_wit_13 : min_moves_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_min_moves_safety_wit_13_split_goal_1.
  - Goal_apply proof_of_min_moves_safety_wit_13_split_goal_2.
Qed.

Lemma proof_of_min_moves_entail_wit_1 : min_moves_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH5 as [quotient Hquotient].
  Exists quotient.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  - reflexivity.
Qed.

Lemma proof_of_min_moves_entail_wit_2_split_goal_1 : min_moves_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite prefix_sum_step__sum_init by lia. lia.
Qed.

Lemma proof_of_min_moves_entail_wit_2_split_goal_2 : min_moves_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__sum_init cards i PreH9 PreH10). lia.
Qed.

Lemma proof_of_min_moves_entail_wit_2_split_goal_3 : min_moves_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__sum_init cards i PreH9 PreH10). lia.
Qed.

Lemma proof_of_min_moves_entail_wit_2 : min_moves_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_min_moves_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_min_moves_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_min_moves_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_min_moves_entail_wit_3_split_goal_1 : min_moves_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_min_moves_entail_wit_3_split_goal_2 : min_moves_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_min_moves_entail_wit_3_split_goal_3 : min_moves_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_min_moves_entail_wit_3_split_goal_4 : min_moves_entail_wit_3_split_goal_4.
Proof. Abort.

Lemma proof_of_min_moves_entail_wit_3_split_goal_5 : min_moves_entail_wit_3_split_goal_5.
Proof. Abort.

Lemma proof_of_min_moves_entail_wit_3_split_goal_6 : min_moves_entail_wit_3_split_goal_6.
Proof. Abort.

Lemma proof_of_min_moves_entail_wit_3 : min_moves_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n cards).
  Intros_p Hlen.
  assert (Hi : i = n) by lia.
  assert (Hsum : total = sum cards).
  { rewrite PreH8, Hi, <- Hlen. apply f_equal. apply sublist_self. reflexivity. }
  pose proof (sum_bounds__sum_init cards PreH9 PreH10) as Hb.
  assert (Hq : 1 <= quotient <= 10000) by nia.
  assert (Hdiv : total ÷ n = quotient).
  { rewrite Hsum, PreH11, Z.mul_comm. apply Z.quot_mul; lia. }
  rewrite Hdiv.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia.
  - reflexivity.
  - rewrite prefix_zero__sum_init. reflexivity.
Qed.

Lemma proof_of_min_moves_entail_wit_4_1_split_goal_1 : min_moves_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH18, prefix_count_step__scan_step by lia.
  rewrite prefix_sum_step__scan_step by lia.
  destruct (Z.eqb _ _) eqn:Hcase.
  - apply Z.eqb_eq in Hcase. nia.
  - lia.
Qed.

Lemma proof_of_min_moves_entail_wit_4_1_split_goal_2 : min_moves_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__scan_step cards i PreH19 PreH20) as Hobs. lia.
Qed.

Lemma proof_of_min_moves_entail_wit_4_1_split_goal_3 : min_moves_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__scan_step cards i PreH19 PreH20) as Hobs. lia.
Qed.

Lemma proof_of_min_moves_entail_wit_4_1_split_goal_4 : min_moves_entail_wit_4_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite prefix_sum_step__scan_step by lia. nia.
Qed.

Lemma proof_of_min_moves_entail_wit_4_1 : min_moves_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_min_moves_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_min_moves_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_min_moves_entail_wit_4_1_split_goal_3.
  - Goal_apply proof_of_min_moves_entail_wit_4_1_split_goal_4.
Qed.

Lemma proof_of_min_moves_entail_wit_4_2_split_goal_1 : min_moves_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH18, prefix_count_step__scan_step by lia.
  rewrite prefix_sum_step__scan_step by lia.
  destruct (Z.eqb _ _) eqn:Hcase.
  - lia.
  - apply Z.eqb_neq in Hcase. exfalso. apply Hcase. nia.
Qed.

Lemma proof_of_min_moves_entail_wit_4_2_split_goal_2 : min_moves_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite prefix_sum_step__scan_step by lia. nia.
Qed.

Lemma proof_of_min_moves_entail_wit_4_2 : min_moves_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_min_moves_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_min_moves_entail_wit_4_2_split_goal_2.
Qed.

Lemma proof_of_min_moves_return_wit_1_split_goal_1 : min_moves_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_min_moves_return_wit_1 : min_moves_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n cards).
  Intros_p Hlen.
  assert (Hnon : Forall (Z.le 0) cards).
  { eapply Forall_impl; [|exact PreH18]. intros z Hz. lia. }
  assert (Hspec : MinimumCardMoves cards moves).
  { rewrite PreH17.
    replace i with (Zlength cards-1) by lia.
    apply prefix_count_optimal__optimality; auto; try lia. }
  split_pure_spatial.
  - cancel (IntArray.full a n cards).
  - dump_pre_spatial. exact Hspec.
Qed.

