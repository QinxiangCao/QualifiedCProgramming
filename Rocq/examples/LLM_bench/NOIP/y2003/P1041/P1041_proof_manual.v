From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1041 Require Import P1041_goal.
From SimpleC.EE.LLM_bench.NOIP.y2003.P1041 Require Import P1041_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2003.P1041.P1041_lib.
Local Open Scope sac.

Lemma proof_of_p1041_max_saved_entail_wit_1_split_goal_1 : p1041_max_saved_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold BestPrefix, max_value_of_subset, max_object_of_subset.
  exists nil.
  split; [split | reflexivity].
  - split.
    + split; constructor.
    + left; reflexivity.
  - intros plan [[Hvalid Hsorted] Hprefix].
    destruct Hprefix as [-> | (v & rest & -> & Hdepth & Hlimit)].
    + lia.
    + inversion Hvalid as [| ? ? [Hindex _] _].
      lia.
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_1_split_goal_2 : p1041_max_saved_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply Z.mul_nonneg_nonneg; lia.
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_1 : p1041_max_saved_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1041_max_saved_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_p1041_max_saved_entail_wit_1_split_goal_2.


Qed.

Lemma proof_of_p1041_max_saved_entail_wit_2_split_goal_1 : p1041_max_saved_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold Uncovered; intros; lia.
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_2_split_goal_2 : p1041_max_saved_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (PreH11 vertex ltac:(lia)); lia.
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_2 : p1041_max_saved_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1041_max_saved_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_p1041_max_saved_entail_wit_2_split_goal_2.


Qed.

Lemma proof_of_p1041_max_saved_entail_wit_3_1_split_goal_1 : p1041_max_saved_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Uncovered; intro Huncovered.
  apply (Huncovered d); [lia | unfold InSubtree; lia].
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_3_1 : p1041_max_saved_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1041_max_saved_entail_wit_3_1_split_goal_1.
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_3_2_split_goal_1 : p1041_max_saved_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Huncovered.
  apply PreH19; [assumption |].
  unfold Uncovered in *.
  intros k Hk.
  apply Huncovered; lia.
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_3_2_split_goal_2 : p1041_max_saved_entail_wit_3_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold Uncovered in *; intros.
  match goal with
  | Hk : 1 <= ?k < d + 1 |- _ =>
      destruct (Z.eq_dec k d) as [-> | Hdifferent]
  end.
  - unfold InSubtree; lia.
  - apply PreH18; [assumption | lia].
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_3_2 : p1041_max_saved_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1041_max_saved_entail_wit_3_2_split_goal_1.
  - Goal_apply proof_of_p1041_max_saved_entail_wit_3_2_split_goal_2.
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_3_3_split_goal_1 : p1041_max_saved_entail_wit_3_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Huncovered.
  apply PreH20; [assumption |].
  unfold Uncovered in *.
  intros k Hk.
  apply Huncovered; lia.
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_3_3_split_goal_2 : p1041_max_saved_entail_wit_3_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: unfold Uncovered in *; intros.
  match goal with
  | Hk : 1 <= ?k < d + 1 |- _ =>
      destruct (Z.eq_dec k d) as [-> | Hdifferent]
  end.
  - unfold InSubtree; lia.
  - apply PreH19; [assumption | lia].
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_3_3 : p1041_max_saved_entail_wit_3_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1041_max_saved_entail_wit_3_3_split_goal_1.
  - Goal_apply proof_of_p1041_max_saved_entail_wit_3_3_split_goal_2.
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_4_1 : p1041_max_saved_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite restore_cut__branch_value.
  prop_apply (IntArray.full_Zlength cuts n cs). Intros.
  assert (Hlevel : 1 <= level < Zlength cs) by lia.
  assert (Hclear : Uncovered ends cs level vertex).
  { replace level with d by lia. apply PreH22, PreH5. }
  pose proof (candidate_prefix_max__branch_value ds ends cs n level
    vertex best retval Hlevel ltac:(lia) PreH13 PreH24 Hclear PreH25 PreH4) as Hbest.
  rewrite Z.max_r in Hbest by lia.
  destruct (PreH18 vertex ltac:(lia)) as [[_ Hpositive] Hend].
  assert (Hbound : Znth vertex ends 0 - vertex + retval <=
    n * (n - level)).
  {
    replace (n * (n - level)) with
      (n * (n - (level + 1)) + n) by ring.
    lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_4_2 : p1041_max_saved_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite restore_cut__branch_value.
  prop_apply (IntArray.full_Zlength cuts n cs). Intros.
  assert (Hlevel : 1 <= level < Zlength cs) by lia.
  assert (Hclear : Uncovered ends cs level vertex).
  { replace level with d by lia. apply PreH22, PreH5. }
  pose proof (candidate_prefix_max__branch_value ds ends cs n level
    vertex best retval Hlevel ltac:(lia) PreH13 PreH24 Hclear PreH25 PreH4) as Hbest.
  rewrite Z.max_l in Hbest by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_4_3_split_goal_1 : p1041_max_saved_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply best_prefix_skip__prefix_skip; [|assumption].
  right.
  assert (d = level) by lia.
  subst d.
  apply PreH19. lia.
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_4_3 : p1041_max_saved_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1041_max_saved_entail_wit_4_3_split_goal_1.


Qed.

Lemma proof_of_p1041_max_saved_entail_wit_4_4_split_goal_1 : p1041_max_saved_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply best_prefix_skip__prefix_skip; [left |]; assumption.
Qed.

Lemma proof_of_p1041_max_saved_entail_wit_4_4 : p1041_max_saved_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1041_max_saved_entail_wit_4_4_split_goal_1.
Qed.

Lemma proof_of_p1041_max_saved_return_wit_1_split_goal_1 : p1041_max_saved_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (best_prefix_is_best_future__frontier_exit ds ends cs n
    level vertex best); try assumption; try lia.
  intros i Hi.
  exact (proj2 (proj1 (PreH10 i Hi))).
Qed.

Lemma proof_of_p1041_max_saved_return_wit_1 : p1041_max_saved_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1041_max_saved_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_p1041_max_saved_partial_solve_wit_7_pure_split_goal_1 : p1041_max_saved_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength cuts n (replace_Znth level vertex cs)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  dump_pre_spatial.
  intros j Hj.
  destruct (Z.eq_dec j level) as [-> | Hdiff].
  - rewrite !Znth_replace_Znth_Same by lia. lia.
  - rewrite !Znth_replace_Znth_Diff by lia. apply PreH29. lia.
Qed.

Lemma proof_of_p1041_max_saved_partial_solve_wit_7_pure : p1041_max_saved_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1041_max_saved_partial_solve_wit_7_pure_split_goal_1.

Qed.

Lemma proof_of_P1041_return_wit_1_split_goal_1 : P1041_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (transfer : forall cuts1 cuts2 plan,
    FutureCuts ds ends cuts1 n 1 plan ->
    FutureCuts ds ends cuts2 n 1 plan).
  { intros cuts1 cuts2 plan [Hvalid Hsorted].
    split; [|exact Hsorted].
    clear Hsorted.
    induction Hvalid as [|v tail [Hindex [Hdepth _]] Htail IH].
    - constructor.
    - constructor; [|exact IH].
      repeat split; try lia.
      unfold Uncovered; intros; lia. }
  unfold BestFuture, max_value_of_subset, max_object_of_subset in PreH3.
  destruct PreH3 as (plan & [Hvalid Hmaximum] & Hscore).
  unfold MinimumInfectedCount, min_value_of_subset, min_object_of_subset.
  exists plan.
  split; [split | lia].
  - eapply transfer; exact Hvalid.
  - intros other Hother.
    specialize (Hmaximum other (transfer nil cs other Hother)).
    lia.
Qed.

Lemma proof_of_P1041_return_wit_1 : P1041_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1041_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_P1041_partial_solve_wit_1_pure_split_goal_1 : P1041_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; intros j Hj; lia.
Qed.

Lemma proof_of_P1041_partial_solve_wit_1_pure : P1041_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1041_partial_solve_wit_1_pure_split_goal_1.

Qed.
