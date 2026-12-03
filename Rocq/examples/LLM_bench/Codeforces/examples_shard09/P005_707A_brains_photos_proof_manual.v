From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P005_707A_brains_photos_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P005_707A_brains_photos_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P005_707A_brains_photos_lib.
Local Open Scope sac.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pre_rectangular_facts__initialization; eauto.
Qed.







Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists false.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    + unfold Spec. right. split; [reflexivity |].
      intros Hcolor.
      apply has_color_concat_characterization__results in Hcolor.
      destruct Hcolor as [c [Hin Hcolor]].
      destruct (In_Znth_Zlength__results (concat photo) c 0 Hin)
        as [k [Hk Heq]].
      specialize (PreH12 k ltac:(lia)).
      rewrite Heq in PreH12.
      tauto.
    + unfold SolverReturnBridge. right. auto.
Qed.

Lemma proof_of_solver_return_wit_2 : solver_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists true.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    + unfold Spec. left. split; [reflexivity |].
      apply has_color_concat_characterization__results.
      exists (Znth i (concat photo) 0). split.
      * apply Znth_In_range__results. lia.
      * right. left. exact PreH1.
    + unfold SolverReturnBridge. left. auto.
Qed.

Lemma proof_of_solver_return_wit_3 : solver_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists true.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    + unfold Spec. left. split; [reflexivity |].
      apply has_color_concat_characterization__results.
      exists (Znth i (concat photo) 0). split.
      * apply Znth_In_range__results. lia.
      * left. exact PreH1.
    + unfold SolverReturnBridge. left. auto.
Qed.

Lemma proof_of_solver_return_wit_4 : solver_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists true.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    + unfold Spec. left. split; [reflexivity |].
      apply has_color_concat_characterization__results.
      exists (Znth i (concat photo) 0). split.
      * apply Znth_In_range__results. lia.
      * right. right. exact PreH1.
    + unfold SolverReturnBridge. left. auto.
Qed.


Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  intros k Hk.
    destruct (Z.eq_dec k i) as [Heq | Hneq].
  - subst k.
      try match goal with H : Znth _ (_ ++ _) _ = _ |- _ => rewrite Znth_app1 in H by lia end.
      tauto.
  - match goal with H : forall k : Z, 0 <= k < i -> _ |- _ => apply H; lia end.
Qed.
