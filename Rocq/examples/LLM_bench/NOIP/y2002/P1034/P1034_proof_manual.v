From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2002.P1034 Require Import P1034_goal.
From SimpleC.EE.LLM_bench.NOIP.y2002.P1034 Require Import P1034_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2002.P1034.P1034_lib.
Local Open Scope sac.

Lemma proof_of_p1034_bound_entail_wit_1_1_split_goal_1 : p1034_bound_entail_wit_1_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply group_bound_zero_min__bound_base. assumption.
Qed.

Lemma proof_of_p1034_bound_entail_wit_1_1 : p1034_bound_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1034_bound_entail_wit_1_1_split_goal_1.
Qed.

Lemma proof_of_p1034_bound_entail_wit_1_2_split_goal_1 : p1034_bound_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply group_bound_zero_max__bound_base.
Qed.

Lemma proof_of_p1034_bound_entail_wit_1_2 : p1034_bound_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1034_bound_entail_wit_1_2_split_goal_1.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_1_split_goal_1 : p1034_bound_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply min_step__bound_updates; [lia|assumption|assumption|eassumption|].
  left; split; lia.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_1_split_goal_2 : p1034_bound_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__bound_updates coords i ltac:(assumption) ltac:(assumption)).
  lia.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_1_split_goal_3 : p1034_bound_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__bound_updates coords i ltac:(assumption) ltac:(assumption)).
  lia.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_1 : p1034_bound_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1034_bound_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_p1034_bound_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_p1034_bound_entail_wit_2_1_split_goal_3.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_2_split_goal_1 : p1034_bound_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply min_step__bound_updates; [lia|assumption|assumption|eassumption|].
  right; split; lia.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_2 : p1034_bound_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1034_bound_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_3_split_goal_1 : p1034_bound_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst lower.
  eapply max_step__bound_updates; [lia|assumption|eassumption|].
  left; split; lia.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_3_split_goal_2 : p1034_bound_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__bound_updates coords i ltac:(assumption) ltac:(assumption)).
  lia.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_3_split_goal_3 : p1034_bound_entail_wit_2_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bounded_observation__bound_updates coords i ltac:(assumption) ltac:(assumption)).
  lia.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_3 : p1034_bound_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1034_bound_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_p1034_bound_entail_wit_2_3_split_goal_2.
  - Goal_apply proof_of_p1034_bound_entail_wit_2_3_split_goal_3.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_4_split_goal_1 : p1034_bound_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst lower.
  eapply max_step__bound_updates; [lia|assumption|eassumption|].
  right; split; lia.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_4 : p1034_bound_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1034_bound_entail_wit_2_4_split_goal_1.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_5_split_goal_1 : p1034_bound_entail_wit_2_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply unselected_step__bound_updates; eauto; lia.
Qed.

Lemma proof_of_p1034_bound_entail_wit_2_5 : p1034_bound_entail_wit_2_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1034_bound_entail_wit_2_5_split_goal_1.
Qed.

Lemma proof_of_p1034_bound_return_wit_1_split_goal_1 : p1034_bound_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = len) by lia. subst i. assumption.
Qed.

Lemma proof_of_p1034_bound_return_wit_1 : p1034_bound_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1034_bound_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_1_split_goal_1 : p1034_evaluate_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_1_split_goal_2 : p1034_evaluate_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto). apply groups_area_zero__eval_bounds.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_1 : p1034_evaluate_entail_wit_1.
Proof.
  aggressive_pre_process. - Goal_apply proof_of_p1034_evaluate_entail_wit_1_split_goal_1. - Goal_apply proof_of_p1034_evaluate_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_2_split_goal_1 : p1034_evaluate_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto). pose proof (bound_max_range__eval_bounds ys tags len g retval_4 PreH21 PreH22 PreH2). lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_2_split_goal_2 : p1034_evaluate_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto). pose proof (bound_max_range__eval_bounds ys tags len g retval_4 PreH21 PreH22 PreH2). lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_2_split_goal_3 : p1034_evaluate_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto). pose proof (bound_min_range__eval_bounds ys tags len g retval_3 PreH21 PreH22 PreH3). lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_2_split_goal_4 : p1034_evaluate_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto). pose proof (bound_min_range__eval_bounds ys tags len g retval_3 PreH21 PreH22 PreH3). lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_2_split_goal_5 : p1034_evaluate_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto). pose proof (bound_max_range__eval_bounds xs tags len g retval_2 PreH19 PreH20 PreH4). lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_2_split_goal_6 : p1034_evaluate_entail_wit_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto). pose proof (bound_min_range__eval_bounds xs tags len g retval PreH19 PreH20 PreH5). lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_2_split_goal_7 : p1034_evaluate_entail_wit_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_2 : p1034_evaluate_entail_wit_2.
Proof.
  aggressive_pre_process. - Goal_apply proof_of_p1034_evaluate_entail_wit_2_split_goal_1. - Goal_apply proof_of_p1034_evaluate_entail_wit_2_split_goal_2. - Goal_apply proof_of_p1034_evaluate_entail_wit_2_split_goal_3. - Goal_apply proof_of_p1034_evaluate_entail_wit_2_split_goal_4. - Goal_apply proof_of_p1034_evaluate_entail_wit_2_split_goal_5. - Goal_apply proof_of_p1034_evaluate_entail_wit_2_split_goal_6. - Goal_apply proof_of_p1034_evaluate_entail_wit_2_split_goal_7.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_4_1_split_goal_1 : p1034_evaluate_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Eh:h=g) by lia. subst h.
  destruct (Z_lt_dec u g).
  - apply PreH15; lia.
  - assert (Eu:u=g) by lia. subst u. apply PreH16; lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_4_1_split_goal_2 : p1034_evaluate_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply groups_area_append__eval_area; [exact PreH14|].
  exists lx, rx, ly, ty. repeat split; try assumption.
  right; split; [assumption|reflexivity].
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_4_1_split_goal_3 : p1034_evaluate_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bbox_product_bounds__eval_area xs ys tags len g lx rx ly ty
    PreH28 PreH29 PreH30 PreH31 PreH17 PreH18 PreH19 PreH20 PreH22).
  nia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_4_1_split_goal_4 : p1034_evaluate_entail_wit_4_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (bbox_product_bounds__eval_area xs ys tags len g lx rx ly ty
    PreH28 PreH29 PreH30 PreH31 PreH17 PreH18 PreH19 PreH20 PreH22).
  nia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_4_1 : p1034_evaluate_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1034_evaluate_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_p1034_evaluate_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_p1034_evaluate_entail_wit_4_1_split_goal_3.
  - Goal_apply proof_of_p1034_evaluate_entail_wit_4_1_split_goal_4.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_4_2_split_goal_1 : p1034_evaluate_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_dec u g) as [Hug | Hug].
  - apply PreH18; lia.
  - assert (Hu : u = g) by lia. subst u.
    destruct (bound_exists__search_steps xs tags len v 1 PreH9) as [lx Hlx].
    destruct (bound_exists__search_steps xs tags len v 0 PreH9) as [rx Hrx].
    destruct (bound_exists__search_steps ys tags len v 1 PreH9) as [ly Hly].
    destruct (bound_exists__search_steps ys tags len v 0 PreH9) as [ty Hty].
    unfold GroupSeparated.
    exists retval, retval_2, retval_3, retval_4, lx, rx, ly, ty.
    repeat split; try assumption.
    left. exact PreH1.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_4_2_split_goal_2 : p1034_evaluate_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace area with (area+0) by lia.
  apply groups_area_append__eval_area; [exact PreH17|].
  exists retval, retval_2, retval_3, retval_4. repeat split; try assumption.
  left; split; [assumption|reflexivity].
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_4_2 : p1034_evaluate_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_p1034_evaluate_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_p1034_evaluate_entail_wit_4_2_split_goal_2.
Qed.

Lemma proof_of_p1034_evaluate_return_wit_1_split_goal_1 : p1034_evaluate_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Eg:g=k) by lia. subst g.
  unfold AssignmentEvaluation. right. split; [exact PreH12|].
  intros u v Hv Hu. apply PreH13; lia.
Qed.

Lemma proof_of_p1034_evaluate_return_wit_1 : p1034_evaluate_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1034_evaluate_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_p1034_evaluate_return_wit_2_split_goal_1 : p1034_evaluate_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold AssignmentEvaluation. left. split; [reflexivity|].
  exists g, h. repeat split; try lia.
  eapply overlap_not_separated__eval_area; eauto.
Qed.

Lemma proof_of_p1034_evaluate_return_wit_2 : p1034_evaluate_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1034_evaluate_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_p1034_search_entail_wit_1_split_goal_1 : p1034_search_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_p1034_search_entail_wit_1 : p1034_search_entail_wit_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply (IntArray.full_Zlength x n xs). Intros_p Hlen.
 assert (HM:AssignmentMinimum xs ys tags pos k 0 best best).
 { apply minimum_empty_limit__search_control. lia. }
 entailer_with ltac:(eauto; lia).
Qed.

Lemma proof_of_p1034_search_entail_wit_2_1_split_goal_1 : p1034_search_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_p1034_search_entail_wit_2_1_split_goal_2 : p1034_search_entail_wit_2_1_split_goal_2.
Proof. Abort.

Lemma proof_of_p1034_search_entail_wit_2_1_split_goal_3 : p1034_search_entail_wit_2_1_split_goal_3.
Proof. Abort.

Lemma proof_of_p1034_search_entail_wit_2_1_split_goal_4 : p1034_search_entail_wit_2_1_split_goal_4.
Proof. Abort.

Lemma proof_of_p1034_search_entail_wit_2_1 : p1034_search_entail_wit_2_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply_p (IntArray.full_Zlength x n xs). Intros_p Hxs.
 prop_apply_p (IntArray.full_Zlength labels n
  (replace_Znth pos saved (replace_Znth pos group tags))). Intros_p Htags.
 rewrite !Zlength_replace_Znth in Htags.
 assert (Hrestore:replace_Znth pos saved (replace_Znth pos group tags)=tags).
 { rewrite PreH13. apply scratch_restore__search_steps; lia. }
 rewrite Hrestore.
 pose proof (minimum_extend__search_steps xs ys tags pos k group best best_2 retval_2
  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) PreH17 PreH1) as [Hmin Hbounds].
 split_pure_spatial; [cancel|]. split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_p1034_search_entail_wit_2_2_split_goal_1 : p1034_search_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_p1034_search_entail_wit_2_2_split_goal_2 : p1034_search_entail_wit_2_2_split_goal_2.
Proof. Abort.

Lemma proof_of_p1034_search_entail_wit_2_2 : p1034_search_entail_wit_2_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply_p (IntArray.full_Zlength x n xs). Intros_p Hxs.
 prop_apply_p (IntArray.full_Zlength labels n
  (replace_Znth pos saved (replace_Znth pos group tags))). Intros_p Htags.
 rewrite !Zlength_replace_Znth in Htags.
 assert (Hrestore:replace_Znth pos saved (replace_Znth pos group tags)=tags).
 { rewrite PreH12. apply scratch_restore__search_steps; lia. }
 rewrite Hrestore.
 assert (Hmin:AssignmentMinimum xs ys tags pos k (group+1) best best_2).
 { eapply (minimum_prune__search_steps xs ys tags pos k group best best_2 retval);
   try eassumption; lia. }
 split_pure_spatial; [cancel|]. split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_p1034_search_return_wit_1_split_goal_1 : p1034_search_return_wit_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (group=k) by lia. subst group. assumption.
Qed.

Lemma proof_of_p1034_search_return_wit_1 : p1034_search_return_wit_1.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_p1034_search_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_p1034_search_return_wit_2_split_goal_1 : p1034_search_return_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_p1034_search_return_wit_2 : p1034_search_return_wit_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply (IntArray.full_Zlength x n xs). Intros_p Hxs.
 prop_apply (IntArray.full_Zlength labels n tags). Intros_p Htags.
 assert (HM:AssignmentMinimum xs ys tags pos k k best best).
 { eapply leaf_cap__search_control with (value:=retval); eauto; try lia.
   match goal with H:AssignmentEvaluation _ _ _ _ _ _ |- _ => rewrite Hxs; exact H end. }
 entailer_with ltac:(eauto).
Qed.

Lemma proof_of_p1034_search_return_wit_3_split_goal_1 : p1034_search_return_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_p1034_search_return_wit_3 : p1034_search_return_wit_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply (IntArray.full_Zlength x n xs). Intros_p Hxs.
 prop_apply (IntArray.full_Zlength labels n tags). Intros_p Htags.
 assert (HF:Forall (fun g=>0<=g<k) tags).
 { assert (He:sublist 0 pos tags=tags) by (apply sublist_self; lia).
   rewrite He in PreH16, PreH17.
   rewrite Forall_forall in PreH16, PreH17 |- *.
   intros g Hg. specialize (PreH16 g Hg). specialize (PreH17 g Hg). lia. }
 assert (HM:AssignmentMinimum xs ys tags pos k k best retval).
 { apply leaf_value__search_control; auto; try lia.
   match goal with H:AssignmentEvaluation _ _ _ _ _ _ |- _ => rewrite Hxs; exact H end. }
 entailer_with ltac:(eauto).
Qed.

Lemma proof_of_p1034_search_partial_solve_wit_5_pure_split_goal_1 : p1034_search_partial_solve_wit_5_pure_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply (IntArray.full_Zlength labels n (replace_Znth pos group tags)). Intros_p Htags.
 rewrite Zlength_replace_Znth in Htags.
 dump_pre_spatial. apply prefix_forall__search_control; auto; lia.
Qed.

Lemma proof_of_p1034_search_partial_solve_wit_5_pure_split_goal_2 : p1034_search_partial_solve_wit_5_pure_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply (IntArray.full_Zlength labels n (replace_Znth pos group tags)). Intros_p Htags.
 rewrite Zlength_replace_Znth in Htags.
 dump_pre_spatial. apply prefix_forall__search_control; auto; lia.
Qed.

Lemma proof_of_p1034_search_partial_solve_wit_5_pure : p1034_search_partial_solve_wit_5_pure.
Proof.
 aggressive_pre_process.
 - Goal_apply proof_of_p1034_search_partial_solve_wit_5_pure_split_goal_1.
 - Goal_apply proof_of_p1034_search_partial_solve_wit_5_pure_split_goal_2.
Qed.

Lemma proof_of_P1034_return_wit_1_split_goal_1 : P1034_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply root_capped_minimum__geometry; eauto; lia.
Qed.

Lemma proof_of_P1034_return_wit_1 : P1034_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1034_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_P1034_partial_solve_wit_1_pure_split_goal_1 : P1034_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_P1034_partial_solve_wit_1_pure_split_goal_2 : P1034_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_P1034_partial_solve_wit_1_pure : P1034_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1034_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_P1034_partial_solve_wit_1_pure_split_goal_2.
Qed.


Lemma proof_of_p1034_evaluate_entail_wit_3_1_split_goal_1 : p1034_evaluate_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_dec v h) as [Hvh | Hvh].
  - match goal with
    | Hprefix : forall v, _ -> GroupSeparated xs ys tags len g v |- _ =>
        apply Hprefix; lia
    end.
  - assert (Hv : v = h) by lia. subst v.
    unfold GroupSeparated.
    exists lx, rx, ly, ty, retval, retval_2, retval_3, retval_4.
    repeat split; try assumption.
    unfold ClosedSeparated. simpl. lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_3_1 : p1034_evaluate_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1034_evaluate_entail_wit_3_1_split_goal_1.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_3_2_split_goal_1 : p1034_evaluate_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_dec v h) as [Hvh | Hvh].
  - match goal with
    | Hprefix : forall v, _ -> GroupSeparated xs ys tags len g v |- _ =>
        apply Hprefix; lia
    end.
  - assert (Hv : v = h) by lia. subst v.
    unfold GroupSeparated.
    exists lx, rx, ly, ty, retval, retval_2, retval_3, retval_4.
    repeat split; try assumption.
    unfold ClosedSeparated. simpl. lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_3_2 : p1034_evaluate_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1034_evaluate_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_3_3_split_goal_1 : p1034_evaluate_entail_wit_3_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_dec v h) as [Hvh | Hvh].
  - match goal with
    | Hprefix : forall v, _ -> GroupSeparated xs ys tags len g v |- _ =>
        apply Hprefix; lia
    end.
  - assert (Hv : v = h) by lia. subst v.
    unfold GroupSeparated.
    exists lx, rx, ly, ty, retval, retval_2, retval_3, retval_4.
    repeat split; try assumption.
    unfold ClosedSeparated. simpl. lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_3_3 : p1034_evaluate_entail_wit_3_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1034_evaluate_entail_wit_3_3_split_goal_1.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_3_4_split_goal_1 : p1034_evaluate_entail_wit_3_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_dec v h) as [Hvh | Hvh].
  - match goal with
    | Hprefix : forall v, _ -> GroupSeparated xs ys tags len g v |- _ =>
        apply Hprefix; lia
    end.
  - assert (Hv : v = h) by lia. subst v.
    unfold GroupSeparated.
    exists lx, rx, ly, ty, retval, retval_2, retval_3, retval_4.
    repeat split; try assumption.
    unfold ClosedSeparated. simpl. lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_3_4 : p1034_evaluate_entail_wit_3_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1034_evaluate_entail_wit_3_4_split_goal_1.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_3_5_split_goal_1 : p1034_evaluate_entail_wit_3_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_lt_dec v h) as [Hvh | Hvh].
  - match goal with
    | Hprefix : forall v, _ -> GroupSeparated xs ys tags len g v |- _ =>
        apply Hprefix; lia
    end.
  - assert (Hv : v = h) by lia. subst v.
    unfold GroupSeparated.
    exists lx, rx, ly, ty, retval, retval_2, retval_3, retval_4.
    repeat split; try assumption.
    unfold ClosedSeparated. simpl. lia.
Qed.

Lemma proof_of_p1034_evaluate_entail_wit_3_5 : p1034_evaluate_entail_wit_3_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_p1034_evaluate_entail_wit_3_5_split_goal_1.
Qed.
