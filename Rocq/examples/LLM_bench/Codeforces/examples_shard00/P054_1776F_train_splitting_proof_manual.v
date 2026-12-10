From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P054_1776F_train_splitting_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P054_1776F_train_splitting_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P054_1776F_train_splitting_lib.
Local Open Scope sac.

Lemma proof_of_solver_safety_wit_4_split_goal_1 : solver_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (PreH10 i ltac:(int_auto)) as Hends.
  destruct Hends as [[[Hu Hv] Hequ] Heqv].
  destruct PreH14 as [Hlen Hprefix].
  destruct (Z.eq_dec (Znth i v_data 0) (Znth i u_data 0)) as [Heq | Hneq].
  - rewrite Heq.
    rewrite Znth_replace_Znth_Same by int_auto.
    specialize (PreH15 (Znth i u_data 0) ltac:(int_auto)).
    int_auto.
  - rewrite Znth_replace_Znth_Diff by int_auto.
    specialize (PreH15 (Znth i v_data 0) ltac:(int_auto)).
    int_auto.
Qed.

Lemma proof_of_solver_safety_wit_4_split_goal_2 : solver_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (PreH10 i ltac:(int_auto)) as Hends.
  destruct Hends as [[[Hu Hv] Hequ] Heqv].
  destruct PreH14 as [Hlen Hprefix].
  destruct (Z.eq_dec (Znth i v_data 0) (Znth i u_data 0)) as [Heq | Hneq].
  - rewrite Heq.
    rewrite Znth_replace_Znth_Same by int_auto.
    specialize (PreH15 (Znth i u_data 0) ltac:(int_auto)).
    int_auto.
  - rewrite Znth_replace_Znth_Diff by int_auto.
    specialize (PreH15 (Znth i v_data 0) ltac:(int_auto)).
    int_auto.
Qed.

Lemma proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold repeat_Z.
  rewrite Znth_repeat.
  int_auto.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold DegreePrefix.
  split.
  - unfold repeat_Z.
    rewrite Zlength_correct, repeat_length, Z2Nat.id by int_auto.
    reflexivity.
  - intros x Hx.
    unfold repeat_Z.
    rewrite Znth_repeat.
    unfold EdgeDegree, sublist.
    reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_3 : solver_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  destruct (PreH11 k H) as [Hu Hv].
  pose proof (PreH6 k ltac:(int_auto)) as [Hru Hrv].
  repeat split; try assumption; int_auto.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  pose proof (proj1 PreH14) as Hlen.
  destruct (PreH10 i ltac:(lia)) as [[[Hu Hv] Hequ] Heqv].
  assert (Hfirst : forall z, 0 <= z < n ->
    0 <= Znth z (replace_Znth (Znth i u_data 0)
      (Znth (Znth i u_data 0) degrees 0 + 1) degrees) 0 <= 2 * i + 1).
  {
    intros z Hz. pose proof (PreH15 z Hz) as Hbound.
    destruct (Z.eq_dec z (Znth i u_data 0)) as [Heq|Hneq].
    - subst z. rewrite Znth_replace_Znth_Same by lia. lia.
    - rewrite Znth_replace_Znth_Diff by lia. lia.
  }
  pose proof (Hfirst x H) as Hx.
  destruct (Z.eq_dec x (Znth i v_data 0)) as [Heq|Hneq].
  - subst x. rewrite Znth_replace_Znth_Same by (try rewrite Zlength_replace_Znth; lia). lia.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia). lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH10 i ltac:(lia)).
  destruct PreH10 as [[_ Hu] Hv].
  assert (Hz : Znth i e (@inhabitant (Z * Z) H0) = Znth i e (0, 0)).
  { apply Znth_indep. lia. }
  rewrite Hz in Hu, Hv.
  rewrite Hu, Hv.
  apply degree_prefix_step__degree_update_exit; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH14 as [_ Hdegree].
  specialize (Hdegree x H).
  replace i with m in Hdegree by lia.
  rewrite PreH7 in Hdegree.
  rewrite sublist_self in Hdegree by reflexivity.
  rewrite Hdegree.
  split.
  - unfold EdgeDegree. lia.
  - apply edge_degree_simple_bound__degree_update_exit; auto.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PivotPrefix.
  intros.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_3 : solver_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace m with i by lia.
  exact PreH14.
Qed.







Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PivotPrefix. intros x Hx.
  destruct (Z.eq_dec x i) as [-> | Hneq].
  - exact PreH1.
  - apply PreH17. lia.
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.

Qed.

Lemma proof_of_solver_entail_wit_5_1_split_goal_1 : solver_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PivotChoice. right. split; [reflexivity |].
  assert (i = n) by lia. subst i. exact PreH16.
Qed.



Lemma proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_5_2_split_goal_1 : solver_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PivotChoice. left. repeat split; try assumption.
Qed.



Lemma proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_2_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_1 : solver_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PivotColorPrefix. split; [reflexivity |]. intros j Hj. lia.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_2 : solver_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH13 as [[[Hlo Hhi] Hrest] | [Heq Hrest]]; lia.
Qed.





Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_7_1_split_goal_1 : solver_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength e) by lia.
  specialize (PreH15 i ltac:(lia)).
  assert (Hd : Znth i e inhabitant = Znth i e (0, 0)).
  { unfold Znth. apply nth_indep. rewrite Zlength_correct in Hi. lia. }
  rewrite Hd in PreH15.
  destruct PreH15 as [[_ Hu] Hv].
  eapply pivot_color_prefix_incident_step__pivot_color; [lia | eassumption |].
  right. congruence.
Qed.

Lemma proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_7_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_7_2_split_goal_1 : solver_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength e) by lia.
  specialize (PreH14 i ltac:(lia)).
  assert (Hd : Znth i e inhabitant = Znth i e (0, 0)).
  { unfold Znth. apply nth_indep. rewrite Zlength_correct in Hi. lia. }
  rewrite Hd in PreH14.
  destruct PreH14 as [[_ Hu] Hv].
  eapply pivot_color_prefix_incident_step__pivot_color; [lia | eassumption |].
  left. congruence.
Qed.

Lemma proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_7_2_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_7_3_split_goal_1 : solver_entail_wit_7_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength e) by lia.
  specialize (PreH15 i ltac:(lia)).
  assert (Hd : Znth i e inhabitant = Znth i e (0, 0)).
  { unfold Znth. apply nth_indep. rewrite Zlength_correct in Hi. lia. }
  rewrite Hd in PreH15.
  destruct PreH15 as [[_ Hu] Hv].
  eapply pivot_color_prefix_nonincident_step__pivot_color; [lia | eassumption | congruence | congruence].
Qed.

Lemma proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_7_3_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_1 : solver_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CompleteColorPrefix. split; [reflexivity |].
  left. split; [reflexivity |]. intros j Hj. lia.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_2 : solver_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH13 as [[[Hlo Hhi] Hrest] | [Heq Hrest]]; lia.
Qed.





Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_9_1_split_goal_1 : solver_entail_wit_9_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength e) by lia.
  specialize (PreH14 i ltac:(lia)) as [[Hbounds Hu] Hv].
  assert (Hd : Znth i e inhabitant = Znth i e (0, 0)).
  { apply Znth_indep. lia. }
  rewrite Hd in Hu, Hv.
  subst first.
  eapply complete_color_prefix_later_incident_step__complete_color_incident; try lia; try eassumption.
  unfold Incident. left. lia.
Qed.

Lemma proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_9_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_9_2_split_goal_1 : solver_entail_wit_9_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength e) by lia.
  specialize (PreH14 i ltac:(lia)) as [[Hbounds Hu] Hv].
  assert (Hd : Znth i e inhabitant = Znth i e (0, 0)).
  { apply Znth_indep. lia. }
  rewrite Hd in Hu, Hv.
  subst first.
  eapply complete_color_prefix_first_incident_step__complete_color_incident; try lia; try eassumption.
  unfold Incident. left. lia.
Qed.

Lemma proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_9_2_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_9_3_split_goal_1 : solver_entail_wit_9_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength e) by lia.
  specialize (PreH15 i ltac:(lia)) as [[Hbounds Hu] Hv].
  assert (Hd : Znth i e inhabitant = Znth i e (0, 0)).
  { apply Znth_indep. lia. }
  rewrite Hd in Hu, Hv.
  subst first.
  eapply complete_color_prefix_first_incident_step__complete_color_incident; try lia; try eassumption.
  unfold Incident. right. lia.
Qed.

Lemma proof_of_solver_entail_wit_9_3 : solver_entail_wit_9_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_9_3_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_9_4_split_goal_1 : solver_entail_wit_9_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength e) by lia.
  specialize (PreH15 i ltac:(lia)) as [[Hbounds Hu] Hv].
  assert (Hd : Znth i e inhabitant = Znth i e (0, 0)).
  { apply Znth_indep. lia. }
  rewrite Hd in Hu, Hv.
  subst first.
  eapply complete_color_prefix_later_incident_step__complete_color_incident; try lia; try eassumption.
  unfold Incident. right. lia.
Qed.

Lemma proof_of_solver_entail_wit_9_4 : solver_entail_wit_9_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_9_4_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_9_5_split_goal_1 : solver_entail_wit_9_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength e) by lia.
  specialize (PreH14 i ltac:(lia)) as [[Hbounds Hu] Hv].
  assert (Hd : Znth i e inhabitant = Znth i e (0, 0)).
  { apply Znth_indep. lia. }
  rewrite Hd in Hu, Hv.
  subst first.
  eapply complete_color_prefix_nonincident_step__complete_color_nonincident; try lia; try eassumption.
  unfold Incident. intros [Hi0 | Hi0]; lia.
Qed.

Lemma proof_of_solver_entail_wit_9_5 : solver_entail_wit_9_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_9_5_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_9_6_split_goal_1 : solver_entail_wit_9_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength e) by lia.
  specialize (PreH14 i ltac:(lia)) as [[Hbounds Hu] Hv].
  assert (Hd : Znth i e inhabitant = Znth i e (0, 0)).
  { apply Znth_indep. lia. }
  rewrite Hd in Hu, Hv.
  subst first.
  eapply complete_color_prefix_nonincident_step__complete_color_nonincident; try lia; try eassumption.
  unfold Incident. intros [Hi0 | Hi0]; lia.
Qed.

Lemma proof_of_solver_entail_wit_9_6 : solver_entail_wit_9_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_9_6_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_10_1_split_goal_1 : solver_entail_wit_10_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = m) by lia.
  unfold Spec; simpl.
  eapply pivot_coloring_valid__final_pivot_two_color with (degrees := degrees) (pivot := pivot).
  - exact PreH14.
  - rewrite <- PreH10. exact PreH15.
  - lia.
  - exact PreH16.
  - rewrite <- PreH10, <- Hi. exact PreH19.
Qed.

Lemma proof_of_solver_entail_wit_10_1_split_goal_2 : solver_entail_wit_10_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PivotColorPrefix in PreH19.
  destruct PreH19 as [Hlen _]. lia.
Qed.

Lemma proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_10_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_10_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_10_2_split_goal_1 : solver_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = m) by lia.
  unfold Spec; simpl.
  eapply complete_coloring_valid__final_complete_three_color with (degrees := degrees) (first := first).
  - exact PreH13.
  - rewrite <- PreH9. exact PreH14.
  - rewrite <- PreH4. exact PreH15.
  - rewrite <- PreH9, <- Hi. exact PreH19.
Qed.

Lemma proof_of_solver_entail_wit_10_2_split_goal_2 : solver_entail_wit_10_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CompleteColorPrefix in PreH19.
  destruct PreH19 as [Hlen _]. lia.
Qed.

Lemma proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_10_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_10_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_10_3_split_goal_1 : solver_entail_wit_10_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = m) by lia.
  unfold Spec; simpl.
  eapply complete_coloring_valid__final_complete_three_color with (degrees := degrees) (first := first).
  - exact PreH13.
  - rewrite <- PreH9. exact PreH14.
  - rewrite <- PreH4. exact PreH15.
  - rewrite <- PreH9, <- Hi. exact PreH19.
Qed.

Lemma proof_of_solver_entail_wit_10_3_split_goal_2 : solver_entail_wit_10_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CompleteColorPrefix in PreH19.
  destruct PreH19 as [Hlen _]. lia.
Qed.

Lemma proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_10_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_10_3_split_goal_2.
Qed.

