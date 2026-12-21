From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P080_1316E_team_building_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P080_1316E_team_building_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_lib.
Local Open Scope sac.

Lemma proof_of_popcount_safety_wit_2_split_goal_1 : popcount_safety_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    pose proof (land_shiftr_one_bit__popcount v_2 0 ltac:(lia)) as Hbit;
    rewrite Z.shiftr_0_r in Hbit;
    rewrite Hbit;
    destruct (Z.testbit v_2 0); simpl; lia).
Qed.

Lemma proof_of_popcount_safety_wit_2_split_goal_2 : popcount_safety_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(
    pose proof (land_shiftr_one_bit__popcount v_2 0 ltac:(lia)) as Hbit;
    rewrite Z.shiftr_0_r in Hbit;
    rewrite Hbit;
    destruct (Z.testbit v_2 0); simpl; lia).
Qed.

Lemma proof_of_popcount_safety_wit_2 : popcount_safety_wit_2.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_popcount_safety_wit_2_split_goal_1 v v_2 c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_popcount_safety_wit_2_split_goal_2 v v_2 c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_popcount_entail_wit_1_split_goal_1 : popcount_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    unfold BitCountProgress;
    exists 0;
    rewrite Z.shiftr_0_r;
    simpl;
    lia).
Qed.

Lemma proof_of_popcount_entail_wit_1 : popcount_entail_wit_1.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_popcount_entail_wit_1_split_goal_1 v PreH1 PreH2) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_popcount_entail_wit_2_split_goal_1 : popcount_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    exact (bitcount_progress_step__popcount v v_2 c
      ltac:(lia) PreH8 PreH7)).
Qed.

Lemma proof_of_popcount_entail_wit_2_split_goal_2 : popcount_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(
    exact (bitcount_progress_step_bound__popcount v v_2 c
      ltac:(lia) PreH8 PreH7)).
Qed.

Lemma proof_of_popcount_entail_wit_2_split_goal_3 : popcount_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(
    pose proof (land_shiftr_one_bit__popcount v_2 0 ltac:(lia)) as Hbit;
    rewrite Z.shiftr_0_r in Hbit;
    rewrite Hbit;
    destruct (Z.testbit v_2 0); simpl; lia).
Qed.

Lemma proof_of_popcount_entail_wit_2_split_goal_4 : popcount_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(
    rewrite Z.shiftr_div_pow2 by lia;
    apply Z.div_lt_upper_bound; lia).
Qed.

Lemma proof_of_popcount_entail_wit_2_split_goal_5 : popcount_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(
    rewrite Z.shiftr_div_pow2 by lia;
    apply Z_div_nonneg_nonneg; lia).
Qed.

Lemma proof_of_popcount_entail_wit_2 : popcount_entail_wit_2.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_popcount_entail_wit_2_split_goal_1 v v_2 c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_popcount_entail_wit_2_split_goal_2 v v_2 c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_popcount_entail_wit_2_split_goal_3 v v_2 c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_popcount_entail_wit_2_split_goal_4 v v_2 c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_popcount_entail_wit_2_split_goal_5 v v_2 c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_popcount_return_wit_1_split_goal_1 : popcount_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    exact (bitcount_progress_finish__popcount v v_2 c
      ltac:(lia) PreH8 PreH7)).
Qed.

Lemma proof_of_popcount_return_wit_1 : popcount_return_wit_1.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_popcount_return_wit_1_split_goal_1 v v_2 c PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sift_people_entail_wit_1_split_goal_1 : sift_people_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  unfold PeopleSiftProgress, PeoplePermutation.
  repeat split; try reflexivity; try assumption.
  left. reflexivity.
Qed.

Lemma proof_of_sift_people_entail_wit_1 : sift_people_entail_wit_1.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_sift_people_entail_wit_1_split_goal_1 audience_values order_values n root hi PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sift_people_entail_wit_2_1_split_goal_1 : sift_people_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  unfold PeopleSelectedLargerChild.
  repeat split.
  - right. lia.
  - exact PreH2.
  - intros.
    replace (2 * root_2 + 1 + 1) with (2 * root_2 + 2) by lia.
    replace (2 * root_2 + 1 + 1) with (2 * root_2 + 2) in PreH1 by lia.
    lia.
  - intros.
    replace (2 * root_2 + 1 + 1) with (2 * root_2 + 2) by lia.
    apply Z.le_refl.
Qed.

Lemma proof_of_sift_people_entail_wit_2_1 : sift_people_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_sift_people_entail_wit_2_1_split_goal_1 audience_values order_values n root hi audience_now order_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sift_people_entail_wit_2_2_split_goal_1 : sift_people_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  unfold PeopleSelectedLargerChild.
  repeat split.
  - left. reflexivity.
  - exact PreH2.
  - intros. lia.
  - intros. lia.
Qed.

Lemma proof_of_sift_people_entail_wit_2_2 : sift_people_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_sift_people_entail_wit_2_2_split_goal_1 audience_values order_values n root hi audience_now order_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sift_people_entail_wit_2_3_split_goal_1 : sift_people_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  unfold PeopleSelectedLargerChild.
  repeat split.
  - left. reflexivity.
  - exact PreH3.
  - intros. lia.
  - intros.
    replace (2 * root_2 + 1 + 1) with (2 * root_2 + 2) in PreH1 by lia.
    lia.
Qed.

Lemma proof_of_sift_people_entail_wit_2_3 : sift_people_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_sift_people_entail_wit_2_3_split_goal_1 audience_values order_values n root hi audience_now order_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sift_people_entail_wit_3_split_goal_1 : sift_people_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  eapply people_sift_swap_preserves_progress__sift_transition_exit;
    eauto; lia.
Qed.

Lemma proof_of_sift_people_entail_wit_3_split_goal_2 : sift_people_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(intros).
  unfold PeopleSelectedLargerChild in PreH15.
  destruct PreH15 as [[-> | ->] _]; lia.
Qed.

Lemma proof_of_sift_people_entail_wit_3_split_goal_3 : sift_people_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(intros).
  repeat rewrite ListLib.Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_sift_people_entail_wit_3_split_goal_4 : sift_people_entail_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(intros).
  repeat rewrite ListLib.Zlength_replace_Znth.
  assumption.
Qed.

Lemma proof_of_sift_people_entail_wit_3 : sift_people_entail_wit_3.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_sift_people_entail_wit_3_split_goal_1 audience_values order_values n root hi audience_now order_now root_2 child PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_sift_people_entail_wit_3_split_goal_2 audience_values order_values n root hi audience_now order_now root_2 child PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_sift_people_entail_wit_3_split_goal_3 audience_values order_values n root hi audience_now order_now root_2 child PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_sift_people_entail_wit_3_split_goal_4 audience_values order_values n root hi audience_now order_now root_2 child PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sift_people_return_wit_1_split_goal_1 : sift_people_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  unfold PeopleSiftProgress in *.
  tauto.
Qed.

Lemma proof_of_sift_people_return_wit_1_split_goal_2 : sift_people_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  unfold PeopleSiftProgress in *.
  tauto.
Qed.

Lemma proof_of_sift_people_return_wit_1_split_goal_3 : sift_people_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  eapply people_sift_exit_restores_heap__sift_transition_exit.
  - eassumption.
  - right. eexists. split; [eassumption | lia].
Qed.

Lemma proof_of_sift_people_return_wit_1_split_goal_4 : sift_people_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  unfold PeopleSiftProgress in *.
  tauto.
Qed.

Lemma proof_of_sift_people_return_wit_1 : sift_people_return_wit_1.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_sift_people_return_wit_1_split_goal_1 audience_values order_values n root hi audience_now order_now root_2 child PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_sift_people_return_wit_1_split_goal_2 audience_values order_values n root hi audience_now order_now root_2 child PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_sift_people_return_wit_1_split_goal_3 audience_values order_values n root hi audience_now order_now root_2 child PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_sift_people_return_wit_1_split_goal_4 audience_values order_values n root hi audience_now order_now root_2 child PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sift_people_return_wit_2_split_goal_1 : sift_people_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  unfold PeopleSiftProgress in *.
  tauto.
Qed.

Lemma proof_of_sift_people_return_wit_2_split_goal_2 : sift_people_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  unfold PeopleSiftProgress in *.
  tauto.
Qed.

Lemma proof_of_sift_people_return_wit_2_split_goal_3 : sift_people_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  eapply people_sift_exit_restores_heap__sift_transition_exit.
  - eassumption.
  - left. lia.
Qed.

Lemma proof_of_sift_people_return_wit_2_split_goal_4 : sift_people_return_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  unfold PeopleSiftProgress in *.
  tauto.
Qed.

Lemma proof_of_sift_people_return_wit_2 : sift_people_return_wit_2.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_sift_people_return_wit_2_split_goal_1 audience_values order_values n root hi audience_now order_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_sift_people_return_wit_2_split_goal_2 audience_values order_values n root hi audience_now order_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_sift_people_return_wit_2_split_goal_3 audience_values order_values n root hi audience_now order_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_sift_people_return_wit_2_split_goal_4 audience_values order_values n root hi audience_now order_now root_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sort_people_safety_wit_1_split_goal_1 : sort_people_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (0 <= n ÷ 2) by (apply Z.quot_pos; lia).
  assert (n ÷ 2 <= n) by (apply Z.quot_le_upper_bound; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_sort_people_safety_wit_1_split_goal_2 : sort_people_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (0 <= n ÷ 2) by (apply Z.quot_pos; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_sort_people_safety_wit_1 : sort_people_safety_wit_1.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_sort_people_safety_wit_1_split_goal_1 audience_values order_values audience order n PreH1 PreH2 PreH3 PreH4) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_sort_people_safety_wit_1_split_goal_2 audience_values order_values audience order n PreH1 PreH2 PreH3 PreH4) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sort_people_entail_wit_1_split_goal_1 : sort_people_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  rewrite Z.quot_div_nonneg by lia.
  unfold PeopleHeapBuildState.
  split.
  - unfold PeoplePermutation. apply Permutation_refl.
  - unfold PeopleHeapParentsFrom.
    intros child Hchild Hparent.
    pose proof (Z.div_mod n 2 ltac:(lia)) as Hdiv_n.
    pose proof (Z.mod_pos_bound n 2 ltac:(lia)) as Hmod_n.
    pose proof (Z.div_mod (child - 1) 2 ltac:(lia)) as Hdiv_child.
    pose proof (Z.mod_pos_bound (child - 1) 2 ltac:(lia)) as Hmod_child.
    exfalso. lia.
Qed.

Lemma proof_of_sort_people_entail_wit_1_split_goal_2 : sort_people_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (0 <= n ÷ 2) by (apply Z.quot_pos; lia).
  lia.
Qed.

Lemma proof_of_sort_people_entail_wit_1 : sort_people_entail_wit_1.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_sort_people_entail_wit_1_split_goal_1 audience_values order_values n PreH1 PreH2 PreH3 PreH4) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_sort_people_entail_wit_1_split_goal_2 audience_values order_values n PreH1 PreH2 PreH3 PreH4) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sort_people_entail_wit_2_split_goal_1 : sort_people_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  unfold PeopleHeapBuildState in PreH10.
  destruct PreH10 as [_ Hparents].
  unfold PeopleHeapOrderedExceptAt, PeopleHeapParentsFrom in *.
  intros child Hchild Hlo Hneq.
  apply Hparents; try lia.
Qed.

Lemma proof_of_sort_people_entail_wit_2 : sort_people_entail_wit_2.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_sort_people_entail_wit_2_split_goal_1 audience_values order_values n audience_now order_now root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sort_people_entail_wit_3_split_goal_1 : sort_people_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  eapply people_heap_build_step__sort_build; eauto.
Qed.

Lemma proof_of_sort_people_entail_wit_3 : sort_people_entail_wit_3.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_sort_people_entail_wit_3_split_goal_1 audience_values order_values n audience_now order_now root audience_after order_after PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sort_people_entail_wit_4_split_goal_1 : sort_people_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  unfold PeopleHeapBuildState in PreH10.
  destruct PreH10 as [Hperm Hparents].
  unfold PeopleHeapSortState.
  repeat split.
  - exact Hperm.
  - replace root with (-1) in Hparents by lia.
    replace (-1 + 1) with 0 in Hparents by lia.
    exact Hparents.
  - replace (n - 1 + 1) with n by lia.
    rewrite <- PreH6.
    rewrite Zsublist_nil by lia.
    constructor.
  - intros left right Hleft Hright. lia.
Qed.

Lemma proof_of_sort_people_entail_wit_4 : sort_people_entail_wit_4.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_sort_people_entail_wit_4_split_goal_1 audience_values order_values n audience_now order_now root PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_sort_people_entail_wit_5_split_goal_1 : sort_people_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  now eapply people_heap_extract_cross__sort_extract_final; eauto; lia.
Qed.

Lemma proof_of_sort_people_entail_wit_5_split_goal_2 : sort_people_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  now eapply people_heap_extract_suffix__sort_extract_final; eauto; lia.
Qed.

Lemma proof_of_sort_people_entail_wit_5_split_goal_3 : sort_people_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  now eapply people_heap_extract_except__sort_extract_final; eauto; lia.
Qed.

Lemma proof_of_sort_people_entail_wit_5_split_goal_4 : sort_people_entail_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  destruct PreH10 as [Hparallel _].
  now eapply people_parallel_permutation_swap__sift_transition_exit; eauto; lia.
Qed.

Lemma proof_of_sort_people_entail_wit_5_split_goal_5 : sort_people_entail_wit_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  repeat rewrite Zlength_replace_Znth__sift_transition_exit.
  lia.
Qed.

Lemma proof_of_sort_people_entail_wit_5_split_goal_6 : sort_people_entail_wit_5_split_goal_6.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  repeat rewrite Zlength_replace_Znth__sift_transition_exit.
  lia.
Qed.

Lemma proof_of_sort_people_entail_wit_5 : sort_people_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_people_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_sort_people_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_sort_people_entail_wit_5_split_goal_3.
  - Goal_apply proof_of_sort_people_entail_wit_5_split_goal_4.
  - Goal_apply proof_of_sort_people_entail_wit_5_split_goal_5.
  - Goal_apply proof_of_sort_people_entail_wit_5_split_goal_6.
Qed.

Lemma proof_of_sort_people_entail_wit_6_split_goal_1 : sort_people_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  replace (hi - 1 + 1) with hi in PreH5 by lia.
  refine (people_heap_extract_step__sort_extract_final
    audience_values order_values audience_now order_now
    audience_after order_after n hi
    PreH11 PreH12 PreH1 PreH2 ltac:(lia)
    PreH15 PreH3 PreH4 PreH5 PreH17 _).
  intros left right Hleft Hright.
  apply PreH18; lia.
Qed.

Lemma proof_of_sort_people_entail_wit_6 : sort_people_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_people_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_sort_people_return_wit_1_split_goal_1 : sort_people_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  assert (hi = 0) as -> by lia.
  now eapply people_heap_sort_final__sort_extract_final; eauto; lia.
Qed.

Lemma proof_of_sort_people_return_wit_1_split_goal_2 : sort_people_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  destruct PreH10 as [Hparallel _].
  exact Hparallel.
Qed.

Lemma proof_of_sort_people_return_wit_1 : sort_people_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_people_return_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_people_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_sort_people_partial_solve_wit_1_pure_split_goal_1 : sort_people_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(eauto || lia).
  assert (n ÷ 2 <= n) by
    (apply Z.quot_le_upper_bound; lia).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_sort_people_partial_solve_wit_1_pure : sort_people_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_people_partial_solve_wit_1_pure_split_goal_1.
Qed.

Lemma proof_of_solver_safety_wit_1_split_goal_1 : solver_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ p <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_1_split_goal_2 : solver_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ p <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_1_split_goal_3 : solver_safety_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_1_split_goal_4 : solver_safety_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_1_split_goal_5 : solver_safety_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_1_split_goal_1 aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
  - Goal_apply (@proof_of_solver_safety_wit_1_split_goal_2 aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
  - Goal_apply (@proof_of_solver_safety_wit_1_split_goal_3 aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
  - Goal_apply (@proof_of_solver_safety_wit_1_split_goal_4 aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
  - Goal_apply (@proof_of_solver_safety_wit_1_split_goal_5 aud skill order_values audience order s n p k dp ndp audience_sorted order_sorted _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
Qed.

Lemma proof_of_solver_safety_wit_37_split_goal_1 : solver_safety_wit_37_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_37_split_goal_2 : solver_safety_wit_37_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_37_split_goal_3 : solver_safety_wit_37_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_37_split_goal_4 : solver_safety_wit_37_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_37_split_goal_5 : solver_safety_wit_37_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_37_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139).
  - Goal_apply (@proof_of_solver_safety_wit_37_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139).
  - Goal_apply (@proof_of_solver_safety_wit_37_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139).
  - Goal_apply (@proof_of_solver_safety_wit_37_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139).
  - Goal_apply (@proof_of_solver_safety_wit_37_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139).
Qed.

Lemma proof_of_solver_safety_wit_38_split_goal_1 : solver_safety_wit_38_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_38_split_goal_2 : solver_safety_wit_38_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_38_split_goal_3 : solver_safety_wit_38_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_38_split_goal_4 : solver_safety_wit_38_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_38_split_goal_5 : solver_safety_wit_38_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_38_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139).
  - Goal_apply (@proof_of_solver_safety_wit_38_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139).
  - Goal_apply (@proof_of_solver_safety_wit_38_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139).
  - Goal_apply (@proof_of_solver_safety_wit_38_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139).
  - Goal_apply (@proof_of_solver_safety_wit_38_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139).
Qed.

Lemma proof_of_solver_safety_wit_39_split_goal_1 : solver_safety_wit_39_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_39_split_goal_2 : solver_safety_wit_39_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_39_split_goal_3 : solver_safety_wit_39_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_39_split_goal_4 : solver_safety_wit_39_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_39_split_goal_5 : solver_safety_wit_39_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_39_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_39_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_39_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_39_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_39_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
Qed.

Lemma proof_of_solver_safety_wit_40_split_goal_1 : solver_safety_wit_40_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_40_split_goal_2 : solver_safety_wit_40_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_40_split_goal_3 : solver_safety_wit_40_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_40_split_goal_4 : solver_safety_wit_40_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_40_split_goal_5 : solver_safety_wit_40_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_40_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_40_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_40_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_40_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_40_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
Qed.

Lemma proof_of_solver_safety_wit_41_split_goal_1 : solver_safety_wit_41_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_41_split_goal_2 : solver_safety_wit_41_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_41_split_goal_3 : solver_safety_wit_41_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_41_split_goal_4 : solver_safety_wit_41_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_41_split_goal_5 : solver_safety_wit_41_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_41_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_41_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_41_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_41_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_41_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
Qed.

Lemma proof_of_solver_safety_wit_42_split_goal_1 : solver_safety_wit_42_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_42_split_goal_2 : solver_safety_wit_42_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_42_split_goal_3 : solver_safety_wit_42_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_42_split_goal_4 : solver_safety_wit_42_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_42_split_goal_5 : solver_safety_wit_42_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_42_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_42_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_42_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_42_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
  - Goal_apply (@proof_of_solver_safety_wit_42_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140).
Qed.

Lemma proof_of_solver_safety_wit_67_split_goal_1 : solver_safety_wit_67_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_67_split_goal_2 : solver_safety_wit_67_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_67_split_goal_3 : solver_safety_wit_67_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_67_split_goal_4 : solver_safety_wit_67_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_67_split_goal_5 : solver_safety_wit_67_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_67 : solver_safety_wit_67.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_67_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_67_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_67_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_67_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_67_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
Qed.

Lemma proof_of_solver_safety_wit_69_split_goal_1 : solver_safety_wit_69_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_69_split_goal_2 : solver_safety_wit_69_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_69_split_goal_3 : solver_safety_wit_69_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_69_split_goal_4 : solver_safety_wit_69_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_69_split_goal_5 : solver_safety_wit_69_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_69 : solver_safety_wit_69.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_69_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_69_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_69_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_69_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_69_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
Qed.

Lemma proof_of_solver_safety_wit_71_split_goal_1 : solver_safety_wit_71_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_71_split_goal_2 : solver_safety_wit_71_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_71_split_goal_3 : solver_safety_wit_71_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_71_split_goal_4 : solver_safety_wit_71_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_71_split_goal_5 : solver_safety_wit_71_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_71 : solver_safety_wit_71.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_71_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_71_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_71_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_71_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_71_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
Qed.

Lemma proof_of_solver_safety_wit_73_split_goal_1 : solver_safety_wit_73_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_73_split_goal_2 : solver_safety_wit_73_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_73_split_goal_3 : solver_safety_wit_73_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_73_split_goal_4 : solver_safety_wit_73_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_73_split_goal_5 : solver_safety_wit_73_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_73 : solver_safety_wit_73.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_73_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_73_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_73_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_73_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
  - Goal_apply (@proof_of_solver_safety_wit_73_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155).
Qed.

Lemma proof_of_solver_safety_wit_75_split_goal_1 : solver_safety_wit_75_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_75_split_goal_2 : solver_safety_wit_75_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_75_split_goal_3 : solver_safety_wit_75_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_75_split_goal_4 : solver_safety_wit_75_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_75_split_goal_5 : solver_safety_wit_75_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_75 : solver_safety_wit_75.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_75_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154).
  - Goal_apply (@proof_of_solver_safety_wit_75_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154).
  - Goal_apply (@proof_of_solver_safety_wit_75_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154).
  - Goal_apply (@proof_of_solver_safety_wit_75_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154).
  - Goal_apply (@proof_of_solver_safety_wit_75_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154).
Qed.

Lemma proof_of_solver_safety_wit_77_split_goal_1 : solver_safety_wit_77_split_goal_1.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_77_split_goal_2 : solver_safety_wit_77_split_goal_2.
Proof.
  LLM_pre_process ltac:(auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  assert (Hpow : 0 <= 2 ^ j <= 128).
  { split.
    - apply Z.pow_nonneg. lia.
    - change 128 with (2 ^ 7).
      apply Z.pow_le_mono_r; lia. }
  lia.
Qed.

Lemma proof_of_solver_safety_wit_77_split_goal_3 : solver_safety_wit_77_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_77_split_goal_4 : solver_safety_wit_77_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_77_split_goal_5 : solver_safety_wit_77_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_77 : solver_safety_wit_77.
Proof.
  aggressive_pre_process.
  - Goal_apply (@proof_of_solver_safety_wit_77_split_goal_1 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154).
  - Goal_apply (@proof_of_solver_safety_wit_77_split_goal_2 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154).
  - Goal_apply (@proof_of_solver_safety_wit_77_split_goal_3 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154).
  - Goal_apply (@proof_of_solver_safety_wit_77_split_goal_4 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154).
  - Goal_apply (@proof_of_solver_safety_wit_77_split_goal_5 aud skill order_values audience order s n p k dp ndp aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (people_order_bounds__solver_setup aud order_values audience_after
    order_after n); eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (people_audience_bounds__solver_setup aud order_values audience_after
    order_after n); eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_3 : solver_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (sorted_people_state_intro__solver_setup aud order_values
    audience_after order_after n); eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_4 : solver_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply (skill_concat_length_from_pre__solver_setup aud skill k n
    p (inhabitant : list Z)); eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_1_split_goal_1 aud skill order_values n p k audience_after order_after _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hinstantiated. Goal_apply Hinstantiated.
  pose proof (@proof_of_solver_entail_wit_1_split_goal_2 aud skill order_values n p k audience_after order_after _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hinstantiated. Goal_apply Hinstantiated.
  pose proof (@proof_of_solver_entail_wit_1_split_goal_3 aud skill order_values n p k audience_after order_after _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hinstantiated. Goal_apply Hinstantiated.
  pose proof (@proof_of_solver_entail_wit_1_split_goal_4 aud skill order_values n p k audience_after order_after _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (Int64Array.full_shape_to_full dp 128).
  Intros dp_values.
  prop_apply_p (Int64Array.full_Zlength dp 128 dp_values).
  Intros_p Hdp_length.
  assert (Hempty : AllTeamNegInf (sublist 0 0 dp_values)).
  { unfold AllTeamNegInf. rewrite Zsublist_nil by lia. constructor. }
  assert (Hp_cases :
    p = 1 \/ p = 2 \/ p = 3 \/ p = 4 \/
    p = 5 \/ p = 6 \/ p = 7) by lia.
  destruct Hp_cases as
    [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]];
    Exists audience_sorted order_sorted dp_values;
    split_pure_spatial.
  all: try (repeat cancel).
  all: split_pures; dump_pre_spatial;
    try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (-(Z.shiftl 1 60)) with TeamNegInf.
  2: { unfold TeamNegInf. rewrite Z.shiftl_1_l. reflexivity. }
  eapply all_team_neg_inf_replace_extend__solver_setup; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite ListLib.Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_3_split_goal_1 aud skill order_values n p k audience_sorted order_sorted dp_values full_2 m _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25) as Hinstantiated. Goal_apply Hinstantiated.
  pose proof (@proof_of_solver_entail_wit_3_split_goal_2 aud skill order_values n p k audience_sorted order_sorted dp_values full_2 m _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (m = full_2) by lia. subst m.
  rewrite Z.shiftl_1_l in *.
  eapply (bounded_team_dp_zero_bounds__solver_setup dp_values p full_2);
    eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (m = full_2) by lia. subst m.
  rewrite Z.shiftl_1_l in *.
  eapply (bounded_team_dp_base_zero__solver_setup aud skill order_sorted
    p k dp_values full_2); eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_3 : solver_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite ListLib.Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_4_split_goal_1 aud skill order_values n p k audience_sorted order_sorted dp_values full_2 m _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25) as Hinstantiated. Goal_apply Hinstantiated.
  pose proof (@proof_of_solver_entail_wit_4_split_goal_2 aud skill order_values n p k audience_sorted order_sorted dp_values full_2 m _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25) as Hinstantiated. Goal_apply Hinstantiated.
  pose proof (@proof_of_solver_entail_wit_4_split_goal_3 aud skill order_values n p k audience_sorted order_sorted dp_values full_2 m _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (Int64Array.full_shape_to_full ndp 128).
  Intros ndp_values.
  prop_apply_p (Int64Array.full_Zlength ndp 128 ndp_values).
  Intros_p Hndp_length.
  assert (Hempty : AllTeamNegInf (sublist 0 0 ndp_values)).
  { unfold AllTeamNegInf. rewrite Zsublist_nil by lia. constructor. }
  Exists aud audience_sorted order_sorted dp_values ndp_values.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_1 : solver_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (-(Z.shiftl 1 60)) with TeamNegInf.
  2: { unfold TeamNegInf. rewrite Z.shiftl_1_l. reflexivity. }
  eapply all_team_neg_inf_replace_extend__solver_setup; eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_2 : solver_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite ListLib.Zlength_replace_Znth; lia.
Qed.

Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_7_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31) as Hinstantiated. Goal_apply Hinstantiated.
  pose proof (@proof_of_solver_entail_wit_7_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_1 : solver_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    specialize (PreH31 q ltac:(lia));
    pose proof (all_team_neg_inf_Znth__solver_row_start
      ndp_values m q 0 ltac:(lia) ltac:(lia) PreH26) as Hneg;
    unfold TeamNegInf in Hneg;
    lia).
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_2 : solver_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(
    change (TeamNextRowProgress audience_sorted order_sorted skill
      p k i dp_values ndp_values 0);
    eapply team_next_row_empty__solver_row_start with (hi := m);
    [lia | rewrite Z.shiftl_1_l in PreH14; lia | lia | exact PreH26]).
Qed.











Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_8_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_8_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31) as Hinstantiated. Goal_apply Hinstantiated.
Qed.











Lemma proof_of_solver_entail_wit_11_1_split_goal_1 : solver_entail_wit_11_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q m) as [-> | Hne].
  - rewrite Znth_replace_Znth_Same by
      (rewrite ?ListLib.Zlength_replace_Znth; lia).
    specialize (PreH60 m ltac:(lia)).
    pose proof (PreH56 rank ltac:(lia)) as Hrank_bounds.
    assert (Haud_input : forall chosen,
      ProcessedPerson order_sorted i chosen ->
      0 <= Znth chosen aud_input 0 <= 1000000000).
    {
      intros chosen [step [Hstep ->]].
      unfold SortedPeopleState in PreH53.
      destruct PreH53 as [Haudlen [Horderlen [Hperm [Hinc Hmap]]]].
      specialize (Hmap (Zlength order_sorted - 1 - step) ltac:(lia)).
      specialize (PreH56 (Zlength order_sorted - 1 - step) ltac:(lia)).
      destruct Hmap as [_ Hvalue]. rewrite <- Hvalue. lia.
    }
    assert (Hdpupper_raw :
      Znth m dp_values TeamNegInf <= i * 1000000000).
    {
      eapply (bounded_dp_live_value_upper__solver_role_init
        n p k aud_input (inhabitant : list Z) skill order_sorted i
        dp_values m); try eassumption; try lia.
      - rewrite <- Z.shiftl_1_l. lia.
      - intros idx Hidx. specialize (PreH59 idx Hidx). lia.
      - unfold TeamNegInf.
        rewrite (Znth_indep dp_values m (- 2 ^ 60) 0) by lia.
        rewrite <- Z.shiftl_1_l. exact PreH7.
    }
    assert (Hdpupper : Znth m dp_values 0 <= i * 1000000000).
    { rewrite <- (Znth_indep dp_values m TeamNegInf 0) by lia.
      exact Hdpupper_raw. }
    lia.
  - repeat rewrite Znth_replace_Znth_Diff by
      (rewrite ?ListLib.Zlength_replace_Znth; lia).
    apply PreH60. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_2 : solver_entail_wit_11_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite replace_Znth_overwrite__solver_role_init.
  pose proof (PreH56 (n - 1 - i) ltac:(split; lia)) as Haudience.
  eapply bounded_team_role_update_init__solver_role_init
    with (used := retval); try eassumption.
  - rewrite <- Z.shiftl_1_l. lia.
  - rewrite <- Z.shiftl_1_l. lia.
  - unfold TeamNegInf.
    rewrite (Znth_indep dp_values m (- 2 ^ 60) 0) by lia.
    rewrite <- Z.shiftl_1_l. exact PreH7.
  - rewrite (Znth_indep ndp_values m TeamNegInf 0) by lia.
    lia.
  - left. repeat split; try lia.
    + rewrite (Znth_indep dp_values m TeamNegInf 0) by lia. lia.
    + repeat rewrite (Znth_indep dp_values m TeamNegInf 0) by lia.
      rewrite PreH34. reflexivity.
    + right. rewrite (Znth_indep dp_values m TeamNegInf 0) by lia.
      rewrite PreH34. reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_11_1_split_goal_3 : solver_entail_wit_11_1_split_goal_3.
Proof. LLM_pre_process ltac:(lia).
  repeat rewrite ListLib.Zlength_replace_Znth. assumption.
Qed.













Lemma proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_11_1_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_11_1_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_11_1_split_goal_3 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_1 : solver_entail_wit_11_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q m) as [-> | Hne].
  - rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH60 m ltac:(lia)).
    pose proof (PreH56 rank ltac:(lia)) as Hrank_bounds.
    assert (Haud_input : forall chosen,
      ProcessedPerson order_sorted i chosen ->
      0 <= Znth chosen aud_input 0 <= 1000000000).
    {
      intros chosen [step [Hstep ->]].
      unfold SortedPeopleState in PreH53.
      destruct PreH53 as [Haudlen [Horderlen [Hperm [Hinc Hmap]]]].
      specialize (Hmap (Zlength order_sorted - 1 - step) ltac:(lia)).
      specialize (PreH56 (Zlength order_sorted - 1 - step) ltac:(lia)).
      destruct Hmap as [_ Hvalue]. rewrite <- Hvalue. lia.
    }
    assert (Hdpupper_raw :
      Znth m dp_values TeamNegInf <= i * 1000000000).
    {
      eapply (bounded_dp_live_value_upper__solver_role_init
        n p k aud_input (inhabitant : list Z) skill order_sorted i
        dp_values m); try eassumption; try lia.
      - rewrite <- Z.shiftl_1_l. lia.
      - intros idx Hidx. specialize (PreH59 idx Hidx). lia.
      - unfold TeamNegInf.
        rewrite (Znth_indep dp_values m (- 2 ^ 60) 0) by lia.
        rewrite <- Z.shiftl_1_l. exact PreH7.
    }
    assert (Hdpupper : Znth m dp_values 0 <= i * 1000000000).
    { rewrite <- (Znth_indep dp_values m TeamNegInf 0) by lia.
      exact Hdpupper_raw. }
    lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply PreH60. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_2 : solver_entail_wit_11_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH56 (n - 1 - i) ltac:(split; lia)) as Haudience.
  eapply bounded_team_role_update_init__solver_role_init
    with (used := retval); try eassumption.
  - rewrite <- Z.shiftl_1_l. lia.
  - rewrite <- Z.shiftl_1_l. lia.
  - unfold TeamNegInf.
    rewrite (Znth_indep dp_values m (- 2 ^ 60) 0) by lia.
    rewrite <- Z.shiftl_1_l. exact PreH7.
  - rewrite (Znth_indep ndp_values m TeamNegInf 0) by lia.
    rewrite <- PreH44. lia.
  - left. repeat split; try lia.
    + rewrite (Znth_indep dp_values m TeamNegInf 0) by lia. lia.
    + repeat rewrite (Znth_indep dp_values m TeamNegInf 0) by lia.
      rewrite PreH34. reflexivity.
    + right. rewrite (Znth_indep dp_values m TeamNegInf 0) by lia.
      rewrite PreH34. reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_11_2_split_goal_3 : solver_entail_wit_11_2_split_goal_3.
Proof. LLM_pre_process ltac:(lia).
  repeat rewrite ListLib.Zlength_replace_Znth. assumption.
Qed.













Lemma proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_11_2_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_11_2_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_11_2_split_goal_3 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_11_3_split_goal_1 : solver_entail_wit_11_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q m) as [-> | Hne].
  - rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH60 m ltac:(lia)). lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply PreH60. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_3_split_goal_2 : solver_entail_wit_11_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Znth_replace_Znth_Same in PreH1 by lia.
  rewrite PreH44 in PreH1.
  eapply bounded_team_role_update_init__solver_role_init
    with (used := retval); try eassumption.
  - rewrite <- Z.shiftl_1_l. lia.
  - rewrite <- Z.shiftl_1_l. lia.
  - unfold TeamNegInf.
    rewrite (Znth_indep dp_values m (- 2 ^ 60) 0) by lia.
    rewrite <- Z.shiftl_1_l. exact PreH7.
  - rewrite (Znth_indep ndp_values m TeamNegInf 0) by lia. lia.
  - left. repeat split; try lia.
    + rewrite (Znth_indep dp_values m TeamNegInf 0) by lia. lia.
    + repeat rewrite (Znth_indep dp_values m TeamNegInf 0) by lia.
      rewrite PreH34. lia.
    + left. rewrite (Znth_indep dp_values m TeamNegInf 0) by lia.
      reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_11_3_split_goal_3 : solver_entail_wit_11_3_split_goal_3.
Proof. LLM_pre_process ltac:(lia).
  repeat rewrite ListLib.Zlength_replace_Znth. assumption.
Qed.













Lemma proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_11_3_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_11_3_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_11_3_split_goal_3 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_11_4_split_goal_1 : solver_entail_wit_11_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite PreH44 in PreH1.
  pose proof (PreH60 m ltac:(split; lia)) as Hbounds.
  eapply bounded_team_role_update_init_skip__solver_role_init
    with (used := retval); try eassumption.
  - rewrite <- Z.shiftl_1_l. lia.
  - unfold TeamNegInf.
    rewrite (Znth_indep dp_values m (- 2 ^ 60) 0) by lia. lia.
  - unfold TeamNegInf.
    rewrite (Znth_indep dp_values m (- 2 ^ 60) 0) by lia.
    rewrite <- Z.shiftl_1_l. exact PreH7.
  - left. repeat split; try lia.
    + rewrite (Znth_indep dp_values m TeamNegInf 0) by lia.
      rewrite (Znth_indep ndp_values m TeamNegInf 0) by lia. lia.
    + rewrite (Znth_indep dp_values m TeamNegInf 0) by lia.
      rewrite (Znth_indep ndp_values m TeamNegInf 0) by lia.
      rewrite PreH34. lia.
Qed.











Lemma proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4.
Proof.
  aggressive_pre_process.
  Goal_apply (@proof_of_solver_entail_wit_11_4_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60).
Qed.

Lemma proof_of_solver_entail_wit_11_5_split_goal_1 : solver_entail_wit_11_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q m) as [-> | Hne].
  - rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH59 m ltac:(lia)). lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply PreH59. lia.
Qed.

Lemma proof_of_solver_entail_wit_11_5_split_goal_2 : solver_entail_wit_11_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  eapply bounded_team_role_update_init__solver_role_init
    with (used := retval); try eassumption.
  - rewrite <- Z.shiftl_1_l. lia.
  - rewrite <- Z.shiftl_1_l. lia.
  - unfold TeamNegInf.
    rewrite (Znth_indep dp_values m (- 2 ^ 60) 0) by lia.
    rewrite <- Z.shiftl_1_l. exact PreH6.
  - rewrite (Znth_indep ndp_values m TeamNegInf 0) by lia. lia.
  - right. split; try lia.
    rewrite (Znth_indep dp_values m TeamNegInf 0) by lia. reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_11_5_split_goal_3 : solver_entail_wit_11_5_split_goal_3.
Proof. LLM_pre_process ltac:(lia).
  repeat rewrite ListLib.Zlength_replace_Znth. assumption.
Qed.













Lemma proof_of_solver_entail_wit_11_5 : solver_entail_wit_11_5.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_11_5_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_11_5_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_11_5_split_goal_3 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_11_6_split_goal_1 : solver_entail_wit_11_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (PreH59 m ltac:(split; lia)) as Hbounds.
  eapply bounded_team_role_update_init_skip__solver_role_init
    with (used := retval); try eassumption.
  - rewrite <- Z.shiftl_1_l. lia.
  - unfold TeamNegInf.
    rewrite (Znth_indep dp_values m (- 2 ^ 60) 0) by lia. lia.
  - unfold TeamNegInf.
    rewrite (Znth_indep dp_values m (- 2 ^ 60) 0) by lia.
    rewrite <- Z.shiftl_1_l. exact PreH6.
  - right. split; try lia.
    rewrite (Znth_indep dp_values m TeamNegInf 0) by lia.
    rewrite (Znth_indep ndp_values m TeamNegInf 0) by lia. lia.
Qed.











Lemma proof_of_solver_entail_wit_11_6 : solver_entail_wit_11_6.
Proof.
  aggressive_pre_process.
  Goal_apply (@proof_of_solver_entail_wit_11_6_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59).
Qed.











Lemma proof_of_solver_entail_wit_13_1_split_goal_1 : solver_entail_wit_13_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia ||
    (eapply flattened_role_index_bounds__solver_role_index; lia)).
Qed.

Lemma proof_of_solver_entail_wit_13_1 : solver_entail_wit_13_1.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_13_1_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_13_2_split_goal_1 : solver_entail_wit_13_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia ||
    (eapply flattened_role_index_bounds__solver_role_index; lia)).
Qed.

Lemma proof_of_solver_entail_wit_13_2 : solver_entail_wit_13_2.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_13_2_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_13_3_split_goal_1 : solver_entail_wit_13_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia ||
    (eapply flattened_role_index_bounds__solver_role_index; lia)).
Qed.

Lemma proof_of_solver_entail_wit_13_3 : solver_entail_wit_13_3.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_13_3_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_13_4_split_goal_1 : solver_entail_wit_13_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia ||
    (eapply flattened_role_index_bounds__solver_role_index; lia)).
Qed.

Lemma proof_of_solver_entail_wit_13_4 : solver_entail_wit_13_4.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_13_4_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_13_5_split_goal_1 : solver_entail_wit_13_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia ||
    (eapply flattened_role_index_bounds__solver_role_index; lia)).
Qed.

Lemma proof_of_solver_entail_wit_13_5 : solver_entail_wit_13_5.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_13_5_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_13_6_split_goal_1 : solver_entail_wit_13_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia ||
    (eapply flattened_role_index_bounds__solver_role_index; lia)).
Qed.

Lemma proof_of_solver_entail_wit_13_6 : solver_entail_wit_13_6.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_13_6_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_1 : solver_entail_wit_14_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_2 : solver_entail_wit_14_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_14_1_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_14_1_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_1 : solver_entail_wit_14_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_2 : solver_entail_wit_14_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_14_2_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_14_2_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_14_3_split_goal_1 : solver_entail_wit_14_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_3_split_goal_2 : solver_entail_wit_14_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_14_3_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_14_3_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_14_4_split_goal_1 : solver_entail_wit_14_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_4_split_goal_2 : solver_entail_wit_14_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_4 : solver_entail_wit_14_4.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_14_4_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_14_4_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_14_5_split_goal_1 : solver_entail_wit_14_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_5_split_goal_2 : solver_entail_wit_14_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_5 : solver_entail_wit_14_5.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_14_5_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_14_5_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_14_6_split_goal_1 : solver_entail_wit_14_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_6_split_goal_2 : solver_entail_wit_14_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l.
  pose proof (mask_set_bit_bounds__solver_role_index
    m_2 j p ltac:(lia) ltac:(lia)) as Hmask.
  rewrite !Z.shiftl_1_l in Hmask.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_6 : solver_entail_wit_14_6.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_14_6_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_14_6_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_15_1_split_goal_1 : solver_entail_wit_15_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = p) as -> by lia.
  apply bounded_team_source_close__solver_source_close.
  - lia.
  - exact PreH38.
Qed.

Lemma proof_of_solver_entail_wit_15_1_split_goal_2 : solver_entail_wit_15_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite <- PreH110.
  exact PreH111.
Qed.

Lemma proof_of_solver_entail_wit_15_1 : solver_entail_wit_15_1.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_15_1_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_15_1_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_15_2_split_goal_1 : solver_entail_wit_15_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = p) as -> by lia.
  apply bounded_team_source_close__solver_source_close.
  - lia.
  - exact PreH38.
Qed.

Lemma proof_of_solver_entail_wit_15_2_split_goal_2 : solver_entail_wit_15_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite <- PreH110.
  exact PreH111.
Qed.

Lemma proof_of_solver_entail_wit_15_2 : solver_entail_wit_15_2.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_15_2_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_15_2_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_15_3_split_goal_1 : solver_entail_wit_15_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = p) as -> by lia.
  apply bounded_team_source_close__solver_source_close.
  - lia.
  - exact PreH38.
Qed.

Lemma proof_of_solver_entail_wit_15_3_split_goal_2 : solver_entail_wit_15_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite <- PreH110.
  exact PreH111.
Qed.

Lemma proof_of_solver_entail_wit_15_3 : solver_entail_wit_15_3.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_15_3_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_15_3_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_15_4_split_goal_1 : solver_entail_wit_15_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = p) as -> by lia.
  apply bounded_team_source_close__solver_source_close.
  - lia.
  - exact PreH38.
Qed.

Lemma proof_of_solver_entail_wit_15_4_split_goal_2 : solver_entail_wit_15_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite <- PreH110.
  exact PreH111.
Qed.

Lemma proof_of_solver_entail_wit_15_4 : solver_entail_wit_15_4.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_15_4_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_15_4_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_15_5_split_goal_1 : solver_entail_wit_15_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = p) as -> by lia.
  apply bounded_team_source_close__solver_source_close.
  - lia.
  - exact PreH38.
Qed.

Lemma proof_of_solver_entail_wit_15_5_split_goal_2 : solver_entail_wit_15_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite <- PreH109.
  exact PreH110.
Qed.

Lemma proof_of_solver_entail_wit_15_5 : solver_entail_wit_15_5.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_15_5_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_15_5_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_15_6_split_goal_1 : solver_entail_wit_15_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = p) as -> by lia.
  apply bounded_team_source_close__solver_source_close.
  - lia.
  - exact PreH38.
Qed.

Lemma proof_of_solver_entail_wit_15_6_split_goal_2 : solver_entail_wit_15_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite <- PreH109.
  exact PreH110.
Qed.

Lemma proof_of_solver_entail_wit_15_6 : solver_entail_wit_15_6.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_15_6_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_15_6_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_15_7_split_goal_1 : solver_entail_wit_15_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmneg : Znth m dp_values TeamNegInf = TeamNegInf).
  {
    rewrite (Znth_indep dp_values m TeamNegInf 0) by lia.
    unfold TeamNegInf.
    rewrite Z.shiftl_1_l in PreH1.
    exact PreH1.
  }
  eapply bounded_team_source_skip__solver_source_close.
  - exact Hmneg.
  - exact PreH49.
Qed.

Lemma proof_of_solver_entail_wit_15_7 : solver_entail_wit_15_7.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_15_7_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_1_split_goal_1 : solver_entail_wit_16_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH67 q H) as Hq.
  destruct (Z.eq_dec q (Z.lor m_2 (Z.shiftl 1 j))) as [Heq|Hne].
  - subst q. rewrite Znth_replace_Znth_Same by lia.
    pose proof (PreH67 m_2 ltac:(lia)) as Hsource.
    pose proof (PreH66 (person_2 * p + j) ltac:(lia)) as Hskill.
    assert (Haud_input : forall chosen,
      ProcessedPerson order_sorted_3 i_2 chosen ->
      0 <= Znth chosen aud_input 0 <= 1000000000).
    {
      intros chosen [step [Hstep ->]].
      unfold SortedPeopleState in PreH60.
      destruct PreH60 as [Haudlen [Horderlen [Hperm [Hinc Hmap]]]].
      specialize (Hmap (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      specialize (PreH63 (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      destruct Hmap as [_ Hvalue]. rewrite <- Hvalue. lia.
    }
    assert (Hdpupper_raw :
      Znth m_2 dp_values_3 TeamNegInf <= i_2 * 1000000000).
    {
      eapply (bounded_dp_live_value_upper__solver_role_init
        n p k aud_input (inhabitant : list Z) skill order_sorted_3 i_2
        dp_values_3 m_2); try eassumption; try lia.
      - rewrite <- Z.shiftl_1_l. lia.
      - intros idx Hidx. specialize (PreH66 idx Hidx). lia.
      - unfold TeamNegInf.
        rewrite (Znth_indep dp_values_3 m_2 (- 2 ^ 60) 0) by lia.
        exact PreH50.
    }
    assert (Hdpupper : Znth m_2 dp_values_3 0 <= i_2 * 1000000000).
    { rewrite <- (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
      exact Hdpupper_raw. }
    lia.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hq.
Qed.

Lemma proof_of_solver_entail_wit_16_1_split_goal_2 : solver_entail_wit_16_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l in *.
  assert (Hbit : Z.testbit m_2 j = false).
  {
    assert (Hlandbit :
      Z.testbit (Z.land m_2 (2 ^ j)) j = false).
    { rewrite PreH24, Z.testbit_0_l. reflexivity. }
    rewrite Z.land_spec in Hlandbit.
    assert (Hsinglebit : Z.testbit (2 ^ j) j = true).
    {
      rewrite <- Z.shiftl_1_l.
      rewrite Z.shiftl_spec by lia.
      replace (j - j) with 0 by lia. reflexivity.
    }
    rewrite Hsinglebit, Bool.andb_true_r in Hlandbit. exact Hlandbit.
  }
  pose proof PreH59 as Hpre.
  unfold Pre in Hpre.
  destruct Hpre as
    [Hskill_aud [width [Hwidth_k [Hskill_aud' Hrows]]]].
  assert (Hskill_len : Zlength skill = n) by lia.
  assert (Hrow0 : Zlength (Znth 0 skill inhabitant) = width).
  {
    apply (Forall_Znth_local__solver_role_update_b
      _ inhabitant skill Hrows).
    rewrite Hskill_len. lia.
  }
  assert (Hwidth_eq : width = p) by lia.
  assert (Hrow_lengths : forall r,
    0 <= r < Zlength skill ->
    Zlength (Znth r skill (@nil Z)) = p).
  {
    intros r Hr.
    pose proof (Forall_Znth_local__solver_role_update_b
      _ (@nil Z) skill Hrows r Hr) as Hrlen.
    rewrite Hwidth_eq in Hrlen. exact Hrlen.
  }
  assert (Hperson_index :
    Znth (Zlength order_sorted_3 - 1 - i_2) order_sorted_3 0 = person_2).
  {
    rewrite PreH55, <- PreH40. symmetry. exact PreH43.
  }
  assert (Hflat :
    Znth (person_2 * p + j) (concat skill) 0 =
    Znth j
      (Znth (Znth (Zlength order_sorted_3 - 1 - i_2)
        order_sorted_3 0) skill (@nil Z)) 0).
  {
    rewrite Hperson_index.
    apply Znth_concat_uniform__solver_role_update_b.
    - rewrite Hskill_len. lia.
    - exact Hrow_lengths.
    - lia.
  }
  eapply bounded_team_role_update_write__solver_role_update_a.
  - lia.
  - reflexivity.
  - exact Hbit.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    rewrite <- Hflat. reflexivity.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    unfold TeamNegInf. exact PreH50.
  - lia.
  - lia.
  - rewrite (Znth_indep ndp_values_3 (Z.lor m_2 (2 ^ j))
      TeamNegInf 0) by lia.
    lia.
  - exact PreH62.
Qed.

Lemma proof_of_solver_entail_wit_16_1_split_goal_3 : solver_entail_wit_16_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite ListLib.Zlength_replace_Znth.
  exact PreH58.
Qed.



Lemma proof_of_solver_entail_wit_16_1 : solver_entail_wit_16_1.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_16_1_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_1_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_1_split_goal_3 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_2_split_goal_1 : solver_entail_wit_16_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH67 q H) as Hq.
  destruct (Z.eq_dec q (Z.lor m_2 (Z.shiftl 1 j))) as [Heq|Hne].
  - subst q. rewrite Znth_replace_Znth_Same by lia.
    pose proof (PreH67 m_2 ltac:(lia)) as Hsource.
    pose proof (PreH66 (person_2 * p + j) ltac:(lia)) as Hskill.
    assert (Haud_input : forall chosen,
      ProcessedPerson order_sorted_3 i_2 chosen ->
      0 <= Znth chosen aud_input 0 <= 1000000000).
    {
      intros chosen [step [Hstep ->]].
      unfold SortedPeopleState in PreH60.
      destruct PreH60 as [Haudlen [Horderlen [Hperm [Hinc Hmap]]]].
      specialize (Hmap (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      specialize (PreH63 (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      destruct Hmap as [_ Hvalue]. rewrite <- Hvalue. lia.
    }
    assert (Hdpupper_raw :
      Znth m_2 dp_values_3 TeamNegInf <= i_2 * 1000000000).
    {
      eapply (bounded_dp_live_value_upper__solver_role_init
        n p k aud_input (inhabitant : list Z) skill order_sorted_3 i_2
        dp_values_3 m_2); try eassumption; try lia.
      - rewrite <- Z.shiftl_1_l. lia.
      - intros idx Hidx. specialize (PreH66 idx Hidx). lia.
      - unfold TeamNegInf.
        rewrite (Znth_indep dp_values_3 m_2 (- 2 ^ 60) 0) by lia.
        exact PreH50.
    }
    assert (Hdpupper : Znth m_2 dp_values_3 0 <= i_2 * 1000000000).
    { rewrite <- (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
      exact Hdpupper_raw. }
    lia.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hq.
Qed.

Lemma proof_of_solver_entail_wit_16_2_split_goal_2 : solver_entail_wit_16_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l in *.
  assert (Hbit : Z.testbit m_2 j = false).
  {
    assert (Hlandbit :
      Z.testbit (Z.land m_2 (2 ^ j)) j = false).
    { rewrite PreH24, Z.testbit_0_l. reflexivity. }
    rewrite Z.land_spec in Hlandbit.
    assert (Hsinglebit : Z.testbit (2 ^ j) j = true).
    {
      rewrite <- Z.shiftl_1_l.
      rewrite Z.shiftl_spec by lia.
      replace (j - j) with 0 by lia. reflexivity.
    }
    rewrite Hsinglebit, Bool.andb_true_r in Hlandbit. exact Hlandbit.
  }
  pose proof PreH59 as Hpre.
  unfold Pre in Hpre.
  destruct Hpre as
    [Hskill_aud [width [Hwidth_k [Hskill_aud' Hrows]]]].
  assert (Hskill_len : Zlength skill = n) by lia.
  assert (Hrow0 : Zlength (Znth 0 skill inhabitant) = width).
  {
    apply (Forall_Znth_local__solver_role_update_b
      _ inhabitant skill Hrows).
    rewrite Hskill_len. lia.
  }
  assert (Hwidth_eq : width = p) by lia.
  assert (Hrow_lengths : forall r,
    0 <= r < Zlength skill ->
    Zlength (Znth r skill (@nil Z)) = p).
  {
    intros r Hr.
    pose proof (Forall_Znth_local__solver_role_update_b
      _ (@nil Z) skill Hrows r Hr) as Hrlen.
    rewrite Hwidth_eq in Hrlen. exact Hrlen.
  }
  assert (Hperson_index :
    Znth (Zlength order_sorted_3 - 1 - i_2) order_sorted_3 0 = person_2).
  {
    rewrite PreH55, <- PreH40. symmetry. exact PreH43.
  }
  assert (Hflat :
    Znth (person_2 * p + j) (concat skill) 0 =
    Znth j
      (Znth (Znth (Zlength order_sorted_3 - 1 - i_2)
        order_sorted_3 0) skill (@nil Z)) 0).
  {
    rewrite Hperson_index.
    apply Znth_concat_uniform__solver_role_update_b.
    - rewrite Hskill_len. lia.
    - exact Hrow_lengths.
    - lia.
  }
  eapply bounded_team_role_update_write__solver_role_update_a.
  - lia.
  - reflexivity.
  - exact Hbit.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    rewrite <- Hflat. reflexivity.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    unfold TeamNegInf. exact PreH50.
  - lia.
  - lia.
  - rewrite (Znth_indep ndp_values_3 (Z.lor m_2 (2 ^ j))
      TeamNegInf 0) by lia.
    lia.
  - exact PreH62.
Qed.

Lemma proof_of_solver_entail_wit_16_2_split_goal_3 : solver_entail_wit_16_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite ListLib.Zlength_replace_Znth.
  exact PreH58.
Qed.



Lemma proof_of_solver_entail_wit_16_2 : solver_entail_wit_16_2.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_16_2_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_2_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_2_split_goal_3 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_3_split_goal_1 : solver_entail_wit_16_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH67 q H) as Hq.
  destruct (Z.eq_dec q (Z.lor m_2 (Z.shiftl 1 j))) as [Heq|Hne].
  - subst q. rewrite Znth_replace_Znth_Same by lia.
    pose proof (PreH67 m_2 ltac:(lia)) as Hsource.
    pose proof (PreH66 (person_2 * p + j) ltac:(lia)) as Hskill.
    assert (Haud_input : forall chosen,
      ProcessedPerson order_sorted_3 i_2 chosen ->
      0 <= Znth chosen aud_input 0 <= 1000000000).
    {
      intros chosen [step [Hstep ->]].
      unfold SortedPeopleState in PreH60.
      destruct PreH60 as [Haudlen [Horderlen [Hperm [Hinc Hmap]]]].
      specialize (Hmap (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      specialize (PreH63 (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      destruct Hmap as [_ Hvalue]. rewrite <- Hvalue. lia.
    }
    assert (Hdpupper_raw :
      Znth m_2 dp_values_3 TeamNegInf <= i_2 * 1000000000).
    {
      eapply (bounded_dp_live_value_upper__solver_role_init
        n p k aud_input (inhabitant : list Z) skill order_sorted_3 i_2
        dp_values_3 m_2); try eassumption; try lia.
      - rewrite <- Z.shiftl_1_l. lia.
      - intros idx Hidx. specialize (PreH66 idx Hidx). lia.
      - unfold TeamNegInf.
        rewrite (Znth_indep dp_values_3 m_2 (- 2 ^ 60) 0) by lia.
        exact PreH50.
    }
    assert (Hdpupper : Znth m_2 dp_values_3 0 <= i_2 * 1000000000).
    { rewrite <- (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
      exact Hdpupper_raw. }
    lia.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hq.
Qed.

Lemma proof_of_solver_entail_wit_16_3_split_goal_2 : solver_entail_wit_16_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l in *.
  assert (Hbit : Z.testbit m_2 j = false).
  {
    assert (Hlandbit :
      Z.testbit (Z.land m_2 (2 ^ j)) j = false).
    { rewrite PreH24, Z.testbit_0_l. reflexivity. }
    rewrite Z.land_spec in Hlandbit.
    assert (Hsinglebit : Z.testbit (2 ^ j) j = true).
    {
      rewrite <- Z.shiftl_1_l.
      rewrite Z.shiftl_spec by lia.
      replace (j - j) with 0 by lia. reflexivity.
    }
    rewrite Hsinglebit, Bool.andb_true_r in Hlandbit. exact Hlandbit.
  }
  pose proof PreH59 as Hpre.
  unfold Pre in Hpre.
  destruct Hpre as
    [Hskill_aud [width [Hwidth_k [Hskill_aud' Hrows]]]].
  assert (Hskill_len : Zlength skill = n) by lia.
  assert (Hrow0 : Zlength (Znth 0 skill inhabitant) = width).
  {
    apply (Forall_Znth_local__solver_role_update_b
      _ inhabitant skill Hrows).
    rewrite Hskill_len. lia.
  }
  assert (Hwidth_eq : width = p) by lia.
  assert (Hrow_lengths : forall r,
    0 <= r < Zlength skill ->
    Zlength (Znth r skill (@nil Z)) = p).
  {
    intros r Hr.
    pose proof (Forall_Znth_local__solver_role_update_b
      _ (@nil Z) skill Hrows r Hr) as Hrlen.
    rewrite Hwidth_eq in Hrlen. exact Hrlen.
  }
  assert (Hperson_index :
    Znth (Zlength order_sorted_3 - 1 - i_2) order_sorted_3 0 = person_2).
  {
    rewrite PreH55, <- PreH40. symmetry. exact PreH43.
  }
  assert (Hflat :
    Znth (person_2 * p + j) (concat skill) 0 =
    Znth j
      (Znth (Znth (Zlength order_sorted_3 - 1 - i_2)
        order_sorted_3 0) skill (@nil Z)) 0).
  {
    rewrite Hperson_index.
    apply Znth_concat_uniform__solver_role_update_b.
    - rewrite Hskill_len. lia.
    - exact Hrow_lengths.
    - lia.
  }
  eapply bounded_team_role_update_write__solver_role_update_a.
  - lia.
  - reflexivity.
  - exact Hbit.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    rewrite <- Hflat. reflexivity.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    unfold TeamNegInf. exact PreH50.
  - lia.
  - lia.
  - rewrite (Znth_indep ndp_values_3 (Z.lor m_2 (2 ^ j))
      TeamNegInf 0) by lia.
    lia.
  - exact PreH62.
Qed.

Lemma proof_of_solver_entail_wit_16_3_split_goal_3 : solver_entail_wit_16_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite ListLib.Zlength_replace_Znth.
  exact PreH58.
Qed.



Lemma proof_of_solver_entail_wit_16_3 : solver_entail_wit_16_3.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_16_3_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_3_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_3_split_goal_3 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_4_split_goal_1 : solver_entail_wit_16_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH67 q H) as Hq.
  destruct (Z.eq_dec q (Z.lor m_2 (Z.shiftl 1 j))) as [Heq|Hne].
  - subst q. rewrite Znth_replace_Znth_Same by lia.
    pose proof (PreH67 m_2 ltac:(lia)) as Hsource.
    pose proof (PreH66 (person_2 * p + j) ltac:(lia)) as Hskill.
    assert (Haud_input : forall chosen,
      ProcessedPerson order_sorted_3 i_2 chosen ->
      0 <= Znth chosen aud_input 0 <= 1000000000).
    {
      intros chosen [step [Hstep ->]].
      unfold SortedPeopleState in PreH60.
      destruct PreH60 as [Haudlen [Horderlen [Hperm [Hinc Hmap]]]].
      specialize (Hmap (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      specialize (PreH63 (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      destruct Hmap as [_ Hvalue]. rewrite <- Hvalue. lia.
    }
    assert (Hdpupper_raw :
      Znth m_2 dp_values_3 TeamNegInf <= i_2 * 1000000000).
    {
      eapply (bounded_dp_live_value_upper__solver_role_init
        n p k aud_input (inhabitant : list Z) skill order_sorted_3 i_2
        dp_values_3 m_2); try eassumption; try lia.
      - rewrite <- Z.shiftl_1_l. lia.
      - intros idx Hidx. specialize (PreH66 idx Hidx). lia.
      - unfold TeamNegInf.
        rewrite (Znth_indep dp_values_3 m_2 (- 2 ^ 60) 0) by lia.
        exact PreH50.
    }
    assert (Hdpupper : Znth m_2 dp_values_3 0 <= i_2 * 1000000000).
    { rewrite <- (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
      exact Hdpupper_raw. }
    lia.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hq.
Qed.

Lemma proof_of_solver_entail_wit_16_4_split_goal_2 : solver_entail_wit_16_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l in *.
  assert (Hbit : Z.testbit m_2 j = false).
  {
    assert (Hlandbit :
      Z.testbit (Z.land m_2 (2 ^ j)) j = false).
    { rewrite PreH24, Z.testbit_0_l. reflexivity. }
    rewrite Z.land_spec in Hlandbit.
    assert (Hsinglebit : Z.testbit (2 ^ j) j = true).
    {
      rewrite <- Z.shiftl_1_l.
      rewrite Z.shiftl_spec by lia.
      replace (j - j) with 0 by lia. reflexivity.
    }
    rewrite Hsinglebit, Bool.andb_true_r in Hlandbit. exact Hlandbit.
  }
  pose proof PreH59 as Hpre.
  unfold Pre in Hpre.
  destruct Hpre as
    [Hskill_aud [width [Hwidth_k [Hskill_aud' Hrows]]]].
  assert (Hskill_len : Zlength skill = n) by lia.
  assert (Hrow0 : Zlength (Znth 0 skill (@inhabitant (list Z) _)) = width).
  {
    apply (Forall_Znth_local__solver_role_update_b
      _ (@inhabitant (list Z) _) skill Hrows).
    rewrite Hskill_len. lia.
  }
  assert (Hwidth_eq : width = p) by lia.
  assert (Hrow_lengths : forall r,
    0 <= r < Zlength skill ->
    Zlength (Znth r skill (@nil Z)) = p).
  {
    intros r Hr.
    pose proof (Forall_Znth_local__solver_role_update_b
      _ (@nil Z) skill Hrows r Hr) as Hrlen.
    rewrite Hwidth_eq in Hrlen. exact Hrlen.
  }
  assert (Hperson_index :
    Znth (Zlength order_sorted_3 - 1 - i_2) order_sorted_3 0 = person_2).
  {
    rewrite PreH55, <- PreH40. symmetry. exact PreH43.
  }
  assert (Hflat :
    Znth (person_2 * p + j) (concat skill) 0 =
    Znth j
      (Znth (Znth (Zlength order_sorted_3 - 1 - i_2)
        order_sorted_3 0) skill (@nil Z)) 0).
  {
    rewrite Hperson_index.
    apply Znth_concat_uniform__solver_role_update_b.
    - rewrite Hskill_len. lia.
    - exact Hrow_lengths.
    - lia.
  }
  eapply bounded_team_role_update_write__solver_role_update_a.
  - lia.
  - reflexivity.
  - exact Hbit.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    rewrite <- Hflat. reflexivity.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    unfold TeamNegInf. exact PreH50.
  - lia.
  - lia.
  - rewrite (Znth_indep ndp_values_3 (Z.lor m_2 (2 ^ j))
      TeamNegInf 0) by lia.
    lia.
  - exact PreH62.
Qed.

Lemma proof_of_solver_entail_wit_16_4_split_goal_3 : solver_entail_wit_16_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite ListLib.Zlength_replace_Znth.
  exact PreH58.
Qed.



Lemma proof_of_solver_entail_wit_16_4 : solver_entail_wit_16_4.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_16_4_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_4_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_4_split_goal_3 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_5_split_goal_1 : solver_entail_wit_16_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH67 q H) as Hq.
  destruct (Z.eq_dec q (Z.lor m_2 (Z.shiftl 1 j))) as [Heq|Hne].
  - subst q. rewrite Znth_replace_Znth_Same by lia.
    pose proof (PreH67 m_2 ltac:(lia)) as Hsource.
    pose proof (PreH66 (person_2 * p + j) ltac:(lia)) as Hskill.
    assert (Haud_input : forall chosen,
      ProcessedPerson order_sorted_3 i_2 chosen ->
      0 <= Znth chosen aud_input 0 <= 1000000000).
    {
      intros chosen [step [Hstep ->]].
      unfold SortedPeopleState in PreH60.
      destruct PreH60 as [Haudlen [Horderlen [Hperm [Hinc Hmap]]]].
      specialize (Hmap (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      specialize (PreH63 (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      destruct Hmap as [_ Hvalue]. rewrite <- Hvalue. lia.
    }
    assert (Hdpupper_raw :
      Znth m_2 dp_values_3 TeamNegInf <= i_2 * 1000000000).
    {
      eapply (bounded_dp_live_value_upper__solver_role_init
        n p k aud_input (inhabitant : list Z) skill order_sorted_3 i_2
        dp_values_3 m_2); try eassumption; try lia.
      - rewrite <- Z.shiftl_1_l. lia.
      - intros idx Hidx. specialize (PreH66 idx Hidx). lia.
      - unfold TeamNegInf.
        rewrite (Znth_indep dp_values_3 m_2 (- 2 ^ 60) 0) by lia.
        exact PreH50.
    }
    assert (Hdpupper : Znth m_2 dp_values_3 0 <= i_2 * 1000000000).
    { rewrite <- (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
      exact Hdpupper_raw. }
    lia.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hq.
Qed.

Lemma proof_of_solver_entail_wit_16_5_split_goal_2 : solver_entail_wit_16_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l in *.
  assert (Hbit : Z.testbit m_2 j = false).
  {
    assert (Hlandbit :
      Z.testbit (Z.land m_2 (2 ^ j)) j = false).
    { rewrite PreH24, Z.testbit_0_l. reflexivity. }
    rewrite Z.land_spec in Hlandbit.
    assert (Hsinglebit : Z.testbit (2 ^ j) j = true).
    {
      rewrite <- Z.shiftl_1_l.
      rewrite Z.shiftl_spec by lia.
      replace (j - j) with 0 by lia. reflexivity.
    }
    rewrite Hsinglebit, Bool.andb_true_r in Hlandbit. exact Hlandbit.
  }
  pose proof PreH59 as Hpre.
  unfold Pre in Hpre.
  destruct Hpre as
    [Hskill_aud [width [Hwidth_k [Hskill_aud' Hrows]]]].
  assert (Hskill_len : Zlength skill = n) by lia.
  assert (Hrow0 : Zlength (Znth 0 skill (@inhabitant (list Z) _)) = width).
  {
    apply (Forall_Znth_local__solver_role_update_b
      _ (@inhabitant (list Z) _) skill Hrows).
    rewrite Hskill_len. lia.
  }
  assert (Hwidth_eq : width = p) by lia.
  assert (Hrow_lengths : forall r,
    0 <= r < Zlength skill ->
    Zlength (Znth r skill (@nil Z)) = p).
  {
    intros r Hr.
    pose proof (Forall_Znth_local__solver_role_update_b
      _ (@nil Z) skill Hrows r Hr) as Hrlen.
    rewrite Hwidth_eq in Hrlen. exact Hrlen.
  }
  assert (Hperson_index :
    Znth (Zlength order_sorted_3 - 1 - i_2) order_sorted_3 0 = person_2).
  {
    rewrite PreH55, <- PreH40. symmetry. exact PreH43.
  }
  assert (Hflat :
    Znth (person_2 * p + j) (concat skill) 0 =
    Znth j
      (Znth (Znth (Zlength order_sorted_3 - 1 - i_2)
        order_sorted_3 0) skill (@nil Z)) 0).
  {
    rewrite Hperson_index.
    apply Znth_concat_uniform__solver_role_update_b.
    - rewrite Hskill_len. lia.
    - exact Hrow_lengths.
    - lia.
  }
  eapply bounded_team_role_update_write__solver_role_update_a.
  - lia.
  - reflexivity.
  - exact Hbit.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    rewrite <- Hflat. reflexivity.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    unfold TeamNegInf. exact PreH50.
  - lia.
  - lia.
  - rewrite (Znth_indep ndp_values_3 (Z.lor m_2 (2 ^ j))
      TeamNegInf 0) by lia.
    lia.
  - exact PreH62.
Qed.

Lemma proof_of_solver_entail_wit_16_5_split_goal_3 : solver_entail_wit_16_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite ListLib.Zlength_replace_Znth.
  exact PreH58.
Qed.



Lemma proof_of_solver_entail_wit_16_5 : solver_entail_wit_16_5.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_16_5_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_5_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_5_split_goal_3 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_6_split_goal_1 : solver_entail_wit_16_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH67 q H) as Hq.
  destruct (Z.eq_dec q (Z.lor m_2 (Z.shiftl 1 j))) as [Heq|Hne].
  - subst q. rewrite Znth_replace_Znth_Same by lia.
    pose proof (PreH67 m_2 ltac:(lia)) as Hsource.
    pose proof (PreH66 (person_2 * p + j) ltac:(lia)) as Hskill.
    assert (Haud_input : forall chosen,
      ProcessedPerson order_sorted_3 i_2 chosen ->
      0 <= Znth chosen aud_input 0 <= 1000000000).
    {
      intros chosen [step [Hstep ->]].
      unfold SortedPeopleState in PreH60.
      destruct PreH60 as [Haudlen [Horderlen [Hperm [Hinc Hmap]]]].
      specialize (Hmap (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      specialize (PreH63 (Zlength order_sorted_3 - 1 - step) ltac:(lia)).
      destruct Hmap as [_ Hvalue]. rewrite <- Hvalue. lia.
    }
    assert (Hdpupper_raw :
      Znth m_2 dp_values_3 TeamNegInf <= i_2 * 1000000000).
    {
      eapply (bounded_dp_live_value_upper__solver_role_init
        n p k aud_input (inhabitant : list Z) skill order_sorted_3 i_2
        dp_values_3 m_2); try eassumption; try lia.
      - rewrite <- Z.shiftl_1_l. lia.
      - intros idx Hidx. specialize (PreH66 idx Hidx). lia.
      - unfold TeamNegInf.
        rewrite (Znth_indep dp_values_3 m_2 (- 2 ^ 60) 0) by lia.
        exact PreH50.
    }
    assert (Hdpupper : Znth m_2 dp_values_3 0 <= i_2 * 1000000000).
    { rewrite <- (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
      exact Hdpupper_raw. }
    lia.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hq.
Qed.

Lemma proof_of_solver_entail_wit_16_6_split_goal_2 : solver_entail_wit_16_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite !Z.shiftl_1_l in *.
  assert (Hbit : Z.testbit m_2 j = false).
  {
    assert (Hlandbit :
      Z.testbit (Z.land m_2 (2 ^ j)) j = false).
    { rewrite PreH24, Z.testbit_0_l. reflexivity. }
    rewrite Z.land_spec in Hlandbit.
    assert (Hsinglebit : Z.testbit (2 ^ j) j = true).
    {
      rewrite <- Z.shiftl_1_l.
      rewrite Z.shiftl_spec by lia.
      replace (j - j) with 0 by lia. reflexivity.
    }
    rewrite Hsinglebit, Bool.andb_true_r in Hlandbit. exact Hlandbit.
  }
  pose proof PreH59 as Hpre.
  unfold Pre in Hpre.
  destruct Hpre as
    [Hskill_aud [width [Hwidth_k [Hskill_aud' Hrows]]]].
  assert (Hskill_len : Zlength skill = n) by lia.
  assert (Hrow0 : Zlength (Znth 0 skill (@inhabitant (list Z) _)) = width).
  {
    apply (Forall_Znth_local__solver_role_update_b
      _ (@inhabitant (list Z) _) skill Hrows).
    rewrite Hskill_len. lia.
  }
  assert (Hwidth_eq : width = p) by lia.
  assert (Hrow_lengths : forall r,
    0 <= r < Zlength skill ->
    Zlength (Znth r skill (@nil Z)) = p).
  {
    intros r Hr.
    pose proof (Forall_Znth_local__solver_role_update_b
      _ (@nil Z) skill Hrows r Hr) as Hrlen.
    rewrite Hwidth_eq in Hrlen. exact Hrlen.
  }
  assert (Hperson_index :
    Znth (Zlength order_sorted_3 - 1 - i_2) order_sorted_3 0 = person_2).
  {
    rewrite PreH55, <- PreH40. symmetry. exact PreH43.
  }
  assert (Hflat :
    Znth (person_2 * p + j) (concat skill) 0 =
    Znth j
      (Znth (Znth (Zlength order_sorted_3 - 1 - i_2)
        order_sorted_3 0) skill (@nil Z)) 0).
  {
    rewrite Hperson_index.
    apply Znth_concat_uniform__solver_role_update_b.
    - rewrite Hskill_len. lia.
    - exact Hrow_lengths.
    - lia.
  }
  eapply bounded_team_role_update_write__solver_role_update_a.
  - lia.
  - reflexivity.
  - exact Hbit.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    rewrite <- Hflat. reflexivity.
  - rewrite (Znth_indep dp_values_3 m_2 TeamNegInf 0) by lia.
    unfold TeamNegInf. exact PreH50.
  - lia.
  - lia.
  - rewrite (Znth_indep ndp_values_3 (Z.lor m_2 (2 ^ j))
      TeamNegInf 0) by lia.
    lia.
  - exact PreH62.
Qed.

Lemma proof_of_solver_entail_wit_16_6_split_goal_3 : solver_entail_wit_16_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite ListLib.Zlength_replace_Znth.
  exact PreH58.
Qed.



Lemma proof_of_solver_entail_wit_16_6 : solver_entail_wit_16_6.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_16_6_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_6_split_goal_2 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_16_6_split_goal_3 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_7_split_goal_1 : solver_entail_wit_16_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros; try int_auto).
  eapply bounded_team_role_update_skip__solver_role_update_b with
    (n := n) (p := p) (k := k) (aud := aud_input)
    (default := inhabitant) (skill := skill)
    (sorted_audience := audience_sorted_3)
    (sorted_order := order_sorted_3) (processed := i_2)
    (old_values := dp_values_3) (next_values := ndp_values_3)
    (source := m_2) (role := j) (person := person_2)
    (full := full_3)
    (mask := Z.shiftl 1 j);
    eauto; try lia.
  all: try (rewrite <- PreH40; exact PreH43).
  all: try reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_16_7 : solver_entail_wit_16_7.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_16_7_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_8_split_goal_1 : solver_entail_wit_16_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros; try int_auto).
  eapply bounded_team_role_update_skip__solver_role_update_b with
    (n := n) (p := p) (k := k) (aud := aud_input)
    (default := inhabitant) (skill := skill)
    (sorted_audience := audience_sorted_3)
    (sorted_order := order_sorted_3) (processed := i_2)
    (old_values := dp_values_3) (next_values := ndp_values_3)
    (source := m_2) (role := j) (person := person_2)
    (full := full_3)
    (mask := Z.shiftl 1 j);
    eauto; try lia.
  all: try (rewrite <- PreH40; exact PreH43).
  all: try reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_16_8 : solver_entail_wit_16_8.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_16_8_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_9_split_goal_1 : solver_entail_wit_16_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros; try int_auto).
  eapply bounded_team_role_update_skip__solver_role_update_b with
    (n := n) (p := p) (k := k) (aud := aud_input)
    (default := inhabitant) (skill := skill)
    (sorted_audience := audience_sorted_3)
    (sorted_order := order_sorted_3) (processed := i_2)
    (old_values := dp_values_3) (next_values := ndp_values_3)
    (source := m_2) (role := j) (person := person_2)
    (full := full_3)
    (mask := Z.shiftl 1 j);
    eauto; try lia.
  all: try (rewrite <- PreH40; exact PreH43).
  all: try reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_16_9 : solver_entail_wit_16_9.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_16_9_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_10_split_goal_1 : solver_entail_wit_16_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros; try int_auto).
  eapply bounded_team_role_update_skip__solver_role_update_b with
    (n := n) (p := p) (k := k) (aud := aud_input)
    (default := inhabitant) (skill := skill)
    (sorted_audience := audience_sorted_3)
    (sorted_order := order_sorted_3) (processed := i_2)
    (old_values := dp_values_3) (next_values := ndp_values_3)
    (source := m_2) (role := j) (person := person_2)
    (full := full_3)
    (mask := Z.shiftl 1 j);
    eauto; try lia.
  all: try (rewrite <- PreH40; exact PreH43).
  all: try reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_16_10 : solver_entail_wit_16_10.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_16_10_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163 PreH164) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_11_split_goal_1 : solver_entail_wit_16_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros; try int_auto).
  eapply bounded_team_role_update_skip__solver_role_update_b with
    (n := n) (p := p) (k := k) (aud := aud_input)
    (default := inhabitant) (skill := skill)
    (sorted_audience := audience_sorted_3)
    (sorted_order := order_sorted_3) (processed := i_2)
    (old_values := dp_values_3) (next_values := ndp_values_3)
    (source := m_2) (role := j) (person := person_2)
    (full := full_3)
    (mask := Z.shiftl 1 j);
    eauto; try lia.
  all: try (rewrite <- PreH40; exact PreH43).
  all: try reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_16_11 : solver_entail_wit_16_11.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_16_11_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_12_split_goal_1 : solver_entail_wit_16_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros; try int_auto).
  eapply bounded_team_role_update_skip__solver_role_update_b with
    (n := n) (p := p) (k := k) (aud := aud_input)
    (default := inhabitant) (skill := skill)
    (sorted_audience := audience_sorted_3)
    (sorted_order := order_sorted_3) (processed := i_2)
    (old_values := dp_values_3) (next_values := ndp_values_3)
    (source := m_2) (role := j) (person := person_2)
    (full := full_3)
    (mask := Z.shiftl 1 j);
    eauto; try lia.
  all: try (rewrite <- PreH40; exact PreH43).
  all: try reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_16_12 : solver_entail_wit_16_12.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_16_12_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141 PreH142 PreH143 PreH144 PreH145 PreH146 PreH147 PreH148 PreH149 PreH150 PreH151 PreH152 PreH153 PreH154 PreH155 PreH156 PreH157 PreH158 PreH159 PreH160 PreH161 PreH162 PreH163) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_13_split_goal_1 : solver_entail_wit_16_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply bounded_team_role_update_skip_or_write__solver_role_update_c.
  - lia.
  - eapply testbit_from_land_shiftl_one__solver_role_update_c; eauto; lia.
  - exact PreH39.
Qed.

Lemma proof_of_solver_entail_wit_16_13 : solver_entail_wit_16_13.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_16_13_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_14_split_goal_1 : solver_entail_wit_16_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply bounded_team_role_update_skip_or_write__solver_role_update_c.
  - lia.
  - eapply testbit_from_land_shiftl_one__solver_role_update_c; eauto; lia.
  - exact PreH39.
Qed.

Lemma proof_of_solver_entail_wit_16_14 : solver_entail_wit_16_14.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_16_14_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_15_split_goal_1 : solver_entail_wit_16_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply bounded_team_role_update_skip_or_write__solver_role_update_c.
  - lia.
  - eapply testbit_from_land_shiftl_one__solver_role_update_c; eauto; lia.
  - exact PreH39.
Qed.

Lemma proof_of_solver_entail_wit_16_15 : solver_entail_wit_16_15.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_16_15_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_16_split_goal_1 : solver_entail_wit_16_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply bounded_team_role_update_skip_or_write__solver_role_update_c.
  - lia.
  - eapply testbit_from_land_shiftl_one__solver_role_update_c; eauto; lia.
  - exact PreH39.
Qed.

Lemma proof_of_solver_entail_wit_16_16 : solver_entail_wit_16_16.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_entail_wit_16_16_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140 PreH141) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_17_split_goal_1 : solver_entail_wit_16_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply bounded_team_role_update_skip_or_write__solver_role_update_c;
    [lia | | assumption].
  destruct (Z.testbit m_2 j) eqn:Hbit; [reflexivity |].
  exfalso. apply PreH1.
  apply Z.bits_inj. intro bit.
  rewrite Z.land_spec, Z.testbit_0_l.
  destruct (Z_lt_ge_dec bit 0) as [Hnegative | Hnonnegative].
  - rewrite !Z.testbit_neg_r by lia. reflexivity.
  - rewrite Z.shiftl_1_l, testbit_pow2__solver_row_close_dispatch by lia.
    destruct (Z.eqb bit j) eqn:Heq.
    + apply Z.eqb_eq in Heq. subst bit. rewrite Hbit. reflexivity.
    + rewrite Bool.andb_false_r. reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_16_17 : solver_entail_wit_16_17.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_16_17_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_16_18_split_goal_1 : solver_entail_wit_16_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply bounded_team_role_update_skip_or_write__solver_role_update_c;
    [lia | | assumption].
  destruct (Z.testbit m_2 j) eqn:Hbit; [reflexivity |].
  exfalso. apply PreH1.
  apply Z.bits_inj. intro bit.
  rewrite Z.land_spec, Z.testbit_0_l.
  destruct (Z_lt_ge_dec bit 0) as [Hnegative | Hnonnegative].
  - rewrite !Z.testbit_neg_r by lia. reflexivity.
  - rewrite Z.shiftl_1_l, testbit_pow2__solver_row_close_dispatch by lia.
    destruct (Z.eqb bit j) eqn:Heq.
    + apply Z.eqb_eq in Heq. subst bit. rewrite Hbit. reflexivity.
    + rewrite Bool.andb_false_r. reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_16_18 : solver_entail_wit_16_18.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_16_18_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person retval audience_sorted_2 order_sorted_2 dp_values_2 ndp_values_2 audience_sorted_3 order_sorted_3 dp_values_3 ndp_values_3 full_3 i_2 m_2 j rank_2 person_2 used aud_2 _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37 PreH38 PreH39 PreH40 PreH41 PreH42 PreH43 PreH44 PreH45 PreH46 PreH47 PreH48 PreH49 PreH50 PreH51 PreH52 PreH53 PreH54 PreH55 PreH56 PreH57 PreH58 PreH59 PreH60 PreH61 PreH62 PreH63 PreH64 PreH65 PreH66 PreH67 PreH68 PreH69 PreH70 PreH71 PreH72 PreH73 PreH74 PreH75 PreH76 PreH77 PreH78 PreH79 PreH80 PreH81 PreH82 PreH83 PreH84 PreH85 PreH86 PreH87 PreH88 PreH89 PreH90 PreH91 PreH92 PreH93 PreH94 PreH95 PreH96 PreH97 PreH98 PreH99 PreH100 PreH101 PreH102 PreH103 PreH104 PreH105 PreH106 PreH107 PreH108 PreH109 PreH110 PreH111 PreH112 PreH113 PreH114 PreH115 PreH116 PreH117 PreH118 PreH119 PreH120 PreH121 PreH122 PreH123 PreH124 PreH125 PreH126 PreH127 PreH128 PreH129 PreH130 PreH131 PreH132 PreH133 PreH134 PreH135 PreH136 PreH137 PreH138 PreH139 PreH140) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_17_split_goal_1 : solver_entail_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst aud_input.
  eapply (bounded_team_next_row_closes__solver_row_close_dispatch
    n aud skill order_values audience_sorted order_sorted
    p k i dp_values ndp_values);
    try eassumption; try lia.
  - assert (Hskill_len : Zlength skill = Zlength aud).
    { unfold Pre in PreH29.
      destruct PreH29 as [Hskill_input Hrest].
      exact Hskill_input. }
    assert (Haud_len : n = Zlength aud) by exact PreH8.
    assert (Hskill_index : 0 <= 0 < Zlength skill) by lia.
    rewrite (Znth_indep skill 0 inhabitant (@nil Z) Hskill_index) in PreH9.
    exact PreH9.
  - intros q Hq. specialize (PreH33 q Hq). lia.
  - rewrite Z.shiftl_1_l in PreH14.
    replace m with (2 ^ p) in PreH32 by lia.
    exact PreH32.
Qed.











Lemma proof_of_solver_entail_wit_17 : solver_entail_wit_17.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_17_split_goal_1 aud skill order_values n p k aud_input audience_sorted order_sorted dp_values ndp_values full_2 i m rank person _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36 PreH37) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_18_split_goal_1 : solver_entail_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || eauto).
  unfold BoundedTeamCopyPrefix.
  intros.
  lia.
Qed.











Lemma proof_of_solver_entail_wit_18 : solver_entail_wit_18.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_18_split_goal_1 aud skill order_values n p k audience_sorted order_sorted dp_values ndp_values full_2 i rank person _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_19_split_goal_1 : solver_entail_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH36 q H) as Hq.
  destruct (Z.eq_dec q m) as [->|Hne].
  - rewrite Znth_replace_Znth_Same by lia. intuition lia.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hq.
Qed.

Lemma proof_of_solver_entail_wit_19_split_goal_2 : solver_entail_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || eauto).
  unfold BoundedTeamCopyPrefix in *.
  intros q Hq.
  destruct (Z.eq_dec q m) as [Heq | Hneq].
  - subst q.
    rewrite Znth_replace_Znth_Same by lia.
    apply Znth_indep.
    lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply PreH31.
    lia.
Qed.

Lemma proof_of_solver_entail_wit_19_split_goal_3 : solver_entail_wit_19_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || eauto).
  rewrite Zlength_replace_Znth.
  exact PreH26.
Qed.



Lemma proof_of_solver_entail_wit_19 : solver_entail_wit_19.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_19_split_goal_1 aud skill order_values n p k audience_sorted order_sorted dp_values ndp_values full_2 i m rank person _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_19_split_goal_2 aud skill order_values n p k audience_sorted order_sorted dp_values ndp_values full_2 i m rank person _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_19_split_goal_3 aud skill order_values n p k audience_sorted order_sorted dp_values ndp_values full_2 i m rank person _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_20_split_goal_1 : solver_entail_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(eauto).
  dump_pre_spatial.
  intros q Hq_4.
  specialize (PreH36 q ltac:(lia)).
  tauto.
Qed.

Lemma proof_of_solver_entail_wit_20_split_goal_2 : solver_entail_wit_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold BoundedTeamDPTable in *.
  intros mask Hmask.
  unfold BoundedTeamCopyPrefix in PreH31.
  rewrite (PreH31 mask) by (rewrite Z.shiftl_1_l in PreH7; lia).
  apply PreH30; exact Hmask.
Qed.

Lemma proof_of_solver_entail_wit_20_split_goal_spatial : solver_entail_wit_20_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || eauto).
  sep_apply (Int64Array.full_to_full_shape ndp 128 ndp_values).
  cancel.
Qed.













Lemma proof_of_solver_entail_wit_20 : solver_entail_wit_20.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_entail_wit_20_split_goal_spatial aud skill order_values n p k ndp audience_sorted order_sorted dp_values ndp_values full_2 i m rank person _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_20_split_goal_1 aud skill order_values n p k ndp audience_sorted order_sorted dp_values ndp_values full_2 i m rank person _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36) as Hinstantiated. Goal_apply Hinstantiated.
  - pose proof (@proof_of_solver_entail_wit_20_split_goal_2 aud skill order_values n p k ndp audience_sorted order_sorted dp_values ndp_values full_2 i m rank person _ PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32 PreH33 PreH34 PreH35 PreH36) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_21 : solver_entail_wit_21.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.shiftl_1_l in PreH13.
  pose proof PreH19 as Hpre.
  unfold Pre in Hpre.
  destruct Hpre as
    [Hskill_len [positions [Hspace [Hskill_len' Hrows]]]].
  destruct skill as [|row rows].
  { rewrite Zlength_nil in Hskill_len. lia. }
  inversion Hrows as [|row' rows' Hrow_length Hrows']; subst row' rows'.
  rewrite Znth0_cons in PreH8.
  assert (Hpositions_eq : positions = p) by lia.
  assert (Hfull_space : p + k <= n) by lia.
  assert (Hskill0 : p = Zlength (Znth 0 (row :: rows) (@nil Z))).
  { rewrite Znth0_cons. exact PreH8. }
  replace i with n in PreH21 by lia.
  assert (Hspec :
    Spec k aud (row :: rows) (Znth (full_2 - 1) dp_values 0)).
  {
    rewrite PreH13.
    eapply bounded_full_mask_to_team_choice__solver_result.
    - lia.
    - lia.
    - exact Hfull_space.
    - exact PreH7.
    - exact Hskill0.
    - exact PreH9.
    - exact PreH24.
    - exact PreH20.
    - exact PreH18.
    - lia.
    - exact PreH21.
  }
  sep_apply_l_atomic (Int64Array.full_shape_to_full ndp 128).
  Intros ndp_values.
  prop_apply_p (Int64Array.full_Zlength ndp 128 ndp_values).
  Intros_p Hndp_length.
  Exists audience_sorted order_sorted dp_values ndp_values.
  split_pure_spatial.
  - cancel. cancel. cancel.
  - split_pures; dump_pre_spatial; auto;
      rewrite Z.shiftl_1_l; exact PreH13.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_spatial : solver_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic
    (Int64Array.full_to_full_shape dp 128 dp_values).
  sep_apply_l_atomic
    (Int64Array.full_to_full_shape ndp 128 ndp_values).
  cancel.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_solver_return_wit_1_split_goal_spatial aud skill order_values n p k dp ndp audience_sorted order_sorted dp_values ndp_values full_2 PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

