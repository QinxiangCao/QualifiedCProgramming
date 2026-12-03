From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_lib.
Local Open Scope sac.

Lemma proof_of_hpush_entail_wit_1_split_goal_1 : hpush_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply push_sift_state_init__hpush_sift_up; [lia | lia | assumption].
Qed.

Lemma proof_of_hpush_entail_wit_1_split_goal_2 : hpush_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q hs) as [Hq | Hq].
  - subst q. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH7. lia.
Qed.

Lemma proof_of_hpush_entail_wit_1_split_goal_3 : hpush_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__hpush_sift_up. lia.
Qed.

Lemma proof_of_hpush_entail_wit_1 : hpush_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpush_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_hpush_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_hpush_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_hpush_entail_wit_2_split_goal_1 : hpush_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (unfold HeapParent; reflexivity).
Qed.

Lemma proof_of_hpush_entail_wit_2_split_goal_2 : hpush_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (pose proof (heap_parent_range__hpush_sift_up i ltac:(lia)) as Hr;
        unfold HeapParent in Hr; lia).
Qed.

Lemma proof_of_hpush_entail_wit_2_split_goal_3 : hpush_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (pose proof (heap_parent_range__hpush_sift_up i ltac:(lia)) as Hr;
        unfold HeapParent in Hr; lia).
Qed.







Lemma proof_of_hpush_entail_wit_2 : hpush_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpush_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_hpush_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_hpush_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_hpush_entail_wit_3_split_goal_1 : hpush_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (push_sift_state_swap__hpush_sift_up l cur hs i p v);
    try lia; assumption.
Qed.

Lemma proof_of_hpush_entail_wit_3_split_goal_2 : hpush_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q i) as [Hqi | Hqi].
  - subst q.
    rewrite Znth_replace_Znth_Same
      by (repeat rewrite Zlength_replace_Znth__hpush_sift_up; lia).
    apply PreH16. lia.
  - rewrite Znth_replace_Znth_Diff
      by (repeat rewrite Zlength_replace_Znth__hpush_sift_up; lia).
    destruct (Z.eq_dec q p) as [Hqp | Hqp].
    + subst q. rewrite Znth_replace_Znth_Same by lia.
      apply PreH16. lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply PreH16. lia.
Qed.

Lemma proof_of_hpush_entail_wit_3_split_goal_3 : hpush_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth__hpush_sift_up. lia.
Qed.

Lemma proof_of_hpush_entail_wit_3 : hpush_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpush_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_hpush_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_hpush_entail_wit_3_split_goal_3.
Qed.

Lemma proof_of_hpush_return_wit_1_split_goal_1 : hpush_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PushSiftState in PreH14.
  destruct PreH14 as (_ & _ & Hperm & _ & _).
  exact Hperm.
Qed.

Lemma proof_of_hpush_return_wit_1_split_goal_2 : hpush_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (push_sift_state_to_heap_ordered__hpush_sift_up l cur hs i v PreH14).
  left. lia.
Qed.





Lemma proof_of_hpush_return_wit_1 : hpush_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpush_return_wit_1_split_goal_1.
  - Goal_apply proof_of_hpush_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_hpush_return_wit_2_split_goal_1 : hpush_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PushSiftState in PreH17.
  destruct PreH17 as (_ & _ & Hperm & _ & _).
  exact Hperm.
Qed.

Lemma proof_of_hpush_return_wit_2_split_goal_2 : hpush_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (push_sift_state_to_heap_ordered__hpush_sift_up l cur hs i v PreH17).
  right. rewrite <- PreH11. exact PreH1.
Qed.





Lemma proof_of_hpush_return_wit_2 : hpush_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpush_return_wit_2_split_goal_1.
  - Goal_apply proof_of_hpush_return_wit_2_split_goal_2.
Qed.

Lemma proof_of_hpop_entail_wit_1 : hpop_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Left.
  Exists (replace_Znth 0 (Znth (hs - 1) l 0) l).
  split_pure_spatial.
  - cancel. cancel.
  - split_pures;
      dump_pre_spatial;
      try lia;
      try assumption;
      try (rewrite Zlength_replace_Znth; lia).
    + intros q Hq.
      apply (heap_root_is_max__hpop_sift_left_child l hs q); assumption.
    + intros q Hq.
      apply (pop_init_bounds__hpop_sift_left_child l hs cap q);
        try lia; assumption.
    + apply (pop_sift_state_init__hpop_sift_left_child l hs cap);
        try lia; assumption.
Qed.

Lemma proof_of_hpop_entail_wit_2_1_split_goal_1 : hpop_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst i.
  apply pop_sift_state_swap_right__hpop_sift_right_child; try lia.
  exact PreH18.
Qed.

Lemma proof_of_hpop_entail_wit_2_1_split_goal_2 : hpop_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z.eq_dec q i) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    apply PreH17. lia.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec q (2*i+1+1)) as [Heq2|Hneq2].
    + subst q. rewrite Znth_replace_Znth_Same by lia. apply PreH17. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH17. exact H.
Qed.

Lemma proof_of_hpop_entail_wit_2_1_split_goal_3 : hpop_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. exact PreH10.
Qed.



Lemma proof_of_hpop_entail_wit_2_1 : hpop_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_hpop_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_hpop_entail_wit_2_1_split_goal_3.
Qed.

Lemma proof_of_hpop_entail_wit_2_2_split_goal_1 : hpop_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply pop_sift_state_swap_right__hpop_sift_right_child; try lia.
  exact PreH18.
Qed.

Lemma proof_of_hpop_entail_wit_2_2_split_goal_2 : hpop_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z.eq_dec q i) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    apply PreH17. lia.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec q (2*i+1+1)) as [Heq2|Hneq2].
    + subst q. rewrite Znth_replace_Znth_Same by lia. apply PreH17. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH17. exact H.
Qed.

Lemma proof_of_hpop_entail_wit_2_2_split_goal_3 : hpop_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. exact PreH10.
Qed.



Lemma proof_of_hpop_entail_wit_2_2 : hpop_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_hpop_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_hpop_entail_wit_2_2_split_goal_3.
Qed.

Lemma proof_of_hpop_entail_wit_2_3_split_goal_1 : hpop_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst i.
  apply pop_sift_state_swap_right__hpop_sift_right_child; try lia.
  exact PreH18.
Qed.

Lemma proof_of_hpop_entail_wit_2_3_split_goal_2 : hpop_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z.eq_dec q i) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    apply PreH17. lia.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec q (2*i+1+1)) as [Heq2|Hneq2].
    + subst q. rewrite Znth_replace_Znth_Same by lia. apply PreH17. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH17. exact H.
Qed.

Lemma proof_of_hpop_entail_wit_2_3_split_goal_3 : hpop_entail_wit_2_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. exact PreH10.
Qed.



Lemma proof_of_hpop_entail_wit_2_3 : hpop_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_hpop_entail_wit_2_3_split_goal_2.
  - Goal_apply proof_of_hpop_entail_wit_2_3_split_goal_3.
Qed.

Lemma proof_of_hpop_entail_wit_2_4_split_goal_1 : hpop_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply pop_sift_state_swap_right__hpop_sift_right_child; try lia.
  exact PreH18.
Qed.

Lemma proof_of_hpop_entail_wit_2_4_split_goal_2 : hpop_entail_wit_2_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z.eq_dec q i) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    apply PreH17. lia.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec q (2*i+1+1)) as [Heq2|Hneq2].
    + subst q. rewrite Znth_replace_Znth_Same by lia. apply PreH17. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH17. exact H.
Qed.

Lemma proof_of_hpop_entail_wit_2_4_split_goal_3 : hpop_entail_wit_2_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. exact PreH10.
Qed.



Lemma proof_of_hpop_entail_wit_2_4 : hpop_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_entail_wit_2_4_split_goal_1.
  - Goal_apply proof_of_hpop_entail_wit_2_4_split_goal_2.
  - Goal_apply proof_of_hpop_entail_wit_2_4_split_goal_3.
Qed.

Lemma proof_of_hpop_entail_wit_2_5_split_goal_1 : hpop_entail_wit_2_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (pop_sift_state_swap_left__hpop_sift_left_child l cur hs cap i);
    try assumption; try lia.
Qed.

Lemma proof_of_hpop_entail_wit_2_5_split_goal_2 : hpop_entail_wit_2_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z.eq_dec q i) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    apply PreH16. lia.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec q (2*i+1)) as [Heq2|Hneq2].
    + subst q. rewrite Znth_replace_Znth_Same by lia. apply PreH16. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH16. exact H.
Qed.

Lemma proof_of_hpop_entail_wit_2_5_split_goal_3 : hpop_entail_wit_2_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth.
  exact PreH9.
Qed.



Lemma proof_of_hpop_entail_wit_2_5 : hpop_entail_wit_2_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_entail_wit_2_5_split_goal_1.
  - Goal_apply proof_of_hpop_entail_wit_2_5_split_goal_2.
  - Goal_apply proof_of_hpop_entail_wit_2_5_split_goal_3.
Qed.

Lemma proof_of_hpop_entail_wit_2_6_split_goal_1 : hpop_entail_wit_2_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst i.
  apply (pop_sift_state_swap_left__hpop_sift_left_child l cur hs cap 0);
    try assumption; try lia.
Qed.

Lemma proof_of_hpop_entail_wit_2_6_split_goal_2 : hpop_entail_wit_2_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z.eq_dec q i) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    apply PreH16. lia.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec q (2*i+1)) as [Heq2|Hneq2].
    + subst q. rewrite Znth_replace_Znth_Same by lia. apply PreH16. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH16. exact H.
Qed.

Lemma proof_of_hpop_entail_wit_2_6_split_goal_3 : hpop_entail_wit_2_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth.
  exact PreH9.
Qed.



Lemma proof_of_hpop_entail_wit_2_6 : hpop_entail_wit_2_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_entail_wit_2_6_split_goal_1.
  - Goal_apply proof_of_hpop_entail_wit_2_6_split_goal_2.
  - Goal_apply proof_of_hpop_entail_wit_2_6_split_goal_3.
Qed.

Lemma proof_of_hpop_entail_wit_2_7_split_goal_1 : hpop_entail_wit_2_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst i.
  apply (pop_sift_state_swap_left__hpop_sift_left_child l cur hs cap 0);
    try assumption; try lia.
  intros _.
  replace (2 * 0 + 2) with (2 * 0 + 1 + 1) by lia.
  assumption.
Qed.

Lemma proof_of_hpop_entail_wit_2_7_split_goal_2 : hpop_entail_wit_2_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z.eq_dec q i) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    apply PreH17. lia.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec q (2*i+1)) as [Heq2|Hneq2].
    + subst q. rewrite Znth_replace_Znth_Same by lia. apply PreH17. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH17. exact H.
Qed.

Lemma proof_of_hpop_entail_wit_2_7_split_goal_3 : hpop_entail_wit_2_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth.
  exact PreH10.
Qed.



Lemma proof_of_hpop_entail_wit_2_7 : hpop_entail_wit_2_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_entail_wit_2_7_split_goal_1.
  - Goal_apply proof_of_hpop_entail_wit_2_7_split_goal_2.
  - Goal_apply proof_of_hpop_entail_wit_2_7_split_goal_3.
Qed.

Lemma proof_of_hpop_entail_wit_2_8_split_goal_1 : hpop_entail_wit_2_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (pop_sift_state_swap_left__hpop_sift_left_child l cur hs cap i);
    try assumption; try lia.
  intros _.
  replace (2 * i + 2) with (2 * i + 1 + 1) by lia.
  assumption.
Qed.

Lemma proof_of_hpop_entail_wit_2_8_split_goal_2 : hpop_entail_wit_2_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z.eq_dec q i) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    apply PreH17. lia.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec q (2*i+1)) as [Heq2|Hneq2].
    + subst q. rewrite Znth_replace_Znth_Same by lia. apply PreH17. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH17. exact H.
Qed.

Lemma proof_of_hpop_entail_wit_2_8_split_goal_3 : hpop_entail_wit_2_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth.
  exact PreH10.
Qed.



Lemma proof_of_hpop_entail_wit_2_8 : hpop_entail_wit_2_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_entail_wit_2_8_split_goal_1.
  - Goal_apply proof_of_hpop_entail_wit_2_8_split_goal_2.
  - Goal_apply proof_of_hpop_entail_wit_2_8_split_goal_3.
Qed.

Lemma proof_of_hpop_return_wit_1_split_goal_1 : hpop_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_perm_extract_root__hpop_return.
  - eassumption.
  - lia.
  - lia.
Qed.

Lemma proof_of_hpop_return_wit_1_split_goal_2 : hpop_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_sift_state_exit__hpop_return.
  - eassumption.
  - lia.
  - intros; solve [ assumption | lia ].
  - intros; solve [ assumption | lia ].
Qed.







Lemma proof_of_hpop_return_wit_1 : hpop_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_return_wit_1_split_goal_1.
  - Goal_apply proof_of_hpop_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_hpop_return_wit_2_split_goal_1 : hpop_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_perm_extract_root__hpop_return.
  - eassumption.
  - lia.
  - lia.
Qed.

Lemma proof_of_hpop_return_wit_2_split_goal_2 : hpop_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_sift_state_exit__hpop_return.
  - eassumption.
  - lia.
  - intros; solve [ assumption | lia ].
  - intros; solve [ assumption | lia ].
Qed.







Lemma proof_of_hpop_return_wit_2 : hpop_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_return_wit_2_split_goal_1.
  - Goal_apply proof_of_hpop_return_wit_2_split_goal_2.
Qed.

Lemma proof_of_hpop_return_wit_3_split_goal_1 : hpop_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_perm_extract_root__hpop_return.
  - eassumption.
  - lia.
  - lia.
Qed.

Lemma proof_of_hpop_return_wit_3_split_goal_2 : hpop_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_sift_state_exit__hpop_return.
  - eassumption.
  - lia.
  - intros; solve [ assumption | lia ].
  - intros; solve [ assumption | lia ].
Qed.







Lemma proof_of_hpop_return_wit_3 : hpop_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_return_wit_3_split_goal_1.
  - Goal_apply proof_of_hpop_return_wit_3_split_goal_2.
Qed.

Lemma proof_of_hpop_return_wit_4_split_goal_1 : hpop_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_perm_extract_root__hpop_return.
  - eassumption.
  - lia.
  - lia.
Qed.

Lemma proof_of_hpop_return_wit_4_split_goal_2 : hpop_return_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_sift_state_exit__hpop_return.
  - eassumption.
  - lia.
  - intros; solve [ assumption | lia ].
  - intros; solve [ assumption | lia ].
Qed.







Lemma proof_of_hpop_return_wit_4 : hpop_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_return_wit_4_split_goal_1.
  - Goal_apply proof_of_hpop_return_wit_4_split_goal_2.
Qed.

Lemma proof_of_hpop_return_wit_5_split_goal_1 : hpop_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_perm_extract_root__hpop_return.
  - eassumption.
  - lia.
  - lia.
Qed.

Lemma proof_of_hpop_return_wit_5_split_goal_2 : hpop_return_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_sift_state_exit__hpop_return.
  - eassumption.
  - lia.
  - intros; solve [ assumption | lia ].
  - intros; solve [ assumption | lia ].
Qed.







Lemma proof_of_hpop_return_wit_5 : hpop_return_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_return_wit_5_split_goal_1.
  - Goal_apply proof_of_hpop_return_wit_5_split_goal_2.
Qed.

Lemma proof_of_hpop_return_wit_6_split_goal_1 : hpop_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_perm_extract_root__hpop_return.
  - eassumption.
  - lia.
  - lia.
Qed.

Lemma proof_of_hpop_return_wit_6_split_goal_2 : hpop_return_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply pop_sift_state_exit__hpop_return.
  - eassumption.
  - lia.
  - intros; solve [ assumption | lia ].
  - intros; solve [ assumption | lia ].
Qed.







Lemma proof_of_hpop_return_wit_6 : hpop_return_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_hpop_return_wit_6_split_goal_1.
  - Goal_apply proof_of_hpop_return_wit_6_split_goal_2.
Qed.
