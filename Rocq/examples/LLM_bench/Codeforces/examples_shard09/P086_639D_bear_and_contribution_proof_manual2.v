From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_lib.
Local Open Scope sac.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_manual1.

Lemma proof_of_sift_candidates_entail_wit_1_split_goal_1 : sift_candidates_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply sift_state_init__sift_cand_step; [lia | exact PreH7].
Qed.



Lemma proof_of_sift_candidates_entail_wit_1 : sift_candidates_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sift_candidates_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_1_split_goal_1 : sift_candidates_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hzt : Zlength t = Zlength t0).
  { destruct PreH13 as [[_ [Ht _]] _]. exact Ht. }
  apply sift_state_swap__sift_cand_step.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - apply heap_parent_child__sift_cand_step; [lia | right; lia].
  - lia.
  - intros s Hs1 Hs2 Hps.
    pose proof (heap_parent_inv__sift_cand_step s root_2 Hs1 Hps) as Hinv.
    destruct Hinv as [Hinv | Hinv]; subst s.
    + lia.
    + replace (2 * root_2 + 2) with (2 * root_2 + 1 + 1) by lia. lia.
  - exact PreH13.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_1_split_goal_2 : sift_candidates_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q (2*root_2+1+1)) as [Heq|Hneq];
    destruct (Z.eq_dec q root_2) as [Heq2|Hneq2]; try lia;
    try subst q;
    repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia)
                 |rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)];
    apply PreH12; lia.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_1_split_goal_3 : sift_candidates_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_1_split_goal_4 : sift_candidates_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.





Lemma proof_of_sift_candidates_entail_wit_2_1 : sift_candidates_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_1_split_goal_4.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_2_split_goal_1 : sift_candidates_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hzt : Zlength t = Zlength t0).
  { destruct PreH12 as [[_ [Ht _]] _]. exact Ht. }
  apply sift_state_swap__sift_cand_step.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - apply heap_parent_child__sift_cand_step; [lia | left; lia].
  - lia.
  - intros s Hs1 Hs2 Hps.
    pose proof (heap_parent_inv__sift_cand_step s root_2 Hs1 Hps) as Hinv.
    destruct Hinv as [Hinv | Hinv]; subst s.
    + lia.
    + lia.
  - exact PreH12.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_2_split_goal_2 : sift_candidates_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q (2*root_2+1)) as [Heq|Hneq];
    destruct (Z.eq_dec q root_2) as [Heq2|Hneq2]; try lia;
    try subst q;
    repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia)
                 |rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)];
    apply PreH11; lia.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_2_split_goal_3 : sift_candidates_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_2_split_goal_4 : sift_candidates_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.





Lemma proof_of_sift_candidates_entail_wit_2_2 : sift_candidates_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_2_split_goal_4.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_3_split_goal_1 : sift_candidates_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hzt : Zlength t = Zlength t0).
  { destruct PreH13 as [[_ [Ht _]] _]. exact Ht. }
  apply sift_state_swap__sift_cand_step.
  - lia.
  - lia.
  - lia.
  - lia.
  - lia.
  - apply heap_parent_child__sift_cand_step; [lia | left; lia].
  - lia.
  - intros s Hs1 Hs2 Hps.
    pose proof (heap_parent_inv__sift_cand_step s root_2 Hs1 Hps) as Hinv.
    destruct Hinv as [Hinv | Hinv]; subst s.
    + lia.
    + replace (2 * root_2 + 2) with (2 * root_2 + 1 + 1) by lia. lia.
  - exact PreH13.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_3_split_goal_2 : sift_candidates_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q (2*root_2+1)) as [Heq|Hneq];
    destruct (Z.eq_dec q root_2) as [Heq2|Hneq2]; try lia;
    try subst q;
    repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia)
                 |rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)];
    apply PreH12; lia.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_3_split_goal_3 : sift_candidates_entail_wit_2_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_sift_candidates_entail_wit_2_3_split_goal_4 : sift_candidates_entail_wit_2_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. lia.
Qed.





Lemma proof_of_sift_candidates_entail_wit_2_3 : sift_candidates_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_3_split_goal_2.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_3_split_goal_3.
  - Goal_apply proof_of_sift_candidates_entail_wit_2_3_split_goal_4.
Qed.

Lemma proof_of_sift_candidates_return_wit_1_split_goal_1 : sift_candidates_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH13 as [Hzip [_ [Hbs _]]].
  destruct Hzip as [Hb0 [Ht0 _]].
  replace cap with (Zlength b0) by lia.
  exact Hbs.
Qed.

Lemma proof_of_sift_candidates_return_wit_1_split_goal_2 : sift_candidates_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH13 as [Hzip [Hts _]].
  destruct Hzip as [_ [Ht0 _]].
  replace cap with (Zlength t0) by lia.
  exact Hts.
Qed.

Lemma proof_of_sift_candidates_return_wit_1_split_goal_3 : sift_candidates_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH13 as [Hzip _].
  exact Hzip.
Qed.

Lemma proof_of_sift_candidates_return_wit_1_split_goal_4 : sift_candidates_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (sift_state_exit__sift_cand_exit t0 b0 t b (hi + 1) root root_2 PreH13).
  intros child Hc0 Hcs Hp.
  destruct (heap_parent_children__sift_cand_exit child root_2 Hc0 Hp) as [-> | ->]; lia.
Qed.









Lemma proof_of_sift_candidates_return_wit_1 : sift_candidates_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sift_candidates_return_wit_1_split_goal_1.
  - Goal_apply proof_of_sift_candidates_return_wit_1_split_goal_2.
  - Goal_apply proof_of_sift_candidates_return_wit_1_split_goal_3.
  - Goal_apply proof_of_sift_candidates_return_wit_1_split_goal_4.
Qed.

Lemma proof_of_sift_candidates_return_wit_2_split_goal_1 : sift_candidates_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH12 as [Hzip [_ [Hbs _]]].
  destruct Hzip as [Hb0 [Ht0 _]].
  replace cap with (Zlength b0) by lia.
  exact Hbs.
Qed.

Lemma proof_of_sift_candidates_return_wit_2_split_goal_2 : sift_candidates_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH12 as [Hzip [Hts _]].
  destruct Hzip as [_ [Ht0 _]].
  replace cap with (Zlength t0) by lia.
  exact Hts.
Qed.

Lemma proof_of_sift_candidates_return_wit_2_split_goal_3 : sift_candidates_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH12 as [Hzip _].
  exact Hzip.
Qed.

Lemma proof_of_sift_candidates_return_wit_2_split_goal_4 : sift_candidates_return_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (sift_state_exit__sift_cand_exit t0 b0 t b (hi + 1) root root_2 PreH12).
  intros child Hc0 Hcs Hp.
  destruct (heap_parent_children__sift_cand_exit child root_2 Hc0 Hp) as [-> | ->]; lia.
Qed.









Lemma proof_of_sift_candidates_return_wit_2 : sift_candidates_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sift_candidates_return_wit_2_split_goal_1.
  - Goal_apply proof_of_sift_candidates_return_wit_2_split_goal_2.
  - Goal_apply proof_of_sift_candidates_return_wit_2_split_goal_3.
  - Goal_apply proof_of_sift_candidates_return_wit_2_split_goal_4.
Qed.

Lemma proof_of_sift_candidates_return_wit_3_split_goal_1 : sift_candidates_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH13 as [Hzip [_ [Hbs _]]].
  destruct Hzip as [Hb0 [Ht0 _]].
  replace cap with (Zlength b0) by lia.
  exact Hbs.
Qed.

Lemma proof_of_sift_candidates_return_wit_3_split_goal_2 : sift_candidates_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH13 as [Hzip [Hts _]].
  destruct Hzip as [_ [Ht0 _]].
  replace cap with (Zlength t0) by lia.
  exact Hts.
Qed.

Lemma proof_of_sift_candidates_return_wit_3_split_goal_3 : sift_candidates_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH13 as [Hzip _].
  exact Hzip.
Qed.

Lemma proof_of_sift_candidates_return_wit_3_split_goal_4 : sift_candidates_return_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (sift_state_exit__sift_cand_exit t0 b0 t b (hi + 1) root root_2 PreH13).
  intros child Hc0 Hcs Hp.
  destruct (heap_parent_children__sift_cand_exit child root_2 Hc0 Hp) as [-> | ->]; lia.
Qed.









Lemma proof_of_sift_candidates_return_wit_3 : sift_candidates_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sift_candidates_return_wit_3_split_goal_1.
  - Goal_apply proof_of_sift_candidates_return_wit_3_split_goal_2.
  - Goal_apply proof_of_sift_candidates_return_wit_3_split_goal_3.
  - Goal_apply proof_of_sift_candidates_return_wit_3_split_goal_4.
Qed.

Lemma proof_of_sift_candidates_return_wit_4_split_goal_1 : sift_candidates_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH10 as [Hzip [_ [Hbs _]]].
  destruct Hzip as [Hb0 [Ht0 _]].
  replace cap with (Zlength b0) by lia.
  exact Hbs.
Qed.

Lemma proof_of_sift_candidates_return_wit_4_split_goal_2 : sift_candidates_return_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH10 as [Hzip [Hts _]].
  destruct Hzip as [_ [Ht0 _]].
  replace cap with (Zlength t0) by lia.
  exact Hts.
Qed.

Lemma proof_of_sift_candidates_return_wit_4_split_goal_3 : sift_candidates_return_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH10 as [Hzip _].
  exact Hzip.
Qed.

Lemma proof_of_sift_candidates_return_wit_4_split_goal_4 : sift_candidates_return_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (sift_state_exit__sift_cand_exit t0 b0 t b (hi + 1) root root_2 PreH10).
  intros child Hc0 Hcs Hp.
  destruct (heap_parent_children__sift_cand_exit child root_2 Hc0 Hp) as [-> | ->]; lia.
Qed.









Lemma proof_of_sift_candidates_return_wit_4 : sift_candidates_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sift_candidates_return_wit_4_split_goal_1.
  - Goal_apply proof_of_sift_candidates_return_wit_4_split_goal_2.
  - Goal_apply proof_of_sift_candidates_return_wit_4_split_goal_3.
  - Goal_apply proof_of_sift_candidates_return_wit_4_split_goal_4.
Qed.
