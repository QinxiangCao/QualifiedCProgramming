From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_lib.
Local Open Scope sac.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_manual2.

Lemma proof_of_sort_candidates_safety_wit_1_split_goal_1 : sort_candidates_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (quot2_bounds__sort_build_phase n ltac:(lia)).
  lia.
Qed.

Lemma proof_of_sort_candidates_safety_wit_1_split_goal_2 : sort_candidates_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (quot2_bounds__sort_build_phase n ltac:(lia)).
  lia.
Qed.

Lemma proof_of_sort_candidates_safety_wit_1 : sort_candidates_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_candidates_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_candidates_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_sort_candidates_entail_wit_1_split_goal_1 : sort_candidates_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply heap_ordered_from_half__sort_build_phase; lia.
Qed.

Lemma proof_of_sort_candidates_entail_wit_1_split_goal_2 : sort_candidates_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply zip_perm_refl__sort_build_phase. lia.
Qed.

Lemma proof_of_sort_candidates_entail_wit_1_split_goal_3 : sort_candidates_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (quot2_bounds__sort_build_phase n ltac:(lia)).
  lia.
Qed.







Lemma proof_of_sort_candidates_entail_wit_1 : sort_candidates_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_candidates_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_candidates_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_sort_candidates_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_sort_candidates_entail_wit_2_split_goal_1 : sort_candidates_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (n - 1 + 1) with n by lia.
  exact PreH10.
Qed.

Lemma proof_of_sort_candidates_entail_wit_2_split_goal_2 : sort_candidates_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (quot2_bounds__sort_build_phase n ltac:(lia)).
  lia.
Qed.





Lemma proof_of_sort_candidates_entail_wit_2 : sort_candidates_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_candidates_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_sort_candidates_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_sort_candidates_entail_wit_3_split_goal_1 : sort_candidates_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (root - 1 + 1) with root by lia.
  replace (n - 1 + 1) with n in PreH3 by lia.
  exact PreH3.
Qed.

Lemma proof_of_sort_candidates_entail_wit_3_split_goal_2 : sort_candidates_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (zip_perm_trans__sort_build_phase t0 b0 t b t1 b1 PreH16 PreH4).
Qed.





Lemma proof_of_sort_candidates_entail_wit_3 : sort_candidates_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_candidates_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_sort_candidates_entail_wit_3_split_goal_2.
Qed.

Lemma proof_of_sort_candidates_entail_wit_4_split_goal_1 : sort_candidates_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply heap_sort_state_full__sort_build_phase. lia.
Qed.

Lemma proof_of_sort_candidates_entail_wit_4_split_goal_2 : sort_candidates_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeapOrdered.
  assert (Hroot : root + 1 = 0) by lia.
  rewrite <- Hroot.
  exact PreH10.
Qed.





Lemma proof_of_sort_candidates_entail_wit_4 : sort_candidates_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_candidates_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_sort_candidates_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_sort_candidates_entail_wit_5_split_goal_1 : sort_candidates_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (n - 1 + 1) with n by lia.
  exact PreH7.
Qed.



Lemma proof_of_sort_candidates_entail_wit_5 : sort_candidates_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_candidates_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_sort_candidates_entail_wit_6_split_goal_1 : sort_candidates_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (heap_sort_state_swap__sort_extract_phase t n hi
           PreH6 ltac:(lia) PreH5 PreH10 PreH11).
Qed.

Lemma proof_of_sort_candidates_entail_wit_6_split_goal_2 : sort_candidates_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (hi - 1 + 1) with hi by lia.
  replace (0 + 1) with 1 by lia.
  apply (heap_ordered_from_swap__sort_extract_phase t n hi
           PreH6 ltac:(lia) PreH5 PreH10).
Qed.

Lemma proof_of_sort_candidates_entail_wit_6_split_goal_3 : sort_candidates_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply zip_perm_swap0__sort_extract_phase; [ exact PreH9 | lia ].
Qed.

Lemma proof_of_sort_candidates_entail_wit_6_split_goal_4 : sort_candidates_entail_wit_6_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !swap_Znth__sort_extract_phase by lia.
  destruct (Z.eq_dec q hi) as [Hqh | Hqh].
  - apply PreH8; lia.
  - destruct (Z.eq_dec q 0) as [Hq0 | Hq0].
    + apply PreH8; lia.
    + apply PreH8; lia.
Qed.

Lemma proof_of_sort_candidates_entail_wit_6_split_goal_5 : sort_candidates_entail_wit_6_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth__sort_extract_phase.
  exact PreH7.
Qed.

Lemma proof_of_sort_candidates_entail_wit_6_split_goal_6 : sort_candidates_entail_wit_6_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth__sort_extract_phase.
  exact PreH6.
Qed.

Lemma proof_of_sort_candidates_entail_wit_6_split_goal_7 : sort_candidates_entail_wit_6_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Same
    by (rewrite Zlength_replace_Znth__sort_extract_phase; lia).
  reflexivity.
Qed.

Lemma proof_of_sort_candidates_entail_wit_6 : sort_candidates_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_candidates_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_sort_candidates_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_sort_candidates_entail_wit_6_split_goal_3.
  - Goal_apply proof_of_sort_candidates_entail_wit_6_split_goal_4.
  - Goal_apply proof_of_sort_candidates_entail_wit_6_split_goal_5.
  - Goal_apply proof_of_sort_candidates_entail_wit_6_split_goal_6.
  - Goal_apply proof_of_sort_candidates_entail_wit_6_split_goal_7.
Qed.

Lemma proof_of_sort_candidates_entail_wit_7_split_goal_1 : sort_candidates_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (hi - 1 + 1) with hi in PreH5, PreH6 by lia.
  destruct PreH4 as [Zb0 [Zt1 [Zb1 Zperm]]].
  apply (heap_sort_state_after_sift__sort_extract_phase t b t1 b1 n hi
           PreH13 PreH14 PreH1 PreH2 ltac:(lia) Zperm PreH5 PreH6 PreH18).
Qed.

Lemma proof_of_sort_candidates_entail_wit_7_split_goal_2 : sort_candidates_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_sort_candidates_entail_wit_7_split_goal_3 : sort_candidates_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (zip_perm_trans__sort_extract_phase t0 b0 t b t1 b1 PreH16 PreH4).
Qed.







Lemma proof_of_sort_candidates_entail_wit_7 : sort_candidates_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_candidates_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_sort_candidates_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_sort_candidates_entail_wit_7_split_goal_3.
Qed.

Lemma proof_of_sort_candidates_return_wit_1_split_goal_1 : sort_candidates_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (heap_sort_done_nondecreasing__sort_extract_phase t n hi
           PreH6 PreH4 PreH1 PreH11).
Qed.



Lemma proof_of_sort_candidates_return_wit_1 : sort_candidates_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_candidates_return_wit_1_split_goal_1.
Qed.
