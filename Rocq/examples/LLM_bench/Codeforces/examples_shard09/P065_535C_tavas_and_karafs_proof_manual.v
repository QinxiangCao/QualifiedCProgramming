From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P065_535C_tavas_and_karafs_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P065_535C_tavas_and_karafs_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib.
Local Open Scope sac.

Lemma proof_of_range_sum_return_wit_1_split_goal_1 : range_sum_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  f_equal. ring.
Qed.

Lemma proof_of_range_sum_return_wit_1 : range_sum_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_range_sum_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_answer_query_safety_wit_5_split_goal_1 : answer_query_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (midpoint_bounds__query_semantic_core lo hi ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_answer_query_safety_wit_5_split_goal_2 : answer_query_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (midpoint_bounds__query_semantic_core lo hi ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_answer_query_safety_wit_5 : answer_query_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_answer_query_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_answer_query_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_answer_query_safety_wit_14_split_goal_1 : answer_query_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (midpoint_bounds__query_semantic_core lo hi ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_answer_query_safety_wit_14_split_goal_2 : answer_query_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (midpoint_bounds__query_semantic_core lo hi ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_answer_query_safety_wit_14 : answer_query_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_answer_query_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_answer_query_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_answer_query_entail_wit_1 : answer_query_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia).
  destruct (query_answer_exists_standard__query_semantic_core
    A B l t m ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as [ans [Hbounds Hanswer]].
  Exists ans.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_answer_query_entail_wit_2 : answer_query_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia).
  assert (Hhi : hi <= 1000000) by nia.
  Exists ans.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_answer_query_entail_wit_3 : answer_query_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia).
  assert (Hanshi : ans < hi).
  { apply (query_answer_height_infeasible_upper__query_semantic_core A B l t m hi ans);
    first [eassumption | lia]. }
  Exists ans.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_answer_query_entail_wit_4 : answer_query_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || nia).
  Exists ans.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_answer_query_entail_wit_5_1 : answer_query_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Z.quot_div_nonneg (hi - lo + 1) 2 ltac:(lia) ltac:(lia)) in *.
  pose proof (midpoint_bounds__query_semantic_core lo hi ltac:(lia)) as Hmid.
  set (mid := lo + (hi - lo + 1) / 2) in *.
  assert (Hlm : l <= mid) by lia.
  assert (Hnum : 0 <= (A + (l - 1) * B + A + (mid - 1) * B) * (mid - l + 1)) by (apply Z.mul_nonneg_nonneg; nia).
  rewrite Z.quot_div_nonneg in PreH2 by lia.
  assert (He : Eatable A B l t m mid).
  { apply (proj2 (arithmetic_segment_eatable_iff__query_semantic_core
      A B l t m mid ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hlm)).
    split; lia. }
  pose proof (query_answer_feasible_lower__query_semantic_core
    A B l t m mid ans ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) Hlm He PreH20) as Hans.
  Exists ans.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_answer_query_entail_wit_5_2 : answer_query_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Z.quot_div_nonneg (hi - lo + 1) 2 ltac:(lia) ltac:(lia)) in *.
  pose proof (midpoint_bounds__query_semantic_core lo hi ltac:(lia)) as Hmid.
  set (mid := lo + (hi - lo + 1) / 2) in *.
  assert (Hlm : l <= mid) by lia.
  pose proof (query_answer_height_infeasible_upper__query_semantic_core
    A B l t m mid ans ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) Hlm ltac:(lia) PreH18) as Hans.
  Exists ans.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_answer_query_entail_wit_5_3 : answer_query_entail_wit_5_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (Z.quot_div_nonneg (hi - lo + 1) 2 ltac:(lia) ltac:(lia)) in *.
  pose proof (midpoint_bounds__query_semantic_core lo hi ltac:(lia)) as Hmid.
  set (mid := lo + (hi - lo + 1) / 2) in *.
  assert (Hlm : l <= mid) by lia.
  assert (Hnum : 0 <= (A + (l - 1) * B + A + (mid - 1) * B) * (mid - l + 1)) by (apply Z.mul_nonneg_nonneg; nia).
  rewrite Z.quot_div_nonneg in PreH2 by lia.
  pose proof (query_answer_budget_infeasible_upper__query_semantic_core
    A B l t m mid ans ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) Hlm ltac:(lia) PreH20) as Hans.
  Exists ans.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_answer_query_return_wit_1_split_goal_1 : answer_query_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (lo = ans) by lia.
  subst lo. exact PreH16.
Qed.

Lemma proof_of_answer_query_return_wit_1 : answer_query_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_answer_query_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_answer_query_return_wit_2_split_goal_1 : answer_query_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply query_answer_minus_one_height__query_semantic_core; lia.
Qed.

Lemma proof_of_answer_query_return_wit_2 : answer_query_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_answer_query_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_answer_query_partial_solve_wit_3_pure_split_goal_1 : answer_query_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (midpoint_bounds__query_semantic_core lo hi ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_answer_query_partial_solve_wit_3_pure_split_goal_2 : answer_query_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (midpoint_bounds__query_semantic_core lo hi ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_answer_query_partial_solve_wit_3_pure : answer_query_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_answer_query_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_answer_query_partial_solve_wit_3_pure_split_goal_2.
Qed.

Lemma proof_of_answer_query_partial_solve_wit_4_pure_split_goal_1 : answer_query_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (midpoint_bounds__query_semantic_core lo hi ltac:(lia)) as Hmid.
  lia.
Qed.

Lemma proof_of_answer_query_partial_solve_wit_4_pure : answer_query_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_answer_query_partial_solve_wit_4_pure_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: (intros k Hk; lia).
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_spatial : solver_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (Int64Array.full_shape_to_seg_shape out n).
  apply Int64Array.seg_shape_to_undef_seg.
Qed.









Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z_lt_ge_dec k i).
  - rewrite app_Znth1 by lia. apply PreH20. lia.
  - assert (k = i) by lia. subst k.
    rewrite app_Znth2 by lia. rewrite PreH19, Z.sub_diag, Znth0_cons.
    destruct (PreH16 i ltac:(lia)) as [[Hl Ht] Hm].
    rewrite Hl, Ht, Hm in PreH3.
    destruct (Znth i queries inhabitant) as [[ql qt] qm]. exact PreH3.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold Spec.
  split; [lia |].
  intros k Hk.
  rewrite (Znth_indep queries k (0, 0, 0) inhabitant) by exact Hk.
  apply PreH17. lia.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure_split_goal_1 : solver_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH20 i ltac:(lia)) as Hb.
  pose proof (PreH21 i ltac:(lia)) as Heq.
  intuition lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure_split_goal_2 : solver_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH20 i ltac:(lia)) as Hb.
  pose proof (PreH21 i ltac:(lia)) as Heq.
  intuition lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure_split_goal_3 : solver_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH20 i ltac:(lia)) as Hb.
  pose proof (PreH21 i ltac:(lia)) as Heq.
  intuition lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure_split_goal_4 : solver_partial_solve_wit_4_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH20 i ltac:(lia)) as Hb.
  pose proof (PreH21 i ltac:(lia)) as Heq.
  intuition lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure_split_goal_5 : solver_partial_solve_wit_4_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH20 i ltac:(lia)) as Hb.
  pose proof (PreH21 i ltac:(lia)) as Heq.
  intuition lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure_split_goal_6 : solver_partial_solve_wit_4_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH20 i ltac:(lia)) as Hb.
  pose proof (PreH21 i ltac:(lia)) as Heq.
  intuition lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_4_pure_split_goal_3.
  - Goal_apply proof_of_solver_partial_solve_wit_4_pure_split_goal_4.
  - Goal_apply proof_of_solver_partial_solve_wit_4_pure_split_goal_5.
  - Goal_apply proof_of_solver_partial_solve_wit_4_pure_split_goal_6.
Qed.

