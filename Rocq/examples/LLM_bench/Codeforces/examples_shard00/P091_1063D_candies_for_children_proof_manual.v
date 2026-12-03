From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P091_1063D_candies_for_children_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P091_1063D_candies_for_children_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P091_1063D_candies_for_children_lib.
Local Open Scope sac.

Lemma proof_of_maxll_return_wit_1_split_goal_1 : maxll_return_wit_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto).
unfold MaxResult. rewrite Z.max_l by lia. reflexivity. Qed.

Lemma proof_of_maxll_return_wit_1 : maxll_return_wit_1.
Proof. aggressive_pre_process. Goal_apply proof_of_maxll_return_wit_1_split_goal_1. Qed.

Lemma proof_of_maxll_return_wit_2_split_goal_1 : maxll_return_wit_2_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto).
unfold MaxResult. rewrite Z.max_r by lia. reflexivity. Qed.

Lemma proof_of_maxll_return_wit_2 : maxll_return_wit_2.
Proof. aggressive_pre_process. Goal_apply proof_of_maxll_return_wit_2_split_goal_1. Qed.

Lemma proof_of_minll_return_wit_1_split_goal_1 : minll_return_wit_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto).
unfold MinResult. rewrite Z.min_l by lia. reflexivity. Qed.

Lemma proof_of_minll_return_wit_1 : minll_return_wit_1.
Proof. aggressive_pre_process. Goal_apply proof_of_minll_return_wit_1_split_goal_1. Qed.

Lemma proof_of_minll_return_wit_2_split_goal_1 : minll_return_wit_2_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto).
unfold MinResult. rewrite Z.min_r by lia. reflexivity. Qed.

Lemma proof_of_minll_return_wit_2 : minll_return_wit_2.
Proof. aggressive_pre_process. Goal_apply proof_of_minll_return_wit_2_split_goal_1. Qed.

Lemma proof_of_ceildiv_return_wit_1_split_goal_1 : ceildiv_return_wit_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto).
rewrite Z.quot_div_nonneg by lia.
pose proof (Z.div_mod (a + b - 1) b ltac:(lia)).
pose proof (Z.mod_pos_bound (a + b - 1) b ltac:(lia)). nia. Qed.

Lemma proof_of_ceildiv_return_wit_1_split_goal_2 : ceildiv_return_wit_1_split_goal_2.
Proof. LLM_pre_process ltac:(lia || int_auto).
rewrite Z.quot_div_nonneg by lia.
pose proof (Z.div_mod (a + b - 1) b ltac:(lia)).
pose proof (Z.mod_pos_bound (a + b - 1) b ltac:(lia)). nia. Qed.

Lemma proof_of_ceildiv_return_wit_1 : ceildiv_return_wit_1.
Proof. aggressive_pre_process.
- Goal_apply proof_of_ceildiv_return_wit_1_split_goal_1.
- Goal_apply proof_of_ceildiv_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_ceildiv_return_wit_2_split_goal_1 : ceildiv_return_wit_2_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto).
replace a with (- (- a)) at 2 by lia.
rewrite Z.quot_opp_l by lia.
rewrite Z.quot_div_nonneg by lia.
pose proof (Z.div_mod (- a) b ltac:(lia)).
pose proof (Z.mod_pos_bound (- a) b ltac:(lia)). nia. Qed.

Lemma proof_of_ceildiv_return_wit_2_split_goal_2 : ceildiv_return_wit_2_split_goal_2.
Proof. LLM_pre_process ltac:(lia || int_auto).
replace a with (- (- a)) at 1 by lia.
rewrite Z.quot_opp_l by lia.
rewrite Z.quot_div_nonneg by lia.
pose proof (Z.div_mod (- a) b ltac:(lia)).
pose proof (Z.mod_pos_bound (- a) b ltac:(lia)). nia. Qed.

Lemma proof_of_ceildiv_return_wit_2 : ceildiv_return_wit_2.
Proof. aggressive_pre_process.
- Goal_apply proof_of_ceildiv_return_wit_2_split_goal_1.
- Goal_apply proof_of_ceildiv_return_wit_2_split_goal_2.
Qed.

Lemma proof_of_check_entail_wit_1_1_split_goal_1 : check_entail_wit_1_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hadd : add = 1) by lia.
  subst add.
  assert (Hqpos : 0 < q) by lia.
  unfold MinResult in PreH1, PreH8.
  unfold MaxResult in PreH2, PreH5.
  subst retval_6; subst retval; subst retval_5; subst retval_3.
  unfold CandyFeasibleInterval.
  intros num Hnum.
  unfold QuotientBlock in PreH21.
  specialize (PreH21 num Hnum).
  assert (Hnumpos : 0 < num) by lia.
  pose proof (Z.mul_div_le (k - 1) num Hnumpos) as Hkdiv.
  rewrite <- PreH21 in Hkdiv.
  assert (Hnumq : num <= num * q).
  { replace num with (num * 1) at 1 by ring.
    apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Hkx : 0 <= k - x) by lia.
  assert (Hupper_nonneg : 0 <= k - x + 1 + 2 * n - x) by lia.
  unfold CandyArithmeticCandidate.
  rewrite <- PreH21.
  split.
  - intros [Hrange [_ [Hh [Hcap Hlast]]]].
    split.
    + apply Z.max_lub.
      * apply Z.max_lub.
        -- lia.
        -- apply (proj2 (z_ceil_characterization__check_feasible_intervals
                            (k - x + 1 - x) q retval_2 num
                            Hqpos PreH6 PreH7)).
           lia.
      * apply (proj2 (z_ceil_characterization__check_feasible_intervals
                         (k - x + 1 + n) (q + 1)
                         retval_4 num ltac:(lia) PreH3 PreH4)).
        lia.
    + apply Z.min_glb.
      * apply Z.min_glb.
        -- lia.
        -- apply (proj2 (z_le_div_iff_mul_le__check_feasible_intervals
                            (k - x + 1 - 1) q num
                            ltac:(lia) Hqpos)); lia.
      * apply (proj2 (z_le_div_iff_mul_le__check_feasible_intervals
                         (k - x + 1 + 2 * n - x)
                         (q + 1) num Hupper_nonneg ltac:(lia))); lia.
  - intros [Hlo Hhi].
    assert (Hlo4 : retval_2 <= num).
    { eapply Z.le_trans; [apply Z.le_max_r |].
      eapply Z.le_trans; [apply Z.le_max_l | exact Hlo]. }
    assert (Hlo6 : retval_4 <= num).
    { eapply Z.le_trans; [apply Z.le_max_r | exact Hlo]. }
    assert (Hhi1 : num <= (k - x + 1 - 1) ÷ q).
    { eapply Z.le_trans; [exact Hhi |].
      eapply Z.le_trans; [apply Z.le_min_l | apply Z.le_min_r]. }
    assert (Hhi2 : num <=
      (k - x + 1 + 2 * n - x) ÷ (q + 1)).
    { eapply Z.le_trans; [exact Hhi | apply Z.le_min_r]. }
    pose proof (proj1 (z_ceil_characterization__check_feasible_intervals
                         (k - x + 1 - x) q retval_2 num
                         Hqpos PreH6 PreH7) Hlo4) as Hceil1.
    pose proof (proj1 (z_ceil_characterization__check_feasible_intervals
                         (k - x + 1 + n) (q + 1)
                         retval_4 num ltac:(lia) PreH3 PreH4) Hlo6) as Hceil2.
    pose proof (proj1 (z_le_div_iff_mul_le__check_feasible_intervals
                         (k - x + 1 - 1) q num ltac:(lia) Hqpos)
                      Hhi1) as Hmul1.
    pose proof (proj1 (z_le_div_iff_mul_le__check_feasible_intervals
                         (k - x + 1 + 2 * n - x)
                         (q + 1) num Hupper_nonneg ltac:(lia))
                      Hhi2) as Hmul2.
    split; [lia |].
    split; [right; reflexivity |].
    repeat split; lia.
Qed.

Lemma proof_of_check_entail_wit_1_1_split_goal_2 : check_entail_wit_1_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinResult in PreH1, PreH8.
  subst retval_6; subst retval.
  eapply Z.le_trans; [apply Z.le_min_l | apply Z.le_min_l].
Qed.

Lemma proof_of_check_entail_wit_1_1_split_goal_3 : check_entail_wit_1_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MaxResult in PreH2, PreH5.
  subst retval_5; subst retval_3.
  eapply Z.le_trans; [apply Z.le_max_l | apply Z.le_max_l].
Qed.

Lemma proof_of_check_entail_wit_1_1 : check_entail_wit_1_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_entail_wit_1_1_split_goal_1.
  - Goal_apply proof_of_check_entail_wit_1_1_split_goal_2.
  - Goal_apply proof_of_check_entail_wit_1_1_split_goal_3.
Qed.

Lemma proof_of_check_entail_wit_1_2_split_goal_1 : check_entail_wit_1_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst add.
  assert (Hqpos : 0 < q) by lia.
  unfold MinResult in PreH1, PreH8.
  unfold MaxResult in PreH2, PreH5.
  subst retval_6; subst retval; subst retval_5; subst retval_3.
  unfold CandyFeasibleInterval.
  intros num Hnum.
  unfold QuotientBlock in PreH21.
  specialize (PreH21 num Hnum).
  assert (Hnumpos : 0 < num) by lia.
  pose proof (Z.mul_div_le (k - 1) num Hnumpos) as Hkdiv.
  rewrite <- PreH21 in Hkdiv.
  assert (Hnumq : num <= num * q).
  { replace num with (num * 1) at 1 by ring.
    apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Hkx : 0 <= k - x) by lia.
  assert (Hupper_nonneg : 0 <= k - x + 0 + 2 * n - x) by lia.
  unfold CandyArithmeticCandidate.
  rewrite <- PreH21.
  split.
  - intros [Hrange [_ [Hh [Hcap Hlast]]]].
    split.
    + apply Z.max_lub.
      * apply Z.max_lub.
        -- lia.
        -- apply (proj2 (z_ceil_characterization__check_feasible_intervals
                            (k - x + 0 - x) q retval_2 num
                            Hqpos PreH6 PreH7)).
           lia.
      * apply (proj2 (z_ceil_characterization__check_feasible_intervals
                         (k - x + 0 + n) (q + 1)
                         retval_4 num ltac:(lia) PreH3 PreH4)).
        lia.
    + apply Z.min_glb.
      * apply Z.min_glb.
        -- lia.
        -- apply (proj2 (z_le_div_iff_mul_le__check_feasible_intervals
                            (k - x + 0) q num
                            ltac:(lia) Hqpos)); lia.
      * apply (proj2 (z_le_div_iff_mul_le__check_feasible_intervals
                         (k - x + 0 + 2 * n - x)
                         (q + 1) num Hupper_nonneg ltac:(lia))); lia.
  - intros [Hlo Hhi].
    assert (Hlo4 : retval_2 <= num).
    { eapply Z.le_trans; [apply Z.le_max_r |].
      eapply Z.le_trans; [apply Z.le_max_l | exact Hlo]. }
    assert (Hlo6 : retval_4 <= num).
    { eapply Z.le_trans; [apply Z.le_max_r | exact Hlo]. }
    assert (Hhi1 : num <= (k - x + 0) ÷ q).
    { eapply Z.le_trans; [exact Hhi |].
      eapply Z.le_trans; [apply Z.le_min_l | apply Z.le_min_r]. }
    assert (Hhi2 : num <=
      (k - x + 0 + 2 * n - x) ÷ (q + 1)).
    { eapply Z.le_trans; [exact Hhi | apply Z.le_min_r]. }
    pose proof (proj1 (z_ceil_characterization__check_feasible_intervals
                         (k - x + 0 - x) q retval_2 num
                         Hqpos PreH6 PreH7) Hlo4) as Hceil1.
    pose proof (proj1 (z_ceil_characterization__check_feasible_intervals
                         (k - x + 0 + n) (q + 1)
                         retval_4 num ltac:(lia) PreH3 PreH4) Hlo6) as Hceil2.
    pose proof (proj1 (z_le_div_iff_mul_le__check_feasible_intervals
                         (k - x + 0) q num ltac:(lia) Hqpos)
                      Hhi1) as Hmul1.
    pose proof (proj1 (z_le_div_iff_mul_le__check_feasible_intervals
                         (k - x + 0 + 2 * n - x)
                         (q + 1) num Hupper_nonneg ltac:(lia))
                      Hhi2) as Hmul2.
    split; [lia |].
    split; [left; reflexivity |].
    repeat split; lia.
Qed.

Lemma proof_of_check_entail_wit_1_2_split_goal_2 : check_entail_wit_1_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinResult in PreH1, PreH8.
  subst retval_6; subst retval.
  eapply Z.le_trans; [apply Z.le_min_l | apply Z.le_min_l].
Qed.

Lemma proof_of_check_entail_wit_1_2_split_goal_3 : check_entail_wit_1_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MaxResult in PreH2, PreH5.
  subst retval_5; subst retval_3.
  eapply Z.le_trans; [apply Z.le_max_l | apply Z.le_max_l].
Qed.

Lemma proof_of_check_entail_wit_1_2 : check_entail_wit_1_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_entail_wit_1_2_split_goal_1.
  - Goal_apply proof_of_check_entail_wit_1_2_split_goal_2.
  - Goal_apply proof_of_check_entail_wit_1_2_split_goal_3.
Qed.

Lemma proof_of_check_entail_wit_1_3_split_goal_1 : check_entail_wit_1_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst add; subst q.
  unfold MinResult in PreH1.
  unfold MaxResult in PreH2.
  subst retval_3; subst retval_2.
  rewrite Z.quot_1_r in *.
  assert (retval = k - x + n) by nia.
  subst retval.
  unfold CandyFeasibleInterval.
  intros num Hnum.
  unfold QuotientBlock in PreH20.
  specialize (PreH20 num Hnum).
  unfold CandyArithmeticCandidate.
  rewrite <- PreH20.
  split.
  - intros [Hrange [_ [Hh [Hcap Hlast]]]].
    split.
    + apply Z.max_lub; nia.
    + apply Z.min_glb.
      * lia.
      * nia.
  - intros [Hlo Hhi].
    pose proof (Z.le_max_r L0 (k - x + n)).
    pose proof (Z.le_min_r R_2 (k - x + 2 * n - x)).
    split; [lia |].
    split; [left; reflexivity |].
    repeat split; nia.
Qed.

Lemma proof_of_check_entail_wit_1_3_split_goal_2 : check_entail_wit_1_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinResult in PreH1.
  subst retval_3.
  apply Z.le_min_l.
Qed.

Lemma proof_of_check_entail_wit_1_3_split_goal_3 : check_entail_wit_1_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MaxResult in PreH2.
  subst retval_2.
  apply Z.le_max_l.
Qed.

Lemma proof_of_check_entail_wit_1_3 : check_entail_wit_1_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_entail_wit_1_3_split_goal_1.
  - Goal_apply proof_of_check_entail_wit_1_3_split_goal_2.
  - Goal_apply proof_of_check_entail_wit_1_3_split_goal_3.
Qed.

Lemma proof_of_check_entail_wit_1_4_split_goal_1 : check_entail_wit_1_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (add = 1) by lia.
  subst add; subst q.
  unfold MinResult in PreH1.
  unfold MaxResult in PreH2.
  subst retval_3; subst retval_2.
  rewrite Z.quot_1_r in *.
  assert (retval = k - x + 1 + n) by nia.
  subst retval.
  unfold CandyFeasibleInterval.
  intros num Hnum.
  unfold QuotientBlock in PreH20.
  specialize (PreH20 num Hnum).
  unfold CandyArithmeticCandidate.
  rewrite <- PreH20.
  split.
  - intros [Hrange [_ [Hh [Hcap Hlast]]]].
    split.
    + apply Z.max_lub; nia.
    + apply Z.min_glb.
      * lia.
      * nia.
  - intros [Hlo Hhi].
    pose proof (Z.le_max_r L0 (k - x + 1 + n)).
    pose proof (Z.le_min_r R_2 (k - x + 1 + 2 * n - x)).
    split; [lia |].
    split; [right; reflexivity |].
    repeat split; nia.
Qed.

Lemma proof_of_check_entail_wit_1_4_split_goal_2 : check_entail_wit_1_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MinResult in PreH1.
  subst retval_3.
  apply Z.le_min_l.
Qed.

Lemma proof_of_check_entail_wit_1_4_split_goal_3 : check_entail_wit_1_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MaxResult in PreH2.
  subst retval_2.
  apply Z.le_max_l.
Qed.

Lemma proof_of_check_entail_wit_1_4 : check_entail_wit_1_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_entail_wit_1_4_split_goal_1.
  - Goal_apply proof_of_check_entail_wit_1_4_split_goal_2.
  - Goal_apply proof_of_check_entail_wit_1_4_split_goal_3.
Qed.

Lemma proof_of_check_return_wit_1_split_goal_1 : check_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply candy_search_block_skip_infeasible__check_qzero_returns; eauto; left; lia.
Qed.

Lemma proof_of_check_return_wit_1 : check_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_check_return_wit_2_split_goal_1 : check_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply candy_search_block_skip_infeasible__check_qzero_returns; eauto; left; lia.
Qed.

Lemma proof_of_check_return_wit_2 : check_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_check_return_wit_3_split_goal_1 : check_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply candy_search_block_skip_infeasible__check_qzero_returns; eauto; right; lia.
Qed.

Lemma proof_of_check_return_wit_3 : check_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_check_return_wit_4_split_goal_1 : check_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst.
  eapply candy_search_block_skip_infeasible__check_qzero_returns; eauto; right; lia.
Qed.

Lemma proof_of_check_return_wit_4 : check_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_check_return_wit_5_split_goal_1 : check_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply candy_search_block_phase_update__check_block_updates; eauto; lia.
Qed.

Lemma proof_of_check_return_wit_5 : check_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_check_return_wit_6_split_goal_1 : check_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply candy_phase_preserve__check_block_updates; eauto.
  intros num Hr Hc.
  match goal with H : CandyFeasibleInterval _ _ _ _ _ _ _ _ _ |- _ =>
    apply (proj1 (H num Hr)) in Hc end.
  lia.
Qed.

Lemma proof_of_check_return_wit_6 : check_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_check_return_wit_7_split_goal_1 : check_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply candy_phase_preserve__check_block_updates; eauto.
  intros num Hr Hc.
  match goal with H : CandyFeasibleInterval _ _ _ _ _ _ _ _ _ |- _ =>
    apply (proj1 (H num Hr)) in Hc end.
  lia.
Qed.

Lemma proof_of_check_return_wit_7 : check_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_check_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_check_partial_solve_wit_1_pure_split_goal_1 : check_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. apply Z.quot_le_lower_bound; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_1_pure_split_goal_2 : check_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. apply Z.quot_le_upper_bound; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_1_pure : check_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_check_partial_solve_wit_1_pure_split_goal_2.
Qed.

Lemma proof_of_check_partial_solve_wit_2_pure_split_goal_1 : check_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. apply Z.quot_le_lower_bound; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_2_pure_split_goal_2 : check_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. apply Z.quot_le_upper_bound; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_2_pure : check_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_check_partial_solve_wit_2_pure_split_goal_2.
Qed.

Lemma proof_of_check_partial_solve_wit_8_pure_split_goal_1 : check_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial. unfold MaxResult in *. lia.
Qed.

Lemma proof_of_check_partial_solve_wit_8_pure_split_goal_2 : check_partial_solve_wit_8_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial. unfold MaxResult in *. nia.
Qed.

Lemma proof_of_check_partial_solve_wit_8_pure : check_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_partial_solve_wit_8_pure_split_goal_1.
  - Goal_apply proof_of_check_partial_solve_wit_8_pure_split_goal_2.
Qed.

Lemma proof_of_check_partial_solve_wit_10_pure_split_goal_1 : check_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial. unfold MaxResult in *. lia.
Qed.

Lemma proof_of_check_partial_solve_wit_10_pure_split_goal_2 : check_partial_solve_wit_10_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial. unfold MaxResult in *. nia.
Qed.

Lemma proof_of_check_partial_solve_wit_10_pure : check_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_partial_solve_wit_10_pure_split_goal_1.
  - Goal_apply proof_of_check_partial_solve_wit_10_pure_split_goal_2.
Qed.

Lemma proof_of_check_partial_solve_wit_15_pure_split_goal_1 : check_partial_solve_wit_15_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold MinResult in *.
  subst retval.
  match goal with |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[Hle Heq]|[Hle Heq]] end; rewrite Heq;
    try lia.
  all: first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_15_pure_split_goal_2 : check_partial_solve_wit_15_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold MinResult in *.
  subst retval.
  match goal with |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[Hle Heq]|[Hle Heq]] end; rewrite Heq;
    try lia.
  all: first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_15_pure_split_goal_3 : check_partial_solve_wit_15_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_15_pure_split_goal_4 : check_partial_solve_wit_15_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_15_pure : check_partial_solve_wit_15_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_partial_solve_wit_15_pure_split_goal_1.
  - Goal_apply proof_of_check_partial_solve_wit_15_pure_split_goal_2.
  - Goal_apply proof_of_check_partial_solve_wit_15_pure_split_goal_3.
  - Goal_apply proof_of_check_partial_solve_wit_15_pure_split_goal_4.
Qed.

Lemma proof_of_check_partial_solve_wit_16_pure_split_goal_1 : check_partial_solve_wit_16_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold MinResult in *.
  subst retval.
  match goal with |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[Hle Heq]|[Hle Heq]] end; rewrite Heq;
    try lia.
  all: first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_16_pure_split_goal_2 : check_partial_solve_wit_16_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  unfold MinResult in *.
  subst retval.
  match goal with |- context [Z.min ?a ?b] => destruct (Z.min_spec a b) as [[Hle Heq]|[Hle Heq]] end; rewrite Heq;
    try lia.
  all: first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_16_pure_split_goal_3 : check_partial_solve_wit_16_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_16_pure_split_goal_4 : check_partial_solve_wit_16_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_16_pure : check_partial_solve_wit_16_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_partial_solve_wit_16_pure_split_goal_1.
  - Goal_apply proof_of_check_partial_solve_wit_16_pure_split_goal_2.
  - Goal_apply proof_of_check_partial_solve_wit_16_pure_split_goal_3.
  - Goal_apply proof_of_check_partial_solve_wit_16_pure_split_goal_4.
Qed.

Lemma proof_of_check_partial_solve_wit_17_pure_split_goal_1 : check_partial_solve_wit_17_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_17_pure_split_goal_2 : check_partial_solve_wit_17_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_17_pure : check_partial_solve_wit_17_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_partial_solve_wit_17_pure_split_goal_1.
  - Goal_apply proof_of_check_partial_solve_wit_17_pure_split_goal_2.
Qed.

Lemma proof_of_check_partial_solve_wit_18_pure_split_goal_1 : check_partial_solve_wit_18_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_18_pure_split_goal_2 : check_partial_solve_wit_18_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  first [apply Z.quot_le_lower_bound | apply Z.quot_le_upper_bound]; lia.
Qed.

Lemma proof_of_check_partial_solve_wit_18_pure : check_partial_solve_wit_18_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_check_partial_solve_wit_18_pure_split_goal_1.
  - Goal_apply proof_of_check_partial_solve_wit_18_pure_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_5_split_goal_1 : solver_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos ((r - l) + n) n ltac:(lia) ltac:(lia)).
  cancel.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_5_split_goal_2 : solver_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos ((r - l) + n) n ltac:(lia) ltac:(lia)).
  cancel.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CandySearchPrefix, MaxMin.max_value_of_subset_with_default.
  right.
  split; [| reflexivity].
  intros [num add] [Hcandidate Hlt].
  unfold CandyArithmeticCandidate in Hcandidate.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_2 : solver_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos ((r - l) + n) n ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_3 : solver_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos ((r - l) + n) n ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_2_1_split_goal_1 : solver_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH4.
  apply candy_prefix_to_phase0_block__solver_quotient_routes.
  exact PreH20.
Qed.

Lemma proof_of_solver_entail_wit_2_1_split_goal_2 : solver_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst z.
  rewrite Z.quot_div_nonneg in PreH2 by lia.
  assert (Hqnonneg : 0 <= (k - 1) / cur) by
    (apply Z.div_pos; lia).
  assert (Hqpos : 0 < (k - 1) / cur) by lia.
  assert (Hinner : (k - 1) ÷ cur = (k - 1) / cur) by
    (apply Z.quot_div_nonneg; lia).
  rewrite Hinner in PreH1.
  rewrite Z.quot_div_nonneg in PreH1 by lia.
  rewrite Z.quot_div_nonneg by lia.
  unfold QuotientBlock.
  intros num Hnum.
  pose proof
    (quotient_block_plateau__solver_quotient_routes
       (k - 1) cur ltac:(lia) ltac:(lia) Hqpos) as [_ Hplateau].
  apply Hplateau.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_2_1_split_goal_3 : solver_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  apply Z.div_le_upper_bound; nia.
Qed.

Lemma proof_of_solver_entail_wit_2_1_split_goal_4 : solver_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_2_1_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_1 : solver_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH4.
  apply candy_prefix_to_phase0_block__solver_quotient_routes.
  exact PreH20.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_2 : solver_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst z.
  rewrite Z.quot_div_nonneg in PreH2 by lia.
  assert (Hqnonneg : 0 <= (k - 1) / cur) by
    (apply Z.div_pos; lia).
  assert (Hqpos : 0 < (k - 1) / cur) by lia.
  assert (Hinner : (k - 1) ÷ cur = (k - 1) / cur) by
    (apply Z.quot_div_nonneg; lia).
  rewrite Hinner.
  rewrite Z.quot_div_nonneg by lia.
  unfold QuotientBlock.
  intros num Hnum.
  pose proof
    (quotient_block_plateau__solver_quotient_routes
       (k - 1) cur ltac:(lia) ltac:(lia) Hqpos) as [_ Hplateau].
  apply Hplateau.
  exact Hnum.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_3 : solver_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  apply Z.div_le_upper_bound; nia.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_4 : solver_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_5 : solver_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst z.
  rewrite Z.quot_div_nonneg in PreH2 by lia.
  assert (Hqnonneg : 0 <= (k - 1) / cur) by
    (apply Z.div_pos; lia).
  assert (Hqpos : 0 < (k - 1) / cur) by lia.
  assert (Hinner : (k - 1) ÷ cur = (k - 1) / cur) by
    (apply Z.quot_div_nonneg; lia).
  rewrite Hinner.
  rewrite Z.quot_div_nonneg by lia.
  exact (proj1
    (quotient_block_plateau__solver_quotient_routes
       (k - 1) cur ltac:(lia) ltac:(lia) Hqpos)).
Qed.

Lemma proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_2_2_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_2_3_split_goal_1 : solver_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH4.
  apply candy_prefix_to_phase0_block__solver_quotient_routes.
  exact PreH20.
Qed.

Lemma proof_of_solver_entail_wit_2_3_split_goal_2 : solver_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst z.
  rewrite Z.quot_div_nonneg in PreH2 by lia.
  rewrite Z.quot_div_nonneg by lia.
  rewrite PreH2.
  apply quotient_block_zero__solver_quotient_routes; lia.
Qed.

Lemma proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_3_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst x.
  eapply candy_phase2_block_to_prefix__solver_init_close; eauto.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst R_2.
  eapply candy_max_transport__solver_final_semantics.
  - lia.
  - lia.
  - lia.
  - lia.
  - split; [exact PreH12 | exact PreH13].
  - rewrite <- Z.rem_mod_nonneg by lia. exact PreH2.
  - assumption.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_1_split_goal_1.
Qed.
