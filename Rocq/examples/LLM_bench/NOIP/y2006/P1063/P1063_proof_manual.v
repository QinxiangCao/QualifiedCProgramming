From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1063 Require Import P1063_goal.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1063 Require Import P1063_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1063.P1063_lib.
Local Open Scope sac.

Lemma proof_of_max_necklace_energy_safety_wit_17_split_goal_1 : max_necklace_energy_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heads n labels).
  Intros_p labels_length.
  dump_pre_spatial.
  assert (first_range : 1 <= Znth (Z.rem start n) labels 0 <= 1000).
  { apply necklace_label_bounds__gain_bounds; [assumption | assumption | lia]. }
  assert (second_range : 1 <= Znth (Z.rem (split + 1) n) labels 0 <= 1000).
  { apply necklace_label_bounds__gain_bounds; [assumption | assumption | lia]. }
  assert (third_range : 1 <= Znth (Z.rem (end_ + 1) n) labels 0 <= 1000).
  { apply necklace_label_bounds__gain_bounds; [assumption | assumption | lia]. }
  pose proof (necklace_triple_product_range__gain_bounds
    (Znth (Z.rem start n) labels 0) (Znth (Z.rem (split + 1) n) labels 0) (Znth (Z.rem (end_ + 1) n) labels 0)
    first_range second_range third_range) as product_range.
  lia.
Qed.

Lemma proof_of_max_necklace_energy_safety_wit_17_split_goal_2 : max_necklace_energy_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heads n labels).
  Intros_p labels_length.
  dump_pre_spatial.
  assert (first_range : 1 <= Znth (Z.rem start n) labels 0 <= 1000).
  { apply necklace_label_bounds__gain_bounds; [assumption | assumption | lia]. }
  assert (second_range : 1 <= Znth (Z.rem (split + 1) n) labels 0 <= 1000).
  { apply necklace_label_bounds__gain_bounds; [assumption | assumption | lia]. }
  assert (third_range : 1 <= Znth (Z.rem (end_ + 1) n) labels 0 <= 1000).
  { apply necklace_label_bounds__gain_bounds; [assumption | assumption | lia]. }
  pose proof (necklace_triple_product_range__gain_bounds
    (Znth (Z.rem start n) labels 0) (Znth (Z.rem (split + 1) n) labels 0) (Znth (Z.rem (end_ + 1) n) labels 0)
    first_range second_range third_range) as product_range.
  lia.
Qed.

Lemma proof_of_max_necklace_energy_safety_wit_17 : max_necklace_energy_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_necklace_energy_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_max_necklace_energy_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_max_necklace_energy_safety_wit_20_split_goal_1 : max_necklace_energy_safety_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heads n labels).
  Intros_p labels_length.
  dump_pre_spatial.
  assert (first_range : 1 <= Znth (Z.rem start n) labels 0 <= 1000).
  { apply necklace_label_bounds__gain_bounds; [assumption | assumption | lia]. }
  assert (second_range : 1 <= Znth (Z.rem (split + 1) n) labels 0 <= 1000).
  { apply necklace_label_bounds__gain_bounds; [assumption | assumption | lia]. }
  pose proof (necklace_double_product_range__gain_bounds
    (Znth (Z.rem start n) labels 0) (Znth (Z.rem (split + 1) n) labels 0)
    first_range second_range) as product_range.
  lia.
Qed.

Lemma proof_of_max_necklace_energy_safety_wit_20_split_goal_2 : max_necklace_energy_safety_wit_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength heads n labels).
  Intros_p labels_length.
  dump_pre_spatial.
  assert (first_range : 1 <= Znth (Z.rem start n) labels 0 <= 1000).
  { apply necklace_label_bounds__gain_bounds; [assumption | assumption | lia]. }
  assert (second_range : 1 <= Znth (Z.rem (split + 1) n) labels 0 <= 1000).
  { apply necklace_label_bounds__gain_bounds; [assumption | assumption | lia]. }
  pose proof (necklace_double_product_range__gain_bounds
    (Znth (Z.rem start n) labels 0) (Znth (Z.rem (split + 1) n) labels 0)
    first_range second_range) as product_range.
  lia.
Qed.

Lemma proof_of_max_necklace_energy_safety_wit_20 : max_necklace_energy_safety_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_necklace_energy_safety_wit_20_split_goal_1.
  - Goal_apply proof_of_max_necklace_energy_safety_wit_20_split_goal_2.
Qed.

Lemma proof_of_max_necklace_energy_safety_wit_26_split_goal_1 : max_necklace_energy_safety_wit_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength energy 200 200 table).
  Intros_p Hrows.
  prop_apply_p (IntArray.full_Zlength heads n labels).
  Intros_p Hlabels.
  dump_pre_spatial.
  rewrite (Znth_indep table start (@inhabitant (list Z) _) nil) by lia.
  rewrite (Znth_indep table (split + 1) (@inhabitant (list Z) _) nil) by lia.
  pose proof (necklace_candidate_bounds__candidate_bounds labels n table length start split end_
    ltac:(lia) Hlabels PreH17 PreH19 PreH20 ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia)) as [Hsum [Hgain Hmax]].
  repeat rewrite Z.rem_mod_nonneg by lia.
  unfold necklace_gain, necklace_head in Hgain, Hmax.
  lia.
Qed.

Lemma proof_of_max_necklace_energy_safety_wit_26_split_goal_2 : max_necklace_energy_safety_wit_26_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength energy 200 200 table).
  Intros_p Hrows.
  prop_apply_p (IntArray.full_Zlength heads n labels).
  Intros_p Hlabels.
  dump_pre_spatial.
  rewrite (Znth_indep table start (@inhabitant (list Z) _) nil) by lia.
  rewrite (Znth_indep table (split + 1) (@inhabitant (list Z) _) nil) by lia.
  pose proof (necklace_candidate_bounds__candidate_bounds labels n table length start split end_
    ltac:(lia) Hlabels PreH17 PreH19 PreH20 ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia)) as [Hsum [Hgain Hmax]].
  repeat rewrite Z.rem_mod_nonneg by lia.
  unfold necklace_gain, necklace_head in Hgain, Hmax.
  lia.
Qed.

Lemma proof_of_max_necklace_energy_safety_wit_26 : max_necklace_energy_safety_wit_26.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_necklace_energy_safety_wit_26_split_goal_1.
  - Goal_apply proof_of_max_necklace_energy_safety_wit_26_split_goal_2.
Qed.

Lemma proof_of_max_necklace_energy_safety_wit_27_split_goal_1 : max_necklace_energy_safety_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength energy 200 200 table).
  Intros_p Hrows.
  prop_apply_p (IntArray.full_Zlength heads n labels).
  Intros_p Hlabels.
  dump_pre_spatial.
  rewrite (Znth_indep table start (@inhabitant (list Z) _) nil) by lia.
  rewrite (Znth_indep table (split + 1) (@inhabitant (list Z) _) nil) by lia.
  pose proof (necklace_candidate_bounds__candidate_bounds labels n table length start split end_
    ltac:(lia) Hlabels PreH17 PreH19 PreH20 ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia)) as [Hsum [Hgain Hmax]].
  repeat rewrite Z.rem_mod_nonneg by lia.
  unfold necklace_gain, necklace_head in Hgain, Hmax.
  lia.
Qed.

Lemma proof_of_max_necklace_energy_safety_wit_27_split_goal_2 : max_necklace_energy_safety_wit_27_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength energy 200 200 table).
  Intros_p Hrows.
  prop_apply_p (IntArray.full_Zlength heads n labels).
  Intros_p Hlabels.
  dump_pre_spatial.
  rewrite (Znth_indep table start (@inhabitant (list Z) _) nil) by lia.
  rewrite (Znth_indep table (split + 1) (@inhabitant (list Z) _) nil) by lia.
  pose proof (necklace_candidate_bounds__candidate_bounds labels n table length start split end_
    ltac:(lia) Hlabels PreH17 PreH19 PreH20 ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia)) as [Hsum [Hgain Hmax]].
  repeat rewrite Z.rem_mod_nonneg by lia.
  unfold necklace_gain, necklace_head in Hgain, Hmax.
  lia.
Qed.

Lemma proof_of_max_necklace_energy_safety_wit_27 : max_necklace_energy_safety_wit_27.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_necklace_energy_safety_wit_27_split_goal_1.
  - Goal_apply proof_of_max_necklace_energy_safety_wit_27_split_goal_2.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_1_split_goal_1 : max_necklace_energy_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold NecklaceSolved.
  intros i j Hrange Hend Hcompleted.
  lia.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_1 : max_necklace_energy_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_1_split_goal_1.

Qed.

Lemma proof_of_max_necklace_energy_entail_wit_2_split_goal_1 : max_necklace_energy_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply necklace_init_step__initialization; eauto; lia.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_2 : max_necklace_energy_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_3_split_goal_1 : max_necklace_energy_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold NecklaceSolved in *.
  intros i j Hrange Hend Hcompleted.
  apply PreH9; auto.
  right; lia.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_3 : max_necklace_energy_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_3_split_goal_1.

Qed.

Lemma proof_of_max_necklace_energy_entail_wit_4_split_goal_1 : max_necklace_energy_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (answer = 0) by auto.
  subst answer.
  unfold NecklaceRingPrefix, MaxMin.max_value_of_subset, MaxMin.max_object_of_subset.
  exists 0; split; [|reflexivity].
  split; [now left|].
  intros value [-> | (i & Hi & _)].
  - lia.
  - lia.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_4 : max_necklace_energy_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_4_split_goal_1.

Qed.

Lemma proof_of_max_necklace_energy_entail_wit_5_split_goal_1 : max_necklace_energy_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold NecklaceSplitPrefix, MaxMin.max_value_of_subset, MaxMin.max_object_of_subset.
  exists 0; split; [|reflexivity].
  split; [now left|].
  intros value [-> | (k & x & y & Hk & _)].
  - lia.
  - lia.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_5_split_goal_2 : max_necklace_energy_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj2 (Z.rem_bound_pos ((start + length - 1) + 1) n ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_5_split_goal_3 : max_necklace_energy_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj1 (Z.rem_bound_pos ((start + length - 1) + 1) n ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_5_split_goal_4 : max_necklace_energy_entail_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj2 (Z.rem_bound_pos (start + 1) n ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_5_split_goal_5 : max_necklace_energy_entail_wit_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj1 (Z.rem_bound_pos (start + 1) n ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_5_split_goal_6 : max_necklace_energy_entail_wit_5_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj2 (Z.rem_bound_pos start n ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_5_split_goal_7 : max_necklace_energy_entail_wit_5_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  exact (proj1 (Z.rem_bound_pos start n ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_5 : max_necklace_energy_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_5_split_goal_3.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_5_split_goal_4.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_5_split_goal_5.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_5_split_goal_6.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_5_split_goal_7.

Qed.

Lemma proof_of_max_necklace_energy_entail_wit_6_1 : max_necklace_energy_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray2.full_Zlength energy 200 200 table).
  Intros_p Hrows.
  Exists table.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: try (apply Z.rem_bound_pos_pos; lia).
    all: try (pose proof (Z.rem_bound_pos_pos ((split + 1) + 1) n ltac:(lia) ltac:(lia)); lia).
    pose proof (necklace_split_advance__split_progress labels n table
      length start split end_ best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      PreH21 PreH22) as Hmax.
    rewrite (Znth_indep table start (@inhabitant (list Z) _) nil) in PreH1 |- * by lia.
    rewrite (Znth_indep table (split + 1) (@inhabitant (list Z) _) nil) in PreH1 |- * by lia.
    unfold necklace_gain, necklace_head in Hmax.
    repeat rewrite Z.rem_mod_nonneg in PreH1 |- * by lia.
    rewrite Z.max_r in Hmax by lia.
    exact Hmax.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_6_2 : max_necklace_energy_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray2.full_Zlength energy 200 200 table).
  Intros_p Hrows.
  Exists table.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: try (apply Z.rem_bound_pos_pos; lia).
    all: try (pose proof (Z.rem_bound_pos_pos ((split + 1) + 1) n ltac:(lia) ltac:(lia)); lia).
    pose proof (necklace_split_advance__split_progress labels n table
      length start split end_ best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
      PreH21 PreH22) as Hmax.
    rewrite (Znth_indep table start (@inhabitant (list Z) _) nil) in PreH1 by lia.
    rewrite (Znth_indep table (split + 1) (@inhabitant (list Z) _) nil) in PreH1 by lia.
    unfold necklace_gain, necklace_head in Hmax.
    repeat rewrite Z.rem_mod_nonneg in PreH1 by lia.
    rewrite Z.max_l in Hmax by lia.
    exact Hmax.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_7_1 : max_necklace_energy_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose (updated := replace_Znth start
    (replace_Znth end_ best (Znth start table (@inhabitant (list Z) _))) table).
  fold updated.
  Exists updated.
  split_pure_spatial.
  - cancel.
  - assert (Hindex : 0 <= start < 200) by lia.
    prop_apply_p (IntArray2.full_Zlength energy 200 200 updated).
    Intros_p Hrows.
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i energy start 200 200 updated Hindex).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr energy 200 start) 200
      (Znth start updated nil)).
    Intros_p Hcols.
    assert (HrowsOld : Zlength table = 200).
    { unfold updated in Hrows. rewrite Zlength_replace_Znth in Hrows. exact Hrows. }
    assert (HcolsOld : Zlength (Znth start table (@inhabitant (list Z) _)) = 200).
    { unfold updated in Hcols. rewrite Znth_replace_Znth_Same in Hcols by lia.
      rewrite Zlength_replace_Znth in Hcols. exact Hcols. }
    assert (Hprogress : NecklaceSolved labels n updated length (start + 1)).
    { unfold updated. eapply necklace_fill_cell__interval_update; try lia; try assumption.
      match goal with H : NecklaceSplitPrefix _ _ _ _ _ _ |- _ =>
        now replace split with end_ in H by lia
      end. }
    split_pures; try (dump_pre_spatial; solve [assumption | lia]).
    all: dump_pre_spatial; try solve [intros; lia | auto].
    intros Hfull.
    pose proof (Hprogress start end_ ltac:(lia) ltac:(lia) ltac:(right; lia)) as Hopt.
    unfold updated in Hopt.
    rewrite !Znth_replace_Znth_Same in Hopt by lia.
    replace end_ with (start + n - 1) in Hopt by lia.
    match goal with H : length = n -> NecklaceRingPrefix _ _ _ _ |- _ =>
      pose proof (necklace_extend_ring__interval_update labels n start answer best
                    ltac:(lia) (H Hfull) Hopt) as Hring
    end.
    rewrite Z.max_r in Hring by lia.
    exact Hring.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_7_2 : max_necklace_energy_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose (updated := replace_Znth start
    (replace_Znth end_ best (Znth start table (@inhabitant (list Z) _))) table).
  fold updated.
  Exists updated.
  split_pure_spatial.
  - cancel.
  - assert (Hindex : 0 <= start < 200) by lia.
    prop_apply_p (IntArray2.full_Zlength energy 200 200 updated).
    Intros_p Hrows.
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i energy start 200 200 updated Hindex).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr energy 200 start) 200
      (Znth start updated nil)).
    Intros_p Hcols.
    assert (HrowsOld : Zlength table = 200).
    { unfold updated in Hrows. rewrite Zlength_replace_Znth in Hrows. exact Hrows. }
    assert (HcolsOld : Zlength (Znth start table (@inhabitant (list Z) _)) = 200).
    { unfold updated in Hcols. rewrite Znth_replace_Znth_Same in Hcols by lia.
      rewrite Zlength_replace_Znth in Hcols. exact Hcols. }
    assert (Hprogress : NecklaceSolved labels n updated length (start + 1)).
    { unfold updated. eapply necklace_fill_cell__interval_update; try lia; try assumption.
      match goal with H : NecklaceSplitPrefix _ _ _ _ _ _ |- _ =>
        now replace split with end_ in H by lia
      end. }
    split_pures; try (dump_pre_spatial; solve [assumption | lia]).
    all: dump_pre_spatial; intros; first [assumption | lia | auto].

Qed.

Lemma proof_of_max_necklace_energy_entail_wit_7_3 : max_necklace_energy_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose (updated := replace_Znth start
    (replace_Znth end_ best (Znth start table (@inhabitant (list Z) _))) table).
  fold updated.
  Exists updated.
  split_pure_spatial.
  - cancel.
  - assert (Hindex : 0 <= start < 200) by lia.
    prop_apply_p (IntArray2.full_Zlength energy 200 200 updated).
    Intros_p Hrows.
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i energy start 200 200 updated Hindex).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr energy 200 start) 200
      (Znth start updated nil)).
    Intros_p Hcols.
    assert (HrowsOld : Zlength table = 200).
    { unfold updated in Hrows. rewrite Zlength_replace_Znth in Hrows. exact Hrows. }
    assert (HcolsOld : Zlength (Znth start table (@inhabitant (list Z) _)) = 200).
    { unfold updated in Hcols. rewrite Znth_replace_Znth_Same in Hcols by lia.
      rewrite Zlength_replace_Znth in Hcols. exact Hcols. }
    assert (Hprogress : NecklaceSolved labels n updated length (start + 1)).
    { unfold updated. eapply necklace_fill_cell__interval_update; try lia; try assumption.
      match goal with H : NecklaceSplitPrefix _ _ _ _ _ _ |- _ =>
        now replace split with end_ in H by lia
      end. }
    split_pures; try (dump_pre_spatial; solve [assumption | lia]).
    all: dump_pre_spatial; try solve [intros; lia | auto].
    intros Hfull.
    pose proof (Hprogress start end_ ltac:(lia) ltac:(lia) ltac:(right; lia)) as Hopt.
    unfold updated in Hopt.
    rewrite !Znth_replace_Znth_Same in Hopt by lia.
    replace end_ with (start + n - 1) in Hopt by lia.
    match goal with H : length = n -> NecklaceRingPrefix _ _ _ _ |- _ =>
      pose proof (necklace_extend_ring__interval_update labels n start answer best
                    ltac:(lia) (H Hfull) Hopt) as Hring
    end.
    rewrite Z.max_l in Hring by lia.
    exact Hring.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_8_split_goal_1 : max_necklace_energy_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply necklace_ring_answer__ring_exit; try eassumption; try lia.
  replace (n + 1) with start by lia.
  apply PreH13; lia.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_8_split_goal_2 : max_necklace_energy_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros i j Hij Hj Hspan.
  apply PreH11; try assumption.
  destruct Hspan as [Hshort|[Hlen Hi]]; [|lia].
  destruct (Z.eq_dec (j - i + 1) length) as [Hlen|Hlen].
  - right; lia.
  - left; lia.
Qed.

Lemma proof_of_max_necklace_energy_entail_wit_8 : max_necklace_energy_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_max_necklace_energy_entail_wit_8_split_goal_2.

Qed.
