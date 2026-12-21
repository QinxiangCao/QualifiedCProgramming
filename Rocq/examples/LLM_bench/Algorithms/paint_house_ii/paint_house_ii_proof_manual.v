From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.paint_house_ii Require Import paint_house_ii_goal.
From SimpleC.EE.LLM_bench.Algorithms.paint_house_ii Require Import paint_house_ii_c_program.
#[local] Existing Instance paint_house_ii_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Algorithms.paint_house_ii Require Import paint_house_ii_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.paint_house_ii.paint_house_ii_lib.
Local Open Scope sac.

Lemma proof_of_paint_house_ii_entail_wit_1_split_goal_1 : paint_house_ii_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  unfold PaintHouseIIRowMinima.
  left. repeat split; reflexivity.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_1 : paint_house_ii_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_paint_house_ii_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_2_split_goal_1 : paint_house_ii_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  unfold PaintHouseIIColorMinima.
  split; [assumption |].
  left. unfold PaintHouseIIInf. repeat split; reflexivity.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_2_split_goal_2 : paint_house_ii_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || assumption).
  pose proof ((proj1 (paint_rows_iff costs_l n k inhabitant ltac:(lia)))
    ltac:(assumption)) as Hrows.
  apply Hrows. lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_2 : paint_house_ii_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_paint_house_ii_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_paint_house_ii_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_3_1_split_goal_1 : paint_house_ii_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold PaintHouseIIPrevSelection.
  destruct (Z.eq_dec c c); congruence.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_3_1_split_goal_2 : paint_house_ii_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  subst c.
  pose proof ((proj1 (paint_costs_iff costs_l n k inhabitant
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts_nil.
  assert (Hcost_bound : forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000).
  { intros r col Hr Hcol. unfold PaintCostAt. apply Hcosts_nil; assumption. }
  pose proof (PaintHouseIIDPState_values_bound__loop_core
    costs_l n k i min1 min2 min1_color ltac:(lia) Hcost_bound
    ltac:(assumption)) as [Hmin1 Hmin2].
  pose proof (Hcosts i min1_color ltac:(lia) ltac:(lia)) as Hcurrent.
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_3_1_split_goal_3 : paint_house_ii_entail_wit_3_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst c.
  pose proof ((proj1 (paint_costs_iff costs_l n k inhabitant
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  pose proof (Hcosts i min1_color ltac:(lia) ltac:(lia)) as Hcurrent.
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_3_1_split_goal_4 : paint_house_ii_entail_wit_3_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  subst c.
  pose proof ((proj1 (paint_costs_iff costs_l n k inhabitant
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  pose proof (Hcosts i min1_color ltac:(lia) ltac:(lia)) as Hcurrent.
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_3_1 : paint_house_ii_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_paint_house_ii_entail_wit_3_1_split_goal_1.
  - Goal_apply proof_of_paint_house_ii_entail_wit_3_1_split_goal_2.
  - Goal_apply proof_of_paint_house_ii_entail_wit_3_1_split_goal_3.
  - Goal_apply proof_of_paint_house_ii_entail_wit_3_1_split_goal_4.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_3_2_split_goal_1 : paint_house_ii_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold PaintHouseIIPrevSelection.
  destruct (Z.eq_dec c min1_color); congruence.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_3_2_split_goal_2 : paint_house_ii_entail_wit_3_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof ((proj1 (paint_costs_iff costs_l n k inhabitant
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts_nil.
  assert (Hcost_bound : forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000).
  { intros r col Hr Hcol. unfold PaintCostAt. apply Hcosts_nil; assumption. }
  pose proof (PaintHouseIIDPState_values_bound__loop_core
    costs_l n k i min1 min2 min1_color ltac:(lia) Hcost_bound
    ltac:(assumption)) as [Hmin1 Hmin2].
  pose proof (Hcosts i c ltac:(lia) ltac:(lia)) as Hcurrent.
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_3_2_split_goal_3 : paint_house_ii_entail_wit_3_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof ((proj1 (paint_costs_iff costs_l n k inhabitant
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  pose proof (Hcosts i c ltac:(lia) ltac:(lia)) as Hcurrent.
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_3_2_split_goal_4 : paint_house_ii_entail_wit_3_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof ((proj1 (paint_costs_iff costs_l n k inhabitant
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  pose proof (Hcosts i c ltac:(lia) ltac:(lia)) as Hcurrent.
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_3_2 : paint_house_ii_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_paint_house_ii_entail_wit_3_2_split_goal_1.
  - Goal_apply proof_of_paint_house_ii_entail_wit_3_2_split_goal_2.
  - Goal_apply proof_of_paint_house_ii_entail_wit_3_2_split_goal_3.
  - Goal_apply proof_of_paint_house_ii_entail_wit_3_2_split_goal_4.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_1_split_goal_1 : paint_house_ii_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  assert (Hinner : 0 <= i < n /\ 0 <= c <= k /\
    PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { split; [lia |]. split; [lia | assumption]. }
  assert (Hcost_at : PaintCostAt costs_l i c = Znth c (Znth i costs_l inhabitant) 0).
  { unfold PaintCostAt. rewrite (Znth_indep costs_l i nil inhabitant) by lia.
    reflexivity. }
  assert (Hnext : 0 <= i < n /\ 0 <= c + 1 <= k /\ PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color
      (prev + Znth c (Znth i costs_l inhabitant) 0) new_min1 c).
  { eapply PaintHouseIIInnerState_update_best__loop_core
      with (prev := prev) (new_min2 := new_min2) (new_color := new_min1_color);
      [lia | lia | eassumption | rewrite Hcost_at; reflexivity | exact Hinner]. }
  exact (proj2 (proj2 Hnext)).
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_1_split_goal_2 : paint_house_ii_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(lia) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  change (forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000) in Hcosts.
  assert (Hinner : 0 <= i < n /\ 0 <= c <= k /\
    PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { split; [lia |]. split; [lia | assumption]. }
  pose proof (PaintHouseIIInnerState_values_bound__loop_core
    costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color
    ltac:(lia) Hcosts Hinner) as [Hnew1 [Hnew2 Hnewcolor]].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_1 : paint_house_ii_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_paint_house_ii_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_paint_house_ii_entail_wit_4_1_split_goal_2.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_2_split_goal_1 : paint_house_ii_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  assert (Hinner : 0 <= i < n /\ 0 <= c <= k /\
    PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { split; [lia |]. split; [lia | assumption]. }
  assert (Hcost_at : PaintCostAt costs_l i c = Znth c (Znth i costs_l inhabitant) 0).
  { unfold PaintCostAt. rewrite (Znth_indep costs_l i nil inhabitant) by lia.
    reflexivity. }
  assert (Hnext : 0 <= i < n /\ 0 <= c + 1 <= k /\ PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color
      new_min1 (prev + Znth c (Znth i costs_l inhabitant) 0) new_min1_color).
  { eapply PaintHouseIIInnerState_update_second__loop_core
      with (prev := prev) (new_min2 := new_min2);
      [lia | lia | lia | eassumption | rewrite Hcost_at; reflexivity | exact Hinner]. }
  exact (proj2 (proj2 Hnext)).
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_2_split_goal_2 : paint_house_ii_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(lia) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  change (forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000) in Hcosts.
  assert (Hinner : 0 <= i < n /\ 0 <= c <= k /\
    PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { split; [lia |]. split; [lia | assumption]. }
  pose proof (PaintHouseIIInnerState_values_bound__loop_core
    costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color
    ltac:(lia) Hcosts Hinner) as [Hnew1 [Hnew2 Hnewcolor]].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_2_split_goal_3 : paint_house_ii_entail_wit_4_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(lia) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  change (forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000) in Hcosts.
  assert (Hinner : 0 <= i < n /\ 0 <= c <= k /\
    PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { split; [lia |]. split; [lia | assumption]. }
  pose proof (PaintHouseIIInnerState_values_bound__loop_core
    costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color
    ltac:(lia) Hcosts Hinner) as [Hnew1 [Hnew2 Hnewcolor]].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_2_split_goal_4 : paint_house_ii_entail_wit_4_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(lia) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  change (forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000) in Hcosts.
  assert (Hinner : 0 <= i < n /\ 0 <= c <= k /\
    PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { split; [lia |]. split; [lia | assumption]. }
  pose proof (PaintHouseIIInnerState_values_bound__loop_core
    costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color
    ltac:(lia) Hcosts Hinner) as [Hnew1 [Hnew2 Hnewcolor]].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_2 : paint_house_ii_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_paint_house_ii_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_paint_house_ii_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_paint_house_ii_entail_wit_4_2_split_goal_3.
  - Goal_apply proof_of_paint_house_ii_entail_wit_4_2_split_goal_4.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_3_split_goal_1 : paint_house_ii_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(lia) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  change (forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000) in Hcosts.
  assert (Hinner : 0 <= i < n /\ 0 <= c <= k /\
    PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { split; [lia |]. split; [lia | assumption]. }
  assert (Hcost_at : PaintCostAt costs_l i c = Znth c (Znth i costs_l inhabitant) 0).
  { unfold PaintCostAt. rewrite (Znth_indep costs_l i nil inhabitant) by lia.
    reflexivity. }
  pose proof (PaintHouseIIDPState_values_bound__loop_core
    costs_l n k i min1 min2 min1_color ltac:(lia) Hcosts ltac:(assumption))
    as [Hmin1 Hmin2].
  pose proof (Hcosts i c ltac:(lia) ltac:(lia)) as Hcurrent_cost.
  rewrite Hcost_at in Hcurrent_cost.
  assert (Htotal_bound : prev + Znth c (Znth i costs_l inhabitant) 0 < PaintHouseIIInf).
  { assert (Hselection : PaintHouseIIPrevSelection min1 min2 min1_color c prev) by assumption.
    unfold PaintHouseIIPrevSelection in Hselection.
    destruct (Z.eq_dec c min1_color); subst prev; unfold PaintHouseIIInf; lia. }
  assert (Hnext : 0 <= i < n /\ 0 <= c + 1 <= k /\ PaintHouseIIColorMinima costs_l n k i (c + 1) min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { eapply PaintHouseIIInnerState_keep__loop_core
      with (prev := prev) (total := prev + Znth c (Znth i costs_l inhabitant) 0);
      [lia | lia | lia | exact Htotal_bound | eassumption |
       rewrite Hcost_at; reflexivity | exact Hinner]. }
  exact (proj2 (proj2 Hnext)).
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_3_split_goal_2 : paint_house_ii_entail_wit_4_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(lia) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  change (forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000) in Hcosts.
  assert (Hinner : 0 <= i < n /\ 0 <= c <= k /\
    PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { split; [lia |]. split; [lia | assumption]. }
  pose proof (PaintHouseIIInnerState_values_bound__loop_core
    costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color
    ltac:(lia) Hcosts Hinner) as [Hnew1 [Hnew2 Hnewcolor]].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_3_split_goal_3 : paint_house_ii_entail_wit_4_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(lia) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  change (forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000) in Hcosts.
  assert (Hinner : 0 <= i < n /\ 0 <= c <= k /\
    PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { split; [lia |]. split; [lia | assumption]. }
  pose proof (PaintHouseIIInnerState_values_bound__loop_core
    costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color
    ltac:(lia) Hcosts Hinner) as [Hnew1 [Hnew2 Hnewcolor]].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_3_split_goal_4 : paint_house_ii_entail_wit_4_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(lia) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  change (forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000) in Hcosts.
  assert (Hinner : 0 <= i < n /\ 0 <= c <= k /\
    PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { split; [lia |]. split; [lia | assumption]. }
  pose proof (PaintHouseIIInnerState_values_bound__loop_core
    costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color
    ltac:(lia) Hcosts Hinner) as [Hnew1 [Hnew2 Hnewcolor]].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_3_split_goal_5 : paint_house_ii_entail_wit_4_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(assumption).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(lia) ltac:(assumption))) ltac:(split; assumption)) as Hcosts.
  change (forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000) in Hcosts.
  assert (Hinner : 0 <= i < n /\ 0 <= c <= k /\
    PaintHouseIIColorMinima costs_l n k i c min1 min2 min1_color
      new_min1 new_min2 new_min1_color).
  { split; [lia |]. split; [lia | assumption]. }
  pose proof (PaintHouseIIInnerState_values_bound__loop_core
    costs_l n k i c min1 min2 min1_color new_min1 new_min2 new_min1_color
    ltac:(lia) Hcosts Hinner) as [Hnew1 [Hnew2 Hnewcolor]].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_4_3 : paint_house_ii_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_paint_house_ii_entail_wit_4_3_split_goal_1.
  - Goal_apply proof_of_paint_house_ii_entail_wit_4_3_split_goal_2.
  - Goal_apply proof_of_paint_house_ii_entail_wit_4_3_split_goal_3.
  - Goal_apply proof_of_paint_house_ii_entail_wit_4_3_split_goal_4.
  - Goal_apply proof_of_paint_house_ii_entail_wit_4_3_split_goal_5.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_5_split_goal_1 : paint_house_ii_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts_nil.
  assert (Hcost_bound : forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000).
  { intros r col Hr Hcol. unfold PaintCostAt. apply Hcosts_nil; assumption. }
  pose proof (PaintHouseIIDPState_values_bound__loop_core
    costs_l n k i min1 min2 min1_color ltac:(lia) Hcost_bound
    ltac:(assumption)) as [Hmin1 Hmin2].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_5_split_goal_2 : paint_house_ii_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts_nil.
  assert (Hcost_bound : forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000).
  { intros r col Hr Hcol. unfold PaintCostAt. apply Hcosts_nil; assumption. }
  pose proof (PaintHouseIIDPState_values_bound__loop_core
    costs_l n k i min1 min2 min1_color ltac:(lia) Hcost_bound
    ltac:(assumption)) as [Hmin1 Hmin2].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_5_split_goal_3 : paint_house_ii_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts_nil.
  assert (Hcost_bound : forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000).
  { intros r col Hr Hcol. unfold PaintCostAt. apply Hcosts_nil; assumption. }
  pose proof (PaintHouseIIDPState_values_bound__loop_core
    costs_l n k i min1 min2 min1_color ltac:(lia) Hcost_bound
    ltac:(assumption)) as [Hmin1 Hmin2].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_5_split_goal_4 : paint_house_ii_entail_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof ((proj1 (paint_costs_iff costs_l n k nil
    ltac:(assumption) ltac:(assumption))) ltac:(split; assumption)) as Hcosts_nil.
  assert (Hcost_bound : forall r col, 0 <= r < n -> 0 <= col < k ->
    0 <= PaintCostAt costs_l r col <= 10000).
  { intros r col Hr Hcol. unfold PaintCostAt. apply Hcosts_nil; assumption. }
  pose proof (PaintHouseIIDPState_values_bound__loop_core
    costs_l n k i min1 min2 min1_color ltac:(lia) Hcost_bound
    ltac:(assumption)) as [Hmin1 Hmin2].
  lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_5_split_goal_5 : paint_house_ii_entail_wit_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hdp : PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)
    by assumption.
  unfold PaintHouseIIRowMinima in Hdp.
  destruct Hdp as [[_ [_ [_ Hcolor]]] | [Hrow [Hbest _]]].
  - subst min1_color. lia.
  - pose proof (PaintHouseIIPrefixCost_color_bound__loop_core
      costs_l n k i min1_color min1 Hrow (proj1 Hbest)) as Hcolor.
    lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_5_split_goal_6 : paint_house_ii_entail_wit_5_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  assert (Hdp : PaintHouseIIRowMinima costs_l n k i min1 min2 min1_color)
    by assumption.
  unfold PaintHouseIIRowMinima in Hdp.
  destruct Hdp as [[_ [_ [_ Hcolor]]] | [Hrow [Hbest _]]].
  - subst min1_color. lia.
  - pose proof (PaintHouseIIPrefixCost_color_bound__loop_core
      costs_l n k i min1_color min1 Hrow (proj1 Hbest)) as Hcolor.
    lia.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_5 : paint_house_ii_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_paint_house_ii_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_paint_house_ii_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_paint_house_ii_entail_wit_5_split_goal_3.
  - Goal_apply proof_of_paint_house_ii_entail_wit_5_split_goal_4.
  - Goal_apply proof_of_paint_house_ii_entail_wit_5_split_goal_5.
  - Goal_apply proof_of_paint_house_ii_entail_wit_5_split_goal_6.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_6_split_goal_1 : paint_house_ii_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (c = k) by lia.
  subst c.
  dump_pre_spatial.
  apply (proj2 (PaintHouseIIInnerState_completed_row__loop_core
    costs_l n k i min1 min2 min1_color
    new_min1 new_min2 new_min1_color ltac:(lia) ltac:(split; [lia|]; split; [lia|assumption]))).
Qed.

Lemma proof_of_paint_house_ii_entail_wit_6_split_goal_spatial : paint_house_ii_entail_wit_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength costs_l) by lia.
  rewrite (Znth_indep costs_l i inhabitant nil Hi).
  pose proof (IntPtrArray2.missing_i_merge_to_full
    costs i n row_ptr costs_l (Znth i costs_l nil) ltac:(lia)) as Hmerge.
  rewrite replace_Znth_Znth in Hmerge by lia.
  change IntPtrArray2.ElemArray.full with IntArray.full in Hmerge.
  sep_apply_r_atomic Hmerge.
  cancel (IntPtrArray2.missing_i costs n i row_ptr costs_l).
  cancel (IntArray.full row_ptr (Zlength (Znth i costs_l nil)) (Znth i costs_l nil)).
  replace (costs + i * ptr_size_Z) with (costs + i * 4)
    by (rewrite ptr_size_Z_eq_4; lia).
  cancel.
Qed.

Lemma proof_of_paint_house_ii_entail_wit_6 : paint_house_ii_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_paint_house_ii_entail_wit_6_split_goal_spatial.
  - Goal_apply proof_of_paint_house_ii_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_paint_house_ii_return_wit_1_split_goal_1 : paint_house_ii_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  eapply PaintHouseIIDPState_answer__answer; eauto.
Qed.

Lemma proof_of_paint_house_ii_return_wit_1 : paint_house_ii_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_paint_house_ii_return_wit_1_split_goal_1.
Qed.

