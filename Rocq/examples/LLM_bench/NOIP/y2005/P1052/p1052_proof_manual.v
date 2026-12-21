From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1052 Require Import p1052_goal.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1052 Require Import p1052_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1052.p1052_lib.
Local Open Scope sac.

Lemma proof_of_min_stone_landings_safety_wit_24_split_goal_1 : min_stone_landings_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros_p Hlength.
  pose proof (proj1 (Forall_Znth (Z.ge (length - 1)) 0 locations) PreH14 i ltac:(lia)) as Hupper.
  dump_pre_spatial.
  first [lia | int_auto].
Qed.

Lemma proof_of_min_stone_landings_safety_wit_24_split_goal_2 : min_stone_landings_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros_p Hlength.
  pose proof (proj1 (Forall_Znth (Z.le 1) 0 locations) PreH13 i ltac:(lia)) as Hlower.
  dump_pre_spatial.
  first [lia | int_auto].
Qed.

Lemma proof_of_min_stone_landings_safety_wit_24 : min_stone_landings_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_min_stone_landings_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_min_stone_landings_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_1_split_goal_1 : min_stone_landings_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_min_stone_landings_entail_wit_1 : min_stone_landings_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_stone_landings_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_2_1 : min_stone_landings_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros_p Hlength.
  assert (Hstep : FixedJumpHits (sublist 0 (i + 1) locations) min_jump =
    FixedJumpHits (sublist 0 i locations) min_jump + 1).
  { rewrite fixed_prefix_step__fixed_scan by (try assumption; lia).
    match goal with
    | H : Z.rem (Znth i locations 0) min_jump = 0 |- _ => rewrite H
    end.
    reflexivity. }
  split_pure_spatial.
  - cancel (IntArray.full stones stone_count locations).
    cancel (IntArray.undef_seg cost 0 9302).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_2_2_split_goal_1 : min_stone_landings_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hindex : 0 <= i < Zlength locations).
  { split; try lia.
    destruct (Z_lt_ge_dec i (Zlength locations)) as [Hlt|Hge]; try lia.
    assert (Hvalue : Znth i locations 0 = 0).
    { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Hge. lia. }
    match goal with
    | H : Z.rem (Znth i locations 0) min_jump <> 0 |- _ =>
        rewrite Hvalue, Z.rem_0_l in H by lia; contradiction
    end. }
  rewrite fixed_prefix_step__fixed_scan by (try assumption; lia).
  destruct (Z.eqb_spec (Z.rem (Znth i locations 0) min_jump) 0); lia.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_2_2 : min_stone_landings_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_stone_landings_entail_wit_2_2_split_goal_1.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_3 : min_stone_landings_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists (0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.full stones stone_count locations).
    cancel (IntArray.undef_seg cost (0 + 1) 9302).
    sep_apply_r_atomic (IntArray.seg_single cost 0 0). cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try nia.
    apply landing_origin__initial_table; try assumption; nia.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_4_1 : min_stone_landings_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros_p Hlength.
  assert (Hsite : length = Znth (i + 1) (RiverEvents locations length) 0).
  { replace i with (Zlength locations) by lia. symmetry. apply event_bridge__event_entries. }
  pose proof (compact_coordinate_step__event_entries (RiverEvents locations length) gap_limit i ltac:(lia)) as Hstep.
  assert (Hcap : gap_limit = Z.min gap_limit (length - previous)) by (rewrite Z.min_l by lia; reflexivity).
  rewrite <- Hsite, <- PreH24, <- Hcap, <- PreH27 in Hstep.
  Exists table.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; first [assumption | symmetry; assumption | lia].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_4_2 : min_stone_landings_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros_p Hlength.
  assert (Hsite : length = Znth (i + 1) (RiverEvents locations length) 0).
  { replace i with (Zlength locations) by lia. symmetry. apply event_bridge__event_entries. }
  assert (Hlast : 0 <= i - 1 < Zlength locations) by lia.
  pose proof (event_stone_bounds__event_entries locations length (i - 1) Hlast PreH15 PreH16) as Hbounds.
  assert (Hprevious : previous = Znth (i - 1) locations 0).
  { rewrite PreH24. replace i with (i - 1 + 1) at 1 by lia.
    apply event_stone__event_entries. exact Hlast. }
  pose proof (compact_coordinate_step__event_entries (RiverEvents locations length) gap_limit i ltac:(lia)) as Hstep.
  assert (Hcap : length - previous = Z.min gap_limit (length - previous)) by (rewrite Z.min_r by lia; reflexivity).
  rewrite <- Hsite, <- PreH24, <- Hcap, <- PreH27 in Hstep.
  Exists table.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; first [assumption | symmetry; assumption | lia].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_4_3_split_goal_1 : min_stone_landings_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength locations)
    by (split; [lia | apply nondefault_stone_index__event_entries; lia]).
  rewrite <- PreH17, compact_coordinate_step__event_entries by lia.
  rewrite <- PreH27, <- PreH24, event_stone__event_entries by assumption.
  rewrite Z.min_l by lia. reflexivity.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_4_3_split_goal_2 : min_stone_landings_entail_wit_4_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_min_stone_landings_entail_wit_4_3_split_goal_3 : min_stone_landings_entail_wit_4_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  symmetry. apply event_stone__event_entries.
  split; [lia | apply nondefault_stone_index__event_entries; lia].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_4_3_split_goal_4 : min_stone_landings_entail_wit_4_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : 0 <= i < Zlength locations)
    by (split; [lia | apply nondefault_stone_index__event_entries; lia]).
  pose proof (event_stone_bounds__event_entries locations length i Hi PreH15 PreH16).
  lia.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_4_3 : min_stone_landings_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_min_stone_landings_entail_wit_4_3_split_goal_1.
  - Goal_apply proof_of_min_stone_landings_entail_wit_4_3_split_goal_2.
  - Goal_apply proof_of_min_stone_landings_entail_wit_4_3_split_goal_3.
  - Goal_apply proof_of_min_stone_landings_entail_wit_4_3_split_goal_4.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_4_4 : min_stone_landings_entail_wit_4_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros_p Hlength.
  assert (Hi : 0 <= i < Zlength locations) by lia.
  pose proof (event_stone__event_entries locations length i Hi) as Hsite.
  pose proof (event_stone_bounds__event_entries locations length i Hi PreH15 PreH16) as Hbounds.
  pose proof (previous_lt_stone__event_entries locations length i Hi PreH14 PreH15) as Hprevious.
  rewrite <- PreH24 in Hprevious.
  pose proof (compact_coordinate_step__event_entries (RiverEvents locations length) gap_limit i ltac:(lia)) as Hstep.
  assert (Hcap : Znth i locations 0 - previous = Z.min gap_limit (Znth i locations 0 - previous))
    by (rewrite Z.min_r by lia; reflexivity).
  rewrite Hsite, <- PreH24, <- Hcap, <- PreH27 in Hstep.
  Exists table.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; first [assumption | symmetry; assumption | lia].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_5_1_split_goal_1 : min_stone_landings_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold JumpMinimum.
  right. split; [intros d [[Hlower Hupper] _]; lia | reflexivity].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_5_1 : min_stone_landings_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_stone_landings_entail_wit_5_1_split_goal_1.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_5_2_split_goal_1 : min_stone_landings_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold JumpMinimum.
  right. split; [intros d [[Hlower Hupper] _]; lia | reflexivity].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_5_2 : min_stone_landings_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_stone_landings_entail_wit_5_2_split_goal_1.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_6_1 : min_stone_landings_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.seg_Zlength cost 0 position table).
  Intros.
  Exists table.
  split_pure_spatial.
  - cancel.
    sepcon_lift (IntArray.full stones stone_count locations).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
    replace (position - jump - 0) with (position - jump) in * by lia;
    first
    [ rewrite (Znth_indep table (position - jump) 0 101) by lia;
      eapply landing_table_nonnegative__predecessor_scan; [lia | eassumption]
    | let H := fresh in
      eassert (H : JumpMinimum table position min_jump (jump + 1) _) by
        (eapply extend_jump_minimum__predecessor_scan; [lia | eassumption]);
      rewrite (Znth_indep table (position - jump) 101 0) in H by lia;
      rewrite Z.min_r in H by lia;
      exact H ].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_6_2 : min_stone_landings_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.seg_Zlength cost 0 position table).
  Intros.
  Exists table.
  split_pure_spatial.
  - cancel.
    sepcon_lift (IntArray.full stones stone_count locations).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
    replace (position - jump - 0) with (position - jump) in * by lia;
    first
    [ rewrite (Znth_indep table (position - jump) 0 101) by lia;
      eapply landing_table_nonnegative__predecessor_scan; [lia | eassumption]
    | let H := fresh in
      eassert (H : JumpMinimum table position min_jump (jump + 1) _) by
        (eapply extend_jump_minimum__predecessor_scan; [lia | eassumption]);
      rewrite (Znth_indep table (position - jump) 101 0) in H by lia;
      rewrite Z.min_r in H by lia;
      exact H ].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_6_3_split_goal_1 : min_stone_landings_entail_wit_6_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (position - jump - 0) with (position - jump) in * by lia.
  apply keep_jump_minimum__predecessor_scan; [lia | lia | lia | assumption].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_6_3 : min_stone_landings_entail_wit_6_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_stone_landings_entail_wit_6_3_split_goal_1.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_6_4_split_goal_1 : min_stone_landings_entail_wit_6_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (position - jump - 0) with (position - jump) in * by lia.
  apply keep_jump_minimum__predecessor_scan; [lia | lia | lia | assumption].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_6_4 : min_stone_landings_entail_wit_6_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_stone_landings_entail_wit_6_4_split_goal_1.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_7_1 : min_stone_landings_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.seg_Zlength cost 0 (position+1) (table ++ (best + 1) :: nil)).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros.
  assert (Hlen : Zlength table = position).
  {
    match goal with H : Zlength (table ++ _) = _ |- _ =>
      rewrite Zlength_app in H; change (Zlength ((best + 1) :: nil)) with 1 in H; lia
    end. }
  Exists (table ++ (best + 1) :: nil).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  -
  split_pures; dump_pre_spatial; try assumption; try lia.
  pose proof (extend_landing_table__landing_extension
    (CompactStones locations length gap_limit) table min_jump max_jump jump position best
    ltac:(lia) ltac:(lia) Hlen ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hnew.

  assert (Hsite : existsb (Z.eqb position) (CompactStones locations length gap_limit) = true <->
    position = CompactCoordinate (RiverEvents locations length) gap_limit (i+1)).
  {
    apply compact_hits_here__landing_extension; try assumption; try lia;
    match goal with
    | Hlo : end_ = CompactCoordinate _ _ i,
      Hhi : target = CompactCoordinate _ _ (i + 1) |- _ =>
      rewrite <- Hlo, <- Hhi; lia
    end. }
  assert (Hhit : existsb (Z.eqb position) (CompactStones locations length gap_limit) = true) by (apply (proj2 Hsite); lia).
  rewrite Hhit in Hnew.

  destruct (Z.eq_dec best 101); simpl in Hnew; try contradiction;
    try (replace (best + 0) with best in Hnew by lia); exact Hnew.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_7_2 : min_stone_landings_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.seg_Zlength cost 0 (position+1) (table ++ (best + 1) :: nil)).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros.
  assert (Hlen : Zlength table = position).
  {
    match goal with H : Zlength (table ++ _) = _ |- _ =>
      rewrite Zlength_app in H; change (Zlength ((best + 1) :: nil)) with 1 in H; lia
    end. }
  Exists (table ++ (best + 1) :: nil).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  -
  split_pures; dump_pre_spatial; try assumption; try lia.
  pose proof (extend_landing_table__landing_extension
    (CompactStones locations length gap_limit) table min_jump max_jump jump position best
    ltac:(lia) ltac:(lia) Hlen ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hnew.

  assert (Hsite : existsb (Z.eqb position) (CompactStones locations length gap_limit) = true <->
    position = CompactCoordinate (RiverEvents locations length) gap_limit (i+1)).
  {
    apply compact_hits_here__landing_extension; try assumption; try lia;
    match goal with
    | Hlo : end_ = CompactCoordinate _ _ i,
      Hhi : target = CompactCoordinate _ _ (i + 1) |- _ =>
      rewrite <- Hlo, <- Hhi; lia
    end. }
  assert (Hhit : existsb (Z.eqb position) (CompactStones locations length gap_limit) = true) by (apply (proj2 Hsite); lia).
  rewrite Hhit in Hnew.

  destruct (Z.eq_dec best 101); simpl in Hnew; try contradiction;
    try (replace (best + 0) with best in Hnew by lia); exact Hnew.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_7_3 : min_stone_landings_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.seg_Zlength cost 0 (position+1) (table ++ best :: nil)).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros.
  assert (Hlen : Zlength table = position).
  {
    match goal with H : Zlength (table ++ _) = _ |- _ =>
      rewrite Zlength_app in H; change (Zlength (best :: nil)) with 1 in H; lia
    end. }
  Exists (table ++ best :: nil).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  -
  split_pures; dump_pre_spatial; try assumption; try lia.
  pose proof (extend_landing_table__landing_extension
    (CompactStones locations length gap_limit) table min_jump max_jump jump position best
    ltac:(lia) ltac:(lia) Hlen ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hnew.

  assert (Hsite : existsb (Z.eqb position) (CompactStones locations length gap_limit) = true <->
    position = CompactCoordinate (RiverEvents locations length) gap_limit (i+1)).
  {
    apply compact_hits_here__landing_extension; try assumption; try lia;
    match goal with
    | Hlo : end_ = CompactCoordinate _ _ i,
      Hhi : target = CompactCoordinate _ _ (i + 1) |- _ =>
      rewrite <- Hlo, <- Hhi; lia
    end. }
  assert (Hhit : existsb (Z.eqb position) (CompactStones locations length gap_limit) = false) by (destruct (existsb (Z.eqb position) (CompactStones locations length gap_limit)) eqn:He;
      [pose proof (proj1 Hsite eq_refl); congruence | reflexivity]).
  rewrite Hhit in Hnew.

  destruct (Z.eq_dec best 101); simpl in Hnew; try contradiction;
    try (replace (best + 0) with best in Hnew by lia); exact Hnew.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_7_4 : min_stone_landings_entail_wit_7_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.seg_Zlength cost 0 (position+1) (table ++ best :: nil)).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros.
  assert (Hlen : Zlength table = position).
  {
    match goal with H : Zlength (table ++ _) = _ |- _ =>
      rewrite Zlength_app in H; change (Zlength (best :: nil)) with 1 in H; lia
    end. }
  Exists (table ++ best :: nil).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  -
  split_pures; dump_pre_spatial; try assumption; try lia.
  pose proof (extend_landing_table__landing_extension
    (CompactStones locations length gap_limit) table min_jump max_jump jump position best
    ltac:(lia) ltac:(lia) Hlen ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hnew.

  assert (Hsite : existsb (Z.eqb position) (CompactStones locations length gap_limit) = true <->
    position = CompactCoordinate (RiverEvents locations length) gap_limit (i+1)).
  {
    apply compact_hits_here__landing_extension; try assumption; try lia;
    match goal with
    | Hlo : end_ = CompactCoordinate _ _ i,
      Hhi : target = CompactCoordinate _ _ (i + 1) |- _ =>
      rewrite <- Hlo, <- Hhi; lia
    end. }
  assert (Hhit : existsb (Z.eqb position) (CompactStones locations length gap_limit) = false) by (destruct (existsb (Z.eqb position) (CompactStones locations length gap_limit)) eqn:He;
      [pose proof (proj1 Hsite eq_refl); congruence | reflexivity]).
  rewrite Hhit in Hnew.

  destruct (Z.eq_dec best 101); simpl in Hnew; try contradiction;
    try (replace (best + 0) with best in Hnew by lia); exact Hnew.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_7_5 : min_stone_landings_entail_wit_7_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.seg_Zlength cost 0 (position+1) (table ++ best :: nil)).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros.
  assert (Hlen : Zlength table = position).
  {
    match goal with H : Zlength (table ++ _) = _ |- _ =>
      rewrite Zlength_app in H; change (Zlength (best :: nil)) with 1 in H; lia
    end. }
  Exists (table ++ best :: nil).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  -
  split_pures; dump_pre_spatial; try assumption; try lia.
  pose proof (extend_landing_table__landing_extension
    (CompactStones locations length gap_limit) table min_jump max_jump jump position best
    ltac:(lia) ltac:(lia) Hlen ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hnew.

  assert (Hhit : existsb (Z.eqb position) (CompactStones locations length gap_limit) = false).
  {
    apply compact_hits_past__landing_extension; try assumption; try lia;
    match goal with Hlo : end_ = CompactCoordinate _ _ i |- _ =>
      replace (Zlength locations) with i by lia; rewrite <- Hlo; lia
    end. }
  rewrite Hhit in Hnew.

  destruct (Z.eq_dec best 101); simpl in Hnew; try contradiction;
    try (replace (best + 0) with best in Hnew by lia); exact Hnew.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_7_6 : min_stone_landings_entail_wit_7_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.seg_Zlength cost 0 (position+1) (table ++ best :: nil)).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros.
  assert (Hlen : Zlength table = position).
  {
    match goal with H : Zlength (table ++ _) = _ |- _ =>
      rewrite Zlength_app in H; change (Zlength (best :: nil)) with 1 in H; lia
    end. }
  Exists (table ++ best :: nil).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  -
  split_pures; dump_pre_spatial; try assumption; try lia.
  pose proof (extend_landing_table__landing_extension
    (CompactStones locations length gap_limit) table min_jump max_jump jump position best
    ltac:(lia) ltac:(lia) Hlen ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hnew.

  assert (Hhit : existsb (Z.eqb position) (CompactStones locations length gap_limit) = false).
  {
    apply compact_hits_past__landing_extension; try assumption; try lia;
    match goal with Hlo : end_ = CompactCoordinate _ _ i |- _ =>
      replace (Zlength locations) with i by lia; rewrite <- Hlo; lia
    end. }
  rewrite Hhit in Hnew.

  destruct (Z.eq_dec best 101); simpl in Hnew; try contradiction;
    try (replace (best + 0) with best in Hnew by lia); exact Hnew.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_7_7 : min_stone_landings_entail_wit_7_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.seg_Zlength cost 0 (position+1) (table ++ best :: nil)).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros.
  assert (Hlen : Zlength table = position).
  {
    match goal with H : Zlength (table ++ _) = _ |- _ =>
      rewrite Zlength_app in H; change (Zlength (best :: nil)) with 1 in H; lia
    end. }
  Exists (table ++ best :: nil).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  -
  split_pures; dump_pre_spatial; try assumption; try lia.
  pose proof (extend_landing_table__landing_extension
    (CompactStones locations length gap_limit) table min_jump max_jump jump position best
    ltac:(lia) ltac:(lia) Hlen ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hnew.

  destruct (Z.eq_dec best 101); simpl in Hnew; try contradiction;
    try (replace (best + 0) with best in Hnew by lia); exact Hnew.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_7_8 : min_stone_landings_entail_wit_7_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.seg_Zlength cost 0 (position+1) (table ++ best :: nil)).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros.
  assert (Hlen : Zlength table = position).
  {
    match goal with H : Zlength (table ++ _) = _ |- _ =>
      rewrite Zlength_app in H; change (Zlength (best :: nil)) with 1 in H; lia
    end. }
  Exists (table ++ best :: nil).
  split_pure_spatial.
  - sepcon_right_assoc. cancel.
  -
  split_pures; dump_pre_spatial; try assumption; try lia.
  pose proof (extend_landing_table__landing_extension
    (CompactStones locations length gap_limit) table min_jump max_jump jump position best
    ltac:(lia) ltac:(lia) Hlen ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hnew.

  destruct (Z.eq_dec best 101); simpl in Hnew; try contradiction;
    try (replace (best + 0) with best in Hnew by lia); exact Hnew.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_8_1 : min_stone_landings_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hposition : position = target + 1) by lia.
  subst position.
  Exists table.
  split_pure_spatial.
  - cancel (IntArray.full stones stone_count locations).
    cancel (IntArray.seg cost 0 (target + 1) table).
    cancel (IntArray.undef_seg cost (target + 1) 9302).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_8_2 : min_stone_landings_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hposition : position = target + 1) by lia.
  subst position.
  Exists table.
  split_pure_spatial.
  - cancel (IntArray.full stones stone_count locations).
    cancel (IntArray.seg cost 0 (target + 1) table).
    cancel (IntArray.undef_seg cost (target + 1) 9302).
  - split_pures; dump_pre_spatial; first [assumption | lia].
Qed.

Lemma proof_of_min_stone_landings_entail_wit_9 : min_stone_landings_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  Intros_p Hlength.
  assert (Hprevious : previous = length).
  { rewrite PreH21, PreH22, <- Hlength. apply last_event__window_scan. }
  Exists table.
  split_pure_spatial.
  - cancel (IntArray.full stones stone_count locations).
    cancel (IntArray.seg cost 0 (end_ + 1) table).
    cancel (IntArray.undef_seg cost (end_ + 1) 9302).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite <- PreH22. exact PreH24.
    + apply empty_window__window_scan.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_10_1 : min_stone_landings_entail_wit_10_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.seg_Zlength cost 0 (end_ + 1) table).
  Intros_p Hlength.
  replace (position - 0) with position in * by lia.
  assert (Hpos : 0 <= position < Zlength table) by lia.
  pose proof (Znth_indep table position 0 101 Hpos) as Hcell.
  assert (Hnonneg : 0 <= Znth position table 101).
  { specialize (PreH23 position Hpos).
    unfold MaxMinLib.MaxMin.min_value_of_subset_with_default, MaxMinLib.MaxMin.min_value_of_subset in PreH23.
    destruct PreH23 as [((path & _ & <-) & _) | (_ & ->)]; [|lia].
    unfold StoneHits. rewrite Zlength_correct. lia. }
  Exists table.
  split_pure_spatial.
  - cancel (IntArray.full stones stone_count locations).
    cancel (IntArray.seg cost 0 (end_ + 1) table).
    cancel (IntArray.undef_seg cost (end_ + 1) 9302).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite Hcell.
    pose proof (extend_window_minimum__window_scan table
      (end_ - max_jump + 1) position answer PreH18 PreH22) as Hstep.
    rewrite Z.min_r in Hstep by lia.
    exact Hstep.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_10_2_split_goal_1 : min_stone_landings_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (position - 0) with position in * by lia.
  pose proof (window_zero_default_le__window_scan table position ltac:(lia)) as Hcell.
  pose proof (extend_window_minimum__window_scan table
    (end_ - max_jump + 1) position answer PreH18 PreH22) as Hstep.
  rewrite Z.min_l in Hstep by lia.
  exact Hstep.
Qed.

Lemma proof_of_min_stone_landings_entail_wit_10_2 : min_stone_landings_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_stone_landings_entail_wit_10_2_split_goal_1.
Qed.

Lemma proof_of_min_stone_landings_return_wit_1 : min_stone_landings_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength stones stone_count locations).
  prop_apply (IntArray.seg_Zlength cost 0 (end_ + 1) table).
  Intros.
  Exists (end_+1) table.
  split_pure_spatial.
  - cancel.
    let table_segment := constr:(IntArray.seg cost 0 (end_ + 1) table) in
    R_sepcon_lift' table_segment.
    cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hn : Zlength locations = stone_count) by lia.
      assert (Hpos : position = end_+1) by lia.
      assert (Hstart : end_ - max_jump + 1 =
          CompactCoordinate (RiverEvents locations length) gap_limit (Zlength locations+1)).
      { rewrite Hn. lia. }
      assert (Hend : position =
          CompactCoordinate (RiverEvents locations length) gap_limit (Zlength locations+1) + max_jump)
        by lia.
      apply (compressed_result__variable_crossing locations table length
        min_jump max_jump answer); try assumption; try lia.
      * rewrite <- PreH12, <- Hstart. lia.
      * now rewrite <- PreH12.
      * now rewrite <- PreH12, <- Hend, <- Hstart.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_min_stone_landings_return_wit_2 : min_stone_landings_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength stones stone_count locations).
  Intros_p Hlength.
  assert (Hi : i = Zlength locations) by lia.
  assert (Hjump : max_jump = min_jump) by lia.
  assert (Hhits : hits = FixedJumpHits locations min_jump).
  { rewrite sublist_self in PreH16 by exact Hi. exact PreH16. }
  Exists 0 (@nil Z).
  rewrite IntArray.seg_empty.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    rewrite Hjump, Hhits.
    apply fixed_crossing_minimum__fixed_crossing; assumption.
Qed.
