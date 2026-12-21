From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1053 Require Import p1053_goal.
From SimpleC.EE.LLM_bench.NOIP.y2005.P1053 Require Import p1053_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2005.P1053.p1053_lib.
Local Open Scope sac.

Lemma proof_of_min_reseating_cost_entail_wit_1_split_goal_1 : min_reseating_cost_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_1_split_goal_2 : min_reseating_cost_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_1_split_goal_3 : min_reseating_cost_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_1 : min_reseating_cost_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_min_reseating_cost_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_min_reseating_cost_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_min_reseating_cost_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_2_split_goal_1 : min_reseating_cost_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(symmetry; apply repeat_Z_tail; lia).
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_2_split_goal_2 : min_reseating_cost_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(symmetry; apply repeat_Z_tail; lia).
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_2_split_goal_3 : min_reseating_cost_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(symmetry; apply repeat_Z_tail; lia).
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_2 : min_reseating_cost_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_min_reseating_cost_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_min_reseating_cost_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_min_reseating_cost_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_3 : min_reseating_cost_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = count) by lia.
  subst i.
  prop_apply_p (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  assert (Hfirst : Znth 0 rows (@inhabitant (list Z) _) = Znth 0 rows nil).
  { destruct rows as [|row tail]; [rewrite Zlength_nil in Hrows; lia | reflexivity]. }
  rewrite Hfirst.
  Exists (@nil Z) (repeat_Z 0 count) (repeat_Z 0 count) (repeat_Z 0 count).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_to_full seen 0 count (repeat_Z 0 count)).
    sep_apply_l_atomic (IntArray.seg_to_full clockwise 0 count (repeat_Z 0 count)).
    sep_apply_l_atomic (IntArray.seg_to_full counterclockwise 0 count (repeat_Z 0 count)).
    cbn [Z.mul].
    repeat rewrite Z.add_0_r.
    repeat rewrite Z.sub_0_r.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try reflexivity.
    + unfold CyclePrefix.
      cbn [app].
      rewrite Zlength_nil.
      split; [constructor |].
      split; [constructor |].
      split; [reflexivity |].
      split; [reflexivity |].
      intros j Hj. lia.
    + unfold ReseatingTallies.
      assert (Hscore : forall d sh, shift_score count nil d sh = 0) by
        (intros; unfold shift_score, ZRange.Zrange; rewrite Zlength_nil; reflexivity).
      split.
      * intros j Hj. unfold repeat_Z. rewrite !Znth_repeat, !Hscore. simpl. intuition congruence.
      * unfold MaxMin.max_value_of_subset, MaxMin.max_object_of_subset.
        exists (1, 0). split; [|apply Hscore].
        split; [change ((1 = 1 \/ 1 = -1) /\ 0 <= 0 < count); split; [left; reflexivity | lia] |].
        intros b Hb. rewrite !Hscore. lia.
    + intros j Hj. unfold repeat_Z. rewrite !Znth_repeat. lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_1 : min_reseating_cost_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.full ?p ?n ?m ?rows] =>
    prop_apply (IntArray2.full_Zlength p n m rows); Intros
  end.
  repeat match goal with
  | |- context [IntArray.full ?p ?n ?l] =>
    lazymatch l with
    | replace_Znth ?i ?v ?old =>
      tryif (match goal with H : Zlength old = n |- _ => idtac end)
      then fail
      else (prop_apply (IntArray.full_Zlength p n l); Intros;
            assert (Zlength old = n) by (rewrite <- (Zlength_replace_Znth old i v); assumption))
    end
  end.
  assert (Hf : 0 <= current - position + count < count) by lia.
  assert (Hb : 0 <= current + position - count < count) by lia.
  assert (Hu : 0 <= current < count) by lia.
  assert (Habs : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      exact (proj1 (proj1 (proj2 ((proj1 H) current Hu))) ltac:(assumption))
    end. }
  assert (Ef : current - position + count = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with ((current - position + count) + (-1)*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hf. }
  assert (Eb : current + position - count = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with ((current + position - count) + 1*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hb. }
  pose proof (tallies_snoc__step_add_sub count path current visited forward backward best _ _
      ltac:(assumption) ltac:(assumption) ltac:(assumption) Hu Hf Hb Ef Eb ltac:(assumption)) as Hnew.
  assert (Hbf : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current - position + count)
                    (Znth (current - position + count) forward 0 + 1) forward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  assert (Hbb : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current + position - count)
                    (Znth (current + position - count) backward 0 + 1) backward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  pose proof (Hbf _ Hf) as Hbestf.
  pose proof (Hbb _ Hb) as Hbestb.
  Exists (path ++ (current :: nil)) (replace_Znth current 1 visited) (replace_Znth (current - position + count) (Znth (current - position + count) forward 0 + 1) forward) (replace_Znth (current + position - count) (Znth (current + position - count) backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial;
      try solve [lia | rewrite zlength_snoc__step_add_sub; lia].
    + eapply cycle_prefix_snoc__step_add_sub; try eassumption.
      unfold requests_neighbors.
      match goal with H : context [Znth current rows ?d] |- _ =>
        rewrite (Znth_indep rows current nil d) by lia
      end.
      tauto.
    + repeat rewrite Znth_replace_Znth_Same in * by lia.
      match goal with
      | |- ReseatingTallies _ _ _ _ _ ?answer =>
        let maximum := constr:(Z.max best (Z.max
          (Znth (current - position + count) forward 0 + 1)
          (Znth (current + position - count) backward 0 + 1))) in
        replace maximum with answer in Hnew by lia;
        exact Hnew
      end.
    + intros j Hj. specialize (Hbf j Hj). specialize (Hbb j Hj). lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_2 : min_reseating_cost_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.full ?p ?n ?m ?rows] =>
    prop_apply (IntArray2.full_Zlength p n m rows); Intros
  end.
  repeat match goal with
  | |- context [IntArray.full ?p ?n ?l] =>
    lazymatch l with
    | replace_Znth ?i ?v ?old =>
      tryif (match goal with H : Zlength old = n |- _ => idtac end)
      then fail
      else (prop_apply (IntArray.full_Zlength p n l); Intros;
            assert (Zlength old = n) by (rewrite <- (Zlength_replace_Znth old i v); assumption))
    end
  end.
  assert (Hf : 0 <= current - position + count < count) by lia.
  assert (Hb : 0 <= current + position - count < count) by lia.
  assert (Hu : 0 <= current < count) by lia.
  assert (Habs : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      exact (proj1 (proj1 (proj2 ((proj1 H) current Hu))) ltac:(assumption))
    end. }
  assert (Ef : current - position + count = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with ((current - position + count) + (-1)*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hf. }
  assert (Eb : current + position - count = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with ((current + position - count) + 1*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hb. }
  pose proof (tallies_snoc__step_add_sub count path current visited forward backward best _ _
      ltac:(assumption) ltac:(assumption) ltac:(assumption) Hu Hf Hb Ef Eb ltac:(assumption)) as Hnew.
  assert (Hbf : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current - position + count)
                    (Znth (current - position + count) forward 0 + 1) forward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  assert (Hbb : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current + position - count)
                    (Znth (current + position - count) backward 0 + 1) backward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  pose proof (Hbf _ Hf) as Hbestf.
  pose proof (Hbb _ Hb) as Hbestb.
  Exists (path ++ (current :: nil)) (replace_Znth current 1 visited) (replace_Znth (current - position + count) (Znth (current - position + count) forward 0 + 1) forward) (replace_Znth (current + position - count) (Znth (current + position - count) backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial;
      try solve [lia | rewrite zlength_snoc__step_add_sub; lia].
    + eapply cycle_prefix_snoc__step_add_sub; try eassumption.
      unfold requests_neighbors.
      match goal with H : context [Znth current rows ?d] |- _ =>
        rewrite (Znth_indep rows current nil d) by lia
      end.
      tauto.
    + repeat rewrite Znth_replace_Znth_Same in * by lia.
      match goal with
      | |- ReseatingTallies _ _ _ _ _ ?answer =>
        let maximum := constr:(Z.max best (Z.max
          (Znth (current - position + count) forward 0 + 1)
          (Znth (current + position - count) backward 0 + 1))) in
        replace maximum with answer in Hnew by lia;
        exact Hnew
      end.
    + intros j Hj. specialize (Hbf j Hj). specialize (Hbb j Hj). lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_3 : min_reseating_cost_entail_wit_4_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (kf := current - Zlength path) in *.
  set (kb := current + Zlength path - count) in *.
  set (v' := replace_Znth current 1 visited) in *.
  set (f' := replace_Znth kf (Znth kf forward 0 + 1) forward) in *.
  set (b' := replace_Znth kb (Znth kb backward 0 + 1) backward) in *.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows). Intros_p Hrows.
  prop_apply (IntArray.full_Zlength seen count v'). Intros_p Hvs.
  prop_apply (IntArray.full_Zlength clockwise count f'). Intros_p Hfs.
  prop_apply (IntArray.full_Zlength counterclockwise count b'). Intros_p Hbs.
  unfold v' in Hvs; unfold f' in Hfs; unfold b' in Hbs.
  rewrite Zlength_replace_Znth in Hvs, Hfs, Hbs.
  pose proof (Zlength_nonneg path) as Hlen.
  assert (Hkfs : 0 <= kf < count) by (unfold kf; lia).
  assert (Hkbs : 0 <= kb < count) by (unfold kb; lia).
  assert (Hkf : kf = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with kf by (unfold kf; lia).
    symmetry. apply Z.mod_small. exact Hkfs. }
  assert (Hkb : kb = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (kb + 1 * count) by (unfold kb; lia).
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hkbs. }
  assert (Hfread : Znth kf f' 0 = Znth kf forward 0 + 1)
    by (unfold f'; apply Znth_replace_Znth_Same; lia).
  assert (Hbread : Znth kb b' 0 = Znth kb backward 0 + 1)
    by (unfold b'; apply Znth_replace_Znth_Same; lia).
  assert (Hold : forall j, 0 <= j < count ->
    0 <= Znth j forward 0 <= Zlength path /\
    0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. match goal with H : forall z : Z, 0 <= z < count -> _ |- _ =>
      specialize (H j Hj); lia end. }
  assert (Hnew : forall j, 0 <= j < count ->
    0 <= Znth j f' 0 <= Zlength path + 1 /\
    0 <= Znth j b' 0 <= Zlength path + 1).
  { intros j Hj. unfold f', b'.
    rewrite !tally_update_read__step_direct_sub by lia.
    pose proof (Hold j Hj).
    pose proof (Hold kf Hkfs).
    pose proof (Hold kb Hkbs).
    destruct (Z.eq_dec kf j), (Z.eq_dec kb j); lia. }
  pose proof ((proj1 (proj1 (proj2 (proj1 PreH19 current ltac:(lia))))) PreH7) as Habsent.
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
  Exists (path ++ (current :: nil)) v' f' b'.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      first [assumption
        | rewrite snoc_length__step_direct_sub; lia
        | eapply cycle_prefix_snoc__step_direct_sub; [eassumption | lia | exact Habsent | unfold requests_neighbors; cbn zeta; tauto]
        | eapply tallies_snoc__step_direct_sub; try eassumption; try lia;
            rewrite ?Hfread, ?Hbread in *; lia
        | intros j Hj; specialize (Hnew j Hj); lia
        | specialize (Hnew kf Hkfs); specialize (Hold kb Hkbs); lia
        | specialize (Hnew kb Hkbs); specialize (Hold kf Hkfs); lia
        | lia].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_4 : min_reseating_cost_entail_wit_4_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (kf := current - Zlength path) in *.
  set (kb := current + Zlength path - count) in *.
  set (v' := replace_Znth current 1 visited) in *.
  set (f' := replace_Znth kf (Znth kf forward 0 + 1) forward) in *.
  set (b' := replace_Znth kb (Znth kb backward 0 + 1) backward) in *.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows). Intros_p Hrows.
  prop_apply (IntArray.full_Zlength seen count v'). Intros_p Hvs.
  prop_apply (IntArray.full_Zlength clockwise count f'). Intros_p Hfs.
  prop_apply (IntArray.full_Zlength counterclockwise count b'). Intros_p Hbs.
  unfold v' in Hvs; unfold f' in Hfs; unfold b' in Hbs.
  rewrite Zlength_replace_Znth in Hvs, Hfs, Hbs.
  pose proof (Zlength_nonneg path) as Hlen.
  assert (Hkfs : 0 <= kf < count) by (unfold kf; lia).
  assert (Hkbs : 0 <= kb < count) by (unfold kb; lia).
  assert (Hkf : kf = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with kf by (unfold kf; lia).
    symmetry. apply Z.mod_small. exact Hkfs. }
  assert (Hkb : kb = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (kb + 1 * count) by (unfold kb; lia).
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hkbs. }
  assert (Hfread : Znth kf f' 0 = Znth kf forward 0 + 1)
    by (unfold f'; apply Znth_replace_Znth_Same; lia).
  assert (Hbread : Znth kb b' 0 = Znth kb backward 0 + 1)
    by (unfold b'; apply Znth_replace_Znth_Same; lia).
  assert (Hold : forall j, 0 <= j < count ->
    0 <= Znth j forward 0 <= Zlength path /\
    0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. match goal with H : forall z : Z, 0 <= z < count -> _ |- _ =>
      specialize (H j Hj); lia end. }
  assert (Hnew : forall j, 0 <= j < count ->
    0 <= Znth j f' 0 <= Zlength path + 1 /\
    0 <= Znth j b' 0 <= Zlength path + 1).
  { intros j Hj. unfold f', b'.
    rewrite !tally_update_read__step_direct_sub by lia.
    pose proof (Hold j Hj).
    pose proof (Hold kf Hkfs).
    pose proof (Hold kb Hkbs).
    destruct (Z.eq_dec kf j), (Z.eq_dec kb j); lia. }
  pose proof ((proj1 (proj1 (proj2 (proj1 PreH20 current ltac:(lia))))) PreH8) as Habsent.
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
  Exists (path ++ (current :: nil)) v' f' b'.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      first [assumption
        | rewrite snoc_length__step_direct_sub; lia
        | eapply cycle_prefix_snoc__step_direct_sub; [eassumption | lia | exact Habsent | unfold requests_neighbors; cbn zeta; tauto]
        | eapply tallies_snoc__step_direct_sub; try eassumption; try lia;
            rewrite ?Hfread, ?Hbread in *; lia
        | intros j Hj; specialize (Hnew j Hj); lia
        | specialize (Hnew kf Hkfs); specialize (Hold kb Hkbs); lia
        | specialize (Hnew kb Hkbs); specialize (Hold kf Hkfs); lia
        | lia].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_5 : min_reseating_cost_entail_wit_4_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.full ?p ?n ?m ?rows] =>
    prop_apply (IntArray2.full_Zlength p n m rows); Intros
  end.
  repeat match goal with
  | |- context [IntArray.full ?p ?n ?l] =>
    lazymatch l with
    | replace_Znth ?i ?v ?old =>
      tryif (match goal with H : Zlength old = n |- _ => idtac end)
      then fail
      else (prop_apply (IntArray.full_Zlength p n l); Intros;
            assert (Zlength old = n) by (rewrite <- (Zlength_replace_Znth old i v); assumption))
    end
  end.
  assert (Hf : 0 <= current - position + count < count) by lia.
  assert (Hb : 0 <= current + position - count < count) by lia.
  assert (Hu : 0 <= current < count) by lia.
  assert (Habs : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      exact (proj1 (proj1 (proj2 ((proj1 H) current Hu))) ltac:(assumption))
    end. }
  assert (Ef : current - position + count = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with ((current - position + count) + (-1)*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hf. }
  assert (Eb : current + position - count = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with ((current + position - count) + 1*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hb. }
  pose proof (tallies_snoc__step_add_sub count path current visited forward backward best _ _
      ltac:(assumption) ltac:(assumption) ltac:(assumption) Hu Hf Hb Ef Eb ltac:(assumption)) as Hnew.
  assert (Hbf : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current - position + count)
                    (Znth (current - position + count) forward 0 + 1) forward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  assert (Hbb : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current + position - count)
                    (Znth (current + position - count) backward 0 + 1) backward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  pose proof (Hbf _ Hf) as Hbestf.
  pose proof (Hbb _ Hb) as Hbestb.
  Exists (path ++ (current :: nil)) (replace_Znth current 1 visited) (replace_Znth (current - position + count) (Znth (current - position + count) forward 0 + 1) forward) (replace_Znth (current + position - count) (Znth (current + position - count) backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial;
      try solve [lia | rewrite zlength_snoc__step_add_sub; lia].
    + eapply cycle_prefix_snoc__step_add_sub; try eassumption.
      unfold requests_neighbors.
      match goal with H : context [Znth current rows ?d] |- _ =>
        rewrite (Znth_indep rows current nil d) by lia
      end.
      tauto.
    + repeat rewrite Znth_replace_Znth_Same in * by lia.
      match goal with
      | |- ReseatingTallies _ _ _ _ _ ?answer =>
        let maximum := constr:(Z.max best (Z.max
          (Znth (current - position + count) forward 0 + 1)
          (Znth (current + position - count) backward 0 + 1))) in
        replace maximum with answer in Hnew by lia;
        exact Hnew
      end.
    + intros j Hj. specialize (Hbf j Hj). specialize (Hbb j Hj). lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_6 : min_reseating_cost_entail_wit_4_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.full ?p ?n ?m ?rows] =>
    prop_apply (IntArray2.full_Zlength p n m rows); Intros
  end.
  repeat match goal with
  | |- context [IntArray.full ?p ?n ?l] =>
    lazymatch l with
    | replace_Znth ?i ?v ?old =>
      tryif (match goal with H : Zlength old = n |- _ => idtac end)
      then fail
      else (prop_apply (IntArray.full_Zlength p n l); Intros;
            assert (Zlength old = n) by (rewrite <- (Zlength_replace_Znth old i v); assumption))
    end
  end.
  assert (Hf : 0 <= current - position + count < count) by lia.
  assert (Hb : 0 <= current + position - count < count) by lia.
  assert (Hu : 0 <= current < count) by lia.
  assert (Habs : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      exact (proj1 (proj1 (proj2 ((proj1 H) current Hu))) ltac:(assumption))
    end. }
  assert (Ef : current - position + count = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with ((current - position + count) + (-1)*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hf. }
  assert (Eb : current + position - count = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with ((current + position - count) + 1*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hb. }
  pose proof (tallies_snoc__step_add_sub count path current visited forward backward best _ _
      ltac:(assumption) ltac:(assumption) ltac:(assumption) Hu Hf Hb Ef Eb ltac:(assumption)) as Hnew.
  assert (Hbf : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current - position + count)
                    (Znth (current - position + count) forward 0 + 1) forward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  assert (Hbb : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current + position - count)
                    (Znth (current + position - count) backward 0 + 1) backward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  pose proof (Hbf _ Hf) as Hbestf.
  pose proof (Hbb _ Hb) as Hbestb.
  Exists (path ++ (current :: nil)) (replace_Znth current 1 visited) (replace_Znth (current - position + count) (Znth (current - position + count) forward 0 + 1) forward) (replace_Znth (current + position - count) (Znth (current + position - count) backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial;
      try solve [lia | rewrite zlength_snoc__step_add_sub; lia].
    + eapply cycle_prefix_snoc__step_add_sub; try eassumption.
      unfold requests_neighbors.
      match goal with H : context [Znth current rows ?d] |- _ =>
        rewrite (Znth_indep rows current nil d) by lia
      end.
      tauto.
    + repeat rewrite Znth_replace_Znth_Same in * by lia.
      match goal with
      | |- ReseatingTallies _ _ _ _ _ ?answer =>
        let maximum := constr:(Z.max best (Z.max
          (Znth (current - position + count) forward 0 + 1)
          (Znth (current + position - count) backward 0 + 1))) in
        replace maximum with answer in Hnew by lia;
        exact Hnew
      end.
    + intros j Hj. specialize (Hbf j Hj). specialize (Hbb j Hj). lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_7 : min_reseating_cost_entail_wit_4_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (kf := current - Zlength path) in *.
  set (kb := current + Zlength path - count) in *.
  set (v' := replace_Znth current 1 visited) in *.
  set (f' := replace_Znth kf (Znth kf forward 0 + 1) forward) in *.
  set (b' := replace_Znth kb (Znth kb backward 0 + 1) backward) in *.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows). Intros_p Hrows.
  prop_apply (IntArray.full_Zlength seen count v'). Intros_p Hvs.
  prop_apply (IntArray.full_Zlength clockwise count f'). Intros_p Hfs.
  prop_apply (IntArray.full_Zlength counterclockwise count b'). Intros_p Hbs.
  unfold v' in Hvs; unfold f' in Hfs; unfold b' in Hbs.
  rewrite Zlength_replace_Znth in Hvs, Hfs, Hbs.
  pose proof (Zlength_nonneg path) as Hlen.
  assert (Hkfs : 0 <= kf < count) by (unfold kf; lia).
  assert (Hkbs : 0 <= kb < count) by (unfold kb; lia).
  assert (Hkf : kf = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with kf by (unfold kf; lia).
    symmetry. apply Z.mod_small. exact Hkfs. }
  assert (Hkb : kb = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (kb + 1 * count) by (unfold kb; lia).
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hkbs. }
  assert (Hfread : Znth kf f' 0 = Znth kf forward 0 + 1)
    by (unfold f'; apply Znth_replace_Znth_Same; lia).
  assert (Hbread : Znth kb b' 0 = Znth kb backward 0 + 1)
    by (unfold b'; apply Znth_replace_Znth_Same; lia).
  assert (Hold : forall j, 0 <= j < count ->
    0 <= Znth j forward 0 <= Zlength path /\
    0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. match goal with H : forall z : Z, 0 <= z < count -> _ |- _ =>
      specialize (H j Hj); lia end. }
  assert (Hnew : forall j, 0 <= j < count ->
    0 <= Znth j f' 0 <= Zlength path + 1 /\
    0 <= Znth j b' 0 <= Zlength path + 1).
  { intros j Hj. unfold f', b'.
    rewrite !tally_update_read__step_direct_sub by lia.
    pose proof (Hold j Hj).
    pose proof (Hold kf Hkfs).
    pose proof (Hold kb Hkbs).
    destruct (Z.eq_dec kf j), (Z.eq_dec kb j); lia. }
  pose proof ((proj1 (proj1 (proj2 (proj1 PreH19 current ltac:(lia))))) PreH7) as Habsent.
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
  Exists (path ++ (current :: nil)) v' f' b'.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      first [assumption
        | rewrite snoc_length__step_direct_sub; lia
        | eapply cycle_prefix_snoc__step_direct_sub; [eassumption | lia | exact Habsent | unfold requests_neighbors; cbn zeta; tauto]
        | eapply tallies_snoc__step_direct_sub; try eassumption; try lia;
            rewrite ?Hfread, ?Hbread in *; lia
        | intros j Hj; specialize (Hnew j Hj); lia
        | specialize (Hnew kf Hkfs); specialize (Hold kb Hkbs); lia
        | specialize (Hnew kb Hkbs); specialize (Hold kf Hkfs); lia
        | lia].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_8 : min_reseating_cost_entail_wit_4_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (kf := current - Zlength path) in *.
  set (kb := current + Zlength path - count) in *.
  set (v' := replace_Znth current 1 visited) in *.
  set (f' := replace_Znth kf (Znth kf forward 0 + 1) forward) in *.
  set (b' := replace_Znth kb (Znth kb backward 0 + 1) backward) in *.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows). Intros_p Hrows.
  prop_apply (IntArray.full_Zlength seen count v'). Intros_p Hvs.
  prop_apply (IntArray.full_Zlength clockwise count f'). Intros_p Hfs.
  prop_apply (IntArray.full_Zlength counterclockwise count b'). Intros_p Hbs.
  unfold v' in Hvs; unfold f' in Hfs; unfold b' in Hbs.
  rewrite Zlength_replace_Znth in Hvs, Hfs, Hbs.
  pose proof (Zlength_nonneg path) as Hlen.
  assert (Hkfs : 0 <= kf < count) by (unfold kf; lia).
  assert (Hkbs : 0 <= kb < count) by (unfold kb; lia).
  assert (Hkf : kf = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with kf by (unfold kf; lia).
    symmetry. apply Z.mod_small. exact Hkfs. }
  assert (Hkb : kb = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (kb + 1 * count) by (unfold kb; lia).
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hkbs. }
  assert (Hfread : Znth kf f' 0 = Znth kf forward 0 + 1)
    by (unfold f'; apply Znth_replace_Znth_Same; lia).
  assert (Hbread : Znth kb b' 0 = Znth kb backward 0 + 1)
    by (unfold b'; apply Znth_replace_Znth_Same; lia).
  assert (Hold : forall j, 0 <= j < count ->
    0 <= Znth j forward 0 <= Zlength path /\
    0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. match goal with H : forall z : Z, 0 <= z < count -> _ |- _ =>
      specialize (H j Hj); lia end. }
  assert (Hnew : forall j, 0 <= j < count ->
    0 <= Znth j f' 0 <= Zlength path + 1 /\
    0 <= Znth j b' 0 <= Zlength path + 1).
  { intros j Hj. unfold f', b'.
    rewrite !tally_update_read__step_direct_sub by lia.
    pose proof (Hold j Hj).
    pose proof (Hold kf Hkfs).
    pose proof (Hold kb Hkbs).
    destruct (Z.eq_dec kf j), (Z.eq_dec kb j); lia. }
  pose proof ((proj1 (proj1 (proj2 (proj1 PreH20 current ltac:(lia))))) PreH8) as Habsent.
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
  Exists (path ++ (current :: nil)) v' f' b'.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      first [assumption
        | rewrite snoc_length__step_direct_sub; lia
        | eapply cycle_prefix_snoc__step_direct_sub; [eassumption | lia | exact Habsent | unfold requests_neighbors; cbn zeta; tauto]
        | eapply tallies_snoc__step_direct_sub; try eassumption; try lia;
            rewrite ?Hfread, ?Hbread in *; lia
        | intros j Hj; specialize (Hnew j Hj); lia
        | specialize (Hnew kf Hkfs); specialize (Hold kb Hkbs); lia
        | specialize (Hnew kb Hkbs); specialize (Hold kf Hkfs); lia
        | lia].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_9 : min_reseating_cost_entail_wit_4_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (k := Zlength path) in *.
  set (f := current - k + count) in *.
  set (b := current + k) in *.
  pose proof (IntArray.full_Zlength seen count (replace_Znth current 1 visited)) as Hseenlen.
  prop_apply Hseenlen. Intros_p Hseenlen'.
  pose proof (IntArray.full_Zlength clockwise count
    (replace_Znth f (Znth f forward 0 + 1) forward)) as Hfwlen.
  prop_apply Hfwlen. Intros_p Hfwlen'.
  pose proof (IntArray.full_Zlength counterclockwise count
    (replace_Znth b (Znth b backward 0 + 1) backward)) as Hbwlen.
  prop_apply Hbwlen. Intros_p Hbwlen'.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !length_update__step_add_direct in Hseenlen', Hfwlen', Hbwlen'.
  assert (Hcur : 0 <= current < count) by lia.
  assert (Hf : 0 <= f < count) by (unfold f; lia).
  assert (Hb : 0 <= b < count) by (unfold b; lia).
  assert (Hfm : f = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (f + (-1) * count)
      by (unfold f, k; lia).
    rewrite Z.mod_add by lia. symmetry. now apply Z.mod_small. }
  assert (Hbm : b = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with b by (unfold b, k; lia).
    symmetry. now apply Z.mod_small. }
  assert (Hfresh : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      destruct (proj1 H current Hcur) as [_ [Hvisited _]];
      apply Hvisited; assumption
    end. }
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hcycle : CyclePrefix rows count (path ++ current :: nil) current
    (Znth 1 (Znth current rows nil) 0)).
  { eapply cycle_prefix_snoc__step_add_direct; try eassumption.
    unfold requests_neighbors. left; split; auto. }
  assert (Hbounds : forall j, 0 <= j < count ->
    0 <= Znth j (replace_Znth f (Znth f forward 0 + 1) forward) 0 <= k + 1 /\
    0 <= Znth j (replace_Znth b (Znth b backward 0 + 1) backward) 0 <= k + 1).
  { intros j Hj. split; eapply updated_bounds__step_add_direct; try eassumption;
    intros t Ht; match goal with H : forall q : Z, _ -> _ |- _ =>
      specialize (H t ltac:(lia)); tauto
    end. }
  assert (Hbestnew : (Znth b (replace_Znth b (Znth b backward 0 + 1) backward) 0) =
    Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1))).
  { rewrite ?Znth_replace_Znth_Same by lia.
    repeat match goal with H : context [Znth ?i (replace_Znth ?i _ _) _] |- _ =>
      rewrite Znth_replace_Znth_Same in H by lia
    end. lia. }
  assert (Hnew : ReseatingTallies count (path ++ current :: nil)
    (replace_Znth current 1 visited)
    (replace_Znth f (Znth f forward 0 + 1) forward)
    (replace_Znth b (Znth b backward 0 + 1) backward)
    (Znth b (replace_Znth b (Znth b backward 0 + 1) backward) 0)).
  { eapply tallies_snoc__step_add_direct; eassumption. }
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth f (Znth f forward 0 + 1) forward) (replace_Znth b (Znth b backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: first
      [ solve [rewrite Zlength_app, Zlength_cons, Zlength_nil; unfold k; lia]
      | solve [intros j Hj; specialize (Hbounds j ltac:(lia)); lia]
      | solve [specialize (Hbounds b ltac:(lia)); lia] ].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_10 : min_reseating_cost_entail_wit_4_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (k := Zlength path) in *.
  set (f := current - k + count) in *.
  set (b := current + k) in *.
  pose proof (IntArray.full_Zlength seen count (replace_Znth current 1 visited)) as Hseenlen.
  prop_apply Hseenlen. Intros_p Hseenlen'.
  pose proof (IntArray.full_Zlength clockwise count
    (replace_Znth f (Znth f forward 0 + 1) forward)) as Hfwlen.
  prop_apply Hfwlen. Intros_p Hfwlen'.
  pose proof (IntArray.full_Zlength counterclockwise count
    (replace_Znth b (Znth b backward 0 + 1) backward)) as Hbwlen.
  prop_apply Hbwlen. Intros_p Hbwlen'.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !length_update__step_add_direct in Hseenlen', Hfwlen', Hbwlen'.
  assert (Hcur : 0 <= current < count) by lia.
  assert (Hf : 0 <= f < count) by (unfold f; lia).
  assert (Hb : 0 <= b < count) by (unfold b; lia).
  assert (Hfm : f = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (f + (-1) * count)
      by (unfold f, k; lia).
    rewrite Z.mod_add by lia. symmetry. now apply Z.mod_small. }
  assert (Hbm : b = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with b by (unfold b, k; lia).
    symmetry. now apply Z.mod_small. }
  assert (Hfresh : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      destruct (proj1 H current Hcur) as [_ [Hvisited _]];
      apply Hvisited; assumption
    end. }
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hcycle : CyclePrefix rows count (path ++ current :: nil) current
    (Znth 0 (Znth current rows nil) 0)).
  { eapply cycle_prefix_snoc__step_add_direct; try eassumption.
    unfold requests_neighbors. right; split; auto. }
  assert (Hbounds : forall j, 0 <= j < count ->
    0 <= Znth j (replace_Znth f (Znth f forward 0 + 1) forward) 0 <= k + 1 /\
    0 <= Znth j (replace_Znth b (Znth b backward 0 + 1) backward) 0 <= k + 1).
  { intros j Hj. split; eapply updated_bounds__step_add_direct; try eassumption;
    intros t Ht; match goal with H : forall q : Z, _ -> _ |- _ =>
      specialize (H t ltac:(lia)); tauto
    end. }
  assert (Hbestnew : (Znth b (replace_Znth b (Znth b backward 0 + 1) backward) 0) =
    Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1))).
  { rewrite ?Znth_replace_Znth_Same by lia.
    repeat match goal with H : context [Znth ?i (replace_Znth ?i _ _) _] |- _ =>
      rewrite Znth_replace_Znth_Same in H by lia
    end. lia. }
  assert (Hnew : ReseatingTallies count (path ++ current :: nil)
    (replace_Znth current 1 visited)
    (replace_Znth f (Znth f forward 0 + 1) forward)
    (replace_Znth b (Znth b backward 0 + 1) backward)
    (Znth b (replace_Znth b (Znth b backward 0 + 1) backward) 0)).
  { eapply tallies_snoc__step_add_direct; eassumption. }
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth f (Znth f forward 0 + 1) forward) (replace_Znth b (Znth b backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: first
      [ solve [rewrite Zlength_app, Zlength_cons, Zlength_nil; unfold k; lia]
      | solve [intros j Hj; specialize (Hbounds j ltac:(lia)); lia]
      | solve [specialize (Hbounds b ltac:(lia)); lia] ].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_11 : min_reseating_cost_entail_wit_4_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  prop_apply (IntArray.full_Zlength seen count (replace_Znth current 1 visited)).
  Intros_p Hvisited.
  prop_apply (IntArray.full_Zlength clockwise count
    (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward)).
  Intros_p Hforward.
  prop_apply (IntArray.full_Zlength counterclockwise count
    (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward)).
  Intros_p Hbackward.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !Zlength_replace_Znth in Hvisited, Hforward, Hbackward.
  assert (Hrowcount : Zlength rows = count) by tauto.
  assert (Hcurrent : 0 <= current < count) by lia.
  assert (Hminus : 0 <= current - Zlength path < count) by lia.
  assert (Hplus : 0 <= current + Zlength path < count) by lia.
  assert (Ht : ReseatingTallies count path visited forward backward best) by assumption.
  assert (Habsent : ~ In current path).
  { apply (proj1 (proj1 (proj2 (proj1 Ht current Hcurrent)))). assumption. }
  assert (Hminus_mod :
    current - Zlength path = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (current - Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hminus. }
  assert (Hplus_mod :
    current + Zlength path = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (current + Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hplus. }
  assert (Hforward_bound : forall j, 0 <= j < count -> 0 <= Znth j forward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  assert (Hbackward_bound : forall j, 0 <= j < count -> 0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward) (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward).
  split_pure_spatial.
  - cancel. cancel.
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    all: try solve [apply Zlength_app_cons].
    all: try solve [specialize (Hforward_bound _ Hminus); lia].
    all: try solve [specialize (Hbackward_bound _ Hplus); lia].
    + eapply cycle_prefix_snoc__step_direct_direct; try eassumption.
      unfold requests_neighbors.
      rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
      first [left; split; [assumption | reflexivity] |
             right; split; [reflexivity | assumption]].
    + eapply tallies_snoc__step_direct_direct; try eassumption; try lia;
      first [left; reflexivity | right; left; reflexivity | right; right; reflexivity].
    + intros j Hj.
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hforward Hminus Hforward_bound j Hj).
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hbackward Hplus Hbackward_bound j Hj).
      repeat split; lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_12 : min_reseating_cost_entail_wit_4_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  prop_apply (IntArray.full_Zlength seen count (replace_Znth current 1 visited)).
  Intros_p Hvisited.
  prop_apply (IntArray.full_Zlength clockwise count
    (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward)).
  Intros_p Hforward.
  prop_apply (IntArray.full_Zlength counterclockwise count
    (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward)).
  Intros_p Hbackward.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !Zlength_replace_Znth in Hvisited, Hforward, Hbackward.
  assert (Hrowcount : Zlength rows = count) by tauto.
  assert (Hcurrent : 0 <= current < count) by lia.
  assert (Hminus : 0 <= current - Zlength path < count) by lia.
  assert (Hplus : 0 <= current + Zlength path < count) by lia.
  assert (Ht : ReseatingTallies count path visited forward backward best) by assumption.
  assert (Habsent : ~ In current path).
  { apply (proj1 (proj1 (proj2 (proj1 Ht current Hcurrent)))). assumption. }
  assert (Hminus_mod :
    current - Zlength path = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (current - Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hminus. }
  assert (Hplus_mod :
    current + Zlength path = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (current + Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hplus. }
  assert (Hforward_bound : forall j, 0 <= j < count -> 0 <= Znth j forward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  assert (Hbackward_bound : forall j, 0 <= j < count -> 0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward) (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward).
  split_pure_spatial.
  - cancel. cancel.
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    all: try solve [apply Zlength_app_cons].
    all: try solve [specialize (Hforward_bound _ Hminus); lia].
    all: try solve [specialize (Hbackward_bound _ Hplus); lia].
    + eapply cycle_prefix_snoc__step_direct_direct; try eassumption.
      unfold requests_neighbors.
      rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
      first [left; split; [assumption | reflexivity] |
             right; split; [reflexivity | assumption]].
    + eapply tallies_snoc__step_direct_direct; try eassumption; try lia;
      first [left; reflexivity | right; left; reflexivity | right; right; reflexivity].
    + intros j Hj.
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hforward Hminus Hforward_bound j Hj).
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hbackward Hplus Hbackward_bound j Hj).
      repeat split; lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_13 : min_reseating_cost_entail_wit_4_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (k := Zlength path) in *.
  set (f := current - k + count) in *.
  set (b := current + k) in *.
  pose proof (IntArray.full_Zlength seen count (replace_Znth current 1 visited)) as Hseenlen.
  prop_apply Hseenlen. Intros_p Hseenlen'.
  pose proof (IntArray.full_Zlength clockwise count
    (replace_Znth f (Znth f forward 0 + 1) forward)) as Hfwlen.
  prop_apply Hfwlen. Intros_p Hfwlen'.
  pose proof (IntArray.full_Zlength counterclockwise count
    (replace_Znth b (Znth b backward 0 + 1) backward)) as Hbwlen.
  prop_apply Hbwlen. Intros_p Hbwlen'.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !length_update__step_add_direct in Hseenlen', Hfwlen', Hbwlen'.
  assert (Hcur : 0 <= current < count) by lia.
  assert (Hf : 0 <= f < count) by (unfold f; lia).
  assert (Hb : 0 <= b < count) by (unfold b; lia).
  assert (Hfm : f = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (f + (-1) * count)
      by (unfold f, k; lia).
    rewrite Z.mod_add by lia. symmetry. now apply Z.mod_small. }
  assert (Hbm : b = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with b by (unfold b, k; lia).
    symmetry. now apply Z.mod_small. }
  assert (Hfresh : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      destruct (proj1 H current Hcur) as [_ [Hvisited _]];
      apply Hvisited; assumption
    end. }
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hcycle : CyclePrefix rows count (path ++ current :: nil) current
    (Znth 1 (Znth current rows nil) 0)).
  { eapply cycle_prefix_snoc__step_add_direct; try eassumption.
    unfold requests_neighbors. left; split; auto. }
  assert (Hbounds : forall j, 0 <= j < count ->
    0 <= Znth j (replace_Znth f (Znth f forward 0 + 1) forward) 0 <= k + 1 /\
    0 <= Znth j (replace_Znth b (Znth b backward 0 + 1) backward) 0 <= k + 1).
  { intros j Hj. split; eapply updated_bounds__step_add_direct; try eassumption;
    intros t Ht; match goal with H : forall q : Z, _ -> _ |- _ =>
      specialize (H t ltac:(lia)); tauto
    end. }
  assert (Hbestnew : (Znth b (replace_Znth b (Znth b backward 0 + 1) backward) 0) =
    Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1))).
  { rewrite ?Znth_replace_Znth_Same by lia.
    repeat match goal with H : context [Znth ?i (replace_Znth ?i _ _) _] |- _ =>
      rewrite Znth_replace_Znth_Same in H by lia
    end. lia. }
  assert (Hnew : ReseatingTallies count (path ++ current :: nil)
    (replace_Znth current 1 visited)
    (replace_Znth f (Znth f forward 0 + 1) forward)
    (replace_Znth b (Znth b backward 0 + 1) backward)
    (Znth b (replace_Znth b (Znth b backward 0 + 1) backward) 0)).
  { eapply tallies_snoc__step_add_direct; eassumption. }
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth f (Znth f forward 0 + 1) forward) (replace_Znth b (Znth b backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: first
      [ solve [rewrite Zlength_app, Zlength_cons, Zlength_nil; unfold k; lia]
      | solve [intros j Hj; specialize (Hbounds j ltac:(lia)); lia]
      | solve [specialize (Hbounds b ltac:(lia)); lia] ].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_14 : min_reseating_cost_entail_wit_4_14.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (k := Zlength path) in *.
  set (f := current - k + count) in *.
  set (b := current + k) in *.
  pose proof (IntArray.full_Zlength seen count (replace_Znth current 1 visited)) as Hseenlen.
  prop_apply Hseenlen. Intros_p Hseenlen'.
  pose proof (IntArray.full_Zlength clockwise count
    (replace_Znth f (Znth f forward 0 + 1) forward)) as Hfwlen.
  prop_apply Hfwlen. Intros_p Hfwlen'.
  pose proof (IntArray.full_Zlength counterclockwise count
    (replace_Znth b (Znth b backward 0 + 1) backward)) as Hbwlen.
  prop_apply Hbwlen. Intros_p Hbwlen'.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !length_update__step_add_direct in Hseenlen', Hfwlen', Hbwlen'.
  assert (Hcur : 0 <= current < count) by lia.
  assert (Hf : 0 <= f < count) by (unfold f; lia).
  assert (Hb : 0 <= b < count) by (unfold b; lia).
  assert (Hfm : f = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (f + (-1) * count)
      by (unfold f, k; lia).
    rewrite Z.mod_add by lia. symmetry. now apply Z.mod_small. }
  assert (Hbm : b = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with b by (unfold b, k; lia).
    symmetry. now apply Z.mod_small. }
  assert (Hfresh : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      destruct (proj1 H current Hcur) as [_ [Hvisited _]];
      apply Hvisited; assumption
    end. }
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hcycle : CyclePrefix rows count (path ++ current :: nil) current
    (Znth 0 (Znth current rows nil) 0)).
  { eapply cycle_prefix_snoc__step_add_direct; try eassumption.
    unfold requests_neighbors. right; split; auto. }
  assert (Hbounds : forall j, 0 <= j < count ->
    0 <= Znth j (replace_Znth f (Znth f forward 0 + 1) forward) 0 <= k + 1 /\
    0 <= Znth j (replace_Znth b (Znth b backward 0 + 1) backward) 0 <= k + 1).
  { intros j Hj. split; eapply updated_bounds__step_add_direct; try eassumption;
    intros t Ht; match goal with H : forall q : Z, _ -> _ |- _ =>
      specialize (H t ltac:(lia)); tauto
    end. }
  assert (Hbestnew : (Znth b (replace_Znth b (Znth b backward 0 + 1) backward) 0) =
    Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1))).
  { rewrite ?Znth_replace_Znth_Same by lia.
    repeat match goal with H : context [Znth ?i (replace_Znth ?i _ _) _] |- _ =>
      rewrite Znth_replace_Znth_Same in H by lia
    end. lia. }
  assert (Hnew : ReseatingTallies count (path ++ current :: nil)
    (replace_Znth current 1 visited)
    (replace_Znth f (Znth f forward 0 + 1) forward)
    (replace_Znth b (Znth b backward 0 + 1) backward)
    (Znth b (replace_Znth b (Znth b backward 0 + 1) backward) 0)).
  { eapply tallies_snoc__step_add_direct; eassumption. }
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth f (Znth f forward 0 + 1) forward) (replace_Znth b (Znth b backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: first
      [ solve [rewrite Zlength_app, Zlength_cons, Zlength_nil; unfold k; lia]
      | solve [intros j Hj; specialize (Hbounds j ltac:(lia)); lia]
      | solve [specialize (Hbounds b ltac:(lia)); lia] ].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_15 : min_reseating_cost_entail_wit_4_15.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  prop_apply (IntArray.full_Zlength seen count (replace_Znth current 1 visited)).
  Intros_p Hvisited.
  prop_apply (IntArray.full_Zlength clockwise count
    (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward)).
  Intros_p Hforward.
  prop_apply (IntArray.full_Zlength counterclockwise count
    (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward)).
  Intros_p Hbackward.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !Zlength_replace_Znth in Hvisited, Hforward, Hbackward.
  assert (Hrowcount : Zlength rows = count) by tauto.
  assert (Hcurrent : 0 <= current < count) by lia.
  assert (Hminus : 0 <= current - Zlength path < count) by lia.
  assert (Hplus : 0 <= current + Zlength path < count) by lia.
  assert (Ht : ReseatingTallies count path visited forward backward best) by assumption.
  assert (Habsent : ~ In current path).
  { apply (proj1 (proj1 (proj2 (proj1 Ht current Hcurrent)))). assumption. }
  assert (Hminus_mod :
    current - Zlength path = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (current - Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hminus. }
  assert (Hplus_mod :
    current + Zlength path = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (current + Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hplus. }
  assert (Hforward_bound : forall j, 0 <= j < count -> 0 <= Znth j forward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  assert (Hbackward_bound : forall j, 0 <= j < count -> 0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward) (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward).
  split_pure_spatial.
  - cancel. cancel.
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    all: try solve [apply Zlength_app_cons].
    all: try solve [specialize (Hforward_bound _ Hminus); lia].
    all: try solve [specialize (Hbackward_bound _ Hplus); lia].
    + eapply cycle_prefix_snoc__step_direct_direct; try eassumption.
      unfold requests_neighbors.
      rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
      first [left; split; [assumption | reflexivity] |
             right; split; [reflexivity | assumption]].
    + eapply tallies_snoc__step_direct_direct; try eassumption; try lia;
      first [left; reflexivity | right; left; reflexivity | right; right; reflexivity].
    + intros j Hj.
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hforward Hminus Hforward_bound j Hj).
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hbackward Hplus Hbackward_bound j Hj).
      repeat split; lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_16 : min_reseating_cost_entail_wit_4_16.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  prop_apply (IntArray.full_Zlength seen count (replace_Znth current 1 visited)).
  Intros_p Hvisited.
  prop_apply (IntArray.full_Zlength clockwise count
    (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward)).
  Intros_p Hforward.
  prop_apply (IntArray.full_Zlength counterclockwise count
    (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward)).
  Intros_p Hbackward.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !Zlength_replace_Znth in Hvisited, Hforward, Hbackward.
  assert (Hrowcount : Zlength rows = count) by tauto.
  assert (Hcurrent : 0 <= current < count) by lia.
  assert (Hminus : 0 <= current - Zlength path < count) by lia.
  assert (Hplus : 0 <= current + Zlength path < count) by lia.
  assert (Ht : ReseatingTallies count path visited forward backward best) by assumption.
  assert (Habsent : ~ In current path).
  { apply (proj1 (proj1 (proj2 (proj1 Ht current Hcurrent)))). assumption. }
  assert (Hminus_mod :
    current - Zlength path = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (current - Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hminus. }
  assert (Hplus_mod :
    current + Zlength path = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (current + Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hplus. }
  assert (Hforward_bound : forall j, 0 <= j < count -> 0 <= Znth j forward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  assert (Hbackward_bound : forall j, 0 <= j < count -> 0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward) (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward).
  split_pure_spatial.
  - cancel. cancel.
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    all: try solve [apply Zlength_app_cons].
    all: try solve [specialize (Hforward_bound _ Hminus); lia].
    all: try solve [specialize (Hbackward_bound _ Hplus); lia].
    + eapply cycle_prefix_snoc__step_direct_direct; try eassumption.
      unfold requests_neighbors.
      rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
      first [left; split; [assumption | reflexivity] |
             right; split; [reflexivity | assumption]].
    + eapply tallies_snoc__step_direct_direct; try eassumption; try lia;
      first [left; reflexivity | right; left; reflexivity | right; right; reflexivity].
    + intros j Hj.
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hforward Hminus Hforward_bound j Hj).
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hbackward Hplus Hbackward_bound j Hj).
      repeat split; lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_17 : min_reseating_cost_entail_wit_4_17.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.full ?p ?n ?m ?rows] =>
    prop_apply (IntArray2.full_Zlength p n m rows); Intros
  end.
  repeat match goal with
  | |- context [IntArray.full ?p ?n ?l] =>
    lazymatch l with
    | replace_Znth ?i ?v ?old =>
      tryif (match goal with H : Zlength old = n |- _ => idtac end)
      then fail
      else (prop_apply (IntArray.full_Zlength p n l); Intros;
            assert (Zlength old = n) by (rewrite <- (Zlength_replace_Znth old i v); assumption))
    end
  end.
  assert (Hf : 0 <= current - position + count < count) by lia.
  assert (Hb : 0 <= current + position - count < count) by lia.
  assert (Hu : 0 <= current < count) by lia.
  assert (Habs : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      exact (proj1 (proj1 (proj2 ((proj1 H) current Hu))) ltac:(assumption))
    end. }
  assert (Ef : current - position + count = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with ((current - position + count) + (-1)*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hf. }
  assert (Eb : current + position - count = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with ((current + position - count) + 1*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hb. }
  pose proof (tallies_snoc__step_add_sub count path current visited forward backward best _ _
      ltac:(assumption) ltac:(assumption) ltac:(assumption) Hu Hf Hb Ef Eb ltac:(assumption)) as Hnew.
  assert (Hbf : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current - position + count)
                    (Znth (current - position + count) forward 0 + 1) forward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  assert (Hbb : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current + position - count)
                    (Znth (current + position - count) backward 0 + 1) backward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  pose proof (Hbf _ Hf) as Hbestf.
  pose proof (Hbb _ Hb) as Hbestb.
  Exists (path ++ (current :: nil)) (replace_Znth current 1 visited) (replace_Znth (current - position + count) (Znth (current - position + count) forward 0 + 1) forward) (replace_Znth (current + position - count) (Znth (current + position - count) backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial;
      try solve [lia | rewrite zlength_snoc__step_add_sub; lia].
    + eapply cycle_prefix_snoc__step_add_sub; try eassumption.
      unfold requests_neighbors.
      match goal with H : context [Znth current rows ?d] |- _ =>
        rewrite (Znth_indep rows current nil d) by lia
      end.
      tauto.
    + repeat rewrite Znth_replace_Znth_Same in * by lia.
      match goal with
      | |- ReseatingTallies _ _ _ _ _ ?answer =>
        let maximum := constr:(Z.max best (Z.max
          (Znth (current - position + count) forward 0 + 1)
          (Znth (current + position - count) backward 0 + 1))) in
        replace maximum with answer in Hnew by lia;
        exact Hnew
      end.
    + intros j Hj. specialize (Hbf j Hj). specialize (Hbb j Hj). lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_18 : min_reseating_cost_entail_wit_4_18.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.full ?p ?n ?m ?rows] =>
    prop_apply (IntArray2.full_Zlength p n m rows); Intros
  end.
  repeat match goal with
  | |- context [IntArray.full ?p ?n ?l] =>
    lazymatch l with
    | replace_Znth ?i ?v ?old =>
      tryif (match goal with H : Zlength old = n |- _ => idtac end)
      then fail
      else (prop_apply (IntArray.full_Zlength p n l); Intros;
            assert (Zlength old = n) by (rewrite <- (Zlength_replace_Znth old i v); assumption))
    end
  end.
  assert (Hf : 0 <= current - position + count < count) by lia.
  assert (Hb : 0 <= current + position - count < count) by lia.
  assert (Hu : 0 <= current < count) by lia.
  assert (Habs : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      exact (proj1 (proj1 (proj2 ((proj1 H) current Hu))) ltac:(assumption))
    end. }
  assert (Ef : current - position + count = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with ((current - position + count) + (-1)*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hf. }
  assert (Eb : current + position - count = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with ((current + position - count) + 1*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hb. }
  pose proof (tallies_snoc__step_add_sub count path current visited forward backward best _ _
      ltac:(assumption) ltac:(assumption) ltac:(assumption) Hu Hf Hb Ef Eb ltac:(assumption)) as Hnew.
  assert (Hbf : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current - position + count)
                    (Znth (current - position + count) forward 0 + 1) forward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  assert (Hbb : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current + position - count)
                    (Znth (current + position - count) backward 0 + 1) backward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  pose proof (Hbf _ Hf) as Hbestf.
  pose proof (Hbb _ Hb) as Hbestb.
  Exists (path ++ (current :: nil)) (replace_Znth current 1 visited) (replace_Znth (current - position + count) (Znth (current - position + count) forward 0 + 1) forward) (replace_Znth (current + position - count) (Znth (current + position - count) backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial;
      try solve [lia | rewrite zlength_snoc__step_add_sub; lia].
    + eapply cycle_prefix_snoc__step_add_sub; try eassumption.
      unfold requests_neighbors.
      match goal with H : context [Znth current rows ?d] |- _ =>
        rewrite (Znth_indep rows current nil d) by lia
      end.
      tauto.
    + repeat rewrite Znth_replace_Znth_Same in * by lia.
      match goal with
      | |- ReseatingTallies _ _ _ _ _ ?answer =>
        let maximum := constr:(Z.max best (Z.max
          (Znth (current - position + count) forward 0 + 1)
          (Znth (current + position - count) backward 0 + 1))) in
        replace maximum with answer in Hnew by lia;
        exact Hnew
      end.
    + intros j Hj. specialize (Hbf j Hj). specialize (Hbb j Hj). lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_19 : min_reseating_cost_entail_wit_4_19.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (kf := current - Zlength path) in *.
  set (kb := current + Zlength path - count) in *.
  set (v' := replace_Znth current 1 visited) in *.
  set (f' := replace_Znth kf (Znth kf forward 0 + 1) forward) in *.
  set (b' := replace_Znth kb (Znth kb backward 0 + 1) backward) in *.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows). Intros_p Hrows.
  prop_apply (IntArray.full_Zlength seen count v'). Intros_p Hvs.
  prop_apply (IntArray.full_Zlength clockwise count f'). Intros_p Hfs.
  prop_apply (IntArray.full_Zlength counterclockwise count b'). Intros_p Hbs.
  unfold v' in Hvs; unfold f' in Hfs; unfold b' in Hbs.
  rewrite Zlength_replace_Znth in Hvs, Hfs, Hbs.
  pose proof (Zlength_nonneg path) as Hlen.
  assert (Hkfs : 0 <= kf < count) by (unfold kf; lia).
  assert (Hkbs : 0 <= kb < count) by (unfold kb; lia).
  assert (Hkf : kf = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with kf by (unfold kf; lia).
    symmetry. apply Z.mod_small. exact Hkfs. }
  assert (Hkb : kb = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (kb + 1 * count) by (unfold kb; lia).
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hkbs. }
  assert (Hfread : Znth kf f' 0 = Znth kf forward 0 + 1)
    by (unfold f'; apply Znth_replace_Znth_Same; lia).
  assert (Hbread : Znth kb b' 0 = Znth kb backward 0 + 1)
    by (unfold b'; apply Znth_replace_Znth_Same; lia).
  assert (Hold : forall j, 0 <= j < count ->
    0 <= Znth j forward 0 <= Zlength path /\
    0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. match goal with H : forall z : Z, 0 <= z < count -> _ |- _ =>
      specialize (H j Hj); lia end. }
  assert (Hnew : forall j, 0 <= j < count ->
    0 <= Znth j f' 0 <= Zlength path + 1 /\
    0 <= Znth j b' 0 <= Zlength path + 1).
  { intros j Hj. unfold f', b'.
    rewrite !tally_update_read__step_direct_sub by lia.
    pose proof (Hold j Hj).
    pose proof (Hold kf Hkfs).
    pose proof (Hold kb Hkbs).
    destruct (Z.eq_dec kf j), (Z.eq_dec kb j); lia. }
  pose proof ((proj1 (proj1 (proj2 (proj1 PreH19 current ltac:(lia))))) PreH7) as Habsent.
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
  Exists (path ++ (current :: nil)) v' f' b'.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      first [assumption
        | rewrite snoc_length__step_direct_sub; lia
        | eapply cycle_prefix_snoc__step_direct_sub; [eassumption | lia | exact Habsent | unfold requests_neighbors; cbn zeta; tauto]
        | eapply tallies_snoc__step_direct_sub; try eassumption; try lia;
            rewrite ?Hfread, ?Hbread in *; lia
        | intros j Hj; specialize (Hnew j Hj); lia
        | specialize (Hnew kf Hkfs); specialize (Hold kb Hkbs); lia
        | specialize (Hnew kb Hkbs); specialize (Hold kf Hkfs); lia
        | lia].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_20 : min_reseating_cost_entail_wit_4_20.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (kf := current - Zlength path) in *.
  set (kb := current + Zlength path - count) in *.
  set (v' := replace_Znth current 1 visited) in *.
  set (f' := replace_Znth kf (Znth kf forward 0 + 1) forward) in *.
  set (b' := replace_Znth kb (Znth kb backward 0 + 1) backward) in *.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows). Intros_p Hrows.
  prop_apply (IntArray.full_Zlength seen count v'). Intros_p Hvs.
  prop_apply (IntArray.full_Zlength clockwise count f'). Intros_p Hfs.
  prop_apply (IntArray.full_Zlength counterclockwise count b'). Intros_p Hbs.
  unfold v' in Hvs; unfold f' in Hfs; unfold b' in Hbs.
  rewrite Zlength_replace_Znth in Hvs, Hfs, Hbs.
  pose proof (Zlength_nonneg path) as Hlen.
  assert (Hkfs : 0 <= kf < count) by (unfold kf; lia).
  assert (Hkbs : 0 <= kb < count) by (unfold kb; lia).
  assert (Hkf : kf = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with kf by (unfold kf; lia).
    symmetry. apply Z.mod_small. exact Hkfs. }
  assert (Hkb : kb = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (kb + 1 * count) by (unfold kb; lia).
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hkbs. }
  assert (Hfread : Znth kf f' 0 = Znth kf forward 0 + 1)
    by (unfold f'; apply Znth_replace_Znth_Same; lia).
  assert (Hbread : Znth kb b' 0 = Znth kb backward 0 + 1)
    by (unfold b'; apply Znth_replace_Znth_Same; lia).
  assert (Hold : forall j, 0 <= j < count ->
    0 <= Znth j forward 0 <= Zlength path /\
    0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. match goal with H : forall z : Z, 0 <= z < count -> _ |- _ =>
      specialize (H j Hj); lia end. }
  assert (Hnew : forall j, 0 <= j < count ->
    0 <= Znth j f' 0 <= Zlength path + 1 /\
    0 <= Znth j b' 0 <= Zlength path + 1).
  { intros j Hj. unfold f', b'.
    rewrite !tally_update_read__step_direct_sub by lia.
    pose proof (Hold j Hj).
    pose proof (Hold kf Hkfs).
    pose proof (Hold kb Hkbs).
    destruct (Z.eq_dec kf j), (Z.eq_dec kb j); lia. }
  pose proof ((proj1 (proj1 (proj2 (proj1 PreH20 current ltac:(lia))))) PreH8) as Habsent.
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
  Exists (path ++ (current :: nil)) v' f' b'.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      first [assumption
        | rewrite snoc_length__step_direct_sub; lia
        | eapply cycle_prefix_snoc__step_direct_sub; [eassumption | lia | exact Habsent | unfold requests_neighbors; cbn zeta; tauto]
        | eapply tallies_snoc__step_direct_sub; try eassumption; try lia;
            rewrite ?Hfread, ?Hbread in *; lia
        | intros j Hj; specialize (Hnew j Hj); lia
        | specialize (Hnew kf Hkfs); specialize (Hold kb Hkbs); lia
        | specialize (Hnew kb Hkbs); specialize (Hold kf Hkfs); lia
        | lia].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_21 : min_reseating_cost_entail_wit_4_21.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.full ?p ?n ?m ?rows] =>
    prop_apply (IntArray2.full_Zlength p n m rows); Intros
  end.
  repeat match goal with
  | |- context [IntArray.full ?p ?n ?l] =>
    lazymatch l with
    | replace_Znth ?i ?v ?old =>
      tryif (match goal with H : Zlength old = n |- _ => idtac end)
      then fail
      else (prop_apply (IntArray.full_Zlength p n l); Intros;
            assert (Zlength old = n) by (rewrite <- (Zlength_replace_Znth old i v); assumption))
    end
  end.
  assert (Hf : 0 <= current - position + count < count) by lia.
  assert (Hb : 0 <= current + position - count < count) by lia.
  assert (Hu : 0 <= current < count) by lia.
  assert (Habs : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      exact (proj1 (proj1 (proj2 ((proj1 H) current Hu))) ltac:(assumption))
    end. }
  assert (Ef : current - position + count = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with ((current - position + count) + (-1)*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hf. }
  assert (Eb : current + position - count = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with ((current + position - count) + 1*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hb. }
  pose proof (tallies_snoc__step_add_sub count path current visited forward backward best _ _
      ltac:(assumption) ltac:(assumption) ltac:(assumption) Hu Hf Hb Ef Eb ltac:(assumption)) as Hnew.
  assert (Hbf : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current - position + count)
                    (Znth (current - position + count) forward 0 + 1) forward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  assert (Hbb : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current + position - count)
                    (Znth (current + position - count) backward 0 + 1) backward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  pose proof (Hbf _ Hf) as Hbestf.
  pose proof (Hbb _ Hb) as Hbestb.
  Exists (path ++ (current :: nil)) (replace_Znth current 1 visited) (replace_Znth (current - position + count) (Znth (current - position + count) forward 0 + 1) forward) (replace_Znth (current + position - count) (Znth (current + position - count) backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial;
      try solve [lia | rewrite zlength_snoc__step_add_sub; lia].
    + eapply cycle_prefix_snoc__step_add_sub; try eassumption.
      unfold requests_neighbors.
      match goal with H : context [Znth current rows ?d] |- _ =>
        rewrite (Znth_indep rows current nil d) by lia
      end.
      tauto.
    + repeat rewrite Znth_replace_Znth_Same in * by lia.
      match goal with
      | |- ReseatingTallies _ _ _ _ _ ?answer =>
        let maximum := constr:(Z.max best (Z.max
          (Znth (current - position + count) forward 0 + 1)
          (Znth (current + position - count) backward 0 + 1))) in
        replace maximum with answer in Hnew by lia;
        exact Hnew
      end.
    + intros j Hj. specialize (Hbf j Hj). specialize (Hbb j Hj). lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_22 : min_reseating_cost_entail_wit_4_22.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | |- context [IntArray2.full ?p ?n ?m ?rows] =>
    prop_apply (IntArray2.full_Zlength p n m rows); Intros
  end.
  repeat match goal with
  | |- context [IntArray.full ?p ?n ?l] =>
    lazymatch l with
    | replace_Znth ?i ?v ?old =>
      tryif (match goal with H : Zlength old = n |- _ => idtac end)
      then fail
      else (prop_apply (IntArray.full_Zlength p n l); Intros;
            assert (Zlength old = n) by (rewrite <- (Zlength_replace_Znth old i v); assumption))
    end
  end.
  assert (Hf : 0 <= current - position + count < count) by lia.
  assert (Hb : 0 <= current + position - count < count) by lia.
  assert (Hu : 0 <= current < count) by lia.
  assert (Habs : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      exact (proj1 (proj1 (proj2 ((proj1 H) current Hu))) ltac:(assumption))
    end. }
  assert (Ef : current - position + count = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with ((current - position + count) + (-1)*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hf. }
  assert (Eb : current + position - count = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with ((current + position - count) + 1*count) by lia.
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hb. }
  pose proof (tallies_snoc__step_add_sub count path current visited forward backward best _ _
      ltac:(assumption) ltac:(assumption) ltac:(assumption) Hu Hf Hb Ef Eb ltac:(assumption)) as Hnew.
  assert (Hbf : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current - position + count)
                    (Znth (current - position + count) forward 0 + 1) forward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  assert (Hbb : forall j, 0 <= j < count ->
      0 <= Znth j (replace_Znth (current + position - count)
                    (Znth (current + position - count) backward 0 + 1) backward) 0 <= position + 1).
  { intros j Hj. eapply updated_bound__step_add_sub; try eassumption.
    intros x Hx. match goal with H : forall j, 0 <= j /\ j < count -> _ |- _ =>
      specialize (H x Hx); lia end. }
  pose proof (Hbf _ Hf) as Hbestf.
  pose proof (Hbb _ Hb) as Hbestb.
  Exists (path ++ (current :: nil)) (replace_Znth current 1 visited) (replace_Znth (current - position + count) (Znth (current - position + count) forward 0 + 1) forward) (replace_Znth (current + position - count) (Znth (current + position - count) backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial;
      try solve [lia | rewrite zlength_snoc__step_add_sub; lia].
    + eapply cycle_prefix_snoc__step_add_sub; try eassumption.
      unfold requests_neighbors.
      match goal with H : context [Znth current rows ?d] |- _ =>
        rewrite (Znth_indep rows current nil d) by lia
      end.
      tauto.
    + repeat rewrite Znth_replace_Znth_Same in * by lia.
      match goal with
      | |- ReseatingTallies _ _ _ _ _ ?answer =>
        let maximum := constr:(Z.max best (Z.max
          (Znth (current - position + count) forward 0 + 1)
          (Znth (current + position - count) backward 0 + 1))) in
        replace maximum with answer in Hnew by lia;
        exact Hnew
      end.
    + intros j Hj. specialize (Hbf j Hj). specialize (Hbb j Hj). lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_23 : min_reseating_cost_entail_wit_4_23.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (kf := current - Zlength path) in *.
  set (kb := current + Zlength path - count) in *.
  set (v' := replace_Znth current 1 visited) in *.
  set (f' := replace_Znth kf (Znth kf forward 0 + 1) forward) in *.
  set (b' := replace_Znth kb (Znth kb backward 0 + 1) backward) in *.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows). Intros_p Hrows.
  prop_apply (IntArray.full_Zlength seen count v'). Intros_p Hvs.
  prop_apply (IntArray.full_Zlength clockwise count f'). Intros_p Hfs.
  prop_apply (IntArray.full_Zlength counterclockwise count b'). Intros_p Hbs.
  unfold v' in Hvs; unfold f' in Hfs; unfold b' in Hbs.
  rewrite Zlength_replace_Znth in Hvs, Hfs, Hbs.
  pose proof (Zlength_nonneg path) as Hlen.
  assert (Hkfs : 0 <= kf < count) by (unfold kf; lia).
  assert (Hkbs : 0 <= kb < count) by (unfold kb; lia).
  assert (Hkf : kf = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with kf by (unfold kf; lia).
    symmetry. apply Z.mod_small. exact Hkfs. }
  assert (Hkb : kb = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (kb + 1 * count) by (unfold kb; lia).
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hkbs. }
  assert (Hfread : Znth kf f' 0 = Znth kf forward 0 + 1)
    by (unfold f'; apply Znth_replace_Znth_Same; lia).
  assert (Hbread : Znth kb b' 0 = Znth kb backward 0 + 1)
    by (unfold b'; apply Znth_replace_Znth_Same; lia).
  assert (Hold : forall j, 0 <= j < count ->
    0 <= Znth j forward 0 <= Zlength path /\
    0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. match goal with H : forall z : Z, 0 <= z < count -> _ |- _ =>
      specialize (H j Hj); lia end. }
  assert (Hnew : forall j, 0 <= j < count ->
    0 <= Znth j f' 0 <= Zlength path + 1 /\
    0 <= Znth j b' 0 <= Zlength path + 1).
  { intros j Hj. unfold f', b'.
    rewrite !tally_update_read__step_direct_sub by lia.
    pose proof (Hold j Hj).
    pose proof (Hold kf Hkfs).
    pose proof (Hold kb Hkbs).
    destruct (Z.eq_dec kf j), (Z.eq_dec kb j); lia. }
  pose proof ((proj1 (proj1 (proj2 (proj1 PreH19 current ltac:(lia))))) PreH7) as Habsent.
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
  Exists (path ++ (current :: nil)) v' f' b'.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      first [assumption
        | rewrite snoc_length__step_direct_sub; lia
        | eapply cycle_prefix_snoc__step_direct_sub; [eassumption | lia | exact Habsent | unfold requests_neighbors; cbn zeta; tauto]
        | eapply tallies_snoc__step_direct_sub; try eassumption; try lia;
            rewrite ?Hfread, ?Hbread in *; lia
        | intros j Hj; specialize (Hnew j Hj); lia
        | specialize (Hnew kf Hkfs); specialize (Hold kb Hkbs); lia
        | specialize (Hnew kb Hkbs); specialize (Hold kf Hkfs); lia
        | lia].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_24 : min_reseating_cost_entail_wit_4_24.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (kf := current - Zlength path) in *.
  set (kb := current + Zlength path - count) in *.
  set (v' := replace_Znth current 1 visited) in *.
  set (f' := replace_Znth kf (Znth kf forward 0 + 1) forward) in *.
  set (b' := replace_Znth kb (Znth kb backward 0 + 1) backward) in *.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows). Intros_p Hrows.
  prop_apply (IntArray.full_Zlength seen count v'). Intros_p Hvs.
  prop_apply (IntArray.full_Zlength clockwise count f'). Intros_p Hfs.
  prop_apply (IntArray.full_Zlength counterclockwise count b'). Intros_p Hbs.
  unfold v' in Hvs; unfold f' in Hfs; unfold b' in Hbs.
  rewrite Zlength_replace_Znth in Hvs, Hfs, Hbs.
  pose proof (Zlength_nonneg path) as Hlen.
  assert (Hkfs : 0 <= kf < count) by (unfold kf; lia).
  assert (Hkbs : 0 <= kb < count) by (unfold kb; lia).
  assert (Hkf : kf = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with kf by (unfold kf; lia).
    symmetry. apply Z.mod_small. exact Hkfs. }
  assert (Hkb : kb = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (kb + 1 * count) by (unfold kb; lia).
    rewrite Z.mod_add by lia. symmetry. apply Z.mod_small. exact Hkbs. }
  assert (Hfread : Znth kf f' 0 = Znth kf forward 0 + 1)
    by (unfold f'; apply Znth_replace_Znth_Same; lia).
  assert (Hbread : Znth kb b' 0 = Znth kb backward 0 + 1)
    by (unfold b'; apply Znth_replace_Znth_Same; lia).
  assert (Hold : forall j, 0 <= j < count ->
    0 <= Znth j forward 0 <= Zlength path /\
    0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. match goal with H : forall z : Z, 0 <= z < count -> _ |- _ =>
      specialize (H j Hj); lia end. }
  assert (Hnew : forall j, 0 <= j < count ->
    0 <= Znth j f' 0 <= Zlength path + 1 /\
    0 <= Znth j b' 0 <= Zlength path + 1).
  { intros j Hj. unfold f', b'.
    rewrite !tally_update_read__step_direct_sub by lia.
    pose proof (Hold j Hj).
    pose proof (Hold kf Hkfs).
    pose proof (Hold kb Hkbs).
    destruct (Z.eq_dec kf j), (Z.eq_dec kb j); lia. }
  pose proof ((proj1 (proj1 (proj2 (proj1 PreH20 current ltac:(lia))))) PreH8) as Habsent.
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
  Exists (path ++ (current :: nil)) v' f' b'.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      first [assumption
        | rewrite snoc_length__step_direct_sub; lia
        | eapply cycle_prefix_snoc__step_direct_sub; [eassumption | lia | exact Habsent | unfold requests_neighbors; cbn zeta; tauto]
        | eapply tallies_snoc__step_direct_sub; try eassumption; try lia;
            rewrite ?Hfread, ?Hbread in *; lia
        | intros j Hj; specialize (Hnew j Hj); lia
        | specialize (Hnew kf Hkfs); specialize (Hold kb Hkbs); lia
        | specialize (Hnew kb Hkbs); specialize (Hold kf Hkfs); lia
        | lia].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_25 : min_reseating_cost_entail_wit_4_25.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (k := Zlength path) in *.
  set (f := current - k + count) in *.
  set (b := current + k) in *.
  pose proof (IntArray.full_Zlength seen count (replace_Znth current 1 visited)) as Hseenlen.
  prop_apply Hseenlen. Intros_p Hseenlen'.
  pose proof (IntArray.full_Zlength clockwise count
    (replace_Znth f (Znth f forward 0 + 1) forward)) as Hfwlen.
  prop_apply Hfwlen. Intros_p Hfwlen'.
  pose proof (IntArray.full_Zlength counterclockwise count
    (replace_Znth b (Znth b backward 0 + 1) backward)) as Hbwlen.
  prop_apply Hbwlen. Intros_p Hbwlen'.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !length_update__step_add_direct in Hseenlen', Hfwlen', Hbwlen'.
  assert (Hcur : 0 <= current < count) by lia.
  assert (Hf : 0 <= f < count) by (unfold f; lia).
  assert (Hb : 0 <= b < count) by (unfold b; lia).
  assert (Hfm : f = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (f + (-1) * count)
      by (unfold f, k; lia).
    rewrite Z.mod_add by lia. symmetry. now apply Z.mod_small. }
  assert (Hbm : b = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with b by (unfold b, k; lia).
    symmetry. now apply Z.mod_small. }
  assert (Hfresh : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      destruct (proj1 H current Hcur) as [_ [Hvisited _]];
      apply Hvisited; assumption
    end. }
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hcycle : CyclePrefix rows count (path ++ current :: nil) current
    (Znth 1 (Znth current rows nil) 0)).
  { eapply cycle_prefix_snoc__step_add_direct; try eassumption.
    unfold requests_neighbors. left; split; auto. }
  assert (Hbounds : forall j, 0 <= j < count ->
    0 <= Znth j (replace_Znth f (Znth f forward 0 + 1) forward) 0 <= k + 1 /\
    0 <= Znth j (replace_Znth b (Znth b backward 0 + 1) backward) 0 <= k + 1).
  { intros j Hj. split; eapply updated_bounds__step_add_direct; try eassumption;
    intros t Ht; match goal with H : forall q : Z, _ -> _ |- _ =>
      specialize (H t ltac:(lia)); tauto
    end. }
  assert (Hbestnew : (Znth f (replace_Znth f (Znth f forward 0 + 1) forward) 0) =
    Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1))).
  { rewrite ?Znth_replace_Znth_Same by lia.
    repeat match goal with H : context [Znth ?i (replace_Znth ?i _ _) _] |- _ =>
      rewrite Znth_replace_Znth_Same in H by lia
    end. lia. }
  assert (Hnew : ReseatingTallies count (path ++ current :: nil)
    (replace_Znth current 1 visited)
    (replace_Znth f (Znth f forward 0 + 1) forward)
    (replace_Znth b (Znth b backward 0 + 1) backward)
    (Znth f (replace_Znth f (Znth f forward 0 + 1) forward) 0)).
  { eapply tallies_snoc__step_add_direct; eassumption. }
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth f (Znth f forward 0 + 1) forward) (replace_Znth b (Znth b backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: first
      [ solve [rewrite Zlength_app, Zlength_cons, Zlength_nil; unfold k; lia]
      | solve [intros j Hj; specialize (Hbounds j ltac:(lia)); lia]
      | solve [specialize (Hbounds f ltac:(lia)); lia] ].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_26 : min_reseating_cost_entail_wit_4_26.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (k := Zlength path) in *.
  set (f := current - k + count) in *.
  set (b := current + k) in *.
  pose proof (IntArray.full_Zlength seen count (replace_Znth current 1 visited)) as Hseenlen.
  prop_apply Hseenlen. Intros_p Hseenlen'.
  pose proof (IntArray.full_Zlength clockwise count
    (replace_Znth f (Znth f forward 0 + 1) forward)) as Hfwlen.
  prop_apply Hfwlen. Intros_p Hfwlen'.
  pose proof (IntArray.full_Zlength counterclockwise count
    (replace_Znth b (Znth b backward 0 + 1) backward)) as Hbwlen.
  prop_apply Hbwlen. Intros_p Hbwlen'.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !length_update__step_add_direct in Hseenlen', Hfwlen', Hbwlen'.
  assert (Hcur : 0 <= current < count) by lia.
  assert (Hf : 0 <= f < count) by (unfold f; lia).
  assert (Hb : 0 <= b < count) by (unfold b; lia).
  assert (Hfm : f = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (f + (-1) * count)
      by (unfold f, k; lia).
    rewrite Z.mod_add by lia. symmetry. now apply Z.mod_small. }
  assert (Hbm : b = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with b by (unfold b, k; lia).
    symmetry. now apply Z.mod_small. }
  assert (Hfresh : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      destruct (proj1 H current Hcur) as [_ [Hvisited _]];
      apply Hvisited; assumption
    end. }
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hcycle : CyclePrefix rows count (path ++ current :: nil) current
    (Znth 0 (Znth current rows nil) 0)).
  { eapply cycle_prefix_snoc__step_add_direct; try eassumption.
    unfold requests_neighbors. right; split; auto. }
  assert (Hbounds : forall j, 0 <= j < count ->
    0 <= Znth j (replace_Znth f (Znth f forward 0 + 1) forward) 0 <= k + 1 /\
    0 <= Znth j (replace_Znth b (Znth b backward 0 + 1) backward) 0 <= k + 1).
  { intros j Hj. split; eapply updated_bounds__step_add_direct; try eassumption;
    intros t Ht; match goal with H : forall q : Z, _ -> _ |- _ =>
      specialize (H t ltac:(lia)); tauto
    end. }
  assert (Hbestnew : (Znth f (replace_Znth f (Znth f forward 0 + 1) forward) 0) =
    Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1))).
  { rewrite ?Znth_replace_Znth_Same by lia.
    repeat match goal with H : context [Znth ?i (replace_Znth ?i _ _) _] |- _ =>
      rewrite Znth_replace_Znth_Same in H by lia
    end. lia. }
  assert (Hnew : ReseatingTallies count (path ++ current :: nil)
    (replace_Znth current 1 visited)
    (replace_Znth f (Znth f forward 0 + 1) forward)
    (replace_Znth b (Znth b backward 0 + 1) backward)
    (Znth f (replace_Znth f (Znth f forward 0 + 1) forward) 0)).
  { eapply tallies_snoc__step_add_direct; eassumption. }
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth f (Znth f forward 0 + 1) forward) (replace_Znth b (Znth b backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: first
      [ solve [rewrite Zlength_app, Zlength_cons, Zlength_nil; unfold k; lia]
      | solve [intros j Hj; specialize (Hbounds j ltac:(lia)); lia]
      | solve [specialize (Hbounds f ltac:(lia)); lia] ].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_27 : min_reseating_cost_entail_wit_4_27.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  prop_apply (IntArray.full_Zlength seen count (replace_Znth current 1 visited)).
  Intros_p Hvisited.
  prop_apply (IntArray.full_Zlength clockwise count
    (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward)).
  Intros_p Hforward.
  prop_apply (IntArray.full_Zlength counterclockwise count
    (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward)).
  Intros_p Hbackward.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !Zlength_replace_Znth in Hvisited, Hforward, Hbackward.
  assert (Hrowcount : Zlength rows = count) by tauto.
  assert (Hcurrent : 0 <= current < count) by lia.
  assert (Hminus : 0 <= current - Zlength path < count) by lia.
  assert (Hplus : 0 <= current + Zlength path < count) by lia.
  assert (Ht : ReseatingTallies count path visited forward backward best) by assumption.
  assert (Habsent : ~ In current path).
  { apply (proj1 (proj1 (proj2 (proj1 Ht current Hcurrent)))). assumption. }
  assert (Hminus_mod :
    current - Zlength path = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (current - Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hminus. }
  assert (Hplus_mod :
    current + Zlength path = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (current + Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hplus. }
  assert (Hforward_bound : forall j, 0 <= j < count -> 0 <= Znth j forward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  assert (Hbackward_bound : forall j, 0 <= j < count -> 0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward) (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward).
  split_pure_spatial.
  - cancel. cancel.
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    all: try solve [apply Zlength_app_cons].
    all: try solve [specialize (Hforward_bound _ Hminus); lia].
    all: try solve [specialize (Hbackward_bound _ Hplus); lia].
    + eapply cycle_prefix_snoc__step_direct_direct; try eassumption.
      unfold requests_neighbors.
      rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
      first [left; split; [assumption | reflexivity] |
             right; split; [reflexivity | assumption]].
    + eapply tallies_snoc__step_direct_direct; try eassumption; try lia;
      first [left; reflexivity | right; left; reflexivity | right; right; reflexivity].
    + intros j Hj.
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hforward Hminus Hforward_bound j Hj).
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hbackward Hplus Hbackward_bound j Hj).
      repeat split; lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_28 : min_reseating_cost_entail_wit_4_28.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  prop_apply (IntArray.full_Zlength seen count (replace_Znth current 1 visited)).
  Intros_p Hvisited.
  prop_apply (IntArray.full_Zlength clockwise count
    (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward)).
  Intros_p Hforward.
  prop_apply (IntArray.full_Zlength counterclockwise count
    (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward)).
  Intros_p Hbackward.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !Zlength_replace_Znth in Hvisited, Hforward, Hbackward.
  assert (Hrowcount : Zlength rows = count) by tauto.
  assert (Hcurrent : 0 <= current < count) by lia.
  assert (Hminus : 0 <= current - Zlength path < count) by lia.
  assert (Hplus : 0 <= current + Zlength path < count) by lia.
  assert (Ht : ReseatingTallies count path visited forward backward best) by assumption.
  assert (Habsent : ~ In current path).
  { apply (proj1 (proj1 (proj2 (proj1 Ht current Hcurrent)))). assumption. }
  assert (Hminus_mod :
    current - Zlength path = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (current - Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hminus. }
  assert (Hplus_mod :
    current + Zlength path = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (current + Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hplus. }
  assert (Hforward_bound : forall j, 0 <= j < count -> 0 <= Znth j forward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  assert (Hbackward_bound : forall j, 0 <= j < count -> 0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward) (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward).
  split_pure_spatial.
  - cancel. cancel.
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    all: try solve [apply Zlength_app_cons].
    all: try solve [specialize (Hforward_bound _ Hminus); lia].
    all: try solve [specialize (Hbackward_bound _ Hplus); lia].
    + eapply cycle_prefix_snoc__step_direct_direct; try eassumption.
      unfold requests_neighbors.
      rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
      first [left; split; [assumption | reflexivity] |
             right; split; [reflexivity | assumption]].
    + eapply tallies_snoc__step_direct_direct; try eassumption; try lia;
      first [left; reflexivity | right; left; reflexivity | right; right; reflexivity].
    + intros j Hj.
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hforward Hminus Hforward_bound j Hj).
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hbackward Hplus Hbackward_bound j Hj).
      repeat split; lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_29 : min_reseating_cost_entail_wit_4_29.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (k := Zlength path) in *.
  set (f := current - k + count) in *.
  set (b := current + k) in *.
  pose proof (IntArray.full_Zlength seen count (replace_Znth current 1 visited)) as Hseenlen.
  prop_apply Hseenlen. Intros_p Hseenlen'.
  pose proof (IntArray.full_Zlength clockwise count
    (replace_Znth f (Znth f forward 0 + 1) forward)) as Hfwlen.
  prop_apply Hfwlen. Intros_p Hfwlen'.
  pose proof (IntArray.full_Zlength counterclockwise count
    (replace_Znth b (Znth b backward 0 + 1) backward)) as Hbwlen.
  prop_apply Hbwlen. Intros_p Hbwlen'.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !length_update__step_add_direct in Hseenlen', Hfwlen', Hbwlen'.
  assert (Hcur : 0 <= current < count) by lia.
  assert (Hf : 0 <= f < count) by (unfold f; lia).
  assert (Hb : 0 <= b < count) by (unfold b; lia).
  assert (Hfm : f = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (f + (-1) * count)
      by (unfold f, k; lia).
    rewrite Z.mod_add by lia. symmetry. now apply Z.mod_small. }
  assert (Hbm : b = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with b by (unfold b, k; lia).
    symmetry. now apply Z.mod_small. }
  assert (Hfresh : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      destruct (proj1 H current Hcur) as [_ [Hvisited _]];
      apply Hvisited; assumption
    end. }
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hcycle : CyclePrefix rows count (path ++ current :: nil) current
    (Znth 1 (Znth current rows nil) 0)).
  { eapply cycle_prefix_snoc__step_add_direct; try eassumption.
    unfold requests_neighbors. left; split; auto. }
  assert (Hbounds : forall j, 0 <= j < count ->
    0 <= Znth j (replace_Znth f (Znth f forward 0 + 1) forward) 0 <= k + 1 /\
    0 <= Znth j (replace_Znth b (Znth b backward 0 + 1) backward) 0 <= k + 1).
  { intros j Hj. split; eapply updated_bounds__step_add_direct; try eassumption;
    intros t Ht; match goal with H : forall q : Z, _ -> _ |- _ =>
      specialize (H t ltac:(lia)); tauto
    end. }
  assert (Hbestnew : (best) =
    Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1))).
  { rewrite ?Znth_replace_Znth_Same by lia.
    repeat match goal with H : context [Znth ?i (replace_Znth ?i _ _) _] |- _ =>
      rewrite Znth_replace_Znth_Same in H by lia
    end. lia. }
  assert (Hnew : ReseatingTallies count (path ++ current :: nil)
    (replace_Znth current 1 visited)
    (replace_Znth f (Znth f forward 0 + 1) forward)
    (replace_Znth b (Znth b backward 0 + 1) backward)
    (best)).
  { eapply tallies_snoc__step_add_direct; eassumption. }
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth f (Znth f forward 0 + 1) forward) (replace_Znth b (Znth b backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: first
      [ solve [rewrite Zlength_app, Zlength_cons, Zlength_nil; unfold k; lia]
      | solve [intros j Hj; specialize (Hbounds j ltac:(lia)); lia]
      | solve [specialize (Hbounds b ltac:(lia)); lia] ].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_30 : min_reseating_cost_entail_wit_4_30.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  set (k := Zlength path) in *.
  set (f := current - k + count) in *.
  set (b := current + k) in *.
  pose proof (IntArray.full_Zlength seen count (replace_Znth current 1 visited)) as Hseenlen.
  prop_apply Hseenlen. Intros_p Hseenlen'.
  pose proof (IntArray.full_Zlength clockwise count
    (replace_Znth f (Znth f forward 0 + 1) forward)) as Hfwlen.
  prop_apply Hfwlen. Intros_p Hfwlen'.
  pose proof (IntArray.full_Zlength counterclockwise count
    (replace_Znth b (Znth b backward 0 + 1) backward)) as Hbwlen.
  prop_apply Hbwlen. Intros_p Hbwlen'.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !length_update__step_add_direct in Hseenlen', Hfwlen', Hbwlen'.
  assert (Hcur : 0 <= current < count) by lia.
  assert (Hf : 0 <= f < count) by (unfold f; lia).
  assert (Hb : 0 <= b < count) by (unfold b; lia).
  assert (Hfm : f = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (f + (-1) * count)
      by (unfold f, k; lia).
    rewrite Z.mod_add by lia. symmetry. now apply Z.mod_small. }
  assert (Hbm : b = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with b by (unfold b, k; lia).
    symmetry. now apply Z.mod_small. }
  assert (Hfresh : ~ In current path).
  { match goal with H : ReseatingTallies _ _ _ _ _ _ |- _ =>
      destruct (proj1 H current Hcur) as [_ [Hvisited _]];
      apply Hvisited; assumption
    end. }
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) nil) in * by lia.
  assert (Hcycle : CyclePrefix rows count (path ++ current :: nil) current
    (Znth 0 (Znth current rows nil) 0)).
  { eapply cycle_prefix_snoc__step_add_direct; try eassumption.
    unfold requests_neighbors. right; split; auto. }
  assert (Hbounds : forall j, 0 <= j < count ->
    0 <= Znth j (replace_Znth f (Znth f forward 0 + 1) forward) 0 <= k + 1 /\
    0 <= Znth j (replace_Znth b (Znth b backward 0 + 1) backward) 0 <= k + 1).
  { intros j Hj. split; eapply updated_bounds__step_add_direct; try eassumption;
    intros t Ht; match goal with H : forall q : Z, _ -> _ |- _ =>
      specialize (H t ltac:(lia)); tauto
    end. }
  assert (Hbestnew : (best) =
    Z.max best (Z.max (Znth f forward 0 + 1) (Znth b backward 0 + 1))).
  { rewrite ?Znth_replace_Znth_Same by lia.
    repeat match goal with H : context [Znth ?i (replace_Znth ?i _ _) _] |- _ =>
      rewrite Znth_replace_Znth_Same in H by lia
    end. lia. }
  assert (Hnew : ReseatingTallies count (path ++ current :: nil)
    (replace_Znth current 1 visited)
    (replace_Znth f (Znth f forward 0 + 1) forward)
    (replace_Znth b (Znth b backward 0 + 1) backward)
    (best)).
  { eapply tallies_snoc__step_add_direct; eassumption. }
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth f (Znth f forward 0 + 1) forward) (replace_Znth b (Znth b backward 0 + 1) backward).
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    all: first
      [ solve [rewrite Zlength_app, Zlength_cons, Zlength_nil; unfold k; lia]
      | solve [intros j Hj; specialize (Hbounds j ltac:(lia)); lia]
      | solve [specialize (Hbounds b ltac:(lia)); lia] ].
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_31 : min_reseating_cost_entail_wit_4_31.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  prop_apply (IntArray.full_Zlength seen count (replace_Znth current 1 visited)).
  Intros_p Hvisited.
  prop_apply (IntArray.full_Zlength clockwise count
    (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward)).
  Intros_p Hforward.
  prop_apply (IntArray.full_Zlength counterclockwise count
    (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward)).
  Intros_p Hbackward.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !Zlength_replace_Znth in Hvisited, Hforward, Hbackward.
  assert (Hrowcount : Zlength rows = count) by tauto.
  assert (Hcurrent : 0 <= current < count) by lia.
  assert (Hminus : 0 <= current - Zlength path < count) by lia.
  assert (Hplus : 0 <= current + Zlength path < count) by lia.
  assert (Ht : ReseatingTallies count path visited forward backward best) by assumption.
  assert (Habsent : ~ In current path).
  { apply (proj1 (proj1 (proj2 (proj1 Ht current Hcurrent)))). assumption. }
  assert (Hminus_mod :
    current - Zlength path = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (current - Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hminus. }
  assert (Hplus_mod :
    current + Zlength path = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (current + Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hplus. }
  assert (Hforward_bound : forall j, 0 <= j < count -> 0 <= Znth j forward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  assert (Hbackward_bound : forall j, 0 <= j < count -> 0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward) (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward).
  split_pure_spatial.
  - cancel. cancel.
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    all: try solve [apply Zlength_app_cons].
    all: try solve [specialize (Hforward_bound _ Hminus); lia].
    all: try solve [specialize (Hbackward_bound _ Hplus); lia].
    + eapply cycle_prefix_snoc__step_direct_direct; try eassumption.
      unfold requests_neighbors.
      rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
      first [left; split; [assumption | reflexivity] |
             right; split; [reflexivity | assumption]].
    + eapply tallies_snoc__step_direct_direct; try eassumption; try lia;
      first [left; reflexivity | right; left; reflexivity | right; right; reflexivity].
    + intros j Hj.
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hforward Hminus Hforward_bound j Hj).
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hbackward Hplus Hbackward_bound j Hj).
      repeat split; lia.
Qed.

Lemma proof_of_min_reseating_cost_entail_wit_4_32 : min_reseating_cost_entail_wit_4_32.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst position.
  prop_apply (IntArray.full_Zlength seen count (replace_Znth current 1 visited)).
  Intros_p Hvisited.
  prop_apply (IntArray.full_Zlength clockwise count
    (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward)).
  Intros_p Hforward.
  prop_apply (IntArray.full_Zlength counterclockwise count
    (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward)).
  Intros_p Hbackward.
  prop_apply (IntArray2.full_Zlength neighbors count 2 rows).
  Intros_p Hrows.
  rewrite !Zlength_replace_Znth in Hvisited, Hforward, Hbackward.
  assert (Hrowcount : Zlength rows = count) by tauto.
  assert (Hcurrent : 0 <= current < count) by lia.
  assert (Hminus : 0 <= current - Zlength path < count) by lia.
  assert (Hplus : 0 <= current + Zlength path < count) by lia.
  assert (Ht : ReseatingTallies count path visited forward backward best) by assumption.
  assert (Habsent : ~ In current path).
  { apply (proj1 (proj1 (proj2 (proj1 Ht current Hcurrent)))). assumption. }
  assert (Hminus_mod :
    current - Zlength path = (current - 1 * Zlength path) mod count).
  { replace (current - 1 * Zlength path) with (current - Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hminus. }
  assert (Hplus_mod :
    current + Zlength path = (current - (-1) * Zlength path) mod count).
  { replace (current - (-1) * Zlength path) with (current + Zlength path) by lia.
    symmetry. apply Z.mod_small. exact Hplus. }
  assert (Hforward_bound : forall j, 0 <= j < count -> 0 <= Znth j forward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  assert (Hbackward_bound : forall j, 0 <= j < count -> 0 <= Znth j backward 0 <= Zlength path).
  { intros j Hj. multimatch goal with H : forall i : Z, _ -> _ |- _ =>
      pose proof (H j Hj); tauto end. }
  repeat rewrite Znth_replace_Znth_Same in * by lia.
  Exists (path ++ current :: nil) (replace_Znth current 1 visited) (replace_Znth (current - Zlength path) (Znth (current - Zlength path) forward 0 + 1) forward) (replace_Znth (current + Zlength path) (Znth (current + Zlength path) backward 0 + 1) backward).
  split_pure_spatial.
  - cancel. cancel.
  - split_pures; dump_pre_spatial; try solve [lia | assumption].
    all: try solve [apply Zlength_app_cons].
    all: try solve [specialize (Hforward_bound _ Hminus); lia].
    all: try solve [specialize (Hbackward_bound _ Hplus); lia].
    + eapply cycle_prefix_snoc__step_direct_direct; try eassumption.
      unfold requests_neighbors.
      rewrite (Znth_indep rows current (@inhabitant (list Z) _) (@nil Z)) in * by lia.
      first [left; split; [assumption | reflexivity] |
             right; split; [reflexivity | assumption]].
    + eapply tallies_snoc__step_direct_direct; try eassumption; try lia;
      first [left; reflexivity | right; left; reflexivity | right; right; reflexivity].
    + intros j Hj.
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hforward Hminus Hforward_bound j Hj).
      pose proof (updated_bound__step_direct_direct _ _ _ _ Hbackward Hplus Hbackward_bound j Hj).
      repeat split; lia.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_1_split_goal_1 : min_reseating_cost_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try subst current.
  match goal with
  | Hp : CyclePrefix ?rows ?n ?path ?previous 0,
    Ht : ReseatingTallies ?n ?path ?seen ?fw ?bw ?best,
    Ha : ?previous = Znth 1 (Znth 0 ?rows ?default) 0 |- _ =>
    apply (full_prefix_optimum__closed_cycle_optimum rows n path previous default seen fw bw best);
      [lia | lia | exact Hp | exact Ha | exact Ht]
  end.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_1 : min_reseating_cost_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_reseating_cost_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_2_split_goal_1 : min_reseating_cost_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  left. split; [reflexivity|].
  intros [s Hvalid].
  match goal with
  | C : CyclePrefix ?rows ?n ?path ?prev ?curr |- _ =>
    destruct (valid_seating_prefix_alignment__infeasible_prefix rows n path prev curr s
      ltac:(lia) ltac:(lia) C Hvalid)
      as [f [Hzero [Hend [Hanchor [Hlast [Hprevious [Hcurrent [Hpath [Hbounds [Hinj Hrows]]]]]]]]]]
  end.
  replace (Zlength path) with count in Hcurrent by lia. congruence.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_2 : min_reseating_cost_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_reseating_cost_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_3_split_goal_1 : min_reseating_cost_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  left. split; [reflexivity|].
  intros [s Hvalid].
  match goal with
  | C : CyclePrefix ?rows ?n ?path ?prev ?curr |- _ =>
    destruct (valid_seating_prefix_alignment__infeasible_prefix rows n path prev curr s
      ltac:(lia) ltac:(lia) C Hvalid)
      as [f [Hzero [Hend [Hanchor [Hlast [Hprevious [Hcurrent [Hpath [Hbounds [Hinj Hrows]]]]]]]]]]
  end.
  assert (HN : f (-1) <> f 1).
  { intro E. assert (-1 = 1) by (apply Hinj; [lia | exact E]). lia. }
  pose proof (Hrows 0) as HR.
  change (requests_neighbors rows (f 0) (f (-1)) (f 1)) in HR.
  rewrite Hzero in HR.
  pose proof (requests_actual_row__infeasible_prefix rows 0 _ _ ltac:(lia) HN HR) as Hindex.
  rewrite (Znth_indep rows 0 (@inhabitant (list Z) _) []) in PreH1 by exact Hindex.
  replace (Zlength path - 1) with (count - 1) in Hprevious by lia.
  congruence.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_3 : min_reseating_cost_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_reseating_cost_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_4_split_goal_1 : min_reseating_cost_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  left. split; [reflexivity|].
  intros [s Hvalid].
  match goal with
  | C : CyclePrefix ?rows ?n ?path ?prev ?curr |- _ =>
    destruct (valid_seating_prefix_alignment__infeasible_prefix rows n path prev curr s
      ltac:(lia) ltac:(lia) C Hvalid)
      as [f [Hzero [Hend [Hanchor [Hlast [Hprevious [Hcurrent [Hpath [Hbounds [Hinj Hrows]]]]]]]]]]
  end.
  pose proof (Hrows (Zlength path)) as HR.
  rewrite <- Hcurrent, <- Hprevious in HR.
  assert (HN : previous <> f (Zlength path + 1)).
  { rewrite Hprevious. intro E.
    apply Hinj in E; lia. }
  pose proof (requests_actual_row__infeasible_prefix rows current _ _ ltac:(lia) HN HR) as Hindex.
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) []) in PreH1, PreH2 by exact Hindex.
  unfold requests_neighbors in HR. intuition congruence.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_4 : min_reseating_cost_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_reseating_cost_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_5_split_goal_1 : min_reseating_cost_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  left. split; [reflexivity|].
  intros [s Hvalid].
  match goal with
  | C : CyclePrefix ?rows ?n ?path ?prev ?curr |- _ =>
    destruct (valid_seating_prefix_alignment__infeasible_prefix rows n path prev curr s
      ltac:(lia) ltac:(lia) C Hvalid)
      as [f [Hzero [Hend [Hanchor [Hlast [Hprevious [Hcurrent [Hpath [Hbounds [Hinj Hrows]]]]]]]]]]
  end.
  pose proof (Hrows (Zlength path)) as HR.
  rewrite <- Hcurrent, <- Hprevious in HR.
  assert (HN : previous <> f (Zlength path + 1)).
  { rewrite Hprevious. intro E.
    apply Hinj in E; lia. }
  pose proof (requests_actual_row__infeasible_prefix rows current _ _ ltac:(lia) HN HR) as Hindex.
  rewrite (Znth_indep rows current (@inhabitant (list Z) _) []) in PreH1 by exact Hindex.
  unfold requests_neighbors in HR. intuition congruence.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_5 : min_reseating_cost_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_reseating_cost_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_6_split_goal_1 : min_reseating_cost_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  left. split; [reflexivity|].
  intros [s Hvalid].
  match goal with
  | C : CyclePrefix ?rows ?n ?path ?prev ?curr |- _ =>
    destruct (valid_seating_prefix_alignment__infeasible_prefix rows n path prev curr s
      ltac:(lia) ltac:(lia) C Hvalid)
      as [f [Hzero [Hend [Hanchor [Hlast [Hprevious [Hcurrent [Hpath [Hbounds [Hinj Hrows]]]]]]]]]]
  end.
  specialize (Hbounds (Zlength path)). lia.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_6 : min_reseating_cost_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_reseating_cost_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_7_split_goal_1 : min_reseating_cost_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  left. split; [reflexivity|].
  intros [s Hvalid].
  match goal with
  | C : CyclePrefix ?rows ?n ?path ?prev ?curr |- _ =>
    destruct (valid_seating_prefix_alignment__infeasible_prefix rows n path prev curr s
      ltac:(lia) ltac:(lia) C Hvalid)
      as [f [Hzero [Hend [Hanchor [Hlast [Hprevious [Hcurrent [Hpath [Hbounds [Hinj Hrows]]]]]]]]]]
  end.
  specialize (Hbounds (Zlength path)). lia.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_7 : min_reseating_cost_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_reseating_cost_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_8_split_goal_1 : min_reseating_cost_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  left. split; [reflexivity|].
  intros [s Hvalid].
  match goal with
  | C : CyclePrefix ?rows ?n ?path ?prev ?curr |- _ =>
    destruct (valid_seating_prefix_alignment__infeasible_prefix rows n path prev curr s
      ltac:(lia) ltac:(lia) C Hvalid)
      as [f [Hzero [Hend [Hanchor [Hlast [Hprevious [Hcurrent [Hpath [Hbounds [Hinj Hrows]]]]]]]]]]
  end.
  apply PreH1. apply (proj2 (proj1 (proj2 (proj1 PreH13 current ltac:(lia))))).
  intro HIn.
  destruct (index_find__infeasible_prefix path current 0 HIn) as [j [Hj HE]].
  rewrite Hpath in HE by exact Hj.
  rewrite Hcurrent in HE.
  apply Hinj in HE; lia.
Qed.

Lemma proof_of_min_reseating_cost_return_wit_8 : min_reseating_cost_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_min_reseating_cost_return_wit_8_split_goal_1.
Qed.
