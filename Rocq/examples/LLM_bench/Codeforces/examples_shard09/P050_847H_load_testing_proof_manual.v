From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P050_847H_load_testing_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P050_847H_load_testing_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib.
Local Open Scope sac.

Lemma left_profile_last_upper_bound__left_profile : forall a p,
  Zlength a <= 100000 ->
  (forall k, 0 <= k < Zlength a -> Znth k a 0 <= 1000000000) ->
  LeftProfilePrefix a p ->
  Znth (Zlength p - 1) p 0 + 1 <= 1000100000.
Proof.
  intros a p Ha_len Ha_bound Hp.
  unfold LeftProfilePrefix in Hp.
  destruct Hp as [[Hp_pos Hp_len] [Hp_dom [Hp_dec Hp_min]]].
  set (q := map
    (fun j => 1000000000 + j)
    (SumLib.ZRange.Zrange 0 (Zlength p))).
  assert (Hq_len : Zlength q = Zlength p).
  {
    unfold q.
    rewrite Zlength_map__final_result, Zlength_Zrange__final_result; lia.
  }
  assert (Hq_nth : forall j, 0 <= j < Zlength p ->
      Znth j q 0 = 1000000000 + j).
  {
    intros j Hj.
    unfold q.
    rewrite (@Znth_map__final_result Z Z
      (fun k => 1000000000 + k)
      (SumLib.ZRange.Zrange 0 (Zlength p)) 0 0 j).
    - rewrite Znth_Zrange__final_result by lia. lia.
    - rewrite Zlength_Zrange__final_result; lia.
  }
  assert (Hq_dom : forall j, 0 <= j < Zlength q ->
      Znth j a 0 <= Znth j q 0).
  {
    intros j Hj.
    rewrite Hq_len in Hj.
    rewrite Hq_nth by exact Hj.
    specialize (Ha_bound j ltac:(lia)).
    lia.
  }
  assert (Hq_dec : forall j, 0 <= j < Zlength q - 1 ->
      Znth j q 0 < Znth (j + 1) q 0).
  {
    intros j Hj.
    rewrite Hq_len in Hj.
    rewrite !Hq_nth by lia.
    lia.
  }
  specialize (Hp_min q Hq_len Hq_dom Hq_dec (Zlength p - 1) ltac:(lia)).
  rewrite Hq_nth in Hp_min by lia.
  lia.
Qed.

Lemma partial_prefix_costs_values_bounded__prefix_costs :
  forall a inc pre,
    Zlength inc = Zlength a -> Zlength a <= 100000 ->
    LeftProfilePrefix a inc -> PartialPrefixCosts a inc pre ->
    (forall k, 0 <= k < Zlength a -> 1 <= Znth k a 0 <= 1000000000) ->
    (forall k, 0 <= k < Zlength inc -> 1 <= Znth k inc 0 <= 1000100000) ->
    forall j, 0 <= j < Zlength pre -> 0 <= Znth j pre 0 <= 100010000000000.
Proof.
  intros a inc pre Hinc Hlen Hleft Hpartial Ha Hib j Hj.
  destruct Hleft as [Hleft_len [Hdom Hrest]].
  destruct Hpartial as [Hfits [Hinc_a Hcost]].
  specialize (Hcost j Hj). unfold SimpleC.EE.LLM_bench.Codeforces.SpecHelpers.sum_range in Hcost.
  rewrite Hcost.
  pose proof (SumLib.ZRange.sum_Z_range_bounds 0 (j+1)
    (fun k => Znth k inc 0 - Znth k a 0) 0 1000100000 ltac:(lia)) as Hbounds.
  assert (Hterms : forall k, 0 <= k < j+1 -> 0 <= Znth k inc 0 - Znth k a 0 <= 1000100000).
  { intros k Hk. pose proof (Hdom k ltac:(lia)).
    pose proof (Ha k ltac:(lia)). pose proof (Hib k ltac:(lia)). lia. }
  specialize (Hbounds Hterms). lia.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (cons (Znth 0 values 0) (@nil Z)).
  split_pure_spatial.
  - sep_apply_l_atomic (Int64Array.seg_single inc 0 (Znth 0 values 0)).
    replace (0 + 1) with 1 by lia.
    cancel.
  - split_pures.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. apply left_profile_singleton__left_profile. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (k = 0) by lia. subst k.
      rewrite Znth0_cons.
      specialize (PreH3 0 ltac:(lia)).
      lia.
Qed.

Lemma proof_of_solver_entail_wit_2_1_split_goal_1 : solver_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z_lt_ge_dec k i).
  - rewrite app_Znth1 by lia. apply PreH11. lia.
  - assert (k = i) by lia. subst k. rewrite app_Znth2 by lia.
    rewrite PreH9, Z.sub_diag, Znth0_cons.
    pose proof (PreH6 i ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_2_1_split_goal_2 : solver_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply left_profile_snoc_input__left_profile.
  - exact PreH10.
  - exact PreH9.
  - lia.
  - replace (i - 1 - 0) with (i - 1) in PreH1 by lia.
    exact PreH1.
Qed.

Lemma proof_of_solver_entail_wit_2_1_split_goal_3 : solver_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app_cons. lia.
Qed.



Lemma proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_2_1_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_1 : solver_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  destruct (Z_lt_ge_dec k i).
  - rewrite app_Znth1 by lia. apply PreH11. lia.
  - assert (k = i) by lia. subst k. rewrite app_Znth2 by lia.
    rewrite PreH9, Z.sub_diag, Znth0_cons.
    assert (Hinput_bound : forall idx, 0 <= idx < Zlength values -> Znth idx values 0 <= 1000000000).
    { intros idx Hidx. apply (proj2 (PreH6 idx ltac:(lia))). }
    pose proof (left_profile_last_upper_bound__left_profile values inc_values
      ltac:(lia) Hinput_bound PreH10) as Hbound.
    pose proof (PreH11 (i-1) ltac:(lia)). rewrite PreH9 in Hbound.
    replace (i-1-0) with (i-1) by lia. lia.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_2 : solver_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i - 1 - 0) with (i - 1) in * by lia.
  eapply left_profile_snoc_successor__left_profile.
  - exact PreH10.
  - exact PreH9.
  - lia.
  - exact PreH1.
Qed.

Lemma proof_of_solver_entail_wit_2_2_split_goal_3 : solver_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app_cons. lia.
Qed.



Lemma proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_2_2_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia. subst i.
  Exists inc_values.
  rewrite H.
  rewrite Int64Array.undef_seg_empty.
  split_pure_spatial.
  - sep_apply (Int64Array.seg_to_full inc 0 n inc_values).
    replace (inc + 0 * sizeof(INT64)) with inc by lia.
    replace (n - 0) with n by lia.
    cancel.
  - split_pures.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial.
      intros k Hk.
      apply PreH10.
      rewrite H. exact Hk.
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists inc_values (Znth (n - 1) values 0 :: nil).
  replace (n - 2 + 1) with (n - 1) by lia.
  split_pure_spatial.
  - sep_apply_l_atomic
      (Int64Array.seg_single dec (n - 1)
        (Znth (n - 1) values 0)).
    replace (n - 1 + 1) with n by lia.
    cancel (Int64Array.full a n values).
    cancel (Int64Array.full inc n inc_values).
    cancel (Int64Array.undef_seg dec 0 (n - 1)).
    cancel (Int64Array.seg dec (n - 1) n
      (Znth (n - 1) values 0 :: nil)).
    cancel (Int64Array.undef_full pre n).
    cancel (Int64Array.undef_full suf n).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite Zlength_cons, Zlength_nil; lia).
    + pose proof
        (right_profile_singleton__right_profile values ltac:(lia)) as Hprof.
      replace (Zlength values - 1) with (n - 1) in Hprof by lia.
      exact Hprof.
    + intros k Hk.
      rewrite Zlength_cons, Zlength_nil in Hk.
      replace k with 0 by lia.
      rewrite Znth0_cons.
      specialize (PreH4 (n - 1) ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace ((i + 1) - (i + 1)) with 0 in PreH1 by lia.
  Exists inc_values (Znth i values 0 :: dec_values).
  replace (i - 1 + 1) with i by lia.
  split_pure_spatial.
  - rewrite (Int64Array.seg_unfold dec i n dec_values
      (Znth i values 0)) by lia.
    cancel (Int64Array.full a n values).
    cancel (Int64Array.full inc n inc_values).
    cancel (Int64Array.undef_seg dec 0 i).
    cancel (((dec + i * sizeof(INT64))) # Int64 |-> Znth i values 0).
    cancel (Int64Array.seg dec (i + 1) n dec_values).
    cancel (Int64Array.undef_full pre n).
    cancel (Int64Array.undef_full suf n).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite Zlength_cons; lia).
    + apply right_profile_cons_input__right_profile; try assumption; lia.
    + intros k Hk.
      rewrite Zlength_cons in Hk.
      destruct (Z.eq_dec k 0) as [-> | Hk0].
      * rewrite Znth0_cons.
        specialize (PreH6 i ltac:(lia)). lia.
      * rewrite Znth_cons by lia.
        apply PreH14. lia.
Qed.

Lemma proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace ((i + 1) - (i + 1)) with 0 in * by lia.
  Exists inc_values (Znth 0 dec_values 0 + 1 :: dec_values).
  replace (i - 1 + 1) with i by lia.
  split_pure_spatial.
  - rewrite (Int64Array.seg_unfold dec i n dec_values
      (Znth 0 dec_values 0 + 1)) by lia.
    cancel (Int64Array.full a n values).
    cancel (Int64Array.full inc n inc_values).
    cancel (Int64Array.undef_seg dec 0 i).
    cancel (((dec + i * sizeof(INT64))) # Int64 |->
      (Znth 0 dec_values 0 + 1)).
    cancel (Int64Array.seg dec (i + 1) n dec_values).
    cancel (Int64Array.undef_full pre n).
    cancel (Int64Array.undef_full suf n).
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite Zlength_cons; lia).
    + apply (right_profile_cons_successor__right_profile
        values dec_values i); try assumption; lia.
    + intros k Hk.
      rewrite Zlength_cons in Hk.
      destruct (Z.eq_dec k 0) as [-> | Hk0].
      * rewrite Znth0_cons.
        split.
        -- specialize (PreH14 0 ltac:(lia)). lia.
        -- apply right_profile_head_upper_bound__right_profile with values.
           ++ lia.
           ++ intros j Hj. specialize (PreH6 j ltac:(lia)). lia.
           ++ exact PreH12.
      * rewrite Znth_cons by lia.
        apply PreH14. lia.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = -1) by lia.
  subst i.
  Exists inc_values dec_values.
  replace (-1 + 1) with 0 by lia.
  rewrite Int64Array.undef_seg_empty.
  split_pure_spatial.
  - sep_apply_l_atomic
      (Int64Array.seg_to_full dec 0 n dec_values).
    replace (dec + 0 * sizeof(INT64)) with dec by lia.
    replace (n - 0) with n by lia.
    cancel (Int64Array.full a n values).
    cancel (Int64Array.full inc n inc_values).
    cancel (Int64Array.full dec n dec_values).
    cancel (Int64Array.undef_full pre n).
    cancel (Int64Array.undef_full suf n).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros k Hk. apply PreH13. rewrite PreH10. lia.
Qed.

Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH6 as Hleft.
  unfold LeftProfilePrefix in Hleft.
  destruct Hleft as [_ [Hleft_dom _]].
  Exists inc_values dec_values ((Znth 0 inc_values 0 - Znth 0 values 0) :: nil).
  split_pure_spatial.
  - sep_apply_l_atomic
      (Int64Array.seg_single pre 0
        (Znth 0 inc_values 0 - Znth 0 values 0)).
    replace (0 + 1) with 1 by lia.
    cancel (Int64Array.full a n values).
    cancel (Int64Array.full inc n inc_values).
    cancel (Int64Array.full dec n dec_values).
    cancel (Int64Array.seg pre 0 1
      ((Znth 0 inc_values 0 - Znth 0 values 0) :: nil)).
    cancel (Int64Array.undef_seg pre 1 n).
    cancel (Int64Array.undef_full suf n).
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption; try lia.
    + rewrite Zlength_cons, Zlength_nil. lia.
    + apply partial_prefix_costs_singleton__prefix_costs; lia.
    + intros k Hk.
      specialize (PreH9 k Hk).
      specialize (PreH10 k Hk).
      lia.
    + intros k Hk.
      assert (k = 0) by lia. subst k.
      rewrite Znth0_cons.
      specialize (PreH9 0 ltac:(lia)).
      specialize (PreH4 0 ltac:(lia)).
      specialize (Hleft_dom 0 ltac:(rewrite PreH5; lia)).
      lia.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_1 : solver_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  replace (i - 1 - 0) with (i - 1) by lia.
  assert (Hnew : PartialPrefixCosts values inc_values
    (pre_values ++ (Znth (i-1) pre_values 0 + (Znth i inc_values 0-Znth i values 0))::nil)).
  { eapply partial_prefix_costs_snoc__prefix_costs; eauto; lia. }
  eapply (partial_prefix_costs_values_bounded__prefix_costs values inc_values _).
  - lia.
  - lia.
  - exact PreH7.
  - exact Hnew.
  - intros idx Hidx. apply PreH5. lia.
  - intros idx Hidx. pose proof (PreH14 idx ltac:(lia)) as [[Hi _] _].
    pose proof (PreH14 idx ltac:(lia)) as [[_ Hu] _]. lia.
  - rewrite Zlength_app_cons. lia.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_2 : solver_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (i - 1 - 0) with (i - 1) by lia.
  eapply partial_prefix_costs_snoc__prefix_costs.
  - exact PreH13.
  - exact PreH12.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_3 : solver_entail_wit_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app_cons, PreH12.
  lia.
Qed.



Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  assert (Hpre_len : Zlength pre_values = n) by lia.
  subst i.
  pose proof
    (partial_prefix_costs_full__prefix_costs
      values inc_values pre_values PreH13 ltac:(lia))
    as Hfull.
  Exists inc_values dec_values pre_values.
  split_pure_spatial.
  - rewrite Hpre_len.
    rewrite (Int64Array.undef_seg_empty pre n).
    sep_apply_l_atomic
      (Int64Array.seg_to_full pre 0 n pre_values).
    replace (pre + 0 * sizeof(INT64)) with pre by lia.
    replace (n - 0) with n by lia.
    cancel (Int64Array.full a n values).
    cancel (Int64Array.full inc n inc_values).
    cancel (Int64Array.full dec n dec_values).
    cancel (Int64Array.full pre n pre_values).
    cancel (Int64Array.undef_full suf n).
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption; try lia.
    intros k Hk.
    specialize (PreH14 k Hk).
    specialize (PreH15 k ltac:(rewrite Hpre_len; exact Hk)).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH8 as Hright.
  unfold RightProfileSuffix in Hright.
  destruct Hright as [Hright_len [Hright_dom Hright_rest]].
  specialize (Hright_dom (n - 1) ltac:(rewrite PreH7; lia)).
  replace (Zlength values - Zlength dec_values + (n - 1))
    with (n - 1) in Hright_dom by lia.
  Exists inc_values dec_values pre_values ((Znth (n - 1) dec_values 0 -
            Znth (n - 1) values 0) :: nil).
  split_pure_spatial.
  - sep_apply_l_atomic
      (Int64Array.seg_single suf (n - 1)
        (Znth (n - 1) dec_values 0 -
         Znth (n - 1) values 0)).
    replace (n - 1 + 1) with n by lia.
    replace (n - 2 + 1) with (n - 1) by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_cons, Zlength_nil. lia.
    + rewrite PreH3.
      apply partial_suffix_costs_singleton__suffix_costs; lia.
    + intros k Hk.
      rewrite Zlength_cons, Zlength_nil in Hk.
      assert (k = 0) by lia. subst k.
      rewrite Znth0_cons.
      specialize (PreH11 (n - 1) ltac:(lia)).
      specialize (PreH4 (n - 1) ltac:(lia)).
      lia.
Qed.

Lemma proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (new_cost :=
    Znth 0 suf_values 0 +
    (Znth i dec_values 0 - Znth i values 0)).
  assert (Hnew_partial :
    PartialSuffixCosts values dec_values (new_cost :: suf_values)).
  {
    unfold new_cost.
    apply partial_suffix_costs_cons__suffix_costs with (i := i).
    - rewrite PreH8. lia.
    - lia.
    - lia.
    - exact PreH15.
  }
  assert (Hdec_bounds : forall k, 0 <= k < Zlength dec_values ->
    1 <= Znth k dec_values 0 <= 1000100000).
  {
    intros k Hk.
    pose proof (PreH16 k ltac:(rewrite <- PreH8; exact Hk)) as Hb.
    lia.
  }
  assert (Hnew_bounds : forall k,
    0 <= k < Zlength (new_cost :: suf_values) ->
    0 <= Znth k (new_cost :: suf_values) 0 <= 100010000000000).
  {
    eapply (partial_suffix_costs_values_bounded__suffix_costs
      values dec_values (new_cost :: suf_values)).
    - lia.
    - lia.
    - exact PreH9.
    - exact Hnew_partial.
    - intros k Hk. apply PreH5. lia.
    - exact Hdec_bounds.
  }
  Exists inc_values dec_values pre_values (new_cost :: suf_values).
  split_pure_spatial.
  - unfold new_cost.
    replace (i + 1 - (i + 1)) with 0 by lia.
    sep_apply_l_atomic (Int64Array.seg_single suf i
      (Znth 0 suf_values 0 +
       (Znth i dec_values 0 - Znth i values 0))).
    replace (i - 1 + 1) with i by lia.
    cancel (Int64Array.full a n values).
    cancel (Int64Array.full inc n inc_values).
    cancel (Int64Array.full dec n dec_values).
    cancel (Int64Array.full pre n pre_values).
    cancel (Int64Array.undef_seg suf 0 i).
    sep_apply
      (Int64Array.seg_merge_to_seg suf i (i + 1) n
        ((Znth 0 suf_values 0 +
          (Znth i dec_values 0 - Znth i values 0)) :: nil)
        suf_values).
    + simpl.
      cancel.
    + lia.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_cons. lia.
Qed.

Lemma proof_of_solver_entail_wit_12 : solver_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = -1) by lia. subst i.
  assert (Hsuf_len : Zlength suf_values = n) by lia.
  assert (Hsuf_full : SuffixCosts values dec_values suf_values).
  {
    apply partial_suffix_costs_full__suffix_costs.
    - lia.
    - exact PreH15.
  }
  Exists inc_values dec_values pre_values suf_values.
  rewrite Int64Array.undef_seg_empty.
  split_pure_spatial.
  - sep_apply (Int64Array.seg_to_full suf 0 n suf_values).
    replace (suf + 0 * sizeof(INT64)) with suf by lia.
    replace (n - 0) with n by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros k Hk.
    specialize (PreH16 k Hk).
    pose proof (PreH17 k ltac:(rewrite Hsuf_len; exact Hk)) as Hsuf_bound.
    tauto.
Qed.

Lemma proof_of_solver_entail_wit_13_split_goal_1 : solver_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold BestPeakPrefix.
  left; lia.
Qed.





Lemma proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_13_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_1 : solver_entail_wit_14_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (peak_cost_bounds__best_peak_update
    values inc_values dec_values pre_values suf_values n i
    PreH6 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
    ltac:(lia)
    ltac:(intros k Hk; pose proof (PreH7 k Hk); pose proof (PreH21 k Hk); tauto))
    as Hcost.
  unfold PeakCostValue in Hcost.
  rewrite Z.max_r in Hcost by lia.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_2 : solver_entail_wit_14_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (peak_cost_bounds__best_peak_update
    values inc_values dec_values pre_values suf_values n i
    PreH6 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
    ltac:(lia)
    ltac:(intros k Hk; pose proof (PreH7 k Hk); pose proof (PreH21 k Hk); tauto))
    as Hcost.
  unfold PeakCostValue in Hcost.
  rewrite Z.max_r in Hcost by lia.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_3 : solver_entail_wit_14_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH18 as [[Hi Hbest] | [Hi [Hilen [peak [Hpeak [Hbest Hleast]]]]]].
  - subst i best.
    replace
      (Znth 0 pre_values 0 + Znth 0 suf_values 0 -
       (Znth 0 inc_values 0 - Znth 0 values 0) -
       (Znth 0 dec_values 0 - Znth 0 values 0) +
       (Znth 0 dec_values 0 - Znth 0 values 0))
      with (PeakCostValue values inc_values dec_values pre_values suf_values 0).
    + apply best_peak_prefix_first__best_peak_update.
      * reflexivity.
      * rewrite <- PreH6; lia.
      * unfold BestPeakPrefix; left; lia.
    + unfold PeakCostValue.
      rewrite Z.max_r by lia.
      lia.
  - pose proof (peak_cost_bounds__best_peak_update
      values inc_values dec_values pre_values suf_values n peak
      PreH6 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
      ltac:(lia)
      ltac:(intros k Hk; pose proof (PreH7 k Hk); pose proof (PreH21 k Hk); tauto))
      as Hcost.
    lia.
Qed.

Lemma proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_1 : solver_entail_wit_14_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (peak_cost_bounds__best_peak_update
    values inc_values dec_values pre_values suf_values n i
    PreH6 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
    ltac:(lia)
    ltac:(intros k Hk; pose proof (PreH7 k Hk); pose proof (PreH21 k Hk); tauto))
    as Hcost.
  unfold PeakCostValue in Hcost.
  rewrite Z.max_l in Hcost by lia.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_2 : solver_entail_wit_14_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (peak_cost_bounds__best_peak_update
    values inc_values dec_values pre_values suf_values n i
    PreH6 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
    ltac:(lia)
    ltac:(intros k Hk; pose proof (PreH7 k Hk); pose proof (PreH21 k Hk); tauto))
    as Hcost.
  unfold PeakCostValue in Hcost.
  rewrite Z.max_l in Hcost by lia.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_3 : solver_entail_wit_14_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH18 as [[Hi Hbest] | [Hi [Hilen [peak [Hpeak [Hbest Hleast]]]]]].
  - subst i best.
    replace
      (Znth 0 pre_values 0 + Znth 0 suf_values 0 -
       (Znth 0 inc_values 0 - Znth 0 values 0) -
       (Znth 0 dec_values 0 - Znth 0 values 0) +
       (Znth 0 inc_values 0 - Znth 0 values 0))
      with (PeakCostValue values inc_values dec_values pre_values suf_values 0).
    + apply best_peak_prefix_first__best_peak_update.
      * reflexivity.
      * rewrite <- PreH6; lia.
      * unfold BestPeakPrefix; left; lia.
    + unfold PeakCostValue.
      rewrite Z.max_l by lia.
      lia.
  - pose proof (peak_cost_bounds__best_peak_update
      values inc_values dec_values pre_values suf_values n peak
      PreH6 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15
      ltac:(lia)
      ltac:(intros k Hk; pose proof (PreH7 k Hk); pose proof (PreH21 k Hk); tauto))
      as Hcost.
    lia.
Qed.

Lemma proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_14_3_split_goal_1 : solver_entail_wit_14_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (peak_cost_bounds__best_peak_update
    values inc_values dec_values pre_values suf_values n i
    PreH7 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
    ltac:(lia)
    ltac:(intros k Hk; pose proof (PreH8 k Hk); pose proof (PreH22 k Hk); tauto))
    as Hcost.
  unfold PeakCostValue in Hcost.
  rewrite Z.max_l in Hcost by lia.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_3_split_goal_2 : solver_entail_wit_14_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply best_peak_prefix_take_current__best_peak_update.
  - exact PreH19.
  - lia.
  - exact PreH1.
  - unfold PeakCostValue.
    rewrite Z.max_l by lia.
    lia.
  - rewrite <- PreH7; lia.
Qed.

Lemma proof_of_solver_entail_wit_14_3 : solver_entail_wit_14_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_3_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_14_4_split_goal_1 : solver_entail_wit_14_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (peak_cost_bounds__best_peak_update
    values inc_values dec_values pre_values suf_values n i
    PreH7 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16
    ltac:(lia)
    ltac:(intros k Hk; pose proof (PreH8 k Hk); pose proof (PreH22 k Hk); tauto))
    as Hcost.
  unfold PeakCostValue in Hcost.
  rewrite Z.max_r in Hcost by lia.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_14_4_split_goal_2 : solver_entail_wit_14_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply best_peak_prefix_take_current__best_peak_update.
  - exact PreH19.
  - lia.
  - exact PreH1.
  - unfold PeakCostValue.
    rewrite Z.max_r by lia.
    lia.
  - rewrite <- PreH7; lia.
Qed.

Lemma proof_of_solver_entail_wit_14_4 : solver_entail_wit_14_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_4_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_14_5_split_goal_1 : solver_entail_wit_14_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply best_peak_prefix_keep_previous__best_peak_update.
  - exact PreH19.
  - lia.
  - unfold PeakCostValue.
    rewrite Z.max_l by lia.
    lia.
  - rewrite <- PreH7; lia.
Qed.

Lemma proof_of_solver_entail_wit_14_5 : solver_entail_wit_14_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_5_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_14_6_split_goal_1 : solver_entail_wit_14_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply best_peak_prefix_keep_previous__best_peak_update.
  - exact PreH19.
  - lia.
  - unfold PeakCostValue.
    rewrite Z.max_r by lia.
    lia.
  - rewrite <- PreH7; lia.
Qed.

Lemma proof_of_solver_entail_wit_14_6 : solver_entail_wit_14_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_6_split_goal_1.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (i = n) by lia.
  subst i.
  apply (best_peak_full_implies_spec__final_result
    values inc_values dec_values pre_values suf_values best).
  - lia.
  - lia.
  - lia.
  - lia.
  - exact PreH7.
  - exact PreH9.
  - exact PreH11.
  - exact PreH13.
  - intros k Hk. apply PreH5. lia.
  - rewrite <- PreH4. exact PreH16.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_spatial : solver_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (Int64Array.full_to_full_shape inc n inc_values).
  sep_apply_l_atomic (Int64Array.full_to_full_shape dec n dec_values).
  sep_apply_l_atomic (Int64Array.full_to_full_shape pre n pre_values).
  sep_apply_l_atomic (Int64Array.full_to_full_shape suf n suf_values).
  cancel.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_1.
Qed.
