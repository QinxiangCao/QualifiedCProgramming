From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.merging_stones Require Import merging_stones_goal.
From SimpleC.EE.LLM_bench.Algorithms.merging_stones Require Import merging_stones_c_program.
#[local] Existing Instance merging_stones_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Algorithms.merging_stones Require Import merging_stones_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.merging_stones.merging_stones_lib.
Local Open Scope sac.

Lemma proof_of_mergingStones_safety_wit_11_split_goal_1 : mergingStones_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  pose proof (stone_mass_bounds stones_l PreH4 PreH5) as Hmass.
  pose proof (StoneMassesBounded_Znth__prefix_math stones_l n i
    (conj Hstones Hmass) ltac:(lia)) as Hvalue.
  pose proof (StonePrefixProgress_value_bounds__prefix_math
    stones_l prefix_l n i i Hstones Hmass PreH3 PreH8 PreH9 ltac:(lia)) as Hprefix.
  split_pures; dump_pre_spatial; try change INT_MAX with 2147483647; try change INT_MIN with (-2147483648);
    replace (i - 0) with i by lia; lia.
Qed.

Lemma proof_of_mergingStones_safety_wit_11_split_goal_2 : mergingStones_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  pose proof (stone_mass_bounds stones_l PreH4 PreH5) as Hmass.
  pose proof (StoneMassesBounded_Znth__prefix_math stones_l n i
    (conj Hstones Hmass) ltac:(lia)) as Hvalue.
  pose proof (StonePrefixProgress_value_bounds__prefix_math
    stones_l prefix_l n i i Hstones Hmass PreH3 PreH8 PreH9 ltac:(lia)) as Hprefix.
  split_pures; dump_pre_spatial; try change INT_MAX with 2147483647; try change INT_MIN with (-2147483648);
    replace (i - 0) with i by lia; lia.
Qed.

Lemma proof_of_mergingStones_safety_wit_11 : mergingStones_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergingStones_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_mergingStones_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_mergingStones_safety_wit_29_split_goal_1 : mergingStones_safety_wit_29_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l).
  Intros_p Hstones.
  pose proof (stone_mass_bounds stones_l PreH4 PreH5) as Hmass.
  pose proof (StonePrefixDone_interval_bounds__prefix_math
    stones_l prefix_l n left (left + len)
    (conj Hstones Hmass) PreH7 ltac:(lia) ltac:(lia)) as Hbounds.
  replace (left + len - 1 + 1) with (left + len) by lia.
  dump_pre_spatial. try change INT_MAX with 2147483647; try change INT_MIN with (-2147483648); lia.
Qed.

Lemma proof_of_mergingStones_safety_wit_29_split_goal_2 : mergingStones_safety_wit_29_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l).
  Intros_p Hstones.
  pose proof (stone_mass_bounds stones_l PreH4 PreH5) as Hmass.
  pose proof (StonePrefixDone_interval_bounds__prefix_math
    stones_l prefix_l n left (left + len)
    (conj Hstones Hmass) PreH7 ltac:(lia) ltac:(lia)) as Hbounds.
  replace (left + len - 1 + 1) with (left + len) by lia.
  dump_pre_spatial. try change INT_MAX with 2147483647; try change INT_MIN with (-2147483648); lia.
Qed.

Lemma proof_of_mergingStones_safety_wit_29 : mergingStones_safety_wit_29.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergingStones_safety_wit_29_split_goal_1.
  - Goal_apply proof_of_mergingStones_safety_wit_29_split_goal_2.
Qed.

Lemma proof_of_mergingStones_safety_wit_39_split_goal_1 : mergingStones_safety_wit_39_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  prop_apply (IntArray2.missing_i_Zlength (&("dp")) (split + 1) 0 n n dp_l).
  Intros_p Htable. replace (n - 0) with n in Htable by lia.
  pose proof (stone_mass_bounds stones_l PreH3 PreH4) as Hmass.
  pose proof (StoneSplitProgress_child_bounds__interval_min_core
    stones_l dp_l n len left split right best inhabitant
    (conj Hstones Hmass) PreH2 Htable PreH9 PreH19 PreH11
    ltac:(lia) ltac:(lia)) as [[Hlo1 Hhi1] [Hlo2 Hhi2]].
  dump_pre_spatial; try change INT_MAX with 2147483647; try change INT_MIN with (-2147483648); lia.
Qed.

Lemma proof_of_mergingStones_safety_wit_39_split_goal_2 : mergingStones_safety_wit_39_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  prop_apply (IntArray2.missing_i_Zlength (&("dp")) (split + 1) 0 n n dp_l).
  Intros_p Htable. replace (n - 0) with n in Htable by lia.
  pose proof (stone_mass_bounds stones_l PreH3 PreH4) as Hmass.
  pose proof (StoneSplitProgress_child_bounds__interval_min_core
    stones_l dp_l n len left split right best inhabitant
    (conj Hstones Hmass) PreH2 Htable PreH9 PreH19 PreH11
    ltac:(lia) ltac:(lia)) as [[Hlo1 Hhi1] [Hlo2 Hhi2]].
  dump_pre_spatial; try change INT_MAX with 2147483647; try change INT_MIN with (-2147483648); lia.
Qed.

Lemma proof_of_mergingStones_safety_wit_39 : mergingStones_safety_wit_39.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergingStones_safety_wit_39_split_goal_1.
  - Goal_apply proof_of_mergingStones_safety_wit_39_split_goal_2.
Qed.

Lemma proof_of_mergingStones_safety_wit_40_split_goal_1 : mergingStones_safety_wit_40_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  prop_apply (IntArray2.missing_i_Zlength (&("dp")) (split + 1) 0 n n dp_l).
  Intros_p Htable. replace (n - 0) with n in Htable by lia.
  pose proof (stone_mass_bounds stones_l PreH3 PreH4) as Hmass.
  pose proof (StoneSplitProgress_child_bounds__interval_min_core
    stones_l dp_l n len left split right best inhabitant
    (conj Hstones Hmass) PreH2 Htable PreH9 PreH19 PreH11
    ltac:(lia) ltac:(lia)) as [[Hlo1 Hhi1] [Hlo2 Hhi2]].
  dump_pre_spatial; try change INT_MAX with 2147483647; try change INT_MIN with (-2147483648); lia.
Qed.

Lemma proof_of_mergingStones_safety_wit_40_split_goal_2 : mergingStones_safety_wit_40_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  prop_apply (IntArray2.missing_i_Zlength (&("dp")) (split + 1) 0 n n dp_l).
  Intros_p Htable. replace (n - 0) with n in Htable by lia.
  pose proof (stone_mass_bounds stones_l PreH3 PreH4) as Hmass.
  pose proof (StoneSplitProgress_child_bounds__interval_min_core
    stones_l dp_l n len left split right best inhabitant
    (conj Hstones Hmass) PreH2 Htable PreH9 PreH19 PreH11
    ltac:(lia) ltac:(lia)) as [[Hlo1 Hhi1] [Hlo2 Hhi2]].
  dump_pre_spatial; try change INT_MAX with 2147483647; try change INT_MIN with (-2147483648); lia.
Qed.

Lemma proof_of_mergingStones_safety_wit_40 : mergingStones_safety_wit_40.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergingStones_safety_wit_40_split_goal_1.
  - Goal_apply proof_of_mergingStones_safety_wit_40_split_goal_2.
Qed.

Lemma proof_of_mergingStones_entail_wit_3 : mergingStones_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia).
  assert (k = n*n) by lia. subst k.
  prop_apply_p (IntArray.seg_Zlength (&("dp")) 0 (n*n) dp_flat).
  Intros_p Hflatlen.
  destruct (stone_flat_rows__storage_layout (Z.to_nat n) n dp_flat
    ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia))
    as [rows [Hlen [Hrows Hconcat]]].
  rewrite Z2Nat.id in Hlen by lia.
  sep_apply_l_atomic (IntArray.seg_to_full (&("dp")) 0 (n*n) dp_flat).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
  pose proof (IntArray2.full_unflatten (&("dp")) n n rows Hlen Hrows ltac:(lia)) as Hconvert.
  rewrite Hconcat in Hconvert.
  sep_apply_l_atomic Hconvert.
  Exists (0 :: nil) rows.
  sep_apply (IntArray.undef_seg_split_to_undef_seg (&("prefix")) 1 (n+1) 9 ltac:(lia)).
  split_pure_spatial.
  - change (0 + 1) with 1.
    sep_apply_l_atomic (IntArray.seg_single (&("prefix")) 0 0).
    change (0 + 1) with 1.
    repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + apply Forall_map.
      eapply Forall_impl with (P := fun row : list Z => Zlength row = n).
      * intros row Hrow. simpl. lia.
      * exact Hrows.
    + intros j Hj. assert (j = 0) by lia. subst j. reflexivity.
Qed.

Lemma proof_of_mergingStones_entail_wit_4_split_goal_1 : mergingStones_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_mergingStones_entail_wit_4 : mergingStones_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  prop_apply (IntArray.seg_Zlength (&("prefix")) 0 (i + 1 + 1)
    (prefix_l ++ [Znth (i - 0) prefix_l 0 + Znth i stones_l 0])). Intros_p Hprefix.
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hprefix.
  replace (i - 0) with i in * by lia.
  Exists (prefix_l ++ [Znth i prefix_l 0 + Znth i stones_l 0]) dp_init.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply StonePrefixProgress_extend__prefix_math; eauto; lia.
Qed.

Lemma proof_of_mergingStones_entail_wit_5_split_goal_1 : mergingStones_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold StoneZeroRows. constructor.
Qed.

Lemma proof_of_mergingStones_entail_wit_5_split_goal_2 : mergingStones_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  assert (i = n) by lia. subst i. exact PreH9.
Qed.

Lemma proof_of_mergingStones_entail_wit_5 : mergingStones_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergingStones_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_mergingStones_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_mergingStones_entail_wit_6_split_goal_1 : mergingStones_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  split; [exact PreH10 | constructor].
Qed.

Lemma proof_of_mergingStones_entail_wit_6 : mergingStones_entail_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mergingStones_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_mergingStones_entail_wit_7 : mergingStones_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray2.missing_i_Zlength (&("dp")) row 0 n n dp_l).
  Intros_p Htable. replace (n - 0) with n in Htable by lia.
  rewrite (Znth_indep dp_l row inhabitant [] ltac:(lia)) in *.
  Exists prefix_l (replace_Znth row (replace_Znth col 0 (Znth row dp_l [])) dp_l).
  split_pure_spatial.
  - replace ((&("dp")) + (row * n + col) * sizeof(INT)) with
      ((&("dp")) + row * n * sizeof(INT) + col * sizeof(INT)) by lia.
    sep_apply (IntArray.missing_i_merge_to_full
      ((&("dp")) + row * n * sizeof(INT)) col n 0 (Znth row dp_l nil)); try lia.
    change (IntArray.full ((&("dp")) + row * n * sizeof(INT)) n
      (replace_Znth col 0 (Znth row dp_l nil))) with
      (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) n row) n
        (replace_Znth col 0 (Znth row dp_l nil))).
    sep_apply (IntArray2.missing_i_merge_to_full (&("dp")) row n n dp_l
      (replace_Znth col 0 (Znth row dp_l nil))); try lia.
    repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + eapply stone_table_store_shape; eauto; lia.
    + eapply StoneZeroProgress_store__zero_table; eauto; lia.
Qed.

Lemma proof_of_mergingStones_entail_wit_8_split_goal_1 : mergingStones_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  assert (col = n) by lia. subst col.
  eapply stone_zero_next_row_general__zero_rows; eauto; lia.
Qed.

Lemma proof_of_mergingStones_entail_wit_8 : mergingStones_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mergingStones_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_mergingStones_entail_wit_9_split_goal_1 : mergingStones_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_mergingStones_entail_wit_9 : mergingStones_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  prop_apply (IntArray2.full_Zlength (&("dp")) n n dp_l).
  Intros_p Htable.
  assert (row = n) by lia. subst row.
  Exists prefix_l dp_l.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply StoneLenDone_two_of_zero__zero_table; eauto.
Qed.

Lemma proof_of_mergingStones_entail_wit_10_split_goal_1 : mergingStones_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply StoneLenDone_to_initial_left_progress__table_progress. exact PreH10.
Qed.

Lemma proof_of_mergingStones_entail_wit_10 : mergingStones_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergingStones_entail_wit_10_split_goal_1.
Qed.

Lemma proof_of_mergingStones_entail_wit_11_split_goal_1 : mergingStones_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply StoneSplitProgress_initial__prefix_math. exact PreH12.
Qed.

Lemma proof_of_mergingStones_entail_wit_11_split_goal_2 : mergingStones_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (stone_prefix_interval_facts__interval_progress
    stones_l prefix_l dp_l n len left
    ltac:(lia) PreH4 PreH5 PreH7 PreH8 PreH10 PreH1 PreH12) as Hfacts.
  replace (left + len - 1 + 1) with (left + len) by lia.
  cbn zeta in Hfacts. lia.
Qed.

Lemma proof_of_mergingStones_entail_wit_11_split_goal_3 : mergingStones_entail_wit_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (stone_prefix_interval_facts__interval_progress
    stones_l prefix_l dp_l n len left
    ltac:(lia) PreH4 PreH5 PreH7 PreH8 PreH10 PreH1 PreH12) as Hfacts.
  replace (left + len - 1 + 1) with (left + len) by lia.
  cbn zeta in Hfacts. lia.
Qed.

Lemma proof_of_mergingStones_entail_wit_11_split_goal_4 : mergingStones_entail_wit_11_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (stone_prefix_interval_facts__interval_progress
    stones_l prefix_l dp_l n len left
    ltac:(lia) PreH4 PreH5 PreH7 PreH8 PreH10 PreH1 PreH12) as Hfacts.
  replace (left + len - 1 + 1) with (left + len) by lia.
  cbn zeta in Hfacts. lia.
Qed.

Lemma proof_of_mergingStones_entail_wit_11 : mergingStones_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergingStones_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_mergingStones_entail_wit_11_split_goal_2.
  - Goal_apply proof_of_mergingStones_entail_wit_11_split_goal_3.
  - Goal_apply proof_of_mergingStones_entail_wit_11_split_goal_4.
Qed.

Lemma proof_of_mergingStones_entail_wit_12 : mergingStones_entail_wit_12.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray2.missing_i_Zlength (&("dp")) left 0 n n dp_l).
  Intros_p Htable. replace (n - 0) with n in Htable by lia.
  rewrite (Znth_indep dp_l left inhabitant [] ltac:(lia)) in *.
  Exists prefix_l dp_l.
  rewrite (Znth_indep dp_l left inhabitant [] ltac:(lia)) in *.
  split_pure_spatial.
  - replace ((&("dp")) + (left * n + split) * sizeof(INT)) with
      ((&("dp")) + left * n * sizeof(INT) + split * sizeof(INT)) by lia.
    sep_apply (IntArray.missing_i_merge_to_full
      ((&("dp")) + left * n * sizeof(INT)) split n
      (Znth split (Znth left dp_l nil) 0) (Znth left dp_l nil)); try lia.
    rewrite replace_Znth_Znth by
      (rewrite (stone_row_length dp_l n left nil Htable ltac:(assumption) ltac:(lia)); lia).
    change (IntArray.full ((&("dp")) + left * n * sizeof(INT)) n
      (Znth left dp_l nil)) with
      (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) n left) n
        (Znth left dp_l nil)).
    sep_apply (IntArray2.missing_i_merge_to_full (&("dp")) left n n dp_l
      (Znth left dp_l nil)); try lia.
    rewrite replace_Znth_Znth by lia. repeat cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_mergingStones_entail_wit_13_1 : mergingStones_entail_wit_13_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  prop_apply (IntArray2.missing_i_Zlength (&("dp")) (split + 1) 0 n n dp_l).
  Intros_p Htable. replace (n - 0) with n in Htable by lia.
  rewrite (Znth_indep dp_l left inhabitant [] ltac:(lia)) in *.
  rewrite (Znth_indep dp_l (split + 1) inhabitant [] ltac:(lia)) in *.
  pose proof (stone_mass_bounds stones_l PreH4 PreH5) as Hmass.
  pose proof (StoneSplitProgress_candidate_facts__interval_min_core
    stones_l dp_l n len left split right best interval_sum []
    (conj Hstones Hmass) PreH3 Htable PreH10 PreH20 PreH12
    ltac:(lia) ltac:(lia) PreH15) as Hcandidate.
  cbn in Hcandidate. rewrite <- PreH22 in Hcandidate.
  destruct Hcandidate as [Hbounds Hcandidate].
  assert (Hnext : StoneSplitProgress stones_l dp_l n len left (split + 1)
    (left_value + Znth right (Znth (split + 1) dp_l []) 0 + interval_sum)).
  { eapply StoneSplitProgress_replace_best__split_loop_step; eauto; lia. }
  Exists prefix_l dp_l.
  split_pure_spatial.
  - replace ((&("dp")) + ((split + 1) * n + right) * sizeof(INT)) with
      ((&("dp")) + (split + 1) * n * sizeof(INT) + right * sizeof(INT)) by lia.
    sep_apply (IntArray.missing_i_merge_to_full
      ((&("dp")) + (split + 1) * n * sizeof(INT)) right n
      (Znth right (Znth (split + 1) dp_l nil) 0) (Znth (split + 1) dp_l nil)); try lia.
    rewrite replace_Znth_Znth by
      (rewrite (stone_row_length dp_l n (split + 1) nil Htable ltac:(assumption) ltac:(lia)); lia).
    change (IntArray.full ((&("dp")) + (split + 1) * n * sizeof(INT)) n
      (Znth (split + 1) dp_l nil)) with
      (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) n (split + 1)) n
        (Znth (split + 1) dp_l nil)).
    sep_apply (IntArray2.missing_i_merge_to_full (&("dp")) (split + 1) n n dp_l
      (Znth (split + 1) dp_l nil)); try lia.
    rewrite replace_Znth_Znth by lia. repeat cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_mergingStones_entail_wit_13_2 : mergingStones_entail_wit_13_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  prop_apply (IntArray2.missing_i_Zlength (&("dp")) (split + 1) 0 n n dp_l).
  Intros_p Htable. replace (n - 0) with n in Htable by lia.
  rewrite (Znth_indep dp_l left inhabitant [] ltac:(lia)) in *.
  rewrite (Znth_indep dp_l (split + 1) inhabitant [] ltac:(lia)) in *.
  pose proof (stone_mass_bounds stones_l PreH4 PreH5) as Hmass.
  pose proof (StoneSplitProgress_candidate_facts__interval_min_core
    stones_l dp_l n len left split right best interval_sum []
    (conj Hstones Hmass) PreH3 Htable PreH10 PreH20 PreH12
    ltac:(lia) ltac:(lia) PreH15) as Hcandidate.
  cbn in Hcandidate. rewrite <- PreH22 in Hcandidate.
  destruct Hcandidate as [Hbounds Hcandidate].
  assert (Hnext : StoneSplitProgress stones_l dp_l n len left (split + 1)
    best).
  { eapply StoneSplitProgress_keep_best__split_loop_step
      with (right := right)
        (candidate := left_value + Znth right (Znth (split + 1) dp_l []) 0 + interval_sum);
      eauto; lia. }
  Exists prefix_l dp_l.
  split_pure_spatial.
  - replace ((&("dp")) + ((split + 1) * n + right) * sizeof(INT)) with
      ((&("dp")) + (split + 1) * n * sizeof(INT) + right * sizeof(INT)) by lia.
    sep_apply (IntArray.missing_i_merge_to_full
      ((&("dp")) + (split + 1) * n * sizeof(INT)) right n
      (Znth right (Znth (split + 1) dp_l nil) 0) (Znth (split + 1) dp_l nil)); try lia.
    rewrite replace_Znth_Znth by
      (rewrite (stone_row_length dp_l n (split + 1) nil Htable ltac:(assumption) ltac:(lia)); lia).
    change (IntArray.full ((&("dp")) + (split + 1) * n * sizeof(INT)) n
      (Znth (split + 1) dp_l nil)) with
      (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) n (split + 1)) n
        (Znth (split + 1) dp_l nil)).
    sep_apply (IntArray2.missing_i_merge_to_full (&("dp")) (split + 1) n n dp_l
      (Znth (split + 1) dp_l nil)); try lia.
    rewrite replace_Znth_Znth by lia. repeat cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_mergingStones_entail_wit_14 : mergingStones_entail_wit_14.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  prop_apply (IntArray2.missing_i_Zlength (&("dp")) left 0 n n dp_l).
  Intros_p Htable. replace (n - 0) with n in Htable by lia.
  rewrite (Znth_indep dp_l left inhabitant [] ltac:(lia)) in *.
  assert (Heq : split = right) by lia. subst split.
  pose proof (StoneSplitProgress_complete__interval_min_core
    stones_l dp_l n len left right best Hstones PreH10 PreH12
    ltac:(lia) ltac:(lia) PreH20) as Hminimum.
  pose proof (proj1 PreH20) as Hprogress.
  Exists prefix_l (replace_Znth left (replace_Znth right best (Znth left dp_l [])) dp_l).
  split_pure_spatial.
  - replace ((&("dp")) + (left * n + right) * sizeof(INT)) with
      ((&("dp")) + left * n * sizeof(INT) + right * sizeof(INT)) by lia.
    sep_apply (IntArray.missing_i_merge_to_full
      ((&("dp")) + left * n * sizeof(INT)) right n best
      (Znth left dp_l nil)); try lia.
    change (IntArray.full ((&("dp")) + left * n * sizeof(INT)) n
      (replace_Znth right best (Znth left dp_l nil))) with
      (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) n left) n
        (replace_Znth right best (Znth left dp_l nil))).
    sep_apply (IntArray2.missing_i_merge_to_full (&("dp")) left n n dp_l
      (replace_Znth right best (Znth left dp_l nil))); try lia.
    repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + eapply stone_table_store_shape; eauto; lia.
    + eapply StoneUpdatedCell_to_next_left_progress__table_progress; eauto; lia.
Qed.

Lemma proof_of_mergingStones_entail_wit_15_split_goal_1 : mergingStones_entail_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  eapply StoneLeftProgress_to_next_len_done__table_progress; eauto.
Qed.

Lemma proof_of_mergingStones_entail_wit_15 : mergingStones_entail_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mergingStones_entail_wit_15_split_goal_1.
Qed.

Lemma proof_of_mergingStones_entail_wit_16_split_goal_1 : mergingStones_entail_wit_16_split_goal_1.
Proof. Abort.

Lemma proof_of_mergingStones_entail_wit_16_split_goal_spatial : mergingStones_entail_wit_16_split_goal_spatial.
Proof. Abort.

Lemma proof_of_mergingStones_entail_wit_16 : mergingStones_entail_wit_16.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray.full_Zlength stones n stones_l). Intros_p Hstones.
  prop_apply (IntArray2.missing_i_Zlength (&("dp")) 0 0 n n dp_l).
  Intros_p Htable. rewrite Z.sub_0_r in Htable.
  rewrite (Znth_indep dp_l 0 inhabitant nil ltac:(lia)) in *.
  assert (Hresult : StoneMinimumCost stones_l (Znth (n-1) (Znth 0 dp_l nil) 0)).
  { unfold StoneMinimumCost. rewrite Hstones. apply (PreH10 n 0 (n-1)); lia. }
  replace ((&("dp")) + (0*n+(n-1))*sizeof(INT)) with
    ((&("dp")) + 0*n*sizeof(INT) + (n-1)*sizeof(INT)) by lia.
  sep_apply (IntArray.missing_i_merge_to_full
    ((&("dp")) + 0*n*sizeof(INT)) (n-1) n
    (Znth (n-1) (Znth 0 dp_l nil) 0) (Znth 0 dp_l nil)); try lia.
  rewrite replace_Znth_Znth by
    (rewrite (stone_row_length dp_l n 0 nil Htable PreH6 ltac:(lia)); lia).
  change (IntArray.full ((&("dp")) + 0*n*sizeof(INT)) n (Znth 0 dp_l nil)) with
    (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp")) n 0) n (Znth 0 dp_l nil)).
  sep_apply (IntArray2.missing_i_merge_to_full (&("dp")) 0 n n dp_l (Znth 0 dp_l nil)); try lia.
  rewrite replace_Znth_Znth by lia.
  sep_apply (IntArray.full_to_undef_full (&("prefix")) (n+1) prefix_l).
  sep_apply (IntArray.undef_full_to_undef_seg (&("prefix")) (n+1)).
  sep_apply (IntArray.undef_seg_merge_to_undef_full (&("prefix")) 0 (n+1) 9 ltac:(lia)).
  replace ((&("prefix")) + 0*sizeof(INT)) with (&("prefix")) by lia.
  replace (9-0) with 9 by lia.
  sep_apply (store_int_undef_store_int (&("width")) n).
  split_pure_spatial.
  - cancel (IntArray.full stones n stones_l).
    cancel (IntArray.undef_full (&("prefix")) 9).
    cancel ((&("width")) # Int |->_).
    pose proof (IntArray.undef_seg_merge_to_undef_full (&("dp")) 0 (n*n) 64 ltac:(nia)) as Hmerge.
    replace ((&("dp")) + 0*sizeof(INT)) with (&("dp")) in Hmerge by lia.
    replace (64-0) with 64 in Hmerge by lia.
    sep_apply_r_atomic Hmerge.
    cancel (IntArray.undef_seg (&("dp")) (n*n) 64).
    sep_apply_l_atomic (IntArray2.full_flatten (&("dp")) n n dp_l ltac:(lia)).
    change IntArray2.ElemArray.full with IntArray.full.
    sep_apply_l_atomic (IntArray.full_to_undef_full (&("dp")) (n*n) (concat dp_l)).
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp")) (n*n)).
    cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

