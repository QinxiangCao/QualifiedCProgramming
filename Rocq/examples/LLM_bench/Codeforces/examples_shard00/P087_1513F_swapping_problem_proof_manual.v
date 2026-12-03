From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P087_1513F_swapping_problem_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P087_1513F_swapping_problem_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.
Local Open Scope sac.

Lemma proof_of_overlap_safety_wit_23_split_goal_1 : overlap_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i inhabitant ltac:(assumption) ltac:(lia)) as Hbounds.
  pose proof (prefix_right_maxima_value_bounds__priority_overlap_safety_bounds
    sorted prefix nb (lo - 1) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia)) as Hprefix_bounds.
  lia.
Qed.

Lemma proof_of_overlap_safety_wit_23_split_goal_2 : overlap_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i inhabitant ltac:(assumption) ltac:(lia)) as Hbounds.
  pose proof (prefix_right_maxima_value_bounds__priority_overlap_safety_bounds
    sorted prefix nb (lo - 1) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia)) as Hprefix_bounds.
  lia.
Qed.

Lemma proof_of_overlap_safety_wit_23 : overlap_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_overlap_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_overlap_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_overlap_safety_wit_24_split_goal_1 : overlap_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i inhabitant ltac:(assumption) ltac:(lia)) as Hbounds.
  lia.
Qed.

Lemma proof_of_overlap_safety_wit_24_split_goal_2 : overlap_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i inhabitant ltac:(assumption) ltac:(lia)) as Hbounds.
  lia.
Qed.

Lemma proof_of_overlap_safety_wit_24 : overlap_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_overlap_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_overlap_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_overlap_entail_wit_1 : overlap_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists sorted (@nil Z).
  unfold PrefixRightMaxima.
  simpl Zlength.
  split_pure_spatial.
  - rewrite (IntArray.full_empty retval 0).
    replace (retval + (0 * sizeof(INT))) with retval by lia.
    replace (nb - 0) with nb by lia.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. lia.
  - split_pures.
    all: dump_pre_spatial.
    all: (try lia; try assumption).
    + reflexivity.
    + split; [reflexivity | intros; lia].
Qed.

Lemma proof_of_overlap_entail_wit_2 : overlap_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (SegArray.full a na left).
    unfold SegArray.full, store_array.
    sep_apply_l_atomic
      (store_array_rec_split_to_rec__overlap_prefix_construction
         (Z * Z) store_segment b 0 i nb sorted ltac:(lia)).
    replace (i - 0) with i by lia.
    replace (nb - 0) with nb by lia.
    sep_apply_l_atomic
      (store_array_rec_split_to_rec__overlap_prefix_construction
         (Z * Z) store_segment b i (i + 1) nb
         (sublist i nb sorted) ltac:(lia)).
    replace (i + 1 - i) with 1 by lia.
    rewrite !Zsublist_Zsublist by lia.
    replace (0 + i) with i by lia.
    replace (1 + i) with (i + 1) by lia.
    replace (nb - i + i) with nb by lia.
    rewrite (sublist_single inhabitant i sorted) by lia.
    cbn [store_array_rec store_segment].
    sep_apply_l_atomic
      (segarray_rec_shift__overlap_prefix_construction
         b (i + 1) (i + 1) nb
         (sublist (i + 1) nb sorted)).
    replace (i + 1 - (i + 1)) with 0 by lia.
    replace (nb - (i + 1)) with ((nb - i) - 1) by lia.
    Intros_p Hseg_end.
    Intros_p Hseg_nil.
    sep_apply_l_atomic
      (IntArray.undef_full_split_to_undef_full
         (pref + i * sizeof(INT)) 1 (nb - i) ltac:(lia)).
    replace (pref + i * sizeof(INT) + 1 * sizeof(INT)) with
      (pref + (i + 1) * sizeof(INT)) by ring.
    rewrite (IntArray.undef_full_unfold
      (pref + i * sizeof(INT)) 0 (@nil Z)) by lia.
    rewrite (IntArray.undef_seg_empty (pref + i * sizeof(INT)) 1).
    unfold store_segment.
    replace (pref + i * sizeof(INT) + 0 * sizeof(INT)) with
      (pref + i * sizeof(INT)) by ring.
    asrt_simpl.
    cancel (IntArray.full pref i prefix).
    cancel (IntArray.undef_full
      (pref + (i + 1) * sizeof(INT)) (nb - i - 1)).
    cancel ((pref + i * sizeof(INT)) # Int |->_).
    cancel (store_array_rec store_segment b 0 i
      (sublist 0 i sorted)).
    cancel (store_array_rec store_segment
      (b + (i + 1) * sizeof_alias_type "anonymous struct 1")
      0 (nb - i - 1) (sublist (i + 1) nb sorted)).
    reflexivity.
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_overlap_entail_wit_3_1 : overlap_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnth : Znth i sorted inhabitant = Znth i sorted (0, 0)).
  { apply Znth_indep. lia. }
  Exists sorted (prefix ++ [Znth (i - 1) prefix 0]).
  split_pure_spatial.
  - sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         b nb sorted i inhabitant ltac:(lia) ltac:(lia)).
    sep_apply_l_atomic
      (int_full_snoc_cell_merge__overlap_prefix_construction
         pref i prefix (Znth (i - 1) prefix 0) ltac:(lia)).
    replace (nb - (i + 1)) with (nb - i - 1) by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    rewrite Hnth in *.
    rewrite <- (Z.max_l
      (Znth (i - 1) prefix 0) (snd (Znth i sorted (0, 0)))) by lia.
    apply prefix_right_maxima_snoc__overlap_prefix_construction; [lia | assumption].
Qed.

Lemma proof_of_overlap_entail_wit_3_2 : overlap_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnth : Znth i sorted inhabitant = Znth i sorted (0, 0)).
  { apply Znth_indep. lia. }
  Exists sorted (prefix ++ [snd (Znth i sorted inhabitant)]).
  split_pure_spatial.
  - sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         b nb sorted i inhabitant ltac:(lia) ltac:(lia)).
    sep_apply_l_atomic
      (int_full_snoc_cell_merge__overlap_prefix_construction
         pref i prefix (snd (Znth i sorted inhabitant)) ltac:(lia)).
    replace (nb - (i + 1)) with (nb - i - 1) by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    assert (Hprefix_nil : prefix = nil).
    { destruct prefix as [|value values].
      - reflexivity.
      - rewrite Zlength_cons in PreH10.
        pose proof (Zlength_nonneg values). lia. }
    rewrite Hprefix_nil, Hnth, PreH1. simpl.
    apply prefix_right_maxima_singleton__overlap_prefix_construction. lia.
Qed.

Lemma proof_of_overlap_entail_wit_3_3 : overlap_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnth : Znth i sorted inhabitant = Znth i sorted (0, 0)).
  { apply Znth_indep. lia. }
  Exists sorted (prefix ++ [snd (Znth i sorted inhabitant)]).
  split_pure_spatial.
  - sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         b nb sorted i inhabitant ltac:(lia) ltac:(lia)).
    sep_apply_l_atomic
      (int_full_snoc_cell_merge__overlap_prefix_construction
         pref i prefix (snd (Znth i sorted inhabitant)) ltac:(lia)).
    replace (nb - (i + 1)) with (nb - i - 1) by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    rewrite Hnth in *.
    rewrite <- (Z.max_r
      (Znth (i - 1) prefix 0) (snd (Znth i sorted (0, 0)))) by lia.
    apply prefix_right_maxima_snoc__overlap_prefix_construction; [lia | assumption].
Qed.

Lemma proof_of_overlap_entail_wit_4 : overlap_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = nb) by lia.
  Exists sorted prefix.
  rewrite Hi in *.
  replace (nb - nb) with 0 by lia.
  rewrite IntArray.undef_full_empty.
  split_pure_spatial.
  - cancel (SegArray.full a na left).
    cancel (SegArray.full b nb sorted).
    cancel (IntArray.full pref nb prefix).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia; try assumption.
    apply directed_overlap_maximum_prefix_zero__overlap_prefix_construction.
Qed.

Lemma proof_of_overlap_entail_wit_5_split_goal_1 : overlap_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH12.
  apply upper_bound_bracket_initial__overlap_binary_search.
Qed.

Lemma proof_of_overlap_entail_wit_5 : overlap_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_overlap_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_overlap_entail_wit_6 : overlap_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmid_bounds : lo <= (lo + hi) ÷ 2 < hi).
  {
    rewrite zdiv_equiv by lia.
    pose proof (Z.div_mod (lo + hi) 2 ltac:(lia)) as Hdiv.
    pose proof (Z.mod_pos_bound (lo + hi) 2 ltac:(lia)) as Hmod.
    lia.
  }
  assert (Hmid_array : 0 <= (lo + hi) ÷ 2 < nb) by lia.
  Exists sorted prefix.
  split_pure_spatial.
  - sep_apply_l_atomic
      (seg_array_full_split_at__overlap_binary_search
         a na left i inhabitant (eq_sym PreH2) ltac:(lia)).
    sep_apply_l_atomic
      (seg_array_full_split_at__overlap_binary_search
         b nb sorted ((lo + hi) ÷ 2) inhabitant
         PreH15 Hmid_array).
    unfold store_segment.
    cancel ((&(((a + (i * sizeof ("anonymous struct 1"))))
                  # "anonymous struct 1" ->ₛ "l")) # Int
              |-> fst (Znth i left inhabitant)).
    cancel ((&(((a + (i * sizeof ("anonymous struct 1"))))
                  # "anonymous struct 1" ->ₛ "r")) # Int
              |-> snd (Znth i left inhabitant)).
    cancel ((&(((b + (((lo + hi) ÷ 2) * sizeof ("anonymous struct 1"))))
                  # "anonymous struct 1" ->ₛ "l")) # Int
              |-> fst (Znth ((lo + hi) ÷ 2) sorted inhabitant)).
    cancel ((&(((b + (((lo + hi) ÷ 2) * sizeof ("anonymous struct 1"))))
                  # "anonymous struct 1" ->ₛ "r")) # Int
              |-> snd (Znth ((lo + hi) ÷ 2) sorted inhabitant)).
    cancel (SegArray.full a i (sublist 0 i left)).
    cancel (SegArray.full
      (a + (i + 1) * sizeof ("anonymous struct 1"))
      (na - i - 1) (sublist (i + 1) na left)).
    cancel (SegArray.full b ((lo + hi) ÷ 2)
      (sublist 0 ((lo + hi) ÷ 2) sorted)).
    cancel (SegArray.full
      (b + (((lo + hi) ÷ 2) + 1) * sizeof ("anonymous struct 1"))
      (nb - ((lo + hi) ÷ 2) - 1)
      (sublist (((lo + hi) ÷ 2) + 1) nb sorted)).
    cancel (IntArray.full pref nb prefix).
  - split_pures; dump_pre_spatial; try assumption; try lia; int_auto.
Qed.

Lemma proof_of_overlap_entail_wit_7_1 : overlap_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmd_default :
    Znth md sorted inhabitant = Znth md sorted (0, 0)).
  {
    apply Znth_indep.
    rewrite PreH16.
    lia.
  }
  assert (Hmd_key :
    fst (Znth md sorted (0, 0)) <=
    fst (Znth i left inhabitant)).
  { rewrite <- Hmd_default. lia. }
  assert (Hbracket :
    UpperBoundBracket sorted (fst (Znth i left inhabitant))
      (md + 1) hi).
  {
    eapply upper_bound_bracket_advance_lo__overlap_binary_search.
    - exact PreH21.
    - exact PreH24.
    - exact PreH10.
    - exact PreH11.
    - exact PreH12.
    - rewrite PreH16. exact PreH13.
    - exact Hmd_key.
  }
  Exists sorted prefix.
  split_pure_spatial.
  - sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         a na left i inhabitant (eq_sym PreH2) ltac:(lia)).
    sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         b nb sorted md inhabitant PreH16 ltac:(lia)).
    cancel (SegArray.full a na left).
    cancel (SegArray.full b nb sorted).
    cancel (IntArray.full pref nb prefix).
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_overlap_entail_wit_7_2 : overlap_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmd_default :
    Znth md sorted inhabitant = Znth md sorted (0, 0)).
  {
    apply Znth_indep.
    rewrite PreH16.
    lia.
  }
  assert (Hkey_md :
    fst (Znth i left inhabitant) <
    fst (Znth md sorted (0, 0))).
  { rewrite <- Hmd_default. lia. }
  assert (Hbracket :
    UpperBoundBracket sorted (fst (Znth i left inhabitant))
      lo md).
  {
    eapply upper_bound_bracket_lower_hi__overlap_binary_search.
    - exact PreH21.
    - exact PreH24.
    - exact PreH10.
    - exact PreH11.
    - exact PreH12.
    - rewrite PreH16. exact PreH13.
    - exact Hkey_md.
  }
  Exists sorted prefix.
  split_pure_spatial.
  - sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         a na left i inhabitant (eq_sym PreH2) ltac:(lia)).
    sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         b nb sorted md inhabitant PreH16 ltac:(lia)).
    cancel (SegArray.full a na left).
    cancel (SegArray.full b nb sorted).
    cancel (IntArray.full pref nb prefix).
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_overlap_entail_wit_8 : overlap_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists sorted prefix.
  split_pure_spatial.
  - sep_apply_l_atomic
      (seg_array_full_split_at__overlap_binary_search
         a na left i inhabitant (eq_sym PreH2) ltac:(lia)).
    unfold store_segment.
    cancel ((&(((a + (i * sizeof ("anonymous struct 1"))))
                  # "anonymous struct 1" ->ₛ "l")) # Int
              |-> fst (Znth i left inhabitant)).
    cancel ((&(((a + (i * sizeof ("anonymous struct 1"))))
                  # "anonymous struct 1" ->ₛ "r")) # Int
              |-> snd (Znth i left inhabitant)).
    cancel (SegArray.full a i (sublist 0 i left)).
    cancel (SegArray.full
      (a + (i + 1) * sizeof ("anonymous struct 1"))
      (na - i - 1) (sublist (i + 1) na left)).
    cancel (SegArray.full b nb sorted).
    cancel (IntArray.full pref nb prefix).
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_overlap_entail_wit_9_1 : overlap_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hindex : 0 <= i < Zlength left) by lia.
  assert (Hdefault : Znth i left inhabitant = Znth i left (0, 0)).
  { apply Znth_indep. exact Hindex. }
  rewrite Hdefault in *.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i (0, 0) ltac:(assumption) Hindex) as Hbounds.
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (IntArray.full pref nb prefix).
    cancel (SegArray.full b nb sorted).
    sep_apply_r_atomic (seg_array_full_merge_at_flat__overlap_binary_search
      a na left i (0, 0) ltac:(lia) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply directed_overlap_step_prefix_grow__overlap_directed_scan_step
      with (sorted := sorted) (prefix := prefix) (limit := nb)
           (lo := lo) (hi := hi) (best := best); eauto; lia.
Qed.

Lemma proof_of_overlap_entail_wit_9_2 : overlap_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hindex : 0 <= i < Zlength left) by lia.
  assert (Hdefault : Znth i left inhabitant = Znth i left (0, 0)).
  { apply Znth_indep. exact Hindex. }
  rewrite Hdefault in *.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i (0, 0) ltac:(assumption) Hindex) as Hbounds.
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (IntArray.full pref nb prefix).
    cancel (SegArray.full b nb sorted).
    sep_apply_r_atomic (seg_array_full_merge_at_flat__overlap_binary_search
      a na left i (0, 0) ltac:(lia) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply directed_overlap_step_left_grow__overlap_directed_scan_step
      with (sorted := sorted) (prefix := prefix) (limit := nb)
           (lo := lo) (hi := hi) (best := best); eauto; lia.
Qed.

Lemma proof_of_overlap_entail_wit_9_3 : overlap_entail_wit_9_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hindex : 0 <= i < Zlength left) by lia.
  assert (Hdefault : Znth i left inhabitant = Znth i left (0, 0)).
  { apply Znth_indep. exact Hindex. }
  rewrite Hdefault in *.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i (0, 0) ltac:(assumption) Hindex) as Hbounds.
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (IntArray.full pref nb prefix).
    cancel (SegArray.full b nb sorted).
    sep_apply_r_atomic (seg_array_full_merge_at_flat__overlap_binary_search
      a na left i (0, 0) ltac:(lia) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply directed_overlap_step_prefix_keep__overlap_directed_scan_step
      with (sorted := sorted) (prefix := prefix) (limit := nb)
           (lo := lo) (hi := hi); eauto; lia.
Qed.

Lemma proof_of_overlap_entail_wit_9_4 : overlap_entail_wit_9_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hindex : 0 <= i < Zlength left) by lia.
  assert (Hdefault : Znth i left inhabitant = Znth i left (0, 0)).
  { apply Znth_indep. exact Hindex. }
  rewrite Hdefault in *.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i (0, 0) ltac:(assumption) Hindex) as Hbounds.
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (IntArray.full pref nb prefix).
    cancel (SegArray.full b nb sorted).
    sep_apply_r_atomic (seg_array_full_merge_at_flat__overlap_binary_search
      a na left i (0, 0) ltac:(lia) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply directed_overlap_step_left_keep__overlap_directed_scan_step
      with (sorted := sorted) (prefix := prefix) (limit := nb)
           (lo := lo) (hi := hi); eauto; lia.
Qed.

Lemma proof_of_overlap_entail_wit_9_5 : overlap_entail_wit_9_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hindex : 0 <= i < Zlength left) by lia.
  assert (Hdefault : Znth i left inhabitant = Znth i left (0, 0)).
  { apply Znth_indep. exact Hindex. }
  rewrite Hdefault in *.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i (0, 0) ltac:(assumption) Hindex) as Hbounds.
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (IntArray.full pref nb prefix).
    cancel (SegArray.full b nb sorted).
    sep_apply_r_atomic (seg_array_full_merge_at_flat__overlap_binary_search
      a na left i (0, 0) ltac:(lia) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply directed_overlap_step_empty_keep__overlap_directed_scan_step
      with (sorted := sorted) (lo := lo) (hi := hi); eauto; lia.
Qed.

Lemma proof_of_overlap_return_wit_1_split_goal_1 : overlap_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DirectedOverlapMaximum.
  replace (Zlength left) with i by lia.
  assumption.
Qed.

Lemma proof_of_overlap_return_wit_1 : overlap_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_overlap_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_overlap_return_wit_2_split_goal_1 : overlap_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply directed_overlap_maximum_empty_left__overlap_returns_and_contract.
  lia.
Qed.

Lemma proof_of_overlap_return_wit_2_split_goal_2 : overlap_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_overlap_return_wit_2 : overlap_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_overlap_return_wit_2_split_goal_1.
  - Goal_apply proof_of_overlap_return_wit_2_split_goal_2.
Qed.

Lemma proof_of_overlap_return_wit_3_split_goal_1 : overlap_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply directed_overlap_maximum_empty_right__overlap_returns_and_contract.
  lia.
Qed.

Lemma proof_of_overlap_return_wit_3_split_goal_2 : overlap_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_overlap_return_wit_3 : overlap_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_overlap_return_wit_3_split_goal_1.
  - Goal_apply proof_of_overlap_return_wit_3_split_goal_2.
Qed.

Lemma proof_of_overlap_partial_solve_wit_1_pure_split_goal_1 : overlap_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold SegmentAllocationSize.
  ring.
Qed.

Lemma proof_of_overlap_partial_solve_wit_1_pure : overlap_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_overlap_partial_solve_wit_1_pure_split_goal_1 left right a na b nb PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (@nil (Z * Z)) (@nil (Z * Z)).
  pose proof
    (solver_scan_state_zero__solver_initialization_and_frame values b_data)
    as Hzero.
  destruct Hzero as [Hscan [Hbound1 Hbound2]].
  unfold SegArray.full, store_array.
  simpl.
  split_pure_spatial.
  - replace (retval + 0) with retval by lia.
    replace (retval_2 + 0) with retval_2 by lia.
    replace (n - 0) with n by lia.
    cancel (SegArray.undef_full retval_2 n).
    cancel (SegArray.undef_full retval n).
    cancel (IntArray.full a n values).
    cancel (IntArray.full b n b_data).
  - split_pures; dump_pre_spatial; simpl in *; try lia; eauto.
    + intros k Hk. apply PreH6. lia.
    + intros k Hk. apply PreH7. lia.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists increasing decreasing.
  unfold SegArray.undef_full, store_undef_array in *.
  replace (Z.to_nat (n - nx))
    with (S (Z.to_nat ((n - nx) - 1))) by lia.
  simpl store_undef_array_rec.
  split_pure_spatial.
  - sep_apply
      (undef_segment_rec_shift__solver_initialization_and_frame
        (Z.to_nat (n - nx - 1))
        (x + nx * sizeof_front_end_type (FET_alias "anonymous struct 1"))
        1 1 (n - nx)).
    replace
      (x + nx * sizeof_front_end_type (FET_alias "anonymous struct 1") +
       1 * sizeof_front_end_type (FET_alias "anonymous struct 1"))
      with
      (x + (nx + 1) * sizeof_front_end_type (FET_alias "anonymous struct 1"))
      by lia.
    unfold undef_segment.
    cancel (IntArray.full b n b_data).
    cancel (IntArray.full a n values).
    cancel (SegArray.full x nx increasing).
    cancel (SegArray.full y ny decreasing).
    replace (1 - 1) with 0 by lia.
    change (sizeof ("anonymous struct 1"))
      with (sizeof_alias_type "anonymous struct 1") in *.
    replace
      (x + nx * sizeof_alias_type "anonymous struct 1" +
       0 * sizeof_alias_type "anonymous struct 1")
      with (x + nx * sizeof_alias_type "anonymous struct 1") by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; eauto.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists increasing decreasing.
  unfold SegArray.undef_full, store_undef_array in *.
  replace (Z.to_nat (n - ny))
    with (S (Z.to_nat ((n - ny) - 1))) by lia.
  simpl store_undef_array_rec.
  split_pure_spatial.
  - sep_apply
      (undef_segment_rec_shift__solver_initialization_and_frame
        (Z.to_nat (n - ny - 1))
        (y + ny * sizeof_front_end_type (FET_alias "anonymous struct 1"))
        1 1 (n - ny)).
    replace
      (y + ny * sizeof_front_end_type (FET_alias "anonymous struct 1") +
       1 * sizeof_front_end_type (FET_alias "anonymous struct 1"))
      with
      (y + (ny + 1) * sizeof_front_end_type (FET_alias "anonymous struct 1"))
      by lia.
    unfold undef_segment.
    cancel (IntArray.full b n b_data).
    cancel (IntArray.full a n values).
    cancel (SegArray.full x nx increasing).
    cancel (SegArray.full y ny decreasing).
    replace (1 - 1) with 0 by lia.
    change (sizeof ("anonymous struct 1"))
      with (sizeof_alias_type "anonymous struct 1") in *.
    replace
      (y + ny * sizeof_alias_type "anonymous struct 1" +
       0 * sizeof_alias_type "anonymous struct 1")
      with (y + ny * sizeof_alias_type "anonymous struct 1") by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; eauto.
Qed.

Lemma proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH5 i ltac:(lia)) as Ha.
  pose proof (PreH6 i ltac:(lia)) as Hb.
  Exists (increasing ++ [(Znth i values 0, Znth i b_data 0)])%list decreasing.
  split_pure_spatial.
  - replace (n - (nx + 1)) with (n - nx - 1) by lia.
    sep_apply (segarray_full_snoc_lr__solver_scan_transitions_and_exit x nx increasing (Znth i values 0) (Znth i b_data 0) ltac:(lia)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + replace (base - d) with (base + (Znth i b_data 0 - Znth i values 0)) by lia.
      apply solver_scan_state_step_lt__solver_scan_transitions_and_exit; assumption || lia.
    + apply segments_bounded_snoc__solver_scan_transitions_and_exit; assumption || lia.
Qed.

Lemma proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH5 i ltac:(lia)) as Ha.
  pose proof (PreH6 i ltac:(lia)) as Hb.
  Exists increasing (decreasing ++ [(Znth i b_data 0, Znth i values 0)])%list.
  split_pure_spatial.
  - replace (n - (ny + 1)) with (n - ny - 1) by lia.
    sep_apply (segarray_full_snoc_lr__solver_scan_transitions_and_exit y ny decreasing (Znth i b_data 0) (Znth i values 0) ltac:(lia)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + replace (base + d) with (base + (Znth i values 0 - Znth i b_data 0)) by lia.
      apply solver_scan_state_step_gt__solver_scan_transitions_and_exit; assumption || lia.
    + apply segments_bounded_snoc__solver_scan_transitions_and_exit; assumption || lia.
Qed.

Lemma proof_of_solver_entail_wit_4_3_split_goal_1 : solver_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply solver_scan_state_step_eq__solver_scan_transitions_and_exit; assumption || lia.
Qed.

Lemma proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_4_3_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  dump_pre_spatial.
  try rewrite <- Hinc; try rewrite <- Hdec; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_2 : solver_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  dump_pre_spatial.
  try rewrite <- Hinc; try rewrite <- Hdec; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_3 : solver_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  dump_pre_spatial.
  try rewrite <- Hinc; try rewrite <- Hdec; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_4 : solver_entail_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  dump_pre_spatial.
  try rewrite <- Hinc; try rewrite <- Hdec; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_5 : solver_entail_wit_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  dump_pre_spatial.
  try rewrite <- Hinc; try rewrite <- Hdec; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_spatial : solver_entail_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  rewrite Hinc, Hdec.
  cancel.
Qed.















Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_6_1_split_goal_1 : solver_entail_wit_6_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n.
  eapply spec_from_swapping_overlap_maximum__solver_final_maximum_and_spec;
    [eassumption | eassumption |].
  eapply swapping_overlap_maximum_from_directed__solver_final_maximum_and_spec with (reverse := retval_2).
  - eassumption.
  - eapply directed_overlap_maximum_permutation_left__solver_final_maximum_and_spec.
    + apply Permutation_sym. eassumption.
    + eassumption.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_6_1_split_goal_2 : solver_entail_wit_6_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n.
  eapply swapping_overlap_maximum_from_directed__solver_final_maximum_and_spec with (reverse := retval_2).
  - eassumption.
  - eapply directed_overlap_maximum_permutation_left__solver_final_maximum_and_spec.
    + apply Permutation_sym. eassumption.
    + eassumption.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_6_2_split_goal_1 : solver_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n.
  eapply spec_from_swapping_overlap_maximum__solver_final_maximum_and_spec;
    [eassumption | eassumption |].
  eapply swapping_overlap_maximum_from_directed_reverse__solver_final_maximum_and_spec with (forward := retval).
  - eassumption.
  - eapply directed_overlap_maximum_permutation_left__solver_final_maximum_and_spec.
    + apply Permutation_sym. eassumption.
    + eassumption.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_6_2_split_goal_2 : solver_entail_wit_6_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n.
  eapply swapping_overlap_maximum_from_directed_reverse__solver_final_maximum_and_spec with (forward := retval).
  - eassumption.
  - eapply directed_overlap_maximum_permutation_left__solver_final_maximum_and_spec.
    + apply Permutation_sym. eassumption.
    + eassumption.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_2_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_1_pure_split_goal_1 : solver_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_partial_solve_wit_1_pure_split_goal_1 values b_data n a b retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_1 : solver_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_partial_solve_wit_2_pure_split_goal_1 values b_data n a b PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_partial_solve_wit_11_pure_split_goal_1 : solver_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; pose proof (Zlength_nonneg decreasing_after); lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_11_pure_split_goal_2 : solver_partial_solve_wit_11_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_le_gt_dec ny n) as [Hbound | Hbound].
  - dump_pre_spatial. lia.
  - unfold SegArray.undef_full, store_undef_array.
    assert (Hzero : Z.to_nat (n - ny) = 0%nat) by lia.
    rewrite Hzero. cbn [store_undef_array_rec].
    Intros_p Hempty. dump_pre_spatial. lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_11_pure : solver_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_11_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_11_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_12_pure_split_goal_1 : solver_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; pose proof (Zlength_nonneg increasing_after); lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_12_pure_split_goal_2 : solver_partial_solve_wit_12_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_le_gt_dec nx n) as [Hbound | Hbound].
  - dump_pre_spatial. lia.
  - unfold SegArray.undef_full, store_undef_array.
    assert (Hzero : Z.to_nat (n - nx) = 0%nat) by lia.
    rewrite Hzero. cbn [store_undef_array_rec].
    Intros_p Hempty. dump_pre_spatial. lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_12_pure : solver_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_12_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_12_pure_split_goal_2.
Qed.

