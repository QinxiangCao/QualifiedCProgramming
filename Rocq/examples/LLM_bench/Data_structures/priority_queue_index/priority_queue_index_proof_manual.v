From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Data_structures.priority_queue_index Require Import priority_queue_index_goal.
From SimpleC.EE.LLM_bench.Data_structures.priority_queue_index Require Import priority_queue_index_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib.
Local Open Scope sac.

Local Ltac finish_entail :=
  split_pure_spatial;
  [ repeat cancel
  | split_pures;
    dump_pre_spatial;
    try lia;
    try int_auto;
    try assumption;
    try reflexivity ].

Lemma proof_of_push_entail_wit_1 : push_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_heap.
  Intros key_base.
  Intros data_base.
  unfold heap_tail.
  destruct (Z_lt_dec n heap_capacity) as [_ | Hnot].
  2:{ lia. }
  unfold heap_spare.
  Exists key_base data_base.
  finish_entail.
Qed.

Lemma proof_of_push_entail_wit_2 : push_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (push_appended_loop_state__push_initialization S_before key_base data_base n data_x key_x PreH3) as Hloop.
  pose proof (push_appended_source__push_initialization S_before key_base data_base n data_x key_x PreH3) as Hsource.
  Exists (key_base ++ key_x :: nil) (data_base ++ data_x :: nil) (key_base ++ key_x :: nil) (data_base ++ data_x :: nil).
  finish_entail.
Qed.

Lemma proof_of_push_entail_wit_3 : push_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof
    (heap_parent_positive_bounds__push_sift_up
      child n ltac:(lia) ltac:(lia))
    as [Hparent_nonnegative [Hparent_lt Hparent_bound]].
  Exists key_written data_written key_current data_current.
  finish_entail;
  unfold heap_parent in
    Hparent_nonnegative, Hparent_lt, Hparent_bound;
  auto.
Qed.

Lemma proof_of_push_entail_wit_4_split_goal_1 : push_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  eapply push_break_establishes_result__push_sift_up; eauto.
Qed.

Lemma proof_of_push_entail_wit_4 : push_entail_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_push_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_push_entail_wit_5 : push_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (push_swap_advances_loop__push_sift_up
    key_written data_written key_current data_current
    n child parent data_x key_x PreH11 PreH4 PreH9 PreH1)
    as (Hkey_child & Hdata_child & Hloop).
  Exists key_written data_written (replace_Znth child (Znth parent key_current 0) (replace_Znth parent (Znth child key_current 0) key_current)) (replace_Znth child (Znth parent data_current 0) (replace_Znth parent (Znth child data_current 0) data_current)).
  finish_entail.
Qed.

Lemma proof_of_push_return_wit_1_split_goal_spatial : push_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hchild : child = 0) by lia; subst child.
  pose proof (push_zero_exit_result__push_finalization S_before key_written data_written key_current data_current n data_x key_x PreH6 PreH7) as Hresult.
  assert (Hrep : heap_representation (multiset_insert S_before (heap_item key_x data_x)) key_current data_current (n+1)).
  { apply push_result_representation__push_finalization; assumption. }
  sep_apply (concrete_arrays_to_store_heap__build_finalization key data
    (multiset_insert S_before (heap_item key_x data_x)) key_current data_current (n+1) ltac:(lia) Hrep).
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_push_return_wit_1 : push_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_push_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_push_return_wit_2_split_goal_spatial : push_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hrep : heap_representation (multiset_insert S_before (heap_item key_x data_x)) key_current data_current (n+1)).
  { apply push_result_representation__push_finalization; assumption. }
  sep_apply (concrete_arrays_to_store_heap__build_finalization key data
    (multiset_insert S_before (heap_item key_x data_x)) key_current data_current (n+1) ltac:(lia) Hrep).
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_push_return_wit_2 : push_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_push_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_build_entail_wit_1 : build_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  destruct (Z.eq_dec n 0) as [Hzero | Hpositive].
  - subst n.
    Left.
    finish_entail.
  - Right.
    assert (Hone : 1 <= n) by lia.
    pose proof
      (build_initial_prefix__build_progress
        key_input data_input n PreH3 PreH4 Hone)
      as [Hprefix Hrepresentation].
    sep_apply
      (IntArray.full_split_to_seg
        key 1 n key_input);
      try lia.
    sep_apply
      (IntArray.full_split_to_seg
        data 1 n data_input);
      try lia.
    Exists
      (list_to_multiset
        (heap_item (Znth 0 key_input 0) (Znth 0 data_input 0) :: nil))
      (sublist 0 1 key_input)
      (sublist 0 1 data_input).
    sep_apply
      (IntArray.seg_to_full
        key 0 1 (sublist 0 1 key_input)).
    sep_apply
      (IntArray.seg_to_full
        data 0 1 (sublist 0 1 data_input)).
    finish_entail.
    all:
      try (replace (key + 0 * sizeof(INT)) with key by lia);
      try (replace (data + 0 * sizeof(INT)) with data by lia);
      try (replace (1 - 0) with 1 by lia);
      cancel.
Qed.

Lemma proof_of_build_entail_wit_2 : build_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hdata_x :
    Znth (i - i) (sublist i n data_input) 0 =
    Znth i data_input 0).
  {
    rewrite Znth_sublist by lia.
    f_equal; lia.
  }
  assert (Hkey_x :
    Znth (i - i) (sublist i n key_input) 0 =
    Znth i key_input 0).
  {
    rewrite Znth_sublist by lia.
    f_equal; lia.
  }
  rewrite Hdata_x, Hkey_x.
  pose proof PreH9 as Hrep_lengths.
  destruct Hrep_lengths as
    [_ [_ [_ [Hkey_prefix_len [Hdata_prefix_len _]]]]].
  Exists S_prefix (key_prefix ++ (Znth i key_input 0 :: nil)) (data_prefix ++ (Znth i data_input 0 :: nil)) (key_prefix ++ (Znth i key_input 0 :: nil)) (data_prefix ++ (Znth i data_input 0 :: nil)).
  sep_apply
    (build_append_next_cell__build_progress
      key i n key_prefix key_input);
    try lia.
  sep_apply
    (build_append_next_cell__build_progress
      data i n data_prefix data_input);
    try lia.
  finish_entail;
    try (eapply push_appended_source__push_initialization; eauto);
    try (eapply push_appended_loop_state__push_initialization; eauto).
Qed.

Lemma proof_of_build_entail_wit_3 : build_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof
    (heap_parent_positive_bounds__push_sift_up
      child i ltac:(lia) ltac:(lia))
    as [Hparent_nonnegative [Hparent_lt Hparent_bound]].
  Exists S_prefix key_written data_written key_current data_current.
  finish_entail;
  unfold heap_parent in
    Hparent_nonnegative, Hparent_lt, Hparent_bound;
  auto.
Qed.

Lemma proof_of_build_entail_wit_4 : build_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists S_prefix key_written data_written key_current data_current.
  finish_entail;
    try (eapply push_break_establishes_result__push_sift_up; eauto).
Qed.

Lemma proof_of_build_entail_wit_5 : build_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof
    (push_swap_advances_loop__push_sift_up
      key_written data_written key_current data_current
      i child parent data_x key_x
      PreH18 PreH8 PreH13 PreH1)
    as (Hkey_child & Hdata_child & Hloop).
  Exists S_prefix key_written data_written (replace_Znth child (Znth parent key_current 0) (replace_Znth parent (Znth child key_current 0) key_current)) (replace_Znth child (Znth parent data_current 0) (replace_Znth parent (Znth child data_current 0) data_current)).
  finish_entail.
Qed.

Lemma proof_of_build_entail_wit_6_1 : build_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hchild : child = 0) by lia; subst child.
  pose proof (push_zero_exit_result__push_finalization S_prefix key_written data_written key_current data_current i data_x key_x PreH13 PreH14) as Hresult.
  pose proof (push_result_representation__push_finalization S_prefix key_current data_current i data_x key_x ltac:(lia) Hresult) as Hrep.
  assert (Hprefix : BuildPrefixState (multiset_insert S_prefix (heap_item key_x data_x)) key_input data_input (i+1)).
  { eapply build_prefix_extend__build_progress; eauto; lia. }
  Exists (multiset_insert S_prefix (heap_item key_x data_x)) key_current data_current.
  finish_entail.
Qed.

Lemma proof_of_build_entail_wit_6_2 : build_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof PreH18 as Hresult.
  pose proof (push_result_representation__push_finalization S_prefix key_current data_current i data_x key_x ltac:(lia) Hresult) as Hrep.
  assert (Hprefix : BuildPrefixState (multiset_insert S_prefix (heap_item key_x data_x)) key_input data_input (i+1)).
  { eapply build_prefix_extend__build_progress; eauto; lia. }
  Exists (multiset_insert S_prefix (heap_item key_x data_x)) key_current data_current.
  finish_entail.
Qed.

Lemma priority_queue_index_undef_pair_to_heap_tail_zero :
  forall key data,
    IntArray.undef_seg key 0 heap_capacity **
    IntArray.undef_seg data 0 heap_capacity |--
    heap_tail key 0 ** heap_tail data 0.
Proof.
  intros key data.
  apply derivable1_sepcon_mono.
  - apply (undef_seg_to_heap_tail key 0 ltac:(unfold heap_capacity; lia)).
  - apply (undef_seg_to_heap_tail data 0 ltac:(unfold heap_capacity; lia)).
Qed.

Lemma proof_of_build_return_wit_1_split_goal_spatial : build_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst n.
  apply Zlength_nil_inv in PreH4.
  apply Zlength_nil_inv in PreH5.
  subst key_input data_input.
  rewrite !derivable1_sepcon_assoc1.
  eapply concrete_arrays_to_store_heap__build_finalization.
  - unfold heap_capacity; lia.
  - unfold heap_representation, heap_relation, heap_ordered,
      multiset_size, list_to_multiset, heap_capacity.
    simpl.
    repeat split; try lia.
    apply Permutation_refl.
Qed.

Lemma proof_of_build_return_wit_1 : build_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_build_return_wit_2_split_goal_spatial : build_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hi : i = n) by lia.
  subst i.
  rewrite !Zsublist_nil by lia.
  rewrite (IntArray.seg_empty key n n).
  rewrite (IntArray.seg_empty data n n).
  assert (Hequiv :
    multiset_equiv S_prefix
      (list_to_multiset (pair_list key_input data_input))).
  {
    eapply build_prefix_complete__build_finalization.
    - exact PreH8.
    - lia.
    - lia.
  }
  pose proof
    (store_heap_equiv_transport__build_finalization
      S_prefix (list_to_multiset (pair_list key_input data_input))
      key_prefix data_prefix n Hequiv PreH9)
    as Hrep_target.
  sep_apply
    (concrete_arrays_to_store_heap__build_finalization
      key data (list_to_multiset (pair_list key_input data_input))
      key_prefix data_prefix n ltac:(lia) Hrep_target).
  LLM_pre_process ltac:(lia || nia || int_auto).
Qed.

Lemma proof_of_build_return_wit_2 : build_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_pop_entail_wit_1 : pop_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_heap.
  Intros before_key.
  Intros before_data.
  pose proof H as Hrep_bounds.
  destruct Hrep_bounds as [Hsize_nonnegative [Hcapacity_bound _]].
  assert (Hbounds : 0 <= n <= heap_capacity) by lia.
  sep_apply_l_atomic
    (heap_tail_to_undef_seg key n Hbounds).
  sep_apply_l_atomic
    (heap_tail_to_undef_seg data n Hbounds).
  pose proof
    (heap_root_is_multiset_minimum__pop_initialization
      S_before before_key before_data n PreH1 H)
    as [Hprefix Hminimum].
  pose proof H as Hrepresentation.
  destruct Hrepresentation as [_ [Hcapacity _]].
  Exists before_key before_data (heap_item
      (Znth 0 before_key 0) (Znth 0 before_data 0)).
  finish_entail.
Qed.

Lemma proof_of_pop_entail_wit_2 : pop_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists before_key before_data popped.
  finish_entail.
  all:
    unfold PrefixMinimum in PreH4;
    destruct PreH4 as (_ & _ & _ & Hroot & _);
    rewrite Hroot;
    reflexivity.
Qed.

Lemma proof_of_pop_entail_wit_3 : pop_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst n.
  Exists popped.
  split_pure_spatial.
  - rewrite !derivable1_sepcon_assoc1.
    apply derivable1_sepcon_mono.
    + apply derivable1_sepcon_mono.
      * apply (singleton_store_heap_after_remove__pop_singleton
          key data S_before before_key before_data popped PreH6 PreH8).
      * apply derivable1_refl.
    + apply derivable1_refl.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_pop_entail_wit_4 : pop_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists before_key before_data popped.
  finish_entail.
  unfold heap_capacity in *.
  lia.
Qed.

Lemma proof_of_pop_entail_wit_5 : pop_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof PreH8 as Hrepresentation.
  destruct Hrepresentation as
    (_ & _ & _ & Hkey_length & Hdata_length &
     _ & Hordered).
  pose proof
    (pop_root_replacement_loop_state__pop_initialization
      before_key before_data n
      PreH3 Hkey_length Hdata_length Hordered)
    as Hloop.
  Exists before_key before_data (replace_Znth 0
      (Znth (n - 1) before_key 0) before_key) (replace_Znth 0
      (Znth (n - 1) before_data 0) before_data) popped.
  finish_entail.
Qed.

Lemma proof_of_pop_entail_wit_6 : pop_entail_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists before_key before_data current_key current_data popped.
  finish_entail.
Qed.

Lemma proof_of_pop_entail_wit_7_1 : pop_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists before_key before_data current_key current_data popped.
  subst smallest left right.
  finish_entail.
  replace (idx * 2 + 1 + 1) with (heap_right_child idx)
    by (unfold heap_right_child; lia).
  apply pop_select_right__pop_child_selection.
  - exact PreH7.
  - unfold heap_right_child. lia.
  - unfold heap_left_child, heap_right_child.
    replace (idx * 2 + 2) with (idx * 2 + 1 + 1) by lia.
    exact PreH1.
Qed.

Lemma proof_of_pop_entail_wit_7_2 : pop_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists before_key before_data current_key current_data popped.
  subst smallest left right.
  finish_entail.
  apply pop_select_left__pop_child_selection.
  - exact PreH6.
  - unfold heap_left_child. lia.
  - left. unfold heap_right_child. lia.
Qed.

Lemma proof_of_pop_entail_wit_7_3 : pop_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists before_key before_data current_key current_data popped.
  subst smallest left right.
  finish_entail.
  apply pop_select_left__pop_child_selection.
  - exact PreH7.
  - unfold heap_left_child. lia.
  - right.
    unfold heap_left_child, heap_right_child.
    replace (idx * 2 + 2) with (idx * 2 + 1 + 1) by lia.
    lia.
Qed.

Lemma proof_of_pop_entail_wit_8 : pop_entail_wit_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists before_key before_data current_key current_data popped.
  assert (Hready :
    PopReadyState before_key before_data
      current_key current_data n popped).
  {
    eapply pop_comparison_ready__pop_ready_exit; eauto.
  }
  pose proof PreH12 as Hselected.
  destruct Hselected as
    (_ & _ & _ & _ & _ & _ & Hselected_choice & _).
  subst left right.
  unfold heap_selected_child in Hselected_choice.
  destruct (Z_lt_dec (heap_right_child idx) (n - 1)).
  - destruct
      (Z.leb
        (Znth (heap_left_child idx) current_key 0)
        (Znth (heap_right_child idx) current_key 0));
      subst smallest;
      unfold heap_left_child, heap_right_child in *;
      finish_entail.
  - subst smallest.
    unfold heap_left_child, heap_right_child in *.
    finish_entail.
Qed.

Lemma proof_of_pop_entail_wit_9 : pop_entail_wit_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof PreH12 as Hselected.
  unfold PopSelectedChild in Hselected.
  destruct Hselected as
    (Hidx_nonnegative & Hidx_bound & Hidx_selected &
     Hselected_nonnegative & Hselected_bound &
     Hselected_parent & Hselected_choice & Hselected_dominates).
  pose proof
    (pop_next_index_arithmetic__pop_swap_transition
      current_key (n - 1) idx smallest
      PreH6 PreH11 Hselected_choice)
    as (Hleft_nonnegative & Hleft_bound &
        Hright_nonnegative & Hright_bound).
  unfold heap_left_child in
    Hleft_nonnegative, Hleft_bound.
  unfold heap_right_child in
    Hright_nonnegative, Hright_bound.
  pose proof
    (pop_swap_advances_loop__pop_swap_transition
      before_key before_data current_key current_data
      n idx smallest PreH16 PreH12 PreH1)
    as (Hkey_read & Hdata_read & Hloop).
  Exists before_key before_data (replace_Znth smallest (Znth idx current_key 0) (replace_Znth idx (Znth smallest current_key 0) current_key)) (replace_Znth smallest (Znth idx current_data 0) (replace_Znth idx (Znth smallest current_data 0) current_data)) popped.
  finish_entail; unfold heap_capacity in *; lia.
Qed.

Lemma proof_of_pop_return_wit_1 : pop_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hready : PopReadyState before_key before_data current_key current_data n popped).
  { eapply pop_leaf_ready__pop_ready_exit; [exact PreH11 | exact PreH13 | unfold heap_left_child; lia]. }
  assert (Hresult : PopResult S_before before_key before_data current_key current_data n popped).
  { eapply pop_ready_write_result__pop_finalization; eauto. }
  sep_apply_l_atomic (pop_result_store_retired_pair__pop_finalization key data S_before before_key before_data current_key current_data n popped ltac:(lia) Hresult).
  Exists popped result_key result_data.
  finish_entail.
Qed.

Lemma proof_of_pop_return_wit_2 : pop_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof PreH20 as Hready.
  assert (Hresult : PopResult S_before before_key before_data current_key current_data n popped).
  { eapply pop_ready_write_result__pop_finalization; eauto. }
  sep_apply_l_atomic (pop_result_store_retired_pair__pop_finalization key data S_before before_key before_data current_key current_data n popped ltac:(lia) Hresult).
  Exists popped result_key result_data.
  finish_entail.
Qed.

Lemma proof_of_pop_return_wit_3 : pop_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists popped result_key result_data.
  subst n.
  finish_entail.
  replace (1 - 1) with 0 by lia.
  repeat cancel.
Qed.
