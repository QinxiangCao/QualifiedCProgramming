From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Data_structures.priority_queue Require Import priority_queue_goal.
From SimpleC.EE.LLM_bench.Data_structures.priority_queue Require Import priority_queue_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue.priority_queue_lib.
Local Open Scope sac.

Lemma proof_of_push_entail_wit_1 : push_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_heap.
  Intros base.
  match goal with H : heap_representation _ _ _ |- _ => rename H into Hrep end.
  pose proof (proj1 (heap_representation_compat S_before base n PreH1 ltac:(lia)) Hrep) as Hstrong.
  Exists (base ++ [x]) (base ++ [x]).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.full_to_seg heap n base).
    sep_apply_l_atomic (IntArray.seg_single heap n x).
    sep_apply_l_atomic (IntArray.seg_merge_to_seg heap 0 n (n+1) base [x] ltac:(lia)).
    sep_apply_l_atomic (IntArray.seg_to_full heap 0 (n+1) (base ++ [x])).
    replace (heap + 0 * sizeof(INT)) with heap by lia.
    replace (n + 1 - 0) with (n+1) by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia.
    + apply push_appended_source__push_initialization; exact Hstrong.
    + apply PushLoopState_forget.
      apply push_appended_loop_state__push_initialization with S_before; exact Hstrong.
Qed.

Lemma proof_of_push_entail_wit_2 : push_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (heap_parent_positive_bounds__push_sift_up child n ltac:(lia) PreH5) as Hbounds.
  unfold heap_parent in Hbounds.
  Exists written current.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_push_entail_wit_3 : push_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 (PushLoopState_compat written current n child x PreH2 ltac:(lia)) PreH11) as Hstrong.
  pose proof (push_swap_advances_loop__push_sift_up written current n child parent x Hstrong PreH4 PreH9 PreH1) as [_ Hnext].
  Exists written (replace_Znth child (Znth parent current 0) (replace_Znth parent (Znth child current 0) current)).
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; auto; try lia.
  apply PushLoopState_forget; exact Hnext.
Qed.

Lemma proof_of_push_return_wit_1_split_goal_spatial : push_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hloop : HeapProofFacts.PushLoopState written current n child x).
  { apply (proj1 (PushLoopState_compat written current n child x ltac:(lia) ltac:(lia))); auto; lia. }
  assert (Hchild : child = 0) by lia.
  rewrite Hchild in Hloop.
  pose proof (push_zero_exit_result__push_finalization
    S_before written current n x ltac:(assumption) Hloop) as Hresult.
  pose proof (push_result_representation__push_finalization
    S_before current n x ltac:(assumption) Hresult) as Hrep.
  apply heap_representation_forget in Hrep.
  unfold store_heap.
  Exists current.
  split_pure_spatial.
  - cancel (IntArray.full heap (n + 1) current).
  - split_pures; dump_pre_spatial; exact Hrep.
Qed.

Lemma proof_of_push_return_wit_1 : push_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_push_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_push_return_wit_2_split_goal_spatial : push_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hloop : HeapProofFacts.PushLoopState written current n child x).
  { apply (proj1 (PushLoopState_compat written current n child x ltac:(lia) ltac:(lia))); auto; lia. }
  pose proof (push_break_establishes_result__push_sift_up
    S_before written current n child parent x
    ltac:(assumption) Hloop ltac:(assumption) ltac:(assumption)) as Hresult.
  pose proof (push_result_representation__push_finalization
    S_before current n x ltac:(assumption) Hresult) as Hrep.
  apply heap_representation_forget in Hrep.
  unfold store_heap.
  Exists current.
  split_pure_spatial.
  - cancel (IntArray.full heap (n + 1) current).
  - split_pures; dump_pre_spatial; exact Hrep.
Qed.

Lemma proof_of_push_return_wit_2 : push_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_push_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_build_entail_wit_1 : build_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec n 0) as [Hz | Hnz].
  - Left. split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; lia.
  - Right.
    pose proof (build_initial_prefix__build_progress input n PreH3 ltac:(lia)) as [Hprefix Hrep].
    pose proof (proj2 (BuildPrefixState_compat (list_to_multiset [Znth 0 input 0]) input 1 ltac:(lia) ltac:(lia)) Hprefix) as Hpublic.
    pose proof (heap_representation_forget _ _ _ Hrep) as Hrep_public.
    Exists (list_to_multiset [Znth 0 input 0]).
    unfold store_heap.
    Exists (sublist 0 1 input).
    sep_apply_l_atomic (IntArray.full_split_to_seg heap 1 n input ltac:(lia)).
    sep_apply_l_atomic (IntArray.seg_to_full heap 0 1 (sublist 0 1 input)).
    replace (heap + 0 * sizeof(INT)) with heap by lia.
    replace (1 - 0) with 1 by lia.
    split_pure_spatial.
    + cancel.
    + split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_build_entail_wit_2 : build_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists S_prefix.
  sep_apply_l_atomic (build_split_next_cell__build_progress heap i n input ltac:(lia) ltac:(lia)).
  unfold heap_spare.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    rewrite Znth_sublist by lia.
    f_equal; lia.
Qed.

Lemma proof_of_build_entail_wit_3 : build_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (multiset_insert S_prefix x).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    apply (proj2 (BuildPrefixState_compat (multiset_insert S_prefix x) input (i + 1) ltac:(lia) ltac:(lia))).
    eapply build_prefix_extend__build_progress; try eassumption; try lia.
    apply (proj1 (BuildPrefixState_compat S_prefix input i ltac:(lia) ltac:(lia))).
    exact PreH7.
Qed.

Lemma proof_of_build_return_wit_1_split_goal_spatial : build_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n.
  unfold store_heap.
  Exists input.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold heap_representation, multiset_size, list_to_multiset, heap_relation.
    simpl. repeat split; try assumption; try reflexivity.
    unfold heap_ordered. intros. lia.
Qed.

Lemma proof_of_build_return_wit_1 : build_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_build_return_wit_2_split_goal_spatial : build_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia. subst i.
  unfold BuildPrefixState in *.
  assert (Hequiv : multiset_equiv S_prefix (list_to_multiset input)).
  { rewrite <- PreH6 in PreH7. rewrite sublist_self in PreH7 by reflexivity. exact PreH7. }
  rewrite Zsublist_nil by lia.
  rewrite IntArray.seg_empty.
  unfold store_heap.
  Intros concrete.
  Intros.
  Exists concrete.
  split_pure_spatial.
  - apply derivable1_andp_elim1.
  - dump_pre_spatial.
    unfold heap_representation in *.
    destruct H as [Hsize [Hlength [Hrel Horder]]].
    repeat split; try assumption.
    + unfold heap_relation in *. unfold multiset_equiv in Hequiv.
      eapply Permutation_trans; [apply Permutation_sym; exact Hequiv | exact Hrel].
Qed.

Lemma proof_of_build_return_wit_2 : build_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_pop_entail_wit_1 : pop_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_heap. Intros before. match goal with H : heap_representation _ _ _ |- _ => rename H into Hrep end.
  pose proof (proj1 (heap_representation_compat S_before before n ltac:(lia) PreH2) Hrep) as Hint.
  destruct (heap_root_is_multiset_max__pop_initialization S_before before n PreH1 Hint) as [Hprefix [Hroot Hmax]].
  apply PrefixMaximum_forget in Hprefix.
  apply multiset_maximum_compat in Hmax.
  Exists before.
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto].
Qed.

Lemma proof_of_pop_entail_wit_2 : pop_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH4 as [_ [Hlen [_ Hordered]]].
  pose proof (pop_root_replacement_loop_state__pop_initialization before n ltac:(lia) Hlen Hordered) as Hloop.
  apply PopLoopState_forget in Hloop.
  Exists before (replace_Znth 0 (Znth (n - 1) before 0) before).
  split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto; try lia; int_auto].
Qed.

Lemma proof_of_pop_entail_wit_3_1 : pop_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists before current.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
  apply PopSelectedChild_forget.
  replace (idx * 2 + 1 + 1) with (heap_right_child idx) by (unfold heap_right_child; lia).
  apply HeapProofFacts.pop_select_right__pop_child_selection;
    unfold heap_left_child, heap_right_child; try lia.
  replace (idx * 2 + 2) with (idx * 2 + 1 + 1) by lia. lia.
Qed.

Lemma proof_of_pop_entail_wit_3_2 : pop_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists before current.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
  apply PopSelectedChild_forget.
  change (HeapProofFacts.PopSelectedChild current (n - 1) idx (heap_left_child idx)).
  apply HeapProofFacts.pop_select_left__pop_child_selection.
  + lia.
  + unfold heap_left_child; lia.
  + left. unfold heap_right_child; lia.
Qed.

Lemma proof_of_pop_entail_wit_3_3 : pop_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists before current.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
  apply PopSelectedChild_forget.
  change (HeapProofFacts.PopSelectedChild current (n - 1) idx (heap_left_child idx)).
  apply HeapProofFacts.pop_select_left__pop_child_selection.
  + lia.
  + unfold heap_left_child; lia.
  + right. unfold heap_left_child, heap_right_child.
    replace (idx * 2 + 2) with (idx * 2 + 1 + 1) by lia. lia.
Qed.

Lemma proof_of_pop_entail_wit_4 : pop_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists before (replace_Znth largest (Znth idx current 0)
    (replace_Znth idx (Znth largest current 0) current)).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    + unfold heap_capacity in *. int_auto.
    + apply PopLoopState_forget.
      eapply HeapProofFacts.pop_swap_advances_loop__pop_swap_transition.
      * apply (proj1 (PopLoopState_compat before current n idx ltac:(lia) ltac:(lia))).
        assumption.
      * apply (proj1 (PopSelectedChild_compat current (n-1) idx largest
          ltac:(lia) ltac:(eapply PopSelectedChild_forward; eauto) ltac:(lia))).
        assumption.
      * assumption.
Qed.

Lemma proof_of_pop_return_wit_1_split_goal_spatial : pop_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof PreH6 as [Hs [Hl _]].
  apply heap_representation_compat in PreH6; try lia.
  apply PrefixMaximum_compat in PreH7; try lia.
  apply PopLoopState_compat in PreH13; try lia.
  pose proof (pop_leaf_ready__pop_ready_exit before current n ret idx PreH7 PreH13 PreH1) as Hready.
  pose proof (pop_ready_write_result__pop_finalization S_before before current n ret
    PreH5 PreH6 Hready) as Hresult.
  sep_apply_l_atomic (pop_result_store_retired__pop_finalization heap S_before before current n ret
    PreH3 Hresult).
  sep_apply_l_atomic (store_heap_forget heap (multiset_remove S_before ret) (n - 1)). cancel.
Qed.

Lemma proof_of_pop_return_wit_1 : pop_return_wit_1.
Proof. aggressive_pre_process. Goal_apply proof_of_pop_return_wit_1_split_goal_spatial. Qed.

Lemma proof_of_pop_return_wit_2_split_goal_spatial : pop_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof PreH6 as [Hs [Hl _]].
  pose proof (PopSelectedChild_forward _ _ _ _ PreH9 PreH15) as Hforward.
  apply heap_representation_compat in PreH6; try lia.
  apply PrefixMaximum_compat in PreH7; try lia.
  apply PopLoopState_compat in PreH16; try lia.
  apply PopSelectedChild_compat in PreH15; try lia.
  pose proof (pop_comparison_ready__pop_ready_exit before current n ret idx largest
    PreH7 PreH16 PreH15 PreH1) as Hready.
  pose proof (pop_ready_write_result__pop_finalization S_before before current n ret
    PreH5 PreH6 Hready) as Hresult.
  sep_apply_l_atomic (pop_result_store_retired__pop_finalization heap S_before before current n ret
    PreH3 Hresult).
  sep_apply_l_atomic (store_heap_forget heap (multiset_remove S_before ret) (n - 1)). cancel.
Qed.

Lemma proof_of_pop_return_wit_2 : pop_return_wit_2.
Proof. aggressive_pre_process. Goal_apply proof_of_pop_return_wit_2_split_goal_spatial. Qed.

Lemma proof_of_pop_return_wit_3_split_goal_spatial : pop_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n.
  destruct PreH4 as [Hsize [Hlen [Hrel Hordered]]].
  pose proof (remove_max_singleton_empty__pop_singleton S_before Hsize) as Hempty.
  sep_apply_l_atomic (singleton_full_split_retired__pop_singleton heap before (Znth 0 before 0) Hlen eq_refl).
  unfold heap_spare, store_heap.
  Exists (@nil Z).
  split_pure_spatial.
  - replace (1 - 1) with 0 by lia.
    replace (0 + 1) with 1 by lia.
    cancel.
  - split_pures; dump_pre_spatial.
    unfold heap_representation, multiset_size, heap_relation.
    rewrite PreH6, Hempty.
    repeat split; try reflexivity; try apply Permutation_refl.
    unfold heap_ordered. intros child Hchild. lia.
Qed.

Lemma proof_of_pop_return_wit_3 : pop_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_pop_return_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_heap_sort_entail_wit_1 : heap_sort_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (list_to_multiset input) (@nil Z).
  rewrite IntArray.seg_empty by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    + unfold multiset_size, list_to_multiset. simpl. lia.
    + rewrite Zlength_nil. lia.
    + apply HeapSortState_compat. apply heap_sort_initial_state__heap_sort_setup.
Qed.

Lemma proof_of_heap_sort_entail_wit_2 : heap_sort_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (heap_sort_extract input active suffix retval PreH1 PreH10) as [Hsize Hstate].
  Exists (multiset_remove active retval) (retval :: suffix).
  split_pure_spatial.
  - rewrite (IntArray.seg_unfold heap (i - 1) n suffix retval).
    replace (i - 1 + 1) with i by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    rewrite Zlength_cons. lia.
Qed.

Lemma proof_of_heap_sort_return_wit_1 : heap_sort_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = 0) by lia.
  rewrite Hi in *.
  apply HeapSortState_compat in PreH9.
  destruct (heap_sort_empty_state_output__heap_sort_finalization
    input active suffix ltac:(lia) PreH9) as [_ [Hperm Hinc]].
  Exists suffix.
  split_pure_spatial.
  - sep_apply_l_atomic (store_heap_to_internal heap active 0 ltac:(lia)
      ltac:(unfold heap_capacity; lia)).
    apply heap_sort_zero_store_join__heap_sort_finalization; lia.
  - split_pures; dump_pre_spatial; assumption.
Qed.

