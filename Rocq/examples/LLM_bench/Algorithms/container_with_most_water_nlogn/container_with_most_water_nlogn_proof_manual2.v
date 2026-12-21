From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn Require Import container_with_most_water_nlogn_goal.
From SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn Require Import container_with_most_water_nlogn_c_program.
#[local] Existing Instance container_with_most_water_nlogn_c_program.ProgramCEnv | 0.
Require Import AUXLib.MonotonicList.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_lib.
Local Open Scope sac.
Local Opaque IntArray.undef_full IntArray.undef_seg IntArray.full IntArray.seg.

Ltac nlogn_input_bounds :=
  match goal with Hlo : Forall (Z.le 0) ?l, Hhi : Forall (Z.ge 10000) ?l,
    Hlen : Zlength ?l = ?n |- _ =>
    assert (InputBounds : forall p, 0 <= p < n -> 0 <= Znth p l 0 <= 10000) by
      (intros p Hp;
       pose proof (proj1 (Forall_Znth _ 0 l) Hlo p ltac:(lia));
       pose proof (proj1 (Forall_Znth _ 0 l) Hhi p ltac:(lia)); lia)
  end.
Ltac nlogn_branch tac :=
  lazymatch goal with
  | |- _ |-- _ || _ =>
    first [solve [Left; nlogn_branch tac] | solve [Right; nlogn_branch tac]]
  | _ => solve [tac]
  end.

Ltac nlogn_local_branch tac :=
  lazymatch goal with
  | |- _ |-- _ || _ =>
    first [solve [Left; nlogn_local_branch tac] | solve [Right; nlogn_local_branch tac]]
  | |- _ |-- (@exp ?T ?Q) => fail
  | _ => solve [tac]
  end.

Ltac nlogn_cancel :=
  elim_emp; sepcon_right_assoc;
  repeat match goal with
  | |- ?P ** _ |-- _ => progress (cancel P)
  | |- ?P |-- ?P => cancel
  end; try cancel.

Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_proof_manual1.

Lemma proof_of_maxAreaNLogN_safety_wit_13_split_goal_1 : maxAreaNLogN_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite ProcessedIndexEndpointsNLogN_unfold in PreH13.
  destruct PreH13 as [Hminimum [Hmaximum Hall]].
  pose proof (sorted_index_bounds__max_init
    l sorted_h sorted_i k PreH12 ltac:(lia)) as [Hindex0 Hindexlt].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_maxAreaNLogN_safety_wit_13_split_goal_2 : maxAreaNLogN_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite ProcessedIndexEndpointsNLogN_unfold in PreH13.
  destruct PreH13 as [Hminimum [Hmaximum Hall]].
  pose proof (sorted_index_bounds__max_init
    l sorted_h sorted_i k PreH12 ltac:(lia)) as [Hindex0 Hindexlt].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_maxAreaNLogN_safety_wit_13 : maxAreaNLogN_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_safety_wit_13_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_safety_wit_13_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_safety_wit_14_split_goal_1 : maxAreaNLogN_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite ProcessedIndexEndpointsNLogN_unfold in PreH13.
  destruct PreH13 as [Hminimum [Hmaximum Hall]].
  pose proof (sorted_index_bounds__max_init
    l sorted_h sorted_i k PreH12 ltac:(lia)) as [Hindex0 Hindexlt].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_maxAreaNLogN_safety_wit_14_split_goal_2 : maxAreaNLogN_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite ProcessedIndexEndpointsNLogN_unfold in PreH13.
  destruct PreH13 as [Hminimum [Hmaximum Hall]].
  pose proof (sorted_index_bounds__max_init
    l sorted_h sorted_i k PreH12 ltac:(lia)) as [Hindex0 Hindexlt].
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_maxAreaNLogN_safety_wit_14 : maxAreaNLogN_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_1 : maxAreaNLogN_entail_wit_1.
Proof.
  unfold maxAreaNLogN_entail_wit_1; right; intros.
  remember 100000 as capacity eqn:Hcapacity.
  sep_apply (IntArray.undef_full_split_to_undef_seg (&("workHeight")) heightSize capacity ltac:(lia)).
  sep_apply (IntArray.undef_full_split_to_undef_seg (&("workIndex")) heightSize capacity ltac:(lia)).
  sep_apply (IntArray.undef_full_split_to_undef_seg (&("bufferHeight")) heightSize capacity ltac:(lia)).
  sep_apply (IntArray.undef_full_split_to_undef_seg (&("bufferIndex")) heightSize capacity ltac:(lia)).
  split_pure_spatial.
  - nlogn_cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity; rewrite WorkspacePrefixNLogN_unfold; split; intros; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_2_split_goal_1 : maxAreaNLogN_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (workspace_prefix_snoc__max_init
    l buffer_h buffer_i k PreH9 PreH10 PreH12 ltac:(lia))
    as [_ [_ Hprefix]].
  exact Hprefix.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_2_split_goal_2 : maxAreaNLogN_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (workspace_prefix_snoc__max_init
    l work_h work_i k PreH7 PreH8 PreH11 ltac:(lia))
    as [_ [_ Hprefix]].
  exact Hprefix.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_2_split_goal_3 : maxAreaNLogN_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_2_split_goal_4 : maxAreaNLogN_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_2_split_goal_5 : maxAreaNLogN_entail_wit_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_2_split_goal_6 : maxAreaNLogN_entail_wit_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_2 : maxAreaNLogN_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_2_split_goal_4.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_2_split_goal_5.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_2_split_goal_6.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_3 : maxAreaNLogN_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof
    (workspace_prefix_complete__max_sort_boundary
      l work_h work_i k heightSize
      PreH1 PreH6 PreH7 PreH8 PreH11) as
    [Hwork_h_len [Hwork_i_len Hwork_prefix]].
  pose proof
    (workspace_prefix_complete__max_sort_boundary
      l buffer_h buffer_i k heightSize
      PreH1 PreH6 PreH9 PreH10 PreH12) as
    [Hbuffer_h_len [Hbuffer_i_len Hbuffer_prefix]].
  assert (Hk : k = heightSize) by lia.
  rewrite Hk in *.
  Exists work_h work_i buffer_h buffer_i.
  split_pure_spatial.
  - rewrite ?Z.mul_0_l, ?Z.add_0_r, ?IntArray.undef_seg_empty.
    nlogn_cancel.
  - split_pures; dump_pre_spatial; try assumption.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_4 : maxAreaNLogN_entail_wit_4.
Proof.
  unfold maxAreaNLogN_entail_wit_4; right; intros.
  pose proof (full_sort_workspace__max_loop_setup
    l work0_h work0_i work_h work_i heightSize
    PreH4 PreH5 PreH6 PreH9 PreH1) as Hsorted.
  Exists work_h work_i buffer_h buffer_i.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  split_pure_spatial.
  - nlogn_cancel.
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_5_split_goal_1 : maxAreaNLogN_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply processed_maximum_initial__max_loop_setup.
  unfold SortedHeightIndexWorkspaceNLogN in PreH4.
  destruct PreH4 as [[_ [Hlen_i _]] _]. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_5_split_goal_2 : maxAreaNLogN_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite ProcessedIndexEndpointsNLogN_unfold.
  split.
  - exists 0. split; [lia | reflexivity].
  - split.
    + exists 0. split; [lia | reflexivity].
    + intros p Hp. assert (p = 0) by lia. subst p. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_5_split_goal_3 : maxAreaNLogN_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (sorted_workspace_lookup__max_loop_setup
    l sorted_h sorted_i 0 PreH4 ltac:(lia)) as [Hidx Heq].
  lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_5_split_goal_4 : maxAreaNLogN_entail_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (sorted_workspace_lookup__max_loop_setup
    l sorted_h sorted_i 0 PreH4 ltac:(lia)) as [Hidx Heq].
  lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_5 : maxAreaNLogN_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_5_split_goal_3.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_5_split_goal_4.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_2 : maxAreaNLogN_entail_wit_6_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (sorted_workspace_lookup__max_loop_setup
    l sorted_h sorted_i k PreH15 ltac:(lia)) as [Hidx Heq].
  lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_3 : maxAreaNLogN_entail_wit_6_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (sorted_workspace_lookup__max_loop_setup
    l sorted_h sorted_i k PreH15 ltac:(lia)) as [Hidx Heq].
  lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_4 : maxAreaNLogN_entail_wit_6_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  nlogn_input_bounds.
  pose proof (sorted_workspace_lookup__max_loop_setup
    l sorted_h sorted_i k PreH15 ltac:(lia)) as [Hidx Heq].
  specialize (InputBounds (Znth k sorted_i 0) ltac:(lia)).
  rewrite Heq. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_5 : maxAreaNLogN_entail_wit_6_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  nlogn_input_bounds.
  pose proof (sorted_workspace_lookup__max_loop_setup
    l sorted_h sorted_i k PreH15 ltac:(lia)) as [Hidx Heq].
  specialize (InputBounds (Znth k sorted_i 0) ltac:(lia)).
  rewrite Heq. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_6 : maxAreaNLogN_entail_wit_6_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (sorted_workspace_lookup__max_loop_setup
    l sorted_h sorted_i k PreH15 ltac:(lia)) as [Hidx Heq].
  lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_7 : maxAreaNLogN_entail_wit_6_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (sorted_workspace_lookup__max_loop_setup
    l sorted_h sorted_i k PreH15 ltac:(lia)) as [Hidx Heq].
  exact Heq.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_6_1 : maxAreaNLogN_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_3.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_2.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_3.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_4.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_5.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_6.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_6_1_split_goal_7.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_6_2 : maxAreaNLogN_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(fail).
  nlogn_input_bounds.
  pose proof (sorted_workspace_lookup__max_width_selection
    l sorted_h sorted_i k PreH15 ltac:(lia)) as [Hindex Hheight].
  assert (Hendpoint_bounds :
    0 <= minimumIndex /\ minimumIndex <= maximumIndex /\
    maximumIndex < heightSize).
  {
    eapply processed_endpoint_bounds__max_width_selection
      with (indices := sorted_i) (k := k).
    - exact PreH16.
    - intros p Hp.
      pose proof (sorted_workspace_lookup__max_width_selection
        l sorted_h sorted_i p PreH15 ltac:(lia)) as [Hpindex _].
      lia.
  }
  pose proof (InputBounds (Znth k sorted_i 0) ltac:(lia)) as Hheight_bounds.

  nlogn_branch ltac:(Exists sorted_h sorted_i buffer_h buffer_i; split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_6_3 : maxAreaNLogN_entail_wit_6_3.
Proof.
  LLM_pre_process ltac:(fail).
  nlogn_input_bounds.
  pose proof (sorted_workspace_lookup__max_width_selection
    l sorted_h sorted_i k PreH15 ltac:(lia)) as [Hindex Hheight].
  assert (Hendpoint_bounds :
    0 <= minimumIndex /\ minimumIndex <= maximumIndex /\
    maximumIndex < heightSize).
  {
    eapply processed_endpoint_bounds__max_width_selection
      with (indices := sorted_i) (k := k).
    - exact PreH16.
    - intros p Hp.
      pose proof (sorted_workspace_lookup__max_width_selection
        l sorted_h sorted_i p PreH15 ltac:(lia)) as [Hpindex _].
      lia.
  }
  pose proof (InputBounds (Znth k sorted_i 0) ltac:(lia)) as Hheight_bounds.

  nlogn_branch ltac:(Exists sorted_h sorted_i buffer_h buffer_i; split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_6_4 : maxAreaNLogN_entail_wit_6_4.
Proof.
  LLM_pre_process ltac:(fail).
  nlogn_input_bounds.
  pose proof (sorted_workspace_lookup__max_width_selection
    l sorted_h sorted_i k PreH15 ltac:(lia)) as [Hindex Hheight].
  assert (Hendpoint_bounds :
    0 <= minimumIndex /\ minimumIndex <= maximumIndex /\
    maximumIndex < heightSize).
  {
    eapply processed_endpoint_bounds__max_width_selection
      with (indices := sorted_i) (k := k).
    - exact PreH16.
    - intros p Hp.
      pose proof (sorted_workspace_lookup__max_width_selection
        l sorted_h sorted_i p PreH15 ltac:(lia)) as [Hpindex _].
      lia.
  }
  pose proof (InputBounds (Znth k sorted_i 0) ltac:(lia)) as Hheight_bounds.

  nlogn_branch ltac:(Exists sorted_h sorted_i buffer_h buffer_i; split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_6_5 : maxAreaNLogN_entail_wit_6_5.
Proof.
  LLM_pre_process ltac:(fail).
  nlogn_input_bounds.
  pose proof (sorted_workspace_lookup__max_width_selection
    l sorted_h sorted_i k PreH15 ltac:(lia)) as [Hindex Hheight].
  assert (Hendpoint_bounds :
    0 <= minimumIndex /\ minimumIndex <= maximumIndex /\
    maximumIndex < heightSize).
  {
    eapply processed_endpoint_bounds__max_width_selection
      with (indices := sorted_i) (k := k).
    - exact PreH16.
    - intros p Hp.
      pose proof (sorted_workspace_lookup__max_width_selection
        l sorted_h sorted_i p PreH15 ltac:(lia)) as [Hpindex _].
      lia.
  }
  pose proof (InputBounds (Znth k sorted_i 0) ltac:(lia)) as Hheight_bounds.

  nlogn_branch ltac:(Exists sorted_h sorted_i buffer_h buffer_i; split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.
