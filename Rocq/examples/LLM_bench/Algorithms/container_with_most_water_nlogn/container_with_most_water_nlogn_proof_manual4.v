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
Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_proof_manual2.

Require Import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_proof_manual3.

Lemma proof_of_maxAreaNLogN_entail_wit_9_10_split_goal_1 : maxAreaNLogN_entail_wit_9_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_max_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_10_split_goal_2 : maxAreaNLogN_entail_wit_9_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_endpoints_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_10 : maxAreaNLogN_entail_wit_9_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_10_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_10_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_11_split_goal_1 : maxAreaNLogN_entail_wit_9_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_max_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_11_split_goal_2 : maxAreaNLogN_entail_wit_9_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_endpoints_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_11 : maxAreaNLogN_entail_wit_9_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_11_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_11_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_12_split_goal_1 : maxAreaNLogN_entail_wit_9_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_max_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_12_split_goal_2 : maxAreaNLogN_entail_wit_9_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_endpoints_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_12 : maxAreaNLogN_entail_wit_9_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_12_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_12_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_13_split_goal_1 : maxAreaNLogN_entail_wit_9_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (distanceToMaximum * currentHeight)
    with (Z.max maximumArea (width * currentHeight))
    by (rewrite Z.max_r by nia; nia).
  eapply (processed_max_extend__max_endpoint_b
    l sorted_h sorted_i k index currentHeight
    minimumIndex maximumIndex maximumArea width).
  - lia.
  - lia.
  - exact PreH32.
  - exact PreH33.
  - exact PreH34.
  - exact PreH9.
  - exact PreH10.
  - exact PreH11.
  - lia.
  - lia.
  - intros x Hx. destruct (Z_le_gt_dec x index).
    + rewrite Z.abs_neq by lia. lia.
    + rewrite Z.abs_eq by lia. lia.
  - right. rewrite Z.abs_eq by lia. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_13_split_goal_2 : maxAreaNLogN_entail_wit_9_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (processed_endpoints_extend__max_endpoint_b
    sorted_i k minimumIndex maximumIndex ltac:(lia) PreH33) as Hextend.
  rewrite Z.min_l in Hextend by lia.
  rewrite Z.max_l in Hextend by lia.
  exact Hextend.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_13 : maxAreaNLogN_entail_wit_9_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_13_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_13_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_14_split_goal_1 : maxAreaNLogN_entail_wit_9_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (distanceToMinimum * currentHeight)
    with (Z.max maximumArea (width * currentHeight))
    by (rewrite Z.max_r by nia; nia).
  eapply (processed_max_extend__max_endpoint_b
    l sorted_h sorted_i k index currentHeight
    minimumIndex maximumIndex maximumArea width).
  - lia.
  - lia.
  - exact PreH32.
  - exact PreH33.
  - exact PreH34.
  - exact PreH9.
  - exact PreH10.
  - exact PreH11.
  - lia.
  - lia.
  - intros x Hx. destruct (Z_le_gt_dec x index).
    + rewrite Z.abs_neq by lia. lia.
    + rewrite Z.abs_eq by lia. lia.
  - left. rewrite Z.abs_neq by lia. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_14_split_goal_2 : maxAreaNLogN_entail_wit_9_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (processed_endpoints_extend__max_endpoint_b
    sorted_i k minimumIndex maximumIndex ltac:(lia) PreH33) as Hextend.
  rewrite Z.min_l in Hextend by lia.
  rewrite Z.max_l in Hextend by lia.
  exact Hextend.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_14 : maxAreaNLogN_entail_wit_9_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_14_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_14_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_15_split_goal_1 : maxAreaNLogN_entail_wit_9_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_15_split_goal_2 : maxAreaNLogN_entail_wit_9_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_15 : maxAreaNLogN_entail_wit_9_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_15_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_15_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_16_split_goal_1 : maxAreaNLogN_entail_wit_9_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (distanceToMinimum * currentHeight)
    with (Z.max maximumArea (width * currentHeight))
    by (rewrite Z.max_r by nia; nia).
  eapply (processed_max_extend__max_endpoint_b
    l sorted_h sorted_i k index currentHeight
    minimumIndex maximumIndex maximumArea width).
  - lia.
  - lia.
  - exact PreH32.
  - exact PreH33.
  - exact PreH34.
  - exact PreH9.
  - exact PreH10.
  - exact PreH11.
  - lia.
  - lia.
  - intros x Hx. rewrite Z.abs_neq by lia. lia.
  - left. rewrite Z.abs_neq by lia. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_16_split_goal_2 : maxAreaNLogN_entail_wit_9_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (processed_endpoints_extend__max_endpoint_b
    sorted_i k minimumIndex maximumIndex ltac:(lia) PreH33) as Hextend.
  rewrite Z.min_l in Hextend by lia.
  rewrite Z.max_l in Hextend by lia.
  exact Hextend.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_16 : maxAreaNLogN_entail_wit_9_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_16_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_16_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_17_split_goal_1 : maxAreaNLogN_entail_wit_9_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH32 as [[Hheights [Hindices Hperm]] Hdescending].
  eapply processed_max_extend__max_endpoint_d with
    (index := index) (currentHeight := currentHeight)
    (minimum := minimumIndex) (maximum := maximumIndex) (width := width);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_17_split_goal_2 : maxAreaNLogN_entail_wit_9_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply processed_endpoints_extend__max_endpoint_d with (index := index);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_17 : maxAreaNLogN_entail_wit_9_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_17_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_17_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_18_split_goal_1 : maxAreaNLogN_entail_wit_9_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH32 as [[Hheights [Hindices Hperm]] Hdescending].
  eapply processed_max_extend__max_endpoint_d with
    (index := index) (currentHeight := currentHeight)
    (minimum := minimumIndex) (maximum := maximumIndex) (width := width);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_18_split_goal_2 : maxAreaNLogN_entail_wit_9_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply processed_endpoints_extend__max_endpoint_d with (index := index);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_18 : maxAreaNLogN_entail_wit_9_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_18_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_18_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_19_split_goal_1 : maxAreaNLogN_entail_wit_9_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH32 as [[Hheights [Hindices Hperm]] Hdescending].
  eapply processed_max_extend__max_endpoint_d with
    (index := index) (currentHeight := currentHeight)
    (minimum := minimumIndex) (maximum := maximumIndex) (width := width);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_19_split_goal_2 : maxAreaNLogN_entail_wit_9_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply processed_endpoints_extend__max_endpoint_d with (index := index);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_19 : maxAreaNLogN_entail_wit_9_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_19_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_19_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_20_split_goal_1 : maxAreaNLogN_entail_wit_9_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH32 as [[Hheights [Hindices Hperm]] Hdescending].
  eapply processed_max_extend__max_endpoint_d with
    (index := index) (currentHeight := currentHeight)
    (minimum := minimumIndex) (maximum := maximumIndex) (width := width);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_20_split_goal_2 : maxAreaNLogN_entail_wit_9_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply processed_endpoints_extend__max_endpoint_d with (index := index);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_20 : maxAreaNLogN_entail_wit_9_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_20_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_20_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_21_split_goal_1 : maxAreaNLogN_entail_wit_9_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH32 as [[Hheights [Hindices Hperm]] Hdescending].
  eapply processed_max_extend__max_endpoint_d with
    (index := index) (currentHeight := currentHeight)
    (minimum := minimumIndex) (maximum := maximumIndex) (width := width);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_21_split_goal_2 : maxAreaNLogN_entail_wit_9_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply processed_endpoints_extend__max_endpoint_d with (index := index);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_21 : maxAreaNLogN_entail_wit_9_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_21_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_21_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_22_split_goal_1 : maxAreaNLogN_entail_wit_9_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH32 as [[Hheights [Hindices Hperm]] Hdescending].
  eapply processed_max_extend__max_endpoint_d with
    (index := index) (currentHeight := currentHeight)
    (minimum := minimumIndex) (maximum := maximumIndex) (width := width);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_22_split_goal_2 : maxAreaNLogN_entail_wit_9_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply processed_endpoints_extend__max_endpoint_d with (index := index);
    eauto; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_22 : maxAreaNLogN_entail_wit_9_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_22_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_22_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_23_split_goal_1 : maxAreaNLogN_entail_wit_9_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_max_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_23_split_goal_2 : maxAreaNLogN_entail_wit_9_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_endpoints_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_23 : maxAreaNLogN_entail_wit_9_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_23_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_23_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_24_split_goal_1 : maxAreaNLogN_entail_wit_9_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_max_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_24_split_goal_2 : maxAreaNLogN_entail_wit_9_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_endpoints_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_24 : maxAreaNLogN_entail_wit_9_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_24_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_24_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_10 : maxAreaNLogN_entail_wit_10.
Proof.
  unfold maxAreaNLogN_entail_wit_10; right; intros.
  assert (Hmaximum : MaximumContainerArea l maximumArea).
  { nlogn_input_bounds.
    eapply processed_full_prefix_maximum__max_final_result with (heights := sorted_h) (indices := sorted_i).
    - lia.
    - unfold SortedHeightIndexWorkspaceNLogN in PreH12; tauto.
    - replace (Zlength l) with k by lia; exact PreH14.
    - intros p Hp; assert (Hp' : 0 <= p < heightSize) by lia.
      specialize (InputBounds p Hp'); lia. }

  sep_apply_l_atomic (IntArray.full_to_undef_full (&("workHeight")) heightSize sorted_h).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("workHeight")) heightSize).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("workHeight")) 0 heightSize 100000 ltac:(lia)).

  sep_apply_l_atomic (IntArray.full_to_undef_full (&("workIndex")) heightSize sorted_i).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("workIndex")) heightSize).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("workIndex")) 0 heightSize 100000 ltac:(lia)).

  sep_apply_l_atomic (IntArray.full_to_undef_full (&("bufferHeight")) heightSize buffer_h).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("bufferHeight")) heightSize).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("bufferHeight")) 0 heightSize 100000 ltac:(lia)).

  sep_apply_l_atomic (IntArray.full_to_undef_full (&("bufferIndex")) heightSize buffer_i).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("bufferIndex")) heightSize).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("bufferIndex")) 0 heightSize 100000 ltac:(lia)).

  rewrite ?Z.mul_0_l, ?Z.add_0_r, ?Z.sub_0_r.
  remember 100000 as scratch_capacity eqn:Hscratch_capacity.
  apply _derivable1_andp_intros.
  - dump_pre_spatial; exact Hmaximum.
  - timeout 10 (cancel (IntArray.undef_full (&("workHeight")) scratch_capacity)).
    timeout 10 (cancel (IntArray.undef_full (&("workIndex")) scratch_capacity)).
    timeout 10 (cancel (IntArray.undef_full (&("bufferHeight")) scratch_capacity)).
    all: cancel.
Qed.
