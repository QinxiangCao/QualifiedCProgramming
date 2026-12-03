From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn Require Import container_with_most_water_nlogn_goal.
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

Lemma proof_of_maxAreaNLogN_entail_wit_7_1 : maxAreaNLogN_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Harea_bounds : 0 <= width * currentHeight <= 999990000) by nia.
  replace distanceToMaximum with width by lia.
  nlogn_local_branch ltac:(split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_7_2 : maxAreaNLogN_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Harea_bounds : 0 <= width * currentHeight <= 999990000) by nia.
  replace width with distanceToMaximum in * by lia.
  nlogn_local_branch ltac:(split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_7_3 : maxAreaNLogN_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Harea_bounds : 0 <= width * currentHeight <= 999990000) by nia.
  replace distanceToMaximum with width by lia.
  nlogn_local_branch ltac:(split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_7_4 : maxAreaNLogN_entail_wit_7_4.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Harea_bounds : 0 <= width * currentHeight <= 999990000) by nia.
  replace width with distanceToMaximum in * by lia.
  nlogn_local_branch ltac:(split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_8_1 : maxAreaNLogN_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Harea_bounds : 0 <= width * currentHeight <= 999990000) by nia.
  replace width with distanceToMinimum in * by lia.
  nlogn_local_branch ltac:(split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_8_2 : maxAreaNLogN_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Harea_bounds : 0 <= width * currentHeight <= 999990000) by nia.
  replace width with distanceToMinimum in * by lia.
  nlogn_local_branch ltac:(split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_8_3 : maxAreaNLogN_entail_wit_8_3.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Harea_bounds : 0 <= width * currentHeight <= 999990000) by nia.
  replace width with distanceToMinimum in * by lia.
  nlogn_local_branch ltac:(split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_8_4 : maxAreaNLogN_entail_wit_8_4.
Proof.
  LLM_pre_process ltac:(fail).
  assert (Harea_bounds : 0 <= width * currentHeight <= 999990000) by nia.
  replace width with distanceToMinimum in * by lia.
  nlogn_local_branch ltac:(split_pure_spatial; [nlogn_cancel | split_pures; dump_pre_spatial; first [assumption | reflexivity | lia]]).
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_1_split_goal_1 : maxAreaNLogN_entail_wit_9_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (distanceToMaximum * currentHeight)
    with (Z.max maximumArea (width * currentHeight)).
  2: { rewrite Z.max_r by nia. lia. }
  eapply processed_max_extend__max_endpoint_a.
  - exact PreH48.
  - exact PreH49.
  - exact PreH50.
  - lia.
  - lia.
  - exact PreH25.
  - exact PreH26.
  - lia.
  - left. split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_1_split_goal_2 : maxAreaNLogN_entail_wit_9_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH48 as [[Hheight_length [Hindex_length Hperm]] Hdescending].
  eapply processed_endpoints_extend__max_endpoint_a.
  - lia.
  - lia.
  - exact PreH25.
  - exact PreH49.
  - right. left. repeat split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_1 : maxAreaNLogN_entail_wit_9_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_1_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_1_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_2_split_goal_1 : maxAreaNLogN_entail_wit_9_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (distanceToMinimum * currentHeight)
    with (Z.max maximumArea (width * currentHeight)).
  2: { rewrite Z.max_r by nia. lia. }
  eapply processed_max_extend__max_endpoint_a.
  - exact PreH48.
  - exact PreH49.
  - exact PreH50.
  - lia.
  - lia.
  - exact PreH25.
  - exact PreH26.
  - lia.
  - left. split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_2_split_goal_2 : maxAreaNLogN_entail_wit_9_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH48 as [[Hheight_length [Hindex_length Hperm]] Hdescending].
  eapply processed_endpoints_extend__max_endpoint_a.
  - lia.
  - lia.
  - exact PreH25.
  - exact PreH49.
  - right. left. repeat split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_2 : maxAreaNLogN_entail_wit_9_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_2_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_2_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_3_split_goal_1 : maxAreaNLogN_entail_wit_9_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace maximumArea with (Z.max maximumArea (width * currentHeight)).
  2: { rewrite Z.max_l by nia. reflexivity. }
  eapply processed_max_extend__max_endpoint_a.
  - exact PreH50.
  - exact PreH51.
  - exact PreH52.
  - lia.
  - lia.
  - exact PreH27.
  - exact PreH28.
  - lia.
  - left. split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_3_split_goal_2 : maxAreaNLogN_entail_wit_9_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH50 as [[Hheight_length [Hindex_length Hperm]] Hdescending].
  eapply processed_endpoints_extend__max_endpoint_a.
  - lia.
  - lia.
  - exact PreH27.
  - exact PreH51.
  - right. left. repeat split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_3 : maxAreaNLogN_entail_wit_9_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_3_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_3_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_4_split_goal_1 : maxAreaNLogN_entail_wit_9_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace maximumArea with (Z.max maximumArea (width * currentHeight)).
  2: { rewrite Z.max_l by nia. reflexivity. }
  eapply processed_max_extend__max_endpoint_a.
  - exact PreH50.
  - exact PreH51.
  - exact PreH52.
  - lia.
  - lia.
  - exact PreH27.
  - exact PreH28.
  - lia.
  - left. split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_4_split_goal_2 : maxAreaNLogN_entail_wit_9_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH50 as [[Hheight_length [Hindex_length Hperm]] Hdescending].
  eapply processed_endpoints_extend__max_endpoint_a.
  - lia.
  - lia.
  - exact PreH27.
  - exact PreH51.
  - right. left. repeat split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_4 : maxAreaNLogN_entail_wit_9_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_4_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_4_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_5_split_goal_1 : maxAreaNLogN_entail_wit_9_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (distanceToMaximum * currentHeight)
    with (Z.max maximumArea (width * currentHeight)).
  2: { rewrite Z.max_r by nia. lia. }
  eapply processed_max_extend__max_endpoint_a.
  - exact PreH48.
  - exact PreH49.
  - exact PreH50.
  - lia.
  - lia.
  - exact PreH25.
  - exact PreH26.
  - lia.
  - right. split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_5_split_goal_2 : maxAreaNLogN_entail_wit_9_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH48 as [[Hheight_length [Hindex_length Hperm]] Hdescending].
  eapply processed_endpoints_extend__max_endpoint_a.
  - lia.
  - lia.
  - exact PreH25.
  - exact PreH49.
  - left. repeat split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_5 : maxAreaNLogN_entail_wit_9_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_5_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_5_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_6_split_goal_1 : maxAreaNLogN_entail_wit_9_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (distanceToMinimum * currentHeight)
    with (Z.max maximumArea (width * currentHeight)).
  2: { rewrite Z.max_r by nia. lia. }
  eapply processed_max_extend__max_endpoint_a.
  - exact PreH48.
  - exact PreH49.
  - exact PreH50.
  - lia.
  - lia.
  - exact PreH25.
  - exact PreH26.
  - lia.
  - right. split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_6_split_goal_2 : maxAreaNLogN_entail_wit_9_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH48 as [[Hheight_length [Hindex_length Hperm]] Hdescending].
  eapply processed_endpoints_extend__max_endpoint_a.
  - lia.
  - lia.
  - exact PreH25.
  - exact PreH49.
  - left. repeat split; lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_6 : maxAreaNLogN_entail_wit_9_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_6_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_6_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_7_split_goal_1 : maxAreaNLogN_entail_wit_9_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace maximumArea with (Z.max maximumArea (width * currentHeight))
    by (apply Z.max_l; lia).
  eapply (processed_max_extend__max_endpoint_b
    l sorted_h sorted_i k index currentHeight
    minimumIndex maximumIndex maximumArea width).
  - lia.
  - lia.
  - exact PreH50.
  - exact PreH51.
  - exact PreH52.
  - exact PreH27.
  - exact PreH28.
  - exact PreH29.
  - lia.
  - lia.
  - intros x Hx. rewrite Z.abs_eq by lia. lia.
  - right. rewrite Z.abs_eq by lia. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_7_split_goal_2 : maxAreaNLogN_entail_wit_9_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (processed_endpoints_extend__max_endpoint_b
    sorted_i k minimumIndex maximumIndex ltac:(lia) PreH51) as Hextend.
  rewrite Z.min_r in Hextend by lia.
  rewrite Z.max_l in Hextend by lia.
  rewrite <- PreH27 in Hextend.
  exact Hextend.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_7 : maxAreaNLogN_entail_wit_9_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_7_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_7_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_8_split_goal_1 : maxAreaNLogN_entail_wit_9_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace maximumArea with (Z.max maximumArea (width * currentHeight))
    by (apply Z.max_l; lia).
  eapply (processed_max_extend__max_endpoint_b
    l sorted_h sorted_i k index currentHeight
    minimumIndex maximumIndex maximumArea width).
  - lia.
  - lia.
  - exact PreH50.
  - exact PreH51.
  - exact PreH52.
  - exact PreH27.
  - exact PreH28.
  - exact PreH29.
  - lia.
  - lia.
  - intros x Hx. rewrite Z.abs_eq by lia. lia.
  - left. rewrite Z.abs_eq by lia. lia.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_8_split_goal_2 : maxAreaNLogN_entail_wit_9_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (processed_endpoints_extend__max_endpoint_b
    sorted_i k minimumIndex maximumIndex ltac:(lia) PreH51) as Hextend.
  rewrite Z.min_r in Hextend by lia.
  rewrite Z.max_l in Hextend by lia.
  rewrite <- PreH27 in Hextend.
  exact Hextend.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_8 : maxAreaNLogN_entail_wit_9_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_8_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_8_split_goal_2.
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_9_split_goal_1 : maxAreaNLogN_entail_wit_9_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_max_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_9_split_goal_2 : maxAreaNLogN_entail_wit_9_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    solve [eapply processed_endpoints_extend__max_endpoint_c;
           eauto; try lia; first [left; lia | right; lia]].
Qed.

Lemma proof_of_maxAreaNLogN_entail_wit_9_9 : maxAreaNLogN_entail_wit_9_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_9_split_goal_1.
  - Goal_apply proof_of_maxAreaNLogN_entail_wit_9_9_split_goal_2.
Qed.
