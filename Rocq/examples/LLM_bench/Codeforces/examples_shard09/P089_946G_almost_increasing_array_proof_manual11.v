From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Local Open Scope sac.



Lemma proof_of_solver_partial_solve_wit_20_pure_split_goal_1 : solver_partial_solve_wit_20_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_20_pure_split_goal_2 : solver_partial_solve_wit_20_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H i) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj1 (HMEM i ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_20_pure : solver_partial_solve_wit_20_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_20_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_20_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_22_pure_split_goal_1 : solver_partial_solve_wit_22_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_22_pure_split_goal_2 : solver_partial_solve_wit_22_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H i) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj2 (HMEM i ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_22_pure : solver_partial_solve_wit_22_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_22_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_22_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_1 : solver_partial_solve_wit_23_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH42 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure : solver_partial_solve_wit_23_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_23_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_24_pure_split_goal_1 : solver_partial_solve_wit_24_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH55 k ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_24_pure : solver_partial_solve_wit_24_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_24_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_25_pure_split_goal_1 : solver_partial_solve_wit_25_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH55 k ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_25_pure : solver_partial_solve_wit_25_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_25_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_26_pure_split_goal_1 : solver_partial_solve_wit_26_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  intros k Hk.
  match goal with
  | H : forall _ : Z, _ -> (_ /\ (Znth _ bitX_l 0 <= 1000000000)) |- _ =>
      pose proof (H k Hk) as HB
  end.
  split; [ exact (proj2 (proj1 HB)) | exact (proj2 HB) ].
Qed.

Lemma proof_of_solver_partial_solve_wit_26_pure : solver_partial_solve_wit_26_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_26_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_27_pure_split_goal_1 : solver_partial_solve_wit_27_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  intros k Hk.
  match goal with
  | H : forall _ : Z, _ -> (_ /\ (Znth _ bitX_l 0 <= 1000000000)) |- _ =>
      pose proof (H k Hk) as HB
  end.
  split; [ exact (proj2 (proj1 HB)) | exact (proj2 HB) ].
Qed.

Lemma proof_of_solver_partial_solve_wit_27_pure : solver_partial_solve_wit_27_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_27_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_28_pure_split_goal_1 : solver_partial_solve_wit_28_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  intros k Hk.
  match goal with
  | H : forall _ : Z, _ -> (_ /\ (Znth _ bitX_l 0 <= 1000000000)) |- _ =>
      pose proof (H k Hk) as HB
  end.
  split; [ exact (proj2 (proj1 HB)) | exact (proj2 HB) ].
Qed.

Lemma proof_of_solver_partial_solve_wit_28_pure : solver_partial_solve_wit_28_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_28_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_29_pure_split_goal_1 : solver_partial_solve_wit_29_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  intros k Hk.
  match goal with
  | H : forall _ : Z, _ -> (_ /\ (Znth _ bitX_l 0 <= 1000000000)) |- _ =>
      pose proof (H k Hk) as HB
  end.
  split; [ exact (proj2 (proj1 HB)) | exact (proj2 HB) ].
Qed.

Lemma proof_of_solver_partial_solve_wit_29_pure : solver_partial_solve_wit_29_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_29_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_40_pure_split_goal_1 : solver_partial_solve_wit_40_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hb : RangeMax m0 1 (retval + 1) <= n).
  { apply rangemax_le_bound__pure_d1_bound_bit0.
    - unfold MaxBitNeg. lia.
    - intros r Hr. specialize (PreH66 r ltac:(lia)). lia. }
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_40_pure_split_goal_2 : solver_partial_solve_wit_40_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH59 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_40_pure : solver_partial_solve_wit_40_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_40_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_40_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_41_pure_split_goal_1 : solver_partial_solve_wit_41_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH59 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_41_pure : solver_partial_solve_wit_41_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_41_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_42_pure_split_goal_1 : solver_partial_solve_wit_42_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hb : RangeMax m0 1 (retval + 1) <= n).
  { apply rangemax_le_bound__pure_d1_bound_bit0.
    - unfold MaxBitNeg. lia.
    - intros r Hr. specialize (PreH66 r ltac:(lia)). lia. }
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_42_pure_split_goal_2 : solver_partial_solve_wit_42_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH59 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_42_pure : solver_partial_solve_wit_42_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_42_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_42_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_43_pure_split_goal_1 : solver_partial_solve_wit_43_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH59 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_43_pure : solver_partial_solve_wit_43_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_43_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_44_pure_split_goal_1 : solver_partial_solve_wit_44_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hb : RangeMax m0 1 (retval + 1) <= n).
  { apply rangemax_le_bound__pure_d1_bound_bit0.
    - unfold MaxBitNeg. lia.
    - intros r Hr. specialize (PreH66 r ltac:(lia)). lia. }
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_44_pure_split_goal_2 : solver_partial_solve_wit_44_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH59 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_44_pure : solver_partial_solve_wit_44_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_44_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_44_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_45_pure_split_goal_1 : solver_partial_solve_wit_45_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH59 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_45_pure : solver_partial_solve_wit_45_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_45_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_46_pure_split_goal_1 : solver_partial_solve_wit_46_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hb : RangeMax m0 1 (retval + 1) <= n).
  { apply rangemax_le_bound__pure_d1_bound_bit0.
    - unfold MaxBitNeg. lia.
    - intros r Hr. specialize (PreH66 r ltac:(lia)). lia. }
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_46_pure_split_goal_2 : solver_partial_solve_wit_46_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH59 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_46_pure : solver_partial_solve_wit_46_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_46_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_46_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_47_pure_split_goal_1 : solver_partial_solve_wit_47_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH57 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_47_pure : solver_partial_solve_wit_47_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_47_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_48_pure_split_goal_1 : solver_partial_solve_wit_48_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  intros k Hk.
  assert (Hk' : 0 <= k /\ k < nvals + 1) by lia.
  specialize (PreH61 k Hk').
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_48_pure : solver_partial_solve_wit_48_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_48_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_49_pure_split_goal_1 : solver_partial_solve_wit_49_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  intros k Hk.
  assert (Hk' : 0 <= k /\ k < nvals + 1) by lia.
  specialize (PreH61 k Hk').
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_49_pure : solver_partial_solve_wit_49_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_49_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_50_pure_split_goal_1 : solver_partial_solve_wit_50_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  intros k Hk.
  assert (Hk' : 0 <= k /\ k < nvals + 1) by lia.
  specialize (PreH61 k Hk').
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_50_pure : solver_partial_solve_wit_50_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_50_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_51_pure_split_goal_1 : solver_partial_solve_wit_51_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  intros k Hk.
  assert (Hk' : 0 <= k /\ k < nvals + 1) by lia.
  specialize (PreH61 k Hk').
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_51_pure : solver_partial_solve_wit_51_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_51_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_52_pure_split_goal_1 : solver_partial_solve_wit_52_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  intros k Hk.
  assert (Hk' : 0 <= k /\ k < nvals + 1) by lia.
  specialize (PreH61 k Hk').
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_52_pure : solver_partial_solve_wit_52_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_52_pure_split_goal_1.
Qed.
