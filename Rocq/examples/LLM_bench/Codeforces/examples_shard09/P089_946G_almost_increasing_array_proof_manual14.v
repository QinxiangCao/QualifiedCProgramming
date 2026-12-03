From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Local Open Scope sac.



Lemma proof_of_solver_partial_solve_wit_109_pure : solver_partial_solve_wit_109_pure.
Proof.
  LLM_pre_process ltac:(assumption || lia || int_auto).
  subst uniq.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [Hinc [Hmem Hvals]]
  end.
  assert (Hmember : MemberPrefix vals_l nvals (Znth (i - 1) c_l 0)).
  {
    match goal with H : KeyPrefix _ _ _ |- _ => rewrite H by lia end.
    apply (proj1 (Hmem (i - 1) ltac:(lia))).
  }
  split_pures.
  all: dump_pre_spatial; try assumption; try lia.
  all: match goal with H : KeyPrefix _ _ _ |- _ => rewrite H by lia end;
    try lia; try assumption.
  all: match goal with
    | H : forall q : Z, 0 <= q < ?n -> _ <= Znth q ?xs 0 <= _
      |- context [KeyAt ?xs (?idx - 1)] =>
        unfold KeyAt;
        specialize (H (idx - 1) ltac:(lia));
        lia
    end.
Qed.

Lemma proof_of_solver_partial_solve_wit_112_pure_split_goal_1 : solver_partial_solve_wit_112_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_112_pure_split_goal_2 : solver_partial_solve_wit_112_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H (i - 1)) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj1 (HMEM (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_112_pure : solver_partial_solve_wit_112_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_112_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_112_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_115_pure_split_goal_1 : solver_partial_solve_wit_115_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_115_pure_split_goal_2 : solver_partial_solve_wit_115_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H (i - 1)) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj1 (HMEM (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_115_pure : solver_partial_solve_wit_115_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_115_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_115_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_118_pure_split_goal_1 : solver_partial_solve_wit_118_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_118_pure_split_goal_2 : solver_partial_solve_wit_118_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H (i - 1)) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj1 (HMEM (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_118_pure : solver_partial_solve_wit_118_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_118_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_118_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_121_pure_split_goal_1 : solver_partial_solve_wit_121_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_121_pure_split_goal_2 : solver_partial_solve_wit_121_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H (i - 1)) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj1 (HMEM (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_121_pure : solver_partial_solve_wit_121_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_121_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_121_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_124_pure_split_goal_1 : solver_partial_solve_wit_124_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_124_pure_split_goal_2 : solver_partial_solve_wit_124_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H (i - 1)) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj1 (HMEM (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_124_pure : solver_partial_solve_wit_124_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_124_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_124_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_127_pure_split_goal_1 : solver_partial_solve_wit_127_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_127_pure_split_goal_2 : solver_partial_solve_wit_127_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H (i - 1)) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj1 (HMEM (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_127_pure : solver_partial_solve_wit_127_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_127_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_127_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_130_pure_split_goal_1 : solver_partial_solve_wit_130_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_130_pure_split_goal_2 : solver_partial_solve_wit_130_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H (i - 1)) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj1 (HMEM (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_130_pure : solver_partial_solve_wit_130_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_130_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_130_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_133_pure_split_goal_1 : solver_partial_solve_wit_133_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_133_pure_split_goal_2 : solver_partial_solve_wit_133_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H (i - 1)) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj1 (HMEM (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_133_pure : solver_partial_solve_wit_133_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_133_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_133_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_136_pure_split_goal_1 : solver_partial_solve_wit_136_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_136_pure_split_goal_2 : solver_partial_solve_wit_136_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H (i - 1)) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj1 (HMEM (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_136_pure : solver_partial_solve_wit_136_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_136_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_136_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_139_pure_split_goal_1 : solver_partial_solve_wit_139_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [HSI _] end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact HSI.
Qed.

Lemma proof_of_solver_partial_solve_wit_139_pure_split_goal_2 : solver_partial_solve_wit_139_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with H : CompressedKeys _ _ _ |- _ => unfold CompressedKeys in H; destruct H as [_ [HMEM _]] end.
  match goal with H : KeyPrefix _ _ _ |- _ => unfold KeyPrefix in H; rewrite (H (i - 1)) by lia end.
  try match goal with H : nvals = uniq |- _ => rewrite <- H end.
  exact (proj1 (HMEM (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_139_pure : solver_partial_solve_wit_139_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_139_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_139_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_142_pure_split_goal_1 : solver_partial_solve_wit_142_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with H : CompressedKeys _ _ _ |- _ => exact (proj1 H) end.
Qed.

Lemma proof_of_solver_partial_solve_wit_142_pure_split_goal_2 : solver_partial_solve_wit_142_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with HK : KeyPrefix _ _ _ |- _ => rewrite (HK (i - 1) ltac:(lia)) end.
  match goal with H : CompressedKeys _ _ _ |- _ =>
    exact (proj1 (proj1 (proj2 H) (i - 1) ltac:(lia))) end.
Qed.







Lemma proof_of_solver_partial_solve_wit_142_pure : solver_partial_solve_wit_142_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_142_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_142_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_145_pure_split_goal_1 : solver_partial_solve_wit_145_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with H : CompressedKeys _ _ _ |- _ => exact (proj1 H) end.
Qed.

Lemma proof_of_solver_partial_solve_wit_145_pure_split_goal_2 : solver_partial_solve_wit_145_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with HK : KeyPrefix _ _ _ |- _ => rewrite (HK (i - 1) ltac:(lia)) end.
  match goal with H : CompressedKeys _ _ _ |- _ =>
    exact (proj1 (proj1 (proj2 H) (i - 1) ltac:(lia))) end.
Qed.







Lemma proof_of_solver_partial_solve_wit_145_pure : solver_partial_solve_wit_145_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_145_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_145_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_148_pure_split_goal_1 : solver_partial_solve_wit_148_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with H : CompressedKeys _ _ _ |- _ => exact (proj1 H) end.
Qed.

Lemma proof_of_solver_partial_solve_wit_148_pure_split_goal_2 : solver_partial_solve_wit_148_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with HK : KeyPrefix _ _ _ |- _ => rewrite (HK (i - 1) ltac:(lia)) end.
  match goal with H : CompressedKeys _ _ _ |- _ =>
    exact (proj1 (proj1 (proj2 H) (i - 1) ltac:(lia))) end.
Qed.







Lemma proof_of_solver_partial_solve_wit_148_pure : solver_partial_solve_wit_148_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_148_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_148_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_151_pure_split_goal_1 : solver_partial_solve_wit_151_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with H : CompressedKeys _ _ _ |- _ => exact (proj1 H) end.
Qed.

Lemma proof_of_solver_partial_solve_wit_151_pure_split_goal_2 : solver_partial_solve_wit_151_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with HK : KeyPrefix _ _ _ |- _ => rewrite (HK (i - 1) ltac:(lia)) end.
  match goal with H : CompressedKeys _ _ _ |- _ =>
    exact (proj1 (proj1 (proj2 H) (i - 1) ltac:(lia))) end.
Qed.







Lemma proof_of_solver_partial_solve_wit_151_pure : solver_partial_solve_wit_151_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_151_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_151_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_154_pure_split_goal_1 : solver_partial_solve_wit_154_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with H : CompressedKeys _ _ _ |- _ => exact (proj1 H) end.
Qed.

Lemma proof_of_solver_partial_solve_wit_154_pure_split_goal_2 : solver_partial_solve_wit_154_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with HK : KeyPrefix _ _ _ |- _ => rewrite (HK (i - 1) ltac:(lia)) end.
  match goal with H : CompressedKeys _ _ _ |- _ =>
    exact (proj1 (proj1 (proj2 H) (i - 1) ltac:(lia))) end.
Qed.







Lemma proof_of_solver_partial_solve_wit_154_pure : solver_partial_solve_wit_154_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_154_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_154_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_157_pure_split_goal_1 : solver_partial_solve_wit_157_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with H : CompressedKeys _ _ _ |- _ => exact (proj1 H) end.
Qed.

Lemma proof_of_solver_partial_solve_wit_157_pure_split_goal_2 : solver_partial_solve_wit_157_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with HK : KeyPrefix _ _ _ |- _ => rewrite (HK (i - 1) ltac:(lia)) end.
  match goal with H : CompressedKeys _ _ _ |- _ =>
    exact (proj1 (proj1 (proj2 H) (i - 1) ltac:(lia))) end.
Qed.







Lemma proof_of_solver_partial_solve_wit_157_pure : solver_partial_solve_wit_157_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_157_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_157_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_160_pure_split_goal_1 : solver_partial_solve_wit_160_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with H : CompressedKeys _ _ _ |- _ => exact (proj1 H) end.
Qed.

Lemma proof_of_solver_partial_solve_wit_160_pure_split_goal_2 : solver_partial_solve_wit_160_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with HK : KeyPrefix _ _ _ |- _ => rewrite (HK (i - 1) ltac:(lia)) end.
  match goal with H : CompressedKeys _ _ _ |- _ =>
    exact (proj1 (proj1 (proj2 H) (i - 1) ltac:(lia))) end.
Qed.







Lemma proof_of_solver_partial_solve_wit_160_pure : solver_partial_solve_wit_160_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_160_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_160_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_163_pure_split_goal_1 : solver_partial_solve_wit_163_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with H : CompressedKeys _ _ _ |- _ => exact (proj1 H) end.
Qed.

Lemma proof_of_solver_partial_solve_wit_163_pure_split_goal_2 : solver_partial_solve_wit_163_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with HK : KeyPrefix _ _ _ |- _ => rewrite (HK (i - 1) ltac:(lia)) end.
  match goal with H : CompressedKeys _ _ _ |- _ =>
    exact (proj1 (proj1 (proj2 H) (i - 1) ltac:(lia))) end.
Qed.







Lemma proof_of_solver_partial_solve_wit_163_pure : solver_partial_solve_wit_163_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_163_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_163_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_166_pure_split_goal_1 : solver_partial_solve_wit_166_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with H : CompressedKeys _ _ _ |- _ => exact (proj1 H) end.
Qed.

Lemma proof_of_solver_partial_solve_wit_166_pure_split_goal_2 : solver_partial_solve_wit_166_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with HK : KeyPrefix _ _ _ |- _ => rewrite (HK (i - 1) ltac:(lia)) end.
  match goal with H : CompressedKeys _ _ _ |- _ =>
    exact (proj1 (proj1 (proj2 H) (i - 1) ltac:(lia))) end.
Qed.







Lemma proof_of_solver_partial_solve_wit_166_pure : solver_partial_solve_wit_166_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_166_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_166_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_169_pure_split_goal_1 : solver_partial_solve_wit_169_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with H : CompressedKeys _ _ _ |- _ => exact (proj1 H) end.
Qed.

Lemma proof_of_solver_partial_solve_wit_169_pure_split_goal_2 : solver_partial_solve_wit_169_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with HK : KeyPrefix _ _ _ |- _ => rewrite (HK (i - 1) ltac:(lia)) end.
  match goal with H : CompressedKeys _ _ _ |- _ =>
    exact (proj1 (proj1 (proj2 H) (i - 1) ltac:(lia))) end.
Qed.







Lemma proof_of_solver_partial_solve_wit_169_pure : solver_partial_solve_wit_169_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_169_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_169_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_172_pure_split_goal_1 : solver_partial_solve_wit_172_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with H : CompressedKeys _ _ _ |- _ => exact (proj1 H) end.
Qed.

Lemma proof_of_solver_partial_solve_wit_172_pure_split_goal_2 : solver_partial_solve_wit_172_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace uniq with nvals by lia.
  match goal with HK : KeyPrefix _ _ _ |- _ => rewrite (HK (i - 1) ltac:(lia)) end.
  match goal with H : CompressedKeys _ _ _ |- _ =>
    exact (proj1 (proj1 (proj2 H) (i - 1) ltac:(lia))) end.
Qed.







Lemma proof_of_solver_partial_solve_wit_172_pure : solver_partial_solve_wit_172_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_172_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_172_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_175_pure_split_goal_1 : solver_partial_solve_wit_175_pure_split_goal_1.
Abort.

Lemma proof_of_solver_partial_solve_wit_175_pure_split_goal_2 : solver_partial_solve_wit_175_pure_split_goal_2.
Abort.







Lemma proof_of_solver_partial_solve_wit_175_pure : solver_partial_solve_wit_175_pure.
Proof.
  LLM_pre_process ltac:(assumption || lia || int_auto).
  repeat split_pures.
  all: dump_pre_spatial; try assumption; try lia.
  all: try solve [pose proof (PreH44 (i - 1) ltac:(lia)) as Hc; lia].
  all: try solve [exact (proj1 PreH46)].
  all: destruct PreH46 as [_ [Hmem _]];
       rewrite PreH43 by lia;
       apply (proj1 (Hmem (i - 1) ltac:(lia))).
Qed.

Lemma proof_of_solver_partial_solve_wit_178_pure_split_goal_1 : solver_partial_solve_wit_178_pure_split_goal_1.
Abort.

Lemma proof_of_solver_partial_solve_wit_178_pure_split_goal_2 : solver_partial_solve_wit_178_pure_split_goal_2.
Abort.







Lemma proof_of_solver_partial_solve_wit_178_pure : solver_partial_solve_wit_178_pure.
Proof.
  LLM_pre_process ltac:(assumption || lia || int_auto).
  repeat split_pures.
  all: dump_pre_spatial; try assumption; try lia.
  all: try solve [pose proof (PreH44 (i - 1) ltac:(lia)) as Hc; lia].
  all: try solve [exact (proj1 PreH46)].
  all: destruct PreH46 as [_ [Hmem _]];
       rewrite PreH43 by lia;
       apply (proj1 (Hmem (i - 1) ltac:(lia))).
Qed.

Lemma proof_of_solver_partial_solve_wit_181_pure_split_goal_1 : solver_partial_solve_wit_181_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [Hinc [_ _]]
  end.
  replace uniq with nvals by lia.
  exact Hinc.
Qed.

Lemma proof_of_solver_partial_solve_wit_181_pure_split_goal_2 : solver_partial_solve_wit_181_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [_ [Hmem _]]
  end.
  match goal with
  | H : KeyPrefix _ _ _ |- _ => rewrite H by lia
  end.
  replace uniq with nvals by lia.
  apply (proj1 (Hmem (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_181_pure : solver_partial_solve_wit_181_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_181_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_181_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_184_pure_split_goal_1 : solver_partial_solve_wit_184_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [Hinc [_ _]]
  end.
  replace uniq with nvals by lia.
  exact Hinc.
Qed.

Lemma proof_of_solver_partial_solve_wit_184_pure_split_goal_2 : solver_partial_solve_wit_184_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [_ [Hmem _]]
  end.
  match goal with
  | H : KeyPrefix _ _ _ |- _ => rewrite H by lia
  end.
  replace uniq with nvals by lia.
  apply (proj1 (Hmem (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_184_pure : solver_partial_solve_wit_184_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_184_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_184_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_187_pure_split_goal_1 : solver_partial_solve_wit_187_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [Hinc [_ _]]
  end.
  replace uniq with nvals by lia.
  exact Hinc.
Qed.

Lemma proof_of_solver_partial_solve_wit_187_pure_split_goal_2 : solver_partial_solve_wit_187_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [_ [Hmem _]]
  end.
  match goal with
  | H : KeyPrefix _ _ _ |- _ => rewrite H by lia
  end.
  replace uniq with nvals by lia.
  apply (proj1 (Hmem (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_187_pure : solver_partial_solve_wit_187_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_187_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_187_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_190_pure_split_goal_1 : solver_partial_solve_wit_190_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [Hinc [_ _]]
  end.
  replace uniq with nvals by lia.
  exact Hinc.
Qed.

Lemma proof_of_solver_partial_solve_wit_190_pure_split_goal_2 : solver_partial_solve_wit_190_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [_ [Hmem _]]
  end.
  match goal with
  | H : KeyPrefix _ _ _ |- _ => rewrite H by lia
  end.
  replace uniq with nvals by lia.
  apply (proj1 (Hmem (i - 1) ltac:(lia))).
Qed.







Lemma proof_of_solver_partial_solve_wit_190_pure : solver_partial_solve_wit_190_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_190_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_190_pure_split_goal_2.
Qed.
