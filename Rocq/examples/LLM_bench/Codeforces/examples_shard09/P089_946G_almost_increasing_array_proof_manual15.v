From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Local Open Scope sac.



Lemma proof_of_solver_partial_solve_wit_193_pure_split_goal_1 : solver_partial_solve_wit_193_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [Hinc [_ _]]
  end.
  replace uniq with nvals by lia.
  exact Hinc.
Qed.

Lemma proof_of_solver_partial_solve_wit_193_pure_split_goal_2 : solver_partial_solve_wit_193_pure_split_goal_2.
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







Lemma proof_of_solver_partial_solve_wit_193_pure : solver_partial_solve_wit_193_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_193_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_193_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_196_pure_split_goal_1 : solver_partial_solve_wit_196_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [Hinc [_ _]]
  end.
  replace uniq with nvals by lia.
  exact Hinc.
Qed.

Lemma proof_of_solver_partial_solve_wit_196_pure_split_goal_2 : solver_partial_solve_wit_196_pure_split_goal_2.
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







Lemma proof_of_solver_partial_solve_wit_196_pure : solver_partial_solve_wit_196_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_196_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_196_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_199_pure_split_goal_1 : solver_partial_solve_wit_199_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [Hinc [_ _]]
  end.
  replace uniq with nvals by lia.
  exact Hinc.
Qed.

Lemma proof_of_solver_partial_solve_wit_199_pure_split_goal_2 : solver_partial_solve_wit_199_pure_split_goal_2.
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







Lemma proof_of_solver_partial_solve_wit_199_pure : solver_partial_solve_wit_199_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_199_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_199_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_202_pure_split_goal_1 : solver_partial_solve_wit_202_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | H : CompressedKeys _ _ _ |- _ => destruct H as [Hinc [_ _]]
  end.
  replace uniq with nvals by lia.
  exact Hinc.
Qed.

Lemma proof_of_solver_partial_solve_wit_202_pure_split_goal_2 : solver_partial_solve_wit_202_pure_split_goal_2.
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







Lemma proof_of_solver_partial_solve_wit_202_pure : solver_partial_solve_wit_202_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_202_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_202_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_204_pure_split_goal_1 : solver_partial_solve_wit_204_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_204_pure_split_goal_2 : solver_partial_solve_wit_204_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_204_pure_split_goal_3 : solver_partial_solve_wit_204_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  repeat match goal with
  | H : forall r : Z, (0 <= r /\ r < nvals + 1) -> _ |- _ =>
      pose proof (H k ltac:(lia)); clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_204_pure : solver_partial_solve_wit_204_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_204_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_204_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_204_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_205_pure_split_goal_1 : solver_partial_solve_wit_205_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_205_pure_split_goal_2 : solver_partial_solve_wit_205_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_205_pure_split_goal_3 : solver_partial_solve_wit_205_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k [Hk1 Hk2].
  repeat match goal with
  | H : forall k0 : Z, (0 <= k0 /\ k0 < nvals + 1) -> _ |- _ =>
      let Hb := fresh "Hbit" in pose proof (H k ltac:(lia)) as Hb; clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_205_pure : solver_partial_solve_wit_205_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_205_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_205_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_205_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_206_pure_split_goal_1 : solver_partial_solve_wit_206_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_206_pure_split_goal_2 : solver_partial_solve_wit_206_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_206_pure_split_goal_3 : solver_partial_solve_wit_206_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  repeat match goal with
  | H : forall r : Z, (0 <= r /\ r < nvals + 1) -> _ |- _ =>
      pose proof (H k ltac:(lia)); clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_206_pure : solver_partial_solve_wit_206_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_206_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_206_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_206_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_207_pure_split_goal_1 : solver_partial_solve_wit_207_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_207_pure_split_goal_2 : solver_partial_solve_wit_207_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_207_pure_split_goal_3 : solver_partial_solve_wit_207_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k [Hk1 Hk2].
  repeat match goal with
  | H : forall k0 : Z, (0 <= k0 /\ k0 < nvals + 1) -> _ |- _ =>
      let Hb := fresh "Hbit" in pose proof (H k ltac:(lia)) as Hb; clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_207_pure : solver_partial_solve_wit_207_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_207_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_207_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_207_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_208_pure_split_goal_1 : solver_partial_solve_wit_208_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_208_pure_split_goal_2 : solver_partial_solve_wit_208_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_208_pure_split_goal_3 : solver_partial_solve_wit_208_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  repeat match goal with
  | H : forall r : Z, (0 <= r /\ r < nvals + 1) -> _ |- _ =>
      pose proof (H k ltac:(lia)); clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_208_pure : solver_partial_solve_wit_208_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_208_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_208_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_208_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_209_pure_split_goal_1 : solver_partial_solve_wit_209_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_209_pure_split_goal_2 : solver_partial_solve_wit_209_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_209_pure_split_goal_3 : solver_partial_solve_wit_209_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k [Hk1 Hk2].
  repeat match goal with
  | H : forall k0 : Z, (0 <= k0 /\ k0 < nvals + 1) -> _ |- _ =>
      let Hb := fresh "Hbit" in pose proof (H k ltac:(lia)) as Hb; clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_209_pure : solver_partial_solve_wit_209_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_209_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_209_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_209_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_210_pure_split_goal_1 : solver_partial_solve_wit_210_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_210_pure_split_goal_2 : solver_partial_solve_wit_210_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_210_pure_split_goal_3 : solver_partial_solve_wit_210_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  repeat match goal with
  | H : forall r : Z, (0 <= r /\ r < nvals + 1) -> _ |- _ =>
      pose proof (H k ltac:(lia)); clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_210_pure : solver_partial_solve_wit_210_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_210_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_210_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_210_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_211_pure_split_goal_1 : solver_partial_solve_wit_211_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_211_pure_split_goal_2 : solver_partial_solve_wit_211_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_211_pure_split_goal_3 : solver_partial_solve_wit_211_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k [Hk1 Hk2].
  repeat match goal with
  | H : forall k0 : Z, (0 <= k0 /\ k0 < nvals + 1) -> _ |- _ =>
      let Hb := fresh "Hbit" in pose proof (H k ltac:(lia)) as Hb; clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_211_pure : solver_partial_solve_wit_211_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_211_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_211_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_211_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_212_pure_split_goal_1 : solver_partial_solve_wit_212_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_212_pure_split_goal_2 : solver_partial_solve_wit_212_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_212_pure_split_goal_3 : solver_partial_solve_wit_212_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  repeat match goal with
  | H : forall r : Z, (0 <= r /\ r < nvals + 1) -> _ |- _ =>
      pose proof (H k ltac:(lia)); clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_212_pure : solver_partial_solve_wit_212_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_212_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_212_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_212_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_213_pure_split_goal_1 : solver_partial_solve_wit_213_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_213_pure_split_goal_2 : solver_partial_solve_wit_213_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_213_pure_split_goal_3 : solver_partial_solve_wit_213_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k [Hk1 Hk2].
  repeat match goal with
  | H : forall k0 : Z, (0 <= k0 /\ k0 < nvals + 1) -> _ |- _ =>
      let Hb := fresh "Hbit" in pose proof (H k ltac:(lia)) as Hb; clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_213_pure : solver_partial_solve_wit_213_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_213_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_213_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_213_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_214_pure_split_goal_1 : solver_partial_solve_wit_214_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_214_pure_split_goal_2 : solver_partial_solve_wit_214_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> _ |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hb
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_214_pure_split_goal_3 : solver_partial_solve_wit_214_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  repeat match goal with
  | H : forall r : Z, (0 <= r /\ r < nvals + 1) -> _ |- _ =>
      pose proof (H k ltac:(lia)); clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_214_pure : solver_partial_solve_wit_214_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_214_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_214_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_214_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_215_pure_split_goal_1 : solver_partial_solve_wit_215_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_215_pure_split_goal_2 : solver_partial_solve_wit_215_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  match goal with
  | H : forall k : Z, (0 <= k /\ k < i) -> (1 <= Znth k dp0_l 0 /\ Znth k dp0_l 0 <= n) |- _ =>
      pose proof (H (i - 1) ltac:(lia)) as Hdp
  end.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_215_pure_split_goal_3 : solver_partial_solve_wit_215_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k [Hk1 Hk2].
  repeat match goal with
  | H : forall k0 : Z, (0 <= k0 /\ k0 < nvals + 1) -> _ |- _ =>
      let Hb := fresh "Hbit" in pose proof (H k ltac:(lia)) as Hb; clear H
  end.
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_215_pure : solver_partial_solve_wit_215_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_215_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_215_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_215_pure_split_goal_3.
Qed.
