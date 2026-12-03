From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Local Open Scope sac.



Lemma proof_of_solver_partial_solve_wit_216_pure_split_goal_1 : solver_partial_solve_wit_216_pure_split_goal_1.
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

Lemma proof_of_solver_partial_solve_wit_216_pure_split_goal_2 : solver_partial_solve_wit_216_pure_split_goal_2.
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

Lemma proof_of_solver_partial_solve_wit_216_pure_split_goal_3 : solver_partial_solve_wit_216_pure_split_goal_3.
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

Lemma proof_of_solver_partial_solve_wit_216_pure : solver_partial_solve_wit_216_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_216_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_216_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_216_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_217_pure_split_goal_1 : solver_partial_solve_wit_217_pure_split_goal_1.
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

Lemma proof_of_solver_partial_solve_wit_217_pure_split_goal_2 : solver_partial_solve_wit_217_pure_split_goal_2.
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

Lemma proof_of_solver_partial_solve_wit_217_pure_split_goal_3 : solver_partial_solve_wit_217_pure_split_goal_3.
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

Lemma proof_of_solver_partial_solve_wit_217_pure : solver_partial_solve_wit_217_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_217_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_217_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_217_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_218_pure_split_goal_1 : solver_partial_solve_wit_218_pure_split_goal_1.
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

Lemma proof_of_solver_partial_solve_wit_218_pure_split_goal_2 : solver_partial_solve_wit_218_pure_split_goal_2.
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

Lemma proof_of_solver_partial_solve_wit_218_pure_split_goal_3 : solver_partial_solve_wit_218_pure_split_goal_3.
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

Lemma proof_of_solver_partial_solve_wit_218_pure : solver_partial_solve_wit_218_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_218_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_218_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_218_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_219_pure_split_goal_1 : solver_partial_solve_wit_219_pure_split_goal_1.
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

Lemma proof_of_solver_partial_solve_wit_219_pure_split_goal_2 : solver_partial_solve_wit_219_pure_split_goal_2.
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

Lemma proof_of_solver_partial_solve_wit_219_pure_split_goal_3 : solver_partial_solve_wit_219_pure_split_goal_3.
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

Lemma proof_of_solver_partial_solve_wit_219_pure : solver_partial_solve_wit_219_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_219_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_219_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_219_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_220_pure_split_goal_1 : solver_partial_solve_wit_220_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH81 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_220_pure_split_goal_2 : solver_partial_solve_wit_220_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH81 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_220_pure_split_goal_3 : solver_partial_solve_wit_220_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(
    intros k Hk; pose proof (PreH72 k ltac:(lia)) as Hb; tauto).
Qed.

Lemma proof_of_solver_partial_solve_wit_220_pure : solver_partial_solve_wit_220_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_220_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_220_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_220_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_221_pure_split_goal_1 : solver_partial_solve_wit_221_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH81 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_221_pure_split_goal_2 : solver_partial_solve_wit_221_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH81 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_221_pure_split_goal_3 : solver_partial_solve_wit_221_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct (PreH72 k ltac:(lia)) as [[_ Hlo] Hhi].
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_221_pure : solver_partial_solve_wit_221_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_221_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_221_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_221_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_222_pure_split_goal_1 : solver_partial_solve_wit_222_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH81 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_222_pure_split_goal_2 : solver_partial_solve_wit_222_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH81 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_222_pure_split_goal_3 : solver_partial_solve_wit_222_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(
    intros k Hk; pose proof (PreH72 k ltac:(lia)) as Hb; tauto).
Qed.

Lemma proof_of_solver_partial_solve_wit_222_pure : solver_partial_solve_wit_222_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_222_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_222_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_222_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_223_pure_split_goal_1 : solver_partial_solve_wit_223_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH81 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_223_pure_split_goal_2 : solver_partial_solve_wit_223_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH81 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_223_pure_split_goal_3 : solver_partial_solve_wit_223_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct (PreH72 k ltac:(lia)) as [[_ Hlo] Hhi].
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_223_pure : solver_partial_solve_wit_223_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_223_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_223_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_223_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_224_pure_split_goal_1 : solver_partial_solve_wit_224_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH81 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_224_pure_split_goal_2 : solver_partial_solve_wit_224_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH81 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_224_pure_split_goal_3 : solver_partial_solve_wit_224_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(
    intros k Hk; pose proof (PreH72 k ltac:(lia)) as Hb; tauto).
Qed.

Lemma proof_of_solver_partial_solve_wit_224_pure : solver_partial_solve_wit_224_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_224_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_224_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_224_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_225_pure_split_goal_1 : solver_partial_solve_wit_225_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH81 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_225_pure_split_goal_2 : solver_partial_solve_wit_225_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH81 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_225_pure_split_goal_3 : solver_partial_solve_wit_225_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct (PreH72 k ltac:(lia)) as [[_ Hlo] Hhi].
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_225_pure : solver_partial_solve_wit_225_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_225_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_225_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_225_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_226_pure_split_goal_1 : solver_partial_solve_wit_226_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH81 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_226_pure_split_goal_2 : solver_partial_solve_wit_226_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH81 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_226_pure_split_goal_3 : solver_partial_solve_wit_226_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(
    intros k Hk; pose proof (PreH72 k ltac:(lia)) as Hb; tauto).
Qed.

Lemma proof_of_solver_partial_solve_wit_226_pure : solver_partial_solve_wit_226_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_226_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_226_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_226_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_227_pure_split_goal_1 : solver_partial_solve_wit_227_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH79 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_227_pure_split_goal_2 : solver_partial_solve_wit_227_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH79 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_227_pure_split_goal_3 : solver_partial_solve_wit_227_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct (PreH70 k ltac:(lia)) as [[_ Hlo] Hhi].
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_227_pure : solver_partial_solve_wit_227_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_227_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_227_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_227_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_228_pure_split_goal_1 : solver_partial_solve_wit_228_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH83 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_228_pure_split_goal_2 : solver_partial_solve_wit_228_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH83 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_228_pure_split_goal_3 : solver_partial_solve_wit_228_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(
    intros k Hk; pose proof (PreH74 k ltac:(lia)) as Hb; tauto).
Qed.

Lemma proof_of_solver_partial_solve_wit_228_pure : solver_partial_solve_wit_228_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_228_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_228_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_228_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_229_pure_split_goal_1 : solver_partial_solve_wit_229_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH83 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_229_pure_split_goal_2 : solver_partial_solve_wit_229_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH83 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_229_pure_split_goal_3 : solver_partial_solve_wit_229_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct (PreH74 k ltac:(lia)) as [[_ Hlo] Hhi].
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_229_pure : solver_partial_solve_wit_229_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_229_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_229_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_229_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_230_pure_split_goal_1 : solver_partial_solve_wit_230_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH83 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_230_pure_split_goal_2 : solver_partial_solve_wit_230_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH83 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_230_pure_split_goal_3 : solver_partial_solve_wit_230_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(
    intros k Hk; pose proof (PreH74 k ltac:(lia)) as Hb; tauto).
Qed.

Lemma proof_of_solver_partial_solve_wit_230_pure : solver_partial_solve_wit_230_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_230_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_230_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_230_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_231_pure_split_goal_1 : solver_partial_solve_wit_231_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH83 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_231_pure_split_goal_2 : solver_partial_solve_wit_231_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH83 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_231_pure_split_goal_3 : solver_partial_solve_wit_231_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct (PreH74 k ltac:(lia)) as [[_ Hlo] Hhi].
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_231_pure : solver_partial_solve_wit_231_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_231_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_231_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_231_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_232_pure_split_goal_1 : solver_partial_solve_wit_232_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH83 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_232_pure_split_goal_2 : solver_partial_solve_wit_232_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH83 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_232_pure_split_goal_3 : solver_partial_solve_wit_232_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(
    intros k Hk; pose proof (PreH74 k ltac:(lia)) as Hb; tauto).
Qed.

Lemma proof_of_solver_partial_solve_wit_232_pure : solver_partial_solve_wit_232_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_232_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_232_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_232_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_233_pure_split_goal_1 : solver_partial_solve_wit_233_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH83 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_233_pure_split_goal_2 : solver_partial_solve_wit_233_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH83 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_233_pure_split_goal_3 : solver_partial_solve_wit_233_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct (PreH74 k ltac:(lia)) as [[_ Hlo] Hhi].
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_233_pure : solver_partial_solve_wit_233_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_233_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_233_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_233_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_234_pure_split_goal_1 : solver_partial_solve_wit_234_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH83 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_234_pure_split_goal_2 : solver_partial_solve_wit_234_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(
    rewrite Znth_replace_Znth_Diff by lia;
    pose proof (PreH83 (i - 1) ltac:(lia)); lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_234_pure_split_goal_3 : solver_partial_solve_wit_234_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(
    intros k Hk; pose proof (PreH74 k ltac:(lia)) as Hb; tauto).
Qed.

Lemma proof_of_solver_partial_solve_wit_234_pure : solver_partial_solve_wit_234_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_234_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_234_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_234_pure_split_goal_3.
Qed.

Lemma proof_of_solver_partial_solve_wit_235_pure_split_goal_1 : solver_partial_solve_wit_235_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH81 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_235_pure_split_goal_2 : solver_partial_solve_wit_235_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Znth_replace_Znth_Diff by lia.
  specialize (PreH81 (i - 1) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_235_pure_split_goal_3 : solver_partial_solve_wit_235_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct (PreH72 k ltac:(lia)) as [[_ Hlo] Hhi].
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_235_pure : solver_partial_solve_wit_235_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_235_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_235_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_235_pure_split_goal_3.
Qed.
