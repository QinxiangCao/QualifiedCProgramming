From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_lib.
Local Open Scope sac.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_manual3.



Lemma proof_of_solver_safety_wit_20_split_goal_1 : solver_safety_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hshb.
  destruct (rem5_quot5_spec__solver_safety_cand_a (j - Znth i sh 0)) as [_ Hr].
  lia.
Qed.

Lemma proof_of_solver_safety_wit_20_split_goal_2 : solver_safety_wit_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hshb.
  destruct (rem5_quot5_spec__solver_safety_cand_a (j - Znth i sh 0)) as [_ Hr].
  lia.
Qed.

Lemma proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_20_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_20_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_27_split_goal_1 : solver_safety_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH24 i ltac:(lia)) as Hshb.
  destruct (rem5_quot5_spec__solver_safety_cand_a (j - Znth i sh 0)) as [_ Hr].
  lia.
Qed.

Lemma proof_of_solver_safety_wit_27_split_goal_2 : solver_safety_wit_27_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH24 i ltac:(lia)) as Hshb.
  destruct (rem5_quot5_spec__solver_safety_cand_a (j - Znth i sh 0)) as [_ Hr].
  lia.
Qed.

Lemma proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_27_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_27_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_33_split_goal_1 : solver_safety_wit_33_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hshb.
  pose proof (rem5_shift_bound__solver_safety_cand_a (j - Znth i sh 0)) as Hm.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_33_split_goal_2 : solver_safety_wit_33_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hshb.
  pose proof (rem5_shift_bound__solver_safety_cand_a (j - Znth i sh 0)) as Hm.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_33_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_33_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_34_split_goal_1 : solver_safety_wit_34_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH24 i ltac:(lia)) as Hshb.
  pose proof (rem5_shift_bound__solver_safety_cand_a (j - Znth i sh 0)) as Hm.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_34_split_goal_2 : solver_safety_wit_34_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH24 i ltac:(lia)) as Hshb.
  pose proof (rem5_shift_bound__solver_safety_cand_a (j - Znth i sh 0)) as Hm.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_34_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_34_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_35_split_goal_1 : solver_safety_wit_35_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hshb.
  pose proof (rem5_shift_bound__solver_safety_cand_a (j - Znth i sh 0)) as Hm.
  destruct (rem5_quot5_spec__solver_safety_cand_a
              (Znth i sh 0 + Z.rem (Z.rem (j - Znth i sh 0) 5 + 5) 5 - j))
    as [Hqr Hqb].
  assert (Hq : 0 <= Z.quot (Znth i sh 0 + Z.rem (Z.rem (j - Znth i sh 0) 5 + 5) 5 - j) 5
               <= 600000002) by lia.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_35_split_goal_2 : solver_safety_wit_35_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hshb.
  pose proof (rem5_shift_bound__solver_safety_cand_a (j - Znth i sh 0)) as Hm.
  destruct (rem5_quot5_spec__solver_safety_cand_a
              (Znth i sh 0 + Z.rem (Z.rem (j - Znth i sh 0) 5 + 5) 5 - j))
    as [Hqr Hqb].
  assert (Hq : 0 <= Z.quot (Znth i sh 0 + Z.rem (Z.rem (j - Znth i sh 0) 5 + 5) 5 - j) 5
               <= 600000002) by lia.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_35_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_35_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_36_split_goal_1 : solver_safety_wit_36_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH25; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_36_split_goal_2 : solver_safety_wit_36_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH25; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_36_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_36_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_39_split_goal_1 : solver_safety_wit_39_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_39_split_goal_2 : solver_safety_wit_39_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_39_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_39_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_41_split_goal_1 : solver_safety_wit_41_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH24; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_41_split_goal_2 : solver_safety_wit_41_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH24; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_41_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_41_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_42_split_goal_1 : solver_safety_wit_42_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH24; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_42_split_goal_2 : solver_safety_wit_42_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH24; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_42_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_42_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_45_split_goal_1 : solver_safety_wit_45_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_45_split_goal_2 : solver_safety_wit_45_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_45 : solver_safety_wit_45.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_45_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_45_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_57_split_goal_1 : solver_safety_wit_57_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_57_split_goal_2 : solver_safety_wit_57_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_57 : solver_safety_wit_57.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_57_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_57_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_58_split_goal_1 : solver_safety_wit_58_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_58_split_goal_2 : solver_safety_wit_58_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_58 : solver_safety_wit_58.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_58_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_58_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_59_split_goal_1 : solver_safety_wit_59_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_59_split_goal_2 : solver_safety_wit_59_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_59 : solver_safety_wit_59.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_59_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_59_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_63_split_goal_1 : solver_safety_wit_63_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_63_split_goal_2 : solver_safety_wit_63_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_63 : solver_safety_wit_63.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_63_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_63_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_64_split_goal_1 : solver_safety_wit_64_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_64_split_goal_2 : solver_safety_wit_64_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_64 : solver_safety_wit_64.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_64_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_64_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_65_split_goal_1 : solver_safety_wit_65_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_65_split_goal_2 : solver_safety_wit_65_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hst : 1000000000 <= Znth i st 0 <= 3000000004).
  { match goal with
    | H : forall q : Z, 0 <= q < _ -> (1000000000 <= Znth q st 0 <= _ /\ _) /\ _ |- _ =>
        destruct (H i ltac:(lia)) as [[? ?] ?]
    end. lia. }
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_a k W j (Znth i st 0)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_65 : solver_safety_wit_65.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_65_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_65_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_69_split_goal_1 : solver_safety_wit_69_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH33 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_69_split_goal_2 : solver_safety_wit_69_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH33 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_69 : solver_safety_wit_69.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_69_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_69_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_70_split_goal_1 : solver_safety_wit_70_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH33 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_70_split_goal_2 : solver_safety_wit_70_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH33 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_70 : solver_safety_wit_70.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_70_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_70_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_71_split_goal_1 : solver_safety_wit_71_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH33 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_71_split_goal_2 : solver_safety_wit_71_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH33 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_71 : solver_safety_wit_71.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_71_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_71_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_75_split_goal_1 : solver_safety_wit_75_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH35 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_75_split_goal_2 : solver_safety_wit_75_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH35 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_75 : solver_safety_wit_75.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_75_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_75_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_76_split_goal_1 : solver_safety_wit_76_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH35 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_76_split_goal_2 : solver_safety_wit_76_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH35 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_76 : solver_safety_wit_76.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_76_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_76_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_77_split_goal_1 : solver_safety_wit_77_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH35 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_77_split_goal_2 : solver_safety_wit_77_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH35 i ltac:(lia)) as Hst.
  pose proof (sweep_total_int64_bounds__solver_safety_sweep_b k W j (Znth i st 0) hsum
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_77 : solver_safety_wit_77.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_77_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_77_split_goal_2.
Qed.
