From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_lib.
Local Open Scope sac.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_manual3.



Lemma proof_of_solver_safety_wit_21_split_goal_1 : solver_safety_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hshb.
  destruct (rem5_quot5_spec__solver_safety_cand_a (j - Znth i sh 0)) as [_ Hr].
  lia.
Qed.

Lemma proof_of_solver_safety_wit_21_split_goal_2 : solver_safety_wit_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hshb.
  destruct (rem5_quot5_spec__solver_safety_cand_a (j - Znth i sh 0)) as [_ Hr].
  lia.
Qed.

Lemma proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_21_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_21_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_28_split_goal_1 : solver_safety_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH24 i ltac:(lia)) as Hshb.
  destruct (rem5_quot5_spec__solver_safety_cand_a (j - Znth i sh 0)) as [_ Hr].
  lia.
Qed.

Lemma proof_of_solver_safety_wit_28_split_goal_2 : solver_safety_wit_28_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH24 i ltac:(lia)) as Hshb.
  destruct (rem5_quot5_spec__solver_safety_cand_a (j - Znth i sh 0)) as [_ Hr].
  lia.
Qed.

Lemma proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_28_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_28_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_34_split_goal_1 : solver_safety_wit_34_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hshb.
  pose proof (rem5_shift_bound__solver_safety_cand_a (j - Znth i sh 0)) as Hm.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_34_split_goal_2 : solver_safety_wit_34_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH25 i ltac:(lia)) as Hshb.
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
  pose proof (PreH24 i ltac:(lia)) as Hshb.
  pose proof (rem5_shift_bound__solver_safety_cand_a (j - Znth i sh 0)) as Hm.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_35_split_goal_2 : solver_safety_wit_35_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (PreH24 i ltac:(lia)) as Hshb.
  pose proof (rem5_shift_bound__solver_safety_cand_a (j - Znth i sh 0)) as Hm.
  lia.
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
  pose proof (PreH25 i ltac:(lia)) as Hshb.
  pose proof (rem5_shift_bound__solver_safety_cand_a (j - Znth i sh 0)) as Hm.
  destruct (rem5_quot5_spec__solver_safety_cand_a
              (Znth i sh 0 + Z.rem (Z.rem (j - Znth i sh 0) 5 + 5) 5 - j))
    as [Hqr Hqb].
  assert (Hq : 0 <= Z.quot (Znth i sh 0 + Z.rem (Z.rem (j - Znth i sh 0) 5 + 5) 5 - j) 5
               <= 600000002) by lia.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_36_split_goal_2 : solver_safety_wit_36_split_goal_2.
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

Lemma proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_36_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_36_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_37_split_goal_1 : solver_safety_wit_37_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH25; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_37_split_goal_2 : solver_safety_wit_37_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH25; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_37_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_37_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_40_split_goal_1 : solver_safety_wit_40_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_40_split_goal_2 : solver_safety_wit_40_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_40_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_40_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_42_split_goal_1 : solver_safety_wit_42_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH24; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_42_split_goal_2 : solver_safety_wit_42_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH24; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_42_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_42_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_43_split_goal_1 : solver_safety_wit_43_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH24; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_43_split_goal_2 : solver_safety_wit_43_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hsh : 1000000000 <= Znth i sh 0 <= 3000000000) by (apply PreH24; lia).
  pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j Hsh (conj PreH14 PreH15)) as Hq.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_43 : solver_safety_wit_43.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_43_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_43_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_46_split_goal_1 : solver_safety_wit_46_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_46_split_goal_2 : solver_safety_wit_46_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (rem5_shift_bounds__solver_safety_cand_b (j - Znth i sh 0)) as Hr.
  nia.
Qed.

Lemma proof_of_solver_safety_wit_46 : solver_safety_wit_46.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_46_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_46_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_60_split_goal_1 : solver_safety_wit_60_split_goal_1.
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

Lemma proof_of_solver_safety_wit_60_split_goal_2 : solver_safety_wit_60_split_goal_2.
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

Lemma proof_of_solver_safety_wit_60 : solver_safety_wit_60.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_60_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_60_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_61_split_goal_1 : solver_safety_wit_61_split_goal_1.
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

Lemma proof_of_solver_safety_wit_61_split_goal_2 : solver_safety_wit_61_split_goal_2.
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

Lemma proof_of_solver_safety_wit_61 : solver_safety_wit_61.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_61_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_61_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_62_split_goal_1 : solver_safety_wit_62_split_goal_1.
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

Lemma proof_of_solver_safety_wit_62_split_goal_2 : solver_safety_wit_62_split_goal_2.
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

Lemma proof_of_solver_safety_wit_62 : solver_safety_wit_62.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_62_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_62_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_66_split_goal_1 : solver_safety_wit_66_split_goal_1.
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

Lemma proof_of_solver_safety_wit_66_split_goal_2 : solver_safety_wit_66_split_goal_2.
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

Lemma proof_of_solver_safety_wit_66 : solver_safety_wit_66.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_66_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_66_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_67_split_goal_1 : solver_safety_wit_67_split_goal_1.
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

Lemma proof_of_solver_safety_wit_67_split_goal_2 : solver_safety_wit_67_split_goal_2.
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

Lemma proof_of_solver_safety_wit_67 : solver_safety_wit_67.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_67_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_67_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_68_split_goal_1 : solver_safety_wit_68_split_goal_1.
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

Lemma proof_of_solver_safety_wit_68_split_goal_2 : solver_safety_wit_68_split_goal_2.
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

Lemma proof_of_solver_safety_wit_68 : solver_safety_wit_68.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_68_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_68_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_72_split_goal_1 : solver_safety_wit_72_split_goal_1.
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

Lemma proof_of_solver_safety_wit_72_split_goal_2 : solver_safety_wit_72_split_goal_2.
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

Lemma proof_of_solver_safety_wit_72 : solver_safety_wit_72.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_72_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_72_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_73_split_goal_1 : solver_safety_wit_73_split_goal_1.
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

Lemma proof_of_solver_safety_wit_73_split_goal_2 : solver_safety_wit_73_split_goal_2.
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

Lemma proof_of_solver_safety_wit_73 : solver_safety_wit_73.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_73_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_73_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_74_split_goal_1 : solver_safety_wit_74_split_goal_1.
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

Lemma proof_of_solver_safety_wit_74_split_goal_2 : solver_safety_wit_74_split_goal_2.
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

Lemma proof_of_solver_safety_wit_74 : solver_safety_wit_74.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_74_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_74_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_78_split_goal_1 : solver_safety_wit_78_split_goal_1.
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

Lemma proof_of_solver_safety_wit_78_split_goal_2 : solver_safety_wit_78_split_goal_2.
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

Lemma proof_of_solver_safety_wit_78 : solver_safety_wit_78.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_78_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_78_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_79_split_goal_1 : solver_safety_wit_79_split_goal_1.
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

Lemma proof_of_solver_safety_wit_79_split_goal_2 : solver_safety_wit_79_split_goal_2.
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

Lemma proof_of_solver_safety_wit_79 : solver_safety_wit_79.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_79_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_79_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_80_split_goal_1 : solver_safety_wit_80_split_goal_1.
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

Lemma proof_of_solver_safety_wit_80_split_goal_2 : solver_safety_wit_80_split_goal_2.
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

Lemma proof_of_solver_safety_wit_80 : solver_safety_wit_80.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_80_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_80_split_goal_2.
Qed.
