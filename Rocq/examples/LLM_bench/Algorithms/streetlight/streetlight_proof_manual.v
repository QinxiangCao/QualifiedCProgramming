From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.streetlight Require Import streetlight_goal.
From SimpleC.EE.LLM_bench.Algorithms.streetlight Require Import streetlight_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.streetlight.streetlight_lib.
Local Open Scope sac.

Lemma proof_of_solve_safety_wit_14_split_goal_1 : solve_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) PreH15 i ltac:(lia)).
  pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) PreH16 i ltac:(lia)).
  pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) PreH17 i ltac:(lia)).
  pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) PreH18 i ltac:(lia)).
  rewrite Z.sub_0_r. int_auto.
Qed.

Lemma proof_of_solve_safety_wit_14_split_goal_2 : solve_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) PreH15 i ltac:(lia)).
  pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) PreH16 i ltac:(lia)).
  pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) PreH17 i ltac:(lia)).
  pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) PreH18 i ltac:(lia)).
  rewrite Z.sub_0_r. int_auto.
Qed.

Lemma proof_of_solve_safety_wit_14 : solve_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_40_split_goal_1 : solve_safety_wit_40_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solve_safety_wit_40_split_goal_2 : solve_safety_wit_40_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solve_safety_wit_40 : solve_safety_wit_40.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_40_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_40_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_41_split_goal_1 : solve_safety_wit_41_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solve_safety_wit_41_split_goal_2 : solve_safety_wit_41_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solve_safety_wit_41 : solve_safety_wit_41.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_41_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_41_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_43_split_goal_1 : solve_safety_wit_43_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  nia.
Qed.

Lemma proof_of_solve_safety_wit_43_split_goal_2 : solve_safety_wit_43_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  nia.
Qed.

Lemma proof_of_solve_safety_wit_43 : solve_safety_wit_43.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_43_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_43_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_44_split_goal_1 : solve_safety_wit_44_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  nia.
Qed.

Lemma proof_of_solve_safety_wit_44_split_goal_2 : solve_safety_wit_44_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  nia.
Qed.

Lemma proof_of_solve_safety_wit_44 : solve_safety_wit_44.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_44_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_44_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_53_split_goal_1 : solve_safety_wit_53_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound left ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound left ltac:(lia)) end.
  nia.
Qed.

Lemma proof_of_solve_safety_wit_53_split_goal_2 : solve_safety_wit_53_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound left ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound left ltac:(lia)) end.
  nia.
Qed.

Lemma proof_of_solve_safety_wit_53 : solve_safety_wit_53.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_53_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_53_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_54_split_goal_1 : solve_safety_wit_54_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound left ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound left ltac:(lia)) end.
  nia.
Qed.

Lemma proof_of_solve_safety_wit_54_split_goal_2 : solve_safety_wit_54_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound ((left + len - 1) + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 5000) prefix_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound left ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound left ltac:(lia)) end.
  nia.
Qed.

Lemma proof_of_solve_safety_wit_54 : solve_safety_wit_54.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_54_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_54_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_55_split_goal_1 : solve_safety_wit_55_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound left ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound left ltac:(lia)) end.
  nia.
Qed.

Lemma proof_of_solve_safety_wit_55_split_goal_2 : solve_safety_wit_55_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound (left + 1) ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.le 0) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hbound left ltac:(lia)) end.
  lazymatch goal with Hbound : Forall (Z.ge 8000) pos_l |- _ =>
    pose proof (proj1 (MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hbound left ltac:(lia)) end.
  nia.
Qed.

Lemma proof_of_solve_safety_wit_55 : solve_safety_wit_55.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_55_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_55_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_66_split_goal_1 : solve_safety_wit_66_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_66_split_goal_2 : solve_safety_wit_66_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_66 : solve_safety_wit_66.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_66_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_66_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_67_split_goal_1 : solve_safety_wit_67_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_67_split_goal_2 : solve_safety_wit_67_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_67 : solve_safety_wit_67.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_67_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_67_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_68_split_goal_1 : solve_safety_wit_68_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_68_split_goal_2 : solve_safety_wit_68_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_68 : solve_safety_wit_68.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_68_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_68_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_69_split_goal_1 : solve_safety_wit_69_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_69_split_goal_2 : solve_safety_wit_69_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_69 : solve_safety_wit_69.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_69_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_69_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_70_split_goal_1 : solve_safety_wit_70_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_70_split_goal_2 : solve_safety_wit_70_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_70 : solve_safety_wit_70.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_70_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_70_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_71_split_goal_1 : solve_safety_wit_71_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_71_split_goal_2 : solve_safety_wit_71_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  assert (Hprefix : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hlo.
    pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) ltac:(assumption) k ltac:(lia)) as Hhi.
    lia. }
  pose proof (Hpos left ltac:(lia)) as Hlpos.
  pose proof (Hpos (left + len - 1) ltac:(lia)) as Hrpos.
  pose proof (Hprefix (left + len - 1 + 1) ltac:(lia)) as Hrprefix.
  pose proof (Hprefix (left + 1) ltac:(lia)) as Hlprefix.
  assert (Hlen : len <= 50) by lia.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - PreH1 PreH2 Hlen Htotal Hlpos Hrpos Hlprefix Hrprefix.
  timeout 15 nia.
Qed.

Lemma proof_of_solve_safety_wit_71 : solve_safety_wit_71.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_71_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_71_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_83_split_goal_1 : solve_safety_wit_83_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  assert (Hpr : 0 <= Znth right prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi right ltac:(lia)); lia end. }
  assert (Hpl : 0 <= Znth left prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi left ltac:(lia)); lia end. }
  assert (Hxr : 0 <= Znth right pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi right ltac:(lia)); lia end. }
  assert (Hxl : 0 <= Znth left pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi left ltac:(lia)); lia end. }
  try int_auto.
  all: nia.
Qed.

Lemma proof_of_solve_safety_wit_83_split_goal_2 : solve_safety_wit_83_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  assert (Hpr : 0 <= Znth right prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi right ltac:(lia)); lia end. }
  assert (Hpl : 0 <= Znth left prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi left ltac:(lia)); lia end. }
  assert (Hxr : 0 <= Znth right pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi right ltac:(lia)); lia end. }
  assert (Hxl : 0 <= Znth left pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi left ltac:(lia)); lia end. }
  try int_auto.
  all: nia.
Qed.

Lemma proof_of_solve_safety_wit_83 : solve_safety_wit_83.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_83_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_83_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_84_split_goal_1 : solve_safety_wit_84_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  assert (Hpr : 0 <= Znth right prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi right ltac:(lia)); lia end. }
  assert (Hpl : 0 <= Znth left prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi left ltac:(lia)); lia end. }
  assert (Hxr : 0 <= Znth right pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi right ltac:(lia)); lia end. }
  assert (Hxl : 0 <= Znth left pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi left ltac:(lia)); lia end. }
  try int_auto.
  all: nia.
Qed.

Lemma proof_of_solve_safety_wit_84_split_goal_2 : solve_safety_wit_84_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  assert (Hpr : 0 <= Znth right prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi right ltac:(lia)); lia end. }
  assert (Hpl : 0 <= Znth left prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi left ltac:(lia)); lia end. }
  assert (Hxr : 0 <= Znth right pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi right ltac:(lia)); lia end. }
  assert (Hxl : 0 <= Znth left pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi left ltac:(lia)); lia end. }
  try int_auto.
  all: nia.
Qed.

Lemma proof_of_solve_safety_wit_84 : solve_safety_wit_84.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_84_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_84_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_89_split_goal_1 : solve_safety_wit_89_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  assert (Hpr : 0 <= Znth right prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi right ltac:(lia)); lia end. }
  assert (Hpl : 0 <= Znth left prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi left ltac:(lia)); lia end. }
  assert (Hxr : 0 <= Znth right pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi right ltac:(lia)); lia end. }
  assert (Hxl : 0 <= Znth left pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi left ltac:(lia)); lia end. }
  try int_auto.
  all: nia.
Qed.

Lemma proof_of_solve_safety_wit_89_split_goal_2 : solve_safety_wit_89_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  assert (Hpr : 0 <= Znth right prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi right ltac:(lia)); lia end. }
  assert (Hpl : 0 <= Znth left prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi left ltac:(lia)); lia end. }
  assert (Hxr : 0 <= Znth right pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi right ltac:(lia)); lia end. }
  assert (Hxl : 0 <= Znth left pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi left ltac:(lia)); lia end. }
  try int_auto.
  all: nia.
Qed.

Lemma proof_of_solve_safety_wit_89 : solve_safety_wit_89.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_89_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_89_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_90_split_goal_1 : solve_safety_wit_90_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  assert (Hpr : 0 <= Znth right prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi right ltac:(lia)); lia end. }
  assert (Hpl : 0 <= Znth left prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi left ltac:(lia)); lia end. }
  assert (Hxr : 0 <= Znth right pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi right ltac:(lia)); lia end. }
  assert (Hxl : 0 <= Znth left pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi left ltac:(lia)); lia end. }
  clear -Hpr Hpl Hxr Hxl PreH21 PreH22.
  nia.
Qed.

Lemma proof_of_solve_safety_wit_90_split_goal_2 : solve_safety_wit_90_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  assert (Hpr : 0 <= Znth right prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi right ltac:(lia)); lia end. }
  assert (Hpl : 0 <= Znth left prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi left ltac:(lia)); lia end. }
  assert (Hxr : 0 <= Znth right pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi right ltac:(lia)); lia end. }
  assert (Hxl : 0 <= Znth left pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi left ltac:(lia)); lia end. }
  try int_auto.
  all: nia.
Qed.

Lemma proof_of_solve_safety_wit_90 : solve_safety_wit_90.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_90_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_90_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_91_split_goal_1 : solve_safety_wit_91_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  assert (Hpr : 0 <= Znth right prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi right ltac:(lia)); lia end. }
  assert (Hpl : 0 <= Znth left prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi left ltac:(lia)); lia end. }
  assert (Hxr : 0 <= Znth right pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi right ltac:(lia)); lia end. }
  assert (Hxl : 0 <= Znth left pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi left ltac:(lia)); lia end. }
  try int_auto.
  all: nia.
Qed.

Lemma proof_of_solve_safety_wit_91_split_goal_2 : solve_safety_wit_91_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  assert (Hpr : 0 <= Znth right prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi right ltac:(lia)); lia end. }
  assert (Hpl : 0 <= Znth left prefix_l 0 <= 5000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) prefix_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi left ltac:(lia)); lia end. }
  assert (Hxr : 0 <= Znth right pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi right ltac:(lia)); lia end. }
  assert (Hxl : 0 <= Znth left pos_l 0 <= 8000).
  { split.
    - match goal with Hlo : Forall (Z.le 0) pos_l |- _ =>
        apply (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo); lia end.
    - match goal with Hhi : Forall (Z.ge 8000) pos_l |- _ =>
        pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi left ltac:(lia)); lia end. }
  try int_auto.
  all: nia.
Qed.

Lemma proof_of_solve_safety_wit_91 : solve_safety_wit_91.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_91_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_91_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_100_split_goal_1 : solve_safety_wit_100_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  assert (HS : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) prefix_l, Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HS right ltac:(lia)) as Hprefix_right.
  pose proof (HS left ltac:(lia)) as Hprefix_left.
  assert (Htotal : 1 <= total <= 5000) by lia.
  assert (Hprev : 0 <= Znth (right - 1) (Znth left right_table inhabitant) 0 <= 1920000000) by lia.
  clear - Hright Hprevious Hprefix_right Hprefix_left Htotal Hprev.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_100_split_goal_2 : solve_safety_wit_100_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  assert (HS : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) prefix_l, Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HS right ltac:(lia)) as Hprefix_right.
  pose proof (HS left ltac:(lia)) as Hprefix_left.
  assert (Htotal : 1 <= total <= 5000) by lia.
  assert (Hprev : 0 <= Znth (right - 1) (Znth left right_table inhabitant) 0 <= 1920000000) by lia.
  clear - Hright Hprevious Hprefix_right Hprefix_left Htotal Hprev.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_100 : solve_safety_wit_100.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_100_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_100_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_101_split_goal_1 : solve_safety_wit_101_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  assert (HS : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) prefix_l, Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HS right ltac:(lia)) as Hprefix_right.
  pose proof (HS left ltac:(lia)) as Hprefix_left.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - Hright Hprevious Hprefix_right Hprefix_left Htotal.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_101_split_goal_2 : solve_safety_wit_101_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  assert (HS : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) prefix_l, Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HS right ltac:(lia)) as Hprefix_right.
  pose proof (HS left ltac:(lia)) as Hprefix_left.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - Hright Hprevious Hprefix_right Hprefix_left Htotal.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_101 : solve_safety_wit_101.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_101_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_101_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_102_split_goal_1 : solve_safety_wit_102_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  clear - Hright Hprevious.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_102_split_goal_2 : solve_safety_wit_102_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  clear - Hright Hprevious.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_102 : solve_safety_wit_102.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_102_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_102_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_105_split_goal_1 : solve_safety_wit_105_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  assert (HS : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) prefix_l, Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HS right ltac:(lia)) as Hprefix_right.
  pose proof (HS left ltac:(lia)) as Hprefix_left.
  assert (Htotal : 1 <= total <= 5000) by lia.
  assert (Hprev : 0 <= Znth (right - 1) (Znth left right_table inhabitant) 0 <= 1920000000) by lia.
  clear - Hright Hprevious Hprefix_right Hprefix_left Htotal Hprev.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_105_split_goal_2 : solve_safety_wit_105_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  assert (HS : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) prefix_l, Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HS right ltac:(lia)) as Hprefix_right.
  pose proof (HS left ltac:(lia)) as Hprefix_left.
  assert (Htotal : 1 <= total <= 5000) by lia.
  assert (Hprev : 0 <= Znth (right - 1) (Znth left right_table inhabitant) 0 <= 1920000000) by lia.
  clear - Hright Hprevious Hprefix_right Hprefix_left Htotal Hprev.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_105 : solve_safety_wit_105.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_105_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_105_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_106_split_goal_1 : solve_safety_wit_106_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  assert (HS : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) prefix_l, Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HS right ltac:(lia)) as Hprefix_right.
  pose proof (HS left ltac:(lia)) as Hprefix_left.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - Hright Hprevious Hprefix_right Hprefix_left Htotal.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_106_split_goal_2 : solve_safety_wit_106_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  assert (HS : forall k, 0 <= k <= n -> 0 <= Znth k prefix_l 0 <= 5000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) prefix_l, Hhi : Forall (Z.ge 5000) prefix_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 prefix_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 5000) 0 prefix_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HS right ltac:(lia)) as Hprefix_right.
  pose proof (HS left ltac:(lia)) as Hprefix_left.
  assert (Htotal : 1 <= total <= 5000) by lia.
  clear - Hright Hprevious Hprefix_right Hprefix_left Htotal.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_106 : solve_safety_wit_106.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_106_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_106_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_107_split_goal_1 : solve_safety_wit_107_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  clear - Hright Hprevious.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_107_split_goal_2 : solve_safety_wit_107_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (HP : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    match goal with
    | Hlo : Forall (Z.le 0) pos_l, Hhi : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.le 0) 0 pos_l) Hlo k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (Z.ge 8000) 0 pos_l) Hhi k ltac:(lia))
    end. lia. }
  pose proof (HP right ltac:(lia)) as Hright.
  pose proof (HP (right - 1) ltac:(lia)) as Hprevious.
  clear - Hright Hprevious.
  int_auto; nia.
Qed.

Lemma proof_of_solve_safety_wit_107 : solve_safety_wit_107.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_107_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_107_split_goal_2.
Qed.



Lemma proof_of_solve_entail_wit_3 : solve_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hflat_rec : forall (count : nat) x lo m l,
    0 <= m ->
    IntArray.seg x (lo*m) ((lo+Z.of_nat count)*m) l |--
    EX rows, “ Zlength rows = Z.of_nat count /\ Forall (fun row => Zlength row = m) rows ” &&
      store_array_rec (IntArray2.row_store m) x lo (lo+Z.of_nat count) rows).
  {
    induction count as [|count IH]; intros x lo m l Hm.
    - simpl. replace (lo+0) with lo by lia.
      prop_apply_p (IntArray.seg_Zlength x (lo*m) (lo*m) l). Intros_p Hlen.
      assert (l=nil) by (apply Zlength_nil_inv; lia). subst l.
      rewrite IntArray.seg_empty. Intros.
      Exists (@nil (list Z)). simpl.
      split_pure_spatial; [cancel | split_pures; dump_pre_spatial; repeat constructor].

    - rewrite Nat2Z.inj_succ.
      replace (lo+Z.succ (Z.of_nat count)) with ((lo+1)+Z.of_nat count) by lia.
      sep_apply_l_atomic (IntArray.seg_split_to_seg x (lo*m) ((lo+1)*m)
        (((lo+1)+Z.of_nat count)*m) l ltac:(split; nia)).
      sep_apply_l_atomic (IH x (lo+1) m (sublist ((lo+1)*m-lo*m)
        (((lo+1)+Z.of_nat count)*m-lo*m) l) Hm).
      Intros rows. match goal with H : Zlength rows = _ /\ _ |- _ => rename H into Hrows end.
      sep_apply_l_atomic (IntArray.seg_to_full x (lo*m) ((lo+1)*m)
        (sublist 0 ((lo+1)*m-lo*m) l)).
      replace ((lo+1)*m-lo*m) with m by ring.
      prop_apply_p (IntArray.full_Zlength (x+lo*m*sizeof(INT)) m (sublist 0 m l)).
      Intros_p Hlen.
      Exists ((sublist 0 m l)::rows).
      rewrite Zlength_cons. simpl store_array_rec.
      unfold IntArray2.row_store, IntArray2.row_addr.
      split_pure_spatial; [unfold IntArray2.ElemArray.full, IntArray.full; cancel |].
      split_pures; dump_pre_spatial; destruct Hrows as [Hrowslen Hrowsforall].
      split; [lia | constructor; assumption].
  }
  assert (Hflat : forall x local_n m l, 0<=local_n -> 0<=m ->
    IntArray.full x (local_n*m) l |-- EX rows,
      “ Zlength rows=local_n /\ Forall (fun row => Zlength row=m) rows ” && IntArray2.full x local_n m rows).
  {
    intros x local_n m l Hn Hm.
    sep_apply_l_atomic (IntArray.full_to_seg x (local_n*m) l).
    replace 0 with (0*m) at 1 by ring.
    replace (local_n*m) with ((0+Z.of_nat (Z.to_nat local_n))*m) by (rewrite Z2Nat.id by lia; ring).
    sep_apply_l_atomic (Hflat_rec (Z.to_nat local_n) x 0 m l Hm).
    Intros rows. match goal with H : Zlength rows = _ /\ _ |- _ => rename H into Hrows end. Exists rows.
    unfold IntArray2.full, store_array.
    rewrite Z2Nat.id in * by lia. replace (0+local_n) with local_n by lia.
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; tauto].
  }
  assert (k=n*n) by lia. subst k.
  sep_apply_l_atomic (IntArray.seg_to_full (&("dp_l")) 0 (n*n) dp_l_flat).
  sep_apply_l_atomic (IntArray.seg_to_full (&("dp_r")) 0 (n*n) dp_r_flat).
  rewrite !Z.mul_0_l, !Z.add_0_r, !Z.sub_0_r.
  sep_apply_l_atomic (Hflat (&("dp_l")) n n dp_l_flat ltac:(lia) ltac:(lia)).
  Intros lrows.
  sep_apply_l_atomic (Hflat (&("dp_r")) n n dp_r_flat ltac:(lia) ltac:(lia)).
  Intros rrows.
  assert (Hposlo : Forall (Z.le 0) pos_l).
  { eapply Forall_impl; [|exact PreH10]. intros x Hx. lia. }
  assert (Hposhi : Forall (Z.ge 8000) pos_l).
  { eapply Forall_impl; [|exact PreH11]. intros x Hx. lia. }
  Exists (0 :: nil) lrows rrows.
  sep_apply_l_atomic (IntArray.undef_seg_split_to_undef_seg (&("pre")) 1 (n+1) 51 ltac:(lia)).
  split_pure_spatial.
  - sep_apply_r_atomic (IntArray.seg_single (&("pre")) 0 0).
    rewrite ?Z.mul_0_l, ?Z.add_0_r.
    cancel (IntArray.full pos n pos_l).
    cancel (IntArray.full power n power_l).
    cancel ((&("pre")) # Int |-> 0).
    cancel (IntArray.undef_seg (&("pre")) 1 (n+1)).
    cancel (IntArray2.full (&("dp_l")) n n lrows).
    cancel (IntArray2.full (&("dp_r")) n n rrows).
    cancel (IntArray.undef_seg (&("pre")) (n+1) 51).
    cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500).
    cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    + constructor; [lia | constructor].
    + constructor; [lia | constructor].
    + apply streetlight_prefix_public. apply streetlight_prefix_zero_progress__prefix_setup.
Qed.

Lemma proof_of_solve_entail_wit_4_split_goal_1 : solve_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_solve_entail_wit_4_split_goal_2 : solve_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.sub_0_r.
  pose proof (streetlight_prefix_extend__prefix_setup power_l prefix_l i
    ltac:(lia) ltac:(lia) (proj2 (streetlight_prefix_equiv _ _ _) (conj PreH20 PreH19))) as Hext.
  apply streetlight_prefix_equiv in Hext.
  destruct Hext as [Hlen Hprefix].
exact Hprefix.
Qed.

Lemma proof_of_solve_entail_wit_4_split_goal_3 : solve_entail_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.sub_0_r.
  pose proof (streetlight_prefix_extend__prefix_setup power_l prefix_l i
    ltac:(lia) ltac:(lia) (proj2 (streetlight_prefix_equiv _ _ _) (conj PreH20 PreH19))) as Hext.
  apply streetlight_prefix_equiv in Hext.
  destruct Hext as [Hlen Hprefix].
  pose proof (streetlight_prefix_Forall_bounds power_l _ (i+1)
    ltac:(lia) ltac:(lia) PreH15 PreH16 Hlen Hprefix) as Hb.
  tauto.
Qed.

Lemma proof_of_solve_entail_wit_4_split_goal_4 : solve_entail_wit_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.sub_0_r.
  pose proof (streetlight_prefix_extend__prefix_setup power_l prefix_l i
    ltac:(lia) ltac:(lia) (proj2 (streetlight_prefix_equiv _ _ _) (conj PreH20 PreH19))) as Hext.
  apply streetlight_prefix_equiv in Hext.
  destruct Hext as [Hlen Hprefix].
  pose proof (streetlight_prefix_Forall_bounds power_l _ (i+1)
    ltac:(lia) ltac:(lia) PreH15 PreH16 Hlen Hprefix) as Hb.
  tauto.
Qed.

Lemma proof_of_solve_entail_wit_4 : solve_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_solve_entail_wit_4_split_goal_3.
  - Goal_apply proof_of_solve_entail_wit_4_split_goal_4.
Qed.

Lemma proof_of_solve_entail_wit_5_split_goal_1 : solve_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_solve_entail_wit_5_split_goal_2 : solve_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_solve_entail_wit_5_split_goal_3 : solve_entail_wit_5_split_goal_3.
Proof. Abort.

Lemma proof_of_solve_entail_wit_5_split_goal_4 : solve_entail_wit_5_split_goal_4.
Proof. Abort.

Lemma proof_of_solve_entail_wit_5_split_goal_5 : solve_entail_wit_5_split_goal_5.
Proof. Abort.

Lemma proof_of_solve_entail_wit_5_split_goal_6 : solve_entail_wit_5_split_goal_6.
Proof. Abort.

Lemma proof_of_solve_entail_wit_5_split_goal_7 : solve_entail_wit_5_split_goal_7.
Proof. Abort.

Lemma proof_of_solve_entail_wit_5_split_goal_8 : solve_entail_wit_5_split_goal_8.
Proof. Abort.

Lemma proof_of_solve_entail_wit_5_split_goal_9 : solve_entail_wit_5_split_goal_9.
Proof. Abort.

Lemma proof_of_solve_entail_wit_5_split_goal_10 : solve_entail_wit_5_split_goal_10.
Proof. Abort.



Lemma proof_of_solve_entail_wit_5 : solve_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia. subst i.
  assert (Htable_shape : forall base table,
    IntArray2.full base n n table |-- “ StreetlightTableShape table n ”).
  {
    intros base table.
    unfold derivable1, coq_prop. intros state Hfull.
    apply streetlight_table_shape_from_full__prefix_setup.
    - exact (derivable1_imp _ _ state
        (IntArray2.full_Zlength base n n table) Hfull).
    - intros row Hrow.
      pose proof (derivable1_imp _ _ state
        (IntArray2.full_split_to_missing_i base row n n table Hrow) Hfull) as Hsplit.
      unfold sepcon in Hsplit.
      destruct Hsplit as (row_state & rest_state & Hjoin & Hrowfull & Hrest).
      exact (derivable1_imp _ _ row_state
        (IntArray2.ElemArray.full_Zlength (IntArray2.row_addr base n row)
          n (Znth row table nil)) Hrowfull).
  }
  prop_apply_p (Htable_shape (&("dp_l")) dp_l_init). Intros_p Hl.
  prop_apply_p (Htable_shape (&("dp_r")) dp_r_init). Intros_p Hr.
  pose proof (proj1 (streetlight_shape_Forall _ _) Hl) as [Hll Hlf].
  pose proof (proj1 (streetlight_shape_Forall _ _) Hr) as [Hrl Hrf].
  assert (Hpositive : 1 <= Znth n prefix_l 0).
  { eapply streetlight_prefix_total_positive__prefix_setup; [lia | eassumption | |].
    - intros k Hk. apply (proj1 (MonotonicList.Forall_Znth _ 0 _) PreH15). lia.
    - apply streetlight_prefix_equiv. auto. }
  pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) PreH18 n ltac:(lia)) as Hupper.
  rewrite Z.sub_0_r.
  Exists prefix_l dp_l_init dp_r_init.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_to_full (&("pre")) 0 (n+1) prefix_l).
    rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
    cancel (IntArray.full pos n pos_l).
    cancel (IntArray.full power n power_l).
    cancel (IntArray.full (&("pre")) (n+1) prefix_l).
    cancel (IntArray2.full (&("dp_l")) n n dp_l_init).
    cancel (IntArray2.full (&("dp_r")) n n dp_r_init).
    cancel (IntArray.undef_seg (&("pre")) (n+1) 51).
    cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500).
    cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + apply streetlight_inf_rows_public; [lia |].
      apply streetlight_inf_rows_zero__prefix_setup. exact Hl.
    + apply streetlight_inf_rows_public; [lia |].
      apply streetlight_inf_rows_zero__prefix_setup. exact Hr.
Qed.

Lemma proof_of_solve_entail_wit_6_split_goal_1 : solve_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StreetlightInfProgress. split; [assumption |].
  change (Forall (eq 2147483647) nil); constructor.
Qed.

Lemma proof_of_solve_entail_wit_6_split_goal_2 : solve_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StreetlightInfProgress. split; [assumption |].
  change (Forall (eq 2147483647) nil); constructor.
Qed.





Lemma proof_of_solve_entail_wit_6 : solve_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_7 : solve_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hleft_shape : StreetlightTableShape left_table n) by
    (apply streetlight_shape_Forall; split; assumption).
  assert (Hleft_inf : StreetlightInfProgressFacts left_table n row col) by
    (apply (proj2 (streetlight_inf_progress_equiv left_table n row col ltac:(lia) ltac:(lia) Hleft_shape)); assumption).
  assert (Hright_shape : StreetlightTableShape right_table n) by
    (apply streetlight_shape_Forall; split; assumption).
  assert (Hright_inf : StreetlightInfProgressFacts right_table n row col) by
    (apply (proj2 (streetlight_inf_progress_equiv right_table n row col ltac:(lia) ltac:(lia) Hright_shape)); assumption).
  subst inf.
  pose proof (streetlight_shape_update left_table n row col 2147483647 inhabitant Hleft_shape ltac:(lia)) as Hleft_nextshape.
  pose proof (proj1 (streetlight_shape_Forall _ _) Hleft_nextshape) as [Hleft_nextlen Hleft_nextrows].
  pose proof (streetlight_inf_progress_store__inf_tables left_table n row col inhabitant ltac:(lia) ltac:(lia) Hleft_inf) as Hleft_nextfacts.
  pose proof (streetlight_inf_progress_public _ n row (col + 1) ltac:(lia) ltac:(lia) Hleft_nextfacts) as Hleft_next.
  pose proof (streetlight_shape_update right_table n row col 2147483647 inhabitant Hright_shape ltac:(lia)) as Hright_nextshape.
  pose proof (proj1 (streetlight_shape_Forall _ _) Hright_nextshape) as [Hright_nextlen Hright_nextrows].
  pose proof (streetlight_inf_progress_store__inf_tables right_table n row col inhabitant ltac:(lia) ltac:(lia) Hright_inf) as Hright_nextfacts.
  pose proof (streetlight_inf_progress_public _ n row (col + 1) ltac:(lia) ltac:(lia) Hright_nextfacts) as Hright_next.
  Exists prefix_l (replace_Znth row (replace_Znth col 2147483647 (Znth row left_table inhabitant)) left_table) (replace_Znth row (replace_Znth col 2147483647 (Znth row right_table inhabitant)) right_table).
  repeat (split_pure_spatial || split_pures).
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  pose proof (IntArray.missing_i_merge_to_full
    ((&("dp_r")) + row * n * sizeof (INT)) col n 2147483647
    (Znth row right_table inhabitant) ltac:(lia))
    as Hright_row_merge.
  simpl in Hright_row_merge.
  assert (Hright_addr :
    (&("dp_r")) + row * n * sizeof (INT) + col * sizeof (INT) =
    (&("dp_r")) + (row * n + col) * sizeof (INT)) by lia.
  rewrite <- Hright_addr.
  sep_apply_l_atomic Hright_row_merge.
  pose proof (IntArray2.missing_i_merge_to_full
    (&("dp_r")) row n n right_table
    (replace_Znth col 2147483647
      (Znth row right_table inhabitant)) ltac:(lia))
    as Hright_table_merge.
  change
    (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_r")) n row) n
      (replace_Znth col 2147483647
        (Znth row right_table inhabitant)))
    with
    (IntArray.full
      ((&("dp_r")) + row * n * 4) n
      (replace_Znth col 2147483647
        (Znth row right_table inhabitant)))
    in Hright_table_merge.
  rewrite sizeof_int.
  sep_apply_l_atomic Hright_table_merge.
  pose proof (IntArray.missing_i_merge_to_full
    ((&("dp_l")) + row * n * sizeof (INT)) col n 2147483647
    (Znth row left_table inhabitant) ltac:(lia))
    as Hleft_row_merge.
  simpl in Hleft_row_merge.
  rewrite sizeof_int in Hleft_row_merge.
  assert (Hleft_addr :
    (&("dp_l")) + row * n * 4 + col * 4 =
    (&("dp_l")) + (row * n + col) * 4) by lia.
  rewrite <- Hleft_addr.
  sep_apply_l_atomic Hleft_row_merge.
  pose proof (IntArray2.missing_i_merge_to_full
    (&("dp_l")) row n n left_table
    (replace_Znth col 2147483647
      (Znth row left_table inhabitant)) ltac:(lia))
    as Hleft_table_merge.
  change
    (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_l")) n row) n
      (replace_Znth col 2147483647
        (Znth row left_table inhabitant)))
    with
    (IntArray.full
      ((&("dp_l")) + row * n * 4) n
      (replace_Znth col 2147483647
        (Znth row left_table inhabitant)))
    in Hleft_table_merge.
  sep_apply_l_atomic Hleft_table_merge.
  repeat match goal with |- ?P ** _ |-- _ => progress (cancel P) end.
  cancel.
Qed.

Lemma proof_of_solve_entail_wit_8_split_goal_1 : solve_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : StreetlightTableShape right_table n) by
    (apply streetlight_shape_Forall; split; assumption).
  apply streetlight_inf_rows_public; [lia |].
  apply (streetlight_inf_progress_close_row__inf_tables right_table n row col); [lia |].
  apply (proj2 (streetlight_inf_progress_equiv right_table n row col ltac:(lia) ltac:(lia) Hshape)); assumption.
Qed.

Lemma proof_of_solve_entail_wit_8_split_goal_2 : solve_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : StreetlightTableShape left_table n) by
    (apply streetlight_shape_Forall; split; assumption).
  apply streetlight_inf_rows_public; [lia |].
  apply (streetlight_inf_progress_close_row__inf_tables left_table n row col); [lia |].
  apply (proj2 (streetlight_inf_progress_equiv left_table n row col ltac:(lia) ltac:(lia) Hshape)); assumption.
Qed.





Lemma proof_of_solve_entail_wit_8 : solve_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_8_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_9 : solve_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hleft_shape : StreetlightTableShape left_table n) by
    (apply streetlight_shape_Forall; split; assumption).
  assert (Hleft_inf : StreetlightInfRowsFacts left_table n row) by
    (apply (proj2 (streetlight_inf_rows_equiv left_table n row ltac:(lia) Hleft_shape)); assumption).
  assert (Hright_shape : StreetlightTableShape right_table n) by
    (apply streetlight_shape_Forall; split; assumption).
  assert (Hright_inf : StreetlightInfRowsFacts right_table n row) by
    (apply (proj2 (streetlight_inf_rows_equiv right_table n row ltac:(lia) Hright_shape)); assumption).
  assert (Hrow : row = n) by lia. subst row.
  pose proof (streetlight_diagonal_base__diagonal_base pos_l power_l left_table right_table n start inhabitant ltac:(lia) Hleft_inf Hright_inf) as [Hlengths [Hpending_right Hpending_left]].
  pose proof (streetlight_lengths_public pos_l power_l _ _ n start 2 ltac:(lia) Hlengths) as Hlengths_public.
  subst inf.
  pose proof (streetlight_shape_update left_table n start start 0 inhabitant Hleft_shape ltac:(lia)) as Hleft_nextshape.
  pose proof (proj1 (streetlight_shape_Forall _ _) Hleft_nextshape) as [Hleft_nextlen Hleft_nextrows].
  pose proof (streetlight_shape_update right_table n start start 0 inhabitant Hright_shape ltac:(lia)) as Hright_nextshape.
  pose proof (proj1 (streetlight_shape_Forall _ _) Hright_nextshape) as [Hright_nextlen Hright_nextrows].
  Exists prefix_l (replace_Znth start (replace_Znth start 0 (Znth start left_table inhabitant)) left_table) (replace_Znth start (replace_Znth start 0 (Znth start right_table inhabitant)) right_table).
  repeat (split_pure_spatial || split_pures).
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
  all: try solve [dump_pre_spatial; intros pending Hpending; apply Hpending_right; lia].
  all: try solve [dump_pre_spatial; intros pending Hpending; apply Hpending_left; lia].
  pose proof (IntArray.missing_i_merge_to_full
    ((&("dp_r")) + start * n * sizeof (INT)) start n 0
    (Znth start right_table inhabitant) ltac:(lia))
    as Hright_row_merge.
  simpl in Hright_row_merge.
  assert (Hright_addr :
    (&("dp_r")) + start * n * sizeof (INT) + start * sizeof (INT) =
    (&("dp_r")) + (start * n + start) * sizeof (INT)) by lia.
  rewrite <- Hright_addr.
  sep_apply_l_atomic Hright_row_merge.
  pose proof (IntArray2.missing_i_merge_to_full
    (&("dp_r")) start n n right_table
    (replace_Znth start 0
      (Znth start right_table inhabitant)) ltac:(lia))
    as Hright_table_merge.
  change
    (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_r")) n start) n
      (replace_Znth start 0
        (Znth start right_table inhabitant)))
    with
    (IntArray.full
      ((&("dp_r")) + start * n * 4) n
      (replace_Znth start 0
        (Znth start right_table inhabitant)))
    in Hright_table_merge.
  rewrite sizeof_int.
  sep_apply_l_atomic Hright_table_merge.
  pose proof (IntArray.missing_i_merge_to_full
    ((&("dp_l")) + start * n * sizeof (INT)) start n 0
    (Znth start left_table inhabitant) ltac:(lia))
    as Hleft_row_merge.
  simpl in Hleft_row_merge.
  rewrite sizeof_int in Hleft_row_merge.
  assert (Hleft_addr :
    (&("dp_l")) + start * n * 4 + start * 4 =
    (&("dp_l")) + (start * n + start) * 4) by lia.
  rewrite <- Hleft_addr.
  sep_apply_l_atomic Hleft_row_merge.
  pose proof (IntArray2.missing_i_merge_to_full
    (&("dp_l")) start n n left_table
    (replace_Znth start 0
      (Znth start left_table inhabitant)) ltac:(lia))
    as Hleft_table_merge.
  change
    (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_l")) n start) n
      (replace_Znth start 0
        (Znth start left_table inhabitant)))
    with
    (IntArray.full
      ((&("dp_l")) + start * n * 4) n
      (replace_Znth start 0
        (Znth start left_table inhabitant)))
    in Hleft_table_merge.
  sep_apply_l_atomic Hleft_table_merge.
  repeat match goal with |- ?P ** _ |-- _ => progress (cancel P) end.
  cancel.
Qed.

Lemma proof_of_solve_entail_wit_10_1_split_goal_1 : solve_entail_wit_10_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst; unfold StreetlightLeftProgress; split; [assumption | intros; lia].
Qed.

Lemma proof_of_solve_entail_wit_10_1_split_goal_2 : solve_entail_wit_10_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.

Lemma proof_of_solve_entail_wit_10_1_split_goal_3 : solve_entail_wit_10_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.











Lemma proof_of_solve_entail_wit_10_1 : solve_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_10_1_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_10_1_split_goal_2.
  - Goal_apply proof_of_solve_entail_wit_10_1_split_goal_3.
Qed.

Lemma proof_of_solve_entail_wit_10_2_split_goal_1 : solve_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst; unfold StreetlightLeftProgress; split; [assumption | intros; lia].
Qed.

Lemma proof_of_solve_entail_wit_10_2_split_goal_2 : solve_entail_wit_10_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.

Lemma proof_of_solve_entail_wit_10_2_split_goal_3 : solve_entail_wit_10_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.











Lemma proof_of_solve_entail_wit_10_2 : solve_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_10_2_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_10_2_split_goal_2.
  - Goal_apply proof_of_solve_entail_wit_10_2_split_goal_3.
Qed.

Lemma proof_of_solve_entail_wit_10_3_split_goal_1 : solve_entail_wit_10_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst; unfold StreetlightLeftProgress; split; [assumption | intros; lia].
Qed.

Lemma proof_of_solve_entail_wit_10_3_split_goal_2 : solve_entail_wit_10_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.

Lemma proof_of_solve_entail_wit_10_3_split_goal_3 : solve_entail_wit_10_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.











Lemma proof_of_solve_entail_wit_10_3 : solve_entail_wit_10_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_10_3_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_10_3_split_goal_2.
  - Goal_apply proof_of_solve_entail_wit_10_3_split_goal_3.
Qed.

Lemma proof_of_solve_entail_wit_10_4_split_goal_1 : solve_entail_wit_10_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: subst; unfold StreetlightLeftProgress; split; [assumption | intros; lia].
Qed.

Lemma proof_of_solve_entail_wit_10_4_split_goal_2 : solve_entail_wit_10_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.

Lemma proof_of_solve_entail_wit_10_4_split_goal_3 : solve_entail_wit_10_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.











Lemma proof_of_solve_entail_wit_10_4 : solve_entail_wit_10_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_10_4_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_10_4_split_goal_2.
  - Goal_apply proof_of_solve_entail_wit_10_4_split_goal_3.
Qed.

Lemma proof_of_solve_entail_wit_11_split_goal_1 : solve_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.

Lemma proof_of_solve_entail_wit_11_split_goal_2 : solve_entail_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.

Lemma proof_of_solve_entail_wit_11_split_goal_3 : solve_entail_wit_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: lia.
Qed.

Lemma proof_of_solve_entail_wit_11 : solve_entail_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_11_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_11_split_goal_2.
  - Goal_apply proof_of_solve_entail_wit_11_split_goal_3.
Qed.

Lemma proof_of_solve_entail_wit_12_split_goal_1 : solve_entail_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH41 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH42 k ltac:(lia)). lia. }
  assert (Hpow : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH44 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH45 k ltac:(lia)). lia. }
  assert (Hlshape : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hrshape : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply streetlight_prefix_equiv. auto. }
  assert (Hprogress : StreetlightLeftProgressFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_left_equiv pos_l power_l left_table right_table n start len left ltac:(lia) Hlshape Hrshape)). exact PreH52. }
  pose proof (streetlight_previous_left_entry_bounds__left_predecessor
    pos_l power_l prefix_l left_table right_table inhabitant
    n total start len left inf
    PreH39 PreH40 PreH22 PreH32 Hpos PreH43 Hpow
    PreH3 PreH2 PreH5 PreH6 PreH29 PreH20 Hprefix Hprogress PreH1) as Hb.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_12_split_goal_2 : solve_entail_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH41 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH42 k ltac:(lia)). lia. }
  assert (Hpow : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH44 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH45 k ltac:(lia)). lia. }
  assert (Hlshape : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hrshape : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply streetlight_prefix_equiv. auto. }
  assert (Hprogress : StreetlightLeftProgressFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_left_equiv pos_l power_l left_table right_table n start len left ltac:(lia) Hlshape Hrshape)). exact PreH52. }
  pose proof (streetlight_previous_left_entry_bounds__left_predecessor
    pos_l power_l prefix_l left_table right_table inhabitant
    n total start len left inf
    PreH39 PreH40 PreH22 PreH32 Hpos PreH43 Hpow
    PreH3 PreH2 PreH5 PreH6 PreH29 PreH20 Hprefix Hprogress PreH1) as Hb.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_12 : solve_entail_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_12_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_12_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_13_split_goal_1 : solve_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (streetlight_candidate_bounds__left_candidates power_l pos_l prefix_l
    n total left len (left+1)
    (Znth (left+len-1) (Znth (left+1) left_table inhabitant) 0)) as Hbounds.
  assert (Hresult : 0 <= Znth (left+len-1) (Znth (left+1) left_table inhabitant) 0 +
    (Znth (left+1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) /\
    Znth (left+len-1) (Znth (left+1) left_table inhabitant) 0 +
    (Znth (left+1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) <=
    (len-1)*40000000) by (apply Hbounds; try assumption; lia).
  exact (proj2 Hresult).
Qed.

Lemma proof_of_solve_entail_wit_13_split_goal_2 : solve_entail_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (streetlight_candidate_bounds__left_candidates power_l pos_l prefix_l
    n total left len (left+1)
    (Znth (left+len-1) (Znth (left+1) left_table inhabitant) 0)) as Hbounds.
  assert (Hresult : 0 <= Znth (left+len-1) (Znth (left+1) left_table inhabitant) 0 +
    (Znth (left+1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) /\
    Znth (left+len-1) (Znth (left+1) left_table inhabitant) 0 +
    (Znth (left+1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) <=
    (len-1)*40000000) by (apply Hbounds; try assumption; lia).
  exact (proj1 Hresult).
Qed.

Lemma proof_of_solve_entail_wit_13 : solve_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_13_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_13_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_14_1_split_goal_1 : solve_entail_wit_14_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH46 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH47 k ltac:(lia)). lia. }
  assert (Hpow : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH49 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH50 k ltac:(lia)). lia. }
  assert (Hlshape : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hrshape : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply streetlight_prefix_equiv. auto. }
  assert (Hprogress : StreetlightLeftProgressFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_left_equiv pos_l power_l left_table right_table n start len left ltac:(lia) Hlshape Hrshape)). exact PreH57. }
  pose proof (streetlight_right_predecessor_bounds__left_best_a
    pos_l power_l prefix_l left_table right_table inhabitant
    n start len left total inf
    PreH44 PreH45 Hpos PreH48 Hpow
    PreH27 PreH37 Hprefix Hprogress
    PreH8 PreH7 PreH10 PreH11 PreH25 PreH1) as Hb.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_14_1_split_goal_2 : solve_entail_wit_14_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH46 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH47 k ltac:(lia)). lia. }
  assert (Hpow : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH49 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH50 k ltac:(lia)). lia. }
  assert (Hlshape : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hrshape : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply streetlight_prefix_equiv. auto. }
  assert (Hprogress : StreetlightLeftProgressFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_left_equiv pos_l power_l left_table right_table n start len left ltac:(lia) Hlshape Hrshape)). exact PreH57. }
  pose proof (streetlight_right_predecessor_bounds__left_best_a
    pos_l power_l prefix_l left_table right_table inhabitant
    n start len left total inf
    PreH44 PreH45 Hpos PreH48 Hpow
    PreH27 PreH37 Hprefix Hprogress
    PreH8 PreH7 PreH10 PreH11 PreH25 PreH1) as Hb.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_14_1 : solve_entail_wit_14_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_14_1_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_14_1_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_14_2_split_goal_1 : solve_entail_wit_14_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH42 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH43 k ltac:(lia)). lia. }
  assert (Hpow : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH45 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH46 k ltac:(lia)). lia. }
  assert (Hlshape : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hrshape : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply streetlight_prefix_equiv. auto. }
  assert (Hprogress : StreetlightLeftProgressFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_left_equiv pos_l power_l left_table right_table n start len left ltac:(lia) Hlshape Hrshape)). exact PreH53. }
  pose proof (streetlight_right_predecessor_bounds__left_best_a
    pos_l power_l prefix_l left_table right_table inhabitant
    n start len left total inf
    PreH40 PreH41 Hpos PreH44 Hpow
    PreH23 PreH33 Hprefix Hprogress
    PreH4 PreH3 PreH6 PreH7 PreH21 PreH1) as Hb.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_14_2_split_goal_2 : solve_entail_wit_14_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpos : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH42 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH43 k ltac:(lia)). lia. }
  assert (Hpow : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH45 k ltac:(lia)).
     pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH46 k ltac:(lia)). lia. }
  assert (Hlshape : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hrshape : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall. auto. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply streetlight_prefix_equiv. auto. }
  assert (Hprogress : StreetlightLeftProgressFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_left_equiv pos_l power_l left_table right_table n start len left ltac:(lia) Hlshape Hrshape)). exact PreH53. }
  pose proof (streetlight_right_predecessor_bounds__left_best_a
    pos_l power_l prefix_l left_table right_table inhabitant
    n start len left total inf
    PreH40 PreH41 Hpos PreH44 Hpow
    PreH23 PreH33 Hprefix Hprogress
    PreH4 PreH3 PreH6 PreH7 PreH21 PreH1) as Hb.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_14_2 : solve_entail_wit_14_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_14_2_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_14_2_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_15_1_split_goal_1 : solve_entail_wit_15_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (streetlight_candidate_bounds__left_candidates power_l pos_l prefix_l
    n total left len (left+len-1)
    (Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0)) as Hbounds.
  assert (Hresult : 0 <= Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0 +
    (Znth (left+len-1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) /\
    Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0 +
    (Znth (left+len-1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) <=
    (len-1)*40000000) by (apply Hbounds; try assumption; lia).
  exact (proj2 Hresult).
Qed.

Lemma proof_of_solve_entail_wit_15_1_split_goal_2 : solve_entail_wit_15_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (streetlight_candidate_bounds__left_candidates power_l pos_l prefix_l
    n total left len (left+len-1)
    (Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0)) as Hbounds.
  assert (Hresult : 0 <= Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0 +
    (Znth (left+len-1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) /\
    Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0 +
    (Znth (left+len-1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) <=
    (len-1)*40000000) by (apply Hbounds; try assumption; lia).
  exact (proj1 Hresult).
Qed.

Lemma proof_of_solve_entail_wit_15_1 : solve_entail_wit_15_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_15_1_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_15_1_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_15_2_split_goal_1 : solve_entail_wit_15_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (streetlight_candidate_bounds__left_candidates power_l pos_l prefix_l
    n total left len (left+len-1)
    (Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0)) as Hbounds.
  assert (Hresult : 0 <= Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0 +
    (Znth (left+len-1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) /\
    Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0 +
    (Znth (left+len-1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) <=
    (len-1)*40000000) by (apply Hbounds; try assumption; lia).
  exact (proj2 Hresult).
Qed.

Lemma proof_of_solve_entail_wit_15_2_split_goal_2 : solve_entail_wit_15_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (streetlight_candidate_bounds__left_candidates power_l pos_l prefix_l
    n total left len (left+len-1)
    (Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0)) as Hbounds.
  assert (Hresult : 0 <= Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0 +
    (Znth (left+len-1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) /\
    Znth (left+len-1) (Znth (left+1) right_table inhabitant) 0 +
    (Znth (left+len-1) pos_l 0 - Znth left pos_l 0) *
    (total - (Znth (left+len-1+1) prefix_l 0 - Znth (left+1) prefix_l 0)) <=
    (len-1)*40000000) by (apply Hbounds; try assumption; lia).
  exact (proj1 Hresult).
Qed.

Lemma proof_of_solve_entail_wit_15_2 : solve_entail_wit_15_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_15_2_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_15_2_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_16_1 : solve_entail_wit_16_1.
Proof.


  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpower : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk; match goal with
    | Hl : Forall (Z.le 1) power_l, Hu : Forall (Z.ge 100) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)); lia end. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n) by
    (split; [lia | assumption]).
  pose proof (streetlight_remaining_bounds__left_remain power_l prefix_l n total left (left+len-1)
    ltac:(assumption) Hpower Hprefix ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Hremain.
  assert (Hleft_shape : StreetlightTableShape left_table n) by
    (apply (proj2 (streetlight_shape_Forall _ _)); split; assumption).
  assert (Hright_shape : StreetlightTableShape right_table n) by
    (apply (proj2 (streetlight_shape_Forall _ _)); split; assumption).
  destruct Hleft_shape as [Hleft_table_len Hleft_row_len].
  destruct Hright_shape as [Hright_table_len Hright_row_len].
  pose proof (Hleft_row_len (left+1) ltac:(lia)) as Hleft_len.
  pose proof (Hright_row_len (left+1) ltac:(lia)) as Hright_len.
  rewrite (Znth_indep left_table (left+1) nil inhabitant) in Hleft_len by lia.
  rewrite (Znth_indep right_table (left+1) nil inhabitant) in Hright_len by lia.
  Right.
  Exists prefix_l left_table right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    pose proof (IntArray.missing_i_merge_to_full
      ((&("dp_r")) + (left + 1) * n * sizeof (INT))
      (left + len - 1) n
      (Znth (left + len - 1)
        (Znth (left + 1) right_table inhabitant) 0)
      (Znth (left + 1) right_table inhabitant)) as Hright_row_merge.
    assert (Hright_addr :
      (&("dp_r")) + (left + 1) * n * sizeof (INT) +
        (left + len - 1) * sizeof (INT) =
      (&("dp_r")) + ((left + 1) * n + (left + len - 1)) *
        sizeof (INT)) by lia.
    rewrite <- Hright_addr.
    sep_apply Hright_row_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hright_len; lia).
    pose proof (IntArray2.missing_i_merge_to_full
      (&("dp_r")) (left + 1) n n right_table
      (Znth (left + 1) right_table inhabitant))
      as Hright_table_merge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_r")) n (left + 1)) n
      (Znth (left + 1) right_table inhabitant)) with
      (IntArray.full
        ((&("dp_r")) + (left + 1) * n * sizeof (INT)) n
        (Znth (left + 1) right_table inhabitant))
      in Hright_table_merge.
    sep_apply Hright_table_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hright_table_len; lia).
    pose proof (IntArray.missing_i_merge_to_full
      ((&("dp_l")) + (left + 1) * n * sizeof (INT))
      (left + len - 1) n
      (Znth (left + len - 1)
        (Znth (left + 1) left_table inhabitant) 0)
      (Znth (left + 1) left_table inhabitant)) as Hleft_row_merge.
    assert (Hleft_addr :
      (&("dp_l")) + (left + 1) * n * sizeof (INT) +
        (left + len - 1) * sizeof (INT) =
      (&("dp_l")) + ((left + 1) * n + (left + len - 1)) *
        sizeof (INT)) by lia.
    rewrite <- Hleft_addr.
    sep_apply Hleft_row_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hleft_len; lia).
    pose proof (IntArray2.missing_i_merge_to_full
      (&("dp_l")) (left + 1) n n left_table
      (Znth (left + 1) left_table inhabitant))
      as Hleft_table_merge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_l")) n (left + 1)) n
      (Znth (left + 1) left_table inhabitant)) with
      (IntArray.full
        ((&("dp_l")) + (left + 1) * n * sizeof (INT)) n
        (Znth (left + 1) left_table inhabitant))
      in Hleft_table_merge.
    sep_apply Hleft_table_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hleft_table_len; lia).
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | reflexivity | lia | nia].
Qed.

Lemma proof_of_solve_entail_wit_16_2 : solve_entail_wit_16_2.
Proof.


  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpower : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk; match goal with
    | Hl : Forall (Z.le 1) power_l, Hu : Forall (Z.ge 100) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)); lia end. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n) by
    (split; [lia | assumption]).
  pose proof (streetlight_remaining_bounds__left_remain power_l prefix_l n total left (left+len-1)
    ltac:(assumption) Hpower Hprefix ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Hremain.
  assert (Hleft_shape : StreetlightTableShape left_table n) by
    (apply (proj2 (streetlight_shape_Forall _ _)); split; assumption).
  assert (Hright_shape : StreetlightTableShape right_table n) by
    (apply (proj2 (streetlight_shape_Forall _ _)); split; assumption).
  destruct Hleft_shape as [Hleft_table_len Hleft_row_len].
  destruct Hright_shape as [Hright_table_len Hright_row_len].
  pose proof (Hleft_row_len (left+1) ltac:(lia)) as Hleft_len.
  pose proof (Hright_row_len (left+1) ltac:(lia)) as Hright_len.
  rewrite (Znth_indep left_table (left+1) nil inhabitant) in Hleft_len by lia.
  rewrite (Znth_indep right_table (left+1) nil inhabitant) in Hright_len by lia.
  Left. Right.
  Exists prefix_l left_table right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    pose proof (IntArray.missing_i_merge_to_full
      ((&("dp_r")) + (left + 1) * n * sizeof (INT))
      (left + len - 1) n
      (Znth (left + len - 1)
        (Znth (left + 1) right_table inhabitant) 0)
      (Znth (left + 1) right_table inhabitant)) as Hright_row_merge.
    assert (Hright_addr :
      (&("dp_r")) + (left + 1) * n * sizeof (INT) +
        (left + len - 1) * sizeof (INT) =
      (&("dp_r")) + ((left + 1) * n + (left + len - 1)) *
        sizeof (INT)) by lia.
    rewrite <- Hright_addr.
    sep_apply Hright_row_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hright_len; lia).
    pose proof (IntArray2.missing_i_merge_to_full
      (&("dp_r")) (left + 1) n n right_table
      (Znth (left + 1) right_table inhabitant))
      as Hright_table_merge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_r")) n (left + 1)) n
      (Znth (left + 1) right_table inhabitant)) with
      (IntArray.full
        ((&("dp_r")) + (left + 1) * n * sizeof (INT)) n
        (Znth (left + 1) right_table inhabitant))
      in Hright_table_merge.
    sep_apply Hright_table_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hright_table_len; lia).
    pose proof (IntArray.missing_i_merge_to_full
      ((&("dp_l")) + (left + 1) * n * sizeof (INT))
      (left + len - 1) n
      (Znth (left + len - 1)
        (Znth (left + 1) left_table inhabitant) 0)
      (Znth (left + 1) left_table inhabitant)) as Hleft_row_merge.
    assert (Hleft_addr :
      (&("dp_l")) + (left + 1) * n * sizeof (INT) +
        (left + len - 1) * sizeof (INT) =
      (&("dp_l")) + ((left + 1) * n + (left + len - 1)) *
        sizeof (INT)) by lia.
    rewrite <- Hleft_addr.
    sep_apply Hleft_row_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hleft_len; lia).
    pose proof (IntArray2.missing_i_merge_to_full
      (&("dp_l")) (left + 1) n n left_table
      (Znth (left + 1) left_table inhabitant))
      as Hleft_table_merge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_l")) n (left + 1)) n
      (Znth (left + 1) left_table inhabitant)) with
      (IntArray.full
        ((&("dp_l")) + (left + 1) * n * sizeof (INT)) n
        (Znth (left + 1) left_table inhabitant))
      in Hleft_table_merge.
    sep_apply Hleft_table_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hleft_table_len; lia).
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | reflexivity | lia | nia].
Qed.

Lemma proof_of_solve_entail_wit_16_3 : solve_entail_wit_16_3.
Proof.


  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpower : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk; match goal with
    | Hl : Forall (Z.le 1) power_l, Hu : Forall (Z.ge 100) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)); lia end. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n) by
    (split; [lia | assumption]).
  pose proof (streetlight_remaining_bounds__left_remain power_l prefix_l n total left (left+len-1)
    ltac:(assumption) Hpower Hprefix ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Hremain.
  assert (Hleft_shape : StreetlightTableShape left_table n) by
    (apply (proj2 (streetlight_shape_Forall _ _)); split; assumption).
  assert (Hright_shape : StreetlightTableShape right_table n) by
    (apply (proj2 (streetlight_shape_Forall _ _)); split; assumption).
  destruct Hleft_shape as [Hleft_table_len Hleft_row_len].
  destruct Hright_shape as [Hright_table_len Hright_row_len].
  pose proof (Hleft_row_len (left+1) ltac:(lia)) as Hleft_len.
  pose proof (Hright_row_len (left+1) ltac:(lia)) as Hright_len.
  rewrite (Znth_indep left_table (left+1) nil inhabitant) in Hleft_len by lia.
  rewrite (Znth_indep right_table (left+1) nil inhabitant) in Hright_len by lia.
  Left. Left.
  Exists prefix_l left_table right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    pose proof (IntArray.missing_i_merge_to_full
      ((&("dp_r")) + (left + 1) * n * sizeof (INT))
      (left + len - 1) n
      (Znth (left + len - 1)
        (Znth (left + 1) right_table inhabitant) 0)
      (Znth (left + 1) right_table inhabitant)) as Hright_row_merge.
    assert (Hright_addr :
      (&("dp_r")) + (left + 1) * n * sizeof (INT) +
        (left + len - 1) * sizeof (INT) =
      (&("dp_r")) + ((left + 1) * n + (left + len - 1)) *
        sizeof (INT)) by lia.
    rewrite <- Hright_addr.
    sep_apply Hright_row_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hright_len; lia).
    pose proof (IntArray2.missing_i_merge_to_full
      (&("dp_r")) (left + 1) n n right_table
      (Znth (left + 1) right_table inhabitant))
      as Hright_table_merge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_r")) n (left + 1)) n
      (Znth (left + 1) right_table inhabitant)) with
      (IntArray.full
        ((&("dp_r")) + (left + 1) * n * sizeof (INT)) n
        (Znth (left + 1) right_table inhabitant))
      in Hright_table_merge.
    sep_apply Hright_table_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hright_table_len; lia).
    pose proof (IntArray.missing_i_merge_to_full
      ((&("dp_l")) + (left + 1) * n * sizeof (INT))
      (left + len - 1) n
      (Znth (left + len - 1)
        (Znth (left + 1) left_table inhabitant) 0)
      (Znth (left + 1) left_table inhabitant)) as Hleft_row_merge.
    assert (Hleft_addr :
      (&("dp_l")) + (left + 1) * n * sizeof (INT) +
        (left + len - 1) * sizeof (INT) =
      (&("dp_l")) + ((left + 1) * n + (left + len - 1)) *
        sizeof (INT)) by lia.
    rewrite <- Hleft_addr.
    sep_apply Hleft_row_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hleft_len; lia).
    pose proof (IntArray2.missing_i_merge_to_full
      (&("dp_l")) (left + 1) n n left_table
      (Znth (left + 1) left_table inhabitant))
      as Hleft_table_merge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_l")) n (left + 1)) n
      (Znth (left + 1) left_table inhabitant)) with
      (IntArray.full
        ((&("dp_l")) + (left + 1) * n * sizeof (INT)) n
        (Znth (left + 1) left_table inhabitant))
      in Hleft_table_merge.
    sep_apply Hleft_table_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hleft_table_len; lia).
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | reflexivity | lia | nia].
Qed.

Lemma proof_of_solve_entail_wit_16_4 : solve_entail_wit_16_4.
Proof.


  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpower : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk; match goal with
    | Hl : Forall (Z.le 1) power_l, Hu : Forall (Z.ge 100) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)); lia end. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n) by
    (split; [lia | assumption]).
  pose proof (streetlight_remaining_bounds__left_remain power_l prefix_l n total left (left+len-1)
    ltac:(assumption) Hpower Hprefix ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)) as Hremain.
  assert (Hleft_shape : StreetlightTableShape left_table n) by
    (apply (proj2 (streetlight_shape_Forall _ _)); split; assumption).
  assert (Hright_shape : StreetlightTableShape right_table n) by
    (apply (proj2 (streetlight_shape_Forall _ _)); split; assumption).
  destruct Hleft_shape as [Hleft_table_len Hleft_row_len].
  destruct Hright_shape as [Hright_table_len Hright_row_len].
  pose proof (Hleft_row_len (left+1) ltac:(lia)) as Hleft_len.
  pose proof (Hright_row_len (left+1) ltac:(lia)) as Hright_len.
  rewrite (Znth_indep left_table (left+1) nil inhabitant) in Hleft_len by lia.
  rewrite (Znth_indep right_table (left+1) nil inhabitant) in Hright_len by lia.
  Left.
  Exists prefix_l left_table right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    pose proof (IntArray.missing_i_merge_to_full
      ((&("dp_r")) + (left + 1) * n * sizeof (INT))
      (left + len - 1) n
      (Znth (left + len - 1)
        (Znth (left + 1) right_table inhabitant) 0)
      (Znth (left + 1) right_table inhabitant)) as Hright_row_merge.
    assert (Hright_addr :
      (&("dp_r")) + (left + 1) * n * sizeof (INT) +
        (left + len - 1) * sizeof (INT) =
      (&("dp_r")) + ((left + 1) * n + (left + len - 1)) *
        sizeof (INT)) by lia.
    rewrite <- Hright_addr.
    sep_apply Hright_row_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hright_len; lia).
    pose proof (IntArray2.missing_i_merge_to_full
      (&("dp_r")) (left + 1) n n right_table
      (Znth (left + 1) right_table inhabitant))
      as Hright_table_merge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_r")) n (left + 1)) n
      (Znth (left + 1) right_table inhabitant)) with
      (IntArray.full
        ((&("dp_r")) + (left + 1) * n * sizeof (INT)) n
        (Znth (left + 1) right_table inhabitant))
      in Hright_table_merge.
    sep_apply Hright_table_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hright_table_len; lia).
    pose proof (IntArray.missing_i_merge_to_full
      ((&("dp_l")) + (left + 1) * n * sizeof (INT))
      (left + len - 1) n
      (Znth (left + len - 1)
        (Znth (left + 1) left_table inhabitant) 0)
      (Znth (left + 1) left_table inhabitant)) as Hleft_row_merge.
    assert (Hleft_addr :
      (&("dp_l")) + (left + 1) * n * sizeof (INT) +
        (left + len - 1) * sizeof (INT) =
      (&("dp_l")) + ((left + 1) * n + (left + len - 1)) *
        sizeof (INT)) by lia.
    rewrite <- Hleft_addr.
    sep_apply Hleft_row_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hleft_len; lia).
    pose proof (IntArray2.missing_i_merge_to_full
      (&("dp_l")) (left + 1) n n left_table
      (Znth (left + 1) left_table inhabitant))
      as Hleft_table_merge.
    change (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_l")) n (left + 1)) n
      (Znth (left + 1) left_table inhabitant)) with
      (IntArray.full
        ((&("dp_l")) + (left + 1) * n * sizeof (INT)) n
        (Znth (left + 1) left_table inhabitant))
      in Hleft_table_merge.
    sep_apply Hleft_table_merge; try lia.
    rewrite replace_Znth_Znth by (rewrite Hleft_table_len; lia).
    cancel.
  - split_pures; dump_pre_spatial; first [assumption | reflexivity | lia | nia].
Qed.

Lemma proof_of_solve_entail_wit_16_5 : solve_entail_wit_16_5.
Proof.

  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpower : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk; match goal with
    | Hl : Forall (Z.le 1) power_l, Hu : Forall (Z.ge 100) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)); lia end. }
  assert (Hpositions : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk; match goal with
    | Hl : Forall (Z.le 0) pos_l, Hu : Forall (Z.ge 8000) pos_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia));
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)); lia end. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n) by
    (split; [lia | assumption]).
  assert (Hleft_shape : StreetlightTableShape left_table n) by
    (apply (proj2 (streetlight_shape_Forall _ _)); split; assumption).
  assert (Hright_shape : StreetlightTableShape right_table n) by
    (apply (proj2 (streetlight_shape_Forall _ _)); split; assumption).
  assert (Hprogress : StreetlightLeftProgressFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_left_equiv pos_l power_l left_table right_table n start len left
      ltac:(lia) Hleft_shape Hright_shape)); assumption. }
  pose proof (StreetlightPrefixProgress_total_sum__right_remain_a power_l prefix_l n total
    ltac:(assumption) Hprefix ltac:(assumption)) as Hsum.
  pose proof (StreetlightLeftProgress_predecessor_finite__right_remain_a
    pos_l power_l left_table right_table n start len left (left+len-1) inhabitant
    ltac:(assumption) ltac:(assumption) Hpositions ltac:(assumption) Hpower ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hprogress) as Hfinite.
  destruct Hfinite as [Hfinite | Hfinite]; exfalso; lia.
Qed.

Lemma proof_of_solve_entail_wit_17_1 : solve_entail_wit_17_1.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: pose proof PreH3 as LegacyPreH3.
  all: pose proof PreH5 as LegacyPreH5.
  all: pose proof PreH10 as LegacyPreH10.
  all: pose proof PreH12 as LegacyPreH12.
  all: pose proof PreH13 as LegacyPreH13.
  all: pose proof PreH14 as LegacyPreH14.
  all: pose proof PreH15 as LegacyPreH15.
  all: pose proof PreH16 as LegacyPreH16.
  all: pose proof PreH32 as LegacyPreH34.
  all: pose proof PreH33 as LegacyPreH35.
  all: pose proof PreH34 as LegacyPreH36.
  all: pose proof PreH35 as LegacyPreH37.
  all: pose proof PreH36 as LegacyPreH38.
  all: pose proof PreH37 as LegacyPreH39.
  all: pose proof PreH38 as LegacyPreH40.
  all: pose proof PreH39 as LegacyPreH41.
  all: pose proof PreH40 as LegacyPreH42.
  all: pose proof PreH43 as LegacyPreH45.
  all: pose proof PreH45 as LegacyPreH47.

  all: (let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in repeat match goal with
  | H : StreetlightPrefixProgress ?w ?p ?d |- _ =>
    let F := fresh "HF" in assert (F : StreetlightPrefixProgressFacts w p d) by (split; [lia | exact H]); clear H; rename F into H
  | H : StreetlightInfRows ?t ?n ?r |- _ =>
    let F := fresh "HF" in assert (F : StreetlightInfRowsFacts t n r) by
      (apply (proj2 (streetlight_inf_rows_equiv t n r ltac:(lia) ltac:(street_shape_term t n))); exact H); clear H; rename F into H
  | H : StreetlightInfProgress ?t ?n ?r ?c |- _ =>
    let F := fresh "HF" in assert (F : StreetlightInfProgressFacts t n r c) by
      (apply (proj2 (streetlight_inf_progress_equiv t n r c ltac:(lia) ltac:(lia) ltac:(street_shape_term t n))); exact H); clear H; rename F into H
  | H : StreetlightLengthsDone ?p ?w ?lt ?rt ?n ?s ?k |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLengthsDoneFacts p w lt rt n s k) by
      (apply (proj2 (streetlight_lengths_equiv p w lt rt n s k ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightLeftProgress ?p ?w ?lt ?rt ?n ?s ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftProgressFacts p w lt rt n s k l) by
      (apply (proj2 (streetlight_left_equiv p w lt rt n s k l ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightLeftEndpointReady ?p ?w ?lt ?rt ?n ?s ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftEndpointReadyFacts p w lt rt n s k l) by
      (apply (proj2 (streetlight_ready_equiv p w lt rt n s k l ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b |- _ =>
    let F := fresh "HF" in assert (F : StreetlightFinalCandidatesFacts p w lt rt s a b) by
      (apply (proj2 (streetlight_final_equiv p w lt rt s a b ltac:(lia))); exact H); clear H; rename F into H
  end).
  all: assert (Hrange_PreH36 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < n)) -> ((0 <= (Znth k_5 pos_l 0)) /\ ((Znth k_5 pos_l 0) <= 8000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH36 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH37 z ltac:(lia)); lia).
  all: assert (Hrange_PreH38 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < n)) -> ((1 <= (Znth k_7 power_l 0)) /\ ((Znth k_7 power_l 0) <= 100)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH39 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH40 z ltac:(lia)); lia).
  all: assert (Hrange_PreH39 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 <= n)) -> ((0 <= (Znth k_8 prefix_l 0)) /\ ((Znth k_8 prefix_l 0) <= 5000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH41 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH42 z ltac:(lia)); lia).
  all: (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end).

  pose proof
    (StreetlightPrefixProgress_total_sum__right_remain_a
       power_l prefix_l n total LegacyPreH35 LegacyPreH45 LegacyPreH3)
    as Htotal_sum.
  pose proof
    (StreetlightLeftProgress_predecessor_finite__right_remain_a
       pos_l power_l left_table right_table n start len left right
       inhabitant
       LegacyPreH34 LegacyPreH35 Hrange_PreH36 LegacyPreH38 Hrange_PreH38 ltac:(lia) LegacyPreH5 LegacyPreH10
       LegacyPreH12 LegacyPreH13 LegacyPreH14 LegacyPreH15 LegacyPreH16 LegacyPreH47)
    as Hfinite.
  destruct Hfinite as [Hfinite | Hfinite].
  - lia.
  - lia.
all: try (lazymatch goal with |- _ |-- ?R => lazymatch R with context [IntArray.undef_seg _ _ _] => (elim_emp; sepcon_right_assoc; repeat match goal with | |- ?P ** _ |-- _ => progress (cancel P) | |- ?P |-- ?P => cancel end; try cancel) end end).
all: try solve [(repeat first [progress (rewrite Z.max_l by lia) | progress (rewrite Z.max_r by lia) |
                progress (rewrite Z.min_l by lia) | progress (rewrite Z.min_r by lia)]; lia)]. Qed.

Lemma proof_of_solve_entail_wit_17_2 : solve_entail_wit_17_2.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: pose proof PreH36 as LegacyPreH38.
  all: pose proof PreH37 as LegacyPreH39.
  all: pose proof PreH39 as LegacyPreH41.
  all: pose proof PreH40 as LegacyPreH42.
  all: pose proof PreH41 as LegacyPreH43.
  all: pose proof PreH42 as LegacyPreH44.
  all: pose proof PreH43 as LegacyPreH45.
  all: pose proof PreH44 as LegacyPreH46.
  all: pose proof PreH47 as LegacyPreH49.

  all: (let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in repeat match goal with
  | H : StreetlightPrefixProgress ?w ?p ?d |- _ =>
    let F := fresh "HF" in assert (F : StreetlightPrefixProgressFacts w p d) by (split; [lia | exact H]); clear H; rename F into H
  | H : StreetlightInfRows ?t ?n ?r |- _ =>
    let F := fresh "HF" in assert (F : StreetlightInfRowsFacts t n r) by
      (apply (proj2 (streetlight_inf_rows_equiv t n r ltac:(lia) ltac:(street_shape_term t n))); exact H); clear H; rename F into H
  | H : StreetlightInfProgress ?t ?n ?r ?c |- _ =>
    let F := fresh "HF" in assert (F : StreetlightInfProgressFacts t n r c) by
      (apply (proj2 (streetlight_inf_progress_equiv t n r c ltac:(lia) ltac:(lia) ltac:(street_shape_term t n))); exact H); clear H; rename F into H
  | H : StreetlightLengthsDone ?p ?w ?lt ?rt ?n ?s ?k |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLengthsDoneFacts p w lt rt n s k) by
      (apply (proj2 (streetlight_lengths_equiv p w lt rt n s k ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightLeftProgress ?p ?w ?lt ?rt ?n ?s ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftProgressFacts p w lt rt n s k l) by
      (apply (proj2 (streetlight_left_equiv p w lt rt n s k l ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightLeftEndpointReady ?p ?w ?lt ?rt ?n ?s ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftEndpointReadyFacts p w lt rt n s k l) by
      (apply (proj2 (streetlight_ready_equiv p w lt rt n s k l ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b |- _ =>
    let F := fresh "HF" in assert (F : StreetlightFinalCandidatesFacts p w lt rt s a b) by
      (apply (proj2 (streetlight_final_equiv p w lt rt s a b ltac:(lia))); exact H); clear H; rename F into H
  end).
  all: assert (Hrange_PreH38 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < n)) -> ((0 <= (Znth k_5 pos_l 0)) /\ ((Znth k_5 pos_l 0) <= 8000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH38 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH39 z ltac:(lia)); lia).
  all: assert (Hrange_PreH40 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < n)) -> ((1 <= (Znth k_7 power_l 0)) /\ ((Znth k_7 power_l 0) <= 100)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH41 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH42 z ltac:(lia)); lia).
  all: assert (Hrange_PreH41 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 <= n)) -> ((0 <= (Znth k_8 prefix_l 0)) /\ ((Znth k_8 prefix_l 0) <= 5000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH43 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH44 z ltac:(lia)); lia).
  all: (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end).

  subst inf.
  set (updated_row :=
    replace_Znth right best (Znth left left_table inhabitant)).
  set (updated_table := replace_Znth left updated_row left_table).
  assert (Hremaining :
      remain = sum power_l - sum (sublist (left + 1) (right + 1) power_l)).
  { eapply StreetlightPrefixProgress_remaining__right_remain_b; eauto; lia. }
  assert (Hselected :
      (Znth right (Znth (left + 1) left_table inhabitant) 0 <
         2147483647 /\
       best = Znth right (Znth (left + 1) left_table inhabitant) 0 +
         (Znth (left + 1) pos_l 0 - Znth left pos_l 0) * remain) \/
      (Znth right (Znth (left + 1) right_table inhabitant) 0 <
         2147483647 /\
       best = Znth right (Znth (left + 1) right_table inhabitant) 0 +
         (Znth right pos_l 0 - Znth left pos_l 0) * remain)).
  { left. split; assumption. }
  assert (Hready :
      StreetlightLeftEndpointReadyFacts pos_l power_l updated_table right_table
        n start len left).
  { unfold updated_table, updated_row.
    eapply StreetlightLeftEndpointReady_after_best__right_remain_b;
      eauto; lia. }
  pose proof LegacyPreH49 as Hprogress_shape.
  unfold StreetlightLeftProgressFacts in Hprogress_shape.
  destruct Hprogress_shape as [Hlengths _].
  unfold StreetlightLengthsDoneFacts in Hlengths.
  destruct Hlengths as [Hshape_left [_ _]].
  assert (Hpending_right :
      forall pending_right,
        start + len - 1 <= pending_right < n ->
        Znth pending_right
          (Znth start updated_table inhabitant) 0 = 2147483647).
  { intros pending_right Hpending.
    unfold updated_table.
    rewrite Znth_replace_Znth_Diff.
    - apply LegacyPreH45. exact Hpending.
    - unfold StreetlightTableShape in Hshape_left. lia.
    - unfold StreetlightTableShape in Hshape_left. lia.
    - lia. }
  assert (Hleft_start :
      left = start ->
      Znth right (Znth left updated_table inhabitant) 0 = 2147483647).
  { intros Hcontra. lia. }
  assert (Hright_start :
      right = start ->
      Znth right (Znth left right_table inhabitant) 0 = 2147483647).
  { intros Hright_start.
    rewrite Hright_start.
    apply LegacyPreH46. lia. }
  
  Exists prefix_l updated_table right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    pose proof (IntArray.missing_i_merge_to_full
      ((&("dp_l")) + left * n * sizeof (INT)) right n best
      (Znth left left_table inhabitant)) as Hrow_merge.
    assert (Haddr :
      (&("dp_l")) + left * n * sizeof (INT) + right * sizeof (INT) =
      (&("dp_l")) + (left * n + right) * sizeof (INT)) by lia.
    rewrite <- Haddr.
    sep_apply Hrow_merge; try lia.
    fold updated_row.
    pose proof (IntArray2.missing_i_merge_to_full
      (&("dp_l")) left n n left_table updated_row) as Htable_merge.
    change
      (IntArray2.ElemArray.full
        (IntArray2.row_addr (&("dp_l")) n left) n updated_row)
      with
      (IntArray.full
        ((&("dp_l")) + left * n * sizeof (INT)) n updated_row)
      in Htable_merge.
    sep_apply Htable_merge; try lia.
    fold updated_table. cancel.
  - split_pures; dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; try assumption; lia.
all: try (lazymatch goal with |- _ |-- ?R => lazymatch R with context [IntArray.undef_seg _ _ _] => (elim_emp; sepcon_right_assoc; repeat match goal with | |- ?P ** _ |-- _ => progress (cancel P) | |- ?P |-- ?P => cancel end; try cancel) end end).
all: try solve [(repeat first [progress (rewrite Z.max_l by lia) | progress (rewrite Z.max_r by lia) |
                progress (rewrite Z.min_l by lia) | progress (rewrite Z.min_r by lia)]; lia)]. Qed.

Lemma proof_of_solve_entail_wit_17_3 : solve_entail_wit_17_3.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: pose proof PreH3 as LegacyPreH3.
  all: pose proof PreH5 as LegacyPreH5.
  all: pose proof PreH12 as LegacyPreH12.
  all: pose proof PreH14 as LegacyPreH14.
  all: pose proof PreH16 as LegacyPreH16.
  all: pose proof PreH19 as LegacyPreH19.
  all: pose proof PreH21 as LegacyPreH21.
  all: pose proof PreH26 as LegacyPreH26.
  all: pose proof PreH27 as LegacyPreH27.
  all: pose proof PreH28 as LegacyPreH28.
  all: pose proof PreH29 as LegacyPreH29.
  all: pose proof PreH34 as LegacyPreH36.
  all: pose proof PreH35 as LegacyPreH37.
  all: pose proof PreH36 as LegacyPreH38.
  all: pose proof PreH37 as LegacyPreH39.
  all: pose proof PreH38 as LegacyPreH40.
  all: pose proof PreH39 as LegacyPreH41.
  all: pose proof PreH40 as LegacyPreH42.
  all: pose proof PreH41 as LegacyPreH43.
  all: pose proof PreH42 as LegacyPreH44.
  all: pose proof PreH43 as LegacyPreH45.
  all: pose proof PreH44 as LegacyPreH46.
  all: pose proof PreH45 as LegacyPreH47.
  all: pose proof PreH47 as LegacyPreH49.

  all: (let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in repeat match goal with
  | H : StreetlightPrefixProgress ?w ?p ?d |- _ =>
    let F := fresh "HF" in assert (F : StreetlightPrefixProgressFacts w p d) by (split; [lia | exact H]); clear H; rename F into H
  | H : StreetlightInfRows ?t ?n ?r |- _ =>
    let F := fresh "HF" in assert (F : StreetlightInfRowsFacts t n r) by
      (apply (proj2 (streetlight_inf_rows_equiv t n r ltac:(lia) ltac:(street_shape_term t n))); exact H); clear H; rename F into H
  | H : StreetlightInfProgress ?t ?n ?r ?c |- _ =>
    let F := fresh "HF" in assert (F : StreetlightInfProgressFacts t n r c) by
      (apply (proj2 (streetlight_inf_progress_equiv t n r c ltac:(lia) ltac:(lia) ltac:(street_shape_term t n))); exact H); clear H; rename F into H
  | H : StreetlightLengthsDone ?p ?w ?lt ?rt ?n ?s ?k |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLengthsDoneFacts p w lt rt n s k) by
      (apply (proj2 (streetlight_lengths_equiv p w lt rt n s k ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightLeftProgress ?p ?w ?lt ?rt ?n ?s ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftProgressFacts p w lt rt n s k l) by
      (apply (proj2 (streetlight_left_equiv p w lt rt n s k l ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightLeftEndpointReady ?p ?w ?lt ?rt ?n ?s ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftEndpointReadyFacts p w lt rt n s k l) by
      (apply (proj2 (streetlight_ready_equiv p w lt rt n s k l ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b |- _ =>
    let F := fresh "HF" in assert (F : StreetlightFinalCandidatesFacts p w lt rt s a b) by
      (apply (proj2 (streetlight_final_equiv p w lt rt s a b ltac:(lia))); exact H); clear H; rename F into H
  end).
  all: assert (Hrange_PreH38 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < n)) -> ((0 <= (Znth k_5 pos_l 0)) /\ ((Znth k_5 pos_l 0) <= 8000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH38 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH39 z ltac:(lia)); lia).
  all: assert (Hrange_PreH40 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < n)) -> ((1 <= (Znth k_7 power_l 0)) /\ ((Znth k_7 power_l 0) <= 100)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH41 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH42 z ltac:(lia)); lia).
  all: assert (Hrange_PreH41 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 <= n)) -> ((0 <= (Znth k_8 prefix_l 0)) /\ ((Znth k_8 prefix_l 0) <= 5000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH43 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH44 z ltac:(lia)); lia).
  all: (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end).

  pose proof
    (StreetlightPrefixProgress_remaining__right_remain_c
      power_l prefix_l n total left right remain
      LegacyPreH37 LegacyPreH12 ltac:(lia) LegacyPreH16 LegacyPreH3 LegacyPreH21 LegacyPreH47)
    as Hremain_sum.
  assert (Hleft_table_len : Zlength left_table = n).
  {
    pose proof LegacyPreH49 as Hshape.
    unfold StreetlightLeftProgressFacts, StreetlightLengthsDoneFacts,
      StreetlightTableShape in Hshape.
    tauto.
  }
  set (updated_row :=
    replace_Znth right best (Znth left left_table inhabitant)).
  set (updated_table := replace_Znth left updated_row left_table).
  assert (Hready :
    StreetlightLeftEndpointReadyFacts pos_l power_l updated_table right_table
      n start len left).
  {
    unfold updated_table, updated_row.
    eapply streetlight_left_endpoint_minimum_extend__right_remain_c;
      [ exact LegacyPreH36 | exact LegacyPreH37 | exact LegacyPreH5 | lia | exact LegacyPreH12
      | lia | exact LegacyPreH14 | exact LegacyPreH16 | exact LegacyPreH19 | exact LegacyPreH40
      | exact Hremain_sum | exact LegacyPreH49 | exact LegacyPreH26
      | intros Hfinite; apply LegacyPreH28; lia
      | intros Hfinite; apply LegacyPreH29; lia
      | left; split; [lia | exact LegacyPreH27] ].
  }
  
  Exists prefix_l updated_table right_table.
  repeat (split_pure_spatial || split_pures).
  all: try solve [dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; lia].
  all: try solve [dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; assumption].
  all: try solve [
    dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])];
    intros pending_right Hpending;
    unfold updated_table;
    rewrite (Znth_replace_Znth_Diff inhabitant left_table left
      start updated_row) by (try rewrite Hleft_table_len; lia);
    apply LegacyPreH45;
    exact Hpending
  ].
  all: try solve [
    dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])];
    intros Hright_start;
    rewrite Hright_start;
    apply LegacyPreH46;
    lia
  ].
  all: try solve [dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; exact Hready].
  pose proof (IntArray.missing_i_merge_to_full
    ((&("dp_l")) + left * n * sizeof (INT)) right n best
    (Znth left left_table inhabitant)) as Hrow_merge.
  simpl in Hrow_merge.
  assert (Haddr :
    (&("dp_l")) + left * n * sizeof (INT) + right * sizeof (INT) =
    (&("dp_l")) + (left * n + right) * sizeof (INT)) by lia.
  rewrite <- Haddr.
  sep_apply Hrow_merge; try lia.
  pose proof (IntArray2.missing_i_merge_to_full
    (&("dp_l")) left n n left_table updated_row) as Htable_merge.
  change
    (IntArray2.ElemArray.full
      (IntArray2.row_addr (&("dp_l")) n left) n updated_row)
    with
    (IntArray.full
      ((&("dp_l")) + left * n * 4) n updated_row)
    in Htable_merge.
  fold updated_row.
  rewrite sizeof_int.
  sep_apply Htable_merge; try lia.
  cancel (IntArray.full pos n pos_l).
  cancel (IntArray.full power n power_l).
  cancel (IntArray.full (&("pre")) (n + 1) prefix_l).
  cancel (IntArray2.full (&("dp_l")) n n updated_table).
  cancel (IntArray2.full (&("dp_r")) n n right_table).
all: try (lazymatch goal with |- _ |-- ?R => lazymatch R with context [IntArray.undef_seg _ _ _] => (elim_emp; sepcon_right_assoc; repeat match goal with | |- ?P ** _ |-- _ => progress (cancel P) | |- ?P |-- ?P => cancel end; try cancel) end end).
all: try solve [(repeat first [progress (rewrite Z.max_l by lia) | progress (rewrite Z.max_r by lia) |
                progress (rewrite Z.min_l by lia) | progress (rewrite Z.min_r by lia)]; lia)]. Qed.

Lemma proof_of_solve_entail_wit_17_4 : solve_entail_wit_17_4.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: pose proof PreH1 as LegacyPreH1.
  all: pose proof PreH3 as LegacyPreH3.
  all: pose proof PreH14 as LegacyPreH14.
  all: pose proof PreH19 as LegacyPreH19.
  all: pose proof PreH21 as LegacyPreH21.
  all: pose proof PreH23 as LegacyPreH23.
  all: pose proof PreH24 as LegacyPreH24.
  all: pose proof PreH27 as LegacyPreH27.
  all: pose proof PreH34 as LegacyPreH36.
  all: pose proof PreH35 as LegacyPreH37.
  all: pose proof PreH36 as LegacyPreH38.
  all: pose proof PreH37 as LegacyPreH39.
  all: pose proof PreH38 as LegacyPreH40.
  all: pose proof PreH39 as LegacyPreH41.
  all: pose proof PreH40 as LegacyPreH42.
  all: pose proof PreH41 as LegacyPreH43.
  all: pose proof PreH42 as LegacyPreH44.
  all: pose proof PreH43 as LegacyPreH45.
  all: pose proof PreH44 as LegacyPreH46.
  all: pose proof PreH45 as LegacyPreH47.
  all: pose proof PreH47 as LegacyPreH49.

  all: (let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in repeat match goal with
  | H : StreetlightPrefixProgress ?w ?p ?d |- _ =>
    let F := fresh "HF" in assert (F : StreetlightPrefixProgressFacts w p d) by (split; [lia | exact H]); clear H; rename F into H
  | H : StreetlightInfRows ?t ?n ?r |- _ =>
    let F := fresh "HF" in assert (F : StreetlightInfRowsFacts t n r) by
      (apply (proj2 (streetlight_inf_rows_equiv t n r ltac:(lia) ltac:(street_shape_term t n))); exact H); clear H; rename F into H
  | H : StreetlightInfProgress ?t ?n ?r ?c |- _ =>
    let F := fresh "HF" in assert (F : StreetlightInfProgressFacts t n r c) by
      (apply (proj2 (streetlight_inf_progress_equiv t n r c ltac:(lia) ltac:(lia) ltac:(street_shape_term t n))); exact H); clear H; rename F into H
  | H : StreetlightLengthsDone ?p ?w ?lt ?rt ?n ?s ?k |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLengthsDoneFacts p w lt rt n s k) by
      (apply (proj2 (streetlight_lengths_equiv p w lt rt n s k ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightLeftProgress ?p ?w ?lt ?rt ?n ?s ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftProgressFacts p w lt rt n s k l) by
      (apply (proj2 (streetlight_left_equiv p w lt rt n s k l ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightLeftEndpointReady ?p ?w ?lt ?rt ?n ?s ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftEndpointReadyFacts p w lt rt n s k l) by
      (apply (proj2 (streetlight_ready_equiv p w lt rt n s k l ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b |- _ =>
    let F := fresh "HF" in assert (F : StreetlightFinalCandidatesFacts p w lt rt s a b) by
      (apply (proj2 (streetlight_final_equiv p w lt rt s a b ltac:(lia))); exact H); clear H; rename F into H
  end).
  all: assert (Hrange_PreH38 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < n)) -> ((0 <= (Znth k_5 pos_l 0)) /\ ((Znth k_5 pos_l 0) <= 8000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH38 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH39 z ltac:(lia)); lia).
  all: assert (Hrange_PreH40 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < n)) -> ((1 <= (Znth k_7 power_l 0)) /\ ((Znth k_7 power_l 0) <= 100)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH41 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH42 z ltac:(lia)); lia).
  all: assert (Hrange_PreH41 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 <= n)) -> ((0 <= (Znth k_8 prefix_l 0)) /\ ((Znth k_8 prefix_l 0) <= 5000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH43 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH44 z ltac:(lia)); lia).
  all: (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end).

  set (row' := replace_Znth right best
    (Znth left left_table inhabitant)).
  set (left_table_after := replace_Znth left row' left_table).
  assert (Hentry :
    StreetlightLeftEntryCorrectFacts pos_l power_l start left right best).
  {
    eapply (streetlight_right_candidate_left_entry__right_remain_d
      pos_l power_l prefix_l left_table right_table
      n start len left right total remain best inf
      inhabitant).
    - exact LegacyPreH1.
    - exact LegacyPreH36.
    - exact LegacyPreH37.
    - lia.
    - lia.
    - lia.
    - exact LegacyPreH14.
    - lia.
    - exact LegacyPreH19.
    - exact LegacyPreH3.
    - exact LegacyPreH21.
    - exact LegacyPreH27.
    - exact LegacyPreH23.
    - subst inf. nia.
    - left. exact LegacyPreH24.
    - exact LegacyPreH40.
    - exact LegacyPreH47.
    - exact LegacyPreH49.
  }
  assert (Hready :
    StreetlightLeftEndpointReadyFacts
      pos_l power_l left_table_after right_table n start len left).
  {
    unfold left_table_after, row'.
    eapply (streetlight_right_candidate_left_store__right_remain_d
      pos_l power_l left_table right_table n start len left right
      best inhabitant);
      try eassumption; lia.
  }
  assert (Hleft_table_len : Zlength left_table = n).
  {
    unfold StreetlightLeftProgressFacts, StreetlightLengthsDoneFacts,
      StreetlightTableShape in LegacyPreH49.
    tauto.
  }
  assert (Hpending_right :
    forall pending_right,
      (start + len - 1 <= pending_right /\ pending_right < n) ->
      Znth pending_right
        (Znth start left_table_after inhabitant) 0 = inf).
  {
    intros pending_right Hpending.
    unfold left_table_after.
    rewrite Znth_replace_Znth_Diff.
    - apply LegacyPreH45. lia.
    - rewrite Hleft_table_len. lia.
    - rewrite Hleft_table_len. lia.
    - lia.
  }
  assert (Hright_sentinel :
    right = start ->
    Znth right (Znth left right_table inhabitant) 0 = inf).
  {
    intros Hright_start.
    rewrite Hright_start.
    apply LegacyPreH46. lia.
  }
  
  Exists prefix_l left_table_after right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    replace ((&("dp_l")) + (left * n + right) * sizeof (INT))
      with ((&("dp_l")) + left * n * sizeof (INT) + right * sizeof (INT))
      by lia.
    sep_apply_l_atomic
      (IntArray.missing_i_merge_to_full
        ((&("dp_l")) + left * n * sizeof (INT)) right n best
        (Znth left left_table inhabitant)).
    + dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; lia.
    + fold row'.
      change
        (IntArray.full
          ((&("dp_l")) + left * n * sizeof (INT)) n row')
        with
        (IntArray2.ElemArray.full
          (IntArray2.row_addr (&("dp_l")) n left) n row').
      sep_apply_l_atomic
        (IntArray2.missing_i_merge_to_full
          (&("dp_l")) left n n left_table row').
      * dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; lia.
      * fold left_table_after. cancel.
  - split_pures.
    all: dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])].
    all: try assumption; try lia.
all: try (lazymatch goal with |- _ |-- ?R => lazymatch R with context [IntArray.undef_seg _ _ _] => (elim_emp; sepcon_right_assoc; repeat match goal with | |- ?P ** _ |-- _ => progress (cancel P) | |- ?P |-- ?P => cancel end; try cancel) end end).
all: try solve [(repeat first [progress (rewrite Z.max_l by lia) | progress (rewrite Z.max_r by lia) |
                progress (rewrite Z.min_l by lia) | progress (rewrite Z.min_r by lia)]; lia)]. Qed.

Lemma proof_of_solve_entail_wit_17_5 : solve_entail_wit_17_5.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: pose proof PreH1 as LegacyPreH1.
  all: pose proof PreH3 as LegacyPreH3.
  all: pose proof PreH10 as LegacyPreH10.
  all: pose proof PreH14 as LegacyPreH14.
  all: pose proof PreH21 as LegacyPreH21.
  all: pose proof PreH23 as LegacyPreH23.
  all: pose proof PreH24 as LegacyPreH24.
  all: pose proof PreH27 as LegacyPreH27.
  all: pose proof PreH34 as LegacyPreH36.
  all: pose proof PreH35 as LegacyPreH37.
  all: pose proof PreH36 as LegacyPreH38.
  all: pose proof PreH37 as LegacyPreH39.
  all: pose proof PreH39 as LegacyPreH41.
  all: pose proof PreH40 as LegacyPreH42.
  all: pose proof PreH41 as LegacyPreH43.
  all: pose proof PreH42 as LegacyPreH44.
  all: pose proof PreH43 as LegacyPreH45.
  all: pose proof PreH44 as LegacyPreH46.
  all: pose proof PreH45 as LegacyPreH47.
  all: pose proof PreH47 as LegacyPreH49.

  all: (let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in repeat match goal with
  | H : StreetlightPrefixProgress ?w ?p ?d |- _ =>
    let F := fresh "HF" in assert (F : StreetlightPrefixProgressFacts w p d) by (split; [lia | exact H]); clear H; rename F into H
  | H : StreetlightInfRows ?t ?n ?r |- _ =>
    let F := fresh "HF" in assert (F : StreetlightInfRowsFacts t n r) by
      (apply (proj2 (streetlight_inf_rows_equiv t n r ltac:(lia) ltac:(street_shape_term t n))); exact H); clear H; rename F into H
  | H : StreetlightInfProgress ?t ?n ?r ?c |- _ =>
    let F := fresh "HF" in assert (F : StreetlightInfProgressFacts t n r c) by
      (apply (proj2 (streetlight_inf_progress_equiv t n r c ltac:(lia) ltac:(lia) ltac:(street_shape_term t n))); exact H); clear H; rename F into H
  | H : StreetlightLengthsDone ?p ?w ?lt ?rt ?n ?s ?k |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLengthsDoneFacts p w lt rt n s k) by
      (apply (proj2 (streetlight_lengths_equiv p w lt rt n s k ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightLeftProgress ?p ?w ?lt ?rt ?n ?s ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftProgressFacts p w lt rt n s k l) by
      (apply (proj2 (streetlight_left_equiv p w lt rt n s k l ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightLeftEndpointReady ?p ?w ?lt ?rt ?n ?s ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftEndpointReadyFacts p w lt rt n s k l) by
      (apply (proj2 (streetlight_ready_equiv p w lt rt n s k l ltac:(lia) ltac:(street_shape_term lt n) ltac:(street_shape_term rt n))); exact H); clear H; rename F into H
  | H : StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b |- _ =>
    let F := fresh "HF" in assert (F : StreetlightFinalCandidatesFacts p w lt rt s a b) by
      (apply (proj2 (streetlight_final_equiv p w lt rt s a b ltac:(lia))); exact H); clear H; rename F into H
  end).
  all: assert (Hrange_PreH38 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < n)) -> ((0 <= (Znth k_5 pos_l 0)) /\ ((Znth k_5 pos_l 0) <= 8000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH38 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH39 z ltac:(lia)); lia).
  all: assert (Hrange_PreH40 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < n)) -> ((1 <= (Znth k_7 power_l 0)) /\ ((Znth k_7 power_l 0) <= 100)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH41 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH42 z ltac:(lia)); lia).
  all: assert (Hrange_PreH41 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 <= n)) -> ((0 <= (Znth k_8 prefix_l 0)) /\ ((Znth k_8 prefix_l 0) <= 5000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH43 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH44 z ltac:(lia)); lia).
  all: (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end).

  
  Exists prefix_l (replace_Znth left
      (replace_Znth right best
        (Znth left left_table inhabitant))
      left_table) right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    replace ((&("dp_l")) + (left * n + right) * sizeof (INT)) with
      ((&("dp_l")) + left * n * sizeof (INT) + right * sizeof (INT)) by lia.
    sep_apply_l_atomic
      (IntArray.missing_i_merge_to_full
        ((&("dp_l")) + left * n * sizeof (INT)) right n best
        (Znth left left_table inhabitant)).
    + dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; lia.
    + change (IntArray.full
        ((&("dp_l")) + left * n * sizeof (INT)) n
        (replace_Znth right best
          (Znth left left_table inhabitant))) with
        (IntArray2.ElemArray.full
          (IntArray2.row_addr (&("dp_l")) n left) n
          (replace_Znth right best
            (Znth left left_table inhabitant))).
      sep_apply_l_atomic
        (IntArray2.missing_i_merge_to_full
          (&("dp_l")) left n n left_table
          (replace_Znth right best
            (Znth left left_table inhabitant))).
      * dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; lia.
      * cancel.
  - split_pures.
    all: try solve [dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; auto].
    all: try solve [dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; lia].
    all: try solve [dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; intros Hright; rewrite Hright;
                    exact (LegacyPreH46 left ltac:(lia))].
    all: try solve [
      dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])];
      intros pending_right Hpending;
      pose proof LegacyPreH49 as Hshape_pending;
      unfold StreetlightLeftProgressFacts, StreetlightLengthsDoneFacts,
        StreetlightTableShape in Hshape_pending;
      destruct Hshape_pending as [[[Htable_len_pending _] _] _];
      rewrite Znth_replace_Znth_Diff by lia;
      apply LegacyPreH45; lia
    ].
    all: dump_pre_spatial; (try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])].
    assert (Hprogress_updated :
      StreetlightLeftProgressFacts pos_l power_l
        (replace_Znth left
          (replace_Znth right best
            (Znth left left_table inhabitant))
          left_table)
        right_table n start len left).
    { exact (StreetlightLeftProgress_replace_current__right_remain_e
        pos_l power_l left_table right_table n start len left
        right best inhabitant ltac:(lia) ltac:(lia) LegacyPreH14 LegacyPreH49). }
    assert (Hentry :
      StreetlightLeftEntryCorrectFacts pos_l power_l start left right best).
    { exact (StreetlightLeftEntryCorrect_right_choice__right_remain_e
        pos_l power_l prefix_l left_table right_table n start
        len left right total remain best inhabitant LegacyPreH36 LegacyPreH37
        ltac:(lia) LegacyPreH14 ltac:(lia) LegacyPreH10 LegacyPreH3 LegacyPreH21
        ltac:(rewrite <- LegacyPreH1; exact LegacyPreH23) LegacyPreH24 LegacyPreH27 LegacyPreH47 LegacyPreH49). }
    pose proof LegacyPreH49 as Hshape.
    unfold StreetlightLeftProgressFacts, StreetlightLengthsDoneFacts,
      StreetlightTableShape in Hshape.
    destruct Hshape as [[[Htable_len Hrow_len] _] _].
    unfold StreetlightLeftEndpointReadyFacts.
    split.
    + exact Hprogress_updated.
    + replace (left + len - 1) with right by lia.
      rewrite Znth_replace_Znth_Same by lia.
      rewrite Znth_replace_Znth_Same.
      * exact Hentry.
      * rewrite (Znth_indep left_table left inhabitant nil) by lia.
        rewrite Hrow_len by lia.
        lia.
all: try (lazymatch goal with |- _ |-- ?R => lazymatch R with context [IntArray.undef_seg _ _ _] => (elim_emp; sepcon_right_assoc; repeat match goal with | |- ?P ** _ |-- _ => progress (cancel P) | |- ?P |-- ?P => cancel end; try cancel) end end).
all: try solve [(repeat first [progress (rewrite Z.max_l by lia) | progress (rewrite Z.max_r by lia) |
                progress (rewrite Z.min_l by lia) | progress (rewrite Z.min_r by lia)]; lia)]. Qed.

Lemma proof_of_solve_entail_wit_17_6_split_goal_1 : solve_entail_wit_17_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH20.
  unfold StreetlightLeftEndpointReady. split.
  - exact PreH51.
  - unfold StreetlightLeftEntryCorrect. right. right.
    repeat split; try lia.
    assert (Hleft : left = start) by lia.
    rewrite Hleft.
    rewrite (Znth_indep left_table start nil inhabitant) by lia.
    rewrite <- PreH19. apply PreH47. lia.
Qed.

Lemma proof_of_solve_entail_wit_17_6_split_goal_2 : solve_entail_wit_17_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; assert (Hleft : left = start) by lia;
    rewrite Hleft; rewrite <- PreH19; apply PreH47; lia.
Qed.









Lemma proof_of_solve_entail_wit_17_6 : solve_entail_wit_17_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_17_6_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_17_6_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_18_split_goal_1 : solve_entail_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HshapeL : StreetlightTableShape left_table n).
  { apply (proj2 (streetlight_shape_Forall left_table n)); split; assumption. }
  assert (HshapeR : StreetlightTableShape right_table n).
  { apply (proj2 (streetlight_shape_Forall right_table n)); split; assumption. }
  assert (HprefixF : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply (proj2 (streetlight_prefix_equiv power_l prefix_l n)); split; assumption. }
  assert (HreadyF : StreetlightLeftEndpointReadyFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_ready_equiv pos_l power_l left_table right_table n start len left ltac:(lia) HshapeL HshapeR)); assumption. }
  assert (HposB : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    assert (Hl : Forall (Z.le 0) pos_l) by assumption.
    assert (Hu : Forall (Z.ge 8000) pos_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  assert (HpowerB : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
    assert (Hl : Forall (Z.le 1) power_l) by assumption.
    assert (Hu : Forall (Z.ge 100) power_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  pose proof (streetlight_right_predecessor_bounds__right_second
    pos_l power_l prefix_l left_table right_table inhabitant
    n start len left right total inf
    ltac:(assumption) ltac:(assumption) HposB ltac:(assumption) HpowerB
    HprefixF ltac:(assumption) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    HreadyF ltac:(subst; assumption)) as Hbound.
  replace (left + len - 1 - 1) with (right - 1) by lia.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_18_split_goal_2 : solve_entail_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HshapeL : StreetlightTableShape left_table n).
  { apply (proj2 (streetlight_shape_Forall left_table n)); split; assumption. }
  assert (HshapeR : StreetlightTableShape right_table n).
  { apply (proj2 (streetlight_shape_Forall right_table n)); split; assumption. }
  assert (HprefixF : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply (proj2 (streetlight_prefix_equiv power_l prefix_l n)); split; assumption. }
  assert (HreadyF : StreetlightLeftEndpointReadyFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_ready_equiv pos_l power_l left_table right_table n start len left ltac:(lia) HshapeL HshapeR)); assumption. }
  assert (HposB : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    assert (Hl : Forall (Z.le 0) pos_l) by assumption.
    assert (Hu : Forall (Z.ge 8000) pos_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  assert (HpowerB : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
    assert (Hl : Forall (Z.le 1) power_l) by assumption.
    assert (Hu : Forall (Z.ge 100) power_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  pose proof (streetlight_right_predecessor_bounds__right_second
    pos_l power_l prefix_l left_table right_table inhabitant
    n start len left right total inf
    ltac:(assumption) ltac:(assumption) HposB ltac:(assumption) HpowerB
    HprefixF ltac:(assumption) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    HreadyF ltac:(subst; assumption)) as Hbound.
  replace (left + len - 1 - 1) with (right - 1) by lia.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_18 : solve_entail_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_18_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_18_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_19_split_goal_1 : solve_entail_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst right.
  match goal with
  | |- context [Znth ?j (Znth ?i ?table ?default) 0] =>
  pose proof (streetlight_candidate_bound__right_candidates power_l pos_l prefix_l
    n total left (left + len - 1) left
    (Znth j (Znth i table default) 0) len
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence || lia)
    ltac:(congruence || lia)) as Hbound
  end.
  tauto.
Qed.

Lemma proof_of_solve_entail_wit_19_split_goal_2 : solve_entail_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst right.
  match goal with
  | |- context [Znth ?j (Znth ?i ?table ?default) 0] =>
  pose proof (streetlight_candidate_bound__right_candidates power_l pos_l prefix_l
    n total left (left + len - 1) left
    (Znth j (Znth i table default) 0) len
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence || lia)
    ltac:(congruence || lia)) as Hbound
  end.
  tauto.
Qed.

Lemma proof_of_solve_entail_wit_19 : solve_entail_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_19_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_19_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_20_1_split_goal_1 : solve_entail_wit_20_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HshapeL : StreetlightTableShape left_table n).
  { apply (proj2 (streetlight_shape_Forall left_table n)); split; assumption. }
  assert (HshapeR : StreetlightTableShape right_table n).
  { apply (proj2 (streetlight_shape_Forall right_table n)); split; assumption. }
  assert (HprefixF : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply (proj2 (streetlight_prefix_equiv power_l prefix_l n)); split; assumption. }
  assert (HreadyF : StreetlightLeftEndpointReadyFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_ready_equiv pos_l power_l left_table right_table n start len left ltac:(lia) HshapeL HshapeR)); assumption. }
  assert (HposB : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    assert (Hl : Forall (Z.le 0) pos_l) by assumption.
    assert (Hu : Forall (Z.ge 8000) pos_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  assert (HpowerB : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
    assert (Hl : Forall (Z.le 1) power_l) by assumption.
    assert (Hu : Forall (Z.ge 100) power_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  pose proof (streetlight_right_predecessor_bounds__right_bounds_b
    pos_l power_l prefix_l left_table right_table inhabitant
    n start total len left right inf
    ltac:(assumption) ltac:(assumption) HposB ltac:(assumption) HpowerB
    ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) HprefixF
    ltac:(lia) ltac:(subst; assumption) HreadyF) as Hbound.
  replace (left + len - 1 - 1) with (right - 1) by lia.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_20_1_split_goal_2 : solve_entail_wit_20_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HshapeL : StreetlightTableShape left_table n).
  { apply (proj2 (streetlight_shape_Forall left_table n)); split; assumption. }
  assert (HshapeR : StreetlightTableShape right_table n).
  { apply (proj2 (streetlight_shape_Forall right_table n)); split; assumption. }
  assert (HprefixF : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply (proj2 (streetlight_prefix_equiv power_l prefix_l n)); split; assumption. }
  assert (HreadyF : StreetlightLeftEndpointReadyFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_ready_equiv pos_l power_l left_table right_table n start len left ltac:(lia) HshapeL HshapeR)); assumption. }
  assert (HposB : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    assert (Hl : Forall (Z.le 0) pos_l) by assumption.
    assert (Hu : Forall (Z.ge 8000) pos_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  assert (HpowerB : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
    assert (Hl : Forall (Z.le 1) power_l) by assumption.
    assert (Hu : Forall (Z.ge 100) power_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  pose proof (streetlight_right_predecessor_bounds__right_bounds_b
    pos_l power_l prefix_l left_table right_table inhabitant
    n start total len left right inf
    ltac:(assumption) ltac:(assumption) HposB ltac:(assumption) HpowerB
    ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) HprefixF
    ltac:(lia) ltac:(subst; assumption) HreadyF) as Hbound.
  replace (left + len - 1 - 1) with (right - 1) by lia.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_20_1 : solve_entail_wit_20_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_20_1_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_20_1_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_20_2_split_goal_1 : solve_entail_wit_20_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HshapeL : StreetlightTableShape left_table n).
  { apply (proj2 (streetlight_shape_Forall left_table n)); split; assumption. }
  assert (HshapeR : StreetlightTableShape right_table n).
  { apply (proj2 (streetlight_shape_Forall right_table n)); split; assumption. }
  assert (HprefixF : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply (proj2 (streetlight_prefix_equiv power_l prefix_l n)); split; assumption. }
  assert (HreadyF : StreetlightLeftEndpointReadyFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_ready_equiv pos_l power_l left_table right_table n start len left ltac:(lia) HshapeL HshapeR)); assumption. }
  assert (HposB : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    assert (Hl : Forall (Z.le 0) pos_l) by assumption.
    assert (Hu : Forall (Z.ge 8000) pos_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  assert (HpowerB : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
    assert (Hl : Forall (Z.le 1) power_l) by assumption.
    assert (Hu : Forall (Z.ge 100) power_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  pose proof (streetlight_right_predecessor_bounds__right_bounds_b
    pos_l power_l prefix_l left_table right_table inhabitant
    n start total len left right inf
    ltac:(assumption) ltac:(assumption) HposB ltac:(assumption) HpowerB
    ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) HprefixF
    ltac:(lia) ltac:(subst; assumption) HreadyF) as Hbound.
  replace (left + len - 1 - 1) with (right - 1) by lia.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_20_2_split_goal_2 : solve_entail_wit_20_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HshapeL : StreetlightTableShape left_table n).
  { apply (proj2 (streetlight_shape_Forall left_table n)); split; assumption. }
  assert (HshapeR : StreetlightTableShape right_table n).
  { apply (proj2 (streetlight_shape_Forall right_table n)); split; assumption. }
  assert (HprefixF : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply (proj2 (streetlight_prefix_equiv power_l prefix_l n)); split; assumption. }
  assert (HreadyF : StreetlightLeftEndpointReadyFacts pos_l power_l left_table right_table n start len left).
  { apply (proj2 (streetlight_ready_equiv pos_l power_l left_table right_table n start len left ltac:(lia) HshapeL HshapeR)); assumption. }
  assert (HposB : forall k, 0 <= k < n -> 0 <= Znth k pos_l 0 <= 8000).
  { intros k Hk.
    assert (Hl : Forall (Z.le 0) pos_l) by assumption.
    assert (Hu : Forall (Z.ge 8000) pos_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  assert (HpowerB : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
    assert (Hl : Forall (Z.le 1) power_l) by assumption.
    assert (Hu : Forall (Z.ge 100) power_l) by assumption.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hl k ltac:(lia)) as Hb1.
    pose proof (proj1 (MonotonicList.Forall_Znth _ 0 _) Hu k ltac:(lia)) as Hb2.
    lia. }
  pose proof (streetlight_right_predecessor_bounds__right_bounds_b
    pos_l power_l prefix_l left_table right_table inhabitant
    n start total len left right inf
    ltac:(assumption) ltac:(assumption) HposB ltac:(assumption) HpowerB
    ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) HprefixF
    ltac:(lia) ltac:(subst; assumption) HreadyF) as Hbound.
  replace (left + len - 1 - 1) with (right - 1) by lia.
  lia.
Qed.

Lemma proof_of_solve_entail_wit_20_2 : solve_entail_wit_20_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_20_2_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_20_2_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_21_1_split_goal_1 : solve_entail_wit_21_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst right.
  match goal with
  | |- context [Znth ?j (Znth ?i ?table ?default) 0] =>
  pose proof (streetlight_candidate_bound__right_candidates power_l pos_l prefix_l
    n total left (left + len - 1) (left + len - 1 - 1)
    (Znth j (Znth i table default) 0) len
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence || lia)
    ltac:(congruence || lia)) as Hbound
  end.
  tauto.
Qed.

Lemma proof_of_solve_entail_wit_21_1_split_goal_2 : solve_entail_wit_21_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst right.
  match goal with
  | |- context [Znth ?j (Znth ?i ?table ?default) 0] =>
  pose proof (streetlight_candidate_bound__right_candidates power_l pos_l prefix_l
    n total left (left + len - 1) (left + len - 1 - 1)
    (Znth j (Znth i table default) 0) len
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence || lia)
    ltac:(congruence || lia)) as Hbound
  end.
  tauto.
Qed.

Lemma proof_of_solve_entail_wit_21_1 : solve_entail_wit_21_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_21_1_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_21_1_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_21_2_split_goal_1 : solve_entail_wit_21_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst right.
  match goal with
  | |- context [Znth ?j (Znth ?i ?table ?default) 0] =>
  pose proof (streetlight_candidate_bound__right_candidates power_l pos_l prefix_l
    n total left (left + len - 1) (left + len - 1 - 1)
    (Znth j (Znth i table default) 0) len
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence || lia)
    ltac:(congruence || lia)) as Hbound
  end.
  tauto.
Qed.

Lemma proof_of_solve_entail_wit_21_2_split_goal_2 : solve_entail_wit_21_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst right.
  match goal with
  | |- context [Znth ?j (Znth ?i ?table ?default) 0] =>
  pose proof (streetlight_candidate_bound__right_candidates power_l pos_l prefix_l
    n total left (left + len - 1) (left + len - 1 - 1)
    (Znth j (Znth i table default) 0) len
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(congruence || lia)
    ltac:(congruence || lia)) as Hbound
  end.
  tauto.
Qed.

Lemma proof_of_solve_entail_wit_21_2 : solve_entail_wit_21_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_21_2_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_21_2_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_22_1 : solve_entail_wit_22_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpower : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
    match goal with H : Forall (Z.le 1) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) H k ltac:(lia)) end.
    match goal with H : Forall (Z.ge 100) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) H k ltac:(lia)) end.
    lia. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply streetlight_prefix_equiv; split; assumption. }
  pose proof (streetlight_prefix_remaining_bounds__right_first power_l prefix_l n left right total
    ltac:(assumption) Hpower Hprefix ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hremaining.
  assert (Hleft_shape : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall; split; assumption. }
  assert (Hright_shape : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall; split; assumption. }
  destruct Hleft_shape as [Hleft_table_len Hleft_row_len].
  destruct Hright_shape as [Hright_table_len Hright_row_len].
  assert (Hleftlen : Zlength (Znth left left_table inhabitant) = n).
  { rewrite (Znth_indep left_table left inhabitant (@nil Z)) by lia.
    apply Hleft_row_len; lia. }
  assert (Hrightlen : Zlength (Znth left right_table inhabitant) = n).
  { rewrite (Znth_indep right_table left inhabitant (@nil Z)) by lia.
    apply Hright_row_len; lia. }
  Right.
  Exists prefix_l left_table right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    replace
      ((&("dp_r")) + (left * n + (right - 1)) * sizeof (INT)) with
      ((&("dp_r")) + left * n * sizeof (INT) + (right - 1) * sizeof (INT))
      by lia.
    sep_apply_l_atomic
      (IntArray.missing_i_merge_to_full
         ((&("dp_r")) + left * n * sizeof (INT)) (right - 1) n
         (Znth (right - 1) (Znth left right_table inhabitant) 0)
         (Znth left right_table inhabitant)).
    + dump_pre_spatial; lia.
    + rewrite replace_Znth_Znth by
          lia.
      change
        (IntArray.full ((&("dp_r")) + left * n * sizeof (INT)) n
           (Znth left right_table inhabitant)) with
        (IntArray2.ElemArray.full
           (IntArray2.row_addr (&("dp_r")) n left) n
           (Znth left right_table inhabitant)).
      sep_apply_l_atomic
        (IntArray2.missing_i_merge_to_full
           (&("dp_r")) left n n right_table
           (Znth left right_table inhabitant)).
      * dump_pre_spatial; lia.
      * rewrite replace_Znth_Znth by lia.
        replace
          ((&("dp_l")) + (left * n + (right - 1)) * sizeof (INT)) with
          ((&("dp_l")) + left * n * sizeof (INT) +
             (right - 1) * sizeof (INT)) by lia.
        sep_apply_l_atomic
          (IntArray.missing_i_merge_to_full
             ((&("dp_l")) + left * n * sizeof (INT)) (right - 1) n
             (Znth (right - 1) (Znth left left_table inhabitant) 0)
             (Znth left left_table inhabitant)).
        -- dump_pre_spatial; lia.
        -- rewrite replace_Znth_Znth by
             lia.
           change
             (IntArray.full ((&("dp_l")) + left * n * sizeof (INT)) n
                (Znth left left_table inhabitant)) with
             (IntArray2.ElemArray.full
                (IntArray2.row_addr (&("dp_l")) n left) n
                (Znth left left_table inhabitant)).
           sep_apply_l_atomic
             (IntArray2.missing_i_merge_to_full
                (&("dp_l")) left n n left_table
                (Znth left left_table inhabitant)).
           ++ dump_pre_spatial; lia.
           ++ rewrite replace_Znth_Znth by lia.
              cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try solve [auto]; try lia.
Qed.

Lemma proof_of_solve_entail_wit_22_2 : solve_entail_wit_22_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpower : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
    match goal with H : Forall (Z.le 1) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) H k ltac:(lia)) end.
    match goal with H : Forall (Z.ge 100) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) H k ltac:(lia)) end.
    lia. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply streetlight_prefix_equiv; split; assumption. }
  pose proof (streetlight_prefix_remaining_bounds__right_first power_l prefix_l n left right total
    ltac:(assumption) Hpower Hprefix ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hremaining.
  assert (Hleft_shape : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall; split; assumption. }
  assert (Hright_shape : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall; split; assumption. }
  destruct Hleft_shape as [Hleft_table_len Hleft_row_len].
  destruct Hright_shape as [Hright_table_len Hright_row_len].
  assert (Hleftlen : Zlength (Znth left left_table inhabitant) = n).
  { rewrite (Znth_indep left_table left inhabitant (@nil Z)) by lia.
    apply Hleft_row_len; lia. }
  assert (Hrightlen : Zlength (Znth left right_table inhabitant) = n).
  { rewrite (Znth_indep right_table left inhabitant (@nil Z)) by lia.
    apply Hright_row_len; lia. }
  Right.
  Exists prefix_l left_table right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    replace
      ((&("dp_r")) + (left * n + (right - 1)) * sizeof (INT)) with
      ((&("dp_r")) + left * n * sizeof (INT) + (right - 1) * sizeof (INT))
      by lia.
    sep_apply_l_atomic
      (IntArray.missing_i_merge_to_full
         ((&("dp_r")) + left * n * sizeof (INT)) (right - 1) n
         (Znth (right - 1) (Znth left right_table inhabitant) 0)
         (Znth left right_table inhabitant)).
    + dump_pre_spatial; lia.
    + rewrite replace_Znth_Znth by
          lia.
      change
        (IntArray.full ((&("dp_r")) + left * n * sizeof (INT)) n
           (Znth left right_table inhabitant)) with
        (IntArray2.ElemArray.full
           (IntArray2.row_addr (&("dp_r")) n left) n
           (Znth left right_table inhabitant)).
      sep_apply_l_atomic
        (IntArray2.missing_i_merge_to_full
           (&("dp_r")) left n n right_table
           (Znth left right_table inhabitant)).
      * dump_pre_spatial; lia.
      * rewrite replace_Znth_Znth by lia.
        replace
          ((&("dp_l")) + (left * n + (right - 1)) * sizeof (INT)) with
          ((&("dp_l")) + left * n * sizeof (INT) +
             (right - 1) * sizeof (INT)) by lia.
        sep_apply_l_atomic
          (IntArray.missing_i_merge_to_full
             ((&("dp_l")) + left * n * sizeof (INT)) (right - 1) n
             (Znth (right - 1) (Znth left left_table inhabitant) 0)
             (Znth left left_table inhabitant)).
        -- dump_pre_spatial; lia.
        -- rewrite replace_Znth_Znth by
             lia.
           change
             (IntArray.full ((&("dp_l")) + left * n * sizeof (INT)) n
                (Znth left left_table inhabitant)) with
             (IntArray2.ElemArray.full
                (IntArray2.row_addr (&("dp_l")) n left) n
                (Znth left left_table inhabitant)).
           sep_apply_l_atomic
             (IntArray2.missing_i_merge_to_full
                (&("dp_l")) left n n left_table
                (Znth left left_table inhabitant)).
           ++ dump_pre_spatial; lia.
           ++ rewrite replace_Znth_Znth by lia.
              cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try solve [auto]; try lia.
Qed.

Lemma proof_of_solve_entail_wit_22_3 : solve_entail_wit_22_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpower : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
    match goal with H : Forall (Z.le 1) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) H k ltac:(lia)) end.
    match goal with H : Forall (Z.ge 100) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) H k ltac:(lia)) end.
    lia. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply streetlight_prefix_equiv; split; assumption. }
  pose proof (streetlight_prefix_remaining_bounds__right_first power_l prefix_l n left right total
    ltac:(assumption) Hpower Hprefix ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hremaining.
  assert (Hleft_shape : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall; split; assumption. }
  assert (Hright_shape : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall; split; assumption. }
  destruct Hleft_shape as [Hleft_table_len Hleft_row_len].
  destruct Hright_shape as [Hright_table_len Hright_row_len].
  assert (Hleftlen : Zlength (Znth left left_table inhabitant) = n).
  { rewrite (Znth_indep left_table left inhabitant (@nil Z)) by lia.
    apply Hleft_row_len; lia. }
  assert (Hrightlen : Zlength (Znth left right_table inhabitant) = n).
  { rewrite (Znth_indep right_table left inhabitant (@nil Z)) by lia.
    apply Hright_row_len; lia. }
  Left.
  Exists prefix_l left_table right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    replace
      ((&("dp_r")) + (left * n + (right - 1)) * sizeof (INT)) with
      ((&("dp_r")) + left * n * sizeof (INT) + (right - 1) * sizeof (INT))
      by lia.
    sep_apply_l_atomic
      (IntArray.missing_i_merge_to_full
         ((&("dp_r")) + left * n * sizeof (INT)) (right - 1) n
         (Znth (right - 1) (Znth left right_table inhabitant) 0)
         (Znth left right_table inhabitant)).
    + dump_pre_spatial; lia.
    + rewrite replace_Znth_Znth by
          lia.
      change
        (IntArray.full ((&("dp_r")) + left * n * sizeof (INT)) n
           (Znth left right_table inhabitant)) with
        (IntArray2.ElemArray.full
           (IntArray2.row_addr (&("dp_r")) n left) n
           (Znth left right_table inhabitant)).
      sep_apply_l_atomic
        (IntArray2.missing_i_merge_to_full
           (&("dp_r")) left n n right_table
           (Znth left right_table inhabitant)).
      * dump_pre_spatial; lia.
      * rewrite replace_Znth_Znth by lia.
        replace
          ((&("dp_l")) + (left * n + (right - 1)) * sizeof (INT)) with
          ((&("dp_l")) + left * n * sizeof (INT) +
             (right - 1) * sizeof (INT)) by lia.
        sep_apply_l_atomic
          (IntArray.missing_i_merge_to_full
             ((&("dp_l")) + left * n * sizeof (INT)) (right - 1) n
             (Znth (right - 1) (Znth left left_table inhabitant) 0)
             (Znth left left_table inhabitant)).
        -- dump_pre_spatial; lia.
        -- rewrite replace_Znth_Znth by
             lia.
           change
             (IntArray.full ((&("dp_l")) + left * n * sizeof (INT)) n
                (Znth left left_table inhabitant)) with
             (IntArray2.ElemArray.full
                (IntArray2.row_addr (&("dp_l")) n left) n
                (Znth left left_table inhabitant)).
           sep_apply_l_atomic
             (IntArray2.missing_i_merge_to_full
                (&("dp_l")) left n n left_table
                (Znth left left_table inhabitant)).
           ++ dump_pre_spatial; lia.
           ++ rewrite replace_Znth_Znth by lia.
              cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try solve [auto]; try lia.
Qed.

Lemma proof_of_solve_entail_wit_22_4 : solve_entail_wit_22_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpower : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
    match goal with H : Forall (Z.le 1) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) H k ltac:(lia)) end.
    match goal with H : Forall (Z.ge 100) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) H k ltac:(lia)) end.
    lia. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply streetlight_prefix_equiv; split; assumption. }
  pose proof (streetlight_prefix_remaining_bounds__right_first power_l prefix_l n left right total
    ltac:(assumption) Hpower Hprefix ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hremaining.
  assert (Hleft_shape : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall; split; assumption. }
  assert (Hright_shape : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall; split; assumption. }
  destruct Hleft_shape as [Hleft_table_len Hleft_row_len].
  destruct Hright_shape as [Hright_table_len Hright_row_len].
  assert (Hleftlen : Zlength (Znth left left_table inhabitant) = n).
  { rewrite (Znth_indep left_table left inhabitant (@nil Z)) by lia.
    apply Hleft_row_len; lia. }
  assert (Hrightlen : Zlength (Znth left right_table inhabitant) = n).
  { rewrite (Znth_indep right_table left inhabitant (@nil Z)) by lia.
    apply Hright_row_len; lia. }
  Exists prefix_l left_table right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    replace
      ((&("dp_r")) + (left * n + (right - 1)) * sizeof (INT)) with
      ((&("dp_r")) + left * n * sizeof (INT) + (right - 1) * sizeof (INT))
      by lia.
    sep_apply_l_atomic
      (IntArray.missing_i_merge_to_full
         ((&("dp_r")) + left * n * sizeof (INT)) (right - 1) n
         (Znth (right - 1) (Znth left right_table inhabitant) 0)
         (Znth left right_table inhabitant)).
    + dump_pre_spatial; lia.
    + rewrite replace_Znth_Znth by
          lia.
      change
        (IntArray.full ((&("dp_r")) + left * n * sizeof (INT)) n
           (Znth left right_table inhabitant)) with
        (IntArray2.ElemArray.full
           (IntArray2.row_addr (&("dp_r")) n left) n
           (Znth left right_table inhabitant)).
      sep_apply_l_atomic
        (IntArray2.missing_i_merge_to_full
           (&("dp_r")) left n n right_table
           (Znth left right_table inhabitant)).
      * dump_pre_spatial; lia.
      * rewrite replace_Znth_Znth by lia.
        replace
          ((&("dp_l")) + (left * n + (right - 1)) * sizeof (INT)) with
          ((&("dp_l")) + left * n * sizeof (INT) +
             (right - 1) * sizeof (INT)) by lia.
        sep_apply_l_atomic
          (IntArray.missing_i_merge_to_full
             ((&("dp_l")) + left * n * sizeof (INT)) (right - 1) n
             (Znth (right - 1) (Znth left left_table inhabitant) 0)
             (Znth left left_table inhabitant)).
        -- dump_pre_spatial; lia.
        -- rewrite replace_Znth_Znth by
             lia.
           change
             (IntArray.full ((&("dp_l")) + left * n * sizeof (INT)) n
                (Znth left left_table inhabitant)) with
             (IntArray2.ElemArray.full
                (IntArray2.row_addr (&("dp_l")) n left) n
                (Znth left left_table inhabitant)).
           sep_apply_l_atomic
             (IntArray2.missing_i_merge_to_full
                (&("dp_l")) left n n left_table
                (Znth left left_table inhabitant)).
           ++ dump_pre_spatial; lia.
           ++ rewrite replace_Znth_Znth by lia.
              cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try solve [auto]; try lia.
Qed.

Lemma proof_of_solve_entail_wit_22_5 : solve_entail_wit_22_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpower : forall k, 0 <= k < n -> 1 <= Znth k power_l 0 <= 100).
  { intros k Hk.
    match goal with H : Forall (Z.le 1) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) H k ltac:(lia)) end.
    match goal with H : Forall (Z.ge 100) power_l |- _ =>
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) H k ltac:(lia)) end.
    lia. }
  assert (Hprefix : StreetlightPrefixProgressFacts power_l prefix_l n).
  { apply streetlight_prefix_equiv; split; assumption. }
  pose proof (streetlight_prefix_remaining_bounds__right_first power_l prefix_l n left right total
    ltac:(assumption) Hpower Hprefix ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hremaining.
  assert (Hleft_shape : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall; split; assumption. }
  assert (Hright_shape : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall; split; assumption. }
  destruct Hleft_shape as [Hleft_table_len Hleft_row_len].
  destruct Hright_shape as [Hright_table_len Hright_row_len].
  assert (Hleftlen : Zlength (Znth left left_table inhabitant) = n).
  { rewrite (Znth_indep left_table left inhabitant (@nil Z)) by lia.
    apply Hleft_row_len; lia. }
  assert (Hrightlen : Zlength (Znth left right_table inhabitant) = n).
  { rewrite (Znth_indep right_table left inhabitant (@nil Z)) by lia.
    apply Hright_row_len; lia. }
  prop_apply_p (store_int_range
    ((&("dp_r")) + (left * n + (right - 1)) * sizeof (INT))
    (Znth (right - 1) (Znth left right_table inhabitant) 0)).
  prop_apply_p (store_int_range
    ((&("dp_l")) + (left * n + (right - 1)) * sizeof (INT))
    (Znth (right - 1) (Znth left left_table inhabitant) 0)).
  Intros_p Hright_range.
  Intros_p Hleft_range.
  change Int.max_signed with 2147483647 in Hright_range, Hleft_range.
  Exists prefix_l left_table right_table.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    replace
      ((&("dp_r")) + (left * n + (right - 1)) * sizeof (INT)) with
      ((&("dp_r")) + left * n * sizeof (INT) + (right - 1) * sizeof (INT))
      by lia.
    sep_apply_l_atomic
      (IntArray.missing_i_merge_to_full
         ((&("dp_r")) + left * n * sizeof (INT)) (right - 1) n
         (Znth (right - 1) (Znth left right_table inhabitant) 0)
         (Znth left right_table inhabitant)).
    + dump_pre_spatial; lia.
    + rewrite replace_Znth_Znth by
          lia.
      change
        (IntArray.full ((&("dp_r")) + left * n * sizeof (INT)) n
           (Znth left right_table inhabitant)) with
        (IntArray2.ElemArray.full
           (IntArray2.row_addr (&("dp_r")) n left) n
           (Znth left right_table inhabitant)).
      sep_apply_l_atomic
        (IntArray2.missing_i_merge_to_full
           (&("dp_r")) left n n right_table
           (Znth left right_table inhabitant)).
      * dump_pre_spatial; lia.
      * rewrite replace_Znth_Znth by lia.
        replace
          ((&("dp_l")) + (left * n + (right - 1)) * sizeof (INT)) with
          ((&("dp_l")) + left * n * sizeof (INT) +
             (right - 1) * sizeof (INT)) by lia.
        sep_apply_l_atomic
          (IntArray.missing_i_merge_to_full
             ((&("dp_l")) + left * n * sizeof (INT)) (right - 1) n
             (Znth (right - 1) (Znth left left_table inhabitant) 0)
             (Znth left left_table inhabitant)).
        -- dump_pre_spatial; lia.
        -- rewrite replace_Znth_Znth by
             lia.
           change
             (IntArray.full ((&("dp_l")) + left * n * sizeof (INT)) n
                (Znth left left_table inhabitant)) with
             (IntArray2.ElemArray.full
                (IntArray2.row_addr (&("dp_l")) n left) n
                (Znth left left_table inhabitant)).
           sep_apply_l_atomic
             (IntArray2.missing_i_merge_to_full
                (&("dp_l")) left n n left_table
                (Znth left left_table inhabitant)).
           ++ dump_pre_spatial; lia.
           ++ rewrite replace_Znth_Znth by lia.
              cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try solve [auto]; try lia.
Qed.

Lemma proof_of_solve_entail_wit_23_1 : solve_entail_wit_23_1.
Proof.

  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof PreH1 as LegacyPreH1.
  all: pose proof PreH5 as LegacyPreH5.
  all: pose proof PreH10 as LegacyPreH10.
  all: pose proof PreH12 as LegacyPreH12.
  all: pose proof PreH13 as LegacyPreH13.
  all: pose proof PreH14 as LegacyPreH14.
  all: pose proof PreH15 as LegacyPreH15.
  all: pose proof PreH16 as LegacyPreH16.
  all: pose proof PreH23 as LegacyPreH23.
  all: pose proof PreH24 as LegacyPreH24.
  all: pose proof PreH32 as LegacyPreH34.
  all: pose proof PreH34 as LegacyPreH36.
  all: pose proof PreH35 as LegacyPreH37.
  all: pose proof PreH36 as LegacyPreH38.
  all: pose proof PreH37 as LegacyPreH39.
  all: pose proof PreH38 as LegacyPreH40.
  all: pose proof PreH39 as LegacyPreH41.
  all: pose proof PreH40 as LegacyPreH42.
  all: pose proof PreH43 as LegacyPreH45.
  all: pose proof PreH45 as LegacyPreH47.

  all: repeat match goal with
  | HP : StreetlightPrefixProgress ?w ?p ?d |- _ =>
    let F := fresh "HF" in assert (F : StreetlightPrefixProgressFacts w p d) by (split; [lia | exact HP]); clear HP; rename F into HP
  | HR : StreetlightLeftEndpointReady ?p ?w ?lt ?rt ?n ?st ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftEndpointReadyFacts p w lt rt n st k l) by
      (apply (proj2 (streetlight_ready_equiv p w lt rt n st k l ltac:(lia) ltac:(apply (proj2 (streetlight_shape_Forall lt n)); split; assumption) ltac:(apply (proj2 (streetlight_shape_Forall rt n)); split; assumption))); exact HR); clear HR; rename F into HR
  end.
  all: assert (Hrange_PreH36 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < n)) -> ((0 <= (Znth k_5 pos_l 0)) /\ ((Znth k_5 pos_l 0) <= 8000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH36 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH37 z ltac:(lia)); lia).
  all: assert (Hrange_PreH38 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < n)) -> ((1 <= (Znth k_7 power_l 0)) /\ ((Znth k_7 power_l 0) <= 100)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH39 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH40 z ltac:(lia)); lia).
  all: assert (Hrange_PreH39 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 <= n)) -> ((0 <= (Znth k_8 prefix_l 0)) /\ ((Znth k_8 prefix_l 0) <= 5000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH41 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH42 z ltac:(lia)); lia).
  all: (
  try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end).

  pose proof
    (streetlight_positions_order__right_close_a
      pos_l n LegacyPreH34 LegacyPreH38) as Hmono.
  pose proof LegacyPreH45 as Hprefix.
  unfold StreetlightPrefixProgressFacts in Hprefix.
  destruct Hprefix as [Hprefix_length Hprefix_values].
  pose proof (Hprefix_values n ltac:(lia)) as Htotal_sum.
  rewrite (sublist_self power_l n ltac:(lia)) in Htotal_sum.
  assert (Hsum : sum power_l <= 5000) by lia.
  assert (Hsub : forall lo hi,
    0 <= lo <= hi -> hi <= n ->
    0 <= sum (sublist lo hi power_l)).
  {
    intros lo hi Hlohi Hhi.
    eapply streetlight_sublist_sum_nonnegative__right_close_a; eauto.
  }
  pose proof
    (streetlight_close_interval_right__right_close_a
      pos_l power_l left_table right_table n start len left right
      inf inhabitant LegacyPreH34 LegacyPreH5 Hrange_PreH36 Hmono Hsum Hsub LegacyPreH10
      LegacyPreH12 LegacyPreH13 LegacyPreH14 LegacyPreH15 LegacyPreH16 LegacyPreH1 LegacyPreH23 LegacyPreH24 LegacyPreH47)
    as Hfalse.
  contradiction.
all: try solve [(
  repeat first [progress (rewrite Z.max_l by lia) | progress (rewrite Z.max_r by lia) |
                progress (rewrite Z.min_l by lia) | progress (rewrite Z.min_r by lia)]; lia)]. Qed.

Lemma proof_of_solve_entail_wit_23_2 : solve_entail_wit_23_2.
Proof.

  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof PreH1 as LegacyPreH1.
  all: pose proof PreH3 as LegacyPreH3.
  all: pose proof PreH4 as LegacyPreH4.
  all: pose proof PreH5 as LegacyPreH5.
  all: pose proof PreH8 as LegacyPreH8.
  all: pose proof PreH9 as LegacyPreH9.
  all: pose proof PreH10 as LegacyPreH10.
  all: pose proof PreH11 as LegacyPreH11.
  all: pose proof PreH12 as LegacyPreH12.
  all: pose proof PreH13 as LegacyPreH13.
  all: pose proof PreH14 as LegacyPreH14.
  all: pose proof PreH15 as LegacyPreH15.
  all: pose proof PreH16 as LegacyPreH16.
  all: pose proof PreH19 as LegacyPreH19.
  all: pose proof PreH21 as LegacyPreH21.
  all: pose proof PreH23 as LegacyPreH23.
  all: pose proof PreH25 as LegacyPreH25.
  all: pose proof PreH26 as LegacyPreH26.
  all: pose proof PreH27 as LegacyPreH27.
  all: pose proof PreH28 as LegacyPreH28.
  all: pose proof PreH33 as LegacyPreH35.
  all: pose proof PreH34 as LegacyPreH36.
  all: pose proof PreH35 as LegacyPreH37.
  all: pose proof PreH36 as LegacyPreH38.
  all: pose proof PreH37 as LegacyPreH39.
  all: pose proof PreH38 as LegacyPreH40.
  all: pose proof PreH39 as LegacyPreH41.
  all: pose proof PreH40 as LegacyPreH42.
  all: pose proof PreH41 as LegacyPreH43.
  all: pose proof PreH43 as LegacyPreH45.
  all: pose proof PreH44 as LegacyPreH46.
  all: pose proof PreH46 as LegacyPreH48.

  all: repeat match goal with
  | HP : StreetlightPrefixProgress ?w ?p ?d |- _ =>
    let F := fresh "HF" in assert (F : StreetlightPrefixProgressFacts w p d) by (split; [lia | exact HP]); clear HP; rename F into HP
  | HR : StreetlightLeftEndpointReady ?p ?w ?lt ?rt ?n ?st ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftEndpointReadyFacts p w lt rt n st k l) by
      (apply (proj2 (streetlight_ready_equiv p w lt rt n st k l ltac:(lia) ltac:(apply (proj2 (streetlight_shape_Forall lt n)); split; assumption) ltac:(apply (proj2 (streetlight_shape_Forall rt n)); split; assumption))); exact HR); clear HR; rename F into HR
  end.
  all: assert (Hrange_PreH37 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < n)) -> ((0 <= (Znth k_5 pos_l 0)) /\ ((Znth k_5 pos_l 0) <= 8000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH37 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH38 z ltac:(lia)); lia).
  all: assert (Hrange_PreH39 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < n)) -> ((1 <= (Znth k_7 power_l 0)) /\ ((Znth k_7 power_l 0) <= 100)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH40 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH41 z ltac:(lia)); lia).
  all: assert (Hrange_PreH40 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 <= n)) -> ((0 <= (Znth k_8 prefix_l 0)) /\ ((Znth k_8 prefix_l 0) <= 5000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH42 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH43 z ltac:(lia)); lia).
  all: (
  try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end).

  
  set (right_row :=
    replace_Znth right best
      (Znth left right_table inhabitant)).
  set (right_table_after := replace_Znth left right_row right_table).
  assert (Hminimum :
    StreetlightEndpointMinimumFacts pos_l power_l start left right right best).
  {
    eapply
      (streetlight_right_endpoint_minimum__right_close_b
        pos_l power_l prefix_l left_table right_table
        n start len left right remain best inf inhabitant).
    - exact LegacyPreH1.
    - exact LegacyPreH4.
    - exact LegacyPreH5.
    - exact LegacyPreH10.
    - exact LegacyPreH11.
    - exact LegacyPreH8.
    - exact LegacyPreH9.
    - exact LegacyPreH12.
    - exact LegacyPreH13.
    - exact LegacyPreH14.
    - exact LegacyPreH15.
    - exact LegacyPreH16.
    - exact LegacyPreH19.
    - exact LegacyPreH35.
    - exact LegacyPreH36.
    - exact LegacyPreH39.
    - rewrite <- LegacyPreH3. exact LegacyPreH21.
    - exact LegacyPreH46.
    - exact LegacyPreH48.
    - exact LegacyPreH23.
    - exact LegacyPreH25.
    - exact LegacyPreH26.
    - exact LegacyPreH27.
    - exact LegacyPreH28.
  }
  assert (Hnext :
    StreetlightLeftProgressFacts pos_l power_l left_table right_table_after
      n start len (left + 1)).
  {
    unfold right_table_after, right_row.
    eapply streetlight_close_interval_and_advance__right_close_b.
    - exact LegacyPreH10.
    - exact LegacyPreH12.
    - exact LegacyPreH14.
    - exact LegacyPreH15.
    - exact LegacyPreH16.
    - exact LegacyPreH48.
    - exact Hminimum.
  }
  pose proof LegacyPreH48 as Hready_shape.
  unfold StreetlightLeftEndpointReadyFacts in Hready_shape.
  destruct Hready_shape as [Hprogress_shape _].
  unfold StreetlightLeftProgressFacts in Hprogress_shape.
  destruct Hprogress_shape as [Hdone_shape _].
  unfold StreetlightLengthsDoneFacts in Hdone_shape.
  destruct Hdone_shape as [_ [Hright_shape _]].
  unfold StreetlightTableShape in Hright_shape.
  destruct Hright_shape as [Htable_length Hrow_length].
  assert (Hleft_index : 0 <= left < Zlength right_table) by lia.
  assert (Hrow_length_default :
    Zlength (Znth left right_table inhabitant) = n).
  {
    rewrite
      (Znth_indep right_table left inhabitant (@nil Z)
        Hleft_index).
    apply Hrow_length; lia.
  }
  assert (Hpending :
    forall pending_left,
      0 <= pending_left <= start - len + 1 ->
      Znth start (Znth pending_left right_table_after inhabitant) 0 = inf).
  {
    intros pending_left Hpending_left.
    unfold right_table_after, right_row.
    destruct (Z.eq_dec pending_left left) as [Heq | Hneq].
    - subst pending_left.
      rewrite Znth_replace_Znth_Same by exact Hleft_index.
      rewrite Znth_replace_Znth_Diff by
        (try rewrite Hrow_length_default; try lia).
      apply LegacyPreH45; exact Hpending_left.
    - rewrite Znth_replace_Znth_Diff by
        (try rewrite Htable_length; try lia; exact Hneq).
      apply LegacyPreH45; exact Hpending_left.
  }
  Exists prefix_l left_table right_table_after.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    replace ((&("dp_r")) + (left * n + right) * sizeof (INT))
      with
      ((&("dp_r")) + left * n * sizeof (INT) + right * sizeof (INT))
      by lia.
    sep_apply_l_atomic
      (IntArray.missing_i_merge_to_full
        ((&("dp_r")) + left * n * sizeof (INT)) right n best
        (Znth left right_table inhabitant)).
    + dump_pre_spatial; (
  try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := 
  first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in 
  first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; lia.
    + fold right_row.
      pose proof
        (IntArray2.missing_i_merge_to_full
          (&("dp_r")) left n n right_table right_row ltac:(lia))
        as Hmerge.
      change
        (IntArray2.ElemArray.full
          (IntArray2.row_addr (&("dp_r")) n left) n right_row)
        with
        (IntArray.full
          ((&("dp_r")) + left * n * sizeof (INT)) n right_row)
        in Hmerge.
      sep_apply_l_atomic Hmerge.
      fold right_table_after.
      cancel.
  - split_pures.
    all: dump_pre_spatial; (
  try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := 
  first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in 
  first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])].
    all: try assumption; try lia.
all: try solve [(
  repeat first [progress (rewrite Z.max_l by lia) | progress (rewrite Z.max_r by lia) |
                progress (rewrite Z.min_l by lia) | progress (rewrite Z.min_r by lia)]; lia)]. Qed.

Lemma proof_of_solve_entail_wit_23_3 : solve_entail_wit_23_3.
Proof.

  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof PreH1 as LegacyPreH1.
  all: pose proof PreH3 as LegacyPreH3.
  all: pose proof PreH5 as LegacyPreH5.
  all: pose proof PreH10 as LegacyPreH10.
  all: pose proof PreH12 as LegacyPreH12.
  all: pose proof PreH14 as LegacyPreH14.
  all: pose proof PreH16 as LegacyPreH16.
  all: pose proof PreH23 as LegacyPreH23.
  all: pose proof PreH26 as LegacyPreH26.
  all: pose proof PreH27 as LegacyPreH27.
  all: pose proof PreH28 as LegacyPreH28.
  all: pose proof PreH33 as LegacyPreH35.
  all: pose proof PreH34 as LegacyPreH36.
  all: pose proof PreH35 as LegacyPreH37.
  all: pose proof PreH36 as LegacyPreH38.
  all: pose proof PreH38 as LegacyPreH40.
  all: pose proof PreH39 as LegacyPreH41.
  all: pose proof PreH40 as LegacyPreH42.
  all: pose proof PreH41 as LegacyPreH43.
  all: pose proof PreH43 as LegacyPreH45.
  all: pose proof PreH44 as LegacyPreH46.
  all: pose proof PreH46 as LegacyPreH48.

  all: repeat match goal with
  | HP : StreetlightPrefixProgress ?w ?p ?d |- _ =>
    let F := fresh "HF" in assert (F : StreetlightPrefixProgressFacts w p d) by (split; [lia | exact HP]); clear HP; rename F into HP
  | HR : StreetlightLeftEndpointReady ?p ?w ?lt ?rt ?n ?st ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftEndpointReadyFacts p w lt rt n st k l) by
      (apply (proj2 (streetlight_ready_equiv p w lt rt n st k l ltac:(lia) ltac:(apply (proj2 (streetlight_shape_Forall lt n)); split; assumption) ltac:(apply (proj2 (streetlight_shape_Forall rt n)); split; assumption))); exact HR); clear HR; rename F into HR
  end.
  all: assert (Hrange_PreH37 : forall (k_5: Z) , (((0 <= k_5) /\ (k_5 < n)) -> ((0 <= (Znth k_5 pos_l 0)) /\ ((Znth k_5 pos_l 0) <= 8000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH37 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH38 z ltac:(lia)); lia).
  all: assert (Hrange_PreH39 : forall (k_7: Z) , (((0 <= k_7) /\ (k_7 < n)) -> ((1 <= (Znth k_7 power_l 0)) /\ ((Znth k_7 power_l 0) <= 100)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH40 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH41 z ltac:(lia)); lia).
  all: assert (Hrange_PreH40 : forall (k_8: Z) , (((0 <= k_8) /\ (k_8 <= n)) -> ((0 <= (Znth k_8 prefix_l 0)) /\ ((Znth k_8 prefix_l 0) <= 5000)))) by (intros z Hz; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH42 z ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) LegacyPreH43 z ltac:(lia)); lia).
  all: (
  try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end).

  
  pose proof LegacyPreH48 as Hready_shape.
  unfold StreetlightLeftEndpointReadyFacts in Hready_shape.
  cbn in Hready_shape.
  destruct Hready_shape as [Hprogress_shape _].
  unfold StreetlightLeftProgressFacts in Hprogress_shape.
  destruct Hprogress_shape as [Hlengths_shape _].
  unfold StreetlightLengthsDoneFacts in Hlengths_shape.
  destruct Hlengths_shape as
    [Hleft_shape [Hright_shape _]].
  unfold StreetlightTableShape in Hleft_shape, Hright_shape.
  destruct Hleft_shape as [Hleft_table_length Hleft_row_length].
  destruct Hright_shape as [Hright_table_length Hright_row_length].
  assert (Hleft_index_left : 0 <= left < Zlength left_table) by
    (rewrite Hleft_table_length; lia).
  assert (Hleft_index_right : 0 <= left < Zlength right_table) by
    (rewrite Hright_table_length; lia).
  assert (Hright_index :
    0 <= right < Zlength (Znth left right_table inhabitant)).
  {
    rewrite (Znth_indep right_table left inhabitant (@nil Z)
               Hleft_index_right).
    rewrite Hright_row_length by lia.
    lia.
  }
  pose proof
    (Znth_indep left_table left inhabitant (@nil Z)
       Hleft_index_left) as Hleft_default.
  pose proof
    (Znth_indep right_table left inhabitant (@nil Z)
       Hleft_index_right) as Hright_default.
  pose proof LegacyPreH46 as Hprefix_progress.
  unfold StreetlightPrefixProgressFacts in Hprefix_progress.
  destruct Hprefix_progress as [Hprefix_length Hprefix_value].
  assert (Htotal_sum : sum power_l = total).
  {
    rewrite LegacyPreH3.
    rewrite Hprefix_value by lia.
    rewrite (sublist_self power_l n) by lia.
    reflexivity.
  }
  assert (Hinterval_sum :
    Znth right prefix_l 0 - Znth left prefix_l 0 =
      sum (sublist left right power_l)).
  {
    rewrite Hprefix_value by lia.
    rewrite Hprefix_value by lia.
    rewrite (sublist_split 0 right left power_l) by lia.
    rewrite sum_app.
    lia.
  }
  assert (Hremaining :
    remain = sum power_l - sum (sublist left right power_l)) by lia.
  assert (Hminimum :
    StreetlightEndpointMinimumFacts
      pos_l power_l start left right right best).
  {
    eapply
      (streetlight_close_endpoint_right__right_close_c
         pos_l power_l left_table right_table n start len left right
         inf remain best).
    - exact LegacyPreH1.
    - exact LegacyPreH5.
    - exact LegacyPreH35.
    - exact LegacyPreH36.
    - exact Hrange_PreH37.
    - exact Hrange_PreH39.
    - lia.
    - exact LegacyPreH10.
    - exact LegacyPreH12.
    - lia.
    - exact LegacyPreH16.
    - exact LegacyPreH14.
    - exact Hremaining.
    - rewrite <- Hright_default. exact LegacyPreH23.
    - rewrite <- Hright_default. exact LegacyPreH26.
    - rewrite <- Hleft_default. exact LegacyPreH27.
    - rewrite <- Hright_default. exact LegacyPreH28.
    - exact LegacyPreH48.
  }
  set (right_table_after :=
    replace_Znth left
      (replace_Znth right best
         (Znth left right_table inhabitant))
      right_table).
  assert (Hnext :
    StreetlightLeftProgressFacts
      pos_l power_l left_table right_table_after n start len (left + 1)).
  {
    unfold right_table_after.
    rewrite Hright_default.
    eapply streetlight_close_interval_right__right_close_c;
      eauto; lia.
  }
  assert (Hpending_left :
    forall pending_left,
      0 <= pending_left <= start - len + 1 ->
      Znth start (Znth pending_left right_table_after inhabitant) 0 = inf).
  {
    intros pending_left Hpending.
    unfold right_table_after.
    destruct (Z.eq_dec pending_left left) as [Hsame | Hdiff].
    - subst pending_left.
      rewrite Znth_replace_Znth_Same by exact Hleft_index_right.
      rewrite Znth_replace_Znth_Diff by
        (try rewrite Hright_row_length by lia; lia).
      apply LegacyPreH45. lia.
    - rewrite Znth_replace_Znth_Diff by
        (try rewrite Hright_table_length; try lia; exact Hdiff).
      apply LegacyPreH45. exact Hpending.
  }
  Exists prefix_l left_table right_table_after.
  split_pure_spatial.
  - try cancel (IntArray.undef_seg (&("pre")) (n+1) 51); try cancel (IntArray.undef_seg (&("dp_l")) (n*n) 2500); try cancel (IntArray.undef_seg (&("dp_r")) (n*n) 2500).
    replace ((&("dp_r")) + (left * n + right) * sizeof (INT))
      with ((&("dp_r")) + left * n * sizeof (INT) + right * sizeof (INT))
      by (rewrite sizeof_int; lia).
    sep_apply_l_atomic
      (IntArray.missing_i_merge_to_full
         ((&("dp_r")) + left * n * sizeof (INT)) right n best
         (Znth left right_table inhabitant)).
    + dump_pre_spatial; (
  try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := 
  first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in 
  first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; lia.
    + pose proof
        (IntArray2.missing_i_merge_to_full
           (&("dp_r")) left n n right_table
           (replace_Znth right best
              (Znth left right_table inhabitant))
           ltac:(lia)) as Hmerge.
      change
        (IntArray2.ElemArray.full
           (IntArray2.row_addr (&("dp_r")) n left) n
           (replace_Znth right best
              (Znth left right_table inhabitant)))
        with
        (IntArray.full ((&("dp_r")) + left * n * sizeof (INT)) n
           (replace_Znth right best
              (Znth left right_table inhabitant)))
        in Hmerge.
      sep_apply_l_atomic Hmerge.
      unfold right_table_after.
      cancel.
  - split_pures.
    all: dump_pre_spatial; (
  try match goal with
  | |- StreetlightPrefixProgress _ _ _ => apply streetlight_prefix_public
  | |- StreetlightInfRows _ _ _ => apply streetlight_inf_rows_public; [lia |]
  | |- StreetlightInfProgress _ _ _ _ => apply streetlight_inf_progress_public; [lia |lia|]
  | |- StreetlightLengthsDone _ _ _ _ _ _ _ => apply streetlight_lengths_public; [lia |]
  | |- StreetlightLeftProgress _ _ _ _ _ _ _ _ => apply streetlight_left_public; [lia |]
  | |- StreetlightLeftEndpointReady _ _ _ _ _ _ _ _ => apply streetlight_ready_public; [lia |]
  | |- StreetlightFinalCandidates ?p ?w ?lt ?rt ?s ?a ?b => apply (proj1 (streetlight_final_equiv p w lt rt s a b ltac:(lia)))
  | |- StreetlightTourMinimumEnergy ?p ?w ?s ?a =>
      apply (streetlight_interval_minimum_is_global p w s a);
      [lia | lia |
       intros k Hk; match goal with
       | H : forall j : Z, _ -> Znth j p 0 < Znth (j + 1) p 0 |- _ => apply H; lia
       end |
       assumption | assumption |]
  end); try solve [(let rec street_shape_term t n := 
  first [assumption |
    apply (proj2 (streetlight_shape_Forall t n)); split; assumption |
    match t with
    | replace_Znth ?r (replace_Znth ?c ?v (Znth ?r ?old ?d)) ?old =>
      apply (streetlight_shape_update old n r c v d); [street_shape_term old n | lia]
    end |
    match goal with
    | H : StreetlightInfRowsFacts t n _ |- _ => exact (proj1 H)
    | H : StreetlightInfProgressFacts t n _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLengthsDoneFacts _ _ t _ n _ _ |- _ => exact (proj1 H)
    | H : StreetlightLengthsDoneFacts _ _ _ t n _ _ |- _ => exact (proj1 (proj2 H))
    | H : StreetlightLeftProgressFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 H))
    | H : StreetlightLeftProgressFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ t _ n _ _ _ |- _ => exact (proj1 (proj1 (proj1 H)))
    | H : StreetlightLeftEndpointReadyFacts _ _ _ t n _ _ _ |- _ => exact (proj1 (proj2 (proj1 (proj1 H))))
    end] in 
  first [assumption |
    match goal with
    | |- Forall (eq ?n) (map StreetlightRowLength ?t) =>
      apply (proj2 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n)))
    | |- Zlength ?t = ?n =>
      first [apply (proj1 (proj1 (streetlight_shape_Forall t n) ltac:(street_shape_term t n))) |
        rewrite !Zlength_app, !Zlength_cons, ?Zlength_nil, ?Zlength_replace_Znth; lia]
    end])]; try assumption; try lia.
all: try solve [(
  repeat first [progress (rewrite Z.max_l by lia) | progress (rewrite Z.max_r by lia) |
                progress (rewrite Z.min_l by lia) | progress (rewrite Z.min_r by lia)]; lia)]. Qed.

Lemma proof_of_solve_entail_wit_23_4_split_goal_1 : solve_entail_wit_23_4_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 repeat match goal with
  | HP : StreetlightPrefixProgress ?w ?p ?d |- _ =>
    let F := fresh "HF" in assert (F : StreetlightPrefixProgressFacts w p d) by (split; [lia | exact HP]); clear HP; rename F into HP
  | HR : StreetlightLeftEndpointReady ?p ?w ?lt ?rt ?n ?st ?k ?l |- _ =>
    let F := fresh "HF" in assert (F : StreetlightLeftEndpointReadyFacts p w lt rt n st k l) by
      (apply (proj2 (streetlight_ready_equiv p w lt rt n st k l ltac:(lia) ltac:(apply (proj2 (streetlight_shape_Forall lt n)); split; assumption) ltac:(apply (proj2 (streetlight_shape_Forall rt n)); split; assumption))); exact HR); clear HR; rename F into HR
  end.
 rewrite <- PreH3.
 apply streetlight_left_public; [lia |].
 eapply (streetlight_close_interval_right__right_close_d pos_l power_l left_table right_table inhabitant n start len left right inf); eauto.
Qed.

Lemma proof_of_solve_entail_wit_23_4_split_goal_2 : solve_entail_wit_23_4_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 all: rewrite PreH20; apply Z.le_max_l.
Qed.









Lemma proof_of_solve_entail_wit_23_4 : solve_entail_wit_23_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_23_4_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_23_4_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_24_split_goal_1 : solve_entail_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hl : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall; auto. }
  assert (Hr : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall; auto. }
  apply (proj1 (streetlight_lengths_equiv pos_l power_l left_table right_table n (c - 1) (len + 1) ltac:(lia) Hl Hr)).
  rewrite <- PreH3.
  eapply streetlight_lengths_done_succ__length_close_b.
  - apply (proj2 (streetlight_left_equiv pos_l power_l left_table right_table n start len left ltac:(lia) Hl Hr)); exact PreH34.
  - intros query_left Hquery_left Hquery_right Hquery_contains. lia.
Qed.

Lemma proof_of_solve_entail_wit_24_split_goal_2 : solve_entail_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH31; lia.
Qed.

Lemma proof_of_solve_entail_wit_24_split_goal_3 : solve_entail_wit_24_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH30; lia.
Qed.







Lemma proof_of_solve_entail_wit_24 : solve_entail_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_24_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_24_split_goal_2.
  - Goal_apply proof_of_solve_entail_wit_24_split_goal_3.
Qed.

Lemma proof_of_solve_entail_wit_25 : solve_entail_wit_25.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hl : StreetlightTableShape left_table n).
  { apply streetlight_shape_Forall; auto. }
  assert (Hr : StreetlightTableShape right_table n).
  { apply streetlight_shape_Forall; auto. }
  pose proof (proj2 (streetlight_prefix_equiv _ _ _) (conj PreH27 PreH26)) as LegacyPreH26.
  pose proof (proj2 (streetlight_lengths_equiv pos_l power_l left_table right_table n start len ltac:(lia) Hl Hr) PreH28) as LegacyPreH28.
  assert (Hrange_PreH17 : forall i, 0 <= i < n -> 0 <= Znth i pos_l 0 <= 8000).
  { intros i Hi; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH17 i ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH18 i ltac:(lia)); lia. }
  assert (Hrange_PreH19 : forall i, 0 <= i < n -> 1 <= Znth i power_l 0 <= 100).
  { intros i Hi; pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH20 i ltac:(lia)); pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) PreH21 i ltac:(lia)); lia. }
  assert (Hpower_sum : sum power_l <= 5000).
  { unfold StreetlightPrefixProgressFacts in LegacyPreH26.
    destruct LegacyPreH26 as [Hprefix_length Hprefix_values].
    specialize (Hprefix_values n ltac:(lia)).
    rewrite (sublist_self power_l n ltac:(lia)) in Hprefix_values.
    lia. }
  unfold StreetlightLengthsDoneFacts in LegacyPreH28.
  destruct LegacyPreH28 as [Hleft_shape [Hright_shape Hlengths_done]].
  unfold StreetlightTableShape in Hleft_shape, Hright_shape.
  destruct Hleft_shape as [Hleft_table_length Hleft_row_lengths].
  destruct Hright_shape as [Hright_table_length Hright_row_lengths].
  pose proof
    (Hlengths_done n 0 (n - 1)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
    as Hfull_interval.
  unfold StreetlightIntervalCorrectFacts in Hfull_interval.
  destruct Hfull_interval as [Hleft_entry Hright_entry].
  assert (Hleft_default :
    Znth 0 left_table inhabitant = Znth 0 left_table nil).
  { apply Znth_indep.
    lia. }
  assert (Hright_default :
    Znth 0 right_table inhabitant = Znth 0 right_table nil).
  { apply Znth_indep.
    lia. }
  rewrite <- Hleft_default in Hleft_entry.
  rewrite <- Hright_default in Hright_entry.
  pose proof
    (streetlight_final_candidates_cases__final_state
      pos_l power_l left_table right_table n start
      (Znth (n - 1) (Znth 0 left_table inhabitant) 0)
      (Znth (n - 1) (Znth 0 right_table inhabitant) 0)
      PreH15 PreH16 ltac:(lia) ltac:(lia)
      Hrange_PreH17 PreH19 Hrange_PreH19 Hpower_sum Hleft_entry Hright_entry)
    as [Hfinal_candidates Hfinal_case].
  apply (proj1 (streetlight_final_equiv pos_l power_l left_table right_table start _ _ ltac:(lia))) in Hfinal_candidates.
  replace
    ((&("dp_r")) + (0 * n + (n - 1)) * sizeof(INT))
    with
    (((&("dp_r")) + 0 * n * sizeof(INT)) +
      (n - 1) * sizeof(INT)) by ring.
  sep_apply_l_atomic
    (IntArray.missing_i_merge_to_full
      ((&("dp_r")) + 0 * n * sizeof(INT)) (n - 1) n
      (Znth (n - 1) (Znth 0 right_table inhabitant) 0)
      (Znth 0 right_table inhabitant) ltac:(lia)).
  rewrite replace_Znth_Znth.
  match goal with
  | |- IntArray.full _ _ _ ** ?R |-- ?Q =>
      change
        (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp_r")) n 0)
          n (Znth 0 right_table inhabitant) ** R |-- Q)
  end.
  sep_apply_l_atomic
    (IntArray2.missing_i_merge_to_full
      (&("dp_r")) 0 n n right_table
      (Znth 0 right_table inhabitant) ltac:(lia)).
  rewrite replace_Znth_Znth.
  replace
    ((&("dp_l")) + (0 * n + (n - 1)) * sizeof(INT))
    with
    (((&("dp_l")) + 0 * n * sizeof(INT)) +
      (n - 1) * sizeof(INT)) by ring.
  sep_apply_l_atomic
    (IntArray.missing_i_merge_to_full
      ((&("dp_l")) + 0 * n * sizeof(INT)) (n - 1) n
      (Znth (n - 1) (Znth 0 left_table inhabitant) 0)
      (Znth 0 left_table inhabitant) ltac:(lia)).
  rewrite replace_Znth_Znth.
  match goal with
  | |- IntArray.full _ _ _ ** ?R |-- ?Q =>
      change
        (IntArray2.ElemArray.full (IntArray2.row_addr (&("dp_l")) n 0)
          n (Znth 0 left_table inhabitant) ** R |-- Q)
  end.
  sep_apply_l_atomic
    (IntArray2.missing_i_merge_to_full
      (&("dp_l")) 0 n n left_table
      (Znth 0 left_table inhabitant) ltac:(lia)).
  rewrite replace_Znth_Znth.
  Ltac finish_final_case__length_final_state
      right_table_arg left_table_arg prefix_arg
      pos_addr_arg n_arg positions_arg
      power_addr_arg powers_arg prefix_addr_arg
      left_addr_arg right_addr_arg :=
    Exists prefix_arg;
    Exists left_table_arg;
    Exists right_table_arg;
    split_pure_spatial;
    [ cancel (IntArray.full pos_addr_arg n_arg positions_arg);
      cancel (IntArray.full power_addr_arg n_arg powers_arg);
      cancel (IntArray.full prefix_addr_arg (n_arg + 1) prefix_arg);
      cancel (IntArray2.full left_addr_arg n_arg n_arg left_table_arg);
      cancel (IntArray2.full right_addr_arg n_arg n_arg right_table_arg);
      cancel (IntArray.undef_seg prefix_addr_arg (n_arg + 1) 51);
      cancel (IntArray.undef_seg left_addr_arg (n_arg * n_arg) 2500);
      cancel (IntArray.undef_seg right_addr_arg (n_arg * n_arg) 2500)
    | split_pures;
      dump_pre_spatial; 
      first [assumption | lia] ].
  Ltac choose_final_case__length_final_state
      right_table_arg left_table_arg prefix_arg
      pos_addr_arg n_arg positions_arg
      power_addr_arg powers_arg prefix_addr_arg
      left_addr_arg right_addr_arg :=
    let rec choose := first
      [ solve [finish_final_case__length_final_state right_table_arg left_table_arg prefix_arg
          pos_addr_arg n_arg positions_arg power_addr_arg powers_arg prefix_addr_arg
          left_addr_arg right_addr_arg]
      | solve [Left; choose]
      | solve [Right; choose] ] in choose.
  destruct Hfinal_case as
    [Hcase | [Hcase | [Hcase | Hcase]]].
  - destruct Hcase as
      [Hright_inf [Hleft_nonnegative [Hleft_bounded Hleft_finite]]].
    choose_final_case__length_final_state
      right_table left_table prefix_l
      pos n pos_l power power_l (&("pre")) (&("dp_l")) (&("dp_r")).
  - destruct Hcase as
      [Hleft_nonnegative
        [Hleft_bounded
          [Hright_nonnegative [Hright_bounded Hright_finite]]]].
    choose_final_case__length_final_state
      right_table left_table prefix_l
      pos n pos_l power power_l (&("pre")) (&("dp_l")) (&("dp_r")).
  - destruct Hcase as
      [Hleft_nonnegative
        [Hleft_bounded
          [Hright_nonnegative [Hright_bounded Hleft_finite]]]].
    choose_final_case__length_final_state
      right_table left_table prefix_l
      pos n pos_l power power_l (&("pre")) (&("dp_l")) (&("dp_r")).
  - destruct Hcase as
      [Hleft_inf [Hright_nonnegative [Hright_bounded Hright_finite]]].
    choose_final_case__length_final_state
      right_table left_table prefix_l
      pos n pos_l power power_l (&("pre")) (&("dp_l")) (&("dp_r")).
Qed.

Lemma proof_of_solve_entail_wit_26_1_split_goal_1 : solve_entail_wit_26_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj2 (streetlight_final_equiv pos_l power_l left_table right_table start ans_l ans_r ltac:(lia)) ltac:(assumption)) as Hfinal.
  destruct Hfinal as [_ [_ Hmin]].
  rewrite Z.min_l in Hmin by lia.
  rewrite <- PreH3.
  eapply streetlight_interval_minimum_is_global; eauto; try lia.
  intros k Hk. match goal with Hs : forall k : Z, _ |- _ => apply Hs; lia end.
Qed.

Lemma proof_of_solve_entail_wit_26_1_split_goal_spatial : solve_entail_wit_26_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hflat : forall (k : nat) x lo hi m, 0 <= m ->
    store_undef_array_rec (IntArray2.undef_row_store m) x lo hi k |--
    IntArray.undef_full (x + lo * m * 4) (Z.of_nat k * m)).
  { induction k as [|k IH]; intros x lo hi m Hm.
    - cbn [store_undef_array_rec Z.of_nat].
      rewrite Z.mul_0_l, IntArray.undef_full_empty.
      Intros_p Heq. cancel.
    - cbn [store_undef_array_rec].
      sep_apply_l_atomic (IH x (lo+1) hi m Hm).
      unfold IntArray2.undef_row_store, IntArray2.row_addr.
      change (IntArray.undef_full (x + (lo+1)*m*4) (Z.of_nat k*m) **
        IntArray.undef_full (x + lo*m*4) m |--
        IntArray.undef_full (x + lo*m*4) (Z.of_nat (S k)*m)).
      replace (x + (lo+1)*m*4) with ((x+lo*m*4)+m*4) by ring.
      replace (Z.of_nat k*m) with (Z.of_nat (S k)*m-m) by (rewrite Nat2Z.inj_succ; ring).
      sep_apply_r_atomic (IntArray.undef_full_merge_to_undef_full (x+lo*m*4) m (Z.of_nat (S k)*m) ltac:(rewrite Nat2Z.inj_succ; pose proof (Nat2Z.is_nonneg k); nia)).
      change (sizeof(INT)) with 4.
      cancel (IntArray.undef_full (x+lo*m*4) m).
      cancel (IntArray.undef_full ((x+lo*m*4)+m*4) (Z.of_nat (S k)*m-m)).
  }
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_l")) n n left_table).
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_r")) n n right_table).
  unfold IntArray2.undef_full, store_undef_array.
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_l")) 0 n n ltac:(lia)).
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_r")) 0 n n ltac:(lia)).
  rewrite Z2Nat.id by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("pre")) (n+1) prefix_l).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("pre")) (n+1)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_l")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_r")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("pre")) 0 (n+1) 51 ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_l")) 0 (n*n) 2500 ltac:(nia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_r")) 0 (n*n) 2500 ltac:(nia)).
  replace (51-0) with 51 by lia.
  replace (2500-0) with 2500 by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  set (prefix_buffer := IntArray.undef_full (&("pre")) 51).
  set (left_buffer := IntArray.undef_full (&("dp_l")) 2500).
  set (right_buffer := IntArray.undef_full (&("dp_r")) 2500).
  clearbody prefix_buffer left_buffer right_buffer.
  repeat cancel.
Qed.

Lemma proof_of_solve_entail_wit_26_1 : solve_entail_wit_26_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_26_1_split_goal_spatial.
  - Goal_apply proof_of_solve_entail_wit_26_1_split_goal_1.
Qed.

Lemma proof_of_solve_entail_wit_26_2_split_goal_1 : solve_entail_wit_26_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj2 (streetlight_final_equiv pos_l power_l left_table right_table start ans_l ans_r ltac:(lia)) ltac:(assumption)) as Hfinal.
  destruct Hfinal as [_ [_ Hmin]].
  rewrite Z.min_l in Hmin by lia.
  rewrite <- PreH3.
  eapply streetlight_interval_minimum_is_global; eauto; try lia.
  intros k Hk. match goal with Hs : forall k : Z, _ |- _ => apply Hs; lia end.
Qed.

Lemma proof_of_solve_entail_wit_26_2_split_goal_spatial : solve_entail_wit_26_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hflat : forall (k : nat) x lo hi m, 0 <= m ->
    store_undef_array_rec (IntArray2.undef_row_store m) x lo hi k |--
    IntArray.undef_full (x + lo * m * 4) (Z.of_nat k * m)).
  { induction k as [|k IH]; intros x lo hi m Hm.
    - cbn [store_undef_array_rec Z.of_nat].
      rewrite Z.mul_0_l, IntArray.undef_full_empty.
      Intros_p Heq. cancel.
    - cbn [store_undef_array_rec].
      sep_apply_l_atomic (IH x (lo+1) hi m Hm).
      unfold IntArray2.undef_row_store, IntArray2.row_addr.
      change (IntArray.undef_full (x + (lo+1)*m*4) (Z.of_nat k*m) **
        IntArray.undef_full (x + lo*m*4) m |--
        IntArray.undef_full (x + lo*m*4) (Z.of_nat (S k)*m)).
      replace (x + (lo+1)*m*4) with ((x+lo*m*4)+m*4) by ring.
      replace (Z.of_nat k*m) with (Z.of_nat (S k)*m-m) by (rewrite Nat2Z.inj_succ; ring).
      sep_apply_r_atomic (IntArray.undef_full_merge_to_undef_full (x+lo*m*4) m (Z.of_nat (S k)*m) ltac:(rewrite Nat2Z.inj_succ; pose proof (Nat2Z.is_nonneg k); nia)).
      change (sizeof(INT)) with 4.
      cancel (IntArray.undef_full (x+lo*m*4) m).
      cancel (IntArray.undef_full ((x+lo*m*4)+m*4) (Z.of_nat (S k)*m-m)).
  }
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_l")) n n left_table).
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_r")) n n right_table).
  unfold IntArray2.undef_full, store_undef_array.
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_l")) 0 n n ltac:(lia)).
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_r")) 0 n n ltac:(lia)).
  rewrite Z2Nat.id by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("pre")) (n+1) prefix_l).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("pre")) (n+1)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_l")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_r")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("pre")) 0 (n+1) 51 ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_l")) 0 (n*n) 2500 ltac:(nia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_r")) 0 (n*n) 2500 ltac:(nia)).
  replace (51-0) with 51 by lia.
  replace (2500-0) with 2500 by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  set (prefix_buffer := IntArray.undef_full (&("pre")) 51).
  set (left_buffer := IntArray.undef_full (&("dp_l")) 2500).
  set (right_buffer := IntArray.undef_full (&("dp_r")) 2500).
  clearbody prefix_buffer left_buffer right_buffer.
  repeat cancel.
Qed.

Lemma proof_of_solve_entail_wit_26_2 : solve_entail_wit_26_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_26_2_split_goal_spatial.
  - Goal_apply proof_of_solve_entail_wit_26_2_split_goal_1.
Qed.

Lemma proof_of_solve_entail_wit_26_3_split_goal_1 : solve_entail_wit_26_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj2 (streetlight_final_equiv pos_l power_l left_table right_table start ans_l ans_r ltac:(lia)) ltac:(assumption)) as Hfinal.
  destruct Hfinal as [_ [_ Hmin]].
  rewrite Z.min_l in Hmin by lia.
  rewrite <- PreH3.
  eapply streetlight_interval_minimum_is_global; eauto; try lia.
  intros k Hk. match goal with Hs : forall k : Z, _ |- _ => apply Hs; lia end.
Qed.

Lemma proof_of_solve_entail_wit_26_3_split_goal_spatial : solve_entail_wit_26_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hflat : forall (k : nat) x lo hi m, 0 <= m ->
    store_undef_array_rec (IntArray2.undef_row_store m) x lo hi k |--
    IntArray.undef_full (x + lo * m * 4) (Z.of_nat k * m)).
  { induction k as [|k IH]; intros x lo hi m Hm.
    - cbn [store_undef_array_rec Z.of_nat].
      rewrite Z.mul_0_l, IntArray.undef_full_empty.
      Intros_p Heq. cancel.
    - cbn [store_undef_array_rec].
      sep_apply_l_atomic (IH x (lo+1) hi m Hm).
      unfold IntArray2.undef_row_store, IntArray2.row_addr.
      change (IntArray.undef_full (x + (lo+1)*m*4) (Z.of_nat k*m) **
        IntArray.undef_full (x + lo*m*4) m |--
        IntArray.undef_full (x + lo*m*4) (Z.of_nat (S k)*m)).
      replace (x + (lo+1)*m*4) with ((x+lo*m*4)+m*4) by ring.
      replace (Z.of_nat k*m) with (Z.of_nat (S k)*m-m) by (rewrite Nat2Z.inj_succ; ring).
      sep_apply_r_atomic (IntArray.undef_full_merge_to_undef_full (x+lo*m*4) m (Z.of_nat (S k)*m) ltac:(rewrite Nat2Z.inj_succ; pose proof (Nat2Z.is_nonneg k); nia)).
      change (sizeof(INT)) with 4.
      cancel (IntArray.undef_full (x+lo*m*4) m).
      cancel (IntArray.undef_full ((x+lo*m*4)+m*4) (Z.of_nat (S k)*m-m)).
  }
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_l")) n n left_table).
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_r")) n n right_table).
  unfold IntArray2.undef_full, store_undef_array.
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_l")) 0 n n ltac:(lia)).
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_r")) 0 n n ltac:(lia)).
  rewrite Z2Nat.id by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("pre")) (n+1) prefix_l).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("pre")) (n+1)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_l")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_r")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("pre")) 0 (n+1) 51 ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_l")) 0 (n*n) 2500 ltac:(nia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_r")) 0 (n*n) 2500 ltac:(nia)).
  replace (51-0) with 51 by lia.
  replace (2500-0) with 2500 by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  set (prefix_buffer := IntArray.undef_full (&("pre")) 51).
  set (left_buffer := IntArray.undef_full (&("dp_l")) 2500).
  set (right_buffer := IntArray.undef_full (&("dp_r")) 2500).
  clearbody prefix_buffer left_buffer right_buffer.
  repeat cancel.
Qed.

Lemma proof_of_solve_entail_wit_26_3 : solve_entail_wit_26_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_26_3_split_goal_spatial.
  - Goal_apply proof_of_solve_entail_wit_26_3_split_goal_1.
Qed.

Lemma proof_of_solve_entail_wit_27_1_split_goal_1 : solve_entail_wit_27_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj2 (streetlight_final_equiv pos_l power_l left_table right_table start ans_l ans_r ltac:(lia)) ltac:(assumption)) as Hfinal.
  destruct Hfinal as [_ [_ Hmin]].
  rewrite Z.min_r in Hmin by lia.
  rewrite <- PreH3.
  eapply streetlight_interval_minimum_is_global; eauto; try lia.
  intros k Hk. match goal with Hs : forall k : Z, _ |- _ => apply Hs; lia end.
Qed.

Lemma proof_of_solve_entail_wit_27_1_split_goal_spatial : solve_entail_wit_27_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hflat : forall (k : nat) x lo hi m, 0 <= m ->
    store_undef_array_rec (IntArray2.undef_row_store m) x lo hi k |--
    IntArray.undef_full (x + lo * m * 4) (Z.of_nat k * m)).
  { induction k as [|k IH]; intros x lo hi m Hm.
    - cbn [store_undef_array_rec Z.of_nat].
      rewrite Z.mul_0_l, IntArray.undef_full_empty.
      Intros_p Heq. cancel.
    - cbn [store_undef_array_rec].
      sep_apply_l_atomic (IH x (lo+1) hi m Hm).
      unfold IntArray2.undef_row_store, IntArray2.row_addr.
      change (IntArray.undef_full (x + (lo+1)*m*4) (Z.of_nat k*m) **
        IntArray.undef_full (x + lo*m*4) m |--
        IntArray.undef_full (x + lo*m*4) (Z.of_nat (S k)*m)).
      replace (x + (lo+1)*m*4) with ((x+lo*m*4)+m*4) by ring.
      replace (Z.of_nat k*m) with (Z.of_nat (S k)*m-m) by (rewrite Nat2Z.inj_succ; ring).
      sep_apply_r_atomic (IntArray.undef_full_merge_to_undef_full (x+lo*m*4) m (Z.of_nat (S k)*m) ltac:(rewrite Nat2Z.inj_succ; pose proof (Nat2Z.is_nonneg k); nia)).
      change (sizeof(INT)) with 4.
      cancel (IntArray.undef_full (x+lo*m*4) m).
      cancel (IntArray.undef_full ((x+lo*m*4)+m*4) (Z.of_nat (S k)*m-m)).
  }
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_l")) n n left_table).
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_r")) n n right_table).
  unfold IntArray2.undef_full, store_undef_array.
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_l")) 0 n n ltac:(lia)).
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_r")) 0 n n ltac:(lia)).
  rewrite Z2Nat.id by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("pre")) (n+1) prefix_l).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("pre")) (n+1)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_l")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_r")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("pre")) 0 (n+1) 51 ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_l")) 0 (n*n) 2500 ltac:(nia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_r")) 0 (n*n) 2500 ltac:(nia)).
  replace (51-0) with 51 by lia.
  replace (2500-0) with 2500 by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  set (prefix_buffer := IntArray.undef_full (&("pre")) 51).
  set (left_buffer := IntArray.undef_full (&("dp_l")) 2500).
  set (right_buffer := IntArray.undef_full (&("dp_r")) 2500).
  clearbody prefix_buffer left_buffer right_buffer.
  repeat cancel.
Qed.

Lemma proof_of_solve_entail_wit_27_1 : solve_entail_wit_27_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_27_1_split_goal_spatial.
  - Goal_apply proof_of_solve_entail_wit_27_1_split_goal_1.
Qed.

Lemma proof_of_solve_entail_wit_27_2_split_goal_1 : solve_entail_wit_27_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj2 (streetlight_final_equiv pos_l power_l left_table right_table start ans_l ans_r ltac:(lia)) ltac:(assumption)) as Hfinal.
  destruct Hfinal as [_ [_ Hmin]].
  rewrite Z.min_r in Hmin by lia.
  rewrite <- PreH3.
  eapply streetlight_interval_minimum_is_global; eauto; try lia.
  intros k Hk. match goal with Hs : forall k : Z, _ |- _ => apply Hs; lia end.
Qed.

Lemma proof_of_solve_entail_wit_27_2_split_goal_spatial : solve_entail_wit_27_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hflat : forall (k : nat) x lo hi m, 0 <= m ->
    store_undef_array_rec (IntArray2.undef_row_store m) x lo hi k |--
    IntArray.undef_full (x + lo * m * 4) (Z.of_nat k * m)).
  { induction k as [|k IH]; intros x lo hi m Hm.
    - cbn [store_undef_array_rec Z.of_nat].
      rewrite Z.mul_0_l, IntArray.undef_full_empty.
      Intros_p Heq. cancel.
    - cbn [store_undef_array_rec].
      sep_apply_l_atomic (IH x (lo+1) hi m Hm).
      unfold IntArray2.undef_row_store, IntArray2.row_addr.
      change (IntArray.undef_full (x + (lo+1)*m*4) (Z.of_nat k*m) **
        IntArray.undef_full (x + lo*m*4) m |--
        IntArray.undef_full (x + lo*m*4) (Z.of_nat (S k)*m)).
      replace (x + (lo+1)*m*4) with ((x+lo*m*4)+m*4) by ring.
      replace (Z.of_nat k*m) with (Z.of_nat (S k)*m-m) by (rewrite Nat2Z.inj_succ; ring).
      sep_apply_r_atomic (IntArray.undef_full_merge_to_undef_full (x+lo*m*4) m (Z.of_nat (S k)*m) ltac:(rewrite Nat2Z.inj_succ; pose proof (Nat2Z.is_nonneg k); nia)).
      change (sizeof(INT)) with 4.
      cancel (IntArray.undef_full (x+lo*m*4) m).
      cancel (IntArray.undef_full ((x+lo*m*4)+m*4) (Z.of_nat (S k)*m-m)).
  }
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_l")) n n left_table).
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_r")) n n right_table).
  unfold IntArray2.undef_full, store_undef_array.
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_l")) 0 n n ltac:(lia)).
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_r")) 0 n n ltac:(lia)).
  rewrite Z2Nat.id by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("pre")) (n+1) prefix_l).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("pre")) (n+1)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_l")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_r")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("pre")) 0 (n+1) 51 ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_l")) 0 (n*n) 2500 ltac:(nia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_r")) 0 (n*n) 2500 ltac:(nia)).
  replace (51-0) with 51 by lia.
  replace (2500-0) with 2500 by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  set (prefix_buffer := IntArray.undef_full (&("pre")) 51).
  set (left_buffer := IntArray.undef_full (&("dp_l")) 2500).
  set (right_buffer := IntArray.undef_full (&("dp_r")) 2500).
  clearbody prefix_buffer left_buffer right_buffer.
  repeat cancel.
Qed.

Lemma proof_of_solve_entail_wit_27_2 : solve_entail_wit_27_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_27_2_split_goal_spatial.
  - Goal_apply proof_of_solve_entail_wit_27_2_split_goal_1.
Qed.

Lemma proof_of_solve_entail_wit_27_3_split_goal_1 : solve_entail_wit_27_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (proj2 (streetlight_final_equiv pos_l power_l left_table right_table start ans_l ans_r ltac:(lia)) ltac:(assumption)) as Hfinal.
  destruct Hfinal as [_ [_ Hmin]].
  rewrite Z.min_r in Hmin by lia.
  rewrite <- PreH3.
  eapply streetlight_interval_minimum_is_global; eauto; try lia.
  intros k Hk. match goal with Hs : forall k : Z, _ |- _ => apply Hs; lia end.
Qed.

Lemma proof_of_solve_entail_wit_27_3_split_goal_spatial : solve_entail_wit_27_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hflat : forall (k : nat) x lo hi m, 0 <= m ->
    store_undef_array_rec (IntArray2.undef_row_store m) x lo hi k |--
    IntArray.undef_full (x + lo * m * 4) (Z.of_nat k * m)).
  { induction k as [|k IH]; intros x lo hi m Hm.
    - cbn [store_undef_array_rec Z.of_nat].
      rewrite Z.mul_0_l, IntArray.undef_full_empty.
      Intros_p Heq. cancel.
    - cbn [store_undef_array_rec].
      sep_apply_l_atomic (IH x (lo+1) hi m Hm).
      unfold IntArray2.undef_row_store, IntArray2.row_addr.
      change (IntArray.undef_full (x + (lo+1)*m*4) (Z.of_nat k*m) **
        IntArray.undef_full (x + lo*m*4) m |--
        IntArray.undef_full (x + lo*m*4) (Z.of_nat (S k)*m)).
      replace (x + (lo+1)*m*4) with ((x+lo*m*4)+m*4) by ring.
      replace (Z.of_nat k*m) with (Z.of_nat (S k)*m-m) by (rewrite Nat2Z.inj_succ; ring).
      sep_apply_r_atomic (IntArray.undef_full_merge_to_undef_full (x+lo*m*4) m (Z.of_nat (S k)*m) ltac:(rewrite Nat2Z.inj_succ; pose proof (Nat2Z.is_nonneg k); nia)).
      change (sizeof(INT)) with 4.
      cancel (IntArray.undef_full (x+lo*m*4) m).
      cancel (IntArray.undef_full ((x+lo*m*4)+m*4) (Z.of_nat (S k)*m-m)).
  }
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_l")) n n left_table).
  sep_apply_l_atomic (IntArray2.full_to_undef_full (&("dp_r")) n n right_table).
  unfold IntArray2.undef_full, store_undef_array.
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_l")) 0 n n ltac:(lia)).
  sep_apply_l_atomic (Hflat (Z.to_nat n) (&("dp_r")) 0 n n ltac:(lia)).
  rewrite Z2Nat.id by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  sep_apply_l_atomic (IntArray.full_to_undef_full (&("pre")) (n+1) prefix_l).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("pre")) (n+1)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_l")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&("dp_r")) (n*n)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("pre")) 0 (n+1) 51 ltac:(lia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_l")) 0 (n*n) 2500 ltac:(nia)).
  sep_apply_l_atomic (IntArray.undef_seg_merge_to_undef_full (&("dp_r")) 0 (n*n) 2500 ltac:(nia)).
  replace (51-0) with 51 by lia.
  replace (2500-0) with 2500 by lia.
  rewrite ?Z.mul_0_l, ?Z.add_0_r.
  set (prefix_buffer := IntArray.undef_full (&("pre")) 51).
  set (left_buffer := IntArray.undef_full (&("dp_l")) 2500).
  set (right_buffer := IntArray.undef_full (&("dp_r")) 2500).
  clearbody prefix_buffer left_buffer right_buffer.
  repeat cancel.
Qed.

Lemma proof_of_solve_entail_wit_27_3 : solve_entail_wit_27_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_27_3_split_goal_spatial.
  - Goal_apply proof_of_solve_entail_wit_27_3_split_goal_1.
Qed.

