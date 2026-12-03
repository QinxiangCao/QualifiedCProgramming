From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_lib.
Local Open Scope sac.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_manual6.

Lemma proof_of_solver_partial_solve_wit_11_pure_split_goal_1 : solver_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros local_i Hi.
  match goal with
  | H : forall q : Z, 0 <= q < ?m -> ((1000000000 <= Znth q ct 0 /\ _) /\ _) /\ _ |- _ =>
      apply (H local_i ltac:(lia))
  end.
Qed.


Lemma proof_of_solver_partial_solve_wit_11_pure : solver_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_partial_solve_wit_11_pure_split_goal_1.
Qed.


Lemma proof_of_solver_partial_solve_wit_12_pure_split_goal_1 : solver_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros local_i Hi.
  match goal with
  | H : forall q : Z, 0 <= q < ?m -> ((1000000000 <= Znth q ct 0 /\ _) /\ _) /\ _ |- _ =>
      apply (H local_i ltac:(lia))
  end.
Qed.


Lemma proof_of_solver_partial_solve_wit_12_pure : solver_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_partial_solve_wit_12_pure_split_goal_1.
Qed.


Lemma proof_of_solver_partial_solve_wit_17_pure_split_goal_1 : solver_partial_solve_wit_17_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros idx Hidx.
  match goal with
  | H : forall q : Z, 0 <= q < ?m -> (-600000000000 <= Znth q hl 0 /\ _) |- _ =>
      destruct (H idx ltac:(lia))
  end.
  lia.
Qed.


Lemma proof_of_solver_partial_solve_wit_17_pure : solver_partial_solve_wit_17_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_partial_solve_wit_17_pure_split_goal_1.
Qed.


Lemma proof_of_solver_partial_solve_wit_18_pure_split_goal_1 : solver_partial_solve_wit_18_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros idx Hidx.
  match goal with
  | H : forall q : Z, 0 <= q < ?m -> (-600000000000 <= Znth q hl 0 /\ _) |- _ =>
      destruct (H idx ltac:(lia))
  end.
  lia.
Qed.


Lemma proof_of_solver_partial_solve_wit_18_pure : solver_partial_solve_wit_18_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_partial_solve_wit_18_pure_split_goal_1.
Qed.


Lemma proof_of_solver_partial_solve_wit_19_pure_split_goal_1 : solver_partial_solve_wit_19_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros idx Hidx.
  match goal with
  | H : forall q : Z, 0 <= q < ?m -> (-600000000000 <= Znth q hl 0 /\ _) |- _ =>
      destruct (H idx ltac:(lia))
  end.
  lia.
Qed.


Lemma proof_of_solver_partial_solve_wit_19_pure : solver_partial_solve_wit_19_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_partial_solve_wit_19_pure_split_goal_1.
Qed.


Lemma proof_of_solver_partial_solve_wit_20_pure_split_goal_1 : solver_partial_solve_wit_20_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros idx Hidx.
  match goal with
  | H : forall q : Z, 0 <= q < ?m -> (-600000000000 <= Znth q hl 0 /\ _) |- _ =>
      destruct (H idx ltac:(lia))
  end.
  lia.
Qed.


Lemma proof_of_solver_partial_solve_wit_20_pure : solver_partial_solve_wit_20_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_partial_solve_wit_20_pure_split_goal_1.
Qed.


Lemma proof_of_solver_partial_solve_wit_21_pure_split_goal_1 : solver_partial_solve_wit_21_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_21_pure_split_goal_2 : solver_partial_solve_wit_21_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_21_pure_split_goal_3 : solver_partial_solve_wit_21_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_21_pure_split_goal_4 : solver_partial_solve_wit_21_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_21_pure_split_goal_5 : solver_partial_solve_wit_21_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  pose proof (zsum_range_from_znth__solver_hpop_call_pre hl k (-600000000000) 4000
                ltac:(lia)
                ltac:(intros q Hq; specialize (PreH61 q ltac:(lia)); lia)) as [Hlo Hhi].
  specialize (PreH60 i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_21_pure_split_goal_6 : solver_partial_solve_wit_21_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  pose proof (zsum_range_from_znth__solver_hpop_call_pre hl k (-600000000000) 4000
                ltac:(lia)
                ltac:(intros q Hq; specialize (PreH61 q ltac:(lia)); lia)) as [Hlo Hhi].
  specialize (PreH60 i ltac:(lia)).
  lia.
Qed.













Lemma proof_of_solver_partial_solve_wit_21_pure : solver_partial_solve_wit_21_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_21_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_21_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_21_pure_split_goal_3.
  - Goal_apply proof_of_solver_partial_solve_wit_21_pure_split_goal_4.
  - Goal_apply proof_of_solver_partial_solve_wit_21_pure_split_goal_5.
  - Goal_apply proof_of_solver_partial_solve_wit_21_pure_split_goal_6.
Qed.

Lemma proof_of_solver_partial_solve_wit_22_pure_split_goal_1 : solver_partial_solve_wit_22_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace (Znth hsize sb 0) with (Znth i sb 0) by (rewrite PreH47; reflexivity).
  rewrite PreH47 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_22_pure_split_goal_2 : solver_partial_solve_wit_22_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace (Znth hsize sb 0) with (Znth i sb 0) by (rewrite PreH47; reflexivity).
  rewrite PreH47 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_22_pure_split_goal_3 : solver_partial_solve_wit_22_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace (Znth hsize sb 0) with (Znth i sb 0) by (rewrite PreH47; reflexivity).
  rewrite PreH47 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_22_pure_split_goal_4 : solver_partial_solve_wit_22_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace (Znth hsize sb 0) with (Znth i sb 0) by (rewrite PreH47; reflexivity).
  rewrite PreH47 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_22_pure_split_goal_5 : solver_partial_solve_wit_22_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH47 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  pose proof (zsum_range_from_znth__solver_hpop_call_pre hl hsize (-600000000000) 4000
                ltac:(lia)
                ltac:(intros q Hq; specialize (PreH62 q ltac:(lia)); lia)) as [Hlo Hhi].
  specialize (PreH61 i ltac:(lia)).
  rewrite PreH47 in *.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_22_pure_split_goal_6 : solver_partial_solve_wit_22_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH47 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  pose proof (zsum_range_from_znth__solver_hpop_call_pre hl hsize (-600000000000) 4000
                ltac:(lia)
                ltac:(intros q Hq; specialize (PreH62 q ltac:(lia)); lia)) as [Hlo Hhi].
  specialize (PreH61 i ltac:(lia)).
  rewrite PreH47 in *.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_22_pure : solver_partial_solve_wit_22_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_22_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_22_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_22_pure_split_goal_3.
  - Goal_apply proof_of_solver_partial_solve_wit_22_pure_split_goal_4.
  - Goal_apply proof_of_solver_partial_solve_wit_22_pure_split_goal_5.
  - Goal_apply proof_of_solver_partial_solve_wit_22_pure_split_goal_6.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_1 : solver_partial_solve_wit_23_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_2 : solver_partial_solve_wit_23_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_3 : solver_partial_solve_wit_23_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_4 : solver_partial_solve_wit_23_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_5 : solver_partial_solve_wit_23_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  pose proof (zsum_range_from_znth__solver_hpop_call_pre hl k (-600000000000) 4000
                ltac:(lia)
                ltac:(intros q Hq; specialize (PreH60 q ltac:(lia)); lia)) as [Hlo Hhi].
  specialize (PreH59 i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_23_pure_split_goal_6 : solver_partial_solve_wit_23_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  pose proof (zsum_range_from_znth__solver_hpop_call_pre hl k (-600000000000) 4000
                ltac:(lia)
                ltac:(intros q Hq; specialize (PreH60 q ltac:(lia)); lia)) as [Hlo Hhi].
  specialize (PreH59 i ltac:(lia)).
  lia.
Qed.













Lemma proof_of_solver_partial_solve_wit_23_pure : solver_partial_solve_wit_23_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_23_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_23_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_23_pure_split_goal_3.
  - Goal_apply proof_of_solver_partial_solve_wit_23_pure_split_goal_4.
  - Goal_apply proof_of_solver_partial_solve_wit_23_pure_split_goal_5.
  - Goal_apply proof_of_solver_partial_solve_wit_23_pure_split_goal_6.
Qed.

Lemma proof_of_solver_partial_solve_wit_24_pure_split_goal_1 : solver_partial_solve_wit_24_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace (Znth hsize sb 0) with (Znth i sb 0) by (rewrite PreH46; reflexivity).
  rewrite PreH46 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_24_pure_split_goal_2 : solver_partial_solve_wit_24_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace (Znth hsize sb 0) with (Znth i sb 0) by (rewrite PreH46; reflexivity).
  rewrite PreH46 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_24_pure_split_goal_3 : solver_partial_solve_wit_24_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace (Znth hsize sb 0) with (Znth i sb 0) by (rewrite PreH46; reflexivity).
  rewrite PreH46 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_24_pure_split_goal_4 : solver_partial_solve_wit_24_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  replace (Znth hsize sb 0) with (Znth i sb 0) by (rewrite PreH46; reflexivity).
  rewrite PreH46 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_24_pure_split_goal_5 : solver_partial_solve_wit_24_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH46 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  pose proof (zsum_range_from_znth__solver_hpop_call_pre hl hsize (-600000000000) 4000
                ltac:(lia)
                ltac:(intros q Hq; specialize (PreH61 q ltac:(lia)); lia)) as [Hlo Hhi].
  specialize (PreH60 i ltac:(lia)).
  rewrite PreH46 in *.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_24_pure_split_goal_6 : solver_partial_solve_wit_24_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite PreH46 in PreH24.
  rewrite (zsum_permutation__solver_hpop_call_pre _ _ PreH24).
  rewrite zsum_cons__solver_hpop_call_pre.
  pose proof (zsum_range_from_znth__solver_hpop_call_pre hl hsize (-600000000000) 4000
                ltac:(lia)
                ltac:(intros q Hq; specialize (PreH61 q ltac:(lia)); lia)) as [Hlo Hhi].
  specialize (PreH60 i ltac:(lia)).
  rewrite PreH46 in *.
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_24_pure : solver_partial_solve_wit_24_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_24_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_24_pure_split_goal_2.
  - Goal_apply proof_of_solver_partial_solve_wit_24_pure_split_goal_3.
  - Goal_apply proof_of_solver_partial_solve_wit_24_pure_split_goal_4.
  - Goal_apply proof_of_solver_partial_solve_wit_24_pure_split_goal_5.
  - Goal_apply proof_of_solver_partial_solve_wit_24_pure_split_goal_6.
Qed.
