From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Engineering.string Require Import memchr_goal.
From SimpleC.EE.LLM_bench.Engineering.string Require Import memchr_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Local Open Scope sac.

Lemma proof_of_memchr_entail_wit_1_split_goal_1 : memchr_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_memchr_entail_wit_1 : memchr_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memchr_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_memchr_entail_wit_2_split_goal_1 : memchr_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec k i) as [Heq | Hneq].
  - subst k. exact PreH1.
  - apply PreH11. lia.
Qed.

Lemma proof_of_memchr_entail_wit_2 : memchr_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memchr_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_memchr_return_wit_1_split_goal_1 : memchr_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold memchr_result.
  right. split.
  - intros k Hk. apply PreH10. lia.
  - reflexivity.
Qed.

Lemma proof_of_memchr_return_wit_1 : memchr_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memchr_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_memchr_return_wit_2_split_goal_1 : memchr_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold memchr_result.
  left. exists i.
  split; [lia |].
  split; [exact PreH1 |].
  split; [exact PreH11 |].
  change (s + i * 1 = s + i). lia.
Qed.

Lemma proof_of_memchr_return_wit_2 : memchr_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memchr_return_wit_2_split_goal_1.
Qed.

