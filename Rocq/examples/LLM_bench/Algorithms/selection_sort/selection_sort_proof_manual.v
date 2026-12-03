From SimpleC.Verification Require Import VCPrelude.
Require Import Coq.micromega.Lia.
From SimpleC.EE.LLM_bench.Algorithms.selection_sort Require Import selection_sort_goal.
From SimpleC.EE.LLM_bench.Algorithms.optimized_selection_sort Require Import optimized_selection_sort_lib.
From SimpleC.EE.QCP_demos_LLM Require Import bubble_sort_lib.
Import naive_C_Rules.
Local Open Scope sac.

Ltac selection_progress :=
  repeat match goal with
  | H : selection_minimum (sublist ?lo ?hi ?l) (Znth ?selected ?l 0) |- _ =>
      let HH := fresh "Hminimum" in
      pose proof (proj1 (selection_minimum_index l lo hi selected ltac:(lia) ltac:(lia)) H) as HH;
      clear H; rename HH into H
  end.

Lemma proof_of_sortArray_entail_wit_1_split_goal_1 : sortArray_entail_wit_1_split_goal_1.
Proof.
	LLM_pre_process ltac:(int_auto).
	all: selection_progress.
Qed.

Lemma proof_of_sortArray_entail_wit_1_split_goal_2 : sortArray_entail_wit_1_split_goal_2.
Proof.
	LLM_pre_process ltac:(int_auto).
	all: selection_progress.
Qed.

Lemma proof_of_sortArray_entail_wit_1_split_goal_3 : sortArray_entail_wit_1_split_goal_3.
Proof.
	LLM_pre_process ltac:(int_auto).
	all: selection_progress.
Qed.

Lemma proof_of_sortArray_entail_wit_1 : sortArray_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortArray_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sortArray_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_sortArray_entail_wit_2_split_goal_1 : sortArray_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply (proj2 (selection_minimum_index a i (i + 1) i ltac:(lia) ltac:(lia))).
  intros index Hindex. assert (index = i) by lia. subst index. lia.
Qed.



Lemma proof_of_sortArray_entail_wit_2 : sortArray_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortArray_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_sortArray_entail_wit_3_1_split_goal_3 : sortArray_entail_wit_3_1_split_goal_3.
Proof.
	LLM_pre_process ltac:(int_auto).
	all: selection_progress.
	assert (Hlen_a : Zlength a = numsSize).
	{ rewrite Zlength_replace_Znth in PreH1.
	  rewrite Zlength_replace_Znth in PreH1.
	  exact PreH1. }
	apply increasing_sublist_intro.
	- lia.
	- lia.
	- intros p q Hpq.
	  repeat rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
	  eapply (increasing_sublist_elim a 0 i p q); eauto; lia.
Qed.

Lemma proof_of_sortArray_entail_wit_3_1_split_goal_4 : sortArray_entail_wit_3_1_split_goal_4.
Proof.
	LLM_pre_process ltac:(int_auto).
	all: selection_progress.
	assert (Hlen_a : Zlength a = numsSize).
	{ rewrite Zlength_replace_Znth in PreH1.
	  rewrite Zlength_replace_Znth in PreH1.
	  exact PreH1. }
	eapply Permutation_trans.
	- exact PreH10.
	- apply permutation_swap_Znth_lt; lia.
Qed.

Lemma proof_of_sortArray_entail_wit_3_1_split_goal_1 : sortArray_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hlength : Zlength a = numsSize).
  { repeat rewrite Zlength_replace_Znth in PreH1. exact PreH1. }
  selection_progress.
  apply (proj2 (selection_minimum_index (replace_Znth j (Znth i a 0) (replace_Znth i (Znth j a 0) a)) i (j + 1) i ltac:(lia)
    ltac:(repeat rewrite Zlength_replace_Znth; lia))).
  intros index Hindex.
  rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
  rewrite Znth_replace_Znth_Same by lia.
  destruct (Z.eq_dec index j) as [Heq | Hneq].
  - subst index. rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia). lia.
  - rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec index i) as [Heq | Hneqi].
    + subst index. rewrite Znth_replace_Znth_Same by lia. lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      specialize (PreH13 index ltac:(lia)). lia.
Qed.

Lemma proof_of_sortArray_entail_wit_3_1_split_goal_2 : sortArray_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlen : Zlength a = numsSize).
  { repeat rewrite Zlength_replace_Znth in PreH1. exact PreH1. }
  rewrite Znth_replace_Znth_Diff at 1 by (try rewrite Zlength_replace_Znth; lia).
  rewrite Znth_replace_Znth_Diff at 1 by lia.
  destruct (Z.eq_dec q j) as [Hqj | Hqj].
  - subst q. rewrite Znth_replace_Znth_Same by (try rewrite Zlength_replace_Znth; lia).
    apply PreH12. lia.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec q i) as [Hqi | Hqi].
    + subst q. rewrite Znth_replace_Znth_Same by lia. apply PreH12. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH12. lia.
Qed.

Lemma proof_of_sortArray_entail_wit_3_1 : sortArray_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortArray_entail_wit_3_1_split_goal_1.
  - Goal_apply proof_of_sortArray_entail_wit_3_1_split_goal_2.
  - Goal_apply proof_of_sortArray_entail_wit_3_1_split_goal_3.
  - Goal_apply proof_of_sortArray_entail_wit_3_1_split_goal_4.
Qed.

Lemma proof_of_sortArray_entail_wit_3_2_split_goal_1 : sortArray_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto). selection_progress.
  apply (proj2 (selection_minimum_index a i (j + 1) i ltac:(lia) ltac:(lia))).
  intros index Hindex. destruct (Z.eq_dec index j) as [Heq | Hneq].
  - subst index. lia.
  - apply PreH13. lia.
Qed.

Lemma proof_of_sortArray_entail_wit_3_2 : sortArray_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortArray_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_sortArray_entail_wit_4_split_goal_1 : sortArray_entail_wit_4_split_goal_1.
Proof.
	LLM_pre_process ltac:(int_auto).
	all: selection_progress.
	assert (Hj : j = numsSize) by lia.
	destruct H as [[[Hp0 Hpi] Hiq] Hqn].
	destruct (Z_lt_ge_dec p i) as [Hplt | Hpge].
	- apply PreH11. lia.
	- assert (p = i) by lia.
	  subst p.
	  apply PreH12.
	  lia.
Qed.

Lemma proof_of_sortArray_entail_wit_4_split_goal_2 : sortArray_entail_wit_4_split_goal_2.
Proof.
	LLM_pre_process ltac:(int_auto).
	all: selection_progress.
	apply increasing_sublist_intro; try lia.
	intros p q [Hp0 [Hpq Hqi]].
	destruct (Z.eq_dec q i) as [Hqeq | Hqneq].
	- subst q.
	  destruct (Z.eq_dec p i) as [Hpeq | Hpneq].
	  + subst p. lia.
	  + apply PreH11. lia.
	- eapply (increasing_sublist_elim a 0 i p q); eauto; lia.
Qed.

Lemma proof_of_sortArray_entail_wit_4 : sortArray_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortArray_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_sortArray_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_sortArray_return_wit_1_split_goal_1 : sortArray_return_wit_1_split_goal_1.
Proof.
	LLM_pre_process ltac:(int_auto).
	all: selection_progress.
	assert (Hi : i = numsSize) by lia.
	subst i.
	replace a with (sublist 0 numsSize a).
	- exact PreH8.
	- rewrite sublist_self by lia. reflexivity.
Qed.

Lemma proof_of_sortArray_return_wit_1 : sortArray_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortArray_return_wit_1_split_goal_1.
Qed.
