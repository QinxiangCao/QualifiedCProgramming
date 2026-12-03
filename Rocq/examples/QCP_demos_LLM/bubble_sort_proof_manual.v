From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import bubble_sort_goal.
From SimpleC.EE.QCP_demos_LLM Require Import bubble_sort_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.QCP_demos_LLM.bubble_sort_lib.
Local Open Scope sac.

Lemma proof_of_bubble_sort_entail_wit_1 : bubble_sort_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec n 0) as [Hz | Hnz].
  - Left.
    split_pure_spatial.
    + cancel (IntArray.full arr n l).
    + split_pures; dump_pre_spatial; lia.
  - Right. Exists l.
    split_pure_spatial.
    + cancel (IntArray.full arr n l).
    + split_pures; dump_pre_spatial.
      all: try lia.
      all: try apply Permutation_refl.
      all: try (rewrite Z.sub_0_r; apply increasing_sublist_same).
      all: intros; lia.
Qed.

Lemma proof_of_bubble_sort_entail_wit_2_split_goal_1 : bubble_sort_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; lia.
Qed.

Lemma proof_of_bubble_sort_entail_wit_2 : bubble_sort_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_bubble_sort_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_bubble_sort_entail_wit_3_1_split_goal_1 : bubble_sort_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  fold (adjacent_swap a j).
  rewrite !Znth_adjacent_swap by lia.
  repeat match goal with
  | |- context [Z.eq_dec ?x ?y] => destruct (Z.eq_dec x y); subst; try lia
  end.
  apply PreH11; lia.
Qed.

Lemma proof_of_bubble_sort_entail_wit_3_1_split_goal_2 : bubble_sort_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  fold (adjacent_swap a j).
  rewrite !Znth_adjacent_swap by lia.
  repeat match goal with
  | |- context [Z.eq_dec ?x ?y] => destruct (Z.eq_dec x y); subst; try lia
  end; apply PreH10; lia.
Qed.

Lemma proof_of_bubble_sort_entail_wit_3_1_split_goal_3 : bubble_sort_entail_wit_3_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  fold (adjacent_swap a j).
  rewrite sublist_after_adjacent_swap by lia.
  exact PreH9.
Qed.

Lemma proof_of_bubble_sort_entail_wit_3_1_split_goal_4 : bubble_sort_entail_wit_3_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans; [exact PreH8 |].
  apply permutation_swap_Znth; lia.
Qed.

Lemma proof_of_bubble_sort_entail_wit_3_1_split_goal_5 : bubble_sort_entail_wit_3_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth.
  exact PreH3.
Qed.

Lemma proof_of_bubble_sort_entail_wit_3_1 : bubble_sort_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bubble_sort_entail_wit_3_1_split_goal_1.
  - Goal_apply proof_of_bubble_sort_entail_wit_3_1_split_goal_2.
  - Goal_apply proof_of_bubble_sort_entail_wit_3_1_split_goal_3.
  - Goal_apply proof_of_bubble_sort_entail_wit_3_1_split_goal_4.
  - Goal_apply proof_of_bubble_sort_entail_wit_3_1_split_goal_5.
Qed.

Lemma proof_of_bubble_sort_entail_wit_3_2_split_goal_1 : bubble_sort_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec p j) as [Heq | Hneq].
  - subst p. exact PreH1.
  - assert (Hp : 0 <= p /\ p < j) by lia.
    specialize (PreH11 p Hp). lia.
Qed.

Lemma proof_of_bubble_sort_entail_wit_3_2 : bubble_sort_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_bubble_sort_entail_wit_3_2_split_goal_1.
Qed.

Lemma proof_of_bubble_sort_entail_wit_4_split_goal_1 : bubble_sort_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q j) as [Heq | Hneq].
  - subst q. apply PreH10. lia.
  - apply PreH9. lia.
Qed.

Lemma proof_of_bubble_sort_entail_wit_4_split_goal_2 : bubble_sort_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply increasing_sublist_extend_left.
  - lia.
  - lia.
  - replace (n - (i + 1) + 1) with (n - i) by lia.
    exact PreH8.
  - intros q Hq. apply PreH9. lia.
Qed.

Lemma proof_of_bubble_sort_entail_wit_4 : bubble_sort_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bubble_sort_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_bubble_sort_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_bubble_sort_return_wit_1_split_goal_1 : bubble_sort_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply increasing_length_le_1; lia.
Qed.

Lemma proof_of_bubble_sort_return_wit_1_split_goal_2 : bubble_sort_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto || apply Permutation_refl).
Qed.

Lemma proof_of_bubble_sort_return_wit_1 : bubble_sort_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bubble_sort_return_wit_1_split_goal_1.
  - Goal_apply proof_of_bubble_sort_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_bubble_sort_return_wit_2_split_goal_1 : bubble_sort_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (proj1 (MonotonicList.mono_nondec_iff_increasing _)).
  unfold MonotonicList.mono_nondec.
  intros p q Hp Hpq Hq.
  destruct (Z.eq_dec p 0) as [Hp0 | Hp0].
  - subst p.
    destruct (Z.eq_dec q 0) as [Hq0 | Hq0].
    + subst q; lia.
    + apply PreH8; lia.
  - eapply increasing_sublist_elim with (lo := n - i) (hi := n).
    + lia.
    + lia.
    + exact PreH7.
    + lia.
Qed.

Lemma proof_of_bubble_sort_return_wit_2 : bubble_sort_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_bubble_sort_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_2_normal_split_goal_1 : bubble_sort_alter_entail_wit_2_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; lia.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_2_normal_split_goal_2 : bubble_sort_alter_entail_wit_2_normal_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.sub_0_r; apply increasing_sublist_same.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_2_normal_split_goal_3 : bubble_sort_alter_entail_wit_2_normal_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply Permutation_refl.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_2_normal : bubble_sort_alter_entail_wit_2_normal.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bubble_sort_alter_entail_wit_2_normal_split_goal_1.
  - Goal_apply proof_of_bubble_sort_alter_entail_wit_2_normal_split_goal_2.
  - Goal_apply proof_of_bubble_sort_alter_entail_wit_2_normal_split_goal_3.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_3_normal_split_goal_1 : bubble_sort_alter_entail_wit_3_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; lia.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_3_normal : bubble_sort_alter_entail_wit_3_normal.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_bubble_sort_alter_entail_wit_3_normal_split_goal_1.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_4_1_normal_split_goal_1 : bubble_sort_alter_entail_wit_4_1_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  fold (adjacent_swap a_2 j).
  rewrite !Znth_adjacent_swap by lia.
  repeat match goal with
  | |- context [Z.eq_dec ?x ?y] => destruct (Z.eq_dec x y); subst; try lia
  end.
  apply PreH11; lia.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_4_1_normal_split_goal_2 : bubble_sort_alter_entail_wit_4_1_normal_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  fold (adjacent_swap a_2 j).
  rewrite !Znth_adjacent_swap by lia.
  repeat match goal with
  | |- context [Z.eq_dec ?x ?y] => destruct (Z.eq_dec x y); subst; try lia
  end; apply PreH10; lia.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_4_1_normal_split_goal_3 : bubble_sort_alter_entail_wit_4_1_normal_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  fold (adjacent_swap a_2 j).
  rewrite sublist_after_adjacent_swap by lia.
  exact PreH9.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_4_1_normal_split_goal_4 : bubble_sort_alter_entail_wit_4_1_normal_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans; [exact PreH8 |].
  apply permutation_swap_Znth; lia.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_4_1_normal_split_goal_5 : bubble_sort_alter_entail_wit_4_1_normal_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth.
  exact PreH3.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_4_1_normal : bubble_sort_alter_entail_wit_4_1_normal.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bubble_sort_alter_entail_wit_4_1_normal_split_goal_1.
  - Goal_apply proof_of_bubble_sort_alter_entail_wit_4_1_normal_split_goal_2.
  - Goal_apply proof_of_bubble_sort_alter_entail_wit_4_1_normal_split_goal_3.
  - Goal_apply proof_of_bubble_sort_alter_entail_wit_4_1_normal_split_goal_4.
  - Goal_apply proof_of_bubble_sort_alter_entail_wit_4_1_normal_split_goal_5.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_4_2_normal_split_goal_1 : bubble_sort_alter_entail_wit_4_2_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec p j) as [Heq | Hneq].
  - subst p. exact PreH1.
  - assert (Hp : 0 <= p /\ p < j) by lia.
    specialize (PreH11 p Hp). lia.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_4_2_normal : bubble_sort_alter_entail_wit_4_2_normal.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_bubble_sort_alter_entail_wit_4_2_normal_split_goal_1.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_5_normal_split_goal_1 : bubble_sort_alter_entail_wit_5_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q j) as [Heq | Hneq].
  - subst q. apply PreH10. lia.
  - apply PreH9. lia.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_5_normal_split_goal_2 : bubble_sort_alter_entail_wit_5_normal_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply increasing_sublist_extend_left.
  - lia.
  - lia.
  - replace (n - (i_2 + 1) + 1) with (n - i_2) by lia.
    exact PreH8.
  - intros q Hq. apply PreH9. lia.
Qed.

Lemma proof_of_bubble_sort_alter_entail_wit_5_normal : bubble_sort_alter_entail_wit_5_normal.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bubble_sort_alter_entail_wit_5_normal_split_goal_1.
  - Goal_apply proof_of_bubble_sort_alter_entail_wit_5_normal_split_goal_2.
Qed.

Lemma proof_of_bubble_sort_alter_return_wit_1_zero_split_goal_1 : bubble_sort_alter_return_wit_1_zero_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply increasing_length_le_1; lia.
Qed.

Lemma proof_of_bubble_sort_alter_return_wit_1_zero_split_goal_2 : bubble_sort_alter_return_wit_1_zero_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto || apply Permutation_refl).
Qed.

Lemma proof_of_bubble_sort_alter_return_wit_1_zero : bubble_sort_alter_return_wit_1_zero.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bubble_sort_alter_return_wit_1_zero_split_goal_1.
  - Goal_apply proof_of_bubble_sort_alter_return_wit_1_zero_split_goal_2.
Qed.

Lemma proof_of_bubble_sort_alter_return_wit_2_normal_split_goal_1 : bubble_sort_alter_return_wit_2_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (proj1 (MonotonicList.mono_nondec_iff_increasing _)).
  unfold MonotonicList.mono_nondec.
  intros p q Hp Hpq Hq.
  destruct (Z.eq_dec p 0) as [Hp0 | Hp0].
  - subst p.
    destruct (Z.eq_dec q 0) as [Hq0 | Hq0].
    + subst q; lia.
    + apply PreH8; lia.
  - eapply increasing_sublist_elim with (lo := n - i) (hi := n).
    + lia.
    + lia.
    + exact PreH7.
    + lia.
Qed.

Lemma proof_of_bubble_sort_alter_return_wit_2_normal : bubble_sort_alter_return_wit_2_normal.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_bubble_sort_alter_return_wit_2_normal_split_goal_1.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_2_normal_split_goal_1 : bubble_sort_alter1_entail_wit_2_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; lia.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_2_normal_split_goal_2 : bubble_sort_alter1_entail_wit_2_normal_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.sub_0_r; apply increasing_sublist_same.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_2_normal_split_goal_3 : bubble_sort_alter1_entail_wit_2_normal_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: apply Permutation_refl.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_2_normal : bubble_sort_alter1_entail_wit_2_normal.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bubble_sort_alter1_entail_wit_2_normal_split_goal_1.
  - Goal_apply proof_of_bubble_sort_alter1_entail_wit_2_normal_split_goal_2.
  - Goal_apply proof_of_bubble_sort_alter1_entail_wit_2_normal_split_goal_3.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_3_normal_split_goal_1 : bubble_sort_alter1_entail_wit_3_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: intros; lia.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_3_normal : bubble_sort_alter1_entail_wit_3_normal.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_bubble_sort_alter1_entail_wit_3_normal_split_goal_1.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_4_1_normal_split_goal_1 : bubble_sort_alter1_entail_wit_4_1_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  fold (adjacent_swap a_2 j).
  rewrite !Znth_adjacent_swap by lia.
  repeat match goal with
  | |- context [Z.eq_dec ?x ?y] => destruct (Z.eq_dec x y); subst; try lia
  end.
  apply PreH11; lia.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_4_1_normal_split_goal_2 : bubble_sort_alter1_entail_wit_4_1_normal_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  fold (adjacent_swap a_2 j).
  rewrite !Znth_adjacent_swap by lia.
  repeat match goal with
  | |- context [Z.eq_dec ?x ?y] => destruct (Z.eq_dec x y); subst; try lia
  end; apply PreH10; lia.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_4_1_normal_split_goal_3 : bubble_sort_alter1_entail_wit_4_1_normal_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  fold (adjacent_swap a_2 j).
  rewrite sublist_after_adjacent_swap by lia.
  exact PreH9.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_4_1_normal_split_goal_4 : bubble_sort_alter1_entail_wit_4_1_normal_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply Permutation_trans; [exact PreH8 |].
  apply permutation_swap_Znth; lia.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_4_1_normal_split_goal_5 : bubble_sort_alter1_entail_wit_4_1_normal_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth.
  exact PreH3.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_4_1_normal : bubble_sort_alter1_entail_wit_4_1_normal.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bubble_sort_alter1_entail_wit_4_1_normal_split_goal_1.
  - Goal_apply proof_of_bubble_sort_alter1_entail_wit_4_1_normal_split_goal_2.
  - Goal_apply proof_of_bubble_sort_alter1_entail_wit_4_1_normal_split_goal_3.
  - Goal_apply proof_of_bubble_sort_alter1_entail_wit_4_1_normal_split_goal_4.
  - Goal_apply proof_of_bubble_sort_alter1_entail_wit_4_1_normal_split_goal_5.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_4_2_normal_split_goal_1 : bubble_sort_alter1_entail_wit_4_2_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec p j) as [Heq | Hneq].
  - subst p. exact PreH1.
  - assert (Hp : 0 <= p /\ p < j) by lia.
    specialize (PreH11 p Hp). lia.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_4_2_normal : bubble_sort_alter1_entail_wit_4_2_normal.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_bubble_sort_alter1_entail_wit_4_2_normal_split_goal_1.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_5_normal_split_goal_1 : bubble_sort_alter1_entail_wit_5_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q j) as [Heq | Hneq].
  - subst q. apply PreH10. lia.
  - apply PreH9. lia.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_5_normal_split_goal_2 : bubble_sort_alter1_entail_wit_5_normal_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply increasing_sublist_extend_left.
  - lia.
  - lia.
  - replace (n - (i_2 + 1) + 1) with (n - i_2) by lia.
    exact PreH8.
  - intros q Hq. apply PreH9. lia.
Qed.

Lemma proof_of_bubble_sort_alter1_entail_wit_5_normal : bubble_sort_alter1_entail_wit_5_normal.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bubble_sort_alter1_entail_wit_5_normal_split_goal_1.
  - Goal_apply proof_of_bubble_sort_alter1_entail_wit_5_normal_split_goal_2.
Qed.

Lemma proof_of_bubble_sort_alter1_return_wit_1_zero_split_goal_1 : bubble_sort_alter1_return_wit_1_zero_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply increasing_length_le_1; lia.
Qed.

Lemma proof_of_bubble_sort_alter1_return_wit_1_zero_split_goal_2 : bubble_sort_alter1_return_wit_1_zero_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto || apply Permutation_refl).
Qed.

Lemma proof_of_bubble_sort_alter1_return_wit_1_zero : bubble_sort_alter1_return_wit_1_zero.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_bubble_sort_alter1_return_wit_1_zero_split_goal_1.
  - Goal_apply proof_of_bubble_sort_alter1_return_wit_1_zero_split_goal_2.
Qed.

Lemma proof_of_bubble_sort_alter1_return_wit_2_normal_split_goal_1 : bubble_sort_alter1_return_wit_2_normal_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (proj1 (MonotonicList.mono_nondec_iff_increasing _)).
  unfold MonotonicList.mono_nondec.
  intros p q Hp Hpq Hq.
  destruct (Z.eq_dec p 0) as [Hp0 | Hp0].
  - subst p.
    destruct (Z.eq_dec q 0) as [Hq0 | Hq0].
    + subst q; lia.
    + apply PreH8; lia.
  - eapply increasing_sublist_elim with (lo := n - i) (hi := n).
    + lia.
    + lia.
    + exact PreH7.
    + lia.
Qed.

Lemma proof_of_bubble_sort_alter1_return_wit_2_normal : bubble_sort_alter1_return_wit_2_normal.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_bubble_sort_alter1_return_wit_2_normal_split_goal_1.
Qed.

