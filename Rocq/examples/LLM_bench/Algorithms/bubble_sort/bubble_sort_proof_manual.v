From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Algorithms.bubble_sort Require Import bubble_sort_goal.
From SimpleC.EE.LLM_bench.Algorithms.bubble_sort Require Import bubble_sort_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_lib.
Local Open Scope sac.

Lemma proof_of_sortArray_entail_wit_1 : sortArray_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists l (@nil Z) l.
  rewrite app_nil_r, Zlength_nil.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try reflexivity.
    unfold prefix_suffix_sorted. intros x Hx. exact I.
Qed.

Lemma proof_of_sortArray_entail_wit_2 : sortArray_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct l1 as [|key tail].
  { rewrite Zlength_nil in PreH9. lia. }
  assert (Hlen : Zlength l = Zlength l3).
  { rewrite !Zlength_correct. rewrite (Permutation_length PreH10). reflexivity. }
  rewrite PreH4, Zlength_app in Hlen.
  Exists (@nil Z) tail l3 l2 key.
  simpl app.
  rewrite Zlength_nil.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    unfold prefix_suffix_sorted. intros x Hx. inversion Hx.
Qed.

Lemma proof_of_sortArray_entail_wit_3_1 : sortArray_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l3 numsSize i j.
  destruct l2 as [|x xs].
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH14. lia. }
  assert (Hkey : Znth (Zlength l1) ((l1 ++ key :: x :: xs) ++ l4) 0 = key).
  { rewrite <- app_assoc. rewrite app_Znth2 by lia.
    replace (Zlength l1 - Zlength l1) with 0 by lia. reflexivity. }
  assert (Hx : Znth (Zlength l1 + 1) ((l1 ++ key :: x :: xs) ++ l4) 0 = x).
  { rewrite <- app_assoc. rewrite app_Znth2 by lia.
    replace (Zlength l1 + 1 - Zlength l1) with 1 by lia. reflexivity. }
  rewrite Hkey, Hx in PreH1.
  pose proof (Zlength_nonneg l1) as Hlen1.
  repeat rewrite Zlength_app in PreH14.
  repeat rewrite Zlength_cons in PreH14.
  assert (Hswap : Permutation (l1 ++ key :: x :: xs) ((l1 ++ [x]) ++ key :: xs)).
  { rewrite <- app_assoc. simpl. apply Permutation_app_head. apply perm_swap. }
  assert (Hperm : Permutation l (((l1 ++ [x]) ++ key :: xs) ++ l4)).
  { eapply Permutation_trans; [exact PreH15|].
    apply Permutation_app_tail. exact Hswap. }
  assert (Hsorted : prefix_suffix_sorted ((l1 ++ [x]) ++ key :: xs) l4).
  { eapply prefix_suffix_sorted_prefix_perm_local; eauto. }
  assert (Hsingle : prefix_suffix_sorted (l1 ++ [x]) [key]).
  { apply prefix_suffix_sorted_snoc_singleton_local; [exact PreH18|lia]. }
  rewrite Hkey, Hx.
  rewrite replace_Znth_boundary_app_local.
  replace ((l1 ++ x :: x :: xs) ++ l4) with (((l1 ++ [x]) ++ x :: xs) ++ l4)
    by (repeat rewrite <- app_assoc; reflexivity).
  replace (Zlength l1 + 1) with (Zlength (l1 ++ [x]))
    by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
  rewrite replace_Znth_boundary_app_local.
  Exists (l1 ++ [x]) xs (((l1 ++ [x]) ++ key :: xs) ++ l4) l4 key.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity;
      repeat rewrite Zlength_app; repeat rewrite Zlength_cons; rewrite ?Zlength_nil; lia.
Qed.

Lemma proof_of_sortArray_entail_wit_3_2 : sortArray_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst l3 numsSize i j.
  destruct l2 as [|x xs].
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH14. lia. }
  assert (Hkey : Znth (Zlength l1) ((l1 ++ key :: x :: xs) ++ l4) 0 = key).
  { rewrite <- app_assoc. rewrite app_Znth2 by lia.
    replace (Zlength l1 - Zlength l1) with 0 by lia. reflexivity. }
  assert (Hx : Znth (Zlength l1 + 1) ((l1 ++ key :: x :: xs) ++ l4) 0 = x).
  { rewrite <- app_assoc. rewrite app_Znth2 by lia.
    replace (Zlength l1 + 1 - Zlength l1) with 1 by lia. reflexivity. }
  rewrite Hkey, Hx in PreH1.
  pose proof (Zlength_nonneg l1) as Hlen1.
  repeat rewrite Zlength_app in PreH14.
  repeat rewrite Zlength_cons in PreH14.
  assert (Heq : (l1 ++ [key]) ++ x :: xs = l1 ++ key :: x :: xs).
  { rewrite <- app_assoc. reflexivity. }
  assert (Hsingle : prefix_suffix_sorted (l1 ++ [key]) [x]).
  { apply prefix_suffix_sorted_snoc_singleton_local; [|lia].
    eapply prefix_suffix_sorted_singleton_le_local; eauto. }
  Exists (l1 ++ [key]) xs ((l1 ++ key :: x :: xs) ++ l4) l4 x.
  rewrite Heq.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity;
      repeat rewrite Zlength_app; repeat rewrite Zlength_cons; rewrite ?Zlength_nil; lia.
Qed.

Lemma proof_of_sortArray_entail_wit_4 : sortArray_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hempty : l2 = nil).
  { assert (Hz : Zlength l2 = 0).
    { rewrite Zlength_app, Zlength_cons in PreH13. lia. }
    destruct l2; auto.
    rewrite Zlength_cons in Hz.
    pose proof (Zlength_nonneg l2). lia. }
  subst l2.
  assert (Hkey : lowerbound key l4).
  { apply PreH16. apply in_or_app. right. simpl. auto. }
  assert (Hprefix : prefix_suffix_sorted l1 l4).
  { unfold prefix_suffix_sorted in *. intros x Hx.
    apply PreH16. apply in_or_app. left. exact Hx. }
  assert (Hinc : increasing (key :: l4)).
  { apply increasing_cons_local; assumption. }
  assert (Hsorted : prefix_suffix_sorted l1 (key :: l4)).
  { apply prefix_suffix_sorted_extend_suffix_local; assumption. }
  assert (Hshape : l3 = l1 ++ key :: l4).
  { rewrite PreH4, <- app_assoc. reflexivity. }
  rewrite Zlength_app, Zlength_cons, Zlength_nil in PreH13.
  Exists l1 (key :: l4) l3.
  rewrite Zlength_cons.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_sortArray_return_wit_1_split_goal_1 : sortArray_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlen : Zlength l = Zlength l3).
  { rewrite !Zlength_correct. rewrite (Permutation_length PreH10). reflexivity. }
  rewrite PreH4, Zlength_app in Hlen.
  assert (Hone : Zlength l1 = 1) by lia.
  destruct l1 as [|x tail].
  - rewrite Zlength_nil in Hone. lia.
  - destruct tail as [|y tail].
    + rewrite PreH4. simpl.
      apply increasing_cons_local; [apply PreH12; simpl; auto | exact PreH11].
    + repeat rewrite Zlength_cons in Hone.
      pose proof (Zlength_nonneg tail). lia.
Qed.

Lemma proof_of_sortArray_return_wit_1 : sortArray_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sortArray_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_sortArray_return_wit_2_split_goal_1 : sortArray_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct l as [|x tail].
  - simpl. exact I.
  - destruct tail as [|y tail].
    + simpl. exact I.
    + repeat rewrite Zlength_cons in PreH2.
      pose proof (Zlength_nonneg tail). lia.
Qed.

Lemma proof_of_sortArray_return_wit_2_split_goal_2 : sortArray_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_sortArray_return_wit_2 : sortArray_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sortArray_return_wit_2_split_goal_1.
  - Goal_apply proof_of_sortArray_return_wit_2_split_goal_2.
Qed.

