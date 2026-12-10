From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import sum_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sum_proof_auto.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_arr_sum_safety_wit_3_split_goal_1 : arr_sum_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; match goal with H: forall j:Z, _ |- _ => specialize (H k Hk); lia end. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_safety_wit_3_split_goal_2 : arr_sum_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; match goal with H: forall j:Z, _ |- _ => specialize (H k Hk); lia end. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_safety_wit_3 : arr_sum_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_arr_sum_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_arr_sum_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_arr_sum_entail_wit_1_split_goal_1 : arr_sum_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_arr_sum_entail_wit_1 : arr_sum_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_arr_sum_entail_wit_2_split_goal_1 : arr_sum_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst ret.
  assert (Hprefix : forall (xs : list Z) (k : nat),
    sum (firstn k xs) + nth k xs 0 = sum (firstn (S k) xs)).
  {
    intro xs. induction xs as [|x xs IH]; intros [|k];
      cbn [firstn nth sum fold_right]; try lia.
    change (x + sum (firstn k xs) + nth k xs 0 = x + sum (firstn (S k) xs)).
    rewrite <- (IH k). lia.
  }
  unfold sublist, Znth.
  cbn [Z.to_nat skipn].
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  apply Hprefix.
Qed.

Lemma proof_of_arr_sum_entail_wit_2 : arr_sum_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_arr_sum_return_wit_1_split_goal_1 : arr_sum_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_arr_sum_return_wit_1 : arr_sum_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - dump_pre_spatial.
    rewrite sublist_self in PreH7 by lia.
    exact PreH7.
Qed.

Lemma proof_of_arr_sum_do_while_safety_wit_8_split_goal_1 : arr_sum_do_while_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; match goal with H: forall j:Z, _ |- _ => specialize (H k Hk); lia end. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_do_while_safety_wit_8_split_goal_2 : arr_sum_do_while_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; match goal with H: forall j:Z, _ |- _ => specialize (H k Hk); lia end. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_do_while_safety_wit_8 : arr_sum_do_while_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_arr_sum_do_while_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_arr_sum_do_while_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_arr_sum_do_while_entail_wit_1_split_goal_1 : arr_sum_do_while_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst ret.
  assert (Hprefix : forall (xs : list Z) (k : nat),
    sum (firstn k xs) + nth k xs 0 = sum (firstn (S k) xs)).
  {
    intro xs. induction xs as [|x xs IH]; intros [|k];
      cbn [firstn nth sum fold_right]; try lia.
    change (x + sum (firstn k xs) + nth k xs 0 = x + sum (firstn (S k) xs)).
    rewrite <- (IH k). lia.
  }
  unfold sublist, Znth.
  cbn [Z.to_nat skipn].
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  apply Hprefix.
Qed.

Lemma proof_of_arr_sum_do_while_entail_wit_1 : arr_sum_do_while_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_do_while_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_arr_sum_do_while_entail_wit_2_split_goal_1 : arr_sum_do_while_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct l as [| x xs].
  - reflexivity.
  - change (x = x + 0). lia.
Qed.

Lemma proof_of_arr_sum_do_while_entail_wit_2 : arr_sum_do_while_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_do_while_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_arr_sum_do_while_return_wit_1_split_goal_1 : arr_sum_do_while_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_arr_sum_do_while_return_wit_1 : arr_sum_do_while_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - dump_pre_spatial.
    rewrite sublist_self in PreH7 by lia.
    exact PreH7.
Qed.

Lemma proof_of_arr_sum_for_safety_wit_3_split_goal_1 : arr_sum_for_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; match goal with H: forall j:Z, _ |- _ => specialize (H k Hk); lia end. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_for_safety_wit_3_split_goal_2 : arr_sum_for_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; match goal with H: forall j:Z, _ |- _ => specialize (H k Hk); lia end. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_for_safety_wit_3 : arr_sum_for_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_arr_sum_for_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_arr_sum_for_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_arr_sum_for_entail_wit_1_split_goal_1 : arr_sum_for_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_arr_sum_for_entail_wit_1 : arr_sum_for_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_for_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_arr_sum_for_entail_wit_2_split_goal_1 : arr_sum_for_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst ret.
  assert (Hprefix : forall (xs : list Z) (k : nat),
    sum (firstn k xs) + nth k xs 0 = sum (firstn (S k) xs)).
  {
    intro xs. induction xs as [|x xs IH]; intros [|k];
      cbn [firstn nth sum fold_right]; try lia.
    change (x + sum (firstn k xs) + nth k xs 0 = x + sum (firstn (S k) xs)).
    rewrite <- (IH k). lia.
  }
  unfold sublist, Znth.
  cbn [Z.to_nat skipn].
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  apply Hprefix.
Qed.

Lemma proof_of_arr_sum_for_entail_wit_2 : arr_sum_for_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_for_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_arr_sum_for_return_wit_1_split_goal_1 : arr_sum_for_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_arr_sum_for_return_wit_1 : arr_sum_for_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - dump_pre_spatial.
    rewrite sublist_self in PreH7 by lia.
    exact PreH7.
Qed.

Lemma proof_of_arr_sum_which_implies_safety_wit_3_split_goal_1 : arr_sum_which_implies_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; match goal with H: forall j:Z, _ |- _ => specialize (H k Hk); lia end. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_which_implies_safety_wit_3_split_goal_2 : arr_sum_which_implies_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; match goal with H: forall j:Z, _ |- _ => specialize (H k Hk); lia end. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_which_implies_safety_wit_3 : arr_sum_which_implies_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_arr_sum_which_implies_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_arr_sum_which_implies_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_arr_sum_which_implies_entail_wit_1_split_goal_1 : arr_sum_which_implies_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_arr_sum_which_implies_entail_wit_1 : arr_sum_which_implies_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_which_implies_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_arr_sum_which_implies_entail_wit_2_split_goal_1 : arr_sum_which_implies_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst ret.
  assert (Hprefix : forall (xs : list Z) (k : nat),
    sum (firstn k xs) + nth k xs 0 = sum (firstn (S k) xs)).
  {
    intro xs. induction xs as [|x xs IH]; intros [|k];
      cbn [firstn nth sum fold_right]; try lia.
    change (x + sum (firstn k xs) + nth k xs 0 = x + sum (firstn (S k) xs)).
    rewrite <- (IH k). lia.
  }
  unfold sublist, Znth.
  cbn [Z.to_nat skipn].
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  apply Hprefix.
Qed.

Lemma proof_of_arr_sum_which_implies_entail_wit_2 : arr_sum_which_implies_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_which_implies_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_arr_sum_which_implies_return_wit_1_split_goal_1 : arr_sum_which_implies_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_arr_sum_which_implies_return_wit_1 : arr_sum_which_implies_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - dump_pre_spatial.
    rewrite sublist_self in PreH7 by lia.
    exact PreH7.
Qed.

Lemma proof_of_arr_sum_update_safety_wit_3_split_goal_1 : arr_sum_update_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH10 i ltac:(lia)).
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; pose proof (PreH8 k Hk); lia. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_update_safety_wit_3_split_goal_2 : arr_sum_update_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite (PreH10 i ltac:(lia)).
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; pose proof (PreH8 k Hk); lia. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_update_safety_wit_3 : arr_sum_update_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_arr_sum_update_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_arr_sum_update_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_arr_sum_update_entail_wit_1_split_goal_1 : arr_sum_update_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_arr_sum_update_entail_wit_1_split_goal_2 : arr_sum_update_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_arr_sum_update_entail_wit_1_split_goal_3 : arr_sum_update_entail_wit_1_split_goal_3.
Proof. Abort.

Lemma proof_of_arr_sum_update_entail_wit_1_split_goal_4 : arr_sum_update_entail_wit_1_split_goal_4.
Proof. Abort.

Lemma proof_of_arr_sum_update_entail_wit_1_split_goal_5 : arr_sum_update_entail_wit_1_split_goal_5.
Proof. Abort.

Lemma proof_of_arr_sum_update_entail_wit_1 : arr_sum_update_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  Exists l.
  change (sublist 0 0 l) with (@nil Z).
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; intros; lia.
Qed.

Lemma proof_of_arr_sum_update_entail_wit_2_split_goal_1 : arr_sum_update_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (PreH10 i ltac:(lia)), PreH11.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite sum_app. simpl. lia.
Qed.

Lemma proof_of_arr_sum_update_entail_wit_2_split_goal_2 : arr_sum_update_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Znth_replace_Znth_Diff by lia.
  apply PreH10. lia.
Qed.

Lemma proof_of_arr_sum_update_entail_wit_2_split_goal_3 : arr_sum_update_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec k i) as [Heq | Hneq].
  - subst k. apply Znth_replace_Znth_Same. lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply PreH9. lia.
Qed.

Lemma proof_of_arr_sum_update_entail_wit_2_split_goal_4 : arr_sum_update_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. exact PreH7.
Qed.

Lemma proof_of_arr_sum_update_entail_wit_2 : arr_sum_update_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_arr_sum_update_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_arr_sum_update_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_arr_sum_update_entail_wit_2_split_goal_3.
  - Goal_apply proof_of_arr_sum_update_entail_wit_2_split_goal_4.
Qed.

Lemma proof_of_arr_sum_update_return_wit_1_split_goal_1 : arr_sum_update_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH9. lia.
Qed.

Lemma proof_of_arr_sum_update_return_wit_1_split_goal_2 : arr_sum_update_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite sublist_self in PreH11 by lia.
  exact PreH11.
Qed.

Lemma proof_of_arr_sum_update_return_wit_1 : arr_sum_update_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_arr_sum_update_return_wit_1_split_goal_1.
  - Goal_apply proof_of_arr_sum_update_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_arr_sum_pointer_safety_wit_4_split_goal_1 : arr_sum_pointer_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; match goal with H: forall j:Z, _ |- _ => specialize (H k Hk); lia end. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_pointer_safety_wit_4_split_goal_2 : arr_sum_pointer_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  dump_pre_spatial.
  assert (Helt: forall k, 0 <= k < n -> 0 <= Znth k l 0 <= 99).
  { intros k Hk; match goal with H: forall j:Z, _ |- _ => specialize (H k Hk); lia end. }
  assert (Hsum: 0 <= sum (sublist 0 i l) <= i * 99).
  { pose proof (sum_bound 99 (sublist 0 i l)) as Hbound.
    rewrite <- Zlength_correct in Hbound.
    rewrite Zlength_sublist0 in Hbound by lia.
    apply Hbound. intros k Hk.
    destruct (Z_lt_ge_dec k i).
    - rewrite Znth_sublist0 by lia. apply Helt. lia.
    - rewrite Znth_sublist_ge by lia. lia. }
  pose proof (Helt i ltac:(lia)).
  int_auto.
Qed.

Lemma proof_of_arr_sum_pointer_safety_wit_4 : arr_sum_pointer_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_arr_sum_pointer_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_arr_sum_pointer_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_arr_sum_pointer_entail_wit_1_split_goal_1 : arr_sum_pointer_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_arr_sum_pointer_entail_wit_1_split_goal_2 : arr_sum_pointer_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_arr_sum_pointer_entail_wit_1 : arr_sum_pointer_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    reflexivity.
Qed.

Lemma proof_of_arr_sum_pointer_entail_wit_2_split_goal_1 : arr_sum_pointer_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Heq. rewrite Heq, Z.sub_diag in PreH1.
  vm_compute in PreH1. contradiction.
Qed.

Lemma proof_of_arr_sum_pointer_entail_wit_2_split_goal_2 : arr_sum_pointer_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i <> n).
  { intro Heq. subst i. rewrite PreH8, Z.sub_diag in PreH1.
    vm_compute in PreH1. contradiction. }
  lia.
Qed.

Lemma proof_of_arr_sum_pointer_entail_wit_2 : arr_sum_pointer_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_arr_sum_pointer_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_arr_sum_pointer_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_arr_sum_pointer_entail_wit_3_split_goal_1 : arr_sum_pointer_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst ret.
  assert (Hprefix : forall (xs : list Z) (k : nat),
    sum (firstn k xs) + nth k xs 0 = sum (firstn (S k) xs)).
  {
    intro xs. induction xs as [|x xs IH]; intros [|k];
      cbn [firstn nth sum fold_right]; try lia.
    change (x + sum (firstn k xs) + nth k xs 0 = x + sum (firstn (S k) xs)).
    rewrite <- (IH k). lia.
  }
  unfold sublist, Znth.
  cbn [Z.to_nat skipn].
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  apply Hprefix.
Qed.

Lemma proof_of_arr_sum_pointer_entail_wit_3 : arr_sum_pointer_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_pointer_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_arr_sum_pointer_return_wit_1_split_goal_1 : arr_sum_pointer_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH8 in PreH1.
  change ((a + n * 4 - (a + i * 4)) ÷ 4 = 0) in PreH1.
  replace (a + n * 4 - (a + i * 4)) with ((n-i)*4) in PreH1 by ring.
  rewrite Z.quot_mul in PreH1 by lia.
  rewrite sublist_self in PreH9 by lia.
  exact PreH9.
Qed.

Lemma proof_of_arr_sum_pointer_return_wit_1 : arr_sum_pointer_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_pointer_return_wit_1_split_goal_1.
Qed.

