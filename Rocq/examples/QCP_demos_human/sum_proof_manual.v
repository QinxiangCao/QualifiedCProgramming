From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human Require Import sum_c_program.
#[local] Existing Instance sum_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human Require Import sum_goal.
From SimpleC.EE.QCP_demos_human Require Import sum_proof_auto.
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
  destruct (Z_lt_ge_dec i (Zlength l)) as [Hin | Hout].
  - rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite sum_app.
    cbn [sum fold_right]. lia.
  - unfold sublist, Znth.
    cbn [Z.to_nat skipn].
    rewrite Zlength_correct in Hout.
    rewrite !firstn_all2 by lia.
    rewrite nth_overflow by lia.
    lia.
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
  rewrite sublist_self in PreH4 by lia.
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - dump_pre_spatial. exact PreH4.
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
  destruct (Z_lt_ge_dec i (Zlength l)) as [Hin | Hout].
  - rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite sum_app.
    cbn [sum fold_right]. lia.
  - unfold sublist, Znth.
    cbn [Z.to_nat skipn].
    rewrite Zlength_correct in Hout.
    rewrite !firstn_all2 by lia.
    rewrite nth_overflow by lia.
    lia.
Qed.

Lemma proof_of_arr_sum_do_while_entail_wit_1 : arr_sum_do_while_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_do_while_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_arr_sum_do_while_entail_wit_2_split_goal_1 : arr_sum_do_while_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct l; unfold Znth, sublist, sum; simpl; lia.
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
  rewrite sublist_self in PreH4 by lia.
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - dump_pre_spatial. exact PreH4.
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
  destruct (Z_lt_ge_dec i (Zlength l)) as [Hin | Hout].
  - rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite sum_app.
    cbn [sum fold_right]. lia.
  - unfold sublist, Znth.
    cbn [Z.to_nat skipn].
    rewrite Zlength_correct in Hout.
    rewrite !firstn_all2 by lia.
    rewrite nth_overflow by lia.
    lia.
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
  rewrite sublist_self in PreH4 by lia.
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - dump_pre_spatial. exact PreH4.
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
  destruct (Z_lt_ge_dec i (Zlength l)) as [Hin | Hout].
  - rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite sum_app.
    cbn [sum fold_right]. lia.
  - unfold sublist, Znth.
    cbn [Z.to_nat skipn].
    rewrite Zlength_correct in Hout.
    rewrite !firstn_all2 by lia.
    rewrite nth_overflow by lia.
    lia.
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
  rewrite sublist_self in PreH4 by lia.
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - dump_pre_spatial. exact PreH4.
Qed.

Lemma proof_of_arr_sum_which_implies_which_implies_wit_2_split_goal_spatial : arr_sum_which_implies_which_implies_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (IntArray.missing_i_merge_to_full a i n (Znth i l 0) l).
  - dump_pre_spatial. lia.
  - rewrite replace_Znth_Znth by lia. cancel.
Qed.

Lemma proof_of_arr_sum_which_implies_which_implies_wit_2 : arr_sum_which_implies_which_implies_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_which_implies_which_implies_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_arr_sum_update_safety_wit_3_split_goal_1 : arr_sum_update_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hzeros: Zlength (zeros i) = i).
  { unfold zeros. rewrite Zlength_correct, repeat_length, Z2Nat.id by lia. reflexivity. }
  rewrite Znth_replace_Znth_Same.
  2: { rewrite Zlength_app, Hzeros, Zlength_sublist by lia. lia. }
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

Lemma proof_of_arr_sum_update_safety_wit_3_split_goal_2 : arr_sum_update_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hzeros: Zlength (zeros i) = i).
  { unfold zeros. rewrite Zlength_correct, repeat_length, Z2Nat.id by lia. reflexivity. }
  rewrite Znth_replace_Znth_Same.
  2: { rewrite Zlength_app, Hzeros, Zlength_sublist by lia. lia. }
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

Lemma proof_of_arr_sum_update_entail_wit_1 : arr_sum_update_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  change (zeros 0) with (@nil Z).
  simpl app.
  change (sublist 0 0 l) with (@nil Z).
  rewrite (sublist_self l n) by lia.
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - split_pures; dump_pre_spatial; try reflexivity; try assumption; lia.
Qed.

Lemma proof_of_arr_sum_update_entail_wit_2_split_goal_1 : arr_sum_update_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hz : Zlength (zeros i) = i).
  { unfold zeros. rewrite Zlength_correct, repeat_length, Z2Nat.id by lia. reflexivity. }
  rewrite Znth_replace_Znth_Same.
  2: { rewrite Zlength_app, Hz, Zlength_sublist by lia. lia. }
  subst ret.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite sum_app. simpl. lia.
Qed.

Lemma proof_of_arr_sum_update_entail_wit_2_split_goal_2 : arr_sum_update_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hz : Zlength (zeros i) = i).
  { unfold zeros. rewrite Zlength_correct, repeat_length, Z2Nat.id by lia. reflexivity. }
  rewrite (sublist_split i n (i + 1) l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  simpl app.
  rewrite replace_Znth_app_r by lia.
  rewrite (replace_Znth_nothing i (zeros i)) by lia.
  rewrite Hz. replace (i - i) with 0 by lia.
  change (replace_Znth i 0 (zeros i ++ Znth i l 0 :: sublist (i + 1) n l) = zeros (i + 1) ++ sublist (i + 1) n l).
  rewrite replace_Znth_app_r by lia.
  rewrite (replace_Znth_nothing i (zeros i)) by lia.
  rewrite Hz. replace (i - i) with 0 by lia.
  change (zeros i ++ 0 :: sublist (i + 1) n l = zeros (i + 1) ++ sublist (i + 1) n l).
  assert (Hnext : zeros (i + 1) = zeros i ++ [0]).
  { unfold zeros. rewrite Z2Nat.inj_add by lia. rewrite repeat_app. reflexivity. }
  rewrite Hnext, <- app_assoc. reflexivity.
Qed.

Lemma proof_of_arr_sum_update_entail_wit_2 : arr_sum_update_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_arr_sum_update_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_arr_sum_update_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_arr_sum_update_return_wit_1_split_goal_1 : arr_sum_update_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite sublist_self in PreH5 by lia.
  exact PreH5.
Qed.

Lemma proof_of_arr_sum_update_return_wit_1_split_goal_2 : arr_sum_update_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  subst i.
  rewrite Zsublist_nil by lia.
  apply app_nil_r.
Qed.

Lemma proof_of_arr_sum_update_return_wit_1 : arr_sum_update_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_arr_sum_update_return_wit_1_split_goal_1.
  - Goal_apply proof_of_arr_sum_update_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_arr_sum_update_which_implies_wit_1_split_goal_1 : arr_sum_update_which_implies_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hz : Zlength (zeros i) = i).
  { unfold zeros. rewrite Zlength_correct, repeat_length, Z2Nat.id by lia. reflexivity. }
  rewrite app_Znth2 by lia.
  rewrite Hz. replace (i - i) with 0 by lia.
  rewrite Znth_sublist by lia. reflexivity.
Qed.

Lemma proof_of_arr_sum_update_which_implies_wit_1 : arr_sum_update_which_implies_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_update_which_implies_wit_1_split_goal_1.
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
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_arr_sum_pointer_entail_wit_1 : arr_sum_pointer_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_pointer_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_arr_sum_pointer_entail_wit_2_split_goal_1 : arr_sum_pointer_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intro Heq. subst i.
  rewrite Z.sub_diag in PreH1.
  vm_compute in PreH1. contradiction.
Qed.

Lemma proof_of_arr_sum_pointer_entail_wit_2 : arr_sum_pointer_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_pointer_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_arr_sum_pointer_entail_wit_3_split_goal_1 : arr_sum_pointer_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst ret.
  destruct (Z_lt_ge_dec i (Zlength l)) as [Hin | Hout].
  - rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite sum_app.
    cbn [sum fold_right]. lia.
  - unfold sublist, Znth.
    cbn [Z.to_nat skipn].
    rewrite Zlength_correct in Hout.
    rewrite !firstn_all2 by lia.
    rewrite nth_overflow by lia.
    lia.
Qed.

Lemma proof_of_arr_sum_pointer_entail_wit_3 : arr_sum_pointer_entail_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_arr_sum_pointer_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_arr_sum_pointer_return_wit_1_split_goal_1 : arr_sum_pointer_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_arr_sum_pointer_return_wit_1 : arr_sum_pointer_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  change ((a + n * 4 - (a + i * 4)) ÷ 4 = 0) in PreH1.
  replace (a + n * 4 - (a + i * 4)) with ((n-i)*4) in PreH1 by ring.
  rewrite Z.quot_mul in PreH1 by lia.
  prop_apply_p (IntArray.full_Zlength a n l).
  Intros_p Hlen.
  rewrite sublist_self in PreH4 by lia.
  split_pure_spatial.
  - cancel (IntArray.full a n l).
  - dump_pre_spatial. exact PreH4.
Qed.

