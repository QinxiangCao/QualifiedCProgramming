From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_copyi_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_copyi_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpn_copyi_entail_wit_1_off_zero_split_goal_spatial : mpn_copyi_entail_wit_1_off_zero_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst off.
  sep_apply UIntArray.full_to_seg.
  replace (n + 0) with n by lia.
  sep_apply (UIntArray.seg_split_to_seg d 0 0 n l); try lia.
  try rewrite Zsublist_nil by lia.
  try rewrite sublist_self by lia.
  try rewrite UIntArray.seg_empty.
  replace (sublist 0 (0 - 0) l) with (@nil Z)
    by (rewrite (Zsublist_nil l 0 (0 - 0)); [reflexivity | lia]).
  try rewrite UIntArray.seg_empty.
  replace (sublist (0 - 0) (n - 0) l) with (sublist 0 n l) by (f_equal; lia).
  replace (sublist 0 n l) with l.
  - normalize.
    Intros.
    repeat cancel.
  - replace n with (n + 0) by lia.
    rewrite <- PreH5.
    rewrite sublist_self; reflexivity.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_1_off_zero : mpn_copyi_entail_wit_1_off_zero.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyi_entail_wit_1_off_zero_split_goal_spatial.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_2_off_pos_split_goal_spatial : mpn_copyi_entail_wit_2_off_pos_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply UIntArray.full_to_seg.
  sep_apply (UIntArray.seg_split_to_seg d 0 0 (n + off) l); try lia.
  try rewrite Zsublist_nil by lia.
  try rewrite UIntArray.seg_empty.
  replace (sublist (0 - 0) (n + off - 0) l)
    with (sublist 0 (n + off) l) by (f_equal; lia).
  normalize.
  Intros.
  repeat cancel.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_2_off_pos : mpn_copyi_entail_wit_2_off_pos.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyi_entail_wit_2_off_pos_split_goal_spatial.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_3_off_zero_split_goal_1 : mpn_copyi_entail_wit_3_off_zero_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_copyi_entail_wit_3_off_zero : mpn_copyi_entail_wit_3_off_zero.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyi_entail_wit_3_off_zero_split_goal_1.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_4_off_pos_split_goal_1 : mpn_copyi_entail_wit_4_off_pos_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (off + 0) with off by lia.
  rewrite Zsublist_nil by lia.
  reflexivity.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_4_off_pos : mpn_copyi_entail_wit_4_off_pos.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyi_entail_wit_4_off_pos_split_goal_1.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_5_non_alias_split_goal_1 : mpn_copyi_entail_wit_5_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (Zlength_nonneg l). lia.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_5_non_alias_split_goal_2 : mpn_copyi_entail_wit_5_non_alias_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpn_copyi_entail_wit_5_non_alias : mpn_copyi_entail_wit_5_non_alias.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_copyi_entail_wit_5_non_alias_split_goal_1.
  - Goal_apply proof_of_mpn_copyi_entail_wit_5_non_alias_split_goal_2.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_6_off_zero_split_goal_1 : mpn_copyi_entail_wit_6_off_zero_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite (sublist_split 0 (i + 1) i); try lia.
  reflexivity.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_6_off_zero : mpn_copyi_entail_wit_6_off_zero.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyi_entail_wit_6_off_zero_split_goal_1.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_7_off_pos_split_goal_1 : mpn_copyi_entail_wit_7_off_pos_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (off + (i + 1)) with (off + i + 1) by lia.
  rewrite (sublist_split off (off + i + 1)
    (off + i) l) by lia.
  f_equal.
  replace (i - i) with 0 by lia.
  rewrite (sublist_single 0 (off + i) l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  unfold replace_Znth.
  simpl.
  rewrite Znth0_cons.
  dump_pre_spatial.
  reflexivity.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_7_off_pos_split_goal_spatial : mpn_copyi_entail_wit_7_off_pos_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst s.
  rewrite <- (UIntArray.seg_shift d off i (i + 1)
    (sublist (off + i) (off + i + 1) l)).
  replace (off + (i + 1)) with (off + i + 1) by lia.
  sep_apply (UIntArray.seg_merge_to_seg d (off + i) (off + i + 1)
    (n + off)
    (sublist (off + i) (off + i + 1) l)
    (sublist (off + i + 1) (n + off) l)); try lia.
  rewrite <- (sublist_split (off + i) (n + off)
    (off + i + 1) l) by lia.
  sep_apply (UIntArray.seg_merge_to_seg d (i + 1) (off + i)
    (n + off)
    (sublist (i + 1) (off + i) l)
    (sublist (off + i) (n + off) l)); try lia.
  rewrite <- (sublist_split (i + 1) (n + off)
    (off + i) l) by lia.
  cancel.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_7_off_pos : mpn_copyi_entail_wit_7_off_pos.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_copyi_entail_wit_7_off_pos_split_goal_spatial.
  - Goal_apply proof_of_mpn_copyi_entail_wit_7_off_pos_split_goal_1.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_8_non_alias_split_goal_1 : mpn_copyi_entail_wit_8_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite (sublist_split 0 (i + 1) i); try lia.
  rewrite <- sublist_single; try lia.
  reflexivity.
Qed.

Lemma proof_of_mpn_copyi_entail_wit_8_non_alias : mpn_copyi_entail_wit_8_non_alias.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyi_entail_wit_8_non_alias_split_goal_1.
Qed.

Lemma proof_of_mpn_copyi_return_wit_1_off_zero_split_goal_1 : mpn_copyi_return_wit_1_off_zero_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (i = n) by lia.
  subst i; subst off.
  replace (0 + n) with n by lia.
  rewrite (Zsublist_nil l n n) by lia.
  rewrite app_nil_r.
  reflexivity.
Qed.

Lemma proof_of_mpn_copyi_return_wit_1_off_zero_split_goal_spatial : mpn_copyi_return_wit_1_off_zero_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (i = n) by lia.
  subst i.
  subst off.
  replace (0 + n) with n by lia.
  replace (n + 0) with n by lia.
  rewrite (Zsublist_nil l n n) by lia.
  rewrite UIntArray.seg_empty.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    reflexivity.
Qed.

Lemma proof_of_mpn_copyi_return_wit_1_off_zero : mpn_copyi_return_wit_1_off_zero.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_copyi_return_wit_1_off_zero_split_goal_spatial.
  - Goal_apply proof_of_mpn_copyi_return_wit_1_off_zero_split_goal_1.
Qed.

Lemma proof_of_mpn_copyi_return_wit_2_off_pos_split_goal_spatial : mpn_copyi_return_wit_2_off_pos_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (i = n) by lia.
  subst i.
  cancel.
Qed.

Lemma proof_of_mpn_copyi_return_wit_2_off_pos : mpn_copyi_return_wit_2_off_pos.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyi_return_wit_2_off_pos_split_goal_spatial.
Qed.

Lemma proof_of_mpn_copyi_return_wit_3_non_alias_split_goal_spatial : mpn_copyi_return_wit_3_non_alias_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpd_store_Z, mpd_store_list.
  Exists l l.
  assert (i = n) by lia.
  subst i.
  rewrite sublist_self; try lia.
  subst n.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try (split; assumption); reflexivity.
Qed.

Lemma proof_of_mpn_copyi_return_wit_3_non_alias : mpn_copyi_return_wit_3_non_alias.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyi_return_wit_3_non_alias_split_goal_spatial.
Qed.

Lemma proof_of_mpn_copyi_which_implies_wit_1 : mpn_copyi_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpd_store_Z, mpd_store_list.
  Intros l.
  Exists l. subst n.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try reflexivity;
      destruct H; assumption.
Qed.

Lemma proof_of_mpn_copyi_which_implies_wit_2_split_goal_1 : mpn_copyi_which_implies_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite (sublist_split i n (i + 1)); try lia.
  reflexivity.
Qed.

Lemma proof_of_mpn_copyi_which_implies_wit_2_split_goal_2 : mpn_copyi_which_implies_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zlength_sublist by lia.
  reflexivity.
Qed.

Lemma proof_of_mpn_copyi_which_implies_wit_2 : mpn_copyi_which_implies_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_copyi_which_implies_wit_2_split_goal_1.
  - Goal_apply proof_of_mpn_copyi_which_implies_wit_2_split_goal_2.
Qed.

Lemma proof_of_mpn_copyi_which_implies_wit_3_split_goal_spatial : mpn_copyi_which_implies_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst s.
  sep_apply (UIntArray.seg_split_to_seg d i (i + 1) (n + off)
    (sublist i (n + off) l)); try lia.
  rewrite Zsublist_Zsublist by lia.
  replace (0 + i) with i by lia.
  replace (i + 1 - i + i) with (i + 1) by lia.
  sep_apply (UIntArray.seg_split_to_seg d (i + 1) (off + i)
    (n + off)
    (sublist (i + 1 - i) (n + off - i)
      (sublist i (n + off) l))); try lia.
  repeat rewrite Zsublist_Zsublist by lia.
  replace (0 + (i + 1 - i) + i) with (i + 1) by lia.
  replace (off + i - (i + 1) + (i + 1 - i) + i)
    with (off + i) by lia.
  replace (n + off - (i + 1) + (i + 1 - i) + i)
    with (n + off) by lia.
  sep_apply (UIntArray.seg_split_to_seg d (off + i)
    (off + i + 1) (n + off)
    (sublist (off + i) (n + off) l)); try lia.
  repeat rewrite Zsublist_Zsublist by lia.
  replace (0 + (off + i)) with (off + i) by lia.
  replace (off + i + 1 - (off + i) + (off + i))
    with (off + i + 1) by lia.
  replace (n + off - (off + i) + (off + i))
    with (n + off) by lia.
  replace (off + i + 1) with (off + (i + 1)) by lia.
  rewrite (UIntArray.seg_shift d off i (i + 1)
    (sublist (off + i) (off + (i + 1)) l)).
  cancel.
Qed.

Lemma proof_of_mpn_copyi_which_implies_wit_3 : mpn_copyi_which_implies_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyi_which_implies_wit_3_split_goal_spatial.
Qed.
