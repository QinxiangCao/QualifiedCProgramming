Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2024.P11361 Require Import edit_c_program edit_goal.
From SimpleC.EE.LLM_bench.NOIP.y2024.P11361 Require Import edit_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2024.P11361.edit_lib.
Local Open Scope sac.

Lemma proof_of_read_block_safety_wit_21_split_goal_1 : read_block_safety_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hcase : Znth i s0 0 = 48 \/ Znth i s0 0 = 49) by lia.
  destruct Hcase as [Hcase | Hcase]; rewrite Hcase;
    replace (48 - 48) with 0 by lia;
    replace (49 - 48) with 1 by lia; lia.
Qed.

Lemma proof_of_read_block_safety_wit_21_split_goal_2 : read_block_safety_wit_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hcase : Znth i s0 0 = 48 \/ Znth i s0 0 = 49) by lia.
  destruct Hcase as [Hcase | Hcase]; rewrite Hcase;
    replace (48 - 48) with 0 by lia;
    replace (49 - 48) with 1 by lia; lia.
Qed.

Lemma proof_of_read_block_safety_wit_21 : read_block_safety_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_read_block_safety_wit_21_split_goal_1.
  - Goal_apply proof_of_read_block_safety_wit_21_split_goal_2.
Qed.

Lemma proof_of_read_block_entail_wit_1_split_goal_1 : read_block_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- Znth ?j ?t 0 = 49 =>
    assert (j = start) by lia; subst j; assumption
  end.
Qed.

Lemma proof_of_read_block_entail_wit_1 : read_block_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_read_block_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_read_block_entail_wit_3_1_split_goal_1 : read_block_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hzero, Hone. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_1_split_goal_2 : read_block_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hone. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_1_split_goal_3 : read_block_entail_wit_3_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hzero. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_1_split_goal_4 : read_block_entail_wit_3_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hone, Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_read_block_entail_wit_3_1_split_goal_5 : read_block_entail_wit_3_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hzero, Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_read_block_entail_wit_3_1_split_goal_6 : read_block_entail_wit_3_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold edit_boundary. right. left. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_1_split_goal_7 : read_block_entail_wit_3_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with |- edit_block ?t ?lo ?hi =>
    apply (proj1 (edit_block_from_run__read_boundaries t lo hi
      ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)
      ltac:(left; lia)))
  end.
Qed.

Lemma proof_of_read_block_entail_wit_3_1_split_goal_8 : read_block_entail_wit_3_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_read_block_entail_wit_3_1 : read_block_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_read_block_entail_wit_3_1_split_goal_1.
  - Goal_apply proof_of_read_block_entail_wit_3_1_split_goal_2.
  - Goal_apply proof_of_read_block_entail_wit_3_1_split_goal_3.
  - Goal_apply proof_of_read_block_entail_wit_3_1_split_goal_4.
  - Goal_apply proof_of_read_block_entail_wit_3_1_split_goal_5.
  - Goal_apply proof_of_read_block_entail_wit_3_1_split_goal_6.
  - Goal_apply proof_of_read_block_entail_wit_3_1_split_goal_7.
  - Goal_apply proof_of_read_block_entail_wit_3_1_split_goal_8.
Qed.

Lemma proof_of_read_block_entail_wit_3_2_split_goal_1 : read_block_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hzero, Hone. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_2_split_goal_2 : read_block_entail_wit_3_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hone. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_2_split_goal_3 : read_block_entail_wit_3_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hzero. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_2_split_goal_4 : read_block_entail_wit_3_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hone, Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_read_block_entail_wit_3_2_split_goal_5 : read_block_entail_wit_3_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hzero, Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_read_block_entail_wit_3_2_split_goal_6 : read_block_entail_wit_3_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : edit_binary_pair ?s ?t ?n |- _ =>
    destruct (H last ltac:(lia)) as [_ [_ [Hlo Hhi]]]
  end.
  unfold edit_boundary. right. right. right. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_2_split_goal_7 : read_block_entail_wit_3_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : edit_binary_pair ?s ?t ?n |- _ =>
    destruct (H last ltac:(lia)) as [_ [_ [Hlo Hhi]]]
  end.
  match goal with |- edit_block ?t ?lo ?hi =>
    apply (proj1 (edit_block_from_run__read_boundaries t lo hi
      ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(assumption)
      ltac:(right; lia)))
  end.
Qed.

Lemma proof_of_read_block_entail_wit_3_2_split_goal_8 : read_block_entail_wit_3_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_read_block_entail_wit_3_2 : read_block_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_read_block_entail_wit_3_2_split_goal_1.
  - Goal_apply proof_of_read_block_entail_wit_3_2_split_goal_2.
  - Goal_apply proof_of_read_block_entail_wit_3_2_split_goal_3.
  - Goal_apply proof_of_read_block_entail_wit_3_2_split_goal_4.
  - Goal_apply proof_of_read_block_entail_wit_3_2_split_goal_5.
  - Goal_apply proof_of_read_block_entail_wit_3_2_split_goal_6.
  - Goal_apply proof_of_read_block_entail_wit_3_2_split_goal_7.
  - Goal_apply proof_of_read_block_entail_wit_3_2_split_goal_8.
Qed.

Lemma proof_of_read_block_entail_wit_3_3_split_goal_1 : read_block_entail_wit_3_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hzero, Hone. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_3_split_goal_2 : read_block_entail_wit_3_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hone. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_3_split_goal_3 : read_block_entail_wit_3_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hzero. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_3_split_goal_4 : read_block_entail_wit_3_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hone, Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_read_block_entail_wit_3_3_split_goal_5 : read_block_entail_wit_3_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : Zlength ?c = 2 |- _ =>
    destruct (edit_clear_zero__read_boundaries c H) as [Hzero Hone]
  end.
  rewrite Hzero, Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_read_block_entail_wit_3_3_split_goal_6 : read_block_entail_wit_3_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : edit_binary_pair ?s ?t ?n |- _ =>
    destruct (H start ltac:(lia)) as [_ [_ [Hlo Hhi]]]
  end.
  unfold edit_boundary. right. right. left.
  replace (start + 1 - 1) with start by lia. lia.
Qed.

Lemma proof_of_read_block_entail_wit_3_3_split_goal_7 : read_block_entail_wit_3_3_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : edit_binary_pair ?s ?t ?n |- _ =>
    destruct (H start ltac:(lia)) as [_ [_ [Hlo Hhi]]]
  end.
  unfold edit_block. split; [lia|]. split; [lia|].
  left. split; [reflexivity|lia].
Qed.

Lemma proof_of_read_block_entail_wit_3_3_split_goal_8 : read_block_entail_wit_3_3_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_read_block_entail_wit_3_3 : read_block_entail_wit_3_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_read_block_entail_wit_3_3_split_goal_1.
  - Goal_apply proof_of_read_block_entail_wit_3_3_split_goal_2.
  - Goal_apply proof_of_read_block_entail_wit_3_3_split_goal_3.
  - Goal_apply proof_of_read_block_entail_wit_3_3_split_goal_4.
  - Goal_apply proof_of_read_block_entail_wit_3_3_split_goal_5.
  - Goal_apply proof_of_read_block_entail_wit_3_3_split_goal_6.
  - Goal_apply proof_of_read_block_entail_wit_3_3_split_goal_7.
  - Goal_apply proof_of_read_block_entail_wit_3_3_split_goal_8.
Qed.

Lemma proof_of_read_block_entail_wit_4_split_goal_1 : read_block_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold edit_binary_pair in PreH12.
  specialize (PreH12 i ltac:(lia)). tauto.
Qed.

Lemma proof_of_read_block_entail_wit_4_split_goal_2 : read_block_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold edit_binary_pair in PreH12.
  specialize (PreH12 i ltac:(lia)). tauto.
Qed.

Lemma proof_of_read_block_entail_wit_4 : read_block_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_read_block_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_read_block_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_read_block_entail_wit_5_split_goal_1 : read_block_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcase : Znth i s0 0 = 48 \/ Znth i s0 0 = 49) by lia.
  destruct Hcase as [Hcase | Hcase]; rewrite Hcase;
    replace (48 - 48) with 0 by lia;
    replace (49 - 48) with 1 by lia;
    repeat first [rewrite Znth_replace_Znth_Same by lia |
                  rewrite Znth_replace_Znth_Diff by lia]; lia.
Qed.

Lemma proof_of_read_block_entail_wit_5_split_goal_2 : read_block_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcase : Znth i s0 0 = 48 \/ Znth i s0 0 = 49) by lia.
  destruct Hcase as [Hcase | Hcase]; rewrite Hcase;
    replace (48 - 48) with 0 by lia;
    replace (49 - 48) with 1 by lia;
    repeat first [rewrite Znth_replace_Znth_Same by lia |
                  rewrite Znth_replace_Znth_Diff by lia]; lia.
Qed.

Lemma proof_of_read_block_entail_wit_5_split_goal_3 : read_block_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hcase : Znth i s0 0 = 48 \/ Znth i s0 0 = 49) by lia.
  destruct Hcase as [Hcase | Hcase]; rewrite Hcase;
    replace (48 - 48) with 0 by lia;
    replace (49 - 48) with 1 by lia;
    repeat first [rewrite Znth_replace_Znth_Same by lia |
                  rewrite Znth_replace_Znth_Diff by lia]; lia.
Qed.

Lemma proof_of_read_block_entail_wit_5_split_goal_4 : read_block_entail_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (edit_count_prefix_succ__read_counts s0 start i 49) by lia.
  assert (Hcase : Znth i s0 0 = 48 \/ Znth i s0 0 = 49) by lia.
  destruct Hcase as [Hcase | Hcase]; rewrite Hcase;
    replace (48 - 48) with 0 by lia;
    replace (49 - 48) with 1 by lia;
    repeat first [rewrite Znth_replace_Znth_Same by lia |
                  rewrite Znth_replace_Znth_Diff by lia];
    destruct (Z.eq_dec 48 49); destruct (Z.eq_dec 49 49); lia.
Qed.

Lemma proof_of_read_block_entail_wit_5_split_goal_5 : read_block_entail_wit_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (edit_count_prefix_succ__read_counts s0 start i 48) by lia.
  assert (Hcase : Znth i s0 0 = 48 \/ Znth i s0 0 = 49) by lia.
  destruct Hcase as [Hcase | Hcase]; rewrite Hcase;
    replace (48 - 48) with 0 by lia;
    replace (49 - 48) with 1 by lia;
    repeat first [rewrite Znth_replace_Znth_Same by lia |
                  rewrite Znth_replace_Znth_Diff by lia];
    destruct (Z.eq_dec 48 48); destruct (Z.eq_dec 49 48); lia.
Qed.

Lemma proof_of_read_block_entail_wit_5_split_goal_6 : read_block_entail_wit_5_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_read_block_entail_wit_5 : read_block_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_read_block_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_read_block_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_read_block_entail_wit_5_split_goal_3.
  - Goal_apply proof_of_read_block_entail_wit_5_split_goal_4.
  - Goal_apply proof_of_read_block_entail_wit_5_split_goal_5.
  - Goal_apply proof_of_read_block_entail_wit_5_split_goal_6.
Qed.

Lemma proof_of_read_block_return_wit_1_split_goal_1 : read_block_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = last) by lia. subst i. assumption.
Qed.

Lemma proof_of_read_block_return_wit_1_split_goal_2 : read_block_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = last) by lia. subst i. assumption.
Qed.

Lemma proof_of_read_block_return_wit_1 : read_block_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_read_block_return_wit_1_split_goal_1.
  - Goal_apply proof_of_read_block_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_maximum_matches_safety_wit_39_split_goal_1 : maximum_matches_safety_wit_39_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_maximum_matches_safety_wit_39_split_goal_2 : maximum_matches_safety_wit_39_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_maximum_matches_safety_wit_39 : maximum_matches_safety_wit_39.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_safety_wit_39_split_goal_1.
  - Goal_apply proof_of_maximum_matches_safety_wit_39_split_goal_2.
Qed.

Lemma proof_of_maximum_matches_safety_wit_43_split_goal_1 : maximum_matches_safety_wit_43_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_maximum_matches_safety_wit_43_split_goal_2 : maximum_matches_safety_wit_43_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_maximum_matches_safety_wit_43 : maximum_matches_safety_wit_43.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_safety_wit_43_split_goal_1.
  - Goal_apply proof_of_maximum_matches_safety_wit_43_split_goal_2.
Qed.

Lemma proof_of_maximum_matches_safety_wit_49_split_goal_1 : maximum_matches_safety_wit_49_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_maximum_matches_safety_wit_49_split_goal_2 : maximum_matches_safety_wit_49_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_maximum_matches_safety_wit_49 : maximum_matches_safety_wit_49.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_safety_wit_49_split_goal_1.
  - Goal_apply proof_of_maximum_matches_safety_wit_49_split_goal_2.
Qed.

Lemma proof_of_maximum_matches_safety_wit_51_split_goal_1 : maximum_matches_safety_wit_51_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_maximum_matches_safety_wit_51_split_goal_2 : maximum_matches_safety_wit_51_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: try dump_pre_spatial.
  all: lia.
Qed.

Lemma proof_of_maximum_matches_safety_wit_51 : maximum_matches_safety_wit_51.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_safety_wit_51_split_goal_1.
  - Goal_apply proof_of_maximum_matches_safety_wit_51_split_goal_2.
Qed.

Lemma proof_of_maximum_matches_entail_wit_1 : maximum_matches_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (0 :: 0 :: (@nil Z)) (0 :: 0 :: (@nil Z)).
  split_pure_spatial.
  - unfold IntArray.full, indexed_full.
    cbn [indexed_seg]. unfold IntArray.at_, IntArray.index_addr, StoreIntAsElement.cell, StoreIntAsElement.sizeA.
    normalize. split_pure_spatial.
    + replace (0+1) with (1:Z) by reflexivity.
      cancel (CharArray.full s1 n u).
      cancel (CharArray.full s2 n v).
      cancel (CharArray.full t1 n p).
      cancel (CharArray.full t2 n q).
      cancel (((&( "count2" )) + 1 * sizeof(INT)) # Int |-> 0).
      cancel (((&( "count2" )) + 0 * sizeof(INT)) # Int |-> 0).
      cancel (((&( "count1" )) + 1 * sizeof(INT)) # Int |-> 0).
      cancel.
    + split_pures; dump_pre_spatial; reflexivity.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try reflexivity.
    all: try solve [rewrite !Zlength_cons, Zlength_nil; lia].
    all: try lia.
    all: try solve [unfold edit_boundary; auto].
    all: try solve [apply edit_initial_stock__initialization].
    all: apply edit_initial_frontier__initialization; try lia.
    all: unfold edit_binary_pair in *.
    all: intros k Hk;
      multimatch goal with
      | H : forall j : Z, _ |- _ =>
          solve [pose proof (H k ltac:(lia)); lia]
      end.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_1_split_goal_1 : maximum_matches_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  subst end1 end2.
  assert (HFu : Forall (fun z => z=48 \/ z=49) u).
  { rewrite (Forall_Znth _ 0 _). intros j Hj.
    unfold edit_binary_pair in PreH44. specialize (PreH44 j ltac:(lia)). lia. }
  assert (HFv : Forall (fun z => z=48 \/ z=49) v).
  { rewrite (Forall_Znth _ 0 _). intros j Hj.
    unfold edit_binary_pair in PreH45. specialize (PreH45 j ltac:(lia)). lia. }
  eapply (edit_frontier_refresh__refresh u v p q i i i c1 c2 e e_2 c c_2 answer).
  - intro x. apply edit_residual_refresh__refresh;
      [lia|exact HFu|exact PreH46|exact PreH19|exact PreH20|exact PreH21].
  - intro x. apply edit_residual_refresh__refresh;
      [lia|exact HFv|exact PreH47|exact PreH6|exact PreH7|exact PreH8].
  - exact PreH50.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_1_split_goal_2 : maximum_matches_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold edit_stock in *; intuition lia).
  Unshelve.
  all: unfold edit_stock in *; intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_1_split_goal_3 : maximum_matches_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(unfold edit_stock in *; intuition lia).
  Unshelve.
  all: unfold edit_stock in *; intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_1 : maximum_matches_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_1_split_goal_3.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_2_split_goal_1 : maximum_matches_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  subst end2.
  assert (HFv : Forall (fun z => z=48 \/ z=49) v).
  { rewrite (Forall_Znth _ 0 _). intros j Hj.
    unfold edit_binary_pair in PreH33. specialize (PreH33 j ltac:(lia)). lia. }
  eapply (edit_frontier_refresh__refresh u v p q i end1 i c1 c2 end1 e c1 c answer).
  - intro x. tauto.
  - intro x. apply edit_residual_refresh__refresh;
      [lia|exact HFv|exact PreH35|exact PreH6|exact PreH7|exact PreH8].
  - exact PreH38.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_2_split_goal_2 : maximum_matches_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold edit_stock in *; intuition lia).
  Unshelve.
  all: unfold edit_stock in *; intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_2_split_goal_3 : maximum_matches_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(unfold edit_stock in *; intuition lia).
  Unshelve.
  all: unfold edit_stock in *; intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_2_split_goal_4 : maximum_matches_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(unfold edit_stock in *; intuition lia).
  Unshelve.
  all: unfold edit_stock in *; intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_2_split_goal_5 : maximum_matches_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(unfold edit_stock in *; intuition lia).
  Unshelve.
  all: unfold edit_stock in *; intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_2 : maximum_matches_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_2_split_goal_5.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_3_split_goal_1 : maximum_matches_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  subst end1.
  assert (HFu : Forall (fun z => z=48 \/ z=49) u).
  { rewrite (Forall_Znth _ 0 _). intros j Hj.
    unfold edit_binary_pair in PreH32. specialize (PreH32 j ltac:(lia)). lia. }
  eapply (edit_frontier_refresh__refresh u v p q i i end2 c1 c2 e end2 c c2 answer).
  - intro x. apply edit_residual_refresh__refresh;
      [lia|exact HFu|exact PreH34|exact PreH7|exact PreH8|exact PreH9].
  - intro x. tauto.
  - exact PreH38.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_3_split_goal_2 : maximum_matches_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold edit_stock in *; intuition lia).
  Unshelve.
  all: unfold edit_stock in *; intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_3_split_goal_3 : maximum_matches_entail_wit_2_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(unfold edit_stock in *; intuition lia).
  Unshelve.
  all: unfold edit_stock in *; intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_3_split_goal_4 : maximum_matches_entail_wit_2_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(unfold edit_stock in *; intuition lia).
  Unshelve.
  all: unfold edit_stock in *; intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_3_split_goal_5 : maximum_matches_entail_wit_2_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(unfold edit_stock in *; intuition lia).
  Unshelve.
  all: unfold edit_stock in *; intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_3 : maximum_matches_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_3_split_goal_2.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_3_split_goal_3.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_3_split_goal_4.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_3_split_goal_5.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_4_split_goal_1 : maximum_matches_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: unfold edit_stock in *.
  all: intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_4_split_goal_2 : maximum_matches_entail_wit_2_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: unfold edit_stock in *.
  all: intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_4_split_goal_3 : maximum_matches_entail_wit_2_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: unfold edit_stock in *.
  all: intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_4_split_goal_4 : maximum_matches_entail_wit_2_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: unfold edit_stock in *.
  all: intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_4_split_goal_5 : maximum_matches_entail_wit_2_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: unfold edit_stock in *.
  all: intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_4_split_goal_6 : maximum_matches_entail_wit_2_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: unfold edit_stock in *.
  all: intuition lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_2_4 : maximum_matches_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_4_split_goal_1.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_4_split_goal_2.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_4_split_goal_3.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_4_split_goal_4.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_4_split_goal_5.
  - Goal_apply proof_of_maximum_matches_entail_wit_2_4_split_goal_6.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_1_split_goal_1 : maximum_matches_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_frontier_step__greedy with (k1:=0) (k2:=0); eauto; cbn [Znth]; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_1_split_goal_2 : maximum_matches_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_stock_decrement__greedy; eauto; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_1_split_goal_3 : maximum_matches_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_stock_decrement__greedy; eauto; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_1_split_goal_4 : maximum_matches_entail_wit_4_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_1_split_goal_5 : maximum_matches_entail_wit_4_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_1 : maximum_matches_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_1_split_goal_3.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_1_split_goal_4.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_1_split_goal_5.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_2_split_goal_1 : maximum_matches_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_frontier_step__greedy with (k1:=1) (k2:=1); eauto; cbn [Znth]; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_2_split_goal_2 : maximum_matches_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_stock_decrement__greedy; eauto; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_2_split_goal_3 : maximum_matches_entail_wit_4_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_stock_decrement__greedy; eauto; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_2_split_goal_4 : maximum_matches_entail_wit_4_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_2_split_goal_5 : maximum_matches_entail_wit_4_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_2 : maximum_matches_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_2_split_goal_3.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_2_split_goal_4.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_2_split_goal_5.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_3_split_goal_1 : maximum_matches_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_frontier_step__greedy with (k1:=1) (k2:=1); eauto; cbn [Znth]; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_3_split_goal_2 : maximum_matches_entail_wit_4_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_stock_decrement__greedy; eauto; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_3_split_goal_3 : maximum_matches_entail_wit_4_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_stock_decrement__greedy; eauto; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_3_split_goal_4 : maximum_matches_entail_wit_4_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_3_split_goal_5 : maximum_matches_entail_wit_4_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_3 : maximum_matches_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_3_split_goal_1.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_3_split_goal_2.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_3_split_goal_3.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_3_split_goal_4.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_3_split_goal_5.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_4_split_goal_1 : maximum_matches_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_frontier_step__greedy with (k1:=0) (k2:=1);
    eauto; cbn [Znth]; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_4_split_goal_2 : maximum_matches_entail_wit_4_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_stock_decrement__greedy; eauto; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_4_split_goal_3 : maximum_matches_entail_wit_4_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_stock_decrement__greedy; eauto; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_4_split_goal_4 : maximum_matches_entail_wit_4_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_4_split_goal_5 : maximum_matches_entail_wit_4_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_4 : maximum_matches_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_4_split_goal_1.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_4_split_goal_2.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_4_split_goal_3.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_4_split_goal_4.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_4_split_goal_5.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_5_split_goal_1 : maximum_matches_entail_wit_4_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_frontier_step__greedy with (k1:=1) (k2:=0);
    eauto; cbn [Znth]; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_5_split_goal_2 : maximum_matches_entail_wit_4_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_stock_decrement__greedy; eauto; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_5_split_goal_3 : maximum_matches_entail_wit_4_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: eapply edit_stock_decrement__greedy; eauto; lia.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_5_split_goal_4 : maximum_matches_entail_wit_4_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_5_split_goal_5 : maximum_matches_entail_wit_4_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Unshelve.
  all: rewrite Zlength_replace_Znth; assumption.
Qed.

Lemma proof_of_maximum_matches_entail_wit_4_5 : maximum_matches_entail_wit_4_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_5_split_goal_1.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_5_split_goal_2.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_5_split_goal_3.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_5_split_goal_4.
  - Goal_apply proof_of_maximum_matches_entail_wit_4_5_split_goal_5.
Qed.

Lemma proof_of_maximum_matches_return_wit_1_split_goal_1 : maximum_matches_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia.
  assert (end1 = n) by lia.
  assert (end2 = n) by lia.
  subst i end1 end2.
  eapply edit_frontier_done__maximum_exit_and_calls; eauto.
Qed.

Lemma proof_of_maximum_matches_return_wit_1 : maximum_matches_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_maximum_matches_return_wit_1_split_goal_1.
Qed.
