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
From SimpleC.EE.LLM_bench.NOIP.y2024.P11362 Require Import assign_goal.
From SimpleC.EE.LLM_bench.NOIP.y2024.P11362 Require Import assign_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Export SimpleC.EE.LLM_bench.NOIP.y2024.P11362.assign_lib.
Local Open Scope sac.

Lemma proof_of_mod_power_entail_wit_1_split_goal_1 : mod_power_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ModularPowerProgress.
  rewrite Z.mul_1_l.
  reflexivity.
Qed.

Lemma proof_of_mod_power_entail_wit_1 : mod_power_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mod_power_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_1 : mod_power_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  rewrite !Z.rem_mod_nonneg by nia.
  rewrite zdiv_equiv by lia.
  apply modular_power_progress_odd_step__loop_transitions; assumption || lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_2 : mod_power_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (result * base_2) 1000000007 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_3 : mod_power_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (result * base_2) 1000000007 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_4 : mod_power_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  pose proof (Z.div_le_upper_bound exponent_2 2 exponent_2 ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_5 : mod_power_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_6 : mod_power_entail_wit_2_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (base_2 * base_2) 1000000007 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1_split_goal_7 : mod_power_entail_wit_2_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (base_2 * base_2) 1000000007 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_1 : mod_power_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_5.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_6.
  - Goal_apply proof_of_mod_power_entail_wit_2_1_split_goal_7.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_1 : mod_power_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg in PreH1 by lia.
  rewrite Z.rem_mod_nonneg by nia.
  rewrite zdiv_equiv by lia.
  pose proof (Z.mod_pos_bound exponent_2 2 ltac:(lia)).
  apply modular_power_progress_even_step__loop_transitions; assumption || lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_2 : mod_power_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  pose proof (Z.div_le_upper_bound exponent_2 2 exponent_2 ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_3 : mod_power_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zdiv_equiv by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_4 : mod_power_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (base_2 * base_2) 1000000007 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2_split_goal_5 : mod_power_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by nia.
  pose proof (Z.mod_pos_bound (base_2 * base_2) 1000000007 ltac:(lia)).
  lia.
Qed.

Lemma proof_of_mod_power_entail_wit_2_2 : mod_power_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_mod_power_entail_wit_2_2_split_goal_5.
Qed.

Lemma proof_of_mod_power_return_wit_1_split_goal_1 : mod_power_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ModularPowerProgress in PreH12.
  unfold ModularPower.
  assert (exponent_2 = 0) by lia.
  subst exponent_2.
  rewrite Z.pow_0_r, Z.mul_1_r in PreH12.
  rewrite Z.mod_small in PreH12 by lia.
  exact PreH12.
Qed.

Lemma proof_of_mod_power_return_wit_1 : mod_power_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mod_power_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_merge_constraints_entail_wit_1_split_goal_1 : merge_constraints_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MergedPrefix. rewrite !Zsublist_nil by lia.
  simpl. repeat split; auto.
Qed.

Lemma proof_of_merge_constraints_entail_wit_1 : merge_constraints_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_merge_constraints_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_1_split_goal_1 : merge_constraints_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  unfold ParallelConstraintArrays in *.
  destruct PreH17 as [LW LV]. destruct PreH18 as [LO LD].
  rewrite outside_update__merge_steps by lia.
  eapply suffix_restrict__merge_steps; try lia.
  rewrite <-PreH13. exact PreH25.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_1_split_goal_2 : merge_constraints_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  unfold ParallelConstraintArrays in *.
  destruct PreH17 as [LW LV]. destruct PreH18 as [LO LD].
  rewrite outside_update__merge_steps by lia.
  eapply suffix_restrict__merge_steps; try lia.
  rewrite <-PreH13. exact PreH24.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_1_split_goal_3 : merge_constraints_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || auto).
  unfold ParallelConstraintArrays in *. destruct PreH17 as [LW LV].
  rewrite outside_update__merge_steps by lia. assumption.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_1_split_goal_4 : merge_constraints_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || auto).
  unfold ParallelConstraintArrays in *. destruct PreH17 as [LW LV].
  rewrite outside_update__merge_steps by lia. assumption.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_1_split_goal_5 : merge_constraints_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite <-PreH13.
  eapply merged_prefix_take_left__merge_steps with (s:=size); eauto; try lia; try solve [right; lia].
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_1_split_goal_6 : merge_constraints_entail_wit_2_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || auto).
  unfold ParallelConstraintArrays in *. destruct PreH17 as [LW LV].
  rewrite !Zlength_replace_Znth. auto.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_1 : merge_constraints_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_1_split_goal_5.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_1_split_goal_6.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_2_split_goal_1 : merge_constraints_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || auto).
  unfold ParallelConstraintArrays in *.
  destruct PreH17 as [LW LV]. destruct PreH18 as [LO LD].
  rewrite outside_update__merge_steps by lia.
  eapply suffix_restrict__merge_steps; try lia.
  rewrite <-PreH13. exact PreH25.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_2_split_goal_2 : merge_constraints_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  unfold ParallelConstraintArrays in *.
  destruct PreH17 as [LW LV]. destruct PreH18 as [LO LD].
  rewrite outside_update__merge_steps by lia.
  eapply suffix_restrict__merge_steps; try lia.
  rewrite <-PreH13. exact PreH24.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_2_split_goal_3 : merge_constraints_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || auto).
  unfold ParallelConstraintArrays in *. destruct PreH17 as [LW LV].
  rewrite outside_update__merge_steps by lia. assumption.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_2_split_goal_4 : merge_constraints_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || auto).
  unfold ParallelConstraintArrays in *. destruct PreH17 as [LW LV].
  rewrite outside_update__merge_steps by lia. assumption.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_2_split_goal_5 : merge_constraints_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || auto).
  rewrite <-PreH13.
  eapply merged_prefix_take_right__merge_steps with (s:=size); eauto; try lia; try solve [right; lia].
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_2_split_goal_6 : merge_constraints_entail_wit_2_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || auto).
  unfold ParallelConstraintArrays in *. destruct PreH17 as [LW LV].
  rewrite !Zlength_replace_Znth. auto.
Qed.

Lemma proof_of_merge_constraints_entail_wit_2_2 : merge_constraints_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_2_split_goal_5.
  - Goal_apply proof_of_merge_constraints_entail_wit_2_2_split_goal_6.
Qed.

Lemma proof_of_merge_constraints_entail_wit_4 : merge_constraints_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || auto).
  Left.
  Exists (replace_Znth k (Znth i p 0) wp) (replace_Znth k (Znth i d 0) wd).
  split_pure_spatial.
  - cancel (IntArray.full positions size p).
    cancel (IntArray.full values size d).
    cancel (IntArray.full work_positions size (replace_Znth k (Znth i p 0) wp)).
    cancel (IntArray.full work_values size (replace_Znth k (Znth i d 0) wd)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold ParallelConstraintArrays in *. destruct PreH16 as [LW LV].
      rewrite !Zlength_replace_Znth. auto.
    + eapply merged_prefix_take_left__merge_steps with (s:=size); eauto; try lia; try solve [left; assumption].
    + unfold ParallelConstraintArrays in *. destruct PreH16 as [LW LV].
      rewrite outside_update__merge_steps by lia. assumption.
    + unfold ParallelConstraintArrays in *. destruct PreH16 as [LW LV].
      rewrite outside_update__merge_steps by lia. assumption.
    + unfold ParallelConstraintArrays in *. destruct PreH16 as [LW LV]. destruct PreH17 as [LO LD].
      rewrite outside_update__merge_steps by lia.
      eapply suffix_restrict__merge_steps; eauto; lia.
    + unfold ParallelConstraintArrays in *. destruct PreH16 as [LW LV]. destruct PreH17 as [LO LD].
      rewrite outside_update__merge_steps by lia.
      eapply suffix_restrict__merge_steps; eauto; lia.
Qed.

Lemma proof_of_merge_constraints_entail_wit_6_split_goal_1 : merge_constraints_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ParallelConstraintArrays in *.
  rewrite sublist_write_outside__merge_boundary by (intuition lia).
  eapply sublist_restrict_eq__merge_boundary; eauto; intuition lia.
Qed.

Lemma proof_of_merge_constraints_entail_wit_6_split_goal_2 : merge_constraints_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ParallelConstraintArrays in *.
  rewrite sublist_write_outside__merge_boundary by (intuition lia).
  eapply sublist_restrict_eq__merge_boundary; eauto; intuition lia.
Qed.

Lemma proof_of_merge_constraints_entail_wit_6_split_goal_3 : merge_constraints_entail_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ParallelConstraintArrays in *.
  rewrite sublist_write_outside__merge_boundary by (intuition lia).
  assumption.
Qed.

Lemma proof_of_merge_constraints_entail_wit_6_split_goal_4 : merge_constraints_entail_wit_6_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ParallelConstraintArrays in *.
  rewrite sublist_write_outside__merge_boundary by (intuition lia).
  assumption.
Qed.

Lemma proof_of_merge_constraints_entail_wit_6_split_goal_5 : merge_constraints_entail_wit_6_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst i. subst j.
  eapply merged_prefix_take_right__merge_boundary; eauto; lia.
Qed.

Lemma proof_of_merge_constraints_entail_wit_6_split_goal_6 : merge_constraints_entail_wit_6_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ParallelConstraintArrays in *. rewrite !Zlength_replace_Znth. tauto.
Qed.

Lemma proof_of_merge_constraints_entail_wit_6 : merge_constraints_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_merge_constraints_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_merge_constraints_entail_wit_6_split_goal_2.
  - Goal_apply proof_of_merge_constraints_entail_wit_6_split_goal_3.
  - Goal_apply proof_of_merge_constraints_entail_wit_6_split_goal_4.
  - Goal_apply proof_of_merge_constraints_entail_wit_6_split_goal_5.
  - Goal_apply proof_of_merge_constraints_entail_wit_6_split_goal_6.
Qed.

Lemma proof_of_merge_constraints_return_wit_1_split_goal_1 : merge_constraints_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace hi with k by lia. assumption.
Qed.

Lemma proof_of_merge_constraints_return_wit_1_split_goal_2 : merge_constraints_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace hi with k by lia. assumption.
Qed.

Lemma proof_of_merge_constraints_return_wit_1_split_goal_3 : merge_constraints_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace hi with k by lia.
  unfold MergedPrefix in *. tauto.
Qed.

Lemma proof_of_merge_constraints_return_wit_1_split_goal_4 : merge_constraints_return_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hkh : k = hi) by lia. assert (Hjh : j = hi) by lia.
  rewrite Hkh, Hjh, PreH7 in PreH16.
  unfold ParallelConstraintArrays in *.
  rewrite (paired_sublist_join__merge_boundary p d lo middle hi)
    by (intuition lia).
  unfold MergedPrefix in PreH16. exact (proj1 PreH16).
Qed.

Lemma proof_of_merge_constraints_return_wit_1 : merge_constraints_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_merge_constraints_return_wit_1_split_goal_1.
  - Goal_apply proof_of_merge_constraints_return_wit_1_split_goal_2.
  - Goal_apply proof_of_merge_constraints_return_wit_1_split_goal_3.
  - Goal_apply proof_of_merge_constraints_return_wit_1_split_goal_4.
Qed.

Lemma proof_of_sort_constraints_entail_wit_1_split_goal_1 : sort_constraints_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  unfold SortedBlocks. intros block Hb Hlt.
  unfold ParallelConstraintArrays in *.
  replace (block*1) with block in * by lia.
  replace ((block+1)*1) with (block+1) by lia.
  rewrite (sublist_single 0) by lia. exact I.
Qed.

Lemma proof_of_sort_constraints_entail_wit_1_split_goal_2 : sort_constraints_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(apply Permutation_refl).
Qed.

Lemma proof_of_sort_constraints_entail_wit_1 : sort_constraints_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_constraints_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_sort_constraints_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_sort_constraints_entail_wit_2 : sort_constraints_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  Exists p d wp wd 0.
  split_pure_spatial.
  - cancel (IntArray.full positions m p).
    cancel (IntArray.full values m d).
    cancel (IntArray.full work_positions m wp).
    cancel (IntArray.full work_values m wd).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold SortedBlocks. intros. nia.
    + rewrite !Zsublist_nil by lia. apply Permutation_refl.
Qed.

Lemma proof_of_sort_constraints_entail_wit_3_1 : sort_constraints_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hsorted : SortedBlocks wp_2 (2*width) m).
  { eapply sorted_blocks_extend__sort_merges with
      (old:=wp) (m:=m) (left:=left) (block:=block);
      try eassumption; try nia;
      try solve [unfold ParallelConstraintArrays in *; tauto].
    all: rewrite Z.min_l by nia; nia. }
  assert (Hpaired : Permutation
    (combine (sublist 0 m p) (sublist 0 m d))
    (combine (sublist 0 m wp_2) (sublist 0 m wd_2))).
  { eapply paired_prefix_extend__sort_merges with
      (oldp:=wp) (oldd:=wd) (m:=m) (left:=left);
      eauto; lia. }
  Right.
  Exists p d wp_2 wd_2.
  split_pure_spatial.
  - cancel (IntArray.full positions m p).
    cancel (IntArray.full values m d).
    cancel (IntArray.full work_positions m wp_2).
    cancel (IntArray.full work_values m wd_2).
  - split_pures; dump_pre_spatial; try assumption; nia.
Qed.

Lemma proof_of_sort_constraints_entail_wit_3_2 : sort_constraints_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hsorted : SortedBlocks wp_2 (2*width) m).
  { eapply sorted_blocks_extend__sort_merges with
      (old:=wp) (m:=m) (left:=left) (block:=block);
      try eassumption; try nia;
      try solve [unfold ParallelConstraintArrays in *; tauto].
    all: rewrite Z.min_l by nia; nia. }
  assert (Hpaired : Permutation
    (combine (sublist 0 m p) (sublist 0 m d))
    (combine (sublist 0 m wp_2) (sublist 0 m wd_2))).
  { eapply paired_prefix_extend__sort_merges with
      (oldp:=wp) (oldd:=wd) (m:=m) (left:=left);
      eauto; lia. }
  Right.
  Exists p d wp_2 wd_2.
  split_pure_spatial.
  - cancel (IntArray.full positions m p).
    cancel (IntArray.full values m d).
    cancel (IntArray.full work_positions m wp_2).
    cancel (IntArray.full work_values m wd_2).
  - split_pures; dump_pre_spatial; try assumption; nia.
Qed.

Lemma proof_of_sort_constraints_entail_wit_3_3 : sort_constraints_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hsorted : SortedBlocks wp_2 (2*width) ((left+width)+width)).
  { eapply sorted_blocks_extend__sort_merges with
      (old:=wp) (m:=m) (left:=left) (block:=block);
      try eassumption; try nia;
      try solve [unfold ParallelConstraintArrays in *; tauto].
    all: rewrite Z.min_r by nia; nia. }
  assert (Hpaired : Permutation
    (combine (sublist 0 ((left+width)+width) p) (sublist 0 ((left+width)+width) d))
    (combine (sublist 0 ((left+width)+width) wp_2) (sublist 0 ((left+width)+width) wd_2))).
  { eapply paired_prefix_extend__sort_merges with
      (oldp:=wp) (oldd:=wd) (m:=m) (left:=left);
      eauto; lia. }
  Left.
  Exists p d wp_2 wd_2 (block+1).
  split_pure_spatial.
  - cancel (IntArray.full positions m p).
    cancel (IntArray.full values m d).
    cancel (IntArray.full work_positions m wp_2).
    cancel (IntArray.full work_values m wd_2).
  - split_pures; dump_pre_spatial; try assumption; nia.
Qed.

Lemma proof_of_sort_constraints_entail_wit_4_1_split_goal_1 : sort_constraints_entail_wit_4_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia). all: reflexivity. Qed.

Lemma proof_of_sort_constraints_entail_wit_4_1_split_goal_2 : sort_constraints_entail_wit_4_1_split_goal_2.
Proof. LLM_pre_process ltac:(lia). all: reflexivity. Qed.

Lemma proof_of_sort_constraints_entail_wit_4_1_split_goal_3 : sort_constraints_entail_wit_4_1_split_goal_3.
Proof. LLM_pre_process ltac:(lia). assert (Hleft : left = m) by lia. rewrite Hleft in PreH15. exact PreH15. Qed.

Lemma proof_of_sort_constraints_entail_wit_4_1_split_goal_4 : sort_constraints_entail_wit_4_1_split_goal_4.
Proof. LLM_pre_process ltac:(lia). assert (Hleft : left = m) by lia. rewrite Hleft in PreH16. eapply Permutation_trans; [exact PreH13|]. eapply full_pair_permutation__sort_copy; eassumption. Qed.

Lemma proof_of_sort_constraints_entail_wit_4_1 : sort_constraints_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_constraints_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_sort_constraints_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_sort_constraints_entail_wit_4_1_split_goal_3.
  - Goal_apply proof_of_sort_constraints_entail_wit_4_1_split_goal_4.
Qed.

Lemma proof_of_sort_constraints_entail_wit_4_2_split_goal_1 : sort_constraints_entail_wit_4_2_split_goal_1.
Proof. LLM_pre_process ltac:(lia). all: reflexivity. Qed.

Lemma proof_of_sort_constraints_entail_wit_4_2_split_goal_2 : sort_constraints_entail_wit_4_2_split_goal_2.
Proof. LLM_pre_process ltac:(lia). all: reflexivity. Qed.

Lemma proof_of_sort_constraints_entail_wit_4_2_split_goal_3 : sort_constraints_entail_wit_4_2_split_goal_3.
Proof. LLM_pre_process ltac:(lia). subst left. eapply Permutation_trans; [exact PreH12|]. eapply full_pair_permutation__sort_copy; eassumption. Qed.

Lemma proof_of_sort_constraints_entail_wit_4_2 : sort_constraints_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_constraints_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_sort_constraints_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_sort_constraints_entail_wit_4_2_split_goal_3.
Qed.

Lemma proof_of_sort_constraints_entail_wit_5_split_goal_1 : sort_constraints_entail_wit_5_split_goal_1.
Proof. LLM_pre_process ltac:(lia). eapply prefix_copy_update__sort_copy with (m := m); try assumption; try lia; unfold ParallelConstraintArrays in *; tauto. Qed.

Lemma proof_of_sort_constraints_entail_wit_5_split_goal_2 : sort_constraints_entail_wit_5_split_goal_2.
Proof. LLM_pre_process ltac:(lia). eapply prefix_copy_update__sort_copy with (m := m); try assumption; try lia; unfold ParallelConstraintArrays in *; tauto. Qed.

Lemma proof_of_sort_constraints_entail_wit_5_split_goal_3 : sort_constraints_entail_wit_5_split_goal_3.
Proof. LLM_pre_process ltac:(lia). unfold ParallelConstraintArrays in *. rewrite !Zlength_replace_Znth. exact PreH10. Qed.

Lemma proof_of_sort_constraints_entail_wit_5 : sort_constraints_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_constraints_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_sort_constraints_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_sort_constraints_entail_wit_5_split_goal_3.
Qed.

Lemma proof_of_sort_constraints_entail_wit_6_split_goal_1 : sort_constraints_entail_wit_6_split_goal_1.
Proof. LLM_pre_process ltac:(lia). assert (k = m) by lia. subst k. pose proof (paired_full_prefix__sort_copy m p d wp wd PreH10 PreH11 PreH14 PreH15) as [Hp Hd]. rewrite Hp. replace (width + width) with (2 * width) by lia. exact PreH13. Qed.

Lemma proof_of_sort_constraints_entail_wit_6_split_goal_2 : sort_constraints_entail_wit_6_split_goal_2.
Proof. LLM_pre_process ltac:(lia). assert (k = m) by lia. subst k. pose proof (paired_full_prefix__sort_copy m p d wp wd PreH10 PreH11 PreH14 PreH15) as [Hp Hd]. rewrite Hp, Hd. exact PreH12. Qed.

Lemma proof_of_sort_constraints_entail_wit_6 : sort_constraints_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_constraints_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_sort_constraints_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_sort_constraints_return_wit_1_split_goal_1 : sort_constraints_return_wit_1_split_goal_1.
Proof. LLM_pre_process ltac:(lia). unfold SortedBlocks in PreH10. specialize (PreH10 0 ltac:(lia) ltac:(lia)). replace (0 * width) with 0 in PreH10 by lia. replace ((0+1)*width) with width in PreH10 by lia. rewrite full_prefix__sort_copy in PreH10 by (unfold ParallelConstraintArrays in PreH7; lia). exact PreH10. Qed.

Lemma proof_of_sort_constraints_return_wit_1 : sort_constraints_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_sort_constraints_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_sort_constraints_partial_solve_wit_1_pure_split_goal_1 : sort_constraints_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  assert (Hlen : Zlength p = m) by (unfold ParallelConstraintArrays in *; tauto).
  pose proof (sorted_block_aligned_halves__sort_blocks p m width block
    (block*(2*width)) Hlen ltac:(lia) ltac:(lia) eq_refl
    ltac:(nia) ltac:(assumption)) as [Hs1 Hs2].  rewrite Z.min_l in Hs1 by nia. exact Hs1.
Qed.

Lemma proof_of_sort_constraints_partial_solve_wit_1_pure_split_goal_2 : sort_constraints_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  rewrite Zsublist_nil by lia. exact I.
Qed.

Lemma proof_of_sort_constraints_partial_solve_wit_1_pure : sort_constraints_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_constraints_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_sort_constraints_partial_solve_wit_1_pure_split_goal_2.
Qed.

Lemma proof_of_sort_constraints_partial_solve_wit_2_pure_split_goal_1 : sort_constraints_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  assert (Hlen : Zlength p = m) by (unfold ParallelConstraintArrays in *; tauto).
  pose proof (sorted_block_aligned_halves__sort_blocks p m width block
    (block*(2*width)) Hlen ltac:(lia) ltac:(lia) eq_refl
    ltac:(nia) ltac:(assumption)) as [Hs1 Hs2].  rewrite Z.min_r in Hs1 by nia. exact Hs1.
Qed.

Lemma proof_of_sort_constraints_partial_solve_wit_2_pure_split_goal_2 : sort_constraints_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  assert (Hlen : Zlength p = m) by (unfold ParallelConstraintArrays in *; tauto).
  pose proof (sorted_block_aligned_halves__sort_blocks p m width block
    (block*(2*width)) Hlen ltac:(lia) ltac:(lia) eq_refl
    ltac:(nia) ltac:(assumption)) as [Hs1 Hs2].  rewrite (Z.min_r m (block*(2*width)+width)) in Hs2 by nia.
  rewrite Z.min_l in Hs2 by nia. exact Hs2.
Qed.

Lemma proof_of_sort_constraints_partial_solve_wit_2_pure : sort_constraints_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_constraints_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_sort_constraints_partial_solve_wit_2_pure_split_goal_2.
Qed.

Lemma proof_of_sort_constraints_partial_solve_wit_3_pure_split_goal_1 : sort_constraints_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  assert (Hlen : Zlength p = m) by (unfold ParallelConstraintArrays in *; tauto).
  pose proof (sorted_block_aligned_halves__sort_blocks p m width block
    (block*(2*width)) Hlen ltac:(lia) ltac:(lia) eq_refl
    ltac:(nia) ltac:(assumption)) as [Hs1 Hs2].  rewrite Z.min_r in Hs1 by nia. exact Hs1.
Qed.

Lemma proof_of_sort_constraints_partial_solve_wit_3_pure_split_goal_2 : sort_constraints_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  assert (Hlen : Zlength p = m) by (unfold ParallelConstraintArrays in *; tauto).
  pose proof (sorted_block_aligned_halves__sort_blocks p m width block
    (block*(2*width)) Hlen ltac:(lia) ltac:(lia) eq_refl
    ltac:(nia) ltac:(assumption)) as [Hs1 Hs2].  rewrite !Z.min_r in Hs2 by nia.
  replace (block*(2*width)+width+width) with (block*(2*width)+2*width) by ring.
  exact Hs2.
Qed.

Lemma proof_of_sort_constraints_partial_solve_wit_3_pure : sort_constraints_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_sort_constraints_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_sort_constraints_partial_solve_wit_3_pure_split_goal_2.
Qed.

Lemma proof_of_count_assignments_safety_wit_4_split_goal_1 : count_assignments_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (forall t, 0 <= t < m ->
    1 <= Znth t old_p 0 <= n /\ 1 <= Znth t old_d 0 <= v) as HB.
  { intros t Ht. pose proof (PreH14 t Ht). tauto. }
  pose proof (pair_bounds_permutation__count_indices m n v
    old_p old_d p d PreH1 PreH2 PreH4 HB 0 ltac:(lia)) as Hzero.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_safety_wit_4_split_goal_2 : count_assignments_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (forall t, 0 <= t < m ->
    1 <= Znth t old_p 0 <= n /\ 1 <= Znth t old_d 0 <= v) as HB.
  { intros t Ht. pose proof (PreH14 t Ht). tauto. }
  pose proof (pair_bounds_permutation__count_indices m n v
    old_p old_d p d PreH1 PreH2 PreH4 HB 0 ltac:(lia)) as Hzero.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_safety_wit_4 : count_assignments_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_count_assignments_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_count_assignments_safety_wit_10_split_goal_1 : count_assignments_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 i ltac:(lia)) as Hcurrent.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_safety_wit_10_split_goal_2 : count_assignments_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH15 i ltac:(lia)) as Hcurrent.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_safety_wit_10 : count_assignments_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_count_assignments_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_count_assignments_safety_wit_17_split_goal_1 : count_assignments_safety_wit_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH19 i ltac:(lia)) as Hcurrent.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_safety_wit_17_split_goal_2 : count_assignments_safety_wit_17_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 PreH15) as Hlength.
  pose proof (increasing_nth_monotone__count_indices p (i-1) i PreH18
    ltac:(lia) ltac:(lia)) as Horder.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_safety_wit_17 : count_assignments_safety_wit_17.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_safety_wit_17_split_goal_1.
  - Goal_apply proof_of_count_assignments_safety_wit_17_split_goal_2.
Qed.

Lemma proof_of_count_assignments_safety_wit_21_split_goal_1 : count_assignments_safety_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hbad : 0 <= Z.rem ((v - 1) * retval_2) 1000000007 < 1000000007).
  { apply Z.rem_bound_pos; nia. }
  assert (Hinner : 0 <= Z.rem (retval - Z.rem ((v - 1) * retval_2) 1000000007 + 1000000007) 1000000007 < 1000000007).
  { apply Z.rem_bound_pos; lia. }
  nia.
Qed.

Lemma proof_of_count_assignments_safety_wit_21_split_goal_2 : count_assignments_safety_wit_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hbad : 0 <= Z.rem ((v - 1) * retval_2) 1000000007 < 1000000007).
  { apply Z.rem_bound_pos; nia. }
  assert (Hinner : 0 <= Z.rem (retval - Z.rem ((v - 1) * retval_2) 1000000007 + 1000000007) 1000000007 < 1000000007).
  { apply Z.rem_bound_pos; lia. }
  nia.
Qed.

Lemma proof_of_count_assignments_safety_wit_21 : count_assignments_safety_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_safety_wit_21_split_goal_1.
  - Goal_apply proof_of_count_assignments_safety_wit_21_split_goal_2.
Qed.

Lemma proof_of_count_assignments_safety_wit_23_split_goal_1 : count_assignments_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hbad : 0 <= Z.rem ((v - 1) * retval_2) 1000000007 < 1000000007).
  { apply Z.rem_bound_pos; nia. }
  nia.
Qed.

Lemma proof_of_count_assignments_safety_wit_23_split_goal_2 : count_assignments_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hbad : 0 <= Z.rem ((v - 1) * retval_2) 1000000007 < 1000000007).
  { apply Z.rem_bound_pos; nia. }
  nia.
Qed.

Lemma proof_of_count_assignments_safety_wit_23 : count_assignments_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_count_assignments_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_count_assignments_safety_wit_24_split_goal_1 : count_assignments_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hbad : 0 <= Z.rem ((v - 1) * retval_2) 1000000007 < 1000000007).
  { apply Z.rem_bound_pos; nia. }
  nia.
Qed.

Lemma proof_of_count_assignments_safety_wit_24_split_goal_2 : count_assignments_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hbad : 0 <= Z.rem ((v - 1) * retval_2) 1000000007 < 1000000007).
  { apply Z.rem_bound_pos; nia. }
  nia.
Qed.

Lemma proof_of_count_assignments_safety_wit_24 : count_assignments_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_count_assignments_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_count_assignments_entail_wit_1_split_goal_1 : count_assignments_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (pair_bounds_permutation__count_gap m n v old_p old_d p d
    PreH4 PreH5 PreH7 PreH17 0 ltac:(lia)) as Hb.
  destruct PreH5 as [Hp Hd].
  assert (Hsubp : sublist 0 1 p = cons (Znth 0 p 0) (@nil Z)) by
    (exact (sublist_single 0 0 p ltac:(lia))).
  assert (Hsubd : sublist 0 1 d = cons (Znth 0 d 0) (@nil Z)) by
    (exact (sublist_single 0 0 d ltac:(lia))).
  rewrite Hsubp, Hsubd.
  rewrite lost_count_singleton__count_gap by lia.
  unfold ModularPower in PreH3.
  rewrite Z.rem_mod_nonneg in PreH3 by nia.
  rewrite Z.rem_mod_nonneg by (try apply Z.pow_nonneg; nia).
  rewrite pow_mod_base__loop_transitions in PreH3 by lia.
  exact PreH3.
Qed.

Lemma proof_of_count_assignments_entail_wit_1_split_goal_2 : count_assignments_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct PreH5 as [Hp Hd].
  assert (Hsubp : sublist 0 1 p = cons (Znth 0 p 0) (@nil Z)) by
    (exact (sublist_single 0 0 p ltac:(lia))).
  assert (Hsubd : sublist 0 1 d = cons (Znth 0 d 0) (@nil Z)) by
    (exact (sublist_single 0 0 d ltac:(lia))).
  rewrite Hsubp, Hsubd.
  unfold UnaryConsistent. simpl.
  intros c a b [Ha|[]] [Hb|[]]. congruence.
Qed.

Lemma proof_of_count_assignments_entail_wit_1_split_goal_3 : count_assignments_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (Z.rem_bound_pos (v*v) 1000000007 ltac:(nia) ltac:(lia)). lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_1_split_goal_4 : count_assignments_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (Z.rem_bound_pos (v*v) 1000000007 ltac:(nia) ltac:(lia)). lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_1_split_goal_5 : count_assignments_entail_wit_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (pair_bounds_permutation__count_gap m n v old_p old_d p d
    PreH4 PreH5 PreH7 PreH17 0 ltac:(lia)) as Hb. lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_1_split_goal_6 : count_assignments_entail_wit_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (pair_bounds_permutation__count_gap m n v old_p old_d p d
    PreH4 PreH5 PreH7 PreH17 0 ltac:(lia)) as Hb. lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_1_split_goal_7 : count_assignments_entail_wit_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (pair_bounds_permutation__count_gap m n v old_p old_d p d
    PreH4 PreH5 PreH7 PreH17 0 ltac:(lia)) as Hb. lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_1_split_goal_8 : count_assignments_entail_wit_1_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (pair_bounds_permutation__count_gap m n v old_p old_d p d
    PreH4 PreH5 PreH7 PreH17 0 ltac:(lia)) as Hb. lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_1_split_goal_9 : count_assignments_entail_wit_1_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia).
  apply (pair_bounds_permutation__count_gap m n v old_p old_d p d
    PreH4 PreH5 PreH7 PreH17). assumption.
Qed.

Lemma proof_of_count_assignments_entail_wit_1 : count_assignments_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_count_assignments_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_count_assignments_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_count_assignments_entail_wit_1_split_goal_4.
  - Goal_apply proof_of_count_assignments_entail_wit_1_split_goal_5.
  - Goal_apply proof_of_count_assignments_entail_wit_1_split_goal_6.
  - Goal_apply proof_of_count_assignments_entail_wit_1_split_goal_7.
  - Goal_apply proof_of_count_assignments_entail_wit_1_split_goal_8.
  - Goal_apply proof_of_count_assignments_entail_wit_1_split_goal_9.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_1_split_goal_1 : count_assignments_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : ParallelConstraintArrays _ p d |- _ =>
    unfold ParallelConstraintArrays in H; destruct H as [Hp Hd] end.
  assert (HM : In (Znth i p 0, Znth i d 0)
    (combine (sublist 0 i p) (sublist 0 i d))).
  { replace (Znth i p 0) with (Znth (i-1) p 0) by lia.
    replace (Znth i d 0) with (Znth (i-1) d 0) by lia.
    pose proof (pair_Znth_in__count_duplicates
      (sublist 0 i p) (sublist 0 i d) (i-1)) as Hin.
    rewrite !Zlength_sublist0 in Hin by lia.
    specialize (Hin ltac:(lia) ltac:(lia)).
    rewrite !Znth_sublist0 in Hin by lia. exact Hin. }
  rewrite !prefix_extend__count_duplicates by lia.
  rewrite lost_count_duplicate__count_duplicates.
  - assumption.
  - exact HM.
  - rewrite !Zlength_sublist0 by lia. reflexivity.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_1_split_goal_2 : count_assignments_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : ParallelConstraintArrays _ p d |- _ =>
    unfold ParallelConstraintArrays in H; destruct H as [Hp Hd] end.
  assert (HM : In (Znth i p 0, Znth i d 0)
    (combine (sublist 0 i p) (sublist 0 i d))).
  { replace (Znth i p 0) with (Znth (i-1) p 0) by lia.
    replace (Znth i d 0) with (Znth (i-1) d 0) by lia.
    pose proof (pair_Znth_in__count_duplicates
      (sublist 0 i p) (sublist 0 i d) (i-1)) as Hin.
    rewrite !Zlength_sublist0 in Hin by lia.
    specialize (Hin ltac:(lia) ltac:(lia)).
    rewrite !Znth_sublist0 in Hin by lia. exact Hin. }
  rewrite !prefix_extend__count_duplicates by lia.
  apply consistent_duplicate__count_duplicates.
  - exact HM.
  - rewrite !Zlength_sublist0 by lia. reflexivity.
  - assumption.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_1_split_goal_3 : count_assignments_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (i+1-1) with i by lia; lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_1_split_goal_4 : count_assignments_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: replace (i+1-1) with i by lia; lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_1 : count_assignments_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_count_assignments_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_count_assignments_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_count_assignments_entail_wit_2_1_split_goal_4.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_2_split_goal_1 : count_assignments_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (prefix_data__count_gap m n v p d i previous value
    PreH18 PreH21 ltac:(lia) PreH23 PreH24 PreH7 PreH22)
    as [Hstrict [Hpd [Hbounds Hpin]]].
  pose proof (PreH22 i ltac:(lia)) as Hcurrent.
  destruct PreH18 as [Hp Hd].
  pose proof (Z.rem_bound_pos ((v-1)*retval_2) 1000000007 ltac:(nia) ltac:(lia)) as Hprodrem.
  pose proof (Z.rem_bound_pos
    (retval-Z.rem ((v-1)*retval_2) 1000000007+1000000007)
    1000000007 ltac:(lia) ltac:(lia)) as Hinnerrem.
  pose proof (Z.rem_mod_nonneg ((v-1)*retval_2) 1000000007
    ltac:(nia) ltac:(lia)) as HprodEq.
  pose proof (Z.rem_mod_nonneg
    (retval-Z.rem ((v-1)*retval_2) 1000000007+1000000007)
    1000000007 ltac:(lia) ltac:(lia)) as HinnerEq.
  pose proof (Z.rem_mod_nonneg
    (answer * Z.rem (retval-Z.rem ((v-1)*retval_2) 1000000007+1000000007) 1000000007)
    1000000007 ltac:(nia) ltac:(lia)) as HouterEq.
  pose proof (Z.rem_mod_nonneg
    (LostAssignmentCount (Znth i p 0) v
      (sublist 0 (i+1) p) (sublist 0 (i+1) d)) 1000000007
    (lost_count_nonneg__count_gap _ _ _ _) ltac:(lia)) as HnewEq.
  rewrite HouterEq, HnewEq, HinnerEq, HprodEq.
  rewrite (Z.rem_mod_nonneg (v*v) 1000000007 ltac:(nia) ltac:(lia)) in PreH29.
  rewrite (Z.rem_mod_nonneg
    (LostAssignmentCount previous v (sublist 0 i p) (sublist 0 i d))
    1000000007 (lost_count_nonneg__count_gap _ _ _ _) ltac:(lia)) in PreH35.
  rewrite !prefix_extend__count_gap by lia.
  rewrite (lost_count_extend_strict__count_gap previous (Znth i p 0) v
    (sublist 0 i p) (sublist 0 i d) value (Znth i d 0)
    ltac:(lia) Hstrict ltac:(lia) ltac:(lia) ltac:(lia) Hpd Hbounds Hpin).
  unfold ModularPower in PreH3, PreH6.
  rewrite PreH29 in PreH6.
  rewrite pow_mod_base__loop_transitions in PreH6 by lia.
  rewrite PreH35, PreH6, PreH3.
  apply modular_count_step__count_gap. lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_2_split_goal_2 : count_assignments_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  destruct (prefix_data__count_gap m n v p d i previous value
    PreH18 PreH21 ltac:(lia) PreH23 PreH24 PreH7 PreH22)
    as [Hstrict [Hpd [Hbounds Hpin]]].
  destruct PreH18 as [Hp Hd].
  rewrite !prefix_extend__count_gap by lia.
  apply (UnaryConsistent_fresh__count_gap (sublist 0 i p) (sublist 0 i d)
    (Znth i p 0) (Znth i d 0) previous Hpd PreH34 Hstrict).
  intros s z Hsz. specialize (Hbounds s z Hsz). lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_2_split_goal_3 : count_assignments_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (rem_count_step_bounds__count_gap answer retval retval_2 v 1000000007 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_2_split_goal_4 : count_assignments_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia).
  pose proof (rem_count_step_bounds__count_gap answer retval retval_2 v 1000000007 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_2_split_goal_5 : count_assignments_entail_wit_2_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia).
  specialize (PreH22 i ltac:(lia)). lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_2_split_goal_6 : count_assignments_entail_wit_2_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia).
  specialize (PreH22 i ltac:(lia)). lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_2_split_goal_7 : count_assignments_entail_wit_2_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia).
  specialize (PreH22 i ltac:(lia)). lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_2_split_goal_8 : count_assignments_entail_wit_2_2_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia).
  specialize (PreH22 i ltac:(lia)). lia.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_2_split_goal_9 : count_assignments_entail_wit_2_2_split_goal_9.
Proof.
  LLM_pre_process ltac:(lia).
  replace (i+1-1) with i by lia. reflexivity.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_2_split_goal_10 : count_assignments_entail_wit_2_2_split_goal_10.
Proof.
  LLM_pre_process ltac:(lia).
  replace (i+1-1) with i by lia. reflexivity.
Qed.

Lemma proof_of_count_assignments_entail_wit_2_2 : count_assignments_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_count_assignments_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_count_assignments_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_count_assignments_entail_wit_2_2_split_goal_4.
  - Goal_apply proof_of_count_assignments_entail_wit_2_2_split_goal_5.
  - Goal_apply proof_of_count_assignments_entail_wit_2_2_split_goal_6.
  - Goal_apply proof_of_count_assignments_entail_wit_2_2_split_goal_7.
  - Goal_apply proof_of_count_assignments_entail_wit_2_2_split_goal_8.
  - Goal_apply proof_of_count_assignments_entail_wit_2_2_split_goal_9.
  - Goal_apply proof_of_count_assignments_entail_wit_2_2_split_goal_10.
Qed.

Lemma proof_of_count_assignments_return_wit_1_split_goal_1 : count_assignments_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = m) by lia. subst i.
  destruct PreH14 as [Hlp Hld].
  rewrite (sublist_self p m (eq_sym Hlp)), (sublist_self d m (eq_sym Hld)) in *.
  assert (Hp : forall a b, In (a,b) (combine p d) -> 1 <= a <= previous).
  { intros a b Hin.
    assert (HinP : In a p) by (eapply in_combine_l; exact Hin).
    pose proof HinP as Hmember.
    apply In_nth with (d:=0) in HinP. destruct HinP as [k [Hk Ek]].
    assert (E : Znth (Z.of_nat k) p 0 = a).
    { unfold Znth. rewrite Nat2Z.id. exact Ek. }
    pose proof (PreH18 (Z.of_nat k) ltac:(rewrite Zlength_correct in Hlp; lia)) as Hb.
    rewrite E in Hb. split; [tauto|].
    rewrite PreH19, <- Hlp. apply increasing_last_bound__count_finish; [exact PreH17|exact Hmember]. }
  pose proof (lost_count_nonneg__count_finish n v old_p old_d) as HcountAll.
  pose proof (lost_count_nonneg__count_finish previous v p d) as HcountPrefix.
  rewrite !Z.rem_mod_nonneg by nia.
  rewrite Z.rem_mod_nonneg in PreH25 by nia.
  rewrite Z.rem_mod_nonneg in PreH31 by nia.
  rewrite (lost_count_permutation__count_finish n v old_p old_d p d PreH16).
  rewrite (lost_count_tail__count_finish n previous v p d ltac:(lia) ltac:(lia) Hp).
  rewrite PreH31. unfold ModularPower in PreH3. rewrite PreH3, PreH25.
  rewrite (Z.mul_mod (LostAssignmentCount previous v p d)
    ((v*v)^(n-previous)) 1000000007 ltac:(lia)).
  rewrite (pow_mod_base__loop_transitions (v*v) 1000000007
    (n-previous) ltac:(lia) ltac:(lia)).
  reflexivity.
Qed.

Lemma proof_of_count_assignments_return_wit_1_split_goal_2 : count_assignments_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    pose proof (Z.rem_bound_pos (answer*retval) 1000000007 ltac:(nia) ltac:(lia)); lia.
Qed.

Lemma proof_of_count_assignments_return_wit_1_split_goal_3 : count_assignments_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    pose proof (Z.rem_bound_pos (answer*retval) 1000000007 ltac:(nia) ltac:(lia)); lia.
Qed.

Lemma proof_of_count_assignments_return_wit_1 : count_assignments_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_return_wit_1_split_goal_1.
  - Goal_apply proof_of_count_assignments_return_wit_1_split_goal_2.
  - Goal_apply proof_of_count_assignments_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_count_assignments_return_wit_2_split_goal_1 : count_assignments_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with H : ParallelConstraintArrays _ p d |- _ =>
    unfold ParallelConstraintArrays in H; destruct H as [Hp Hd] end.
  assert (Ha : In (Znth i p 0, Znth i d 0) (combine old_p old_d)).
  { eapply Permutation_in.
    - apply Permutation_sym. eassumption.
    - apply pair_Znth_in__count_duplicates; lia. }
  assert (Hb : In (Znth i p 0, Znth (i-1) d 0) (combine old_p old_d)).
  { replace (Znth i p 0) with (Znth (i-1) p 0) by lia.
    eapply Permutation_in.
    - apply Permutation_sym. eassumption.
    - apply pair_Znth_in__count_duplicates; lia. }
  rewrite (lost_count_conflict__count_duplicates n v old_p old_d
    (Znth i p 0) (Znth i d 0) (Znth (i-1) d 0) Ha Hb) by lia.
  reflexivity.
Qed.

Lemma proof_of_count_assignments_return_wit_2 : count_assignments_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_assignments_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_count_assignments_partial_solve_wit_3_pure_split_goal_1 : count_assignments_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos (v * v) 1000000007 ltac:(nia) ltac:(lia)) as Hrem.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_partial_solve_wit_3_pure_split_goal_2 : count_assignments_partial_solve_wit_3_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.rem_bound_pos (v * v) 1000000007 ltac:(nia) ltac:(lia)) as Hrem.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_partial_solve_wit_3_pure_split_goal_3 : count_assignments_partial_solve_wit_3_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (forall t, 0 <= t < m ->
    1 <= Znth t old_p 0 <= n /\ 1 <= Znth t old_d 0 <= v) as HB.
  { intros t Ht. pose proof (PreH22 t Ht). tauto. }
  pose proof (pair_bounds_permutation__count_indices m n v
    old_p old_d p d PreH9 PreH10 PreH12 HB 0 ltac:(lia)) as Hzero.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_partial_solve_wit_3_pure_split_goal_4 : count_assignments_partial_solve_wit_3_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (forall t, 0 <= t < m ->
    1 <= Znth t old_p 0 <= n /\ 1 <= Znth t old_d 0 <= v) as HB.
  { intros t Ht. pose proof (PreH22 t Ht). tauto. }
  pose proof (pair_bounds_permutation__count_indices m n v
    old_p old_d p d PreH9 PreH10 PreH12 HB 0 ltac:(lia)) as Hzero.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_partial_solve_wit_3_pure : count_assignments_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_partial_solve_wit_3_pure_split_goal_1.
  - Goal_apply proof_of_count_assignments_partial_solve_wit_3_pure_split_goal_2.
  - Goal_apply proof_of_count_assignments_partial_solve_wit_3_pure_split_goal_3.
  - Goal_apply proof_of_count_assignments_partial_solve_wit_3_pure_split_goal_4.
Qed.

Lemma proof_of_count_assignments_partial_solve_wit_8_pure_split_goal_1 : count_assignments_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 PreH30) as Hlength.
  pose proof (increasing_nth_monotone__count_indices p (i-1) i PreH33
    ltac:(lia) ltac:(lia)) as Horder.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_partial_solve_wit_8_pure_split_goal_2 : count_assignments_partial_solve_wit_8_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH34 i ltac:(lia)) as Hcurrent.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_partial_solve_wit_8_pure : count_assignments_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_partial_solve_wit_8_pure_split_goal_1.
  - Goal_apply proof_of_count_assignments_partial_solve_wit_8_pure_split_goal_2.
Qed.

Lemma proof_of_count_assignments_partial_solve_wit_9_pure_split_goal_1 : count_assignments_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (proj1 PreH35) as Hlength.
  pose proof (increasing_nth_monotone__count_indices p (i-1) i PreH38
    ltac:(lia) ltac:(lia)) as Horder.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_partial_solve_wit_9_pure_split_goal_2 : count_assignments_partial_solve_wit_9_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH39 i ltac:(lia)) as Hcurrent.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_count_assignments_partial_solve_wit_9_pure : count_assignments_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_assignments_partial_solve_wit_9_pure_split_goal_1.
  - Goal_apply proof_of_count_assignments_partial_solve_wit_9_pure_split_goal_2.
Qed.
