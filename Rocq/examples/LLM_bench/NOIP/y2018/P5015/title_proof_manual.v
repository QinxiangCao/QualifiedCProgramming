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
From SimpleC.EE.LLM_bench.NOIP.y2018.P5015 Require Import title_goal.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5015 Require Import title_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5015.title_lib.
Local Open Scope sac.

Lemma proof_of_count_title_entail_wit_1_split_goal_1 : count_title_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_count_title_entail_wit_1 : count_title_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_title_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_title_entail_wit_2_1_split_goal_1 : count_title_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlt : i < Zlength s).
  { eapply c_string_nonzero_index_lt; eauto. }
  rewrite c_string_Znth_inside in * by (unfold string_length; lia).
  rewrite TitleCount_prefix_step__character_step by lia.
  rewrite (proj2 (Z.eqb_neq _ _) PreH3).
  rewrite (proj2 (Z.eqb_neq _ _) PreH2).
  rewrite (proj2 (Z.eqb_neq _ _) PreH1).
  change (count + 1 = TitleCount (sublist 0 i s) + 1).
  lia.
Qed.

Lemma proof_of_count_title_entail_wit_2_1_split_goal_2 : count_title_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlt : i < Zlength s).
  { eapply c_string_nonzero_index_lt; eauto. }
  lia.
Qed.

Lemma proof_of_count_title_entail_wit_2_1 : count_title_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_title_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_count_title_entail_wit_2_1_split_goal_2.
Qed.

Lemma proof_of_count_title_entail_wit_2_2_split_goal_1 : count_title_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlt : i < Zlength s).
  { eapply c_string_nonzero_index_lt; eauto. }
  rewrite c_string_Znth_inside in * by (unfold string_length; lia).
  rewrite TitleCount_prefix_step__character_step by lia.
  assert (Hchar : Znth i s 0 = 10) by assumption.
  rewrite Hchar.
  change (count = TitleCount (sublist 0 i s) + 0).
  lia.
Qed.

Lemma proof_of_count_title_entail_wit_2_2_split_goal_2 : count_title_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlt : i < Zlength s).
  { eapply c_string_nonzero_index_lt; eauto. }
  lia.
Qed.

Lemma proof_of_count_title_entail_wit_2_2 : count_title_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_title_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_count_title_entail_wit_2_2_split_goal_2.
Qed.

Lemma proof_of_count_title_entail_wit_2_3_split_goal_1 : count_title_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlt : i < Zlength s).
  { eapply c_string_nonzero_index_lt; eauto. }
  rewrite c_string_Znth_inside in * by (unfold string_length; lia).
  rewrite TitleCount_prefix_step__character_step by lia.
  assert (Hchar : Znth i s 0 = 32) by assumption.
  rewrite Hchar.
  change (count = TitleCount (sublist 0 i s) + 0).
  lia.
Qed.

Lemma proof_of_count_title_entail_wit_2_3_split_goal_2 : count_title_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlt : i < Zlength s).
  { eapply c_string_nonzero_index_lt; eauto. }
  lia.
Qed.

Lemma proof_of_count_title_entail_wit_2_3 : count_title_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_title_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_count_title_entail_wit_2_3_split_goal_2.
Qed.

Lemma proof_of_count_title_entail_wit_2_4_split_goal_1 : count_title_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlt : i < Zlength s).
  { eapply c_string_nonzero_index_lt; eauto. }
  rewrite c_string_Znth_inside in * by (unfold string_length; lia).
  rewrite TitleCount_prefix_step__character_step by lia.
  assert (Hchar : Znth i s 0 = 13) by assumption.
  rewrite Hchar.
  change (count = TitleCount (sublist 0 i s) + 0).
  lia.
Qed.

Lemma proof_of_count_title_entail_wit_2_4_split_goal_2 : count_title_entail_wit_2_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlt : i < Zlength s).
  { eapply c_string_nonzero_index_lt; eauto. }
  lia.
Qed.

Lemma proof_of_count_title_entail_wit_2_4 : count_title_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_title_entail_wit_2_4_split_goal_1.
  - Goal_apply proof_of_count_title_entail_wit_2_4_split_goal_2.
Qed.

Lemma proof_of_count_title_return_wit_1_split_goal_1 : count_title_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = Zlength s).
  { apply c_string_zero_index_eq_length; unfold string_length; auto. }
  rewrite Hi in *.
  rewrite sublist_self in * by lia.
  assumption.
Qed.

Lemma proof_of_count_title_return_wit_1 : count_title_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_title_return_wit_1_split_goal_1.
Qed.
