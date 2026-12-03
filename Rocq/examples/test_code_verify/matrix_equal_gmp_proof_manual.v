Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.test_code_verify Require Import matrix_equal_gmp_goal.
From SimpleC.EE.test_code_verify Require Import matrix_equal_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.matrix_equal_gmp_lib.
Local Open Scope sac.

Lemma proof_of_matrix_equal_gmp_entail_wit_1_split_goal_1 : matrix_equal_gmp_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_matrix_equal_gmp_entail_wit_1 : matrix_equal_gmp_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_matrix_equal_gmp_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_matrix_equal_gmp_entail_wit_2_split_goal_1 : matrix_equal_gmp_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (rep_matrix_length _ _ _ _ PreH13) as Hleft_length.
  pose proof (rep_matrix_length _ _ _ _ PreH14) as Hright_length.
  rewrite (sublist_split 0 (i + 1) i left_entries) by lia.
  rewrite (sublist_split 0 (i + 1) i right_entries) by lia.
  rewrite (sublist_single 0 i left_entries) by lia.
  rewrite (sublist_single 0 i right_entries) by lia.
  rewrite PreH12, PreH2.
  reflexivity.
Qed.

Lemma proof_of_matrix_equal_gmp_entail_wit_2 : matrix_equal_gmp_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_matrix_equal_gmp_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_matrix_equal_gmp_return_wit_1_split_goal_1 : matrix_equal_gmp_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (rep_matrix_length _ _ _ _ PreH10) as Hleft.
  pose proof (rep_matrix_length _ _ _ _ PreH11) as Hright.
  rewrite (sublist_self left_entries i ltac:(lia)),
    (sublist_self right_entries i ltac:(lia)) in PreH9.
  subst right_entries.
  eapply rep_matrix_functional_on; eauto.
Qed.

Lemma proof_of_matrix_equal_gmp_return_wit_1_split_goal_spatial : matrix_equal_gmp_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH2. cancel.
Qed.

Lemma proof_of_matrix_equal_gmp_return_wit_1 : matrix_equal_gmp_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_matrix_equal_gmp_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_matrix_equal_gmp_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_matrix_equal_gmp_return_wit_2_split_goal_1 : matrix_equal_gmp_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply (flat_mismatch_not_matrix_eq__matrix_results
    left_entries right_entries rows cols left_matrix right_matrix i);
    eauto; lia.
Qed.

Lemma proof_of_matrix_equal_gmp_return_wit_2_split_goal_spatial : matrix_equal_gmp_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH5. cancel.
Qed.

Lemma proof_of_matrix_equal_gmp_return_wit_2 : matrix_equal_gmp_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_matrix_equal_gmp_return_wit_2_split_goal_spatial.
  - Goal_apply proof_of_matrix_equal_gmp_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_matrix_equal_gmp_return_wit_3_split_goal_1 : matrix_equal_gmp_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  eapply (flat_mismatch_not_matrix_eq__matrix_results
    left_entries right_entries rows cols left_matrix right_matrix i);
    eauto; lia.
Qed.

Lemma proof_of_matrix_equal_gmp_return_wit_3_split_goal_spatial : matrix_equal_gmp_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH5. cancel.
Qed.

Lemma proof_of_matrix_equal_gmp_return_wit_3 : matrix_equal_gmp_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_matrix_equal_gmp_return_wit_3_split_goal_spatial.
  - Goal_apply proof_of_matrix_equal_gmp_return_wit_3_split_goal_1.
Qed.

