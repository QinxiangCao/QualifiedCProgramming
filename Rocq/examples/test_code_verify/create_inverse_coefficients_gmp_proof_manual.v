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
From SimpleC.EE.test_code_verify Require Import create_inverse_coefficients_gmp_goal.
From SimpleC.EE.test_code_verify Require Import create_inverse_coefficients_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.create_inverse_coefficients_gmp_lib.
Local Open Scope sac.

Lemma proof_of_create_inverse_coefficients_gmp_return_wit_1_split_goal_1 : create_inverse_coefficients_gmp_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (zf + (zp - zf)) with zp by lia.
  apply Z.rem_same. lia.
Qed.

Lemma proof_of_create_inverse_coefficients_gmp_return_wit_1_split_goal_2 : create_inverse_coefficients_gmp_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold mod_inverse_spec in PreH4. tauto.
Qed.

Lemma proof_of_create_inverse_coefficients_gmp_return_wit_1_split_goal_3 : create_inverse_coefficients_gmp_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold mod_inverse_spec in PreH4. tauto.
Qed.

Lemma proof_of_create_inverse_coefficients_gmp_return_wit_1 : create_inverse_coefficients_gmp_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_create_inverse_coefficients_gmp_return_wit_1_split_goal_1.
  - Goal_apply proof_of_create_inverse_coefficients_gmp_return_wit_1_split_goal_2.
  - Goal_apply proof_of_create_inverse_coefficients_gmp_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_create_inverse_coefficients_gmp_return_wit_2_split_goal_1 : create_inverse_coefficients_gmp_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_create_inverse_coefficients_gmp_return_wit_2_split_goal_2 : create_inverse_coefficients_gmp_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold mod_inverse_spec in PreH4. tauto.
Qed.

Lemma proof_of_create_inverse_coefficients_gmp_return_wit_2_split_goal_3 : create_inverse_coefficients_gmp_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold mod_inverse_spec in PreH4. tauto.
Qed.

Lemma proof_of_create_inverse_coefficients_gmp_return_wit_2 : create_inverse_coefficients_gmp_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_create_inverse_coefficients_gmp_return_wit_2_split_goal_1.
  - Goal_apply proof_of_create_inverse_coefficients_gmp_return_wit_2_split_goal_2.
  - Goal_apply proof_of_create_inverse_coefficients_gmp_return_wit_2_split_goal_3.
Qed.

