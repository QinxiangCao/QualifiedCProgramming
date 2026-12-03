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
From SimpleC.EE.test_code_verify Require Import test_gauss_solution_mod_gmp_goal.
From SimpleC.EE.test_code_verify Require Import test_gauss_solution_mod_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.test_gauss_solution_mod_gmp_lib.
Local Open Scope sac.

Lemma proof_of_test_gauss_solution_mod_gmp_return_wit_4 : test_gauss_solution_mod_gmp_return_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (fun _ : Z => 0).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    + reflexivity.
    + unfold gauss_success, vector_mod, aug_solution_mod.
      repeat split; intros; lia.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_2_pure_split_goal_1 : test_gauss_solution_mod_gmp_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; rewrite Z.mul_1_r; assumption.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_2_pure : test_gauss_solution_mod_gmp_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure_split_goal_1 : test_gauss_solution_mod_gmp_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (mpz_arrays_distinct__array_ownership
    retval retval_2 (n * (n + 1)) n l entries_2 ltac:(lia) ltac:(lia)).
  Intros_p Hneq.
  dump_pre_spatial. exact Hneq.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure_split_goal_2 : test_gauss_solution_mod_gmp_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (mpz_array_Zlength retval_2 n entries_2).
  Intros_p Hlength.
  dump_pre_spatial. exact Hlength.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure : test_gauss_solution_mod_gmp_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_4_pure_split_goal_2.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_9_pure_split_goal_1 : test_gauss_solution_mod_gmp_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; rewrite Z.mul_1_r; assumption.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_9_pure : test_gauss_solution_mod_gmp_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_9_pure_split_goal_1.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_10_pure_split_goal_1 : test_gauss_solution_mod_gmp_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; rewrite Z.mul_1_r; assumption.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_10_pure : test_gauss_solution_mod_gmp_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_10_pure_split_goal_1.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_11_pure_split_goal_1 : test_gauss_solution_mod_gmp_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; rewrite Z.mul_1_r; assumption.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_11_pure : test_gauss_solution_mod_gmp_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_gauss_solution_mod_gmp_partial_solve_wit_11_pure_split_goal_1.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_which_implies_wit_1 : test_gauss_solution_mod_gmp_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists entries.
  rewrite Z.mul_1_r.
  cancel.
Qed.

Lemma proof_of_test_gauss_solution_mod_gmp_which_implies_wit_2 : test_gauss_solution_mod_gmp_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists entries.
  rewrite Z.mul_1_r.
  cancel.
Qed.

