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
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpz_abs_entail_wit_1_eq : mpz_abs_entail_wit_1_eq.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst rop.
  unfold store_Z.
  Intros ptr size cap.
  Exists ptr size cap.
  split_pure_spatial.
  - normalize.
    repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; reflexivity.
Qed.

Lemma proof_of_mpz_abs_return_wit_1_eq_split_goal_spatial :
  mpz_abs_return_wit_1_eq_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst rop retval.
  unfold store_Z.
  Exists ptr (Zabs size) cap.
  repeat rewrite Z.abs_involutive.
  split_pure_spatial.
  - normalize; repeat cancel.
  - split_pures; dump_pre_spatial.
    + exact PreH8.
    + unfold same_sign; lia.
Qed.

Lemma proof_of_mpz_abs_return_wit_1_eq : mpz_abs_return_wit_1_eq.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_return_wit_1_eq_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_return_wit_2_neq_split_goal_1 :
  mpz_abs_return_wit_2_neq_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_return_wit_2_neq_split_goal_2 :
  mpz_abs_return_wit_2_neq_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst retval.
  dump_pre_spatial.
  unfold same_sign.
  left; split;
    [pose proof (Z.abs_nonneg z); lia
    |pose proof (Z.abs_nonneg rsize); lia].
Qed.

Lemma proof_of_mpz_abs_return_wit_2_neq_split_goal_spatial :
  mpz_abs_return_wit_2_neq_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst retval.
  repeat rewrite Z.abs_involutive.
  cancel.
Qed.

Lemma proof_of_mpz_abs_return_wit_2_neq : mpz_abs_return_wit_2_neq.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_mpz_abs_return_wit_2_neq_split_goal_spatial.
  + Goal_apply proof_of_mpz_abs_return_wit_2_neq_split_goal_1.
  + Goal_apply proof_of_mpz_abs_return_wit_2_neq_split_goal_2.
Qed.

Lemma proof_of_mpz_abs_partial_solve_wit_3_eq_pure_split_goal_1 :
  mpz_abs_partial_solve_wit_3_eq_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_partial_solve_wit_3_eq_pure :
  mpz_abs_partial_solve_wit_3_eq_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_partial_solve_wit_3_eq_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_partial_solve_wit_4_neq_pure_split_goal_1 :
  mpz_abs_partial_solve_wit_4_neq_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_partial_solve_wit_4_neq_pure :
  mpz_abs_partial_solve_wit_4_neq_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_partial_solve_wit_4_neq_pure_split_goal_1.
Qed.
