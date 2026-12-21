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
From SimpleC.EE.test_code_verify Require Import test_row_roundtrip_mod_gmp_c_program test_row_roundtrip_mod_gmp_goal.
From SimpleC.EE.test_code_verify Require Import test_row_roundtrip_mod_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.test_row_roundtrip_mod_gmp_lib.
Local Open Scope sac.

Lemma proof_of_test_row_roundtrip_mod_gmp_return_wit_1 : test_row_roundtrip_mod_gmp_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  clear PreH3.
  pose proof PreH33 as Hsum_mod.
  rewrite Z.rem_mod_nonneg in Hsum_mod by lia.
  assert (Hroundtrip : matrix_eq_on n (n + 1)
    restored_matrix original_matrix).
  {
    rewrite PreH7, PreH10, PreH14, PreH18, PreH21, PreH24.
    exact (six_op_identity_on__inverse_roundtrip
      modulus n original_matrix row1 row2
      scale_value inverse_scale_value factor_value inverse_factor_value
      (conj PreH45 PreH46) (conj PreH47 PreH48) PreH49
      PreH58 PreH28 Hsum_mod).
  }
  assert (Hnonzero : retval_2 <> 0).
  { intro Hzero. exact (PreH4 Hzero Hroundtrip). }
  assert (Hretval : retval_2 = 1) by lia.
  Exists inverse_scale_value inverse_factor_value swapped_matrix scaled_matrix eliminated_matrix after_inverse_elimination_matrix after_inverse_scale_matrix restored_matrix.
  split_pure_spatial.
  - cancel (store_Z p modulus).
    cancel (store_Z scale scale_value).
    cancel (store_Z factor factor_value).
    cancel (mpz_array aug (n * (n + 1)) original_entries).
  - split_pures; dump_pre_spatial; assumption.
Qed.

Lemma proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_1 : test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply addr_of_LE_var_not_zero.
Qed.

Lemma proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_2 : test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply addr_of_LE_var_not_zero.
Qed.

Lemma proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_3 : test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec (&("inverse_scale")) (&("inverse_factor"))) as [Heq | Hneq].
  - rewrite Heq.
    sep_apply_l_atomic (dup_undef_store_ptr (&("inverse_factor"))).
    Intros_p Hfalse. contradiction.
  - dump_pre_spatial. exact Hneq.
Qed.

Lemma proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure : test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_1.
  - Goal_apply proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_2.
  - Goal_apply proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_2_pure_split_goal_3.
Qed.

Lemma proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure_split_goal_1 : test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial. subst.
  unfold mat_mod in *.
  match goal with H : 0 < modulus /\ _ |- _ => destruct H as [Hp HM] end.
  split; [exact Hp |].
  intros i j Hi Hj. unfold matrix_row_swap.
  destruct (Z.eq_dec i row1); [apply HM; lia |].
  destruct (Z.eq_dec i row2); apply HM; lia.
Qed.

Lemma proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure : test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_4_pure_split_goal_1.
Qed.

Lemma proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure_split_goal_1 : test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst; assumption.
Qed.

Lemma proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure_split_goal_2 : test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst; assumption.
Qed.

Lemma proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure : test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure_split_goal_1.
  - Goal_apply proof_of_test_row_roundtrip_mod_gmp_partial_solve_wit_8_pure_split_goal_2.
Qed.
