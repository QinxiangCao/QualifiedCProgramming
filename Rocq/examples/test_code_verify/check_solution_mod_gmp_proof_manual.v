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
From SimpleC.EE.test_code_verify Require Import check_solution_mod_gmp_c_program check_solution_mod_gmp_goal.
From SimpleC.EE.test_code_verify Require Import check_solution_mod_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.check_solution_mod_gmp_lib.
Local Open Scope sac.

Lemma proof_of_check_solution_mod_gmp_entail_wit_1_split_goal_1 : check_solution_mod_gmp_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_check_solution_mod_gmp_entail_wit_1 : check_solution_mod_gmp_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_check_solution_mod_gmp_entail_wit_1_split_goal_1 original_matrix solution original_entries solution_entries modulus n p aug x PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12).
Qed.

Lemma proof_of_check_solution_mod_gmp_entail_wit_4 : check_solution_mod_gmp_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || nia).
  Exists product_value residue_value.
  rewrite dot_prod_0.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; first [assumption | nia | auto].
Qed.

Lemma proof_of_check_solution_mod_gmp_entail_wit_5 : check_solution_mod_gmp_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || nia).
  subst cols.
  Exists (Znth (i * (n + 1) + j) original_entries 0 * Znth j solution_entries 0) residue_value.
  rewrite (substitution_dot_step__substitution_math original_entries
    solution_entries n original_matrix solution i j) by (auto || lia).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; first [assumption | nia | auto].
Qed.

Lemma proof_of_check_solution_mod_gmp_entail_wit_6_1 : check_solution_mod_gmp_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = n) by lia.
  assert (Hbad : ~ mod_norm_spec modulus
    (aug_linear_lhs original_matrix solution i n)
    (Znth (i * cols + n) original_entries 0)).
  { intros Hspec.
    unfold aug_linear_lhs in Hspec.
    rewrite Hj in PreH4.
    unfold mod_norm_spec, mod_congruent in PreH4, Hspec.
    destruct PreH4 as [_ [Hrange Hcong]].
    destruct Hspec as [_ [Hrange' Hcong']].
    rewrite Z.mod_small in Hcong by exact Hrange.
    rewrite Z.mod_small in Hcong' by exact Hrange'.
    lia. }
  Exists (dot_prod original_matrix (vector_as_col solution) i 0 j) product_value normalized_value i.
  split_pure_spatial.
  - cancel (store_Z p modulus).
    cancel (mpz_array aug (n * cols) original_entries).
    cancel (mpz_array x n solution_entries).
    cancel (store_Z &( "sum") (dot_prod original_matrix (vector_as_col solution) i 0 j)).
    cancel (store_Z &( "product") product_value).
    cancel (store_Z &( "residue") normalized_value).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_check_solution_mod_gmp_entail_wit_6_2 : check_solution_mod_gmp_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = n) by lia.
  assert (Hbad : ~ mod_norm_spec modulus
    (aug_linear_lhs original_matrix solution i n)
    (Znth (i * cols + n) original_entries 0)).
  { intros Hspec.
    unfold aug_linear_lhs in Hspec.
    rewrite Hj in PreH4.
    unfold mod_norm_spec, mod_congruent in PreH4, Hspec.
    destruct PreH4 as [_ [Hrange Hcong]].
    destruct Hspec as [_ [Hrange' Hcong']].
    rewrite Z.mod_small in Hcong by exact Hrange.
    rewrite Z.mod_small in Hcong' by exact Hrange'.
    lia. }
  Exists (dot_prod original_matrix (vector_as_col solution) i 0 j) product_value normalized_value i.
  split_pure_spatial.
  - cancel (store_Z p modulus).
    cancel (mpz_array aug (n * cols) original_entries).
    cancel (mpz_array x n solution_entries).
    cancel (store_Z &( "sum") (dot_prod original_matrix (vector_as_col solution) i 0 j)).
    cancel (store_Z &( "product") product_value).
    cancel (store_Z &( "residue") normalized_value).
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_check_solution_mod_gmp_entail_wit_6_3_split_goal_1 : check_solution_mod_gmp_entail_wit_6_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hj : j = n) by lia.
  subst cols.
  destruct (Z_lt_ge_dec row i) as [Hlt | Hge].
  - apply PreH28. lia.
  - assert (Hr : row = i) by lia.
    subst row. unfold aug_linear_lhs.
    rewrite Hj, PreH2 in PreH4. exact PreH4.
Qed.

Lemma proof_of_check_solution_mod_gmp_entail_wit_6_3 : check_solution_mod_gmp_entail_wit_6_3.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_check_solution_mod_gmp_entail_wit_6_3_split_goal_1 original_matrix solution original_entries solution_entries modulus n p aug x cols i j result normalized_value retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28).
Qed.

Lemma proof_of_check_solution_mod_gmp_return_wit_1_split_goal_1 : check_solution_mod_gmp_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst cols.
  assert (Hr : 0 <= row < n) by lia.
  pose proof (rep_matrix_nth original_entries n (n + 1)
    original_matrix row n PreH14 Hr ltac:(lia)) as Heq.
  unfold row_major_index in Heq.
  intros [_ Hsol].
  apply PreH20.
  rewrite Heq.
  unfold mod_norm_spec, mod_congruent.
  split; [exact PreH8 |].
  split.
  - apply (proj2 PreH15 row n Hr); lia.
  - symmetry. apply Hsol. exact Hr.
Qed.

Lemma proof_of_check_solution_mod_gmp_return_wit_1_split_goal_spatial : check_solution_mod_gmp_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst cols.
  cancel.
Qed.

Lemma proof_of_check_solution_mod_gmp_return_wit_1 : check_solution_mod_gmp_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_check_solution_mod_gmp_return_wit_1_split_goal_spatial original_matrix solution original_entries solution_entries modulus n p aug x cols i result row PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20).
  - Goal_apply (proof_of_check_solution_mod_gmp_return_wit_1_split_goal_1 original_matrix solution original_entries solution_entries modulus n p aug x cols i result row PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20).
Qed.

Lemma proof_of_check_solution_mod_gmp_return_wit_2_split_goal_1 : check_solution_mod_gmp_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst cols.
  unfold aug_solution_mod.
  split; [exact PreH8 |].
  intros row Hr.
  specialize (PreH18 row ltac:(lia)).
  pose proof (rep_matrix_nth original_entries n (n + 1)
    original_matrix row n PreH14 Hr ltac:(lia)) as Heq.
  unfold row_major_index in Heq.
  rewrite Heq in PreH18.
  destruct PreH18 as [_ [_ Hcongr]].
  symmetry. exact Hcongr.
Qed.

Lemma proof_of_check_solution_mod_gmp_return_wit_2_split_goal_spatial : check_solution_mod_gmp_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst cols.
  cancel.
Qed.

Lemma proof_of_check_solution_mod_gmp_return_wit_2 : check_solution_mod_gmp_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_check_solution_mod_gmp_return_wit_2_split_goal_spatial original_matrix solution original_entries solution_entries modulus n p aug x cols i result PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
  - Goal_apply (proof_of_check_solution_mod_gmp_return_wit_2_split_goal_1 original_matrix solution original_entries solution_entries modulus n p aug x cols i result PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18).
Qed.

Lemma proof_of_check_solution_mod_gmp_return_wit_3_split_goal_1 : check_solution_mod_gmp_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst cols.
  assert (Hr : 0 <= row < n) by lia.
  pose proof (rep_matrix_nth original_entries n (n + 1)
    original_matrix row n PreH15 Hr ltac:(lia)) as Heq.
  unfold row_major_index in Heq.
  intros [_ Hsol].
  apply PreH21.
  rewrite Heq.
  unfold mod_norm_spec, mod_congruent.
  split; [exact PreH9 |].
  split.
  - apply (proj2 PreH16 row n Hr); lia.
  - symmetry. apply Hsol. exact Hr.
Qed.

Lemma proof_of_check_solution_mod_gmp_return_wit_3_split_goal_spatial : check_solution_mod_gmp_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst cols.
  cancel.
Qed.

Lemma proof_of_check_solution_mod_gmp_return_wit_3 : check_solution_mod_gmp_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply (proof_of_check_solution_mod_gmp_return_wit_3_split_goal_spatial original_matrix solution original_entries solution_entries modulus n p aug x cols i result row PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21).
  - Goal_apply (proof_of_check_solution_mod_gmp_return_wit_3_split_goal_1 original_matrix solution original_entries solution_entries modulus n p aug x cols i result row PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21).
Qed.

Lemma proof_of_check_solution_mod_gmp_partial_solve_wit_7_pure_split_goal_1 : check_solution_mod_gmp_partial_solve_wit_7_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia).
  dump_pre_spatial.
  apply addr_of_LE_var_not_zero.
Qed.

Lemma proof_of_check_solution_mod_gmp_partial_solve_wit_7_pure : check_solution_mod_gmp_partial_solve_wit_7_pure.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_check_solution_mod_gmp_partial_solve_wit_7_pure_split_goal_1 original_matrix solution original_entries solution_entries modulus n p aug x product_value residue_value cols i j result PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32).
Qed.

