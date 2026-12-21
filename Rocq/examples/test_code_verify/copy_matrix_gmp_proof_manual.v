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
From SimpleC.EE.test_code_verify Require Import copy_matrix_gmp_c_program copy_matrix_gmp_goal.
From SimpleC.EE.test_code_verify Require Import copy_matrix_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.test_code_verify.copy_matrix_gmp_lib.
Local Open Scope sac.

Lemma proof_of_copy_matrix_gmp_entail_wit_1_split_goal_spatial : copy_matrix_gmp_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst.
  rewrite sizeof_struct___mpz_struct_464, mpz_sizeof_eq_12 in *.
  rewrite unsigned_last_nbits_eq by nia.
  rewrite Z.quot_mul by lia.
  replace (sublist 0 0 l) with (@nil Z) by reflexivity.
  cancel.
  apply (indexed_seg_empty_intro (mpz_store retval) 0).
Qed.

Lemma proof_of_copy_matrix_gmp_entail_wit_1 : copy_matrix_gmp_entail_wit_1.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_copy_matrix_gmp_entail_wit_1_split_goal_spatial l r c s rows cols source retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_copy_matrix_gmp_entail_wit_2_split_goal_spatial : copy_matrix_gmp_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_copy_matrix_gmp_entail_wit_2 : copy_matrix_gmp_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply (mpz_array_Zlength s count l).
  Intros_p Hlen.
  rewrite (sublist_split 0 (i+1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  change (store_Z (destination + i * sizeof(struct "__mpz_struct")) (Znth i l 0)) with
    (mpz_store destination i (Znth i l 0)).
  sep_apply_l_atomic (array_snoc__array_initialization destination 0 i (sublist 0 i l) (Znth i l 0)).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_copy_matrix_gmp_return_wit_1_split_goal_spatial : copy_matrix_gmp_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = count) by lia. subst i.
  subst count.
  prop_apply_p (mpz_array_Zlength s (r * c) l).
  Intros_p Hlen.
  rewrite sublist_self by lia.
  sep_apply_l_atomic (raw_empty__initialization destination (r * c)).
  change (store_array_rec mpz_store destination 0 (r * c) l) with
    (mpz_array destination (r * c) l).
  cancel (mpz_array s (r * c) l).
  cancel (mpz_array destination (r * c) l). cancel.
Qed.

Lemma proof_of_copy_matrix_gmp_return_wit_1 : copy_matrix_gmp_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply (proof_of_copy_matrix_gmp_return_wit_1_split_goal_spatial
    l r c s count i destination PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8).
Qed.

Lemma proof_of_copy_matrix_gmp_return_wit_2_split_goal_spatial : copy_matrix_gmp_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst source rows cols.
  rewrite PreH1.
  prop_apply_p (mpz_array_Zlength s 0 l).
  Intros_p Hlen.
  assert (l = nil) by (apply Zlength_nil_inv; exact Hlen).
  subst l.
  cancel (mpz_array s 0 nil).
  apply (indexed_seg_empty_intro (mpz_store 0) 0).
Qed.

Lemma proof_of_copy_matrix_gmp_return_wit_2 : copy_matrix_gmp_return_wit_2.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_copy_matrix_gmp_return_wit_2_split_goal_spatial l r c s rows cols source PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_copy_matrix_gmp_return_wit_3_split_goal_spatial : copy_matrix_gmp_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst source rows cols.
  rewrite PreH1.
  prop_apply_p (mpz_array_Zlength s 0 l).
  Intros_p Hlen.
  assert (l = nil) by (apply Zlength_nil_inv; exact Hlen).
  subst l.
  cancel (mpz_array s 0 nil).
  apply (indexed_seg_empty_intro (mpz_store 0) 0).
Qed.

Lemma proof_of_copy_matrix_gmp_return_wit_3 : copy_matrix_gmp_return_wit_3.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_copy_matrix_gmp_return_wit_3_split_goal_spatial l r c s rows cols source PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_1 : copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite sizeof_struct___mpz_struct_464, mpz_sizeof_eq_12 in *.
  rewrite unsigned_last_nbits_eq by nia.
  nia.
Qed.

Lemma proof_of_copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_2 : copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite sizeof_struct___mpz_struct_464, mpz_sizeof_eq_12 in *.
  rewrite unsigned_last_nbits_eq by nia.
  subst; assumption.
Qed.

Lemma proof_of_copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_3 : copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  dump_pre_spatial.
  rewrite sizeof_struct___mpz_struct_464, mpz_sizeof_eq_12 in *.
  rewrite unsigned_last_nbits_eq by nia.
  apply Z.rem_mul; lia.
Qed.

Lemma proof_of_copy_matrix_gmp_partial_solve_wit_1_pure : copy_matrix_gmp_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_1.
  - Goal_apply proof_of_copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_2.
  - Goal_apply proof_of_copy_matrix_gmp_partial_solve_wit_1_pure_split_goal_3.
Qed.

Lemma proof_of_copy_matrix_gmp_which_implies_wit_1 : copy_matrix_gmp_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  sep_apply_l_atomic (raw_head__initialization destination i count ltac:(lia)).
  cancel (mpz_raw_range destination (i + 1) count).
  set (cell := destination + i * sizeof(struct "__mpz_struct")).
  change (mpz_raw_header destination i) with
    (&(cell # struct "__mpz_struct" ->ₛ "_mp_alloc") # Int |->_ **
     &(cell # struct "__mpz_struct" ->ₛ "_mp_size") # Int |->_ **
     &(cell # struct "__mpz_struct" ->ₛ "_mp_d") # Ptr |->_).
  cancel (&(cell # struct "__mpz_struct" ->ₛ "_mp_alloc") # Int |->_).
  cancel.
Qed.

