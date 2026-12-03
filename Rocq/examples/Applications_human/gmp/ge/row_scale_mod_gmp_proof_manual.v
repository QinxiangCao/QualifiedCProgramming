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
From SimpleC.EE.Applications_human.gmp.ge Require Import row_scale_mod_gmp_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import row_scale_mod_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac.
Set Default Goal Selector "!".

Lemma proof_of_row_scale_mod_gmp_entail_wit_1_split_goal_1 : row_scale_mod_gmp_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply row_scale_prefix_init. exact PreH14.
Qed.

Lemma proof_of_row_scale_mod_gmp_entail_wit_1_split_goal_2 : row_scale_mod_gmp_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_row_scale_mod_gmp_entail_wit_1 : row_scale_mod_gmp_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_row_scale_mod_gmp_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_row_scale_mod_gmp_entail_wit_1_split_goal_2.
Qed. 

Lemma proof_of_row_scale_mod_gmp_entail_wit_2 : row_scale_mod_gmp_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  set (l_next := replace_Znth (row * cols + j) out lcur).
  assert (Hnorm_cols :
    mod_norm_spec zp
      (Znth (row * cols + j) lcur 0 * zinv) out).
  { replace (row * cols + j) with (row * (n + 1) + j) by lia.
    exact PreH1. }
  assert (Hprefix_next :
    row_scale_prefix l_next n cols M0 zp
      row zinv (j + 1)).
  { subst l_next.
    eapply row_scale_prefix_update.
    - exact PreH28.
    - lia.
    - lia.
    - exact Hnorm_cols. }
  destruct (Z_lt_dec (j + 1) cols).
  - Left.
    Exists l_next (Znth (row * (n + 1) + j) lcur 0 * zinv).
    pose proof (row_major_index_bound n cols row (j + 1)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hnext_bound.
    unfold row_major_index in Hnext_bound.
    split_pure_spatial.
    + subst l_next.
      cancel (store_Z v
        (Znth (row * (n + 1) + j) lcur 0 * zinv)).
      cancel (store_Z p zp).
      cancel (store_Z inv zinv).
      cancel (mpz_array aug (n * cols)
        (replace_Znth (row * cols + j) out lcur)).
    + split_pures; dump_pre_spatial;
        try exact Hprefix_next; try assumption; try lia.
  - Right.
    Exists l_next (Znth (row * (n + 1) + j) lcur 0 * zinv).
    split_pure_spatial.
    + subst l_next.
      cancel (store_Z v
        (Znth (row * (n + 1) + j) lcur 0 * zinv)).
      cancel (store_Z p zp).
      cancel (store_Z inv zinv).
      cancel (mpz_array aug (n * cols)
        (replace_Znth (row * cols + j) out lcur)).
    + split_pures; dump_pre_spatial;
        try exact Hprefix_next; try assumption; try lia.
Qed. 

Lemma proof_of_row_scale_mod_gmp_return_wit_1 : row_scale_mod_gmp_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_scale :
    rep_matrix lcur n (n + 1)
      (matrix_row_scale_mod zp M0 row
        zinv)).
  { replace (n + 1) with cols by lia.
    eapply row_scale_prefix_full_rep_matrix; eauto; lia. }
  assert (Hmat_scale :
    mat_mod zp n (n + 1)
      (matrix_row_scale_mod zp M0 row
        zinv)).
  { replace (n + 1) with cols by lia.
    eapply matrix_row_scale_mod_mat_mod; eauto; lia. }
  Exists lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z inv zinv).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_row_scale_mod_gmp_return_wit_2 : row_scale_mod_gmp_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_scale :
    rep_matrix lcur n (n + 1)
      (matrix_row_scale_mod zp M0 row
        zinv)).
  { replace (n + 1) with cols by lia.
    eapply row_scale_prefix_full_rep_matrix; eauto; lia. }
  assert (Hmat_scale :
    mat_mod zp n (n + 1)
      (matrix_row_scale_mod zp M0 row
        zinv)).
  { replace (n + 1) with cols by lia.
    eapply matrix_row_scale_mod_mat_mod; eauto; lia. }
  Exists lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z inv zinv).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_row_scale_mod_gmp_partial_solve_wit_4_pure_split_goal_1 : row_scale_mod_gmp_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (valid_store_ptr (&("aug")) aug).
  Intros.
  destruct H as [_ Hvalid_aug].
  unfold valid_ptr_value in Hvalid_aug.
  dump_pre_spatial.
  change (sizeof ("__mpz_struct")) with mpz_sizeof.
  rewrite mpz_sizeof_eq_12.
  lia.
Qed.

Lemma proof_of_row_scale_mod_gmp_partial_solve_wit_4_pure : row_scale_mod_gmp_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  Goal_apply
    (proof_of_row_scale_mod_gmp_partial_solve_wit_4_pure_split_goal_1
      M0 l zp zinv n p aug row inv lcur v cols j PreH1 PreH2 PreH3 PreH4
      PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14
      PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22 PreH23
      PreH24 PreH25 PreH26 PreH27 PreH28 PreH29 PreH30 PreH31 PreH32
      PreH33 PreH34 PreH35 PreH36).
Qed. 

