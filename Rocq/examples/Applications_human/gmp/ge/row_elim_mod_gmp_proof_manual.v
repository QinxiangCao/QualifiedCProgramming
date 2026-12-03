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
From SimpleC.EE.Applications_human.gmp.ge Require Import row_elim_mod_gmp_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import row_elim_mod_gmp_proof_auto.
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

Lemma proof_of_row_elim_mod_gmp_entail_wit_1_split_goal_1 : row_elim_mod_gmp_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply row_elim_prefix_init; assumption.
Qed.

Lemma proof_of_row_elim_mod_gmp_entail_wit_1_split_goal_2 : row_elim_mod_gmp_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_row_elim_mod_gmp_entail_wit_1_split_goal_3 : row_elim_mod_gmp_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(nia).
Qed.

Lemma proof_of_row_elim_mod_gmp_entail_wit_1 : row_elim_mod_gmp_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_row_elim_mod_gmp_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_row_elim_mod_gmp_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_row_elim_mod_gmp_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_row_elim_mod_gmp_entail_wit_2 : row_elim_mod_gmp_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  set (l_next := replace_Znth (target * cols + j) out lcur).
  assert (Hnorm_cols :
    mod_norm_spec zp
      (Znth (target * cols + j) lcur 0 -
        zfactor * Znth (pivot * cols + j) lcur 0) out).
  { replace (target * cols + j) with (target * (n + 1) + j) by lia.
    replace (pivot * cols + j) with (pivot * (n + 1) + j) by lia.
    exact PreH1. }
  assert (Hprefix_next :
    row_elim_prefix l_next n cols M0 zp
      pivot target zfactor (j + 1)).
  { subst l_next.
    eapply row_elim_prefix_update.
    - exact PreH38.
    - lia.
    - lia.
    - exact PreH19.
    - lia.
    - exact Hnorm_cols. }
  destruct (Z_lt_dec (j + 1) cols).
  - Left. Right.
    Exists l_next (zfactor * (Znth (pivot * (n + 1) + j) lcur 0)) (Znth (target * (n + 1) + j) lcur 0 -
        zfactor * (Znth (pivot * (n + 1) + j) lcur 0)).
    pose proof (row_major_index_bound n cols target (j + 1)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Htarget_next_bound.
    pose proof (row_major_index_bound n cols pivot (j + 1)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hpivot_next_bound.
    unfold row_major_index in *.
    subst l_next.
    split_pure_spatial.
    + cancel (store_Z v
        (Znth (target * (n + 1) + j) lcur 0 -
          zfactor * (Znth (pivot * (n + 1) + j) lcur 0))).
      cancel (store_Z prod_2
        (zfactor * (Znth (pivot * (n + 1) + j) lcur 0))).
      cancel (store_Z p zp).
      cancel (store_Z factor zfactor).
      cancel (mpz_array aug (n * cols)
        (replace_Znth (target * cols + j) out lcur)).
    + split_pures; try exact Hprefix_next; try lia;
        dump_pre_spatial; try assumption; try lia.
  - Left. Left. Right.
    Exists l_next (zfactor * (Znth (pivot * (n + 1) + j) lcur 0)) (Znth (target * (n + 1) + j) lcur 0 -
        zfactor * (Znth (pivot * (n + 1) + j) lcur 0)).
    assert (Hj_next_eq : j + 1 = cols) by lia.
    assert (Htarget_next_int : target * cols + (j + 1) <= INT_MAX).
    { rewrite Hj_next_eq.
      replace (target * cols + cols) with ((target + 1) * cols) by lia.
      assert ((target + 1) * cols <= n * cols).
      { apply Z.mul_le_mono_nonneg_r; lia. }
      lia. }
    assert (Hpivot_next_int : pivot * cols + (j + 1) <= INT_MAX).
    { rewrite Hj_next_eq.
      replace (pivot * cols + cols) with ((pivot + 1) * cols) by lia.
      assert ((pivot + 1) * cols <= n * cols).
      { apply Z.mul_le_mono_nonneg_r; lia. }
      lia. }
    subst l_next.
    split_pure_spatial.
    + cancel (store_Z v
        (Znth (target * (n + 1) + j) lcur 0 -
          zfactor * (Znth (pivot * (n + 1) + j) lcur 0))).
      cancel (store_Z prod_2
        (zfactor * (Znth (pivot * (n + 1) + j) lcur 0))).
      cancel (store_Z p zp).
      cancel (store_Z factor zfactor).
      cancel (mpz_array aug (n * cols)
        (replace_Znth (target * cols + j) out lcur)).
    + split_pures; try exact Hprefix_next; try lia;
        dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_row_elim_mod_gmp_return_wit_1 : row_elim_mod_gmp_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_elim :
    rep_matrix lcur n (n + 1)
      (matrix_row_elim_mod zp M0 pivot
        target zfactor)).
  { replace (n + 1) with cols by lia.
    eapply row_elim_prefix_full_rep_matrix; eauto; lia. }
  assert (Hmat_elim :
    mat_mod zp n (n + 1)
      (matrix_row_elim_mod zp M0 pivot
        target zfactor)).
  { replace (n + 1) with cols by lia.
    eapply matrix_row_elim_mod_mat_mod; eauto; lia. }
  Exists lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z factor zfactor).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_row_elim_mod_gmp_return_wit_2 : row_elim_mod_gmp_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_elim :
    rep_matrix lcur n (n + 1)
      (matrix_row_elim_mod zp M0 pivot
        target zfactor)).
  { replace (n + 1) with cols by lia.
    eapply row_elim_prefix_full_rep_matrix; eauto; lia. }
  assert (Hmat_elim :
    mat_mod zp n (n + 1)
      (matrix_row_elim_mod zp M0 pivot
        target zfactor)).
  { replace (n + 1) with cols by lia.
    eapply matrix_row_elim_mod_mat_mod; eauto; lia. }
  Exists lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z factor zfactor).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_row_elim_mod_gmp_return_wit_3 : row_elim_mod_gmp_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_elim :
    rep_matrix lcur n (n + 1)
      (matrix_row_elim_mod zp M0 pivot
        target zfactor)).
  { replace (n + 1) with cols by lia.
    eapply row_elim_prefix_full_rep_matrix; eauto; lia. }
  assert (Hmat_elim :
    mat_mod zp n (n + 1)
      (matrix_row_elim_mod zp M0 pivot
        target zfactor)).
  { replace (n + 1) with cols by lia.
    eapply matrix_row_elim_mod_mat_mod; eauto; lia. }
  Exists lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z factor zfactor).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_row_elim_mod_gmp_return_wit_4 : row_elim_mod_gmp_return_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_elim :
    rep_matrix lcur n (n + 1)
      (matrix_row_elim_mod zp M0 pivot
        target zfactor)).
  { replace (n + 1) with cols by lia.
    eapply row_elim_prefix_full_rep_matrix; eauto; lia. }
  assert (Hmat_elim :
    mat_mod zp n (n + 1)
      (matrix_row_elim_mod zp M0 pivot
        target zfactor)).
  { replace (n + 1) with cols by lia.
    eapply matrix_row_elim_mod_mat_mod; eauto; lia. }
  Exists lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z factor zfactor).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_row_elim_mod_gmp_partial_solve_wit_8_pure_split_goal_1 : row_elim_mod_gmp_partial_solve_wit_8_pure_split_goal_1.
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

Lemma proof_of_row_elim_mod_gmp_partial_solve_wit_8_pure : row_elim_mod_gmp_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_row_elim_mod_gmp_partial_solve_wit_8_pure_split_goal_1.
Qed.

