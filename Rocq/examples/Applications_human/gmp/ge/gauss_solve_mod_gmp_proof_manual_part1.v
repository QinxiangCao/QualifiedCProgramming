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
From SimpleC.EE.Applications_human.gmp.ge Require Import gauss_solve_mod_gmp_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import gauss_solve_mod_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac.

(* The generated split goal disappeared; keep the original lemma text for reference.
Lemma proof_of_gauss_solve_mod_gmp_entail_wit_1_split_goal_1 :
  gauss_solve_mod_gmp_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH11.
  unfold gauss_inv.
  split; [assumption | split].
  - unfold same_solution_set_mod. intros X. tauto.
  - unfold rref_prefix_mod. repeat split; try lia.
Qed.
*)

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_1 : gauss_solve_mod_gmp_entail_wit_1.
Proof.
  aggressive_pre_process.
  Exists M0.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite PreH11. assumption.
    + rewrite PreH11.
      unfold gauss_inv.
      split; [assumption | split].
      * unfold same_solution_set_mod. intros X. tauto.
      * unfold rref_prefix_mod. repeat split; try lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_2_split_goal_1 :
  gauss_solve_mod_gmp_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold pivot_search_zero_prefix.
  repeat split; try lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_2_split_goal_2 :
  gauss_solve_mod_gmp_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  try rewrite PreH16.
  nia.
Qed.

(* Split goals 3-7 are no longer generated for gauss_solve_mod_gmp_entail_wit_2.
Lemma proof_of_gauss_solve_mod_gmp_entail_wit_2_split_goal_3 :
  gauss_solve_mod_gmp_entail_wit_2_split_goal_3.
Proof. LLM_pre_process ltac:(int_auto). Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_2_split_goal_4 :
  gauss_solve_mod_gmp_entail_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  try rewrite PreH16.
  nia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_2_split_goal_5 :
  gauss_solve_mod_gmp_entail_wit_2_split_goal_5.
Proof. LLM_pre_process ltac:(int_auto). Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_2_split_goal_6 :
  gauss_solve_mod_gmp_entail_wit_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  try rewrite PreH16.
  nia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_2_split_goal_7 :
  gauss_solve_mod_gmp_entail_wit_2_split_goal_7.
Proof. LLM_pre_process ltac:(int_auto). Qed.
*)

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_2 :
  gauss_solve_mod_gmp_entail_wit_2.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_gauss_solve_mod_gmp_entail_wit_2_split_goal_1.
  + Goal_apply proof_of_gauss_solve_mod_gmp_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_3_1 : gauss_solve_mod_gmp_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  match goal with
  | Hrep : rep_matrix lcur n cols ?Mcur,
    Hprefix0 : pivot_search_zero_prefix n k pivot ?Mcur |- _ =>
      assert (Hcur_zero : Mcur pivot k = 0);
      [ replace (pivot * cols + k) with (row_major_index cols pivot k) in PreH2
          by (unfold row_major_index; lia);
        rewrite (rep_matrix_nth lcur n cols Mcur pivot k Hrep) in PreH2
          by lia;
        exact PreH2
      | assert (Hprefix_next : pivot_search_zero_prefix n k (pivot + 1) Mcur);
        [ unfold pivot_search_zero_prefix in *;
          destruct Hprefix0 as [Hz0 [Hz1 [Hz2 Hzprefix]]];
          repeat split; try lia;
          intros r Hr;
          assert (r < pivot \/ r = pivot) as [Hr_old | Hr_eq] by lia;
          [ apply Hzprefix; lia | subst r; exact Hcur_zero ]
        | idtac ] ]
  end.
  destruct (Z_lt_ge_dec (pivot + 1) n) as [Hmore | Hdone].
  - Left.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (mpz_array aug (n * cols) lcur).
      cancel (mpz_array x n lx).
    + pose proof (row_major_index_bound n cols (pivot + 1) k
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hnext_index.
      unfold row_major_index in Hnext_index.
      assert (Hnext_idx_nonneg : 0 <= (pivot + 1) * cols + k) by lia.
      assert (Hnext_idx_lt : (pivot + 1) * cols + k < n * cols) by lia.
      assert (Hnext_row_min : -2147483648 <= (pivot + 1) * cols) by lia.
      assert (Hnext_row_max : (pivot + 1) * cols <= 2147483647) by lia.
      assert (Hnext_idx_min : -2147483648 <= (pivot + 1) * cols + k) by lia.
      assert (Hnext_idx_max : (pivot + 1) * cols + k <= 2147483647) by lia.
      split_pures; dump_pre_spatial;
        try exact Hprefix_next; try exact Hnext_idx_nonneg; try exact Hnext_idx_lt;
        try exact Hnext_row_min; try exact Hnext_row_max;
        try exact Hnext_idx_min; try exact Hnext_idx_max;
        try assumption; try lia; try (intros; lia).
  - Right.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (mpz_array aug (n * cols) lcur).
      cancel (mpz_array x n lx).
    + assert (Hnext_done_eq : pivot + 1 = n) by lia.
      assert (Hnext_row_min : -2147483648 <= (pivot + 1) * cols) by lia.
      assert (Hnext_row_max : (pivot + 1) * cols <= 2147483647).
      { rewrite Hnext_done_eq. lia. }
      assert (Hnext_idx_min : -2147483648 <= (pivot + 1) * cols + k) by lia.
      assert (Hnext_idx_max : (pivot + 1) * cols + k <= 2147483647).
      { rewrite Hnext_done_eq.
        replace cols with (n + 1) by lia.
        assert (Hprod1 : n * (n + 1) <= 256 * (n + 1)).
        { apply Z.mul_le_mono_nonneg_r; lia. }
        assert (Hprod2 : 256 * (n + 1) <= 256 * 257).
        { apply Z.mul_le_mono_nonneg_l; lia. }
        assert (Hk_bound : k <= 255) by lia.
        lia. }
      split_pures; dump_pre_spatial;
        try exact Hprefix_next; try exact Hnext_row_min; try exact Hnext_row_max;
        try exact Hnext_idx_min; try exact Hnext_idx_max;
        try assumption; try lia; try (intros; lia).
Qed.

(* Already exported by gauss_solve_mod_gmp_proof_auto.v, and the generated split
   goal disappeared.
Lemma proof_of_gauss_solve_mod_gmp_entail_wit_3_2_split_goal_1 :
  gauss_solve_mod_gmp_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  split.
  - lia.
  - replace (pivot * (Zlength lx_low_level_spec + 1) + k)
      with (pivot * cols + k) by lia.
    lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_3_2 :
  gauss_solve_mod_gmp_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_gauss_solve_mod_gmp_entail_wit_3_2_split_goal_1.
Qed.
*)

(* Already exported by gauss_solve_mod_gmp_proof_auto.v, and the generated split
   goal disappeared.
Lemma proof_of_gauss_solve_mod_gmp_entail_wit_3_3_split_goal_1 :
  gauss_solve_mod_gmp_entail_wit_3_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  split.
  - lia.
  - replace (pivot * (Zlength lx_low_level_spec + 1) + k)
      with (pivot * cols + k) by lia.
    lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_3_3 :
  gauss_solve_mod_gmp_entail_wit_3_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_gauss_solve_mod_gmp_entail_wit_3_3_split_goal_1.
Qed.
*)

(* Pure split goal no longer generated for gauss_solve_mod_gmp_entail_wit_4_1.
Lemma proof_of_gauss_solve_mod_gmp_entail_wit_4_1_split_goal_1 :
  gauss_solve_mod_gmp_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  rewrite <- PreH9.
  exact PreH34.
Qed.
*)

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_4_1_split_goal_spatial :
  gauss_solve_mod_gmp_entail_wit_4_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (n * (n + 1)) with (n * cols) by lia.
  cancel (store_Z p zp).
  cancel (mpz_array aug (n * cols) lcur).
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_4_1 :
  gauss_solve_mod_gmp_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_gauss_solve_mod_gmp_entail_wit_4_1_split_goal_spatial.
Qed.

(* Pure split goal no longer generated for gauss_solve_mod_gmp_entail_wit_4_2.
Lemma proof_of_gauss_solve_mod_gmp_entail_wit_4_2_split_goal_1 :
  gauss_solve_mod_gmp_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  rewrite <- PreH9.
  exact PreH34.
Qed.
*)

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_4_2_split_goal_spatial :
  gauss_solve_mod_gmp_entail_wit_4_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (n * (n + 1)) with (n * cols) by lia.
  cancel (store_Z p zp).
  cancel (mpz_array aug (n * cols) lcur).
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_4_2 :
  gauss_solve_mod_gmp_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_gauss_solve_mod_gmp_entail_wit_4_2_split_goal_spatial.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_5_1 : gauss_solve_mod_gmp_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hmat_old : mat_mod zp n (n + 1) M1).
  { unfold gauss_inv in PreH23.
    destruct PreH23 as [Hmat_old [_ _]].
    exact Hmat_old. }
  assert (Hgauss_swap :
    gauss_inv zp n k M0
      (matrix_row_swap M1 k pivot)).
  { eapply row_swap_found_pivot_preserves_gauss; eauto; lia. }
  assert (Hrep_l2_cols :
    rep_matrix l2 n cols (matrix_row_swap M1 k pivot)).
  { replace cols with (n + 1) by lia. exact PreH1. }
  assert (Hzswap_eq :
    Znth (k * cols + k) l2 0 = matrix_row_swap M1 k pivot k k).
  { replace (k * cols + k) with (row_major_index cols k k)
      by (unfold row_major_index; lia).
    apply (rep_matrix_nth l2 n cols
      (matrix_row_swap M1 k pivot) k k Hrep_l2_cols); lia. }
  assert (Hmat_old_cols : mat_mod zp n cols M1).
  { replace cols with (n + 1) by lia. exact Hmat_old. }
  assert (Hrep_cur_cols : rep_matrix lcur n cols M1).
  { replace cols with (n + 1) by lia. exact PreH22. }
  assert (Hswap_pos :
    0 < matrix_row_swap M1 k pivot k k < zp).
  { eapply (row_swap_found_pivot_nonzero
      lcur n cols zp k pivot M1);
      try exact PreH6; try exact Hrep_cur_cols; try exact Hmat_old_cols;
      try exact PreH21; lia. }
  assert (Hzswap_pos : 0 < Znth (k * cols + k) l2 0).
  { rewrite Hzswap_eq; lia. }
  assert (Hzswap_lt : Znth (k * cols + k) l2 0 < zp).
  { rewrite Hzswap_eq; lia. }
  assert (Hmat_swap :
    mat_mod zp n cols (matrix_row_swap M1 k pivot)).
  { replace cols with (n + 1) by lia.
    unfold gauss_inv in Hgauss_swap.
    destruct Hgauss_swap as [Hmat_swap [_ _]].
    exact Hmat_swap. }
  Exists (matrix_row_swap M1 k pivot) l2.
  replace (n * cols) with (n * (n + 1)) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * (n + 1)) l2).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial; try assumption; try lia; try nia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_5_2 : gauss_solve_mod_gmp_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  destruct (PreH33 PreH3) as [Hpivot_lt Hentry_nz].
  assert (Hmat_cur : mat_mod zp n cols M1).
  { unfold gauss_inv in PreH35.
    destruct PreH35 as [Hmat_cur [_ _]].
    rewrite PreH9.
    exact Hmat_cur. }
  assert (Hzkk_eq : Znth (k * cols + k) lcur 0 = M1 k k).
  { replace (k * cols + k) with (row_major_index cols k k)
      by (unfold row_major_index; lia).
    apply (rep_matrix_nth lcur n cols M1 k k PreH34); lia. }
  assert (Hzkk_range : 0 <= Znth (k * cols + k) lcur 0 < zp).
  { rewrite Hzkk_eq.
    unfold mat_mod in Hmat_cur.
    destruct Hmat_cur as [_ Hentry].
    apply Hentry; lia. }
  assert (Hzkk_nz : Znth (k * cols + k) lcur 0 <> 0).
  { replace (k * cols + k) with (pivot * cols + k) by lia.
    exact Hentry_nz. }
  assert (Hzkk_pos : 0 < Znth (k * cols + k) lcur 0) by lia.
  Exists M1 lcur.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lcur).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial; try assumption; try lia; try nia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_5_3 : gauss_solve_mod_gmp_entail_wit_5_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  destruct (PreH33 PreH3) as [Hpivot_lt Hentry_nz].
  assert (Hmat_cur : mat_mod zp n cols M1).
  { unfold gauss_inv in PreH35.
    destruct PreH35 as [Hmat_cur [_ _]].
    rewrite PreH9.
    exact Hmat_cur. }
  assert (Hzkk_eq : Znth (k * cols + k) lcur 0 = M1 k k).
  { replace (k * cols + k) with (row_major_index cols k k)
      by (unfold row_major_index; lia).
    apply (rep_matrix_nth lcur n cols M1 k k PreH34); lia. }
  assert (Hzkk_range : 0 <= Znth (k * cols + k) lcur 0 < zp).
  { rewrite Hzkk_eq.
    unfold mat_mod in Hmat_cur.
    destruct Hmat_cur as [_ Hentry].
    apply Hentry; lia. }
  assert (Hzkk_nz : Znth (k * cols + k) lcur 0 <> 0).
  { replace (k * cols + k) with (pivot * cols + k) by lia.
    exact Hentry_nz. }
  assert (Hzkk_pos : 0 < Znth (k * cols + k) lcur 0) by lia.
  Exists M1 lcur.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lcur).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial; try assumption; try lia; try nia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_6 : gauss_solve_mod_gmp_entail_wit_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  pose proof PreH1 as Hinv_spec.
  unfold mod_inverse_spec in Hinv_spec.
  destruct Hinv_spec as [_ [_ [Hinv_range _]]].
  assert (Hrep_aug : rep_matrix l1 n (n + 1) M2).
  { replace (n + 1) with cols by lia. exact PreH32. }
  assert (Hmat_aug : mat_mod zp n (n + 1) M2).
  { replace (n + 1) with cols by lia. exact PreH33. }
  assert (Hinv_cols :
    mod_inverse_spec zp (Znth (k * cols + k) l1 0) inv).
  {
    replace (k * cols + k) with
      (k * (Zlength lx + 1) + k) by lia.
    exact PreH1.
  }
  Exists inv.
  replace (n * (n + 1)) with (n * cols) by lia.
  replace (k * (Zlength lx + 1) + k) with (k * cols + k) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z retval (Znth (k * cols + k) l1 0)).
    cancel (store_Z retval_2 inv).
    cancel (store_Z retval_3 0).
    cancel (mpz_array aug (n * cols) l1).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial;
      try assumption; try exact Hinv_cols; try exact Hrep_aug;
      try exact Hmat_aug; try exact PreH34; try lia; try nia.
Qed.


