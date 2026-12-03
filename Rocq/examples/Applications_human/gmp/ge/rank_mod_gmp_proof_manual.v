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
From SimpleC.EE.Applications_human.gmp.ge Require Import rank_mod_gmp_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import rank_mod_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac.

Lemma proof_of_rank_mod_gmp_entail_wit_1 : rank_mod_gmp_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists M0 l.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
  unfold rank_inv_mod.
  split; [assumption | split].
  + constructor.
  + unfold rref_prefix_mod. repeat split; try lia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_2_split_goal_1 :
  rank_mod_gmp_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  apply search_submatrix_zero_prefix_mod_init.
  lia.
Qed.

Lemma proof_of_rank_mod_gmp_entail_wit_2_split_goal_2 :
  rank_mod_gmp_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  nia.
Qed.

Lemma proof_of_rank_mod_gmp_entail_wit_2 : rank_mod_gmp_entail_wit_2.
Proof.
  aggressive_pre_process.
  + Goal_apply proof_of_rank_mod_gmp_entail_wit_2_split_goal_1.
  + Goal_apply proof_of_rank_mod_gmp_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_rank_mod_gmp_entail_wit_3_1 : rank_mod_gmp_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst col.
  assert (Hprefix_next : search_submatrix_zero_prefix_mod n k (pivot + 1) k M1).
  { eapply search_submatrix_zero_prefix_mod_row_step; eauto; lia. }
  destruct (Z_lt_ge_dec (pivot + 1) n) as [Hlt | Hge].
  - repeat Left.
    split_pure_spatial; [cancel |].
    split_pures; dump_pre_spatial; try assumption; try lia; nia.
  - Right.
    split_pure_spatial; [cancel |].
    split_pures; dump_pre_spatial; try assumption; try lia; nia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_3_2 : rank_mod_gmp_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst col.
  assert (Hprefix_next : search_submatrix_zero_prefix_mod n k (pivot + 1) k M1).
  { eapply search_submatrix_zero_prefix_mod_row_step; eauto; lia. }
  destruct (Z_lt_ge_dec (pivot + 1) n) as [Hlt | Hge].
  - repeat Left.
    split_pure_spatial; [cancel |].
    split_pures; dump_pre_spatial; try assumption; try lia; nia.
  - Right.
    split_pure_spatial; [cancel |].
    split_pures; dump_pre_spatial; try assumption; try lia; nia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_3_3 : rank_mod_gmp_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hcur_zero : M1 pivot col = 0).
  {
    pose proof (rep_matrix_nth lcur n cols M1 pivot col PreH35
      ltac:(lia) ltac:(lia))
      as Hnth.
    rewrite <- Hnth.
    rewrite <- PreH2.
    f_equal; unfold row_major_index; lia.
  }
  assert (Hprefix_next :
    search_submatrix_zero_prefix_mod n k pivot (col + 1) M1).
  {
    eapply search_submatrix_zero_prefix_mod_col_step; eauto; lia.
  }
  destruct (Z_lt_ge_dec (col + 1) n) as [Hlt | Hge].
  - repeat Left.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (mpz_array aug (n * cols) lcur).
    + split_pures; try assumption; try exact Hprefix_next; try lia;
        dump_pre_spatial; try assumption; try lia; nia.
  - Right.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (mpz_array aug (n * cols) lcur).
    + split_pures; try assumption; try exact Hprefix_next; try lia;
        dump_pre_spatial; try assumption; try lia; nia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_3_4 : rank_mod_gmp_entail_wit_3_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  destruct PreH38 as [[Hk_pivot Hpivot_bound] [[Hk_col Hcol_bound] [Hrows Hcur]]].
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; try reflexivity; try assumption; try lia;
      dump_pre_spatial; try assumption; lia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_3_5 : rank_mod_gmp_entail_wit_3_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  destruct PreH38 as [[Hk_pivot Hpivot_bound] [[Hk_col Hcol_bound] [Hrows Hcur]]].
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; try reflexivity; try assumption; try lia;
      dump_pre_spatial; try assumption; lia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_4 : rank_mod_gmp_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_aug : rep_matrix lcur n (n + 1) M1).
  { replace (n + 1) with cols by lia; exact PreH32. }
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia; try nia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_6_1 : rank_mod_gmp_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_swap_cols :
    rep_matrix l2 n cols (matrix_row_swap M1 k pivot)).
  { replace cols with (n + 1) by lia. exact PreH1. }
  assert (Hrep_cur_cols : rep_matrix lcur n cols M1).
  { replace cols with (n + 1) by lia. exact PreH24. }
  assert (Hinv_swap :
    rank_inv_mod zp n k M0
      (matrix_row_swap M1 k pivot)).
  { eapply row_swap_preserves_rank_inv_mod; eauto; lia. }
  assert (Hmat_swap :
    mat_mod zp n (n + 1) (matrix_row_swap M1 k pivot)).
  { unfold rank_inv_mod in Hinv_swap. tauto. }
  assert (Hzswap_eq :
    Znth (k * cols + col) l2 0 = matrix_row_swap M1 k pivot k col).
  { replace (k * cols + col) with (row_major_index cols k col)
      by (unfold row_major_index; lia).
    apply (rep_matrix_nth l2 n cols
      (matrix_row_swap M1 k pivot) k col Hrep_swap_cols); lia. }
  assert (Hcur_eq :
    Znth (pivot * cols + col) lcur 0 = M1 pivot col).
  { replace (pivot * cols + col)
      with (row_major_index cols pivot col)
      by (unfold row_major_index; lia).
    apply (rep_matrix_nth lcur n cols M1 pivot col Hrep_cur_cols);
      lia. }
  assert (Hzswap_nz : Znth (k * cols + col) l2 0 <> 0).
  { rewrite Hzswap_eq.
    unfold matrix_row_swap.
    destruct (Z.eq_dec k k); [| lia].
    rewrite <- Hcur_eq.
    exact PreH21. }
  Exists (matrix_row_swap M1 k pivot) l2.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try exact Hmat_colswap;
    try exact Hinv_colswap; try exact Hzdiag_nz; try assumption; lia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_6_2 : rank_mod_gmp_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hmat_cur : mat_mod zp n (n + 1) M1).
  { unfold rank_inv_mod in PreH24. tauto. }
  assert (Hzkc_nz : Znth (k * cols + col) lcur 0 <> 0).
  { replace (k * cols + col) with (pivot * cols + col) by lia.
    exact PreH20. }
  Exists M1 lcur.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try exact Hmat_cur; try exact Hzkc_nz;
      try assumption; try lia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_7 : rank_mod_gmp_entail_wit_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists Mswap lswap.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia; try nia.
Qed.

Lemma proof_of_rank_mod_gmp_entail_wit_8_1 : rank_mod_gmp_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_swap_src_cols : rep_matrix lswap n cols Mswap).
  { replace cols with (n + 1) by lia. exact PreH22. }
  assert (Hk_col : k <= col).
  { destruct (Z_le_gt_dec k col) as [Hle | Hlt]; [exact Hle | exfalso].
    assert (Hzkc_eq : Znth (k * cols + col) lswap 0 = Mswap k col).
    { replace (k * cols + col) with (row_major_index cols k col)
        by (unfold row_major_index; lia).
      apply (rep_matrix_nth lswap n cols Mswap k col Hrep_swap_src_cols);
        lia. }
    match goal with
    | Hrank : rank_inv_mod zp n k M0 Mswap |- _ =>
        unfold rank_inv_mod in Hrank;
        destruct Hrank as [_ [_ Hrref]]
    end.
    unfold rref_prefix_mod in Hrref.
    destruct Hrref as [_ [_ Hrref_entry]].
    specialize (Hrref_entry k col ltac:(lia) ltac:(lia)).
    rewrite <- Hzkc_eq in Hrref_entry.
    destruct (Z.eq_dec k col); lia. }
  assert (Hrep_colswap_cols :
    rep_matrix l2 n cols (matrix_col_swap Mswap k col)).
  { replace cols with (n + 1) by lia. exact PreH1. }
  assert (Hinv_colswap :
    rank_inv_mod zp n k M0
      (matrix_col_swap Mswap k col)).
  { eapply col_swap_preserves_rank_inv_mod; eauto; lia. }
  assert (Hmat_colswap :
    mat_mod zp n cols (matrix_col_swap Mswap k col)).
  { replace cols with (n + 1) by lia. exact PreH2. }
  assert (Hzdiag_eq :
    Znth (k * cols + k) l2 0 = matrix_col_swap Mswap k col k k).
  { replace (k * cols + k) with (row_major_index cols k k)
      by (unfold row_major_index; lia).
    apply (rep_matrix_nth l2 n cols
      (matrix_col_swap Mswap k col) k k Hrep_colswap_cols); lia. }
  assert (Hzold_eq :
    Znth (k * cols + col) lswap 0 = Mswap k col).
  { replace (k * cols + col) with (row_major_index cols k col)
      by (unfold row_major_index; lia).
    apply (rep_matrix_nth lswap n cols Mswap k col Hrep_swap_src_cols);
      lia. }
  assert (Hzdiag_nz : Znth (k * cols + k) l2 0 <> 0).
  { rewrite Hzdiag_eq.
    unfold matrix_col_swap.
    destruct (Z.eq_dec k k); [| lia].
    rewrite <- Hzold_eq.
    exact PreH25. }
  pose proof (row_major_index_bound n cols k k
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hkk_index.
  unfold row_major_index in Hkk_index.
  assert (Hkcols_nonneg : 0 <= k * cols).
  { apply Z.mul_nonneg_nonneg; lia. }
  assert (Hkk_nonneg : 0 <= k * cols + k) by lia.
  assert (Hkk_lt : k * cols + k < n * cols) by lia.
  assert (Hkcols_min : INT_MIN <= k * cols) by lia.
  assert (Hkcols_int : k * cols <= INT_MAX) by lia.
  assert (Hkk_min : INT_MIN <= k * cols + k) by lia.
  assert (Hkk_int : k * cols + k <= INT_MAX) by lia.
  Exists (matrix_col_swap Mswap k col) l2.
  replace (n * cols) with (n * (n + 1)) by lia.
  split_pure_spatial; [cancel |].
  repeat split_pures; dump_pre_spatial;
    try assumption; try reflexivity; try lia; try nia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_8_2 : rank_mod_gmp_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst col.
  assert (Hmat_swap_cols : mat_mod zp n cols Mswap).
  { replace cols with (n + 1) by lia. exact PreH21. }
  pose proof (row_major_index_bound n cols k k
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hkk_index.
  unfold row_major_index in Hkk_index.
  assert (Hkcols_nonneg : 0 <= k * cols).
  { apply Z.mul_nonneg_nonneg; lia. }
  assert (Hkk_nonneg : 0 <= k * cols + k) by lia.
  assert (Hkk_lt : k * cols + k < n * cols) by lia.
  assert (Hkcols_min : INT_MIN <= k * cols) by lia.
  assert (Hkcols_int : k * cols <= INT_MAX) by lia.
  assert (Hkk_min : INT_MIN <= k * cols + k) by lia.
  assert (Hkk_int : k * cols + k <= INT_MAX) by lia.
  Exists Mswap lswap.
  replace (n * cols) with (n * (n + 1)) by lia.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia; try nia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_9 : rank_mod_gmp_entail_wit_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  pose proof PreH1 as Hinv_spec.
  unfold mod_inverse_spec in Hinv_spec.
  destruct Hinv_spec as [_ [_ [Hinv_range _]]].
  assert (Hrep_aug : rep_matrix l1 n (n + 1) M1).
  { exact PreH27. }
  assert (Hmat_aug : mat_mod zp n (n + 1) M1).
  { replace (n + 1) with cols by lia. exact PreH28. }
  assert (Hinv_cols :
    mod_inverse_spec zp (Znth (k * cols + k) l1 0) inv).
  { replace (k * cols + k) with (k * (n + 1) + k) by lia.
    exact PreH1. }
  Exists inv.
  replace (n * (n + 1)) with (n * cols) by lia.
  replace (k * (n + 1) + k) with (k * cols + k) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z retval (Znth (k * cols + k) l1 0)).
    cancel (store_Z retval_2 inv).
    cancel (store_Z retval_3 0).
    cancel (mpz_array aug (n * cols) l1).
  - split_pures; dump_pre_spatial;
      try exact Hinv_cols; try assumption; try lia; try nia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_10 : rank_mod_gmp_entail_wit_10.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (HM1kk_pv : M1 k k = Znth (k * cols + k) l1 0).
  { symmetry.
    replace (k * cols + k) with (row_major_index cols k k)
      by (unfold row_major_index; lia).
    apply (rep_matrix_nth l1 n cols M1 k k).
    - replace cols with (n + 1) by lia. exact PreH25.
    - lia.
    - lia. }
  assert (Hp_strict : 1 < zp) by lia.
  assert (Hrank_scaled :
    rank_inv_mod zp n k M0
      (matrix_row_scale_mod zp M1 k zinv)).
  { eapply row_scale_preserves_rank_inv_mod;
      [exact Hp_strict | lia | exact PreH27 | exact HM1kk_pv | exact PreH22]. }
  assert (Hprefix_scaled :
    pivot_column_prefix_ready zp n k 0
      (matrix_row_scale_mod zp M1 k zinv)).
  { eapply row_scale_builds_empty_pivot_prefix;
      [exact Hp_strict | lia | exact HM1kk_pv | exact PreH22]. }
  Exists zinv (matrix_row_scale_mod zp M1 k zinv) l2.
  replace (n * cols) with (n * (n + 1)) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor 0).
    cancel (mpz_array aug (n * (n + 1)) l2).
  - split_pures; dump_pre_spatial; try assumption; try lia; try nia.
    replace cols with (n + 1) by lia. exact PreH1.
    replace cols with (n + 1) by lia. exact PreH2.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_11 : rank_mod_gmp_entail_wit_11.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_cur_cols : rep_matrix l2 n cols M2) by exact PreH22.
  assert (Hmat_cur_cols : mat_mod zp n cols M2) by exact PreH23.
  assert (Hprefix_zero : pivot_column_prefix_ready zp n k 0 M2)
    by exact PreH25.
  Exists M2 l2 0.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor 0).
    cancel (mpz_array aug (n * cols) l2).
  - split_pures; dump_pre_spatial;
      try exact Hrep_cur_cols; try exact Hmat_cur_cols; try exact Hprefix_zero;
      try assumption; try lia; try nia.
Qed.

Lemma proof_of_rank_mod_gmp_entail_wit_12 : rank_mod_gmp_entail_wit_12.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hentry_range :
    0 <= Znth (i * cols + k) lcur2 0 < zp).
  { assert (Hentry_eq : Znth (i * cols + k) lcur2 0 = Mcur i k).
    { replace (i * cols + k) with (row_major_index cols i k)
        by (unfold row_major_index; lia).
      apply (rep_matrix_nth lcur2 n cols Mcur i k PreH30); lia. }
    rewrite Hentry_eq.
    unfold mat_mod in PreH31.
    destruct PreH31 as [_ Hentry].
    apply Hentry; lia. }
  assert (Hrep_aug : rep_matrix lcur2 n (n + 1) Mcur).
  { replace (n + 1) with cols by lia. exact PreH30. }
  assert (Hmat_aug : mat_mod zp n (n + 1) Mcur).
  { replace (n + 1) with cols by lia. exact PreH31. }
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor (Znth (i * cols + k) lcur2 0)).
    cancel (mpz_array aug (n * cols) lcur2).
  - split_pures; dump_pre_spatial;
      try exact Hentry_range; try exact Hrep_aug; try exact Hmat_aug;
      try assumption; try lia.
Qed.

Lemma proof_of_rank_mod_gmp_entail_wit_13_1 : rank_mod_gmp_entail_wit_13_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hfactor_entry : Mcur i k = Znth (i * cols + k) lcur2 0).
  { symmetry.
    replace (i * cols + k)
      with (row_major_index (n + 1) i k)
      by (unfold row_major_index; lia).
    apply (rep_matrix_nth lcur2 n (n + 1) Mcur i k PreH30); lia. }
  assert (Hrank_next :
    rank_inv_mod zp n k M0
      (matrix_row_elim_mod zp Mcur k i (Znth (i * cols + k) lcur2 0))).
  { eapply row_elim_preserves_rank_inv_mod; eauto; lia. }
  assert (Hrep_next_cols :
    rep_matrix l2 n cols
      (matrix_row_elim_mod zp Mcur k i (Znth (i * cols + k) lcur2 0))).
  { replace cols with (n + 1) by lia.
    replace (i * cols + k) with (i * (n + 1) + k) by lia.
    exact PreH1. }
  assert (Hmat_next_cols :
    mat_mod zp n cols
      (matrix_row_elim_mod zp Mcur k i (Znth (i * cols + k) lcur2 0))).
  { replace cols with (n + 1) by lia.
    replace (i * cols + k) with (i * (n + 1) + k) by lia.
    exact PreH2. }
  assert (Hprefix_next :
    pivot_column_prefix_ready zp n k (i + 1)
      (matrix_row_elim_mod zp Mcur k i (Znth (i * cols + k) lcur2 0))).
  { eapply row_elim_extends_pivot_prefix; eauto; lia. }
  destruct (Z_lt_ge_dec (i + 1) n) as [Hnext_lt | Hnext_done].
  - Right.
    Exists (matrix_row_elim_mod zp Mcur k i (Znth (i * cols + k) lcur2 0)) l2 (Znth (i * cols + k) lcur2 0).
    replace (n * cols) with (n * (n + 1)) by lia.
    replace (i * (n + 1) + k) with (i * cols + k) by lia.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor (Znth (i * cols + k) lcur2 0)).
      cancel (mpz_array aug (n * (n + 1)) l2).
    + split_pures; dump_pre_spatial; try assumption; try exact Hrep_next_cols;
        try exact Hmat_next_cols; try exact Hrank_next; try exact Hprefix_next; try lia.
      all: try (
        replace cols with (n + 1) by lia;
        assert (Hi_bound : i + 1 <= n - 1) by lia;
        assert (Hk_bound : k <= n - 1) by lia;
        assert (Hmul_bound :
          (i + 1) * (n + 1) <= (n - 1) * (n + 1))
          by (apply Z.mul_le_mono_nonneg_r; lia);
        assert (Hsum_bound :
          (i + 1) * (n + 1) + k <=
          (n - 1) * (n + 1) + (n - 1)) by lia;
        assert (Hstrict_bound :
          (n - 1) * (n + 1) + (n - 1) <
          n * (n + 1))
          by (ring_simplify; lia);
        lia).
      all: try (
        assert (Hmul_le : (i + 1) * cols <= n * cols)
          by (apply Z.mul_le_mono_nonneg_r; lia);
        lia).
  - Left.
    Exists (matrix_row_elim_mod zp Mcur k i (Znth (i * cols + k) lcur2 0)) l2 (Znth (i * cols + k) lcur2 0).
    replace (n * cols) with (n * (n + 1)) by lia.
    replace (i * (n + 1) + k) with (i * cols + k) by lia.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor (Znth (i * cols + k) lcur2 0)).
      cancel (mpz_array aug (n * (n + 1)) l2).
    + split_pures; dump_pre_spatial; try assumption; try exact Hrep_next_cols;
        try exact Hmat_next_cols; try exact Hrank_next; try exact Hprefix_next; try lia.
      all: try (replace (i + 1) with n by lia; lia).
      all: try (
        replace (i + 1) with n by lia;
        replace cols with (n + 1) by lia;
        assert (Hprod1 : n * (n + 1) <= 256 * (n + 1))
          by (apply Z.mul_le_mono_nonneg_r; lia);
        assert (Hprod2 : 256 * (n + 1) <= 256 * 257)
          by (apply Z.mul_le_mono_nonneg_l; lia);
        assert (Hk_bound : k <= 255) by lia;
        lia).
Qed.

Lemma proof_of_rank_mod_gmp_entail_wit_13_2 : rank_mod_gmp_entail_wit_13_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hcur_ik_zero : Mcur i k = 0).
  { assert (Hzero_cols : Znth (i * cols + k) lcur2 0 = 0).
    { replace (i * cols + k) with (i * (n + 1) + k) by lia.
      exact PreH2. }
    assert (Hentry : Mcur i k = Znth (i * cols + k) lcur2 0).
    { symmetry.
      replace (i * cols + k)
        with (row_major_index (n + 1) i k)
        by (unfold row_major_index; lia).
      apply (rep_matrix_nth lcur2 n (n + 1) Mcur i k PreH28); lia. }
    rewrite Hentry.
    exact Hzero_cols. }
  assert (Hprefix_next : pivot_column_prefix_ready zp n k (i + 1) Mcur).
  { unfold pivot_column_prefix_ready in *.
    destruct PreH31 as [Hp [Hk_range [Hi_range [Hpivot Hprefix0]]]].
    repeat split; try lia.
    intros r Hr Hr_ne.
    assert (r < i \/ r = i) as [Hr_old | Hr_new] by lia;
    [apply Hprefix0; lia | subst r; exact Hcur_ik_zero]. }
  destruct (Z_lt_ge_dec (i + 1) n) as [Hnext_lt | Hnext_done].
  - Right.
    pose proof (row_major_index_bound n cols (i + 1) k
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hnext_index_bound.
    unfold row_major_index in Hnext_index_bound.
    assert (Hnext_row_nonneg : 0 <= (i + 1) * cols).
    { apply Z.mul_nonneg_nonneg; lia. }
    Exists Mcur lcur2 (Znth (i * cols + k) lcur2 0).
    replace (n * cols) with (n * (n + 1)) by lia.
    replace (i * (n + 1) + k) with (i * cols + k) by lia.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor (Znth (i * cols + k) lcur2 0)).
      cancel (mpz_array aug (n * (n + 1)) lcur2).
    + split_pures; dump_pre_spatial; try assumption; try exact Hprefix_next; try lia;
        try (replace cols with (n + 1) by lia; assumption).
      all: try (rewrite <- PreH9; lia).
  - Left.
    Exists Mcur lcur2 (Znth (i * cols + k) lcur2 0).
    replace (n * cols) with (n * (n + 1)) by lia.
    replace (i * (n + 1) + k) with (i * cols + k) by lia.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor (Znth (i * cols + k) lcur2 0)).
      cancel (mpz_array aug (n * (n + 1)) lcur2).
    + split_pures; dump_pre_spatial; try assumption; try exact Hprefix_next; try lia;
        try (replace cols with (n + 1) by lia; assumption).
      all: try (replace (i + 1) with n by lia; lia).
      all: try (
        replace (i + 1) with n by lia;
        replace cols with (n + 1) by lia;
        assert (Hprod1 : n * (n + 1) <= 256 * (n + 1))
          by (apply Z.mul_le_mono_nonneg_r; lia);
        assert (Hprod2 : 256 * (n + 1) <= 256 * 257)
          by (apply Z.mul_le_mono_nonneg_l; lia);
        assert (Hk_bound : k <= 255) by lia;
        lia).
Qed.

Lemma proof_of_rank_mod_gmp_entail_wit_13_3 : rank_mod_gmp_entail_wit_13_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hprefix_next : pivot_column_prefix_ready zp n k (i + 1) Mcur).
  { unfold pivot_column_prefix_ready in *.
    destruct PreH33 as [Hp [Hk_range [Hi_range [Hpivot Hprefix0]]]].
    repeat split; try lia.
    intros r Hr Hr_ne.
    assert (r < i \/ r = i) as [Hr_old | Hr_new] by lia;
    [apply Hprefix0; lia | subst r; subst i; contradiction]. }
  destruct (Z_lt_ge_dec (i + 1) n) as [Hnext_lt | Hnext_done].
  - Right.
    Exists Mcur lcur2 zfactor.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor zfactor).
      cancel (mpz_array aug (n * cols) lcur2).
    + split_pures; dump_pre_spatial; try assumption; try exact Hprefix_next;
        try lia; try nia.
  - Left.
    Exists Mcur lcur2 zfactor.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor zfactor).
      cancel (mpz_array aug (n * cols) lcur2).
    + split_pures; dump_pre_spatial; try assumption; try exact Hprefix_next;
        try lia; try nia.
Qed.

Lemma proof_of_rank_mod_gmp_entail_wit_14_1 : rank_mod_gmp_entail_wit_14_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hready : pivot_column_ready zp n k Mcur).
  { eapply pivot_column_prefix_ready_full_to_ready; eauto; lia. }
  assert (Hrank_next :
    rank_inv_mod zp n (k + 1) M0 Mcur).
  { unfold rank_inv_mod.
    unfold rank_inv_mod in PreH30.
    destruct PreH30 as [Hmat [Hreach Hrref]].
    split; [exact Hmat |].
    split; [exact Hreach |].
    eapply rref_prefix_extend_with_ready; eauto. }
  Exists Mcur lcur2 zfactor.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor zfactor).
    cancel (mpz_array aug (n * cols) lcur2).
  - split_pures; dump_pre_spatial; try assumption; try exact Hrank_next; try lia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_14_2 : rank_mod_gmp_entail_wit_14_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hready : pivot_column_ready zp n k Mcur).
  { eapply pivot_column_prefix_ready_full_to_ready; eauto; lia. }
  assert (Hrank_next :
    rank_inv_mod zp n (k + 1) M0 Mcur).
  { unfold rank_inv_mod.
    unfold rank_inv_mod in PreH31.
    destruct PreH31 as [Hmat [Hreach Hrref]].
    split; [exact Hmat |].
    split; [exact Hreach |].
    eapply rref_prefix_extend_with_ready; eauto. }
  Exists Mcur lcur2 zfactor.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor zfactor).
    cancel (mpz_array aug (n * cols) lcur2).
  - split_pures; dump_pre_spatial; try assumption; try exact Hrank_next; try lia.
Qed. 

Lemma proof_of_rank_mod_gmp_entail_wit_15 : rank_mod_gmp_entail_wit_15.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_done_cols : rep_matrix ldone n cols Mdone)
    by exact PreH20.
  assert (Hrank_done :
    rank_inv_mod zp n (k + 1) M0 Mdone)
    by exact PreH21.
  Exists Mdone ldone.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) ldone).
  - split_pures; dump_pre_spatial;
      try exact Hrep_done_cols; try exact Hrank_done; try assumption; try lia;
      try (replace cols with (n + 1) by lia; assumption).
Qed.

Lemma proof_of_rank_mod_gmp_entail_wit_17 : rank_mod_gmp_entail_wit_17.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_done_cols : rep_matrix ldone n cols Mdone) by exact PreH17.
  assert (Hrank_done : rank_inv_mod zp n k M0 Mdone)
    by exact PreH18.
  Exists Mdone ldone.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) ldone).
  - split_pures; dump_pre_spatial;
      try exact Hrep_done_cols; try exact Hrank_done; try assumption; try lia;
      try (replace cols with (n + 1) by lia; assumption).
Qed.

Lemma proof_of_rank_mod_gmp_return_wit_1 : rank_mod_gmp_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hk_eq : k = n) by lia.
  assert (Hrep_aug : rep_matrix lcur n (n + 1) M1).
  { replace (n + 1) with cols by lia. exact PreH18. }
  assert (Hsuccess : rank_mod_success zp n M0 k M1).
  { unfold rank_mod_success.
    unfold rank_inv_mod in PreH19.
    destruct PreH19 as [Hmat [Hreach Hrref]].
    split; [exact Hmat |].
    split; [exact Hreach |].
    unfold rank_finished_matrix.
    split; [exact Hrref |].
    intros i j Hi Hj. lia. }
  Exists M1 lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try assumption; try exact Hrep_aug; try exact Hsuccess; try lia; try nia.
Qed. 

Lemma proof_of_rank_mod_gmp_return_wit_2 : rank_mod_gmp_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hpivot_eq : pivot = n) by lia.
  assert (Hrep_aug : rep_matrix lcur n (n + 1) M1).
  { replace (n + 1) with cols by lia. exact PreH30. }
  assert (Hsuccess : rank_mod_success zp n M0 k M1).
  { unfold rank_mod_success.
    unfold rank_inv_mod in PreH31.
    destruct PreH31 as [Hmat [Hreach Hrref]].
    unfold search_submatrix_zero_prefix_mod in PreH33.
    destruct PreH33 as [_ [_ [Hrows _]]].
    split; [exact Hmat |].
    split; [exact Hreach |].
    unfold rank_finished_matrix.
    split; [exact Hrref |].
    intros i j Hi Hj.
    apply Hrows; lia. }
  Exists M1 lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try assumption; try exact Hrep_aug; try exact Hsuccess; try lia; try nia.
Qed. 

Lemma proof_of_rank_mod_gmp_return_wit_3 : rank_mod_gmp_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hpivot_eq : pivot = n) by lia.
  assert (Hcol_eq : col = n) by lia.
  assert (Hrep_aug : rep_matrix lcur n (n + 1) M1).
  { replace (n + 1) with cols by lia. exact PreH30. }
  assert (Hsuccess : rank_mod_success zp n M0 k M1).
  { unfold rank_mod_success.
    unfold rank_inv_mod in PreH31.
    destruct PreH31 as [Hmat [Hreach Hrref]].
    unfold search_submatrix_zero_prefix_mod in PreH33.
    destruct PreH33 as [_ [_ [Hrows _]]].
    split; [exact Hmat |].
    split; [exact Hreach |].
    unfold rank_finished_matrix.
    split; [exact Hrref |].
    intros i j Hi Hj.
    apply Hrows; lia. }
  Exists M1 lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try assumption; try exact Hrep_aug; try exact Hsuccess; try lia; try nia.
Qed. 

Lemma proof_of_rank_mod_gmp_return_wit_4 : rank_mod_gmp_return_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hpivot_eq : pivot = n) by lia.
  assert (Hrep_aug : rep_matrix lcur n (n + 1) M1).
  { replace (n + 1) with cols by lia. exact PreH31. }
  assert (Hsuccess : rank_mod_success zp n M0 k M1).
  { unfold rank_mod_success.
    unfold rank_inv_mod in PreH32.
    destruct PreH32 as [Hmat [Hreach Hrref]].
    unfold search_submatrix_zero_prefix_mod in PreH34.
    destruct PreH34 as [_ [_ [Hrows _]]].
    split; [exact Hmat |].
    split; [exact Hreach |].
    unfold rank_finished_matrix.
    split; [exact Hrref |].
    intros i j Hi Hj.
    apply Hrows; lia. }
  Exists M1 lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial; [cancel |].
  split_pures; dump_pre_spatial; try assumption; try exact Hrep_aug; try exact Hsuccess; try lia; try nia.
Qed. 

Lemma proof_of_rank_mod_gmp_partial_solve_wit_11_pure : rank_mod_gmp_partial_solve_wit_11_pure.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hentry_range : 0 <= Znth (k * cols + k) l1 0 < zp).
  { assert (Hentry_eq : Znth (k * cols + k) l1 0 = M1 k k).
    { replace (k * cols + k)
        with (row_major_index (n + 1) k k)
        by (unfold row_major_index; lia).
      apply (rep_matrix_nth l1 n (n + 1) M1 k k PreH26); lia. }
    rewrite Hentry_eq.
    unfold mat_mod in PreH27.
    destruct PreH27 as [_ Hentry].
    apply Hentry; lia. }
  assert (Hentry_index :
    Znth (k * (n + 1) + k) l1 0 = Znth (k * cols + k) l1 0).
  { replace (k * (n + 1) + k) with (k * cols + k) by lia.
    reflexivity. }
  assert (Hentry_pos : 0 < Znth (k * (n + 1) + k) l1 0).
  { rewrite Hentry_index.
    destruct Hentry_range as [Hentry_nonneg Hentry_lt].
    destruct (Z.eq_dec (Znth (k * cols + k) l1 0) 0) as [Hzero | Hnonzero].
    - contradiction.
    - lia. }
  assert (Hentry_lt : Znth (k * (n + 1) + k) l1 0 < zp).
  { rewrite Hentry_index.
    lia. }
  split_pures; dump_pre_spatial;
    try exact Hentry_pos; try exact Hentry_lt; try assumption; try lia.
Qed.
