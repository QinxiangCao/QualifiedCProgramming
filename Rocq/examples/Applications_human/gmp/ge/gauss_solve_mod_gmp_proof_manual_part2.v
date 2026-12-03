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

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_7 : gauss_solve_mod_gmp_entail_wit_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (HM1kk_pv : M2 k k = Znth (k * cols + k) l1 0).
  { symmetry.
    replace (k * cols + k) with (row_major_index cols k k)
      by (unfold row_major_index; lia).
    apply (rep_matrix_nth l1 n cols M2 k k).
    - replace cols with (n + 1) by lia. exact PreH27.
    - lia.
    - lia. }
  assert (Hp_strict : 1 < zp) by lia.
  assert (Hgauss_scaled :
    gauss_inv zp n k M0
      (matrix_row_scale_mod zp M2 k zinv)).
  { eapply row_scale_preserves_gauss_inv;
      [exact Hp_strict | lia | exact PreH29 | exact HM1kk_pv | exact PreH26]. }
  assert (Hprefix_scaled :
    pivot_column_prefix_ready zp n k 0
      (matrix_row_scale_mod zp M2 k zinv)).
  { eapply row_scale_builds_empty_pivot_prefix;
      [exact Hp_strict | lia | exact HM1kk_pv | exact PreH26]. }
  Exists zinv (matrix_row_scale_mod zp M2 k zinv) l2.
  replace (n * cols) with (n * (n + 1)) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor 0).
    cancel (mpz_array aug (n * (n + 1)) l2).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial; try assumption; try lia; try nia.
    + replace cols with (n + 1) by lia. exact PreH1.
    + replace cols with (n + 1) by lia. exact PreH2.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_8 : gauss_solve_mod_gmp_entail_wit_8.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists M3 l2 0.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor 0).
    cancel (mpz_array aug (n * cols) l2).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial; try assumption; try lia; try nia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_9 : gauss_solve_mod_gmp_entail_wit_9.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hentry_range :
            0 <= Znth (i * cols + k) lcur2 0 < zp).
  { assert (Hzik_eq : Znth (i * cols + k) lcur2 0 = Mcur i k).
    { replace (i * cols + k) with (row_major_index cols i k)
        by (unfold row_major_index; lia).
      apply (rep_matrix_nth lcur2 n cols Mcur i k PreH35); lia. }
    rewrite Hzik_eq.
    unfold mat_mod in PreH36.
    destruct PreH36 as [_ Hentry].
    apply Hentry; lia. }
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor (Znth (i * cols + k) lcur2 0)).
    cancel (mpz_array aug (n * cols) lcur2).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial;
      try assumption; try lia.
    + replace (n + 1) with cols by lia. exact PreH35.
    + replace (n + 1) with cols by lia. exact PreH36.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_10_1 : gauss_solve_mod_gmp_entail_wit_10_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_cur_ncols : rep_matrix lcur2 n (n + 1) Mcur).
  { exact PreH32. }
  assert (Hfactor_entry : Mcur i k = Znth (i * cols + k) lcur2 0).
  { symmetry.
    replace (i * cols + k)
      with (row_major_index (n + 1) i k)
      by (unfold row_major_index; lia).
    apply (rep_matrix_nth lcur2 n (n + 1) Mcur i k Hrep_cur_ncols);
      lia. }
  assert (Hgauss_next :
    gauss_inv zp n k M0
      (matrix_row_elim_mod zp Mcur k i
         (Znth (i * cols + k) lcur2 0))).
  { eapply row_elim_preserves_gauss_inv.
    - lia.
    - lia.
    - exact PreH29.
    - exact PreH34. }
  assert (Hrep_next_cols :
    rep_matrix l2 n cols
      (matrix_row_elim_mod zp Mcur k i
         (Znth (i * cols + k) lcur2 0))).
  {
    replace cols with (n + 1) at 1 by lia.
    replace (i * cols + k) with (i * (Zlength lx + 1) + k) by lia.
    exact PreH1.
  }
  assert (Hmat_next_cols :
    mat_mod zp n cols
      (matrix_row_elim_mod zp Mcur k i
         (Znth (i * cols + k) lcur2 0))).
  {
    replace cols with (n + 1) at 1 by lia.
    replace (i * cols + k) with (i * (Zlength lx + 1) + k) by lia.
    exact PreH2.
  }
  assert (Hprefix_next :
    pivot_column_prefix_ready zp n k (i + 1)
      (matrix_row_elim_mod zp Mcur k i
         (Znth (i * cols + k) lcur2 0))).
  { eapply row_elim_extends_pivot_prefix.
    - exact PreH35.
    - lia.
    - exact PreH29.
    - exact Hfactor_entry. }
  destruct (Z_lt_ge_dec (i + 1) n) as [Hnext_lt | Hnext_ge].
  - Right.
    Exists (matrix_row_elim_mod zp Mcur k i
         (Znth (i * cols + k) lcur2 0)) l2 (Znth (i * cols + k) lcur2 0).
    replace (n * cols) with (n * (n + 1)) by lia.
    replace (i * (Zlength lx + 1) + k) with (i * cols + k) by lia.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor (Znth (i * cols + k) lcur2 0)).
      cancel (mpz_array aug (n * (n + 1)) l2).
      cancel (mpz_array x n lx).
    + pose proof (row_major_index_bound n cols (i + 1) k
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hnext_index.
      unfold row_major_index in Hnext_index.
      assert (Hnext_idx_nonneg : 0 <= (i + 1) * cols + k) by lia.
      assert (Hnext_idx_lt : (i + 1) * cols + k < n * (n + 1)).
      { replace (n * (n + 1)) with (n * cols) by lia.
        lia. }
      assert (Hnext_row_min : -2147483648 <= (i + 1) * cols) by lia.
      assert (Hnext_row_max : (i + 1) * cols <= 2147483647) by lia.
      assert (Hnext_idx_min : -2147483648 <= (i + 1) * cols + k) by lia.
      assert (Hnext_idx_max : (i + 1) * cols + k <= 2147483647) by lia.
      split_pures; dump_pre_spatial;
        try exact Hrep_next_cols; try exact Hmat_next_cols;
        try exact Hgauss_next; try exact Hprefix_next;
        try exact Hnext_idx_nonneg; try exact Hnext_idx_lt;
        try exact Hnext_row_min; try exact Hnext_row_max;
        try exact Hnext_idx_min; try exact Hnext_idx_max;
        try assumption; lia.
  - Left.
    Exists (matrix_row_elim_mod zp Mcur k i
         (Znth (i * cols + k) lcur2 0)) l2 (Znth (i * cols + k) lcur2 0).
    replace (n * cols) with (n * (n + 1)) by lia.
    replace (i * (Zlength lx + 1) + k) with (i * cols + k) by lia.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor (Znth (i * cols + k) lcur2 0)).
      cancel (mpz_array aug (n * (n + 1)) l2).
      cancel (mpz_array x n lx).
    + assert (Hnext_done_eq : i + 1 = n) by lia.
      assert (Hnext_row_min : -2147483648 <= (i + 1) * cols) by lia.
      assert (Hnext_row_max : (i + 1) * cols <= 2147483647).
      { replace (i + 1) with n by lia.
        replace cols with (n + 1) by lia.
        exact PreH19. }
      assert (Hnext_idx_min : -2147483648 <= (i + 1) * cols + k) by lia.
      assert (Hnext_idx_max : (i + 1) * cols + k <= 2147483647).
      { replace (i + 1) with n by lia.
        replace cols with (n + 1) by lia.
        assert (Hprod1 : n * (n + 1) <= 256 * (n + 1)).
        { apply Z.mul_le_mono_nonneg_r; lia. }
        assert (Hprod2 : 256 * (n + 1) <= 256 * 257).
        { apply Z.mul_le_mono_nonneg_l; lia. }
        assert (Hk_bound : k <= 255) by lia.
        lia. }
      split_pures; dump_pre_spatial;
        try exact Hrep_next_cols; try exact Hmat_next_cols;
        try exact Hgauss_next; try exact Hprefix_next;
        try exact Hnext_done_eq;
        try exact Hnext_row_min; try exact Hnext_row_max;
        try exact Hnext_idx_min; try exact Hnext_idx_max;
        try assumption; lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_10_2 : gauss_solve_mod_gmp_entail_wit_10_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hcur_ik_zero : Mcur i k = 0).
  { assert (Hzero_cols : Znth (i * cols + k) lcur2 0 = 0).
    { replace (i * cols + k) with (i * (Zlength lx + 1) + k) by lia.
      exact PreH2. }
    assert (Hentry : Mcur i k = Znth (i * cols + k) lcur2 0).
    { symmetry.
      replace (i * cols + k) with (row_major_index (n + 1) i k)
        by (unfold row_major_index; lia).
      apply (rep_matrix_nth lcur2 n (n + 1) Mcur i k PreH30); lia. }
    rewrite Hentry.
    exact Hzero_cols. }
  assert (Hprefix_next :
            pivot_column_prefix_ready zp n k (i + 1) Mcur).
  { unfold pivot_column_prefix_ready in *.
    destruct PreH33 as [Hp [Hk_range [Hi_range [Hpivot Hprefix]]]].
    repeat split; try lia.
    intros r Hr Hr_ne.
    assert (r < i \/ r = i) as [Hr_old | Hr_new] by lia.
    - apply Hprefix; lia.
    - subst r. exact Hcur_ik_zero. }
  assert (Hrep_cur_cols : rep_matrix lcur2 n cols Mcur).
  { replace cols with (n + 1) by lia. exact PreH30. }
  assert (Hmat_cur_cols : mat_mod zp n cols Mcur).
  { replace cols with (n + 1) by lia. exact PreH31. }
  destruct (Z_lt_ge_dec (i + 1) n) as [Hnext_lt | Hnext_ge].
  - Right.
    Exists Mcur lcur2 (Znth (i * cols + k) lcur2 0).
    replace (n * cols) with (n * (n + 1)) by lia.
    replace (i * (Zlength lx + 1) + k) with (i * cols + k) by lia.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor (Znth (i * cols + k) lcur2 0)).
      cancel (mpz_array aug (n * (n + 1)) lcur2).
      cancel (mpz_array x n lx).
    + pose proof (row_major_index_bound n cols (i + 1) k
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hnext_index.
      unfold row_major_index in Hnext_index.
      assert (Hnext_idx_nonneg : 0 <= (i + 1) * cols + k) by lia.
      assert (Hnext_idx_lt : (i + 1) * cols + k < n * cols) by lia.
      assert (Hnext_row_min : -2147483648 <= (i + 1) * cols) by lia.
      assert (Hnext_row_max : (i + 1) * cols <= 2147483647) by lia.
      assert (Hnext_idx_min : -2147483648 <= (i + 1) * cols + k) by lia.
      assert (Hnext_idx_max : (i + 1) * cols + k <= 2147483647) by lia.
      split_pures.
      all: try match goal with
      | |- _ |-- “ _ ” =>
          dump_pre_spatial;
          try assumption; try exact Hrep_cur_cols; try exact Hmat_cur_cols;
          try exact PreH32; try exact Hprefix_next;
          try exact Hnext_idx_nonneg; try exact Hnext_idx_lt;
          try exact Hnext_row_min; try exact Hnext_row_max;
          try exact Hnext_idx_min; try exact Hnext_idx_max; try lia
      end.
      all: try (replace cols with (n + 1) by lia; assumption).
  - Left.
    Exists Mcur lcur2 (Znth (i * cols + k) lcur2 0).
    replace (n * cols) with (n * (n + 1)) by lia.
    replace (i * (Zlength lx + 1) + k) with (i * cols + k) by lia.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor (Znth (i * cols + k) lcur2 0)).
      cancel (mpz_array aug (n * (n + 1)) lcur2).
      cancel (mpz_array x n lx).
    + split_pures.
      all: try match goal with
      | |- _ |-- “ _ ” =>
          dump_pre_spatial;
          try assumption; try exact Hprefix_next; try lia
      end.
      all: try (replace cols with (n + 1) by lia; assumption).
      * replace (i + 1) with n by lia. lia.
      * replace (i + 1) with n by lia.
        replace cols with (n + 1) by lia.
        assert (Hprod1 : n * (n + 1) <= 256 * (n + 1)).
        { apply Z.mul_le_mono_nonneg_r; lia. }
        assert (Hprod2 : 256 * (n + 1) <= 256 * 257).
        { apply Z.mul_le_mono_nonneg_l; lia. }
        assert (Hk_bound : k <= 255) by lia.
        lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_10_3 : gauss_solve_mod_gmp_entail_wit_10_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst i.
  assert (Hprefix_next :
    pivot_column_prefix_ready zp n k (k + 1) Mcur).
  { unfold pivot_column_prefix_ready in *.
    destruct PreH38 as [Hp [Hk_range [Hi_range [Hpivot Hprefix]]]].
    repeat split; try lia.
    intros r Hr Hr_ne.
    apply Hprefix; lia. }
  destruct (Z_lt_ge_dec (k + 1) n) as [Hnext_lt | Hnext_done].
  - Right.
    Exists Mcur lcur2 zfactor.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor zfactor).
      cancel (mpz_array aug (n * cols) lcur2).
      cancel (mpz_array x n lx).
    + pose proof (row_major_index_bound n cols (k + 1) k
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hnext_index.
      unfold row_major_index in Hnext_index.
      assert (Hnext_idx_nonneg : 0 <= (k + 1) * cols + k) by lia.
      assert (Hnext_idx_lt : (k + 1) * cols + k < n * cols) by lia.
      assert (Hnext_row_min : -2147483648 <= (k + 1) * cols) by lia.
      assert (Hnext_row_max : (k + 1) * cols <= 2147483647) by lia.
      assert (Hnext_idx_min : -2147483648 <= (k + 1) * cols + k) by lia.
      assert (Hnext_idx_max : (k + 1) * cols + k <= 2147483647) by lia.
      split_pures; dump_pre_spatial;
        try exact PreH35; try exact PreH36; try exact PreH37;
        try exact Hprefix_next; try exact Hnext_idx_nonneg;
        try exact Hnext_idx_lt; try exact Hnext_row_min;
        try exact Hnext_row_max; try exact Hnext_idx_min;
        try exact Hnext_idx_max; try assumption; lia.
  - Left.
    Exists Mcur lcur2 zfactor.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (store_Z pv (Znth (k * cols + k) l1 0)).
      cancel (store_Z inv zinv).
      cancel (store_Z factor zfactor).
      cancel (mpz_array aug (n * cols) lcur2).
      cancel (mpz_array x n lx).
    + assert (Hnext_done_eq : k + 1 = n) by lia.
      assert (Hnext_row_min : -2147483648 <= (k + 1) * cols) by lia.
      assert (Hnext_row_max : (k + 1) * cols <= 2147483647).
      { replace (k + 1) with n by lia. exact PreH17. }
      assert (Hnext_idx_min : -2147483648 <= (k + 1) * cols + k) by lia.
      assert (Hnext_idx_max : (k + 1) * cols + k <= 2147483647).
      { replace (k + 1) with n by lia.
        replace cols with (n + 1) by lia.
        assert (Hprod1 : n * (n + 1) <= 256 * (n + 1)).
        { apply Z.mul_le_mono_nonneg_r; lia. }
        assert (Hprod2 : 256 * (n + 1) <= 256 * 257).
        { apply Z.mul_le_mono_nonneg_l; lia. }
        assert (Hk_bound : k <= 255) by lia.
        lia. }
      split_pures; dump_pre_spatial;
        try exact PreH35; try exact PreH36; try exact PreH37;
        try exact Hprefix_next; try exact Hnext_done_eq;
        try exact Hnext_row_min; try exact Hnext_row_max;
        try exact Hnext_idx_min; try exact Hnext_idx_max;
        try assumption; lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_11_1 : gauss_solve_mod_gmp_entail_wit_11_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Left.
  Exists Mnext lnext zfactor2.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor zfactor2).
    cancel (mpz_array aug (n * cols) lnext).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial;
      try exact PreH32; try exact PreH33; try exact PreH34; try exact PreH35;
      try assumption; lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_11_2 : gauss_solve_mod_gmp_entail_wit_11_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Right.
  Exists Mnext lnext zfactor2.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor zfactor2).
    cancel (mpz_array aug (n * cols) lnext).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial;
      try exact PreH33; try exact PreH34; try exact PreH35; try exact PreH36;
      try assumption; lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_12_1 : gauss_solve_mod_gmp_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hready : pivot_column_ready zp n k Mcur).
  { eapply pivot_column_prefix_ready_full_to_ready.
    - exact PreH36.
    - lia. }
  assert (Hrref_next : rref_prefix_mod zp n (k + 1) Mcur).
  { unfold gauss_inv in PreH35.
    destruct PreH35 as [_ [_ Hrref]].
    eapply rref_prefix_extend_with_ready.
    - exact Hrref.
    - exact Hready. }
  Exists Mcur lcur2 zfactor.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor zfactor).
    cancel (mpz_array aug (n * cols) lcur2).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial;
      try assumption;
      try exact Hready;
      try exact Hrref_next;
      try lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_12_2 : gauss_solve_mod_gmp_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hready : pivot_column_ready zp n k Mcur).
  { eapply pivot_column_prefix_ready_full_to_ready.
    - exact PreH37.
    - lia. }
  assert (Hrref_next : rref_prefix_mod zp n (k + 1) Mcur).
  { unfold gauss_inv in PreH36.
    destruct PreH36 as [_ [_ Hrref]].
    eapply rref_prefix_extend_with_ready.
    - exact Hrref.
    - exact Hready. }
  Exists Mcur lcur2 zfactor.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (store_Z pv (Znth (k * cols + k) l1 0)).
    cancel (store_Z inv zinv).
    cancel (store_Z factor zfactor).
    cancel (mpz_array aug (n * cols) lcur2).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial;
      try assumption;
      try exact Hready;
      try exact Hrref_next;
      try lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_13 : gauss_solve_mod_gmp_entail_wit_13.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hgauss_next :
            gauss_inv zp n (k + 1)
              M0 Mdone).
  { unfold gauss_inv in PreH27.
    destruct PreH27 as [Hmat [Hsame _]].
    unfold gauss_inv.
    split; [exact Hmat | split; [exact Hsame | exact PreH29]]. }
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) ldone).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial;
      try assumption;
      try exact Hgauss_next;
      try lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_14 : gauss_solve_mod_gmp_entail_wit_14.
Proof.
  left.
  LLM_pre_process ltac:(int_auto).
  intros.
  Exists Mdone ldone.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) ldone).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial;
      try assumption; lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_15 : gauss_solve_mod_gmp_entail_wit_15.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hk_eq : k = n) by lia.
  subst k.
  assert (Hfinished : gauss_finished_matrix zp n M1) by
    (unfold gauss_finished_matrix;
     unfold gauss_inv in PreH22;
     tauto).
  Exists M1 lcur.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lcur).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial;
      try assumption;
      try exact Hfinished;
      try lia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_16 : gauss_solve_mod_gmp_entail_wit_16.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrhs_empty : rhs_copy_prefix lx n 0 Mfin) by
    (unfold rhs_copy_prefix; repeat split; try lia).
  destruct (Z_lt_ge_dec 0 n) as [Hn_pos | Hn_done].
  - Right.
    Exists lx.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (mpz_array aug (n * cols) lfin).
      cancel (mpz_array x n lx).
    + split_pures; dump_pre_spatial;
        try assumption;
        try exact Hrhs_empty;
        try lia;
        try nia.
  - Left.
    Exists lx.
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (mpz_array aug (n * cols) lfin).
      cancel (mpz_array x n lx).
    + split_pures; dump_pre_spatial;
        try assumption;
        try exact Hrhs_empty;
        try lia;
        try nia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_entail_wit_17 : gauss_solve_mod_gmp_entail_wit_17.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrhs_next :
    rhs_copy_prefix
      (replace_Znth i (Znth (i * cols + n) lfin 0) lxcur)
      n (i + 1) Mfin)
    by (eapply rhs_copy_prefix_update_from_matrix; eauto; lia).
  destruct (Z_lt_ge_dec (i + 1) n) as [Hnext_lt | Hnext_done].
  - Right.
    Exists (replace_Znth i (Znth (i * cols + n) lfin 0) lxcur).
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (mpz_array aug (n * cols) lfin).
      cancel (mpz_array x n
        (replace_Znth i (Znth (i * cols + n) lfin 0) lxcur)).
    + split_pures; dump_pre_spatial;
        try assumption;
        try exact Hrhs_next;
        try lia;
        try nia.
  - Left.
    Exists (replace_Znth i (Znth (i * cols + n) lfin 0) lxcur).
    split_pure_spatial.
    + cancel (store_Z p zp).
      cancel (mpz_array aug (n * cols) lfin).
      cancel (mpz_array x n
        (replace_Znth i (Znth (i * cols + n) lfin 0) lxcur)).
    + split_pures; dump_pre_spatial;
        try assumption;
        try exact Hrhs_next;
        try lia;
        try nia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_return_wit_1 : gauss_solve_mod_gmp_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_fin_aug : rep_matrix lfin n (n + 1) Mfin).
  { replace (n + 1) with cols by lia. assumption. }
  pose (X := vector_from_aug_rhs Mfin n).
  assert (Hsuccess :
    rep_vector lxcur n X /\
    gauss_success zp n M0 X).
  { subst X.
    eapply gauss_finished_success_from_rhs_copy; eauto; lia. }
  destruct Hsuccess as [Hrep_vec Hgauss_success].
  Exists Mfin lfin lxcur X.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lfin).
    cancel (mpz_array x n lxcur).
  - split_pures; dump_pre_spatial;
      try assumption;
      try exact Hrep_fin_aug;
      try exact Hrep_vec;
      try exact Hgauss_success;
      try lia;
      try nia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_return_wit_2 : gauss_solve_mod_gmp_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_fin_aug : rep_matrix lfin n (n + 1) Mfin).
  { replace (n + 1) with cols by lia. assumption. }
  pose (X := vector_from_aug_rhs Mfin n).
  assert (Hsuccess :
    rep_vector lxcur n X /\
    gauss_success zp n M0 X).
  { subst X.
    eapply gauss_finished_success_from_rhs_copy; eauto; lia. }
  destruct Hsuccess as [Hrep_vec Hgauss_success].
  Exists Mfin lfin lxcur X.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lfin).
    cancel (mpz_array x n lxcur).
  - split_pures; dump_pre_spatial;
      try assumption;
      try exact Hrep_fin_aug;
      try exact Hrep_vec;
      try exact Hgauss_success;
      try lia;
      try nia.
Qed.

Lemma proof_of_gauss_solve_mod_gmp_return_wit_3 : gauss_solve_mod_gmp_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_cur_aug : rep_matrix lcur n (n + 1) M1).
  { replace (n + 1) with cols by lia. assumption. }
  Exists M1 lcur lx (fun _ : Z => 0).
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lcur).
    cancel (mpz_array x n lx).
  - split_pures; dump_pre_spatial;
      try assumption;
      try exact Hrep_cur_aug;
      try lia;
      try nia.
Qed.

(* The regenerated goal file no longer defines gauss_solve_mod_gmp_return_wit_4.
Lemma proof_of_gauss_solve_mod_gmp_return_wit_4 : gauss_solve_mod_gmp_return_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.
*)

