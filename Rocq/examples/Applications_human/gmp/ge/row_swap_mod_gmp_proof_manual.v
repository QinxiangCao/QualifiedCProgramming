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
From SimpleC.EE.Applications_human.gmp.ge Require Import row_swap_mod_gmp_goal.
From SimpleC.EE.Applications_human.gmp.ge Require Import row_swap_mod_gmp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Require Import SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Local Open Scope sac.

Lemma proof_of_row_swap_mod_gmp_entail_wit_1 : row_swap_mod_gmp_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l 0 0.
  split_pure_spatial.
  - cancel (store_Z retval_2 0).
    cancel (store_Z retval 0).
    cancel (store_Z p zp).
    cancel (mpz_array aug (n * (n + 1)) l).
  - repeat split_pures; try solve
      [ dump_pre_spatial; int_auto
      | dump_pre_spatial; nia
      | dump_pre_spatial; rewrite Z.compare_lt_iff; lia
      | dump_pre_spatial; apply row_swap_prefix_init; assumption ].
Qed.

Lemma proof_of_row_swap_mod_gmp_entail_wit_3 : row_swap_mod_gmp_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  subst idx1.
  subst idx2.
  subst lmid.
  destruct (Z_lt_dec (j + 1) cols).
  - assert (Hprefix_next :
      row_swap_prefix
        (replace_Znth (r2 * cols + j) (Znth (r1 * cols + j) lcur 0)
          (replace_Znth (r1 * cols + j) (Znth (r2 * cols + j) lcur 0) lcur))
        n cols M0 r1 r2 (j + 1)).
    { apply row_swap_prefix_update; try assumption; lia. }
    pose proof (row_major_index_bound n cols r1 (j + 1)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hr1_next_bound.
    pose proof (row_major_index_bound n cols r2 (j + 1)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as Hr2_next_bound.
    unfold row_major_index in Hr1_next_bound, Hr2_next_bound.
    Left. Left. Right.
    Exists (replace_Znth (r2 * cols + j) (Znth (r1 * cols + j) lcur 0)
        (replace_Znth (r1 * cols + j) (Znth (r2 * cols + j) lcur 0) lcur)) (Znth (r1 * cols + j) lcur 0) (Znth (r2 * cols + j) lcur 0).
    split_pure_spatial.
    + cancel (store_Z tmp1 (Znth (r1 * cols + j) lcur 0)).
      cancel (store_Z tmp2 (Znth (r2 * cols + j) lcur 0)).
      cancel (store_Z p zp).
      cancel (mpz_array aug (n * cols)
        (replace_Znth (r2 * cols + j) (Znth (r1 * cols + j) lcur 0)
          (replace_Znth (r1 * cols + j) (Znth (r2 * cols + j) lcur 0) lcur))).
    + split_pures; dump_pre_spatial; try assumption; try lia.
  - assert (Hprefix_next :
      row_swap_prefix
        (replace_Znth (r2 * cols + j) (Znth (r1 * cols + j) lcur 0)
          (replace_Znth (r1 * cols + j) (Znth (r2 * cols + j) lcur 0) lcur))
        n cols M0 r1 r2 (j + 1)).
    { apply row_swap_prefix_update; try assumption; lia. }
    Left. Right.
    Exists (replace_Znth (r2 * cols + j) (Znth (r1 * cols + j) lcur 0)
        (replace_Znth (r1 * cols + j) (Znth (r2 * cols + j) lcur 0) lcur)) (Znth (r1 * cols + j) lcur 0) (Znth (r2 * cols + j) lcur 0).
    split_pure_spatial.
    + cancel (store_Z tmp1 (Znth (r1 * cols + j) lcur 0)).
      cancel (store_Z tmp2 (Znth (r2 * cols + j) lcur 0)).
      cancel (store_Z p zp).
      cancel (mpz_array aug (n * cols)
        (replace_Znth (r2 * cols + j) (Znth (r1 * cols + j) lcur 0)
          (replace_Znth (r1 * cols + j) (Znth (r2 * cols + j) lcur 0) lcur))).
    + split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_row_swap_mod_gmp_return_wit_1 : row_swap_mod_gmp_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_swap :
    rep_matrix lcur n (n + 1) (matrix_row_swap M0 r1 r2)).
  { replace (n + 1) with cols by lia.
    eapply row_swap_prefix_full_rep_matrix; eauto; lia. }
  Exists lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_row_swap_mod_gmp_return_wit_2 : row_swap_mod_gmp_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_swap :
    rep_matrix lcur n (n + 1) (matrix_row_swap M0 r1 r2)).
  { replace (n + 1) with cols by lia.
    eapply row_swap_prefix_full_rep_matrix; eauto; lia. }
  Exists lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_row_swap_mod_gmp_return_wit_3 : row_swap_mod_gmp_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_swap :
    rep_matrix lcur n (n + 1) (matrix_row_swap M0 r1 r2)).
  { replace (n + 1) with cols by lia.
    eapply row_swap_prefix_full_rep_matrix; eauto; lia. }
  Exists lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_row_swap_mod_gmp_return_wit_4 : row_swap_mod_gmp_return_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  assert (Hrep_swap :
    rep_matrix lcur n (n + 1) (matrix_row_swap M0 r1 r2)).
  { replace (n + 1) with cols by lia.
    eapply row_swap_prefix_full_rep_matrix; eauto; lia. }
  Exists lcur.
  replace (n * (n + 1)) with (n * cols) by lia.
  split_pure_spatial.
  - cancel (store_Z p zp).
    cancel (mpz_array aug (n * cols) lcur).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.
