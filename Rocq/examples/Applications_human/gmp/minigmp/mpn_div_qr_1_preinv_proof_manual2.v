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
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_1_preinv_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpn_div_qr_1_preinv_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpn_div_qr_1_preinv_return_wit_1 : mpn_div_qr_1_preinv_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).

  Exists l_q qv.
  assert (Hvalid : gmp_div_inverse_valid 1 d_orig shift_orig d1_orig d0_orig di_orig).
  {
    unfold gmp_div_inverse_valid, div_inverse_den.
    destruct (Z.eq_dec 1 1) as [_ | Hneq]; [| lia].
    change (UINT_MOD ^ 1) with UINT_MOD.
    repeat split; try lia; try exact PreH5; try exact PreH6; try exact PreH12; try exact PreH13.
  }
  assert (Hd1 : d1_orig = d_orig).
  {
    rewrite PreH27 in PreH4.
    rewrite Z.pow_0_r in PreH4.
    lia.
  }
  split_pure_spatial.
  - cancel (UIntArray.full np0 nn0 l_np).
    unfold store_div_inverse, div_inverse_store.
    Exists shift_orig d1_orig d0_orig di_orig.
    split_pure_spatial.
    + cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"shift")) # UInt  |-> shift_orig).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"d1")) # UInt  |-> d1_orig).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"d0")) # UInt  |->_).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"di")) # UInt  |-> di_orig).
    + dump_pre_spatial.
      exact Hvalid.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    + rewrite PreH27, Z.shiftr_0_r.
      rewrite <- PreH29.
      rewrite PreH28 in PreH24.
      rewrite Z.mul_0_l, Z.add_0_l in PreH24.
      rewrite Hd1 in PreH24.
      exact PreH24.
    + rewrite PreH27, Z.shiftr_0_r.
      exact PreH25.
    + rewrite PreH27, Z.shiftr_0_r.
      rewrite Hd1 in PreH26.
      exact PreH26.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_return_wit_2 : mpn_div_qr_1_preinv_return_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).

  Exists l_q qv.
  assert (Hvalid : gmp_div_inverse_valid 1 d_orig shift_orig d1_orig d0_orig di_orig).
  {
    unfold gmp_div_inverse_valid, div_inverse_den.
    destruct (Z.eq_dec 1 1) as [_ | Hneq]; [| lia].
    change (UINT_MOD ^ 1) with UINT_MOD.
    repeat split; try lia; try exact PreH5; try exact PreH6; try exact PreH12; try exact PreH13.
  }
  assert (Hd1 : d1_orig = d_orig).
  {
    rewrite PreH27 in PreH4.
    rewrite Z.pow_0_r in PreH4.
    lia.
  }
  split_pure_spatial.
  - cancel (UIntArray.full qp0 nn0 l_q).
    cancel (UIntArray.full np0 nn0 l_np).
    unfold store_div_inverse, div_inverse_store.
    Exists shift_orig d1_orig d0_orig di_orig.
    split_pure_spatial.
    + cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"shift")) # UInt  |-> shift_orig).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"d1")) # UInt  |-> d1_orig).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"d0")) # UInt  |->_).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"di")) # UInt  |-> di_orig).
    + dump_pre_spatial.
      exact Hvalid.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    + rewrite PreH27, Z.shiftr_0_r.
      rewrite <- PreH29.
      rewrite PreH28 in PreH24.
      rewrite Z.mul_0_l, Z.add_0_l in PreH24.
      rewrite Hd1 in PreH24.
      exact PreH24.
    + rewrite PreH27, Z.shiftr_0_r.
      exact PreH25.
    + rewrite PreH27, Z.shiftr_0_r.
      rewrite Hd1 in PreH26.
      exact PreH26.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_return_wit_3 : mpn_div_qr_1_preinv_return_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).

  Exists l_q qv.
  assert (Hvalid : gmp_div_inverse_valid 1 d_orig shift_orig d1_orig d0_orig di_orig).
  {
    unfold gmp_div_inverse_valid, div_inverse_den.
    destruct (Z.eq_dec 1 1) as [_ | Hneq]; [| lia].
    change (UINT_MOD ^ 1) with UINT_MOD.
    repeat split; try lia; try exact PreH5; try exact PreH6; try exact PreH12; try exact PreH13.
  }
  set (S := 2 ^ shift_orig) in *.
  set (N := list_to_Z UINT_MOD l_np) in *.
  assert (HS : 0 < S).
  {
    subst S.
    apply Z.pow_pos_nonneg; lia.
  }
  assert (Hnorm : N * S = qv * (d_orig * S) + r).
  {
    rewrite <- PreH30.
    rewrite PreH24.
    rewrite PreH4.
    ring.
  }
  assert (Hr_div : r / S = N - qv * d_orig).
  {
    assert (Hr : r = (N - qv * d_orig) * S) by nia.
    rewrite Hr.
    rewrite Z.div_mul by lia.
    ring.
  }
  split_pure_spatial.
  - cancel (UIntArray.full qp0 nn0 l_q).
    cancel (UIntArray.full np0 nn0 l_np).
    unfold store_div_inverse, div_inverse_store.
    Exists shift_orig d1_orig d0_orig di_orig.
    split_pure_spatial.
    + cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"shift")) # UInt  |-> shift_orig).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"d1")) # UInt  |-> d1_orig).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"d0")) # UInt  |->_).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"di")) # UInt  |-> di_orig).
    + dump_pre_spatial.
      exact Hvalid.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    + subst N S.
      rewrite Z.shiftr_div_pow2 by lia.
      rewrite Hr_div.
      ring.
    + rewrite Z.shiftr_div_pow2 by lia.
      fold S.
      apply Z.div_pos; lia.
    + rewrite Z.shiftr_div_pow2 by lia.
      fold S.
      apply Z.div_lt_upper_bound; try lia.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_return_wit_4 : mpn_div_qr_1_preinv_return_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).

  Exists l_q qv.
  assert (Hvalid : gmp_div_inverse_valid 1 d_orig shift_orig d1_orig d0_orig di_orig).
  {
    unfold gmp_div_inverse_valid, div_inverse_den.
    destruct (Z.eq_dec 1 1) as [_ | Hneq]; [| lia].
    change (UINT_MOD ^ 1) with UINT_MOD.
    repeat split; try lia; try exact PreH5; try exact PreH6; try exact PreH12; try exact PreH13.
  }
  set (S := 2 ^ shift_orig) in *.
  set (N := list_to_Z UINT_MOD l_np) in *.
  assert (HS : 0 < S).
  {
    subst S.
    apply Z.pow_pos_nonneg; lia.
  }
  assert (Hnorm : N * S = qv * (d_orig * S) + r).
  {
    rewrite <- PreH30.
    rewrite PreH24.
    rewrite PreH4.
    ring.
  }
  assert (Hr_div : r / S = N - qv * d_orig).
  {
    assert (Hr : r = (N - qv * d_orig) * S) by nia.
    rewrite Hr.
    rewrite Z.div_mul by lia.
    ring.
  }
  split_pure_spatial.
  - cancel (UIntArray.full np0 nn0 l_np).
    unfold store_div_inverse, div_inverse_store.
    Exists shift_orig d1_orig d0_orig di_orig.
    split_pure_spatial.
    + cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"shift")) # UInt  |-> shift_orig).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"d1")) # UInt  |-> d1_orig).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"d0")) # UInt  |->_).
      cancel ((&((inv0)  # "gmp_div_inverse" ->ₛ"di")) # UInt  |-> di_orig).
    + dump_pre_spatial.
      exact Hvalid.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    + subst N S.
      rewrite Z.shiftr_div_pow2 by lia.
      rewrite Hr_div.
      ring.
    + rewrite Z.shiftr_div_pow2 by lia.
      fold S.
      apply Z.div_pos; lia.
    + rewrite Z.shiftr_div_pow2 by lia.
      fold S.
      apply Z.div_lt_upper_bound; try lia.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_8_pure_split_goal_1 :
  mpn_div_qr_1_preinv_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth UINT_MOD UINT_MOD_pos l_cur nn ltac:(lia) PreH32) as [Hlo Hhi].
  exact Hlo.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_8_pure_split_goal_2 :
  mpn_div_qr_1_preinv_partial_solve_wit_8_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth UINT_MOD UINT_MOD_pos l_cur nn ltac:(lia) PreH32) as [Hlo Hhi].
  change UINT_MAX with 4294967295.
  change UINT_MOD with 4294967296 in Hhi.
  lia.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_8_pure :
  mpn_div_qr_1_preinv_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_div_qr_1_preinv_partial_solve_wit_8_pure_split_goal_1.
  - Goal_apply proof_of_mpn_div_qr_1_preinv_partial_solve_wit_8_pure_split_goal_2.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_9_pure_split_goal_1 :
  mpn_div_qr_1_preinv_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  match goal with
  | |- context [Znth ?i l_cur 0] => replace i with nn by lia
  end.
  pose proof (list_within_bound_Znth UINT_MOD UINT_MOD_pos l_cur nn ltac:(lia) PreH33) as [Hlo Hhi].
  exact Hlo.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_9_pure_split_goal_2 :
  mpn_div_qr_1_preinv_partial_solve_wit_9_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  rewrite Znth_sublist by lia.
  match goal with
  | |- context [Znth ?i l_cur 0] => replace i with nn by lia
  end.
  pose proof (list_within_bound_Znth UINT_MOD UINT_MOD_pos l_cur nn ltac:(lia) PreH33) as [Hlo Hhi].
  change UINT_MAX with 4294967295.
  change UINT_MOD with 4294967296 in Hhi.
  lia.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_9_pure :
  mpn_div_qr_1_preinv_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_div_qr_1_preinv_partial_solve_wit_9_pure_split_goal_1.
  - Goal_apply proof_of_mpn_div_qr_1_preinv_partial_solve_wit_9_pure_split_goal_2.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_10_pure_split_goal_1 :
  mpn_div_qr_1_preinv_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth UINT_MOD UINT_MOD_pos l_cur nn ltac:(lia) PreH33) as [Hlo Hhi].
  rewrite <- PreH43.
  exact Hlo.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_10_pure_split_goal_2 :
  mpn_div_qr_1_preinv_partial_solve_wit_10_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth UINT_MOD UINT_MOD_pos l_cur nn ltac:(lia) PreH33) as [Hlo Hhi].
  change UINT_MAX with 4294967295.
  change UINT_MOD with 4294967296 in Hhi.
  rewrite <- PreH43.
  lia.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_10_pure :
  mpn_div_qr_1_preinv_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_div_qr_1_preinv_partial_solve_wit_10_pure_split_goal_1.
  - Goal_apply proof_of_mpn_div_qr_1_preinv_partial_solve_wit_10_pure_split_goal_2.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_11_pure_split_goal_1 :
  mpn_div_qr_1_preinv_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth UINT_MOD UINT_MOD_pos l_cur nn ltac:(lia) PreH33) as [Hlo Hhi].
  rewrite <- PreH43.
  exact Hlo.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_11_pure_split_goal_2 :
  mpn_div_qr_1_preinv_partial_solve_wit_11_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  pose proof (list_within_bound_Znth UINT_MOD UINT_MOD_pos l_cur nn ltac:(lia) PreH33) as [Hlo Hhi].
  change UINT_MAX with 4294967295.
  change UINT_MOD with 4294967296 in Hhi.
  rewrite <- PreH43.
  lia.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_partial_solve_wit_11_pure :
  mpn_div_qr_1_preinv_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_div_qr_1_preinv_partial_solve_wit_11_pure_split_goal_1.
  - Goal_apply proof_of_mpn_div_qr_1_preinv_partial_solve_wit_11_pure_split_goal_2.
Qed.

Lemma proof_of_mpn_div_qr_1_preinv_bare_entail_optional : mpn_div_qr_1_preinv_bare_entail_optional.
Proof.
  unfold mpn_div_qr_1_preinv_bare_entail_optional.
  intros qp0 np0 nn0 inv0 l_np d_orig qp np nn inv.
  LLM_pre_process ltac:(int_auto).
  unfold optional_q_undef.
  Split.
  - Intros_p Hnull.
    Exists qp np nn inv l_np d_orig.
    Right.
    split_pure_spatial.
    + cancel (UIntArray.full np nn l_np).
      cancel (store_div_inverse inv 1 d_orig).
      Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
      Split.
      * Intros l_q_2 qv_2.
        Intros.
        Intros.
        Intros.
        exfalso.
        unfold NULL in *.
        tauto.
      * Intros l_q_2 qv_2.
        Intros.
        Intros.
        Intros.
        Exists l_q_2 qv_2.
        unfold optional_q_full.
        Left.
        split_pure_spatial.
        -- rewrite H0, H1, H2.
           cancel (UIntArray.full np nn l_np).
           cancel (store_div_inverse inv 1 d_orig).
        -- split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    + split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
  - Intros_p Hnonnull.
    prop_apply (UIntArray_undef_full_full_base_neq qp np nn l_np ltac:(lia) ltac:(assumption)).
    Intros.
    Exists qp np nn inv l_np d_orig.
    Left.
    split_pure_spatial.
    + cancel (UIntArray.undef_full qp nn).
      cancel (UIntArray.full np nn l_np).
      cancel (store_div_inverse inv 1 d_orig).
      Intros_r retval.
    apply derivable1_wand_sepcon_adjoint.
      Split.
      * Intros l_q_2 qv_2.
        Intros.
        Intros.
        Intros.
        Exists l_q_2 qv_2.
        unfold optional_q_full.
        Right.
        split_pure_spatial.
        -- rewrite H, H0, H1, H2.
           cancel (UIntArray.full qp nn l_q_2).
           cancel (UIntArray.full np nn l_np).
           cancel (store_div_inverse inv 1 d_orig).
        -- split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
      * Intros l_q_2 qv_2.
        Intros.
        Intros.
        Intros.
        exfalso.
        unfold NULL in *.
        tauto.
    + split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
Qed.
