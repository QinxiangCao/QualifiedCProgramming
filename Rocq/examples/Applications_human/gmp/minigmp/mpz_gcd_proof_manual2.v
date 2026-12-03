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
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_gcd_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_gcd_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.


From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_gcd_proof_manual1.

Lemma proof_of_mpz_gcd_entail_wit_8_1 : mpz_gcd_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (tv_v - odd) odd.
  split_pure_spatial.
  - repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try lia; try assumption; try reflexivity.
    + replace (Zgcd (tv_v - odd) odd) with (Zgcd tu_v tv_v).
      * exact PreH18.
      * rewrite PreH11.
        rewrite gmp_gcd_mul_pow2_odd_l; try lia; try assumption.
        rewrite <- (Z.gcd_sub_diag_r odd tv_v).
        rewrite (Z.gcd_comm odd (tv_v - odd)).
        reflexivity.
    + rewrite PreH19.
      f_equal.
      rewrite PreH11.
      rewrite gmp_gcd_mul_pow2_odd_l; try lia; try assumption.
      rewrite <- (Z.gcd_sub_diag_r odd tv_v).
      rewrite (Z.gcd_comm odd (tv_v - odd)).
      reflexivity.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_8_2 : mpz_gcd_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (odd - tv_v) tv_v.
  split_pure_spatial.
  - repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try lia; try assumption; try reflexivity.
    + replace (Zgcd (odd - tv_v) tv_v) with (Zgcd tu_v tv_v).
      * exact PreH18.
      * rewrite PreH11.
        rewrite gmp_gcd_mul_pow2_odd_l; try lia; try assumption.
        rewrite Z.gcd_comm.
        rewrite <- (Z.gcd_sub_diag_r tv_v odd).
        rewrite (Z.gcd_comm tv_v (odd - tv_v)).
        reflexivity.
    + rewrite PreH19.
      f_equal.
      rewrite PreH11.
      rewrite gmp_gcd_mul_pow2_odd_l; try lia; try assumption.
      rewrite Z.gcd_comm.
      rewrite <- (Z.gcd_sub_diag_r tv_v odd).
      rewrite (Z.gcd_comm tv_v (odd - tv_v)).
      reflexivity.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_9_1 : mpz_gcd_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (mpd_store_Z_compact_read0_to_mpd_store_Z_compact ptr (Zabs rv) (Zabs size_3) cap_3).
  rewrite PreH1.
  change (Zabs 0) with 0.
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs rv)).
  Intros.
  assert (Hrv0 : rv = 0) by lia.
  assert (Hgcd_final : Zgcd zu zv = 2 ^ retval_3 * odd).
  {
    unfold mpz_div_qr_math in PreH4.
    destruct PreH4 as [Hmath | [Hmath | Hmath]].
    - destruct Hmath as [Hd [Hmode [Hdiv [Hrem Hsign]]]].
      rewrite Z.gcd_comm.
      rewrite (gmp_gcd_make_odd_tdiv_left_ge zv zu odd_2 odd qv rv retval_4 retval_3); try lia; try assumption.
      subst rv.
      rewrite Z.gcd_0_l.
      rewrite Z.abs_eq by lia.
      ring.
    - unfold mpz_div_qr_math_floor, GMP_DIV_FLOOR, GMP_DIV_TRUNC in Hmath; lia.
    - unfold mpz_div_qr_math_ceil, GMP_DIV_CEIL, GMP_DIV_TRUNC in Hmath; lia.
  }
  assert (Hfit : mpz_mul_2exp_fits odd retval_3).
  {
    eapply (mpz_one_limb_headroom_mul_2exp_fits odd retval_3 (Zgcd zu zv)).
    - lia.
    - lia.
    - rewrite Hgcd_final. ring.
    - exact PreH23.
  }
  assert (Hgcd_post : Zgcd zu zv = odd * 2 ^ retval_3) by (rewrite Hgcd_final; ring).
  subst rv.
  Exists odd 0 old.
  split_pure_spatial.
  - cancel (store_Z g odd).
    cancel (store_Z retval_2 old).
    cancel (store_Z u zu).
    cancel (store_Z v zv).
    unfold store_Z at 1.
    Exists ptr 0 cap_3.
    split_pure_spatial.
    + cancel (mpd_store_Z_compact UINT_MOD ptr (Zabs 0) 0).
      cancel (UIntArray.undef_seg ptr 0 cap_3).
      cancel (&(retval # "__mpz_struct" ->ₛ "_mp_size") # Int |-> 0).
      cancel (&(retval # "__mpz_struct" ->ₛ "_mp_alloc") # Int |-> cap_3).
      cancel (&(retval # "__mpz_struct" ->ₛ "_mp_d") # Ptr |-> ptr).
    + repeat split_pures; dump_pre_spatial;
        try lia; try apply same_sign_refl.
  - repeat split_pures; dump_pre_spatial;
      try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_9_2 : mpz_gcd_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  change (Zabs 0) with 0.
  sep_apply (mpd_store_Z_compact_read0_to_mpd_store_Z_compact ptr (Zabs rv) 0 cap_3).
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs rv)).
  Intros.
  assert (Hrv0 : rv = 0) by lia.
  assert (Hgcd_final : Zgcd zu zv = 2 ^ retval_4 * odd).
  {
    unfold mpz_div_qr_math in PreH4.
    destruct PreH4 as [Hmath | [Hmath | Hmath]].
    - destruct Hmath as [Hd [Hmode [Hdiv [Hrem Hsign]]]].
      rewrite Z.gcd_comm.
      rewrite (gmp_gcd_make_odd_tdiv_right_ge zv zu odd_2 odd qv rv retval_4 retval_3); try lia; try assumption.
      subst rv.
      rewrite Z.gcd_0_l.
      rewrite Z.abs_eq by lia.
      ring.
    - unfold mpz_div_qr_math_floor, GMP_DIV_FLOOR, GMP_DIV_TRUNC in Hmath; lia.
    - unfold mpz_div_qr_math_ceil, GMP_DIV_CEIL, GMP_DIV_TRUNC in Hmath; lia.
  }
  assert (Hfit : mpz_mul_2exp_fits odd retval_4).
  {
    eapply (mpz_one_limb_headroom_mul_2exp_fits odd retval_4 (Zgcd zu zv)).
    - lia.
    - lia.
    - rewrite Hgcd_final. ring.
    - exact PreH23.
  }
  subst rv.
  Exists odd 0 old.
  split_pure_spatial.
  - cancel (store_Z g odd).
    cancel (store_Z retval_2 old).
    cancel (store_Z u zu).
    cancel (store_Z v zv).
    unfold store_Z at 1.
    Exists ptr 0 cap_3.
    split_pure_spatial.
    + cancel (mpd_store_Z_compact UINT_MOD ptr (Zabs 0) 0).
      cancel (UIntArray.undef_seg ptr 0 cap_3).
      cancel (&(retval # "__mpz_struct" ->ₛ "_mp_size") # Int |-> 0).
      cancel (&(retval # "__mpz_struct" ->ₛ "_mp_alloc") # Int |-> cap_3).
      cancel (&(retval # "__mpz_struct" ->ₛ "_mp_d") # Ptr |-> ptr).
    + repeat split_pures; dump_pre_spatial;
        try lia; try apply same_sign_refl.
  - repeat split_pures; dump_pre_spatial;
      try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_9_3 : mpz_gcd_entail_wit_9_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH1.
  change (Zabs 0) with 0.
  sep_apply (mpd_store_Z_compact_read0_to_mpd_store_Z_compact ptr (Zabs rv) 0 cap_3).
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs rv)).
  Intros.
  assert (Hrv0 : rv = 0) by lia.
  assert (Hgcd_final : Zgcd zu zv = 2 ^ retval_3 * odd_2).
  {
    unfold mpz_div_qr_math in PreH4.
    destruct PreH4 as [Hmath | [Hmath | Hmath]].
    - destruct Hmath as [Hd [Hmode [Hdiv [Hrem Hsign]]]].
      rewrite (gmp_gcd_make_odd_tdiv_right_ge zu zv odd odd_2 qv rv retval_3 retval_4); try lia; try assumption.
      subst rv.
      rewrite Z.gcd_0_l.
      rewrite Z.abs_eq by lia.
      ring.
    - unfold mpz_div_qr_math_floor, GMP_DIV_FLOOR, GMP_DIV_TRUNC in Hmath; lia.
    - unfold mpz_div_qr_math_ceil, GMP_DIV_CEIL, GMP_DIV_TRUNC in Hmath; lia.
  }
  assert (Hfit : mpz_mul_2exp_fits odd_2 retval_3).
  {
    eapply (mpz_one_limb_headroom_mul_2exp_fits odd_2 retval_3 (Zgcd zu zv)).
    - lia.
    - lia.
    - rewrite Hgcd_final. ring.
    - exact PreH23.
  }
  subst rv.
  Exists odd_2 0 old.
  split_pure_spatial.
  - cancel (store_Z g odd_2).
    cancel (store_Z retval_2 old).
    cancel (store_Z u zu).
    cancel (store_Z v zv).
    unfold store_Z at 1.
    Exists ptr 0 cap_3.
    split_pure_spatial.
    + cancel (mpd_store_Z_compact UINT_MOD ptr (Zabs 0) 0).
      cancel (UIntArray.undef_seg ptr 0 cap_3).
      cancel (&(retval # "__mpz_struct" ->ₛ "_mp_size") # Int |-> 0).
      cancel (&(retval # "__mpz_struct" ->ₛ "_mp_alloc") # Int |-> cap_3).
      cancel (&(retval # "__mpz_struct" ->ₛ "_mp_d") # Ptr |-> ptr).
    + repeat split_pures; dump_pre_spatial;
        try lia; try apply same_sign_refl.
  - repeat split_pures; dump_pre_spatial;
      try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_9_4 : mpz_gcd_entail_wit_9_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (mpd_store_Z_compact_read0_to_mpd_store_Z_compact ptr (Zabs rv) (Zabs size_3) cap_3).
  rewrite PreH1.
  change (Zabs 0) with 0.
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs rv)).
  Intros.
  assert (Hrv0 : rv = 0) by lia.
  assert (Hgcd_final : Zgcd zu zv = 2 ^ retval_4 * odd_2).
  {
    unfold mpz_div_qr_math in PreH4.
    destruct PreH4 as [Hmath | [Hmath | Hmath]].
    - destruct Hmath as [Hd [Hmode [Hdiv [Hrem Hsign]]]].
      rewrite (gmp_gcd_make_odd_tdiv_left_ge zu zv odd odd_2 qv rv retval_3 retval_4); try lia; try assumption.
      subst rv.
      rewrite Z.gcd_0_l.
      rewrite Z.abs_eq by lia.
      ring.
    - unfold mpz_div_qr_math_floor, GMP_DIV_FLOOR, GMP_DIV_TRUNC in Hmath; lia.
    - unfold mpz_div_qr_math_ceil, GMP_DIV_CEIL, GMP_DIV_TRUNC in Hmath; lia.
  }
  assert (Hfit : mpz_mul_2exp_fits odd_2 retval_4).
  {
    eapply (mpz_one_limb_headroom_mul_2exp_fits odd_2 retval_4 (Zgcd zu zv)).
    - exact PreH12.
    - lia.
    - rewrite Hgcd_final. ring.
    - exact PreH23.
  }
  assert (Hgcd_post : Zgcd zu zv = odd_2 * 2 ^ retval_4) by (rewrite Hgcd_final; ring).
  subst rv.
  assert (Hsame_zero : same_sign 0 0) by apply same_sign_refl.
  Exists odd_2 0 old.
  split_pure_spatial.
  - normalize.
    repeat cancel.
    unfold store_Z at 1.
    Exists ptr 0 cap_3.
    split_pure_spatial.
    + change (Zabs 0) with 0.
      repeat cancel.
    + repeat split_pures; dump_pre_spatial;
        try lia; try assumption; try apply same_sign_refl.
  - repeat split_pures; dump_pre_spatial;
      try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_9_5_split_goal_1 :
  mpz_gcd_entail_wit_9_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hgcd_inner : Z.gcd tu_v tv_v = tv_v).
  {
    rewrite PreH7, <- PreH2.
    rewrite gmp_gcd_mul_pow2_odd_l; try lia; try assumption.
    rewrite Z.gcd_diag_nonneg; lia.
  }
  rewrite PreH15, Hgcd_inner; ring.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_9_5_split_goal_2 :
  mpz_gcd_entail_wit_9_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  assert (Hgcd_inner : Z.gcd tu_v tv_v = tv_v).
  {
    rewrite PreH7, <- PreH2.
    rewrite gmp_gcd_mul_pow2_odd_l; try lia; try assumption.
    rewrite Z.gcd_diag_nonneg; lia.
  }
  rewrite <- Hgcd_inner.
  exact PreH14.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_9_5 : mpz_gcd_entail_wit_9_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_gcd_entail_wit_9_5_split_goal_1.
  - Goal_apply proof_of_mpz_gcd_entail_wit_9_5_split_goal_2.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_9_6 : mpz_gcd_entail_wit_9_6.
Proof.
  LLM_pre_process ltac:(int_auto).
  change (0 - 0) with 0 in PreH2.
  assert (Htv_head : Znth 0 (sublist 0 1 vdata) 0 = tv_val).
  {
    rewrite Znth_sublist by lia.
    exact PreH18.
  }
  rewrite Htv_head in PreH2.
  assert (Hgpos : Zgcd (Znth 0 (sublist 0 1 (mpd_read0_data tdata)) 0) tv_val > 0).
  {
    pose proof (Z.gcd_nonneg (Znth 0 (sublist 0 1 (mpd_read0_data tdata)) 0) tv_val) as Hg_nonneg.
    assert (Zgcd (Znth 0 (sublist 0 1 (mpd_read0_data tdata)) 0) tv_val <> 0).
    {
      intros Hg0.
      pose proof Z.gcd_eq_0_r (Znth 0 (sublist 0 1 (mpd_read0_data tdata)) 0) tv_val.
      lia.
    }
    lia.
  }
  assert (False) by lia.
  contradiction.
Qed.

Lemma proof_of_mpz_gcd_entail_wit_9_7 : mpz_gcd_entail_wit_9_7.
Proof.
  LLM_pre_process ltac:(int_auto).
  change (0 - 0) with 0 in PreH2.
  assert (Ht_head : Znth 0 (sublist 0 1 (mpd_read0_data tdata)) 0 = rem).
  {
    rewrite Znth_sublist by (unfold mpd_read0_data; destruct tdata; simpl; lia).
    exact PreH17.
  }
  assert (Htv_head : Znth 0 (sublist 0 1 vdata) 0 = tv_val).
  {
    rewrite Znth_sublist by lia.
    exact PreH18.
  }
  assert (Hretval_gcd : retval = Zgcd rem tv_val).
  { rewrite PreH2, Ht_head, Htv_head. reflexivity. }
  assert (Hgcd_post : Zgcd zu zv = retval * 2 ^ gz_v).
  { rewrite PreH27, Hretval_gcd; ring. }
  assert (Hfit : mpz_mul_2exp_fits retval gz_v).
  { rewrite Hretval_gcd. exact PreH26. }
  pose proof (mpd_read0_signed_abs_same_sign rem tsize tdata
    PreH24 PreH21 PreH22 PreH19 PreH13) as [Ht_abs Ht_sign].
  prop_apply (UIntArray.undef_seg_valid vptr 1 vcap).
  Intros.
  prop_apply (UIntArray.undef_seg_valid tptr (Zmax (Zabs tsize) 1) tcap).
  Intros.
  match goal with
  | Hcap : Zmax (Zabs tsize) 1 <= tcap |- _ =>
      rename Hcap into Ht_capmax
  end.
  sep_apply (UIntArray_read0_split_to_full tptr (Zabs tsize) tdata); try lia.
  sep_apply (UIntArray_full_to_mpd_store_Z_compact_read0 tptr rem (Zabs tsize) tdata);
    try assumption; try lia.
  sep_apply (mpd_store_Z_compact_read0_to_mpd_store_Z_compact tptr rem (Zabs tsize) tcap).
  replace (sublist 0 1 vdata) with vdata.
  2:{
    rewrite <- PreH20.
    rewrite sublist_self; reflexivity.
  }
  sep_apply (UIntArray.seg_to_full vptr 0 1 vdata).
  replace (vptr + 0 * sizeof(UINT)) with vptr by lia.
  replace (1 - 0) with 1 by lia.
  sep_apply_l_atomic (UIntArray_full_to_mpd_store_Z_compact vptr 1 vdata tv_val).
  - dump_pre_spatial. exact PreH20.
  - dump_pre_spatial. exact PreH25.
  - dump_pre_spatial. exact PreH23.
  - dump_pre_spatial.
    apply (is_compact_Z_from_bounds UINT_MOD UINT_MOD_pos); [lia|].
    right. split; [lia|].
    change (1 - 1) with 0.
    change (UINT_MOD ^ 0) with 1.
    unfold UINT_MOD in *; lia.
  - assert (Hretval_range : 0 < retval <= UINT_MAX).
    { split.
      - rewrite Hretval_gcd in PreH1 |- *.
        pose proof (Z.gcd_nonneg rem tv_val).
        lia.
      - change UINT_MAX with 4294967295.
        rewrite Hretval_gcd.
        apply gmp_gcd_bound_32; assumption. }
    sep_apply (UInt_cell_to_mpd_store_Z_compact_1 gp retval Hretval_range).
    rewrite PreH5, PreH28.
    Exists retval (if Z_lt_dec tsize 0 then - rem else rem) tv_val.
    split_pure_spatial.
    + rewrite PreH8.
      cancel (store_Z u zu).
      cancel (store_Z v zv).
      unfold store_Z at 1.
      Exists g__mp_d.
      Exists 1.
      Exists (Z.max 1 gcap).
      unfold store_Z at 1.
      Exists tptr.
      Exists tsize.
      Exists tcap.
      unfold store_Z at 1.
      Exists vptr.
      Exists 1.
      Exists vcap.
      split_pure_spatial.
      * rewrite Ht_abs.
        change (Zabs 1) with 1.
        replace (Zabs tv_val) with tv_val by lia.
        replace (Zabs retval) with retval by
          (rewrite Hretval_gcd; rewrite Z.abs_eq by apply Z.gcd_nonneg; reflexivity).
        normalize.
        repeat cancel.
      * repeat split_pures; dump_pre_spatial.
        all: try assumption; try reflexivity; try lia.
        all: try solve [unfold same_sign; apply or_introl; lia].
        eapply Z.le_trans; [apply Z.le_max_l | exact Ht_capmax].
    + repeat split_pures; dump_pre_spatial;
        try lia; try assumption; try reflexivity.
Qed.

Lemma proof_of_mpz_gcd_return_wit_1_split_goal_spatial :
  mpz_gcd_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst size_2.
  change (Zabs 0) with 0.
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs zv)).
  Intros.
  assert (Hzv: zv = 0).
  { lia. }
  subst zv.
  rewrite Z.gcd_0_r.
  normalize.
  repeat cancel.
Qed.

Lemma proof_of_mpz_gcd_return_wit_1 : mpz_gcd_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_gcd_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_mpz_gcd_return_wit_2_split_goal_spatial :
  mpz_gcd_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst size.
  change (Zabs 0) with 0.
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs zu)).
  Intros.
  assert (Hzu: zu = 0).
  { lia. }
  subst zu.
  replace (Zgcd 0 zv) with (Zabs zv) by apply Z.gcd_0_l.
  normalize.
  repeat cancel.
Qed.

Lemma proof_of_mpz_gcd_return_wit_2 : mpz_gcd_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_gcd_return_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_mpz_gcd_return_wit_3_split_goal_spatial :
  mpz_gcd_return_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH5.
  cancel.
Qed.

Lemma proof_of_mpz_gcd_return_wit_3 : mpz_gcd_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_gcd_return_wit_3_split_goal_spatial.
Qed.

Lemma proof_of_mpz_gcd_partial_solve_wit_41_pure_split_goal_1 :
  mpz_gcd_partial_solve_wit_41_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (0 - 0) with 0 by lia.
  rewrite (@Znth_sublist0 Z 0 0 1 (mpd_read0_data tdata));
    [rewrite PreH34; dump_pre_spatial; exact PreH30 | lia].
Qed.

Lemma proof_of_mpz_gcd_partial_solve_wit_41_pure_split_goal_2 :
  mpz_gcd_partial_solve_wit_41_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (0 - 0) with 0 by lia.
  rewrite (@Znth_sublist0 Z 0 0 1 (mpd_read0_data tdata));
    [rewrite PreH34; dump_pre_spatial; exact PreH31 | lia].
Qed.

Lemma proof_of_mpz_gcd_partial_solve_wit_41_pure_split_goal_3 :
  mpz_gcd_partial_solve_wit_41_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (0 - 0) with 0 by lia.
  rewrite (@Znth_sublist0 Z 0 0 1 vdata);
    [rewrite PreH35; dump_pre_spatial; exact PreH32 | lia].
Qed.

Lemma proof_of_mpz_gcd_partial_solve_wit_41_pure_split_goal_4 :
  mpz_gcd_partial_solve_wit_41_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (0 - 0) with 0 by lia.
  rewrite (@Znth_sublist0 Z 0 0 1 vdata);
    [rewrite PreH35; dump_pre_spatial; exact PreH33 | lia].
Qed.

Lemma proof_of_mpz_gcd_partial_solve_wit_41_pure_split_goal_5 :
  mpz_gcd_partial_solve_wit_41_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (0 - 0) with 0 by lia.
  rewrite (@Znth_sublist0 Z 0 0 1 (mpd_read0_data tdata));
    [ | lia].
  rewrite (@Znth_sublist0 Z 0 0 1 vdata);
    [rewrite PreH34, PreH35; dump_pre_spatial; lia | lia].
Qed.

Lemma proof_of_mpz_gcd_partial_solve_wit_41_pure :
  mpz_gcd_partial_solve_wit_41_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_gcd_partial_solve_wit_41_pure_split_goal_1.
  - Goal_apply proof_of_mpz_gcd_partial_solve_wit_41_pure_split_goal_2.
  - Goal_apply proof_of_mpz_gcd_partial_solve_wit_41_pure_split_goal_3.
  - Goal_apply proof_of_mpz_gcd_partial_solve_wit_41_pure_split_goal_4.
  - Goal_apply proof_of_mpz_gcd_partial_solve_wit_41_pure_split_goal_5.
Qed.
