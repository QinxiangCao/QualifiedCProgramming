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
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_2exp_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_2exp_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.

Lemma proof_of_mpn_copyd_entail_wit_1_off_zero_split_goal_1 : mpn_copyd_entail_wit_1_off_zero_split_goal_1.
Proof. Abort.

Lemma proof_of_mpn_copyd_entail_wit_1_off_zero_split_goal_2 : mpn_copyd_entail_wit_1_off_zero_split_goal_2.
Proof. Abort.

Lemma proof_of_mpn_copyd_entail_wit_1_off_zero : mpn_copyd_entail_wit_1_off_zero.
Proof.
  left.
  LLM_pre_process ltac:(int_auto).
  split_pure_spatial.
  - rewrite PreH7.
    replace (n + 0) with n by lia.
    rewrite UIntArray.undef_seg_empty.
    apply derivable1_sepcon_emp_l.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_mpn_copyd_entail_wit_2_off_pos_split_goal_1 : mpn_copyd_entail_wit_2_off_pos_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite Zsublist_nil by lia.
  reflexivity.
Qed.

Lemma proof_of_mpn_copyd_entail_wit_2_off_pos : mpn_copyd_entail_wit_2_off_pos.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyd_entail_wit_2_off_pos_split_goal_1.
Qed.

Lemma proof_of_mpn_copyd_entail_wit_5_off_pos_split_goal_spatial : mpn_copyd_entail_wit_5_off_pos_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace k_2 with (n_3 + 1) by lia.
  replace (off + n_3 + 1) with (off + (n_3 + 1)) by lia.
  cancel.
Qed.

Lemma proof_of_mpn_copyd_entail_wit_5_off_pos : mpn_copyd_entail_wit_5_off_pos.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyd_entail_wit_5_off_pos_split_goal_spatial.
Qed.

Lemma proof_of_mpn_copyd_entail_wit_6_off_zero_split_goal_spatial : mpn_copyd_entail_wit_6_off_zero_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply (UIntArray.seg_merge_to_seg s 0 n_3 (n_3 + 1)
      (sublist 0 n_3 l) (sublist n_3 (n_3 + 1) l)
      ltac:(lia)).
  replace (sublist 0 n_3 l ++ sublist n_3 (n_3 + 1) l)
    with (sublist 0 (n_3 + 1) l).
  2: { rewrite <- (sublist_split 0 (n_3 + 1) n_3 l) by lia; reflexivity. }
  sep_apply (UIntArray.seg_merge_to_seg s 0 (n_3 + 1) n
    (sublist 0 (n_3 + 1) l) (sublist (n_3 + 1) n l)
    ltac:(lia)).
  replace (sublist 0 (n_3 + 1) l ++ sublist (n_3 + 1) n l)
    with (sublist 0 n l).
  2: { rewrite <- (sublist_split 0 n (n_3 + 1) l) by lia; reflexivity. }
  try rewrite PreH1.
  cancel.
Qed.

Lemma proof_of_mpn_copyd_entail_wit_6_off_zero : mpn_copyd_entail_wit_6_off_zero.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyd_entail_wit_6_off_zero_split_goal_spatial.
Qed.

Lemma proof_of_mpn_copyd_entail_wit_7_off_pos : mpn_copyd_entail_wit_7_off_pos.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists n (n - 1) n_2.
  split_pure_spatial.
  - sep_apply_l_atomic (UIntArray.seg_to_undef_seg s n_2 (n_2 + 1)
      (sublist n_2 (n_2 + 1) l)).
    sep_apply_l_atomic (UIntArray.undef_seg_merge_to_undef_seg s n_2
      (n_2 + 1) (off + n_2)).
    + dump_pre_spatial; lia.
    + sep_apply_l_atomic (UIntArray.seg_single d n_2
        (Znth (n_2 - n_2) (sublist n_2 (n_2 + 1) l) 0)).
      replace (Znth (n_2 - n_2) (sublist n_2 (n_2 + 1) l) 0 :: nil)
        with (sublist n_2 (n_2 + 1) l) by
        (rewrite Z.sub_diag; rewrite Znth_sublist by lia;
         replace (0 + n_2) with n_2 by lia; apply sublist_single; lia).
      sep_apply_l_atomic (UIntArray.seg_merge_to_seg d n_2 (n_2 + 1) n
        (sublist n_2 (n_2 + 1) l) (sublist (n_2 + 1) n l)).
      * dump_pre_spatial; lia.
      * replace (sublist n_2 (n_2 + 1) l ++ sublist (n_2 + 1) n l)
          with (sublist n_2 n l) by
          (rewrite <- (sublist_split n_2 n (n_2 + 1) l) by lia; reflexivity).
        cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_mpn_copyd_return_wit_1_off_zero_split_goal_spatial : mpn_copyd_return_wit_1_off_zero_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  rewrite PreH12.
  rewrite UIntArray.undef_seg_empty.
  cancel.
Qed.

Lemma proof_of_mpn_copyd_return_wit_1_off_zero : mpn_copyd_return_wit_1_off_zero.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyd_return_wit_1_off_zero_split_goal_spatial.
Qed.

Lemma proof_of_mpn_copyd_return_wit_2_off_pos_split_goal_spatial : mpn_copyd_return_wit_2_off_pos_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace k_2 with 0 by lia.
  replace (off + 0) with off by lia.
  rewrite Zsublist_nil by lia.
  rewrite UIntArray.seg_empty.
  LLM_pre_process ltac:(int_auto); cancel.
Qed.

Lemma proof_of_mpn_copyd_return_wit_2_off_pos : mpn_copyd_return_wit_2_off_pos.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyd_return_wit_2_off_pos_split_goal_spatial.
Qed.

Lemma proof_of_mpn_copyd_which_implies_wit_1_split_goal_spatial : mpn_copyd_which_implies_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (UIntArray.full_Zlength s n l).
  Intros.
  sep_apply_l_atomic (UIntArray.full_to_seg s n l).
  replace (sublist 0 n l) with l.
  2: { symmetry; apply sublist_self; lia. }
  cancel.
Qed.

Lemma proof_of_mpn_copyd_which_implies_wit_1 : mpn_copyd_which_implies_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyd_which_implies_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_mpn_copyd_which_implies_wit_2_split_goal_spatial : mpn_copyd_which_implies_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply_l_atomic (UIntArray.seg_split_to_seg s 0 n_2 n
    (sublist 0 n l)).
  - dump_pre_spatial; lia.
  - rewrite Zsublist_Zsublist by lia.
    rewrite Zsublist_Zsublist by lia.
    replace (0 + 0) with 0 by lia.
    replace (n_2 - 0 + 0) with n_2 by lia.
    replace (n - 0 + 0) with n by lia.
    sep_apply_l_atomic (UIntArray.seg_split_to_seg s n_2 (n_2 + 1) n
      (sublist n_2 n l)).
    + dump_pre_spatial; lia.
    + rewrite Zsublist_Zsublist by lia.
      rewrite Zsublist_Zsublist by lia.
      replace (0 + n_2) with n_2 by lia.
      replace (n_2 + 1 - n_2 + n_2) with (n_2 + 1) by lia.
      replace (n - n_2 + n_2) with n by lia.
      cancel.
Qed.

Lemma proof_of_mpn_copyd_which_implies_wit_2 : mpn_copyd_which_implies_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpn_copyd_which_implies_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_mpn_copyd_which_implies_wit_3_split_goal_1 : mpn_copyd_which_implies_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  rewrite <- (sublist_split 0 (n_2 + 1) n_2 l) by lia.
  reflexivity.
Qed.

Lemma proof_of_mpn_copyd_which_implies_wit_3_split_goal_2 : mpn_copyd_which_implies_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  dump_pre_spatial.
  rewrite Zlength_sublist by lia.
  lia.
Qed.

Lemma proof_of_mpn_copyd_which_implies_wit_3_split_goal_spatial : mpn_copyd_which_implies_wit_3_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst d.
  sep_apply_l_atomic (UIntArray.undef_seg_split_to_undef_seg s (n_2 + 1)
    (off + n_2) ((off + n_2) + 1)).
  - dump_pre_spatial; lia.
  - replace (off + n_2 + 1) with (off + (n_2 + 1)) by lia.
    rewrite (UIntArray.undef_seg_shift s off n_2 (n_2 + 1)).
    cancel.
Qed.

Lemma proof_of_mpn_copyd_which_implies_wit_3 : mpn_copyd_which_implies_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpn_copyd_which_implies_wit_3_split_goal_spatial.
  - Goal_apply proof_of_mpn_copyd_which_implies_wit_3_split_goal_1.
  - Goal_apply proof_of_mpn_copyd_which_implies_wit_3_split_goal_2.
Qed.

Lemma proof_of_mpn_zero_entail_wit_1 : mpn_zero_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (@nil Z).
  replace (n - 1 + 1) with n by lia.
  rewrite UIntArray.seg_empty.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; try rewrite Zlength_nil; try lia; auto.
Qed.

Lemma proof_of_mpn_zero_entail_wit_2 : mpn_zero_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists (0 :: l_done).
  replace (n_2 - 1 + 1) with n_2 by lia.
  split_pure_spatial.
  - sep_apply_l_atomic (UIntArray.seg_single rp n_2 0).
    sep_apply_l_atomic (UIntArray.seg_merge_to_seg rp n_2 (n_2 + 1) n
      (0 :: nil) l_done).
    + dump_pre_spatial; lia.
    + simpl.
      cancel.
  - split_pures; dump_pre_spatial; simpl; try lia; auto.
    + rewrite Zlength_cons.
      lia.
    + split.
      * unfold UINT_MOD; lia.
      * assumption.
    + rewrite list_to_Z_cons.
      lia.
Qed.

Lemma proof_of_mpn_zero_return_wit_1 : mpn_zero_return_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  Exists l_done.
  replace (n_2 + 1) with 0 by lia.
  rewrite UIntArray.undef_seg_empty.
  split_pure_spatial.
  - sep_apply_l_atomic (UIntArray.seg_to_full rp 0 n l_done).
    replace (rp + 0 * sizeof(UINT)) with rp by lia.
    replace (n - 0) with n by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_mpz_mul_2exp_safety_wit_7_split_goal_1 : mpz_mul_2exp_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z) (Zabs size)).
  Intros_p Hcompact.
  assert (Hz_nonzero : z <> 0).
  {
    intro Hz.
    subst z.
    rewrite Z.abs_0 in Hcompact.
    pose proof (is_compact_Z_size_pos_value_pos 0 (Zabs size) Hcompact ltac:(lia)).
    lia.
  }
  unfold mpz_mul_2exp_fits in PreH6.
  pose proof (PreH6 (Zabs size) Hz_nonzero Hcompact) as Hfits.
  assert (Hquot : bits ÷ 32 = bits / 32).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hbits_div_nonneg : 0 <= bits ÷ 32).
  { apply Z.quot_pos; lia. }
  destruct (Z.eq_dec (bits % 32) 0) as [Hrem0 | Hremnz].
  {
    rewrite Hrem0 in PreH1.
    change (unsigned_last_nbits 0 32) with 0 in PreH1.
    lia.
  }
  assert (Hbits_div_range : - 2 ^ (32 - 1) <= bits ÷ 32 < 2 ^ (32 - 1)).
  {
    change (2 ^ (32 - 1)) with 2147483648.
    pose proof (Z.abs_nonneg size).
    destruct (Z.eq_dec (bits % 32) 0); [congruence | lia].
  }
  rewrite (signed_last_nbits_eq (bits ÷ 32) 32 ltac:(lia) Hbits_div_range).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_mpz_mul_2exp_safety_wit_7_split_goal_2 : mpz_mul_2exp_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z) (Zabs size)).
  Intros_p Hcompact.
  assert (Hz_nonzero : z <> 0).
  {
    intro Hz.
    subst z.
    rewrite Z.abs_0 in Hcompact.
    pose proof (is_compact_Z_size_pos_value_pos 0 (Zabs size) Hcompact ltac:(lia)).
    lia.
  }
  unfold mpz_mul_2exp_fits in PreH6.
  pose proof (PreH6 (Zabs size) Hz_nonzero Hcompact) as Hfits.
  assert (Hquot : bits ÷ 32 = bits / 32).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hbits_div_nonneg : 0 <= bits ÷ 32).
  { apply Z.quot_pos; lia. }
  destruct (Z.eq_dec (bits % 32) 0) as [Hrem0 | Hremnz].
  {
    rewrite Hrem0 in PreH1.
    change (unsigned_last_nbits 0 32) with 0 in PreH1.
    lia.
  }
  assert (Hbits_div_range : - 2 ^ (32 - 1) <= bits ÷ 32 < 2 ^ (32 - 1)).
  {
    change (2 ^ (32 - 1)) with 2147483648.
    pose proof (Z.abs_nonneg size).
    destruct (Z.eq_dec (bits % 32) 0); [congruence | lia].
  }
  rewrite (signed_last_nbits_eq (bits ÷ 32) 32 ltac:(lia) Hbits_div_range).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_mpz_mul_2exp_safety_wit_7 : mpz_mul_2exp_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_2exp_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_mpz_mul_2exp_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_2exp_safety_wit_8_split_goal_1 : mpz_mul_2exp_safety_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z) (Zabs size)).
  Intros_p Hcompact.
  assert (Hz_nonzero : z <> 0).
  {
    intro Hz.
    subst z.
    rewrite Z.abs_0 in Hcompact.
    pose proof (is_compact_Z_size_pos_value_pos 0 (Zabs size) Hcompact ltac:(lia)).
    lia.
  }
  unfold mpz_mul_2exp_fits in PreH6.
  pose proof (PreH6 (Zabs size) Hz_nonzero Hcompact) as Hfits.
  assert (Hquot : bits ÷ 32 = bits / 32).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hbits_div_nonneg : 0 <= bits ÷ 32).
  { apply Z.quot_pos; lia. }
  assert (Hrem_range : 0 <= bits % 32 < 32).
  { apply Z.rem_bound_pos; lia. }
  assert (Hunsigned : unsigned_last_nbits (bits % 32) 32 = bits % 32).
  { apply unsigned_last_nbits_eq. change (2 ^ 32) with 4294967296. lia. }
  destruct (Z.eq_dec (bits % 32) 0) as [Hrem0 | Hremnz].
  2: { rewrite Hunsigned in PreH1; lia. }
  assert (Hbits_div_range : - 2 ^ (32 - 1) <= bits ÷ 32 < 2 ^ (32 - 1)).
  {
    change (2 ^ (32 - 1)) with 2147483648.
    pose proof (Z.abs_nonneg size).
    destruct (Z.eq_dec (bits % 32) 0); [lia | congruence].
  }
  rewrite (signed_last_nbits_eq (bits ÷ 32) 32 ltac:(lia) Hbits_div_range).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_mpz_mul_2exp_safety_wit_8_split_goal_2 : mpz_mul_2exp_safety_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z) (Zabs size)).
  Intros_p Hcompact.
  assert (Hz_nonzero : z <> 0).
  {
    intro Hz.
    subst z.
    rewrite Z.abs_0 in Hcompact.
    pose proof (is_compact_Z_size_pos_value_pos 0 (Zabs size) Hcompact ltac:(lia)).
    lia.
  }
  unfold mpz_mul_2exp_fits in PreH6.
  pose proof (PreH6 (Zabs size) Hz_nonzero Hcompact) as Hfits.
  assert (Hquot : bits ÷ 32 = bits / 32).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hbits_div_nonneg : 0 <= bits ÷ 32).
  { apply Z.quot_pos; lia. }
  assert (Hrem_range : 0 <= bits % 32 < 32).
  { apply Z.rem_bound_pos; lia. }
  assert (Hunsigned : unsigned_last_nbits (bits % 32) 32 = bits % 32).
  { apply unsigned_last_nbits_eq. change (2 ^ 32) with 4294967296. lia. }
  destruct (Z.eq_dec (bits % 32) 0) as [Hrem0 | Hremnz].
  2: { rewrite Hunsigned in PreH1; lia. }
  assert (Hbits_div_range : - 2 ^ (32 - 1) <= bits ÷ 32 < 2 ^ (32 - 1)).
  {
    change (2 ^ (32 - 1)) with 2147483648.
    pose proof (Z.abs_nonneg size).
    destruct (Z.eq_dec (bits % 32) 0); [lia | congruence].
  }
  rewrite (signed_last_nbits_eq (bits ÷ 32) 32 ltac:(lia) Hbits_div_range).
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_mpz_mul_2exp_safety_wit_8 : mpz_mul_2exp_safety_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_2exp_safety_wit_8_split_goal_1.
  - Goal_apply proof_of_mpz_mul_2exp_safety_wit_8_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_2exp_safety_wit_9_split_goal_1 : mpz_mul_2exp_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z) (Zabs size)).
  Intros_p Hcompact.
  assert (Hz_nonzero : z <> 0).
  {
    intro Hz.
    subst z.
    rewrite Z.abs_0 in Hcompact.
    pose proof (is_compact_Z_size_pos_value_pos 0 (Zabs size) Hcompact ltac:(lia)).
    lia.
  }
  unfold mpz_mul_2exp_fits in PreH5.
  pose proof (PreH5 (Zabs size) Hz_nonzero Hcompact) as Hfits.
  assert (Hquot : bits ÷ 32 = bits / 32).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hbits_div_nonneg : 0 <= bits ÷ 32).
  { apply Z.quot_pos; lia. }
  assert (Hbits_div_range : - 2 ^ (32 - 1) <= bits ÷ 32 < 2 ^ (32 - 1)).
  {
    change (2 ^ (32 - 1)) with 2147483648.
    pose proof (Z.abs_nonneg size).
    destruct (Z.eq_dec (bits % 32) 0); lia.
  }
  destruct (Z.eq_dec (bits % 32) 0) as [Hrem0 | Hremnz];
    rewrite (signed_last_nbits_eq (bits ÷ 32) 32 ltac:(lia) Hbits_div_range);
    dump_pre_spatial;
    lia.
Qed.

Lemma proof_of_mpz_mul_2exp_safety_wit_9_split_goal_2 : mpz_mul_2exp_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z) (Zabs size)).
  Intros_p Hcompact.
  assert (Hz_nonzero : z <> 0).
  {
    intro Hz.
    subst z.
    rewrite Z.abs_0 in Hcompact.
    pose proof (is_compact_Z_size_pos_value_pos 0 (Zabs size) Hcompact ltac:(lia)).
    lia.
  }
  unfold mpz_mul_2exp_fits in PreH5.
  pose proof (PreH5 (Zabs size) Hz_nonzero Hcompact) as Hfits.
  assert (Hquot : bits ÷ 32 = bits / 32).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hbits_div_nonneg : 0 <= bits ÷ 32).
  { apply Z.quot_pos; lia. }
  assert (Hbits_div_range : - 2 ^ (32 - 1) <= bits ÷ 32 < 2 ^ (32 - 1)).
  {
    change (2 ^ (32 - 1)) with 2147483648.
    pose proof (Z.abs_nonneg size).
    destruct (Z.eq_dec (bits % 32) 0); lia.
  }
  destruct (Z.eq_dec (bits % 32) 0) as [Hrem0 | Hremnz];
    rewrite (signed_last_nbits_eq (bits ÷ 32) 32 ltac:(lia) Hbits_div_range);
    dump_pre_spatial;
    lia.
Qed.

Lemma proof_of_mpz_mul_2exp_safety_wit_9 : mpz_mul_2exp_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_2exp_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_mpz_mul_2exp_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_2exp_entail_wit_1 : mpz_mul_2exp_entail_wit_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_Z.
  Intros ptr size cap.
  subst r.
  Exists ptr size cap.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_2exp_entail_wit_2 : mpz_mul_2exp_entail_wit_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros l.
  destruct H as [Hlval [Hlast Hwithin]].
  assert (Hcompact : is_compact_Z UINT_MOD (Zabs z) (Zabs size)).
  { exists l; repeat split; auto. }
  assert (Hz_nonzero : z <> 0).
  {
    intro Hz.
    subst z.
    rewrite Z.abs_0 in Hcompact.
    pose proof (is_compact_Z_size_pos_value_pos 0 (Zabs size) Hcompact ltac:(lia)).
    lia.
  }
  unfold mpz_mul_2exp_fits in PreH9.
  pose proof (PreH9 (Zabs size) Hz_nonzero Hcompact) as Hfits.
  assert (Hquot : bits ÷ 32 = bits / 32).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hbits_div_nonneg : 0 <= bits ÷ 32).
  { apply Z.quot_pos; lia. }
  assert (Hrem_range : 0 <= bits % 32 < 32).
  { apply Z.rem_bound_pos; lia. }
  assert (Hunsigned : unsigned_last_nbits (bits % 32) 32 = bits % 32).
  { apply unsigned_last_nbits_eq. change (2 ^ 32) with 4294967296. lia. }
  destruct (Z.eq_dec (bits % 32) 0) as [Hrem0 | Hremnz].
  {
    rewrite Hrem0 in PreH1.
    change (unsigned_last_nbits 0 32) with 0 in PreH1.
    lia.
  }
  assert (Hbits_div_range : - 2 ^ (32 - 1) <= bits ÷ 32 < 2 ^ (32 - 1)).
  {
    change (2 ^ (32 - 1)) with 2147483648.
    pose proof (Z.abs_nonneg size).
    destruct (Z.eq_dec (bits % 32) 0); [congruence | lia].
  }
  assert (Hsigned : signed_last_nbits (bits ÷ 32) 32 = bits ÷ 32).
  { apply signed_last_nbits_eq; [lia | exact Hbits_div_range]. }
  assert (Hretval_abs : retval = Zabs size) by lia.
  assert (Hlen_ret : Zlength l = retval) by lia.
  assert (Hretval_pos : retval > 0) by lia.
  assert (Hcap : Zabs size <= cap) by lia.
  rewrite Hsigned in *.
  rewrite Hunsigned in *.
  replace (Zabs size) with retval by lia.
  replace (Zlength l) with retval by lia.
  sep_apply_l_atomic (UIntArray.undef_seg_split_to_undef_seg retval_2 retval
    (retval + (bits ÷ 32))
    (Z.max (retval + (bits ÷ 32) + 1) cap)).
  - dump_pre_spatial; lia.
  -
  assert (Hfits_pred : mpz_mul_2exp_fits z bits).
  {
    unfold mpz_mul_2exp_fits.
    intros sz Hnz Hcomp.
    destruct (Z.eq_dec (bits % 32) 0); [congruence | auto].
  }
  subst r.
  subst z__mp_alloc.
  Exists l size cap (Z.max (retval + (bits ÷ 32) + 1) cap) retval_2.
  split_pure_spatial.
  + repeat cancel.
  + repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_2exp_entail_wit_3 : mpz_mul_2exp_entail_wit_3.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst u__mp_alloc u__mp_d.
  sep_apply_l_atomic (UIntArray.undef_seg_split_to_undef_seg rp (un + limbs) rn
    (Z.max rn cap)).
  - dump_pre_spatial; lia.
  -
  Exists l l_out size cap (Z.max rn cap) rp.
  split_pure_spatial.
  + repeat cancel.
  + repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_2exp_entail_wit_4 : mpz_mul_2exp_entail_wit_4.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros l.
  destruct H as [Hlval [Hlast Hwithin]].
  assert (Hcompact : is_compact_Z UINT_MOD (Zabs z) (Zabs size)).
  { exists l; repeat split; auto. }
  assert (Hz_nonzero : z <> 0).
  {
    intro Hz.
    subst z.
    rewrite Z.abs_0 in Hcompact.
    pose proof (is_compact_Z_size_pos_value_pos 0 (Zabs size) Hcompact ltac:(lia)).
    lia.
  }
  unfold mpz_mul_2exp_fits in PreH9.
  pose proof (PreH9 (Zabs size) Hz_nonzero Hcompact) as Hfits.
  assert (Hquot : bits ÷ 32 = bits / 32).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hbits_div_nonneg : 0 <= bits ÷ 32).
  { apply Z.quot_pos; lia. }
  assert (Hrem_range : 0 <= bits % 32 < 32).
  { apply Z.rem_bound_pos; lia. }
  assert (Hunsigned : unsigned_last_nbits (bits % 32) 32 = bits % 32).
  { apply unsigned_last_nbits_eq. change (2 ^ 32) with 4294967296. lia. }
  assert (Hshift_zero : unsigned_last_nbits (bits % 32) 32 = 0) by lia.
  assert (Hrem0 : bits % 32 = 0) by (rewrite Hunsigned in Hshift_zero; lia).
  assert (Hbits_div_range : - 2 ^ (32 - 1) <= bits ÷ 32 < 2 ^ (32 - 1)).
  {
    change (2 ^ (32 - 1)) with 2147483648.
    pose proof (Z.abs_nonneg size).
    destruct (Z.eq_dec (bits % 32) 0); [lia | congruence].
  }
  assert (Hsigned : signed_last_nbits (bits ÷ 32) 32 = bits ÷ 32).
  { apply signed_last_nbits_eq; [lia | exact Hbits_div_range]. }
  assert (Hretval_abs : retval = Zabs size) by lia.
  assert (Hlen_ret : Zlength l = retval) by lia.
  assert (Hretval_pos : retval > 0) by lia.
  assert (Hcap : Zabs size <= cap) by lia.
  rewrite Hsigned in *.
  rewrite Hunsigned in *.
  replace (Zabs size) with retval by lia.
  replace (Zlength l) with retval by lia.
  sep_apply_l_atomic (UIntArray.undef_seg_split_to_undef_seg retval_2 retval
    (retval + (bits ÷ 32))
    (Z.max (retval + (bits ÷ 32) + 0) cap)).
  - dump_pre_spatial; lia.
  -
  assert (Hfits_pred : mpz_mul_2exp_fits z bits).
  {
    unfold mpz_mul_2exp_fits.
    intros sz Hnz Hcomp.
    destruct (Z.eq_dec (bits % 32) 0); [auto | congruence].
  }
  assert (Hrn_bound : retval + bits ÷ 32 <= INT_MAX).
  {
    change INT_MAX with 2147483647.
    destruct (Z.eq_dec (bits % 32) 0); [lia | congruence].
  }
  subst r.
  subst z__mp_alloc.
  Exists l size cap (Z.max (retval + (bits ÷ 32) + 0) cap) retval_2.
  split_pure_spatial.
  + repeat cancel.
  + repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_mul_2exp_entail_wit_5 : mpz_mul_2exp_entail_wit_5.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst u__mp_alloc u__mp_d.
  Exists l size cap (Z.max rn cap) rp.
  rewrite (sublist_self l un) by lia.
  split_pure_spatial.
  - repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.
