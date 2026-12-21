From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_sub_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_sub_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_sub_c_program.

Lemma proof_of_mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_1 : mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_2 : mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_3 : mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_4 : mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_5 : mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_5.
Proof. Abort.

Lemma proof_of_mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_6 : mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_6.
Proof. Abort.

Lemma proof_of_mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_7 : mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_7.
Proof. Abort.

Lemma proof_of_mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_8 : mpz_abs_sub_entail_wit_1_r_eq_a_split_goal_8.
Proof. Abort.

Lemma proof_of_mpz_abs_sub_entail_wit_1_r_eq_a : mpz_abs_sub_entail_wit_1_r_eq_a.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_Z.
  Intros rptr rsize rcap bptr bsize bcap.
  Exists rptr rsize rcap bptr bsize bcap.
  LLM_pre_process ltac:(int_auto).
  prop_apply (store_int_range (&(a # struct "__mpz_struct" ->ₛ "_mp_size")) rsize).
  Intros.
  prop_apply (store_int_range (&(a # struct "__mpz_struct" ->ₛ "_mp_alloc")) rcap).
  Intros.
  prop_apply (store_int_range (&(b # struct "__mpz_struct" ->ₛ "_mp_size")) bsize).
  Intros.
  prop_apply (store_int_range (&(b # struct "__mpz_struct" ->ₛ "_mp_alloc")) bcap).
  Intros.
  match goal with
  | H : Int.min_signed <= rsize <= Int.max_signed |- _ =>
      change Int.min_signed with (-2147483648) in H;
      change Int.max_signed with 2147483647 in H
  end.
  match goal with
  | H : Int.min_signed <= rcap <= Int.max_signed |- _ =>
      change Int.min_signed with (-2147483648) in H;
      change Int.max_signed with 2147483647 in H
  end.
  match goal with
  | H : Int.min_signed <= bsize <= Int.max_signed |- _ =>
      change Int.min_signed with (-2147483648) in H;
      change Int.max_signed with 2147483647 in H
  end.
  match goal with
  | H : Int.min_signed <= bcap <= Int.max_signed |- _ =>
      change Int.min_signed with (-2147483648) in H;
      change Int.max_signed with 2147483647 in H
  end.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_2_r_eq_a_split_goal_spatial : mpz_abs_sub_entail_wit_2_r_eq_a_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst r.
  replace retval with (Zabs rsize) by lia.
  normalize.
  repeat cancel.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_2_r_eq_a : mpz_abs_sub_entail_wit_2_r_eq_a.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_entail_wit_2_r_eq_a_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_3_r_eq_a_split_goal_1 : mpz_abs_sub_entail_wit_3_r_eq_a_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_abs_sub_entail_wit_3_r_eq_a : mpz_abs_sub_entail_wit_3_r_eq_a.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (store_int_range (&(b # struct "__mpz_struct" ->ₛ "_mp_alloc")) bcap).
  Intros.
  prop_apply (store_int_range (&(b # struct "__mpz_struct" ->ₛ "_mp_size")) bsize).
  Intros.
  prop_apply (store_int_range (&( "cmp")) cmp).
  Intros.
  prop_apply (store_int_range (&( "an")) an).
  Intros.
  prop_apply (store_int_range (&( "bn")) bn).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z rptr (Zabs za) (Zabs rsize)).
  Intros.
  match goal with
  | Hc : is_compact_Z UINT_MOD (Zabs za) (Zabs rsize) |- _ =>
      pose proof (is_compact_Z_positive_size (Zabs za) (Zabs rsize) Hc
        ltac:(pose proof (Z.abs_nonneg zb); lia))
  end.
  prop_apply (mpd_store_Z_compact_range UINT_MOD rptr (Zabs za) (Zabs rsize)).
  Intros.
  prop_apply (mpd_store_Z_compact_range UINT_MOD bptr (Zabs zb) bn).
  Intros.
  change (Int.max_unsigned / 4 + 1) with 1073741824 in *.
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *.
  split_pure_spatial.
  - normalize; repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.


Lemma proof_of_mpz_abs_sub_entail_wit_4_r_eq_a_split_goal_1 : mpz_abs_sub_entail_wit_4_r_eq_a_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_4_r_eq_a : mpz_abs_sub_entail_wit_4_r_eq_a.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_entail_wit_4_r_eq_a_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_6_non_alias_split_goal_1 : mpz_abs_sub_entail_wit_6_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial; pose proof (Z.abs_nonneg size); lia.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_6_non_alias : mpz_abs_sub_entail_wit_6_non_alias.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_entail_wit_6_non_alias_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_7_non_alias : mpz_abs_sub_entail_wit_7_non_alias.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z a__mp_d (Zabs n) an).
  Intros_p Hsource.
  assert (Hsize_pos : an > 0).
  { apply (is_compact_Z_positive_size (Zabs n)); try assumption; lia. }
  replace (Z.max an 1) with an by lia.
  sep_apply (mpd_store_Z_compact_undef_tail_to_undef_split
    retval (Zabs l) (Zabs rsize) an (Z.max an rcap)); try lia.
  Intros_p Hcompact.
  Exists rsize rcap b__mp_size b__mp_alloc a__mp_size a__mp_alloc
    z__mp_alloc retval a__mp_d b__mp_d.
  split_pure_spatial.
  - cancel (UIntArray.undef_full retval an).
    cancel (UIntArray.undef_seg retval an (Z.max an rcap)).
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.


Lemma proof_of_mpz_abs_sub_entail_wit_8_r_eq_a : mpz_abs_sub_entail_wit_8_r_eq_a.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst a.
  Exists z__mp_alloc.
  replace an with (Zabs rsize) by lia.
  replace z__mp_alloc with (Z.max (Zabs rsize) rcap) by lia.
  split_pure_spatial.
  - normalize; repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_9_r_eq_a_split_goal_spatial : mpz_abs_sub_entail_wit_9_r_eq_a_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst r.
  replace retval with (Zabs rsize) by lia.
  normalize.
  repeat cancel.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_9_r_eq_a : mpz_abs_sub_entail_wit_9_r_eq_a.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_entail_wit_9_r_eq_a_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_10_r_eq_a_split_goal_1 : mpz_abs_sub_entail_wit_10_r_eq_a_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_abs_sub_entail_wit_10_r_eq_a : mpz_abs_sub_entail_wit_10_r_eq_a.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (store_int_range (&(b # struct "__mpz_struct" ->ₛ "_mp_alloc")) bcap).
  Intros.
  prop_apply (store_int_range (&(b # struct "__mpz_struct" ->ₛ "_mp_size")) bsize).
  Intros.
  prop_apply (store_int_range (&( "cmp")) cmp).
  Intros.
  prop_apply (store_int_range (&( "an")) an).
  Intros.
  prop_apply (store_int_range (&( "bn")) bn).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z bptr (Zabs zb) bn).
  Intros.
  match goal with
  | Hc : is_compact_Z UINT_MOD (Zabs zb) bn |- _ =>
      pose proof (is_compact_Z_positive_size (Zabs zb) bn Hc
        ltac:(pose proof (Z.abs_nonneg za); lia))
  end.
  prop_apply (mpd_store_Z_compact_range UINT_MOD rptr (Zabs za) (Zabs rsize)).
  Intros.
  prop_apply (mpd_store_Z_compact_range UINT_MOD bptr (Zabs zb) bn).
  Intros.
  change (Int.max_unsigned / 4 + 1) with 1073741824 in *.
  change Int.min_signed with (-2147483648) in *.
  change Int.max_signed with 2147483647 in *.
  split_pure_spatial.
  - normalize; repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_11_r_eq_a_split_goal_1 : mpz_abs_sub_entail_wit_11_r_eq_a_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_11_r_eq_a : mpz_abs_sub_entail_wit_11_r_eq_a.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_entail_wit_11_r_eq_a_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_13_non_alias_split_goal_1 : mpz_abs_sub_entail_wit_13_non_alias_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: try dump_pre_spatial; pose proof (Z.abs_nonneg size); lia.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_13_non_alias : mpz_abs_sub_entail_wit_13_non_alias.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_entail_wit_13_non_alias_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_14_non_alias : mpz_abs_sub_entail_wit_14_non_alias.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z b__mp_d (Zabs m) bn).
  Intros_p Hsource.
  assert (Hsize_pos : bn > 0).
  { apply (is_compact_Z_positive_size (Zabs m)); try assumption; lia. }
  replace (Z.max bn 1) with bn by lia.
  sep_apply (mpd_store_Z_compact_undef_tail_to_undef_split
    retval (Zabs l) (Zabs rsize) bn (Z.max bn rcap)); try lia.
  Intros_p Hcompact.
  Exists rsize rcap b__mp_size b__mp_alloc a__mp_size a__mp_alloc
    z__mp_alloc retval a__mp_d b__mp_d.
  split_pure_spatial.
  - cancel (UIntArray.undef_full retval bn).
    cancel (UIntArray.undef_seg retval bn (Z.max bn rcap)).
    repeat cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_abs_sub_entail_wit_15_r_eq_a : mpz_abs_sub_entail_wit_15_r_eq_a.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst a.
  Exists z__mp_alloc.
  replace an with (Zabs rsize) by lia.
  replace z__mp_alloc with (Z.max bn rcap) by lia.
  prop_apply (mpd_store_Z_compact_mono_size
    bptr retval (Zabs zb) (Zabs za) bn (Zabs rsize) ltac:(lia)).
  Intros.
  sep_apply (UIntArray.undef_seg_split_to_undef_seg
    retval (Zabs rsize) bn (Z.max bn rcap)); try lia.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_mpz_abs_sub_return_wit_1_r_eq_a_split_goal_spatial : mpz_abs_sub_return_wit_1_r_eq_a_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace retval with (Zabs rsize) by lia.
  replace retval_2 with (Zabs bsize) by lia.
  sep_apply (mpd_store_Z_compact_undef_tail_to_undef_split
    rptr (Zabs za) (Zabs rsize) 0 rcap); try lia.
  Intros.
  unfold store_Z_with_old_size.
  Exists rptr rsize rcap.
  replace (Zabs za - Zabs zb) with 0 by lia.
  replace (Zabs 0) with 0 by lia.
  rewrite UIntArray.undef_full_empty.
  LLM_pre_process ltac:(int_auto).
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros data.
  Exists (@nil Z) data.
  rewrite UIntArray.full_empty.
  LLM_pre_process ltac:(int_auto).
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption;
      try apply same_sign_refl; try (unfold same_sign; lia); try lia.
    all: try (rewrite list_to_Z_nil; simpl; lia).
    all: rewrite Zlength_nil; lia.
Qed.

Lemma proof_of_mpz_abs_sub_return_wit_1_r_eq_a : mpz_abs_sub_return_wit_1_r_eq_a.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_return_wit_1_r_eq_a_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_sub_return_wit_2_non_alias_split_goal_spatial : mpz_abs_sub_return_wit_2_non_alias_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  sep_apply store_Z_to_store_Z_remain_size_zero.
  replace (Zabs n - Zabs m) with 0 by lia.
  replace retval with (Zabs size) by lia.
  replace retval_2 with (Zabs size_2) by lia.
  repeat cancel.
Qed.

Lemma proof_of_mpz_abs_sub_return_wit_2_non_alias : mpz_abs_sub_return_wit_2_non_alias.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_return_wit_2_non_alias_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_sub_return_wit_3_r_eq_a_split_goal_spatial : mpz_abs_sub_return_wit_3_r_eq_a_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst a_2.
  subst r.
  pose proof (is_compact_Z_mono_size (Zabs zb) (Zabs za) bn an ltac:(lia) PreH7 PreH8).
  prop_apply (mpn_sub_ret_0_compact rptr_new (Zabs zb) (Zabs za)
    val_r_out bn an retval_2 retval).
  all: try assumption; try lia.
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z rptr_new val_r_out retval_2).
  Intros.
  sep_apply_l_atomic (mpd_store_Z_to_mpd_store_Z_compact bptr (Zabs zb) bn PreH7).
  match goal with
  | Hc : is_compact_Z UINT_MOD val_r_out retval_2 |- _ =>
      pose proof (is_compact_Z_positive_size val_r_out retval_2 Hc ltac:(lia))
  end.
  sep_apply (UIntArray.undef_seg_merge_to_undef_seg rptr_new retval_2 bn rcap_new); try lia.
  unfold store_Z_with_old_size.
  Exists rptr_new rsize rcap_new.
  replace val_r_out with (Zabs zb - Zabs za) by lia.
  replace (Zabs (Zabs za - Zabs zb)) with (Zabs zb - Zabs za) by lia.
  replace (Zabs (- retval_2)) with retval_2 by lia.
  replace (Zabs bsize) with bn by lia.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption;
      try (unfold same_sign; right; lia); lia.
Qed.

Lemma proof_of_mpz_abs_sub_return_wit_3_r_eq_a : mpz_abs_sub_return_wit_3_r_eq_a.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_return_wit_3_r_eq_a_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_sub_return_wit_4_non_alias_split_goal_spatial : mpz_abs_sub_return_wit_4_non_alias_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (is_compact_Z_mono_size (Zabs m) (Zabs n) bn an
    ltac:(lia) PreH8 PreH9) as Hbn_ge_an.
  prop_apply (mpn_sub_ret_0_compact rp (Zabs m) (Zabs n)
    val_r_out bn an retval_2 retval).
  all: try assumption; try lia.
  Intros.
  subst retval.
  prop_apply (mpd_store_Z_to_is_compact_Z rp val_r_out retval_2).
  Intros.
  assert (Hretval_pos : retval_2 > 0).
  { apply (is_compact_Z_positive_size val_r_out); try assumption; lia. }
  unfold store_Z_remain_size.
  Exists rp rsize r__mp_alloc.
  replace (Zabs a__mp_size) with an by lia.
  replace (Zabs b__mp_size) with bn by lia.
  replace (Zabs (- retval_2)) with retval_2 by lia.
  assert (Habs_mn : Zabs (Zabs n - Zabs m) = Zabs m - Zabs n) by lia.
  rewrite Habs_mn.
  replace val_r_out with (Zabs m - Zabs n) by lia.
  rewrite PreH23, PreH24.
  sep_apply (mpd_store_Z_to_mpd_store_Z_compact a__mp_d (Zabs n) an PreH9).
  sep_apply (mpd_store_Z_to_mpd_store_Z_compact b__mp_d (Zabs m) bn PreH8).
  sep_apply UIntArray.undef_seg_merge_to_undef_seg; try lia.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    unfold same_sign; right; lia.
Qed.

Lemma proof_of_mpz_abs_sub_return_wit_4_non_alias : mpz_abs_sub_return_wit_4_non_alias.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_return_wit_4_non_alias_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_sub_return_wit_5_r_eq_a_split_goal_spatial : mpz_abs_sub_return_wit_5_r_eq_a_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst a_2.
  subst r.
  pose proof (is_compact_Z_mono_size (Zabs za) (Zabs zb) an bn ltac:(lia) PreH8 PreH7).
  prop_apply (mpn_sub_ret_0_compact rptr_new (Zabs za) (Zabs zb)
    val_r_out an bn retval_2 retval).
  all: try assumption; try lia.
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z rptr_new val_r_out retval_2).
  Intros.
  sep_apply_l_atomic (mpd_store_Z_to_mpd_store_Z_compact bptr (Zabs zb) bn PreH7).
  match goal with
  | Hc : is_compact_Z UINT_MOD val_r_out retval_2 |- _ =>
      pose proof (is_compact_Z_positive_size val_r_out retval_2 Hc ltac:(lia))
  end.
  sep_apply (UIntArray.undef_seg_merge_to_undef_seg rptr_new retval_2 an rcap_new); try lia.
  unfold store_Z_with_old_size.
  Exists rptr_new rsize rcap_new.
  replace val_r_out with (Zabs za - Zabs zb) by lia.
  replace (Zabs (Zabs za - Zabs zb)) with (Zabs za - Zabs zb) by lia.
  replace (Zabs retval_2) with retval_2 by lia.
  replace (Zabs bsize) with bn by lia.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption;
      try (unfold same_sign; left; lia); lia.
Qed.

Lemma proof_of_mpz_abs_sub_return_wit_5_r_eq_a : mpz_abs_sub_return_wit_5_r_eq_a.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_return_wit_5_r_eq_a_split_goal_spatial.
Qed.


Lemma proof_of_mpz_abs_sub_return_wit_6_non_alias_split_goal_spatial : mpz_abs_sub_return_wit_6_non_alias_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  pose proof (is_compact_Z_mono_size (Zabs n) (Zabs m) an bn
    ltac:(lia) PreH9 PreH8) as Han_ge_bn.
  prop_apply (mpn_sub_ret_0_compact rp (Zabs n) (Zabs m)
    val_r_out an bn retval_2 retval).
  all: try assumption; try lia.
  Intros.
  subst retval.
  prop_apply (mpd_store_Z_to_is_compact_Z rp val_r_out retval_2).
  Intros.
  assert (Hretval_pos : retval_2 > 0).
  { apply (is_compact_Z_positive_size val_r_out); try assumption; lia. }
  unfold store_Z_remain_size.
  Exists rp rsize r__mp_alloc.
  replace (Zabs a__mp_size) with an by lia.
  replace (Zabs b__mp_size) with bn by lia.
  assert (Habs_nm : Zabs (Zabs n - Zabs m) = Zabs n - Zabs m) by lia.
  rewrite Habs_nm.
  replace val_r_out with (Zabs n - Zabs m) by lia.
  rewrite PreH22, PreH23.
  sep_apply (mpd_store_Z_to_mpd_store_Z_compact a__mp_d (Zabs n) an PreH9).
  sep_apply_l_atomic (mpd_store_Z_to_mpd_store_Z_compact b__mp_d (Zabs m) bn PreH8).
  sep_apply UIntArray.undef_seg_merge_to_undef_seg; try lia.
  replace (Zabs retval_2) with retval_2 by lia.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    unfold same_sign; left; lia.
Qed.

Lemma proof_of_mpz_abs_sub_return_wit_6_non_alias : mpz_abs_sub_return_wit_6_non_alias.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_return_wit_6_non_alias_split_goal_spatial.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_3_non_alias_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_3_non_alias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_3_non_alias_pure : mpz_abs_sub_partial_solve_wit_3_non_alias_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_3_non_alias_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_6_non_alias_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_6_non_alias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_6_non_alias_pure : mpz_abs_sub_partial_solve_wit_6_non_alias_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_6_non_alias_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure_split_goal_2 : mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure : mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_7_r_eq_a_pure_split_goal_2.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_8_non_alias_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_8_non_alias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_8_non_alias_pure_split_goal_2 : mpz_abs_sub_partial_solve_wit_8_non_alias_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_8_non_alias_pure : mpz_abs_sub_partial_solve_wit_8_non_alias_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_8_non_alias_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_8_non_alias_pure_split_goal_2.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_10_non_alias_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_10_non_alias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_10_non_alias_pure : mpz_abs_sub_partial_solve_wit_10_non_alias_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_10_non_alias_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z rptr_new (Zabs za) an).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z bptr (Zabs zb) bn).
  Intros.
  match goal with
  | Ha : is_compact_Z UINT_MOD (Zabs za) an,
    Hb : is_compact_Z UINT_MOD (Zabs zb) bn |- _ =>
      pose proof (is_compact_Z_mono_size (Zabs za) (Zabs zb)
        an bn ltac:(lia) Ha Hb)
  end.
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_2 : mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z rptr_new (Zabs za) an).
  Intros.
  match goal with
  | Hc : is_compact_Z UINT_MOD (Zabs za) an |- _ =>
      pose proof (is_compact_Z_positive_size (Zabs za) an Hc ltac:(lia))
  end.
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_3 : mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure : mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_2.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_11_r_eq_a_pure_split_goal_3.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z a__mp_d (Zabs n) an).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z b__mp_d (Zabs m) bn).
  Intros.
  match goal with
  | Ha : is_compact_Z UINT_MOD (Zabs n) an,
    Hb : is_compact_Z UINT_MOD (Zabs m) bn |- _ =>
      pose proof (is_compact_Z_mono_size (Zabs n) (Zabs m)
        an bn ltac:(lia) Ha Hb)
  end.
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_2 : mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z a__mp_d (Zabs n) an).
  Intros.
  match goal with
  | Hc : is_compact_Z UINT_MOD (Zabs n) an |- _ =>
      pose proof (is_compact_Z_positive_size (Zabs n) an Hc ltac:(lia))
  end.
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_3 : mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_12_non_alias_pure : mpz_abs_sub_partial_solve_wit_12_non_alias_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_2.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_12_non_alias_pure_split_goal_3.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_13_r_eq_a_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_13_r_eq_a_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_13_r_eq_a_pure : mpz_abs_sub_partial_solve_wit_13_r_eq_a_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_13_r_eq_a_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_14_non_alias_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_14_non_alias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_14_non_alias_pure : mpz_abs_sub_partial_solve_wit_14_non_alias_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_14_non_alias_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_16_non_alias_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_16_non_alias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_16_non_alias_pure : mpz_abs_sub_partial_solve_wit_16_non_alias_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_16_non_alias_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z rptr_new (Zabs za) an).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z bptr (Zabs zb) bn).
  Intros.
  match goal with
  | Ha : is_compact_Z UINT_MOD (Zabs za) an,
    Hb : is_compact_Z UINT_MOD (Zabs zb) bn |- _ =>
      pose proof (is_compact_Z_mono_size (Zabs zb) (Zabs za)
        bn an ltac:(lia) Hb Ha)
  end.
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_2 : mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z bptr (Zabs zb) bn).
  Intros.
  match goal with
  | Hc : is_compact_Z UINT_MOD (Zabs zb) bn |- _ =>
      pose proof (is_compact_Z_positive_size (Zabs zb) bn Hc ltac:(lia))
  end.
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_3 : mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure : mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_2.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_17_r_eq_a_pure_split_goal_3.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z a__mp_d (Zabs n) an).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z b__mp_d (Zabs m) bn).
  Intros.
  match goal with
  | Ha : is_compact_Z UINT_MOD (Zabs n) an,
    Hb : is_compact_Z UINT_MOD (Zabs m) bn |- _ =>
      pose proof (is_compact_Z_mono_size (Zabs m) (Zabs n)
        bn an ltac:(lia) Hb Ha)
  end.
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_2 : mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_to_is_compact_Z b__mp_d (Zabs m) bn).
  Intros.
  match goal with
  | Hc : is_compact_Z UINT_MOD (Zabs m) bn |- _ =>
      pose proof (is_compact_Z_positive_size (Zabs m) bn Hc ltac:(lia))
  end.
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_3 : mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_18_non_alias_pure : mpz_abs_sub_partial_solve_wit_18_non_alias_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_1.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_2.
  - Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_18_non_alias_pure_split_goal_3.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_19_r_eq_a_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_19_r_eq_a_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_19_r_eq_a_pure : mpz_abs_sub_partial_solve_wit_19_r_eq_a_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_19_r_eq_a_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_20_non_alias_pure_split_goal_1 : mpz_abs_sub_partial_solve_wit_20_non_alias_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_abs_sub_partial_solve_wit_20_non_alias_pure : mpz_abs_sub_partial_solve_wit_20_non_alias_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_abs_sub_partial_solve_wit_20_non_alias_pure_split_goal_1.
Qed.
