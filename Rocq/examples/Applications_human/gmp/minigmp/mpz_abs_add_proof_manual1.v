From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_add_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_add_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_abs_add_c_program.

Lemma proof_of_mpz_abs_add_safety_wit_3_non_alias_split_goal_1 : mpz_abs_add_safety_wit_3_non_alias_split_goal_1.
Proof.

  LLM_pre_process ltac:(int_auto).

  prop_apply_p (mpd_store_Z_compact_range UINT_MOD aptr (Zabs n_new) an).

  Intros_p Hrange.

  change Int.max_unsigned with 4294967295 in Hrange.

  change (4294967295 / 4 + 1) with 1073741824 in Hrange.

  dump_pre_spatial. lia.

Qed.

Lemma proof_of_mpz_abs_add_safety_wit_3_non_alias_split_goal_2 : mpz_abs_add_safety_wit_3_non_alias_split_goal_2.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: (dump_pre_spatial; pose proof (Z.abs_nonneg asize); lia).

Qed.

Lemma proof_of_mpz_abs_add_safety_wit_3_non_alias : mpz_abs_add_safety_wit_3_non_alias.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_add_safety_wit_3_non_alias_split_goal_1.
  - Goal_apply proof_of_mpz_abs_add_safety_wit_3_non_alias_split_goal_2.
Qed.

Lemma proof_of_mpz_abs_add_safety_wit_1_r_eq_a_split_goal_1 : mpz_abs_add_safety_wit_1_r_eq_a_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpd_store_Z_compact_range UINT_MOD bptr (Zabs zb) (Zabs bsize)).
  Intros.
  change Int.max_unsigned with 4294967295 in H.
  change (4294967295 / 4 + 1) with 1073741824 in H.
  dump_pre_spatial; lia.
Qed.

Lemma proof_of_mpz_abs_add_safety_wit_1_r_eq_a_split_goal_2 : mpz_abs_add_safety_wit_1_r_eq_a_split_goal_2.
Proof.

  LLM_pre_process ltac:(int_auto).

Qed.

Lemma proof_of_mpz_abs_add_safety_wit_1_r_eq_a : mpz_abs_add_safety_wit_1_r_eq_a.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_add_safety_wit_1_r_eq_a_split_goal_1.
  - Goal_apply proof_of_mpz_abs_add_safety_wit_1_r_eq_a_split_goal_2.
Qed.

Lemma proof_of_mpz_abs_add_safety_wit_5_r_eq_a_split_goal_1 : mpz_abs_add_safety_wit_5_r_eq_a_split_goal_1.
Proof.

  LLM_pre_process ltac:(int_auto).

  prop_apply (mpd_store_Z_compact_range UINT_MOD rptr (Zabs za) (Zabs rsize)).

  Intros.

  pose proof H as Hr_range.

  change Int.max_unsigned with 4294967295 in Hr_range.

  assert (4294967295 / 4 + 1 = 1073741824) as Hcalc by reflexivity.

  rewrite Hcalc in Hr_range.

  dump_pre_spatial; lia.

Qed.

Lemma proof_of_mpz_abs_add_safety_wit_5_r_eq_a_split_goal_2 : mpz_abs_add_safety_wit_5_r_eq_a_split_goal_2.
Proof.

  LLM_pre_process ltac:(int_auto).

Qed.

Lemma proof_of_mpz_abs_add_safety_wit_5_r_eq_a : mpz_abs_add_safety_wit_5_r_eq_a.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_abs_add_safety_wit_5_r_eq_a_split_goal_1.
  - Goal_apply proof_of_mpz_abs_add_safety_wit_5_r_eq_a_split_goal_2.
Qed.

Lemma proof_of_mpz_abs_add_entail_wit_1_r_eq_a_split_goal_1 : mpz_abs_add_entail_wit_1_r_eq_a_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_1_r_eq_a_split_goal_2 : mpz_abs_add_entail_wit_1_r_eq_a_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_1_r_eq_a_split_goal_3 : mpz_abs_add_entail_wit_1_r_eq_a_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_1_r_eq_a_split_goal_4 : mpz_abs_add_entail_wit_1_r_eq_a_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_1_r_eq_a_split_goal_5 : mpz_abs_add_entail_wit_1_r_eq_a_split_goal_5.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_1_r_eq_a_split_goal_6 : mpz_abs_add_entail_wit_1_r_eq_a_split_goal_6.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_1_r_eq_a_split_goal_7 : mpz_abs_add_entail_wit_1_r_eq_a_split_goal_7.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_1_r_eq_a_split_goal_8 : mpz_abs_add_entail_wit_1_r_eq_a_split_goal_8.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_1_r_eq_a : mpz_abs_add_entail_wit_1_r_eq_a.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_Z.
  Intros rptr rsize rcap.
  Intros bptr bsize bcap.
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

Lemma proof_of_mpz_abs_add_entail_wit_2_1_non_alias_split_goal_1 : mpz_abs_add_entail_wit_2_1_non_alias_split_goal_1.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: (pose proof (Z.abs_nonneg size); lia).

Qed.

Lemma proof_of_mpz_abs_add_entail_wit_2_1_non_alias_split_goal_2 : mpz_abs_add_entail_wit_2_1_non_alias_split_goal_2.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: apply perm_swap.

Qed.

Lemma proof_of_mpz_abs_add_entail_wit_2_1_non_alias : mpz_abs_add_entail_wit_2_1_non_alias.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_Z.
  Intros rptr0 rsize0 rcap0.
  Exists m n ptr_2 ptr size_2 size cap_2 cap rptr0 rsize0 rcap0.
  split_pure_spatial.
  - rewrite PreH2, PreH5.
    cancel.
    repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    apply perm_swap.
Qed.

Lemma proof_of_mpz_abs_add_entail_wit_2_2_non_alias_split_goal_1 : mpz_abs_add_entail_wit_2_2_non_alias_split_goal_1.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: (pose proof (Z.abs_nonneg size); lia).

Qed.

Lemma proof_of_mpz_abs_add_entail_wit_2_2_non_alias_split_goal_2 : mpz_abs_add_entail_wit_2_2_non_alias_split_goal_2.
Proof.

  LLM_pre_process ltac:(lia || int_auto).

  all: apply Permutation_refl.

Qed.

Lemma proof_of_mpz_abs_add_entail_wit_2_2_non_alias : mpz_abs_add_entail_wit_2_2_non_alias.
Proof.
  LLM_pre_process ltac:(int_auto).
  unfold store_Z.
  Intros rptr0 rsize0 rcap0.
  Exists n m ptr ptr_2 size size_2 cap cap_2 rptr0 rsize0 rcap0.
  split_pure_spatial.
  - rewrite PreH2, PreH5.
    cancel.
    repeat cancel.
  - split_pures.
    + dump_pre_spatial.
      apply Permutation_refl.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      pose proof (Z.abs_nonneg rsize0).
      lia.
Qed.

Lemma proof_of_mpz_abs_add_entail_wit_3_non_alias : mpz_abs_add_entail_wit_3_non_alias.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (Z.max (an + 1) 1) with (an + 1) by lia.
  sep_apply (mpd_store_Z_compact_undef_tail_to_undef_split
    retval (Zabs l) (Zabs rsize) an
    (Z.max (an + 1) rcap)); try lia.
  Intros_p Hcompact.
  Exists n_new m_new aptr bptr asize bsize acap bcap rsize rcap z__mp_alloc retval.
  split_pure_spatial.
  - cancel (UIntArray.undef_full retval an).
    cancel (UIntArray.undef_seg retval an
      (Z.max (an + 1) rcap)).
    repeat cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_abs_add_entail_wit_4_rp_eq_ap_split_goal_1 : mpz_abs_add_entail_wit_4_rp_eq_ap_split_goal_1.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_4_rp_eq_ap_split_goal_2 : mpz_abs_add_entail_wit_4_rp_eq_ap_split_goal_2.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_4_rp_eq_ap_split_goal_3 : mpz_abs_add_entail_wit_4_rp_eq_ap_split_goal_3.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_4_rp_eq_ap_split_goal_4 : mpz_abs_add_entail_wit_4_rp_eq_ap_split_goal_4.
Proof. Abort.

Lemma proof_of_mpz_abs_add_entail_wit_4_rp_eq_ap : mpz_abs_add_entail_wit_4_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (store_int_range (&(r # struct "__mpz_struct" ->ₛ "_mp_alloc")) z__mp_alloc).
  Intros.
  match goal with
  | H : Int.min_signed <= z__mp_alloc <= Int.max_signed |- _ =>
      change Int.min_signed with (-2147483648) in H;
      change Int.max_signed with 2147483647 in H
  end.
  subst a.
  Exists z__mp_alloc.
  replace retval with (Zabs rsize) by lia.
  replace retval_2 with (Zabs bsize) by lia.
  replace z__mp_alloc with (Z.max (Zabs rsize + 1) rcap) by lia.
  split_pure_spatial.
  - normalize.
    repeat cancel.
  - split_pures; dump_pre_spatial.
    all: try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_abs_add_entail_wit_5_rp_eq_bp : mpz_abs_add_entail_wit_5_rp_eq_bp.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (store_int_range (&(r # struct "__mpz_struct" ->ₛ "_mp_alloc")) z__mp_alloc).
  Intros.
  match goal with
  | H : Int.min_signed <= z__mp_alloc <= Int.max_signed |- _ =>
      change Int.min_signed with (-2147483648) in H;
      change Int.max_signed with 2147483647 in H
  end.
  subst a.
  Exists z__mp_alloc.
  replace retval with (Zabs rsize) by lia.
  replace retval_2 with (Zabs bsize) by lia.
  replace z__mp_alloc with (Z.max (Zabs bsize + 1) rcap) by lia.
  sep_apply (UIntArray.undef_seg_split_to_undef_seg
    retval_3 (Zabs rsize) (Zabs bsize) (Z.max (Zabs bsize + 1) rcap)); try lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial.
    all: try assumption; try reflexivity; try lia.
Qed.

Lemma proof_of_mpz_abs_add_entail_wit_9_rp_eq_ap : mpz_abs_add_entail_wit_9_rp_eq_ap.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpn_add_ret_0_or_1_compact
    rptr_new (Zabs za) (Zabs zb) val_r_out an bn retval
    PreH14 PreH19 PreH16 PreH15).
  Intros.
  prop_apply (mpd_store_Z_bound rptr_new val_r_out an).
  Intros.
  match goal with
  | Hb : 0 <= val_r_out < UINT_MOD ^ an |- _ =>
      pose proof Hb as Hval_bound
  end.
  match goal with
  | Hret : retval = 0 \/ retval = 1 |- _ => destruct Hret as [Hret | Hret]; subst retval
  end.
  - assert (Hcompact: is_compact_Z UINT_MOD val_r_out an) by
      (replace val_r_out with (Zabs za + Zabs zb) by lia;
       replace an with (Z.max an bn) by (rewrite Z.max_l; lia);
       eapply is_compact_Z_add_0; eauto;
       rewrite Z.max_l by lia;
       lia).
    Left.
    Exists rcap_new val_r_out.
    subst a_2.
    sep_apply (mpd_store_Z_to_mpd_store_Z_compact bptr (Zabs zb) bn).
    + split_pure_spatial.
      * cancel.
      * split_pures; dump_pre_spatial;
          try lia; try assumption.
    + exact PreH15.
  - assert (Hcompact: is_compact_Z UINT_MOD (val_r_out + UINT_MOD ^ an) (an + 1)) by
      (replace (val_r_out + UINT_MOD ^ an) with (Zabs za + Zabs zb) by lia;
       replace (an + 1) with (Z.max an bn + 1) by (rewrite Z.max_l; lia);
       eapply is_compact_Z_add_1; eauto;
       rewrite Z.max_l by lia;
       lia).
    Right.
    Exists rcap_new val_r_out.
    subst a_2.
    sep_apply (mpd_store_Z_to_mpd_store_Z_compact bptr (Zabs zb) bn).
    + split_pure_spatial.
      * cancel.
      * split_pures; dump_pre_spatial;
          try lia; try assumption.
    + exact PreH15.
Qed.

Lemma proof_of_mpz_abs_add_entail_wit_10_rp_eq_bp : mpz_abs_add_entail_wit_10_rp_eq_bp.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply (mpn_add_ret_0_or_1_compact
    rptr_new (Zabs zb) (Zabs za) val_r_out an bn retval
    PreH14 ltac:(lia) PreH16 PreH15).
  Intros.
  prop_apply (mpd_store_Z_bound rptr_new val_r_out an).
  Intros.
  match goal with
  | Hb : 0 <= val_r_out < UINT_MOD ^ an |- _ =>
      pose proof Hb as Hval_bound
  end.
  match goal with
  | Hret : retval = 0 \/ retval = 1 |- _ => destruct Hret as [Hret | Hret]; subst retval
  end.
  - assert (Hcompact: is_compact_Z UINT_MOD val_r_out an) by
      (replace val_r_out with (Zabs zb + Zabs za) by lia;
       replace an with (Z.max an bn) by (rewrite Z.max_l; lia);
       eapply is_compact_Z_add_0; eauto;
       rewrite Z.max_l by lia;
       lia).
    Left.
    Exists rcap_new val_r_out.
    sep_apply (mpd_store_Z_to_mpd_store_Z_compact bptr (Zabs zb) an).
    + split_pure_spatial.
      * cancel.
      * split_pures; dump_pre_spatial;
          try lia; try assumption.
    + exact PreH16.
  - assert (Hcompact: is_compact_Z UINT_MOD (val_r_out + UINT_MOD ^ an) (an + 1)) by
      (replace (val_r_out + UINT_MOD ^ an) with (Zabs zb + Zabs za) by lia;
       replace (an + 1) with (Z.max an bn + 1) by (rewrite Z.max_l; lia);
       eapply is_compact_Z_add_1; eauto;
       rewrite Z.max_l by lia;
       lia).
    Right.
    Exists rcap_new val_r_out.
    sep_apply (mpd_store_Z_to_mpd_store_Z_compact bptr (Zabs zb) an).
    + split_pure_spatial.
      * cancel.
      * split_pures; dump_pre_spatial;
          try lia; try assumption.
    + exact PreH16.
Qed.
