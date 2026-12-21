From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_c_program.
Local Open Scope sac.
Lemma proof_of_mpz_mul_return_wit_1_r_eq_op2 : mpz_mul_return_wit_1_r_eq_op2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst rop size.
  replace (Zabs 0) with 0 by lia.
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs z1)).
  Intros.
  assert (z1 = 0) by lia.
  subst z1.
  change (Zabs 0) with 0.
  rewrite Z.mul_0_l.
  sep_apply (store_Z_from_zero_fields op1 ptr cap ltac:(lia)).
  sep_apply (store_Z_zero_from_fields op2 ptr_2 size_2 cap_2 z2 ltac:(lia) ltac:(assumption)).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_mpz_mul_return_wit_2_r_eq_op1 : mpz_mul_return_wit_2_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst rop size.
  replace (Zabs 0) with 0 by lia.
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs z1)).
  Intros.
  assert (z1 = 0) by lia.
  subst z1.
  change (Zabs 0) with 0.
  rewrite Z.mul_0_l.
  sep_apply (store_Z_from_zero_fields op1 ptr cap ltac:(lia)).
  sep_apply (store_Z_from_fields op2 ptr_2 size_2 cap_2 z2 ltac:(lia) ltac:(assumption)).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_mpz_mul_return_wit_3_neq_split_goal_1 : mpz_mul_return_wit_3_neq_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_mul_return_wit_3_neq_split_goal_2 : mpz_mul_return_wit_3_neq_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst size.
  cbn [Z.abs] in *.
  prop_apply_p (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs z1)).
  Intros_p Hz.
  assert (Hzero : z1 = 0) by lia.
  subst z1.
  rewrite ?Z.mul_0_l, ?Z.mul_0_r.
  dump_pre_spatial. unfold same_sign. lia.
Qed.

Lemma proof_of_mpz_mul_return_wit_3_neq_split_goal_spatial : mpz_mul_return_wit_3_neq_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst size.
  cbn [Z.abs] in *.
  prop_apply_p (mpd_store_Z_compact_zero UINT_MOD ptr (Zabs z1)).
  Intros_p Hz.
  assert (Hzero : z1 = 0) by lia.
  subst z1.
  rewrite ?Z.mul_0_l, ?Z.mul_0_r.
  cbn [Z.abs].
  cancel (mpd_store_Z_compact UINT_MOD ptr_2 (Zabs z2) (Zabs size_2)).
  cancel (mpd_store_Z_compact UINT_MOD ptr 0 0).
  pose proof (Z.abs_nonneg size_3) as Hnonneg.
  sep_apply (mpd_store_Z_compact_undef_tail_to_undef_split
    ptr_3 (Zabs old) (Zabs size_3) 0 cap_3
    Hnonneg PreH2 ltac:(lia) ltac:(lia)).
  Intros_p Hcompact.
  unfold mpd_store_Z_compact, mpd_store_list.
  Exists (@nil Z).
  rewrite UIntArray.undef_full_empty, UIntArray.full_empty.
  simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      try rewrite list_to_Z_nil; try rewrite Zlength_nil; simpl; auto; lia.
Qed.

Lemma proof_of_mpz_mul_return_wit_3_neq : mpz_mul_return_wit_3_neq.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_return_wit_3_neq_split_goal_spatial.
  - Goal_apply proof_of_mpz_mul_return_wit_3_neq_split_goal_1.
  - Goal_apply proof_of_mpz_mul_return_wit_3_neq_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_return_wit_4_neq_split_goal_1 : mpz_mul_return_wit_4_neq_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_mul_return_wit_4_neq_split_goal_2 : mpz_mul_return_wit_4_neq_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst size_2.
  cbn [Z.abs] in *.
  prop_apply_p (mpd_store_Z_compact_zero UINT_MOD ptr_2 (Zabs z2)).
  Intros_p Hz.
  assert (Hzero : z2 = 0) by lia.
  subst z2.
  rewrite ?Z.mul_0_l, ?Z.mul_0_r.
  dump_pre_spatial. unfold same_sign. lia.
Qed.

Lemma proof_of_mpz_mul_return_wit_4_neq_split_goal_spatial : mpz_mul_return_wit_4_neq_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst size_2.
  cbn [Z.abs] in *.
  prop_apply_p (mpd_store_Z_compact_zero UINT_MOD ptr_2 (Zabs z2)).
  Intros_p Hz.
  assert (Hzero : z2 = 0) by lia.
  subst z2.
  rewrite ?Z.mul_0_l, ?Z.mul_0_r.
  cbn [Z.abs].
  cancel (mpd_store_Z_compact UINT_MOD ptr_2 0 0).
  cancel (mpd_store_Z_compact UINT_MOD ptr (Zabs z1) (Zabs size)).
  pose proof (Z.abs_nonneg size_3) as Hnonneg.
  sep_apply (mpd_store_Z_compact_undef_tail_to_undef_split
    ptr_3 (Zabs old) (Zabs size_3) 0 cap_3
    Hnonneg PreH2 ltac:(lia) ltac:(lia)).
  Intros_p Hcompact.
  unfold mpd_store_Z_compact, mpd_store_list.
  Exists (@nil Z).
  rewrite UIntArray.undef_full_empty, UIntArray.full_empty.
  simpl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      try rewrite list_to_Z_nil; try rewrite Zlength_nil; simpl; auto; lia.
Qed.

Lemma proof_of_mpz_mul_return_wit_4_neq : mpz_mul_return_wit_4_neq.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_return_wit_4_neq_split_goal_spatial.
  - Goal_apply proof_of_mpz_mul_return_wit_4_neq_split_goal_1.
  - Goal_apply proof_of_mpz_mul_return_wit_4_neq_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_return_wit_5_r_eq_op1 : mpz_mul_return_wit_5_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst rop size_2.
  replace (Zabs 0) with 0 by lia.
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr_2 (Zabs z2)).
  Intros.
  assert (z2 = 0) by lia.
  subst z2.
  change (Zabs 0) with 0.
  rewrite Z.mul_0_r.
  sep_apply (store_Z_zero_from_fields op1 ptr size cap z1 ltac:(lia) ltac:(assumption)).
  sep_apply (store_Z_from_zero_fields op2 ptr_2 cap_2 ltac:(lia)).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_mpz_mul_return_wit_6_r_eq_op2 : mpz_mul_return_wit_6_r_eq_op2.
Proof.
  LLM_pre_process ltac:(int_auto).
  subst rop size_2.
  replace (Zabs 0) with 0 by lia.
  prop_apply (mpd_store_Z_compact_zero UINT_MOD ptr_2 (Zabs z2)).
  Intros.
  assert (z2 = 0) by lia.
  subst z2.
  change (Zabs 0) with 0.
  rewrite Z.mul_0_r.
  sep_apply (store_Z_from_fields op1 ptr size cap z1 ltac:(lia) ltac:(assumption)).
  sep_apply (store_Z_from_zero_fields op2 ptr_2 cap_2 ltac:(lia)).
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_mpz_mul_return_wit_7_r_eq_op2_split_goal_spatial : mpz_mul_return_wit_7_r_eq_op2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst rop.
  cancel.
Qed.

Lemma proof_of_mpz_mul_return_wit_7_r_eq_op2 : mpz_mul_return_wit_7_r_eq_op2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_return_wit_7_r_eq_op2_split_goal_spatial.
Qed.

Lemma proof_of_mpz_mul_return_wit_8_r_eq_op1_split_goal_spatial : mpz_mul_return_wit_8_r_eq_op1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst rop.
  cancel.
Qed.

Lemma proof_of_mpz_mul_return_wit_8_r_eq_op1 : mpz_mul_return_wit_8_r_eq_op1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_return_wit_8_r_eq_op1_split_goal_spatial.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_13_r_eq_op2_pure_split_goal_1 : mpz_mul_partial_solve_wit_13_r_eq_op2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_13_r_eq_op2_pure : mpz_mul_partial_solve_wit_13_r_eq_op2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_13_r_eq_op2_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_14_r_eq_op1_pure_split_goal_1 : mpz_mul_partial_solve_wit_14_r_eq_op1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_14_r_eq_op1_pure : mpz_mul_partial_solve_wit_14_r_eq_op1_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_14_r_eq_op1_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_15_neq_pure_split_goal_1 : mpz_mul_partial_solve_wit_15_neq_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_15_neq_pure : mpz_mul_partial_solve_wit_15_neq_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_15_neq_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_22_r_eq_op2_pure_split_goal_1 : mpz_mul_partial_solve_wit_22_r_eq_op2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_22_r_eq_op2_pure : mpz_mul_partial_solve_wit_22_r_eq_op2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_22_r_eq_op2_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_23_r_eq_op1_pure_split_goal_1 : mpz_mul_partial_solve_wit_23_r_eq_op1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_23_r_eq_op1_pure : mpz_mul_partial_solve_wit_23_r_eq_op1_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_23_r_eq_op1_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_24_neq_pure_split_goal_1 : mpz_mul_partial_solve_wit_24_neq_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_24_neq_pure : mpz_mul_partial_solve_wit_24_neq_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_24_neq_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_28_r_eq_op2_pure_split_goal_1 : mpz_mul_partial_solve_wit_28_r_eq_op2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_28_r_eq_op2_pure : mpz_mul_partial_solve_wit_28_r_eq_op2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_28_r_eq_op2_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_29_r_eq_op1_pure_split_goal_1 : mpz_mul_partial_solve_wit_29_r_eq_op1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_29_r_eq_op1_pure : mpz_mul_partial_solve_wit_29_r_eq_op1_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_29_r_eq_op1_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_30_neq_pure_split_goal_1 : mpz_mul_partial_solve_wit_30_neq_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_30_neq_pure : mpz_mul_partial_solve_wit_30_neq_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_30_neq_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_34_r_eq_op2_pure_split_goal_1 : mpz_mul_partial_solve_wit_34_r_eq_op2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_34_r_eq_op2_pure : mpz_mul_partial_solve_wit_34_r_eq_op2_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_34_r_eq_op2_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_35_r_eq_op1_pure_split_goal_1 : mpz_mul_partial_solve_wit_35_r_eq_op1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_35_r_eq_op1_pure : mpz_mul_partial_solve_wit_35_r_eq_op1_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_35_r_eq_op1_pure_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_36_neq_pure_split_goal_1 : mpz_mul_partial_solve_wit_36_neq_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_mul_partial_solve_wit_36_neq_pure : mpz_mul_partial_solve_wit_36_neq_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_partial_solve_wit_36_neq_pure_split_goal_1.
Qed.
