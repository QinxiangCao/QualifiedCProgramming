From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_goal.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.gmp.minigmp.gmp_lib.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import mpz_mul_c_program.
Local Open Scope sac.

Lemma proof_of_mpz_mul_safety_wit_46_r_eq_op2_split_goal_1 : mpz_mul_safety_wit_46_r_eq_op2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply_p (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1)
    (Zabs size_2) (Zabs size)).
  Intros_p Hsum.
  subst retval retval_2.
  dump_pre_spatial.
  change INT_MAX with 2147483647.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_46_r_eq_op2_split_goal_2 : mpz_mul_safety_wit_46_r_eq_op2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_safety_wit_46_r_eq_op2 : mpz_mul_safety_wit_46_r_eq_op2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_46_r_eq_op2_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_46_r_eq_op2_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_safety_wit_47_r_eq_op1_split_goal_1 : mpz_mul_safety_wit_47_r_eq_op1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  subst retval retval_2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_47_r_eq_op1_split_goal_2 : mpz_mul_safety_wit_47_r_eq_op1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: intros; Intros; dump_pre_spatial; subst;
    pose proof (Z.abs_nonneg v);
    pose proof (Z.abs_nonneg v_2); lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_47_r_eq_op1 : mpz_mul_safety_wit_47_r_eq_op1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_47_r_eq_op1_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_47_r_eq_op1_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_safety_wit_48_neq_split_goal_1 : mpz_mul_safety_wit_48_neq_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr ptr_2 (Zabs z1) (Zabs z2) (Zabs size) (Zabs size_2)).
  Intros.
  subst retval retval_2.
  dump_pre_spatial.
  change INT_MAX with 2147483647.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_48_neq_split_goal_2 : mpz_mul_safety_wit_48_neq_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_safety_wit_48_neq : mpz_mul_safety_wit_48_neq.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_48_neq_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_48_neq_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_safety_wit_49_r_eq_op2_split_goal_1 : mpz_mul_safety_wit_49_r_eq_op2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply_p (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1)
    (Zabs size_2) (Zabs size)).
  Intros_p Hsum.
  subst retval retval_2.
  dump_pre_spatial.
  change INT_MAX with 2147483647.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_49_r_eq_op2_split_goal_2 : mpz_mul_safety_wit_49_r_eq_op2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_safety_wit_49_r_eq_op2 : mpz_mul_safety_wit_49_r_eq_op2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_49_r_eq_op2_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_49_r_eq_op2_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_safety_wit_50_r_eq_op1_split_goal_1 : mpz_mul_safety_wit_50_r_eq_op1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  subst retval retval_2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_50_r_eq_op1_split_goal_2 : mpz_mul_safety_wit_50_r_eq_op1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: intros; Intros; dump_pre_spatial; subst;
    pose proof (Z.abs_nonneg v);
    pose proof (Z.abs_nonneg v_2); lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_50_r_eq_op1 : mpz_mul_safety_wit_50_r_eq_op1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_50_r_eq_op1_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_50_r_eq_op1_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_safety_wit_51_neq_split_goal_1 : mpz_mul_safety_wit_51_neq_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr ptr_2 (Zabs z1) (Zabs z2) (Zabs size) (Zabs size_2)).
  Intros.
  subst retval retval_2.
  dump_pre_spatial.
  change INT_MAX with 2147483647.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_51_neq_split_goal_2 : mpz_mul_safety_wit_51_neq_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_safety_wit_51_neq : mpz_mul_safety_wit_51_neq.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_51_neq_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_51_neq_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_safety_wit_52_r_eq_op2_split_goal_1 : mpz_mul_safety_wit_52_r_eq_op2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply_p (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1)
    (Zabs size_2) (Zabs size)).
  Intros_p Hsum.
  subst retval retval_2.
  dump_pre_spatial.
  change INT_MAX with 2147483647.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_52_r_eq_op2_split_goal_2 : mpz_mul_safety_wit_52_r_eq_op2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_safety_wit_52_r_eq_op2 : mpz_mul_safety_wit_52_r_eq_op2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_52_r_eq_op2_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_52_r_eq_op2_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_safety_wit_53_r_eq_op1_split_goal_1 : mpz_mul_safety_wit_53_r_eq_op1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  subst retval retval_2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_53_r_eq_op1_split_goal_2 : mpz_mul_safety_wit_53_r_eq_op1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: intros; Intros; dump_pre_spatial; subst;
    pose proof (Z.abs_nonneg v);
    pose proof (Z.abs_nonneg v_2); lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_53_r_eq_op1 : mpz_mul_safety_wit_53_r_eq_op1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_53_r_eq_op1_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_53_r_eq_op1_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_safety_wit_54_neq_split_goal_1 : mpz_mul_safety_wit_54_neq_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr ptr_2 (Zabs z1) (Zabs z2) (Zabs size) (Zabs size_2)).
  Intros.
  subst retval retval_2.
  dump_pre_spatial.
  change INT_MAX with 2147483647.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_54_neq_split_goal_2 : mpz_mul_safety_wit_54_neq_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_safety_wit_54_neq : mpz_mul_safety_wit_54_neq.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_54_neq_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_54_neq_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_safety_wit_55_r_eq_op2_split_goal_1 : mpz_mul_safety_wit_55_r_eq_op2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  prop_apply_p (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1)
    (Zabs size_2) (Zabs size)).
  Intros_p Hsum.
  subst retval retval_2.
  dump_pre_spatial.
  change INT_MAX with 2147483647.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_55_r_eq_op2_split_goal_2 : mpz_mul_safety_wit_55_r_eq_op2_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_safety_wit_55_r_eq_op2 : mpz_mul_safety_wit_55_r_eq_op2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_55_r_eq_op2_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_55_r_eq_op2_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_safety_wit_56_r_eq_op1_split_goal_1 : mpz_mul_safety_wit_56_r_eq_op1_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  subst retval retval_2.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_56_r_eq_op1_split_goal_2 : mpz_mul_safety_wit_56_r_eq_op1_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
  all: intros; Intros; dump_pre_spatial; subst;
    pose proof (Z.abs_nonneg v);
    pose proof (Z.abs_nonneg v_2); lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_56_r_eq_op1 : mpz_mul_safety_wit_56_r_eq_op1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_56_r_eq_op1_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_56_r_eq_op1_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_safety_wit_57_neq_split_goal_1 : mpz_mul_safety_wit_57_neq_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr ptr_2 (Zabs z1) (Zabs z2) (Zabs size) (Zabs size_2)).
  Intros.
  subst retval retval_2.
  dump_pre_spatial.
  change INT_MAX with 2147483647.
  lia.
Qed.

Lemma proof_of_mpz_mul_safety_wit_57_neq_split_goal_2 : mpz_mul_safety_wit_57_neq_split_goal_2.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_safety_wit_57_neq : mpz_mul_safety_wit_57_neq.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_safety_wit_57_neq_split_goal_1.
  - Goal_apply proof_of_mpz_mul_safety_wit_57_neq_split_goal_2.
Qed.

Lemma proof_of_mpz_mul_entail_wit_1_1_neq : mpz_mul_entail_wit_1_1_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_store_Z_fields_total_limb_bound
    op1 op2 ptr ptr_2 z1 z2 size size_2 cap cap_2
    PreH10 PreH9 PreH8 PreH7).
  Intros.
  unfold store_Z.
  Intros rptr rsize rcap.
  prop_apply (store_int_range (&(rop # struct "__mpz_struct" ->ₛ"_mp_alloc")) rcap).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros rdata data_1 data_2.
  Exists rptr rsize rcap ptr size cap ptr_2 size_2 cap_2 data_1 data_2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_1 = Zabs z1 /\ last data_1 1 >= 1 /\ list_within_bound UINT_MOD data_1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_2 = Zabs z2 /\ last data_2 1 >= 1 /\ list_within_bound UINT_MOD data_2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  Exists rdata.
  split_pure_spatial.
  - match goal with H: Zabs rsize = Zlength rdata |- _ => rewrite H end.
    match goal with H: Zabs size = Zlength data_1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto); cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.

Lemma proof_of_mpz_mul_entail_wit_1_2_neq : mpz_mul_entail_wit_1_2_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_store_Z_fields_total_limb_bound
    op1 op2 ptr ptr_2 z1 z2 size size_2 cap cap_2
    PreH11 PreH10 PreH9 PreH8).
  Intros.
  unfold store_Z.
  Intros rptr rsize rcap.
  prop_apply (store_int_range (&(rop # struct "__mpz_struct" ->ₛ"_mp_alloc")) rcap).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros rdata data_1 data_2.
  Exists rptr rsize rcap ptr size cap ptr_2 size_2 cap_2 data_1 data_2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_1 = Zabs z1 /\ last data_1 1 >= 1 /\ list_within_bound UINT_MOD data_1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_2 = Zabs z2 /\ last data_2 1 >= 1 /\ list_within_bound UINT_MOD data_2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  Exists rdata.
  split_pure_spatial.
  - match goal with H: Zabs rsize = Zlength rdata |- _ => rewrite H end.
    match goal with H: Zabs size = Zlength data_1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto); cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.

Lemma proof_of_mpz_mul_entail_wit_1_3_neq : mpz_mul_entail_wit_1_3_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_store_Z_fields_total_limb_bound
    op1 op2 ptr ptr_2 z1 z2 size size_2 cap cap_2
    PreH11 PreH10 PreH9 PreH8).
  Intros.
  unfold store_Z.
  Intros rptr rsize rcap.
  prop_apply (store_int_range (&(rop # struct "__mpz_struct" ->ₛ"_mp_alloc")) rcap).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros rdata data_1 data_2.
  Exists rptr rsize rcap ptr size cap ptr_2 size_2 cap_2 data_1 data_2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_1 = Zabs z1 /\ last data_1 1 >= 1 /\ list_within_bound UINT_MOD data_1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_2 = Zabs z2 /\ last data_2 1 >= 1 /\ list_within_bound UINT_MOD data_2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  Exists rdata.
  split_pure_spatial.
  - match goal with H: Zabs rsize = Zlength rdata |- _ => rewrite H end.
    match goal with H: Zabs size = Zlength data_1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto); cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.


Lemma proof_of_mpz_mul_entail_wit_1_4_neq : mpz_mul_entail_wit_1_4_neq.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_store_Z_fields_total_limb_bound
    op1 op2 ptr ptr_2 z1 z2 size size_2 cap cap_2
    PreH11 PreH10 PreH9 PreH8).
  Intros.
  unfold store_Z.
  Intros rptr rsize rcap.
  prop_apply (store_int_range (&(rop # struct "__mpz_struct" ->ₛ"_mp_alloc")) rcap).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros rdata data_1 data_2.
  Exists rptr rsize rcap ptr size cap ptr_2 size_2 cap_2 data_1 data_2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_1 = Zabs z1 /\ last data_1 1 >= 1 /\ list_within_bound UINT_MOD data_1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_2 = Zabs z2 /\ last data_2 1 >= 1 /\ list_within_bound UINT_MOD data_2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  Exists rdata.
  split_pure_spatial.
  - match goal with H: Zabs rsize = Zlength rdata |- _ => rewrite H end.
    match goal with H: Zabs size = Zlength data_1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto); cancel.
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.

Lemma proof_of_mpz_mul_entail_wit_2_1_r_eq_op1 : mpz_mul_entail_wit_2_1_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs z2) (Zabs size_2)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z1) (Zabs size)).
  Intros.
  prop_apply (store_int_range (&(op1 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap).
  Intros.
  prop_apply (store_int_range (&(op2 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap_2).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros data_op1 data_op2.
  Exists ptr size cap ptr size cap ptr_2 size_2 cap_2 data_op1 data_op2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_op1 = Zabs z1 /\ last data_op1 1 >= 1 /\ list_within_bound UINT_MOD data_op1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_op2 = Zabs z2 /\ last data_op2 1 >= 1 /\ list_within_bound UINT_MOD data_op2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  split_pure_spatial.
  - match goal with H: Zabs size = Zlength data_op1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_op2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto).
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.

Lemma proof_of_mpz_mul_entail_wit_2_2_r_eq_op1 : mpz_mul_entail_wit_2_2_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs z2) (Zabs size_2)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z1) (Zabs size)).
  Intros.
  prop_apply (store_int_range (&(op1 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap).
  Intros.
  prop_apply (store_int_range (&(op2 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap_2).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros data_op1 data_op2.
  Exists ptr size cap ptr size cap ptr_2 size_2 cap_2 data_op1 data_op2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_op1 = Zabs z1 /\ last data_op1 1 >= 1 /\ list_within_bound UINT_MOD data_op1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_op2 = Zabs z2 /\ last data_op2 1 >= 1 /\ list_within_bound UINT_MOD data_op2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  split_pure_spatial.
  - match goal with H: Zabs size = Zlength data_op1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_op2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto).
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.

Lemma proof_of_mpz_mul_entail_wit_2_3_r_eq_op1 : mpz_mul_entail_wit_2_3_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs z2) (Zabs size_2)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z1) (Zabs size)).
  Intros.
  prop_apply (store_int_range (&(op1 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap).
  Intros.
  prop_apply (store_int_range (&(op2 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap_2).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros data_op1 data_op2.
  Exists ptr size cap ptr size cap ptr_2 size_2 cap_2 data_op1 data_op2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_op1 = Zabs z1 /\ last data_op1 1 >= 1 /\ list_within_bound UINT_MOD data_op1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_op2 = Zabs z2 /\ last data_op2 1 >= 1 /\ list_within_bound UINT_MOD data_op2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  split_pure_spatial.
  - match goal with H: Zabs size = Zlength data_op1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_op2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto).
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.

Lemma proof_of_mpz_mul_entail_wit_2_4_r_eq_op1 : mpz_mul_entail_wit_2_4_r_eq_op1.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs z2) (Zabs size_2)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z1) (Zabs size)).
  Intros.
  prop_apply (store_int_range (&(op1 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap).
  Intros.
  prop_apply (store_int_range (&(op2 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap_2).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros data_op1 data_op2.
  Exists ptr size cap ptr size cap ptr_2 size_2 cap_2 data_op1 data_op2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_op1 = Zabs z1 /\ last data_op1 1 >= 1 /\ list_within_bound UINT_MOD data_op1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_op2 = Zabs z2 /\ last data_op2 1 >= 1 /\ list_within_bound UINT_MOD data_op2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  split_pure_spatial.
  - match goal with H: Zabs size = Zlength data_op1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_op2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto).
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.

Lemma proof_of_mpz_mul_entail_wit_3_1_r_eq_op2 : mpz_mul_entail_wit_3_1_r_eq_op2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs z2) (Zabs size_2)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z1) (Zabs size)).
  Intros.
  prop_apply (store_int_range (&(op2 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap_2).
  Intros.
  prop_apply (store_int_range (&(op1 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros data_op1 data_op2.
  Exists ptr_2 size_2 cap_2 ptr size cap ptr_2 size_2 cap_2 data_op1 data_op2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_op1 = Zabs z1 /\ last data_op1 1 >= 1 /\ list_within_bound UINT_MOD data_op1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_op2 = Zabs z2 /\ last data_op2 1 >= 1 /\ list_within_bound UINT_MOD data_op2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  split_pure_spatial.
  - match goal with H: Zabs size = Zlength data_op1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_op2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto).
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.

Lemma proof_of_mpz_mul_entail_wit_3_2_r_eq_op2 : mpz_mul_entail_wit_3_2_r_eq_op2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs z2) (Zabs size_2)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z1) (Zabs size)).
  Intros.
  prop_apply (store_int_range (&(op2 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap_2).
  Intros.
  prop_apply (store_int_range (&(op1 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros data_op1 data_op2.
  Exists ptr_2 size_2 cap_2 ptr size cap ptr_2 size_2 cap_2 data_op1 data_op2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_op1 = Zabs z1 /\ last data_op1 1 >= 1 /\ list_within_bound UINT_MOD data_op1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_op2 = Zabs z2 /\ last data_op2 1 >= 1 /\ list_within_bound UINT_MOD data_op2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  split_pure_spatial.
  - match goal with H: Zabs size = Zlength data_op1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_op2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto).
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.

Lemma proof_of_mpz_mul_entail_wit_3_3_r_eq_op2 : mpz_mul_entail_wit_3_3_r_eq_op2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs z2) (Zabs size_2)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z1) (Zabs size)).
  Intros.
  prop_apply (store_int_range (&(op2 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap_2).
  Intros.
  prop_apply (store_int_range (&(op1 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros data_op1 data_op2.
  Exists ptr_2 size_2 cap_2 ptr size cap ptr_2 size_2 cap_2 data_op1 data_op2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_op1 = Zabs z1 /\ last data_op1 1 >= 1 /\ list_within_bound UINT_MOD data_op1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_op2 = Zabs z2 /\ last data_op2 1 >= 1 /\ list_within_bound UINT_MOD data_op2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  split_pure_spatial.
  - match goal with H: Zabs size = Zlength data_op1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_op2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto).
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.

Lemma proof_of_mpz_mul_entail_wit_3_4_r_eq_op2 : mpz_mul_entail_wit_3_4_r_eq_op2.
Proof.
  LLM_pre_process ltac:(int_auto).
  intros.
  Intros.
  prop_apply (two_compact_arrays_total_limb_bound
    ptr_2 ptr (Zabs z2) (Zabs z1) (Zabs size_2) (Zabs size)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr_2 (Zabs z2) (Zabs size_2)).
  Intros.
  prop_apply (mpd_store_Z_to_is_compact_Z ptr (Zabs z1) (Zabs size)).
  Intros.
  prop_apply (store_int_range (&(op2 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap_2).
  Intros.
  prop_apply (store_int_range (&(op1 # struct "__mpz_struct" ->ₛ"_mp_alloc")) cap).
  Intros.
  unfold mpd_store_Z_compact, mpd_store_list.
  Intros data_op1 data_op2.
  Exists ptr_2 size_2 cap_2 ptr size cap ptr_2 size_2 cap_2 data_op1 data_op2.
  subst retval retval_2.
  match goal with
  | H: list_to_Z UINT_MOD data_op1 = Zabs z1 /\ last data_op1 1 >= 1 /\ list_within_bound UINT_MOD data_op1 |- _ =>
      destruct H as [Hdata1_val [Hdata1_last Hdata1_bound]]
  end.
  match goal with
  | H: list_to_Z UINT_MOD data_op2 = Zabs z2 /\ last data_op2 1 >= 1 /\ list_within_bound UINT_MOD data_op2 |- _ =>
      destruct H as [Hdata2_val [Hdata2_last Hdata2_bound]]
  end.
  split_pure_spatial.
  - match goal with H: Zabs size = Zlength data_op1 |- _ => rewrite H end.
    match goal with H: Zabs size_2 = Zlength data_op2 |- _ => rewrite H end.
    LLM_pre_process ltac:(int_auto).
  - repeat split_pures; dump_pre_spatial;
      try assumption; try reflexivity; try lia.
    + unfold mpz_mul_sign, same_sign.
      first
        [ left; split; [lia | left; lia]
        | left; split; [lia | right; lia]
        | right; split; [lia | left; lia]
        | right; split; [lia | right; lia] ].
    + match goal with
      | H: Int.min_signed <= ?x <= Int.max_signed |- ?x <= 2147483647 =>
          change Int.max_signed with 2147483647 in H; lia
      end.
Qed.

Lemma proof_of_mpz_mul_entail_wit_5_r_eq_op1_split_goal_1 : mpz_mul_entail_wit_5_r_eq_op1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_mul_entail_wit_5_r_eq_op1 : mpz_mul_entail_wit_5_r_eq_op1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_entail_wit_5_r_eq_op1_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_entail_wit_6_r_eq_op2_split_goal_1 : mpz_mul_entail_wit_6_r_eq_op2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_mul_entail_wit_6_r_eq_op2 : mpz_mul_entail_wit_6_r_eq_op2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_entail_wit_6_r_eq_op2_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_entail_wit_7_neq_split_goal_spatial : mpz_mul_entail_wit_7_neq_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (vn + un) with (un + vn) by lia.
  cancel.
Qed.

Lemma proof_of_mpz_mul_entail_wit_7_neq : mpz_mul_entail_wit_7_neq.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_mpz_mul_entail_wit_7_neq_split_goal_spatial.
Qed.

Lemma proof_of_mpz_mul_entail_wit_8_r_eq_op1_split_goal_1 : mpz_mul_entail_wit_8_r_eq_op1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_mpz_mul_entail_wit_8_r_eq_op1_split_goal_spatial : mpz_mul_entail_wit_8_r_eq_op1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  replace (vn + un) with (un + vn) by lia;
  cancel (UIntArray.undef_full rp (un + vn)).
Qed.

Lemma proof_of_mpz_mul_entail_wit_8_r_eq_op1 : mpz_mul_entail_wit_8_r_eq_op1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_entail_wit_8_r_eq_op1_split_goal_spatial.
  - Goal_apply proof_of_mpz_mul_entail_wit_8_r_eq_op1_split_goal_1.
Qed.

Lemma proof_of_mpz_mul_entail_wit_9_r_eq_op2_split_goal_1 : mpz_mul_entail_wit_9_r_eq_op2_split_goal_1.
Proof.
  LLM_pre_process ltac:(int_auto).
Qed.

Lemma proof_of_mpz_mul_entail_wit_9_r_eq_op2_split_goal_spatial : mpz_mul_entail_wit_9_r_eq_op2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(int_auto).
  replace (vn + un) with (un + vn) by lia.
  cancel (UIntArray.undef_full rp (un + vn)).
Qed.

Lemma proof_of_mpz_mul_entail_wit_9_r_eq_op2 : mpz_mul_entail_wit_9_r_eq_op2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_mpz_mul_entail_wit_9_r_eq_op2_split_goal_spatial.
  - Goal_apply proof_of_mpz_mul_entail_wit_9_r_eq_op2_split_goal_1.
Qed.
