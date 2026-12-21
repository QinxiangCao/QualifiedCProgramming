From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1066 Require Import P1066_goal.
From SimpleC.EE.LLM_bench.NOIP.y2006.P1066 Require Import P1066_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2006.P1066.P1066_lib.
Local Open Scope sac.

Lemma proof_of_build_binomial_row_safety_wit_22_split_goal_1 : build_binomial_row_safety_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  match goal with
  | Hlo : Forall (Z.le 0) ?row, Hhi : Forall (Z.ge 999999) ?row
    |- context [Znth ?i ?row 0] =>
      pose proof (Znth_Forall_default__build_safety (Z.le 0) 0 row i
                    ltac:(lia) Hlo) as digit_nonnegative;
      pose proof (Znth_Forall_default__build_safety (Z.ge 999999) 0 row i
                    ltac:(lia) Hhi) as digit_bounded
  end.
  apply Z.ge_le in digit_bounded.
  match goal with
  | Hlo : 0 <= ?d, Hhi : ?d <= 999999
    |- context [?d * ?f] =>
      assert (0 <= d * f) as product_nonnegative by (apply Z.mul_nonneg_nonneg; lia);
      assert (d * f <= 999999 * 511) as product_bounded by
        (transitivity (999999 * f);
         [apply Z.mul_le_mono_nonneg_r | apply Z.mul_le_mono_nonneg_l]; lia)
  end.
  lia.
Qed.

Lemma proof_of_build_binomial_row_safety_wit_22_split_goal_2 : build_binomial_row_safety_wit_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  match goal with
  | Hlo : Forall (Z.le 0) ?row, Hhi : Forall (Z.ge 999999) ?row
    |- context [Znth ?i ?row 0] =>
      pose proof (Znth_Forall_default__build_safety (Z.le 0) 0 row i
                    ltac:(lia) Hlo) as digit_nonnegative;
      pose proof (Znth_Forall_default__build_safety (Z.ge 999999) 0 row i
                    ltac:(lia) Hhi) as digit_bounded
  end.
  apply Z.ge_le in digit_bounded.
  match goal with
  | Hlo : 0 <= ?d, Hhi : ?d <= 999999
    |- context [?d * ?f] =>
      assert (0 <= d * f) as product_nonnegative by (apply Z.mul_nonneg_nonneg; lia);
      assert (d * f <= 999999 * 511) as product_bounded by
        (transitivity (999999 * f);
         [apply Z.mul_le_mono_nonneg_r | apply Z.mul_le_mono_nonneg_l]; lia)
  end.
  lia.
Qed.

Lemma proof_of_build_binomial_row_safety_wit_22 : build_binomial_row_safety_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_binomial_row_safety_wit_22_split_goal_1.
  - Goal_apply proof_of_build_binomial_row_safety_wit_22_split_goal_2.
Qed.

Lemma proof_of_build_binomial_row_safety_wit_23_split_goal_1 : build_binomial_row_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  match goal with
  | Hlo : Forall (Z.le 0) ?row, Hhi : Forall (Z.ge 999999) ?row
    |- context [Znth ?i ?row 0] =>
      pose proof (Znth_Forall_default__build_safety (Z.le 0) 0 row i
                    ltac:(lia) Hlo) as digit_nonnegative;
      pose proof (Znth_Forall_default__build_safety (Z.ge 999999) 0 row i
                    ltac:(lia) Hhi) as digit_bounded
  end.
  apply Z.ge_le in digit_bounded.
  match goal with
  | Hlo : 0 <= ?d, Hhi : ?d <= 999999
    |- context [?d * ?f] =>
      assert (0 <= d * f) as product_nonnegative by (apply Z.mul_nonneg_nonneg; lia);
      assert (d * f <= 999999 * 511) as product_bounded by
        (transitivity (999999 * f);
         [apply Z.mul_le_mono_nonneg_r | apply Z.mul_le_mono_nonneg_l]; lia)
  end.
  lia.
Qed.

Lemma proof_of_build_binomial_row_safety_wit_23_split_goal_2 : build_binomial_row_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  match goal with
  | Hlo : Forall (Z.le 0) ?row, Hhi : Forall (Z.ge 999999) ?row
    |- context [Znth ?i ?row 0] =>
      pose proof (Znth_Forall_default__build_safety (Z.le 0) 0 row i
                    ltac:(lia) Hlo) as digit_nonnegative;
      pose proof (Znth_Forall_default__build_safety (Z.ge 999999) 0 row i
                    ltac:(lia) Hhi) as digit_bounded
  end.
  apply Z.ge_le in digit_bounded.
  match goal with
  | Hlo : 0 <= ?d, Hhi : ?d <= 999999
    |- context [?d * ?f] =>
      assert (0 <= d * f) as product_nonnegative by (apply Z.mul_nonneg_nonneg; lia);
      assert (d * f <= 999999 * 511) as product_bounded by
        (transitivity (999999 * f);
         [apply Z.mul_le_mono_nonneg_r | apply Z.mul_le_mono_nonneg_l]; lia)
  end.
  lia.
Qed.

Lemma proof_of_build_binomial_row_safety_wit_23 : build_binomial_row_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_binomial_row_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_build_binomial_row_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_build_binomial_row_safety_wit_48_split_goal_1 : build_binomial_row_safety_wit_48_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  match goal with
  | Hlo : Forall (Z.le 0) ?row, Hhi : Forall (Z.ge 999999) ?row
    |- context [Znth ?i ?row 0] =>
      pose proof (Znth_Forall_default__build_safety (Z.le 0) 0 row i
                    ltac:(lia) Hlo) as digit_nonnegative;
      pose proof (Znth_Forall_default__build_safety (Z.ge 999999) 0 row i
                    ltac:(lia) Hhi) as digit_bounded
  end.
  apply Z.ge_le in digit_bounded.
  lia.
Qed.

Lemma proof_of_build_binomial_row_safety_wit_48_split_goal_2 : build_binomial_row_safety_wit_48_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  match goal with
  | Hlo : Forall (Z.le 0) ?row, Hhi : Forall (Z.ge 999999) ?row
    |- context [Znth ?i ?row 0] =>
      pose proof (Znth_Forall_default__build_safety (Z.le 0) 0 row i
                    ltac:(lia) Hlo) as digit_nonnegative;
      pose proof (Znth_Forall_default__build_safety (Z.ge 999999) 0 row i
                    ltac:(lia) Hhi) as digit_bounded
  end.
  apply Z.ge_le in digit_bounded.
  lia.
Qed.

Lemma proof_of_build_binomial_row_safety_wit_48 : build_binomial_row_safety_wit_48.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_binomial_row_safety_wit_48_split_goal_1.
  - Goal_apply proof_of_build_binomial_row_safety_wit_48_split_goal_2.
Qed.

Lemma proof_of_build_binomial_row_safety_wit_51_split_goal_1 : build_binomial_row_safety_wit_51_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  match goal with
  | Hlo : Forall (Z.le 0) ?row, Hhi : Forall (Z.ge 999999) ?row
    |- context [Znth ?i ?row 0] =>
      pose proof (Znth_Forall_default__build_safety (Z.le 0) 0 row i
                    ltac:(lia) Hlo) as digit_nonnegative;
      pose proof (Znth_Forall_default__build_safety (Z.ge 999999) 0 row i
                    ltac:(lia) Hhi) as digit_bounded
  end.
  apply Z.ge_le in digit_bounded.
  lia.
Qed.

Lemma proof_of_build_binomial_row_safety_wit_51_split_goal_2 : build_binomial_row_safety_wit_51_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try dump_pre_spatial.
  match goal with
  | Hlo : Forall (Z.le 0) ?row, Hhi : Forall (Z.ge 999999) ?row
    |- context [Znth ?i ?row 0] =>
      pose proof (Znth_Forall_default__build_safety (Z.le 0) 0 row i
                    ltac:(lia) Hlo) as digit_nonnegative;
      pose proof (Znth_Forall_default__build_safety (Z.ge 999999) 0 row i
                    ltac:(lia) Hhi) as digit_bounded
  end.
  apply Z.ge_le in digit_bounded.
  lia.
Qed.

Lemma proof_of_build_binomial_row_safety_wit_51 : build_binomial_row_safety_wit_51.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_binomial_row_safety_wit_51_split_goal_1.
  - Goal_apply proof_of_build_binomial_row_safety_wit_51_split_goal_2.
Qed.

Lemma proof_of_build_binomial_row_entail_wit_1_split_goal_1 : build_binomial_row_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto); constructor.
Qed.

Lemma proof_of_build_binomial_row_entail_wit_1_split_goal_2 : build_binomial_row_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto); constructor.
Qed.

Lemma proof_of_build_binomial_row_entail_wit_1 : build_binomial_row_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_binomial_row_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_build_binomial_row_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_build_binomial_row_entail_wit_2 : build_binomial_row_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (row := Znth 0 rows (@inhabitant (list Z) _)).
  set (changed := replace_Znth limb 0 row).
  set (updated := replace_Znth 0 changed rows).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 updated).
  Intros_p Houter.
  assert (Hrows : Zlength rows = 512) by
    (unfold updated in Houter; now rewrite Zlength_replace_Znth in Houter).
  add_pure (Zlength changed = 27) as Hchanged.
  { sep_apply (IntArray2.full_split_to_missing_i choose 0 512 27 updated ltac:(lia)).
    unfold updated.
    rewrite Znth_replace_Znth_Same by lia.
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr choose 27 0) 27 changed).
    Intros_p H. dump_pre_spatial. exact H. }
  assert (Hrow : Zlength row = 27) by
    (unfold changed in Hchanged; now rewrite Zlength_replace_Znth in Hchanged).
  Exists updated.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia;
    unfold updated; rewrite Znth_replace_Znth_Same by lia;
    unfold changed; apply zero_prefix_written__build_initialize;
    first [lia | assumption].
Qed.

Lemma proof_of_build_binomial_row_entail_wit_3 : build_binomial_row_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (row := Znth 0 rows (@inhabitant (list Z) _)).
  set (changed := replace_Znth 0 1 row).
  set (updated := replace_Znth 0 changed rows).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 updated).
  Intros_p Houter.
  assert (Hrows : Zlength rows = 512) by
    (unfold updated in Houter; now rewrite Zlength_replace_Znth in Houter).
  add_pure (Zlength changed = 27) as Hchanged.
  { sep_apply (IntArray2.full_split_to_missing_i choose 0 512 27 updated ltac:(lia)).
    unfold updated.
    rewrite Znth_replace_Znth_Same by lia.
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr choose 27 0) 27 changed).
    Intros_p H. dump_pre_spatial. exact H. }
  assert (Hrow : Zlength row = 27) by
    (unfold changed in Hchanged; now rewrite Zlength_replace_Znth in Hchanged).
  Exists updated.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    intros j Hj. replace j with 0 by lia.
    unfold updated. rewrite Znth_replace_Znth_Same by lia.
    apply binomial_first_row__build_initialize; [lia| | ].
    + change (Forall (Z.ge 0) (sublist 0 limb row)) in PreH8.
      rewrite (sublist_self row limb) in PreH8 by lia.
      exact PreH8.
    + change (Forall (Z.le 0) (sublist 0 limb row)) in PreH9.
      rewrite (sublist_self row limb) in PreH9 by lia.
      exact PreH9.
Qed.

Lemma proof_of_build_binomial_row_entail_wit_4_1 : build_binomial_row_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hshape.
  pose proof (binomial_previous_bounds__build_initialize available length rows
    (@inhabitant (list Z) _) ltac:(lia) ltac:(lia) ltac:(assumption)) as [Hlo Hhi].
  Exists rows.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
    first [assumption | solve [constructor] | lia | change (0 = 0); reflexivity].
Qed.

Lemma proof_of_build_binomial_row_entail_wit_4_2 : build_binomial_row_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_le_gt_dec length available); [Left | Right].
  all: prop_apply_p (IntArray2.full_Zlength choose 512 27 rows);
    Intros_p Hshape.
  all: pose proof (binomial_previous_bounds__build_initialize available length rows
    (@inhabitant (list Z) _) ltac:(lia) ltac:(lia) ltac:(assumption)) as [Hlo Hhi].
  all: Exists rows.
  all: split_pure_spatial; [cancel | split_pures; dump_pre_spatial;
    first [assumption | solve [constructor] | lia | change (0 = 0); reflexivity]].
Qed.

Lemma proof_of_build_binomial_row_entail_wit_5_1 : build_binomial_row_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (p := Znth limb (Znth (length - 1) rows (@inhabitant (list Z) _)) 0 * factor + carry).
  set (cell := Z.rem p 1000000).
  set (table := replace_Znth length
    (replace_Znth limb cell (Znth length rows (@inhabitant (list Z) _))) rows).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 table).
  Intros_p Houter.
  assert (Hrows : Zlength rows = 512).
  { unfold table in Houter. now rewrite Zlength_replace_Znth in Houter. }
  assert (Hcuridx : 0 <= length < 512) by lia.
  assert (Hprevidx : 0 <= length - 1 < 512) by lia.
  add_pure (Zlength (Znth length table nil) = 27) as Hcurrent_new.
  {
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i choose length 512 27 table Hcuridx).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr choose 27 length) 27
      (Znth length table nil)).
    Intros_p Hshape.
    dump_pre_spatial. exact Hshape.
  }
  add_pure (Zlength (Znth (length - 1) table nil) = 27) as Hprevious_new.
  {
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i choose (length - 1) 512 27 table Hprevidx).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr choose 27 (length - 1)) 27
      (Znth (length - 1) table nil)).
    Intros_p Hshape.
    dump_pre_spatial. exact Hshape.
  }
  assert (Hcurrent : Zlength (Znth length rows (@inhabitant (list Z) _)) = 27).
  { unfold table in Hcurrent_new.
    rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcurrent_new by lia.
    exact Hcurrent_new. }
  assert (Hprevious : Zlength (Znth (length - 1) rows (@inhabitant (list Z) _)) = 27).
  { unfold table in Hprevious_new.
    rewrite Znth_replace_Znth_Diff in Hprevious_new by lia.
    rewrite (Znth_indep rows (length - 1) (@inhabitant (list Z) _) nil) by lia.
    exact Hprevious_new. }
  assert (Hprev : Znth (length - 1) table (@inhabitant (list Z) _) =
                  Znth (length - 1) rows (@inhabitant (list Z) _)).
  { unfold table. apply Znth_replace_Znth_Diff; lia. }
  assert (Hcurr : Znth length table (@inhabitant (list Z) _) =
                  replace_Znth limb cell (Znth length rows (@inhabitant (list Z) _))).
  { unfold table. apply Znth_replace_Znth_Same. lia. }
  assert (Hdigit : 0 <= Z.quot p 1000000 <= 511 /\ 0 <= cell < 1000000).
  { unfold cell, p. apply multiplication_digit_bounds__multiply_step;
    first [assumption | lia]. }
  destruct Hdigit as [[Hquot_lo Hquot_hi] [Hrem_lo Hrem_hi]].
  Exists table.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption;
      try (rewrite Hprev; assumption); try lia.
    + unfold P1066BinomialPrefix in *.
      intros j Hj. unfold table.
      rewrite Znth_replace_Znth_Diff by lia.
      apply PreH8. exact Hj.
    + rewrite Hcurr, extend_limb_prefix__multiply_step by lia.
      apply Forall_app; split; [assumption | constructor; [exact Hrem_lo | constructor]].
    + rewrite Hcurr, extend_limb_prefix__multiply_step by lia.
      apply Forall_app; split; [assumption | constructor; [apply Z.le_ge; lia | constructor]].
    + rewrite Hcurr, Hprev.
      unfold cell, p.
      apply multiplication_prefix_value__multiply_step; first [assumption | lia].
Qed.

Lemma proof_of_build_binomial_row_entail_wit_5_2 : build_binomial_row_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (p := Znth limb (Znth (length - 1) rows (@inhabitant (list Z) _)) 0 * factor + carry).
  set (cell := Z.rem p 1000000).
  set (table := replace_Znth length
    (replace_Znth limb cell (Znth length rows (@inhabitant (list Z) _))) rows).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 table).
  Intros_p Houter.
  assert (Hrows : Zlength rows = 512).
  { unfold table in Houter. now rewrite Zlength_replace_Znth in Houter. }
  assert (Hcuridx : 0 <= length < 512) by lia.
  assert (Hprevidx : 0 <= length - 1 < 512) by lia.
  add_pure (Zlength (Znth length table nil) = 27) as Hcurrent_new.
  {
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i choose length 512 27 table Hcuridx).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr choose 27 length) 27
      (Znth length table nil)).
    Intros_p Hshape.
    dump_pre_spatial. exact Hshape.
  }
  add_pure (Zlength (Znth (length - 1) table nil) = 27) as Hprevious_new.
  {
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i choose (length - 1) 512 27 table Hprevidx).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr choose 27 (length - 1)) 27
      (Znth (length - 1) table nil)).
    Intros_p Hshape.
    dump_pre_spatial. exact Hshape.
  }
  assert (Hcurrent : Zlength (Znth length rows (@inhabitant (list Z) _)) = 27).
  { unfold table in Hcurrent_new.
    rewrite Znth_replace_Znth_Same, Zlength_replace_Znth in Hcurrent_new by lia.
    exact Hcurrent_new. }
  assert (Hprevious : Zlength (Znth (length - 1) rows (@inhabitant (list Z) _)) = 27).
  { unfold table in Hprevious_new.
    rewrite Znth_replace_Znth_Diff in Hprevious_new by lia.
    rewrite (Znth_indep rows (length - 1) (@inhabitant (list Z) _) nil) by lia.
    exact Hprevious_new. }
  assert (Hprev : Znth (length - 1) table (@inhabitant (list Z) _) =
                  Znth (length - 1) rows (@inhabitant (list Z) _)).
  { unfold table. apply Znth_replace_Znth_Diff; lia. }
  assert (Hcurr : Znth length table (@inhabitant (list Z) _) =
                  replace_Znth limb cell (Znth length rows (@inhabitant (list Z) _))).
  { unfold table. apply Znth_replace_Znth_Same. lia. }
  assert (Hdigit : 0 <= Z.quot p 1000000 <= 511 /\ 0 <= cell < 1000000).
  { unfold cell, p. apply multiplication_digit_bounds__multiply_step;
    first [assumption | lia]. }
  destruct Hdigit as [[Hquot_lo Hquot_hi] [Hrem_lo Hrem_hi]].
  Exists table.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption;
      try (rewrite Hprev; assumption); try lia.
    + unfold P1066BinomialPrefix in *.
      intros j Hj. unfold table.
      rewrite Znth_replace_Znth_Diff by lia.
      apply PreH8. exact Hj.
    + rewrite Hcurr, extend_limb_prefix__multiply_step by lia.
      apply Forall_app; split; [assumption | constructor; [exact Hrem_lo | constructor]].
    + rewrite Hcurr, extend_limb_prefix__multiply_step by lia.
      apply Forall_app; split; [assumption | constructor; [apply Z.le_ge; lia | constructor]].
    + rewrite Hcurr, Hprev.
      unfold cell, p.
      apply multiplication_prefix_value__multiply_step; first [assumption | lia].
Qed.

Lemma proof_of_build_binomial_row_entail_wit_6_1 : build_binomial_row_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlimb : limb = 27) by lia.
  subst limb.
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) in *
    by lia.
  rewrite (Znth_indep rows (length - 1) (@inhabitant (list Z) _) nil) in *
    by lia.
  add_pure (Zlength (Znth length rows nil) = 27) as Hcurrent.
  {
    sep_apply (IntArray2.full_split_to_missing_i choose length 512 27 rows ltac:(lia)).
    prop_apply_p (IntArray.full_Zlength
      (IntArray2.row_addr choose 27 length) 27 (Znth length rows nil)).
    Intros_p Hshape.
    dump_pre_spatial.
    exact Hshape.
  }
  add_pure (Zlength (Znth (length - 1) rows nil) = 27) as Hprevious.
  {
    sep_apply (IntArray2.full_split_to_missing_i choose (length - 1) 512 27 rows ltac:(lia)).
    prop_apply_p (IntArray.full_Zlength
      (IntArray2.row_addr choose 27 (length - 1)) 27 (Znth (length - 1) rows nil)).
    Intros_p Hshape.
    dump_pre_spatial.
    exact Hshape.
  }
  rewrite (sublist_self (Znth length rows nil) 27 ltac:(lia)) in PreH19, PreH20, PreH21.
  rewrite (sublist_self (Znth (length - 1) rows nil) 27 ltac:(lia)) in PreH21.
  pose proof (proj2 (PreH8 (length - 1) ltac:(lia))) as Hprev.
  rewrite Hprev in PreH21.
  pose proof (multiply_product_bound__multiply_exit available (length - 1) factor
    ltac:(lia) ltac:(lia)) as Hbound.
  pose proof (multiply_nonnegative_limbs__multiply_exit _ PreH19) as Hnonneg.
  assert (Hcarry : carry = 0).
  {
    destruct (Z.eq_dec carry 0) as [Hzero|Hnonzero]; [exact Hzero|].
    assert (Hproduct : 1000000 ^ 27 <= (1000000 ^ 27) * carry).
    {
      replace (1000000 ^ 27) with ((1000000 ^ 27) * 1) at 1 by ring.
      apply Z.mul_le_mono_nonneg_l; [apply Z.pow_nonneg; lia|lia].
    }
    set (capacity := 1000000 ^ 27) in *.
    set (product := capacity * carry) in *.
    set (result := P1066LimbValue (Znth length rows nil)) in *.
    set (coefficient := LucasBinomialCoefficient available (length - 1) * factor) in *.
    clearbody capacity product result coefficient.
    clear - Hproduct Hbound Hnonneg PreH21.
    lia.
  }
  pose proof (radix_binomial_step_clamped__multiply_exit available length
    ltac:(lia) ltac:(lia)) as Hstep.
  assert (Hfactor : Z.max 0 (available - length + 1) = factor).
  { destruct (Z_le_gt_dec length available); [rewrite Z.max_r|rewrite Z.max_l]; lia. }
  rewrite Hfactor in Hstep.
  assert (Hvalue : P1066LimbValue (Znth length rows nil) =
    length * LucasBinomialCoefficient available length).
  {
    rewrite Hcarry, Z.mul_0_r, Z.add_0_r in PreH21.
    rewrite Z.mul_comm, Hstep.
    exact PreH21.
  }
  Exists rows (Znth length rows nil).
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  split_pure_spatial.
  - cancel (IntArray2.full choose 512 27 rows).
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    rewrite !Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_build_binomial_row_entail_wit_6_2 : build_binomial_row_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hlimb : limb = 27) by lia.
  subst limb.
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) in *
    by lia.
  rewrite (Znth_indep rows (length - 1) (@inhabitant (list Z) _) nil) in *
    by lia.
  add_pure (Zlength (Znth length rows nil) = 27) as Hcurrent.
  {
    sep_apply (IntArray2.full_split_to_missing_i choose length 512 27 rows ltac:(lia)).
    prop_apply_p (IntArray.full_Zlength
      (IntArray2.row_addr choose 27 length) 27 (Znth length rows nil)).
    Intros_p Hshape.
    dump_pre_spatial.
    exact Hshape.
  }
  add_pure (Zlength (Znth (length - 1) rows nil) = 27) as Hprevious.
  {
    sep_apply (IntArray2.full_split_to_missing_i choose (length - 1) 512 27 rows ltac:(lia)).
    prop_apply_p (IntArray.full_Zlength
      (IntArray2.row_addr choose 27 (length - 1)) 27 (Znth (length - 1) rows nil)).
    Intros_p Hshape.
    dump_pre_spatial.
    exact Hshape.
  }
  rewrite (sublist_self (Znth length rows nil) 27 ltac:(lia)) in PreH19, PreH20, PreH21.
  rewrite (sublist_self (Znth (length - 1) rows nil) 27 ltac:(lia)) in PreH21.
  pose proof (proj2 (PreH8 (length - 1) ltac:(lia))) as Hprev.
  rewrite Hprev in PreH21.
  pose proof (multiply_product_bound__multiply_exit available (length - 1) factor
    ltac:(lia) ltac:(lia)) as Hbound.
  pose proof (multiply_nonnegative_limbs__multiply_exit _ PreH19) as Hnonneg.
  assert (Hcarry : carry = 0).
  {
    destruct (Z.eq_dec carry 0) as [Hzero|Hnonzero]; [exact Hzero|].
    assert (Hproduct : 1000000 ^ 27 <= (1000000 ^ 27) * carry).
    {
      replace (1000000 ^ 27) with ((1000000 ^ 27) * 1) at 1 by ring.
      apply Z.mul_le_mono_nonneg_l; [apply Z.pow_nonneg; lia|lia].
    }
    set (capacity := 1000000 ^ 27) in *.
    set (product := capacity * carry) in *.
    set (result := P1066LimbValue (Znth length rows nil)) in *.
    set (coefficient := LucasBinomialCoefficient available (length - 1) * factor) in *.
    clearbody capacity product result coefficient.
    clear - Hproduct Hbound Hnonneg PreH21.
    lia.
  }
  pose proof (radix_binomial_step_clamped__multiply_exit available length
    ltac:(lia) ltac:(lia)) as Hstep.
  assert (Hfactor : Z.max 0 (available - length + 1) = factor).
  { destruct (Z_le_gt_dec length available); [rewrite Z.max_r|rewrite Z.max_l]; lia. }
  rewrite Hfactor in Hstep.
  assert (Hvalue : P1066LimbValue (Znth length rows nil) =
    length * LucasBinomialCoefficient available length).
  {
    rewrite Hcarry, Z.mul_0_r, Z.add_0_r in PreH21.
    rewrite Z.mul_comm, Hstep.
    exact PreH21.
  }
  Exists rows (Znth length rows nil).
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  split_pure_spatial.
  - cancel (IntArray2.full choose 512 27 rows).
  - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
    rewrite !Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_build_binomial_row_entail_wit_7_1 : build_binomial_row_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (row := Znth length rows (@inhabitant (list Z) _)) in *.
  set (dividend := (remainder * 1000000 + Znth limb row 0)%Z) in *.
  set (after := replace_Znth limb (Z.quot dividend length) row) in *.
  set (table := replace_Znth length after rows) in *.
  prop_apply_p (IntArray2.full_Zlength choose 512 27 table).
  Intros_p Htable.
  assert (Hrows : Zlength rows = 512).
  { unfold table in Htable. now rewrite Zlength_replace_Znth in Htable. }
  add_pure (Zlength (Znth length table nil) = 27) as Hcols.
  {
    assert (Hindex : 0 <= length < 512) by lia.
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i choose length 512 27 table Hindex).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr choose 27 length) 27
      (Znth length table nil)).
    Intros_p Hshape.
    dump_pre_spatial. exact Hshape.
  }
  assert (Hrow : Zlength row = 27).
  { unfold table in Hcols.
    rewrite Znth_replace_Znth_Same in Hcols by lia.
    unfold after in Hcols. now rewrite Zlength_replace_Znth in Hcols. }
  assert (Hcell : Znth length table (@inhabitant (list Z) _) = after).
  { unfold table. apply Znth_replace_Znth_Same. lia. }
  pose proof (division_transition__divide_step row product limb length remainder
      ltac:(lia) Hrow ltac:(assumption) ltac:(lia) ltac:(lia)
      ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption))
    as Htransition.
  fold dividend after in Htransition.
  destruct Htransition as [[Hremlo Hremhi] [Hdigitslo [Hdigitshi [Hprefix Hvalue]]]].
  Exists table product.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold table. apply preserve_earlier_rows__divide_step; [lia | assumption].
    + rewrite Hcell. exact Hdigitslo.
    + rewrite Hcell. exact Hdigitshi.
    + rewrite Hcell. replace (limb - 1 + 1)%Z with limb by lia. exact Hprefix.
    + rewrite Hcell. replace (limb - 1 + 1)%Z with limb by lia. exact Hvalue.
Qed.

Lemma proof_of_build_binomial_row_entail_wit_7_2 : build_binomial_row_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (row := Znth length rows (@inhabitant (list Z) _)) in *.
  set (dividend := (remainder * 1000000 + Znth limb row 0)%Z) in *.
  set (after := replace_Znth limb (Z.quot dividend length) row) in *.
  set (table := replace_Znth length after rows) in *.
  prop_apply_p (IntArray2.full_Zlength choose 512 27 table).
  Intros_p Htable.
  assert (Hrows : Zlength rows = 512).
  { unfold table in Htable. now rewrite Zlength_replace_Znth in Htable. }
  add_pure (Zlength (Znth length table nil) = 27) as Hcols.
  {
    assert (Hindex : 0 <= length < 512) by lia.
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i choose length 512 27 table Hindex).
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr choose 27 length) 27
      (Znth length table nil)).
    Intros_p Hshape.
    dump_pre_spatial. exact Hshape.
  }
  assert (Hrow : Zlength row = 27).
  { unfold table in Hcols.
    rewrite Znth_replace_Znth_Same in Hcols by lia.
    unfold after in Hcols. now rewrite Zlength_replace_Znth in Hcols. }
  assert (Hcell : Znth length table (@inhabitant (list Z) _) = after).
  { unfold table. apply Znth_replace_Znth_Same. lia. }
  pose proof (division_transition__divide_step row product limb length remainder
      ltac:(lia) Hrow ltac:(assumption) ltac:(lia) ltac:(lia)
      ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption))
    as Htransition.
  fold dividend after in Htransition.
  destruct Htransition as [[Hremlo Hremhi] [Hdigitslo [Hdigitshi [Hprefix Hvalue]]]].
  Exists table product.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + unfold table. apply preserve_earlier_rows__divide_step; [lia | assumption].
    + rewrite Hcell. exact Hdigitslo.
    + rewrite Hcell. exact Hdigitshi.
    + rewrite Hcell. replace (limb - 1 + 1)%Z with limb by lia. exact Hprefix.
    + rewrite Hcell. replace (limb - 1 + 1)%Z with limb by lia. exact Hvalue.
Qed.

Lemma proof_of_build_binomial_row_entail_wit_8_1 : build_binomial_row_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(fail).
  Exists rows.
  split_pure_spatial.
  - cancel (IntArray2.full choose 512 27 rows).
  - split_pures; try solve [dump_pre_spatial; lia].
    prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
    Intros_p Hrows.
    assert (Hindex : 0 <= length < 512) by lia.
    sep_apply (IntArray2.full_split_to_missing_i choose length 512 27 rows Hindex).
    prop_apply_p (IntArray.full_Zlength
      (IntArray2.row_addr choose 27 length) 27 (Znth length rows nil)).
    Intros_p Hrow.
    dump_pre_spatial.
    replace limb with (-1) in PreH22 by lia.
    change (P1066LimbValue (sublist 0 27 (Znth length rows (@inhabitant (list Z) _)))
      * length + remainder = P1066LimbValue (sublist 0 27 product)) in PreH22.
    assert (Hdefault : Znth length rows (@inhabitant (list Z) _) = Znth length rows nil).
    { apply Znth_indep. lia. }
    replace (length + 1 - 1) with length by lia.
    eapply binomial_prefix_after_division__division_exit
      with (quotient := Znth length rows (@inhabitant (list Z) _))
           (product := product) (remainder := remainder); try eassumption.
    + now rewrite Hdefault.
    + lia.
Qed.

Lemma proof_of_build_binomial_row_entail_wit_8_2 : build_binomial_row_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(fail).
  Exists rows.
  split_pure_spatial.
  - cancel (IntArray2.full choose 512 27 rows).
  - split_pures; try solve [dump_pre_spatial; lia].
    prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
    Intros_p Hrows.
    assert (Hindex : 0 <= length < 512) by lia.
    sep_apply (IntArray2.full_split_to_missing_i choose length 512 27 rows Hindex).
    prop_apply_p (IntArray.full_Zlength
      (IntArray2.row_addr choose 27 length) 27 (Znth length rows nil)).
    Intros_p Hrow.
    dump_pre_spatial.
    replace limb with (-1) in PreH22 by lia.
    change (P1066LimbValue (sublist 0 27 (Znth length rows (@inhabitant (list Z) _)))
      * length + remainder = P1066LimbValue (sublist 0 27 product)) in PreH22.
    assert (Hdefault : Znth length rows (@inhabitant (list Z) _) = Znth length rows nil).
    { apply Znth_indep. lia. }
    replace (length + 1 - 1) with length by lia.
    eapply binomial_prefix_after_division__division_exit
      with (quotient := Znth length rows (@inhabitant (list Z) _))
           (product := product) (remainder := remainder); try eassumption.
    + now rewrite Hdefault.
    + lia.
Qed.

Lemma proof_of_build_binomial_row_return_wit_1_split_goal_1 : build_binomial_row_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace limit with (length - 1) by lia. assumption.
Qed.

Lemma proof_of_build_binomial_row_return_wit_1 : build_binomial_row_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_build_binomial_row_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_add_binomial_safety_wit_4_split_goal_1 : add_binomial_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (f_equal (fun digits => Znth 0 digits 0) PreH14) as Hsame_digit.
  cbn beta in Hsame_digit.
  rewrite !Znth_sublist in Hsame_digit by lia.
  change (Znth limb result 0 = Znth limb input 0) in Hsame_digit.
  pose proof (bounded_z_nth__limb_safety input limb PreH8 PreH9) as Hanswer_bound.
  pose proof (bounded_z_nth__limb_safety _ limb PreH10 PreH11) as Hrow_bound.
  lia.
Qed.

Lemma proof_of_add_binomial_safety_wit_4_split_goal_2 : add_binomial_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (f_equal (fun digits => Znth 0 digits 0) PreH14) as Hsame_digit.
  cbn beta in Hsame_digit.
  rewrite !Znth_sublist in Hsame_digit by lia.
  change (Znth limb result 0 = Znth limb input 0) in Hsame_digit.
  pose proof (bounded_z_nth__limb_safety input limb PreH8 PreH9) as Hanswer_bound.
  pose proof (bounded_z_nth__limb_safety _ limb PreH10 PreH11) as Hrow_bound.
  lia.
Qed.

Lemma proof_of_add_binomial_safety_wit_4 : add_binomial_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_add_binomial_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_add_binomial_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_add_binomial_safety_wit_5_split_goal_1 : add_binomial_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (f_equal (fun digits => Znth 0 digits 0) PreH14) as Hsame_digit.
  cbn beta in Hsame_digit.
  rewrite !Znth_sublist in Hsame_digit by lia.
  change (Znth limb result 0 = Znth limb input 0) in Hsame_digit.
  pose proof (bounded_z_nth__limb_safety input limb PreH8 PreH9) as Hanswer_bound.
  pose proof (bounded_z_nth__limb_safety _ limb PreH10 PreH11) as Hrow_bound.
  lia.
Qed.

Lemma proof_of_add_binomial_safety_wit_5_split_goal_2 : add_binomial_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (f_equal (fun digits => Znth 0 digits 0) PreH14) as Hsame_digit.
  cbn beta in Hsame_digit.
  rewrite !Znth_sublist in Hsame_digit by lia.
  change (Znth limb result 0 = Znth limb input 0) in Hsame_digit.
  pose proof (bounded_z_nth__limb_safety input limb PreH8 PreH9) as Hanswer_bound.
  pose proof (bounded_z_nth__limb_safety _ limb PreH10 PreH11) as Hrow_bound.
  lia.
Qed.

Lemma proof_of_add_binomial_safety_wit_5 : add_binomial_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_add_binomial_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_add_binomial_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_add_binomial_entail_wit_1_split_goal_1 : add_binomial_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite !Zsublist_nil by lia; reflexivity.
Qed.

Lemma proof_of_add_binomial_entail_wit_1_split_goal_2 : add_binomial_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite !Zsublist_nil by lia; constructor.
Qed.

Lemma proof_of_add_binomial_entail_wit_1_split_goal_3 : add_binomial_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite !Zsublist_nil by lia; constructor.
Qed.

Lemma proof_of_add_binomial_entail_wit_1 : add_binomial_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_add_binomial_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_add_binomial_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_add_binomial_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_add_binomial_entail_wit_2 : add_binomial_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  add_pure (Zlength rows = 512) as Hrows.
  { sep_apply (IntArray2.full_Zlength choose 512 27 rows).
    Intros_p H. dump_pre_spatial. exact H. }
  add_pure (Zlength (Znth length rows (@inhabitant (list Z) _)) = 27) as Hrow.
  { sep_apply (IntArray2.full_split_to_missing_i choose length 512 27 rows ltac:(lia)).
    sep_apply (IntArray2.ElemArray.full_Zlength
      (IntArray2.row_addr choose 27 length) 27 (Znth length rows nil)).
    Intros_p H. dump_pre_spatial.
    rewrite limb_default_row__add_limb by lia. exact H. }
  set (r := Znth length rows (@inhabitant (list Z) _)) in *.
  set (s := Znth limb result 0 + Znth limb r 0 + carry).
  set (updated := replace_Znth limb (Z.rem s 1000000) result) in *.
  add_pure (Zlength updated = 27) as Hupdated.
  { sep_apply (IntArray.full_Zlength answer 27 updated).
    Intros_p H. dump_pre_spatial. exact H. }
  assert (Hresult : Zlength result = 27).
  { unfold updated in Hupdated. rewrite Zlength_replace_Znth in Hupdated. exact Hupdated. }
  assert (Hi : 0 <= limb < 27) by lia.
  destruct (limb_suffix_input__add_limb result input limb 27 Hi Hresult PreH14)
    as [Hin [Hd Hrest]].
  pose proof (limb_index_value__add_limb _ input limb PreH8 ltac:(lia)) as Ha0.
  pose proof (limb_index_value__add_limb _ input limb PreH9 ltac:(lia)) as Ha1.
  pose proof (limb_index_value__add_limb _ r limb PreH10 ltac:(lia)) as Hb0.
  pose proof (limb_index_value__add_limb _ r limb PreH11 ltac:(lia)) as Hb1.
  change (999999 >= Znth limb input 0) in Ha1.
  change (999999 >= Znth limb r 0) in Hb1.
  destruct (limb_add_digits__add_limb (Znth limb result 0) (Znth limb r 0) carry
              ltac:(rewrite Hd; lia) ltac:(lia) ltac:(lia)) as [Hrem [Hquot Hsum]].
  change (0 <= Z.rem s 1000000 < 1000000) in Hrem.
  change (0 <= Z.quot s 1000000 <= 1) in Hquot.
  change (Z.rem s 1000000 + 1000000 * Z.quot s 1000000 = s) in Hsum.
  Exists updated.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      try (change (0 <= Z.quot s 1000000); lia);
      try (change (Z.quot s 1000000 <= 1); lia);
      try assumption; try lia.
    + unfold updated. apply limb_prefix_replace_forall__add_limb; [lia | exact PreH12 | lia].
    + unfold updated. apply limb_prefix_replace_forall__add_limb; [lia | exact PreH13 | change (999999 >= Z.rem s 1000000); lia].
    + unfold updated. rewrite limb_sublist_replace_away__add_limb by lia. exact Hrest.
    + unfold updated.
      eapply limb_value_add_progress__add_limb with (carry := carry); [lia | lia | lia | exact PreH17 |].
      unfold s. rewrite <- Hd. exact Hsum.
Qed.

Lemma proof_of_add_binomial_return_wit_1 : add_binomial_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  add_pure (Zlength rows = 512) as Hrows.
  { sep_apply (IntArray2.full_Zlength choose 512 27 rows).
    Intros_p H. dump_pre_spatial. exact H. }
  add_pure (Zlength (Znth length rows (@inhabitant (list Z) _)) = 27) as Hrow.
  { sep_apply (IntArray2.full_split_to_missing_i choose length 512 27 rows ltac:(lia)).
    sep_apply (IntArray2.ElemArray.full_Zlength
      (IntArray2.row_addr choose 27 length) 27 (Znth length rows nil)).
    Intros_p H. dump_pre_spatial.
    rewrite limb_default_row__add_limb by lia. exact H. }
  add_pure (Zlength result = 27) as Hresult.
  { sep_apply (IntArray.full_Zlength answer 27 result).
    Intros_p H. dump_pre_spatial. exact H. }
  assert (Hlimb : limb = 27) by lia.
  subst limb.
  rewrite !sublist_self in PreH12, PreH13 by lia.
  rewrite (sublist_self result 27), (sublist_self (Znth length rows (@inhabitant (list Z) _)) 27) in PreH17 by lia.
  Exists result.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption.
    eapply limb_modular_finish__add_limb with (n := 27) (carry := carry); try assumption; lia.
Qed.

Lemma proof_of_subtract_binomial_safety_wit_4_split_goal_1 : subtract_binomial_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (f_equal (fun digits => Znth 0 digits 0) PreH14) as Hsame_digit.
  cbn beta in Hsame_digit.
  rewrite !Znth_sublist in Hsame_digit by lia.
  change (Znth limb result 0 = Znth limb input 0) in Hsame_digit.
  pose proof (bounded_z_nth__limb_safety input limb PreH8 PreH9) as Hanswer_bound.
  pose proof (bounded_z_nth__limb_safety _ limb PreH10 PreH11) as Hrow_bound.
  lia.
Qed.

Lemma proof_of_subtract_binomial_safety_wit_4_split_goal_2 : subtract_binomial_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (f_equal (fun digits => Znth 0 digits 0) PreH14) as Hsame_digit.
  cbn beta in Hsame_digit.
  rewrite !Znth_sublist in Hsame_digit by lia.
  change (Znth limb result 0 = Znth limb input 0) in Hsame_digit.
  pose proof (bounded_z_nth__limb_safety input limb PreH8 PreH9) as Hanswer_bound.
  pose proof (bounded_z_nth__limb_safety _ limb PreH10 PreH11) as Hrow_bound.
  lia.
Qed.

Lemma proof_of_subtract_binomial_safety_wit_4 : subtract_binomial_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_subtract_binomial_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_subtract_binomial_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_subtract_binomial_safety_wit_5_split_goal_1 : subtract_binomial_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (f_equal (fun digits => Znth 0 digits 0) PreH14) as Hsame_digit.
  cbn beta in Hsame_digit.
  rewrite !Znth_sublist in Hsame_digit by lia.
  change (Znth limb result 0 = Znth limb input 0) in Hsame_digit.
  pose proof (bounded_z_nth__limb_safety input limb PreH8 PreH9) as Hanswer_bound.
  pose proof (bounded_z_nth__limb_safety _ limb PreH10 PreH11) as Hrow_bound.
  lia.
Qed.

Lemma proof_of_subtract_binomial_safety_wit_5_split_goal_2 : subtract_binomial_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (f_equal (fun digits => Znth 0 digits 0) PreH14) as Hsame_digit.
  cbn beta in Hsame_digit.
  rewrite !Znth_sublist in Hsame_digit by lia.
  change (Znth limb result 0 = Znth limb input 0) in Hsame_digit.
  pose proof (bounded_z_nth__limb_safety input limb PreH8 PreH9) as Hanswer_bound.
  pose proof (bounded_z_nth__limb_safety _ limb PreH10 PreH11) as Hrow_bound.
  lia.
Qed.

Lemma proof_of_subtract_binomial_safety_wit_5 : subtract_binomial_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_subtract_binomial_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_subtract_binomial_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_1_split_goal_1 : subtract_binomial_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_subtract_binomial_entail_wit_1_split_goal_2 : subtract_binomial_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    rewrite !Zsublist_nil by lia; constructor.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_1_split_goal_3 : subtract_binomial_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
    rewrite !Zsublist_nil by lia; constructor.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_1 : subtract_binomial_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_subtract_binomial_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_subtract_binomial_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_subtract_binomial_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_2_1_split_goal_1 : subtract_binomial_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdigit : Znth limb result 0 = Znth limb input 0).
  { rewrite <- !(sub_suffix_head__sub_limb _ limb 27) by lia. now rewrite PreH15. }
  pose proof (sub_digit_bound__sub_limb input limb ltac:(lia) PreH9 PreH10) as Hleft.
  pose proof (sub_digit_bound__sub_limb (Znth length rows (@inhabitant (list Z) _)) limb ltac:(lia) PreH11 PreH12) as Hright.
  assert (Hcanonical : 0 <= (Znth limb result 0 - Znth limb (Znth length rows (@inhabitant (list Z) _)) 0 - borrow + 1000000) <= 999999) by lia.
  apply (sub_step_value__sub_limb result input (Znth length rows (@inhabitant (list Z) _)) limb borrow); try assumption; lia.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_2_1_split_goal_2 : subtract_binomial_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite sub_suffix_write__sub_limb by lia.
  rewrite !(sub_suffix_tail__sub_limb _ limb 27) by lia.
  now rewrite PreH15.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_2_1_split_goal_3 : subtract_binomial_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdigit : Znth limb result 0 = Znth limb input 0).
  { rewrite <- !(sub_suffix_head__sub_limb _ limb 27) by lia. now rewrite PreH15. }
  pose proof (sub_digit_bound__sub_limb input limb ltac:(lia) PreH9 PreH10) as Hleft.
  pose proof (sub_digit_bound__sub_limb (Znth length rows (@inhabitant (list Z) _)) limb ltac:(lia) PreH11 PreH12) as Hright.
  assert (Hcanonical : 0 <= (Znth limb result 0 - Znth limb (Znth length rows (@inhabitant (list Z) _)) 0 - borrow + 1000000) <= 999999) by lia.
  apply sub_prefix_write_forall__sub_limb; try assumption; lia.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_2_1_split_goal_4 : subtract_binomial_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdigit : Znth limb result 0 = Znth limb input 0).
  { rewrite <- !(sub_suffix_head__sub_limb _ limb 27) by lia. now rewrite PreH15. }
  pose proof (sub_digit_bound__sub_limb input limb ltac:(lia) PreH9 PreH10) as Hleft.
  pose proof (sub_digit_bound__sub_limb (Znth length rows (@inhabitant (list Z) _)) limb ltac:(lia) PreH11 PreH12) as Hright.
  assert (Hcanonical : 0 <= (Znth limb result 0 - Znth limb (Znth length rows (@inhabitant (list Z) _)) 0 - borrow + 1000000) <= 999999) by lia.
  apply sub_prefix_write_forall__sub_limb; try assumption; lia.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_2_1 : subtract_binomial_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_subtract_binomial_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_subtract_binomial_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_subtract_binomial_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_subtract_binomial_entail_wit_2_1_split_goal_4.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_2_2_split_goal_1 : subtract_binomial_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdigit : Znth limb result 0 = Znth limb input 0).
  { rewrite <- !(sub_suffix_head__sub_limb _ limb 27) by lia. now rewrite PreH15. }
  pose proof (sub_digit_bound__sub_limb input limb ltac:(lia) PreH9 PreH10) as Hleft.
  pose proof (sub_digit_bound__sub_limb (Znth length rows (@inhabitant (list Z) _)) limb ltac:(lia) PreH11 PreH12) as Hright.
  assert (Hcanonical : 0 <= (Znth limb result 0 - Znth limb (Znth length rows (@inhabitant (list Z) _)) 0 - borrow) <= 999999) by lia.
  apply (sub_step_value__sub_limb result input (Znth length rows (@inhabitant (list Z) _)) limb borrow); try assumption; lia.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_2_2_split_goal_2 : subtract_binomial_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite sub_suffix_write__sub_limb by lia.
  rewrite !(sub_suffix_tail__sub_limb _ limb 27) by lia.
  now rewrite PreH15.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_2_2_split_goal_3 : subtract_binomial_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdigit : Znth limb result 0 = Znth limb input 0).
  { rewrite <- !(sub_suffix_head__sub_limb _ limb 27) by lia. now rewrite PreH15. }
  pose proof (sub_digit_bound__sub_limb input limb ltac:(lia) PreH9 PreH10) as Hleft.
  pose proof (sub_digit_bound__sub_limb (Znth length rows (@inhabitant (list Z) _)) limb ltac:(lia) PreH11 PreH12) as Hright.
  assert (Hcanonical : 0 <= (Znth limb result 0 - Znth limb (Znth length rows (@inhabitant (list Z) _)) 0 - borrow) <= 999999) by lia.
  apply sub_prefix_write_forall__sub_limb; try assumption; lia.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_2_2_split_goal_4 : subtract_binomial_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hdigit : Znth limb result 0 = Znth limb input 0).
  { rewrite <- !(sub_suffix_head__sub_limb _ limb 27) by lia. now rewrite PreH15. }
  pose proof (sub_digit_bound__sub_limb input limb ltac:(lia) PreH9 PreH10) as Hleft.
  pose proof (sub_digit_bound__sub_limb (Znth length rows (@inhabitant (list Z) _)) limb ltac:(lia) PreH11 PreH12) as Hright.
  assert (Hcanonical : 0 <= (Znth limb result 0 - Znth limb (Znth length rows (@inhabitant (list Z) _)) 0 - borrow) <= 999999) by lia.
  apply sub_prefix_write_forall__sub_limb; try assumption; lia.
Qed.

Lemma proof_of_subtract_binomial_entail_wit_2_2 : subtract_binomial_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_subtract_binomial_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_subtract_binomial_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_subtract_binomial_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_subtract_binomial_entail_wit_2_2_split_goal_4.
Qed.

Lemma proof_of_subtract_binomial_return_wit_1 : subtract_binomial_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (limb = 27) by lia. subst limb.
  prop_apply_p (IntArray.full_Zlength answer 27 result).
  Intros_p Hresult.
  assert (Hidx : 0 <= length < 512) by lia.
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  add_pure (Zlength (Znth length rows (@inhabitant (list Z) _)) = 27) as Hrow.
  {
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i choose length 512 27 rows Hidx).
    rewrite (Znth_indep rows length nil (@inhabitant (list Z) _)) by lia.
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr choose 27 length)
                    27 (Znth length rows (@inhabitant (list Z) _))).
    Intros_p Hlen. dump_pre_spatial. exact Hlen.
  }
  rewrite (sublist_self result 27) in PreH12, PreH13, PreH17 by lia.
  rewrite (sublist_self (Znth length rows (@inhabitant (list Z) _)) 27) in PreH17 by lia.
  Exists result.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption.
    eapply sub_return_value__sub_limb; eauto; lia.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_1_split_goal_1 : count_increasing_radix_numbers_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(reflexivity).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_1 : count_increasing_radix_numbers_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_2_split_goal_1 : count_increasing_radix_numbers_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite PreH10, Z.pow_add_r by lia.
  change (2 ^ bit * 2 = 2 ^ bit * 2).
  reflexivity.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_2_split_goal_2 : count_increasing_radix_numbers_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite PreH10.
  replace (2 ^ bit * 2) with (2 ^ (bit + 1)) by
    (rewrite Z.pow_add_r by lia; reflexivity).
  change (2 ^ (bit + 1) <= 2 ^ 9).
  apply Z.pow_le_mono_r; lia.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_2 : count_increasing_radix_numbers_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_1 : count_increasing_radix_numbers_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (change (Forall _ nil); constructor).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_2 : count_increasing_radix_numbers_entail_wit_3_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (change (Forall _ nil); constructor).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_3 : count_increasing_radix_numbers_entail_wit_3_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.rem_mod_nonneg by lia; pose proof (Z.mod_pos_bound w k ltac:(lia)); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_4 : count_increasing_radix_numbers_entail_wit_3_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.rem_mod_nonneg by lia; pose proof (Z.mod_pos_bound w k ltac:(lia)); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_5 : count_increasing_radix_numbers_entail_wit_3_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.quot_div_nonneg by lia; apply Z.div_le_upper_bound; nia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_6 : count_increasing_radix_numbers_entail_wit_3_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (assert (2 ^ 1 <= 2 ^ bit) by (apply Z.pow_le_mono_r; lia); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_7 : count_increasing_radix_numbers_entail_wit_3_1_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (replace k with bit by lia; lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_1 : count_increasing_radix_numbers_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_2.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_3.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_4.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_5.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_6.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_1_split_goal_7.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_1 : count_increasing_radix_numbers_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (change (Forall _ nil); constructor).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_2 : count_increasing_radix_numbers_entail_wit_3_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (change (Forall _ nil); constructor).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_3 : count_increasing_radix_numbers_entail_wit_3_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.quot_div_nonneg by lia; pose proof (Z.div_pos w k ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_4 : count_increasing_radix_numbers_entail_wit_3_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.rem_mod_nonneg by lia; pose proof (Z.mod_pos_bound w k ltac:(lia)); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_5 : count_increasing_radix_numbers_entail_wit_3_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.quot_div_nonneg by lia; pose proof (Z.div_pos w k ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_6 : count_increasing_radix_numbers_entail_wit_3_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (assert (2 ^ 1 <= 2 ^ bit) by (apply Z.pow_le_mono_r; lia); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_7 : count_increasing_radix_numbers_entail_wit_3_2_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (replace k with bit by lia; lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_2 : count_increasing_radix_numbers_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_2.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_3.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_4.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_5.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_6.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_2_split_goal_7.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_1 : count_increasing_radix_numbers_entail_wit_3_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (change (Forall _ nil); constructor).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_2 : count_increasing_radix_numbers_entail_wit_3_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (change (Forall _ nil); constructor).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_3 : count_increasing_radix_numbers_entail_wit_3_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.rem_mod_nonneg by lia; pose proof (Z.mod_pos_bound w k ltac:(lia)); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_4 : count_increasing_radix_numbers_entail_wit_3_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.rem_mod_nonneg by lia; pose proof (Z.mod_pos_bound w k ltac:(lia)); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_5 : count_increasing_radix_numbers_entail_wit_3_3_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (assert (2 ^ 1 <= 2 ^ bit) by (apply Z.pow_le_mono_r; lia); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_6 : count_increasing_radix_numbers_entail_wit_3_3_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (replace k with bit by lia; lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_3 : count_increasing_radix_numbers_entail_wit_3_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_2.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_3.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_4.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_5.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_3_split_goal_6.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_1 : count_increasing_radix_numbers_entail_wit_3_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (change (Forall _ nil); constructor).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_2 : count_increasing_radix_numbers_entail_wit_3_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (change (Forall _ nil); constructor).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_3 : count_increasing_radix_numbers_entail_wit_3_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (pose proof (Z.mod_pos_bound w k ltac:(lia)) as Hrem; rewrite <- Z.rem_mod_nonneg in Hrem by lia; lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_4 : count_increasing_radix_numbers_entail_wit_3_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.quot_div_nonneg by lia; pose proof (Z.div_pos w k ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_5 : count_increasing_radix_numbers_entail_wit_3_4_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.rem_mod_nonneg by lia; pose proof (Z.mod_pos_bound w k ltac:(lia)); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_6 : count_increasing_radix_numbers_entail_wit_3_4_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.quot_div_nonneg by lia; pose proof (Z.div_pos w k ltac:(lia) ltac:(lia)); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_7 : count_increasing_radix_numbers_entail_wit_3_4_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (assert (2 ^ 1 <= 2 ^ bit) by (apply Z.pow_le_mono_r; lia); lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_8 : count_increasing_radix_numbers_entail_wit_3_4_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (replace k with bit by lia; lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_3_4 : count_increasing_radix_numbers_entail_wit_3_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_2.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_3.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_4.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_5.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_6.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_7.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_3_4_split_goal_8.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_4_1_split_goal_1 : count_increasing_radix_numbers_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply zero_prefix_step__count_initialize; [lia | lia | assumption].
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_4_1_split_goal_2 : count_increasing_radix_numbers_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  apply zero_prefix_step__count_initialize; [lia | lia | assumption].
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_4_1 : count_increasing_radix_numbers_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_4_1_split_goal_2.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_4_2_split_goal_1 : count_increasing_radix_numbers_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply zero_prefix_step__count_initialize; [lia | lia | assumption].
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_4_2_split_goal_2 : count_increasing_radix_numbers_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  apply zero_prefix_step__count_initialize; [lia | lia | assumption].
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_4_2 : count_increasing_radix_numbers_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_4_2_split_goal_2.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_4_3_split_goal_1 : count_increasing_radix_numbers_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  apply zero_prefix_step__count_initialize; [lia | lia | assumption].
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_4_3_split_goal_2 : count_increasing_radix_numbers_entail_wit_4_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  apply zero_prefix_step__count_initialize; [lia | lia | assumption].
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_4_3 : count_increasing_radix_numbers_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_4_3_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_4_3_split_goal_2.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_5_1 : count_increasing_radix_numbers_entail_wit_5_1.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_Zlength answer 27 result).
  Intros_p Hlen.
  assert (limb = 27) by lia.
  subst limb.
  assert (Hslice : sublist 0 27 result = result) by (apply sublist_self; lia).
  rewrite Hslice in *.
  assert (Hhigh : Forall (Z.ge 999999) result).
  { apply Forall_forall. intros v Hv.
    match goal with
    | H : Forall (Z.ge 0) result |- _ =>
        rewrite Forall_forall in H; specialize (H v Hv); apply Z.ge_le in H
    end.
    apply Z.le_ge. lia. }
  assert (Hval : P1066LimbValue result = P1066FullLengths available 2).
  { rewrite zero_full_lengths__count_initialize.
    apply zero_prefix_value__count_initialize; assumption. }
  destruct (Z_lt_ge_dec full_2 2) as [Hshort | Hlong]; [Left | Right];
    Exists result rows; split_pure_spatial;
    [repeat progress cancel | split_pures; dump_pre_spatial; first [assumption | lia] |
     repeat progress cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
  all: match goal with |- ?G => idtac G end.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_5_2 : count_increasing_radix_numbers_entail_wit_5_2.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_Zlength answer 27 result).
  Intros_p Hlen.
  assert (limb = 27) by lia.
  subst limb.
  assert (Hslice : sublist 0 27 result = result) by (apply sublist_self; lia).
  rewrite Hslice in *.
  assert (Hhigh : Forall (Z.ge 999999) result).
  { apply Forall_forall. intros v Hv.
    match goal with
    | H : Forall (Z.ge 0) result |- _ =>
        rewrite Forall_forall in H; specialize (H v Hv); apply Z.ge_le in H
    end.
    apply Z.le_ge. lia. }
  assert (Hval : P1066LimbValue result = P1066FullLengths available 2).
  { rewrite zero_full_lengths__count_initialize.
    apply zero_prefix_value__count_initialize; assumption. }
  destruct (Z_lt_ge_dec full_2 2) as [Hshort | Hlong]; [Left | Right];
    Exists result rows; split_pure_spatial;
    [repeat progress cancel | split_pures; dump_pre_spatial; first [assumption | lia] |
     repeat progress cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_5_3 : count_increasing_radix_numbers_entail_wit_5_3.
Proof.
  LLM_pre_process ltac:(lia).
  prop_apply_p (IntArray.full_Zlength answer 27 result).
  Intros_p Hlen.
  assert (limb = 27) by lia.
  subst limb.
  assert (Hslice : sublist 0 27 result = result) by (apply sublist_self; lia).
  rewrite Hslice in *.
  assert (Hhigh : Forall (Z.ge 999999) result).
  { apply Forall_forall. intros v Hv.
    match goal with
    | H : Forall (Z.ge 0) result |- _ =>
        rewrite Forall_forall in H; specialize (H v Hv); apply Z.ge_le in H
    end.
    apply Z.le_ge. lia. }
  assert (Hval : P1066LimbValue result = P1066FullLengths available 2).
  { rewrite zero_full_lengths__count_initialize.
    apply zero_prefix_value__count_initialize; assumption. }
  destruct (Z_lt_ge_dec full_2 2) as [Hshort | Hlong]; [Left | Right];
    Exists result rows; split_pure_spatial;
    [repeat progress cancel | split_pures; dump_pre_spatial; first [assumption | lia] |
     repeat progress cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_6_1_split_goal_1 : count_increasing_radix_numbers_entail_wit_6_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite full_lengths_step__count_sum by lia.
  rewrite PreH3, PreH32.
  rewrite (binomial_row_value__count_sum available limit rows length (@inhabitant (list Z) _))
    by (first [exact PreH25 | lia]).
  reflexivity.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_6_1 : count_increasing_radix_numbers_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_6_1_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_6_2_split_goal_1 : count_increasing_radix_numbers_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite full_lengths_step__count_sum by lia.
  rewrite PreH3, PreH32.
  rewrite (binomial_row_value__count_sum available limit rows length (@inhabitant (list Z) _))
    by (first [exact PreH25 | lia]).
  reflexivity.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_6_2 : count_increasing_radix_numbers_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_6_2_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_6_3_split_goal_1 : count_increasing_radix_numbers_entail_wit_6_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite full_lengths_step__count_sum by lia.
  rewrite PreH3, PreH31.
  rewrite (binomial_row_value__count_sum available limit rows length (@inhabitant (list Z) _))
    by (first [exact PreH24 | lia]).
  reflexivity.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_6_3 : count_increasing_radix_numbers_entail_wit_6_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_6_3_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_7_1_split_goal_1 : count_increasing_radix_numbers_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH31, <- PreH13.
  replace length with (full_2 + 1) by lia.
  reflexivity.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_7_1_split_goal_2 : count_increasing_radix_numbers_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(reflexivity || lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_7_1 : count_increasing_radix_numbers_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_7_1_split_goal_2.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_7_2_split_goal_1 : count_increasing_radix_numbers_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH31, <- PreH13.
  replace length with (full_2 + 1) by lia.
  reflexivity.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_7_2_split_goal_2 : count_increasing_radix_numbers_entail_wit_7_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(reflexivity || lia).
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_7_2 : count_increasing_radix_numbers_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_7_2_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_7_2_split_goal_2.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_8_split_goal_1 : count_increasing_radix_numbers_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite PreH29, Z.pow_add_r by lia.
  change (2 ^ bit * 2 = 2 ^ bit * 2).
  reflexivity.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_8_split_goal_2 : count_increasing_radix_numbers_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite PreH29, PreH7.
  replace (2 ^ bit * 2) with (2 ^ (bit + 1)) by
    (rewrite Z.pow_add_r by lia; reflexivity).
  replace (2 ^ k - 1 + 1) with (2 ^ k) by lia.
  apply Z.pow_le_mono_r; lia.
Qed.

Lemma proof_of_count_increasing_radix_numbers_entail_wit_8 : count_increasing_radix_numbers_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_entail_wit_8_split_goal_2.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_1 : count_increasing_radix_numbers_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hchoose.
  prop_apply_p (IntArray2.full_Zlength restricted 512 27 rows_2).
  Intros_p Hrestricted.
  Exists result_3 rows rows_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption.
    assert (Hbit : bit = spare) by lia.
    assert (Hfull : full_2 = w / k) by
      (rewrite <- Z.quot_div_nonneg by lia; assumption).
    assert (Hspare : spare = w mod k) by
      (rewrite <- Z.rem_mod_nonneg by lia; assumption).
    pose proof (radix_formula_divmod__final_count k w ltac:(lia) ltac:(lia)) as Hcount.
    cbv zeta in Hcount.
    rewrite <- Hfull, <- Hspare in Hcount.
    replace (2 ^ k - 1) with available in Hcount by lia.
    assert (Hnext : Z.max 2 (Z.min full_2 available + 1) = full_2 + 1) by lia.
    assert (Hguard : (Z.ltb 0 spare && Z.leb 1 full_2 && Z.ltb full_2 available)%bool = true).
    { rewrite !Bool.andb_true_iff, !Z.ltb_lt, Z.leb_le. lia. }
    rewrite Hnext, Hguard in Hcount.
    assert (Hparameter : (available - high + 1) = 2 ^ k - 2 ^ spare).
    { subst bit. match goal with H : high = _ |- _ => rewrite H end. lia. }
    assert (Hrow2 : P1066LimbValue (Znth (full_2 + 1) rows (@inhabitant (list Z) _)) =
                    LucasBinomialCoefficient available (full_2 + 1)).
    {
      rewrite (Znth_indep rows (full_2 + 1) (@inhabitant (list Z) _) (@nil Z)) by lia.
      match goal with H : P1066BinomialPrefix available limit rows |- _ =>
        exact (proj2 (H (full_2 + 1) ltac:(lia))) end.
    }
    assert (Hrow3 : P1066LimbValue (Znth (full_2 + 1) rows_2 (@inhabitant (list Z) _)) =
                    LucasBinomialCoefficient (2 ^ k - 2 ^ spare) (full_2 + 1)).
    {
      rewrite (Znth_indep rows_2 (full_2 + 1) (@inhabitant (list Z) _) (@nil Z)) by lia.
      rewrite <- Hparameter.
      match goal with H : P1066BinomialPrefix _ (full_2 + 1) rows_2 |- _ =>
        exact (proj2 (H (full_2 + 1) ltac:(lia))) end.
    }
    rewrite Hcount. lia.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_2_split_goal_1 : count_increasing_radix_numbers_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : full_2 = w / k) by
    (rewrite <- Z.quot_div_nonneg by lia; assumption).
  assert (Hspare : spare = w mod k) by
    (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  pose proof (radix_formula_divmod__final_count k w ltac:(lia) ltac:(lia)) as Hcount.
  cbv zeta in Hcount.
  rewrite <- Hfull, <- Hspare in Hcount.
  replace (2 ^ k - 1) with available in Hcount by lia.
  assert (Hnext : Z.max 2 (Z.min full_2 available + 1) = length) by lia.
  assert (Hguard : (Z.ltb 0 spare && Z.leb 1 full_2 && Z.ltb full_2 available)%bool = false).
  {
    rewrite !Bool.andb_false_iff, !Z.ltb_ge, Z.leb_gt.
    lia.
  }
  rewrite Hnext, Hguard, Z.add_0_r in Hcount.
  rewrite Hcount. assumption.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_2 : count_increasing_radix_numbers_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_3_split_goal_1 : count_increasing_radix_numbers_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : full_2 = w / k) by
    (rewrite <- Z.quot_div_nonneg by lia; assumption).
  assert (Hspare : spare = w mod k) by
    (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  pose proof (radix_formula_divmod__final_count k w ltac:(lia) ltac:(lia)) as Hcount.
  cbv zeta in Hcount.
  rewrite <- Hfull, <- Hspare in Hcount.
  replace (2 ^ k - 1) with available in Hcount by lia.
  assert (Hnext : Z.max 2 (Z.min full_2 available + 1) = length) by lia.
  assert (Hguard : (Z.ltb 0 spare && Z.leb 1 full_2 && Z.ltb full_2 available)%bool = false).
  {
    rewrite !Bool.andb_false_iff, !Z.ltb_ge, Z.leb_gt.
    lia.
  }
  rewrite Hnext, Hguard, Z.add_0_r in Hcount.
  rewrite Hcount. assumption.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_3 : count_increasing_radix_numbers_return_wit_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_4_split_goal_1 : count_increasing_radix_numbers_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : full_2 = w / k) by
    (rewrite <- Z.quot_div_nonneg by lia; assumption).
  assert (Hspare : spare = w mod k) by
    (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  pose proof (radix_formula_divmod__final_count k w ltac:(lia) ltac:(lia)) as Hcount.
  cbv zeta in Hcount.
  rewrite <- Hfull, <- Hspare in Hcount.
  replace (2 ^ k - 1) with available in Hcount by lia.
  assert (Hnext : Z.max 2 (Z.min full_2 available + 1) = length) by lia.
  assert (Hguard : (Z.ltb 0 spare && Z.leb 1 full_2 && Z.ltb full_2 available)%bool = false).
  {
    rewrite !Bool.andb_false_iff, !Z.ltb_ge, Z.leb_gt.
    lia.
  }
  rewrite Hnext, Hguard, Z.add_0_r in Hcount.
  rewrite Hcount. assumption.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_4 : count_increasing_radix_numbers_return_wit_4.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_5_split_goal_1 : count_increasing_radix_numbers_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : full_2 = w / k) by
    (rewrite <- Z.quot_div_nonneg by lia; assumption).
  assert (Hspare : spare = w mod k) by
    (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  pose proof (radix_formula_divmod__final_count k w ltac:(lia) ltac:(lia)) as Hcount.
  cbv zeta in Hcount.
  rewrite <- Hfull, <- Hspare in Hcount.
  replace (2 ^ k - 1) with available in Hcount by lia.
  assert (Hnext : Z.max 2 (Z.min full_2 available + 1) = length) by lia.
  assert (Hguard : (Z.ltb 0 spare && Z.leb 1 full_2 && Z.ltb full_2 available)%bool = false).
  {
    rewrite !Bool.andb_false_iff, !Z.ltb_ge, Z.leb_gt.
    lia.
  }
  rewrite Hnext, Hguard, Z.add_0_r in Hcount.
  rewrite Hcount. assumption.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_5 : count_increasing_radix_numbers_return_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_return_wit_5_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_6_split_goal_1 : count_increasing_radix_numbers_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : full_2 = w / k) by
    (rewrite <- Z.quot_div_nonneg by lia; assumption).
  assert (Hspare : spare = w mod k) by
    (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  pose proof (radix_formula_divmod__final_count k w ltac:(lia) ltac:(lia)) as Hcount.
  cbv zeta in Hcount.
  rewrite <- Hfull, <- Hspare in Hcount.
  replace (2 ^ k - 1) with available in Hcount by lia.
  assert (Hnext : Z.max 2 (Z.min full_2 available + 1) = length) by lia.
  assert (Hguard : (Z.ltb 0 spare && Z.leb 1 full_2 && Z.ltb full_2 available)%bool = false).
  {
    rewrite !Bool.andb_false_iff, !Z.ltb_ge, Z.leb_gt.
    lia.
  }
  rewrite Hnext, Hguard, Z.add_0_r in Hcount.
  rewrite Hcount. assumption.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_6 : count_increasing_radix_numbers_return_wit_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_return_wit_6_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_7_split_goal_1 : count_increasing_radix_numbers_return_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : full_2 = w / k) by
    (rewrite <- Z.quot_div_nonneg by lia; assumption).
  assert (Hspare : spare = w mod k) by
    (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  pose proof (radix_formula_divmod__final_count k w ltac:(lia) ltac:(lia)) as Hcount.
  cbv zeta in Hcount.
  rewrite <- Hfull, <- Hspare in Hcount.
  replace (2 ^ k - 1) with available in Hcount by lia.
  assert (Hnext : Z.max 2 (Z.min full_2 available + 1) = length) by lia.
  assert (Hguard : (Z.ltb 0 spare && Z.leb 1 full_2 && Z.ltb full_2 available)%bool = false).
  {
    rewrite !Bool.andb_false_iff, !Z.ltb_ge, Z.leb_gt.
    lia.
  }
  rewrite Hnext, Hguard, Z.add_0_r in Hcount.
  rewrite Hcount. assumption.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_7 : count_increasing_radix_numbers_return_wit_7.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_return_wit_7_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_8_split_goal_1 : count_increasing_radix_numbers_return_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : full_2 = w / k) by
    (rewrite <- Z.quot_div_nonneg by lia; assumption).
  assert (Hspare : spare = w mod k) by
    (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  pose proof (radix_formula_divmod__final_count k w ltac:(lia) ltac:(lia)) as Hcount.
  cbv zeta in Hcount.
  rewrite <- Hfull, <- Hspare in Hcount.
  replace (2 ^ k - 1) with available in Hcount by lia.
  assert (Hnext : Z.max 2 (Z.min full_2 available + 1) = length) by lia.
  assert (Hguard : (Z.ltb 0 spare && Z.leb 1 full_2 && Z.ltb full_2 available)%bool = false).
  {
    rewrite !Bool.andb_false_iff, !Z.ltb_ge, Z.leb_gt.
    lia.
  }
  rewrite Hnext, Hguard, Z.add_0_r in Hcount.
  rewrite Hcount. assumption.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_8 : count_increasing_radix_numbers_return_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_return_wit_8_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_9_split_goal_1 : count_increasing_radix_numbers_return_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : full_2 = w / k) by
    (rewrite <- Z.quot_div_nonneg by lia; assumption).
  assert (Hspare : spare = w mod k) by
    (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  pose proof (radix_formula_divmod__final_count k w ltac:(lia) ltac:(lia)) as Hcount.
  cbv zeta in Hcount.
  rewrite <- Hfull, <- Hspare in Hcount.
  replace (2 ^ k - 1) with available in Hcount by lia.
  assert (Hnext : Z.max 2 (Z.min full_2 available + 1) = length) by lia.
  assert (Hguard : (Z.ltb 0 spare && Z.leb 1 full_2 && Z.ltb full_2 available)%bool = false).
  {
    rewrite !Bool.andb_false_iff, !Z.ltb_ge, Z.leb_gt.
    lia.
  }
  rewrite Hnext, Hguard, Z.add_0_r in Hcount.
  rewrite Hcount. assumption.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_9 : count_increasing_radix_numbers_return_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_return_wit_9_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_10_split_goal_1 : count_increasing_radix_numbers_return_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hfull : full_2 = w / k) by
    (rewrite <- Z.quot_div_nonneg by lia; assumption).
  assert (Hspare : spare = w mod k) by
    (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  pose proof (radix_formula_divmod__final_count k w ltac:(lia) ltac:(lia)) as Hcount.
  cbv zeta in Hcount.
  rewrite <- Hfull, <- Hspare in Hcount.
  replace (2 ^ k - 1) with available in Hcount by lia.
  assert (Hnext : Z.max 2 (Z.min full_2 available + 1) = length) by lia.
  assert (Hguard : (Z.ltb 0 spare && Z.leb 1 full_2 && Z.ltb full_2 available)%bool = false).
  {
    rewrite !Bool.andb_false_iff, !Z.ltb_ge, Z.leb_gt.
    lia.
  }
  rewrite Hnext, Hguard, Z.add_0_r in Hcount.
  rewrite Hcount. assumption.
Qed.

Lemma proof_of_count_increasing_radix_numbers_return_wit_10 : count_increasing_radix_numbers_return_wit_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_count_increasing_radix_numbers_return_wit_10_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_2_pure_split_goal_1 : count_increasing_radix_numbers_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  assert (0 <= Z.quot w k) by (apply Z.quot_pos; lia).
  lia.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_2_pure : count_increasing_radix_numbers_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_2_pure_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_4_pure_split_goal_1 : count_increasing_radix_numbers_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  apply Z.quot_pos; lia.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_4_pure : count_increasing_radix_numbers_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_4_pure_split_goal_1.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_1 : count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH38 length ltac:(lia)) as [Hd Hv].
  apply Forall_forall. intros x Hx.
  destruct (proj1 (Forall_forall _ _) Hd x Hx) as [Hnonneg Hupper].
  exact Hnonneg.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_2 : count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH38 length ltac:(lia)) as [Hd Hv].
  apply Forall_forall. intros x Hx.
  destruct (proj1 (Forall_forall _ _) Hd x Hx) as [Hnonneg Hupper].
  apply Z.le_ge. lia.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_3 : count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH38 length ltac:(lia)) as [Hd Hv].
  rewrite PreH45, Hv.
  exact (proj1 (radix_sum_plus_bound__count_add_calls available length ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_4 : count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH38 length ltac:(lia)) as [Hd Hv].
  rewrite PreH45, Hv.
  exact (proj2 (radix_sum_plus_bound__count_add_calls available length ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_8_pure : count_increasing_radix_numbers_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_2.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_3.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_8_pure_split_goal_4.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_1 : count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH38 length ltac:(lia)) as [Hd Hv].
  apply Forall_forall. intros x Hx.
  destruct (proj1 (Forall_forall _ _) Hd x Hx) as [Hnonneg Hupper].
  exact Hnonneg.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_2 : count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH38 length ltac:(lia)) as [Hd Hv].
  apply Forall_forall. intros x Hx.
  destruct (proj1 (Forall_forall _ _) Hd x Hx) as [Hnonneg Hupper].
  apply Z.le_ge. lia.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_3 : count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH38 length ltac:(lia)) as [Hd Hv].
  rewrite PreH45, Hv.
  exact (proj1 (radix_sum_plus_bound__count_add_calls available length ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_4 : count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH38 length ltac:(lia)) as [Hd Hv].
  rewrite PreH45, Hv.
  exact (proj2 (radix_sum_plus_bound__count_add_calls available length ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_9_pure : count_increasing_radix_numbers_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_2.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_3.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_9_pure_split_goal_4.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_1 : count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH37 length ltac:(lia)) as [Hd Hv].
  apply Forall_forall. intros x Hx.
  destruct (proj1 (Forall_forall _ _) Hd x Hx) as [Hnonneg Hupper].
  exact Hnonneg.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_2 : count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH37 length ltac:(lia)) as [Hd Hv].
  apply Forall_forall. intros x Hx.
  destruct (proj1 (Forall_forall _ _) Hd x Hx) as [Hnonneg Hupper].
  apply Z.le_ge. lia.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_3 : count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH37 length ltac:(lia)) as [Hd Hv].
  rewrite PreH44, Hv.
  exact (proj1 (radix_sum_plus_bound__count_add_calls available length ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_4 : count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite (Znth_indep rows length (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH37 length ltac:(lia)) as [Hd Hv].
  rewrite PreH44, Hv.
  exact (proj2 (radix_sum_plus_bound__count_add_calls available length ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_10_pure : count_increasing_radix_numbers_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_2.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_3.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_10_pure_split_goal_4.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_1 : count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite <- PreH26.
  rewrite (Znth_indep rows (full_2 + 1) (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH37 (full_2 + 1) ltac:(lia)) as [Hd Hv].
  apply Forall_forall. intros x Hx.
  destruct (proj1 (Forall_forall _ _) Hd x Hx) as [Hnonneg Hupper].
  exact Hnonneg.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_2 : count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite <- PreH26.
  rewrite (Znth_indep rows (full_2 + 1) (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH37 (full_2 + 1) ltac:(lia)) as [Hd Hv].
  apply Forall_forall. intros x Hx.
  destruct (proj1 (Forall_forall _ _) Hd x Hx) as [Hnonneg Hupper].
  apply Z.le_ge. lia.
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_3 : count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite <- PreH26.
  rewrite (Znth_indep rows (full_2 + 1) (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH37 (full_2 + 1) ltac:(lia)) as [Hd Hv].
  rewrite PreH48, Hv.
  exact (proj1 (radix_sum_plus_bound__count_add_calls available (full_2 + 1) ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_4 : count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 512 27 rows).
  Intros_p Hrows.
  dump_pre_spatial.
  rewrite <- PreH26.
  rewrite (Znth_indep rows (full_2 + 1) (@inhabitant (list Z) _) nil) by lia.
  destruct (PreH37 (full_2 + 1) ltac:(lia)) as [Hd Hv].
  rewrite PreH48, Hv.
  exact (proj2 (radix_sum_plus_bound__count_add_calls available (full_2 + 1) ltac:(lia) ltac:(lia))).
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_11_pure : count_increasing_radix_numbers_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_2.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_3.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_11_pure_split_goal_4.




Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_1 : count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  prop_apply (IntArray2.full_Zlength restricted 512 27 rows_2).
  prop_apply (IntArray2.full_Zlength choose 512 27 rows).
  Intros.
  destruct (radix_row_data__count_sub_call (available - high + 1) (full_2 + 1)
    (full_2 + 1) rows_2 (@inhabitant (list Z) ltac:(assumption)) ltac:(lia) ltac:(lia) PreH17)
    as (HrowNonnegative & HrowDigits & HrestrictedValue).
  destruct (radix_row_data__count_sub_call available limit (full_2 + 1)
    rows (@inhabitant (list Z) ltac:(assumption)) ltac:(lia) ltac:(lia) PreH41)
    as (_ & _ & HchooseValue).
  pose proof (radix_difference_bound__count_sub_call available (available - high + 1)
    (full_2 + 1) ltac:(lia) ltac:(lia) ltac:(lia)) as Hdifference.
  rewrite <- PreH30.
  dump_pre_spatial.
  first [exact HrowNonnegative | exact HrowDigits | lia].
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_2 : count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(fail).
  prop_apply (IntArray2.full_Zlength restricted 512 27 rows_2).
  prop_apply (IntArray2.full_Zlength choose 512 27 rows).
  Intros.
  destruct (radix_row_data__count_sub_call (available - high + 1) (full_2 + 1)
    (full_2 + 1) rows_2 (@inhabitant (list Z) ltac:(assumption)) ltac:(lia) ltac:(lia) PreH17)
    as (HrowNonnegative & HrowDigits & HrestrictedValue).
  destruct (radix_row_data__count_sub_call available limit (full_2 + 1)
    rows (@inhabitant (list Z) ltac:(assumption)) ltac:(lia) ltac:(lia) PreH41)
    as (_ & _ & HchooseValue).
  pose proof (radix_difference_bound__count_sub_call available (available - high + 1)
    (full_2 + 1) ltac:(lia) ltac:(lia) ltac:(lia)) as Hdifference.
  rewrite <- PreH30.
  dump_pre_spatial.
  first [exact HrowNonnegative | exact HrowDigits | lia].
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_3 : count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(fail).
  prop_apply (IntArray2.full_Zlength restricted 512 27 rows_2).
  prop_apply (IntArray2.full_Zlength choose 512 27 rows).
  Intros.
  destruct (radix_row_data__count_sub_call (available - high + 1) (full_2 + 1)
    (full_2 + 1) rows_2 (@inhabitant (list Z) ltac:(assumption)) ltac:(lia) ltac:(lia) PreH17)
    as (HrowNonnegative & HrowDigits & HrestrictedValue).
  destruct (radix_row_data__count_sub_call available limit (full_2 + 1)
    rows (@inhabitant (list Z) ltac:(assumption)) ltac:(lia) ltac:(lia) PreH41)
    as (_ & _ & HchooseValue).
  pose proof (radix_difference_bound__count_sub_call available (available - high + 1)
    (full_2 + 1) ltac:(lia) ltac:(lia) ltac:(lia)) as Hdifference.
  rewrite <- PreH30.
  dump_pre_spatial.
  first [exact HrowNonnegative | exact HrowDigits | lia].
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_4 : count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(fail).
  prop_apply (IntArray2.full_Zlength restricted 512 27 rows_2).
  prop_apply (IntArray2.full_Zlength choose 512 27 rows).
  Intros.
  destruct (radix_row_data__count_sub_call (available - high + 1) (full_2 + 1)
    (full_2 + 1) rows_2 (@inhabitant (list Z) ltac:(assumption)) ltac:(lia) ltac:(lia) PreH17)
    as (HrowNonnegative & HrowDigits & HrestrictedValue).
  destruct (radix_row_data__count_sub_call available limit (full_2 + 1)
    rows (@inhabitant (list Z) ltac:(assumption)) ltac:(lia) ltac:(lia) PreH41)
    as (_ & _ & HchooseValue).
  pose proof (radix_difference_bound__count_sub_call available (available - high + 1)
    (full_2 + 1) ltac:(lia) ltac:(lia) ltac:(lia)) as Hdifference.
  rewrite <- PreH30.
  dump_pre_spatial.
  first [exact HrowNonnegative | exact HrowDigits | lia].
Qed.

Lemma proof_of_count_increasing_radix_numbers_partial_solve_wit_13_pure : count_increasing_radix_numbers_partial_solve_wit_13_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_1.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_2.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_3.
  - Goal_apply proof_of_count_increasing_radix_numbers_partial_solve_wit_13_pure_split_goal_4.




Qed.
