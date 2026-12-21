From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2021.P7961 Require Import p7961_goal.
From SimpleC.EE.LLM_bench.NOIP.y2021.P7961 Require Import p7961_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2021.P7961.p7961_lib.
Local Open Scope sac.

Lemma proof_of_modular_product_return_wit_1_split_goal_1 : modular_product_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  pose proof (Z.rem_bound_pos_pos (first * second) 998244353 ltac:(nia) ltac:(lia)) as Hrem.
  rewrite signed_last_nbits_eq by lia.
  lia.
Qed.

Lemma proof_of_modular_product_return_wit_1_split_goal_2 : modular_product_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(intros).
  pose proof (Z.rem_bound_pos_pos (first * second) 998244353 ltac:(nia) ltac:(lia)) as Hrem.
  rewrite signed_last_nbits_eq by lia.
  exact (proj1 Hrem).
Qed.

Lemma proof_of_modular_product_return_wit_1_split_goal_3 : modular_product_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(intros).
  pose proof (Z.rem_bound_pos_pos (first * second) 998244353 ltac:(nia) ltac:(lia)) as Hrem.
  symmetry.
  rewrite signed_last_nbits_eq by lia.
  reflexivity.
Qed.

Lemma proof_of_modular_product_return_wit_1 : modular_product_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_product_return_wit_1_split_goal_1.
  - Goal_apply proof_of_modular_product_return_wit_1_split_goal_2.
  - Goal_apply proof_of_modular_product_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_modular_sum_return_wit_1_split_goal_1 : modular_sum_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  pose proof (Z.quot_rem (first + second) 998244353 ltac:(lia)) as Hdiv.
  pose proof (Z.rem_bound_pos_pos (first + second) 998244353 ltac:(lia) ltac:(lia)) as Hrem.
  lia.
Qed.

Lemma proof_of_modular_sum_return_wit_1 : modular_sum_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_sum_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_modular_sum_return_wit_2_split_goal_1 : modular_sum_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(intros).
  symmetry.
  apply Z.rem_small; lia.
Qed.

Lemma proof_of_modular_sum_return_wit_2 : modular_sum_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_modular_sum_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_build_binomial_table_entail_wit_1_split_goal_1 : build_binomial_table_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold BinomialTablePrefix, TwoIndex.
  intros queried_row queried_column row_range column_range update_domain.
  lia.
Qed.

Lemma proof_of_build_binomial_table_entail_wit_1 : build_binomial_table_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_binomial_table_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_build_binomial_table_entail_wit_2 : build_binomial_table_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (old_row := Znth total coefficients inhabitant).
  set (new_row := replace_Znth 0 1 old_row).
  set (updated := replace_Znth total new_row coefficients).
  prop_apply_p (IntArray2.full_Zlength choose 31 31 updated).
  Intros_p updated_outer_length.
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i choose total 31 31 updated).
  - dump_pre_spatial. lia.
  - prop_apply_p
      (IntArray.full_Zlength (IntArray2.row_addr choose 31 total) 31
        (Znth total updated (@nil Z))).
    Intros_p updated_row_length.
    change (IntArray.full (IntArray2.row_addr choose 31 total) 31
      (Znth total updated (@nil Z))) with
      (IntArray2.ElemArray.full (IntArray2.row_addr choose 31 total) 31
      (Znth total updated (@nil Z))) at 1.
    sep_apply
      (IntArray2.missing_i_merge_to_full choose total 31 31 updated
        (Znth total updated (@nil Z))).
    {
    rewrite (replace_Znth_Znth total updated (@nil Z)).
    assert (old_outer_length : Zlength coefficients = 31).
    { unfold updated in updated_outer_length.
      pose proof (Zlength_replace_Znth__binomial_update
        (A := list Z) total new_row coefficients) as length_equation.
      lia. }
    assert (row_representation : Znth total updated (@nil Z) = new_row) by
      (unfold updated; apply Znth_replace_Znth_Same; lia).
    rewrite row_representation in updated_row_length.
    assert (old_row_length : Zlength old_row = 31).
    { unfold new_row in updated_row_length.
      pose proof (Zlength_replace_Znth__binomial_update
        (A := Z) 0 1 old_row) as length_equation.
      lia. }
    Exists updated.
    split_pure_spatial.
    * cancel (IntArray2.full choose 31 31 updated).
    * split_pures.
      -- dump_pre_spatial. lia.
      -- dump_pre_spatial. lia.
      -- dump_pre_spatial. lia.
      -- dump_pre_spatial. lia.
      -- dump_pre_spatial. lia.
      -- dump_pre_spatial. lia.
      -- dump_pre_spatial.
         apply (BinomialTablePrefix_zero__binomial_update
           coefficients total inhabitant); auto; lia.
    }
    lia.
Qed.

Lemma proof_of_build_binomial_table_entail_wit_3 : build_binomial_table_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (old_row := Znth total coefficients inhabitant).
  set (new_row := replace_Znth picked retval old_row).
  set (updated := replace_Znth total new_row coefficients).
  prop_apply_p (IntArray2.full_Zlength choose 31 31 updated).
  Intros_p updated_outer_length.
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i choose total 31 31 updated).
  - dump_pre_spatial. lia.
  - prop_apply_p
      (IntArray.full_Zlength (IntArray2.row_addr choose 31 total) 31
        (Znth total updated (@nil Z))).
    Intros_p updated_row_length.
    change (IntArray.full (IntArray2.row_addr choose 31 total) 31
      (Znth total updated (@nil Z))) with
      (IntArray2.ElemArray.full (IntArray2.row_addr choose 31 total) 31
      (Znth total updated (@nil Z))) at 1.
    sep_apply
      (IntArray2.missing_i_merge_to_full choose total 31 31 updated
        (Znth total updated (@nil Z))).
    {
    rewrite (replace_Znth_Znth total updated (@nil Z)).
    sep_apply_l_atomic
      (IntArray2.full_split_to_missing_i choose (total - 1) 31 31 updated).
    * dump_pre_spatial. lia.
    * prop_apply_p
        (IntArray.full_Zlength (IntArray2.row_addr choose 31 (total - 1)) 31
          (Znth (total - 1) updated (@nil Z))).
      Intros_p previous_updated_row_length.
      change (IntArray.full
        (IntArray2.row_addr choose 31 (total - 1)) 31
        (Znth (total - 1) updated (@nil Z))) with
        (IntArray2.ElemArray.full
        (IntArray2.row_addr choose 31 (total - 1)) 31
        (Znth (total - 1) updated (@nil Z))) at 1.
      sep_apply
        (IntArray2.missing_i_merge_to_full choose (total - 1) 31 31 updated
          (Znth (total - 1) updated (@nil Z))).
      {
      rewrite (replace_Znth_Znth (total - 1) updated (@nil Z)).
      assert (old_outer_length : Zlength coefficients = 31).
      { unfold updated in updated_outer_length.
        pose proof (Zlength_replace_Znth__binomial_update
          (A := list Z) total new_row coefficients) as length_equation.
        lia. }
      assert (row_representation : Znth total updated (@nil Z) = new_row) by
        (unfold updated; apply Znth_replace_Znth_Same; lia).
      rewrite row_representation in updated_row_length.
      assert (old_row_length : Zlength old_row = 31).
      { unfold new_row in updated_row_length.
        pose proof (Zlength_replace_Znth__binomial_update
          (A := Z) picked retval old_row) as length_equation.
        lia. }
      assert (previous_row_representation :
        Znth (total - 1) updated (@nil Z) =
        Znth (total - 1) coefficients (@nil Z)) by
        (unfold updated; rewrite Znth_replace_Znth_Diff by lia; reflexivity).
      rewrite previous_row_representation in previous_updated_row_length.
      rewrite (Znth_indep coefficients (total - 1) (@nil Z) inhabitant)
        in previous_updated_row_length by lia.
      Exists updated.
      split_pure_spatial.
      ++ cancel (IntArray2.full choose 31 31 updated).
      ++ split_pures.
         ** dump_pre_spatial. lia.
         ** dump_pre_spatial. lia.
         ** dump_pre_spatial. lia.
         ** dump_pre_spatial. lia.
         ** dump_pre_spatial. lia.
         ** dump_pre_spatial. lia.
         ** dump_pre_spatial.
            assert (previous_default_reverse :
              Znth (total - 1) coefficients (@nil Z) =
              Znth (total - 1) coefficients inhabitant) by
              (symmetry; apply Znth_indep; lia).
            assert (left_equation := PreH11 (total - 1) (picked - 1)
              ltac:(lia) ltac:(lia) ltac:(left; lia)).
            assert (right_equation := PreH11 (total - 1) picked
              ltac:(lia) ltac:(lia) ltac:(left; lia)).
            unfold TwoIndex in left_equation, right_equation.
            rewrite previous_default_reverse in left_equation, right_equation.
            assert (left_nonnegative :
              0 <= Znth (picked - 1) (Znth (total - 1) coefficients inhabitant) 0).
            { pose proof (Z.mod_pos_bound
                (Binomial (Z.to_nat (total - 1)) (Z.to_nat (picked - 1)))
                SequenceModulus ltac:(unfold SequenceModulus; lia)) as residue_bound.
              rewrite <- left_equation in residue_bound.
              exact (proj1 residue_bound). }
            assert (right_nonnegative :
              0 <= Znth picked (Znth (total - 1) coefficients inhabitant) 0).
            { pose proof (Z.mod_pos_bound
                (Binomial (Z.to_nat (total - 1)) (Z.to_nat picked))
                SequenceModulus ltac:(unfold SequenceModulus; lia)) as residue_bound.
              rewrite <- right_equation in residue_bound.
              exact (proj1 residue_bound). }
            rewrite Z.rem_mod_nonneg in PreH1 by lia.
            apply (BinomialTablePrefix_step__binomial_update
              coefficients total picked retval inhabitant).
            -- exact old_outer_length.
            -- change (Zlength old_row = 31). exact old_row_length.
            -- exact previous_updated_row_length.
            -- exact PreH1.
            -- exact PreH9.
            -- exact PreH4.
            -- lia.
            -- exact PreH11.
      }
      lia.
    }
    lia.
Qed.

Lemma proof_of_build_binomial_table_entail_wit_4 : build_binomial_table_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (old_row := Znth total coefficients inhabitant).
  set (new_row := replace_Znth total 1 old_row).
  set (updated := replace_Znth total new_row coefficients).
  prop_apply_p (IntArray2.full_Zlength choose 31 31 updated).
  Intros_p updated_outer_length.
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i choose total 31 31 updated).
  - dump_pre_spatial. lia.
  - prop_apply_p
      (IntArray.full_Zlength (IntArray2.row_addr choose 31 total) 31
        (Znth total updated (@nil Z))).
    Intros_p updated_row_length.
    change (IntArray.full (IntArray2.row_addr choose 31 total) 31
      (Znth total updated (@nil Z))) with
      (IntArray2.ElemArray.full (IntArray2.row_addr choose 31 total) 31
      (Znth total updated (@nil Z))) at 1.
    sep_apply
      (IntArray2.missing_i_merge_to_full choose total 31 31 updated
        (Znth total updated (@nil Z))).
    {
    rewrite (replace_Znth_Znth total updated (@nil Z)).
    assert (old_outer_length : Zlength coefficients = 31).
    { unfold updated in updated_outer_length.
      pose proof (Zlength_replace_Znth__binomial_update
        (A := list Z) total new_row coefficients) as length_equation.
      lia. }
    assert (row_representation : Znth total updated (@nil Z) = new_row) by
      (unfold updated; apply Znth_replace_Znth_Same; lia).
    rewrite row_representation in updated_row_length.
    assert (old_row_length : Zlength old_row = 31).
    { unfold new_row in updated_row_length.
      pose proof (Zlength_replace_Znth__binomial_update
        (A := Z) total 1 old_row) as length_equation.
      lia. }
    Exists updated.
    split_pure_spatial.
    * cancel (IntArray2.full choose 31 31 updated).
    * split_pures.
      -- dump_pre_spatial. lia.
      -- dump_pre_spatial. lia.
      -- dump_pre_spatial.
         lia.
      -- dump_pre_spatial. lia.
      -- dump_pre_spatial.
         apply (BinomialTablePrefix_diagonal__binomial_update
           coefficients total picked inhabitant); auto; lia.
    }
    lia.
Qed.

Lemma proof_of_build_binomial_table_return_wit_1_split_goal_1 : build_binomial_table_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (total = count + 1) by lia.
  subst total.
  unfold BinomialTablePrefix, TwoIndex in *.
  intros queried_row queried_column row_range column_range update_domain.
  destruct update_domain as [row_before | [same_row column_before]].
  - apply (PreH6 queried_row queried_column row_range column_range
      ltac:(left; exact row_before)).
  - lia.
Qed.

Lemma proof_of_build_binomial_table_return_wit_1 : build_binomial_table_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_binomial_table_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_build_binomial_table_partial_solve_wit_4_pure_split_goal_1 : build_binomial_table_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 31 31 coefficients).
  Intros_p outer_length.
  assert (cell_equation := PreH14 (total - 1) (picked - 1)
    ltac:(lia) ltac:(lia) ltac:(left; lia)).
  unfold TwoIndex in cell_equation.
  dump_pre_spatial.
  rewrite (Znth_indep coefficients (total - 1) inhabitant (@nil Z)) by lia.
  rewrite cell_equation.
  pose proof (Z.mod_pos_bound
    (Binomial (Z.to_nat (total - 1)) (Z.to_nat (picked - 1)))
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as residue_bound.
  lia.
Qed.

Lemma proof_of_build_binomial_table_partial_solve_wit_4_pure_split_goal_2 : build_binomial_table_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 31 31 coefficients).
  Intros_p outer_length.
  assert (cell_equation := PreH14 (total - 1) (picked - 1)
    ltac:(lia) ltac:(lia) ltac:(left; lia)).
  unfold TwoIndex in cell_equation.
  dump_pre_spatial.
  rewrite (Znth_indep coefficients (total - 1) inhabitant (@nil Z)) by lia.
  rewrite cell_equation.
  pose proof (Z.mod_pos_bound
    (Binomial (Z.to_nat (total - 1)) (Z.to_nat (picked - 1)))
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as residue_bound.
  unfold SequenceModulus in *.
  lia.
Qed.

Lemma proof_of_build_binomial_table_partial_solve_wit_4_pure_split_goal_3 : build_binomial_table_partial_solve_wit_4_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 31 31 coefficients).
  Intros_p outer_length.
  assert (cell_equation := PreH14 (total - 1) picked
    ltac:(lia) ltac:(lia) ltac:(left; lia)).
  unfold TwoIndex in cell_equation.
  dump_pre_spatial.
  rewrite (Znth_indep coefficients (total - 1) inhabitant (@nil Z)) by lia.
  rewrite cell_equation.
  pose proof (Z.mod_pos_bound
    (Binomial (Z.to_nat (total - 1)) (Z.to_nat picked))
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as residue_bound.
  lia.
Qed.

Lemma proof_of_build_binomial_table_partial_solve_wit_4_pure_split_goal_4 : build_binomial_table_partial_solve_wit_4_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray2.full_Zlength choose 31 31 coefficients).
  Intros_p outer_length.
  assert (cell_equation := PreH14 (total - 1) picked
    ltac:(lia) ltac:(lia) ltac:(left; lia)).
  unfold TwoIndex in cell_equation.
  dump_pre_spatial.
  rewrite (Znth_indep coefficients (total - 1) inhabitant (@nil Z)) by lia.
  rewrite cell_equation.
  pose proof (Z.mod_pos_bound
    (Binomial (Z.to_nat (total - 1)) (Z.to_nat picked))
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as residue_bound.
  unfold SequenceModulus in *.
  lia.
Qed.

Lemma proof_of_build_binomial_table_partial_solve_wit_4_pure : build_binomial_table_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_binomial_table_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_build_binomial_table_partial_solve_wit_4_pure_split_goal_2.
  - Goal_apply proof_of_build_binomial_table_partial_solve_wit_4_pure_split_goal_3.
  - Goal_apply proof_of_build_binomial_table_partial_solve_wit_4_pure_split_goal_4.
Qed.

Lemma proof_of_build_weight_powers_entail_wit_1_split_goal_1 : build_weight_powers_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold WeightPowerTablePrefix; intros r c Hrange Hcol Hfront.
  destruct Hfront as [Hlt | [Heq Hlt]]; lia.
Qed.

Lemma proof_of_build_weight_powers_entail_wit_1 : build_weight_powers_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_weight_powers_entail_wit_1_split_goal_1.

Qed.

Lemma proof_of_build_weight_powers_entail_wit_2 : build_weight_powers_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength powers 101 31
    (replace_Znth exponent (replace_Znth 0 1 (Znth exponent power_values inhabitant)) power_values)).
  Intros.
  match goal with
  | Hlen : Zlength (replace_Znth exponent
      (replace_Znth 0 1 (Znth exponent power_values inhabitant)) power_values) = 101 |- _ =>
      rename Hlen into HouterUpdated
  end.
  assert (Houter : Zlength power_values = 101) by
    (rewrite Zlength_replace_Znth in HouterUpdated; exact HouterUpdated).
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i powers exponent 101 31
    (replace_Znth exponent (replace_Znth 0 1 (Znth exponent power_values inhabitant)) power_values)).
  { dump_pre_spatial; lia. }
  match goal with
  | |- IntArray2.ElemArray.full ?rowaddr 31 ?row ** _ |-- _ =>
      prop_apply (IntArray2.ElemArray.full_Zlength rowaddr 31 row)
  end.
  Intros.
  match goal with
  | Hlen : Zlength (Znth exponent (replace_Znth exponent
      (replace_Znth 0 1 (Znth exponent power_values inhabitant)) power_values) []) = 31 |- _ =>
      rename Hlen into HrowUpdated
  end.
  assert (Hrow : Zlength (Znth exponent power_values inhabitant) = 31) by
    (rewrite Znth_replace_Znth_Same in HrowUpdated by lia;
     rewrite Zlength_replace_Znth in HrowUpdated; exact HrowUpdated).
  Exists (replace_Znth exponent (replace_Znth 0 1 (Znth exponent power_values inhabitant)) power_values).
  split_pure_spatial.
  - pose proof (IntArray2.missing_i_merge_to_full powers exponent 101 31
      (replace_Znth exponent (replace_Znth 0 1 (Znth exponent power_values inhabitant)) power_values)
      (Znth exponent (replace_Znth exponent (replace_Znth 0 1 (Znth exponent power_values inhabitant)) power_values) [])
      ltac:(lia)) as Hmerge.
    rewrite replace_Znth_Znth in Hmerge.
    sep_apply_r_atomic Hmerge.
    cancel.
    cancel.
  - repeat split_pures;
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; exact PreH6];
      try solve [dump_pre_spatial; pose proof (PreH6 exponent ltac:(lia)) as Hbounds; lia];
      try solve [dump_pre_spatial; reflexivity].
    dump_pre_spatial.
    unfold WeightPowerTablePrefix in PreH9 |- *; unfold SequenceModulus in *;
      intros r c Hrange Hcol Hfront.
    unfold TwoIndex in *.
    destruct Hfront as [Hro | [Hro Hco]].
    * rewrite Znth_replace_Znth_Diff by lia.
      exact (PreH9 r c Hrange Hcol (or_introl Hro)).
    * subst r.
      rewrite Znth_replace_Znth_Same by lia.
      assert (c = 0) by lia; subst c.
      rewrite Znth_replace_Znth_Same by lia.
      simpl.
      rewrite Zmod_small by lia.
      reflexivity.
Qed.

Lemma proof_of_build_weight_powers_entail_wit_3 : build_weight_powers_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength powers 101 31
    (replace_Znth exponent (replace_Znth picked retval (Znth exponent power_values inhabitant)) power_values)).
  Intros.
  match goal with
  | Hlen : Zlength (replace_Znth exponent
      (replace_Znth picked retval (Znth exponent power_values inhabitant)) power_values) = 101 |- _ =>
      rename Hlen into HouterUpdated
  end.
  assert (Houter : Zlength power_values = 101) by
    (rewrite Zlength_replace_Znth in HouterUpdated; exact HouterUpdated).
  sep_apply_l_atomic (IntArray2.full_split_to_missing_i powers exponent 101 31
    (replace_Znth exponent (replace_Znth picked retval (Znth exponent power_values inhabitant)) power_values)).
  { dump_pre_spatial; lia. }
  match goal with
  | |- IntArray2.ElemArray.full ?rowaddr 31 ?row ** _ |-- _ =>
      prop_apply (IntArray2.ElemArray.full_Zlength rowaddr 31 row)
  end.
  Intros.
  match goal with
  | Hlen : Zlength (Znth exponent (replace_Znth exponent
      (replace_Znth picked retval (Znth exponent power_values inhabitant)) power_values) []) = 31 |- _ =>
      rename Hlen into HrowUpdated
  end.
  assert (Hrow : Zlength (Znth exponent power_values inhabitant) = 31) by
    (rewrite Znth_replace_Znth_Same in HrowUpdated by lia;
     rewrite Zlength_replace_Znth in HrowUpdated; exact HrowUpdated).
  Exists (replace_Znth exponent (replace_Znth picked retval (Znth exponent power_values inhabitant)) power_values).
  split_pure_spatial.
  - pose proof (IntArray2.missing_i_merge_to_full powers exponent 101 31
      (replace_Znth exponent (replace_Znth picked retval (Znth exponent power_values inhabitant)) power_values)
      (Znth exponent (replace_Znth exponent (replace_Znth picked retval (Znth exponent power_values inhabitant)) power_values) [])
      ltac:(lia)) as Hmerge.
    rewrite replace_Znth_Znth in Hmerge.
    sep_apply_r_atomic Hmerge.
    cancel.
    cancel.
  - repeat split_pures;
      try solve [dump_pre_spatial; lia];
      try solve [dump_pre_spatial; exact PreH9];
      try solve [dump_pre_spatial; pose proof (PreH9 exponent ltac:(lia)) as Hbounds; lia];
      try solve [dump_pre_spatial; assumption].
    dump_pre_spatial.
    unfold WeightPowerTablePrefix in PreH17 |- *; unfold SequenceModulus in *;
      intros r c Hrange Hcol Hfront.
    unfold TwoIndex in *.
    destruct Hfront as [Hro | [Hro Hco]].
    * rewrite Znth_replace_Znth_Diff by lia.
      exact (PreH17 r c Hrange Hcol (or_introl Hro)).
    * subst r.
      rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec c picked) as [Hsame | Hdiff].
      ++ subst c.
         rewrite Znth_replace_Znth_Same by lia.
         subst retval. rewrite PreH14.
         pose proof (PreH17 exponent (picked - 1) Hrange (ltac:(lia) : 0 <= picked - 1 <= count)
                      (or_intror (conj eq_refl (ltac:(lia) : picked - 1 < picked)))) as Hpred.
         rewrite (Znth_indep power_values exponent [] inhabitant) in Hpred by lia.
         rewrite Hpred.
         pose proof (Z_mod_lt (Znth exponent values 0 ^ (picked - 1)) 998244353 ltac:(lia)) as HmodPrev.
         rewrite Z.rem_mod_nonneg by nia.
         assert (picked = Z.succ (picked - 1)) by lia.
         rewrite H at 2.
         rewrite Z.pow_succ_r by lia.
         rewrite (Z.mul_comm (Znth exponent values 0)
           (Znth exponent values 0 ^ (picked - 1))).
         apply Zmult_mod_idemp_l.
      ++ rewrite Znth_replace_Znth_Diff by lia.
         rewrite (Znth_indep power_values exponent inhabitant []) by lia.
         apply PreH17; auto.
         right; split; auto; lia.
Qed.

Lemma proof_of_build_weight_powers_entail_wit_4_split_goal_1 : build_weight_powers_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold WeightPowerTablePrefix in PreH14 |- *; intros r c Hrange Hcol Hfront.
  assert (picked = count + 1) by lia.
  destruct Hfront as [Hrow | [Hrow Hltcol]].
  - destruct (Z.eq_dec r exponent) as [Heq | Hne].
    + subst r.
      apply PreH14; auto. right; split; auto; lia.
    + apply PreH14; auto. left; lia.
  - lia.
Qed.

Lemma proof_of_build_weight_powers_entail_wit_4 : build_weight_powers_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_weight_powers_entail_wit_4_split_goal_1.

Qed.

Lemma proof_of_build_weight_powers_return_wit_1_split_goal_1 : build_weight_powers_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (exponent = last_exponent + 1) by lia.
  subst exponent.
  exact PreH9.
Qed.

Lemma proof_of_build_weight_powers_return_wit_1 : build_weight_powers_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_weight_powers_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_build_weight_powers_partial_solve_wit_4_pure_split_goal_1 : build_weight_powers_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength powers 101 31 power_values).
  Intros.
  match goal with
  | Hlen : Zlength power_values = 101 |- _ => rename Hlen into Houter
  end.
  unfold WeightPowerTablePrefix in PreH24.
  unfold SequenceModulus in PreH24.
  pose proof (PreH24 exponent (picked - 1) (ltac:(lia) : 0 <= exponent < 101)
                (ltac:(lia) : 0 <= picked - 1 <= count)
                (or_intror (conj eq_refl (ltac:(lia) : picked - 1 < picked)))) as Hcell.
  unfold TwoIndex in Hcell.
  rewrite (Znth_indep power_values exponent [] inhabitant) in Hcell by lia.
  rewrite Hcell.
  dump_pre_spatial.
  pose proof (Z_mod_lt (Znth exponent values 0 ^ (picked - 1)) 998244353 ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma proof_of_build_weight_powers_partial_solve_wit_4_pure_split_goal_2 : build_weight_powers_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply (IntArray2.full_Zlength powers 101 31 power_values).
  Intros.
  match goal with
  | Hlen : Zlength power_values = 101 |- _ => rename Hlen into Houter
  end.
  unfold WeightPowerTablePrefix in PreH24.
  unfold SequenceModulus in PreH24.
  pose proof (PreH24 exponent (picked - 1) (ltac:(lia) : 0 <= exponent < 101)
                (ltac:(lia) : 0 <= picked - 1 <= count)
                (or_intror (conj eq_refl (ltac:(lia) : picked - 1 < picked)))) as Hcell.
  unfold TwoIndex in Hcell.
  rewrite (Znth_indep power_values exponent [] inhabitant) in Hcell by lia.
  rewrite Hcell.
  dump_pre_spatial.
  pose proof (Z_mod_lt (Znth exponent values 0 ^ (picked - 1)) 998244353 ltac:(lia)) as Hmod.
  lia.
Qed.

Lemma proof_of_build_weight_powers_partial_solve_wit_4_pure : build_weight_powers_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_build_weight_powers_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_build_weight_powers_partial_solve_wit_4_pure_split_goal_2.
Qed.

Lemma proof_of_evaluate_carry_bits_entail_wit_1_split_goal_1 : evaluate_carry_bits_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CarryEvaluationProgress, CarryBitsEvaluation.
  rewrite Z.mul_1_l.
  reflexivity.
Qed.

Lemma proof_of_evaluate_carry_bits_entail_wit_1 : evaluate_carry_bits_entail_wit_1.
Proof.
  aggressive_pre_process.
  - exact (proof_of_evaluate_carry_bits_entail_wit_1_split_goal_1 carry point PreH1 PreH2 PreH3 PreH4).
Qed.

Lemma proof_of_evaluate_carry_bits_entail_wit_2_1_split_goal_1 : evaluate_carry_bits_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CarryEvaluationProgress, CarryBitsEvaluation, SequenceModulus in *.
  rewrite Z.rem_mod_nonneg by (first [apply Z.mul_nonneg; lia | lia]).
  assert (Hbw : BinaryWeight carry_2 = 1 + BinaryWeight (carry_2 ÷ 2)).
  { assert (carry_2 = 0 \/ carry_2 = 1 \/ carry_2 = 2 \/ carry_2 = 3 \/
            carry_2 = 4 \/ carry_2 = 5 \/ carry_2 = 6 \/ carry_2 = 7 \/
            carry_2 = 8 \/ carry_2 = 9 \/ carry_2 = 10 \/ carry_2 = 11 \/
            carry_2 = 12 \/ carry_2 = 13 \/ carry_2 = 14 \/ carry_2 = 15) as Hcases by lia.
    destruct Hcases as [H0 | [H1 | [H2 | [H3 | [H4 | [H5 | [H6 | [H7 |
                       [H8 | [H9 | [H10 | [H11 | [H12 | [H13 | [H14 | H15]]]]]]]]]]]]]]];
      subst carry_2;
      first [ (exfalso; apply PreH4; vm_compute; reflexivity) |
              (vm_compute; reflexivity) ].
  }
  assert (Hbnonneg : 0 <= BinaryWeight (carry_2 ÷ 2)).
  { unfold BinaryWeight.
    induction (ZInterval 0 (Z.log2 (carry_2 ÷ 2) + 1)) as [|bit bits IH]; simpl; [lia|].
    destruct (Z.testbit (carry_2 ÷ 2) bit); lia.
  }
  rewrite <- PreH13.
  rewrite Z.mul_mod_idemp_l by lia.
  rewrite Hbw.
  rewrite Z.add_comm.
  rewrite Z.pow_add_r by lia.
  rewrite Z.pow_1_r.
  f_equal.
  rewrite <- Z.mul_assoc.
  rewrite (Z.mul_comm point (point ^ BinaryWeight (carry_2 ÷ 2))).
  reflexivity.
Qed.

Lemma proof_of_evaluate_carry_bits_entail_wit_2_1_split_goal_2 : evaluate_carry_bits_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq_nonneg : 0 <= carry_2 ÷ 2).
  { rewrite Z.quot_div_nonneg by lia. apply Z.div_pos; lia. }
  pose proof (Z.mul_quot_le carry_2 2 PreH6 ltac:(lia)) as Hmul.
  lia.
Qed.

Lemma proof_of_evaluate_carry_bits_entail_wit_2_1_split_goal_3 : evaluate_carry_bits_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_evaluate_carry_bits_entail_wit_2_1 : evaluate_carry_bits_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - exact (proof_of_evaluate_carry_bits_entail_wit_2_1_split_goal_1 carry point carry_2 value retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13).
  - exact (proof_of_evaluate_carry_bits_entail_wit_2_1_split_goal_2 carry point carry_2 value retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13).
  - exact (proof_of_evaluate_carry_bits_entail_wit_2_1_split_goal_3 carry point carry_2 value retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13).
Qed.

Lemma proof_of_evaluate_carry_bits_entail_wit_2_2_split_goal_1 : evaluate_carry_bits_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CarryEvaluationProgress, CarryBitsEvaluation in *.
  assert (Hbw : BinaryWeight carry_2 = BinaryWeight (carry_2 ÷ 2)).
  { assert (carry_2 = 0 \/ carry_2 = 1 \/ carry_2 = 2 \/ carry_2 = 3 \/
            carry_2 = 4 \/ carry_2 = 5 \/ carry_2 = 6 \/ carry_2 = 7 \/
            carry_2 = 8 \/ carry_2 = 9 \/ carry_2 = 10 \/ carry_2 = 11 \/
            carry_2 = 12 \/ carry_2 = 13 \/ carry_2 = 14 \/ carry_2 = 15) as Hcases by lia.
    destruct Hcases as [H0 | [H1 | [H2 | [H3 | [H4 | [H5 | [H6 | [H7 |
                       [H8 | [H9 | [H10 | [H11 | [H12 | [H13 | [H14 | H15]]]]]]]]]]]]]]];
      subst carry_2;
      first [ (exfalso; vm_compute in PreH1; discriminate) |
              (vm_compute; reflexivity) ].
  }
  rewrite Hbw in PreH10.
  exact PreH10.
Qed.

Lemma proof_of_evaluate_carry_bits_entail_wit_2_2_split_goal_2 : evaluate_carry_bits_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hq_nonneg : 0 <= carry_2 ÷ 2).
  { rewrite Z.quot_div_nonneg by lia. apply Z.div_pos; lia. }
  pose proof (Z.mul_quot_le carry_2 2 PreH3 ltac:(lia)) as Hmul.
  lia.
Qed.

Lemma proof_of_evaluate_carry_bits_entail_wit_2_2_split_goal_3 : evaluate_carry_bits_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  apply Z.div_pos; lia.
Qed.

Lemma proof_of_evaluate_carry_bits_entail_wit_2_2 : evaluate_carry_bits_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - exact (proof_of_evaluate_carry_bits_entail_wit_2_2_split_goal_1 carry point carry_2 value PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
  - exact (proof_of_evaluate_carry_bits_entail_wit_2_2_split_goal_2 carry point carry_2 value PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
  - exact (proof_of_evaluate_carry_bits_entail_wit_2_2_split_goal_3 carry point carry_2 value PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10).
Qed.

Lemma proof_of_evaluate_carry_bits_return_wit_1_split_goal_1 : evaluate_carry_bits_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (carry_2 = 0) by lia.
  subst carry_2.
  unfold CarryEvaluationProgress, CarryBitsEvaluation, SequenceModulus in *.
  change ((value * point ^ 0) mod 998244353 =
          point ^ BinaryWeight carry mod 998244353) in PreH9.
  simpl in PreH9.
  rewrite Z.mul_1_r in PreH9.
  rewrite Z.mod_small in PreH9 by lia.
  exact PreH9.
Qed.

Lemma proof_of_evaluate_carry_bits_return_wit_1 : evaluate_carry_bits_return_wit_1.
Proof.
  aggressive_pre_process.
  - exact (proof_of_evaluate_carry_bits_return_wit_1_split_goal_1 carry point carry_2 value PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9).
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_1_split_goal_1 : evaluate_sequence_polynomial_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  unfold EvaluationTableProgress.
  intros e u c He Hu Hc Hfront.
  exfalso.
  destruct Hfront as [Hlate | [Hsame [Hrow | [HsameRow Hcol]]]].
  - lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_1 : evaluate_sequence_polynomial_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_2_split_goal_1 : evaluate_sequence_polynomial_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  rewrite Z.quot_div_nonneg by lia.
  assert (0 <= used / 2) by (apply (Z.div_le_lower_bound used 2 0); lia).
  lia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_2 : evaluate_sequence_polynomial_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_3_1 : evaluate_sequence_polynomial_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HplaneAddress : evaluations + (terminal * (31 * (31 * sizeof(INT)))) =
      IntArray3.plane_addr evaluations 31 31 terminal) by (unfold IntArray3.plane_addr; ring).
  rewrite HplaneAddress in *.
  set (row := replace_Znth used
       (replace_Znth carry retval
          (Znth used (Znth terminal table inhabitant) inhabitant))
       (Znth terminal table inhabitant)).
  prop_apply_p (IntArray3.missing_i_Zlength evaluations terminal 0 102 31 31 table).
  Intros_p HOuterLen.
  prop_apply_p (IntArray2.full_Zlength (IntArray3.plane_addr evaluations 31 31 terminal) 31 31 row).
  Intros_p HRowLen.
  assert (HrowElLength : IntArray2.full (IntArray3.plane_addr evaluations 31 31 terminal) 31 31 row |--
      “ Zlength (Znth used row nil) = 31 ”).
  { sep_apply (IntArray2.full_split_to_missing_i (IntArray3.plane_addr evaluations 31 31 terminal) used 31 31 row); try lia.
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr (IntArray3.plane_addr evaluations 31 31 terminal) 31 used) 31 (Znth used row nil)).
    Intros_p Hlen.
    dump_pre_spatial.
    exact Hlen. }
  prop_apply_p HrowElLength.
  Intros_p HModifiedRowLen.
  assert (HTableLen : Zlength table = 102) by lia.
  assert (HPlaneLen : Zlength (Znth terminal table inhabitant) = 31).
  { unfold row in HRowLen.
    rewrite Zlength_replace_Znth in HRowLen.
    exact HRowLen. }
  assert (HplaneDefault : Znth terminal table inhabitant = Znth terminal table []).
  { apply Znth_indep.
    rewrite HTableLen; lia. }
  assert (HZnthRow : Znth used row [] = replace_Znth carry retval (Znth used (Znth terminal table inhabitant) inhabitant)).
  { unfold row.
    rewrite Znth_replace_Znth_Same by (rewrite HPlaneLen; lia).
    reflexivity. }
  assert (HOrigRowLen : Zlength (Znth used (Znth terminal table inhabitant) inhabitant) = 31).
  { rewrite HZnthRow in HModifiedRowLen.
    rewrite Zlength_replace_Znth in HModifiedRowLen.
    exact HModifiedRowLen. }
  assert (HrowDefault : Znth used (Znth terminal table inhabitant) inhabitant =
      Znth used (Znth terminal table []) []).
  { rewrite (Znth_indep (Znth terminal table inhabitant) used inhabitant [] ltac:(rewrite HPlaneLen; lia)).
    rewrite HplaneDefault.
    reflexivity. }
  assert (HcarryNextLe : carry + 1 <= 16).
  { assert (Hquot : used ÷ 2 <= 15) by
      (assert (Htmp := Z.quot_le_mono used 30 2 ltac:(lia) ltac:(lia)); cbn in Htmp; exact Htmp).
    assert (HcarryLe15 : carry <= 15) by (eapply Z.le_trans; [exact PreH5 | exact Hquot]).
    lia. }
  Exists (replace_Znth terminal row table).
  split_pure_spatial.
  - assert (Hmerge3 : IntArray2.full (IntArray3.plane_addr evaluations 31 31 terminal) 31 31 row **
        IntArray3.missing_i evaluations terminal 0 102 31 31 table |--
        IntArray3.full evaluations 102 31 31 (replace_Znth terminal row table)).
    { change (IntArray3.PlaneArray.full (IntArray3.plane_addr evaluations 31 31 terminal) 31 31 row **
        IntArray3.missing_i evaluations terminal 0 102 31 31 table |--
        IntArray3.full evaluations 102 31 31 (replace_Znth terminal row table)).
      apply IntArray3.missing_i_merge_to_full; lia. }
    sep_apply_l_atomic Hmerge3.
    cancel.
  - split_pures; try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    dump_pre_spatial.
    unfold EvaluationTableProgress.
    intros e u c HeBound HuBound HcBound HOrder.
    destruct HOrder as [HeGreater | [HeEq HOrderRow]].
    { lia. }
    subst e.
    destruct HOrderRow as [HuLess | [HuEq HcLess]].
    + pose proof (PreH22 terminal u c ltac:(lia) HuBound HcBound ltac:(right; split; [reflexivity | left; exact HuLess])) as Hold.
      unfold ThreeIndex, TwoIndex in Hold.
      unfold ThreeIndex, TwoIndex, row.
      rewrite Znth_replace_Znth_Same by (rewrite HTableLen; lia).
      rewrite Znth_replace_Znth_Diff by (try rewrite HPlaneLen; lia).
      rewrite HplaneDefault.
      exact Hold.
    + subst u.
      destruct (Z.eq_dec c carry) as [HcEq | HcNeq].
      * subst c.
        unfold ThreeIndex, TwoIndex, SequenceEvaluation, row.
        rewrite Znth_replace_Znth_Same by (rewrite HTableLen; lia).
        rewrite Znth_replace_Znth_Same by (rewrite HPlaneLen; lia).
        rewrite Znth_replace_Znth_Same by (rewrite HOrigRowLen; lia).
        rewrite PreH1.
        unfold CarryBitsEvaluation.
        rewrite PreH12, PreH4.
        replace (count - count) with 0 by lia.
        cbn [ExponentSequences ExponentSumFrom SequenceWeight Z.to_nat fold_right map].
        rewrite !Z.add_0_r, Z.mul_1_l.
        reflexivity.
      * assert (HcLessOld : c < carry) by lia.
        pose proof (PreH22 terminal used c ltac:(lia) HuBound HcBound ltac:(right; split; [reflexivity | right; split; [reflexivity | exact HcLessOld]])) as Hold.
        unfold ThreeIndex, TwoIndex in Hold.
        unfold ThreeIndex, TwoIndex, row.
        rewrite Znth_replace_Znth_Same by (rewrite HTableLen; lia).
        rewrite Znth_replace_Znth_Same by (rewrite HPlaneLen; lia).
        rewrite Znth_replace_Znth_Diff by (try rewrite HOrigRowLen; lia).
        rewrite HrowDefault.
        exact Hold.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_3_2 : evaluate_sequence_polynomial_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HplaneAddress : evaluations + (terminal * (31 * (31 * sizeof(INT)))) =
      IntArray3.plane_addr evaluations 31 31 terminal) by (unfold IntArray3.plane_addr; ring).
  rewrite HplaneAddress in *.
  set (row := replace_Znth used
       (replace_Znth carry 0
          (Znth used (Znth terminal table inhabitant) inhabitant))
       (Znth terminal table inhabitant)).
  prop_apply_p (IntArray3.missing_i_Zlength evaluations terminal 0 102 31 31 table).
  Intros_p HOuterLen.
  prop_apply_p (IntArray2.full_Zlength (IntArray3.plane_addr evaluations 31 31 terminal) 31 31 row).
  Intros_p HRowLen.
  assert (HrowElLength : IntArray2.full (IntArray3.plane_addr evaluations 31 31 terminal) 31 31 row |--
      “ Zlength (Znth used row nil) = 31 ”).
  { sep_apply (IntArray2.full_split_to_missing_i (IntArray3.plane_addr evaluations 31 31 terminal) used 31 31 row); try lia.
    prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr (IntArray3.plane_addr evaluations 31 31 terminal) 31 used) 31 (Znth used row nil)).
    Intros_p Hlen.
    dump_pre_spatial.
    exact Hlen. }
  prop_apply_p HrowElLength.
  Intros_p HModifiedRowLen.
  assert (HTableLen : Zlength table = 102) by lia.
  assert (HPlaneLen : Zlength (Znth terminal table inhabitant) = 31).
  { unfold row in HRowLen.
    rewrite Zlength_replace_Znth in HRowLen.
    exact HRowLen. }
  assert (HplaneDefault : Znth terminal table inhabitant = Znth terminal table []).
  { apply Znth_indep.
    rewrite HTableLen; lia. }
  assert (HZnthRow : Znth used row [] = replace_Znth carry 0 (Znth used (Znth terminal table inhabitant) inhabitant)).
  { unfold row.
    rewrite Znth_replace_Znth_Same by (rewrite HPlaneLen; lia).
    reflexivity. }
  assert (HOrigRowLen : Zlength (Znth used (Znth terminal table inhabitant) inhabitant) = 31).
  { rewrite HZnthRow in HModifiedRowLen.
    rewrite Zlength_replace_Znth in HModifiedRowLen.
    exact HModifiedRowLen. }
  assert (HrowDefault : Znth used (Znth terminal table inhabitant) inhabitant =
      Znth used (Znth terminal table []) []).
  { rewrite (Znth_indep (Znth terminal table inhabitant) used inhabitant [] ltac:(rewrite HPlaneLen; lia)).
    rewrite HplaneDefault.
    reflexivity. }
  assert (HcarryNextLe : carry + 1 <= 16).
  { assert (Hquot : used ÷ 2 <= 15) by
      (assert (Htmp := Z.quot_le_mono used 30 2 ltac:(lia) ltac:(lia)); cbn in Htmp; exact Htmp).
    assert (HcarryLe15 : carry <= 15) by (eapply Z.le_trans; [exact PreH2 | exact Hquot]).
    lia. }
  assert (HemptySequences : ExponentSequences (Z.to_nat (count - used)) (ZInterval terminal (last_exponent + 1)) = []).
  { rewrite PreH9.
    unfold ZInterval.
    replace (last_exponent + 1 - (last_exponent + 1)) with 0 by lia.
    cbn [seq map].
    destruct (Z.to_nat (count - used)) as [|n] eqn:Hnat.
    - assert (HsubZero : count - used = 0).
      { rewrite <- (Z2Nat.id (count - used) ltac:(lia)).
        rewrite Hnat.
        reflexivity. }
      lia.
    - cbn [ExponentSequences].
      reflexivity. }
  Exists (replace_Znth terminal row table).
  split_pure_spatial.
  - assert (Hmerge3 : IntArray2.full (IntArray3.plane_addr evaluations 31 31 terminal) 31 31 row **
        IntArray3.missing_i evaluations terminal 0 102 31 31 table |--
        IntArray3.full evaluations 102 31 31 (replace_Znth terminal row table)).
    { change (IntArray3.PlaneArray.full (IntArray3.plane_addr evaluations 31 31 terminal) 31 31 row **
        IntArray3.missing_i evaluations terminal 0 102 31 31 table |--
        IntArray3.full evaluations 102 31 31 (replace_Znth terminal row table)).
      apply IntArray3.missing_i_merge_to_full; lia. }
    sep_apply_l_atomic Hmerge3.
    cancel.
  - split_pures; try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    dump_pre_spatial.
    unfold EvaluationTableProgress.
    intros e u c HeBound HuBound HcBound HOrder.
    destruct HOrder as [HeGreater | [HeEq HOrderRow]].
    { lia. }
    subst e.
    destruct HOrderRow as [HuLess | [HuEq HcLess]].
    + pose proof (PreH19 terminal u c ltac:(lia) HuBound HcBound ltac:(right; split; [reflexivity | left; exact HuLess])) as Hold.
      unfold ThreeIndex, TwoIndex in Hold.
      unfold ThreeIndex, TwoIndex, row.
      rewrite Znth_replace_Znth_Same by (rewrite HTableLen; lia).
      rewrite Znth_replace_Znth_Diff by (try rewrite HPlaneLen; lia).
      rewrite HplaneDefault.
      exact Hold.
    + subst u.
      destruct (Z.eq_dec c carry) as [HcEq | HcNeq].
      * subst c.
        unfold ThreeIndex, TwoIndex, SequenceEvaluation, row.
        rewrite Znth_replace_Znth_Same by (rewrite HTableLen; lia).
        rewrite Znth_replace_Znth_Same by (rewrite HPlaneLen; lia).
        rewrite Znth_replace_Znth_Same by (rewrite HOrigRowLen; lia).
        rewrite HemptySequences.
        cbn [fold_right map].
        rewrite Z.mod_0_l by (unfold SequenceModulus; lia).
        reflexivity.
      * assert (HcLessOld : c < carry) by lia.
        pose proof (PreH19 terminal used c ltac:(lia) HuBound HcBound ltac:(right; split; [reflexivity | right; split; [reflexivity | exact HcLessOld]])) as Hold.
        unfold ThreeIndex, TwoIndex in Hold.
        unfold ThreeIndex, TwoIndex, row.
        rewrite Znth_replace_Znth_Same by (rewrite HTableLen; lia).
        rewrite Znth_replace_Znth_Same by (rewrite HPlaneLen; lia).
        rewrite Znth_replace_Znth_Diff by (try rewrite HOrigRowLen; lia).
        rewrite HrowDefault.
        exact Hold.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_4_split_goal_1 : evaluate_sequence_polynomial_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HquotDiv : used ÷ 2 = used / 2) by (apply Z.quot_div_nonneg; lia).
  assert (HcarryGtDiv : carry > used / 2) by (rewrite <- HquotDiv; exact PreH1).
  unfold EvaluationTableProgress.
  intros e u c HeBound HuBound HcBound HOrder.
  destruct HOrder as [HeGreater | [HeEq HOrderRow]].
  - lia.
  - subst e.
    destruct HOrderRow as [HuNext | [HuNextEq HcNegative]].
    + destruct (Z.eq_dec u used) as [HuEq | HuNeq].
      * subst u.
        apply (PreH18 (last_exponent + 1) used c ltac:(lia) HuBound HcBound).
        right; split.
        { lia. }
        right; split; [reflexivity | lia].
      * assert (HuLess : u < used) by lia.
        apply (PreH18 (last_exponent + 1) u c ltac:(lia) HuBound HcBound).
        right; split.
        { lia. }
        left; exact HuLess.
    + lia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_4 : evaluate_sequence_polynomial_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_4_split_goal_1.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_5_split_goal_1 : evaluate_sequence_polynomial_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hused : used = count + 1) by lia.
  unfold EvaluationTableProgress.
  intros e u c HeBound HuBound HcBound HOrder.
  destruct HOrder as [HeLess | [HeEq HOrderRow]].
  - assert (HeTerminal : e = terminal) by lia.
    subst e.
    pose proof (PreH15 terminal u c ltac:(lia) HuBound HcBound
      ltac:(right; split; [reflexivity | left; rewrite Hused in *; lia])) as Hold.
    exact Hold.
  - subst e.
    destruct HOrderRow as [HuLess | [HuEq HcNegative]]; lia.
  Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_5 : evaluate_sequence_polynomial_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_7_split_goal_1 : evaluate_sequence_polynomial_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  rewrite Z.quot_div_nonneg by lia.
  assert (0 <= used / 2) by (apply (Z.div_le_lower_bound used 2 0); lia).
  lia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_7 : evaluate_sequence_polynomial_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_8_split_goal_1 : evaluate_sequence_polynomial_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_8_split_goal_2 : evaluate_sequence_polynomial_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg in PreH1 by lia.
  apply Z.le_trans with (used / 2); [assumption |].
  apply Z.div_le_upper_bound; lia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_8 : evaluate_sequence_polynomial_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_8_split_goal_2.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_9_split_goal_1 : evaluate_sequence_polynomial_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hcarry_used : carry <= used).
  { assert (Hhalf_used : used ÷ 2 <= used).
    { rewrite (zdiv_equiv used 2 ltac:(lia) ltac:(lia)).
      apply Zdiv_le_upper_bound; lia. }
    exact (Z.le_trans carry (used ÷ 2) used PreH18 Hhalf_used). }
  assert (Hsum_used : carry + picked <= used + picked) by
    (apply Z.add_le_mono; [exact Hcarry_used | exact (Z.le_refl picked)]).
  assert (Hsum_count : used + picked <= count).
  { assert (Htmp : used + picked <= used + (count - used)) by
      (apply Z.add_le_mono; [exact (Z.le_refl used) | exact PreH1]).
    assert (Heq : used + (count - used) = count) by ring.
    rewrite Heq in Htmp.
    exact Htmp. }
  assert (Hsum30 : carry + picked <= 30) by
    exact (Z.le_trans (carry + picked) (used + picked) 30 Hsum_used
      (Z.le_trans (used + picked) count 30 Hsum_count PreH3)).
  pose proof (Z.div_le_mono (carry + picked) 30 2 ltac:(lia) Hsum30) as Hquotient.
  rewrite (zdiv_equiv (carry + picked) 2 ltac:(lia) ltac:(lia)).
  change ((carry + picked) / 2 <= 30 / 2).
  exact Hquotient.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_9_split_goal_2 : evaluate_sequence_polynomial_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hcarry_used : carry <= used).
  { assert (Hhalf_used : used ÷ 2 <= used).
    { rewrite (zdiv_equiv used 2 ltac:(lia) ltac:(lia)).
      apply Zdiv_le_upper_bound; lia. }
    exact (Z.le_trans carry (used ÷ 2) used PreH18 Hhalf_used). }
  assert (Hsum : carry + picked <= used + picked) by
    (apply Z.add_le_mono; [exact Hcarry_used | exact (Z.le_refl picked)]).
  rewrite (zdiv_equiv (carry + picked) 2 ltac:(lia) ltac:(lia)).
  rewrite (zdiv_equiv (used + picked) 2 ltac:(lia) ltac:(lia)).
  exact (Z.div_le_mono (carry + picked) (used + picked) 2 ltac:(lia) Hsum).
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_9_split_goal_3 : evaluate_sequence_polynomial_entail_wit_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  rewrite (zdiv_equiv (carry + picked) 2 ltac:(lia) ltac:(lia)).
  apply Z_div_nonneg_nonneg; lia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_9 : evaluate_sequence_polynomial_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_9_split_goal_2.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_9_split_goal_3.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_10_1_split_goal_1 : evaluate_sequence_polynomial_entail_wit_10_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg in PreH35 by lia.
  rewrite PreH34 in PreH35.
  rewrite Z.quot_div_nonneg in PreH37 by lia.
  rewrite Z.rem_mod_nonneg in PreH7 by lia.
  rewrite PreH34 in PreH7.
  assert (Hparity : (if Z.even (carry + picked) then 1 else point) = point).
  {
    destruct (Z.even (carry + picked)) eqn:Heven; [| reflexivity].
    exfalso.
    apply PreH7.
    apply Z.even_spec in Heven.
    destruct Heven as [half Heven].
    rewrite Heven.
    replace (2 * half) with (half * 2) by ring.
    rewrite Z.mod_mul by lia.
    reflexivity.
  }
  assert (HcoeffRow : count - used < Zlength coefficients).
  {
    pose proof (PreH23 count 0 ltac:(lia) ltac:(lia) ltac:(left; lia)) as Hbin.
    unfold TwoIndex, SequenceModulus in Hbin.
    replace (Z.to_nat 0) with 0%nat in Hbin by reflexivity.
    rewrite Binomial_zero_column__coefficient_accumulation in Hbin.
    simpl in Hbin.
    assert (count < Zlength coefficients) by
      (eapply (TwoIndex_forces_row__coefficient_accumulation coefficients count);
       [lia | exact Hbin]).
    lia.
  }
  unfold WeightPowerTableConsistent in PreH24.
  assert (HpowerRow : exponent < Zlength power_values).
  {
    pose proof (PreH24 exponent 0 ltac:(lia) ltac:(lia) ltac:(left; lia)) as Hpow.
    unfold TwoIndex, SequenceModulus in Hpow.
    rewrite Z.pow_0_r in Hpow.
    simpl in Hpow.
    eapply (TwoIndex_forces_row__coefficient_accumulation power_values exponent);
      [lia | exact Hpow].
  }
  assert (HevalDepth : exponent + 1 < Zlength table).
  {
    pose proof (PreH42 (exponent + 1) count 0
      ltac:(lia) ltac:(lia) ltac:(split; [lia | apply Z.div_pos; lia])
      ltac:(left; lia)) as Heval.
    rewrite SequenceEvaluation_full__coefficient_accumulation in Heval.
    eapply (ThreeIndex_forces_depth__coefficient_accumulation
      table (exponent + 1) count); [lia | lia | exact Heval].
  }
  assert (HevalRow : used + picked < Zlength (Znth (exponent + 1) table [])).
  {
    pose proof (PreH42 (exponent + 1) count 0
      ltac:(lia) ltac:(lia) ltac:(split; [lia | apply Z.div_pos; lia])
      ltac:(left; lia)) as Heval.
    rewrite SequenceEvaluation_full__coefficient_accumulation in Heval.
    assert (HrowCount : count < Zlength (Znth (exponent + 1) table [])) by
      (eapply (ThreeIndex_forces_row__coefficient_accumulation
        table (exponent + 1) count); [lia | exact Heval]).
    lia.
  }
  rewrite (Znth_indep__coefficient_accumulation (count - used) coefficients _ []
    ltac:(lia) HcoeffRow) in PreH11.
  rewrite (Znth_indep__coefficient_accumulation exponent power_values _ []
    ltac:(lia) HpowerRow) in PreH11.
  rewrite (Znth_indep__coefficient_accumulation (exponent + 1) table _ []
    ltac:(lia) HevalDepth) in PreH8.
  rewrite (Znth_indep__coefficient_accumulation (used + picked) (Znth (exponent + 1) table []) _ []
    ltac:(lia) HevalRow) in PreH8.
  pose proof (PreH23 (count - used) picked
    ltac:(lia) ltac:(lia) ltac:(left; lia)) as Hbin.
  pose proof (PreH24 exponent picked
    ltac:(lia) ltac:(lia) ltac:(left; lia)) as Hpow.
  pose proof (PreH42 (exponent + 1) (used + picked) next_carry
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left; lia)) as Heval.
  unfold TwoIndex in Hbin, Hpow.
  unfold ThreeIndex, TwoIndex in Heval.
  rewrite Hbin, Hpow in PreH11.
  rewrite Heval in PreH8.
  rewrite PreH35 in PreH8.
  assert (HevalNonneg :
    0 <= SequenceEvaluation count last_exponent point
      (EvaluationWeights power_values last_exponent)
      (exponent + 1) (used + picked) next_carry) by
    (pose proof (SequenceEvaluation_range__coefficient_accumulation
      count last_exponent point
      (EvaluationWeights power_values last_exponent)
      (exponent + 1) (used + picked) next_carry) as Hrange; lia).
  assert (Hmodulus : SequenceModulus <> 0) by (unfold SequenceModulus; lia).
  assert (HmodulusPos : 0 < SequenceModulus) by (unfold SequenceModulus; lia).
  assert (HmodulusPosLit : 0 < 998244353) by lia.
  assert (HbpNonneg :
    0 <= Binomial (Z.to_nat (count - used)) (Z.to_nat picked) mod SequenceModulus *
      (Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked
        mod SequenceModulus)) by
    (pose proof (Z.mod_pos_bound (Binomial (Z.to_nat (count - used)) (Z.to_nat picked))
      SequenceModulus ltac:(unfold SequenceModulus; lia)) as Hrange;
     pose proof (Z.mod_pos_bound
       (Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked)
       SequenceModulus ltac:(unfold SequenceModulus; lia)) as Hrange2;
     lia).
  assert (Hpre4nonneg : 0 <= retval_2 * point) by lia.
  assert (Hpre8nonneg :
    0 <= retval *
      SequenceEvaluation count last_exponent point
        (EvaluationWeights power_values last_exponent)
        (exponent + 1) (used + picked) ((carry + picked) / 2)) by
    (pose proof (SequenceEvaluation_range__coefficient_accumulation
      count last_exponent point
      (EvaluationWeights power_values last_exponent)
      (exponent + 1) (used + picked) ((carry + picked) / 2)) as Hrange; lia).
  assert (Hpre11nonneg :
    0 <= Binomial (Z.to_nat (count - used)) (Z.to_nat picked) mod SequenceModulus *
      (Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked
        mod SequenceModulus)) by exact HbpNonneg.
  rewrite (Z.rem_mod_nonneg (retval_2 * point) 998244353 Hpre4nonneg HmodulusPosLit) in PreH4.
  rewrite (Z.rem_mod_nonneg
    (retval * SequenceEvaluation count last_exponent point
      (EvaluationWeights power_values last_exponent)
      (exponent + 1) (used + picked) ((carry + picked) / 2))
    998244353 Hpre8nonneg HmodulusPosLit) in PreH8.
  rewrite (Z.rem_mod_nonneg
    (Binomial (Z.to_nat (count - used)) (Z.to_nat picked) mod SequenceModulus *
      (Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked
        mod SequenceModulus)) 998244353 Hpre11nonneg HmodulusPosLit) in PreH11.
  rewrite PreH8, PreH11.
  unfold ChoiceSumPrefix in PreH41.
  unfold ChoiceSumPrefix.
  rewrite ZInterval_succ__coefficient_accumulation by lia.
  rewrite map_app, fold_right_app.
  simpl.
  rewrite PreH41.
  rewrite Hparity.
  rewrite (fold_right_add_acc__coefficient_accumulation
    (map
      (fun take : Z =>
        Binomial (Z.to_nat (count - used)) (Z.to_nat take) *
        Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ take *
        (if Z.even (carry + take) then 1 else point) *
        SequenceEvaluation count last_exponent point
          (EvaluationWeights power_values last_exponent)
          (exponent + 1) (used + take) ((carry + take) / 2))
      (ZInterval 0 picked))
    (Binomial (Z.to_nat (count - used)) (Z.to_nat picked) *
     Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked *
     point *
     SequenceEvaluation count last_exponent point
       (EvaluationWeights power_values last_exponent)
       (exponent + 1) (used + picked) ((carry + picked) / 2) + 0)).
  unfold SequenceModulus in *.
  set (summandTerm := fold_right Z.add 0
    (map
      (fun take : Z =>
        Binomial (Z.to_nat (count - used)) (Z.to_nat take) *
        Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ take *
        (if Z.even (carry + take) then 1 else point) *
        SequenceEvaluation count last_exponent point
          (EvaluationWeights power_values last_exponent)
          (exponent + 1) (used + take) ((carry + take) / 2))
      (ZInterval 0 picked))).
  set (binomTerm := Binomial (Z.to_nat (count - used)) (Z.to_nat picked)).
  set (powerTerm :=
    Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked).
  set (evalTerm := SequenceEvaluation count last_exponent point
    (EvaluationWeights power_values last_exponent)
    (exponent + 1) (used + picked) ((carry + picked) / 2)).
  assert (HevalTermNonneg : 0 <= evalTerm) by
    (subst evalTerm;
     pose proof (SequenceEvaluation_range__coefficient_accumulation
       count last_exponent point
       (EvaluationWeights power_values last_exponent)
       (exponent + 1) (used + picked) ((carry + picked) / 2)) as Hrange;
     exact (proj1 Hrange)).
  etransitivity.
  - refine (modular_step_mul_point__coefficient_accumulation
      summandTerm binomTerm powerTerm evalTerm point HevalTermNonneg PreH18).
  - replace (summandTerm + (binomTerm * powerTerm * point * evalTerm + 0)) with
      (summandTerm + binomTerm * powerTerm * point * evalTerm) by ring.
    reflexivity.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_10_1 : evaluate_sequence_polynomial_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_10_1_split_goal_1.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_10_2_split_goal_1 : evaluate_sequence_polynomial_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg in PreH32 by lia.
  rewrite PreH31 in PreH32.
  rewrite Z.quot_div_nonneg in PreH34 by lia.
  rewrite PreH31 in PreH4.
  rewrite (Z.rem_mod_nonneg (carry + picked) 2 ltac:(lia) ltac:(lia)) in PreH4.
  assert (Hparity : (if Z.even (carry + picked) then 1 else point) = 1).
  {
    destruct (Z.even (carry + picked)) eqn:Heven; [reflexivity |].
    exfalso.
    assert (HevenTrue : Z.even (carry + picked) = true).
    {
      apply Z.even_spec.
      apply Z.mod_divide in PreH4; [| lia].
      destruct PreH4 as [factor Hfactor].
      exists factor.
      change (carry + picked = factor * 2) in Hfactor.
      rewrite Z.mul_comm in Hfactor.
      exact Hfactor.
    }
    rewrite HevenTrue in Heven.
    discriminate.
  }
  assert (HcoeffRow : count - used < Zlength coefficients).
  {
    pose proof (PreH20 count 0 ltac:(lia) ltac:(lia) ltac:(left; lia)) as Hbin.
    unfold TwoIndex, SequenceModulus in Hbin.
    replace (Z.to_nat 0) with 0%nat in Hbin by reflexivity.
    rewrite Binomial_zero_column__coefficient_accumulation in Hbin.
    simpl in Hbin.
    assert (count < Zlength coefficients) by
      (eapply (TwoIndex_forces_row__coefficient_accumulation coefficients count);
       [lia | exact Hbin]).
    lia.
  }
  unfold WeightPowerTableConsistent in PreH21.
  assert (HpowerRow : exponent < Zlength power_values).
  {
    pose proof (PreH21 exponent 0 ltac:(lia) ltac:(lia) ltac:(left; lia)) as Hpow.
    unfold TwoIndex, SequenceModulus in Hpow.
    rewrite Z.pow_0_r in Hpow.
    simpl in Hpow.
    eapply (TwoIndex_forces_row__coefficient_accumulation power_values exponent);
      [lia | exact Hpow].
  }
  assert (HevalDepth : exponent + 1 < Zlength table).
  {
    pose proof (PreH39 (exponent + 1) count 0
      ltac:(lia) ltac:(lia) ltac:(split; [lia | apply Z.div_pos; lia])
      ltac:(left; lia)) as Heval.
    rewrite SequenceEvaluation_full__coefficient_accumulation in Heval.
    eapply (ThreeIndex_forces_depth__coefficient_accumulation
      table (exponent + 1) count); [lia | lia | exact Heval].
  }
  assert (HevalRow : used + picked < Zlength (Znth (exponent + 1) table [])).
  {
    pose proof (PreH39 (exponent + 1) count 0
      ltac:(lia) ltac:(lia) ltac:(split; [lia | apply Z.div_pos; lia])
      ltac:(left; lia)) as Heval.
    rewrite SequenceEvaluation_full__coefficient_accumulation in Heval.
    assert (HrowCount : count < Zlength (Znth (exponent + 1) table [])) by
      (eapply (ThreeIndex_forces_row__coefficient_accumulation
        table (exponent + 1) count); [lia | exact Heval]).
    lia.
  }
  rewrite (Znth_indep__coefficient_accumulation (count - used) coefficients _ []
    ltac:(lia) HcoeffRow) in PreH8.
  rewrite (Znth_indep__coefficient_accumulation exponent power_values _ []
    ltac:(lia) HpowerRow) in PreH8.
  rewrite (Znth_indep__coefficient_accumulation (exponent + 1) table _ []
    ltac:(lia) HevalDepth) in PreH5.
  rewrite (Znth_indep__coefficient_accumulation (used + picked) (Znth (exponent + 1) table []) _ []
    ltac:(lia) HevalRow) in PreH5.
  pose proof (PreH20 (count - used) picked
    ltac:(lia) ltac:(lia) ltac:(left; lia)) as Hbin.
  pose proof (PreH21 exponent picked
    ltac:(lia) ltac:(lia) ltac:(left; lia)) as Hpow.
  pose proof (PreH39 (exponent + 1) (used + picked) next_carry
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left; lia)) as Heval.
  unfold TwoIndex in Hbin, Hpow.
  unfold ThreeIndex, TwoIndex in Heval.
  rewrite Hbin, Hpow in PreH8.
  rewrite Heval in PreH5.
  rewrite PreH32 in PreH5.
  assert (Hmodulus : SequenceModulus <> 0) by (unfold SequenceModulus; lia).
  assert (HmodulusPos : 0 < SequenceModulus) by (unfold SequenceModulus; lia).
  assert (HmodulusPosLit : 0 < 998244353) by lia.
  assert (HbpNonneg :
    0 <= Binomial (Z.to_nat (count - used)) (Z.to_nat picked) mod SequenceModulus *
      (Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked
        mod SequenceModulus)) by
    (pose proof (Z.mod_pos_bound (Binomial (Z.to_nat (count - used)) (Z.to_nat picked))
      SequenceModulus ltac:(unfold SequenceModulus; lia)) as Hrange;
     pose proof (Z.mod_pos_bound
       (Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked)
       SequenceModulus ltac:(unfold SequenceModulus; lia)) as Hrange2;
     lia).
  rewrite (Z.rem_mod_nonneg
    (Binomial (Z.to_nat (count - used)) (Z.to_nat picked) mod SequenceModulus *
      (Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked
        mod SequenceModulus)) 998244353 HbpNonneg HmodulusPosLit) in PreH8.
  rewrite PreH5, PreH8.
  unfold ChoiceSumPrefix in PreH38.
  unfold ChoiceSumPrefix.
  rewrite ZInterval_succ__coefficient_accumulation by lia.
  rewrite map_app, fold_right_app.
  simpl.
  rewrite PreH38.
  rewrite Hparity.
  repeat rewrite Z.mul_1_r.
  rewrite Z.add_0_r.
  rewrite (fold_right_add_acc__coefficient_accumulation
    (map
      (fun take : Z =>
        Binomial (Z.to_nat (count - used)) (Z.to_nat take) *
        Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ take *
        (if Z.even (carry + take) then 1 else point) *
        SequenceEvaluation count last_exponent point
          (EvaluationWeights power_values last_exponent)
          (exponent + 1) (used + take) ((carry + take) / 2))
      (ZInterval 0 picked))
    (Binomial (Z.to_nat (count - used)) (Z.to_nat picked) *
     Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked *
     SequenceEvaluation count last_exponent point
       (EvaluationWeights power_values last_exponent)
       (exponent + 1) (used + picked) ((carry + picked) / 2))).
  unfold SequenceModulus in *.
  set (summandTerm := fold_right Z.add 0
    (map
      (fun take : Z =>
        Binomial (Z.to_nat (count - used)) (Z.to_nat take) *
        Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ take *
        (if Z.even (carry + take) then 1 else point) *
        SequenceEvaluation count last_exponent point
          (EvaluationWeights power_values last_exponent)
          (exponent + 1) (used + take) ((carry + take) / 2))
      (ZInterval 0 picked))).
  set (binomTerm := Binomial (Z.to_nat (count - used)) (Z.to_nat picked)).
  set (powerTerm :=
    Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked).
  set (evalTerm := SequenceEvaluation count last_exponent point
    (EvaluationWeights power_values last_exponent)
    (exponent + 1) (used + picked) ((carry + picked) / 2)).
  assert (HevalTermNonneg : 0 <= evalTerm) by
    (subst evalTerm;
     pose proof (SequenceEvaluation_range__coefficient_accumulation
       count last_exponent point
       (EvaluationWeights power_values last_exponent)
       (exponent + 1) (used + picked) ((carry + picked) / 2)) as Hrange;
     exact (proj1 Hrange)).
  etransitivity.
  - refine (modular_step_mul__coefficient_accumulation
      summandTerm binomTerm powerTerm evalTerm HevalTermNonneg).
  - reflexivity.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_10_2 : evaluate_sequence_polynomial_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_10_2_split_goal_1.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_11 : evaluate_sequence_polynomial_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hpicked : picked = count - used + 1) by lia.
  assert (HcellValue :
    value = SequenceEvaluation count last_exponent point
      (EvaluationWeights power_values last_exponent) exponent used carry) by
    (rewrite PreH24, Hpicked;
     apply choice_sum_prefix_full__evaluation_recurrence; lia).
  set (updatedCell := replace_Znth carry value
    (Znth used (Znth exponent table inhabitant) inhabitant)).
  set (updatedRow := replace_Znth used updatedCell
    (Znth exponent table inhabitant)).
  pose (updatedTable := replace_Znth exponent updatedRow table).
  Exists updatedTable.
  split_pure_spatial.
  - unfold updatedTable.
    pose proof (IntArray3.missing_i_merge_to_full
      evaluations exponent 102 31 31 table updatedRow) as Hmerge.
    change (IntArray3.PlaneArray.full
      (IntArray3.plane_addr evaluations 31 31 exponent) 31 31 updatedRow) with
      (IntArray2.full
        (evaluations + exponent * 31 * 31 * sizeof ( INT )) 31 31 updatedRow) in Hmerge.
    assert (HplaneAddress :
      evaluations + exponent * 31 * 31 * sizeof ( INT ) =
      evaluations + exponent * (31 * (31 * sizeof ( INT )))) by ring.
    rewrite HplaneAddress in Hmerge.
    sep_apply_l_atomic Hmerge.
    + dump_pre_spatial; lia.
    + cancel.
  - prop_apply_p (IntArray3.missing_i_Zlength
      evaluations exponent 0 102 31 31 table).
    Intros_p HtableLen.
    prop_apply_p (IntArray2.full_Zlength
      (evaluations + exponent * (31 * (31 * sizeof ( INT )))) 31 31 updatedRow).
    Intros_p HrowUpdatedLen.
    assert (HrowLen : Zlength (Znth exponent table inhabitant) = 31).
    { assert (Htmp := HrowUpdatedLen).
      unfold updatedRow in Htmp.
      rewrite Zlength_replace_Znth__evaluation_recurrence in Htmp.
      exact Htmp. }
    sep_apply_l_atomic (IntArray2.full_split_to_missing_i
      (evaluations + exponent * (31 * (31 * sizeof ( INT )))) used 31 31 updatedRow).
    + dump_pre_spatial; lia.
    + prop_apply_p (IntArray.full_Zlength
        (IntArray2.row_addr
          (evaluations + exponent * (31 * (31 * sizeof ( INT )))) 31 used)
        31 (Znth used updatedRow [])).
      Intros_p HcellUpdatedLen.
      assert (HcellLen :
        Zlength (Znth used (Znth exponent table inhabitant) inhabitant) = 31).
      { assert (HsameCell : Znth used updatedRow [] = updatedCell).
        { unfold updatedRow.
          rewrite Znth_replace_Znth_Same by (rewrite HrowLen; lia).
          reflexivity. }
        assert (Htmp := HcellUpdatedLen).
        rewrite HsameCell in Htmp.
        unfold updatedCell in Htmp.
        rewrite Zlength_replace_Znth__evaluation_recurrence in Htmp.
        exact Htmp. }
      assert (HrowDefault :
        Znth exponent table inhabitant = Znth exponent table []).
      { apply Znth_indep. rewrite HtableLen; lia. }
      assert (HrowLenDefault : Zlength (Znth exponent table []) = 31).
      { rewrite <- HrowDefault. exact HrowLen. }
      assert (HcellDefault :
        Znth used (Znth exponent table inhabitant) inhabitant =
        Znth used (Znth exponent table []) []).
      { rewrite HrowDefault.
        apply Znth_indep.
        rewrite HrowLenDefault.
        lia. }
      split_pures.
      all: dump_pre_spatial; try assumption; try lia.
      unfold EvaluationTableProgress.
      intro e.
      intro u.
      intro c.
      intro He.
      intro Hu.
      intro Hc.
      intro Horder.
      unfold ThreeIndex, TwoIndex.
      destruct He as [He0 HeLast].
      destruct Hu as [Hu0 HuCount].
      destruct Hc as [Hc0 HcHalf].
      destruct (Z.eq_dec e exponent) as [Heq | Hne].
      * subst e.
        destruct (Z.eq_dec u used) as [Hueq | Hune].
        -- subst u.
           destruct (Z.eq_dec c carry) as [Hceq | Hcne].
           ++ subst c.
              unfold updatedTable.
              rewrite Znth_replace_Znth_Same by (rewrite HtableLen; lia).
              unfold updatedRow.
              rewrite Znth_replace_Znth_Same by (rewrite HrowLen; lia).
              unfold updatedCell.
              rewrite Znth_replace_Znth_Same by (rewrite HcellLen; lia).
              exact HcellValue.
           ++ unfold updatedTable.
              rewrite Znth_replace_Znth_Same by (rewrite HtableLen; lia).
              unfold updatedRow.
              rewrite Znth_replace_Znth_Same by (rewrite HrowLen; lia).
              unfold updatedCell.
              assert (HcarryNe : carry <> c) by (intro HcarryEq; apply Hcne; lia).
              rewrite Znth_replace_Znth_Diff by (try rewrite HcellLen; lia).
              rewrite HcellDefault.
              assert (HcOld : c < carry).
              { destruct Horder as [Hlt | Hrest].
                - lia.
                - destruct Hrest as [_ Hinner].
                  destruct Hinner as [HuOld | Hsame].
                  + lia.
                  + destruct Hsame as [_ HcBound]. lia. }
              apply PreH25.
              { lia. }
              { lia. }
              { lia. }
              { right.
                split.
                - reflexivity.
                - right.
                  split.
                  + reflexivity.
                  + exact HcOld. }
        -- unfold updatedTable.
           rewrite Znth_replace_Znth_Same by (rewrite HtableLen; lia).
           unfold updatedRow.
           assert (HusedNe : used <> u) by (intro HusedEq; apply Hune; lia).
           rewrite Znth_replace_Znth_Diff by (try rewrite HrowLen; lia).
           rewrite HrowDefault.
           assert (HuOld : u < used).
           { destruct Horder as [Hlt | Hrest].
             - lia.
             - destruct Hrest as [_ Hinner].
               destruct Hinner as [HuLess | Hsame].
               + exact HuLess.
               + destruct Hsame as [HuEq _]. contradiction. }
           apply PreH25.
           { lia. }
           { lia. }
           { lia. }
           { right.
             split.
             - reflexivity.
             - left.
               exact HuOld. }
      * unfold updatedTable.
        assert (HneOuter : exponent <> e) by (intro Heq; apply Hne; lia).
        rewrite Znth_replace_Znth_Diff by (try rewrite HtableLen; lia).
        apply PreH25.
        { lia. }
        { lia. }
        { lia. }
        { destruct Horder as [Hlt | Hrest].
          - left. exact Hlt.
          - destruct Hrest as [HeqOld _]. contradiction. }
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_12_split_goal_1 : evaluate_sequence_polynomial_entail_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  unfold EvaluationTableProgress in *.
  intros e u c He Hu Hc Hfront.
  apply PreH20; try assumption.
  destruct Hfront as [Hlater | [Hsame [Hrow | [HsameRow Hcol]]]].
  - left; exact Hlater.
  - right; split; [exact Hsame |].
    destruct (Z_lt_ge_dec u used) as [HrowOld | HrowComplete].
    + left; exact HrowOld.
    + assert (u = used) by lia.
      subst u.
      right; split; [reflexivity |].
      rewrite Z.quot_div_nonneg in PreH1 by lia.
      lia.
  - exfalso; lia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_12 : evaluate_sequence_polynomial_entail_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_12_split_goal_1.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_13_split_goal_1 : evaluate_sequence_polynomial_entail_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  unfold EvaluationTableProgress in *.
  intros e u c He Hu Hc Hfront.
  apply PreH17; try assumption.
  destruct Hfront as [Hlater | [Hsame [Hrow | [HsameRow Hcol]]]].
  - destruct (Z_lt_ge_dec exponent e) as [HlaterOld | HsameLayer].
    + left; exact HlaterOld.
    + right; split; [lia |].
      left.
      assert (used = count + 1) by lia.
      lia.
  - exfalso; lia.
  - exfalso; lia.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_entail_wit_13 : evaluate_sequence_polynomial_entail_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_entail_wit_13_split_goal_1.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_return_wit_1_split_goal_1 : evaluate_sequence_polynomial_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  assert (Hvalue : Znth 0 (Znth 0 (Znth 0 table inhabitant) inhabitant) 0 =
      SequenceEvaluation count last_exponent point
        (EvaluationWeights power_values last_exponent) 0 0 0).
  { eapply (EvaluationTableProgress_return_cell__evaluation_frontiers table
      count last_exponent point
      (EvaluationWeights power_values last_exponent) exponent);
      [lia | lia | lia | exact PreH15]. }
  rewrite Hvalue.
  unfold SequenceEvaluation, SequenceModulus.
  exact (proj2 (Z.mod_pos_bound _ 998244353 (ltac:(lia)))).
Qed.

Lemma proof_of_evaluate_sequence_polynomial_return_wit_1_split_goal_2 : evaluate_sequence_polynomial_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  assert (Hvalue : Znth 0 (Znth 0 (Znth 0 table inhabitant) inhabitant) 0 =
      SequenceEvaluation count last_exponent point
        (EvaluationWeights power_values last_exponent) 0 0 0).
  { eapply (EvaluationTableProgress_return_cell__evaluation_frontiers table
      count last_exponent point
      (EvaluationWeights power_values last_exponent) exponent);
      [lia | lia | lia | exact PreH15]. }
  rewrite Hvalue.
  unfold SequenceEvaluation, SequenceModulus.
  exact (proj1 (Z.mod_pos_bound _ 998244353 (ltac:(lia)))).
Qed.

Lemma proof_of_evaluate_sequence_polynomial_return_wit_1_split_goal_3 : evaluate_sequence_polynomial_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  intros.
  eapply (EvaluationTableProgress_return_cell__evaluation_frontiers table
      count last_exponent point
      (EvaluationWeights power_values last_exponent) exponent);
    [lia | lia | lia | exact PreH15].
Qed.

Lemma proof_of_evaluate_sequence_polynomial_return_wit_1 : evaluate_sequence_polynomial_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_return_wit_1_split_goal_1.
  - Goal_apply proof_of_evaluate_sequence_polynomial_return_wit_1_split_goal_2.
  - Goal_apply proof_of_evaluate_sequence_polynomial_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_1_pure_split_goal_1 : evaluate_sequence_polynomial_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  assert (Hused30 : used <= 30) by (rewrite PreH15; exact PreH18).
  assert (Hused_half : used ÷ 2 <= 30 / 2).
  { rewrite (zdiv_equiv used 2 ltac:(lia) ltac:(lia)).
    exact (Z.div_le_mono used 30 2 ltac:(lia) Hused30). }
  change (carry <= 30 / 2).
  exact (Z.le_trans carry (used ÷ 2) (30 / 2) PreH16 Hused_half).
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_1_pure : evaluate_sequence_polynomial_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_partial_solve_wit_1_pure_split_goal_1.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_1 : evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  prop_apply_p (IntArray2.full_Zlength choose 31 31 coefficients).
  Intros_p Hcoefficients_length.
  dump_pre_spatial.
  rewrite (Znth_indep coefficients (count - used) _ []) by lia.
  unfold BinomialTablePrefix in PreH32.
  pose proof (PreH32 (count - used) picked ltac:(lia) ltac:(lia)
    (ltac:(left; lia))) as Hlookup.
  unfold TwoIndex in Hlookup.
  rewrite Hlookup.
  destruct (Z.mod_pos_bound (Binomial (Z.to_nat (count - used)) (Z.to_nat picked))
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as [Hnonneg _].
  exact Hnonneg.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_2 : evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  prop_apply_p (IntArray2.full_Zlength choose 31 31 coefficients).
  Intros_p Hcoefficients_length.
  dump_pre_spatial.
  rewrite (Znth_indep coefficients (count - used) _ []) by lia.
  unfold BinomialTablePrefix in PreH32.
  pose proof (PreH32 (count - used) picked ltac:(lia) ltac:(lia)
    (ltac:(left; lia))) as Hlookup.
  unfold TwoIndex in Hlookup.
  rewrite Hlookup.
  destruct (Z.mod_pos_bound (Binomial (Z.to_nat (count - used)) (Z.to_nat picked))
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as [_ Hupper].
  unfold SequenceModulus in Hupper.
  exact Hupper.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_3 : evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  prop_apply_p (IntArray2.full_Zlength powers 101 31 power_values).
  Intros_p Hpowers_length.
  dump_pre_spatial.
  rewrite (Znth_indep power_values exponent _ []) by lia.
  unfold WeightPowerTableConsistent, WeightPowerTablePrefix in PreH33.
  pose proof (PreH33 exponent picked ltac:(lia) ltac:(lia)
    (ltac:(left; lia))) as Hlookup.
  unfold TwoIndex in Hlookup.
  rewrite Hlookup.
  destruct (Z.mod_pos_bound
    (Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked)
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as [Hnonneg _].
  exact Hnonneg.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_4 : evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  prop_apply_p (IntArray2.full_Zlength powers 101 31 power_values).
  Intros_p Hpowers_length.
  dump_pre_spatial.
  rewrite (Znth_indep power_values exponent _ []) by lia.
  unfold WeightPowerTableConsistent, WeightPowerTablePrefix in PreH33.
  pose proof (PreH33 exponent picked ltac:(lia) ltac:(lia)
    (ltac:(left; lia))) as Hlookup.
  unfold TwoIndex in Hlookup.
  rewrite Hlookup.
  destruct (Z.mod_pos_bound
    (Znth exponent (EvaluationWeights power_values last_exponent) 0 ^ picked)
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as [_ Hupper].
  unfold SequenceModulus in Hupper.
  exact Hupper.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_6_pure : evaluate_sequence_polynomial_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_1.
  - Goal_apply proof_of_evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_2.
  - Goal_apply proof_of_evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_3.
  - Goal_apply proof_of_evaluate_sequence_polynomial_partial_solve_wit_6_pure_split_goal_4.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_8_pure_split_goal_1 : evaluate_sequence_polynomial_partial_solve_wit_8_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  prop_apply_p (IntArray3.full_Zlength evaluations 102 31 31 table).
  Intros_p Htable_length.
  rewrite (Znth_indep table (exponent + 1) _ []) by lia.
  sep_apply (IntArray3.full_split_to_missing_i evaluations (exponent + 1) 102 31 31 table
    ltac:(lia)).
  prop_apply_p (IntArray2.full_Zlength (IntArray3.plane_addr evaluations 31 31 (exponent + 1)) 31 31 (Znth (exponent + 1) table [])).
  Intros_p Hplane_length.
  dump_pre_spatial.
  assert (Hcarry_used : carry <= used).
  { assert (Hhalf_used : used ÷ 2 <= used).
    { rewrite (zdiv_equiv used 2 ltac:(lia) ltac:(lia)).
      apply Zdiv_le_upper_bound; lia. }
    exact (Z.le_trans carry (used ÷ 2) used PreH44 Hhalf_used). }
  assert (Hsum : carry + picked <= used + picked) by
    (apply Z.add_le_mono; [exact Hcarry_used | exact (Z.le_refl picked)]).
  rewrite (zdiv_equiv (carry + picked) 2 ltac:(lia) ltac:(lia)).
  rewrite (Znth_indep (Znth (exponent + 1) table []) (used + picked) _ []) by lia.
  unfold EvaluationTableProgress in PreH56.
  pose proof (PreH56 (exponent + 1) (used + picked) ((carry + picked) / 2)
    ltac:(lia) ltac:(lia)
    ltac:(split; [apply Z_div_nonneg_nonneg; lia | exact (Z.div_le_mono (carry + picked) (used + picked) 2 ltac:(lia) Hsum)])
    (ltac:(left; lia))) as Hlookup.
  unfold ThreeIndex, TwoIndex in Hlookup.
  rewrite Hlookup.
  unfold SequenceEvaluation.
  destruct (Z.mod_pos_bound
    (fold_right Z.add 0 (map (fun indices =>
      SequenceWeight (EvaluationWeights power_values last_exponent) indices *
      point ^ BinaryWeight ((carry + picked) / 2 +
        ExponentSumFrom (exponent + 1) indices))
      (ExponentSequences (Z.to_nat (count - (used + picked)))
        (ZInterval (exponent + 1) (last_exponent + 1)))))
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as [Hnonneg _].
  exact Hnonneg.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_8_pure_split_goal_2 : evaluate_sequence_polynomial_partial_solve_wit_8_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  prop_apply_p (IntArray3.full_Zlength evaluations 102 31 31 table).
  Intros_p Htable_length.
  rewrite (Znth_indep table (exponent + 1) _ []) by lia.
  sep_apply (IntArray3.full_split_to_missing_i evaluations (exponent + 1) 102 31 31 table
    ltac:(lia)).
  prop_apply_p (IntArray2.full_Zlength (IntArray3.plane_addr evaluations 31 31 (exponent + 1)) 31 31 (Znth (exponent + 1) table [])).
  Intros_p Hplane_length.
  dump_pre_spatial.
  assert (Hcarry_used : carry <= used).
  { assert (Hhalf_used : used ÷ 2 <= used).
    { rewrite (zdiv_equiv used 2 ltac:(lia) ltac:(lia)).
      apply Zdiv_le_upper_bound; lia. }
    exact (Z.le_trans carry (used ÷ 2) used PreH44 Hhalf_used). }
  assert (Hsum : carry + picked <= used + picked) by
    (apply Z.add_le_mono; [exact Hcarry_used | exact (Z.le_refl picked)]).
  rewrite (zdiv_equiv (carry + picked) 2 ltac:(lia) ltac:(lia)).
  rewrite (Znth_indep (Znth (exponent + 1) table []) (used + picked) _ []) by lia.
  unfold EvaluationTableProgress in PreH56.
  pose proof (PreH56 (exponent + 1) (used + picked) ((carry + picked) / 2)
    ltac:(lia) ltac:(lia)
    ltac:(split; [apply Z_div_nonneg_nonneg; lia | exact (Z.div_le_mono (carry + picked) (used + picked) 2 ltac:(lia) Hsum)])
    (ltac:(left; lia))) as Hlookup.
  unfold ThreeIndex, TwoIndex in Hlookup.
  rewrite Hlookup.
  unfold SequenceEvaluation.
  destruct (Z.mod_pos_bound
    (fold_right Z.add 0 (map (fun indices =>
      SequenceWeight (EvaluationWeights power_values last_exponent) indices *
      point ^ BinaryWeight ((carry + picked) / 2 +
        ExponentSumFrom (exponent + 1) indices))
      (ExponentSequences (Z.to_nat (count - (used + picked)))
        (ZInterval (exponent + 1) (last_exponent + 1)))))
    SequenceModulus ltac:(unfold SequenceModulus; lia)) as [_ Hupper].
  unfold SequenceModulus in Hupper.
  exact Hupper.
Qed.

Lemma proof_of_evaluate_sequence_polynomial_partial_solve_wit_8_pure : evaluate_sequence_polynomial_partial_solve_wit_8_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_sequence_polynomial_partial_solve_wit_8_pure_split_goal_1.
  - Goal_apply proof_of_evaluate_sequence_polynomial_partial_solve_wit_8_pure_split_goal_2.


Qed.

Lemma proof_of_evaluate_degree_filter_entail_wit_1_split_goal_1 : evaluate_degree_filter_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_evaluate_degree_filter_entail_wit_1_split_goal_2 : evaluate_degree_filter_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_evaluate_degree_filter_entail_wit_1 : evaluate_degree_filter_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_degree_filter_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_evaluate_degree_filter_entail_wit_1_split_goal_2.
Qed.

Lemma proof_of_evaluate_degree_filter_entail_wit_2_split_goal_1 : evaluate_degree_filter_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH19, PreH18.
  unfold DegreeFilterPrefix, SequenceModulus.
  assert (0 <= degree) by lia.
  replace (ZInterval 0 (degree + 1)) with (ZInterval 0 degree ++ [degree]).
  - rewrite map_app, fold_right_app.
    simpl.
    unfold ModPower, SequenceModulus.
    assert (forall xs (acc : Z),
      fold_right Z.add acc xs = fold_right Z.add 0 xs + acc) as Hfold by
        (induction xs as [|x xs IH]; intros acc; simpl; [lia | rewrite IH, IH; lia]).
    set (xs := map (fun power0 : Z => inverse_point ^ power0) (ZInterval 0 degree)).
    set (next_power := inverse_point ^ degree).
    rewrite Zquot.Zrem_Zmod_pos by
      (pose proof (Z_mod_lt (fold_right Z.add 0 xs) 998244353 ltac:(lia)) as Hsum_mod;
       pose proof (Z_mod_lt next_power 998244353 ltac:(lia)) as Hpow_mod;
       lia).
    rewrite (Hfold xs (next_power + 0)).
    rewrite Z.add_0_r.
    rewrite (Z.add_mod (fold_right Z.add 0 xs) next_power 998244353) by (unfold SequenceModulus; lia).
    reflexivity.
  - unfold ZInterval.
    simpl.
    replace (degree - 0) with degree by lia.
    replace (degree + 1 - 0) with (degree + 1) by lia.
    rewrite (Z2Nat.inj_add degree 1) by lia.
    simpl.
    rewrite (seq_app (Z.to_nat degree)).
    rewrite map_app.
    simpl.
    repeat f_equal.
    symmetry.
    apply Z2Nat.id; lia.
Qed.

Lemma proof_of_evaluate_degree_filter_entail_wit_2_split_goal_2 : evaluate_degree_filter_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH18.
  unfold ModPower, SequenceModulus.
  rewrite Zquot.Zrem_Zmod_pos by
    (pose proof (Z_mod_lt (inverse_point ^ degree) 998244353 ltac:(lia)) as Hpow_mod;
     pose proof (Z.pow_nonneg inverse_point degree ltac:(lia)) as Hpow;
     lia).
  replace (degree + 1) with (Z.succ degree) by lia.
  rewrite Z.pow_succ_r by lia.
  rewrite Z.mul_mod_idemp_l by (unfold SequenceModulus; lia).
  rewrite Z.mul_comm.
  reflexivity.
Qed.

Lemma proof_of_evaluate_degree_filter_entail_wit_2 : evaluate_degree_filter_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_degree_filter_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_evaluate_degree_filter_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_evaluate_degree_filter_return_wit_1_split_goal_1 : evaluate_degree_filter_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (degree = limit + 1) by lia.
  subst degree.
  exact PreH13.
Qed.

Lemma proof_of_evaluate_degree_filter_return_wit_1 : evaluate_degree_filter_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_evaluate_degree_filter_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_valid_sequence_weight_entail_wit_1_split_goal_1 : valid_sequence_weight_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold RootFilterPrefix, ZInterval; simpl; reflexivity).
Qed.

Lemma proof_of_valid_sequence_weight_entail_wit_1_split_goal_2 : valid_sequence_weight_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(unfold InverseRootPower; vm_compute; reflexivity).
Qed.

Lemma proof_of_valid_sequence_weight_entail_wit_1_split_goal_3 : valid_sequence_weight_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(unfold ForwardRootPower; vm_compute; reflexivity).
Qed.

Lemma proof_of_valid_sequence_weight_entail_wit_1 : valid_sequence_weight_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_valid_sequence_weight_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_valid_sequence_weight_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_valid_sequence_weight_entail_wit_1_split_goal_3.
Qed.

Lemma proof_of_valid_sequence_weight_entail_wit_2_split_goal_1 : valid_sequence_weight_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  subst point.
  subst inverse_point.
  subst retval_2.
  subst retval.
  subst total.
  assert (Hevaluation :
    SequenceEvaluation count last_exponent (ForwardRootPower index)
      (EvaluationWeights power_values last_exponent) 0 0 0 =
    SequenceEvaluation count last_exponent (ForwardRootPower index)
      values 0 0 0).
  { apply SequenceEvaluation_eq_mod_weights__root_accumulation.
    intros position Hposition.
    pose proof (In_ZInterval_bounds__root_accumulation 0 (last_exponent + 1)
      position Hposition) as Hbounds.
    destruct Hbounds as [Hposition_nonnegative Hposition_upper].
    rewrite Znth_EvaluationWeights__root_accumulation by lia.
    assert (Hcolumn_one : TwoIndex power_values position 1 =
        (Znth position values 0 ^ 1) mod SequenceModulus).
    { apply (PreH38 position 1); [lia | lia | left; lia]. }
    rewrite Hcolumn_one.
    rewrite Z.pow_1_r.
    rewrite Zmod_mod.
    reflexivity. }
  pose proof PreH17 as Hevaluation_nonnegative.
  rewrite Hevaluation in Hevaluation_nonnegative.
  assert (Hterm_nonnegative :
    0 <= SequenceEvaluation count last_exponent (ForwardRootPower index)
          values 0 0 0 *
        DegreeFilterPrefix (limit + 1) (InverseRootPower index)).
  { nia. }
  rewrite Hevaluation.
  rewrite (RootFilterPrefix_succ__root_accumulation count last_exponent
    limit values index PreH26).
  unfold SequenceModulus.
  apply (rem_add_mod_right__root_accumulation
    (RootFilterPrefix count last_exponent limit values index)
    (SequenceEvaluation count last_exponent (ForwardRootPower index)
       values 0 0 0 *
     DegreeFilterPrefix (limit + 1) (InverseRootPower index))
    998244353 PreH32 Hterm_nonnegative ltac:(lia)).
Qed.

Lemma proof_of_valid_sequence_weight_entail_wit_2_split_goal_2 : valid_sequence_weight_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(subst inverse_point; subst retval_6;
    rewrite Z.rem_mod_nonneg by nia;
    apply InverseRootPower_succ__root_accumulation; exact PreH26).
Qed.

Lemma proof_of_valid_sequence_weight_entail_wit_2_split_goal_3 : valid_sequence_weight_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(subst point; subst retval_5;
    rewrite Z.rem_mod_nonneg by nia;
    apply ForwardRootPower_succ__root_accumulation; exact PreH26).
Qed.

Lemma proof_of_valid_sequence_weight_entail_wit_2 : valid_sequence_weight_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_valid_sequence_weight_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_valid_sequence_weight_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_valid_sequence_weight_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_valid_sequence_weight_return_wit_1_split_goal_1 : valid_sequence_weight_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.rem_mod_nonneg by lia.
  assert (Hindex : index = 32) by lia.
  subst index.
  rewrite PreH21.
  change ((RootFilterPrefix count last_exponent limit values 32 *
    967049217) mod SequenceModulus =
    ValidSequenceWeight count last_exponent limit values).
  apply root_filter_correct__root_orthogonality; lia.
Qed.

Lemma proof_of_valid_sequence_weight_return_wit_1 : valid_sequence_weight_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_valid_sequence_weight_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_valid_sequence_weight_partial_solve_wit_3_pure_split_goal_1 : valid_sequence_weight_partial_solve_wit_3_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(fail).
  dump_pre_spatial.
  eapply WeightPowerTableConsistent_of_prefix__root_accumulation;
  [exact PreH16 | exact PreH34].
Qed.

Lemma proof_of_valid_sequence_weight_partial_solve_wit_3_pure : valid_sequence_weight_partial_solve_wit_3_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_valid_sequence_weight_partial_solve_wit_3_pure_split_goal_1.
Qed.
