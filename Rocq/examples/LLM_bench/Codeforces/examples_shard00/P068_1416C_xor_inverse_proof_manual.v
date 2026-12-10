From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P068_1416C_xor_inverse_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P068_1416C_xor_inverse_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P068_1416C_xor_inverse_lib.
Local Open Scope sac.

Lemma proof_of_solve_safety_wit_9_split_goal_1 : solve_safety_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CostBound in PreH20.
  destruct PreH20 as [_ [Hcostlen Hcells]].
  specialize (Hcells bit 1 ltac:(lia) ltac:(lia)).
  unfold CostAt in Hcells.
  pose proof (Znth_indep current_costs bit
    inhabitant (@nil Z) ltac:(lia)) as Hrow.
  rewrite Hrow.
  assert (Hzeros : zeros <= i - l) by lia.
  assert (Hstep : i - l + 1 <= r - l) by lia.
  assert (Hseg : 0 <= r - l) by lia.
  assert (Hsq :
    (i - l) * (i - l) + zeros <=
    (r - l) * (r - l)).
  {
    assert (Hleft :
      (i - l) * (i - l) + zeros <=
      (i - l) * (i - l + 1)).
    {
      replace ((i - l) * (i - l + 1))
        with ((i - l) * (i - l) + (i - l)) by ring.
      lia.
    }
    assert (Hmiddle :
      (i - l) * (i - l + 1) <=
      (r - l) * (i - l + 1)).
    { apply Z.mul_le_mono_nonneg_r; lia. }
    assert (Hright :
      (r - l) * (i - l + 1) <=
      (r - l) * (r - l)).
    { apply Z.mul_le_mono_nonneg_l; lia. }
    lia.
  }
  assert (Hfactor :
    (r - l) * (r - l) <=
    (bit + 1) * (r - l) * (r - l)).
  {
    assert (Hsquare_nonneg :
      0 <= (r - l) * (r - l)).
    { apply Z.square_nonneg. }
    pose proof (Z.mul_le_mono_nonneg_r 1 (bit + 1)
      ((r - l) * (r - l)) Hsquare_nonneg ltac:(lia))
      as Hmul.
    replace (1 * ((r - l) * (r - l)))
      with ((r - l) * (r - l)) in Hmul by ring.
    replace ((bit + 1) * (r - l) * (r - l))
      with ((bit + 1) * ((r - l) * (r - l))) by ring.
    exact Hmul.
  }
  assert (Hfinal :
    Znth 1 (Znth bit current_costs (@nil Z)) 0 + zeros <= INT64_MAX)
    by lia.
  dump_pre_spatial.
  exact Hfinal.
Qed.

Lemma proof_of_solve_safety_wit_9_split_goal_2 : solve_safety_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CostBound in PreH20.
  destruct PreH20 as [_ [Hcostlen Hcells]].
  specialize (Hcells bit 1 ltac:(lia) ltac:(lia)).
  unfold CostAt in Hcells.
  pose proof (Znth_indep current_costs bit
    inhabitant (@nil Z) ltac:(lia)) as Hrow.
  rewrite Hrow.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solve_safety_wit_9 : solve_safety_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_9_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_9_split_goal_2.
Qed.

Lemma proof_of_solve_safety_wit_13_split_goal_1 : solve_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CostBound in PreH20.
  destruct PreH20 as [_ [Hcostlen Hcells]].
  specialize (Hcells bit 0 ltac:(lia) ltac:(lia)).
  unfold CostAt in Hcells.
  pose proof (Znth_indep current_costs bit
    inhabitant (@nil Z) ltac:(lia)) as Hrow.
  rewrite Hrow.
  assert (Hones : ones <= i - l) by lia.
  assert (Hstep : i - l + 1 <= r - l) by lia.
  assert (Hseg : 0 <= r - l) by lia.
  assert (Hsq :
    (i - l) * (i - l) + ones <=
    (r - l) * (r - l)).
  {
    assert (Hleft :
      (i - l) * (i - l) + ones <=
      (i - l) * (i - l + 1)).
    {
      replace ((i - l) * (i - l + 1))
        with ((i - l) * (i - l) + (i - l)) by ring.
      lia.
    }
    assert (Hmiddle :
      (i - l) * (i - l + 1) <=
      (r - l) * (i - l + 1)).
    { apply Z.mul_le_mono_nonneg_r; lia. }
    assert (Hright :
      (r - l) * (i - l + 1) <=
      (r - l) * (r - l)).
    { apply Z.mul_le_mono_nonneg_l; lia. }
    lia.
  }
  assert (Hfactor :
    (r - l) * (r - l) <=
    (bit + 1) * (r - l) * (r - l)).
  {
    assert (Hsquare_nonneg :
      0 <= (r - l) * (r - l)).
    { apply Z.square_nonneg. }
    pose proof (Z.mul_le_mono_nonneg_r 1 (bit + 1)
      ((r - l) * (r - l)) Hsquare_nonneg ltac:(lia))
      as Hmul.
    replace (1 * ((r - l) * (r - l)))
      with ((r - l) * (r - l)) in Hmul by ring.
    replace ((bit + 1) * (r - l) * (r - l))
      with ((bit + 1) * ((r - l) * (r - l))) by ring.
    exact Hmul.
  }
  assert (Hfinal :
    Znth 0 (Znth bit current_costs (@nil Z)) 0 + ones <= INT64_MAX)
    by lia.
  dump_pre_spatial.
  exact Hfinal.
Qed.

Lemma proof_of_solve_safety_wit_13_split_goal_2 : solve_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CostBound in PreH20.
  destruct PreH20 as [_ [Hcostlen Hcells]].
  specialize (Hcells bit 0 ltac:(lia) ltac:(lia)).
  unfold CostAt in Hcells.
  pose proof (Znth_indep current_costs bit
    inhabitant (@nil Z) ltac:(lia)) as Hrow.
  rewrite Hrow.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_solve_safety_wit_13 : solve_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_safety_wit_13_split_goal_1.
  - Goal_apply proof_of_solve_safety_wit_13_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_1 : solve_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists cost_before.
  split_pure_spatial.
  - cancel (IntArray.full a_p n_total before).
    cancel (IntArray.mixed_full tmp_p n_total scratch).
    unfold Int64Array2.full, store_array.
    sep_apply_l_atomic
      (store_array_rec_split_to_rec__solve_counting
         (list Z) (Int64Array2.row_store 2) ( &( "cost" ) )
         0 bit 30 cost_before ltac:(lia)).
    replace (bit - 0) with bit by lia.
    replace (30 - 0) with 30 by lia.
    sep_apply_l_atomic
      (store_array_rec_split_to_rec__solve_counting
         (list Z) (Int64Array2.row_store 2) ( &( "cost" ) )
         bit (bit + 1) 30
         (sublist bit 30 cost_before) ltac:(lia)).
    replace (bit + 1 - bit) with 1 by lia.
    rewrite !Zsublist_Zsublist by lia.
    replace (0 + bit) with bit by lia.
    replace (1 + bit) with (bit + 1) by lia.
    replace (30 - bit + bit) with 30 by lia.
    rewrite (sublist_single inhabitant bit cost_before) by lia.
    pose proof (PreH15 bit ltac:(lia)) as Hrow_shape.
    destruct Hrow_shape as [[Hrow_len Hrow_nonneg0] Hrow_nonneg1].
    remember (Znth bit cost_before inhabitant) as row
      eqn:Hrow.
    rewrite Zlength_correct in Hrow_len.
    change (Z.of_nat (length row) = Z.of_nat 2%nat) in Hrow_len.
    apply Nat2Z.inj in Hrow_len.
    destruct row as [|v0 row]; simpl in Hrow_len; [discriminate |].
    destruct row as [|v1 row]; simpl in Hrow_len; [discriminate |].
    destruct row as [|v2 row]; [| simpl in Hrow_len; discriminate].
    cbn [store_array_rec].
    unfold Int64Array2.row_store, Int64Array2.row_addr,
      Int64Array2.ElemArray.full, store_array.
    cbn [store_array_rec].
    sep_apply_l_atomic
      (int64array2_rec_shift__solve_counting
         ( &( "cost" ) ) 2 (bit + 1) (bit + 1) 30
         (sublist (bit + 1) 30 cost_before)).
    unfold Int64Array2.row_store, Int64Array2.row_addr,
      Int64Array2.ElemArray.full, store_array.
    rewrite sizeof_int64 in *.
    rewrite Znth0_cons, Znth_cons by lia.
    rewrite Znth0_cons.
    replace (( &( "cost" ) ) + bit * 2 * 8 + 0 * 8) with
      (( &( "cost" ) ) + bit * (8 * 2) + 0 * 8) by ring.
    replace (( &( "cost" ) ) + bit * 2 * 8 + (0 + 1) * 8) with
      (( &( "cost" ) ) + bit * (8 * 2) + 1 * 8) by ring.
    replace (( &( "cost" ) ) + (bit + 1) * (2 * 8)) with
      (( &( "cost" ) ) + (bit + 1) * (8 * 2)) by ring.
    replace (bit + 1 - (bit + 1)) with 0 by lia.
    replace (30 - (bit + 1)) with (30 - bit - 1) by lia.
    LLM_pre_process ltac:(lia || int_auto).
  - split_pures.
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; exact PreH16).
    all: try (dump_pre_spatial;
      apply solve_count_prefix_empty__solve_counting;
      [exact PreH11 |];
      intros b Hb;
      pose proof (PreH15 b Hb) as [[Hrow_len _] _];
      rewrite (Znth_default_irrelevant__solve_counting
                 (list Z) cost_before b inhabitant nil) in Hrow_len
        by lia;
      exact Hrow_len).
    all: try (dump_pre_spatial;
      replace (capacity + (l - l) * (l - l)) with capacity
        by ring;
      exact PreH14).
Qed.

Lemma proof_of_solve_entail_wit_2_1_split_goal_1 : solve_entail_wit_2_1_split_goal_1.
Proof. Abort.

Lemma proof_of_solve_entail_wit_2_1_split_goal_2 : solve_entail_wit_2_1_split_goal_2.
Proof. Abort.

Lemma proof_of_solve_entail_wit_2_1_split_goal_3 : solve_entail_wit_2_1_split_goal_3.
Proof. Abort.

Lemma proof_of_solve_entail_wit_2_1 : solve_entail_wit_2_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose (updated_costs :=
    replace_Znth bit
      (replace_Znth 1 (CostAt current_costs bit 1 + zeros)
        (Znth bit current_costs nil)) current_costs).
  Exists updated_costs.
  pose proof PreH19 as Hsolve_shape.
  unfold SolveCountPrefix in Hsolve_shape.
  destruct Hsolve_shape as [_ [_ [_ [Hcurrent_len [Hrows _]]]]].
  pose proof (Hrows bit ltac:(lia)) as [_ Hrow_len].
  assert (Hnew_one : BitAt (Znth i before 0) bit = 1).
  { apply bit_at_one_of_nonzero__solve_counting. exact PreH21. }
  split_pure_spatial.
  - unfold updated_costs.
    rewrite (sublist_replace_Znth_prefix__solve_counting
      nil (replace_Znth 1 (CostAt current_costs bit 1 + zeros)
        (Znth bit current_costs nil)) current_costs bit) by lia.
    rewrite (sublist_replace_Znth_suffix__solve_counting
      nil (replace_Znth 1 (CostAt current_costs bit 1 + zeros)
        (Znth bit current_costs nil)) current_costs bit 30) by lia.
    rewrite !Znth_replace_Znth_Same by lia.
    rewrite Znth_replace_Znth_Diff by lia.
    unfold CostAt.
    rewrite (Znth_default_irrelevant__solve_counting
      (list Z) current_costs bit inhabitant nil) by lia.
    cancel (IntArray.full a_p n_total before).
    cancel (IntArray.mixed_full tmp_p n_total scratch).
    cancel (Int64Array2.full ( &( "cost" ) ) bit 2
      (sublist 0 bit current_costs)).
    cancel ((( &( "a" ) )) # Ptr |-> a_p).
    cancel ((( &( "tmp" ) )) # Ptr |-> tmp_p).
    LLM_pre_process ltac:(lia || int_auto).
  - split_pures.
    all: unfold updated_costs.
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; exact PreH13).
    all: try (dump_pre_spatial;
      eapply solve_count_prefix_step_one__solve_counting;
      [lia | lia | lia | exact PreH19 | exact Hnew_one]).
    all: try (dump_pre_spatial;
      eapply cost_bound_update_cell__solve_counting;
      [lia | lia | exact Hrow_len | lia | | exact PreH20];
      nia).
Qed.

Lemma proof_of_solve_entail_wit_2_2_split_goal_1 : solve_entail_wit_2_2_split_goal_1.
Proof. Abort.

Lemma proof_of_solve_entail_wit_2_2_split_goal_2 : solve_entail_wit_2_2_split_goal_2.
Proof. Abort.

Lemma proof_of_solve_entail_wit_2_2_split_goal_3 : solve_entail_wit_2_2_split_goal_3.
Proof. Abort.

Lemma proof_of_solve_entail_wit_2_2 : solve_entail_wit_2_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose (updated_costs :=
    replace_Znth bit
      (replace_Znth 0 (CostAt current_costs bit 0 + ones)
        (Znth bit current_costs nil)) current_costs).
  Exists updated_costs.
  pose proof PreH19 as Hsolve_shape.
  unfold SolveCountPrefix in Hsolve_shape.
  destruct Hsolve_shape as [_ [_ [_ [Hcurrent_len [Hrows _]]]]].
  pose proof (Hrows bit ltac:(lia)) as [_ Hrow_len].
  assert (Hnew_zero : BitAt (Znth i before 0) bit = 0) by exact PreH21.
  split_pure_spatial.
  - unfold updated_costs.
    rewrite (sublist_replace_Znth_prefix__solve_counting
      nil (replace_Znth 0 (CostAt current_costs bit 0 + ones)
        (Znth bit current_costs nil)) current_costs bit) by lia.
    rewrite (sublist_replace_Znth_suffix__solve_counting
      nil (replace_Znth 0 (CostAt current_costs bit 0 + ones)
        (Znth bit current_costs nil)) current_costs bit 30) by lia.
    rewrite !Znth_replace_Znth_Same by lia.
    rewrite Znth_replace_Znth_Diff by lia.
    unfold CostAt.
    rewrite (Znth_default_irrelevant__solve_counting
      (list Z) current_costs bit inhabitant nil) by lia.
    cancel (IntArray.full a_p n_total before).
    cancel (IntArray.mixed_full tmp_p n_total scratch).
    cancel (Int64Array2.full ( &( "cost" ) ) bit 2
      (sublist 0 bit current_costs)).
    cancel ((( &( "a" ) )) # Ptr |-> a_p).
    cancel ((( &( "tmp" ) )) # Ptr |-> tmp_p).
    LLM_pre_process ltac:(lia || int_auto).
  - split_pures.
    all: unfold updated_costs.
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; exact PreH13).
    all: try (dump_pre_spatial;
      eapply solve_count_prefix_step_zero__solve_counting;
      [lia | lia | lia | exact PreH19 | exact Hnew_zero]).
    all: try (dump_pre_spatial;
      eapply cost_bound_update_cell__solve_counting;
      [lia | lia | exact Hrow_len | lia | | exact PreH20];
      nia).
Qed.

Lemma proof_of_solve_entail_wit_3 : solve_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = r) by lia. subst i.
  Exists current_costs scratch.
  pose proof PreH19 as Hsolve_shape.
  unfold SolveCountPrefix in Hsolve_shape.
  destruct Hsolve_shape as [_ [_ [_ [Hcurrent_len [Hrows _]]]]].
  pose proof (Hrows bit ltac:(lia)) as [_ Hrow_len].
  split_pure_spatial.
  - cancel (IntArray.full a_p n_total before).
    cancel (IntArray.mixed_full tmp_p n_total scratch).
    cancel ((( &( "a" ) )) # Ptr |-> a_p).
    cancel ((( &( "tmp" ) )) # Ptr |-> tmp_p).
    rewrite (Znth_default_irrelevant__solve_counting
      (list Z) current_costs bit inhabitant nil) by lia.
    remember (Znth bit current_costs nil) as row eqn:Hrow.
    rewrite Zlength_correct in Hrow_len.
    change (Z.of_nat (length row) = Z.of_nat 2%nat) in Hrow_len.
    apply Nat2Z.inj in Hrow_len.
    destruct row as [|v0 row]; simpl in Hrow_len; [discriminate |].
    destruct row as [|v1 row]; simpl in Hrow_len; [discriminate |].
    destruct row as [|v2 row]; [| simpl in Hrow_len; discriminate].
    rewrite Znth0_cons, Znth_cons by lia. rewrite Znth0_cons.
    replace (( &( "cost" ) ) + bit * (2 * sizeof (INT64))) with
      (Int64Array2.row_addr ( &( "cost" ) ) 2 bit) by
      (unfold Int64Array2.row_addr; rewrite sizeof_int64; nia).
    sep_apply_l_atomic
      (int64array2_row_cells_merge__solve_counting
        (Int64Array2.row_addr ( &( "cost" ) ) 2 bit)
        (v0 :: v1 :: nil) v0 v1 eq_refl).
    unfold Int64Array2.full, store_array.
    sep_apply_l_atomic
      (int64array2_rec_shift__solve_counting
        (( &( "cost" ) ) + (bit + 1) * (8 * 2))
        2 (-(bit + 1)) 0 (30 - bit - 1)
        (sublist (bit + 1) 30 current_costs)).
    replace (( &( "cost" ) ) + (bit + 1) * (8 * 2) +
      -(bit + 1) * (2 * sizeof (INT64))) with ( &( "cost" ) ) by
      (rewrite sizeof_int64; lia).
    replace (0 - -(bit + 1)) with (bit + 1) by lia.
    replace (30 - bit - 1 - -(bit + 1)) with 30 by lia.
    sep_apply_l_atomic
      (int64array2_pieces_merge__solve_counting
        ( &( "cost" ) ) bit (sublist 0 bit current_costs)
        (v0 :: v1 :: nil) (sublist (bit + 1) 30 current_costs)).
    assert (Hreconstruct :
      sublist 0 bit current_costs ++
        (v0 :: v1 :: nil) :: sublist (bit + 1) 30 current_costs =
      current_costs).
    {
      rewrite Hrow.
      change
        (sublist 0 bit current_costs ++
         (Znth bit current_costs nil :: nil) ++
         sublist (bit + 1) 30 current_costs = current_costs).
      rewrite <- (sublist_single nil bit current_costs) by lia.
      rewrite app_assoc.
      rewrite <- (sublist_split 0 (bit + 1) bit current_costs)
        by lia.
      rewrite <- (sublist_split 0 30 (bit + 1) current_costs) by lia.
      rewrite sublist_self by lia.
      reflexivity.
    }
    rewrite Hreconstruct.
    unfold Int64Array2.full, store_array.
    reflexivity.
  - split_pures.
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; exact PreH13).
    all: try (dump_pre_spatial; exact PreH19).
    all: try (dump_pre_spatial; exact PreH20).
    all: try (dump_pre_spatial;
      unfold StablePartitionPrefix, InitializedSlice;
      left; split; [reflexivity |];
      rewrite !Zsublist_nil by lia;
      reflexivity).
Qed.

Lemma proof_of_solve_entail_wit_4_1_split_goal_1 : solve_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StablePartitionPrefix in *.
  destruct PreH19 as [[_ Hinit] | [Hbad _]]; [|lia].
  left. split; [lia|]. unfold InitializedSlice in *.
  rewrite (sublist_replace_Znth_step__stable_partition scratch_current None
    (Some (Znth i before 0)) l p) by lia.
  rewrite Hinit.
  rewrite (sublist_split l (i + 1) i before) by lia.
  rewrite (@sublist_single Z 0 i before) by lia.
  rewrite filter_app. simpl. unfold BitIs, BitAt. rewrite PreH1. simpl.
  rewrite map_app. reflexivity.
Qed.

Lemma proof_of_solve_entail_wit_4_1_split_goal_2 : solve_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. exact PreH15.
Qed.

Lemma proof_of_solve_entail_wit_4_1 : solve_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_4_1_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_4_2_split_goal_1 : solve_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StablePartitionPrefix in *.
  destruct PreH19 as [[_ Hinit] | [Hbad _]]; [|lia].
  left. split; [lia|]. unfold InitializedSlice in *.
  rewrite (sublist_split l (i + 1) i before) by lia.
  rewrite (@sublist_single Z 0 i before) by lia.
  rewrite filter_app. simpl. unfold BitIs, BitAt.
  destruct (Z.eqb_spec (Z.land (Z.shiftr (Znth i before 0) bit) 1) 0);
    [contradiction|]. simpl. fold (BitIs bit 0).
  rewrite app_nil_r. exact Hinit.
Qed.

Lemma proof_of_solve_entail_wit_4_2 : solve_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_4_2_split_goal_1.
Qed.

Lemma proof_of_solve_entail_wit_5_split_goal_1 : solve_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StablePartitionPrefix in *.
  destruct PreH18 as [[_ Hinit] | [Hbad _]]; [|lia].
  right. split; [lia|]. unfold InitializedSlice in *.
  replace (sublist l l before) with (@nil Z).
  - simpl. rewrite app_nil_r. replace i with r in Hinit by lia. exact Hinit.
  - symmetry. unfold sublist. apply sublist_nil. lia.
Qed.

Lemma proof_of_solve_entail_wit_5_split_goal_2 : solve_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StablePartitionPrefix in PreH18.
  destruct PreH18 as [[_ Hinit] | [Hbad _]]; [|lia].
  unfold InitializedSlice in Hinit.
  assert (Hlen := f_equal (@Zlength (option Z)) Hinit).
  rewrite Zlength_sublist in Hlen by lia.
  rewrite Zlength_correct, length_map, <- Zlength_correct in Hlen.
  unfold SolveCountPrefix in PreH16. destruct PreH16 as [Hzero _].
  rewrite (set_card_bit_slice_filter__stable_partition
    before l r bit 0) in Hzero by lia.
  replace i with r in Hlen by lia. lia.
Qed.

Lemma proof_of_solve_entail_wit_5 : solve_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_6_split_goal_1 : solve_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StablePartitionPrefix in PreH36.
  destruct PreH36 as [[Hbad _] | [_ Hinit]]; [lia|].
  unfold InitializedSlice in Hinit.
  assert (Hwrite := f_equal (@Zlength (option Z)) Hinit).
  rewrite Zlength_sublist in Hwrite by lia.
  rewrite Zlength_correct, length_map, <- Zlength_correct, Zlength_app in Hwrite.
  unfold SolveCountPrefix in PreH34. destruct PreH34 as [Hzero [Hone _]].
  rewrite (set_card_bit_slice_filter__stable_partition
    before l r bit 0) in Hzero by lia.
  rewrite (set_card_bit_slice_filter__stable_partition
    before l r bit 1) in Hone by lia.
  assert (Hbit : BitAt (Znth i before 0) bit = 1).
  { destruct (bit_at_binary__stable_partition (Znth i before 0) bit);
      [contradiction|assumption]. }
  assert (Hstep :
    Zlength (filter (BitIs bit 1) (sublist l (i + 1) before)) =
    Zlength (filter (BitIs bit 1) (sublist l i before)) + 1).
  { rewrite (sublist_split l (i + 1) i before) by lia.
    rewrite (@sublist_single Z 0 i before) by lia.
    rewrite filter_app, Zlength_app. simpl.
    assert (HB : BitIs bit 1 (Znth i before 0) = true).
    { unfold BitIs. apply Z.eqb_eq. exact Hbit. }
    rewrite HB. simpl. rewrite Zlength_cons, Zlength_nil. lia. }
  assert (Hmono :
    Zlength (filter (BitIs bit 1) (sublist l (i + 1) before)) <=
    Zlength (filter (BitIs bit 1) (sublist l r before))).
  { rewrite (sublist_split l r (i + 1) before) by lia.
    rewrite filter_app, Zlength_app.
    pose proof (Zlength_nonneg (filter (BitIs bit 1)
      (sublist (i + 1) r before))). lia. }
  pose proof (filter_bit_lengths__stable_partition
    (sublist l r before) bit) as Hparts.
  rewrite Zlength_sublist in Hparts by lia. lia.
Qed.

Lemma proof_of_solve_entail_wit_6 : solve_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_6_split_goal_1.
Qed.

Lemma proof_of_solve_entail_wit_7_1_split_goal_1 : solve_entail_wit_7_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StablePartitionPrefix in *.
  destruct PreH33 as [[Hbad _] | [_ Hinit]]; [lia|].
  right. split; [lia|]. unfold InitializedSlice in *.
  rewrite (sublist_replace_Znth_step__stable_partition scratch_current None
    (Some (Znth i before 0)) l p) by lia.
  rewrite Hinit.
  rewrite (sublist_split l (i + 1) i before) by lia.
  rewrite (@sublist_single Z 0 i before) by lia.
  rewrite filter_app. simpl.
  assert (Hbit : BitAt (Znth i before 0) bit = 1).
  { destruct (bit_at_binary__stable_partition (Znth i before 0) bit);
      [unfold BitAt in H; contradiction|assumption]. }
  assert (HB : BitIs bit 1 (Znth i before 0) = true).
  { unfold BitIs. apply Z.eqb_eq. exact Hbit. }
  rewrite HB. simpl. rewrite !map_app. simpl. rewrite app_assoc. reflexivity.
Qed.

Lemma proof_of_solve_entail_wit_7_1_split_goal_2 : solve_entail_wit_7_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. exact PreH29.
Qed.

Lemma proof_of_solve_entail_wit_7_1 : solve_entail_wit_7_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_7_1_split_goal_1.
  - Goal_apply proof_of_solve_entail_wit_7_1_split_goal_2.
Qed.

Lemma proof_of_solve_entail_wit_7_2_split_goal_1 : solve_entail_wit_7_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold StablePartitionPrefix in *.
  destruct PreH20 as [[Hbad _] | [_ Hinit]]; [lia|].
  right. split; [lia|]. unfold InitializedSlice in *.
  rewrite (sublist_split l (i + 1) i before) by lia.
  rewrite (@sublist_single Z 0 i before) by lia.
  rewrite filter_app. simpl. unfold BitIs, BitAt. rewrite PreH21. simpl.
  fold (BitIs bit 0). fold (BitIs bit 1).
  rewrite app_nil_r. exact Hinit.
Qed.

Lemma proof_of_solve_entail_wit_7_2 : solve_entail_wit_7_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_entail_wit_7_2_split_goal_1.
Qed.

Lemma proof_of_solve_entail_wit_8 : solve_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = r) by lia. subst i.
  assert (Hp : p = r).
  { eapply stable_partition_complete_write_end__solve_base_exits; eauto;
      rewrite ?PreH15, ?PreH16; lia. }
  subst p.
  set (partitioned :=
    filter (BitIs bit 0) (sublist l r before) ++
    filter (BitIs bit 1) (sublist l r before)).
  pose proof
    (partition_copy_back_init__solve_base_exits before scratch_current
      l r bit r inhabitant
      ltac:(lia) ltac:(rewrite PreH15; lia)
      ltac:(rewrite PreH15, PreH16; reflexivity)
      eq_refl PreH20) as [Hpartlen [Hscratch Hcopy]].
  fold partitioned in Hpartlen, Hscratch, Hcopy.
  assert (Hpart_bounds : forall k,
    0 <= k < Zlength partitioned ->
    0 <= Znth k partitioned 0 <= 1000000000).
  { subst partitioned.
    apply (partition_values_bound__solve_base_exits
      before l r bit
      (filter (BitIs bit 0) (sublist l r before) ++
       filter (BitIs bit 1) (sublist l r before))).
    - lia.
    - rewrite PreH15. lia.
    - reflexivity.
    - intros k Hk. apply PreH17. rewrite <- PreH15. exact Hk. }
  pose proof PreH18 as Hcount.
  unfold SolveCountPrefix in Hcount.
  destruct Hcount as
    [Hzeros [Hones [Hcost_before_len [Hcounted_len [Hcount_rows Hdelta]]]]].
  assert (Hcount_nonnegative : forall b, 0 <= b < 30 ->
    (Zlength (Znth b counted_costs inhabitant) = 2 /\
     0 <= Znth 0 (Znth b counted_costs inhabitant) 0) /\
    0 <= Znth 1 (Znth b counted_costs inhabitant) 0).
  { eapply cost_bound_row_shape_nonnegative__solve_base_exits
      with (limit := capacity + (r - l) * (r - l));
      eauto.
    intros b Hb. specialize (Hcount_rows b Hb). tauto. }
  Exists counted_costs scratch_current before partitioned.
  split_pure_spatial.
  - rewrite PreH15. repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try solve [apply Hcount_nonnegative; lia];
      try solve [apply PreH17; lia];
      try solve [
        intros k Hk; apply PreH17; rewrite <- PreH15; exact Hk];
      try solve [apply Hpart_bounds; lia];
      try solve [apply Hscratch; lia];
      try solve [
        intros Hlt; repeat split;
        [apply Hscratch; lia | apply Hpart_bounds; lia |
         apply Hpart_bounds; lia]].
Qed.

Lemma proof_of_solve_entail_wit_9 : solve_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists counted_costs scratch_current current partitioned.
  split_pure_spatial.
  - sep_apply_l_atomic
      (IntArray.mixed_full_split_to_mixed_missing_i
        tmp_p i (Zlength current) scratch_current
        inhabitant ltac:(lia)).
    rewrite (PreH28 i ltac:(lia)).
    unfold IntArray.mixedstoreA. simpl.
    repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try solve [apply PreH28; lia];
      try solve [specialize (PreH29 ltac:(lia)); tauto].
Qed.

Lemma proof_of_solve_entail_wit_10 : solve_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists counted_costs scratch_current current partitioned.
  split_pure_spatial.
  - fold (IntArray.mixedstoreA tmp_p i
      (Some (Znth (i - l) partitioned 0))).
    sep_apply_l_atomic
      (IntArray.mixed_missing_i_merge_to_mixed_full
        tmp_p i (Zlength current)
        (Some (Znth (i - l) partitioned 0)) scratch_current
        ltac:(lia)).
    rewrite <- PreH28, replace_Znth_Znth by lia.
    repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try solve [apply PreH27; lia].
Qed.

Lemma proof_of_solve_entail_wit_11 : solve_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists counted_costs scratch_current (replace_Znth i value current) partitioned.
  split_pure_spatial.
  - rewrite Zlength_replace_Znth. repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try solve [rewrite Zlength_replace_Znth; lia];
      try solve [apply PreH27; lia];
      try solve [
        eapply replace_Znth_value_bounds__solve_base_exits
          with (n := n_total); eauto; lia];
      try solve [
        intros k Hk;
        destruct (Z.eq_dec k i) as [-> | Hne];
        [rewrite Znth_replace_Znth_Same by (rewrite PreH17; lia); lia |
         rewrite Znth_replace_Znth_Diff by (rewrite PreH17; lia);
         apply PreH24; lia]];
      try solve [
        intros k Hk; rewrite Zlength_replace_Znth in Hk;
        destruct (Z.eq_dec k i) as [-> | Hne];
        [rewrite Znth_replace_Znth_Same by lia; lia |
         rewrite Znth_replace_Znth_Diff by lia; apply PreH25; lia]];
      try solve [
        intros Hnext; repeat split;
        [apply PreH27; lia | apply PreH26; lia | apply PreH26; lia]];
      try solve [
        eapply partition_copy_back_extend__solve_base_exits; eauto; lia].
Qed.

Lemma proof_of_solve_entail_wit_12 : solve_entail_wit_12.
Proof.
  LLM_pre_process ltac:(idtac).
  prop_apply_p (IntArray.mixed_full_Zlength tmp_p (Zlength current) scratch_after).
  Intros_p Hscratch.
  pose proof PreH1 as Heffect.
  unfold SolveEffect in Heffect.
  destruct Heffect as [Hlen [_ [_ [_ [_ [Hcostlen [Hrows _]]]]]]].
  assert (Hcostrows : forall b, 0 <= b < 30 -> Zlength (Znth b cost_after nil) = 2).
  { intros b Hb. specialize (Hrows b Hb). tauto. }
  pose proof (cost_bound_row_shape_nonnegative__solve_base_exits
    cost_after _ (inhabitant : list Z) Hcostlen Hcostrows PreH2) as Hshape.
  replace (bit - 1 + 1) with bit in PreH2 by lia.
  replace i with r in PreH36 by lia.
  Exists current partitioned scratch_current counted_costs after scratch_after cost_after.
  rewrite Hlen.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    intros k Hk. apply PreH3. lia.
Qed.

Lemma proof_of_solve_return_wit_1_split_goal_1 : solve_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (bit = -1) by lia.
  subst bit.
  replace (capacity + (-1 + 1) * (r - l) * (r - l)) with capacity by ring.
  assumption.
Qed.

Lemma proof_of_solve_return_wit_1_split_goal_2 : solve_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply solve_effect_negative__solve_base_exits with (d := inhabitant); try lia.
  intros b Hb. specialize (PreH14 b Hb). tauto.
Qed.

Lemma proof_of_solve_return_wit_1 : solve_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_return_wit_1_split_goal_1.
  - Goal_apply proof_of_solve_return_wit_1_split_goal_2.
Qed.

Lemma proof_of_solve_return_wit_2_split_goal_1 : solve_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  eapply cost_bound_monotone__solve_base_exits; [exact PreH14 |].
  assert (0 <= (bit + 1) * (r - l) * (r - l))
    by (repeat apply Z.mul_nonneg_nonneg; lia).
  lia.
Qed.

Lemma proof_of_solve_return_wit_2_split_goal_2 : solve_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply solve_effect_short__solve_base_exits with (d := inhabitant); try lia.
  intros b Hb. specialize (PreH15 b Hb). tauto.
Qed.

Lemma proof_of_solve_return_wit_2 : solve_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_return_wit_2_split_goal_1.
  - Goal_apply proof_of_solve_return_wit_2_split_goal_2.
Qed.

Lemma proof_of_solve_return_wit_3 : solve_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists after scratch_after cost_after.
  rewrite <- PreH20.
  split_pure_spatial.
  - repeat cancel.
  - split_pures.
    + dump_pre_spatial.
      pose proof PreH28 as Hcopy.
      unfold PartitionCopyBack in Hcopy.
      destruct Hcopy as [Hcopylen _].
      apply (solve_effect_compose_partition__solve_recursive
        before partition_before partitioned partition_scratch
        first_after after cost_before counted_costs first_cost cost_after
        l mid r bit zeros ones p (inhabitant : option Z));
        try eassumption; lia.
    + dump_pre_spatial.
      eapply cost_bound_monotone__solve_counting.
      * exact PreH2.
      * replace (bit - 1 + 1) with bit by lia.
        apply square_partition_budget__solve_recursive; lia.
    + dump_pre_spatial.
      exact PreH3.
Qed.

Lemma proof_of_solve_partial_solve_wit_9_pure_split_goal_1 : solve_partial_solve_wit_9_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || auto).
  all: try (dump_pre_spatial; intros; auto; nia).
Qed.

Lemma proof_of_solve_partial_solve_wit_9_pure_split_goal_2 : solve_partial_solve_wit_9_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  dump_pre_spatial.
  rewrite <- PreH23.
  replace (bit - 1 + 1) with bit by lia.
  pose proof (square_partition_budget__solve_recursive capacity bit l mid r ltac:(lia) ltac:(lia) ltac:(lia)) as Hbudget.
  assert (Hright : 0 <= bit * (r - mid) * (r - mid))
    by (repeat apply Z.mul_nonneg_nonneg; lia).
  lia.
Qed.

Lemma proof_of_solve_partial_solve_wit_9_pure : solve_partial_solve_wit_9_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_partial_solve_wit_9_pure_split_goal_1.
  - Goal_apply proof_of_solve_partial_solve_wit_9_pure_split_goal_2.
Qed.

Lemma proof_of_solve_partial_solve_wit_10_pure_split_goal_1 : solve_partial_solve_wit_10_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || auto).
  all: try (dump_pre_spatial; intros; auto; nia).
Qed.

Lemma proof_of_solve_partial_solve_wit_10_pure_split_goal_2 : solve_partial_solve_wit_10_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || auto).
  dump_pre_spatial.
  rewrite <- PreH20.
  replace (bit - 1 + 1) with bit by lia.
  pose proof (square_partition_budget__solve_recursive capacity bit l mid r ltac:(lia) ltac:(lia) ltac:(lia)) as Hbudget.
  assert (Hright : 0 <= bit * (r - mid) * (r - mid))
    by (repeat apply Z.mul_nonneg_nonneg; lia).
  lia.
Qed.

Lemma proof_of_solve_partial_solve_wit_10_pure : solve_partial_solve_wit_10_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solve_partial_solve_wit_10_pure_split_goal_1.
  - Goal_apply proof_of_solve_partial_solve_wit_10_pure_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_20_split_goal_1 : solver_safety_wit_20_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HP : XorChoicePrefix _ _ _ _ _ |- _ =>
    pose proof (proj1 HP) as HT end.
  destruct HT as [Hlen [Hrows Hcontrib]].
  rewrite (Znth_default_irrelevant__solve_counting (list Z) costs b inhabitant nil ltac:(lia)).
  pose proof (bit_contribution_pair_bound__solver_choice_loop input_values 29 b 1 _
    (Hcontrib b 1 ltac:(lia) ltac:(lia))) as HB.
  unfold CostAt in HB.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_solver_safety_wit_20_split_goal_2 : solver_safety_wit_20_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HP : XorChoicePrefix _ _ _ _ _ |- _ =>
    pose proof (proj1 HP) as HT end.
  destruct HT as [Hlen [Hrows Hcontrib]].
  rewrite (Znth_default_irrelevant__solve_counting (list Z) costs b inhabitant nil ltac:(lia)).
  pose proof (bit_contribution_pair_bound__solver_choice_loop input_values 29 b 1 _
    (Hcontrib b 1 ltac:(lia) ltac:(lia))) as HB.
  unfold CostAt in HB.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_20_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_20_split_goal_2.
Qed.

Lemma proof_of_solver_safety_wit_22_split_goal_1 : solver_safety_wit_22_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.mul_1_l.
  pose proof (Z.pow_pos_nonneg 2 b ltac:(lia) ltac:(lia)) as Hpositive.
  pose proof (Z.pow_le_mono_r 2 b 29 ltac:(lia) ltac:(lia)) as Hupper.
  change (2 ^ b <= 536870912) in Hupper.
  change (-2147483648 <= 2 ^ b) || change (2 ^ b <= 2147483647).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_22_split_goal_2 : solver_safety_wit_22_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  rewrite Z.shiftl_mul_pow2 by lia.
  rewrite Z.mul_1_l.
  pose proof (Z.pow_pos_nonneg 2 b ltac:(lia) ltac:(lia)) as Hpositive.
  pose proof (Z.pow_le_mono_r 2 b 29 ltac:(lia) ltac:(lia)) as Hupper.
  change (2 ^ b <= 536870912) in Hupper.
  change (-2147483648 <= 2 ^ b) || change (2 ^ b <= 2147483647).
  lia.
Qed.

Lemma proof_of_solver_safety_wit_22_split_goal_3 : solver_safety_wit_22_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_22_split_goal_4 : solver_safety_wit_22_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_22_split_goal_5 : solver_safety_wit_22_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_22_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_22_split_goal_2.
  - Goal_apply proof_of_solver_safety_wit_22_split_goal_3.
  - Goal_apply proof_of_solver_safety_wit_22_split_goal_4.
  - Goal_apply proof_of_solver_safety_wit_22_split_goal_5.
Qed.

Lemma proof_of_solver_safety_wit_24_split_goal_1 : solver_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HP : XorChoicePrefix _ _ _ _ _ |- _ =>
    pose proof (proj1 HP) as HT end.
  destruct HT as [Hlen [Hrows Hcontrib]].
  rewrite (Znth_default_irrelevant__solve_counting (list Z) costs b inhabitant nil ltac:(lia)).
  pose proof (bit_contribution_pair_bound__solver_choice_loop input_values 29 b 0 _
    (Hcontrib b 0 ltac:(lia) ltac:(lia))) as HB.
  unfold CostAt in HB.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_solver_safety_wit_24_split_goal_2 : solver_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HP : XorChoicePrefix _ _ _ _ _ |- _ =>
    pose proof (proj1 HP) as HT end.
  destruct HT as [Hlen [Hrows Hcontrib]].
  rewrite (Znth_default_irrelevant__solve_counting (list Z) costs b inhabitant nil ltac:(lia)).
  pose proof (bit_contribution_pair_bound__solver_choice_loop input_values 29 b 0 _
    (Hcontrib b 0 ltac:(lia) ltac:(lia))) as HB.
  unfold CostAt in HB.
  dump_pre_spatial. nia.
Qed.

Lemma proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply input_copy_prefix_extend__solver_copy_init; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  try (rewrite Zlength_replace_Znth; assumption).
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Heq : a_cells = map (@Some Z) input_values).
  { apply input_copy_prefix_complete__solver_copy_init; [lia |].
    replace (Zlength input_values) with i by lia. assumption. }
  rewrite Heq.
  sep_apply_l_atomic (IntArray.mixed_full_to_full a_p n input_values).
  Exists a_p tmp_p tmp_cells (repeat (repeat (@None Z) 2) 30) (@nil (list Z)).
  replace ( &( "cost" ) + 0 * (2 * sizeof(INT64))) with ( &( "cost" )) by lia.
  replace (30 - 0) with 30 by lia.
  unfold Int64Array2.full at 1.
  cbn [store_array store_array_rec].
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    unfold ZeroCostPrefix.
    split; [reflexivity |]. split.
    + intros row Hrow. rewrite Znth_repeat_lt by lia. reflexivity.
    + intros. lia.
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (undef_cost_table_unfold__solver_zero_cost
    ((&( "cost" )) + b * (sizeof(INT64) * 2)) (30 - b)).
  - dump_pre_spatial. lia.
  - Exists a_p tmp_p tmp_cells cost_cells zero_rows.
    replace ((&( "cost" )) + b * (sizeof(INT64) * 2) + sizeof(INT64) * 2)
      with ((&( "cost" )) + (b + 1) * (sizeof(INT64) * 2)) by nia.
    replace (30 - b - 1) with (30 - (b + 1)) by lia.
    split_pure_spatial.
    + cancel (IntArray.full input n input_values).
      cancel (IntArray.full a_p n input_values).
      cancel (IntArray.mixed_full tmp_p n tmp_cells).
      cancel (Int64Array2.full (&( "cost" )) b 2 zero_rows).
      cancel (((&( "cost" )) + b * (sizeof(INT64) * 2) + 0 * sizeof(INT64)) # Int64 |->_).
      cancel (((&( "cost" )) + b * (sizeof(INT64) * 2) + 1 * sizeof(INT64)) # Int64 |->_).
      cancel (Int64Array2.undef_full
        ((&( "cost" )) + (b + 1) * (sizeof(INT64) * 2))
        (30 - (b + 1)) 2).
      cancel (((&( "a" )) # Ptr |-> a_p)).
      cancel (((&( "tmp" )) # Ptr |-> tmp_p)).
      cancel (out_inv # Int64 |->_).
      cancel (out_x # Int |->_).
    + split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (int64_zero_row_full__solver_zero_cost
    ((&( "cost" )) + b * (2 * sizeof(INT64)))).
  sep_apply_l_atomic (full_cost_rows_snoc__solver_zero_cost
    (&( "cost" )) b zero_rows (0 :: 0 :: nil)).
  - dump_pre_spatial. exact PreH8.
  - Exists a_p tmp_p tmp_cells (replace_Znth b (Some 0 :: Some 0 :: nil) cost_cells) (zero_rows ++ (0 :: 0 :: nil) :: nil).
    replace (30 - b - 1) with (30 - (b + 1)) by lia.
    assert (Hzprefix : ZeroCostPrefix
      (replace_Znth b (Some 0 :: Some 0 :: nil) cost_cells) (b + 1)).
    { apply zero_cost_prefix_extend__solver_zero_cost; auto. }
    pose proof (zero_rows_extend__solver_zero_cost
      zero_rows inhabitant b PreH8 PreH9) as [Hzlen Hzrows].
    split_pure_spatial.
    + cancel (IntArray.full input n input_values).
      cancel (IntArray.full a_p n input_values).
      cancel (IntArray.mixed_full tmp_p n tmp_cells).
      cancel (Int64Array2.full (&( "cost" )) (b + 1) 2
        (zero_rows ++ (0 :: 0 :: nil) :: nil)).
      cancel (Int64Array2.undef_full
        ((&( "cost" )) + (b + 1) * (2 * sizeof(INT64)))
        (30 - (b + 1)) 2).
      cancel (((&( "a" )) # Ptr |-> a_p)).
      cancel (((&( "tmp" )) # Ptr |-> tmp_p)).
      cancel (out_inv # Int64 |->_).
      cancel (out_x # Int |->_).
    + split_pures; dump_pre_spatial; auto; try lia.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hb30 : b = 30) by lia.
  rewrite Hb30 in *.
  rewrite PreH2 in *.
  assert (Hcost : CostBound zero_rows 0).
  { apply (zero_cost_prefix_complete__solver_zero_cost
      zero_rows inhabitant).
    - lia.
    - intros bit Hbit. apply PreH10. lia. }
  unfold Int64Array2.undef_full, store_undef_array.
  replace (Z.to_nat (30 - 30)) with 0%nat by lia.
  cbn [store_undef_array_rec].
  Intros_p Hempty.
  Exists a_p tmp_p tmp_cells zero_rows.
  split_pure_spatial.
  - cancel (IntArray.full input (Zlength input_values) input_values).
    cancel (IntArray.full a_p (Zlength input_values) input_values).
    cancel (IntArray.mixed_full tmp_p (Zlength input_values) tmp_cells).
    cancel.
  - split_pures; dump_pre_spatial; auto; try lia; try nia; try int_auto.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_1 : solver_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_solver_entail_wit_7_split_goal_2 : solver_entail_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_solver_entail_wit_7_split_goal_3 : solver_entail_wit_7_split_goal_3.
Proof. Abort.

Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH1 as Heffect_shape.
  unfold SolveEffect in Heffect_shape.
  destruct Heffect_shape as [Hafterlen _].
  pose proof PreH10 as Hzero_bound.
  unfold CostBound in Hzero_bound.
  destruct Hzero_bound as [_ [_ Hzero]].
  assert (Htable : CostTable input_values cost_after).
  {
    eapply solve_effect_full_range_cost_table__solver_solve_transition.
    - exact PreH1.
    - exact PreH4.
    - intros bit choice Hbit Hchoice.
      specialize (Hzero bit choice Hbit Hchoice).
      lia.
  }
  pose proof (xor_choice_prefix_zero__solver_solve_transition
    input_values cost_after Htable) as Hprefix.
  prop_apply_p (IntArray.mixed_full_Zlength tmp_p
    (Zlength input_values) scratch_after).
  Intros_p Hscratchlen.
  Exists a_p tmp_p after scratch_after cost_after.
  rewrite PreH4.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof PreH15 as HP.
  destruct HP as [Htable _].
  destruct Htable as [Hlen [Hrowlens _]].
  Exists a_p tmp_p current tmp_cells costs.
  split_pure_spatial.
  - assert (Hroweq : Znth b costs inhabitant = Znth b costs nil).
    { apply Znth_indep. lia. }
    rewrite Hroweq.
    sep_apply_l_atomic
      (int64_cost_table_expose__solver_choice_loop
        &( "cost") costs b nil Hlen ltac:(lia)
        (Hrowlens b ltac:(lia))).
    cancel.
    change (sizeof ( INT64 )) with 8.
    replace (2 * 8) with 16 by ring.
    replace (1 * 8) with 8 by ring.
    replace (0 * 8) with 0 by ring.
    cancel.
  - split_pures; dump_pre_spatial; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HP : XorChoicePrefix _ _ _ _ _ |- _ =>
    pose proof HP as Hprefix; pose proof (proj1 HP) as HT end.
  destruct HT as [Hlen [Hrows Hcontrib]].
  assert (Hdefault : Znth b costs inhabitant = Znth b costs nil).
  { apply Znth_default_irrelevant__solve_counting. lia. }
  rewrite Hdefault in *.
  Exists a_p tmp_p current tmp_cells costs.
  pose proof (xor_choice_prefix_bounds__solver_choice_loop _ _ _ _ _ Hprefix ltac:(lia)) as [Hinv Hx].
  pose proof (bit_mask_singleton_bounds__solver_choice_loop x b ltac:(lia) Hx) as [Hshift [Hlor Hlorbound]].
  rewrite Hshift in Hlor, Hlorbound.
  assert (Hraw : Z.shiftl 1 b = 2 ^ b).
  { rewrite Z.shiftl_mul_pow2 by lia. apply Z.mul_1_l. }
  rewrite Hraw, Hlor.
  pose proof (xor_choice_prefix_step_one__solver_choice_loop _ _ _ _ _ Hprefix ltac:(lia) ltac:(unfold CostAt; lia)) as Hnext.
  pose proof (xor_choice_prefix_bounds__solver_choice_loop _ _ _ _ _ Hnext ltac:(lia)) as [Hnewinv Hnewx].
  unfold CostAt in Hnext, Hnewinv.
  assert (Hsq : Zlength input_values * Zlength input_values <= 90000000000) by nia.
  assert (Hpow : 2 ^ (b + 1) <= 1073741824).
  { change (2 ^ (b + 1) <= 2 ^ 30). apply Z.pow_le_mono_r; lia. }
  split_pure_spatial.
  - change (sizeof (INT64)) with 8.
    replace (2 * 8) with 16 by reflexivity.
    replace (0 * 8) with 0 by reflexivity.
    replace (1 * 8) with 8 by reflexivity.
    sep_apply_l_atomic (int64_cost_table_merge__solver_choice_loop
      (&("cost")) costs b nil Hlen ltac:(lia) (Hrows b ltac:(lia))).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.

Qed.

Lemma proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with HP : XorChoicePrefix _ _ _ _ _ |- _ =>
    pose proof HP as Hprefix; pose proof (proj1 HP) as HT end.
  destruct HT as [Hlen [Hrows Hcontrib]].
  assert (Hdefault : Znth b costs inhabitant = Znth b costs nil).
  { apply Znth_default_irrelevant__solve_counting. lia. }
  rewrite Hdefault in *.
  Exists a_p tmp_p current tmp_cells costs.
  pose proof (xor_choice_prefix_step_zero__solver_choice_loop _ _ _ _ _ Hprefix ltac:(lia) ltac:(unfold CostAt; lia)) as Hnext.
  pose proof (xor_choice_prefix_bounds__solver_choice_loop _ _ _ _ _ Hnext ltac:(lia)) as [Hnewinv Hnewx].
  unfold CostAt in Hnext, Hnewinv.
  assert (Hsq : Zlength input_values * Zlength input_values <= 90000000000) by nia.
  assert (Hpow : 2 ^ (b + 1) <= 1073741824).
  { change (2 ^ (b + 1) <= 2 ^ 30). apply Z.pow_le_mono_r; lia. }
  split_pure_spatial.
  - change (sizeof (INT64)) with 8.
    replace (2 * 8) with 16 by reflexivity.
    replace (0 * 8) with 0 by reflexivity.
    replace (1 * 8) with 8 by reflexivity.
    sep_apply_l_atomic (int64_cost_table_merge__solver_choice_loop
      (&("cost")) costs b nil Hlen ltac:(lia) (Hrows b ltac:(lia))).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.

Qed.

Lemma proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hb : b = 30) by lia.
  subst b.
  Exists a_p tmp_p costs.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.full_to_undef_full a_p n current).
    sep_apply_l_atomic (IntArray.mixed_full_to_undef_full tmp_p n tmp_cells).
    cancel.
  - split_pures; dump_pre_spatial.
    + lia.
    + apply (xor_choice_prefix_complete_spec__solver_final input_values costs inv x).
      * intros i Hi. apply PreH13. lia.
      * exact PreH15.
Qed.

Lemma proof_of_solver_partial_solve_wit_5_pure_split_goal_1 : solver_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros b Hb.
  destruct (PreH8 b Hb) as [[Hlen Hzero] Hone].
  repeat split; lia.
Qed.



Lemma proof_of_solver_partial_solve_wit_5_pure : solver_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_5_pure_split_goal_1.
Qed.

