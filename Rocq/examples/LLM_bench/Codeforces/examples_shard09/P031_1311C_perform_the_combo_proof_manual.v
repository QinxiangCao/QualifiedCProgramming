From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P031_1311C_perform_the_combo_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P031_1311C_perform_the_combo_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P031_1311C_perform_the_combo_lib.
Local Open Scope sac.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P031_1311C_perform_the_combo_c_program.
#[local] Existing Instance P031_1311C_perform_the_combo_c_program.ProgramCEnv | 0.
Module Int64UndefBytes := ArrayUndefByteBridge(StoreInt64AsElement).

Lemma proof_of_memset_entail_wit_1_split_goal_1 : memset_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(unfold repeat_Z; reflexivity).
Qed.

Lemma proof_of_memset_entail_wit_1 : memset_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memset_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_memset_entail_wit_2_split_goal_1 : memset_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  symmetry.
  apply repeat_Z_tail.
  lia.
Qed.

Lemma proof_of_memset_entail_wit_2 : memset_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memset_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_memset_return_wit_1_split_goal_spatial : memset_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia.
  subst i.
  cancel (UCharArray.full dst n (repeat_Z 0 n)).
Qed.

Lemma proof_of_memset_return_wit_1 : memset_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_memset_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_solver_safety_wit_10_split_goal_1 : solver_safety_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  specialize (PreH7 i ltac:(lia)) as Htry.
  specialize (PreH13 (Znth i tries 0) ltac:(lia)) as Hbounds.
  unfold DifferencePrefix in PreH12.
  destruct PreH12 as [Hlen [Hzero Hpoint]].
  rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_10_split_goal_2 : solver_safety_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  specialize (PreH7 i ltac:(lia)) as Htry.
  specialize (PreH13 (Znth i tries 0) ltac:(lia)) as Hbounds.
  unfold DifferencePrefix in PreH12.
  destruct PreH12 as [Hlen [Hzero Hpoint]].
  rewrite Znth_replace_Znth_Diff by lia.
  lia.
Qed.

Lemma proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_safety_wit_10_split_goal_1.
  - Goal_apply proof_of_solver_safety_wit_10_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_1 : solver_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic
    (Int64Array.undef_full_split_to_undef_missing_i (&( "diff" )) 0 (n + 1)).
  - dump_pre_spatial. lia.
  - prop_apply (valid_undef_store_int64 (&( "diff" ) + 0 * sizeof(INT64))).
    Intros_p Hvalid.
    dump_pre_spatial.
    unfold valid_object in Hvalid.
    tauto.
Qed.

Lemma proof_of_solver_entail_wit_1_split_goal_spatial : solver_entail_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (&( "diff" ) + 0 * sizeof(INT64)) with (&( "diff" )) by lia.
  replace (sizeof(INT64) * (n + 1)) with ((n + 1) * sizeof(INT64)) by ring.
  apply Int64UndefBytes.undef_full_to_uchar_full.
  - exact union_undef_int64_to_uchar_full.
  - lia.
Qed.











Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_spatial : solver_entail_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hone : forall p,
    aligned_4 p ->
    UCharArray.full p 8 (repeat_Z 0 8) |--
    Int64Array.full p 1 (repeat_Z 0 1)).
  {
    intros p Halign.
    change (UCharArray.full p 8 (repeat 0 8) |--
      Int64Array.full p 1 (0 :: nil)).
    rewrite Int64Array.full_unfold, Int64Array.seg_empty.
    split_pure_spatial.
    - apply (uchar_full_to_store_integer 8 4 p (Vector.const 0 8) 0).
      + lia.
      + exact Halign.
      + reflexivity.
      + unfold valid_signed_value. cbn. lia.
    - dump_pre_spatial. reflexivity.
  }
  assert (Hall : forall p k, 0 <= k -> aligned_4 p ->
    UCharArray.full p (8 * k) (repeat_Z 0 (8 * k)) |--
    Int64Array.full p k (repeat_Z 0 k)).
  {
    intros p k Hk.
    remember (Z.to_nat k) as q eqn:Hq.
    replace k with (Z.of_nat q) by lia.
    clear Hk Hq k.
    revert p.
    induction q as [|q IHq]; intros p Halign.
    - unfold repeat_Z; simpl.
      rewrite UCharArray.full_empty, Int64Array.full_empty.
      LLM_pre_process ltac:(lia || int_auto).
    - replace (Z.of_nat (S q)) with (Z.of_nat q + 1) by lia.
      sep_apply_l_atomic
        (UCharArray.full_split_to_full p (8 * Z.of_nat q)
          (8 * (Z.of_nat q + 1))
          (repeat_Z 0 (8 * (Z.of_nat q + 1)))).
      + dump_pre_spatial. lia.
      + assert (Hrep : repeat_Z 0 (8 * (Z.of_nat q + 1)) =
            repeat_Z 0 (8 * Z.of_nat q) ++ repeat_Z 0 8).
        { unfold repeat_Z.
          replace (Z.to_nat (8 * (Z.of_nat q + 1))) with
            ((Z.to_nat (8 * Z.of_nat q) + Z.to_nat 8)%nat) by lia.
          rewrite repeat_app. reflexivity. }
        assert (Hprefix : sublist 0 (8 * Z.of_nat q)
            (repeat_Z 0 (8 * (Z.of_nat q + 1))) =
            repeat_Z 0 (8 * Z.of_nat q)).
        { rewrite Hrep.
          assert (Hlen : Zlength (repeat_Z 0 (8 * Z.of_nat q)) =
              8 * Z.of_nat q).
          { unfold repeat_Z. rewrite Zlength_correct, repeat_length. lia. }
          rewrite <- Hlen at 1.
          apply sublist_app_exact1. }
        assert (Hsuffix : sublist (8 * Z.of_nat q) (8 * (Z.of_nat q + 1))
            (repeat_Z 0 (8 * (Z.of_nat q + 1))) = repeat_Z 0 8).
        { rewrite Hrep.
          rewrite (sublist_split_app_r (8 * Z.of_nat q)
            (8 * (Z.of_nat q + 1)) (8 * Z.of_nat q)
            (repeat_Z 0 (8 * Z.of_nat q)) (repeat_Z 0 8)).
          - replace (8 * (Z.of_nat q + 1) - 8 * Z.of_nat q) with 8 by lia.
            replace (8 * Z.of_nat q - 8 * Z.of_nat q) with 0 by lia.
            apply sublist_self.
            unfold repeat_Z. rewrite Zlength_correct, repeat_length. reflexivity.
          - unfold repeat_Z. rewrite Zlength_correct, repeat_length. lia.
          - lia. }
        rewrite Hprefix, Hsuffix.
        replace (8 * (Z.of_nat q + 1) - 8 * Z.of_nat q) with 8 by lia.
        replace (p + 8 * Z.of_nat q * 1) with (p + 8 * Z.of_nat q) by lia.
        sep_apply (IHq p Halign).
        sep_apply (Hone (p + 8 * Z.of_nat q)
          ltac:(unfold aligned_4 in *;
            replace (p + 8 * Z.of_nat q) with
              (p + (2 * Z.of_nat q) * 4) by ring;
            rewrite Z.add_mod by lia;
            rewrite Z.mul_mod by lia;
            rewrite Halign;
            rewrite Z.mod_same by lia;
            rewrite Z.mul_0_r;
            repeat rewrite Z.mod_0_l by lia;
            reflexivity)).
        rewrite repeat_Z_tail by lia.
        replace (repeat_Z 0 1) with (0 :: nil) by reflexivity.
        sep_apply_r_atomic
          (Int64Array.full_merge_to_full p (Z.of_nat q) (Z.of_nat q + 1)
            (repeat_Z 0 (Z.of_nat q)) (repeat_Z 0 1)).
        * dump_pre_spatial. lia.
        * replace (Z.of_nat q + 1 - Z.of_nat q) with 1 by lia.
          cancel (Int64Array.full p (Z.of_nat q) (repeat_Z 0 (Z.of_nat q))).
          replace (p + Z.of_nat q * 8) with (p + 8 * Z.of_nat q) by lia.
          replace (repeat_Z 0 1) with (0 :: nil) by reflexivity.
          cancel (Int64Array.full (p + 8 * Z.of_nat q) 1 (0 :: nil)).
  }
  replace (&( "diff" ) + 0 * 8) with (&( "diff" )) by lia.
  pose proof PreH11 as Hdiffalign.
  rewrite Z.mul_0_l, Z.add_0_r in Hdiffalign.
  sep_apply_l_atomic
    (Hall (&( "diff" )) (n + 1) ltac:(lia)
      Hdiffalign).
  cancel (Int64Array.full (&( "diff" )) (n + 1)
    (repeat_Z 0 (n + 1))).
Qed.





Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_spatial.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold repeat_Z.
  rewrite Znth_repeat.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DifferencePrefix.
  split.
  - unfold repeat_Z.
    rewrite Zlength_correct, repeat_length.
    lia.
  - split.
    + unfold repeat_Z.
      rewrite Znth_repeat.
      reflexivity.
    + intros k Hk.
      unfold repeat_Z.
      rewrite Znth_repeat.
      unfold Count.
      rewrite Zsublist_nil by lia.
      unfold SpecHelpers.set_card, SumLib.Sum.sum.
      cbn [SumLib.ZRange.finite_Z_range' SumLib.ZRange.finite_Z_range].
      reflexivity.
Qed.







Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto); try tauto; try (repeat split; eauto; try lia).
  pose proof (PreH7 i ltac:(lia)) as Htry.
  pose proof (PreH13 k H) as Hk.
  pose proof (PreH13 0 ltac:(lia)) as Hzero.
  pose proof (PreH13 (Znth i tries 0) ltac:(lia)) as Hidx.
  pose proof (proj1 PreH12) as Hlen.
  destruct (Z.eq_dec k (Znth i tries 0)) as [Heq | Hneq].
  - subst k. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Diff by lia. lia.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    destruct (Z.eq_dec k 0) as [Heq0 | Hneq0].
    + subst k. rewrite Znth_replace_Znth_Same by lia. lia.
    + rewrite Znth_replace_Znth_Diff by lia. lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply difference_prefix_step__difference_updates.
  - lia.
  - intros j Hj. apply PreH7. lia.
  - exact PreH12.
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic
    (Int64Array.undef_full_split_to_undef_full cnt 1 26).
  - dump_pre_spatial. lia.
  - sep_apply_l_atomic
      (Int64Array.undef_full_unfold cnt 0 (@nil Z)).
    + dump_pre_spatial. lia.
    + replace (cnt + 0 * sizeof(INT64)) with cnt by lia.
      prop_apply_p (valid_undef_store_int64 cnt).
      Intros_p Hvalid.
      dump_pre_spatial.
      unfold valid_object in Hvalid.
      tauto.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_2 : solver_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hi : i = m) by lia.
  subst i.
  unfold DifferencePrefix in PreH12.
  destruct PreH12 as [Hlen [Hzero Hpoint]].
  intros k Hk.
  destruct (Z.eq_dec k 0) as [Heq | Hneq].
  - subst k.
    rewrite Znth_replace_Znth_Same by lia.
    lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    specialize (PreH13 k ltac:(lia)).
    lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_3 : solver_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply (difference_ready_at_exit__difference_updates
    tries n i diff_l).
  - lia.
  - lia.
  - exact PreH12.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_spatial : solver_entail_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (sizeof(INT64) * 26) with (26 * sizeof(INT64)) by ring.
  apply Int64UndefBytes.undef_full_to_uchar_full.
  - exact union_undef_int64_to_uchar_full.
  - lia.
Qed.











Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_spatial : solver_entail_wit_6_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hblock : forall p,
    aligned_4 p ->
    UCharArray.full p 8 (repeat 0 8%nat) |--
    Int64Array.full p 1 (repeat 0 1%nat)).
  {
    intros p Halign.
    cbn [List.repeat].
    rewrite Int64Array.full_unfold, Int64Array.seg_empty.
    split_pure_spatial.
    - apply (uchar_full_to_store_integer 8 4 p (Vector.const 0 8) 0).
      + lia.
      + exact Halign.
      + reflexivity.
      + unfold valid_signed_value. cbn. lia.
    - dump_pre_spatial. reflexivity.
  }
  assert (Harray : forall (array_len : nat) p,
    aligned_4 p ->
    UCharArray.full p (8 * Z.of_nat array_len) (repeat 0 (8 * array_len)%nat) |--
    Int64Array.full p (Z.of_nat array_len) (repeat 0 array_len)).
  {
    induction array_len as [|array_len IH]; intros p Halign.
    - cbn [repeat Z.of_nat Z.mul].
      rewrite UCharArray.full_empty, Int64Array.full_empty.
      Intros. split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
    - replace (repeat 0 (8 * S array_len)%nat)
        with (repeat 0 8%nat ++ repeat 0 (8 * array_len)%nat).
      2:{ rewrite <- repeat_app. f_equal. lia. }
      replace (repeat 0 (S array_len)) with (0 :: repeat 0 array_len) by reflexivity.
      sep_apply_l_atomic
        (UCharArray.full_to_seg p (8 * Z.of_nat (S array_len))
          (repeat 0 8%nat ++ repeat 0 (8 * array_len)%nat)).
      sep_apply_l_atomic
        (UCharArray.seg_split_to_seg p 0 8 (8 * Z.of_nat (S array_len))
          (repeat 0 8%nat ++ repeat 0 (8 * array_len)%nat) ltac:(lia)).
      replace (8 - 0) with (Zlength (repeat 0 8%nat)) by
        (rewrite Zlength_correct, repeat_length; lia).
      rewrite sublist_app_exact1.
      rewrite (sublist_split_app_r (Zlength (repeat 0 8%nat))
        (8 * Z.of_nat (S array_len) - 0) 8
        (repeat 0 8%nat) (repeat 0 (8 * array_len)%nat)) by
          (rewrite Zlength_correct, repeat_length; lia).
      replace (8 * Z.of_nat (S array_len) - 8) with (8 * Z.of_nat array_len) by lia.
      rewrite sublist_self by
        (rewrite Zlength_correct, repeat_length; lia).
      sep_apply_l_atomic
        (UCharArray.seg_to_full p 0 8 (repeat 0 8%nat)).
      sep_apply_l_atomic
        (UCharArray.seg_to_full p 8 (8 * Z.of_nat (S array_len))
          (repeat 0 (8 * array_len)%nat)).
      replace (p + 0 * sizeof(UCHAR)) with p by ring.
      change (p + 8 * sizeof(UCHAR)) with (p + 8).
      sep_apply_l_atomic (Hblock p Halign).
      assert (Halign8 : aligned_4 (p + 8)).
      {
        unfold aligned_4 in *.
        rewrite Z.add_mod by lia.
        rewrite Halign.
        reflexivity.
      }
      replace (8 * Z.of_nat (S array_len) - 8) with (8 * Z.of_nat array_len) by lia.
      sep_apply_l_atomic (IH (p + 8) Halign8).
      pose proof
        (Int64Array.full_merge_to_full p 1 (Z.of_nat (S array_len))
          (repeat 0 1%nat) (repeat 0 array_len) ltac:(lia)) as Hmerge.
      change (p + 1 * sizeof(INT64)) with (p + 8) in Hmerge.
      replace (Z.of_nat (S array_len) - 1) with (Z.of_nat array_len) in Hmerge by lia.
      sep_apply Hmerge.
      cbn.
      reflexivity.
  }
  change
    (UCharArray.full cnt (8 * Z.of_nat 26%nat)
      (repeat 0 (8 * 26)%nat) |--
     Int64Array.full cnt (Z.of_nat 26%nat) (repeat 0 26%nat)).
  apply Harray. exact PreH1.
Qed.







Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_spatial.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_1 : solver_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold repeat_Z.
  rewrite Znth_repeat.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_2 : solver_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold PartialSpec.
  split.
  - unfold repeat_Z.
    rewrite Zlength_correct, repeat_length.
    reflexivity.
  - intros c Hc.
    unfold repeat_Z.
    rewrite Znth_repeat.
    rewrite Zsublist_nil by lia.
    simpl.
    assert (Hall : Forall (fun p => 1 <= p) tries).
    {
      apply Forall_forall.
      intros p Hin.
      destruct (@In_nth Z tries p 0 Hin) as [i [Hi Hip]].
      specialize (PreH6 (Z.of_nat i)).
      unfold Znth in PreH6.
      rewrite Nat2Z.id in PreH6.
      rewrite Hip in PreH6.
      assert (Hzi : 0 <= Z.of_nat i < m).
      { rewrite PreH8, Zlength_correct. lia. }
      specialize (PreH6 Hzi).
      lia.
    }
    clear PreH6 PreH8 PreH9.
    induction Hall as [|p tries Hp Hall IH].
    + simpl. lia.
    + simpl.
      rewrite Z.min_r by lia.
      rewrite Zsublist_nil by lia.
      rewrite Count_nil__count_initialization.
      rewrite <- IH.
      reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_3 : solver_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.











Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_1 : solver_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (coverage_prefix_step__coverage_and_output_step
    tries n diff_l j cover PreH12 ltac:(lia)
    ltac:(intros i Hi; apply PreH7; lia) PreH14) as Hstep.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_2 : solver_entail_wit_8_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (coverage_prefix_step__coverage_and_output_step
    tries n diff_l j cover PreH12 ltac:(lia)
    ltac:(intros i Hi; apply PreH7; lia) PreH14) as Hstep.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_8_split_goal_3 : solver_entail_wit_8_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (coverage_prefix_step__coverage_and_output_step
    tries n diff_l j cover PreH12 ltac:(lia)
    ltac:(intros i Hi; apply PreH7; lia) PreH14) as Hstep.
  lia.
Qed.













Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_8_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_1 : solver_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hchar := PreH5 j ltac:(lia)).
  destruct PreH16 as [Houtlen Hpartial].
  destruct (Z.eq_dec k (Znth j text 0 - 97)) as [Heq | Hneq].
  - subst k.
    rewrite Znth_replace_Znth_Same by lia.
    specialize (PreH17 (Znth j text 0 - 97) ltac:(lia)).
    lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    specialize (PreH17 k ltac:(lia)).
    nia.
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_2 : solver_entail_wit_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (partial_spec_step__coverage_and_output_step
    text tries diff_l n j cover out PreH11 ltac:(lia) PreH7
    ltac:(intros i Hi; apply PreH6; lia)
    ltac:(apply PreH5; lia) PreH13 PreH16).
Qed.









Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_9_split_goal_2.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_1 : solver_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DifferenceReady in *.
  tauto.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_2 : solver_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply partial_spec_complete__final_result with (done := j).
  - lia.
  - intros k Hk.
    specialize (PreH7 k ltac:(lia)).
    lia.
  - exact PreH17.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_1.
  - Goal_apply proof_of_solver_return_wit_1_split_goal_2.
Qed.
