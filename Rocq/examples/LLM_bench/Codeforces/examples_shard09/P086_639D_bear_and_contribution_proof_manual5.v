From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P086_639D_bear_and_contribution_lib.
Local Open Scope sac.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P086_639D_bear_and_contribution_proof_manual4.

Lemma proof_of_solver_entail_wit_1_1 : solver_entail_wit_1_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape_rec :
    forall (storeA : addr -> Z -> Z -> Assertion) local_k x lo hi,
      store_undef_array_rec (fun x lo => EX a : Z, storeA x lo a)
        x lo hi local_k
      |-- EX l : list Z, store_array_rec storeA x lo hi l).
  {
    intros storeA local_k.
    induction local_k as [|local_k IH]; intros x lo hi; simpl.
    - Exists (@nil Z).
      simpl.
      split_pure_spatial.
      + Intros_p Hlohi.
        cancel.
      + Intros_p Hlohi2.
        split_pures; dump_pre_spatial; auto.
    - Intros a.
      sep_apply_l_atomic (IH x (lo + 1) hi).
      Intros l.
      Exists (a :: l).
      simpl.
      cancel.
  }
  assert (Hshape_full :
    forall x local_n,
      Int64Array.full_shape x local_n
      |-- EX l : list Z, Int64Array.full x local_n l).
  {
    intros x local_n.
    unfold Int64Array.full_shape, Int64Array.full,
      store_undef_array, store_array.
    apply Hshape_rec.
  }
  sep_apply_l_atomic (Hshape_full shifted n).
  Intros sh.
  sep_apply_l_atomic (Hshape_full cand_t n).
  Intros ct.
  sep_apply_l_atomic (Hshape_full cand_base n).
  Intros cb.
  sep_apply_l_atomic (Hshape_full heap n).
  Intros hl.
  prop_apply_p (Int64Array.full_Zlength shifted n sh).
  Intros_p Hsh.
  prop_apply_p (Int64Array.full_Zlength cand_t n ct).
  Intros_p Hct.
  prop_apply_p (Int64Array.full_Zlength cand_base n cb).
  Intros_p Hcb.
  prop_apply_p (Int64Array.full_Zlength heap n hl).
  Intros_p Hhl.
  Exists sh ct cb hl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try lia;
      try (unfold WCost; lia);
      try (unfold ShiftedPrefix; intros; lia).
Qed.

Lemma proof_of_solver_entail_wit_1_2 : solver_entail_wit_1_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape_rec :
    forall (storeA : addr -> Z -> Z -> Assertion) local_k x lo hi,
      store_undef_array_rec (fun x lo => EX a : Z, storeA x lo a)
        x lo hi local_k
      |-- EX l : list Z, store_array_rec storeA x lo hi l).
  {
    intros storeA local_k.
    induction local_k as [|local_k IH]; intros x lo hi; simpl.
    - Exists (@nil Z).
      simpl.
      split_pure_spatial.
      + Intros_p Hlohi.
        cancel.
      + Intros_p Hlohi2.
        split_pures; dump_pre_spatial; auto.
    - Intros a.
      sep_apply_l_atomic (IH x (lo + 1) hi).
      Intros l.
      Exists (a :: l).
      simpl.
      cancel.
  }
  assert (Hshape_full :
    forall x local_n,
      Int64Array.full_shape x local_n
      |-- EX l : list Z, Int64Array.full x local_n l).
  {
    intros x local_n.
    unfold Int64Array.full_shape, Int64Array.full,
      store_undef_array, store_array.
    apply Hshape_rec.
  }
  sep_apply_l_atomic (Hshape_full shifted n).
  Intros sh.
  sep_apply_l_atomic (Hshape_full cand_t n).
  Intros ct.
  sep_apply_l_atomic (Hshape_full cand_base n).
  Intros cb.
  sep_apply_l_atomic (Hshape_full heap n).
  Intros hl.
  prop_apply_p (Int64Array.full_Zlength shifted n sh).
  Intros_p Hsh.
  prop_apply_p (Int64Array.full_Zlength cand_t n ct).
  Intros_p Hct.
  prop_apply_p (Int64Array.full_Zlength cand_base n cb).
  Intros_p Hcb.
  prop_apply_p (Int64Array.full_Zlength heap n hl).
  Intros_p Hhl.
  Exists sh ct cb hl.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      try assumption; try lia;
      try (unfold WCost; lia);
      try (unfold ShiftedPrefix; intros; lia).
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply shifted_prefix_step__solver_shift_loop.
  - lia.
  - exact PreH21.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zlength_replace_Znth__solver_shift_loop.
  exact PreH17.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply residue_best_zero__solver_shift_loop.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (PreH21 q ltac:(lia)).
  pose proof (PreH10 q ltac:(lia)) as Hb.
  lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_3 : solver_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace n with i by lia.
  exact PreH21.
Qed.







Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_4_1_split_goal_1 : solver_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_4_1_split_goal_2 : solver_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CandPrefix. intros q Hq. lia.
Qed.







Lemma proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_4_2_split_goal_1 : solver_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_4_2_split_goal_2 : solver_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold CandPrefix. intros q Hq. lia.
Qed.







Lemma proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_5_1_split_goal_1 : solver_entail_wit_5_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q i) as [->|Hneq].
  - rewrite !Znth_replace_Znth_Same by lia.
    pose proof (PreH25 i ltac:(lia)) as Hsh.
    pose proof (rem5_shift_bounds__solver_safety_cand_b (j-Znth i sh 0)) as Hr.
    pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j ltac:(lia) ltac:(lia)) as Hquot.
    assert (Hupper : (Znth i sh 0 + ((j-Znth i sh 0) % 5 + 5) % 5-j) ÷ 5 < 600000001).
    { rewrite Z.quot_div_nonneg by lia. apply Z.div_lt_upper_bound; lia. }
    repeat split; nia.
  - rewrite !Znth_replace_Znth_Diff by lia. apply PreH27. lia.
Qed.

Lemma proof_of_solver_entail_wit_5_1_split_goal_2 : solver_entail_wit_5_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply cand_prefix_step__solver_cand_fill; try lia.
  - pose proof (PreH25 i ltac:(lia)) as [Hlo Hhi]. lia.
  - assumption.
Qed.

Lemma proof_of_solver_entail_wit_5_1_split_goal_3 : solver_entail_wit_5_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_solver_entail_wit_5_1_split_goal_4 : solver_entail_wit_5_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.





Lemma proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_5_1_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_5_1_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_5_2_split_goal_1 : solver_entail_wit_5_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec q i) as [->|Hneq].
  - rewrite !Znth_replace_Znth_Same by lia.
    pose proof (PreH24 i ltac:(lia)) as Hsh.
    pose proof (rem5_shift_bounds__solver_safety_cand_b (j-Znth i sh 0)) as Hr.
    pose proof (target_quot_bounds__solver_safety_cand_b (Znth i sh 0) j ltac:(lia) ltac:(lia)) as Hquot.
    assert (Hupper : (Znth i sh 0 + ((j-Znth i sh 0) % 5 + 5) % 5-j) ÷ 5 < 600000001).
    { rewrite Z.quot_div_nonneg by lia. apply Z.div_lt_upper_bound; lia. }
    repeat split; nia.
  - rewrite !Znth_replace_Znth_Diff by lia. apply PreH26. lia.
Qed.

Lemma proof_of_solver_entail_wit_5_2_split_goal_2 : solver_entail_wit_5_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply cand_prefix_step__solver_cand_fill; try lia.
  - pose proof (PreH24 i ltac:(lia)) as [Hlo Hhi]. lia.
  - assumption.
Qed.

Lemma proof_of_solver_entail_wit_5_2_split_goal_3 : solver_entail_wit_5_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.

Lemma proof_of_solver_entail_wit_5_2_split_goal_4 : solver_entail_wit_5_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. assumption.
Qed.





Lemma proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_5_2_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_5_2_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia. subst i.
  Exists sh ct cb t1 b1 hl.
  split_pure_spatial.
  - cancel. cancel. cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try lia.
Qed.

Lemma proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia. subst i.
  Exists sh ct cb t1 b1 hl.
  split_pure_spatial.
  - cancel. cancel. cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try lia.
Qed.

Lemma proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists sh ct cb st sb hl 0.
  split_pure_spatial.
  - cancel. cancel. cancel. cancel. cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try lia.
    all: try (apply heap_ordered_zero__solver_postsort_sweep_init).
    all: try (symmetry; apply zsum_sublist_0_0__solver_postsort_sweep_init).
    all: try (apply heap_content_empty__solver_postsort_sweep_init).
    all: try (apply sweep_best_at_zero__solver_postsort_sweep_init; [lia | assumption]).
Qed.

Lemma proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists sh ct cb st sb hl 0.
  split_pure_spatial.
  - cancel. cancel. cancel. cancel. cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try lia.
    all: try (apply heap_ordered_zero__solver_postsort_sweep_init).
    all: try (symmetry; apply zsum_sublist_0_0__solver_postsort_sweep_init).
    all: try (apply heap_content_empty__solver_postsort_sweep_init).
    all: try (apply sweep_best_at_zero__solver_postsort_sweep_init; [lia | assumption]).
Qed.

Lemma proof_of_solver_entail_wit_8_1 : solver_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k + 1 - 1) with k in * by lia.
  destruct PreH49 as [Hmin Hhsum].
  assert (Hlp : Zlength (sublist 0 (k + 1) l1) = k + 1)
    by (apply Zlength_sublist0; lia).
  assert (Hub : forall y, In y (Znth i sb 0 :: sublist 0 k hl) -> y <= Znth 0 l1 0).
  { intros y Hy.
    apply (Permutation_in _ (Permutation_sym PreH9)) in Hy.
    apply In_Znth__solver_heap_maintain in Hy as [q [Hq He]].
    rewrite Hlp in Hq.
    rewrite Znth_sublist0 in He by lia.
    rewrite <- He. apply PreH4. lia. }
  assert (Hpp : Permutation (Znth i sb 0 :: sublist 0 k hl)
                            (Znth 0 l1 0 :: sublist 0 k l1_2)).
  { apply Permutation_trans with (sublist 0 (k + 1) l1).
    - apply Permutation_sym. apply PreH9.
    - apply PreH3. }
  assert (HzP : ZSum (sublist 0 (k + 1) l1) - Znth 0 l1 0
                  = ZSum (sublist 0 k l1_2)).
  { rewrite (zsum_permutation__solver_heap_maintain _ _ PreH3).
    rewrite zsum_cons__solver_heap_maintain. lia. }
  assert (Hsplit : sublist 0 (i + 1) sb = sublist 0 i sb ++ (Znth i sb 0 :: nil)).
  { rewrite (sublist_split 0 (i + 1) i sb) by lia.
    rewrite (sublist_single 0 i sb) by lia. reflexivity. }
  assert (Hbold : forall y, In y (Znth i sb 0 :: sublist 0 k hl) ->
                    -600000000000 <= y <= 4000).
  { intros y [Hy | Hy].
    - subst y. specialize (PreH45 i). lia.
    - revert y Hy.
      apply sublist_In_bounds__solver_heap_maintain.
      + lia.
      + intros q Hq. apply PreH46. lia. }
  assert (Hbnew : forall y, In y (sublist 0 k l1_2) -> -600000000000 <= y <= 4000).
  { intros y Hy. apply Hbold.
    apply (Permutation_in _ (Permutation_sym Hpp)). right. auto. }
  assert (Hlnew : Zlength (sublist 0 k l1_2) = k)
    by (apply Zlength_sublist0; lia).
  pose proof (zsum_bounds__solver_heap_maintain _ _ _ Hbnew) as [Hzlo Hzhi].
  rewrite Hlnew in Hzlo, Hzhi.
  assert (Hmsm : MinSubMultiset (sublist 0 (i + 1) sb) (sublist 0 k l1_2)).
  { rewrite Hsplit.
    apply (min_sub_multiset_push_pop__solver_heap_maintain
             (sublist 0 i sb) (sublist 0 k hl) (sublist 0 k l1_2)
             (Znth i sb 0) (Znth 0 l1 0)); auto. }
  Exists sh ct cb st sb l1_2.
  split_pure_spatial.
  - cancel; cancel; cancel; cancel; cancel; cancel; cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    + intros q Hq.
      rewrite <- (Znth_sublist0 0 q k l1_2) by lia.
      apply Hbnew. apply Znth_In__solver_heap_maintain. lia.
    + unfold HeapContent. split.
      * exact Hmsm.
      * exact HzP.
Qed.

Lemma proof_of_solver_entail_wit_8_2 : solver_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hhk : hsize = k) by lia.
  rewrite Hhk in *.
  replace (k + 1 - 1) with k in * by lia.
  destruct PreH50 as [Hmin Hhsum].
  assert (Hlp : Zlength (sublist 0 (k + 1) l1) = k + 1)
    by (apply Zlength_sublist0; lia).
  assert (Hub : forall y, In y (Znth i sb 0 :: sublist 0 k hl) -> y <= Znth 0 l1 0).
  { intros y Hy.
    apply (Permutation_in _ (Permutation_sym PreH9)) in Hy.
    apply In_Znth__solver_heap_maintain in Hy as [q [Hq He]].
    rewrite Hlp in Hq.
    rewrite Znth_sublist0 in He by lia.
    rewrite <- He. apply PreH4. lia. }
  assert (Hpp : Permutation (Znth i sb 0 :: sublist 0 k hl)
                            (Znth 0 l1 0 :: sublist 0 k l1_2)).
  { apply Permutation_trans with (sublist 0 (k + 1) l1).
    - apply Permutation_sym. apply PreH9.
    - apply PreH3. }
  assert (HzP : ZSum (sublist 0 (k + 1) l1) - Znth 0 l1 0
                  = ZSum (sublist 0 k l1_2)).
  { rewrite (zsum_permutation__solver_heap_maintain _ _ PreH3).
    rewrite zsum_cons__solver_heap_maintain. lia. }
  assert (Hsplit : sublist 0 (i + 1) sb = sublist 0 i sb ++ (Znth i sb 0 :: nil)).
  { rewrite (sublist_split 0 (i + 1) i sb) by lia.
    rewrite (sublist_single 0 i sb) by lia. reflexivity. }
  assert (Hbold : forall y, In y (Znth i sb 0 :: sublist 0 k hl) ->
                    -600000000000 <= y <= 4000).
  { intros y [Hy | Hy].
    - subst y. specialize (PreH46 i). lia.
    - revert y Hy.
      apply sublist_In_bounds__solver_heap_maintain.
      + lia.
      + intros q Hq. apply PreH47. lia. }
  assert (Hbnew : forall y, In y (sublist 0 k l1_2) -> -600000000000 <= y <= 4000).
  { intros y Hy. apply Hbold.
    apply (Permutation_in _ (Permutation_sym Hpp)). right. auto. }
  assert (Hlnew : Zlength (sublist 0 k l1_2) = k)
    by (apply Zlength_sublist0; lia).
  pose proof (zsum_bounds__solver_heap_maintain _ _ _ Hbnew) as [Hzlo Hzhi].
  rewrite Hlnew in Hzlo, Hzhi.
  assert (Hmsm : MinSubMultiset (sublist 0 (i + 1) sb) (sublist 0 k l1_2)).
  { rewrite Hsplit.
    apply (min_sub_multiset_push_pop__solver_heap_maintain
             (sublist 0 i sb) (sublist 0 k hl) (sublist 0 k l1_2)
             (Znth i sb 0) (Znth 0 l1 0)); auto. }
  Exists sh ct cb st sb l1_2.
  split_pure_spatial.
  - cancel; cancel; cancel; cancel; cancel; cancel; cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    + intros q Hq.
      rewrite <- (Znth_sublist0 0 q k l1_2) by lia.
      apply Hbnew. apply Znth_In__solver_heap_maintain. lia.
    + unfold HeapContent. split.
      * exact Hmsm.
      * exact HzP.
Qed.

Lemma proof_of_solver_entail_wit_8_3 : solver_entail_wit_8_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (k + 1 - 1) with k in * by lia.
  destruct PreH48 as [Hmin Hhsum].
  assert (Hlp : Zlength (sublist 0 (k + 1) l1) = k + 1)
    by (apply Zlength_sublist0; lia).
  assert (Hub : forall y, In y (Znth i sb 0 :: sublist 0 k hl) -> y <= Znth 0 l1 0).
  { intros y Hy.
    apply (Permutation_in _ (Permutation_sym PreH9)) in Hy.
    apply In_Znth__solver_heap_maintain in Hy as [q [Hq He]].
    rewrite Hlp in Hq.
    rewrite Znth_sublist0 in He by lia.
    rewrite <- He. apply PreH4. lia. }
  assert (Hpp : Permutation (Znth i sb 0 :: sublist 0 k hl)
                            (Znth 0 l1 0 :: sublist 0 k l1_2)).
  { apply Permutation_trans with (sublist 0 (k + 1) l1).
    - apply Permutation_sym. apply PreH9.
    - apply PreH3. }
  assert (HzP : ZSum (sublist 0 (k + 1) l1) - Znth 0 l1 0
                  = ZSum (sublist 0 k l1_2)).
  { rewrite (zsum_permutation__solver_heap_maintain _ _ PreH3).
    rewrite zsum_cons__solver_heap_maintain. lia. }
  assert (Hsplit : sublist 0 (i + 1) sb = sublist 0 i sb ++ (Znth i sb 0 :: nil)).
  { rewrite (sublist_split 0 (i + 1) i sb) by lia.
    rewrite (sublist_single 0 i sb) by lia. reflexivity. }
  assert (Hbold : forall y, In y (Znth i sb 0 :: sublist 0 k hl) ->
                    -600000000000 <= y <= 4000).
  { intros y [Hy | Hy].
    - subst y. specialize (PreH44 i). lia.
    - revert y Hy.
      apply sublist_In_bounds__solver_heap_maintain.
      + lia.
      + intros q Hq. apply PreH45. lia. }
  assert (Hbnew : forall y, In y (sublist 0 k l1_2) -> -600000000000 <= y <= 4000).
  { intros y Hy. apply Hbold.
    apply (Permutation_in _ (Permutation_sym Hpp)). right. auto. }
  assert (Hlnew : Zlength (sublist 0 k l1_2) = k)
    by (apply Zlength_sublist0; lia).
  pose proof (zsum_bounds__solver_heap_maintain _ _ _ Hbnew) as [Hzlo Hzhi].
  rewrite Hlnew in Hzlo, Hzhi.
  assert (Hmsm : MinSubMultiset (sublist 0 (i + 1) sb) (sublist 0 k l1_2)).
  { rewrite Hsplit.
    apply (min_sub_multiset_push_pop__solver_heap_maintain
             (sublist 0 i sb) (sublist 0 k hl) (sublist 0 k l1_2)
             (Znth i sb 0) (Znth 0 l1 0)); auto. }
  Exists sh ct cb st sb l1_2.
  split_pure_spatial.
  - cancel; cancel; cancel; cancel; cancel; cancel; cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    + intros q Hq.
      rewrite <- (Znth_sublist0 0 q k l1_2) by lia.
      apply Hbnew. apply Znth_In__solver_heap_maintain. lia.
    + unfold HeapContent. split.
      * exact Hmsm.
      * exact HzP.
Qed.

Lemma proof_of_solver_entail_wit_8_4 : solver_entail_wit_8_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hhk : hsize = k) by lia.
  rewrite Hhk in *.
  replace (k + 1 - 1) with k in * by lia.
  destruct PreH49 as [Hmin Hhsum].
  assert (Hlp : Zlength (sublist 0 (k + 1) l1) = k + 1)
    by (apply Zlength_sublist0; lia).
  assert (Hub : forall y, In y (Znth i sb 0 :: sublist 0 k hl) -> y <= Znth 0 l1 0).
  { intros y Hy.
    apply (Permutation_in _ (Permutation_sym PreH9)) in Hy.
    apply In_Znth__solver_heap_maintain in Hy as [q [Hq He]].
    rewrite Hlp in Hq.
    rewrite Znth_sublist0 in He by lia.
    rewrite <- He. apply PreH4. lia. }
  assert (Hpp : Permutation (Znth i sb 0 :: sublist 0 k hl)
                            (Znth 0 l1 0 :: sublist 0 k l1_2)).
  { apply Permutation_trans with (sublist 0 (k + 1) l1).
    - apply Permutation_sym. apply PreH9.
    - apply PreH3. }
  assert (HzP : ZSum (sublist 0 (k + 1) l1) - Znth 0 l1 0
                  = ZSum (sublist 0 k l1_2)).
  { rewrite (zsum_permutation__solver_heap_maintain _ _ PreH3).
    rewrite zsum_cons__solver_heap_maintain. lia. }
  assert (Hsplit : sublist 0 (i + 1) sb = sublist 0 i sb ++ (Znth i sb 0 :: nil)).
  { rewrite (sublist_split 0 (i + 1) i sb) by lia.
    rewrite (sublist_single 0 i sb) by lia. reflexivity. }
  assert (Hbold : forall y, In y (Znth i sb 0 :: sublist 0 k hl) ->
                    -600000000000 <= y <= 4000).
  { intros y [Hy | Hy].
    - subst y. specialize (PreH45 i). lia.
    - revert y Hy.
      apply sublist_In_bounds__solver_heap_maintain.
      + lia.
      + intros q Hq. apply PreH46. lia. }
  assert (Hbnew : forall y, In y (sublist 0 k l1_2) -> -600000000000 <= y <= 4000).
  { intros y Hy. apply Hbold.
    apply (Permutation_in _ (Permutation_sym Hpp)). right. auto. }
  assert (Hlnew : Zlength (sublist 0 k l1_2) = k)
    by (apply Zlength_sublist0; lia).
  pose proof (zsum_bounds__solver_heap_maintain _ _ _ Hbnew) as [Hzlo Hzhi].
  rewrite Hlnew in Hzlo, Hzhi.
  assert (Hmsm : MinSubMultiset (sublist 0 (i + 1) sb) (sublist 0 k l1_2)).
  { rewrite Hsplit.
    apply (min_sub_multiset_push_pop__solver_heap_maintain
             (sublist 0 i sb) (sublist 0 k hl) (sublist 0 k l1_2)
             (Znth i sb 0) (Znth 0 l1 0)); auto. }
  Exists sh ct cb st sb l1_2.
  split_pure_spatial.
  - cancel; cancel; cancel; cancel; cancel; cancel; cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    + intros q Hq.
      rewrite <- (Znth_sublist0 0 q k l1_2) by lia.
      apply Hbnew. apply Znth_In__solver_heap_maintain. lia.
    + unfold HeapContent. split.
      * exact Hmsm.
      * exact HzP.
Qed.

Lemma proof_of_solver_entail_wit_8_5 : solver_entail_wit_8_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst hsize.
  destruct PreH45 as [Hmin Hhsum].
  assert (Hlhl : Zlength (sublist 0 i hl) = i) by (apply Zlength_sublist0; lia).
  assert (Hlsb : Zlength (sublist 0 i sb) = i) by (apply Zlength_sublist0; lia).
  assert (Hperm0 : Permutation (sublist 0 i sb) (sublist 0 i hl)).
  { apply submultiset_full_perm__solver_heap_maintain.
    - apply Hmin.
    - lia. }
  assert (Hsplit : sublist 0 (i + 1) sb = sublist 0 i sb ++ (Znth i sb 0 :: nil)).
  { rewrite (sublist_split 0 (i + 1) i sb) by lia.
    rewrite (sublist_single 0 i sb) by lia. reflexivity. }
  assert (Hperm1 : Permutation (sublist 0 (i + 1) sb) (sublist 0 (i + 1) l1)).
  { rewrite Hsplit.
    apply Permutation_trans with (Znth i sb 0 :: sublist 0 i sb).
    - apply Permutation_sym. apply Permutation_cons_append.
    - apply Permutation_sym. apply Permutation_trans with (Znth i sb 0 :: sublist 0 i hl).
      + apply PreH4.
      + apply perm_skip. apply Permutation_sym. apply Hperm0. }
  assert (Hzs : ZSum (sublist 0 i hl) + Znth i sb 0 = ZSum (sublist 0 (i + 1) l1)).
  { rewrite (zsum_permutation__solver_heap_maintain _ _ PreH4).
    rewrite zsum_cons__solver_heap_maintain. lia. }
  assert (Hbsb : forall y, In y (sublist 0 (i + 1) sb) -> -600000000000 <= y <= 4000).
  { apply sublist_In_bounds__solver_heap_maintain.
    - lia.
    - intros q Hq. specialize (PreH41 q). lia. }
  assert (Hbl1 : forall y, In y (sublist 0 (i + 1) l1) -> -600000000000 <= y <= 4000).
  { intros y Hy. apply Hbsb.
    apply (Permutation_in _ (Permutation_sym Hperm1)). auto. }
  assert (Hll1 : Zlength (sublist 0 (i + 1) l1) = i + 1) by (apply Zlength_sublist0; lia).
  pose proof (zsum_bounds__solver_heap_maintain _ _ _ Hbl1) as [Hzlo Hzhi].
  rewrite Hll1 in Hzlo, Hzhi.
  Exists sh ct cb st sb l1 (i + 1).
  split_pure_spatial.
  - cancel; cancel; cancel; cancel; cancel; cancel; cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    + intros q Hq.
      rewrite <- (Znth_sublist0 0 q (i + 1) l1) by lia.
      apply Hbl1. apply Znth_In__solver_heap_maintain. lia.
    + unfold HeapContent. split.
      * apply min_sub_multiset_whole__solver_heap_maintain. exact Hperm1.
      * exact Hzs.
Qed.

Lemma proof_of_solver_entail_wit_8_6 : solver_entail_wit_8_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst hsize.
  destruct PreH44 as [Hmin Hhsum].
  assert (Hlhl : Zlength (sublist 0 i hl) = i) by (apply Zlength_sublist0; lia).
  assert (Hlsb : Zlength (sublist 0 i sb) = i) by (apply Zlength_sublist0; lia).
  assert (Hperm0 : Permutation (sublist 0 i sb) (sublist 0 i hl)).
  { apply submultiset_full_perm__solver_heap_maintain.
    - apply Hmin.
    - lia. }
  assert (Hsplit : sublist 0 (i + 1) sb = sublist 0 i sb ++ (Znth i sb 0 :: nil)).
  { rewrite (sublist_split 0 (i + 1) i sb) by lia.
    rewrite (sublist_single 0 i sb) by lia. reflexivity. }
  assert (Hperm1 : Permutation (sublist 0 (i + 1) sb) (sublist 0 (i + 1) l1)).
  { rewrite Hsplit.
    apply Permutation_trans with (Znth i sb 0 :: sublist 0 i sb).
    - apply Permutation_sym. apply Permutation_cons_append.
    - apply Permutation_sym. apply Permutation_trans with (Znth i sb 0 :: sublist 0 i hl).
      + apply PreH4.
      + apply perm_skip. apply Permutation_sym. apply Hperm0. }
  assert (Hzs : ZSum (sublist 0 i hl) + Znth i sb 0 = ZSum (sublist 0 (i + 1) l1)).
  { rewrite (zsum_permutation__solver_heap_maintain _ _ PreH4).
    rewrite zsum_cons__solver_heap_maintain. lia. }
  assert (Hbsb : forall y, In y (sublist 0 (i + 1) sb) -> -600000000000 <= y <= 4000).
  { apply sublist_In_bounds__solver_heap_maintain.
    - lia.
    - intros q Hq. specialize (PreH40 q). lia. }
  assert (Hbl1 : forall y, In y (sublist 0 (i + 1) l1) -> -600000000000 <= y <= 4000).
  { intros y Hy. apply Hbsb.
    apply (Permutation_in _ (Permutation_sym Hperm1)). auto. }
  assert (Hll1 : Zlength (sublist 0 (i + 1) l1) = i + 1) by (apply Zlength_sublist0; lia).
  pose proof (zsum_bounds__solver_heap_maintain _ _ _ Hbl1) as [Hzlo Hzhi].
  rewrite Hll1 in Hzlo, Hzhi.
  Exists sh ct cb st sb l1 (i + 1).
  split_pure_spatial.
  - cancel; cancel; cancel; cancel; cancel; cancel; cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try lia.
    all: try assumption.
    + intros q Hq.
      rewrite <- (Znth_sublist0 0 q (i + 1) l1) by lia.
      apply Hbl1. apply Znth_In__solver_heap_maintain. lia.
    + unfold HeapContent. split.
      * apply min_sub_multiset_whole__solver_heap_maintain. exact Hperm1.
      * exact Hzs.
Qed.
