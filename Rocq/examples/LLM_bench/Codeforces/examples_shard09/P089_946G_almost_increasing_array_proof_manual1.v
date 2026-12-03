From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Local Open Scope sac.



Lemma proof_of_upd_safety_wit_1_split_goal_1 : upd_safety_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_update_fenwick i_2 ltac:(lia)) as Hlow.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_upd_safety_wit_1_split_goal_2 : upd_safety_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_update_fenwick i_2 ltac:(lia)) as Hlow.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_upd_safety_wit_1 : upd_safety_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_upd_safety_wit_1_split_goal_1.
  - Goal_apply proof_of_upd_safety_wit_1_split_goal_2.
Qed.

Lemma proof_of_upd_safety_wit_3_split_goal_1 : upd_safety_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_update_fenwick i_2 ltac:(lia)) as Hlow.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_upd_safety_wit_3_split_goal_2 : upd_safety_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_update_fenwick i_2 ltac:(lia)) as Hlow.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_upd_safety_wit_3 : upd_safety_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_upd_safety_wit_3_split_goal_1.
  - Goal_apply proof_of_upd_safety_wit_3_split_goal_2.
Qed.

Lemma proof_of_upd_entail_wit_1_split_goal_1 : upd_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MaxBitAddProgress.
  split; [ reflexivity | ].
  split.
  - intros _.
    apply maxbit_covers_self__bit_update_fenwick.
    lia.
  - intros t Ht.
    split.
    + intros [Hc Hlt].
      unfold MaxBitCovers in Hc.
      lia.
    + intros _.
      reflexivity.
Qed.



Lemma proof_of_upd_entail_wit_1 : upd_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_upd_entail_wit_1_split_goal_1.

Qed.

Lemma proof_of_upd_entail_wit_2_1_split_goal_1 : upd_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_update_fenwick i_2 ltac:(lia)) as Hlow.
  unfold MaxBitAddProgress in PreH15.
  destruct PreH15 as [Hlen [Hcov Hstep]].
  assert (Hci : MaxBitCovers i_2 i) by (apply Hcov; lia).
  assert (Hbnd : 0 <= i_2 < Zlength bit_cur) by lia.
  unfold MaxBitAddProgress.
  split.
  { rewrite zlength_replace_Znth__bit_update_fenwick. exact Hlen. }
  split.
  - intros _.
    apply maxbit_covers_ancestor__bit_update_fenwick; [ lia | exact Hci ].
  - intros t Ht.
    specialize (Hstep t Ht).
    destruct Hstep as [Hupd Hold].
    destruct (Z.eq_dec t i_2) as [Hti | Hti].
    + subst t.
      assert (Hcur : Znth i_2 bit_cur 0 = Znth i_2 bit_l 0)
        by (apply Hold; right; lia).
      rewrite (Znth_replace_Znth_Same 0 bit_cur i_2 v Hbnd).
      split.
      * intros _. lia.
      * intros [Hnc | Hge].
        -- contradiction.
        -- lia.
    + assert (Hbndt : 0 <= t < Zlength bit_cur) by lia.
      rewrite (Znth_replace_Znth_Diff 0 bit_cur i_2 t v Hbnd Hbndt
                 ltac:(congruence)).
      split.
      * intros [Hc Hlt].
        apply Hupd.
        split; [ exact Hc | ].
        destruct (Z_le_gt_dec t i_2) as [Hle | Hgt]; [ lia | ].
        exfalso.
        pose proof (maxbit_nodelo_gap__bit_update_fenwick i_2 t
                      ltac:(lia) ltac:(lia)) as Hgap.
        unfold MaxBitCovers in Hc.
        lia.
      * intros [Hnc | Hge].
        -- apply Hold. left. exact Hnc.
        -- apply Hold. right. lia.
Qed.

Lemma proof_of_upd_entail_wit_2_1_split_goal_2 : upd_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
   destruct (Z.eq_dec k i_2) as [-> | Hne].
  - rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH13. lia.
Qed.

Lemma proof_of_upd_entail_wit_2_1_split_goal_3 : upd_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite zlength_replace_Znth__bit_update_fenwick.
  exact PreH12.
Qed.

Lemma proof_of_upd_entail_wit_2_1_split_goal_4 : upd_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_update_fenwick i_2 ltac:(lia)) as Hlow.
  lia.
Qed.

Lemma proof_of_upd_entail_wit_2_1_split_goal_5 : upd_entail_wit_2_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_update_fenwick i_2 ltac:(lia)) as Hlow.
  lia.
Qed.









Lemma proof_of_upd_entail_wit_2_1 : upd_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_upd_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_upd_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_upd_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_upd_entail_wit_2_1_split_goal_4.
  - Goal_apply proof_of_upd_entail_wit_2_1_split_goal_5.
Qed.

Lemma proof_of_upd_entail_wit_2_2_split_goal_1 : upd_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_update_fenwick i_2 ltac:(lia)) as Hlow.
  unfold MaxBitAddProgress in PreH15.
  destruct PreH15 as [Hlen [Hcov Hstep]].
  assert (Hci : MaxBitCovers i_2 i) by (apply Hcov; lia).
  unfold MaxBitAddProgress.
  split; [ exact Hlen | ].
  split.
  - intros _.
    apply maxbit_covers_ancestor__bit_update_fenwick; [ lia | exact Hci ].
  - intros t Ht.
    specialize (Hstep t Ht).
    destruct Hstep as [Hupd Hold].
    split.
    + intros [Hc Hlt].
      destruct (Z_le_gt_dec t i_2) as [Hle | Hgt].
      * destruct (Z.eq_dec t i_2) as [Hti | Hti].
        -- subst t.
           assert (Hcur : Znth i_2 bit_cur 0 = Znth i_2 bit_l 0)
             by (apply Hold; right; lia).
           lia.
        -- apply Hupd. split; [ exact Hc | lia ].
      * exfalso.
        pose proof (maxbit_nodelo_gap__bit_update_fenwick i_2 t
                      ltac:(lia) ltac:(lia)) as Hgap.
        unfold MaxBitCovers in Hc.
        lia.
    + intros [Hnc | Hge].
      * apply Hold. left. exact Hnc.
      * apply Hold. right. lia.
Qed.

Lemma proof_of_upd_entail_wit_2_2_split_goal_2 : upd_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_update_fenwick i_2 ltac:(lia)) as Hlow.
  lia.
Qed.

Lemma proof_of_upd_entail_wit_2_2_split_goal_3 : upd_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_update_fenwick i_2 ltac:(lia)) as Hlow.
  lia.
Qed.

Lemma proof_of_upd_entail_wit_2_2 : upd_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_upd_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_upd_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_upd_entail_wit_2_2_split_goal_3.
Qed.

Lemma proof_of_upd_return_wit_1_split_goal_1 : upd_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (maxbit_rep_of_progress__bit_update_fenwick
           m bit_l bit_cur nvals i i_2 v);
    [ lia | lia | exact PreH13 | exact PreH14 ].
Qed.



Lemma proof_of_upd_return_wit_1 : upd_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_upd_return_wit_1_split_goal_1.

Qed.

Lemma proof_of_qry_safety_wit_4_split_goal_1 : qry_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_query_fenwick i_2 ltac:(lia)) as Hlb.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_qry_safety_wit_4_split_goal_2 : qry_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_query_fenwick i_2 ltac:(lia)) as Hlb.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_qry_safety_wit_4 : qry_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_qry_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_qry_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_qry_safety_wit_6_split_goal_1 : qry_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_query_fenwick i_2 ltac:(lia)) as Hlb.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_qry_safety_wit_6_split_goal_2 : qry_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_query_fenwick i_2 ltac:(lia)) as Hlb.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_qry_safety_wit_6 : qry_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_qry_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_qry_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_qry_entail_wit_1_split_goal_1 : qry_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MaxBitQueryState.
  rewrite (rangemax_empty__bit_query_fenwick m (i + 1) (i + 1) ltac:(lia)).
  unfold MaxBitNeg. reflexivity.
Qed.



Lemma proof_of_qry_entail_wit_1 : qry_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_qry_entail_wit_1_split_goal_1.

Qed.

Lemma proof_of_qry_entail_wit_2_1_split_goal_1 : qry_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MaxBitQueryState in *.
  destruct PreH13 as [Hlen Hrep].
  pose proof (lowbit_pos_le__bit_query_fenwick i_2 ltac:(lia)) as Hlb.
  pose proof (Hrep i_2 ltac:(lia)) as Hi.
  unfold MaxBitNodeLo, MaxBitLowbit in Hi.
  rewrite (rangemax_concat__bit_query_fenwick m (i_2 - Z.land i_2 (- i_2) + 1) (i_2 + 1) (i + 1) ltac:(lia) ltac:(lia)).
  rewrite <- Hi. rewrite <- PreH14. lia.
Qed.

Lemma proof_of_qry_entail_wit_2_1_split_goal_2 : qry_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_query_fenwick i_2 ltac:(lia)) as Hlb.
  lia.
Qed.

Lemma proof_of_qry_entail_wit_2_1_split_goal_3 : qry_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_query_fenwick i_2 ltac:(lia)) as Hlb.
  lia.
Qed.

Lemma proof_of_qry_entail_wit_2_1 : qry_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_qry_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_qry_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_qry_entail_wit_2_1_split_goal_3.
Qed.

Lemma proof_of_qry_entail_wit_2_2_split_goal_1 : qry_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MaxBitQueryState in *.
  destruct PreH13 as [Hlen Hrep].
  pose proof (lowbit_pos_le__bit_query_fenwick i_2 ltac:(lia)) as Hlb.
  pose proof (Hrep i_2 ltac:(lia)) as Hi.
  unfold MaxBitNodeLo, MaxBitLowbit in Hi.
  rewrite (rangemax_concat__bit_query_fenwick m (i_2 - Z.land i_2 (- i_2) + 1) (i_2 + 1) (i + 1) ltac:(lia) ltac:(lia)).
  rewrite <- Hi. rewrite <- PreH14. lia.
Qed.

Lemma proof_of_qry_entail_wit_2_2_split_goal_2 : qry_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_query_fenwick i_2 ltac:(lia)) as Hlb.
  lia.
Qed.

Lemma proof_of_qry_entail_wit_2_2_split_goal_3 : qry_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (lowbit_pos_le__bit_query_fenwick i_2 ltac:(lia)) as Hlb.
  lia.
Qed.

Lemma proof_of_qry_entail_wit_2_2 : qry_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_qry_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_qry_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_qry_entail_wit_2_2_split_goal_3.
Qed.

Lemma proof_of_qry_return_wit_1_split_goal_1 : qry_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold MaxBitQueryState in PreH13.
  replace (i_2 + 1) with 1 in PreH13 by lia.
  exact PreH13.
Qed.

Lemma proof_of_qry_return_wit_1 : qry_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_qry_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_rank_of_entail_wit_1_split_goal_1 : rank_of_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold RankSearchState.
  split.
  - intros k Hk. lia.
  - destruct PreH8 as [k0 [Hk0 Hk0v]].
    destruct (Z.eq_dec k0 (nvals - 1)) as [Heq | Hne].
    + subst k0. lia.
    + assert (Znth k0 vals_l 0 < Znth (nvals - 1) vals_l 0)
        by (apply PreH7; lia).
      lia.
Qed.



Lemma proof_of_rank_of_entail_wit_1 : rank_of_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rank_of_entail_wit_1_split_goal_1.

Qed.

Lemma proof_of_rank_of_entail_wit_2_split_goal_1 : rank_of_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_lt_upper_bound (lo + hi) 2 hi ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_rank_of_entail_wit_2_split_goal_2 : rank_of_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_le_lower_bound (lo + hi) 2 lo ltac:(lia) ltac:(lia)).
  lia.
Qed.



Lemma proof_of_rank_of_entail_wit_2 : rank_of_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rank_of_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_rank_of_entail_wit_2_split_goal_2.

Qed.

Lemma proof_of_rank_of_entail_wit_3_1_split_goal_1 : rank_of_entail_wit_3_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH15 as [Hleft Hright].
  unfold RankSearchState.
  split; [ | exact Hright ].
  intros k Hk.
  destruct (Z_lt_le_dec k lo) as [Hklo | Hklo].
  - apply Hleft. lia.
  - assert (Znth k vals_l 0 <= Znth mid vals_l 0) as Hle.
    { destruct (Z.eq_dec k mid) as [Heq | Hne].
      - subst k. lia.
      - assert (Znth k vals_l 0 < Znth mid vals_l 0) by (apply PreH9; lia).
        lia. }
    lia.
Qed.



Lemma proof_of_rank_of_entail_wit_3_1 : rank_of_entail_wit_3_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rank_of_entail_wit_3_1_split_goal_1.

Qed.

Lemma proof_of_rank_of_entail_wit_3_2_split_goal_1 : rank_of_entail_wit_3_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH15 as [Hleft Hright].
  unfold RankSearchState.
  split; [ exact Hleft | lia ].
Qed.



Lemma proof_of_rank_of_entail_wit_3_2 : rank_of_entail_wit_3_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_rank_of_entail_wit_3_2_split_goal_1.

Qed.

Lemma proof_of_rank_of_return_wit_1_split_goal_1 : rank_of_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (lo = hi) as Heq by lia.
  subst hi.
  pose proof (rank_search_pin__rank_binary_search vals_l nvals v lo
                PreH9 PreH10 PreH14 ltac:(lia)) as Hpin.
  destruct PreH14 as [Hleft Hright].
  unfold RankResult.
  split; [ lia | ].
  split.
  - replace (lo + 1 - 1) with lo by lia. exact Hpin.
  - intros k Hk. apply Hleft. lia.
Qed.

Lemma proof_of_rank_of_return_wit_1 : rank_of_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_rank_of_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hseg : forall (m : nat) (x lo hi : Z),
            hi - lo = Z.of_nat m ->
            Int64Array.seg_shape x lo hi
            |-- EX l, “ Zlength l = hi - lo ” && Int64Array.seg x lo hi l).
  { clear.
    induction m as [| m IH]; intros x lo hi Hm.
    - assert (hi = lo) as He by lia. subst hi.
      rewrite Int64Array.seg_shape_empty.
      Exists (@nil Z).
      rewrite Int64Array.seg_empty.
      split_pure_spatial.
      + cancel.
      + split_pures.
        * dump_pre_spatial. rewrite Zlength_nil. lia.
        * dump_pre_spatial. lia.
    - assert (lo < hi) as Hlt by lia.
      rewrite (Int64Array.seg_shape_unfold x lo hi Hlt).
      Intros local_a.
      sep_apply_l_atomic (IH x (lo + 1) hi).
      + dump_pre_spatial. lia.
      + Intros l.
        Exists (local_a :: l).
        rewrite (Int64Array.seg_unfold x lo hi l local_a).
        split_pure_spatial.
        * cancel.
        * split_pures. dump_pre_spatial. rewrite Zlength_cons. lia. }
  assert (Hfull : forall (x local_n : Z),
            0 <= local_n ->
            Int64Array.full_shape x local_n |-- EX l, “ Zlength l = local_n ” && Int64Array.full x local_n l).
  { clear - Hseg.
    intros x local_n Hn.
    sep_apply_l_atomic (Int64Array.full_shape_to_seg_shape x local_n).
    sep_apply_l_atomic (Hseg (Z.to_nat local_n) x 0 local_n).
    - dump_pre_spatial. lia.
    - Intros l.
      Exists l.
      sep_apply_l_atomic (Int64Array.seg_to_full x 0 local_n l).
      replace (x + 0 * sizeof ( INT64 )) with x by lia.
      replace (local_n - 0) with local_n by lia.
      split_pure_spatial.
      + cancel.
      + split_pures. dump_pre_spatial. lia. }
  sep_apply_l_atomic (Hfull c n).
  - dump_pre_spatial. lia.
  - Intros c_l.
    Exists c_l.
    split_pure_spatial.
    + do 8 cancel.
    + split_pures; dump_pre_spatial;
      try (intros ? ?; exfalso; lia);
      try lia;
      try assumption.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z.eq_dec k i) as [->|Hneq].
  - rewrite Znth_replace_Znth_Same by lia. pose proof (PreH5 i ltac:(lia)). lia.
  - rewrite Znth_replace_Znth_Diff by lia. specialize (PreH10 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (keyprefix_extend__key_and_vals_fill values c_l
           (replace_Znth i (Znth i values 0 - i) c_l) i).
  - lia.
  - exact PreH9.
  - unfold KeyAt. apply Znth_replace_Znth_Same. lia.
  - intros j Hj. apply Znth_replace_Znth_Diff; lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_3 : solver_entail_wit_2_split_goal_3.
Proof. LLM_pre_process ltac:(lia || int_auto). rewrite Zlength_replace_Znth. exact PreH8. Qed.





Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = n) by lia. subst i.
  assert (Hseg : forall (m : nat) (x lo hi : Z),
            hi - lo = Z.of_nat m ->
            IntArray.seg_shape x lo hi
            |-- EX l, “ Zlength l = hi - lo ” && IntArray.seg x lo hi l).
  { clear.
    induction m as [| m IH]; intros x lo hi Hm.
    - assert (hi = lo) as He by lia. subst hi.
      rewrite IntArray.seg_shape_empty.
      Exists (@nil Z).
      rewrite IntArray.seg_empty.
      split_pure_spatial.
      + cancel.
      + split_pures.
        * dump_pre_spatial. rewrite Zlength_nil. lia.
        * dump_pre_spatial. lia.
    - assert (lo < hi) as Hlt by lia.
      rewrite (IntArray.seg_shape_unfold x lo hi Hlt).
      Intros local_a.
      sep_apply_l_atomic (IH x (lo + 1) hi).
      + dump_pre_spatial. lia.
      + Intros l.
        Exists (local_a :: l).
        rewrite (IntArray.seg_unfold x lo hi l local_a).
        split_pure_spatial.
        * cancel.
        * split_pures. dump_pre_spatial. rewrite Zlength_cons. lia. }
  assert (Hfull : forall (x local_n : Z),
            0 <= local_n ->
            IntArray.full_shape x local_n |-- EX l, “ Zlength l = local_n ” && IntArray.full x local_n l).
  { clear - Hseg.
    intros x local_n Hn.
    sep_apply_l_atomic (IntArray.full_shape_to_seg_shape x local_n).
    sep_apply_l_atomic (Hseg (Z.to_nat local_n) x 0 local_n).
    - dump_pre_spatial. lia.
    - Intros l.
      Exists l.
      sep_apply_l_atomic (IntArray.seg_to_full x 0 local_n l).
      replace (x + 0 * sizeof ( INT )) with x by lia.
      replace (local_n - 0) with local_n by lia.
      split_pure_spatial.
      + cancel.
      + split_pures. dump_pre_spatial. lia. }
  sep_apply_l_atomic (Hfull vals (2 * n)).
  - dump_pre_spatial. lia.
  - Intros vals_l.
    Exists c_l vals_l.
    split_pure_spatial.
    + do 8 cancel.
    + split_pures; dump_pre_spatial;
      try (intros ? ?; exfalso; lia);
      try lia;
      try assumption.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH12 i ltac:(lia)) as Hi.
  destruct (Z.eq_dec k (2*i+1)) as [Heq|Hneq];
  destruct (Z.eq_dec k (2*i)) as [Heq2|Hneq2]; try lia; try subst k;
  repeat first [rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia)
               |rewrite Znth_replace_Znth_Diff by (repeat rewrite Zlength_replace_Znth; lia)];
  try lia.
  apply PreH14. lia.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply (valsraw_extend__key_and_vals_fill values vals_l
           (replace_Znth (2 * i + 1) (Znth i c_l 0 + 1)
              (replace_Znth (2 * i) (Znth i c_l 0) vals_l)) i).
  - lia.
  - exact PreH13.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Same by lia.
    apply PreH11. lia.
  - rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    rewrite (PreH11 i ltac:(lia)). reflexivity.
  - intros j Hj.
    rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Diff by lia.
    reflexivity.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_3 : solver_entail_wit_4_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 rewrite !Zlength_replace_Znth; exact PreH10.
Qed.





Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH14. lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_2 : solver_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace n with i by lia. exact PreH13.
Qed.

Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst nvals.
  Exists c_l vals_l l1 l1.
  assert (HL : Zlength l1 = 2 * n)
    by (rewrite <- (perm_Zlength__dedup_scan _ _ PreH1); exact PreH9).
  assert (Hrange : forall k, 0 <= k < 2 * n ->
                   -2000000000 <= Znth k l1 0 <= 2000000000).
  { intros k Hk.
    apply (perm_range_bound__dedup_scan vals_l l1 (-2000000000) 2000000000 PreH1).
    - intros k0 Hk0. apply PreH13. lia.
    - lia. }
  assert (HD : DedupState l1 l1 0 0).
  { unfold DedupState. split; [| split; [| split; [| split]]].
    - intros p q Hp Hpq Hq. lia.
    - intros p Hp. exfalso. lia.
    - intros q Hq. exfalso. lia.
    - intros Hs. exfalso. lia.
    - intros p Hp. reflexivity. }
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
    try solve [ assumption | lia | auto ].
Qed.

Lemma proof_of_solver_entail_wit_7_1 : solver_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst nvals.
  Exists c_l raw_l sorted_l (replace_Znth uniq (Znth i cur_l 0) cur_l).
  assert (HZ : Zlength (replace_Znth uniq (Znth i cur_l 0) cur_l) = 2 * n)
    by (rewrite Zlength_replace_Znth; exact PreH11).
  assert (Hrange : forall k, 0 <= k < 2 * n ->
      -2000000000 <= Znth k (replace_Znth uniq (Znth i cur_l 0) cur_l) 0 <= 2000000000).
  { intros k Hk. destruct (Z.eq_dec k uniq) as [He | He].
    - subst k. rewrite Znth_replace_Znth_Same by lia. apply PreH18. lia.
    - rewrite Znth_replace_Znth_Diff by lia. apply PreH18. lia. }
  assert (Htail : forall p, uniq + 1 <= p < 2 * n ->
      Znth p (replace_Znth uniq (Znth i cur_l 0) cur_l) 0 = Znth p sorted_l 0).
  { intros p Hp. rewrite Znth_replace_Znth_Diff by lia. apply PreH22. lia. }
  assert (HD : DedupState sorted_l (replace_Znth uniq (Znth i cur_l 0) cur_l)
                 (uniq + 1) (i + 1)).
  { apply dedup_keep_step__dedup_scan; try lia.
    - exact PreH16.
    - intros p Hp. apply PreH22. lia.
    - exact PreH23. }
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
    try solve [ assumption | lia | auto ].
Qed.

Lemma proof_of_solver_entail_wit_7_2 : solver_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst nvals.
  Exists c_l raw_l sorted_l (replace_Znth uniq (Znth i cur_l 0) cur_l).
  assert (HZ : Zlength (replace_Znth uniq (Znth i cur_l 0) cur_l) = 2 * n)
    by (rewrite Zlength_replace_Znth; exact PreH12).
  assert (Hrange : forall k, 0 <= k < 2 * n ->
      -2000000000 <= Znth k (replace_Znth uniq (Znth i cur_l 0) cur_l) 0 <= 2000000000).
  { intros k Hk. destruct (Z.eq_dec k uniq) as [He | He].
    - subst k. rewrite Znth_replace_Znth_Same by lia. apply PreH19. lia.
    - rewrite Znth_replace_Znth_Diff by lia. apply PreH19. lia. }
  assert (Htail : forall p, uniq + 1 <= p < 2 * n ->
      Znth p (replace_Znth uniq (Znth i cur_l 0) cur_l) 0 = Znth p sorted_l 0).
  { intros p Hp. rewrite Znth_replace_Znth_Diff by lia. apply PreH23. lia. }
  assert (HD : DedupState sorted_l (replace_Znth uniq (Znth i cur_l 0) cur_l)
                 (uniq + 1) (i + 1)).
  { apply dedup_keep_step__dedup_scan; try lia.
    - exact PreH17.
    - intros p Hp. apply PreH23. lia.
    - exact PreH24. }
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
    try solve [ assumption | lia | auto ].
Qed.

Lemma proof_of_solver_entail_wit_7_3 : solver_entail_wit_7_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst nvals.
  Exists c_l raw_l sorted_l cur_l.
  assert (HD : DedupState sorted_l cur_l uniq (i + 1)).
  { apply dedup_skip_step__dedup_scan; try lia.
    - intros p Hp. apply PreH23. lia.
    - exact PreH24. }
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial;
    try solve [ assumption | lia | auto ].
Qed.

Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hseg : forall (m : nat) (x lo hi : Z),
                   hi - lo = Z.of_nat m ->
                   IntArray.seg_shape x lo hi
                   |-- EX l, “ Zlength l = hi - lo ” && IntArray.seg x lo hi l).
  { clear. intros m. induction m; intros x lo hi Hm.
    - assert (hi = lo) as He by lia. subst hi.
      rewrite IntArray.seg_shape_empty.
      Exists (@nil Z).
      rewrite IntArray.seg_empty.
      split_pure_spatial.
      + cancel.
      + split_pures.
        * dump_pre_spatial. rewrite Zlength_nil. lia.
        * dump_pre_spatial. lia.
    - assert (lo < hi) as Hlt by lia.
      rewrite (IntArray.seg_shape_unfold x lo hi Hlt).
      Intros local_a.
      sep_apply (IHm x (lo + 1) hi ltac:(lia)).
      Intros l.
      Exists (local_a :: l).
      rewrite IntArray.seg_unfold.
      split_pure_spatial.
      + cancel.
      + split_pures. dump_pre_spatial. rewrite Zlength_cons. lia. }
  assert (Hsplit : forall (x local_n m : Z),
                     0 <= local_n <= m ->
                     IntArray.full_shape x m
                     |-- EX l, “ Zlength l = local_n ”
                               && IntArray.full x local_n l ** IntArray.seg_shape x local_n m).
  { clear - Hseg. intros x local_n m Hnm.
    sep_apply (IntArray.full_shape_split_to_seg_shape x local_n m Hnm).
    sep_apply (Hseg (Z.to_nat local_n) x 0 local_n ltac:(lia)).
    Intros l.
    Exists l.
    change (IntArray.full x local_n l) with (IntArray.seg x 0 local_n l).
    split_pure_spatial.
    - cancel.
    - split_pures. dump_pre_spatial. lia. }
  assert (i = 2 * n) as Hi by lia.
  subst i.
  assert (1 <= uniq) as Huniq.
  { unfold DedupState in PreH22.
    destruct PreH22 as [_ [_ [_ [Hne _]]]].
    destruct (Hne ltac:(lia)) as [Hu _]. lia. }
  assert (CompressedKeys values cur_l uniq) as Hck.
  { apply (dedup_to_compressed__compressed_keys values raw_l sorted_l cur_l n uniq (2 * n));
    try assumption; try lia. }
  sep_apply (Hsplit bit0 (uniq + 1) (2 * n + 1) ltac:(lia)).
  Intros bit0_l.
  sep_apply (Hsplit bit1 (uniq + 1) (2 * n + 1) ltac:(lia)).
  Intros bit1_l.
  sep_apply (Hsplit bitX (uniq + 1) (2 * n + 1) ltac:(lia)).
  Intros bitX_l.
  Exists c_l cur_l bit0_l bit1_l bitX_l.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; first [ assumption | lia ].
Qed.

Lemma proof_of_solver_entail_wit_9_split_goal_1 : solver_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_9_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_10_split_goal_2 : solver_entail_wit_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_solver_entail_wit_10_split_goal_3 : solver_entail_wit_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_solver_entail_wit_10_split_goal_4 : solver_entail_wit_10_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth. lia.
Qed.

Lemma proof_of_solver_entail_wit_10_split_goal_1 : solver_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).

  repeat rewrite Znth_replace_Znth_Same by lia.
  destruct (Z.eq_dec k i) as [-> | Hne].
  - repeat rewrite Znth_replace_Znth_Same by lia. auto.
  - repeat rewrite Znth_replace_Znth_Diff by lia. apply PreH20. lia.
Qed.

Lemma proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_10_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_10_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_10_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_10_split_goal_4.
Qed.

Lemma proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hrec : forall (nn : nat) (xx lo hi : Z),
      store_undef_array_rec (fun p j => EX local_a, StoreIntAsElement.storeA p j local_a) xx lo hi nn
      |-- EX l : list Z, “ Zlength l = Z.of_nat nn ” && store_array_rec StoreIntAsElement.storeA xx lo hi l).
  { clear. induction nn as [| nn IHnn]; intros xx lo hi; simpl.
    - Intros_p Hlo. Exists (@nil Z). simpl.
      split_pure_spatial.
      + cancel.
      + split_pures; dump_pre_spatial; auto.
    - Intros local_a. sep_apply IHnn. Intros l. Exists (local_a :: l). simpl.
      split_pure_spatial.
      + cancel.
      + split_pures. dump_pre_spatial. rewrite Zlength_cons. lia. }
  assert (Hfull : forall (xx nn : Z), 0 <= nn ->
      IntArray.full_shape xx nn |-- EX l : list Z, “ Zlength l = nn ” && IntArray.full xx nn l).
  { intros xx nn Hnn.
    unfold IntArray.full_shape, IntArray.full, store_undef_array, store_array.
    sep_apply Hrec. Intros l. Exists l.
    unfold StoreIntAsElement.storeA.
    split_pure_spatial.
    - cancel.
    - split_pures. dump_pre_spatial. lia. }
  assert (Hs0 : forall k, 0 <= k <= nvals -> Znth k bit0_l 0 = MaxBitNeg).
  { intros k Hk. unfold MaxBitNeg.
    destruct (PreH20 k ltac:(lia)) as [[Hb0 Hb1] HbX]. exact Hb0. }
  assert (Hs1 : forall k, 0 <= k <= nvals -> Znth k bit1_l 0 = MaxBitNeg).
  { intros k Hk. unfold MaxBitNeg.
    destruct (PreH20 k ltac:(lia)) as [[Hb0 Hb1] HbX]. exact Hb1. }
  assert (HsX : forall k, 0 <= k <= nvals -> Znth k bitX_l 0 = MaxBitNeg).
  { intros k Hk. unfold MaxBitNeg.
    destruct (PreH20 k ltac:(lia)) as [[Hb0 Hb1] HbX]. exact HbX. }
  sep_apply (Hfull dp0 n ltac:(lia)).
  Intros dp0_l.
  Exists c_l vals_l dp0_l bit0_l bit1_l bitX_l bit0_l bit1_l bitX_l.
  split_pure_spatial.
  - repeat progress cancel.
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try lia.
    + intros k3 Hk3.
      rewrite (Hs0 k3 ltac:(lia)), (Hs1 k3 ltac:(lia)), (HsX k3 ltac:(lia)).
      unfold MaxBitNeg. lia.
    + apply maxbit_rep_sentinel__bit_clear_loop;
        [ lia | lia | exact Hs0 | intros t Ht; apply Hs0; lia ].
    + apply maxbit_rep_sentinel__bit_clear_loop;
        [ lia | lia | exact Hs1 | intros t Ht; apply Hs1; lia ].
    + apply maxbit_rep_sentinel__bit_clear_loop;
        [ lia | lia | exact HsX | intros t Ht; apply HsX; lia ].
    + intros r Hr.
      rewrite (Hs0 r ltac:(lia)), (Hs1 r ltac:(lia)), (HsX r ltac:(lia)).
      unfold MaxBitNeg. lia.
    + apply dp0_prefix_zero__bit_clear_loop. lia.
    + apply bit0_model_sentinel__bit_clear_loop;
        [ lia | lia | intros r Hr; apply Hs0; lia ].
    + apply bit1_model_sentinel__bit_clear_loop;
        [ lia | lia | intros r Hr; apply Hs1; lia ].
    + apply bit0_model_sentinel__bit_clear_loop;
        [ lia | lia | intros r Hr; apply HsX; lia ].
    + apply clamped_prefix_max_zero__bit_clear_loop. lia.
    + apply clamped_best1_zero__bit_clear_loop. lia.
    + apply clamped_prefix_max_zero__bit_clear_loop. lia.
Qed.
