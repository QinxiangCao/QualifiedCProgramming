From Stdlib Require Import ZArith List Bool Lia Sorting.Permutation Sorting.Sorted.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14636 Require Import p14636_lib p14636_greedy.
Import ListNotations.
Local Open Scope Z_scope.

Lemma sale_value_by_index : forall a n i j,
  Zlength a = n -> decreasing a ->
  0 <= i <= j -> j < n ->
  Znth j a 0 <= Znth i a 0.
Proof.
  intros a n i j Ha Hdec Hij Hj.
  destruct (Z.eq_dec i j) as [-> | Hne]; [lia|].
  apply sale_decreasing_indexed; try assumption; lia.
Qed.

Lemma sale_order_same_price_by_index : forall a w n i j,
  Zlength a = n -> decreasing a ->
  0 <= i < n -> 0 <= j < n ->
  Znth i w 0 = Znth j w 0 ->
  Znth i w 0 = 1 \/ Znth i w 0 = 2 ->
  (sale_before a w i j <-> i < j).
Proof.
  intros a w n i j Ha Hdec Hi Hj Hprice HpriceDomain.
  unfold sale_before. rewrite <- Hprice.
  destruct HpriceDomain as [Hp | Hp]; rewrite Hp; split; intro H.
  - destruct (Z_lt_ge_dec i j) as [Hlt | Hge]; [exact Hlt|].
    pose proof (sale_value_by_index a n j i Ha Hdec ltac:(lia) ltac:(lia)). lia.
  - pose proof (sale_value_by_index a n i j Ha Hdec ltac:(lia) ltac:(lia)). lia.
  - destruct (Z_lt_ge_dec i j) as [Hlt | Hge]; [exact Hlt|].
    pose proof (sale_value_by_index a n j i Ha Hdec ltac:(lia) ltac:(lia)). lia.
  - pose proof (sale_value_by_index a n i j Ha Hdec ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma sale_pivot_prefix_members : forall a w n prefix pivot suffix k,
  Zlength a = n -> decreasing a ->
  (forall i, 0 <= i < n -> 1 <= Znth i a 0 <= 1000000000) ->
  (forall i, 0 <= i < n -> Znth i w 0 = 1 \/ Znth i w 0 = 2) ->
  Permutation (prefix ++ pivot :: suffix) (Zrange 0 n) ->
  sale_ordered_indices a w (prefix ++ pivot :: suffix) ->
  Znth pivot w 0 = 2 ->
  (In k prefix <->
   0 <= k < n /\ ((Znth k w 0 = 2 /\ k < pivot) \/
                  (Znth k w 0 = 1 /\ Znth pivot a 0 < 2 * Znth k a 0))).
Proof.
  intros a w n prefix pivot suffix k Ha Hdec Hvalues Hprices Hperm Hsorted Hp.
  assert (Hpivot : 0 <= pivot < n).
  { apply (proj1 (sale_order_indices_iff _ _ _ Hperm)).
    apply in_app_iff. right. left. reflexivity. }
  pose proof (sale_ordered_indices_strong _ _ _ Hsorted) as Hs.
  destruct (sale_sorted_append_parts _ prefix (pivot :: suffix) Hs)
    as [_ [Hafter Hbefore]].
  split.
  - intro Hin.
    assert (Hk : 0 <= k < n).
    { apply (proj1 (sale_order_indices_iff _ _ _ Hperm)).
      apply in_app_iff. left. exact Hin. }
    pose proof (Hbefore k pivot Hin ltac:(left; reflexivity)) as Hpre.
    split; [exact Hk|].
    destruct (Hprices k Hk) as [Hone | Htwo].
    + right. split; [exact Hone|].
      apply (proj1 (sale_one_precedes_two a w k pivot Hone Hp ltac:(pose proof (Hvalues k Hk); lia))).
      exact Hpre.
    + left. split; [exact Htwo|].
      apply (proj1 (sale_order_same_price_by_index a w n k pivot
        Ha Hdec Hk Hpivot ltac:(lia) ltac:(right; exact Htwo))). exact Hpre.
  - intros [Hk Hcase].
    assert (Hneq : k <> pivot) by (intro Heq; subst k; destruct Hcase as [[_ H]|[H _]]; lia).
    assert (Hpre : sale_before a w k pivot).
    { destruct Hcase as [[Htwo Hlt] | [Hone Hvalue]].
      - apply (proj2 (sale_order_same_price_by_index a w n k pivot
          Ha Hdec Hk Hpivot ltac:(lia) ltac:(right; exact Htwo))). exact Hlt.
      - apply (proj2 (sale_one_precedes_two a w k pivot Hone Hp
          ltac:(pose proof (Hvalues k Hk); lia))). exact Hvalue. }
    apply (proj2 (sale_order_indices_iff _ _ _ Hperm)) in Hk.
    apply in_app_iff in Hk. destruct Hk as [Hin | [Heq | Hpost]];
      [exact Hin | congruence |].
    inversion Hafter as [|x xs _ Hforall]; subst x xs.
    exfalso. eapply (sale_before_antisym__count_semantics a w n k pivot).
    + apply (proj1 (sale_order_indices_iff _ _ _ Hperm)).
      apply in_app_iff. right. right. exact Hpost.
    + exact Hpivot.
    + exact Hneq.
    + exact Hvalues.
    + exact Hprices.
    + split; [exact Hpre | exact ((proj1 (Forall_forall _ _) Hforall) k Hpost)].
Qed.

Definition sale_prefixed_pair_indices (w : list Z) (i j : Z) : list Z :=
  Zrange 0 i ++ filter (fun k => Znth k w 0 =? 1) (Zrange (i + 1) j) ++ [j].

Lemma sale_prefixed_pair_nodup : forall w i j,
  i < j -> NoDup (sale_prefixed_pair_indices w i j).
Proof.
  intros w i j Hij. unfold sale_prefixed_pair_indices. apply NoDup_app.
  - apply NoDup_Zrange.
  - apply NoDup_app.
    + apply NoDup_filter. apply NoDup_Zrange.
    + constructor; [intro H; exact H|constructor].
    + intros x Hx [Hxj | []]. subst x.
      apply filter_In in Hx as [Hx _]. apply <- In_Zrange in Hx. lia.
  - intros x Hx Hin. apply <- In_Zrange in Hx.
    apply in_app_iff in Hin. destruct Hin as [Hmid | [Heq | []]].
    + apply filter_In in Hmid as [Hmid _]. apply <- In_Zrange in Hmid. lia.
    + lia.
Qed.

Lemma sale_pivot_prefix_equals_pair : forall a w n prefix i suffix j,
  Zlength a = n -> decreasing a ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  Permutation (prefix ++ i :: suffix) (Zrange 0 n) ->
  sale_ordered_indices a w (prefix ++ i :: suffix) ->
  0 <= i < j -> j < n ->
  Znth i w 0 = 2 -> Znth j w 0 = 1 ->
  Znth i a 0 < 2 * Znth j a 0 ->
  (forall k, In k prefix -> Znth k w 0 = 1 -> k <= j) ->
  Permutation prefix (sale_prefixed_pair_indices w i j).
Proof.
  intros a w n prefix i suffix j Ha Hdec Hval Hprice Hperm Hsorted Hij Hj
    Htwo Hone Hdensity Hlargest.
  apply NoDup_Permutation.
  - eapply NoDup_app_remove_r with (l' := i :: suffix).
    eapply Permutation_NoDup; [apply Permutation_sym; exact Hperm | apply NoDup_Zrange].
  - apply sale_prefixed_pair_nodup. lia.
  - intro k.
    pose proof (sale_pivot_prefix_members a w n prefix i suffix k
      Ha Hdec Hval Hprice Hperm Hsorted Htwo) as Hmem.
    unfold sale_prefixed_pair_indices.
    rewrite !in_app_iff, filter_In, <- !In_Zrange, Z.eqb_eq.
    split.
    + intro Hk.
      destruct (proj1 Hmem Hk) as [Hvalid [[HKtwo Hlt] | [HKone Hvalue]]].
      * left. lia.
      * pose proof (Hlargest k Hk HKone) as Hkj.
        destruct (Z_lt_ge_dec k i) as [Hki | Hki]; [left; lia|].
        assert (Hne : k <> i) by (intro Heq; subst k; lia).
        right. destruct (Z.eq_dec k j) as [-> | Hne']; [right; left; reflexivity|].
        left. split; [lia|exact HKone].
    + intro Hcase. apply Hmem.
      destruct Hcase as [Hleft | [[Hmid HKone] | [Hlast | []]]].
      * assert (Hvalid : 0 <= k < n) by lia.
        split; [exact Hvalid|].
        destruct (Hprice k Hvalid) as [HKone | HKtwo].
        -- right. split; [exact HKone|].
           pose proof (sale_value_by_index a n k i Ha Hdec ltac:(lia) ltac:(lia)).
           pose proof (Hval i ltac:(lia)). lia.
        -- left. split; [exact HKtwo|lia].
      * split; [lia|]. right. split; [exact HKone|].
        pose proof (sale_value_by_index a n k j Ha Hdec ltac:(lia) ltac:(lia)). lia.
      * subst k. split; [lia|]. right. split; assumption.
Qed.

Lemma sale_tail_bonus_bounds : forall a w suffix,
  StronglySorted (sale_before a w) suffix ->
  (forall i, In i suffix -> 0 <= Znth i a 0) ->
  let bonus := sale_total (fun k => Znth k a 0)
    (firstn 1 (filter (fun k => Znth k w 0 =? 1) suffix)) in
  0 <= bonus /\
  (forall k, In k suffix -> Znth k w 0 = 1 -> Znth k a 0 <= bonus) /\
  (bonus = 0 \/ exists k, In k suffix /\ Znth k w 0 = 1 /\ bonus = Znth k a 0).
Proof.
  intros a w suffix Hsorted Hval. cbv zeta.
  destruct (sale_first_one_is_largest a w suffix Hsorted)
    as [[Hempty Hnone] | [first [Hhead [Hfirst [Hprice Hmax]]]]].
  - rewrite Hempty, sale_total_nil. repeat split; try lia.
    + intros k Hk Hkp. exfalso. exact (Hnone k Hk Hkp).
  - rewrite Hhead, sale_total_cons, sale_total_nil, Z.add_0_r.
    split; [apply Hval; exact Hfirst|].
    split.
    + intros k Hk Hkp. destruct (Z.eq_dec k first) as [-> | Hne]; [lia|].
      apply (sale_same_price_value_order a w first k).
      * left. exact Hprice.
      * lia.
      * exact (Hmax k Hk Hkp Hne).
    + right. exists first. tauto.
Qed.

Definition sale_bad_pair_pattern (a w : list Z) (m n i j : Z) : Prop :=
  0 <= i < j /\ j < n /\ Znth i w 0 = 2 /\ Znth j w 0 = 1 /\
  Znth j a 0 < Znth i a 0 /\ Znth i a 0 < 2 * Znth j a 0 /\
  (forall k, j < k < n -> Znth k w 0 = 1 -> Znth k a 0 < Znth i a 0 - Znth j a 0) /\
  sale_total (fun k => Znth k w 0) (sale_prefixed_pair_indices w i j) = m - 1.

Lemma sale_bad_pair_at_order : forall a w n m order i j,
  Zlength a = n -> decreasing a ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  Permutation order (Zrange 0 n) ->
  sale_ordered_indices a w order ->
  sale_bad_pair_pattern a w m n i j ->
  exists prefix suffix, sale_critical_cut a w order m prefix i suffix j.
Proof.
  intros a w n m order i j Ha Hdec Hval Hprice Hperm Hord Hpair.
  assert (Hindex : forall k, In k order <-> 0 <= k < n)
    by (intro k; exact (sale_order_indices_iff _ _ _ Hperm)).
    unfold sale_bad_pair_pattern in Hpair.
    destruct Hpair as [Hij [Hj [Htwo [Hone [Hlt [Hdensity [Hlate Hbudget]]]]]]].
    assert (HiIn : In i order) by (apply Hindex; lia).
    destruct (in_split _ _ HiIn) as [prefix [suffix Hsplit]].
    subst order.
    pose proof (sale_ordered_indices_strong _ _ _ Hord) as Hstrong.
    destruct (sale_sorted_append_parts _ prefix (i :: suffix) Hstrong)
      as [_ [Hafter _]].
    assert (Hmem : forall k, In k prefix <->
      0 <= k < n /\ ((Znth k w 0 = 2 /\ k < i) \/
                     (Znth k w 0 = 1 /\ Znth i a 0 < 2 * Znth k a 0))).
    { intro k. exact (sale_pivot_prefix_members a w n prefix i suffix k
        Ha Hdec Hval Hprice Hperm Hord Htwo). }
    assert (HjIn : In j prefix).
    { apply Hmem. split; [lia|]. right. tauto. }
    assert (Hlast : forall k, In k prefix -> Znth k w 0 = 1 -> k <= j).
    { intros k Hk Hkp.
      apply Hmem in Hk. destruct Hk as [Hkb [[Htwo' _] | [_ Hd]]]; [lia|].
      destruct (Z_le_gt_dec k j) as [Hle | Hgt]; [exact Hle|].
      pose proof (Hlate k ltac:(lia) Hkp). lia. }
    assert (HlastOrder : forall k, In k prefix -> Znth k w 0 = 1 -> k <> j -> sale_before a w k j).
    { intros k Hk Hkp Hne.
      pose proof (Hlast k Hk Hkp) as Hkj.
      pose proof (proj1 (Hmem k) Hk) as [Hvalid _].
      apply (proj2 (sale_order_same_price_by_index a w n k j
        Ha Hdec Hvalid ltac:(lia) ltac:(lia) ltac:(left; exact Hkp))). lia. }
    assert (Hcost : sale_total (fun k => Znth k w 0) prefix = m - 1).
    { rewrite <- Hbudget. apply sale_total_permutation.
      exact (sale_pivot_prefix_equals_pair a w n prefix i suffix j Ha Hdec Hval Hprice
        Hperm Hord Hij Hj Htwo Hone Hdensity Hlast). }
    assert (HnoDup : NoDup (prefix ++ i :: suffix)).
    { eapply Permutation_NoDup; [apply Permutation_sym; exact Hperm|apply NoDup_Zrange]. }
    assert (HpostStrict : forall k, In k (i :: suffix) -> Znth k w 0 = 1 ->
      Znth k a 0 < Znth i a 0 - Znth j a 0).
    { intros k Hk Hkp.
      assert (Hvalid : 0 <= k < n) by (apply Hindex, in_app_iff; right; exact Hk).
      apply Hlate; [|exact Hkp]. split; [|lia].
      destruct (Z_lt_ge_dec j k) as [Hyes | Hno]; [exact Hyes|].
      assert (Hkpre : In k prefix).
      { apply Hmem. split; [exact Hvalid|]. right. split; [exact Hkp|].
        pose proof (sale_value_by_index a n k j Ha Hdec ltac:(lia) Hj). lia. }
      exfalso.
      destruct (in_split _ _ Hkpre) as [x [y Hsplit]].
      rewrite Hsplit, <- app_assoc in HnoDup.
      apply (NoDup_remove_2 x (y ++ i :: suffix) k HnoDup).
      apply in_app_iff. right. apply in_app_iff. right. exact Hk. }
    assert (HpostVal : forall k, In k (i :: suffix) -> 0 <= Znth k a 0).
    { intros k Hk.
      assert (Hvalid : 0 <= k < n) by (apply Hindex, in_app_iff; right; exact Hk).
      pose proof (Hval k Hvalid). lia. }
    pose proof (sale_tail_bonus_bounds a w (i :: suffix) Hafter HpostVal)
      as [_ [_ Hbonus]].
    exists prefix, suffix.
    unfold sale_critical_cut. repeat split; try assumption.
    destruct Hbonus as [Hnil | [k [Hk [Hkp Hvalue]]]]; [lia|].
    pose proof (HpostStrict k Hk Hkp). lia.
Qed.

Lemma sale_sorted_bad_pair_exact : forall a w n m,
  Zlength a = n -> Zlength w = n ->
  0 <= n -> n <= 5000 -> 0 <= m -> decreasing a ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  (~ sale_good a w m <-> exists i j, sale_bad_pair_pattern a w m n i j).
Proof.
  intros a w n m Ha Hw Hn0 Hn Hm Hdec Hval Hprice.
  destruct (sale_density_order_exists__count_semantics a w n Hn0 Hn
    Ha Hw Hval Hprice) as [order [Hperm Hord]].
  pose proof (sale_good_or_critical_cut a w n m order Ha Hw Hval Hprice Hm
    Hperm Hord) as Hcut.
  assert (Hindex : forall k, In k order <-> 0 <= k < n)
    by (intro k; exact (sale_order_indices_iff _ _ _ Hperm)).
  split.
  - intro Hbad.
    destruct (proj1 Hcut Hbad) as [prefix [i [suffix [j Hdesc]]]].
    destruct Hdesc as [Hsplit [Htwo [Hcost [HjIn [Hone [Hlast Hgain]]]]]].
    subst order.
    assert (Hi : 0 <= i < n).
    { apply Hindex. apply in_app_iff. right. left. reflexivity. }
    assert (Hj : 0 <= j < n).
    { apply Hindex. apply in_app_iff. left. exact HjIn. }
    pose proof (sale_ordered_indices_strong _ _ _ Hord) as Hstrong.
    destruct (sale_sorted_append_parts _ prefix (i :: suffix) Hstrong)
      as [_ [Hafter Hbefore]].
    assert (HpostVal : forall k, In k (i :: suffix) -> 0 <= Znth k a 0).
    { intros k Hk. assert (Hb : 0 <= k < n)
        by (apply Hindex, in_app_iff; right; exact Hk).
      pose proof (Hval k Hb). lia. }
    pose proof (sale_tail_bonus_bounds a w (i :: suffix) Hafter HpostVal)
      as [Hbonus [Hupper _]].
    assert (Hlt : Znth j a 0 < Znth i a 0) by lia.
    assert (Hij : i < j).
    { destruct (Z_lt_ge_dec i j) as [Hyes | Hno]; [exact Hyes|].
      pose proof (sale_value_by_index a n j i Ha Hdec ltac:(lia) ltac:(lia)). lia. }
    assert (Hdensity : Znth i a 0 < 2 * Znth j a 0).
    { apply (proj1 (sale_one_precedes_two a w j i Hone Htwo
        ltac:(pose proof (Hval j Hj); lia))).
      apply Hbefore; [exact HjIn|left; reflexivity]. }
    assert (HlastIndex : forall k, In k prefix -> Znth k w 0 = 1 -> k <= j).
    { intros k Hk Hkone. assert (Hvalid : 0 <= k < n)
        by (apply Hindex, in_app_iff; left; exact Hk).
      destruct (Z.eq_dec k j) as [-> | Hne]; [lia|].
      pose proof (proj1 (sale_order_same_price_by_index a w n k j
        Ha Hdec Hvalid Hj ltac:(lia) ltac:(left; exact Hkone))
        (Hlast k Hk Hkone Hne)). lia. }
    exists i, j. unfold sale_bad_pair_pattern.
    split; [lia|]. split; [lia|]. split; [exact Htwo|]. split; [exact Hone|].
    split; [exact Hlt|]. split; [exact Hdensity|]. split.
    + intros k Hright Hkp.
      assert (Hin : In k (prefix ++ i :: suffix)) by (apply Hindex; lia).
      apply in_app_iff in Hin. destruct Hin as [Hpre | Hpost].
      * pose proof (HlastIndex k Hpre Hkp). lia.
      * pose proof (Hupper k Hpost Hkp). lia.
    + rewrite <- Hcost. symmetry. apply sale_total_permutation.
      apply (sale_pivot_prefix_equals_pair a w n prefix i suffix j
        Ha Hdec Hval Hprice Hperm Hord ltac:(lia) ltac:(lia) Htwo Hone Hdensity HlastIndex).
  - intros [i [j Hpair]].
    destruct (sale_bad_pair_at_order a w n m order i j Ha Hdec Hval Hprice
      Hperm Hord Hpair) as [prefix [suffix Hdesc]].
    apply Hcut. exists prefix, i, suffix, j. exact Hdesc.
Qed.

Lemma sale_fixed_cost_cut_unique : forall price p q i j xs ys,
  p ++ i :: xs = q ++ j :: ys ->
  sale_price_domain price (p ++ i :: xs) ->
  sale_total price p = sale_total price q ->
  p = q /\ i = j /\ xs = ys.
Proof.
  intros price p. induction p as [|x p IH]; intros [|y q] i j xs ys Heq Hdomain Hcost.
  - cbn in Heq. injection Heq as Hij Htails. subst. auto.
  - assert (Hhead : 0 < price y).
    { rewrite Heq in Hdomain. destruct (Hdomain y ltac:(left; reflexivity)); lia. }
    assert (Hq0 : 0 <= sale_total price q).
    { rewrite Heq in Hdomain. apply sale_total_nonneg. intros k Hk.
      destruct (Hdomain k ltac:(right; apply in_app_iff; left; exact Hk)); lia. }
    rewrite sale_total_nil, sale_total_cons in Hcost. lia.
  - assert (Hhead : 0 < price x)
      by (destruct (Hdomain x ltac:(left; reflexivity)); lia).
    assert (Hp0 : 0 <= sale_total price p).
    { apply sale_total_nonneg. intros k Hk.
      destruct (Hdomain k ltac:(right; apply in_app_iff; left; exact Hk)); lia. }
    rewrite sale_total_nil, sale_total_cons in Hcost. lia.
  - cbn [app] in Heq. injection Heq as Hxy Htail. subst y.
    assert (Htd : sale_price_domain price (p ++ i :: xs))
      by (intros k Hk; apply Hdomain; right; exact Hk).
    rewrite !sale_total_cons in Hcost.
    destruct (IH q i j xs ys Htail Htd ltac:(lia)) as [Hp [Hij Hxs]].
    subst. auto.
Qed.

Lemma sale_bad_pair_unique : forall a w n m i j i' j',
  Zlength a = n -> Zlength w = n -> 0 <= n -> n <= 5000 -> decreasing a ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  sale_bad_pair_pattern a w m n i j ->
  sale_bad_pair_pattern a w m n i' j' -> i = i' /\ j = j'.
Proof.
  intros a w n m i j i' j' Ha Hw Hn0 Hn Hdec Hvalues Hprices Hleft Hright.
  destruct (sale_density_order_exists__count_semantics _ _ _ Hn0 Hn
    Ha Hw Hvalues Hprices) as [order [Hperm Hord]].
  destruct (sale_bad_pair_at_order a w n m order i j Ha Hdec Hvalues Hprices
    Hperm Hord Hleft) as [prefix [suffix Hcut]].
  destruct (sale_bad_pair_at_order a w n m order i' j' Ha Hdec Hvalues Hprices
    Hperm Hord Hright) as [prefix' [suffix' Hcut']].
  destruct Hcut as [Horder [Htwo [Hcost [Hj [HjOne [Hlast _]]]]]].
  destruct Hcut' as [Horder' [Htwo' [Hcost' [Hj' [Hj'One [Hlast' _]]]]]].
  assert (Hprice : sale_price_domain (fun k => Znth k w 0) (prefix ++ i :: suffix)).
  { intros k Hk. apply Hprices. apply (proj1 (sale_order_indices_iff _ _ _ Hperm)).
    rewrite Horder. exact Hk. }
  assert (Hsame : prefix ++ i :: suffix = prefix' ++ i' :: suffix') by congruence.
  destruct (sale_fixed_cost_cut_unique (fun k => Znth k w 0)
      prefix prefix' i i' suffix suffix' Hsame Hprice ltac:(lia))
    as [Hpre [Hi Hsuf]].
  subst prefix' i' suffix'. split; [reflexivity|].
  destruct (Z.eq_dec j j') as [Heq | Hne]; [exact Heq|].
  exfalso.
  assert (Hbound : forall k, In k prefix -> 0 <= k < n).
  { intros k Hk. apply (proj1 (sale_order_indices_iff _ _ _ Hperm)).
    rewrite Horder. apply in_app_iff. left. exact Hk. }
  apply (sale_before_antisym__count_semantics a w n j j'
    (Hbound j Hj) (Hbound j' Hj') Hne Hvalues Hprices).
  split; [exact (Hlast' j Hj HjOne Hne)|exact (Hlast j' Hj' Hj'One ltac:(congruence))].
Qed.

Lemma sale_filter_known_bits : forall (A : Type) (f : A -> bool) l (keep : bool),
  (forall x, In x l -> f x = keep) ->
  filter f l = if keep then l else [].
Proof.
  intros A f l keep. induction l as [|x t IH]; intro H.
  - destruct keep; reflexivity.
  - cbn [filter].
    rewrite (H x ltac:(left; reflexivity)), IH.
    + destruct keep; reflexivity.
    + intros y Hy. apply H. right. exact Hy.
Qed.

Lemma sale_sorted_threshold_partition : forall a threshold,
  decreasing a ->
  a = filter (fun v => threshold <=? v) a ++ filter (fun v => v <? threshold) a.
Proof.
  intros a threshold. induction a as [|x t IH]; intro Hdec.
  - reflexivity.
  - cbn [filter]. destruct (Z_le_gt_dec threshold x) as [Hup | Hdown].
    + assert (Hhi : (threshold <=? x) = true) by (apply Z.leb_le; lia).
      assert (Hlo : (x <? threshold) = false) by (apply Z.ltb_ge; lia).
      rewrite Hhi, Hlo. cbn [app]. f_equal. apply IH.
      apply (decreasing_aux_tail_decreasing t x). exact Hdec.
    + assert (Hhi : (threshold <=? x) = false) by (apply Z.leb_gt; lia).
      assert (Hlo : (x <? threshold) = true) by (apply Z.ltb_lt; lia).
      rewrite Hhi, Hlo.
      assert (Htail : forall y, In y t -> y < threshold).
      { intros y Hy.
        pose proof (decreasing_aux_head_ge_all_In t x y Hdec Hy). lia. }
      rewrite (sale_filter_known_bits _ (fun v => threshold <=? v) t false).
      2: { intros y Hy. apply Z.leb_gt. exact (Htail y Hy). }
      rewrite (sale_filter_known_bits _ (fun v => v <? threshold) t true).
      2: { intros y Hy. apply Z.ltb_lt. exact (Htail y Hy). }
      reflexivity.
Qed.

Definition sale_cutoff_index (a : list Z) (threshold : Z) : Z :=
  Zlength (filter (fun v => threshold <=? v) a).

Lemma sale_cutoff_index_spec : forall a threshold,
  decreasing a ->
  0 <= sale_cutoff_index a threshold <= Zlength a /\
  (forall i, 0 <= i < sale_cutoff_index a threshold -> threshold <= Znth i a 0) /\
  (forall i, sale_cutoff_index a threshold <= i < Zlength a -> Znth i a 0 < threshold) /\
  Zlength (filter (fun v => v <? threshold) a) = Zlength a - sale_cutoff_index a threshold.
Proof.
  intros a threshold Hsort.
  pose proof (sale_sorted_threshold_partition a threshold Hsort) as Hsplit.
  set (highs := filter (fun v => threshold <=? v) a) in *.
  set (lows := filter (fun v => v <? threshold) a) in *.
  unfold sale_cutoff_index.
  change (0 <= Zlength highs <= Zlength a /\
          (forall i, 0 <= i < Zlength highs -> threshold <= Znth i a 0) /\
          (forall i, Zlength highs <= i < Zlength a -> Znth i a 0 < threshold) /\
          Zlength lows = Zlength a - Zlength highs).
  assert (Hsize : Zlength a = Zlength highs + Zlength lows).
  { rewrite Hsplit at 1. apply Zlength_app. }
  pose proof (Zlength_nonneg highs).
  pose proof (Zlength_nonneg lows).
  split; [lia|].
  split.
  - intros i Hi.
    rewrite Hsplit at 1. rewrite app_Znth1 by exact Hi.
    pose proof (sale_Znth_In_default highs i 0 Hi) as Hin.
    unfold highs in Hin. apply filter_In in Hin as [_ Hpred].
    apply Z.leb_le in Hpred. exact Hpred.
  - split; [|lia].
    intros i Hi.
    rewrite Hsplit at 1. rewrite app_Znth2 by lia.
    pose proof (sale_Znth_In_default lows (i - Zlength highs) 0 ltac:(lia)) as Hin.
    unfold lows in Hin. apply filter_In in Hin as [_ Hpred].
    apply Z.ltb_lt in Hpred. exact Hpred.
Qed.
