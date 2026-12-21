From Stdlib Require Import ZArith List Bool Lia Sorting.Permutation ClassicalDescription.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14636 Require Import p14636_lib p14636_counting p14636_greedy
  p14636_bad_pair p14636_relabel.
Import ListNotations.
Local Open Scope Z_scope.

Definition sale_binary_prices (prices : list Z) : Prop :=
  Forall (fun p => p = 1 \/ p = 2) prices.

Lemma sale_firstn_prices : forall k prices,
  sale_binary_prices prices -> sale_binary_prices (firstn k prices).
Proof.
  intros k prices H.
  unfold sale_binary_prices in *.
  revert k. induction H; intros [|k]; cbn [firstn]; constructor; auto.
Qed.

Lemma sale_skipn_prices : forall k prices,
  sale_binary_prices prices -> sale_binary_prices (skipn k prices).
Proof.
  intros k prices H. unfold sale_binary_prices in *. revert k.
  induction H; intros [|k]; cbn [skipn]; auto; constructor; auto.
Qed.

Lemma sale_flip_prices_valid : forall prices,
  sale_binary_prices prices -> sale_binary_prices (map (fun p => 3 - p) prices).
Proof.
  intros prices H. unfold sale_binary_prices in *. induction H; cbn [map]; constructor; auto.
  destruct H as [-> | ->]; [right|left]; reflexivity.
Qed.

Lemma sale_flip_prices_twice : forall (prices : list Z),
  map (fun p => 3 - p) (map (fun p => 3 - p) prices) = prices.
Proof.
  induction prices as [|p t IH]; cbn [map].
  - reflexivity.
  - change ((3 - (3 - p)) :: map (fun p => 3 - p)
      (map (fun p => 3 - p) t) = p :: t).
    replace (3 - (3 - p)) with p by ring. rewrite IH. reflexivity.
Qed.

Lemma sale_price_sum_popcount : forall prices,
  sale_binary_prices prices ->
  sum prices = Zlength prices + Z.of_nat (count_occ Z.eq_dec prices 2).
Proof.
  intros prices H. induction H as [|p prices Hp Hprices IH].
  - reflexivity.
  - rewrite Zlength_cons.
    change (p + sum prices = Zlength prices + 1 + Z.of_nat (count_occ Z.eq_dec (p :: prices) 2)).
    destruct Hp as [-> | ->].
    + rewrite count_occ_cons_neq by discriminate. lia.
    + rewrite count_occ_cons_eq by reflexivity. rewrite sale_Z_of_nat_succ. lia.
Qed.

Lemma sale_price_ones_sum : forall prices,
  sale_binary_prices prices ->
  sum (filter (fun p => p =? 1) prices) = Z.of_nat (count_occ Z.eq_dec prices 1).
Proof.
  intros prices H. induction H as [|p prices Hp Hprices IH].
  - reflexivity.
  - destruct Hp as [-> | ->].
    + cbn [filter Z.eqb Pos.eqb].
      change (1 + sum (filter (fun p => p =? 1) prices) =
        Z.of_nat (count_occ Z.eq_dec (1 :: prices) 1)).
      rewrite count_occ_cons_eq by reflexivity. rewrite sale_Z_of_nat_succ, IH. ring.
    + cbn [filter Z.eqb Pos.eqb].
      rewrite count_occ_cons_neq by discriminate. exact IH.
Qed.

Lemma sale_flip_price_popcount : forall prices,
  sale_binary_prices prices ->
  count_occ Z.eq_dec (map (fun p => 3 - p) prices) 2 = count_occ Z.eq_dec prices 1.
Proof.
  intros prices H. induction H as [|p prices Hp Hprices IH].
  - reflexivity.
  - destruct Hp as [-> | ->]; cbn [map].
    + change (count_occ Z.eq_dec (2 :: map (fun p => 3 - p) prices) 2 =
        count_occ Z.eq_dec (1 :: prices) 1).
      rewrite !count_occ_cons_eq by reflexivity. rewrite IH. reflexivity.
    + change (count_occ Z.eq_dec (1 :: map (fun p => 3 - p) prices) 2 =
        count_occ Z.eq_dec (2 :: prices) 1).
      rewrite !count_occ_cons_neq by discriminate. exact IH.
Qed.

Lemma sale_cut_price_vector_at : forall (prices : list Z) k,
  (k < length prices)%nat ->
  prices = firstn k prices ++ nth k prices 0 :: skipn (S k) prices.
Proof.
  intros prices k. revert prices.
  induction k as [|k IH]; intros [|p xs] H; cbn in H; try lia.
  - reflexivity.
  - cbn [firstn skipn nth app]. f_equal. apply IH. lia.
Qed.

Lemma sale_price_split_chunks : forall prices i j boundary n,
  length prices = n ->
  (i < j < boundary)%nat -> (boundary <= n)%nat ->
  let front := firstn i prices in
  let middle := firstn (j - S i) (skipn (S i) prices) in
  let forced := firstn (boundary - S j) (skipn (S j) prices) in
  let free := skipn boundary prices in
  prices = front ++ nth i prices 0 :: (middle ++ nth j prices 0 :: (forced ++ free)) /\
  length front = i /\ length middle = (j - S i)%nat /\
  length forced = (boundary - S j)%nat /\ length free = (n - boundary)%nat.
Proof.
  intros prices i j boundary n Hlen Hij Hb. cbv zeta.
  assert (Hmid : (j - S i < length (skipn (S i) prices))%nat).
  { rewrite length_skipn, Hlen. lia. }
  pose proof (sale_cut_price_vector_at prices i ltac:(lia)) as Hfirst.
  pose proof (sale_cut_price_vector_at (skipn (S i) prices) (j - S i) Hmid) as Hsecond.
  rewrite nth_skipn in Hsecond.
  replace (S i + (j - S i))%nat with j in Hsecond by lia.
  rewrite skipn_skipn in Hsecond.
  replace (S (j - S i) + S i)%nat with (S j) in Hsecond by lia.
  pose proof (firstn_skipn (boundary - S j) (skipn (S j) prices)) as Hthird.
  rewrite skipn_skipn in Hthird.
  replace ((boundary - S j) + S j)%nat with boundary in Hthird by lia.
  split.
  - rewrite Hthird, <- Hsecond. exact Hfirst.
  - rewrite !length_firstn, !length_skipn, Hlen.
    repeat rewrite Nat.min_l by lia. tauto.
Qed.

Lemma sale_price_cost_by_chunks : forall prices i j n,
  length prices = n ->
  (i < j < n)%nat ->
  sale_binary_prices prices ->
  nth j prices 0 = 1 ->
  sale_total (fun k => Znth k prices 0)
    (sale_prefixed_pair_indices prices (Z.of_nat i) (Z.of_nat j)) =
  Z.of_nat i + 1 +
  Z.of_nat (count_occ Z.eq_dec
    (firstn i prices ++ map (fun p => 3 - p) (firstn (j - S i) (skipn (S i) prices))) 2).
Proof.
  intros prices i j n Hlen Hij Hbinary Hlast.
  assert (Hnth : Znth (Z.of_nat j) prices 0 = 1)
    by (unfold Znth; rewrite Nat2Z.id; exact Hlast).
  assert (Hrange1 : Zrange 0 (Z.of_nat i) = Zrange_aux 0 i).
  { unfold Zrange. rewrite Z.sub_0_r, Nat2Z.id. reflexivity. }
  assert (Hrange2 : Zrange (Z.of_nat i + 1) (Z.of_nat j) =
    Zrange_aux (Z.of_nat (S i)) (j - S i)).
  { unfold Zrange. rewrite <- sale_Z_of_nat_succ.
    rewrite <- Nat2Z.inj_sub by lia. rewrite Nat2Z.id. reflexivity. }
  unfold sale_prefixed_pair_indices.
  rewrite !sale_total_app, sale_total_cons, sale_total_nil, Hnth.
  unfold sale_total.
  rewrite <- (sale_filter_map Z Z (fun p => p =? 1)
    (fun k => Znth k prices 0) (Zrange (Z.of_nat i + 1) (Z.of_nat j))).
  rewrite Hrange1, Hrange2.
  rewrite sale_Zrange_firstn_prices by lia.
  rewrite sale_Zrange_slice_prices by lia.
  rewrite (sale_price_sum_popcount (firstn i prices)) by (apply sale_firstn_prices; exact Hbinary).
  rewrite sale_price_ones_sum by (apply sale_firstn_prices, sale_skipn_prices; exact Hbinary).
  rewrite count_occ_app, Nat2Z.inj_add.
  rewrite sale_flip_price_popcount by (apply sale_firstn_prices, sale_skipn_prices; exact Hbinary).
  rewrite Zlength_correct, length_firstn, Nat.min_l by lia.
  ring.
Qed.

Lemma sale_skip_app_exact : forall (A : Type) (front back : list A),
  skipn (length front) (front ++ back) = back.
Proof.
  intros A front. induction front as [|x xs IH]; intros back; cbn [length skipn app].
  - reflexivity.
  - apply IH.
Qed.

Lemma sale_first_app_exact : forall (A : Type) (front back : list A),
  firstn (length front) (front ++ back) = front.
Proof.
  intros A front back. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn].
  apply app_nil_r.
Qed.

Lemma sale_read_at_boundary : forall (front tail : list Z) x,
  nth (length front) (front ++ x :: tail) 0 = x.
Proof.
  intros front tail x.
  rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

Lemma sale_forced_prices_repeat : forall prices j b n,
  length prices = n ->
  (j < b <= n)%nat ->
  (forall k, (j < k < b)%nat -> nth k prices 0 = 2) ->
  firstn (b - S j) (skipn (S j) prices) = repeat 2 (b - S j).
Proof.
  intros prices j b n Hlen Hbounds Hforced.
  apply nth_ext with (d := 0) (d' := 2).
  - rewrite length_firstn, length_skipn, repeat_length, Hlen. apply Nat.min_l. lia.
  - intros k Hk.
    rewrite length_firstn, length_skipn, Hlen, Nat.min_l in Hk by lia.
    rewrite nth_firstn by lia.
    rewrite nth_skipn, nth_repeat. apply Hforced. lia.
Qed.

Lemma sale_nth_forced_price_in : forall count free k,
  (k < count)%nat -> nth k (repeat 2 count ++ free) 0 = 2.
Proof.
  induction count as [|count IH]; intros free [|k] Hindex;
    cbn [repeat nth app]; try lia.
  apply IH. lia.
Qed.

Lemma sale_pair_vector_from_chunks : forall front middle free forced,
  sale_pair_price_vector (length front) forced
     (front ++ map (fun p => 3 - p) middle) free =
  front ++ 2 :: (middle ++ 1 :: (repeat 2 forced ++ free)).
Proof.
  intros front middle free forced.
  unfold sale_pair_price_vector.
  rewrite sale_first_app_exact, sale_skip_app_exact, sale_flip_prices_twice.
  reflexivity.
Qed.

Lemma sale_decode_price_layout : forall front mid free forced i j boundary n,
  length front = i -> length mid = (j - S i)%nat -> length free = (n - boundary)%nat ->
  (i < j < boundary)%nat -> (boundary <= n)%nat ->
  let w := front ++ 2 :: (mid ++ 1 :: (repeat 2 forced ++ free)) in
  forced = (boundary - S j)%nat ->
  length w = n /\
  firstn i w = front /\
  firstn (j - S i) (skipn (S i) w) = mid /\
  nth i w 0 = 2 /\
  nth j w 0 = 1 /\
  (forall k, (j < k < boundary)%nat -> nth k w 0 = 2).
Proof.
  intros front mid free forced i j boundary n Hfront Hmid Hfree Hij Hb.
  cbv zeta. intro Hforced.
  set (w := front ++ 2 :: (mid ++ 1 :: (repeat 2 forced ++ free))).
  assert (Hskip : skipn (S i) w = mid ++ 1 :: (repeat 2 forced ++ free)).
  { unfold w. replace (S i) with (1 + length front)%nat by lia.
    rewrite <- skipn_skipn, sale_skip_app_exact. reflexivity. }
  assert (Hskip2 : skipn (S j) w = repeat 2 forced ++ free).
  { replace (S j) with (S (length mid) + S i)%nat by lia.
    rewrite <- skipn_skipn, Hskip.
    replace (S (length mid)) with (1 + length mid)%nat by lia.
    rewrite <- skipn_skipn, sale_skip_app_exact. reflexivity. }
  assert (Hj : nth j w 0 = 1).
  { replace j with (S i + length mid)%nat by lia.
    rewrite <- nth_skipn, Hskip. apply sale_read_at_boundary. }
  split.
  - unfold w. repeat first [rewrite length_app | progress (cbn [length])].
    rewrite repeat_length, Hfront, Hmid, Hfree, Hforced. lia.
  - split.
    + unfold w. rewrite <- Hfront. apply sale_first_app_exact.
    + split.
      * rewrite Hskip, <- Hmid. apply sale_first_app_exact.
      * split.
        -- unfold w. rewrite <- Hfront. apply sale_read_at_boundary.
        -- split; [exact Hj|].
           intros k Hindex. replace k with (S j + (k - S j))%nat by lia.
           rewrite <- nth_skipn, Hskip2. apply sale_nth_forced_price_in. lia.
Qed.

Definition sale_fixed_price_pair
    (n i j boundary r : nat) (prices : list Z) : Prop :=
  In prices (sale_price_vectors n) /\
  nth i prices 0 = 2 /\ nth j prices 0 = 1 /\
  (forall k, (j < k < boundary)%nat -> nth k prices 0 = 2) /\
  sale_total (fun k => Znth k prices 0)
    (sale_prefixed_pair_indices prices (Z.of_nat i) (Z.of_nat j)) =
    Z.of_nat i + 1 + Z.of_nat r.

Lemma sale_repeat_two_prices : forall count, sale_binary_prices (repeat 2 count).
Proof.
  induction count; unfold sale_binary_prices in *; cbn [repeat].
  - constructor.
  - constructor; [right; reflexivity|assumption].
Qed.

Lemma sale_pair_vectors_exact : forall n i j boundary r prices,
  (i < j < boundary)%nat -> (boundary <= n)%nat ->
  (In prices (sale_pair_price_vectors n i j boundary r) <->
   sale_fixed_price_pair n i j boundary r prices).
Proof.
  intros n i j boundary r prices Hij Hb.
  split.
  - intro Hin.
    unfold sale_pair_price_vectors in Hin.
    apply in_flat_map in Hin as [choices [Hchoices Hin]].
    apply in_map_iff in Hin as [free [Heq Hfree]].
    subst prices.
    unfold sale_price_vectors_with_twos in Hchoices.
    apply filter_In in Hchoices as [Hchoices Hpop].
    apply Nat.eqb_eq in Hpop.
    assert (HlenChoices := sale_price_vector_length _ _ Hchoices).
    assert (HlenFree := sale_price_vector_length _ _ Hfree).
    set (front := firstn i choices).
    set (mid := map (fun p => 3 - p) (skipn i choices)).
    assert (Hfront : length front = i).
    { unfold front. rewrite length_firstn, HlenChoices, Nat.min_l by lia. reflexivity. }
    assert (Hmid : length mid = (j - S i)%nat).
    { unfold mid. rewrite length_map, length_skipn, HlenChoices. lia. }
    assert (Hlayout : sale_pair_price_vector i (boundary - S j) choices free =
                         front ++ 2 :: (mid ++ 1 :: (repeat 2 (boundary - S j) ++ free)))
      by reflexivity.
    rewrite Hlayout.
    set (w := front ++ 2 :: (mid ++ 1 :: (repeat 2 (boundary - S j) ++ free))).
    pose proof (sale_decode_price_layout front mid free (boundary - S j) i j boundary n
      Hfront Hmid HlenFree Hij Hb eq_refl)
      as [Hw [HwFront [HwMid [Htwo [Hone Hforced]]]]].
    fold w in Hw, HwFront, HwMid, Htwo, Hone, Hforced.
    assert (HbinaryFront : sale_binary_prices front).
    { apply sale_firstn_prices. apply sale_price_vector_valid in Hchoices. exact Hchoices. }
    assert (HbinaryMid : sale_binary_prices mid).
    { apply sale_flip_prices_valid, sale_skipn_prices.
      apply sale_price_vector_valid in Hchoices. exact Hchoices. }
    assert (Hbinary : sale_binary_prices w).
    { unfold w, sale_binary_prices in *.
      apply Forall_app. split; [exact HbinaryFront|].
      constructor; [right; reflexivity|].
      apply Forall_app. split; [exact HbinaryMid|].
      constructor; [left; reflexivity|].
      apply Forall_app. split.
      - apply sale_repeat_two_prices.
      - apply sale_price_vector_valid in Hfree. exact Hfree. }
    unfold sale_fixed_price_pair. split.
    { apply sale_price_vectors_in_full; assumption. }
    repeat split; try assumption.
    rewrite (sale_price_cost_by_chunks w i j n Hw ltac:(lia) Hbinary Hone).
    rewrite HwFront, HwMid. unfold front, mid. rewrite sale_flip_prices_twice.
    rewrite firstn_skipn, Hpop. reflexivity.
  - intros [Hw [Htwo [Hone [Hforced Hcost]]]].
    assert (Hlen := sale_price_vector_length _ _ Hw).
    assert (Hbinary := sale_price_vector_valid _ _ Hw).
    set (front := firstn i prices).
    set (mid := firstn (j - S i) (skipn (S i) prices)).
    set (free := skipn boundary prices).
    pose proof (sale_price_split_chunks prices i j boundary n Hlen Hij Hb)
      as [Hlayout [Hfront [Hmid [_ Hfree]]]].
    fold front mid free in Hlayout, Hfront, Hmid, Hfree.
    rewrite Htwo, Hone, sale_forced_prices_repeat with (n := n) in Hlayout by
      (assumption || lia).
    set (choices := front ++ map (fun p => 3 - p) mid).
    assert (Hpop : count_occ Z.eq_dec choices 2 = r).
    { rewrite (sale_price_cost_by_chunks prices i j n Hlen ltac:(lia) Hbinary Hone) in Hcost.
      fold front mid in Hcost. fold choices in Hcost.
      apply Nat2Z.inj. lia. }
    unfold sale_pair_price_vectors.
    apply in_flat_map. exists choices. split.
    + unfold sale_price_vectors_with_twos. apply filter_In. split.
      * apply sale_price_vectors_in_full.
        -- unfold choices. rewrite length_app, length_map, Hfront, Hmid. lia.
        -- unfold choices, sale_binary_prices. apply Forall_app. split.
           ++ apply sale_firstn_prices. exact Hbinary.
           ++ apply sale_flip_prices_valid, sale_firstn_prices, sale_skipn_prices. exact Hbinary.
      * apply Nat.eqb_eq. exact Hpop.
    + apply in_map_iff. exists free.
      split.
      * rewrite <- Hfront at 1.
        unfold choices.
        rewrite sale_pair_vector_from_chunks. symmetry. exact Hlayout.
      * apply sale_price_vectors_in_full; [exact Hfree|].
        apply sale_skipn_prices. exact Hbinary.
Qed.

Definition sale_bad_pair_class (a : list Z) (n m : Z) (ij : Z * Z) : list (list Z) :=
  let i := fst ij in let j := snd ij in
  let r := m - i - 2 in
  let cutoff := Znth i a 0 - Znth j a 0 in
  if (Znth j a 0 <? Znth i a 0) && (Znth i a 0 <? 2 * Znth j a 0) && (0 <=? r)
  then sale_pair_price_vectors (Z.to_nat n) (Z.to_nat i) (Z.to_nat j)
         (Z.to_nat (sale_cutoff_index a cutoff)) (Z.to_nat r)
  else [].

Lemma sale_Znth_as_nat_nth : forall (w : list Z) k,
  0 <= k -> nth (Z.to_nat k) w 0 = Znth k w 0.
Proof. reflexivity. Qed.

Lemma sale_sorted_cutoff_for_pair : forall a n i j,
  Zlength a = n -> decreasing a ->
  0 <= i < j -> j < n ->
  Znth i a 0 < 2 * Znth j a 0 ->
  let threshold := Znth i a 0 - Znth j a 0 in
  let boundary := sale_cutoff_index a threshold in
  j < boundary <= n /\
  (forall k, 0 <= k < boundary -> threshold <= Znth k a 0) /\
  (forall k, boundary <= k < n -> Znth k a 0 < threshold) /\
  Zlength (filter (fun v => v <? threshold) a) = n - boundary.
Proof.
  intros a n i j Hlen Hdec Hij Hj Hdensity. cbv zeta.
  pose proof (sale_cutoff_index_spec a (Znth i a 0 - Znth j a 0) Hdec)
    as [Hbound [Hhigh [Hlow Hcount]]].
  rewrite Hlen in Hbound, Hlow, Hcount.
  repeat split; try assumption; try lia.
  destruct (Z_lt_ge_dec j (sale_cutoff_index a (Znth i a 0 - Znth j a 0))) as [Hlt | Hge];
    [exact Hlt|].
  pose proof (Hlow j ltac:(lia)). lia.
Qed.

Lemma sale_bad_pair_condition_cost_at_least : forall n w i j,
  0 <= i < j -> j < n ->
  In w (sale_price_vectors (Z.to_nat n)) ->
  Znth j w 0 = 1 ->
  Z.of_nat (Z.to_nat i) + 1 <= sale_total (fun k => Znth k w 0)
    (sale_prefixed_pair_indices w i j).
Proof.
  intros n w i j Hij Hj Hvec Hprice.
  assert (Hlen := sale_price_vector_length _ _ Hvec).
  assert (Hbinary := sale_price_vector_valid _ _ Hvec).
  pose proof (sale_price_cost_by_chunks w (Z.to_nat i) (Z.to_nat j) (Z.to_nat n)
    Hlen ltac:(lia) Hbinary Hprice) as Hcost.
  rewrite !Z2Nat.id in Hcost by lia.
  rewrite Hcost, Z2Nat.id by lia.
  lia.
Qed.

Lemma sale_bad_pair_class_members : forall a n m i j prices,
  Zlength a = n -> decreasing a ->
  0 <= i < j -> j < n ->
  (In prices (sale_bad_pair_class a n m (i,j)) <->
   In prices (sale_price_vectors (Z.to_nat n)) /\ sale_bad_pair_pattern a prices m n i j).
Proof.
  intros a n m i j prices Hlen Hdec Hij Hj.
  unfold sale_bad_pair_class. cbv [fst snd].
  destruct (((Znth j a 0 <? Znth i a 0) && (Znth i a 0 <? 2 * Znth j a 0)) &&
    (0 <=? m-i-2)) eqn:Htest.
  2: { split; [contradiction|].
       intros [Hvec [Hindices [Hjb [Htwo [Hone [Hlt [Hd [_ Hcost]]]]]]]].
       apply andb_false_iff in Htest as [Hvalues | Hr].
       - apply andb_false_iff in Hvalues as [Hfalse | Hfalse];
           apply Z.ltb_ge in Hfalse; lia.
       - apply Z.leb_gt in Hr.
         pose proof (sale_bad_pair_condition_cost_at_least n prices i j Hij Hj Hvec Hone)
           as Hleast.
         rewrite Z2Nat.id in Hleast by lia. lia. }
  apply andb_true_iff in Htest as [Hvalues Hr].
  apply andb_true_iff in Hvalues as [Hlt Hdensity].
  apply Z.ltb_lt in Hlt, Hdensity. apply Z.leb_le in Hr.
  set (threshold := Znth i a 0 - Znth j a 0).
  set (boundary := sale_cutoff_index a threshold).
  set (r := m - i - 2).
  change (0 <= r) in Hr.
  pose proof (sale_sorted_cutoff_for_pair a n i j Hlen Hdec Hij Hj Hdensity)
    as [Hbound [Hhigh [Hlow Hcount]]].
  fold threshold boundary in Hbound, Hhigh, Hlow, Hcount.
  pose proof (sale_pair_vectors_exact (Z.to_nat n) (Z.to_nat i) (Z.to_nat j)
    (Z.to_nat boundary) (Z.to_nat r) prices ltac:(lia) ltac:(lia)) as Hencoding.
  rewrite Hencoding.
  unfold sale_fixed_price_pair, sale_bad_pair_pattern.
  rewrite !Z2Nat.id by lia.
  change (nth (Z.to_nat i) prices 0 = 2) with (Znth i prices 0 = 2).
  change (nth (Z.to_nat j) prices 0 = 1) with (Znth j prices 0 = 1).
  split.
  - intros [Hvec [Htwo [Hone [Hforced Hcost]]]].
    split; [exact Hvec|].
    split; [exact Hij|]. split; [exact Hj|]. split; [exact Htwo|].
    split; [exact Hone|]. split; [exact Hlt|]. split; [exact Hdensity|]. split.
    + intros k Hk Hprice.
      destruct (Z_le_gt_dec boundary k) as [Hafter | Hbefore].
      * apply Hlow. lia.
      * assert (Htwo' : Znth k prices 0 = 2).
        { unfold Znth. apply Hforced. lia. }
        lia.
    + unfold r in Hcost. lia.
  - intros [Hvec [_ [_ [Htwo [Hone [_ [_ [Hafter Hcost]]]]]]]].
    split; [exact Hvec|]. split; [exact Htwo|]. split; [exact Hone|]. split.
    + intros k Hk.
      assert (HkZ : j < Z.of_nat k < boundary) by lia.
      pose proof (sale_price_vector_Znth _ _ Hvec) as [_ Hprice].
      rewrite Z2Nat.id in Hprice by lia.
      destruct (Hprice (Z.of_nat k) ltac:(lia)) as [Hone' | Htwo'].
      * pose proof (Hafter (Z.of_nat k) ltac:(lia) Hone') as Hstrict.
        pose proof (Hhigh (Z.of_nat k) ltac:(lia)).
        unfold threshold in *. lia.
      * unfold Znth in Htwo'. rewrite Nat2Z.id in Htwo'. exact Htwo'.
    + unfold r. lia.
Qed.

Lemma sale_bad_pair_class_size : forall a n m i j,
  Zlength a = n -> decreasing a -> 0 <= i < j -> j < n ->
  Zlength (sale_bad_pair_class a n m (i,j)) = sale_bad_term a m i j.
Proof.
  intros a n m i j Hlen Hdec Hij Hj.
  unfold sale_bad_pair_class, sale_bad_term. cbv [fst snd].
  destruct ((Znth j a 0 <? Znth i a 0) && (Znth i a 0 <? 2 * Znth j a 0))
    eqn:Htest; [|reflexivity].
  cbn [andb].
  destruct (0 <=? m-i-2) eqn:Hneg.
  - apply andb_true_iff in Htest as [_ Hdensity]. apply Z.ltb_lt in Hdensity.
    apply Z.leb_le in Hneg.
    pose proof (sale_sorted_cutoff_for_pair a n i j Hlen Hdec Hij Hj Hdensity)
      as [Hbound [_ [_ Hcount]]].
    set (threshold := Znth i a 0 - Znth j a 0) in *.
    set (boundary := sale_cutoff_index a threshold) in *.
    rewrite sale_pair_price_vectors_count.
    rewrite !Nat2Z.inj_sub by lia.
    rewrite !Z2Nat.id by lia. rewrite Hcount. reflexivity.
  - unfold sale_choose. rewrite Hneg. cbn [andb].
    rewrite Zlength_nil. ring.
Qed.

Lemma sale_bad_pair_class_nodup : forall a n m ij, NoDup (sale_bad_pair_class a n m ij).
Proof.
  intros a n m [i j]. unfold sale_bad_pair_class. cbv [fst snd].
  destruct (_ && _); [apply sale_pair_price_vectors_nodup|constructor].
Qed.

Definition sale_ordered_index_pairs (n : Z) : list (Z * Z) :=
  flat_map (fun i => map (fun j => (i,j)) (Zrange (i + 1) n)) (Zrange 0 n).

Lemma sale_ordered_index_pairs_member : forall n i j,
  In (i,j) (sale_ordered_index_pairs n) <-> 0 <= i < j /\ j < n.
Proof.
  intros n i j. unfold sale_ordered_index_pairs. rewrite in_flat_map.
  split.
  - intros [i' [Hi Hmap]]. apply in_map_iff in Hmap as [j' [Heq Hj]].
    injection Heq as -> ->.
    apply <- In_Zrange in Hi. apply <- In_Zrange in Hj. lia.
  - intros [Hij Hjn]. exists i. split.
    + apply In_Zrange. lia.
    + apply (in_map (fun j => (i,j))). apply In_Zrange. lia.
Qed.

Lemma sale_disjoint_flat_map_nodup : forall (A B : Type) (f : A -> list B) xs,
  NoDup xs ->
  (forall x, In x xs -> NoDup (f x)) ->
  (forall x y b, In x xs -> In y xs -> In b (f x) -> In b (f y) -> x = y) ->
  NoDup (flat_map f xs).
Proof.
  intros A B f xs Hnd. induction Hnd as [|x xs Hnot Htail IH]; intros Hlocal Hdisjoint.
  - constructor.
  - cbn [flat_map]. apply NoDup_app.
    + apply Hlocal. left. reflexivity.
    + apply IH.
      * intros y Hy. apply Hlocal. right. exact Hy.
      * intros y z b Hy Hz Hby Hbz. apply (Hdisjoint y z b); auto with datatypes.
    + intros b Hb Hrest. apply in_flat_map in Hrest as [y [Hy Hby]].
      assert (x = y) by (apply (Hdisjoint x y b); auto with datatypes).
      subst y. contradiction.
Qed.

Lemma sale_ordered_index_pairs_nodup : forall n, NoDup (sale_ordered_index_pairs n).
Proof.
  intro n. unfold sale_ordered_index_pairs. apply sale_disjoint_flat_map_nodup.
  - apply NoDup_Zrange.
  - intros i Hi. apply sale_nodup_map_on; [apply NoDup_Zrange|].
    intros x y _ _ Heq. congruence.
  - intros x y p Hx Hy Hpx Hpy.
    apply in_map_iff in Hpx as [j [Hpx _]].
    apply in_map_iff in Hpy as [k [Hpy _]].
    congruence.
Qed.

Lemma sale_Zlength_flat_map : forall (A B : Type) (f : A -> list B) xs,
  Zlength (flat_map f xs) = sum (map (fun x => Zlength (f x)) xs).
Proof.
  intros A B f xs. induction xs as [|x xs IH].
  - reflexivity.
  - cbn [flat_map map]. rewrite Zlength_app, IH. reflexivity.
Qed.

Lemma sale_flat_map_sum : forall (A B : Type) (f : B -> Z) (lists : A -> list B) xs,
  sum (map f (flat_map lists xs)) =
  sum (map (fun x => sum (map f (lists x))) xs).
Proof.
  intros A B f lists xs. induction xs as [|x xs IH].
  - reflexivity.
  - cbn [flat_map map]. rewrite map_app, sum_app, IH. reflexivity.
Qed.

Lemma sale_failed_price_test : forall a m prices,
  negb (sale_good_price a m prices) = true <-> ~ sale_good a prices m.
Proof.
  intros a m prices. unfold sale_good_price.
  destruct (excluded_middle_informative (sale_good a prices m)).
  - split; [discriminate|tauto].
  - cbn. tauto.
Qed.

Lemma sale_bad_price_count_sorted : forall a n m,
  Zlength a = n -> 0 <= n <= 5000 -> 0 <= m -> decreasing a ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  sale_failed_price_count a m = sale_bad_pair_sum a m.
Proof.
  intros a n m Hlen Hn Hm Hsort Hvalues.
  assert (Henum : sale_prices n = sale_price_vectors (Z.to_nat n)).
  { rewrite <- sale_prices_of_nat, Z2Nat.id by lia. reflexivity. }
  assert (Hvec : forall prices, In prices (sale_price_vectors (Z.to_nat n)) ->
     Zlength prices = n /\ forall k, 0 <= k < n -> Znth k prices 0 = 1 \/ Znth k prices 0 = 2).
  { intros prices Hprices.
    pose proof (sale_price_vector_Znth _ _ Hprices) as H.
    rewrite Z2Nat.id in H by lia. exact H. }
  set (pairs := sale_ordered_index_pairs n).
  set (class := sale_bad_pair_class a n m).
  assert (Hperm :
    Permutation (filter (fun prices => negb (sale_good_price a m prices))
      (sale_price_vectors (Z.to_nat n))) (flat_map class pairs)).
  { apply NoDup_Permutation.
    - apply NoDup_filter, sale_price_vectors_nodup.
    - apply sale_disjoint_flat_map_nodup.
      + unfold pairs. apply sale_ordered_index_pairs_nodup.
      + intros ij Hin. unfold class. apply sale_bad_pair_class_nodup.
      + intros [i j] [i' j'] prices Hpair Hpair' Hprices Hprices'.
        unfold pairs in Hpair, Hpair'.
        apply sale_ordered_index_pairs_member in Hpair as [Hij Hj].
        apply sale_ordered_index_pairs_member in Hpair' as [Hij' Hj'].
        unfold class in Hprices, Hprices'.
        apply (sale_bad_pair_class_members a n m i j prices Hlen Hsort Hij Hj) in Hprices
          as [Hprices Hi].
        apply (sale_bad_pair_class_members a n m i' j' prices Hlen Hsort Hij' Hj') in Hprices'
          as [_ Hi'].
        destruct (Hvec prices Hprices) as [HlenPrice Hprice].
        destruct (sale_bad_pair_unique a prices n m i j i' j' Hlen HlenPrice
          ltac:(lia) ltac:(lia) Hsort Hvalues Hprice Hi Hi') as [-> ->]. reflexivity.
    - intro prices. rewrite filter_In, sale_failed_price_test, in_flat_map.
      split.
      + intros [Hprices Hbad].
        destruct (Hvec prices Hprices) as [HlenPrice Hprice].
        apply (sale_sorted_bad_pair_exact a prices n m Hlen HlenPrice
          ltac:(lia) ltac:(lia) Hm Hsort Hvalues Hprice) in Hbad as [i [j Hdesc]].
        assert (Hij : 0 <= i < j) by (unfold sale_bad_pair_pattern in Hdesc; tauto).
        assert (Hj : j < n) by (unfold sale_bad_pair_pattern in Hdesc; tauto).
        exists (i,j). split.
        * unfold pairs. apply sale_ordered_index_pairs_member. auto.
        * unfold class. apply sale_bad_pair_class_members; auto.
      + intros [[i j] [Hij Hclass]].
        unfold pairs in Hij. apply sale_ordered_index_pairs_member in Hij as [Hij Hj].
        unfold class in Hclass.
        apply (sale_bad_pair_class_members a n m i j prices Hlen Hsort Hij Hj) in Hclass
          as [Hprices Hpattern].
        split; [exact Hprices|].
        destruct (Hvec prices Hprices) as [HlenPrice Hprice].
        apply (sale_sorted_bad_pair_exact a prices n m Hlen HlenPrice
          ltac:(lia) ltac:(lia) Hm Hsort Hvalues Hprice).
        exists i, j. exact Hpattern. }
  unfold sale_failed_price_count. rewrite Hlen, Henum.
  rewrite (Permutation_Zlength__count_semantics _ _ Hperm), sale_Zlength_flat_map.
  assert (Hterms : map (fun ij => Zlength (class ij)) pairs =
                   map (fun ij => sale_bad_term a m (fst ij) (snd ij)) pairs).
  { apply map_ext_in. intros [i j] Hij. unfold class, pairs in *.
    apply sale_ordered_index_pairs_member in Hij as [Hij Hj].
    apply sale_bad_pair_class_size; assumption. }
  rewrite Hterms. unfold pairs, sale_ordered_index_pairs, sale_bad_pair_sum.
  rewrite Hlen, sale_flat_map_sum.
  f_equal. apply map_ext_in. intros i Hi. rewrite map_map. reflexivity.
Qed.

Lemma sale_failed_price_count_exact : forall original values n m,
  Permutation original values ->
  Zlength values = n -> 0 <= n <= 5000 -> 0 <= m -> decreasing values ->
  (forall i, 0 <= i < n -> 1 <= Znth i values 0 <= 1000000000) ->
  sale_failed_price_count original m = sale_bad_pair_sum values m.
Proof.
  intros original values n m Hperm Hlen Hn Hm Hsort Hvalues.
  rewrite (sale_failed_price_count_permutation original values n m
    Hperm Hlen ltac:(lia) ltac:(lia) Hm Hvalues).
  apply sale_bad_price_count_sorted with (n := n); assumption.
Qed.
