From Stdlib Require Import ZArith List Bool Lia Sorting.Permutation Sorting.Sorted ClassicalDescription.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14636 Require Import p14636_lib p14636_counting p14636_greedy.
Import ListNotations.
Local Open Scope Z_scope.

Definition sale_price_permutation (a b : list Z) (rename : list Z -> list Z) : Prop :=
  Permutation (map rename (sale_price_vectors (length a))) (sale_price_vectors (length b)) /\
  forall prices, In prices (sale_price_vectors (length a)) ->
    Permutation (combine a prices) (combine b (rename prices)).

Lemma sale_price_permutation_swap_blocks : forall t,
  let vectors := sale_price_vectors t in
  let swap := fun prices =>
    match prices with x :: y :: rest => y :: x :: rest | _ => prices end in
  Permutation (map swap (sale_price_vectors (S (S t)))) (sale_price_vectors (S (S t))).
Proof.
  intros t. cbv zeta.
  cbn [sale_price_vectors].
  rewrite !map_app, !map_map.
  change (Permutation
    ((map (fun u => 1 :: 1 :: u) (sale_price_vectors t) ++
      map (fun u => 2 :: 1 :: u) (sale_price_vectors t)) ++
     (map (fun u => 1 :: 2 :: u) (sale_price_vectors t) ++
      map (fun u => 2 :: 2 :: u) (sale_price_vectors t)))
    ((map (fun u => 1 :: 1 :: u) (sale_price_vectors t) ++
      map (fun u => 1 :: 2 :: u) (sale_price_vectors t)) ++
     (map (fun u => 2 :: 1 :: u) (sale_price_vectors t) ++
      map (fun u => 2 :: 2 :: u) (sale_price_vectors t)))).
  rewrite <- !app_assoc.
  apply Permutation_app_head.
  rewrite !app_assoc.
  apply Permutation_app_tail.
  apply Permutation_app_comm.
Qed.

Lemma sale_price_vectors_follow_permutation : forall a b,
  Permutation a b -> exists rename, sale_price_permutation a b rename.
Proof.
  intros a b Hperm. induction Hperm as [|x a b Hab IH|x y tail|a b c Hab IH1 Hbc IH2].
  - exists (fun w => w). unfold sale_price_permutation.
    simpl. split; [reflexivity|intros; reflexivity].
  - destruct IH as [ren [Henum Hweighted]].
    exists (fun w => match w with p :: rest => p :: ren rest | [] => [] end).
    unfold sale_price_permutation. split.
    + cbn [length sale_price_vectors]. rewrite map_app, !map_map.
      change (Permutation
        (map (fun w => 1 :: ren w) (sale_price_vectors (length a)) ++
         map (fun w => 2 :: ren w) (sale_price_vectors (length a)))
        (map (cons 1) (sale_price_vectors (length b)) ++
         map (cons 2) (sale_price_vectors (length b)))).
      rewrite <- !(map_map ren). apply Permutation_app; apply Permutation_map; exact Henum.
    + intros values Hin.
      cbn [length sale_price_vectors] in Hin. apply in_app_iff in Hin.
      destruct Hin as [Hin | Hin]; apply in_map_iff in Hin as [rest [Heq Htail]];
        subst values; cbn [combine]; apply perm_skip, Hweighted, Htail.
  - exists (fun values => match values with p :: q :: ws => q :: p :: ws | _ => values end).
    unfold sale_price_permutation. split.
    + exact (sale_price_permutation_swap_blocks (length tail)).
    + intros [|p [|q rest]] Hin.
      * apply sale_price_vector_length in Hin. discriminate.
      * apply sale_price_vector_length in Hin. discriminate.
      * cbn [combine]. apply perm_swap.
  - destruct IH1 as [f [HabEnum HabWeight]], IH2 as [g [HbcEnum HbcWeight]].
    exists (fun w => g (f w)).
    unfold sale_price_permutation. split.
    + rewrite <- (map_map f g). eapply Permutation_trans.
      * apply Permutation_map. exact HabEnum.
      * exact HbcEnum.
    + intros w Hw.
      eapply Permutation_trans; [exact (HabWeight w Hw)|].
      apply HbcWeight. eapply Permutation_in; [exact HabEnum|].
      apply in_map. exact Hw.
Qed.

Lemma sale_price_vector_valid : forall n w,
  In w (sale_price_vectors n) -> Forall (fun k => k = 1 \/ k = 2) w.
Proof.
  induction n as [|n IH]; intros w Hw.
  - cbn in Hw. destruct Hw as [<- | []]. constructor.
  - cbn [sale_price_vectors] in Hw. apply in_app_iff in Hw.
    destruct Hw as [Hw | Hw]; apply in_map_iff in Hw as [rest [Heq Hin]]; subst w;
      constructor; [left; reflexivity | apply IH; exact Hin | right; reflexivity | apply IH; exact Hin].
Qed.

Lemma sale_price_vectors_in_full : forall n w,
  length w = n -> Forall (fun k => k = 1 \/ k = 2) w ->
  In w (sale_price_vectors n).
Proof.
  induction n as [|n IH]; intros [|x xs] Hlen Hprice; cbn in Hlen; try discriminate.
  - cbn. left. reflexivity.
  - inversion Hprice as [|? ? Hx Hxs]; subst.
    cbn [sale_price_vectors]. apply in_app_iff.
    destruct Hx as [-> | ->]; [left|right]; apply in_map; apply IH; [lia|exact Hxs|lia|exact Hxs].
Qed.

Lemma sale_price_vector_Znth : forall n w,
  In w (sale_price_vectors n) ->
  Zlength w = Z.of_nat n /\
  forall i, 0 <= i < Z.of_nat n -> Znth i w 0 = 1 \/ Znth i w 0 = 2.
Proof.
  intros n w H.
  assert (Hlen : Zlength w = Z.of_nat n).
  { rewrite Zlength_correct. f_equal. exact (sale_price_vector_length n w H). }
  split; [exact Hlen|].
  intros i Hi. apply (proj1 (Forall_forall _ _) (sale_price_vector_valid n w H)).
  apply sale_Znth_In_default. rewrite Hlen. exact Hi.
Qed.

Lemma sale_Zrange_aux_shift_map : forall k lo amount,
  Zrange_aux (lo + amount) k = map (fun i => i + amount) (Zrange_aux lo k).
Proof.
  induction k as [|k IH]; intros lo amount.
  - reflexivity.
  - cbn [Zrange_aux map].
    replace (lo + amount + 1) with (lo + 1 + amount) by ring.
    rewrite IH. reflexivity.
Qed.

Lemma sale_Znth_skipn_nat : forall (w : list Z) k i,
  0 <= i -> Znth (Z.of_nat k + i) w 0 = Znth i (skipn k w) 0.
Proof.
  intros w k. revert w.
  induction k as [|k IH]; intros [|x xs] i Hi.
  - reflexivity.
  - reflexivity.
  - unfold Znth. cbn [skipn].
    destruct (Z.to_nat (Z.of_nat (S k) + i)), (Z.to_nat i); reflexivity.
  - cbn [skipn].
    rewrite Znth_cons by (pose proof (sale_of_nat_nonneg (S k)); lia).
    replace (Z.of_nat (S k) + i - 1) with (Z.of_nat k + i) by
      (rewrite sale_Z_of_nat_succ; lia).
    apply IH. exact Hi.
Qed.

Lemma sale_Zrange_firstn_prices : forall w k,
  (k <= length w)%nat ->
  map (fun i => Znth i w 0) (Zrange_aux 0 k) = firstn k w.
Proof.
  intros w k. revert w.
  induction k as [|k IH]; intros [|x xs] Hlen; try (cbn in Hlen; lia).
  - reflexivity.
  - reflexivity.
  - cbn [Zrange_aux map firstn].
    change (x :: map (fun i => Znth i (x :: xs) 0) (Zrange_aux (0 + 1) k) =
      x :: firstn k xs).
    f_equal.
    rewrite sale_Zrange_aux_shift_map, map_map.
    rewrite <- IH by (cbn in Hlen; lia).
    apply map_ext_in. intros i Hi.
    apply In_Zrange_aux in Hi.
    rewrite Znth_cons by lia. replace (i + 1 - 1) with i by ring.
    reflexivity.
Qed.

Lemma sale_Zrange_slice_prices : forall w lo k,
  (lo + k <= length w)%nat ->
  map (fun i => Znth i w 0) (Zrange_aux (Z.of_nat lo) k) =
  firstn k (skipn lo w).
Proof.
  intros w lo k Hlen.
  change (map (fun i => Znth i w 0) (Zrange_aux (0 + Z.of_nat lo) k) =
    firstn k (skipn lo w)).
  rewrite sale_Zrange_aux_shift_map, map_map.
  rewrite <- sale_Zrange_firstn_prices by (rewrite length_skipn; lia).
  apply map_ext_in. intros i Hi.
  apply In_Zrange_aux in Hi.
  replace (i + Z.of_nat lo) with (Z.of_nat lo + i) by ring.
  apply sale_Znth_skipn_nat. lia.
Qed.

Lemma sale_combine_as_index_map : forall a w,
  length a = length w ->
  combine a w =
  map (fun i => (Znth i a 0, Znth i w 0)) (Zrange 0 (Zlength a)).
Proof.
  intros a w Hlen. rewrite Zlength_correct. unfold Zrange.
  rewrite Z.sub_0_r, Nat2Z.id.
  pose proof (sale_Zrange_firstn_prices a (length a) (Nat.le_refl _)) as Ha.
  pose proof (sale_Zrange_firstn_prices w (length a) ltac:(lia)) as Hw.
  rewrite firstn_all in Ha.
  rewrite Hlen, firstn_all in Hw. rewrite <- Hlen in Hw.
  transitivity
    (combine (map (fun i => Znth i a 0) (Zrange_aux 0 (length a)))
      (map (fun i => Znth i w 0) (Zrange_aux 0 (length a)))).
  { rewrite Ha, Hw. reflexivity. }
  generalize (Zrange_aux 0 (length a)).
  intro idxs. induction idxs as [|i idxs IH].
  - reflexivity.
  - cbn [map combine]. rewrite IH. reflexivity.
Qed.

Definition sale_item_pair (a w : list Z) (i : Z) : Z * Z :=
  (Znth i a 0, Znth i w 0).

Definition sale_value_price_before (first second : Z * Z) : Prop :=
  fst first * snd second > fst second * snd first \/
  (fst first * snd second = fst second * snd first /\ fst second <= fst first).

Lemma sale_item_pair_order : forall a w i j,
  sale_before a w i j ->
  sale_value_price_before (sale_item_pair a w i) (sale_item_pair a w j).
Proof.
  intros a w i j H. unfold sale_before in H.
  unfold sale_value_price_before, sale_item_pair. cbn [fst snd]. lia.
Qed.

Lemma sale_value_price_antisym : forall x y,
  0 < fst x ->
  sale_value_price_before x y -> sale_value_price_before y x -> x = y.
Proof.
  intros [vx wx] [vy wy] Hpos Hxy Hyx.
  unfold sale_value_price_before in *. cbn [fst snd] in *.
  assert (Heq : vx = vy) by lia. subst vy.
  assert (Hw : wx = wy) by nia. subst wy. reflexivity.
Qed.

Lemma sale_sorted_item_pairs : forall a w order,
  StronglySorted (sale_before a w) order ->
  StronglySorted sale_value_price_before (map (sale_item_pair a w) order).
Proof.
  intros a w order Hsort. induction Hsort as [|x xs Hsort IH Hall].
  - constructor.
  - cbn [map]. constructor; [exact IH|].
    rewrite Forall_map. apply Forall_forall. intros y Hy.
    apply sale_item_pair_order.
    exact ((proj1 (Forall_forall _ _) Hall) y Hy).
Qed.

Lemma sale_sorted_item_pairs_unique : forall x y,
  Permutation x y ->
  StronglySorted sale_value_price_before x ->
  StronglySorted sale_value_price_before y ->
  (forall item, In item x -> 0 < fst item) ->
  x = y.
Proof.
  induction x as [|a xs IH]; intros [|b ys] Hperm Hx Hy Hpos.
  - reflexivity.
  - apply Permutation_length in Hperm. discriminate.
  - apply Permutation_length in Hperm. discriminate.
  - inversion Hx as [|? ? Hxs Hax]; subst.
    inversion Hy as [|? ? Hys Hby]; subst.
    assert (Ha : In a (b :: ys)).
    { eapply Permutation_in; [exact Hperm | left; reflexivity]. }
    assert (Hb : In b (a :: xs)).
    { eapply Permutation_in; [apply Permutation_sym; exact Hperm | left; reflexivity]. }
    assert (Hab : a = b).
    { destruct Ha as [<- | Ha]; [reflexivity|].
      destruct Hb as [-> | Hb]; [reflexivity|].
      apply sale_value_price_antisym.
      + apply Hpos. left. reflexivity.
      + exact ((proj1 (Forall_forall _ _) Hax) b Hb).
      + exact ((proj1 (Forall_forall _ _) Hby) a Ha). }
    subst b. f_equal. apply IH.
    + eapply Permutation_cons_inv. exact Hperm.
    + exact Hxs.
    + exact Hys.
    + intros i Hi. apply Hpos. right. exact Hi.
Qed.

Lemma sale_greedy_equal_item_lists :
  forall (value price otherValue otherPrice : Z -> Z) l l' money,
  map (fun i => (value i, price i)) l = map (fun j => (otherValue j, otherPrice j)) l' ->
  sale_total value (sale_greedy_indices price money l) =
  sale_total otherValue (sale_greedy_indices otherPrice money l').
Proof.
  intros value price otherValue otherPrice l.
  induction l as [|i l IH]; intros [|j l'] money H; cbn [map] in H; try discriminate.
  - reflexivity.
  - assert (Hval : value i = otherValue j) by congruence.
    assert (Hprice : price i = otherPrice j) by congruence.
    assert (Htail : map (fun k => (value k, price k)) l =
                    map (fun k => (otherValue k, otherPrice k)) l') by congruence.
    cbn [sale_greedy_indices]. rewrite Hprice.
    destruct (otherPrice j <=? money).
    + rewrite !sale_total_cons, Hval. f_equal. apply IH. exact Htail.
    + apply IH. exact Htail.
Qed.

Lemma sale_order_partitions_by_choice : forall order chosen,
  NoDup order -> NoDup chosen -> incl chosen order ->
  Permutation order (chosen ++ filter (fun i => negb (sale_selected chosen i)) order).
Proof.
  intros order chosen Horder Hchosen Hsub.
  apply NoDup_Permutation; [exact Horder| |].
  - apply NoDup_app; [exact Hchosen|apply NoDup_filter; exact Horder|].
    intros i Hi Hother.
    apply filter_In in Hother as [_ Htest].
    apply sale_selected_iff in Hi. rewrite Hi in Htest. discriminate.
  - intro i. rewrite in_app_iff, filter_In.
    split.
    + intro Hin.
      destruct (sale_selected chosen i) eqn:Htest.
      * left. apply sale_selected_iff. exact Htest.
      * right. split; [exact Hin|reflexivity].
    + intros [Hin | [Hin _]]; [apply Hsub|]; exact Hin.
Qed.

Lemma sale_weighted_choice_transport :
  forall (source target : Z -> Z * Z) order order' chosen,
  NoDup order -> NoDup order' ->
  NoDup chosen -> incl chosen order ->
  Permutation (map source order) (map target order') ->
  exists chosen', NoDup chosen' /\ incl chosen' order' /\
    map source chosen = map target chosen'.
Proof.
  intros source target order order' chosen Horder Horder' Hchosen Hsub Hweights.
  pose proof (sale_order_partitions_by_choice order chosen Horder Hchosen Hsub) as Hpart.
  assert (Hchoose : Permutation
    (map source chosen ++ map source (filter (fun i => negb (sale_selected chosen i)) order))
    (map target order')).
  { rewrite <- map_app.
    eapply Permutation_trans; [apply Permutation_map; apply Permutation_sym; exact Hpart|exact Hweights]. }
  destruct (Permutation_map_inv target _ Hchoose) as [arranged [Hmap Hperm]].
  set (picked := firstn (length chosen) arranged).
  exists picked. split.
  - eapply NoDup_app_remove_r with (l' := skipn (length chosen) arranged).
    unfold picked. rewrite firstn_skipn.
    eapply Permutation_NoDup; [exact Hperm | exact Horder'].
  - split.
    + intros i Hi. eapply Permutation_in; [apply Permutation_sym; exact Hperm |].
      rewrite <- (firstn_skipn (length chosen) arranged).
      apply in_app_iff. left. exact Hi.
    + assert (Hlen : length (map source chosen) = length chosen) by apply length_map.
      unfold picked. rewrite <- firstn_map.
      rewrite <- Hmap.
      rewrite <- Hlen at 1.
      rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn].
      rewrite app_nil_r. reflexivity.
Qed.

Lemma sale_good_depends_on_item_pairs : forall a b w z n m,
  Zlength a = n -> Zlength b = n -> Zlength w = n -> Zlength z = n ->
  0 <= n -> n <= 5000 -> 0 <= m ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> 1 <= Znth k b 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  (forall k, 0 <= k < n -> Znth k z 0 = 1 \/ Znth k z 0 = 2) ->
  Permutation (combine a w) (combine b z) ->
  (sale_good a w m <-> sale_good b z m).
Proof.
  intros a b w z n m Ha Hb Hw Hz Hn0 Hn Hm Haval Hbval Hwprice Hzprice Hgoods.
  destruct (sale_density_order_exists__count_semantics a w n Hn0 Hn Ha Hw Haval Hwprice)
    as [order [Hord HordBy]].
  destruct (sale_density_order_exists__count_semantics b z n Hn0 Hn Hb Hz Hbval Hzprice)
    as [order' [Hord' HordBy']].
  assert (Hnd : NoDup order).
  { eapply Permutation_NoDup; [apply Permutation_sym; exact Hord|apply NoDup_Zrange]. }
  assert (Hnd' : NoDup order').
  { eapply Permutation_NoDup; [apply Permutation_sym; exact Hord'|apply NoDup_Zrange]. }
  assert (HlenA : length a = length w).
  { apply Nat2Z.inj. rewrite <- !Zlength_correct, Ha, Hw. reflexivity. }
  assert (HlenB : length b = length z).
  { apply Nat2Z.inj. rewrite <- !Zlength_correct, Hb, Hz. reflexivity. }
  assert (Hweighted : Permutation (map (sale_item_pair a w) order)
                                  (map (sale_item_pair b z) order')).
  { rewrite (sale_combine_as_index_map a w HlenA),
            (sale_combine_as_index_map b z HlenB), Ha, Hb in Hgoods.
    eapply Permutation_trans; [apply Permutation_map; exact Hord|].
    eapply Permutation_trans; [exact Hgoods|].
    apply Permutation_map. apply Permutation_sym. exact Hord'. }
  assert (Hsame : map (sale_item_pair a w) order = map (sale_item_pair b z) order').
  { apply sale_sorted_item_pairs_unique; [exact Hweighted| | |].
    - apply sale_sorted_item_pairs. apply sale_ordered_indices_strong. exact HordBy.
    - apply sale_sorted_item_pairs. apply sale_ordered_indices_strong. exact HordBy'.
    - intros x Hin. apply in_map_iff in Hin as [i [<- Hin]].
      apply (proj1 (sale_order_indices_iff _ _ _ Hord)) in Hin.
      pose proof (Haval i Hin). unfold sale_item_pair. cbn [fst]. lia. }
  assert (Hpurchase : sale_purchase a w order m = sale_purchase b z order' m).
  { unfold sale_purchase. rewrite !sale_purchase_fold_value, !Z.add_0_l.
    apply sale_greedy_equal_item_lists. exact Hsame. }
  rewrite (sale_spec_choice_maximum a w n m order Ha Hw Haval Hwprice Hm Hord HordBy),
    (sale_spec_choice_maximum b z n m order' Hb Hz Hbval Hzprice Hm Hord' HordBy').
  split.
  - intros Hmax chosen Hunique Hsub Hspent.
    destruct (sale_weighted_choice_transport (sale_item_pair b z) (sale_item_pair a w)
      order' order chosen Hnd' Hnd Hunique Hsub (Permutation_sym Hweighted))
      as [copy [Hcopy [Hsubset Hitems]]].
    assert (Hcost : sale_total (fun i => Znth i z 0) chosen =
                    sale_total (fun i => Znth i w 0) copy).
    { unfold sale_total. rewrite <- (map_map (sale_item_pair b z) snd),
        <- (map_map (sale_item_pair a w) snd), Hitems. reflexivity. }
    assert (Hval : sale_total (fun i => Znth i b 0) chosen =
                   sale_total (fun i => Znth i a 0) copy).
    { unfold sale_total. rewrite <- (map_map (sale_item_pair b z) fst),
        <- (map_map (sale_item_pair a w) fst), Hitems. reflexivity. }
    rewrite Hval, <- Hpurchase. apply Hmax; try assumption. lia.
  - intros Hmax chosen Hunique Hsub Hspent.
    destruct (sale_weighted_choice_transport (sale_item_pair a w) (sale_item_pair b z)
      order order' chosen Hnd Hnd' Hunique Hsub Hweighted)
      as [copy [Hcopy [Hsubset Hitems]]].
    assert (Hcost : sale_total (fun i => Znth i w 0) chosen =
                    sale_total (fun i => Znth i z 0) copy).
    { unfold sale_total. rewrite <- (map_map (sale_item_pair a w) snd),
        <- (map_map (sale_item_pair b z) snd), Hitems. reflexivity. }
    assert (Hval : sale_total (fun i => Znth i a 0) chosen =
                   sale_total (fun i => Znth i b 0) copy).
    { unfold sale_total. rewrite <- (map_map (sale_item_pair a w) fst),
        <- (map_map (sale_item_pair b z) fst), Hitems. reflexivity. }
    rewrite Hval, Hpurchase. apply Hmax; try assumption. lia.
Qed.

Lemma sale_filter_permutation : forall (A : Type) (test : A -> bool) x y,
  Permutation x y -> Permutation (filter test x) (filter test y).
Proof.
  intros A test x y H. induction H.
  - reflexivity.
  - cbn [filter]. destruct (test x); [apply perm_skip |]; exact IHPermutation.
  - cbn [filter]. destruct (test x), (test y); try reflexivity. apply perm_swap.
  - eapply Permutation_trans; eassumption.
Qed.

Lemma sale_failed_price_count_permutation : forall a b n m,
  Permutation a b ->
  Zlength b = n -> 0 <= n -> n <= 5000 -> 0 <= m ->
  (forall i, 0 <= i < n -> 1 <= Znth i b 0 <= 1000000000) ->
  sale_failed_price_count a m = sale_failed_price_count b m.
Proof.
  intros a b n m Hperm Hb Hn0 Hn Hm Hbval.
  assert (Ha : Zlength a = n) by (rewrite (Permutation_Zlength__count_semantics a b Hperm); exact Hb).
  assert (Haval : forall i, 0 <= i < n -> 1 <= Znth i a 0 <= 1000000000).
  { intros i Hi.
    assert (Hin : In (Znth i a 0) b).
    { eapply Permutation_in; [exact Hperm|]. apply sale_Znth_In_default. rewrite Ha. exact Hi. }
    destruct (In_Znth_index__count_semantics b _ 0 Hin) as [j [Hj HjEq]].
    rewrite <- HjEq. apply Hbval. rewrite Hb in Hj. exact Hj. }
  destruct (sale_price_vectors_follow_permutation a b Hperm)
    as [rename [Henum Hweights]].
  assert (Htest : forall w, In w (sale_price_vectors (length a)) ->
    sale_good_price a m w = sale_good_price b m (rename w)).
  { intros w Hw.
    assert (Hrename : In (rename w) (sale_price_vectors (length b))).
    { eapply Permutation_in; [exact Henum | apply in_map; exact Hw]. }
    destruct (sale_price_vector_Znth _ _ Hw) as [HlenW HpriceW].
    destruct (sale_price_vector_Znth _ _ Hrename) as [HlenR HpriceR].
    rewrite <- (Zlength_correct a), Ha in HlenW, HpriceW.
    rewrite <- (Zlength_correct b), Hb in HlenR, HpriceR.
    pose proof (sale_good_depends_on_item_pairs a b w (rename w) n m
      Ha Hb HlenW HlenR Hn0 Hn Hm Haval Hbval HpriceW HpriceR (Hweights w Hw)) as Hgood.
    unfold sale_good_price.
    destruct (excluded_middle_informative (sale_good a w m)),
      (excluded_middle_informative (sale_good b (rename w) m)); tauto. }
  unfold sale_failed_price_count.
  rewrite (Zlength_correct a), (Zlength_correct b), !sale_prices_of_nat.
  pose proof (sale_filter_permutation _ (fun w => negb (sale_good_price b m w))
    _ _ Henum) as Hfiltered.
  rewrite sale_filter_map in Hfiltered.
  rewrite (filter_ext_in (fun w => negb (sale_good_price a m w))
    (fun w => negb (sale_good_price b m (rename w))) (sale_price_vectors (length a))).
  - rewrite <- (Zlength_map rename) at 1.
    apply Permutation_Zlength__count_semantics. exact Hfiltered.
  - intros w Hw. rewrite (Htest w Hw). reflexivity.
Qed.
