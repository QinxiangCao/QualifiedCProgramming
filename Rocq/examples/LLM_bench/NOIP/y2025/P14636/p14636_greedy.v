From Stdlib Require Import ZArith List Bool Lia Sorting.Permutation Sorting.Sorted.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin.
From SumLib Require Import ZRange.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14636 Require Import p14636_lib.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14636 Require Import p14636_counting.
Import ListNotations.
Local Open Scope Z_scope.

Definition sale_total (score : Z -> Z) (items : list Z) : Z :=
  sum (map score items).

Definition sale_one_count (price : Z -> Z) (items : list Z) : Z :=
  Zlength (filter (fun i => price i =? 1) items).

Definition sale_two_count (price : Z -> Z) (items : list Z) : Z :=
  Zlength (filter (fun i => negb (price i =? 1)) items).

Definition sale_price_domain (price : Z -> Z) (items : list Z) : Prop :=
  forall i, In i items -> price i = 1 \/ price i = 2.

Lemma sale_total_nil : forall f, sale_total f [] = 0.
Proof. reflexivity. Qed.

Lemma sale_total_cons : forall f x xs, sale_total f (x :: xs) = f x + sale_total f xs.
Proof. reflexivity. Qed.

Lemma sale_total_app : forall f x y,
  sale_total f (x ++ y) = sale_total f x + sale_total f y.
Proof.
  intros f x y. unfold sale_total. rewrite map_app, sum_app. reflexivity.
Qed.

Lemma sale_total_permutation : forall f x y,
  Permutation x y -> sale_total f x = sale_total f y.
Proof.
  intros f x y Hperm. induction Hperm; try reflexivity.
  - rewrite !sale_total_cons, IHHperm. reflexivity.
  - rewrite !sale_total_cons. ring.
  - congruence.
Qed.

Lemma sale_total_nonneg : forall f items,
  (forall i, In i items -> 0 <= f i) -> 0 <= sale_total f items.
Proof.
  intros f items. induction items as [|x xs IH]; intro H.
  - rewrite sale_total_nil. lia.
  - rewrite sale_total_cons.
    pose proof (H x ltac:(left; reflexivity)).
    pose proof (IH ltac:(intros i Hi; apply H; right; exact Hi)).
    lia.
Qed.

Lemma sale_price_counts_cost : forall price items,
  sale_price_domain price items ->
  sale_total price items = sale_one_count price items + 2 * sale_two_count price items.
Proof.
  intros price items. induction items as [|x xs IH]; intro Hprices.
  - reflexivity.
  - assert (Hxs : sale_price_domain price xs).
    { intros i Hi. apply Hprices. right. exact Hi. }
    unfold sale_one_count, sale_two_count in *.
    rewrite sale_total_cons, (IH Hxs).
    cbn [filter].
    destruct (Hprices x ltac:(left; reflexivity)) as [Hone | Htwo].
    + rewrite Hone. cbn [Z.eqb Pos.eqb negb].
      rewrite Zlength_cons. lia.
    + rewrite Htwo. cbn [Z.eqb Pos.eqb negb].
      rewrite Zlength_cons. lia.
Qed.

Lemma sale_prefix_removal_bound : forall value price items pivot leastOne,
  sale_price_domain price items ->
  (forall i, In i items -> price i = 1 -> leastOne <= value i) ->
  (forall i, In i items -> price i = 2 -> pivot <= value i) ->
  pivot * sale_total price items + (2 * leastOne - pivot) * sale_one_count price items
    <= 2 * sale_total value items.
Proof.
  intros value price items. induction items as [|x xs IH]; intros pivot leastOne HP HOne HTwo.
  - rewrite !sale_total_nil. unfold sale_one_count. cbn [filter].
    rewrite Zlength_nil. ring_simplify. lia.
  - assert (Hxs : sale_price_domain price xs).
    { intros i Hi. apply HP. right. exact Hi. }
    assert (Hones : forall i, In i xs -> price i = 1 -> leastOne <= value i)
      by (intros i Hi; apply HOne; right; exact Hi).
    assert (Htwos : forall i, In i xs -> price i = 2 -> pivot <= value i)
      by (intros i Hi; apply HTwo; right; exact Hi).
    pose proof (IH pivot leastOne Hxs Hones Htwos) as Hacc.
    unfold sale_one_count in *. cbn [filter].
    rewrite !sale_total_cons.
    destruct (HP x ltac:(left; reflexivity)) as [Hprice | Hprice].
    + pose proof (HOne x ltac:(left; reflexivity) Hprice).
      rewrite Hprice. cbn [Z.eqb Pos.eqb]. rewrite Zlength_cons. nia.
    + pose proof (HTwo x ltac:(left; reflexivity) Hprice).
      rewrite Hprice. cbn [Z.eqb Pos.eqb]. nia.
Qed.

Lemma sale_suffix_addition_bound : forall value price items pivot largestOne,
  sale_price_domain price items ->
  (forall i, In i items -> price i = 1 -> value i <= largestOne) ->
  (forall i, In i items -> price i = 2 -> value i <= pivot) ->
  sale_total value items <=
    sale_one_count price items * largestOne + sale_two_count price items * pivot.
Proof.
  intros value price items. induction items as [|x xs IH]; intros pivot largestOne HP HOne HTwo.
  - rewrite sale_total_nil. unfold sale_one_count, sale_two_count. cbn [filter].
    rewrite Zlength_nil. ring_simplify. lia.
  - assert (Hxs : sale_price_domain price xs).
    { intros i Hi. apply HP. right. exact Hi. }
    assert (Hones : forall i, In i xs -> price i = 1 -> value i <= largestOne)
      by (intros i Hi; apply HOne; right; exact Hi).
    assert (Htwos : forall i, In i xs -> price i = 2 -> value i <= pivot)
      by (intros i Hi; apply HTwo; right; exact Hi).
    pose proof (IH pivot largestOne Hxs Hones Htwos) as Hacc.
    unfold sale_one_count, sale_two_count in *. cbn [filter].
    rewrite sale_total_cons.
    destruct (HP x ltac:(left; reflexivity)) as [Hprice | Hprice].
    + pose proof (HOne x ltac:(left; reflexivity) Hprice).
      rewrite Hprice. cbn [Z.eqb Pos.eqb negb]. rewrite Zlength_cons. nia.
    + pose proof (HTwo x ltac:(left; reflexivity) Hprice).
      rewrite Hprice. cbn [Z.eqb Pos.eqb negb]. rewrite Zlength_cons. nia.
Qed.

Lemma sale_transfer_once_bound : forall value price removed added pivot leastOne largestOne,
  sale_price_domain price removed ->
  sale_price_domain price added ->
  (forall i, In i removed -> price i = 1 -> leastOne <= value i) ->
  (forall i, In i removed -> price i = 2 -> pivot <= value i) ->
  (forall i, In i added -> price i = 1 -> value i <= largestOne) ->
  (forall i, In i added -> price i = 2 -> value i <= pivot) ->
  0 <= largestOne ->
  2 * largestOne <= pivot ->
  pivot <= 2 * leastOne ->
  sale_total price added <= sale_total price removed + 1 ->
  (sale_one_count price removed = 0 ->
    sale_total value added - sale_total value removed <= largestOne) /\
  (0 < sale_one_count price removed ->
    sale_total value added - sale_total value removed <= pivot - leastOne).
Proof.
  intros value price removed added pivot leastOne largestOne HPR HPA
    HrOne HrTwo HaOne HaTwo Hlarge0 Hlarge Hleast Hbudget.
  pose proof (sale_prefix_removal_bound value price removed pivot leastOne
    HPR HrOne HrTwo) as Hloss.
  pose proof (sale_suffix_addition_bound value price added pivot largestOne
    HPA HaOne HaTwo) as Hgain.
  pose proof (sale_price_counts_cost price removed HPR) as HremovedCost.
  pose proof (sale_price_counts_cost price added HPA) as HaddedCost.
  assert (HaOnes0 : 0 <= sale_one_count price added)
    by (unfold sale_one_count; apply Zlength_nonneg).
  assert (HaTwos0 : 0 <= sale_two_count price added)
    by (unfold sale_two_count; apply Zlength_nonneg).
  split.
  - intro Hzero.
    eapply (sale_keep_all_front_ones_bound pivot largestOne
      (sale_two_count price removed) (sale_one_count price added)
      (sale_two_count price added)).
    + exact Hlarge0.
    + exact Hlarge.
    + exact HaOnes0.
    + exact HaTwos0.
    + rewrite Hzero in HremovedCost. lia.
    + rewrite Hzero, HremovedCost in Hloss. rewrite Hzero in Hloss. nia.
    + exact Hgain.
  - intro Hexists.
    eapply (sale_remove_front_one_bound pivot leastOne
      (sale_total price removed) (sale_total price added)).
    + lia.
    + exact Hbudget.
    + assert (Hpenalty : 2 * leastOne - pivot <=
        (2 * leastOne - pivot) * sale_one_count price removed).
      { pose proof (Z.mul_le_mono_nonneg_l 1 (sale_one_count price removed)
          (2 * leastOne - pivot) ltac:(lia) ltac:(lia)). nia. }
      lia.
    + assert (Hpart : sale_one_count price added * (2 * largestOne) <=
        sale_one_count price added * pivot).
      { apply Z.mul_le_mono_nonneg_l; assumption. }
      nia.
Qed.

Fixpoint sale_greedy_indices (price : Z -> Z) (money : Z) (order : list Z) : list Z :=
  match order with
  | [] => []
  | x :: xs =>
      if price x <=? money then x :: sale_greedy_indices price (money - price x) xs
      else sale_greedy_indices price money xs
  end.

Lemma sale_purchase_fold_value : forall value price order money start,
  snd (fold_left (fun current i =>
    if price i <=? fst current then (fst current - price i, snd current + value i)
    else current) order (money, start)) =
  start + sale_total value (sale_greedy_indices price money order).
Proof.
  intros value price order. induction order as [|x xs IH]; intros money start.
  - cbn [fold_left snd sale_greedy_indices]. rewrite sale_total_nil. lia.
  - cbn [fold_left fst snd sale_greedy_indices].
    destruct (price x <=? money).
    + rewrite IH, sale_total_cons. ring.
    + apply IH.
Qed.

Lemma sale_greedy_affordable_prefix : forall price prefix suffix money,
  sale_price_domain price prefix ->
  sale_total price prefix <= money ->
  sale_greedy_indices price money (prefix ++ suffix) =
  prefix ++ sale_greedy_indices price (money - sale_total price prefix) suffix.
Proof.
  intros price prefix. induction prefix as [|x xs IH]; intros suffix money Hprice Hmoney.
  - cbn [app]. rewrite sale_total_nil, Z.sub_0_r. reflexivity.
  - assert (Hxs : sale_price_domain price xs).
    { intros i Hi. apply Hprice. right. exact Hi. }
    assert (Hnonneg : 0 <= sale_total price xs).
    { apply sale_total_nonneg. intros i Hi.
      destruct (Hxs i Hi); lia. }
    rewrite sale_total_cons in Hmoney |- *.
    assert (Hfits : (price x <=? money) = true) by (apply Z.leb_le; lia).
    cbn [app sale_greedy_indices]. rewrite Hfits.
    rewrite IH by (assumption || lia).
    replace (money - (price x + sale_total price xs))
      with (money - price x - sale_total price xs) by ring.
    reflexivity.
Qed.

Lemma sale_greedy_empty_budget : forall price order,
  sale_price_domain price order -> sale_greedy_indices price 0 order = [].
Proof.
  intros price order. induction order as [|x xs IH]; intro Hprice.
  - reflexivity.
  - assert (Hxs : sale_price_domain price xs).
    { intros i Hi. apply Hprice. right. exact Hi. }
    assert (Htest : (price x <=? 0) = false).
    { apply Z.leb_gt. destruct (Hprice x ltac:(left; reflexivity)); lia. }
    cbn [sale_greedy_indices]. rewrite Htest. apply IH. exact Hxs.
Qed.

Lemma sale_greedy_one_budget : forall price order,
  sale_price_domain price order ->
  sale_greedy_indices price 1 order = firstn 1 (filter (fun i => price i =? 1) order).
Proof.
  intros price order. induction order as [|x xs IH]; intro Hprice.
  - reflexivity.
  - assert (Hxs : sale_price_domain price xs).
    { intros i Hi. apply Hprice. right. exact Hi. }
    destruct (Hprice x ltac:(left; reflexivity)) as [Hone | Htwo].
    + assert (Htest : (price x <=? 1) = true) by (apply Z.leb_le; lia).
      cbn [sale_greedy_indices filter]. rewrite Htest, Hone, Z.eqb_refl.
      replace (1 - 1) with 0 by ring.
      rewrite sale_greedy_empty_budget by assumption. reflexivity.
    + assert (Htest : (price x <=? 1) = false) by (apply Z.leb_gt; lia).
      cbn [sale_greedy_indices filter]. rewrite Htest, Htwo.
      change (sale_greedy_indices price 1 xs =
        firstn 1 (filter (fun i => price i =? 1) xs)).
      apply IH. exact Hxs.
Qed.

Definition sale_selected (chosen : list Z) (i : Z) : bool :=
  existsb (Z.eqb i) chosen.

Lemma sale_selected_iff : forall chosen i, sale_selected chosen i = true <-> In i chosen.
Proof.
  intros chosen i. unfold sale_selected. rewrite existsb_exists.
  split.
  - intros [x [Hx Heq]]. apply Z.eqb_eq in Heq. subst x. exact Hx.
  - intro Hi. exists i. split; [exact Hi | apply Z.eqb_refl].
Qed.

Lemma sale_choice_kept : forall prefix suffix chosen,
  NoDup (prefix ++ suffix) -> NoDup chosen -> incl chosen (prefix ++ suffix) ->
  Permutation chosen (filter (sale_selected chosen) prefix ++
                      filter (sale_selected chosen) suffix).
Proof.
  intros prefix suffix chosen Horder Hchosen Hsub.
  rewrite <- filter_app.
  apply NoDup_Permutation.
  - exact Hchosen.
  - apply NoDup_filter. exact Horder.
  - intro i. rewrite filter_In, sale_selected_iff.
    split; [intro Hi; split; [apply Hsub |]; exact Hi | tauto].
Qed.

Lemma sale_total_filter_partition : forall value condition items,
  sale_total value items =
  sale_total value (filter condition items) +
  sale_total value (filter (fun i => negb (condition i)) items).
Proof.
  intros value condition items. induction items as [|x xs IH].
  - reflexivity.
  - cbn [filter]. destruct (condition x); cbn [negb];
      rewrite !sale_total_cons, IH at 1; ring.
Qed.

Lemma sale_one_count_zero : forall price items,
  (forall i, In i items -> price i <> 1) -> sale_one_count price items = 0.
Proof.
  intros price items. induction items as [|x xs IH]; intro Hnone.
  - reflexivity.
  - assert (Hx : (price x =? 1) = false).
    { apply Z.eqb_neq. apply Hnone. left. reflexivity. }
    unfold sale_one_count. cbn [filter]. rewrite Hx.
    apply IH. intros i Hi. apply Hnone. right. exact Hi.
Qed.

Lemma sale_one_slack_maximum :
  forall value price prefix suffix chosen pivot leastOne largestOne,
  NoDup (prefix ++ suffix) ->
  NoDup chosen ->
  incl chosen (prefix ++ suffix) ->
  sale_price_domain price prefix ->
  sale_price_domain price suffix ->
  (forall i, In i prefix -> price i = 1 -> leastOne <= value i) ->
  (forall i, In i prefix -> price i = 2 -> pivot <= value i) ->
  (forall i, In i suffix -> price i = 1 -> value i <= largestOne) ->
  (forall i, In i suffix -> price i = 2 -> value i <= pivot) ->
  0 <= largestOne -> 2 * largestOne <= pivot -> pivot <= 2 * leastOne ->
  ((forall i, In i prefix -> price i <> 1) \/ pivot <= leastOne + largestOne) ->
  sale_total price chosen <= sale_total price prefix + 1 ->
  sale_total value chosen <= sale_total value prefix + largestOne.
Proof.
  intros value price prefix suffix chosen pivot leastOne largestOne Horder Hchosen Hsub
    Hprefix Hsuffix HpreOne HpreTwo HsufOne HsufTwo Htail0 Htail Hleast Hoptimal Hcash.
  set (kept := filter (sale_selected chosen) prefix).
  set (removed := filter (fun i => negb (sale_selected chosen i)) prefix).
  set (added := filter (sale_selected chosen) suffix).
  assert (Hcases : forall measure,
    sale_total measure chosen = sale_total measure kept + sale_total measure added).
  { intro measure.
    rewrite (sale_total_permutation measure _ _ (sale_choice_kept prefix suffix chosen
      Horder Hchosen Hsub)).
    apply sale_total_app. }
  assert (Hparts : forall measure,
    sale_total measure prefix = sale_total measure kept + sale_total measure removed).
  { intro measure. apply sale_total_filter_partition. }
  assert (Hr : incl removed prefix).
  { intros i Hi. unfold removed in Hi. apply filter_In in Hi. tauto. }
  assert (Ha : incl added suffix).
  { intros i Hi. unfold added in Hi. apply filter_In in Hi. tauto. }
  assert (Htransfer : sale_total price added <= sale_total price removed + 1).
  { rewrite Hcases, (Hparts price) in Hcash. lia. }
  pose proof (sale_transfer_once_bound value price removed added pivot leastOne largestOne
    ltac:(intros i Hi; apply Hprefix, Hr, Hi)
    ltac:(intros i Hi; apply Hsuffix, Ha, Hi)
    ltac:(intros i Hi; apply HpreOne, Hr, Hi)
    ltac:(intros i Hi; apply HpreTwo, Hr, Hi)
    ltac:(intros i Hi; apply HsufOne, Ha, Hi)
    ltac:(intros i Hi; apply HsufTwo, Ha, Hi)
    Htail0 Htail Hleast Htransfer) as [Hkeep Hreplace].
  rewrite (Hcases value), (Hparts value).
  assert (Hcount : 0 <= sale_one_count price removed)
    by (unfold sale_one_count; apply Zlength_nonneg).
  destruct (Z.eq_dec (sale_one_count price removed) 0) as [Hnone | Hsome].
  - specialize (Hkeep Hnone). lia.
  - specialize (Hreplace ltac:(lia)).
    destruct Hoptimal as [Habsent | Hbetter].
    + assert (Hnone : sale_one_count price removed = 0).
      { apply sale_one_count_zero. intros i Hi. apply Habsent, Hr, Hi. }
      contradiction.
    + lia.
Qed.

Lemma sale_greedy_first_miss : forall price order money,
  sale_price_domain price order ->
  0 <= money ->
  sale_total price order <= money \/
  exists prefix pivot suffix,
    order = prefix ++ pivot :: suffix /\
    sale_total price prefix <= money /\
    money - sale_total price prefix < price pivot.
Proof.
  intros price order. induction order as [|x xs IH]; intros money Hprice Hmoney.
  - left. rewrite sale_total_nil. exact Hmoney.
  - destruct (Z_le_gt_dec (price x) money) as [Hfits | Hmiss].
    + assert (Hxs : sale_price_domain price xs)
        by (intros i Hi; apply Hprice; right; exact Hi).
      destruct (IH (money - price x) Hxs ltac:(lia)) as
        [Hall | [prefix [pivot [suffix [Horder [Hcost Hremain]]]]]].
      * left. rewrite sale_total_cons. lia.
      * right. exists (x :: prefix), pivot, suffix.
        split; [cbn; now rewrite Horder |].
        rewrite sale_total_cons. split; lia.
    + right. exists [], x, xs.
      split; [reflexivity |]. rewrite sale_total_nil. split; lia.
Qed.

Lemma sale_greedy_included : forall price order money,
  incl (sale_greedy_indices price money order) order.
Proof.
  intros price order. induction order as [|x xs IH]; intros money i Hi.
  - contradiction.
  - cbn [sale_greedy_indices] in Hi.
    destruct (price x <=? money).
    + destruct Hi as [<- | Hi]; [left; reflexivity|].
      right. eapply IH. exact Hi.
    + right. eapply IH. exact Hi.
Qed.

Lemma sale_greedy_nodup : forall price order money,
  NoDup order -> NoDup (sale_greedy_indices price money order).
Proof.
  intros price order. induction order as [|x xs IH]; intros money Hnd.
  - constructor.
  - inversion Hnd as [|? ? Hnot Htail]; subst.
    cbn [sale_greedy_indices]. destruct (price x <=? money).
    + constructor.
      * intro H. apply Hnot. eapply sale_greedy_included. exact H.
      * apply IH. exact Htail.
    + apply IH. exact Htail.
Qed.

Lemma sale_greedy_affordable : forall price order money,
  0 <= money -> sale_total price (sale_greedy_indices price money order) <= money.
Proof.
  intros price order. induction order as [|x xs IH]; intros money Hmoney.
  - cbn [sale_greedy_indices]. rewrite sale_total_nil. exact Hmoney.
  - cbn [sale_greedy_indices]. destruct (price x <=? money) eqn:Hfits.
    + apply Z.leb_le in Hfits. rewrite sale_total_cons.
      pose proof (IH (money - price x) ltac:(lia)). lia.
    + apply IH. exact Hmoney.
Qed.

Lemma sale_scaled_total_bound : forall f g items,
  (forall i, In i items -> f i <= g i) ->
  sale_total f items <= sale_total g items.
Proof.
  intros f g items. induction items as [|x xs IH]; intro H.
  - rewrite !sale_total_nil. lia.
  - rewrite !sale_total_cons.
    pose proof (H x ltac:(left; reflexivity)).
    pose proof (IH ltac:(intros i Hi; apply H; right; exact Hi)). lia.
Qed.

Lemma sale_total_scaled : forall k f items,
  sale_total (fun i => k * f i) items = k * sale_total f items.
Proof.
  intros k f items. induction items as [|x xs IH].
  - rewrite !sale_total_nil. ring.
  - rewrite !sale_total_cons, IH. ring.
Qed.

Lemma sale_zero_slack_maximum :
  forall value price prefix suffix chosen key scale,
  NoDup (prefix ++ suffix) ->
  NoDup chosen ->
  incl chosen (prefix ++ suffix) ->
  0 <= key -> 0 < scale ->
  (forall i, In i prefix -> key * price i <= scale * value i) ->
  (forall i, In i suffix -> scale * value i <= key * price i) ->
  sale_total price chosen <= sale_total price prefix ->
  sale_total value chosen <= sale_total value prefix.
Proof.
  intros value price prefix suffix chosen key scale Horder Hchosen Hsub
    Hkey Hscale Hpre Hsuf Hbudget.
  set (kept := filter (sale_selected chosen) prefix).
  set (removed := filter (fun i => negb (sale_selected chosen i)) prefix).
  set (added := filter (sale_selected chosen) suffix).
  assert (Hparts : forall f,
    sale_total f chosen = sale_total f kept + sale_total f added /\
    sale_total f prefix = sale_total f kept + sale_total f removed).
  { intro f. split.
    - rewrite (sale_total_permutation f _ _ (sale_choice_kept prefix suffix chosen
        Horder Hchosen Hsub)). apply sale_total_app.
    - apply sale_total_filter_partition. }
  assert (Hr : key * sale_total price removed <= scale * sale_total value removed).
  { rewrite <- !sale_total_scaled. apply sale_scaled_total_bound.
    intros i Hi. apply Hpre. unfold removed in Hi. apply filter_In in Hi. tauto. }
  assert (Ha : scale * sale_total value added <= key * sale_total price added).
  { rewrite <- !sale_total_scaled. apply sale_scaled_total_bound.
    intros i Hi. apply Hsuf. unfold added in Hi. apply filter_In in Hi. tauto. }
  destruct (Hparts price) as [HcostChosen HcostPrefix].
  destruct (Hparts value) as [HvalueChosen HvaluePrefix].
  assert (Hp : key * sale_total price added <= key * sale_total price removed).
  { apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Hv : sale_total value added <= sale_total value removed) by nia.
  lia.
Qed.

Lemma sale_all_bought_maximum : forall value order chosen,
  NoDup order -> NoDup chosen -> incl chosen order ->
  (forall i, In i order -> 0 <= value i) ->
  sale_total value chosen <= sale_total value order.
Proof.
  intros value order chosen Horder Hchosen Hsub Hvalue.
  pose proof (sale_choice_kept order [] chosen) as Hselect.
  rewrite !app_nil_r in Hselect. cbn [filter] in Hselect.
  rewrite (sale_total_permutation value _ _ (Hselect Horder Hchosen Hsub)).
  pose proof (sale_total_filter_partition value (sale_selected chosen) order) as Hsplit.
  assert (Hrest : 0 <= sale_total value (filter (fun i => negb (sale_selected chosen i)) order)).
  { apply sale_total_nonneg. intros i Hi. apply filter_In in Hi. apply Hvalue. tauto. }
  lia.
Qed.

Lemma sale_swap_before_miss : forall value price prefix pivot suffix one,
  NoDup (prefix ++ pivot :: suffix) ->
  In one prefix ->
  price one = 1 ->
  price pivot = 2 ->
  exists candidate, NoDup candidate /\ incl candidate (prefix ++ pivot :: suffix) /\
    sale_total price candidate = sale_total price prefix + 1 /\
    sale_total value candidate = sale_total value prefix - value one + value pivot.
Proof.
  intros value price prefix pivot suffix one Horder Hone HpriceOne HpricePivot.
  destruct (in_split _ _ Hone) as [before [after Hprefix]].
  subst prefix.
  exists ((before ++ after) ++ [pivot]).
  assert (Hbase : NoDup (before ++ one :: after)).
  { eapply NoDup_app_remove_r. exact Horder. }
  assert (Hnpivot : ~ In pivot (before ++ one :: after ++ suffix)).
  { eapply NoDup_remove_2 in Horder.
    rewrite <- app_assoc in Horder. exact Horder. }
  split.
  - apply NoDup_app.
    + eapply NoDup_remove_1. exact Hbase.
    + repeat constructor. intro H. exact H.
    + intros x Hx Hpivot. cbn in Hpivot. destruct Hpivot as [<- | []].
      apply Hnpivot. apply in_app_iff in Hx. apply in_app_iff.
      destruct Hx as [Hbefore | Hafter].
      * left. exact Hbefore.
      * right. right. apply in_app_iff. left. exact Hafter.
  - split.
    + intros i Hi. apply in_app_iff in Hi. apply in_app_iff.
      destruct Hi as [Hi | Hi].
      * left. apply in_app_iff in Hi. apply in_app_iff.
        destruct Hi as [Hi | Hi]; [left; exact Hi | right; right; exact Hi].
      * right. cbn in Hi. destruct Hi as [<- | []]. left. reflexivity.
    + split; rewrite !sale_total_app; rewrite !sale_total_cons, !sale_total_nil.
      * rewrite HpriceOne, HpricePivot. lia.
      * lia.
Qed.

Definition sale_ordered_indices (a w order : list Z) : Prop :=
  forall u v, 0 <= u < v -> v < Zlength order ->
    sale_before a w (Znth u order 0) (Znth v order 0).

Lemma sale_ordered_indices_strong : forall a w order,
  sale_ordered_indices a w order -> StronglySorted (sale_before a w) order.
Proof.
  intros a w order. induction order as [|x xs IH]; intro H.
  - constructor.
  - constructor.
    + apply IH. intros u v Huv Hv.
      pose proof (H (u + 1) (v + 1) ltac:(lia)
        ltac:(rewrite Zlength_cons; lia)) as Hbefore.
      rewrite !Znth_cons in Hbefore by lia.
      replace (u + 1 - 1) with u in Hbefore by lia.
      replace (v + 1 - 1) with v in Hbefore by lia.
      exact Hbefore.
    + apply Forall_forall. intros y Hy.
      destruct (In_Znth_index__count_semantics xs y 0 Hy) as [v [Hindex Hnth]].
      pose proof (H 0 (v + 1) ltac:(lia) ltac:(rewrite Zlength_cons; lia)) as Hbefore.
      change (sale_before a w x (Znth (v + 1) (x :: xs) 0)) in Hbefore.
      rewrite Znth_cons in Hbefore by lia.
      replace (v + 1 - 1) with v in Hbefore by lia.
      rewrite Hnth in Hbefore. exact Hbefore.
Qed.

Lemma sale_sorted_filter : forall (rel : Z -> Z -> Prop) test order,
  StronglySorted rel order -> StronglySorted rel (filter test order).
Proof.
  intros rel test order Hsorted. induction Hsorted as [|x xs Hxs IH Hall].
  - constructor.
  - cbn [filter]. destruct (test x).
    + constructor; [exact IH|].
      apply Forall_forall. intros y Hy.
      apply filter_In in Hy as [Hy _]. eapply Forall_forall; eauto.
    + exact IH.
Qed.

Lemma sale_sorted_append_parts : forall (rel : Z -> Z -> Prop) prefix suffix,
  StronglySorted rel (prefix ++ suffix) ->
  StronglySorted rel prefix /\ StronglySorted rel suffix /\
  (forall i j, In i prefix -> In j suffix -> rel i j).
Proof.
  intros rel prefix. induction prefix as [|x xs IH]; intros suffix H.
  - cbn in H. split; [apply SSorted_nil |].
    split; [exact H | intros i j Hi; contradiction].
  - cbn in H. inversion H as [|? ? Htail Hall]; subst.
    destruct (IH suffix Htail) as [Hpre [Hpost Hcross]].
    split.
    + constructor; [exact Hpre |].
      apply Forall_forall. intros i Hi.
      eapply Forall_forall; [exact Hall|]. apply in_app_iff. left. exact Hi.
    + split; [exact Hpost|].
      intros i j [<- | Hi] Hj.
      * eapply Forall_forall; [exact Hall|]. apply in_app_iff. right. exact Hj.
      * exact (Hcross i j Hi Hj).
Qed.

Lemma sale_ordered_density_bound : forall a w x y,
  sale_before a w x y ->
  Znth y a 0 * Znth x w 0 <= Znth x a 0 * Znth y w 0.
Proof.
  intros a w x y H. unfold sale_before in H. lia.
Qed.

Lemma sale_same_price_value_order : forall a w x y,
  Znth x w 0 = 1 \/ Znth x w 0 = 2 ->
  Znth x w 0 = Znth y w 0 ->
  sale_before a w x y ->
  Znth y a 0 <= Znth x a 0.
Proof.
  intros a w x y Hprice Heq Hbefore.
  pose proof (sale_ordered_density_bound _ _ _ _ Hbefore) as H.
  rewrite <- Heq in H. destruct Hprice as [Hprice | Hprice]; rewrite Hprice in H; lia.
Qed.

Lemma sale_one_precedes_two : forall a w x y,
  Znth x w 0 = 1 -> Znth y w 0 = 2 ->
  0 < Znth x a 0 ->
  sale_before a w x y <-> Znth y a 0 < 2 * Znth x a 0.
Proof.
  intros a w x y Hx Hy Hpositive.
  unfold sale_before. rewrite Hx, Hy. split; [lia | intro H; left; lia].
Qed.

Lemma sale_order_indices_iff : forall n order i,
  Permutation order (Zrange 0 n) ->
  In i order <-> 0 <= i < n.
Proof.
  intros n order i Hperm.
  rewrite (In_Zrange 0 n i).
  split; intro Hin.
  - eapply Permutation_in; [exact Hperm | exact Hin].
  - eapply Permutation_in; [apply Permutation_sym; exact Hperm | exact Hin].
Qed.

Lemma sale_spec_choice_maximum : forall a w n m order,
  Zlength a = n ->
  Zlength w = n ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  0 <= m ->
  Permutation order (Zrange 0 n) ->
  sale_ordered_indices a w order ->
  (sale_good a w m <->
   forall chosen, NoDup chosen -> incl chosen order ->
     sale_total (fun i => Znth i w 0) chosen <= m ->
     sale_total (fun i => Znth i a 0) chosen <= sale_purchase a w order m).
Proof.
  intros a w n m order Ha Hw Hav Hwv Hm Hperm Hsorted.
  rewrite (sale_good_canonical__count_semantics a w m n order Ha Hw Hav Hwv Hperm Hsorted).
  unfold max_value_of_subset, max_object_of_subset.
  split.
  - intros [best [[Hvalid Hstrong] Hvalue]] chosen Hchosen Hsub Hcash.
    rewrite <- Hvalue.
    apply Hstrong. split; [exact Hchosen|]. split; [|exact Hcash].
    intros i Hi. rewrite Ha. apply (proj1 (sale_order_indices_iff n order i Hperm)).
    exact (Hsub i Hi).
  - intro Hmax.
    set (greedy := sale_greedy_indices (fun i => Znth i w 0) m order).
    assert (Horder : NoDup order).
    { eapply Permutation_NoDup.
      - apply Permutation_sym. exact Hperm.
      - apply NoDup_Zrange. }
    exists greedy. split.
    + split.
      * split.
        -- apply sale_greedy_nodup. exact Horder.
        -- split.
           ++ intros i Hi. rewrite Ha. apply (proj1 (sale_order_indices_iff n order i Hperm)).
              eapply sale_greedy_included. exact Hi.
           ++ exact (sale_greedy_affordable _ _ _ Hm).
      * intros b [Hdup [Hidx Hcash]].
        change (sale_total (fun i => Znth i a 0) b <= sale_total (fun i => Znth i a 0) greedy).
        replace (sale_total (fun i => Znth i a 0) greedy) with (sale_purchase a w order m).
        -- apply Hmax; [exact Hdup| |exact Hcash].
           intros i Hi. apply (proj2 (sale_order_indices_iff n order i Hperm)).
           specialize (Hidx i Hi). rewrite Ha in Hidx. exact Hidx.
        -- unfold sale_purchase, greedy. rewrite sale_purchase_fold_value. lia.
    + unfold sale_purchase, greedy. rewrite sale_purchase_fold_value, Z.add_0_l.
      reflexivity.
Qed.

Lemma sale_first_one_is_largest : forall a w suffix,
  StronglySorted (sale_before a w) suffix ->
  let ones := filter (fun i => Znth i w 0 =? 1) suffix in
  ((firstn 1 ones = []) /\ (forall j, In j suffix -> Znth j w 0 <> 1)) \/
  exists j, firstn 1 ones = [j] /\ In j suffix /\ Znth j w 0 = 1 /\
    (forall k, In k suffix -> Znth k w 0 = 1 -> k <> j -> sale_before a w j k).
Proof.
  intros a w suffix Hsorted. cbv zeta.
  pose proof (sale_sorted_filter (sale_before a w) (fun i => Znth i w 0 =? 1)
    suffix Hsorted) as Hfilter.
  destruct (filter (fun i => Znth i w 0 =? 1) suffix) as [|j rest] eqn:Heq.
  - left. split; [reflexivity|].
    intros k Hk Hprice.
    assert (Hin : In k (filter (fun i => Znth i w 0 =? 1) suffix)).
    { apply filter_In. split; [exact Hk|apply Z.eqb_eq; exact Hprice]. }
    rewrite Heq in Hin. contradiction.
  - right. exists j. split; [reflexivity|].
    assert (Hin : In j (filter (fun i => Znth i w 0 =? 1) suffix))
      by (rewrite Heq; left; reflexivity).
    apply filter_In in Hin as [Hj Hprice].
    apply Z.eqb_eq in Hprice.
    split; [exact Hj|]. split; [exact Hprice|].
    intros k Hk Hpricek Hne.
    inversion Hfilter as [|? ? _ Hall]; subst.
    assert (Hkin : In k (filter (fun i => Znth i w 0 =? 1) suffix)).
    { apply filter_In. split; [exact Hk|apply Z.eqb_eq; exact Hpricek]. }
    rewrite Heq in Hkin. destruct Hkin as [Hbad | Hgood]; [congruence |].
    exact ((proj1 (Forall_forall _ _) Hall) k Hgood).
Qed.

Lemma sale_last_one_is_smallest : forall a w prefix,
  StronglySorted (sale_before a w) prefix ->
  (forall i, In i prefix -> Znth i w 0 <> 1) \/
  exists one, In one prefix /\ Znth one w 0 = 1 /\
    (forall i, In i prefix -> Znth i w 0 = 1 -> i <> one -> sale_before a w i one).
Proof.
  intros a w prefix H. induction H as [|x xs Hxs IH Hall].
  - left. intros i Hi. contradiction.
  - destruct IH as [Hnone | [other [Hother [HotherPrice Hafter]]]].
    + destruct (Z.eq_dec (Znth x w 0) 1) as [Hprice | Hnot].
      * right. exists x. repeat split; try (left; reflexivity); [exact Hprice|].
        intros i [<- | Hi] Hpi Hix.
        -- contradiction.
        -- exfalso. exact (Hnone i Hi Hpi).
      * left. intros i [<- | Hi]; [exact Hnot|exact (Hnone i Hi)].
    + right. exists other. split; [right; exact Hother|].
      split; [exact HotherPrice|].
      intros i [<- | Hi] Hprice Hneq.
      * exact ((proj1 (Forall_forall _ _) Hall) other Hother).
      * exact (Hafter i Hi Hprice Hneq).
Qed.

Lemma sale_before_cut_with_one_left :
  forall a w n m prefix pivot suffix,
  Zlength a = n ->
  Zlength w = n ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  0 <= m ->
  Permutation (prefix ++ pivot :: suffix) (Zrange 0 n) ->
  sale_ordered_indices a w (prefix ++ pivot :: suffix) ->
  Znth pivot w 0 = 2 ->
  sale_total (fun i => Znth i w 0) prefix = m - 1 ->
  let tail := sale_total (fun i => Znth i a 0)
    (firstn 1 (filter (fun i => Znth i w 0 =? 1) (pivot :: suffix))) in
  ~ sale_good a w m <->
  exists one, In one prefix /\ Znth one w 0 = 1 /\
    (forall i, In i prefix -> Znth i w 0 = 1 -> i <> one -> sale_before a w i one) /\
    Znth one a 0 + tail < Znth pivot a 0.
Proof.
  intros a w n m prefix pivot suffix Ha Hw Hav Hwv Hm Hperm Hsorted
    HpivotPrice Hcost.
  cbv zeta.
  set (order := prefix ++ pivot :: suffix) in *.
  set (price := fun i => Znth i w 0) in *.
  set (value := fun i => Znth i a 0) in *.
  change (price pivot = 2) in HpivotPrice.
  set (tail := sale_total value (firstn 1 (filter (fun i => price i =? 1) (pivot :: suffix)))).
  assert (Horder : NoDup order).
  { eapply Permutation_NoDup; [apply Permutation_sym; exact Hperm|apply NoDup_Zrange]. }
  assert (Hindex : forall i, In i order -> 0 <= i < n).
  { intros i Hi. exact (proj1 (sale_order_indices_iff n order i Hperm) Hi). }
  assert (Hdomain : sale_price_domain price order) by (intros i Hi; apply Hwv, Hindex, Hi).
  assert (Hprefix : sale_price_domain price prefix).
  { intros i Hi. apply Hdomain. unfold order. apply in_app_iff. left. exact Hi. }
  assert (Hsuffix : sale_price_domain price (pivot :: suffix)).
  { intros i Hi. apply Hdomain. unfold order. apply in_app_iff. right. exact Hi. }
  assert (Hpositive : forall i, In i order -> 0 < value i).
  { intros i Hi. pose proof (Hav i (Hindex i Hi)). unfold value. lia. }
  assert (HpivotIn : In pivot order)
    by (unfold order; apply in_app_iff; right; left; reflexivity).
  assert (HA : 0 < value pivot) by (apply Hpositive; exact HpivotIn).
  pose proof (sale_ordered_indices_strong a w order Hsorted) as Hordered.
  destruct (sale_sorted_append_parts (sale_before a w) prefix (pivot :: suffix) Hordered)
    as [HprefixSorted [HsuffixSorted Hcross]].
  assert (Hbefore : forall i, In i prefix -> sale_before a w i pivot).
  { intros i Hi. apply Hcross; [exact Hi | left; reflexivity]. }
  assert (Hafter : forall i, In i suffix -> sale_before a w pivot i).
  { intros i Hi. inversion HsuffixSorted as [|? ? _ Hrel]; subst.
    exact ((proj1 (Forall_forall _ _) Hrel) i Hi). }
  assert (HpreTwo : forall i, In i prefix -> price i = 2 -> value pivot <= value i).
  { intros i Hi Hpi. pose proof (sale_ordered_density_bound a w i pivot (Hbefore i Hi)) as H.
    change (value pivot * price i <= value i * price pivot) in H.
    rewrite Hpi, HpivotPrice in H. lia. }
  assert (HpostTwo : forall i, In i (pivot :: suffix) -> price i = 2 -> value i <= value pivot).
  { intros i [<- | Hi] Hpi; [lia|].
    pose proof (sale_ordered_density_bound a w pivot i (Hafter i Hi)) as H.
    change (value i * price pivot <= value pivot * price i) in H.
    rewrite Hpi, HpivotPrice in H. lia. }
  assert (Htail : 0 <= tail /\ 2 * tail <= value pivot /\
                   (forall i, In i (pivot :: suffix) -> price i = 1 -> value i <= tail)).
  { unfold tail.
    destruct (sale_first_one_is_largest a w (pivot :: suffix) HsuffixSorted)
      as [[Hnone Hempty] | [first [Hsome [Hfirst [Hfp Hgreatest]]]]].
    - change (firstn 1 (filter (fun i => price i =? 1) (pivot :: suffix)) = []) in Hnone.
      rewrite Hnone, sale_total_nil. repeat split; try lia.
      intros i Hi Hpi. exfalso. exact (Hempty i Hi Hpi).
    - change (firstn 1 (filter (fun i => price i =? 1) (pivot :: suffix)) = [first]) in Hsome.
      change (price first = 1) in Hfp.
      rewrite Hsome, sale_total_cons, sale_total_nil, Z.add_0_r.
      assert (Hpos : 0 < value first).
      { apply Hpositive. unfold order. apply in_app_iff. right. exact Hfirst. }
      assert (Hhalf : 2 * value first <= value pivot).
      { destruct Hfirst as [Heq | Hin].
        - subst first. lia.
        - pose proof (sale_ordered_density_bound a w pivot first (Hafter first Hin)) as H.
          change (value first * price pivot <= value pivot * price first) in H.
          rewrite HpivotPrice, Hfp in H. lia. }
      repeat split; try lia.
      intros i Hi Hpi. destruct (Z.eq_dec i first) as [-> | Hne]; [lia|].
      apply (sale_same_price_value_order a w first i).
      + left. exact Hfp.
      + change (price first = price i). rewrite Hfp, Hpi. reflexivity.
      + exact (Hgreatest i Hi Hpi Hne). }
  destruct Htail as [Htail0 [HtailHalf HpostOne]].
  assert (Hpurchase : sale_purchase a w order m = sale_total value prefix + tail).
  { unfold sale_purchase. rewrite sale_purchase_fold_value, Z.add_0_l.
    change (sale_total value (sale_greedy_indices price m order) =
      sale_total value prefix + tail).
    unfold order. rewrite sale_greedy_affordable_prefix by (assumption || lia).
    replace (m - sale_total price prefix) with 1 by lia.
    rewrite sale_greedy_one_budget by assumption.
    rewrite sale_total_app. reflexivity. }
  pose proof (sale_spec_choice_maximum a w n m order Ha Hw Hav Hwv Hm Hperm Hsorted)
    as Hspec.
  split.
  - intros Hnot.
    destruct (sale_last_one_is_smallest a w prefix HprefixSorted)
      as [Habsent | [one [Hone [HonePrice Hsmallest]]]].
    + exfalso. apply Hnot. apply Hspec.
      intros chosen Hdup Hsub Hmoney.
      change (sale_total price chosen <= m) in Hmoney. rewrite Hpurchase.
      eapply (sale_one_slack_maximum value price prefix (pivot :: suffix) chosen
        (value pivot) (value pivot) tail); try assumption; try lia.
      * intros i Hi Hpi. exfalso. exact (Habsent i Hi Hpi).
    + destruct (Z_le_gt_dec (value pivot) (value one + tail)) as [Hnobetter | Hbetter].
      * exfalso. apply Hnot. apply Hspec.
        intros chosen Hdup Hsub Hmoney.
        change (sale_total price chosen <= m) in Hmoney. rewrite Hpurchase.
        assert (Hhalf : value pivot <= 2 * value one).
        { assert (HonePositive : 0 < value one)
            by (apply Hpositive; unfold order; apply in_app_iff; left; exact Hone).
          pose proof (proj1 (sale_one_precedes_two a w one pivot
            HonePrice HpivotPrice HonePositive) (Hbefore one Hone)). lia. }
        eapply (sale_one_slack_maximum value price prefix (pivot :: suffix) chosen
          (value pivot) (value one) tail); try assumption; try lia.
        -- intros i Hi Hpi. destruct (Z.eq_dec i one) as [-> | Hne]; [lia|].
           apply (sale_same_price_value_order a w i one).
           ++ left. exact Hpi.
           ++ change (price one = 1) in HonePrice.
              change (price i = price one). rewrite Hpi, HonePrice. reflexivity.
           ++ exact (Hsmallest i Hi Hpi Hne).
      * exists one. repeat split; try assumption.
        change (value one + tail < value pivot). lia.
  - intros [one [Hone [HonePrice [_ Hbetter]]]] Hgood.
    change (value one + tail < value pivot) in Hbetter.
    pose proof (proj1 Hspec Hgood) as Hmax.
    destruct (sale_swap_before_miss value price prefix pivot suffix one Horder Hone
      HonePrice HpivotPrice) as [chosen [Hdup [Hsub [Hprice Hvalue]]]].
    specialize (Hmax chosen Hdup Hsub ltac:(change (sale_total price chosen <= m); lia)).
    change (sale_total value chosen <= sale_purchase a w order m) in Hmax.
    rewrite Hpurchase, Hvalue in Hmax.
    lia.
Qed.

Definition sale_critical_cut (a w order : list Z) (m : Z)
    (prefix : list Z) (pivot : Z) (suffix : list Z) (one : Z) : Prop :=
  order = prefix ++ pivot :: suffix /\
  Znth pivot w 0 = 2 /\
  sale_total (fun i => Znth i w 0) prefix = m - 1 /\
  In one prefix /\
  Znth one w 0 = 1 /\
  (forall i, In i prefix -> Znth i w 0 = 1 -> i <> one -> sale_before a w i one) /\
  Znth one a 0 +
    sale_total (fun i => Znth i a 0)
      (firstn 1 (filter (fun i => Znth i w 0 =? 1) (pivot :: suffix))) <
  Znth pivot a 0.

Lemma sale_good_or_critical_cut : forall a w n m order,
  Zlength a = n ->
  Zlength w = n ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  0 <= m ->
  Permutation order (Zrange 0 n) ->
  sale_ordered_indices a w order ->
  (~ sale_good a w m <->
   exists prefix pivot suffix one, sale_critical_cut a w order m prefix pivot suffix one).
Proof.
  intros a w n m order Ha Hw Hav Hwv Hm Hperm Hsorted.
  split.
  2: { intros [prefix [pivot [suffix [one Hcut]]]].
       unfold sale_critical_cut in Hcut.
       destruct Hcut as [-> [Hp [Hcost [Hone [Hpo [Hlast Hprofit]]]]]].
       apply (proj2 (sale_before_cut_with_one_left a w n m prefix pivot suffix
         Ha Hw Hav Hwv Hm Hperm Hsorted Hp Hcost)).
       exists one. tauto. }
  intro Hnot.
  pose proof (sale_spec_choice_maximum a w n m order Ha Hw Hav Hwv Hm Hperm Hsorted) as Hspec.
  set (price := fun i => Znth i w 0).
  set (value := fun i => Znth i a 0).
  assert (Hnd : NoDup order).
  { eapply Permutation_NoDup; [apply Permutation_sym; exact Hperm|apply NoDup_Zrange]. }
  assert (Hidx : forall i, In i order -> 0 <= i < n)
    by (intro i; exact (proj1 (sale_order_indices_iff n order i Hperm))).
  assert (Hvals : forall i, In i order -> 0 < value i).
  { intros i Hi. unfold value. pose proof (Hav i (Hidx i Hi)). lia. }
  assert (Hprices : sale_price_domain price order).
  { intros i Hi. apply Hwv, Hidx, Hi. }
  destruct (sale_greedy_first_miss price order m Hprices Hm) as
    [Hfits | [prefix [pivot [suffix [Hsplit [Hcost Hmiss]]]]]].
  - exfalso. apply Hnot, Hspec.
    intros chosen Hchosen Hsub _.
    assert (Hgreed : sale_greedy_indices price m order = order).
    { pose proof (sale_greedy_affordable_prefix price order [] m Hprices Hfits) as H.
      rewrite app_nil_r in H. cbn [sale_greedy_indices] in H.
      rewrite app_nil_r in H. exact H. }
    unfold sale_purchase. rewrite sale_purchase_fold_value, Z.add_0_l.
    change (sale_total value chosen <= sale_total value (sale_greedy_indices price m order)).
    rewrite Hgreed. apply sale_all_bought_maximum; try assumption.
    intros i Hi. specialize (Hvals i Hi). lia.
  - subst order.
    assert (Hpivot : In pivot (prefix ++ pivot :: suffix))
      by (apply in_app_iff; right; left; reflexivity).
    assert (HpricePivot : price pivot = 1 \/ price pivot = 2)
      by (apply Hprices; exact Hpivot).
    assert (HprePrice : sale_price_domain price prefix)
      by (intros i Hi; apply Hprices; apply in_app_iff; left; exact Hi).
    assert (HsufPrice : sale_price_domain price (pivot :: suffix))
      by (intros i Hi; apply Hprices; apply in_app_iff; right; exact Hi).
    destruct (Z.eq_dec (m - sale_total price prefix) 0) as [Hzero | Hone].
    + exfalso. apply Hnot, Hspec.
      intros chosen Hchosen Hsub Hcash.
      change (sale_total price chosen <= m) in Hcash.
      assert (Hgreed : sale_greedy_indices price m (prefix ++ pivot :: suffix) = prefix).
      { rewrite sale_greedy_affordable_prefix by assumption.
        rewrite Hzero, sale_greedy_empty_budget by assumption.
        apply app_nil_r. }
      unfold sale_purchase. rewrite sale_purchase_fold_value, Z.add_0_l.
      change (sale_total value chosen <=
        sale_total value (sale_greedy_indices price m (prefix ++ pivot :: suffix))).
      rewrite Hgreed.
      pose proof (sale_ordered_indices_strong a w _ Hsorted) as Hord.
      destruct (sale_sorted_append_parts _ prefix (pivot :: suffix) Hord)
        as [_ [Hafter Hbefore]].
      eapply (sale_zero_slack_maximum value price prefix (pivot :: suffix) chosen
        (value pivot) (price pivot)); try assumption; try lia.
      * specialize (Hvals pivot Hpivot). lia.
      * intros i Hi.
        pose proof (sale_ordered_density_bound a w i pivot
          (Hbefore i pivot Hi ltac:(left; reflexivity))) as H.
        change (value pivot * price i <= value i * price pivot) in H. nia.
      * intros i [<- | Hi]; [lia |].
        inversion Hafter as [|? ? _ Hforall]; subst.
        pose proof (sale_ordered_density_bound a w pivot i
          ((proj1 (Forall_forall _ _) Hforall) i Hi)) as H.
        change (value i * price pivot <= value pivot * price i) in H. nia.
    + assert (Hpivot2 : price pivot = 2) by lia.
      assert (Hcost1 : sale_total price prefix = m - 1) by lia.
      pose proof (proj1
        (sale_before_cut_with_one_left a w n m prefix pivot suffix
          Ha Hw Hav Hwv Hm Hperm Hsorted Hpivot2 Hcost1) Hnot) as Hbad.
      destruct Hbad as [one Hbad].
      exists prefix, pivot, suffix, one.
      unfold sale_critical_cut. repeat split; try assumption; tauto.
Qed.
