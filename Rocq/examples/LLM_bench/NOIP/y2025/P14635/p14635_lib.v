From Stdlib Require Export ZArith List Sorting.Permutation.
From AUXLib Require Export ListLib.
From MaxMinLib Require Export MaxMin.
Import ListNotations.
Local Open Scope Z_scope.
(* Each purchase vector is ordered by candy kind. The alternating price is
   expressed by its complete two-candy blocks and possible leftover candy. *)
Definition PurchaseCost (odd even quantities : list Z) : Z :=
  sum
    (map
      (fun item =>
        let x := fst item in
        let y := fst (snd item) in
        let q := snd (snd item) in
        (q / 2) * (x + y) + (q - 2 * (q / 2)) * x)
      (combine odd (combine even quantities))).

Definition MaximumAffordableCandyCount (odd even : list Z) (budget answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun quantities : list Z =>
      Zlength quantities = Zlength odd /\
      Forall (Z.le 0) quantities /\
      PurchaseCost odd even quantities <= budget)
    sum answer.

(* The sentinel participates in the empty-prefix minimum, allowing the scan
   to start before any kind has been inspected. For a nonempty full input the
   real pair minimum is attained and never exceeds the sentinel. *)
Definition CheapestPairPrefix (odd even : list Z) (limit price : Z) : Prop :=
  min_value_of_subset Z.le
    (fun value : Z =>
      value = 2000000000 \/
      exists index,
        0 <= index < limit /\ value = Znth index odd 0 + Znth index even 0)
    (fun value => value) price.

(* Candidate odd leftovers are exactly the distinct-kind sorted prefixes.
   This auxiliary extremum does not replace MaximumAffordableCandyCount's full vector domain. *)
Definition PrefixBest (sorted : list Z) (budget pair limit answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun singles : Z =>
      0 <= singles < limit /\
      singles <= Zlength sorted /\
      sum (sublist 0 singles sorted) <= budget)
    (fun singles => singles + 2 * ((budget - sum (sublist 0 singles sorted)) / pair))
    answer.

(* Merge progress: consumed left/right multisets have formed a sorted prefix,
   every output element is below each still pending input element. *)
Definition MergePrefix (values buffer : list Z)
    (begin middle finish left right output : Z) : Prop :=
  output = left + right - middle /\
  Permutation
    ((sublist begin left values) ++ (sublist middle right values))
    (sublist begin output buffer) /\
  increasing (sublist begin output buffer) /\
  Forall
    (fun value =>
      Forall (Z.le value)
        ((sublist left middle values) ++ (sublist right finish values)))
    (sublist begin output buffer).




From Stdlib Require Import Lia.
Require Import Stdlib.micromega.Lia.
Require Import Stdlib.micromega.Psatz.
Lemma quot2_nonneg__recursive_sort_entry : forall a : Z,
  0 <= a -> 0 <= a ÷ 2.
Proof.
  intros a Ha.
  pose proof (Z.quot_rem a 2 (ltac:(lia))) as Hqr.
  pose proof (Z.rem_bound_pos_pos a 2 (ltac:(lia)) (ltac:(lia))) as Hrn.
  lia.
Qed.
Lemma quot2_le_self__recursive_sort_entry : forall a : Z,
  0 <= a -> a ÷ 2 <= a.
Proof.
  intros a Ha.
  pose proof (Z.quot_rem a 2 (ltac:(lia))) as Hqr.
  pose proof (Z.rem_bound_pos_pos a 2 (ltac:(lia)) (ltac:(lia))) as Hrn.
  lia.
Qed.
Lemma quot_lt_self__recursive_sort_entry : forall a : Z,
  1 < a -> a ÷ 2 < a.
Proof.
  intros a Ha.
  pose proof (Z.quot_rem a 2 (ltac:(lia))) as Hqr.
  pose proof (Z.rem_bound_pos_pos a 2 (ltac:(lia)) (ltac:(lia))) as Hrb.
  lia.
Qed.
Lemma quot_ge_one__recursive_sort_entry : forall a : Z,
  2 <= a -> 1 <= a ÷ 2.
Proof.
  intros a Ha.
  pose proof (Z.quot_rem a 2 (ltac:(lia))) as Hqr.
  pose proof (Z.rem_bound_pos_pos a 2 (ltac:(lia)) (ltac:(lia))) as Hrb.
  lia.
Qed.
Lemma sublist_eq_Znth__recursive_sort_entry : forall (l1 l2 : list Z) (lo hi : Z),
  0 <= lo -> lo <= hi -> hi <= Zlength l1 -> hi <= Zlength l2 ->
  (forall i, lo <= i < hi -> Znth i l1 0 = Znth i l2 0) ->
  sublist lo hi l1 = sublist lo hi l2.
Proof.
  intros l1 l2 lo hi Hlo Hle Hl1 Hl2 Hz.
  apply (proj2 (list_eq_ext (sublist lo hi l1) (sublist lo hi l2) 0)).
  split.
  - repeat rewrite Zlength_sublist by lia. lia.
  - intros i Hi.
    assert (Hi' : 0 <= i < hi - lo) by
      (rewrite Zlength_sublist in Hi by lia; exact Hi).
    rewrite (@Znth_sublist_lt Z 0 lo hi l1 i) by lia.
    rewrite (@Znth_sublist_lt Z 0 lo hi l2 i) by lia.
    apply Hz; lia.
Qed.
Lemma Forall_sublist__recursive_sort_entry : forall (P : Z -> Prop) (l : list Z) (lo hi a b c : Z),
  0 <= a -> a <= lo -> lo <= hi -> hi <= b -> b <= c -> c <= Zlength l ->
  Forall P (sublist a b l) -> Forall P (sublist lo hi l).
Proof.
  intros P l lo hi a b c Ha Halo Hlohi0 Hhib Hbc Hlen Hall.
  assert (Hlohi : 0 <= lo <= hi) by lia.
  assert (Hab : 0 <= a <= b) by lia.
  assert (Hbz : b <= Zlength l) by lia.
  assert (Hsplit1 : sublist a b l = sublist a lo l ++ sublist lo b l) by
    (apply sublist_split; lia).
  assert (Hsplit2 : sublist lo b l = sublist lo hi l ++ sublist hi b l) by
    (apply sublist_split; lia).
  rewrite Hsplit1 in Hall. apply Forall_app in Hall; destruct Hall as (_ & Hall).
  rewrite Hsplit2 in Hall. apply Forall_app in Hall; destruct Hall as (Hall & _).
  exact Hall.
Qed.
Lemma Forall_perm__recursive_sort_entry : forall (P : Z -> Prop) (l1 l2 : list Z),
  Permutation l1 l2 -> Forall P l1 -> Forall P l2.
Proof.
  intros P l1 l2 Hperm Hall.
  revert Hall. induction Hperm; intros Hall.
  - exact Hall.
  - inversion Hall; subst. constructor; [assumption | apply IHHperm; assumption].
  - inversion Hall as [| ? ? Hx Hallrest]; inversion Hallrest as [| ? ? Hy Halltail]; subst.
    constructor.
    + exact Hy.
    + constructor; [exact Hx | exact Halltail].
  - apply IHHperm2. apply IHHperm1. exact Hall.
Qed.
Lemma perm_slice_extend_right__recursive_sort_entry : forall (l1 l2 : list Z) (lo hi : Z),
  0 <= lo -> lo < hi -> hi <= Zlength l1 ->
  Permutation (sublist lo hi l1) (sublist lo hi l2) ->
  hi <= Zlength l2.
Proof.
  intros l1 l2 lo hi Hlo Hlt Hlen Hperm.
  pose proof (f_equal Z.of_nat (Permutation_length Hperm)) as Hz.
  repeat rewrite <- Zlength_correct in Hz.
  rewrite Zlength_sublist in Hz by (split; lia).
  rewrite Zlength_sublist' in Hz.
  destruct (le_gt_dec (Z.to_nat hi) (length l2)) as [Hge | Hlt2].
  - apply Nat2Z.inj_le in Hge.
    rewrite Z2Nat.id in Hge by lia.
    rewrite <- Zlength_correct in Hge.
    exact Hge.
  - rewrite Nat.min_r in Hz by lia.
    destruct (le_gt_dec (Z.to_nat lo) (length l2)) as [Hlo2 | Hltlo].
    + rewrite Nat2Z.inj_sub in Hz by lia.
      rewrite Z2Nat.id in Hz by lia.
      rewrite <- Zlength_correct in Hz.
      lia.
    + assert (Hsub : (length l2 - Z.to_nat lo)%nat = O) by lia.
      rewrite Hsub in Hz. simpl in Hz.
      exfalso. lia.
Qed.
Lemma compose_recursive_permutation__recursive_sort_entry :
  forall (original sorted sorted_2 : list Z) (begin middle finish : Z),
  0 <= begin -> begin <= middle -> middle <= finish -> middle < finish -> finish <= 100000 ->
  Zlength original = 100000 -> Zlength sorted = 100000 ->
  Permutation (sublist begin middle original) (sublist begin middle sorted) ->
  (forall index : Z, (((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (middle <= index))) ->
    Znth index sorted 0 = Znth index original 0) ->
  Permutation (sublist middle finish sorted) (sublist middle finish sorted_2) ->
  (forall index : Z, (((0 <= index) /\ (index < 100000)) /\ ((index < middle) \/ (finish <= index))) ->
    Znth index sorted_2 0 = Znth index sorted 0) ->
  Permutation (sublist begin finish original) (sublist begin finish sorted_2).
Proof.
  intros original sorted sorted_2 begin middle finish
    Hbegin Hbm Hmf Hmfin Hfinish Horiginal Hsorted HpermLeft Houtside1 HpermRight Houtside2.
  assert (Hsorted2len : finish <= Zlength sorted_2) by
    (eapply perm_slice_extend_right__recursive_sort_entry with
      (l1 := sorted) (l2 := sorted_2) (lo := middle) (hi := finish);
     [lia | exact Hmfin | lia | exact HpermRight]).
  assert (HrightEq : sublist middle finish sorted = sublist middle finish original) by
    (apply sublist_eq_Znth__recursive_sort_entry; try lia;
     intros index Hrange; apply Houtside1;
     destruct Hrange as [HloIndex HhiIndex];
     split; [split; lia | right; lia]).
  assert (HleftEq : sublist begin middle sorted_2 = sublist begin middle sorted) by
    (apply sublist_eq_Znth__recursive_sort_entry; try lia;
     intros index Hrange; apply Houtside2;
     destruct Hrange as [HloIndex HhiIndex];
     split; [split; lia | left; lia]).
  assert (HorigSplit : sublist begin finish original =
      sublist begin middle original ++ sublist middle finish original) by
    (apply sublist_split; [split; lia | split; lia]).
  assert (Hsorted2Split : sublist begin finish sorted_2 =
      sublist begin middle sorted_2 ++ sublist middle finish sorted_2) by
    (apply sublist_split; [split; lia | split; lia]).
  rewrite HorigSplit. rewrite Hsorted2Split.
  eapply Permutation_trans.
  - apply Permutation_app.
    + exact HpermLeft.
    + rewrite <- HrightEq. apply Permutation_refl.
  - apply Permutation_app.
    + rewrite HleftEq. apply Permutation_refl.
    + exact HpermRight.
Qed.
Lemma PurchaseCost_decompose__alternating_purchase_optimum :
  forall odd even quantities,
    PurchaseCost odd even quantities =
      sum (map (fun item =>
        let x := fst item in let q := snd (snd item) in
        (q - 2*(q/2))*x) (combine odd (combine even quantities))) +
      sum (map (fun item =>
        let x := fst item in let y := fst (snd item) in let q := snd (snd item) in
        (q / 2) * (x+y)) (combine odd (combine even quantities))).
Proof.
  induction odd as [|x odd IH]; intros even quantities; simpl; auto.
  destruct even as [|y even]; simpl; auto.
  destruct quantities as [|q quantities]; simpl; auto.
  unfold PurchaseCost.
  simpl.
  specialize (IH even quantities).
  unfold PurchaseCost in IH.
  simpl in IH.
  rewrite IH.
  Lia.lia.
Qed.
Lemma Znth_In_default__alternating_purchase_optimum :
  forall {A : Type} (l : list A) (index : Z) (default : A),
    0 <= index < Zlength l -> In (Znth index l default) l.
Proof.
  induction l as [|value l IH]; intros index default Hbounds.
  - rewrite Zlength_nil in Hbounds. Lia.lia.
  - destruct (Z.eq_dec index 0) as [Hindex | Hindex].
    + subst index. left. apply (Znth0_cons default value l).
    + right.
      rewrite (Znth_cons default index value l) by Lia.lia.
      apply IH.
      rewrite Zlength_cons in Hbounds.
      Lia.lia.
Qed.
Lemma sum_nonnegative__alternating_purchase_optimum :
  forall l : list Z, Forall (Z.le 0) l -> 0 <= sum l.
Proof.
  induction l as [|value l IH]; intros Hvalues; simpl.
  - Lia.lia.
  - inversion Hvalues as [| ? ? Hvalue Htail]. subst.
    specialize (IH Htail). Lia.lia.
Qed.
Lemma sum_indicator_bounds__alternating_purchase_optimum :
  forall l : list Z,
    Forall (fun value => value = 0 \/ value = 1) l ->
    0 <= sum l /\ sum l <= Zlength l.
Proof.
  induction l as [|value l IH]; intros Hvalues; simpl.
  - rewrite Zlength_nil. Lia.lia.
  - inversion Hvalues as [| ? ? Hvalue Htail]. subst.
    specialize (IH Htail).
    rewrite Zlength_cons.
    destruct Hvalue as [Hvalue | Hvalue]; subst; Lia.lia.
Qed.
Lemma sorted_prefix_cons_skip__alternating_purchase_optimum :
  forall (head : Z) (tail : list Z) (count : Z),
    1 <= count ->
    count <= Zlength tail ->
    increasing_aux tail head ->
    sum (sublist 0 count (head :: tail)) <= sum (sublist 0 count tail).
Proof.
  intros head tail count Hcount_positive Hcount_bound Hhead.
  rewrite (sublist_cons1 count head tail) by Lia.lia.
  rewrite (sublist_split 0 count (count - 1) tail) by Lia.lia.
  assert (Hsingle : sublist (count - 1) count tail = [Znth (count - 1) tail 0]).
  { assert (Hsingle0 : sublist (count - 1) (count - 1 + 1) tail =
        [Znth (count - 1) tail 0]).
    { apply (@sublist_single Z 0 (count - 1) tail). Lia.lia. }
    assert (Hhigh : count = count - 1 + 1) by Lia.lia.
    rewrite <- Hhigh in Hsingle0.
    exact Hsingle0. }
  rewrite Hsingle.
  rewrite sum_app.
  simpl.
  assert (Hin : In (Znth (count - 1) tail 0) tail).
  { apply Znth_In_default__alternating_purchase_optimum. Lia.lia. }
  assert (Hle : head <= Znth (count - 1) tail 0).
  { eapply increasing_aux_head_le_all_In; eauto. }
  Lia.lia.
Qed.
Lemma sorted_prefix_indicator_min__alternating_purchase_optimum :
  forall sorted indicator : list Z,
    Zlength indicator = Zlength sorted ->
    Forall (fun value => value = 0 \/ value = 1) indicator ->
    increasing sorted ->
    sum (sublist 0 (sum indicator) sorted) <=
      sum (map (fun item => fst item * snd item) (combine sorted indicator)).
Proof.
  induction sorted as [|head tail IH]; intros indicator Hlength Hindicator Hsorted.
  - destruct indicator as [|value indicator].
    + simpl. Lia.lia.
    + exfalso. rewrite Zlength_nil, Zlength_cons in Hlength.
      pose proof (Zlength_nonneg indicator). Lia.lia.
  - destruct indicator as [|bit indicator].
    + exfalso. rewrite Zlength_nil, Zlength_cons in Hlength.
      pose proof (Zlength_nonneg tail). Lia.lia.
    + rewrite Zlength_cons, Zlength_cons in Hlength.
      inversion Hindicator as [| ? ? Hbit Hindicator_tail]. subst.
      assert (Hhead_tail : increasing_aux tail head).
      { simpl in Hsorted. exact Hsorted. }
      assert (Htail_sorted : increasing tail).
      { eapply increasing_aux_tail_increasing; eauto. }
      assert (Hindicator_tail_bounds :=
        sum_indicator_bounds__alternating_purchase_optimum indicator Hindicator_tail).
      assert (Hlength_tail : Zlength indicator = Zlength tail) by Lia.lia.
      specialize (IH indicator Hlength_tail Hindicator_tail Htail_sorted).
      destruct Hbit as [Hbit | Hbit]; subst.
      * change (sum (sublist 0 (sum indicator) (head :: tail)) <=
          head * 0 +
          sum (map (fun item : Z * Z => fst item * snd item)
            (combine tail indicator))).
        destruct (Z.eq_dec (sum indicator) 0) as [Hsum_zero | Hsum_nonzero].
        -- assert (Hlhs : sum (sublist 0 (sum indicator) (head :: tail)) = 0).
           { rewrite Hsum_zero. simpl. reflexivity. }
           rewrite Hsum_zero in IH. simpl in IH.
           assert (Hmul : head * 0 = 0) by Lia.lia.
           Lia.lia.
        -- assert (Hsum_pos : 1 <= sum indicator).
           { destruct Hindicator_tail_bounds as [Hnonneg _]. Lia.lia. }
           assert (Hskip := sorted_prefix_cons_skip__alternating_purchase_optimum
             head tail (sum indicator) Hsum_pos ltac:(Lia.lia) ltac:(exact Hhead_tail)).
           assert (Hmul : head * 0 = 0) by Lia.lia.
           Lia.lia.
      * change (sum (sublist 0 (1 + sum indicator) (head :: tail)) <=
          head * 1 +
          sum (map (fun item : Z * Z => fst item * snd item)
            (combine tail indicator))).
        assert (Hsum_nonneg : 0 <= sum indicator) by Lia.lia.
        assert (Hprefix :
          sublist 0 (1 + sum indicator) (head :: tail) =
            head :: sublist 0 (sum indicator) tail).
        { rewrite (sublist_cons1 (1 + sum indicator) head tail) by Lia.lia.
          f_equal. f_equal. Lia.lia. }
        rewrite Hprefix.
        change (head + sum (sublist 0 (sum indicator) tail) <=
          head * 1 +
          sum (map (fun item : Z * Z => fst item * snd item)
            (combine tail indicator))).
        assert (Hmul : head * 1 = head) by Lia.lia.
        Lia.lia.
Qed.
Lemma Forall_Znth_local__alternating_purchase_optimum :
  forall {A : Type} (P : A -> Prop) (l : list A) (index : Z) (default : A),
    Forall P l -> 0 <= index < Zlength l -> P (Znth index l default).
Proof.
  induction l as [|value l IH]; intros index default Hall Hbounds.
  - rewrite Zlength_nil in Hbounds. Lia.lia.
  - inversion Hall as [| ? ? Hvalue Htail]. subst.
    destruct (Z.eq_dec index 0) as [Hindex | Hindex].
    + subst index. rewrite (Znth0_cons default value l). exact Hvalue.
    + rewrite (Znth_cons default index value l) by Lia.lia.
      apply IH; [exact Htail |].
      rewrite Zlength_cons in Hbounds. Lia.lia.
Qed.
Lemma Forall_intro_Znth_local__alternating_purchase_optimum :
  forall {A : Type} (l : list A) (P : A -> Prop) (default : A),
    (forall index, 0 <= index < Zlength l -> P (Znth index l default)) ->
    Forall P l.
Proof.
  induction l as [|value l IH]; intros P default Hall.
  - constructor.
  - constructor.
    + specialize (Hall 0).
      rewrite (Znth0_cons default value l) in Hall.
      apply Hall. rewrite Zlength_cons.
      pose proof (Zlength_nonneg l). Lia.lia.
    + apply (IH P default). intros index Hbounds.
      specialize (Hall (index + 1)).
      rewrite (Znth_cons default (index + 1) value l) in Hall by Lia.lia.
      assert (Hbounds' : 0 <= index + 1 < Zlength (value :: l)).
      { rewrite Zlength_cons. pose proof (Zlength_nonneg l). Lia.lia. }
      specialize (Hall Hbounds').
      replace (index + 1 - 1) with index in Hall by Lia.lia.
      exact Hall.
Qed.
Lemma permute_indicator_for_sort__alternating_purchase_optimum :
  forall original sorted indicator : list Z,
    Permutation original sorted ->
    Zlength indicator = Zlength original ->
    Forall (fun value => value = 0 \/ value = 1) indicator ->
    exists sorted_indicator,
      Zlength sorted_indicator = Zlength sorted /\
      Forall (fun value => value = 0 \/ value = 1) sorted_indicator /\
      sum sorted_indicator = sum indicator /\
      sum (map (fun item : Z * Z => fst item * snd item)
            (combine sorted sorted_indicator)) =
      sum (map (fun item : Z * Z => fst item * snd item)
            (combine original indicator)).
Proof.
  intros original sorted indicator Hperm.
  revert indicator.
  induction Hperm as [| head left right Hperm IH | first second rest | left middle right H12 IH12 H23 IH23].
  - intros indicator Hlength Hindicator.
    destruct indicator as [|bit indicator].
    + exists []; simpl. repeat split; try constructor; auto.
    + exfalso. rewrite Zlength_nil, Zlength_cons in Hlength.
      pose proof (Zlength_nonneg indicator). Lia.lia.
  - intros indicator Hlength Hindicator.
    destruct indicator as [|bit indicator].
    + exfalso. rewrite Zlength_nil, Zlength_cons in Hlength.
      pose proof (Zlength_nonneg left). Lia.lia.
    + inversion Hindicator as [| ? ? Hbit Hindicator_tail]. subst.
      rewrite Zlength_cons, Zlength_cons in Hlength.
      assert (Hlength_tail : Zlength indicator = Zlength left) by Lia.lia.
      specialize (IH indicator Hlength_tail Hindicator_tail).
      destruct IH as [sorted_indicator [Hlen_sorted [Hind_sorted [Hsum Hweighted]]]].
      exists (bit :: sorted_indicator).
      repeat split.
      * rewrite Zlength_cons, Zlength_cons. Lia.lia.
      * constructor; auto.
      * simpl. rewrite Hsum. reflexivity.
      * simpl. rewrite Hweighted. reflexivity.
  - intros indicator Hlength Hindicator.
    destruct indicator as [|first_bit indicator].
    + exfalso. rewrite Zlength_nil, Zlength_cons, Zlength_cons in Hlength.
      pose proof (Zlength_nonneg rest). Lia.lia.
    + destruct indicator as [|second_bit indicator].
      * exfalso. repeat rewrite Zlength_cons in Hlength.
        rewrite Zlength_nil in Hlength.
        pose proof (Zlength_nonneg rest). Lia.lia.
      * inversion Hindicator as [| ? ? Hfirst Hindicator_rest]. subst.
        inversion Hindicator_rest as [| ? ? Hsecond Hindicator_tail]. subst.
        repeat rewrite Zlength_cons in Hlength.
        assert (Hlength_tail : Zlength indicator = Zlength rest) by Lia.lia.
        exists (second_bit :: first_bit :: indicator).
        repeat split.
        -- repeat rewrite Zlength_cons. Lia.lia.
        -- constructor; [exact Hsecond | constructor; [exact Hfirst | exact Hindicator_tail]].
        -- simpl. Lia.lia.
        -- simpl. Lia.lia.
  - intros indicator Hlength Hindicator.
    specialize (IH12 indicator Hlength Hindicator).
    destruct IH12 as [mid_indicator [Hlen_mid [Hind_mid [Hsum_mid Hweighted_mid]]]].
    specialize (IH23 mid_indicator Hlen_mid Hind_mid).
    destruct IH23 as [sorted_indicator [Hlen_sorted [Hind_sorted [Hsum_sorted Hweighted_sorted]]]].
    exists sorted_indicator.
    repeat split.
    + exact Hlen_sorted.
    + exact Hind_sorted.
    + rewrite Hsum_sorted, Hsum_mid. reflexivity.
    + rewrite Hweighted_sorted, Hweighted_mid. reflexivity.
Qed.
Lemma parity_indicator__alternating_purchase_optimum :
  forall quantities : list Z,
    Forall (Z.le 0) quantities ->
    Forall (fun value => value = 0 \/ value = 1)
      (map (fun quantity => quantity - 2 * (quantity / 2)) quantities).
Proof.
  induction quantities as [|quantity quantities IH]; intros Hall.
  - simpl. constructor.
  - inversion Hall as [| ? ? Hquantity Htail]. subst.
    specialize (IH Htail). constructor; [| exact IH].
    pose proof (Z.div_mod quantity 2) as Hdiv.
    assert (Htwo : 2 <> 0) by Lia.lia.
    specialize (Hdiv Htwo).
    pose proof (Z.mod_pos_bound quantity 2) as Hmod.
    specialize (Hmod ltac:(Lia.lia)).
    assert (Hmod_cases : quantity mod 2 = 0 \/ quantity mod 2 = 1) by Lia.lia.
    destruct Hmod_cases as [Heven | Hodd]; [left | right]; Lia.lia.
Qed.
Lemma floor_half_nonnegative__alternating_purchase_optimum :
  forall quantities : list Z,
    Forall (Z.le 0) quantities ->
    Forall (Z.le 0) (map (fun quantity => quantity / 2) quantities).
Proof.
  induction quantities as [|quantity quantities IH]; intros Hall.
  - simpl. constructor.
  - inversion Hall as [| ? ? Hquantity Htail]. subst.
    specialize (IH Htail). constructor; [| exact IH].
    pose proof (Z.div_mod quantity 2) as Hdiv.
    assert (Htwo : 2 <> 0) by Lia.lia.
    specialize (Hdiv Htwo).
    pose proof (Z.mod_pos_bound quantity 2) as Hmod.
    specialize (Hmod ltac:(Lia.lia)).
    Lia.lia.
Qed.
Lemma weighted_sum_lower__alternating_purchase_optimum :
  forall (weights values : list Z) (constant : Z),
    Zlength weights = Zlength values ->
    Forall (Z.le 0) weights ->
    Forall (Z.le constant) values ->
    sum weights * constant <=
      sum (map (fun item => fst item * snd item) (combine weights values)).
Proof.
  induction weights as [|weight weights IH]; intros values constant Hlength Hweights Hvalues.
  - destruct values as [|value values].
    + simpl. Lia.lia.
    + exfalso. rewrite Zlength_nil, Zlength_cons in Hlength.
      pose proof (Zlength_nonneg values). Lia.lia.
  - destruct values as [|value values].
    + exfalso. rewrite Zlength_nil, Zlength_cons in Hlength.
      pose proof (Zlength_nonneg weights). Lia.lia.
    + rewrite Zlength_cons, Zlength_cons in Hlength.
      inversion Hweights as [| ? ? Hweight Hweights_tail]. subst.
      inversion Hvalues as [| ? ? Hvalue Hvalues_tail]. subst.
      assert (Hlength_tail : Zlength weights = Zlength values) by Lia.lia.
      specialize (IH values constant Hlength_tail Hweights_tail Hvalues_tail).
      simpl.
      assert (Hmono : weight * constant <= weight * value).
      { apply Z.mul_le_mono_nonneg_l; auto. }
      rewrite Z.mul_add_distr_r.
      Lia.lia.
Qed.
Lemma CheapestPairPrefix_lower_bound__alternating_purchase_optimum :
  forall (odd even : list Z) (limit pair index : Z),
    CheapestPairPrefix odd even limit pair ->
    0 <= index < limit ->
    pair <= Znth index odd 0 + Znth index even 0.
Proof.
  intros odd even limit pair index Hmin Hindex.
  unfold CheapestPairPrefix, min_value_of_subset, min_object_of_subset in Hmin.
  destruct Hmin as [value [[Hvalue_in Hvalue_min] Hvalue_eq]].
  destruct Hvalue_in as [Hsentinel | Hreal].
  - subst value. subst pair.
    apply Hvalue_min. right. exists index. split; auto.
  - destruct Hreal as [other [Hother_range Hother_eq]].
    subst value. subst pair.
    apply Hvalue_min. right. exists index. split; auto.
Qed.
Lemma single_price_indicator__alternating_purchase_optimum :
  forall odd even quantities : list Z,
    Zlength odd = Zlength quantities ->
    Zlength even = Zlength quantities ->
    sum (map (fun item =>
      let x := fst item in let q := snd (snd item) in
      (q - 2*(q/2))*x) (combine odd (combine even quantities))) =
    sum (map (fun item : Z * Z => fst item * snd item)
      (combine odd (map (fun quantity => quantity - 2*(quantity/2)) quantities))).
Proof.
  induction odd as [|x odd IH]; intros even quantities Hodd Heven.
  - destruct quantities as [|quantity quantities].
    + destruct even as [|y even].
      * simpl. reflexivity.
      * exfalso. rewrite Zlength_nil, Zlength_cons in Heven.
        pose proof (Zlength_nonneg even). Lia.lia.
    + exfalso. rewrite Zlength_nil, Zlength_cons in Hodd.
      pose proof (Zlength_nonneg quantities). Lia.lia.
  - destruct even as [|y even].
    + destruct quantities as [|quantity quantities].
      * exfalso. rewrite Zlength_nil, Zlength_cons in Hodd.
        pose proof (Zlength_nonneg odd). Lia.lia.
      * exfalso. rewrite Zlength_nil, Zlength_cons in Heven.
        pose proof (Zlength_nonneg quantities). Lia.lia.
    + destruct quantities as [|quantity quantities].
      * exfalso. rewrite Zlength_nil, Zlength_cons in Heven.
        pose proof (Zlength_nonneg even). Lia.lia.
      * rewrite Zlength_cons, Zlength_cons in Hodd.
        rewrite Zlength_cons, Zlength_cons in Heven.
        assert (Hodd_tail : Zlength odd = Zlength quantities) by Lia.lia.
        assert (Heven_tail : Zlength even = Zlength quantities) by Lia.lia.
        specialize (IH even quantities Hodd_tail Heven_tail).
        simpl in *. rewrite IH.
        match goal with
        | |- ?left_product + _ = ?right_product + _ =>
            assert (Hmul : left_product = right_product) by apply Z.mul_comm;
            rewrite Hmul; reflexivity
        end.
Qed.
Lemma pair_price_weighted__alternating_purchase_optimum :
  forall odd even quantities : list Z,
    Zlength odd = Zlength quantities ->
    Zlength even = Zlength quantities ->
    sum (map (fun item =>
      let x := fst item in let y := fst (snd item) in let q := snd (snd item) in
      (q / 2) * (x+y)) (combine odd (combine even quantities))) =
    sum (map (fun item : Z * Z => fst item * snd item)
      (combine (map (fun quantity => quantity / 2) quantities)
        (map (fun item : Z * Z => fst item + snd item) (combine odd even)))).
Proof.
  induction odd as [|x odd IH]; intros even quantities Hodd Heven.
  - destruct quantities as [|quantity quantities].
    + destruct even as [|y even].
      * simpl. reflexivity.
      * exfalso. rewrite Zlength_nil, Zlength_cons in Heven.
        pose proof (Zlength_nonneg even). Lia.lia.
    + exfalso. rewrite Zlength_nil, Zlength_cons in Hodd.
      pose proof (Zlength_nonneg quantities). Lia.lia.
  - destruct even as [|y even].
    + destruct quantities as [|quantity quantities].
      * exfalso. rewrite Zlength_nil, Zlength_cons in Hodd.
        pose proof (Zlength_nonneg odd). Lia.lia.
      * exfalso. rewrite Zlength_nil, Zlength_cons in Heven.
        pose proof (Zlength_nonneg quantities). Lia.lia.
    + destruct quantities as [|quantity quantities].
      * exfalso. rewrite Zlength_nil, Zlength_cons in Heven.
        pose proof (Zlength_nonneg even). Lia.lia.
      * rewrite Zlength_cons, Zlength_cons in Hodd.
        rewrite Zlength_cons, Zlength_cons in Heven.
        assert (Hodd_tail : Zlength odd = Zlength quantities) by Lia.lia.
        assert (Heven_tail : Zlength even = Zlength quantities) by Lia.lia.
        specialize (IH even quantities Hodd_tail Heven_tail).
        simpl in *. rewrite IH. reflexivity.
Qed.
Lemma pair_values_lower_mapped__alternating_purchase_optimum :
  forall (odd even : list Z) (pair : Z),
    Zlength even = Zlength odd ->
    CheapestPairPrefix odd even (Zlength odd) pair ->
    Forall (Z.le pair)
      (map (fun item : Z * Z => fst item + snd item) (combine odd even)).
Proof.
  intros odd even pair Hlength Hmin.
  assert (Hcomb_length : Zlength (combine odd even) = Zlength odd).
  { rewrite Zlength_combine, Hlength. Lia.lia. }
  assert (Hcomb : Forall (fun item : Z * Z => pair <= fst item + snd item)
      (combine odd even)).
  { apply (Forall_intro_Znth_local__alternating_purchase_optimum
      (combine odd even) (fun item : Z * Z => pair <= fst item + snd item) (0,0)).
    intros index Hbounds.
    rewrite Hcomb_length in Hbounds.
    assert (Heven_bound : 0 <= index < Zlength even) by Lia.lia.
    rewrite (@Znth_combine Z Z index odd even 0 0) by Lia.lia.
    apply (CheapestPairPrefix_lower_bound__alternating_purchase_optimum
      odd even (Zlength odd) pair index Hmin Hbounds).
  }
  clear Hcomb_length Hlength Hmin.
  induction Hcomb as [|item items Hitem Hitems IH]; simpl.
  - constructor.
  - constructor; [exact Hitem | exact IH].
Qed.
Lemma div_bound_by_product__alternating_purchase_optimum :
  forall factor divisor bound : Z,
    0 < divisor -> factor * divisor <= bound -> factor <= bound / divisor.
Proof.
  intros factor divisor bound Hpositive Hproduct.
  destruct (Z_le_gt_dec factor (bound / divisor)) as [Hbound | Htoo_large].
  - exact Hbound.
  - exfalso.
    assert (Hstep : bound / divisor + 1 <= factor) by Lia.lia.
    pose proof (Z.div_mod bound divisor) as Hdiv.
    specialize (Hdiv ltac:(Lia.lia)).
    pose proof (Z.mod_pos_bound bound divisor) as Hmod.
    specialize (Hmod Hpositive).
    assert (Hdiv' : bound = (bound / divisor) * divisor + bound mod divisor).
    { rewrite Hdiv at 1. rewrite (Z.mul_comm divisor (bound / divisor)). reflexivity. }
    assert (Hmono : (bound / divisor + 1) * divisor <= factor * divisor).
    { apply Z.mul_le_mono_nonneg_r; Lia.lia. }
    assert (Hlarger : bound < (bound / divisor + 1) * divisor).
    { rewrite Z.mul_add_distr_r. rewrite Z.mul_1_l. Lia.lia. }
    Lia.lia.
Qed.
Lemma quantity_sum_decompose__alternating_purchase_optimum :
  forall quantities : list Z,
    sum quantities =
      sum (map (fun quantity => quantity - 2*(quantity/2)) quantities) +
      2 * sum (map (fun quantity => quantity/2) quantities).
Proof.
  induction quantities as [|quantity quantities IH].
  - simpl. Lia.lia.
  - change (quantity + sum quantities =
        (quantity - 2*(quantity/2)) +
          sum (map (fun quantity => quantity - 2*(quantity/2)) quantities) +
        2 * ((quantity/2) + sum (map (fun quantity => quantity/2) quantities))).
    rewrite IH.
    assert (Hquantity : quantity =
      (quantity - 2*(quantity/2)) + 2*(quantity/2)) by Lia.lia.
    rewrite Hquantity.
    rewrite Z.mul_add_distr_l.
    Lia.lia.
Qed.
Lemma Zlength_repeat_local__alternating_purchase_optimum :
  forall {A : Type} (value : A) (count : nat),
    Zlength (repeat value count) = Z.of_nat count.
Proof.
  induction count as [|count IH]; intros; simpl.
  - rewrite Zlength_nil. reflexivity.
  - rewrite Zlength_cons, IH. Lia.lia.
Qed.
Lemma sum_repeat_one__alternating_purchase_optimum :
  forall count : nat, sum (repeat 1 count) = Z.of_nat count.
Proof.
  induction count as [|count IH].
  - simpl. Lia.lia.
  - change (1 + sum (repeat 1 count) = Z.of_nat (S count)).
    rewrite IH, Nat2Z.inj_succ. Lia.lia.
Qed.
Lemma sum_repeat_zero__alternating_purchase_optimum :
  forall count : nat, sum (repeat 0 count) = 0.
Proof.
  induction count as [|count IH]; simpl.
  - Lia.lia.
  - rewrite IH. Lia.lia.
Qed.
Lemma combine_repeat_one_weighted__alternating_purchase_optimum :
  forall values : list Z,
    sum (map (fun item : Z * Z => fst item * snd item)
      (combine values (repeat 1 (Z.to_nat (Zlength values))))) = sum values.
Proof.
  induction values as [|value values IH]; simpl.
  - Lia.lia.
  - assert (Hnat : Z.to_nat (Zlength (value :: values)) =
        S (Z.to_nat (Zlength values))).
    { rewrite Zlength_cons. pose proof (Zlength_nonneg values).
      rewrite Z2Nat.inj_succ by Lia.lia. reflexivity. }
    rewrite Hnat. simpl.
    assert (Hmul : value * 1 = value) by Lia.lia.
    rewrite Hmul, IH. reflexivity.
Qed.
Lemma combine_repeat_zero_weighted__alternating_purchase_optimum :
  forall values : list Z,
    sum (map (fun item : Z * Z => fst item * snd item)
      (combine values (repeat 0 (Z.to_nat (Zlength values))))) = 0.
Proof.
  induction values as [|value values IH]; simpl.
  - Lia.lia.
  - assert (Hnat : Z.to_nat (Zlength (value :: values)) =
        S (Z.to_nat (Zlength values))).
    { rewrite Zlength_cons. pose proof (Zlength_nonneg values).
      rewrite Z2Nat.inj_succ by Lia.lia. reflexivity. }
    rewrite Hnat. simpl.
    assert (Hmul : value * 0 = 0) by Lia.lia.
    rewrite Hmul, IH. Lia.lia.
Qed.
Lemma prefix_indicator_properties__alternating_purchase_optimum :
  forall (sorted : list Z) (count : Z),
    0 <= count <= Zlength sorted ->
    Zlength (repeat 1 (Z.to_nat count) ++
      repeat 0 (Z.to_nat (Zlength sorted - count))) = Zlength sorted /\
    Forall (fun value => value = 0 \/ value = 1)
      (repeat 1 (Z.to_nat count) ++
        repeat 0 (Z.to_nat (Zlength sorted - count))) /\
    sum (repeat 1 (Z.to_nat count) ++
      repeat 0 (Z.to_nat (Zlength sorted - count))) = count /\
    sum (map (fun item : Z * Z => fst item * snd item)
      (combine sorted (repeat 1 (Z.to_nat count) ++
        repeat 0 (Z.to_nat (Zlength sorted - count))))) =
    sum (sublist 0 count sorted).
Proof.
  intros sorted count Hcount.
  assert (Hones : Forall (fun value => value = 0 \/ value = 1)
      (repeat 1 (Z.to_nat count))).
  { induction (Z.to_nat count) as [|n IH].
    - simpl. constructor.
    - simpl. constructor; [right; reflexivity | exact IH]. }
  assert (Hzeroes : Forall (fun value => value = 0 \/ value = 1)
      (repeat 0 (Z.to_nat (Zlength sorted - count)))).
  { induction (Z.to_nat (Zlength sorted - count)) as [|n IH].
    - simpl. constructor.
    - simpl. constructor; [left; reflexivity | exact IH]. }
  assert (Hzprefix : Zlength (sublist 0 count sorted) = count).
  { apply Zlength_sublist0. Lia.lia. }
  assert (Hzsuffix : Zlength (sublist count (Zlength sorted) sorted) =
      Zlength sorted - count).
  { apply Zlength_sublist. Lia.lia. }
  assert (Hnatprefix0 : length (sublist 0 count sorted) = Z.to_nat (count - 0)).
  apply sublist_length; Lia.lia.
  assert (Hnatprefix : length (sublist 0 count sorted) = Z.to_nat count).
  { rewrite Hnatprefix0. f_equal. Lia.lia. }
  assert (Hnatsuffix0 : length (sublist count (Zlength sorted) sorted) =
      Z.to_nat (Zlength sorted - count)).
  apply sublist_length; Lia.lia.
  assert (Hsplit0 : sublist 0 (Zlength sorted) sorted =
      sublist 0 count sorted ++ sublist count (Zlength sorted) sorted).
  { apply sublist_split; Lia.lia. }
  rewrite (sublist_self sorted (Zlength sorted) eq_refl) in Hsplit0.
  split.
  { rewrite Zlength_app, !Zlength_repeat_local__alternating_purchase_optimum.
    rewrite Z2Nat.id by Lia.lia. rewrite Z2Nat.id by Lia.lia. Lia.lia. }
  split.
  { apply Forall_app. split; auto. }
  split.
  { rewrite sum_app, sum_repeat_one__alternating_purchase_optimum,
      sum_repeat_zero__alternating_purchase_optimum.
    rewrite Z2Nat.id by Lia.lia. Lia.lia. }
  { assert (Hsplit : sorted =
        sublist 0 count sorted ++ sublist count (Zlength sorted) sorted).
    { exact Hsplit0. }
    rewrite Hsplit at 1.
    rewrite combine_app.
    2:{ rewrite repeat_length. exact Hnatprefix. }
    rewrite map_app, sum_app.
    pose proof (combine_repeat_one_weighted__alternating_purchase_optimum
      (sublist 0 count sorted)) as Hcomb1.
    pose proof (combine_repeat_zero_weighted__alternating_purchase_optimum
      (sublist count (Zlength sorted) sorted)) as Hcomb0.
    rewrite Hzprefix in Hcomb1.
    rewrite Hzsuffix in Hcomb0.
    rewrite Hcomb1, Hcomb0.
    Lia.lia. }
Qed.
Lemma CheapestPairPrefix_attained_real__alternating_purchase_optimum :
  forall (odd even : list Z) (limit pair : Z),
    Forall (Z.ge 1000000000) odd ->
    Forall (Z.ge 1000000000) even ->
    0 < limit -> limit <= Zlength odd -> limit <= Zlength even ->
    CheapestPairPrefix odd even limit pair ->
    exists index, 0 <= index < limit /\
      Znth index odd 0 + Znth index even 0 = pair.
Proof.
  intros odd even limit pair HoddUpper HevenUpper HlimitPositive HlimitOdd HlimitEven Hmin.
  unfold CheapestPairPrefix, min_value_of_subset, min_object_of_subset in Hmin.
  destruct Hmin as [value [[Hvalue_in Hvalue_min] Hvalue_eq]].
  destruct Hvalue_in as [Hsentinel | Hreal].
  - assert (Hindex0_odd : 0 <= 0 < Zlength odd) by Lia.lia.
    assert (Hindex0_even : 0 <= 0 < Zlength even) by Lia.lia.
    pose proof (Forall_Znth_local__alternating_purchase_optimum
      (Z.ge 1000000000) odd 0 0 HoddUpper Hindex0_odd) as Hodd0.
    pose proof (Forall_Znth_local__alternating_purchase_optimum
      (Z.ge 1000000000) even 0 0 HevenUpper Hindex0_even) as Heven0.
    subst value. subst pair.
    exists 0. split; [Lia.lia |].
    assert (Hlower := Hvalue_min (Znth 0 odd 0 + Znth 0 even 0)).
    assert (Hlower' : 2000000000 <= Znth 0 odd 0 + Znth 0 even 0).
    { apply Hlower. right. exists 0. split; [Lia.lia | reflexivity]. }
    Lia.lia.
  - destruct Hreal as [index [Hindex Hvalue]].
    subst value. subst pair.
    exists index. split; [exact Hindex | Lia.lia].
Qed.
Lemma Permutation_Zlength_local__alternating_purchase_optimum :
  forall {A : Type} (left right : list A),
    Permutation left right -> Zlength left = Zlength right.
Proof.
  intros A left right Hperm.
  induction Hperm as [| head left right Hperm IH | first second rest |
      left middle right H12 IH12 H23 IH23].
  - rewrite Zlength_nil. reflexivity.
  - rewrite Zlength_cons, Zlength_cons, IH. reflexivity.
  - repeat rewrite Zlength_cons. Lia.lia.
  - rewrite IH12, IH23. reflexivity.
Qed.
Lemma PrefixBest_quantity_upper__alternating_purchase_optimum :
  forall (odd even sorted quantities : list Z) (budget pair limit answer : Z),
    Zlength even = Zlength odd ->
    Zlength quantities = Zlength odd ->
    Forall (Z.le 0) quantities ->
    CheapestPairPrefix odd even (Zlength odd) pair ->
    PurchaseCost odd even quantities <= budget ->
    0 < pair ->
    Permutation odd sorted ->
    increasing sorted ->
    PrefixBest sorted budget pair limit answer ->
    sum (map (fun quantity => quantity - 2 * (quantity / 2)) quantities) < limit ->
    sum quantities <= answer.
Proof.
  intros odd even sorted quantities budget pair limit answer
    HevenLength HquantityLength HquantitiesNonnegative Hcheapest Hfeasible
    HpairPositive Hpermutation Hsorted Hbest Hlimit.
  pose (indicator := map (fun quantity => quantity - 2 * (quantity / 2)) quantities).
  pose (halves := map (fun quantity => quantity / 2) quantities).
  fold indicator in Hlimit.
  assert (HindicatorProperty : Forall (fun value => value = 0 \/ value = 1) indicator).
  { unfold indicator. apply parity_indicator__alternating_purchase_optimum. exact HquantitiesNonnegative. }
  assert (HindicatorLength : Zlength indicator = Zlength odd).
  { unfold indicator. rewrite Zlength_map. Lia.lia. }
  assert (HindicatorBounds :=
    sum_indicator_bounds__alternating_purchase_optimum indicator HindicatorProperty).
  assert (HhalvesNonnegative : Forall (Z.le 0) halves).
  { unfold halves. apply floor_half_nonnegative__alternating_purchase_optimum.
    exact HquantitiesNonnegative. }
  assert (HhalvesLength : Zlength halves = Zlength odd).
  { unfold halves. rewrite Zlength_map. Lia.lia. }
  assert (HsortedLength : Zlength sorted = Zlength odd).
  { symmetry. apply Permutation_Zlength_local__alternating_purchase_optimum. exact Hpermutation. }
  destruct (permute_indicator_for_sort__alternating_purchase_optimum
      odd sorted indicator Hpermutation HindicatorLength HindicatorProperty)
    as [sorted_indicator [HsortedIndicatorLength
      [HsortedIndicatorProperty [HsortedIndicatorSum HsortedIndicatorWeighted]]]].
  assert (HprefixSortedSingle :=
    sorted_prefix_indicator_min__alternating_purchase_optimum
      sorted sorted_indicator HsortedIndicatorLength HsortedIndicatorProperty Hsorted).
  pose (singleExpression :=
    sum (map (fun item =>
      let x := fst item in let q := snd (snd item) in
      (q - 2 * (q / 2)) * x) (combine odd (combine even quantities)))).
  assert (HsingleExpression :
      singleExpression =
      sum (map (fun item : Z * Z => fst item * snd item)
        (combine odd indicator))).
  { unfold singleExpression, indicator.
    apply single_price_indicator__alternating_purchase_optimum; Lia.lia. }
  fold singleExpression in HsingleExpression.
  fold indicator in HsingleExpression.
  assert (HprefixLowerSingle :
      sum (sublist 0 (sum indicator) sorted) <= singleExpression).
  { rewrite HsingleExpression.
    rewrite HsortedIndicatorWeighted in HprefixSortedSingle.
    rewrite HsortedIndicatorSum in HprefixSortedSingle.
    exact HprefixSortedSingle. }
  assert (HpairValuesLower :=
    pair_values_lower_mapped__alternating_purchase_optimum
      odd even pair HevenLength Hcheapest).
  pose (pairExpression :=
    sum (map (fun item =>
      let x := fst item in let y := fst (snd item) in let q := snd (snd item) in
      (q / 2) * (x + y)) (combine odd (combine even quantities)))).
  assert (HpairExpression :
      pairExpression =
      sum (map (fun item : Z * Z => fst item * snd item)
        (combine halves
          (map (fun item : Z * Z => fst item + snd item) (combine odd even))))).
  { unfold pairExpression, halves.
    apply pair_price_weighted__alternating_purchase_optimum; Lia.lia. }
  assert (HpairValuesLength :
      Zlength (map (fun item : Z * Z => fst item + snd item) (combine odd even)) =
      Zlength odd).
  { rewrite Zlength_map, Zlength_combine, HevenLength. Lia.lia. }
  assert (HhalvesPairLower :
      sum halves * pair <=
      sum (map (fun item : Z * Z => fst item * snd item)
        (combine halves
          (map (fun item : Z * Z => fst item + snd item) (combine odd even))))).
  { apply weighted_sum_lower__alternating_purchase_optimum; [Lia.lia | exact HhalvesNonnegative |
      exact HpairValuesLower]. }
  assert (HpairLower : sum halves * pair <= pairExpression).
  { rewrite HpairExpression. exact HhalvesPairLower. }
  assert (HhalvesSumNonnegative :=
    sum_nonnegative__alternating_purchase_optimum halves HhalvesNonnegative).
  assert (HhalvesPairNonnegative : 0 <= sum halves * pair).
  { apply Z.mul_nonneg_nonneg; [exact HhalvesSumNonnegative | Lia.lia]. }
  assert (HpairExpressionNonnegative : 0 <= pairExpression).
  { exact (Z.le_trans _ _ _ HhalvesPairNonnegative HpairLower). }
  assert (Hdecompose :=
    PurchaseCost_decompose__alternating_purchase_optimum odd even quantities).
  fold singleExpression pairExpression in Hdecompose.
  assert (HsingleExpressionBudget : singleExpression <= budget).
  { assert (HsingleExpressionCost : singleExpression <= PurchaseCost odd even quantities).
    { rewrite Hdecompose. Lia.lia. }
    exact (Z.le_trans _ _ _ HsingleExpressionCost Hfeasible). }
  assert (HprefixBudget : sum (sublist 0 (sum indicator) sorted) <= budget).
  { exact (Z.le_trans _ _ _ HprefixLowerSingle HsingleExpressionBudget). }
  assert (HprefixProductBudget :
      sum (sublist 0 (sum indicator) sorted) + sum halves * pair <= budget).
  { eapply Z.le_trans; [| apply Hfeasible].
    rewrite Hdecompose.
    apply Z.add_le_mono; [exact HprefixLowerSingle | exact HpairLower]. }
  assert (HhalvesProductBound :
      sum halves * pair <= budget - sum (sublist 0 (sum indicator) sorted)) by Lia.lia.
  assert (HhalvesDivBound := div_bound_by_product__alternating_purchase_optimum
    (sum halves) pair (budget - sum (sublist 0 (sum indicator) sorted))
    HpairPositive HhalvesProductBound).
  assert (HsingleCountNonnegative : 0 <= sum indicator).
  { exact (proj1 HindicatorBounds). }
  assert (HsingleCountLength : sum indicator <= Zlength sorted).
  { assert (HupperOdd : sum indicator <= Zlength odd).
    { pose proof (proj2 HindicatorBounds) as Hupper.
      rewrite HindicatorLength in Hupper. exact Hupper. }
    Lia.lia. }
  assert (HcandidateLeAnswer :
      sum indicator + 2 * ((budget - sum (sublist 0 (sum indicator) sorted)) / pair) <= answer).
  { unfold PrefixBest, max_value_of_subset, max_object_of_subset in Hbest.
    destruct Hbest as [best [[HbestDomain HbestMaximum] HbestValue]].
    rewrite <- HbestValue.
    apply HbestMaximum.
    repeat split.
    - exact HsingleCountNonnegative.
    - exact Hlimit.
    - exact HsingleCountLength.
    - exact HprefixBudget. }
  assert (HquantitySum := quantity_sum_decompose__alternating_purchase_optimum quantities).
  fold indicator halves in HquantitySum.
  rewrite HquantitySum.
  Lia.lia.
Qed.
Lemma indicator_nonnegative__alternating_purchase_optimum :
  forall quantities : list Z,
    Forall (fun value => value = 0 \/ value = 1) quantities ->
    Forall (Z.le 0) quantities.
Proof.
  induction quantities as [|quantity quantities IH]; intros Hall.
  - constructor.
  - inversion Hall as [| ? ? Hquantity Htail]. subst.
    constructor.
    + destruct Hquantity as [Hquantity | Hquantity]; subst; Lia.lia.
    + apply IH. exact Htail.
Qed.
Lemma div_two_nonnegative__alternating_purchase_optimum :
  forall extra : Z, 0 <= extra -> (2 * extra) / 2 = extra.
Proof.
  intros extra Hextra.
  pose proof (Z.div_mod (2 * extra) 2) as Hdiv.
  specialize (Hdiv ltac:(Lia.lia)).
  pose proof (Z.mod_pos_bound (2 * extra) 2) as Hmod.
  specialize (Hmod ltac:(Lia.lia)).
  assert (Hdiv' : 2 * extra = ((2 * extra) / 2) * 2 + (2 * extra) mod 2).
  { rewrite Hdiv at 1. rewrite (Z.mul_comm 2 ((2 * extra) / 2)). reflexivity. }
  Lia.lia.
Qed.
Lemma div_two_plus_one_nonnegative__alternating_purchase_optimum :
  forall extra : Z, 0 <= extra -> (1 + 2 * extra) / 2 = extra.
Proof.
  intros extra Hextra.
  pose proof (Z.div_mod (1 + 2 * extra) 2) as Hdiv.
  specialize (Hdiv ltac:(Lia.lia)).
  pose proof (Z.mod_pos_bound (1 + 2 * extra) 2) as Hmod.
  specialize (Hmod ltac:(Lia.lia)).
  assert (Hdiv' : 1 + 2 * extra = ((1 + 2 * extra) / 2) * 2 + (1 + 2 * extra) mod 2).
  { rewrite Hdiv at 1. rewrite (Z.mul_comm 2 ((1 + 2 * extra) / 2)). reflexivity. }
  Lia.lia.
Qed.
Lemma div_nonnegative__alternating_purchase_optimum :
  forall bound divisor : Z, 0 <= bound -> 0 < divisor -> 0 <= bound / divisor.
Proof.
  intros bound divisor Hbound Hdivisor.
  destruct (Z_le_gt_dec 0 (bound / divisor)) as [Hnonnegative | Hnegative].
  - exact Hnonnegative.
  - exfalso.
    assert (Hstep : bound / divisor <= -1) by Lia.lia.
    pose proof (Z.div_mod bound divisor) as Hdiv.
    specialize (Hdiv ltac:(Lia.lia)).
    pose proof (Z.mod_pos_bound bound divisor) as Hmod.
    specialize (Hmod Hdivisor).
    assert (Hdiv' : bound = (bound / divisor) * divisor + bound mod divisor).
    { rewrite Hdiv at 1. rewrite (Z.mul_comm divisor (bound / divisor)). reflexivity. }
    assert (Hmono : (bound / divisor) * divisor <= (-1) * divisor).
    { apply Z.mul_le_mono_nonneg_r; Lia.lia. }
    Lia.lia.
Qed.
Lemma product_div_le__alternating_purchase_optimum :
  forall bound divisor : Z, 0 <= bound -> 0 < divisor ->
    (bound / divisor) * divisor <= bound.
Proof.
  intros bound divisor Hbound Hdivisor.
  pose proof (Z.div_mod bound divisor) as Hdiv.
  specialize (Hdiv ltac:(Lia.lia)).
  pose proof (Z.mod_pos_bound bound divisor) as Hmod.
  specialize (Hmod Hdivisor).
  assert (Hdiv' : bound = (bound / divisor) * divisor + bound mod divisor).
  { rewrite Hdiv at 1. rewrite (Z.mul_comm divisor (bound / divisor)). reflexivity. }
  Lia.lia.
Qed.
Lemma sum_replace_Znth_delta__alternating_purchase_optimum :
  forall (l : list Z) (index value : Z),
    0 <= index < Zlength l ->
    sum (replace_Znth index value l) = sum l + value - Znth index l 0.
Proof.
  induction l as [|head tail IH]; intros index value Hbounds.
  - rewrite Zlength_nil in Hbounds. Lia.lia.
  - destruct (Z.eq_dec index 0) as [Hindex | Hindex].
    + subst index.
      unfold replace_Znth; simpl.
      rewrite (Znth0_cons 0 head tail).
      Lia.lia.
    + assert (HindexCons : Znth index (head :: tail) 0 = Znth (index - 1) tail 0).
      { rewrite (Znth_cons 0 index head tail) by Lia.lia. reflexivity. }
      assert (HtailBounds : 0 <= index - 1 < Zlength tail).
      { rewrite Zlength_cons in Hbounds. Lia.lia. }
      specialize (IH (index - 1) value HtailBounds).
      rewrite HindexCons.
      rewrite (ListLib.Base.Positional.replace_Znth_cons index
        value head tail) by Lia.lia.
      simpl. rewrite IH. Lia.lia.
Qed.
Lemma Forall_replace_Znth_local__alternating_purchase_optimum :
  forall {A : Type} (l : list A) (P : A -> Prop) (default : A) (index : Z) (value : A),
    Forall P l -> P value -> 0 <= index < Zlength l ->
    Forall P (replace_Znth index value l).
Proof.
  intros A l P default index value Hall Hvalue Hindex.
  apply (Forall_intro_Znth_local__alternating_purchase_optimum
    (replace_Znth index value l) P default).
  intros other Hother.
  rewrite Zlength_replace_Znth in Hother.
  destruct (Z.eq_dec other index) as [Hsame | Hdifferent].
  - subst other.
    rewrite (ListLib.Base.Positional.Znth_replace_Znth_Same
      default l index value Hindex).
    exact Hvalue.
  - rewrite (ListLib.Base.Positional.Znth_replace_Znth_Diff
      default l index other value Hindex Hother ltac:(Lia.lia)).
    exact (Forall_Znth_local__alternating_purchase_optimum
      P l other default Hall Hother).
Qed.
Lemma PurchaseCost_base_indicator__alternating_purchase_optimum :
  forall odd even base : list Z,
    Zlength odd = Zlength base ->
    Zlength even = Zlength base ->
    Forall (fun quantity => quantity = 0 \/ quantity = 1) base ->
    PurchaseCost odd even base =
      sum (map (fun item : Z * Z => fst item * snd item) (combine odd base)).
Proof.
  induction odd as [|odd_price odd IH]; intros even base Hodd Heven Hbase.
  - destruct base as [|quantity base].
    + destruct even as [|even_price even].
      * simpl. reflexivity.
      * exfalso. rewrite Zlength_nil, Zlength_cons in Heven.
        pose proof (Zlength_nonneg even). Lia.lia.
    + exfalso. rewrite Zlength_nil, Zlength_cons in Hodd.
      pose proof (Zlength_nonneg base). Lia.lia.
  - destruct even as [|even_price even].
    + destruct base as [|quantity base].
      * exfalso. rewrite Zlength_nil, Zlength_cons in Hodd.
        pose proof (Zlength_nonneg odd). Lia.lia.
      * exfalso. rewrite Zlength_nil, Zlength_cons in Heven.
        pose proof (Zlength_nonneg base). Lia.lia.
    + destruct base as [|quantity base].
      * exfalso. rewrite Zlength_nil, Zlength_cons in Heven.
        pose proof (Zlength_nonneg even). Lia.lia.
      * rewrite Zlength_cons, Zlength_cons in Hodd.
        rewrite Zlength_cons, Zlength_cons in Heven.
        inversion Hbase as [| ? ? Hquantity Htail]. subst.
        assert (Hodd_tail : Zlength odd = Zlength base) by Lia.lia.
        assert (Heven_tail : Zlength even = Zlength base) by Lia.lia.
        specialize (IH even base Hodd_tail Heven_tail Htail).
        unfold PurchaseCost in IH; simpl in IH.
        unfold PurchaseCost; simpl.
        rewrite IH.
        assert (HzeroDiv : 0 / 2 = 0) by reflexivity.
        assert (HoneDiv : 1 / 2 = 0) by reflexivity.
        destruct Hquantity as [Hquantity | Hquantity]; subst;
          [rewrite HzeroDiv; Lia.lia | rewrite HoneDiv; Lia.lia].
Qed.
Lemma PurchaseCost_add_pairs__alternating_purchase_optimum :
  forall (odd even base : list Z) (index extra : Z),
    Zlength even = Zlength odd ->
    Zlength base = Zlength odd ->
    0 <= index < Zlength odd ->
    Forall (fun quantity => quantity = 0 \/ quantity = 1) base ->
    0 <= extra ->
    PurchaseCost odd even
      (replace_Znth index (Znth index base 0 + 2 * extra) base) =
    PurchaseCost odd even base +
      extra * (Znth index odd 0 + Znth index even 0).
Proof.
  induction odd as [|odd_price odd IH]; intros even base index extra Heven Hbase Hindex HbaseProperty Hextra.
  - rewrite Zlength_nil in Hindex. Lia.lia.
  - destruct even as [|even_price even].
    + exfalso. rewrite Zlength_nil, Zlength_cons in Heven.
      pose proof (Zlength_nonneg odd). Lia.lia.
    + destruct base as [|quantity base].
      * exfalso. rewrite Zlength_nil, Zlength_cons in Hbase.
        pose proof (Zlength_nonneg odd). Lia.lia.
      * rewrite Zlength_cons, Zlength_cons in Heven.
        rewrite Zlength_cons, Zlength_cons in Hbase.
        inversion HbaseProperty as [| ? ? Hquantity HtailProperty]. subst.
        assert (Heven_tail : Zlength even = Zlength odd) by Lia.lia.
        assert (Hbase_tail : Zlength base = Zlength odd) by Lia.lia.
        destruct (Z.eq_dec index 0) as [Hindex0 | Hindex0].
        { subst index.
          rewrite (Znth0_cons 0 quantity base).
          rewrite (Znth0_cons 0 odd_price odd).
          rewrite (Znth0_cons 0 even_price even).
          change (
            ((quantity + 2 * extra) / 2) * (odd_price + even_price) +
              ((quantity + 2 * extra) - 2 * ((quantity + 2 * extra) / 2)) * odd_price +
              PurchaseCost odd even base =
            ((quantity / 2) * (odd_price + even_price) +
              (quantity - 2 * (quantity / 2)) * odd_price +
              PurchaseCost odd even base) +
              extra * (odd_price + even_price)).
          assert (HzeroDiv : 0 / 2 = 0) by reflexivity.
          assert (HoneDiv : 1 / 2 = 0) by reflexivity.
          destruct Hquantity as [Hquantity | Hquantity]; subst;
            [ replace (0 + 2 * extra) with (2 * extra) by Lia.lia;
              rewrite (div_two_nonnegative__alternating_purchase_optimum extra Hextra);
              rewrite HzeroDiv; Lia.lia |
              rewrite (div_two_plus_one_nonnegative__alternating_purchase_optimum extra Hextra);
              rewrite HoneDiv; Lia.lia ]. }
        { assert (Hindex_tail : 0 <= index - 1 < Zlength odd).
          { rewrite Zlength_cons in Hindex. Lia.lia. }
          assert (Hindex_odd : Znth index (odd_price :: odd) 0 = Znth (index - 1) odd 0).
          { rewrite (Znth_cons 0 index odd_price odd) by Lia.lia. reflexivity. }
          assert (Hindex_even : Znth index (even_price :: even) 0 = Znth (index - 1) even 0).
          { rewrite (Znth_cons 0 index even_price even) by Lia.lia. reflexivity. }
          assert (Hindex_base : Znth index (quantity :: base) 0 = Znth (index - 1) base 0).
          { rewrite (Znth_cons 0 index quantity base) by Lia.lia. reflexivity. }
          specialize (IH even base (index - 1) extra
            Heven_tail Hbase_tail Hindex_tail HtailProperty Hextra).
          rewrite Hindex_base, Hindex_odd, Hindex_even.
          rewrite (ListLib.Base.Positional.replace_Znth_cons index
            (Znth (index - 1) base 0 + 2 * extra) quantity base) by Lia.lia.
          change (
            (quantity / 2) * (odd_price + even_price) +
              (quantity - 2 * (quantity / 2)) * odd_price +
              PurchaseCost odd even
                (replace_Znth (index - 1) (Znth (index - 1) base 0 + 2 * extra) base) =
            ((quantity / 2) * (odd_price + even_price) +
              (quantity - 2 * (quantity / 2)) * odd_price +
              PurchaseCost odd even base) +
              extra * (Znth (index - 1) odd 0 + Znth (index - 1) even 0)).
          rewrite IH.
          Lia.lia. }
Qed.
Lemma PrefixBest_attained__alternating_purchase_optimum :
  forall (odd even sorted : list Z) (budget pair limit answer : Z),
    Zlength even = Zlength odd ->
    0 < Zlength odd ->
    Forall (Z.ge 1000000000) odd ->
    Forall (Z.ge 1000000000) even ->
    CheapestPairPrefix odd even (Zlength odd) pair ->
    0 < pair ->
    Permutation odd sorted ->
    increasing sorted ->
    PrefixBest sorted budget pair limit answer ->
    exists quantities,
      Zlength quantities = Zlength odd /\
      Forall (Z.le 0) quantities /\
      PurchaseCost odd even quantities <= budget /\
      sum quantities = answer.
Proof.
  intros odd even sorted budget pair limit answer
    HevenLength HoddNonempty HoddUpper HevenUpper Hcheapest HpairPositive
    Hpermutation Hsorted Hbest.
  unfold PrefixBest, max_value_of_subset, max_object_of_subset in Hbest.
  destruct Hbest as [prefix_count [[HprefixDomain HprefixMaximum] HprefixValue]].
  destruct HprefixDomain as [[HprefixNonnegative HprefixBelowLimit]
    [HprefixWithinSorted HprefixAffordable]].
  pose (prefix_indicator := repeat 1 (Z.to_nat prefix_count) ++
    repeat 0 (Z.to_nat (Zlength sorted - prefix_count))).
  assert (HprefixProperties :=
    prefix_indicator_properties__alternating_purchase_optimum
      sorted prefix_count (conj HprefixNonnegative HprefixWithinSorted)).
  fold prefix_indicator in HprefixProperties.
  destruct HprefixProperties as
    [HprefixIndicatorLength [HprefixIndicatorProperty
      [HprefixIndicatorSum HprefixIndicatorWeighted]]].
  assert (HpermutationReverse : Permutation sorted odd).
  { symmetry. exact Hpermutation. }
  destruct (permute_indicator_for_sort__alternating_purchase_optimum
      sorted odd prefix_indicator HpermutationReverse
      HprefixIndicatorLength HprefixIndicatorProperty)
    as [base [HbaseLength [HbaseProperty [HbaseSum HbaseWeighted]]]].
  assert (HbaseNonnegative :=
    indicator_nonnegative__alternating_purchase_optimum base HbaseProperty).
  assert (HbaseCost : PurchaseCost odd even base =
      sum (map (fun item : Z * Z => fst item * snd item) (combine odd base))).
  { apply PurchaseCost_base_indicator__alternating_purchase_optimum;
      [symmetry; exact HbaseLength | Lia.lia | exact HbaseProperty]. }
  assert (HbaseCostPrefix : PurchaseCost odd even base =
      sum (sublist 0 prefix_count sorted)).
  { rewrite HbaseCost, HbaseWeighted, HprefixIndicatorWeighted. reflexivity. }
  assert (HbaseSumPrefix : sum base = prefix_count).
  { rewrite HbaseSum, HprefixIndicatorSum. reflexivity. }
  destruct (CheapestPairPrefix_attained_real__alternating_purchase_optimum
      odd even (Zlength odd) pair HoddUpper HevenUpper HoddNonempty
      ltac:(Lia.lia) ltac:(Lia.lia) Hcheapest)
    as [pair_index [HpairIndexRange HpairIndexCost]].
  assert (HpairIndexBase : 0 <= pair_index < Zlength base) by Lia.lia.
  assert (HbaseBit :=
    Forall_Znth_local__alternating_purchase_optimum
      (fun value => value = 0 \/ value = 1) base pair_index 0
      HbaseProperty HpairIndexBase).
  pose (extra := (budget - sum (sublist 0 prefix_count sorted)) / pair).
  assert (HboundNonnegative : 0 <= budget - sum (sublist 0 prefix_count sorted)) by Lia.lia.
  assert (HextraNonnegative : 0 <= extra).
  { unfold extra. apply div_nonnegative__alternating_purchase_optimum; auto. }
  assert (HextraProductLe : extra * pair <=
      budget - sum (sublist 0 prefix_count sorted)).
  { unfold extra. apply product_div_le__alternating_purchase_optimum; auto. }
  pose (quantities := replace_Znth pair_index
    (Znth pair_index base 0 + 2 * extra) base).
  assert (HquantitiesLength : Zlength quantities = Zlength odd).
  { unfold quantities. rewrite Zlength_replace_Znth. exact HbaseLength. }
  assert (HnewValueNonnegative : 0 <= Znth pair_index base 0 + 2 * extra).
  { destruct HbaseBit as [HbaseBit | HbaseBit]; Lia.lia. }
  assert (HquantitiesNonnegative : Forall (Z.le 0) quantities).
  { unfold quantities.
    apply (Forall_replace_Znth_local__alternating_purchase_optimum
      base (Z.le 0) 0 pair_index (Znth pair_index base 0 + 2 * extra)
      HbaseNonnegative HnewValueNonnegative HpairIndexBase). }
  assert (HquantitiesCost : PurchaseCost odd even quantities =
      sum (sublist 0 prefix_count sorted) + extra * pair).
  { unfold quantities.
    assert (Hadd := PurchaseCost_add_pairs__alternating_purchase_optimum
      odd even base pair_index extra HevenLength HbaseLength HpairIndexRange
      HbaseProperty HextraNonnegative).
    rewrite Hadd, HbaseCostPrefix, HpairIndexCost. reflexivity. }
  assert (HquantitiesBudget : PurchaseCost odd even quantities <= budget).
  { rewrite HquantitiesCost. Lia.lia. }
  assert (HquantitiesSumAnswer : sum quantities = answer).
  { assert (HsumDelta := sum_replace_Znth_delta__alternating_purchase_optimum
      base pair_index (Znth pair_index base 0 + 2 * extra) HpairIndexBase).
    unfold quantities.
    rewrite HsumDelta, HbaseSumPrefix.
    assert (HcandidateValue : prefix_count + 2 * extra = answer).
    { unfold extra. exact HprefixValue. }
    Lia.lia. }
  exists quantities.
  repeat split.
  - exact HquantitiesLength.
  - exact HquantitiesNonnegative.
  - exact HquantitiesBudget.
  - exact HquantitiesSumAnswer.
Qed.
Lemma Forall_sublist_Z_local__alternating_purchase_optimum :
  forall (P : Z -> Prop) (l : list Z) (lower upper : Z),
    0 <= lower -> lower <= upper -> upper <= Zlength l ->
    Forall P l -> Forall P (sublist lower upper l).
Proof.
  intros P l lower upper Hlower_nonnegative Hlower_upper Hupper_length Hall.
  apply (Forall_intro_Znth_local__alternating_purchase_optimum
    (sublist lower upper l) P 0).
  intros index Hindex.
  assert (Hsub_length : Zlength (sublist lower upper l) = upper - lower).
  { apply Zlength_sublist. Lia.lia. }
  rewrite Hsub_length in Hindex.
  rewrite (Znth_sublist 0 lower index upper l) by Lia.lia.
  exact (Forall_Znth_local__alternating_purchase_optimum
    P l (index + lower) 0 Hall ltac:(Lia.lia)).
Qed.
Lemma prefix_sum_mono__alternating_purchase_optimum :
  forall (sorted : list Z) (lower upper : Z),
    Forall (Z.le 0) sorted ->
    0 <= lower -> lower <= upper -> upper <= Zlength sorted ->
    sum (sublist 0 lower sorted) <= sum (sublist 0 upper sorted).
Proof.
  intros sorted lower upper Hnonnegative Hlower_nonnegative Hlower_upper Hupper_length.
  assert (Hsplit : sublist 0 upper sorted =
      sublist 0 lower sorted ++ sublist lower upper sorted).
  { apply sublist_split; Lia.lia. }
  rewrite Hsplit, sum_app.
  assert (Htail : Forall (Z.le 0) (sublist lower upper sorted)).
  { apply (Forall_sublist_Z_local__alternating_purchase_optimum
      (Z.le 0) sorted lower upper Hlower_nonnegative Hlower_upper Hupper_length Hnonnegative). }
  assert (Htail_sum :=
    sum_nonnegative__alternating_purchase_optimum (sublist lower upper sorted) Htail).
  Lia.lia.
Qed.
Lemma prefix_append_single__alternating_purchase_optimum :
  forall (sorted : list Z) (singles : Z),
    1 <= singles -> singles <= Zlength sorted ->
    sum (sublist 0 singles sorted) =
      sum (sublist 0 (singles - 1) sorted) + Znth (singles - 1) sorted 0.
Proof.
  intros sorted singles Hsingles_positive Hsingles_length.
  assert (Hsplit : sublist 0 singles sorted =
      sublist 0 (singles - 1) sorted ++ sublist (singles - 1) singles sorted).
  { apply sublist_split; Lia.lia. }
  assert (Hsingle : sublist (singles - 1) singles sorted =
      [Znth (singles - 1) sorted 0]).
  { assert (Hsingle0 : sublist (singles - 1) ((singles - 1) + 1) sorted =
        [Znth (singles - 1) sorted 0]).
    { apply (@sublist_single Z 0 (singles - 1) sorted). Lia.lia. }
    assert (Hhigh : singles = (singles - 1) + 1) by Lia.lia.
    rewrite <- Hhigh in Hsingle0.
    exact Hsingle0. }
  rewrite Hsplit, Hsingle, sum_app.
  simpl. Lia.lia.
Qed.
Lemma CheapestPairPrefix_prefix__alternating_purchase_optimum :
  forall (odd even : list Z) (limit pair : Z),
    CheapestPairPrefix odd even limit pair ->
    CheapestPairPrefix (sublist 0 limit odd) (sublist 0 limit even) limit pair.
Proof.
  intros odd even limit pair Hmin.
  unfold CheapestPairPrefix, min_value_of_subset, min_object_of_subset in Hmin.
  unfold CheapestPairPrefix, min_value_of_subset, min_object_of_subset.
  destruct Hmin as [value [[Hvalue_in Hvalue_min] Hvalue_eq]].
  exists value.
  split.
  - split.
    + destruct Hvalue_in as [Hsentinel | Hreal].
      * left. exact Hsentinel.
      * right. destruct Hreal as [index [Hindex Hprice]].
        exists index. split; [exact Hindex |].
        rewrite (Znth_sublist 0 0 index limit odd) by Lia.lia.
        rewrite (Znth_sublist 0 0 index limit even) by Lia.lia.
        replace (index + 0) with index by Lia.lia.
        exact Hprice.
    + intros candidate Hcandidate.
      apply Hvalue_min.
      destruct Hcandidate as [Hsentinel | Hreal].
      * left. exact Hsentinel.
      * right. destruct Hreal as [index [Hindex Hprice]].
        exists index. split; [exact Hindex |].
        rewrite (Znth_sublist 0 0 index limit odd) in Hprice by Lia.lia.
        rewrite (Znth_sublist 0 0 index limit even) in Hprice by Lia.lia.
        replace (index + 0) with index in Hprice by Lia.lia.
        exact Hprice.
  - exact Hvalue_eq.
Qed.
Lemma feasible_prefix_budget__alternating_purchase_optimum :
  forall (odd even sorted quantities : list Z) (budget pair : Z),
    Zlength even = Zlength odd ->
    Zlength quantities = Zlength odd ->
    Forall (Z.le 0) quantities ->
    CheapestPairPrefix odd even (Zlength odd) pair ->
    PurchaseCost odd even quantities <= budget ->
    0 < pair ->
    Permutation odd sorted ->
    increasing sorted ->
    sum (sublist 0
      (sum (map (fun quantity => quantity - 2 * (quantity / 2)) quantities)) sorted) <= budget.
Proof.
  intros odd even sorted quantities budget pair
    HevenLength HquantityLength HquantitiesNonnegative Hcheapest Hfeasible
    HpairPositive Hpermutation Hsorted.
  pose (indicator := map (fun quantity => quantity - 2 * (quantity / 2)) quantities).
  pose (halves := map (fun quantity => quantity / 2) quantities).
  assert (HindicatorProperty : Forall (fun value => value = 0 \/ value = 1) indicator).
  { unfold indicator. apply parity_indicator__alternating_purchase_optimum. exact HquantitiesNonnegative. }
  assert (HindicatorLength : Zlength indicator = Zlength odd).
  { unfold indicator. rewrite Zlength_map. Lia.lia. }
  assert (HhalvesNonnegative : Forall (Z.le 0) halves).
  { unfold halves. apply floor_half_nonnegative__alternating_purchase_optimum.
    exact HquantitiesNonnegative. }
  assert (HhalvesLength : Zlength halves = Zlength odd).
  { unfold halves. rewrite Zlength_map. Lia.lia. }
  assert (HsortedLength : Zlength sorted = Zlength odd).
  { symmetry. apply Permutation_Zlength_local__alternating_purchase_optimum. exact Hpermutation. }
  destruct (permute_indicator_for_sort__alternating_purchase_optimum
      odd sorted indicator Hpermutation HindicatorLength HindicatorProperty)
    as [sorted_indicator [HsortedIndicatorLength
      [HsortedIndicatorProperty [HsortedIndicatorSum HsortedIndicatorWeighted]]]].
  assert (HprefixSortedSingle :=
    sorted_prefix_indicator_min__alternating_purchase_optimum
      sorted sorted_indicator HsortedIndicatorLength HsortedIndicatorProperty Hsorted).
  pose (singleExpression :=
    sum (map (fun item =>
      let x := fst item in let q := snd (snd item) in
      (q - 2 * (q / 2)) * x) (combine odd (combine even quantities)))).
  assert (HsingleExpression :
      singleExpression =
      sum (map (fun item : Z * Z => fst item * snd item)
        (combine odd indicator))).
  { unfold singleExpression, indicator.
    apply single_price_indicator__alternating_purchase_optimum; Lia.lia. }
  assert (HprefixLowerSingle :
      sum (sublist 0 (sum indicator) sorted) <= singleExpression).
  { rewrite HsingleExpression.
    rewrite HsortedIndicatorWeighted in HprefixSortedSingle.
    rewrite HsortedIndicatorSum in HprefixSortedSingle.
    exact HprefixSortedSingle. }
  assert (HpairValuesLower :=
    pair_values_lower_mapped__alternating_purchase_optimum
      odd even pair HevenLength Hcheapest).
  pose (pairExpression :=
    sum (map (fun item =>
      let x := fst item in let y := fst (snd item) in let q := snd (snd item) in
      (q / 2) * (x + y)) (combine odd (combine even quantities)))).
  assert (HpairExpression :
      pairExpression =
      sum (map (fun item : Z * Z => fst item * snd item)
        (combine halves
          (map (fun item : Z * Z => fst item + snd item) (combine odd even))))).
  { unfold pairExpression, halves.
    apply pair_price_weighted__alternating_purchase_optimum; Lia.lia. }
  assert (HpairValuesLength :
      Zlength (map (fun item : Z * Z => fst item + snd item) (combine odd even)) =
      Zlength odd).
  { rewrite Zlength_map, Zlength_combine, HevenLength. Lia.lia. }
  assert (HhalvesPairLower :
      sum halves * pair <=
      sum (map (fun item : Z * Z => fst item * snd item)
        (combine halves
          (map (fun item : Z * Z => fst item + snd item) (combine odd even))))).
  { apply weighted_sum_lower__alternating_purchase_optimum; [Lia.lia | exact HhalvesNonnegative |
      exact HpairValuesLower]. }
  assert (HpairLower : sum halves * pair <= pairExpression).
  { rewrite HpairExpression. exact HhalvesPairLower. }
  assert (HhalvesSumNonnegative :=
    sum_nonnegative__alternating_purchase_optimum halves HhalvesNonnegative).
  assert (HhalvesPairNonnegative : 0 <= sum halves * pair).
  { apply Z.mul_nonneg_nonneg; [exact HhalvesSumNonnegative | Lia.lia]. }
  assert (HpairExpressionNonnegative : 0 <= pairExpression).
  { exact (Z.le_trans _ _ _ HhalvesPairNonnegative HpairLower). }
  assert (Hdecompose :=
    PurchaseCost_decompose__alternating_purchase_optimum odd even quantities).
  fold singleExpression pairExpression in Hdecompose.
  assert (HsingleExpressionBudget : singleExpression <= budget).
  { assert (HsingleExpressionCost : singleExpression <= PurchaseCost odd even quantities).
    { rewrite Hdecompose. Lia.lia. }
    exact (Z.le_trans _ _ _ HsingleExpressionCost Hfeasible). }
  fold indicator.
  exact (Z.le_trans _ _ _ HprefixLowerSingle HsingleExpressionBudget).
Qed.
Lemma PrefixBest_quantity_upper_unaffordable_tail__alternating_purchase_optimum :
  forall (odd even sorted quantities : list Z) (budget pair limit answer : Z),
    Zlength even = Zlength odd ->
    Zlength quantities = Zlength odd ->
    Forall (Z.le 0) quantities ->
    CheapestPairPrefix odd even (Zlength odd) pair ->
    PurchaseCost odd even quantities <= budget ->
    0 < pair ->
    Permutation odd sorted ->
    increasing sorted ->
    Forall (Z.le 0) sorted ->
    PrefixBest sorted budget pair limit answer ->
    1 <= limit -> limit <= Zlength sorted ->
    sum (sublist 0 (limit - 1) sorted) + Znth (limit - 1) sorted 0 > budget ->
    sum quantities <= answer.
Proof.
  intros odd even sorted quantities budget pair limit answer
    HevenLength HquantityLength HquantitiesNonnegative Hcheapest Hfeasible
    HpairPositive Hpermutation Hsorted HsortedNonnegative Hbest
    HlimitPositive HlimitLength HlimitUnaffordable.
  pose (indicator := map (fun quantity => quantity - 2 * (quantity / 2)) quantities).
  assert (HindicatorProperty : Forall (fun value => value = 0 \/ value = 1) indicator).
  { unfold indicator. apply parity_indicator__alternating_purchase_optimum.
    exact HquantitiesNonnegative. }
  assert (HindicatorBounds :=
    sum_indicator_bounds__alternating_purchase_optimum indicator HindicatorProperty).
  assert (HindicatorLength : Zlength indicator = Zlength odd).
  { unfold indicator. rewrite Zlength_map. Lia.lia. }
  assert (HsortedLength : Zlength sorted = Zlength odd).
  { symmetry. apply Permutation_Zlength_local__alternating_purchase_optimum. exact Hpermutation. }
  assert (Hsmall : sum indicator < limit).
  { destruct (Z_le_gt_dec limit (sum indicator)) as [HtooMany | Hsmall].
    - exfalso.
      assert (HsingleCountLength : sum indicator <= Zlength sorted).
      { assert (HupperOdd : sum indicator <= Zlength odd).
        { pose proof (proj2 HindicatorBounds) as Hupper.
          rewrite HindicatorLength in Hupper. exact Hupper. }
        Lia.lia. }
      assert (HprefixQuantityBudget :=
        feasible_prefix_budget__alternating_purchase_optimum
          odd even sorted quantities budget pair HevenLength HquantityLength
          HquantitiesNonnegative Hcheapest Hfeasible HpairPositive Hpermutation Hsorted).
      fold indicator in HprefixQuantityBudget.
      assert (HprefixMono := prefix_sum_mono__alternating_purchase_optimum
        sorted limit (sum indicator) HsortedNonnegative ltac:(Lia.lia)
        HtooMany HsingleCountLength).
      assert (Happend := prefix_append_single__alternating_purchase_optimum
        sorted limit HlimitPositive HlimitLength).
      assert (HlimitPrefixUnaffordable : budget < sum (sublist 0 limit sorted)).
      { rewrite Happend. Lia.lia. }
      Lia.lia.
    - Lia.lia. }
  exact (PrefixBest_quantity_upper__alternating_purchase_optimum
    odd even sorted quantities budget pair limit answer HevenLength HquantityLength
    HquantitiesNonnegative Hcheapest Hfeasible HpairPositive Hpermutation Hsorted
    Hbest Hsmall).
Qed.
Lemma Forall_nonnegative_of_positive__alternating_purchase_optimum :
  forall (values : list Z), Forall (Z.le 1) values -> Forall (Z.le 0) values.
Proof.
  intros values Hpositive.
  induction values as [|value values IH].
  - constructor.
  - inversion Hpositive as [|value' values' Hvalue Htail [Hsame HvaluesEq]].
    constructor.
    + Lia.lia.
    + apply IH. exact Htail.
Qed.
Lemma sublist_replace_Znth_snoc__merge_cursor_step : forall (buffer : list Z)
  (lo hi : Z) (value : Z),
  0 <= lo <= hi ->
  hi < Zlength buffer ->
  sublist lo (hi + 1) (replace_Znth hi value buffer) =
    sublist lo hi buffer ++ [value].
Proof.
  intros buffer lo hi value Hrange Hbound.
  rewrite (sublist_split lo (hi + 1) hi (replace_Znth hi value buffer)) by
    (rewrite ?Zlength_replace_Znth; lia).
  assert (Hprefix : sublist lo hi (replace_Znth hi value buffer) = sublist lo hi buffer).
  { apply (proj2 (list_eq_ext _ _ 0)).
    split.
    - rewrite (Zlength_sublist lo hi (replace_Znth hi value buffer)) by
        (rewrite Zlength_replace_Znth; lia).
      rewrite (Zlength_sublist lo hi buffer) by lia. reflexivity.
    - intros index Hindex.
      assert (Hindexbounds : 0 <= index < hi - lo).
      { rewrite (Zlength_sublist lo hi (replace_Znth hi value buffer)) in Hindex by
          (rewrite Zlength_replace_Znth; lia). lia. }
      rewrite !Znth_sublist by lia.
      rewrite Znth_replace_Znth_Diff by lia. reflexivity. }
  rewrite Hprefix.
  rewrite (@sublist_single Z 0 hi (replace_Znth hi value buffer)) by
    (rewrite Zlength_replace_Znth; lia).
  rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.
Lemma forall_app__merge_cursor_step : forall {A : Type} (P : A -> Prop) (l1 l2 : list A),
  Forall P l1 -> Forall P l2 -> Forall P (l1 ++ l2).
Proof.
  intros A P l1 l2 H1 H2.
  induction l1 as [| head tail IH]; simpl in *.
  - exact H2.
  - inversion H1; subst.
    constructor; auto.
Qed.
Lemma increasing_snoc__merge_cursor_step : forall (prefix : list Z) (value : Z),
  increasing prefix ->
  Forall (fun element => element <= value) prefix ->
  increasing (prefix ++ [value]).
Proof.
  intros prefix.
  induction prefix as [| head tail IH]; intros value Hinc Hle; simpl in *.
  - constructor.
  - inversion Hle; subst.
    destruct tail as [| next tail]; simpl in *.
    + constructor; [exact H1 | constructor].
    + destruct Hinc as [Hht HincTail].
      constructor.
      * exact Hht.
      * apply IH; [exact HincTail | exact H2].
Qed.
Lemma forall_app_l__merge_cursor_step : forall {A : Type} (P : A -> Prop) (l1 l2 : list A),
  Forall P (l1 ++ l2) -> Forall P l1.
Proof.
  intros A P l1 l2 H.
  induction l1 as [| head tail IH]; simpl in *.
  - constructor.
  - inversion H; subst. constructor; auto.
Qed.
Lemma forall_app_r__merge_cursor_step : forall {A : Type} (P : A -> Prop) (l1 l2 : list A),
  Forall P (l1 ++ l2) -> Forall P l2.
Proof.
  intros A P l1 l2 H.
  induction l1 as [| head tail IH]; simpl in *.
  - exact H.
  - inversion H; subst. apply IH. exact H3.
Qed.
Lemma sublist_forall_weaken__merge_cursor_step : forall (P : Z -> Prop)
  (values : list Z) (lo hi lo' hi' : Z),
  0 <= lo -> lo <= lo' -> lo' <= hi' -> hi' <= hi -> hi <= Zlength values ->
  Forall P (sublist lo hi values) -> Forall P (sublist lo' hi' values).
Proof.
  intros P values lo hi lo' hi' Hlo Hllo Hlh Hhh Hbound Hforall.
  assert (Hsplit1 : sublist lo hi values = sublist lo lo' values ++ sublist lo' hi values).
  { apply sublist_split; lia. }
  assert (Hsplit2 : sublist lo' hi values = sublist lo' hi' values ++ sublist hi' hi values).
  { apply sublist_split; lia. }
  rewrite Hsplit1 in Hforall.
  rewrite Hsplit2 in Hforall.
  rewrite app_assoc in Hforall.
  apply forall_app_l__merge_cursor_step with (l2 := sublist hi' hi values) in Hforall.
  apply forall_app_r__merge_cursor_step with (l1 := sublist lo lo' values) in Hforall.
  exact Hforall.
Qed.
Lemma increasing_aux_forall__merge_cursor_step : forall (tail : list Z) (head : Z),
  increasing_aux tail head ->
  Forall (fun element => head <= element) tail.
Proof.
  intros tail.
  induction tail as [| element rest IH]; intros head Haux; constructor.
  - simpl in Haux. destruct Haux as [Hhead _]. exact Hhead.
  - simpl in Haux. destruct Haux as [HheadElement HauxRest].
    apply Forall_forall. intros item Hitem.
    pose proof ((proj1 (Forall_forall _ _)) (IH element HauxRest) item Hitem) as HelementItem.
    exact (Z.le_trans head element item HheadElement HelementItem).
Qed.
Lemma increasing_head_le_sublist__merge_cursor_step : forall (values : list Z)
  (lo hi : Z),
  0 <= lo -> lo < hi -> hi <= Zlength values ->
  increasing (sublist lo hi values) ->
  Forall (fun element => Znth lo values 0 <= element) (sublist (lo + 1) hi values).
Proof.
  intros values lo hi Hlo Hlt Hbound Hinc.
  assert (Hsplit : sublist lo hi values =
      sublist lo (lo + 1) values ++ sublist (lo + 1) hi values).
  { apply sublist_split; lia. }
  rewrite Hsplit in Hinc.
  rewrite (@sublist_single Z 0 lo values) in Hinc by lia.
  unfold increasing in Hinc. simpl in Hinc.
  apply increasing_aux_forall__merge_cursor_step in Hinc.
  exact Hinc.
Qed.
Lemma increasing_app_tail__merge_cursor_step : forall (prefix suffix : list Z),
  increasing (prefix ++ suffix) -> increasing suffix.
Proof.
  intros prefix.
  induction prefix as [| head tail IH]; intros suffix Hinc; simpl in *.
  - exact Hinc.
  - unfold increasing in Hinc. simpl in Hinc.
    pose proof (increasing_aux_tail_increasing (tail ++ suffix) head Hinc) as Htail.
    apply IH. exact Htail.
Qed.
Lemma increasing_sublist_weaken__merge_cursor_step : forall (values : list Z)
  (lo hi lo' : Z),
  0 <= lo -> lo <= lo' -> lo' <= hi -> hi <= Zlength values ->
  increasing (sublist lo hi values) -> increasing (sublist lo' hi values).
Proof.
  intros values lo hi lo' Hlo Hllo Hlh Hbound Hinc.
  assert (Hsplit : sublist lo hi values =
      sublist lo lo' values ++ sublist lo' hi values).
  { apply sublist_split; lia. }
  rewrite Hsplit in Hinc.
  apply increasing_app_tail__merge_cursor_step in Hinc.
  exact Hinc.
Qed.
Lemma Znth_head_in_sublist__merge_cursor_step : forall (values : list Z) (lo hi : Z),
  0 <= lo -> lo < hi -> hi <= Zlength values ->
  In (Znth lo values 0) (sublist lo hi values).
Proof.
  intros values lo hi Hlo Hlt Hbound.
  rewrite (sublist_split lo hi (lo + 1) values) by lia.
  rewrite (@sublist_single Z 0 lo values) by lia.
  simpl. left. auto.
Qed.
Lemma MergePrefix_write_right__merge_cursor_step : forall
  (values buffer : list Z) (begin middle finish left right output : Z),
  0 <= begin -> begin <= left -> left <= middle -> middle <= right -> right < finish ->
  finish <= Zlength values -> begin <= output -> output < Zlength buffer ->
  output = left + right - middle ->
  MergePrefix values buffer begin middle finish left right output ->
  Forall (fun element => element <= Znth right values 0) (sublist begin output buffer) ->
  Forall (fun element => Znth right values 0 <= element)
    (sublist left middle values) ->
  Forall (fun element => Znth right values 0 <= element)
    (sublist (right + 1) finish values) ->
  MergePrefix values (replace_Znth output (Znth right values 0) buffer)
    begin middle finish left (right + 1) (output + 1).
Proof.
  intros values buffer begin middle finish left right output Hbegin Hbl Hlm Hmr Hrf Hvalues
    Hbo Hob Houtr Hmerge HoldPrefix HselLeft HselRight.
  unfold MergePrefix in *.
  destruct Hmerge as [Hout [Hperm [Hinc Hdom]]].
  replace (sublist begin (output + 1) (replace_Znth output (Znth right values 0) buffer))
    with (sublist begin output buffer ++ [Znth right values 0]) by
    (symmetry; apply sublist_replace_Znth_snoc__merge_cursor_step; lia).
  split; [lia |].
  split.
  - assert (HrightSub : sublist middle (right + 1) values =
        sublist middle right values ++ [Znth right values 0]).
    { rewrite (sublist_split middle (right + 1) right values) by lia. rewrite (@sublist_single Z 0 right values) by lia. reflexivity. }
    rewrite HrightSub.
    rewrite app_assoc.
    apply Permutation_app with
      (l := sublist begin left values ++ sublist middle right values)
      (m := [Znth right values 0])
      (l' := sublist begin output buffer)
      (m' := [Znth right values 0]); [exact Hperm | apply Permutation_refl].
  - split.
    + apply increasing_snoc__merge_cursor_step; [exact Hinc | exact HoldPrefix].
    + apply forall_app__merge_cursor_step.
      * apply Forall_forall. intros element Helement.
        pose proof ((proj1 (Forall_forall _ _)) Hdom element Helement) as Hold.
        pose proof (forall_app_l__merge_cursor_step (Z.le element)
          (sublist left middle values) (sublist right finish values) Hold) as HoldLeft.
        pose proof (forall_app_r__merge_cursor_step (Z.le element)
          (sublist left middle values) (sublist right finish values) Hold) as HoldRight.
        apply forall_app__merge_cursor_step.
        -- exact HoldLeft.
        -- apply sublist_forall_weaken__merge_cursor_step with
             (values := values) (lo := right) (hi := finish)
             (lo' := right + 1) (hi' := finish); try lia.
           exact HoldRight.
      * simpl. constructor.
        -- apply forall_app__merge_cursor_step.
           ++ exact HselLeft.
           ++ exact HselRight.
        -- constructor.
Qed.
Lemma MergePrefix_write_left__merge_cursor_step : forall
  (values buffer : list Z) (begin middle finish left right output : Z),
  0 <= begin -> begin <= left -> left < middle -> middle <= right -> right <= finish ->
  finish <= Zlength values -> begin <= output -> output < Zlength buffer ->
  output = left + right - middle ->
  MergePrefix values buffer begin middle finish left right output ->
  Forall (fun element => element <= Znth left values 0) (sublist begin output buffer) ->
  Forall (fun element => Znth left values 0 <= element)
    (sublist (left + 1) middle values) ->
  Forall (fun element => Znth left values 0 <= element)
    (sublist right finish values) ->
  MergePrefix values (replace_Znth output (Znth left values 0) buffer)
    begin middle finish (left + 1) right (output + 1).
Proof.
  intros values buffer begin middle finish left right output Hbegin Hbl Hlf Hmr Hrf Hvalues
    Hbo Hob Houtr Hmerge HoldPrefix HselLeft HselRight.
  unfold MergePrefix in *.
  destruct Hmerge as [Hout [Hperm [Hinc Hdom]]].
  replace (sublist begin (output + 1) (replace_Znth output (Znth left values 0) buffer))
    with (sublist begin output buffer ++ [Znth left values 0]) by
    (symmetry; apply sublist_replace_Znth_snoc__merge_cursor_step; lia).
  split; [lia |].
  split.
  - assert (HleftSub : sublist begin (left + 1) values =
        sublist begin left values ++ [Znth left values 0]).
    { rewrite (sublist_split begin (left + 1) left values) by lia. rewrite (@sublist_single Z 0 left values) by lia. reflexivity. }
    rewrite HleftSub.
    assert (Hreorder : Permutation
      ((sublist begin left values ++ [Znth left values 0]) ++ sublist middle right values)
      ((sublist begin left values ++ sublist middle right values) ++ [Znth left values 0])).
    { repeat rewrite <- app_assoc.
      apply Permutation_app with
        (l := sublist begin left values)
        (m := [Znth left values 0] ++ sublist middle right values)
        (l' := sublist begin left values)
        (m' := sublist middle right values ++ [Znth left values 0]);
      [apply Permutation_refl | apply Permutation_app_comm]. }
    assert (HtailPerm : Permutation
      ((sublist begin left values ++ sublist middle right values) ++ [Znth left values 0])
      (sublist begin output buffer ++ [Znth left values 0])).
    { apply Permutation_app with
        (l := sublist begin left values ++ sublist middle right values)
        (m := [Znth left values 0])
        (l' := sublist begin output buffer)
        (m' := [Znth left values 0]); [exact Hperm | apply Permutation_refl]. }
    eapply Permutation_trans; [exact Hreorder | exact HtailPerm].
  - split.
    + apply increasing_snoc__merge_cursor_step; [exact Hinc | exact HoldPrefix].
    + apply forall_app__merge_cursor_step.
      * apply Forall_forall. intros element Helement.
        pose proof ((proj1 (Forall_forall _ _)) Hdom element Helement) as Hold.
        pose proof (forall_app_l__merge_cursor_step (Z.le element)
          (sublist left middle values) (sublist right finish values) Hold) as HoldLeft.
        pose proof (forall_app_r__merge_cursor_step (Z.le element)
          (sublist left middle values) (sublist right finish values) Hold) as HoldRight.
        apply forall_app__merge_cursor_step.
        -- apply sublist_forall_weaken__merge_cursor_step with
             (values := values) (lo := left) (hi := middle)
             (lo' := left + 1) (hi' := middle); try lia.
           exact HoldLeft.
        -- exact HoldRight.
      * simpl. constructor.
        -- apply forall_app__merge_cursor_step.
           ++ exact HselLeft.
           ++ exact HselRight.
        -- constructor.
Qed.
Lemma sublist_nil_by_range__merge_cursor_step : forall (values : list Z) (lo hi : Z),
  0 <= lo -> hi <= lo -> hi <= Zlength values -> sublist lo hi values = nil.
Proof.
  intros values lo hi Hlo Hhi Hbound.
  apply sublist_nil. lia.
Qed.
Lemma MergePrefix_old_le_right__merge_cursor_step : forall
  (values buffer : list Z) (begin middle finish left right output : Z),
  MergePrefix values buffer begin middle finish left right output ->
  In (Znth right values 0) (sublist right finish values) ->
  Forall (fun element => element <= Znth right values 0) (sublist begin output buffer).
Proof.
  intros values buffer begin middle finish left right output Hmerge Hin.
  unfold MergePrefix in Hmerge.
  destruct Hmerge as [_ [_ [_ Hdom]]].
  apply Forall_forall. intros element Helement.
  pose proof ((proj1 (Forall_forall _ _)) Hdom element Helement) as Hold.
  pose proof (forall_app_r__merge_cursor_step (Z.le element)
    (sublist left middle values) (sublist right finish values) Hold) as HoldRight.
  exact ((proj1 (Forall_forall _ _)) HoldRight (Znth right values 0) Hin).
Qed.
Lemma MergePrefix_old_le_left__merge_cursor_step : forall
  (values buffer : list Z) (begin middle finish left right output : Z),
  MergePrefix values buffer begin middle finish left right output ->
  In (Znth left values 0) (sublist left middle values) ->
  Forall (fun element => element <= Znth left values 0) (sublist begin output buffer).
Proof.
  intros values buffer begin middle finish left right output Hmerge Hin.
  unfold MergePrefix in Hmerge.
  destruct Hmerge as [_ [_ [_ Hdom]]].
  apply Forall_forall. intros element Helement.
  pose proof ((proj1 (Forall_forall _ _)) Hdom element Helement) as Hold.
  pose proof (forall_app_l__merge_cursor_step (Z.le element)
    (sublist left middle values) (sublist right finish values) Hold) as HoldLeft.
  exact ((proj1 (Forall_forall _ _)) HoldLeft (Znth left values 0) Hin).
Qed.
Lemma Forall_Znth__prefix_optimization :
  forall (P : Z -> Prop) (d : Z) (l : list Z) (i : Z),
    Forall P l -> 0 <= i < Zlength l -> P (Znth i l d).
Proof.
  intros P d l i Hall Hi.
  apply Forall_forall with (x := Znth i l d) in Hall.
  - exact Hall.
  - unfold Znth.
    apply nth_In.
    replace (length l) with (Z.to_nat (Zlength l)).
    + apply Z2Nat.inj_lt; lia.
    + rewrite Zlength_correct, Nat2Z.id. reflexivity.
Qed.
Lemma In_firstn__prefix_optimization :
  forall {A : Type} (n : nat) (l : list A) (x : A),
    In x (firstn n l) -> In x l.
Proof.
  induction n as [| n IH]; intros l x H; simpl in *.
  - contradiction.
  - destruct l as [| a l]; simpl in *.
    + contradiction.
    + destruct H as [H | H].
      * left. exact H.
      * right. exact (IH l x H).
Qed.
Lemma In_skipn__prefix_optimization :
  forall {A : Type} (n : nat) (l : list A) (x : A),
    In x (skipn n l) -> In x l.
Proof.
  induction n as [| n IH]; intros l x H; simpl in *.
  - exact H.
  - destruct l as [| a l]; simpl in *.
    + contradiction.
    + right. exact (IH l x H).
Qed.
Lemma Forall_sublist__prefix_optimization :
  forall (P : Z -> Prop) (l : list Z) (lo hi : Z),
    Forall P l -> Forall P (sublist lo hi l).
Proof.
  intros P l lo hi Hall.
  apply Forall_forall.
  intros x Hx.
  apply Forall_forall with (x := x) in Hall.
  - exact Hall.
  - unfold sublist in Hx.
    apply In_firstn__prefix_optimization with (n := Z.to_nat hi) (l := l).
    apply In_skipn__prefix_optimization with (n := Z.to_nat lo) (l := firstn (Z.to_nat hi) l).
    exact Hx.
Qed.
Lemma prefix_sum_snoc__prefix_optimization :
  forall (l : list Z) (i : Z),
    0 < i ->
    sum (sublist 0 i l) = sum (sublist 0 (i - 1) l) + Znth (i - 1) l 0.
Proof.
  induction l as [| a l IH]; intros i Hi.
  - rewrite (Zsublist_of_nil 0 i), (Zsublist_of_nil 0 (i - 1)).
    unfold Znth. destruct (Z.to_nat (i - 1)); simpl; lia.
  - destruct (Z.eq_dec i 1).
    + subst i.
      rewrite (sublist_cons1 1 a l) by lia.
      replace (1 - 1) with 0 by lia.
      rewrite (Zsublist_nil l 0 0) by lia.
      rewrite (Znth0_cons 0 a l).
      simpl. lia.
    + assert (1 < i) by lia.
      rewrite (sublist_cons1 i a l) by lia.
      rewrite (sublist_cons1 (i - 1) a l) by lia.
      rewrite (Znth_cons 0 (i - 1) a l) by lia.
      simpl.
      pose proof (IH (i - 1) ltac:(lia)) as Hind.
      lia.
Qed.
Lemma sublist_prefix_of_prefix__prefix_optimization :
  forall (l : list Z) (mid endpoint : Z),
    0 <= mid ->
    0 <= endpoint ->
    endpoint <= mid ->
    sublist 0 endpoint (sublist 0 mid l) = sublist 0 endpoint l.
Proof.
  induction l as [| a l IH]; intros mid endpoint Hmid Hend Hle.
  - repeat rewrite (Zsublist_of_nil 0 mid), (Zsublist_of_nil 0 endpoint).
    reflexivity.
  - destruct (Z.eq_dec mid 0).
    + subst mid.
      assert (endpoint = 0) by lia.
      subst endpoint.
      repeat rewrite (Zsublist_nil (a :: l) 0 0) by lia.
      try rewrite (Zsublist_of_nil 0 0).
      reflexivity.
    + assert (0 < mid) by lia.
      rewrite (sublist_cons1 mid a l) by lia.
      destruct (Z.eq_dec endpoint 0).
      * subst endpoint.
        repeat rewrite (Zsublist_nil (a :: sublist 0 (mid - 1) l) 0 0) by lia.
        repeat rewrite (Zsublist_nil (a :: l) 0 0) by lia.
        try rewrite (Zsublist_of_nil 0 0).
        reflexivity.
      * assert (0 < endpoint) by lia.
        rewrite (sublist_cons1 endpoint a (sublist 0 (mid - 1) l)) by lia.
        rewrite (sublist_cons1 endpoint a l) by lia.
        f_equal.
        apply IH; lia.
Qed.
Lemma prefix_sublist_length_le__prefix_optimization :
  forall (l : list Z) (i : Z),
    0 <= i -> Zlength (sublist 0 i l) <= i.
Proof.
  intros l i Hi.
  rewrite Zlength_sublist'.
  replace (Z.to_nat 0) with 0%nat by reflexivity.
  rewrite Nat.sub_0_r.
  assert (Z.of_nat (Nat.min (Z.to_nat i) (length l)) <=
          Z.of_nat (Z.to_nat i)) as Hle.
  { apply Nat2Z.inj_le. apply Nat.le_min_l. }
  rewrite Z2Nat.id in Hle by lia.
  exact Hle.
Qed.
Lemma prefix_sublist_eq_full__prefix_optimization :
  forall (l : list Z) (i : Z),
    Zlength l <= i -> sublist 0 i l = l.
Proof.
  intros l i Hi.
  unfold sublist.
  rewrite skipn_O.
  apply firstn_all2.
  replace (length l) with (Z.to_nat (Zlength l)).
  - apply Z2Nat.inj_le.
    + pose proof (Zlength_nonneg l); lia.
    + pose proof (Zlength_nonneg l); lia.
    + exact Hi.
  - rewrite Zlength_correct, Nat2Z.id. reflexivity.
Qed.
Lemma Znth_out_of_range__prefix_optimization :
  forall (l : list Z) (i d : Z),
    Zlength l <= i -> Znth i l d = d.
Proof.
  intros l i d Hi.
  unfold Znth.
  apply nth_overflow.
  replace (length l) with (Z.to_nat (Zlength l)).
  - apply Z2Nat.inj_le.
    + pose proof (Zlength_nonneg l); lia.
    + pose proof (Zlength_nonneg l); lia.
    + exact Hi.
  - rewrite Zlength_correct, Nat2Z.id. reflexivity.
Qed.
Lemma sum_nonneg__prefix_optimization :
  forall l : list Z, Forall (Z.le 1) l -> 0 <= sum l.
Proof.
  induction l as [| a l IH]; intros Hall.
  - simpl. lia.
  - inversion Hall as [| ? ? Ha Htail]. subst.
    simpl.
    pose proof (IH Htail). lia.
Qed.
Lemma sum_at_least_length__prefix_optimization :
  forall l : list Z, Forall (Z.le 1) l -> Zlength l <= sum l.
Proof.
  induction l as [| a l IH]; intros Hall.
  - rewrite Zlength_nil. simpl. lia.
  - inversion Hall as [| ? ? Ha Htail]. subst.
    simpl.
    rewrite Zlength_cons.
    pose proof (IH Htail). lia.
Qed.
Lemma sum_at_most_bound__prefix_optimization :
  forall (l : list Z) (bound count : Z),
    0 <= bound -> 0 <= count ->
    Forall (Z.ge bound) l -> Zlength l <= count ->
    sum l <= count * bound.
Proof.
  induction l as [| a l IH]; intros bound count Hbound Hcount Hall Hlen.
  - simpl. lia.
  - inversion Hall as [| ? ? Ha Htail]. subst.
    simpl in *.
    rewrite Zlength_cons in Hlen.
    pose proof (Zlength_nonneg l) as Hlen_nonneg.
    assert (0 <= count - 1) as Hcount' by lia.
    assert (Zlength l <= count - 1) as Hlen' by lia.
    pose proof (IH bound (count - 1) Hbound Hcount' Htail Hlen') as Hind.
    nia.
Qed.
Lemma quotient_nonneg__prefix_optimization :
  forall a b : Z, 0 <= a -> 0 < b -> 0 <= a ÷ b.
Proof.
  intros a b Ha Hb.
  rewrite Z.quot_div_nonneg by lia.
  remember (a / b) as quotient eqn:Hquotient.
  pose proof (Z_div_pos a b ltac:(lia) ltac:(lia)) as Hpos.
  rewrite <- Hquotient in Hpos.
  exact Hpos.
Qed.
Lemma double_quotient_le__prefix_optimization :
  forall a b : Z, 0 <= a -> 2 <= b -> 2 * (a ÷ b) <= a.
Proof.
  intros a b Ha Hb.
  rewrite Z.quot_div_nonneg by lia.
  remember (a / b) as quotient eqn:Hquotient.
  remember (a mod b) as remainder eqn:Hremainder.
  pose proof (Z_div_mod_eq_full a b) as Hdecomp.
  rewrite <- Hquotient in Hdecomp.
  rewrite <- Hremainder in Hdecomp.
  pose proof (Z_mod_lt a b ltac:(lia)) as Hmod.
  rewrite <- Hremainder in Hmod.
  pose proof (Z_div_pos a b ltac:(lia) ltac:(lia)) as Hpos.
  rewrite <- Hquotient in Hpos.
  clear Hquotient Hremainder.
  nia.
Qed.
Lemma PrefixBest_extend_improve__prefix_optimization :
  forall (sorted : list Z) (budget pair singles answer newcost : Z),
    0 < pair ->
    0 <= singles ->
    singles <= Zlength sorted ->
    newcost = sum (sublist 0 singles sorted) ->
    newcost <= budget ->
    PrefixBest sorted budget pair singles answer ->
    answer < singles + 2 * ((budget - newcost) ÷ pair) ->
    PrefixBest sorted budget pair (singles + 1)
      (singles + 2 * ((budget - newcost) ÷ pair)).
Proof.
  intros sorted budget pair singles answer newcost Hpair Hsingles Hlength Hcost Hafford Hold Himprove.
  assert (singles + 2 * ((budget - sum (sublist 0 singles sorted)) / pair) =
          singles + 2 * ((budget - newcost) ÷ pair)) as Hcandidate.
  { rewrite <- Hcost. rewrite Z.quot_div_nonneg by lia. reflexivity. }
  unfold PrefixBest, max_value_of_subset, max_object_of_subset in *.
  destruct Hold as [old [[Holdin Holdmax] Holdvalue]].
  exists singles.
  split.
  { split.
    { split.
      { lia. }
      { split.
        { exact Hlength. }
        { rewrite <- Hcost. exact Hafford. } } }
    { intros candidate HcandidateIn.
      destruct HcandidateIn as [[Hcandidate0 Hcandidate1] [HcandidateLength HcandidateAfford]].
      assert (candidate < singles \/ candidate = singles) by lia.
      destruct H as [Hlt | Heq].
      { assert (0 <= candidate < singles /\ candidate <= Zlength sorted /\
                sum (sublist 0 candidate sorted) <= budget) as HoldinCandidate.
        { split.
          { lia. }
          { split; assumption. } }
        pose proof (Holdmax candidate HoldinCandidate) as Hleold.
        lia. }
      { subst candidate.
        lia. } } }
  { exact Hcandidate. }
Qed.
Lemma PrefixBest_extend_noimprove__prefix_optimization :
  forall (sorted : list Z) (budget pair singles answer newcost : Z),
    0 < pair ->
    PrefixBest sorted budget pair singles answer ->
    newcost = sum (sublist 0 singles sorted) ->
    newcost <= budget ->
    singles + 2 * ((budget - newcost) ÷ pair) <= answer ->
    PrefixBest sorted budget pair (singles + 1) answer.
Proof.
  intros sorted budget pair singles answer newcost Hpair Hold Hcost Hafford Hnoimprove.
  assert (singles + 2 * ((budget - sum (sublist 0 singles sorted)) / pair) =
          singles + 2 * ((budget - newcost) ÷ pair)) as Hcandidate.
  { rewrite <- Hcost. rewrite Z.quot_div_nonneg by lia. reflexivity. }
  unfold PrefixBest, max_value_of_subset, max_object_of_subset in *.
  destruct Hold as [old [[Holdin Holdmax] Holdvalue]].
  exists old.
  split.
  { split.
    { destruct Holdin as [[Hold0 Hold1] [HoldLength HoldAfford]].
      split.
      { lia. }
      { split; assumption. } }
    { intros candidate HcandidateIn.
      destruct HcandidateIn as [[Hcandidate0 Hcandidate1] [HcandidateLength HcandidateAfford]].
      assert (candidate < singles \/ candidate = singles) by lia.
      destruct H as [Hlt | Heq].
      { assert (0 <= candidate < singles /\ candidate <= Zlength sorted /\
                sum (sublist 0 candidate sorted) <= budget) as HoldinCandidate.
        { split.
          { lia. }
          { split; assumption. } }
        exact (Holdmax candidate HoldinCandidate). }
      { subst candidate.
        rewrite Hcandidate, Holdvalue.
        exact Hnoimprove. } } }
  { exact Holdvalue. }
Qed.
