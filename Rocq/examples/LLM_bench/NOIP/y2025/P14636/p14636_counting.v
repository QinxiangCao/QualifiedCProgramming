From Stdlib Require Import ZArith List Bool Lia Sorting.Permutation ClassicalDescription.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14636 Require Import p14636_lib.
Import ListNotations.
Local Open Scope Z_scope.

Definition sale_bad_pair_sum (a : list Z) (m : Z) : Z :=
  sum (map (fun i => sum (map (fun j => sale_bad_term a m i j)
    (Zrange (i + 1) (Zlength a)))) (Zrange 0 (Zlength a))).

Definition sale_good_price (a : list Z) (m : Z) (w : list Z) : bool :=
  if excluded_middle_informative (sale_good a w m) then true else false.

Definition sale_failed_price_count (a : list Z) (m : Z) : Z :=
  Zlength (filter (fun w => negb (sale_good_price a m w))
    (sale_prices (Zlength a))).

Lemma sale_filter_complement_length : forall (A : Type) (f : A -> bool) l,
  Zlength (filter f l) + Zlength (filter (fun x => negb (f x)) l) = Zlength l.
Proof.
  intros A f l. induction l as [|x t IH].
  - cbn [filter]. rewrite Zlength_nil. lia.
  - cbn [filter]. destruct (f x); cbn [negb];
      rewrite !Zlength_cons; lia.
Qed.

Lemma sale_complete_bad_prefix : forall a n m,
  Zlength a = n ->
  sale_bad_prefix a m n (n + 1) = sale_bad_pair_sum a m mod 998244353.
Proof.
  intros a n m <-.
  unfold sale_bad_prefix, sale_bad_pair_sum.
  rewrite sale_Zrange_empty. cbn [map sum].
  rewrite Z.add_0_r. reflexivity.
Qed.

Lemma sale_finished_value_from_bad_count : forall original values f n m bad,
  Permutation original values ->
  Zlength values = n ->
  0 <= n ->
  sale_powers f (n + 1) ->
  0 <= bad < 998244353 ->
  bad = sale_bad_prefix values m n (n + 1) ->
  sale_failed_price_count original m = sale_bad_pair_sum values m ->
  optimal_pricing_count original m (Z.rem (Znth n f 0 + 998244353 - bad) 998244353).
Proof.
  intros original values f n m bad Hperm Hlen Hn Hp Hrange Hbad Hcount.
  assert (HlenOriginal : Zlength original = n).
  { rewrite <- Hlen, !Zlength_correct.
    exact (f_equal Z.of_nat (Permutation_length Hperm)). }
  assert (Hmod : 0 < 998244353) by reflexivity.
  assert (Hindex : 0 <= n < n + 1) by lia.
  assert (Hresult : 0 <= Znth n f 0 + 998244353 - bad).
  { pose proof (sale_powers_range f (n + 1) n Hp Hindex). lia. }
  unfold optimal_pricing_count.
  change (Z.rem (Znth n f 0 + 998244353 - bad) 998244353 =
    Zlength (filter (sale_good_price original m) (sale_prices (Zlength original)))
      mod 998244353).
  pose proof (sale_filter_complement_length _ (sale_good_price original m)
    (sale_prices (Zlength original))) as Hsplit.
  fold (sale_failed_price_count original m) in Hsplit.
  rewrite Hcount, HlenOriginal, sale_prices_length__count_semantics in Hsplit by lia.
  rewrite (Z.rem_mod_nonneg _ _ Hresult Hmod).
  rewrite (Hp n Hindex), Hbad, (sale_complete_bad_prefix values n m Hlen).
  replace (Zlength (filter (sale_good_price original m) (sale_prices (Zlength original))))
    with (2 ^ n - sale_bad_pair_sum values m) by (rewrite HlenOriginal; lia).
  replace (2 ^ n mod 998244353 + 998244353 - sale_bad_pair_sum values m mod 998244353)
    with ((2 ^ n mod 998244353 - sale_bad_pair_sum values m mod 998244353) +
      1 * 998244353) by ring.
  rewrite Z.mod_add by lia.
  rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r.
  reflexivity.
Qed.

Lemma sale_keep_all_front_ones_bound :
  forall pivot tail removedTwos addedOnes addedTwos removedValue addedValue : Z,
  0 <= tail ->
  2 * tail <= pivot ->
  0 <= addedOnes ->
  0 <= addedTwos ->
  addedOnes + 2 * addedTwos <= 2 * removedTwos + 1 ->
  removedTwos * pivot <= removedValue ->
  addedValue <= addedOnes * tail + addedTwos * pivot ->
  addedValue - removedValue <= tail.
Proof.
  intros pivot tail removedTwos addedOnes addedTwos removedValue addedValue
    Htail Hhalf Hones Htwos Hbudget Hremoved Hadded.
  destruct (Z.eq_dec addedOnes 0) as [-> | Hpos].
  - assert (Hle : addedTwos <= removedTwos) by lia.
    assert (Hmono : addedTwos * pivot <= removedTwos * pivot).
    { apply Z.mul_le_mono_nonneg_r; lia. }
    lia.
  - assert (Hpair : (addedOnes - 1) * (2 * tail) <= (addedOnes - 1) * pivot).
    { apply Z.mul_le_mono_nonneg_l; lia. }
    assert (Hcap : (addedOnes - 1 + 2 * addedTwos) * pivot <=
                   (2 * removedTwos) * pivot).
    { apply Z.mul_le_mono_nonneg_r; lia. }
    nia.
Qed.

Lemma sale_remove_front_one_bound :
  forall pivot lastOne removedCost addedCost removedValue addedValue : Z,
  0 <= pivot ->
  addedCost <= removedCost + 1 ->
  pivot * removedCost + (2 * lastOne - pivot) <= 2 * removedValue ->
  2 * addedValue <= pivot * addedCost ->
  addedValue - removedValue <= pivot - lastOne.
Proof.
  intros pivot lastOne removedCost addedCost removedValue addedValue
    Hpivot Hbudget Hloss Hgain.
  assert (Hmono : pivot * addedCost <= pivot * (removedCost + 1)).
  { apply Z.mul_le_mono_nonneg_l; lia. }
  nia.
Qed.
Fixpoint sale_price_vectors (n : nat) : list (list Z) :=
  match n with
  | O => [[]]
  | S k => map (cons 1) (sale_price_vectors k) ++ map (cons 2) (sale_price_vectors k)
  end.

Lemma sale_price_fold_vectors : forall k lo,
  fold_right (fun (_ : Z) acc => map (cons 1) acc ++ map (cons 2) acc) [[]]
    (Zrange_aux lo k) = sale_price_vectors k.
Proof.
  induction k as [|k IH]; intros lo.
  - reflexivity.
  - cbn [Zrange_aux fold_right sale_price_vectors].
    rewrite IH. reflexivity.
Qed.

Lemma sale_prices_of_nat : forall k, sale_prices (Z.of_nat k) = sale_price_vectors k.
Proof.
  intros k. unfold sale_prices, Zrange.
  rewrite Z.sub_0_r, Nat2Z.id. apply sale_price_fold_vectors.
Qed.

Lemma sale_price_vector_length : forall k w,
  In w (sale_price_vectors k) -> length w = k.
Proof.
  intros k w Hin.
  rewrite <- sale_prices_of_nat in Hin.
  pose proof (sale_prices_mem_length__count_semantics _ _
    (Nat2Z.is_nonneg k) Hin) as H.
  rewrite Zlength_correct in H.
  apply Nat2Z.inj. exact H.
Qed.

Lemma sale_choose_outside_nat : forall n r,
  (n < r)%nat -> sale_choose (Z.of_nat n) (Z.of_nat r) = 0.
Proof.
  intros n r H.
  unfold sale_choose.
  assert (Hbad : (Z.of_nat r <=? Z.of_nat n) = false).
  { apply Z.leb_gt. apply Nat2Z.inj_lt. exact H. }
  rewrite Hbad, andb_false_r. reflexivity.
Qed.

Lemma sale_choose_zero_nat : forall n, sale_choose (Z.of_nat n) 0 = 1.
Proof.
  intros n.
  pose proof (sale_choose_mul_den_zero (Z.of_nat n) (Nat2Z.is_nonneg n)) as H.
  rewrite sale_factorial_zero, Z.sub_0_r, Z.mul_1_l in H.
  pose proof (sale_factorial_pos (Z.of_nat n)). nia.
Qed.

Lemma sale_choose_same_nat : forall n, sale_choose (Z.of_nat n) (Z.of_nat n) = 1.
Proof.
  intros n.
  pose proof (sale_choose_mul_den_diag (Z.of_nat n) (Nat2Z.is_nonneg n)) as H.
  rewrite Z.sub_diag, sale_factorial_zero, Z.mul_1_r in H.
  pose proof (sale_factorial_pos (Z.of_nat n)). nia.
Qed.

Lemma sale_choose_pascal_nat : forall n r,
  (r < n)%nat ->
  sale_choose (Z.of_nat (S n)) (Z.of_nat (S r)) =
  sale_choose (Z.of_nat n) (Z.of_nat r) +
  sale_choose (Z.of_nat n) (Z.of_nat (S r)).
Proof.
  intros n r Hlt.
  pose proof (sale_choose_mul_den_nat n r ltac:(lia)) as Hleft.
  pose proof (sale_choose_mul_den_nat n (S r) ltac:(lia)) as Hright.
  pose proof (sale_choose_mul_den_nat (S n) (S r) ltac:(lia)) as Htop.
  rewrite (sale_Z_of_nat_succ r) in Hright.
  rewrite (sale_Z_of_nat_succ n), (sale_Z_of_nat_succ r) in Htop |- *.
  set (N := Z.of_nat n) in *.
  set (R := Z.of_nat r) in *.
  assert (Hnr : 0 <= N - (R + 1)).
  { unfold N, R. apply Nat2Z.inj_lt in Hlt. lia. }
  assert (Hn0 : 0 <= N) by (unfold N; lia).
  assert (Hr0 : 0 <= R) by (unfold R; lia).
  assert (HtopDen : (N + 1) - (R + 1) = N - R) by ring.
  rewrite HtopDen in Htop.
  assert (Hfr : factorial (R + 1) = factorial R * (R + 1)).
  { apply factorial_inc. lia. }
  assert (Hfn : factorial (N + 1) = factorial N * (N + 1)).
  { apply factorial_inc. lia. }
  assert (Hfnr : factorial (N - R) = factorial (N - (R + 1)) * (N - R)).
  { pose proof (factorial_inc (N - (R + 1)) ltac:(lia)) as H.
    replace (N - (R + 1) + 1) with (N - R) in H by ring.
    exact H. }
  set (den := factorial (R + 1) * factorial (N - R)) in *.
  assert (Hden : den <> 0).
  { unfold den. pose proof (sale_factorial_pos (R + 1)).
    pose proof (sale_factorial_pos (N - R)). nia. }
  apply (proj1 (Z.mul_cancel_r _ _ den Hden)).
  rewrite Htop, Hfn, Z.mul_add_distr_r.
  assert (Hfirst : sale_choose N R * den = factorial N * (R + 1)).
  { unfold den. rewrite Hfr.
    replace (sale_choose N R * (factorial R * (R + 1) * factorial (N - R)))
      with ((sale_choose N R * (factorial R * factorial (N - R))) * (R + 1)) by ring.
    rewrite Hleft. reflexivity. }
  assert (Hsecond : sale_choose N (R + 1) * den = factorial N * (N - R)).
  { unfold den. rewrite Hfnr.
    replace (sale_choose N (R + 1) *
                (factorial (R + 1) * (factorial (N - (R + 1)) * (N - R))))
      with ((sale_choose N (R + 1) *
                (factorial (R + 1) * factorial (N - (R + 1)))) * (N - R)) by ring.
    rewrite Hright. reflexivity. }
  rewrite Hfirst, Hsecond. ring.
Qed.

Definition sale_price_vectors_with_twos (n r : nat) : list (list Z) :=
  filter (fun w => Nat.eqb (count_occ Z.eq_dec w 2) r) (sale_price_vectors n).

Lemma sale_filter_map : forall (A B : Type) (f : B -> bool) (g : A -> B) l,
  filter f (map g l) = map g (filter (fun x => f (g x)) l).
Proof.
  intros A B f g l. induction l as [|x t IH].
  - reflexivity.
  - cbn [map filter]. destruct (f (g x)); cbn [map]; rewrite IH; reflexivity.
Qed.

Lemma sale_price_vectors_with_twos_zero : forall n,
  Zlength (sale_price_vectors_with_twos n O) = 1.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - unfold sale_price_vectors_with_twos in *.
    cbn [sale_price_vectors].
    rewrite filter_app, !sale_filter_map, Zlength_app.
    change (Zlength (map (cons 1) (filter (fun w => Nat.eqb (count_occ Z.eq_dec w 2) O)
              (sale_price_vectors n))) +
            Zlength (map (cons 2) (filter (fun _ => false) (sale_price_vectors n))) = 1).
    rewrite !Zlength_map, IH.
    assert (Hnil : filter (fun _ : list Z => false) (sale_price_vectors n) = []).
    { generalize (sale_price_vectors n). induction l; cbn [filter]; congruence. }
    rewrite Hnil, Zlength_nil. reflexivity.
Qed.

Lemma sale_price_vectors_with_twos_step : forall n r,
  Zlength (sale_price_vectors_with_twos (S n) (S r)) =
  Zlength (sale_price_vectors_with_twos n (S r)) +
  Zlength (sale_price_vectors_with_twos n r).
Proof.
  intros n r. unfold sale_price_vectors_with_twos.
  cbn [sale_price_vectors].
  rewrite filter_app, !sale_filter_map, Zlength_app, !Zlength_map.
  reflexivity.
Qed.

Lemma sale_count_twos_outside : forall n r,
  (n < r)%nat -> sale_price_vectors_with_twos n r = [].
Proof.
  intros n r Hrange. unfold sale_price_vectors_with_twos.
  destruct (filter _ _) as [|w rest] eqn:Hfiltered; [reflexivity|].
  assert (Hin : In w (filter (fun w => Nat.eqb (count_occ Z.eq_dec w 2) r)
                                  (sale_price_vectors n))).
  { rewrite Hfiltered. left. reflexivity. }
  apply filter_In in Hin as [Hvec Hcount].
  apply Nat.eqb_eq in Hcount.
  pose proof (sale_price_vector_length n w Hvec) as Hlen.
  pose proof (count_occ_bound Z.eq_dec 2 w) as Hocc.
  lia.
Qed.

Lemma sale_count_vectors_with_twos : forall n r,
  Zlength (sale_price_vectors_with_twos n r) =
  sale_choose (Z.of_nat n) (Z.of_nat r).
Proof.
  induction n as [|n IH]; intros [|r].
  - rewrite sale_price_vectors_with_twos_zero, sale_choose_zero_nat. reflexivity.
  - rewrite sale_count_twos_outside, sale_choose_outside_nat by lia. reflexivity.
  - rewrite sale_price_vectors_with_twos_zero, sale_choose_zero_nat. reflexivity.
  - rewrite sale_price_vectors_with_twos_step, !IH.
    destruct (lt_eq_lt_dec r n) as [[Hlt | Heq] | Hgt].
    + rewrite sale_choose_pascal_nat by assumption. ring.
    + subst r.
      replace (sale_choose (Z.of_nat n) (Z.of_nat (S n))) with 0
        by (symmetry; apply sale_choose_outside_nat; lia).
      rewrite !sale_choose_same_nat. reflexivity.
    + rewrite !sale_choose_outside_nat by lia. reflexivity.
Qed.
Definition sale_pair_price_vector (prefixLength forcedLength : nat)
    (choices freePrices : list Z) : list Z :=
  firstn prefixLength choices ++ 2 ::
  (map (fun price => 3 - price) (skipn prefixLength choices) ++
    1 :: (repeat 2 forcedLength ++ freePrices)).

Definition sale_pair_price_vectors (n i j boundary r : nat) : list (list Z) :=
  flat_map (fun choices =>
    map (sale_pair_price_vector i (boundary - S j) choices)
        (sale_price_vectors (n - boundary)))
  (sale_price_vectors_with_twos (j - 1) r).

Lemma sale_flat_map_constant_length : forall (A B : Type) (f : A -> list B) l n,
  (forall x, In x l -> length (f x) = n) ->
  length (flat_map f l) = (length l * n)%nat.
Proof.
  intros A B f l. induction l as [|x t IH]; intros n Hlength.
  - reflexivity.
  - cbn [flat_map length].
    rewrite length_app, (Hlength x) by (left; reflexivity).
    rewrite (IH n).
    + reflexivity.
    + intros y Hy. apply Hlength. right. exact Hy.
Qed.

Lemma sale_pair_price_vectors_count : forall n i j boundary r,
  Zlength (sale_pair_price_vectors n i j boundary r) =
  sale_choose (Z.of_nat (j - 1)) (Z.of_nat r) * 2 ^ Z.of_nat (n - boundary).
Proof.
  intros n i j boundary r.
  unfold sale_pair_price_vectors. rewrite Zlength_correct.
  rewrite (sale_flat_map_constant_length _ _ _ _ (length (sale_price_vectors (n - boundary)))).
  - rewrite Nat2Z.inj_mul, <- !Zlength_correct.
    rewrite sale_count_vectors_with_twos, <- sale_prices_of_nat.
    rewrite sale_prices_length__count_semantics by apply Nat2Z.is_nonneg.
    reflexivity.
  - intros x Hx. apply length_map.
Qed.

Lemma sale_split_same_length : forall (A : Type) (u v x y : list A),
  length u = length v -> u ++ x = v ++ y -> u = v /\ x = y.
Proof.
  intros A u. induction u as [|a u IH]; intros [|b v] x y Hlength Hjoin;
    cbn [length app] in *; try discriminate.
  - split; [reflexivity | exact Hjoin].
  - injection Hjoin as Hab Htail.
    destruct (IH v x y ltac:(lia) Htail) as [Hu Hx].
    subst. split; reflexivity.
Qed.

Lemma sale_flip_prices_injective : forall u v : list Z,
  map (fun price => 3 - price) u = map (fun price => 3 - price) v ->
  u = v.
Proof.
  induction u as [|x u IH]; intros [|y v] H; cbn [map] in H; try discriminate.
  - reflexivity.
  - injection H as Hx Ht.
    change (3 - x = 3 - y) in Hx.
    change (map (fun z => 3 - z) u = map (fun z => 3 - z) v) in Ht.
    assert (Heq : x = y) by lia.
    specialize (IH v Ht). subst. reflexivity.
Qed.

Lemma sale_pair_price_vector_injective : forall i k choices other freePrices otherFree,
  length choices = length other ->
  sale_pair_price_vector i k choices freePrices = sale_pair_price_vector i k other otherFree ->
  choices = other /\ freePrices = otherFree.
Proof.
  intros i k choices other freePrices otherFree Hlen H.
  unfold sale_pair_price_vector in H.
  apply sale_split_same_length in H.
  2: { rewrite !firstn_length, Hlen. reflexivity. }
  destruct H as [Hfirst Htails].
  injection Htails as Htails.
  apply sale_split_same_length in Htails.
  2: { rewrite !length_map, !skipn_length, Hlen. reflexivity. }
  destruct Htails as [Hmid Hlast].
  apply sale_flip_prices_injective in Hmid.
  injection Hlast as Hlast.
  apply app_inv_head in Hlast.
  split; [|exact Hlast].
  rewrite <- (firstn_skipn i choices), <- (firstn_skipn i other), Hfirst, Hmid.
  reflexivity.
Qed.

Lemma sale_nodup_map_on : forall (A B : Type) (f : A -> B) l,
  NoDup l ->
  (forall x y, In x l -> In y l -> f x = f y -> x = y) ->
  NoDup (map f l).
Proof.
  intros A B f l Hnd. induction Hnd as [|x t Hx Ht IH]; intro Hinj.
  - constructor.
  - cbn [map]. constructor.
    + intro Hin. apply in_map_iff in Hin as [y [Hxy Hy]].
      assert (y = x).
      { apply Hinj; [right; exact Hy | left; reflexivity | exact Hxy]. }
      subst y. contradiction.
    + apply IH. intros y z Hy Hz.
      apply Hinj; right; assumption.
Qed.

Lemma sale_price_vectors_nodup : forall n, NoDup (sale_price_vectors n).
Proof.
  induction n as [|n IH].
  - cbn [sale_price_vectors]. repeat constructor. intro H. exact H.
  - cbn [sale_price_vectors]. apply NoDup_app.
    + apply sale_nodup_map_on; [exact IH|]. intros x y _ _ H. now injection H.
    + apply sale_nodup_map_on; [exact IH|]. intros x y _ _ H. now injection H.
    + intros w H1 H2. apply in_map_iff in H1 as [u [Hu _]].
      apply in_map_iff in H2 as [v [Hv _]].
      rewrite <- Hu in Hv. discriminate.
Qed.

Lemma sale_pair_price_vectors_nodup : forall n i j boundary r,
  NoDup (sale_pair_price_vectors n i j boundary r).
Proof.
  intros n i j boundary r.
  unfold sale_pair_price_vectors.
  set (fronts := sale_price_vectors_with_twos (j - 1) r).
  set (tails := sale_price_vectors (n - boundary)).
  assert (Hlen : forall w, In w fronts -> length w = (j - 1)%nat).
  { intros w Hw. unfold fronts, sale_price_vectors_with_twos in Hw.
    apply filter_In in Hw as [Hw _]. exact (sale_price_vector_length _ _ Hw). }
  assert (Hfronts : NoDup fronts).
  { unfold fronts, sale_price_vectors_with_twos.
    apply NoDup_filter. apply sale_price_vectors_nodup. }
  assert (Htails : NoDup tails) by (unfold tails; apply sale_price_vectors_nodup).
  induction Hfronts as [|x xs Hx Hxs IH].
  - constructor.
  - cbn [flat_map]. apply NoDup_app.
    + apply sale_nodup_map_on; [exact Htails|].
      intros first second _ _ Heq.
      exact (proj2 (sale_pair_price_vector_injective _ _ x x first second eq_refl Heq)).
    + apply IH. intros w Hw. apply Hlen. right. exact Hw.
    + intros w Hleft Hright.
      apply in_map_iff in Hleft as [first [Hfirst _]].
      apply in_flat_map in Hright as [y [Hy Hright]].
      apply in_map_iff in Hright as [second [Hsecond _]].
      assert (Hxylen : length x = length y).
      { rewrite (Hlen x), (Hlen y); auto with datatypes. }
      assert (Heq : sale_pair_price_vector i (boundary - S j) x first =
                    sale_pair_price_vector i (boundary - S j) y second) by congruence.
      pose proof (proj1 (sale_pair_price_vector_injective _ _ _ _ _ _ Hxylen Heq)).
      subst y. contradiction.
Qed.
