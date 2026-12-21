From Stdlib Require Import ZArith.ZArith Lists.List.
From AUXLib Require Import ListLib.
Import ListNotations.
Open Scope Z_scope.

Definition SequenceModulus : Z := 998244353.

Definition ZInterval (lower upper : Z) : list Z :=
  map (fun offset => lower + Z.of_nat offset)
      (seq 0 (Z.to_nat (upper - lower))).

Fixpoint ExponentSequences (length : nat) (available : list Z) : list (list Z) :=
  match length with
  | O => [[]]
  | S preceding =>
      flat_map (fun exponent => map (cons exponent) (ExponentSequences preceding available))
               available
  end.

Definition BinaryWeight (value : Z) : Z :=
  fold_right Z.add 0
    (map (fun bit => if Z.testbit value bit then 1 else 0)
         (ZInterval 0 (Z.log2 value + 1))).

Definition ExponentSumFrom (offset : Z) (indices : list Z) : Z :=
  fold_right Z.add 0 (map (fun exponent => 2 ^ (exponent - offset)) indices).

Definition SequenceWeight (weights indices : list Z) : Z :=
  fold_right Z.mul 1 (map (fun exponent => Znth exponent weights 0) indices).

Definition ValidSequenceWeight (count last_exponent limit : Z)
    (weights : list Z) : Z :=
  (fold_right Z.add 0
    (map (SequenceWeight weights)
      (filter (fun indices => Z.leb (BinaryWeight (ExponentSumFrom 0 indices)) limit)
        (ExponentSequences (Z.to_nat count) (ZInterval 0 (last_exponent + 1))))))
    mod SequenceModulus.

Fixpoint Binomial (total picked : nat) : Z :=
  match total, picked with
  | _, O => 1
  | O, S _ => 0
  | S smaller_total, S smaller_picked =>
      Binomial smaller_total smaller_picked + Binomial smaller_total picked
  end.

Definition TwoIndex (table : list (list Z)) (row column : Z) : Z :=
  Znth column (Znth row table []) 0.

Definition ThreeIndex (table : list (list (list Z))) (depth row column : Z) : Z :=
  TwoIndex (Znth depth table []) row column.

Definition BinomialTablePrefix (table : list (list Z)) (row column : Z) : Prop :=
  forall r c, 0 <= r < 31 -> 0 <= c <= r ->
    (r < row \/ (r = row /\ c < column)) ->
    TwoIndex table r c = Binomial (Z.to_nat r) (Z.to_nat c) mod SequenceModulus.

Definition WeightPowerTablePrefix (table : list (list Z)) (weights : list Z)
    (count row column : Z) : Prop :=
  forall r c, 0 <= r < 101 -> 0 <= c <= count ->
    (r < row \/ (r = row /\ c < column)) ->
    TwoIndex table r c = (Znth r weights 0 ^ c) mod SequenceModulus.

Definition SequenceEvaluation (count last_exponent point : Z)
    (weights : list Z) (exponent used carry : Z) : Z :=
  (fold_right Z.add 0
    (map (fun indices =>
      SequenceWeight weights indices *
      point ^ BinaryWeight (carry + ExponentSumFrom exponent indices))
      (ExponentSequences (Z.to_nat (count - used))
        (ZInterval exponent (last_exponent + 1))))) mod SequenceModulus.

Definition EvaluationTableProgress (table : list (list (list Z)))
    (count last_exponent point : Z) (weights : list Z)
    (exponent used carry : Z) : Prop :=
  forall e u c,
    0 <= e <= last_exponent + 1 -> 0 <= u <= count -> 0 <= c <= u / 2 ->
    (exponent < e \/ (e = exponent /\ (u < used \/ (u = used /\ c < carry)))) ->
    ThreeIndex table e u c = SequenceEvaluation count last_exponent point weights e u c.

Definition ChoiceSumPrefix (count last_exponent point : Z) (weights : list Z)
    (exponent used carry picked : Z) : Z :=
  (fold_right Z.add 0
    (map (fun take =>
      Binomial (Z.to_nat (count - used)) (Z.to_nat take) *
      (Znth exponent weights 0 ^ take) *
      (if Z.even (carry + take) then 1 else point) *
      SequenceEvaluation count last_exponent point weights
                         (exponent + 1) (used + take) ((carry + take) / 2))
      (ZInterval 0 picked))) mod SequenceModulus.

Definition CarryBitsEvaluation (carry point : Z) : Z :=
  (point ^ BinaryWeight carry) mod SequenceModulus.

Definition CarryEvaluationProgress (original remaining point value : Z) : Prop :=
  (value * point ^ BinaryWeight remaining) mod SequenceModulus =
    CarryBitsEvaluation original point.

Definition DegreeFilterPrefix (degree inverse_point : Z) : Z :=
  (fold_right Z.add 0 (map (fun power => inverse_point ^ power)
                         (ZInterval 0 degree))) mod SequenceModulus.

Definition ForwardRootPower (index : Z) : Z :=
  452798380 ^ index mod SequenceModulus.

Definition InverseRootPower (index : Z) : Z :=
  87557064 ^ index mod SequenceModulus.

Definition RootFilterPrefix (count last_exponent limit : Z) (weights : list Z)
    (index : Z) : Z :=
  (fold_right Z.add 0
    (map (fun root_index =>
      SequenceEvaluation count last_exponent (ForwardRootPower root_index)
                         weights 0 0 0 *
      DegreeFilterPrefix (limit + 1) (InverseRootPower root_index))
      (ZInterval 0 index))) mod SequenceModulus.

Definition ModPower (base exponent : Z) : Z :=
  base ^ exponent mod SequenceModulus.

Definition EvaluationWeights (powers : list (list Z)) (last_exponent : Z) : list Z :=
  map (fun exponent => TwoIndex powers exponent 1) (ZInterval 0 (last_exponent + 1)).

Definition WeightPowerTableConsistent (powers : list (list Z))
    (last_exponent count : Z) : Prop :=
  WeightPowerTablePrefix powers (EvaluationWeights powers last_exponent)
                         count (last_exponent + 1) 0.


From Stdlib Require Import ZArith.Zpower.
From Stdlib Require Import micromega.Lia.
From Stdlib Require Import Lia.
Lemma seq_S_app__root_orthogonality : forall (origin len : nat),
  seq origin (S len) = seq origin len ++ [origin + len]%nat.
Proof.
  intros origin len. revert origin.
  induction len as [|len IH]; intros origin.
  - simpl. replace (origin + 0)%nat with origin by lia. reflexivity.
  - change (origin :: seq (S origin) (S len) =
            (origin :: seq (S origin) len) ++ [origin + S len]%nat).
    rewrite (IH (S origin)). simpl.
    replace (origin + S len)%nat with (S origin + len)%nat by lia.
    reflexivity.
Qed.
Lemma ZInterval_S_app__root_orthogonality : forall lower upper : Z,
  lower <= upper ->
  ZInterval lower (upper + 1) = ZInterval lower upper ++ [upper].
Proof.
  intros lower upper Hle.
  unfold ZInterval.
  assert (Hsub : 0 <= upper - lower) by lia.
  assert (Hto : Z.to_nat (upper + 1 - lower) = S (Z.to_nat (upper - lower))).
  { replace (upper + 1 - lower) with (Z.succ (upper - lower)) by lia.
    rewrite Z2Nat.inj_succ by lia. reflexivity. }
  rewrite Hto.
  rewrite seq_S_app__root_orthogonality.
  rewrite map_app. simpl. f_equal.
  f_equal. lia.
Qed.
Lemma In_ZInterval__root_orthogonality : forall lower upper x : Z,
  In x (ZInterval lower upper) -> lower <= x /\ x < upper.
Proof.
  intros lower upper x Hx.
  unfold ZInterval in Hx.
  apply in_map_iff in Hx.
  destruct Hx as [offset [Hx Hoff]].
  apply in_seq in Hoff.
  subst x.
  pose proof (Z2Nat.id (upper - lower)) as Hz.
  destruct (Z_le_dec lower upper) as [Hle | Hgt].
  - assert (Hdiff : 0 <= upper - lower) by lia.
    specialize (Hz Hdiff). lia.
  - assert (Hdiff : upper - lower <= 0) by lia.
    assert (Hnat : (Z.to_nat (upper - lower) = 0)%nat) by
      (destruct (upper - lower); simpl; auto; lia).
    rewrite Hnat in Hoff. simpl in Hoff. lia.
Qed.
Lemma sum_map_mul_left__root_orthogonality {A : Type} :
  forall (l : list A) (c : Z) (f : A -> Z),
    ListLib.sum (map (fun x => c * f x) l) =
    c * ListLib.sum (map f l).
Proof.
  induction l as [|a l IH]; intros c f; simpl.
  - unfold ListLib.sum; simpl; ring.
  - rewrite IH; ring.
Qed.
Lemma sum_map_mul_right__root_orthogonality {A : Type} :
  forall (l : list A) (c : Z) (f : A -> Z),
    ListLib.sum (map (fun x => f x * c) l) =
    ListLib.sum (map f l) * c.
Proof.
  induction l as [|a l IH]; intros c f; simpl.
  - unfold ListLib.sum; simpl; ring.
  - rewrite IH; ring.
Qed.
Lemma sum_map_add__root_orthogonality {A : Type} :
  forall (l : list A) (f g : A -> Z),
    ListLib.sum (map (fun x => f x + g x) l) =
    ListLib.sum (map f l) + ListLib.sum (map g l).
Proof.
  induction l as [|a l IH]; intros f g; simpl.
  - unfold ListLib.sum; simpl; ring.
  - rewrite IH; ring.
Qed.
Lemma sum_map_zero__root_orthogonality {A : Type} :
  forall (l : list A), ListLib.sum (map (fun _ => 0) l) = 0.
Proof.
  induction l as [|a l IH]; simpl.
  - unfold ListLib.sum; reflexivity.
  - rewrite IH; lia.
Qed.
Lemma sum_map_ext_mod__root_orthogonality {A : Type} :
  forall (l : list A) (f g : A -> Z),
    (forall x, In x l -> f x mod SequenceModulus = g x mod SequenceModulus) ->
    ListLib.sum (map f l) mod SequenceModulus =
    ListLib.sum (map g l) mod SequenceModulus.
Proof.
  induction l as [|a l IH]; intros f g H; simpl.
  - unfold ListLib.sum; reflexivity.
  - change ((f a + ListLib.sum (map f l)) mod SequenceModulus =
            (g a + ListLib.sum (map g l)) mod SequenceModulus).
    replace ((f a + ListLib.sum (map f l)) mod SequenceModulus) with
      ((f a mod SequenceModulus + ListLib.sum (map f l) mod SequenceModulus)
        mod SequenceModulus) by (symmetry; apply Zplus_mod).
    replace ((g a + ListLib.sum (map g l)) mod SequenceModulus) with
      ((g a mod SequenceModulus + ListLib.sum (map g l) mod SequenceModulus)
        mod SequenceModulus) by (symmetry; apply Zplus_mod).
    rewrite H by (simpl; auto).
    specialize (IH f g (fun x Hx => H x (or_intror Hx))).
    rewrite IH. reflexivity.
Qed.
Lemma sum_mul_ext_mod__root_orthogonality {A : Type} :
  forall (l : list A) (f g : A -> Z) (c : Z),
    (forall x, In x l -> f x mod SequenceModulus = g x mod SequenceModulus) ->
    (ListLib.sum (map f l) * c) mod SequenceModulus =
    (ListLib.sum (map g l) * c) mod SequenceModulus.
Proof.
  intros l f g c H.
  replace ((ListLib.sum (map f l) * c) mod SequenceModulus) with
    (((ListLib.sum (map f l) mod SequenceModulus) * (c mod SequenceModulus))
      mod SequenceModulus) by (symmetry; apply Zmult_mod).
  replace ((ListLib.sum (map g l) * c) mod SequenceModulus) with
    (((ListLib.sum (map g l) mod SequenceModulus) * (c mod SequenceModulus))
      mod SequenceModulus) by (symmetry; apply Zmult_mod).
  rewrite sum_map_ext_mod__root_orthogonality with (g := g) by auto.
  reflexivity.
Qed.
Lemma sum_map_swap__root_orthogonality {A B : Type} :
  forall (l1 : list A) (l2 : list B) (f : A -> B -> Z),
    ListLib.sum (map (fun x => ListLib.sum (map (fun y => f x y) l2)) l1) =
    ListLib.sum (map (fun y => ListLib.sum (map (fun x => f x y) l1)) l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 f; simpl.
  - rewrite sum_map_zero__root_orthogonality. unfold ListLib.sum; reflexivity.
  - change (ListLib.sum (map (fun y => f a y) l2) +
            ListLib.sum (map (fun x => ListLib.sum (map (fun y => f x y) l2)) l1) =
            ListLib.sum (map (fun y => f a y +
              ListLib.sum (map (fun x => f x y) l1)) l2)).
    rewrite sum_map_add__root_orthogonality with
      (f := fun y => f a y) (g := fun y => ListLib.sum (map (fun x => f x y) l1)).
    rewrite IH. ring.
Qed.
Lemma filter_indicator__root_orthogonality {A : Type} :
  forall (l : list A) (p : A -> bool) (f : A -> Z),
    ListLib.sum (map (fun x => f x * (if p x then 1 else 0)) l) =
    ListLib.sum (map f (filter p l)).
Proof.
  induction l as [|a l IH]; intros p f; simpl.
  - unfold ListLib.sum; reflexivity.
  - destruct (p a); simpl.
    + change (f a * 1 + ListLib.sum (map (fun x => f x * (if p x then 1 else 0)) l) =
              f a + ListLib.sum (map f (filter p l))).
      rewrite IH; ring.
    + change (f a * 0 + ListLib.sum (map (fun x => f x * (if p x then 1 else 0)) l) =
              ListLib.sum (map f (filter p l))).
      rewrite IH; ring.
Qed.
Lemma ExponentSequences_length__root_orthogonality :
  forall (n : nat) (available : list Z) (indices : list Z),
    In indices (ExponentSequences n available) -> length indices = n.
Proof.
  induction n as [|n IH]; intros available indices Hin; simpl in Hin.
  - destruct Hin as [H | H]; [subst; reflexivity | contradiction].
  - apply in_flat_map in Hin.
    destruct Hin as [exponent [Hex Hin]].
    apply in_map_iff in Hin.
    destruct Hin as [prefix [Hprefix HIn]].
    subst indices. simpl. rewrite IH with (available := available) (indices := prefix); auto.
Qed.
Lemma ExponentSequences_members__root_orthogonality :
  forall (n : nat) (available : list Z) (indices : list Z),
    In indices (ExponentSequences n available) ->
    forall exponent, In exponent indices -> In exponent available.
Proof.
  induction n as [|n IH]; intros available indices Hin exponent Hexp; simpl in Hin.
  - destruct Hin as [H | H]; [subst; contradiction | contradiction].
  - apply in_flat_map in Hin.
    destruct Hin as [head [Hhead Hin]].
    apply in_map_iff in Hin.
    destruct Hin as [prefix [Hprefix HIn]].
    subst indices. simpl in Hexp. destruct Hexp as [Heq | Htail].
    + subst. exact Hhead.
    + eapply IH; eauto.
Qed.
Lemma pow_mod_base__root_orthogonality : forall (a n : Z),
  0 <= n -> ((a mod SequenceModulus) ^ n) mod SequenceModulus = a ^ n mod SequenceModulus.
Proof.
  intros a n Hn.
  assert (Hn_eq : n = Z.of_nat (Z.to_nat n)) by (symmetry; apply Z2Nat.id; auto).
  revert a Hn.
  rewrite Hn_eq.
  generalize (Z.to_nat n) as m. clear Hn_eq n.
  induction m as [|m IH]; intros a Hn.
  - simpl. unfold SequenceModulus. vm_compute. reflexivity.
  - assert (Hs : Z.of_nat (S m) = Z.of_nat m + 1) by lia.
    rewrite Hs.
    replace ((a mod SequenceModulus) ^ (Z.of_nat m + 1)) with
      ((a mod SequenceModulus) ^ Z.of_nat m * (a mod SequenceModulus)) by
      (rewrite Z.pow_add_r by lia; rewrite Z.pow_1_r; ring).
    replace (a ^ (Z.of_nat m + 1)) with (a ^ Z.of_nat m * a) by
      (rewrite Z.pow_add_r by lia; rewrite Z.pow_1_r; ring).
    replace ((a ^ Z.of_nat m * a) mod SequenceModulus) with
      (((a ^ Z.of_nat m) mod SequenceModulus * (a mod SequenceModulus)) mod SequenceModulus) by
      (symmetry; apply Zmult_mod).
    replace (((a mod SequenceModulus) ^ Z.of_nat m * (a mod SequenceModulus))
              mod SequenceModulus) with
      ((((a mod SequenceModulus) ^ Z.of_nat m) mod SequenceModulus *
        ((a mod SequenceModulus) mod SequenceModulus)) mod SequenceModulus) by
      (symmetry; apply Zmult_mod).
    rewrite Zmod_mod.
    assert (Hm : 0 <= Z.of_nat m) by lia.
    specialize (IH a Hm).
    rewrite IH. reflexivity.
Qed.
Lemma root_pair_product__root_orthogonality : forall n : Z,
  0 <= n ->
  (452798380 ^ n * 87557064 ^ n) mod SequenceModulus = 1.
Proof.
  intros n Hn.
  assert (Hprod : (452798380 * 87557064) mod SequenceModulus = 1) by
    (unfold SequenceModulus; vm_compute; reflexivity).
  rewrite <- Z.pow_mul_l.
  rewrite <- (pow_mod_base__root_orthogonality (452798380 * 87557064) n Hn).
  rewrite Hprod.
  rewrite Z.pow_1_l by lia.
  unfold SequenceModulus. vm_compute. reflexivity.
Qed.
Lemma forward_root_geom_zero__root_orthogonality : forall k : Z,
  1 <= k < 32 ->
  (ListLib.sum (map (fun j => (ForwardRootPower k) ^ j) (ZInterval 0 32))
    * 967049217) mod SequenceModulus = 0.
Proof.
  intros k Hk.
  assert (Hcases :
    k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/
    k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/
    k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/
    k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/
    k = 30 \/ k = 31) by lia.
  repeat (destruct Hcases as [Heq | Hcases]; [subst k; vm_compute; reflexivity | ]).
  subst k; vm_compute; reflexivity.
Qed.
Lemma inverse_root_geom_zero__root_orthogonality : forall k : Z,
  1 <= k < 32 ->
  (ListLib.sum (map (fun j => (InverseRootPower k) ^ j) (ZInterval 0 32))
    * 967049217) mod SequenceModulus = 0.
Proof.
  intros k Hk.
  assert (Hcases :
    k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/
    k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/
    k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20 \/ k = 21 \/ k = 22 \/
    k = 23 \/ k = 24 \/ k = 25 \/ k = 26 \/ k = 27 \/ k = 28 \/ k = 29 \/
    k = 30 \/ k = 31) by lia.
  repeat (destruct Hcases as [Heq | Hcases]; [subst k; vm_compute; reflexivity | ]).
  subst k; vm_compute; reflexivity.
Qed.
Lemma sum_map_ext__root_orthogonality {A : Type} :
  forall (l : list A) (f g : A -> Z),
    (forall x, In x l -> f x = g x) ->
    ListLib.sum (map f l) = ListLib.sum (map g l).
Proof.
  induction l as [|a l IH]; intros f g H; simpl.
  - unfold ListLib.sum; reflexivity.
  - rewrite H by (simpl; auto).
    specialize (IH f g (fun x Hx => H x (or_intror Hx))).
    rewrite IH. reflexivity.
Qed.
Lemma forward_power_mod__root_orthogonality : forall j d : Z,
  0 <= j -> 0 <= d ->
  ((ForwardRootPower j) ^ d) mod SequenceModulus =
  452798380 ^ (j * d) mod SequenceModulus.
Proof.
  intros j d Hj Hd.
  unfold ForwardRootPower.
  rewrite pow_mod_base__root_orthogonality with (a := 452798380 ^ j) (n := d) by lia.
  rewrite <- Z.pow_mul_r with (a := 452798380) (b := j) (c := d) by lia.
  reflexivity.
Qed.
Lemma inverse_power_mod__root_orthogonality : forall j d : Z,
  0 <= j -> 0 <= d ->
  ((InverseRootPower j) ^ d) mod SequenceModulus =
  87557064 ^ (j * d) mod SequenceModulus.
Proof.
  intros j d Hj Hd.
  unfold InverseRootPower.
  rewrite pow_mod_base__root_orthogonality with (a := 87557064 ^ j) (n := d) by lia.
  rewrite <- Z.pow_mul_r with (a := 87557064) (b := j) (c := d) by lia.
  reflexivity.
Qed.
Lemma root_pair_actual_raw__root_orthogonality : forall j d p : Z,
  0 <= j -> 0 <= d -> 0 <= p ->
  ((ForwardRootPower j) ^ d * (InverseRootPower j) ^ p) mod SequenceModulus =
  (452798380 ^ (j * d) * 87557064 ^ (j * p)) mod SequenceModulus.
Proof.
  intros j d p Hj Hd Hp.
  replace (((ForwardRootPower j) ^ d * (InverseRootPower j) ^ p) mod SequenceModulus) with
    ((((ForwardRootPower j) ^ d mod SequenceModulus) *
      ((InverseRootPower j) ^ p mod SequenceModulus)) mod SequenceModulus) by
    (symmetry; apply Zmult_mod).
  rewrite forward_power_mod__root_orthogonality by lia.
  rewrite inverse_power_mod__root_orthogonality by lia.
  replace ((((452798380 ^ (j * d)) mod SequenceModulus) *
            ((87557064 ^ (j * p)) mod SequenceModulus)) mod SequenceModulus) with
    ((452798380 ^ (j * d) * 87557064 ^ (j * p)) mod SequenceModulus) by
    (apply Zmult_mod).
  reflexivity.
Qed.
Lemma raw_pair_forward_mod__root_orthogonality : forall j d p : Z,
  0 <= j -> 0 <= d -> 0 <= p -> p < d ->
  (452798380 ^ (j * d) * 87557064 ^ (j * p)) mod SequenceModulus =
  452798380 ^ (j * (d - p)) mod SequenceModulus.
Proof.
  intros j d p Hj Hd Hp Hlt.
  assert (Hjd : j * d = j * (d - p) + j * p) by lia.
  assert (Hn1 : 0 <= j * (d - p)) by nia.
  assert (Hn2 : 0 <= j * p) by nia.
  pose proof (Z.pow_add_r 452798380 (j * (d - p)) (j * p) Hn1 Hn2) as Hpow.
  assert (Hraw :
      452798380 ^ (j * d) * 87557064 ^ (j * p) =
      452798380 ^ (j * (d - p)) *
        (452798380 ^ (j * p) * 87557064 ^ (j * p))) by
    (rewrite Hjd, Hpow; ring).
  rewrite Hraw.
  replace ((452798380 ^ (j * (d - p)) *
             (452798380 ^ (j * p) * 87557064 ^ (j * p))) mod SequenceModulus) with
    (((452798380 ^ (j * (d - p)) mod SequenceModulus) *
      ((452798380 ^ (j * p) * 87557064 ^ (j * p)) mod SequenceModulus))
      mod SequenceModulus) by (symmetry; apply Zmult_mod).
  rewrite root_pair_product__root_orthogonality by lia.
  rewrite Z.mul_1_r.
  apply Zmod_mod.
Qed.
Lemma raw_pair_forward__root_orthogonality : forall j d p : Z,
  0 <= j -> 0 <= d -> 0 <= p -> p < d ->
  (452798380 ^ (j * d) * 87557064 ^ (j * p)) mod SequenceModulus =
  ((ForwardRootPower (d - p)) ^ j) mod SequenceModulus.
Proof.
  intros j d p Hj Hd Hp Hlt.
  transitivity (452798380 ^ (j * (d - p)) mod SequenceModulus).
  - apply raw_pair_forward_mod__root_orthogonality; lia.
  - symmetry. rewrite forward_power_mod__root_orthogonality with (j := d - p) (d := j) by lia.
    replace ((d - p) * j) with (j * (d - p)) by ring.
    reflexivity.
Qed.
Lemma raw_pair_inverse_mod__root_orthogonality : forall j d p : Z,
  0 <= j -> 0 <= d -> 0 <= p -> d < p ->
  (452798380 ^ (j * d) * 87557064 ^ (j * p)) mod SequenceModulus =
  87557064 ^ (j * (p - d)) mod SequenceModulus.
Proof.
  intros j d p Hj Hd Hp Hlt.
  assert (Hjp : j * p = j * (p - d) + j * d) by lia.
  assert (Hn1 : 0 <= j * (p - d)) by nia.
  assert (Hn2 : 0 <= j * d) by nia.
  pose proof (Z.pow_add_r 87557064 (j * (p - d)) (j * d) Hn1 Hn2) as Hpow.
  assert (Hraw :
      452798380 ^ (j * d) * 87557064 ^ (j * p) =
      87557064 ^ (j * (p - d)) *
        (452798380 ^ (j * d) * 87557064 ^ (j * d))) by
    (rewrite Hjp, Hpow; ring).
  rewrite Hraw.
  replace ((87557064 ^ (j * (p - d)) *
             (452798380 ^ (j * d) * 87557064 ^ (j * d))) mod SequenceModulus) with
    (((87557064 ^ (j * (p - d)) mod SequenceModulus) *
      ((452798380 ^ (j * d) * 87557064 ^ (j * d)) mod SequenceModulus))
      mod SequenceModulus) by (symmetry; apply Zmult_mod).
  rewrite root_pair_product__root_orthogonality by lia.
  rewrite Z.mul_1_r.
  apply Zmod_mod.
Qed.
Lemma raw_pair_inverse__root_orthogonality : forall j d p : Z,
  0 <= j -> 0 <= d -> 0 <= p -> d < p ->
  (452798380 ^ (j * d) * 87557064 ^ (j * p)) mod SequenceModulus =
  ((InverseRootPower (p - d)) ^ j) mod SequenceModulus.
Proof.
  intros j d p Hj Hd Hp Hlt.
  transitivity (87557064 ^ (j * (p - d)) mod SequenceModulus).
  - apply raw_pair_inverse_mod__root_orthogonality; lia.
  - symmetry. rewrite inverse_power_mod__root_orthogonality with (j := p - d) (d := j) by lia.
    replace ((p - d) * j) with (j * (p - d)) by ring.
    reflexivity.
Qed.
Lemma root_pair_coeff__root_orthogonality : forall d p : Z,
  0 <= d <= 30 -> 0 <= p <= 30 ->
  ((ListLib.sum
      (map (fun j =>
        (ForwardRootPower j) ^ d * (InverseRootPower j) ^ p)
        (ZInterval 0 32))) * 967049217) mod SequenceModulus =
  if Z.eq_dec d p then 1 else 0.
Proof.
  intros d p Hd Hp.
  destruct (Z.eq_dec d p) as [Heq | Hne]; simpl.
  - subst p.
    change (((ListLib.sum (map (fun j => (ForwardRootPower j) ^ d * (InverseRootPower j) ^ d) (ZInterval 0 32))) * 967049217) mod SequenceModulus = 1).
    etransitivity.
    + apply sum_mul_ext_mod__root_orthogonality with (g := fun _ : Z => 1).
      intros j Hj. apply In_ZInterval__root_orthogonality in Hj.
      rewrite root_pair_actual_raw__root_orthogonality by lia.
      rewrite root_pair_product__root_orthogonality by nia.
      unfold SequenceModulus. vm_compute. reflexivity.
    + vm_compute. reflexivity.
  - change (((ListLib.sum (map (fun j => (ForwardRootPower j) ^ d * (InverseRootPower j) ^ p) (ZInterval 0 32))) * 967049217) mod SequenceModulus = 0).
    assert (Hcases : d < p \/ p < d) by lia.
    destruct Hcases as [Hlt | Hlt].
    + etransitivity.
      * apply sum_mul_ext_mod__root_orthogonality with
          (g := fun j => (InverseRootPower (p - d)) ^ j).
        intros j Hj. apply In_ZInterval__root_orthogonality in Hj.
        rewrite root_pair_actual_raw__root_orthogonality by lia.
        apply raw_pair_inverse__root_orthogonality; lia.
      * apply inverse_root_geom_zero__root_orthogonality; lia.
    + etransitivity.
      * apply sum_mul_ext_mod__root_orthogonality with
          (g := fun j => (ForwardRootPower (d - p)) ^ j).
        intros j Hj. apply In_ZInterval__root_orthogonality in Hj.
        rewrite root_pair_actual_raw__root_orthogonality by lia.
        apply raw_pair_forward__root_orthogonality; lia.
      * apply forward_root_geom_zero__root_orthogonality; lia.
Qed.
Lemma interval_eq_indicator__root_orthogonality : forall lower upper d : Z,
  lower <= upper ->
  ListLib.sum
    (map (fun x => if Z.eq_dec d x then 1 else 0) (ZInterval lower upper)) =
  if Z_le_dec lower d then
    (if Z_lt_dec d upper then 1 else 0)
  else 0.
Proof.
  intros lower upper d Hle.
  assert (Hupper : upper = lower + Z.of_nat (Z.to_nat (upper - lower))).
  { assert (Hdiff : 0 <= upper - lower) by lia.
    pose proof (Z2Nat.id (upper - lower) Hdiff) as Hz.
    lia. }
  remember (Z.to_nat (upper - lower)) as n eqn:Hn.
  subst upper.
  clear Hn.
  revert lower d Hle.
  induction n as [|n IH]; intros lower d Hle.
  - replace (lower + Z.of_nat 0) with lower by lia.
    unfold ZInterval.
    replace (lower - lower) with 0 by lia.
    simpl. unfold ListLib.sum. simpl.
    destruct (Z_le_dec lower d); destruct (Z_lt_dec d lower); try lia; reflexivity.
  - replace (lower + Z.of_nat (S n)) with ((lower + Z.of_nat n) + 1) by lia.
    rewrite ZInterval_S_app__root_orthogonality by lia.
    rewrite map_app. rewrite ListLib.sum_app.
    assert (Hle' : lower <= lower + Z.of_nat n) by lia.
    specialize (IH lower d Hle').
    change (ListLib.sum (map (fun x => if Z.eq_dec d x then 1 else 0)
              (ZInterval lower (lower + Z.of_nat n))) +
            ((if Z.eq_dec d (lower + Z.of_nat n) then 1 else 0) + 0) =
            (if Z_le_dec lower d then
               (if Z_lt_dec d ((lower + Z.of_nat n) + 1) then 1 else 0)
             else 0)).
    rewrite IH.
    destruct (Z_le_dec lower d);
      destruct (Z_lt_dec d (lower + Z.of_nat n));
      destruct (Z.eq_dec d (lower + Z.of_nat n));
      destruct (Z_lt_dec d ((lower + Z.of_nat n) + 1));
      subst; simpl; try lia.
Qed.
Lemma root_degree_coeff__root_orthogonality : forall d limit : Z,
  0 <= d <= 30 -> 1 <= limit <= 30 ->
  ((ListLib.sum
      (map (fun j =>
        (ForwardRootPower j) ^ d *
        DegreeFilterPrefix (limit + 1) (InverseRootPower j))
        (ZInterval 0 32))) * 967049217) mod SequenceModulus =
  if Z.leb d limit then 1 else 0.
Proof.
  intros d limit Hd Hlim.
  unfold DegreeFilterPrefix.
  etransitivity.
  - apply sum_mul_ext_mod__root_orthogonality with
      (g := fun j =>
        (ForwardRootPower j) ^ d *
        ListLib.sum (map (fun power => (InverseRootPower j) ^ power)
          (ZInterval 0 (limit + 1)))).
    intros j Hj.
    unfold ListLib.sum.
    rewrite (Zmult_mod ((ForwardRootPower j) ^ d)
      (fold_right Z.add 0 (map (fun power => (InverseRootPower j) ^ power)
        (ZInterval 0 (limit + 1))) mod SequenceModulus) SequenceModulus).
    rewrite Zmod_mod.
    rewrite (Zmult_mod ((ForwardRootPower j) ^ d)
      (fold_right Z.add 0 (map (fun power => (InverseRootPower j) ^ power)
        (ZInterval 0 (limit + 1)))) SequenceModulus).
    reflexivity.
  - assert (Hdist :
      (ListLib.sum
        (map (fun j =>
          (ForwardRootPower j) ^ d *
          ListLib.sum (map (fun power => (InverseRootPower j) ^ power)
            (ZInterval 0 (limit + 1)))) (ZInterval 0 32)) * 967049217) =
      ListLib.sum
        (map (fun power =>
          ListLib.sum
            (map (fun j =>
              (ForwardRootPower j) ^ d * (InverseRootPower j) ^ power)
              (ZInterval 0 32)) * 967049217)
          (ZInterval 0 (limit + 1)))).
    { assert (Houter := sum_map_mul_right__root_orthogonality
        (ZInterval 0 32) 967049217
        (fun j =>
          (ForwardRootPower j) ^ d *
          ListLib.sum (map (fun power => (InverseRootPower j) ^ power)
            (ZInterval 0 (limit + 1))))).
      rewrite <- Houter.
      rewrite sum_map_ext__root_orthogonality with
        (g := fun j =>
          ListLib.sum (map (fun power =>
            ((ForwardRootPower j) ^ d * (InverseRootPower j) ^ power) * 967049217)
            (ZInterval 0 (limit + 1)))).
      - rewrite sum_map_swap__root_orthogonality.
        apply sum_map_ext__root_orthogonality.
        intros power Hpower.
        apply sum_map_mul_right__root_orthogonality.
      - intros j Hj.
        assert (Hmul := sum_map_mul_left__root_orthogonality
          (ZInterval 0 (limit + 1)) ((ForwardRootPower j) ^ d)
          (fun power => (InverseRootPower j) ^ power)).
        assert (Hscale := sum_map_mul_right__root_orthogonality
          (ZInterval 0 (limit + 1)) 967049217
          (fun power => (ForwardRootPower j) ^ d * (InverseRootPower j) ^ power)).
        rewrite Hscale. rewrite <- Hmul. reflexivity.
    }
    rewrite Hdist.
    etransitivity.
    + apply sum_map_ext_mod__root_orthogonality with
        (g := fun p => if Z.eq_dec d p then 1 else 0).
      intros p Hp. apply In_ZInterval__root_orthogonality in Hp.
      pose proof (root_pair_coeff__root_orthogonality d p) as Hcoef.
      rewrite Hcoef by lia.
      destruct (Z.eq_dec d p); unfold SequenceModulus; vm_compute; reflexivity.
    + rewrite interval_eq_indicator__root_orthogonality by lia.
      destruct (Z_le_dec 0 d) as [H0d | H0d]; [| lia].
      simpl.
      destruct (Z_lt_dec d (limit + 1)) as [Hlt | Hnlt].
      * destruct (Z.leb d limit) eqn:Hleb; [vm_compute; reflexivity |].
        assert (Hle : d <= limit) by lia. apply Z.leb_le in Hle. congruence.
      * destruct (Z.leb d limit) eqn:Hleb.
        -- apply Z.leb_le in Hleb. lia.
        -- vm_compute; reflexivity.
Qed.
Lemma seq_shift__root_orthogonality : forall (start len : nat),
  map S (seq start len) = seq (S start) len.
Proof.
  intros start len.
  revert start.
  induction len as [|len IH]; intros start; simpl.
  - reflexivity.
  - f_equal. apply (IH (S start)).
Qed.
Lemma ZInterval_head_shift__root_orthogonality : forall upper : Z,
  1 <= upper -> ZInterval 0 upper = 0 :: map Z.succ (ZInterval 0 (upper - 1)).
Proof.
  intros upper Hupper.
  assert (Hto : Z.to_nat upper = S (Z.to_nat (upper - 1))).
  { assert (Hueq : upper = Z.succ (upper - 1)) by lia.
    rewrite Hueq at 1.
    rewrite Z2Nat.inj_succ by lia. reflexivity. }
  unfold ZInterval.
  repeat rewrite Z.sub_0_r.
  rewrite Hto.
  simpl.
  f_equal.
  rewrite <- seq_shift__root_orthogonality.
  rewrite map_map.
  rewrite map_map.
  apply map_ext.
  intros offset. lia.
Qed.
Lemma sum_map_cons__root_orthogonality {A : Type} :
  forall (a : A) (l : list A) (f : A -> Z),
    ListLib.sum (map f (a :: l)) = f a + ListLib.sum (map f l).
Proof.
  intros a l f.
  unfold ListLib.sum. simpl. reflexivity.
Qed.
Lemma sum_map_map__root_orthogonality {A B : Type} :
  forall (l : list A) (f : B -> Z) (g : A -> B),
    ListLib.sum (map f (map g l)) = ListLib.sum (map (fun x => f (g x)) l).
Proof.
  intros l f g.
  induction l as [|a l IH].
  - unfold ListLib.sum; reflexivity.
  - change (ListLib.sum (map f (g a :: map g l)) =
      ListLib.sum (map (fun x => f (g x)) (a :: l))).
    rewrite sum_map_cons__root_orthogonality.
    rewrite sum_map_cons__root_orthogonality.
    rewrite IH. reflexivity.
Qed.
Lemma BinaryWeight_even__root_orthogonality : forall x : Z,
  0 <= x -> BinaryWeight (2 * x) = BinaryWeight x.
Proof.
  intros x Hx.
  destruct (Z.eq_dec x 0) as [Hx0 | Hx0]; subst.
  - unfold BinaryWeight. vm_compute. reflexivity.
  - assert (Hxpos : 0 < x) by lia.
    unfold BinaryWeight.
    rewrite Z.log2_double by auto.
    replace (Z.succ (Z.log2 x) + 1) with (Z.log2 x + 2) by lia.
    rewrite ZInterval_head_shift__root_orthogonality by
      (pose proof (Z.log2_nonneg x); lia).
    rewrite sum_map_cons__root_orthogonality.
    replace (if Z.testbit (2 * x) 0 then 1 else 0) with 0.
    2:{ rewrite Z.double_bits. rewrite Z.testbit_neg_r by lia. reflexivity. }
    rewrite sum_map_map__root_orthogonality.
    rewrite sum_map_ext__root_orthogonality with
      (g := fun bit => if Z.testbit x bit then 1 else 0).
    + replace (Z.log2 x + 2 - 1) with (Z.log2 x + 1) by lia.
      change (0 + ListLib.sum
        (map (fun bit => if Z.testbit x bit then 1 else 0) (ZInterval 0 (Z.log2 x + 1))) =
        ListLib.sum
        (map (fun bit => if Z.testbit x bit then 1 else 0) (ZInterval 0 (Z.log2 x + 1)))).
      ring.
    + intros bit Hbit. apply In_ZInterval__root_orthogonality in Hbit.
      rewrite Z.testbit_even_succ by lia. reflexivity.
Qed.
Lemma BinaryWeight_odd__root_orthogonality : forall x : Z,
  0 <= x -> BinaryWeight (2 * x + 1) = BinaryWeight x + 1.
Proof.
  intros x Hx.
  destruct (Z.eq_dec x 0) as [Hx0 | Hx0]; subst.
  - unfold BinaryWeight. vm_compute. reflexivity.
  - assert (Hxpos : 0 < x) by lia.
    unfold BinaryWeight.
    rewrite Z.log2_succ_double by auto.
    replace (Z.succ (Z.log2 x) + 1) with (Z.log2 x + 2) by lia.
    rewrite ZInterval_head_shift__root_orthogonality by
      (pose proof (Z.log2_nonneg x); lia).
    rewrite sum_map_cons__root_orthogonality.
    replace (if Z.testbit (2 * x + 1) 0 then 1 else 0) with 1.
    2:{ rewrite Z.testbit_odd_0. reflexivity. }
    rewrite sum_map_map__root_orthogonality.
    rewrite sum_map_ext__root_orthogonality with
      (g := fun bit => if Z.testbit x bit then 1 else 0).
    + replace (Z.log2 x + 2 - 1) with (Z.log2 x + 1) by lia.
      change (1 + ListLib.sum
        (map (fun bit => if Z.testbit x bit then 1 else 0) (ZInterval 0 (Z.log2 x + 1))) =
        ListLib.sum
        (map (fun bit => if Z.testbit x bit then 1 else 0) (ZInterval 0 (Z.log2 x + 1))) + 1).
      ring.
    + intros bit Hbit. apply In_ZInterval__root_orthogonality in Hbit.
      rewrite Z.testbit_odd_succ by lia. reflexivity.
Qed.
Lemma BinaryWeight_succ_le__root_orthogonality : forall x : Z,
  0 <= x -> BinaryWeight (x + 1) <= BinaryWeight x + 1.
Proof.
  intros x Hx.
  revert Hx.
  pattern x.
  apply (well_founded_induction (Z.lt_wf 0)).
  intros value IH Hvalue.
  set (quotient := value / 2).
  set (remainder := value mod 2).
  assert (Hq : 0 <= quotient) by
    (unfold quotient; apply Z.div_pos; lia).
  assert (Hr_bound : 0 <= remainder /\ remainder < 2) by
    (unfold remainder; apply Z.mod_pos_bound; lia).
  assert (Hdecomp : value = 2 * quotient + remainder) by
    (unfold quotient, remainder; apply Z.div_mod; lia).
  assert (Hr : remainder = 0 \/ remainder = 1) by lia.
  destruct Hr as [Hr | Hr].
  - rewrite Hdecomp. rewrite Hr.
    replace (2 * quotient + 0 + 1) with (2 * quotient + 1) by ring.
    replace (2 * quotient + 0) with (2 * quotient) by ring.
    rewrite BinaryWeight_even__root_orthogonality by lia.
    rewrite BinaryWeight_odd__root_orthogonality by lia.
    lia.
  - rewrite Hdecomp. rewrite Hr.
    replace (2 * quotient + 1 + 1) with (2 * (quotient + 1)) by ring.
    rewrite BinaryWeight_even__root_orthogonality by lia.
    rewrite BinaryWeight_odd__root_orthogonality by lia.
    assert (Hrec : BinaryWeight (quotient + 1) <= BinaryWeight quotient + 1).
    { apply (IH quotient).
      - split; lia.
      - lia. }
    lia.
Qed.
Lemma BinaryWeight_add_power_le__root_orthogonality : forall x exponent : Z,
  0 <= x -> 0 <= exponent ->
  BinaryWeight (x + 2 ^ exponent) <= BinaryWeight x + 1.
Proof.
  intros x exponent Hx Hexp.
  assert (Hexp_eq : exponent = Z.of_nat (Z.to_nat exponent)) by
    (symmetry; apply Z2Nat.id; auto).
  revert x Hx Hexp.
  rewrite Hexp_eq.
  generalize (Z.to_nat exponent) as steps.
  clear Hexp_eq exponent.
  induction steps as [|steps IH]; intros x Hx Hexp.
  - change (BinaryWeight (x + 2 ^ 0) <= BinaryWeight x + 1).
    replace (2 ^ 0) with 1 by reflexivity.
    apply BinaryWeight_succ_le__root_orthogonality; auto.
  - assert (Hs : Z.of_nat (S steps) = Z.of_nat steps + 1) by lia.
    rewrite Hs.
    replace (2 ^ (Z.of_nat steps + 1)) with (2 * 2 ^ Z.of_nat steps) by
      (rewrite Z.pow_add_r by lia; rewrite Z.pow_1_r; ring).
    set (quotient := x / 2).
    set (remainder := x mod 2).
    assert (Hq : 0 <= quotient) by
      (unfold quotient; apply Z.div_pos; lia).
    assert (Hr_bound : 0 <= remainder /\ remainder < 2) by
      (unfold remainder; apply Z.mod_pos_bound; lia).
    assert (Hdecomp : x = 2 * quotient + remainder) by
      (unfold quotient, remainder; apply Z.div_mod; lia).
    assert (Hr : remainder = 0 \/ remainder = 1) by lia.
    destruct Hr as [Hr | Hr].
    + rewrite Hdecomp. rewrite Hr.
      replace (2 * quotient + 0 + 2 * 2 ^ Z.of_nat steps) with
        (2 * (quotient + 2 ^ Z.of_nat steps)) by ring.
      replace (2 * quotient + 0) with (2 * quotient) by ring.
      rewrite BinaryWeight_even__root_orthogonality by
        (pose proof (Z.pow_nonneg 2 (Z.of_nat steps)); lia).
      rewrite BinaryWeight_even__root_orthogonality by lia.
      apply IH; [lia | lia].
    + rewrite Hdecomp. rewrite Hr.
      replace (2 * quotient + 1 + 2 * 2 ^ Z.of_nat steps) with
        (2 * (quotient + 2 ^ Z.of_nat steps) + 1) by ring.
      rewrite BinaryWeight_odd__root_orthogonality by
        (pose proof (Z.pow_nonneg 2 (Z.of_nat steps)); lia).
      rewrite BinaryWeight_odd__root_orthogonality by lia.
      assert (Hsteps : 0 <= Z.of_nat steps) by lia.
      assert (Hrec := IH quotient Hq Hsteps).
      lia.
Qed.
Lemma SequenceEvaluation_zero__root_orthogonality :
  forall (count : Z) (last_exponent : Z) (point : Z) (weights : list Z),
  SequenceEvaluation count last_exponent point weights 0 0 0 =
  (ListLib.sum
    (map (fun indices =>
      SequenceWeight weights indices *
      point ^ BinaryWeight (ExponentSumFrom 0 indices))
      (ExponentSequences (Z.to_nat count) (ZInterval 0 (last_exponent + 1))))) mod SequenceModulus.
Proof.
  intros count last_exponent point weights.
  unfold SequenceEvaluation, ListLib.sum.
  repeat rewrite Z.sub_0_r.
  repeat rewrite Z.add_0_l.
  reflexivity.
Qed.
Lemma RootFilterPrefix_as_sum__root_orthogonality :
  forall (count : Z) (last_exponent : Z) (limit : Z)
    (weights : list Z) (index : Z),
  RootFilterPrefix count last_exponent limit weights index =
  (ListLib.sum
    (map (fun root_index =>
      SequenceEvaluation count last_exponent (ForwardRootPower root_index)
        weights 0 0 0 * DegreeFilterPrefix (limit + 1) (InverseRootPower root_index))
      (ZInterval 0 index))) mod SequenceModulus.
Proof.
  intros count last_exponent limit weights index.
  unfold RootFilterPrefix, ListLib.sum. reflexivity.
Qed.
Lemma ValidSequenceWeight_as_sum__root_orthogonality :
  forall (count : Z) (last_exponent : Z) (limit : Z) (weights : list Z),
  ValidSequenceWeight count last_exponent limit weights =
  (ListLib.sum
    (map (SequenceWeight weights)
      (filter (fun indices => Z.leb (BinaryWeight (ExponentSumFrom 0 indices)) limit)
        (ExponentSequences (Z.to_nat count) (ZInterval 0 (last_exponent + 1)))))) mod SequenceModulus.
Proof.
  intros count last_exponent limit weights.
  unfold ValidSequenceWeight, ListLib.sum. reflexivity.
Qed.
Lemma BinaryWeight_nonneg__root_orthogonality : forall value : Z,
  0 <= BinaryWeight value.
Proof.
  intros value.
  unfold BinaryWeight.
  generalize (ZInterval 0 (Z.log2 value + 1)) as bits.
  induction bits as [|bit bits IH]; simpl.
  - lia.
  - assert (Hbit : 0 <= (if Z.testbit value bit then 1 else 0)) by
      (destruct (Z.testbit value bit); lia).
    lia.
Qed.
Lemma ExponentSumFrom_cons__root_orthogonality :
  forall (offset : Z) (exponent : Z) (indices : list Z),
  ExponentSumFrom offset (exponent :: indices) =
  2 ^ (exponent - offset) + ExponentSumFrom offset indices.
Proof.
  intros offset exponent indices.
  unfold ExponentSumFrom. simpl. reflexivity.
Qed.
Lemma ExponentSumFrom_nonneg__root_orthogonality :
  forall (offset : Z) (indices : list Z),
  (forall exponent, In exponent indices -> 0 <= exponent - offset) ->
  0 <= ExponentSumFrom offset indices.
Proof.
  intros offset indices Hindices.
  induction indices as [|exponent indices IH].
  - unfold ExponentSumFrom; simpl; lia.
  - rewrite ExponentSumFrom_cons__root_orthogonality.
    assert (Hhead : 0 <= exponent - offset) by (apply Hindices; simpl; auto).
    assert (Htail_bound : forall e, In e indices -> 0 <= e - offset) by
      (intros e He; apply Hindices; simpl; auto).
    specialize (IH Htail_bound).
    pose proof (Z.pow_nonneg 2 (exponent - offset)) as Hpow.
    lia.
Qed.
Lemma BinaryWeight_zero__root_orthogonality : BinaryWeight 0 = 0.
Proof.
  unfold BinaryWeight.
  replace (Z.log2 0 + 1) with 1 by reflexivity.
  unfold ZInterval. simpl.
  unfold ListLib.sum. simpl. reflexivity.
Qed.
Lemma BinaryWeight_exponents_bound__root_orthogonality : forall indices : list Z,
  (forall exponent, In exponent indices -> 0 <= exponent) ->
  0 <= BinaryWeight (ExponentSumFrom 0 indices) /\
  BinaryWeight (ExponentSumFrom 0 indices) <= Z.of_nat (length indices).
Proof.
  intros indices Hindices.
  induction indices as [|exponent indices IH].
  - unfold ExponentSumFrom. simpl.
    rewrite BinaryWeight_zero__root_orthogonality.
    split; lia.
  - assert (Hhead : 0 <= exponent) by (apply Hindices; simpl; auto).
    assert (Htail_mem : forall e, In e indices -> 0 <= e) by
      (intros e He; apply Hindices; simpl; auto).
    specialize (IH Htail_mem).
    destruct IH as [Hnonneg Hbound].
    assert (Hsum_tail : 0 <= ExponentSumFrom 0 indices).
    { apply ExponentSumFrom_nonneg__root_orthogonality.
      intros e He. specialize (Htail_mem e He). lia. }
    rewrite ExponentSumFrom_cons__root_orthogonality.
    replace (exponent - 0) with exponent by lia.
    pose proof (BinaryWeight_add_power_le__root_orthogonality
      (ExponentSumFrom 0 indices) exponent Hsum_tail Hhead) as Hadd.
    split.
    + apply BinaryWeight_nonneg__root_orthogonality.
    + rewrite Z.add_comm with (n := 2 ^ exponent)
        (m := ExponentSumFrom 0 indices).
      replace (Z.of_nat (length (exponent :: indices))) with
        (Z.of_nat (length indices) + 1) by (simpl; lia).
      lia.
Qed.
Lemma double_sum_scale__root_orthogonality {Root Index : Type} :
  forall (roots : list Root) (items : list Index)
    (weight : Index -> Z) (power : Root -> Index -> Z)
    (filter : Root -> Z) (scale : Z),
    (ListLib.sum
      (map (fun root =>
        ListLib.sum (map (fun item => weight item * power root item) items) *
        filter root) roots) * scale) =
    ListLib.sum
      (map (fun item =>
        weight item *
        (ListLib.sum (map (fun root => power root item * filter root) roots) * scale))
        items).
Proof.
  intros roots items weight power filter scale.
  assert (Houter := sum_map_mul_right__root_orthogonality roots scale
    (fun root =>
      ListLib.sum (map (fun item => weight item * power root item) items) * filter root)).
  rewrite <- Houter.
  rewrite sum_map_ext__root_orthogonality with
    (g := fun root =>
      ListLib.sum
        (map (fun item => ((weight item * power root item) * filter root) * scale)
          items)).
  - rewrite sum_map_swap__root_orthogonality.
    apply sum_map_ext__root_orthogonality.
    intros item Hitem.
    rewrite sum_map_ext__root_orthogonality with
      (g := fun root => weight item * (((power root item * filter root) * scale))).
    + rewrite sum_map_mul_left__root_orthogonality.
      assert (Hscale := sum_map_mul_right__root_orthogonality roots scale
        (fun root => power root item * filter root)).
      rewrite Hscale. reflexivity.
    + intros root Hroot. ring.
  - intros root Hroot.
    assert (Hfilter := sum_map_mul_right__root_orthogonality items (filter root)
      (fun item => weight item * power root item)).
    assert (Hscale := sum_map_mul_right__root_orthogonality items scale
      (fun item => (weight item * power root item) * filter root)).
    rewrite <- Hfilter.
    rewrite <- Hscale.
    reflexivity.
Qed.
Lemma left_mod_scale__root_orthogonality : forall value factor : Z,
  ((value mod SequenceModulus) * factor) mod SequenceModulus =
  (value * factor) mod SequenceModulus.
Proof.
  intros value factor.
  replace (((value mod SequenceModulus) * factor) mod SequenceModulus) with
    ((((value mod SequenceModulus) mod SequenceModulus) *
      (factor mod SequenceModulus)) mod SequenceModulus) by
    (symmetry; apply Zmult_mod).
  rewrite Zmod_mod.
  symmetry. apply Zmult_mod.
Qed.
Lemma sum_scaled_eval_mod__root_orthogonality {Root : Type} :
  forall (roots : list Root) (evaluated raw degree : Root -> Z) (scale : Z),
    (forall root, In root roots -> evaluated root = raw root mod SequenceModulus) ->
    ((ListLib.sum (map (fun root => evaluated root * degree root) roots)) * scale)
      mod SequenceModulus =
    ((ListLib.sum (map (fun root => raw root * degree root) roots)) * scale)
      mod SequenceModulus.
Proof.
  intros roots evaluated raw degree scale Heval.
  apply sum_mul_ext_mod__root_orthogonality with
    (g := fun root => raw root * degree root).
  intros root Hroot.
  rewrite Heval by auto.
  apply left_mod_scale__root_orthogonality.
Qed.
Lemma weighted_filter_by_mod__root_orthogonality {Item : Type} :
  forall (items : list Item) (weight coefficient : Item -> Z) (test : Item -> bool),
    (forall item, In item items ->
      coefficient item mod SequenceModulus = if test item then 1 else 0) ->
    (ListLib.sum (map (fun item => weight item * coefficient item) items))
      mod SequenceModulus =
    (ListLib.sum (map weight (filter test items))) mod SequenceModulus.
Proof.
  intros items weight coefficient test Hcoeff.
  etransitivity.
  - apply sum_map_ext_mod__root_orthogonality with
      (g := fun item => weight item * (if test item then 1 else 0)).
    intros item Hitem.
    rewrite (Zmult_mod (weight item) (coefficient item) SequenceModulus).
    rewrite (Zmult_mod (weight item) (if test item then 1 else 0) SequenceModulus).
    rewrite Hcoeff by auto.
    assert (Hindicator :
      (if test item then 1 else 0) mod SequenceModulus =
      if test item then 1 else 0) by
      (destruct (test item); unfold SequenceModulus; vm_compute; reflexivity).
    rewrite Hindicator. reflexivity.
  - rewrite filter_indicator__root_orthogonality. reflexivity.
Qed.
Lemma root_filter_correct__root_orthogonality :
  forall (count : Z) (last_exponent : Z) (limit : Z) (weights : list Z),
  1 <= count -> count <= 30 -> 0 <= last_exponent -> last_exponent <= 100 ->
  1 <= limit -> limit <= count ->
  (RootFilterPrefix count last_exponent limit weights 32 * 967049217) mod SequenceModulus =
  ValidSequenceWeight count last_exponent limit weights.
Proof.
  intros count last_exponent limit weights Hcount0 Hcount30 Hlast0 Hlast100 Hlimit0 HlimitCount.
  rewrite RootFilterPrefix_as_sum__root_orthogonality.
  rewrite ValidSequenceWeight_as_sum__root_orthogonality.
  set (outer := ListLib.sum
    (map (fun root_index =>
      SequenceEvaluation count last_exponent (ForwardRootPower root_index) weights 0 0 0 *
      DegreeFilterPrefix (limit + 1) (InverseRootPower root_index))
      (ZInterval 0 32))).
  replace (((outer mod SequenceModulus) * 967049217) mod SequenceModulus) with
    ((outer * 967049217) mod SequenceModulus) by
    (symmetry; apply left_mod_scale__root_orthogonality).
  subst outer.
  etransitivity.
  - apply sum_scaled_eval_mod__root_orthogonality with
      (evaluated := fun root_index =>
        SequenceEvaluation count last_exponent (ForwardRootPower root_index) weights 0 0 0)
      (raw := fun root_index =>
        ListLib.sum
          (map (fun indices =>
            SequenceWeight weights indices *
            (ForwardRootPower root_index) ^ BinaryWeight (ExponentSumFrom 0 indices))
            (ExponentSequences (Z.to_nat count) (ZInterval 0 (last_exponent + 1)))))
      (degree := fun root_index => DegreeFilterPrefix (limit + 1) (InverseRootPower root_index))
      (scale := 967049217).
    intros root_index Hroot.
    apply SequenceEvaluation_zero__root_orthogonality.
  - set (root_sum := ListLib.sum
      (map (fun root_index =>
        ListLib.sum
          (map (fun indices =>
            SequenceWeight weights indices *
            (ForwardRootPower root_index) ^ BinaryWeight (ExponentSumFrom 0 indices))
            (ExponentSequences (Z.to_nat count) (ZInterval 0 (last_exponent + 1)))) *
        DegreeFilterPrefix (limit + 1) (InverseRootPower root_index))
        (ZInterval 0 32))).
    replace (root_sum * 967049217) with
      (ListLib.sum
        (map (fun indices =>
          SequenceWeight weights indices *
          (ListLib.sum
            (map (fun root_index =>
              (ForwardRootPower root_index) ^ BinaryWeight (ExponentSumFrom 0 indices) *
              DegreeFilterPrefix (limit + 1) (InverseRootPower root_index))
              (ZInterval 0 32)) * 967049217))
          (ExponentSequences (Z.to_nat count) (ZInterval 0 (last_exponent + 1))))) by
      (symmetry; subst root_sum; apply double_sum_scale__root_orthogonality).
    apply weighted_filter_by_mod__root_orthogonality with
      (weight := fun indices => SequenceWeight weights indices)
      (coefficient := fun indices =>
        ListLib.sum
          (map (fun root_index =>
            (ForwardRootPower root_index) ^ BinaryWeight (ExponentSumFrom 0 indices) *
            DegreeFilterPrefix (limit + 1) (InverseRootPower root_index))
            (ZInterval 0 32)) * 967049217)
      (test := fun indices => Z.leb (BinaryWeight (ExponentSumFrom 0 indices)) limit).
    intros indices Hindices.
    assert (Hmembers : forall exponent, In exponent indices -> 0 <= exponent).
    { intros exponent Hexp.
      apply ExponentSequences_members__root_orthogonality with
        (n := Z.to_nat count) (available := ZInterval 0 (last_exponent + 1)) in Hexp; auto.
      apply In_ZInterval__root_orthogonality in Hexp. lia. }
    pose proof (BinaryWeight_exponents_bound__root_orthogonality indices Hmembers) as Hbw.
    destruct Hbw as [Hdegree0 HdegreeLen].
    pose proof (ExponentSequences_length__root_orthogonality
      (Z.to_nat count) (ZInterval 0 (last_exponent + 1)) indices Hindices) as Hlen.
    assert (HlenZ : Z.of_nat (length indices) = count).
    { pose proof (f_equal Z.of_nat Hlen) as Hlen'.
      rewrite Z2Nat.id in Hlen' by lia. exact Hlen'. }
    assert (Hdegree30 : BinaryWeight (ExponentSumFrom 0 indices) <= 30) by lia.
    pose proof (root_degree_coeff__root_orthogonality
      (BinaryWeight (ExponentSumFrom 0 indices)) limit) as Hcoef.
    apply Hcoef; lia.
Qed.
Lemma sum_flat_map_add__evaluation_recurrence :
  forall {A : Type} (items : list A) (groups : A -> list Z),
    sum (flat_map groups items) =
    sum (map (fun item => sum (groups item)) items).
Proof.
  induction items as [| item items IH]; intros groups; simpl; auto.
  rewrite sum_app, IH. lia.
Qed.
Lemma sum_map_ext__evaluation_recurrence :
  forall {A : Type} (items : list A) (left right : A -> Z),
    (forall item, In item items -> left item = right item) ->
    sum (map left items) = sum (map right items).
Proof.
  induction items as [| item items IH]; intros left right Hext; simpl.
  - reflexivity.
  - assert (Hhead : left item = right item) by (apply Hext; left; reflexivity).
    assert (Htail : sum (map left items) = sum (map right items)).
    { apply IH. intros item' Hin'. apply Hext. right. exact Hin'. }
    rewrite Hhead, Htail. reflexivity.
Qed.
Lemma Zlength_replace_Znth__evaluation_recurrence :
  forall {A : Type} (items : list A) (index : Z) (value : A),
    Zlength (replace_Znth index value items) = Zlength items.
Proof.
  intros A items index value.
  unfold replace_Znth.
  rewrite !Zlength_correct.
  set (position := Z.to_nat index).
  f_equal.
  revert items.
  induction position as [| position IH]; intro items; destruct items as [| head rest]; simpl.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.
Lemma sum_map_add__evaluation_recurrence :
  forall {A : Type} (items : list A) (left right : A -> Z),
    sum (map (fun item => left item + right item) items) =
    sum (map left items) + sum (map right items).
Proof.
  induction items as [| item items IH]; intros left right; simpl.
  - lia.
  - rewrite IH. lia.
Qed.
Lemma sum_map_mul_left__evaluation_recurrence :
  forall (factor : Z) {A : Type} (items : list A) (weight : A -> Z),
    factor * sum (map weight items) =
    sum (map (fun item => factor * weight item) items).
Proof.
  intros factor A items; induction items as [| item items IH]; intros weight; simpl.
  - ring.
  - replace (factor * (weight item + sum (map weight items)))
      with (factor * weight item + factor * sum (map weight items)) by ring.
    rewrite (IH weight). reflexivity.
Qed.
Lemma sum_flat_map_singleton__evaluation_recurrence :
  forall {A : Type} (items : list A) (weight : A -> Z),
    sum (flat_map (fun item => [weight item]) items) = sum (map weight items).
Proof.
  induction items as [| item items IH]; intros weight; simpl.
  - reflexivity.
  - rewrite IH. lia.
Qed.
Lemma sum_flat_map_cons__evaluation_recurrence :
  forall {A : Type} (items : list A) (head : A -> Z) (tail : A -> list Z),
    sum (flat_map (fun item => head item :: tail item) items) =
    sum (map head items) + sum (flat_map tail items).
Proof.
  intros A items; induction items as [| item items IH]; intros head tail.
  - reflexivity.
  - change (sum ((head item :: tail item) ++ flat_map (fun item' => head item' :: tail item') items) =
      sum (map head (item :: items)) + sum (flat_map tail (item :: items))).
    rewrite sum_app. simpl.
    rewrite IH.
    replace (sum (tail item ++ flat_map tail items))
      with (sum (tail item) + sum (flat_map tail items)) by (symmetry; apply sum_app).
    lia.
Qed.
Lemma sum_flat_map_swap__evaluation_recurrence :
  forall {A B : Type} (leftItems : list A) (rightItems : list B)
    (weight : A -> B -> Z),
    sum (flat_map (fun leftItem => map (fun rightItem => weight leftItem rightItem) rightItems) leftItems) =
    sum (flat_map (fun rightItem => map (fun leftItem => weight leftItem rightItem) leftItems) rightItems).
Proof.
  intros A B leftItems; induction leftItems as [| leftItem leftItems IH]; intros rightItems weight.
  - simpl. induction rightItems as [| rightItem rightItems IHright]; simpl; auto.
  - simpl.
    rewrite sum_app.
    rewrite IH.
    symmetry.
    exact (sum_flat_map_cons__evaluation_recurrence rightItems
      (fun rightItem => weight leftItem rightItem)
      (fun rightItem => map (fun leftItem' => weight leftItem' rightItem) leftItems)).
Qed.
Lemma seq_succ_map__evaluation_recurrence :
  forall (start length : nat), seq (S start) length = map S (seq start length).
Proof.
  intros start length; revert start.
  induction length as [| length IH]; intros start; simpl; auto.
  rewrite IH. reflexivity.
Qed.
Lemma ZInterval_succ_map__evaluation_recurrence :
  forall lower upper,
    ZInterval (lower + 1) (upper + 1) = map Z.succ (ZInterval lower upper).
Proof.
  intros lower upper.
  unfold ZInterval.
  assert (Hlength : Z.to_nat (upper + 1 - (lower + 1)) = Z.to_nat (upper - lower)).
  { replace (upper + 1 - (lower + 1)) with (upper - lower) by lia. reflexivity. }
  rewrite Hlength.
  rewrite map_map.
  apply map_ext; intro offset.
  lia.
Qed.
Lemma ZInterval_split_first__evaluation_recurrence :
  forall lower upper, lower <= upper ->
    ZInterval lower (upper + 1) = lower :: map Z.succ (ZInterval lower upper).
Proof.
  intros lower upper Hle.
  unfold ZInterval.
  assert (Hto : Z.to_nat (upper + 1 - lower) = S (Z.to_nat (upper - lower))).
  { replace (upper + 1 - lower) with (upper - lower + 1) by lia.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat 1) with 1%nat by reflexivity.
    rewrite Nat.add_1_r. reflexivity. }
  rewrite Hto.
  simpl.
  rewrite seq_succ_map__evaluation_recurrence.
  rewrite map_map.
  f_equal.
  - lia.
  - rewrite map_map.
    apply map_ext; intro offset.
    simpl. lia.
Qed.
Lemma ZInterval_member_bounds__evaluation_recurrence :
  forall lower upper value, lower <= upper ->
    In value (ZInterval lower upper) -> lower <= value < upper.
Proof.
  intros lower upper value Hle Hin.
  unfold ZInterval in Hin.
  apply in_map_iff in Hin.
  destruct Hin as [offset [Hvalue Hoffset]].
  apply in_seq in Hoffset. destruct Hoffset as [Hoff0 Hofflt].
  subst value.
  constructor.
  - pose proof (Zle_0_nat offset). lia.
  - apply Nat2Z.inj_lt in Hofflt.
    simpl in Hofflt.
    rewrite Z2Nat.id in Hofflt by lia.
    lia.
Qed.
Lemma ZInterval_forall_lower__evaluation_recurrence :
  forall lower upper, lower <= upper ->
    Forall (fun value => lower <= value) (ZInterval lower upper).
Proof.
  intros lower upper Hle.
  apply Forall_forall; intros value Hin.
  apply ZInterval_member_bounds__evaluation_recurrence in Hin; lia.
Qed.
Lemma ZInterval_zero_split_first__evaluation_recurrence :
  forall upper, 0 <= upper ->
    ZInterval 0 (upper + 1) = 0 :: map Z.succ (ZInterval 0 upper).
Proof.
  intros upper Hupper.
  unfold ZInterval.
  assert (Hto : Z.to_nat (upper + 1 - 0) = S (Z.to_nat (upper - 0))).
  { replace (upper + 1 - 0) with (upper - 0 + 1) by lia.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat 1) with 1%nat by reflexivity.
    rewrite Nat.add_1_r. reflexivity. }
  rewrite Hto.
  replace (upper - 0) with upper in * by lia.
  simpl.
  rewrite seq_succ_map__evaluation_recurrence.
  rewrite map_map.
  f_equal.
  rewrite map_map.
  apply map_ext; intro offset.
  simpl. lia.
Qed.
Lemma ZInterval_split_last__evaluation_recurrence :
  forall lower upper, lower <= upper ->
    ZInterval lower (upper + 1) = ZInterval lower upper ++ [upper].
Proof.
  intros lower upper Hle.
  unfold ZInterval.
  assert (Hto : Z.to_nat (upper + 1 - lower) = S (Z.to_nat (upper - lower))).
  { replace (upper + 1 - lower) with (upper - lower + 1) by lia.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat 1) with 1%nat by reflexivity.
    rewrite Nat.add_1_r. reflexivity. }
  rewrite Hto.
  replace (seq 0 (S (Z.to_nat (upper - lower))))
    with (seq 0 (Z.to_nat (upper - lower)) ++ [Z.to_nat (upper - lower)]).
  - rewrite map_app. simpl. f_equal.
    f_equal.
    rewrite Z2Nat.id by lia. lia.
  - replace (S (Z.to_nat (upper - lower)))
      with (Z.to_nat (upper - lower) + 1)%nat by lia.
    rewrite seq_app. simpl. reflexivity.
Qed.
Lemma SequenceWeight_cons__evaluation_recurrence :
  forall weights exponent indices,
    SequenceWeight weights (exponent :: indices) =
    Znth exponent weights 0 * SequenceWeight weights indices.
Proof.
  intros weights exponent indices.
  unfold SequenceWeight. simpl. reflexivity.
Qed.
Lemma fold_right_add_base__evaluation_recurrence :
  forall (items : list Z) (base : Z),
    fold_right Z.add base items = fold_right Z.add 0 items + base.
Proof.
  induction items as [| item items IH]; intros base; simpl.
  - lia.
  - rewrite IH. lia.
Qed.
Lemma fold_right_mul_base__evaluation_recurrence :
  forall (items : list Z) (base : Z),
    fold_right Z.mul base items = fold_right Z.mul 1 items * base.
Proof.
  induction items as [| item items IH]; intros base; simpl.
  - destruct base; reflexivity.
  - rewrite IH. ring.
Qed.
Lemma SequenceWeight_app__evaluation_recurrence :
  forall weights left right,
    SequenceWeight weights (left ++ right) =
    SequenceWeight weights left * SequenceWeight weights right.
Proof.
  intros weights left right.
  unfold SequenceWeight.
  rewrite map_app, fold_right_app, fold_right_mul_base__evaluation_recurrence.
  ring.
Qed.
Lemma ExponentSumFrom_cons__evaluation_recurrence :
  forall offset exponent indices,
    ExponentSumFrom offset (exponent :: indices) =
    2 ^ (exponent - offset) + ExponentSumFrom offset indices.
Proof.
  intros offset exponent indices.
  unfold ExponentSumFrom. simpl. reflexivity.
Qed.
Lemma ExponentSumFrom_app__evaluation_recurrence :
  forall offset left right,
    ExponentSumFrom offset (left ++ right) =
    ExponentSumFrom offset left + ExponentSumFrom offset right.
Proof.
  intros offset left right.
  unfold ExponentSumFrom.
  rewrite map_app, fold_right_app, fold_right_add_base__evaluation_recurrence.
  lia.
Qed.
Lemma raw_sequence_current_step__evaluation_recurrence :
  forall point weights offset carry flexible fixed,
    SequenceWeight weights (offset :: flexible ++ fixed) *
    point ^ BinaryWeight (carry + ExponentSumFrom offset (offset :: flexible ++ fixed)) =
    Znth offset weights 0 *
    (SequenceWeight weights (flexible ++ fixed) *
     point ^ BinaryWeight ((carry + 1) + ExponentSumFrom offset (flexible ++ fixed))).
Proof.
  intros point weights offset carry flexible fixed.
  rewrite SequenceWeight_cons__evaluation_recurrence.
  rewrite ExponentSumFrom_cons__evaluation_recurrence.
  replace (offset - offset) with 0 by lia.
  change (2 ^ 0) with 1.
  replace (carry + (1 + ExponentSumFrom offset (flexible ++ fixed)))
    with ((carry + 1) + ExponentSumFrom offset (flexible ++ fixed)) by lia.
  ring.
Qed.
Lemma raw_sequence_insert_fixed__evaluation_recurrence :
  forall point weights offset carry exponent flexible fixed,
    SequenceWeight weights (exponent :: flexible ++ fixed) *
    point ^ BinaryWeight (carry + ExponentSumFrom offset (exponent :: flexible ++ fixed)) =
    SequenceWeight weights (flexible ++ exponent :: fixed) *
    point ^ BinaryWeight (carry + ExponentSumFrom offset (flexible ++ exponent :: fixed)).
Proof.
  intros point weights offset carry exponent flexible fixed.
  assert (Hweight : SequenceWeight weights (exponent :: flexible ++ fixed) =
                    SequenceWeight weights (flexible ++ exponent :: fixed)).
  { rewrite (SequenceWeight_cons__evaluation_recurrence weights exponent (flexible ++ fixed)).
    rewrite (SequenceWeight_app__evaluation_recurrence weights flexible fixed).
    rewrite (SequenceWeight_app__evaluation_recurrence weights flexible (exponent :: fixed)).
    rewrite (SequenceWeight_cons__evaluation_recurrence weights exponent fixed). ring. }
  assert (Hsum : ExponentSumFrom offset (exponent :: flexible ++ fixed) =
                 ExponentSumFrom offset (flexible ++ exponent :: fixed)).
  { rewrite (ExponentSumFrom_cons__evaluation_recurrence offset exponent (flexible ++ fixed)).
    rewrite (ExponentSumFrom_app__evaluation_recurrence offset flexible fixed).
    rewrite (ExponentSumFrom_app__evaluation_recurrence offset flexible (exponent :: fixed)).
    rewrite (ExponentSumFrom_cons__evaluation_recurrence offset exponent fixed). lia. }
  rewrite Hweight, Hsum. reflexivity.
Qed.
Lemma ExponentSumFrom_shift__evaluation_recurrence :
  forall offset indices,
    Forall (fun exponent => offset < exponent) indices ->
    ExponentSumFrom offset indices = 2 * ExponentSumFrom (offset + 1) indices.
Proof.
  intros offset indices Hall.
  induction indices as [| exponent indices IH].
  - unfold ExponentSumFrom. reflexivity.
  - inversion Hall; subst.
    rewrite ExponentSumFrom_cons__evaluation_recurrence.
    rewrite ExponentSumFrom_cons__evaluation_recurrence.
    rewrite IH by assumption.
    replace (exponent - offset) with (Z.succ (exponent - (offset + 1))) by lia.
    rewrite Z.pow_succ_r by lia.
    ring.
Qed.
Lemma ExponentSumFrom_nonneg__evaluation_recurrence :
  forall offset indices,
    Forall (fun exponent => offset <= exponent) indices ->
    0 <= ExponentSumFrom offset indices.
Proof.
  intros offset indices Hall.
  induction indices as [| exponent indices IH].
  - unfold ExponentSumFrom. simpl. lia.
  - inversion Hall; subst.
    rewrite ExponentSumFrom_cons__evaluation_recurrence.
    assert (Hbase : 0 <= 2) by lia.
    assert (Hpow := Z.pow_nonneg 2 (exponent - offset) Hbase).
    rewrite IH by assumption.
    lia.
Qed.
Lemma BinaryWeight_nonneg__evaluation_recurrence :
  forall value, 0 <= BinaryWeight value.
Proof.
  intro value.
  unfold BinaryWeight.
  assert (Hall :
    Forall (fun bitCount : Z => 0 <= bitCount)
      (map (fun bit => if Z.testbit value bit then 1 else 0)
           (ZInterval 0 (Z.log2 value + 1)))).
  { apply Forall_forall; intros bitCount Hin.
    apply in_map_iff in Hin. destruct Hin as [bit [HbitCount Hbit]].
    subst bitCount. destruct (Z.testbit value bit); lia. }
  induction Hall as [| bitCount bitCounts HbitCount Hall IH]; simpl.
  - lia.
  - lia.
Qed.
Lemma testbit_double_zero__evaluation_recurrence :
  forall value, Z.testbit (2 * value) 0 = false.
Proof.
  intro value. apply Z.testbit_even_0.
Qed.
Lemma testbit_double_one__evaluation_recurrence :
  forall value, Z.testbit (2 * value + 1) 0 = true.
Proof.
  intro value. apply Z.testbit_odd_0.
Qed.
Lemma BinaryWeight_double__evaluation_recurrence :
  forall value, 0 <= value -> BinaryWeight (2 * value) = BinaryWeight value.
Proof.
  intros value Hnonneg.
  destruct (Z.eq_dec value 0) as [Hzero | Hnonzero].
  - subst value. unfold BinaryWeight. reflexivity.
  - assert (Hpos : 0 < value) by lia.
    unfold BinaryWeight.
    rewrite Z.log2_double by exact Hpos.
    replace (Z.succ (Z.log2 value) + 1) with ((Z.log2 value + 1) + 1) by lia.
    assert (Hlog : 0 <= Z.log2 value).
    { apply Z.log2_nonneg. }
    assert (Hsplit :
      ZInterval 0 ((Z.log2 value + 1) + 1) =
      0 :: map Z.succ (ZInterval 0 (Z.log2 value + 1))).
    { apply ZInterval_zero_split_first__evaluation_recurrence. lia. }
    rewrite Hsplit.
    cbn [map fold_right].
    rewrite testbit_double_zero__evaluation_recurrence.
    cbn [Z.add].
    fold sum.
    rewrite map_map.
    apply sum_map_ext__evaluation_recurrence.
    intros bit HbitRange.
    assert (HbitNonneg : 0 <= bit).
    { apply ZInterval_member_bounds__evaluation_recurrence in HbitRange; lia. }
    assert (Hbit : Z.testbit (2 * value) (Z.succ bit) = Z.testbit value bit).
    { pose proof (Z.testbit_succ_r value false bit HbitNonneg) as Htest.
      destruct value; simpl in *; try lia. exact Htest. }
    rewrite Hbit. reflexivity.
Qed.
Lemma BinaryWeight_double_plus_one__evaluation_recurrence :
  forall value, 0 <= value -> BinaryWeight (2 * value + 1) = BinaryWeight value + 1.
Proof.
  intros value Hnonneg.
  destruct (Z.eq_dec value 0) as [Hzero | Hnonzero].
  - subst value. unfold BinaryWeight. solve [cbn; reflexivity].
  - assert (Hpos : 0 < value) by lia.
    unfold BinaryWeight.
    assert (Hlogodd : Z.log2 (2 * value + 1) = Z.log2 value + 1).
    { assert (Hspec := Z.log2_spec value Hpos).
      assert (Hlog : 0 <= Z.log2 value) by apply Z.log2_nonneg.
      apply Z.log2_unique.
      - lia.
      - destruct Hspec as [Hlo Hhi].
        constructor.
        + replace (Z.log2 value + 1) with (Z.succ (Z.log2 value)) by lia.
          rewrite Z.pow_succ_r by lia. lia.
        + replace (Z.succ (Z.log2 value + 1))
            with (Z.succ (Z.succ (Z.log2 value))) by lia.
          replace (2 ^ Z.succ (Z.succ (Z.log2 value)))
            with (2 * 2 ^ Z.succ (Z.log2 value))
            by (assert (Hsucc : 0 <= Z.succ (Z.log2 value)) by lia;
                symmetry; exact (Z.pow_succ_r 2 (Z.succ (Z.log2 value)) Hsucc)).
          lia. }
    rewrite Hlogodd.
    replace (Z.succ (Z.log2 value) + 1) with ((Z.log2 value + 1) + 1) by lia.
    assert (Hlog : 0 <= Z.log2 value).
    { apply Z.log2_nonneg. }
    assert (Hsplit :
      ZInterval 0 ((Z.log2 value + 1) + 1) =
      0 :: map Z.succ (ZInterval 0 (Z.log2 value + 1))).
    { apply ZInterval_zero_split_first__evaluation_recurrence. lia. }
    rewrite Hsplit.
    cbn [map fold_right].
    rewrite testbit_double_one__evaluation_recurrence.
    replace (if true then 1 else 0) with 1 by reflexivity.
    fold sum.
    assert (Htail :
      fold_right Z.add 0
        (map (fun bit : Z => if Z.testbit (2 * value + 1) bit then 1 else 0)
             (map Z.succ (ZInterval 0 (Z.log2 value + 1)))) =
      fold_right Z.add 0
        (map (fun bit : Z => if Z.testbit value bit then 1 else 0)
             (ZInterval 0 (Z.log2 value + 1)))).
    { rewrite map_map.
      apply sum_map_ext__evaluation_recurrence.
      intros bit HbitRange.
      assert (HbitNonneg : 0 <= bit).
      { apply ZInterval_member_bounds__evaluation_recurrence in HbitRange; lia. }
      assert (Hbit : Z.testbit (2 * value + 1) (Z.succ bit) = Z.testbit value bit).
      { pose proof (Z.testbit_succ_r value true bit HbitNonneg) as Htest.
        destruct value; simpl in *; try lia. exact Htest. }
      rewrite Hbit. reflexivity. }
    rewrite Htail. ring.
Qed.
Lemma BinaryWeight_shift_two__evaluation_recurrence :
  forall carry extra, 0 <= carry -> 0 <= extra ->
    BinaryWeight (carry + 2 * extra) =
    (if Z.even carry then 0 else 1) + BinaryWeight (carry / 2 + extra).
Proof.
  intros carry extra Hcarry Hextra.
  destruct (Z.even carry) eqn:Heven.
  - replace (if Z.even carry then 0 else 1) with 0 by (rewrite Heven; reflexivity).
    destruct (proj1 (Z.even_spec carry) Heven) as [quotient Hquotient].
    assert (Hquotient_nonneg : 0 <= quotient) by lia.
    subst carry.
    assert (Hdivide : (2 * quotient) / 2 = quotient).
    { replace (2 * quotient) with (quotient * 2) by ring.
      assert (Htwo : (2 : Z) <> 0) by lia.
      exact (Z.div_mul quotient 2 Htwo). }
    replace (2 * quotient + 2 * extra) with (2 * (quotient + extra)) by ring.
    rewrite BinaryWeight_double__evaluation_recurrence by lia.
    rewrite Hdivide. lia.
  - replace (if Z.even carry then 0 else 1) with 1 by (rewrite Heven; reflexivity).
    assert (Htwo : (2 : Z) <> 0) by lia.
    assert (Hpositive_two : 0 < 2) by lia.
    assert (Hdecomposition := Z.div_mod carry 2 Htwo).
    assert (Hbounds := Z.mod_pos_bound carry 2 Hpositive_two).
    assert (Hremainder : carry mod 2 = 1).
    { destruct (Z.eq_dec (carry mod 2) 0) as [Hremainder | Hremainder].
      - exfalso.
        assert (HevenWitness : Z.Even carry).
        { exists (carry / 2).
          rewrite Hremainder in Hdecomposition. lia. }
        assert (HevenTrue := proj2 (Z.even_spec carry) HevenWitness).
        rewrite Heven in HevenTrue. discriminate.
      - lia. }
    assert (Hcarry_decomposition : carry = 2 * (carry / 2) + 1).
    { rewrite Hremainder in Hdecomposition. lia. }
    set (quotient := carry / 2) in *.
    assert (Hquotient_nonneg : 0 <= quotient) by lia.
    replace (carry + 2 * extra) with (2 * (quotient + extra) + 1)
      by (rewrite Hcarry_decomposition; ring).
    rewrite BinaryWeight_double_plus_one__evaluation_recurrence by lia.
    replace (carry / 2 + extra) with (quotient + extra) by reflexivity.
    lia.
Qed.
Lemma BinaryWeight_decompose__evaluation_recurrence :
  forall carry point, 0 <= carry ->
    point ^ BinaryWeight carry =
    (if Z.even carry then 1 else point) * point ^ BinaryWeight (carry / 2).
Proof.
  intros carry point Hcarry.
  assert (Hshift := BinaryWeight_shift_two__evaluation_recurrence carry 0 Hcarry ltac:(lia)).
  replace (carry + 2 * 0) with carry in Hshift by ring.
  replace (carry / 2 + 0) with (carry / 2) in Hshift by ring.
  destruct (Z.even carry) eqn:Heven.
  - replace (if Z.even carry then 0 else 1) with 0 in Hshift by (rewrite Heven; reflexivity).
    replace (if Z.even carry then 1 else point) with 1 by (rewrite Heven; reflexivity).
    rewrite Hshift.
    replace (0 + BinaryWeight (carry / 2)) with (BinaryWeight (carry / 2)) by lia.
    ring.
  - replace (if Z.even carry then 0 else 1) with 1 in Hshift by (rewrite Heven; reflexivity).
    replace (if Z.even carry then 1 else point) with point by (rewrite Heven; reflexivity).
    rewrite Hshift.
    replace (1 + BinaryWeight (carry / 2)) with (Z.succ (BinaryWeight (carry / 2))) by lia.
    rewrite Z.pow_succ_r by apply BinaryWeight_nonneg__evaluation_recurrence.
    reflexivity.
Qed.
Lemma SequenceModulus_nonzero__evaluation_recurrence :
  SequenceModulus <> 0.
Proof.
  unfold SequenceModulus. lia.
Qed.
Lemma mul_mod_right__evaluation_recurrence :
  forall value factor : Z,
    (value * (factor mod SequenceModulus)) mod SequenceModulus =
    (value * factor) mod SequenceModulus.
Proof.
  intros value factor.
  assert (Hmod : SequenceModulus <> 0) by apply SequenceModulus_nonzero__evaluation_recurrence.
  rewrite Z.mul_mod by exact Hmod.
  rewrite Z.mod_mod by exact Hmod.
  rewrite <- Z.mul_mod by exact Hmod.
  reflexivity.
Qed.
Lemma fold_mod_map_ext__evaluation_recurrence :
  forall {A : Type} (items : list A) (left right : A -> Z),
    (forall item, In item items -> left item mod SequenceModulus = right item mod SequenceModulus) ->
    (fold_right Z.add 0 (map left items)) mod SequenceModulus =
    (fold_right Z.add 0 (map right items)) mod SequenceModulus.
Proof.
  intros A items; induction items as [| item items IH]; intros left right Hext.
  - reflexivity.
  - assert (Hhead : left item mod SequenceModulus = right item mod SequenceModulus)
      by (apply Hext; left; reflexivity).
    assert (Htail :
      (fold_right Z.add 0 (map left items)) mod SequenceModulus =
      (fold_right Z.add 0 (map right items)) mod SequenceModulus).
    { apply IH. intros item' Hin'. apply Hext. right. exact Hin'. }
    simpl.
    replace ((left item + fold_right Z.add 0 (map left items)) mod SequenceModulus)
      with ((left item mod SequenceModulus +
             fold_right Z.add 0 (map left items) mod SequenceModulus) mod SequenceModulus)
      by (symmetry; apply Z.add_mod; apply SequenceModulus_nonzero__evaluation_recurrence).
    replace ((right item + fold_right Z.add 0 (map right items)) mod SequenceModulus)
      with ((right item mod SequenceModulus +
             fold_right Z.add 0 (map right items) mod SequenceModulus) mod SequenceModulus)
      by (symmetry; apply Z.add_mod; apply SequenceModulus_nonzero__evaluation_recurrence).
    rewrite Hhead, Htail. reflexivity.
Qed.
Lemma BinaryWeight_shift_two_power__evaluation_recurrence :
  forall carry extra point, 0 <= carry -> 0 <= extra ->
    point ^ BinaryWeight (carry + 2 * extra) =
    (if Z.even carry then 1 else point) * point ^ BinaryWeight (carry / 2 + extra).
Proof.
  intros carry extra point Hcarry Hextra.
  assert (Hshift := BinaryWeight_shift_two__evaluation_recurrence carry extra Hcarry Hextra).
  destruct (Z.even carry) eqn:Heven.
  - replace (if Z.even carry then 0 else 1) with 0 in Hshift by (rewrite Heven; reflexivity).
    replace (if Z.even carry then 1 else point) with 1 by (rewrite Heven; reflexivity).
    rewrite Hshift.
    replace (0 + BinaryWeight (carry / 2 + extra)) with (BinaryWeight (carry / 2 + extra)) by lia.
    ring.
  - replace (if Z.even carry then 0 else 1) with 1 in Hshift by (rewrite Heven; reflexivity).
    replace (if Z.even carry then 1 else point) with point by (rewrite Heven; reflexivity).
    rewrite Hshift.
    assert (Hweight : 0 <= BinaryWeight (carry / 2 + extra))
      by apply BinaryWeight_nonneg__evaluation_recurrence.
    replace (1 + BinaryWeight (carry / 2 + extra)) with (Z.succ (BinaryWeight (carry / 2 + extra))) by lia.
    rewrite Z.pow_succ_r by exact Hweight.
    reflexivity.
Qed.
Lemma sum_map_app__evaluation_recurrence :
  forall {A : Type} (items rest : list A) (weight : A -> Z),
    sum (map weight (items ++ rest)) = sum (map weight items) + sum (map weight rest).
Proof.
  intros A items rest weight.
  rewrite map_app, sum_app. reflexivity.
Qed.
Lemma sum_map_flat_map__evaluation_recurrence :
  forall {A B : Type} (items : list A) (groups : A -> list B) (weight : B -> Z),
    sum (map weight (flat_map groups items)) =
    sum (flat_map (fun item => map weight (groups item)) items).
Proof.
  intros A B items; induction items as [| item items IH]; intros groups weight; simpl.
  - reflexivity.
  - assert (Hleft := sum_map_app__evaluation_recurrence
        (groups item) (flat_map groups items) weight).
    assert (Hright := sum_app
        (map weight (groups item))
        (flat_map (fun item => map weight (groups item)) items)).
    rewrite Hleft, Hright.
    rewrite IH. reflexivity.
Qed.
Lemma sum_map_map__evaluation_recurrence :
  forall {A B : Type} (items : list A) (head : A -> B) (weight : B -> Z),
    sum (map weight (map head items)) =
    sum (map (fun item => weight (head item)) items).
Proof.
  intros A B items; induction items as [| item items IH]; intros head weight; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.
Lemma ExponentSequences_forall__evaluation_recurrence :
  forall (length : nat) (available : list Z) (property : Z -> Prop),
    Forall property available ->
    forall sequence, In sequence (ExponentSequences length available) -> Forall property sequence.
Proof.
  intros length; induction length as [| length IH]; intros available property Hall sequence Hin.
  - simpl in Hin. destruct Hin as [Hnil | Hfalse]; [subst | contradiction]. constructor.
  - simpl in Hin.
    apply in_flat_map in Hin.
    destruct Hin as [exponent [Hexponent HinMapped]].
    apply in_map_iff in HinMapped.
    destruct HinMapped as [rest [Hsequence Hrest]].
    subst sequence.
    constructor.
    + exact ((proj1 (Forall_forall property available)) Hall exponent Hexponent).
    + apply IH with (available := available) (property := property); assumption.
Qed.
Lemma ZInterval_zero_one__evaluation_recurrence :
  ZInterval 0 (Z.of_nat (S O)) = [0].
Proof.
  unfold ZInterval. simpl. reflexivity.
Qed.
Lemma raw_mixed_recurrence__evaluation_recurrence :
  forall (term : list Z -> Z -> Z) (current : Z) (tailAvailable : list Z)
    (free fixed : nat) (carry currentWeight : Z),
    (forall flexible fixedSequence,
      term (current :: flexible ++ fixedSequence) carry =
      currentWeight * term (flexible ++ fixedSequence) (carry + 1)) ->
    (forall exponent flexible fixedSequence,
      In exponent tailAvailable ->
      term (exponent :: flexible ++ fixedSequence) carry =
      term (flexible ++ exponent :: fixedSequence) carry) ->
    sum (map (fun fixedSequence =>
          sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
            (ExponentSequences (S free) (current :: tailAvailable))))
          (ExponentSequences fixed tailAvailable)) =
    currentWeight *
      sum (map (fun fixedSequence =>
            sum (map (fun flexible => term (flexible ++ fixedSequence) (carry + 1))
              (ExponentSequences free (current :: tailAvailable))))
            (ExponentSequences fixed tailAvailable)) +
      sum (map (fun fixedSequence =>
            sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
              (ExponentSequences free (current :: tailAvailable))))
            (ExponentSequences (S fixed) tailAvailable)).
Proof.
  intros term current tailAvailable free fixed carry currentWeight Hcurrent Hinsert.
  set (flexibleSequences := ExponentSequences free (current :: tailAvailable)).
  assert (Hpoint : forall fixedSequence,
    sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
      (ExponentSequences (S free) (current :: tailAvailable))) =
    currentWeight *
      sum (map (fun flexible => term (flexible ++ fixedSequence) (carry + 1))
        flexibleSequences) +
    sum (flat_map (fun exponent =>
          map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
            flexibleSequences) tailAvailable)).
  { intro fixedSequence.
    simpl.
    fold flexibleSequences.
    replace (sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
      (map (cons current) flexibleSequences ++
       flat_map (fun exponent => map (cons exponent) flexibleSequences) tailAvailable)))
      with (sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
              (map (cons current) flexibleSequences)) +
            sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
              (flat_map (fun exponent => map (cons exponent) flexibleSequences) tailAvailable)))
      by (symmetry; apply sum_map_app__evaluation_recurrence).
    replace (sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
              (map (cons current) flexibleSequences)))
      with (currentWeight *
            sum (map (fun flexible => term (flexible ++ fixedSequence) (carry + 1))
              flexibleSequences))
      by (symmetry;
          rewrite map_map;
          rewrite (sum_map_ext__evaluation_recurrence flexibleSequences
            (fun flexible => term ((current :: flexible) ++ fixedSequence) carry)
            (fun flexible => currentWeight * term (flexible ++ fixedSequence) (carry + 1)))
            by (intro flexible; intro Hin; simpl; apply Hcurrent);
          symmetry; apply sum_map_mul_left__evaluation_recurrence).
    assert (Hflatten :
      sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
        (flat_map (fun exponent => map (cons exponent) flexibleSequences) tailAvailable)) =
      sum (flat_map (fun exponent =>
        map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
          flexibleSequences) tailAvailable)).
    { rewrite (sum_map_flat_map__evaluation_recurrence tailAvailable
        (fun exponent => map (cons exponent) flexibleSequences)
        (fun flexible => term (flexible ++ fixedSequence) carry)).
      assert (Hleft :=
        sum_flat_map_add__evaluation_recurrence tailAvailable
          (fun exponent => map (fun flexible => term (flexible ++ fixedSequence) carry)
            (map (cons exponent) flexibleSequences))).
      assert (Hright :=
        sum_flat_map_add__evaluation_recurrence tailAvailable
          (fun exponent => map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
            flexibleSequences)).
      rewrite Hleft, Hright.
      apply sum_map_ext__evaluation_recurrence.
      intro exponent; intro Hexp.
      assert (Hmap_cons : forall (flexibles : list (list Z)),
        map (fun flexible => term (flexible ++ fixedSequence) carry)
          (map (cons exponent) flexibles) =
        map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
          flexibles).
      { intro flexibles.
        elim flexibles using Lists.List.list_ind.
        - reflexivity.
        - intros flexible restFlex IHmap. simpl.
          assert (Hone := Hinsert exponent flexible fixedSequence Hexp).
          simpl in Hone. rewrite Hone. rewrite IHmap. reflexivity. }
      rewrite Hmap_cons. reflexivity. }
    rewrite Hflatten.
    reflexivity. }
  set (fixedSequences := ExponentSequences fixed tailAvailable).
  assert (Houter :
    sum (map (fun fixedSequence =>
          sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
            (ExponentSequences (S free) (current :: tailAvailable))))
        fixedSequences) =
    sum (map (fun fixedSequence =>
        currentWeight *
          sum (map (fun flexible => term (flexible ++ fixedSequence) (carry + 1))
            flexibleSequences) +
        sum (flat_map (fun exponent =>
              map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                flexibleSequences) tailAvailable))
        fixedSequences)).
  { apply sum_map_ext__evaluation_recurrence.
    intro fixedSequence; intro Hfixed. apply Hpoint. }
  assert (Hsplit :
    sum (map (fun fixedSequence =>
        currentWeight *
          sum (map (fun flexible => term (flexible ++ fixedSequence) (carry + 1))
            flexibleSequences) +
        sum (flat_map (fun exponent =>
              map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                flexibleSequences) tailAvailable))
        fixedSequences) =
    sum (map (fun fixedSequence =>
          currentWeight *
            sum (map (fun flexible => term (flexible ++ fixedSequence) (carry + 1))
              flexibleSequences)) fixedSequences) +
     sum (map (fun fixedSequence =>
          sum (flat_map (fun exponent =>
                map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                  flexibleSequences) tailAvailable)) fixedSequences)).
  { apply sum_map_add__evaluation_recurrence. }
  assert (Hfactor :
    sum (map (fun fixedSequence =>
          currentWeight *
            sum (map (fun flexible => term (flexible ++ fixedSequence) (carry + 1))
              flexibleSequences)) fixedSequences) =
    currentWeight *
     sum (map (fun fixedSequence =>
        sum (map (fun flexible => term (flexible ++ fixedSequence) (carry + 1))
          flexibleSequences)) fixedSequences)).
  { symmetry. apply sum_map_mul_left__evaluation_recurrence. }
  assert (Htail :
    sum (map (fun fixedSequence =>
          sum (flat_map (fun exponent =>
                map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                  flexibleSequences) tailAvailable)) fixedSequences) =
    sum (map (fun fixedSequence =>
          sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
            flexibleSequences))
        (ExponentSequences (S fixed) tailAvailable))).
  { simpl.
    fold fixedSequences.
    assert (HleftGrid :
      sum (map (fun fixedSequence =>
            sum (flat_map (fun exponent =>
                  map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                    flexibleSequences) tailAvailable)) fixedSequences) =
      sum (map (fun fixedSequence =>
            sum (map (fun exponent =>
                  sum (map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                    flexibleSequences)) tailAvailable)) fixedSequences)).
    { apply sum_map_ext__evaluation_recurrence.
      intro fixedSequence; intro Hfixed.
      exact (sum_flat_map_add__evaluation_recurrence tailAvailable
        (fun exponent => map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
          flexibleSequences)). }
    assert (HflatFixed :=
      sum_flat_map_add__evaluation_recurrence fixedSequences
        (fun fixedSequence => map (fun exponent =>
          sum (map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
            flexibleSequences)) tailAvailable)).
    assert (Hswap :=
      sum_flat_map_swap__evaluation_recurrence fixedSequences tailAvailable
        (fun fixedSequence exponent =>
          sum (map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
            flexibleSequences))).
    assert (HleftSwapped :
      sum (map (fun fixedSequence =>
            sum (flat_map (fun exponent =>
                  map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                    flexibleSequences) tailAvailable)) fixedSequences) =
      sum (flat_map (fun exponent =>
            map (fun fixedSequence =>
              sum (map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                flexibleSequences)) fixedSequences) tailAvailable)).
    { exact (eq_trans HleftGrid (eq_trans (eq_sym HflatFixed) Hswap)). }
    assert (HrightMapFlat :
      sum (map (fun fixedSequence =>
            sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
              flexibleSequences))
          (flat_map (fun exponent => map (cons exponent) fixedSequences) tailAvailable)) =
      sum (flat_map (fun exponent =>
            map (fun fixedSequence =>
              sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
                flexibleSequences)) (map (cons exponent) fixedSequences)) tailAvailable)).
    { exact (sum_map_flat_map__evaluation_recurrence tailAvailable
        (fun exponent => map (cons exponent) fixedSequences)
        (fun fixedSequence =>
          sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
            flexibleSequences))). }
    assert (HperExp : forall exponent, In exponent tailAvailable ->
      sum (map (fun fixedSequence =>
            sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
              flexibleSequences)) (map (cons exponent) fixedSequences)) =
      sum (map (fun fixedSequence =>
            sum (map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
              flexibleSequences)) fixedSequences)).
    { intro exponent; intro Hexp.
      rewrite (sum_map_map__evaluation_recurrence fixedSequences (cons exponent)
        (fun fixedSequence =>
          sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
            flexibleSequences))).
      apply sum_map_ext__evaluation_recurrence.
      intro fixedSequence; intro Hfixed. reflexivity. }
    assert (HflatExponent :
      sum (flat_map (fun exponent =>
            map (fun fixedSequence =>
              sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
                flexibleSequences)) (map (cons exponent) fixedSequences)) tailAvailable) =
      sum (map (fun exponent =>
            sum (map (fun fixedSequence =>
              sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
                flexibleSequences)) (map (cons exponent) fixedSequences))) tailAvailable)).
    { exact (sum_flat_map_add__evaluation_recurrence tailAvailable
        (fun exponent => map (fun fixedSequence =>
          sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
            flexibleSequences)) (map (cons exponent) fixedSequences))). }
    assert (HflatExponent' :
      sum (flat_map (fun exponent =>
            map (fun fixedSequence =>
              sum (map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                flexibleSequences)) fixedSequences) tailAvailable) =
      sum (map (fun exponent =>
            sum (map (fun fixedSequence =>
              sum (map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                flexibleSequences)) fixedSequences)) tailAvailable)).
    { exact (sum_flat_map_add__evaluation_recurrence tailAvailable
        (fun exponent => map (fun fixedSequence =>
          sum (map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
            flexibleSequences)) fixedSequences)). }
    assert (HsumsExponent :
      sum (map (fun exponent =>
            sum (map (fun fixedSequence =>
              sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
                flexibleSequences)) (map (cons exponent) fixedSequences))) tailAvailable) =
      sum (map (fun exponent =>
            sum (map (fun fixedSequence =>
              sum (map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                flexibleSequences)) fixedSequences)) tailAvailable)).
    { apply sum_map_ext__evaluation_recurrence.
      intro exponent; intro Hexp. exact (HperExp exponent Hexp). }
    assert (HrightSwapped :
      sum (map (fun fixedSequence =>
            sum (map (fun flexible => term (flexible ++ fixedSequence) carry)
              flexibleSequences))
          (flat_map (fun exponent => map (cons exponent) fixedSequences) tailAvailable)) =
      sum (flat_map (fun exponent =>
            map (fun fixedSequence =>
              sum (map (fun flexible => term (flexible ++ exponent :: fixedSequence) carry)
                flexibleSequences)) fixedSequences) tailAvailable)).
    { exact (eq_trans HrightMapFlat
        (eq_trans HflatExponent (eq_trans HsumsExponent (eq_sym HflatExponent')))). }
    rewrite HleftSwapped, HrightSwapped. reflexivity. }
  rewrite Houter.
  rewrite Hsplit.
  rewrite Hfactor.
  fold flexibleSequences.
  fold fixedSequences.
  rewrite Htail.
  reflexivity.
Qed.
Lemma Z_to_nat_succ__evaluation_recurrence :
  forall value, 0 <= value -> Z.to_nat (Z.succ value) = S (Z.to_nat value).
Proof.
  intros value Hvalue.
  replace (Z.succ value) with (value + 1) by lia.
  rewrite Z2Nat.inj_add by lia.
  replace (Z.to_nat 1) with 1%nat by reflexivity.
  rewrite Nat.add_1_r. reflexivity.
Qed.
Lemma Binomial_zero_above__evaluation_recurrence :
  forall (total picked : nat), Nat.lt total picked -> Binomial total picked = 0.
Proof.
  intro total; induction total as [| total IH]; intros picked Htoo; destruct picked as [| picked].
  - lia.
  - simpl. reflexivity.
  - lia.
  - simpl.
    assert (Hfirst : Binomial total picked = 0) by (apply IH; lia).
    assert (Hsecond : Binomial total (S picked) = 0) by (apply IH; lia).
    rewrite Hfirst, Hsecond. reflexivity.
Qed.
Lemma SequenceEvaluation_count_succ__evaluation_recurrence :
  forall count last point weights exponent used carry,
    SequenceEvaluation (count - 1) last point weights exponent used carry =
    SequenceEvaluation count last point weights exponent (used + 1) carry.
Proof.
  intros count last point weights exponent used carry.
  unfold SequenceEvaluation.
  replace (count - 1 - used) with (count - (used + 1)) by lia.
  reflexivity.
Qed.
Lemma Z_to_nat_of_nat__evaluation_recurrence :
  forall value : nat, Z.to_nat (Z.of_nat value) = value.
Proof.
  intro value. apply Nat2Z.id.
Qed.
Lemma Z_of_nat_succ_sub_one__evaluation_recurrence :
  forall value : nat, Z.of_nat (S value) - 1 = Z.of_nat value.
Proof.
  intro value. rewrite Nat2Z.inj_succ. unfold Z.succ. lia.
Qed.
Lemma binomial_interval_pascal__evaluation_recurrence :
  forall (free : nat) (target firstTerm secondTerm : Z -> Z),
    target 0 = secondTerm 0 ->
    (forall take, In take (ZInterval 0 (Z.of_nat free + 1)) ->
      target (Z.succ take) = firstTerm take + secondTerm (Z.succ take)) ->
    secondTerm (Z.succ (Z.of_nat free)) = 0 ->
    sum (map target (ZInterval 0 (Z.of_nat (S free) + 1))) =
    sum (map firstTerm (ZInterval 0 (Z.of_nat free + 1))) +
    sum (map secondTerm (ZInterval 0 (Z.of_nat free + 1))).
Proof.
  intros free target firstTerm secondTerm Hzero Hstep Hlast.
  assert (HofNatSucc : Z.of_nat (S free) = Z.of_nat free + 1) by
    (rewrite Nat2Z.inj_succ; unfold Z.succ; lia).
  assert (HtargetSplit :
    ZInterval 0 (Z.of_nat (S free) + 1) =
    0 :: map Z.succ (ZInterval 0 (Z.of_nat free + 1))).
  { rewrite HofNatSucc.
    apply ZInterval_zero_split_first__evaluation_recurrence.
    pose proof (Zle_0_nat free). lia. }
  assert (HsecondSplit :
    ZInterval 0 (Z.of_nat free + 1) =
    0 :: map Z.succ (ZInterval 0 (Z.of_nat free))).
  { apply ZInterval_zero_split_first__evaluation_recurrence.
    pose proof (Zle_0_nat free). lia. }
  assert (HsecondLast :
    ZInterval 0 (Z.of_nat free + 1) =
    ZInterval 0 (Z.of_nat free) ++ [Z.of_nat free]).
  { apply ZInterval_split_last__evaluation_recurrence.
    pose proof (Zle_0_nat free). lia. }
  rewrite HtargetSplit.
  simpl.
  rewrite sum_map_map__evaluation_recurrence.
  assert (HstepSum :
    sum (map (fun take => target (Z.succ take)) (ZInterval 0 (Z.of_nat free + 1))) =
    sum (map (fun take => firstTerm take + secondTerm (Z.succ take))
      (ZInterval 0 (Z.of_nat free + 1)))).
  { apply sum_map_ext__evaluation_recurrence.
    intro take; intro Hin. apply Hstep. exact Hin. }
  rewrite HstepSum.
  rewrite sum_map_add__evaluation_recurrence.
  assert (HsecondTail :
    sum (map (fun take => secondTerm (Z.succ take)) (ZInterval 0 (Z.of_nat free + 1))) =
    sum (map (fun take => secondTerm (Z.succ take)) (ZInterval 0 (Z.of_nat free)))).
  { rewrite HsecondLast.
    rewrite sum_map_app__evaluation_recurrence.
    simpl.
    rewrite Hlast.
    lia. }
  assert (HsecondAll :
    sum (map secondTerm (ZInterval 0 (Z.of_nat free + 1))) =
    secondTerm 0 +
    sum (map (fun take => secondTerm (Z.succ take)) (ZInterval 0 (Z.of_nat free)))).
  { rewrite HsecondSplit.
    simpl.
    rewrite sum_map_map__evaluation_recurrence.
    reflexivity. }
  rewrite HsecondTail, HsecondAll, Hzero.
  lia.
Qed.
Lemma choice_sum_prefix_full__evaluation_recurrence :
  forall count last point weights exponent used carry,
    0 <= count - used -> 0 <= carry -> 0 <= exponent -> exponent <= last ->
    ChoiceSumPrefix count last point weights exponent used carry
      (count - used + 1) =
    SequenceEvaluation count last point weights exponent used carry.
Proof.
  intros count last point weights exponent used carry Hnonneg Hcarry Hexponent Hlast.
  pose (RawTerm := fun (indices : list Z) (carryValue : Z) =>
    SequenceWeight weights indices *
    point ^ BinaryWeight (carryValue + ExponentSumFrom exponent indices)).
  pose (Mixed := fun (free fixed : nat) (carryValue : Z) =>
    sum (map (fun fixedSequence =>
          sum (map (fun flexible => RawTerm (flexible ++ fixedSequence) carryValue)
            (ExponentSequences free (exponent :: ZInterval (exponent + 1) (last + 1)))))
        (ExponentSequences fixed (ZInterval (exponent + 1) (last + 1))))).
  pose (Formula := fun (free : nat) (totalCount : Z) (carryValue : Z) =>
    fold_right Z.add 0
      (map (fun take =>
        Binomial free (Z.to_nat take) *
        (Znth exponent weights 0 ^ take) *
        (if Z.even (carryValue + take) then 1 else point) *
        SequenceEvaluation totalCount last point weights
          (exponent + 1) (used + take) ((carryValue + take) / 2))
        (ZInterval 0 (Z.of_nat free + 1)))).
  assert (HmixedFormula :
    forall (free fixed : nat) (carryValue totalCount : Z),
      0 <= carryValue -> 0 <= totalCount - used ->
      Z.to_nat (totalCount - used) = (free + fixed)%nat ->
      Mixed free fixed carryValue mod SequenceModulus =
      Formula free totalCount carryValue mod SequenceModulus).
  { intro free; induction free as [| free IH]; intros fixed carryValue total HcarryValue Htotal Hlen.
    - unfold Mixed. simpl.
      assert (HavailableLt :
        Forall (fun value => exponent < value) (ZInterval (exponent + 1) (last + 1))).
      { apply Forall_forall; intro value; intro Hin.
        pose proof (ZInterval_member_bounds__evaluation_recurrence
          (exponent + 1) (last + 1) value ltac:(lia) Hin) as Hbounds. lia. }
      assert (HavailableLe :
        Forall (fun value => exponent + 1 <= value) (ZInterval (exponent + 1) (last + 1))).
      { apply ZInterval_forall_lower__evaluation_recurrence. lia. }
      set (TailTerm := fun indices =>
        SequenceWeight weights indices *
        point ^ BinaryWeight (carryValue / 2 + ExponentSumFrom (exponent + 1) indices)).
      assert (Hpointwise : forall indices,
        In indices (ExponentSequences fixed (ZInterval (exponent + 1) (last + 1))) ->
        RawTerm indices carryValue =
        (if Z.even carryValue then 1 else point) * TailTerm indices).
      { intro indices; intro Hin.
        pose proof (ExponentSequences_forall__evaluation_recurrence fixed
          (ZInterval (exponent + 1) (last + 1)) (fun value => exponent < value)
          HavailableLt indices Hin) as HindicesForall.
        pose proof (ExponentSequences_forall__evaluation_recurrence fixed
          (ZInterval (exponent + 1) (last + 1)) (fun value => exponent + 1 <= value)
          HavailableLe indices Hin) as HtailForall.
        unfold RawTerm, TailTerm.
        assert (Hsum := ExponentSumFrom_shift__evaluation_recurrence exponent indices HindicesForall).
        assert (Hextra := ExponentSumFrom_nonneg__evaluation_recurrence
          (exponent + 1) indices HtailForall).
        rewrite Hsum.
        assert (Hpow := BinaryWeight_shift_two_power__evaluation_recurrence carryValue
          (ExponentSumFrom (exponent + 1) indices) point HcarryValue Hextra).
        rewrite Hpow. ring. }
      assert (Hsum :
        sum (map (fun indices => RawTerm indices carryValue)
          (ExponentSequences fixed (ZInterval (exponent + 1) (last + 1)))) =
        (if Z.even carryValue then 1 else point) *
        sum (map TailTerm (ExponentSequences fixed (ZInterval (exponent + 1) (last + 1))))).
      { assert (Hmap :
          sum (map (fun indices => RawTerm indices carryValue)
            (ExponentSequences fixed (ZInterval (exponent + 1) (last + 1)))) =
          sum (map (fun indices =>
            (if Z.even carryValue then 1 else point) * TailTerm indices)
            (ExponentSequences fixed (ZInterval (exponent + 1) (last + 1))))).
        { apply sum_map_ext__evaluation_recurrence.
          intro indices; intro Hin. apply Hpointwise. exact Hin. }
        assert (Hmul :
          sum (map (fun indices =>
            (if Z.even carryValue then 1 else point) * TailTerm indices)
            (ExponentSequences fixed (ZInterval (exponent + 1) (last + 1)))) =
          (if Z.even carryValue then 1 else point) *
          sum (map TailTerm (ExponentSequences fixed (ZInterval (exponent + 1) (last + 1))))).
        { symmetry. apply sum_map_mul_left__evaluation_recurrence. }
        exact (eq_trans Hmap Hmul). }
      assert (Hsequence :
        SequenceEvaluation total last point weights (exponent + 1) used (carryValue / 2) =
        (sum (map TailTerm (ExponentSequences fixed (ZInterval (exponent + 1) (last + 1)))))
          mod SequenceModulus).
      { unfold SequenceEvaluation, TailTerm. rewrite Hlen. reflexivity. }
      unfold Formula.
      assert (Hinterval : ZInterval 0 (Z.of_nat 0 + 1) = [0]) by
        (unfold ZInterval; simpl; reflexivity).
      rewrite Hinterval.
      simpl.
      rewrite !Z.add_0_r.
      assert (HaddZero :
        sum (map (fun indices => RawTerm indices carryValue + 0)
          (ExponentSequences fixed (ZInterval (exponent + 1) (last + 1)))) =
        sum (map (fun indices => RawTerm indices carryValue)
          (ExponentSequences fixed (ZInterval (exponent + 1) (last + 1))))).
      { apply sum_map_ext__evaluation_recurrence.
        intro indices; intro Hin. lia. }
      rewrite HaddZero.
      rewrite Hsequence.
      rewrite Hsum.
      assert (Hmatch :
        match (if Z.even carryValue then 1 else point) with
        | 0 => 0
        | Z.pos y' => Z.pos y'
        | Z.neg y' => Z.neg y'
        end = (if Z.even carryValue then 1 else point)) by
        (destruct (if Z.even carryValue then 1 else point); reflexivity).
      rewrite Hmatch.
      symmetry; apply mul_mod_right__evaluation_recurrence.
    - assert (HlenZ : total - used = Z.of_nat (S free + fixed)).
      { symmetry.
        rewrite <- Hlen.
        apply Z2Nat.id.
        exact Htotal. }
      assert (HnatSucc : (S free + fixed)%nat = S (free + fixed)%nat) by lia.
      assert (HlenZSucc : total - used = Z.of_nat (S (free + fixed)%nat)).
      { rewrite HlenZ. rewrite HnatSucc. reflexivity. }
      assert (HsubZ : total - 1 - used = Z.of_nat (free + fixed)).
      { assert (Har : total - 1 - used = (total - used) - 1) by lia.
        rewrite Har.
        rewrite HlenZSucc.
        apply Z_of_nat_succ_sub_one__evaluation_recurrence. }
      assert (HnonnegPrev : 0 <= total - 1 - used).
      { rewrite HsubZ. pose proof (Zle_0_nat (free + fixed)); lia. }
      assert (HlenPrev : Z.to_nat (total - 1 - used) = (free + fixed)%nat).
      { rewrite HsubZ. apply Z_to_nat_of_nat__evaluation_recurrence. }
      assert (HlenInsert : Z.to_nat (total - used) = (free + S fixed)%nat).
      { rewrite Hlen. lia. }
      assert (HrecRaw :
        Mixed (S free) fixed carryValue =
        Znth exponent weights 0 * Mixed free fixed (carryValue + 1) +
        Mixed free (S fixed) carryValue).
      { unfold Mixed.
        apply raw_mixed_recurrence__evaluation_recurrence
          with (term := RawTerm) (current := exponent)
            (tailAvailable := ZInterval (exponent + 1) (last + 1))
            (free := free) (fixed := fixed) (carry := carryValue)
            (currentWeight := Znth exponent weights 0).
        - intros flexible fixedSequence.
          unfold RawTerm.
          apply raw_sequence_current_step__evaluation_recurrence.
        - intros exponentValue flexible fixedSequence HexponentValue.
          unfold RawTerm.
          apply raw_sequence_insert_fixed__evaluation_recurrence. }
      assert (HformulaPascal :
        Formula (S free) total carryValue =
        Znth exponent weights 0 * Formula free (total - 1) (carryValue + 1) +
        Formula free total carryValue).
      { unfold Formula.
        set (Target := fun take : Z =>
          Binomial (S free) (Z.to_nat take) *
          (Znth exponent weights 0 ^ take) *
          (if Z.even (carryValue + take) then 1 else point) *
          SequenceEvaluation total last point weights
            (exponent + 1) (used + take) ((carryValue + take) / 2)).
        set (FirstBase := fun take : Z =>
          Binomial free (Z.to_nat take) *
          (Znth exponent weights 0 ^ take) *
          (if Z.even (carryValue + 1 + take) then 1 else point) *
          SequenceEvaluation (total - 1) last point weights
            (exponent + 1) (used + take) ((carryValue + 1 + take) / 2)).
        set (FirstTerm := fun take : Z => Znth exponent weights 0 * FirstBase take).
        set (SecondTerm := fun take : Z =>
          Binomial free (Z.to_nat take) *
          (Znth exponent weights 0 ^ take) *
          (if Z.even (carryValue + take) then 1 else point) *
          SequenceEvaluation total last point weights
            (exponent + 1) (used + take) ((carryValue + take) / 2)).
        change (sum (map Target (ZInterval 0 (Z.of_nat (S free) + 1))) =
          Znth exponent weights 0 * sum (map FirstBase (ZInterval 0 (Z.of_nat free + 1))) +
          sum (map SecondTerm (ZInterval 0 (Z.of_nat free + 1)))).
        rewrite (sum_map_mul_left__evaluation_recurrence
          (Znth exponent weights 0) (ZInterval 0 (Z.of_nat free + 1)) FirstBase).
        change (sum (map Target (ZInterval 0 (Z.of_nat (S free) + 1))) =
          sum (map FirstTerm (ZInterval 0 (Z.of_nat free + 1))) +
          sum (map SecondTerm (ZInterval 0 (Z.of_nat free + 1)))).
        apply binomial_interval_pascal__evaluation_recurrence.
        - unfold Target, SecondTerm.
          assert (HbinomS : Binomial (S free) (Z.to_nat 0) = 1) by
            (destruct free; reflexivity).
          assert (HbinomF : Binomial free (Z.to_nat 0) = 1) by
            (destruct free; reflexivity).
          rewrite HbinomS, HbinomF.
          rewrite Z.pow_0_r.
          rewrite !Z.add_0_r.
          reflexivity.
        - intro take; intro Htake.
          pose proof (ZInterval_member_bounds__evaluation_recurrence
            0 (Z.of_nat free + 1) take ltac:(pose proof (Zle_0_nat free); lia) Htake) as Hbounds.
          destruct Hbounds as [HtakeNonneg HtakeLt].
          assert (HtoSucc : Z.to_nat (Z.succ take) = S (Z.to_nat take)) by
            (apply Z_to_nat_succ__evaluation_recurrence; exact HtakeNonneg).
          assert (HpowSucc :
            Znth exponent weights 0 ^ Z.succ take =
            Znth exponent weights 0 * Znth exponent weights 0 ^ take) by
            (rewrite Z.pow_succ_r by exact HtakeNonneg; ring).
          assert (HcarryArg : carryValue + 1 + take = carryValue + Z.succ take) by
            (unfold Z.succ; lia).
          assert (HusedArg : used + take + 1 = used + Z.succ take) by
            (unfold Z.succ; lia).
          assert (Hsequence :
            SequenceEvaluation (total - 1) last point weights
              (exponent + 1) (used + take) ((carryValue + 1 + take) / 2) =
            SequenceEvaluation total last point weights
              (exponent + 1) (used + Z.succ take) ((carryValue + Z.succ take) / 2)).
          { pose proof (SequenceEvaluation_count_succ__evaluation_recurrence
              total last point weights (exponent + 1) (used + take)
              ((carryValue + 1 + take) / 2)) as Hcount.
            rewrite Hcount.
            rewrite HusedArg.
            rewrite HcarryArg.
            reflexivity. }
          unfold Target, FirstTerm, FirstBase, SecondTerm.
          rewrite HtoSucc.
          simpl (Binomial (S free) (S (Z.to_nat take))).
          rewrite HpowSucc.
          rewrite Hsequence.
          rewrite HcarryArg.
          ring.
        - unfold SecondTerm.
          assert (HtoLast : Z.to_nat (Z.succ (Z.of_nat free)) = S free).
          { pose proof (Zle_0_nat free) as HofNatNonneg.
            assert (Htmp := Z_to_nat_succ__evaluation_recurrence (Z.of_nat free) HofNatNonneg).
            assert (HofNat : Z.to_nat (Z.of_nat free) = free) by
              apply Z_to_nat_of_nat__evaluation_recurrence.
            exact (eq_trans Htmp (f_equal S HofNat)). }
          assert (Hbinom : Binomial free (Z.to_nat (Z.succ (Z.of_nat free))) = 0).
          { rewrite HtoLast.
            apply Binomial_zero_above__evaluation_recurrence.
            lia. }
          rewrite Hbinom.
          ring. }
      assert (HihCurrent :
        Mixed free fixed (carryValue + 1) mod SequenceModulus =
        Formula free (total - 1) (carryValue + 1) mod SequenceModulus) by
        (apply IH; [lia | exact HnonnegPrev | exact HlenPrev]).
      assert (HihInsert :
        Mixed free (S fixed) carryValue mod SequenceModulus =
        Formula free total carryValue mod SequenceModulus) by
        (apply IH; [exact HcarryValue | exact Htotal | exact HlenInsert]).
      assert (Hmul :
        (Znth exponent weights 0 * Mixed free fixed (carryValue + 1)) mod SequenceModulus =
        (Znth exponent weights 0 * Formula free (total - 1) (carryValue + 1)) mod SequenceModulus).
      { transitivity
          ((Znth exponent weights 0 *
            (Mixed free fixed (carryValue + 1) mod SequenceModulus)) mod SequenceModulus).
        - symmetry. apply mul_mod_right__evaluation_recurrence.
        - rewrite HihCurrent. apply mul_mod_right__evaluation_recurrence. }
      assert (Hsum :
        (Znth exponent weights 0 * Mixed free fixed (carryValue + 1) +
          Mixed free (S fixed) carryValue) mod SequenceModulus =
        (Znth exponent weights 0 * Formula free (total - 1) (carryValue + 1) +
          Formula free total carryValue) mod SequenceModulus).
      { transitivity
          (((Znth exponent weights 0 * Mixed free fixed (carryValue + 1)) mod SequenceModulus +
            Mixed free (S fixed) carryValue mod SequenceModulus) mod SequenceModulus).
        - exact (Z.add_mod
            (Znth exponent weights 0 * Mixed free fixed (carryValue + 1))
            (Mixed free (S fixed) carryValue) SequenceModulus
            (SequenceModulus_nonzero__evaluation_recurrence)).
        - rewrite Hmul, HihInsert.
          exact (eq_sym (Z.add_mod
            (Znth exponent weights 0 * Formula free (total - 1) (carryValue + 1))
            (Formula free total carryValue) SequenceModulus
            (SequenceModulus_nonzero__evaluation_recurrence))). }
      transitivity
        ((Znth exponent weights 0 * Mixed free fixed (carryValue + 1) +
          Mixed free (S fixed) carryValue) mod SequenceModulus).
      + rewrite HrecRaw. reflexivity.
      + transitivity
          ((Znth exponent weights 0 * Formula free (total - 1) (carryValue + 1) +
            Formula free total carryValue) mod SequenceModulus).
        * exact Hsum.
        * rewrite <- HformulaPascal. reflexivity. }
  assert (Havailable :
    ZInterval exponent (last + 1) =
    exponent :: ZInterval (exponent + 1) (last + 1)).
  { assert (Hsplit := ZInterval_split_first__evaluation_recurrence exponent last Hlast).
    assert (Hsucc := ZInterval_succ_map__evaluation_recurrence exponent last).
    exact (eq_trans Hsplit
      (f_equal (fun tail : list Z => exponent :: tail) (eq_sym Hsucc))). }
  assert (HmixedMain :
    Mixed (Z.to_nat (count - used)) 0%nat carry mod SequenceModulus =
    Formula (Z.to_nat (count - used)) count carry mod SequenceModulus) by
    (apply HmixedFormula; [exact Hcarry | exact Hnonneg | lia]).
  assert (HsequenceMixed :
    SequenceEvaluation count last point weights exponent used carry =
    Mixed (Z.to_nat (count - used)) 0%nat carry mod SequenceModulus).
  { unfold SequenceEvaluation, Mixed, RawTerm.
    rewrite Havailable.
    simpl.
    assert (Hinner :
      sum (map (fun flexible =>
        SequenceWeight weights (flexible ++ []) *
        point ^ BinaryWeight (carry + ExponentSumFrom exponent (flexible ++ [])))
        (ExponentSequences (Z.to_nat (count - used))
          (exponent :: ZInterval (exponent + 1) (last + 1)))) =
      sum (map (fun indices =>
        SequenceWeight weights indices *
        point ^ BinaryWeight (carry + ExponentSumFrom exponent indices))
        (ExponentSequences (Z.to_nat (count - used))
          (exponent :: ZInterval (exponent + 1) (last + 1))))).
    { apply sum_map_ext__evaluation_recurrence.
      intro indices; intro Hin.
      rewrite app_nil_r.
      reflexivity. }
    rewrite Hinner.
    rewrite Z.add_0_r.
    reflexivity. }
  assert (HofNatMain : Z.of_nat (Z.to_nat (count - used)) = count - used) by
    (apply Z2Nat.id; exact Hnonneg).
  assert (HformulaChoice :
    Formula (Z.to_nat (count - used)) count carry mod SequenceModulus =
    ChoiceSumPrefix count last point weights exponent used carry
      (count - used + 1)).
  { unfold Formula, ChoiceSumPrefix.
    rewrite HofNatMain.
    reflexivity. }
  symmetry.
  transitivity (Mixed (Z.to_nat (count - used)) 0%nat carry mod SequenceModulus).
  - exact HsequenceMixed.
  - transitivity (Formula (Z.to_nat (count - used)) count carry mod SequenceModulus).
    + exact HmixedMain.
    + exact HformulaChoice.
Qed.
Lemma Binomial_zero_column__coefficient_accumulation :
  forall total : nat, Binomial total 0 = 1.
Proof.
  intros total.
  destruct total; reflexivity.
Qed.
Lemma Znth_indep__coefficient_accumulation :
  forall {A : Type} (index : Z) (values : list A) (default default' : A),
    0 <= index -> index < Zlength values ->
    Znth index values default = Znth index values default'.
Proof.
  intros.
  unfold Znth.
  apply nth_indep.
  rewrite Zlength_correct in H0.
  lia.
Qed.
Lemma Znth_overflow__coefficient_accumulation :
  forall {A : Type} (index : Z) (values : list A) (default : A),
    Zlength values <= index ->
    Znth index values default = default.
Proof.
  intros.
  unfold Znth.
  apply nth_overflow.
  rewrite Zlength_correct in H.
  lia.
Qed.
Lemma TwoIndex_forces_row__coefficient_accumulation :
  forall (table : list (list Z)) (row : Z),
    0 <= row -> TwoIndex table row 0 = 1 -> row < Zlength table.
Proof.
  intros table row Hrow Hvalue.
  destruct (Z_lt_ge_dec row (Zlength table)) as [Hok | Hbad]; [exact Hok |].
  exfalso.
  unfold TwoIndex in Hvalue.
  rewrite (Znth_overflow__coefficient_accumulation row table []) in Hvalue by lia.
  rewrite (Znth_overflow__coefficient_accumulation 0 [] 0) in Hvalue by (rewrite Zlength_nil; lia).
  unfold Znth in Hvalue.
  simpl in Hvalue.
  lia.
Qed.
Lemma ThreeIndex_forces_depth__coefficient_accumulation :
  forall (table : list (list (list Z))) (depth row : Z),
    0 <= depth -> 0 <= row ->
    ThreeIndex table depth row 0 = 1 -> depth < Zlength table.
Proof.
  intros table depth row Hdepth Hrow Hvalue.
  destruct (Z_lt_ge_dec depth (Zlength table)) as [Hok | Hbad]; [exact Hok |].
  exfalso.
  unfold ThreeIndex, TwoIndex in Hvalue.
  rewrite (Znth_overflow__coefficient_accumulation depth table []) in Hvalue by lia.
  rewrite (Znth_overflow__coefficient_accumulation row [] (@nil Z)) in Hvalue by (rewrite Zlength_nil; lia).
  rewrite (Znth_overflow__coefficient_accumulation 0 [] 0) in Hvalue by (rewrite Zlength_nil; lia).
  unfold Znth in Hvalue.
  simpl in Hvalue.
  lia.
Qed.
Lemma ThreeIndex_forces_row__coefficient_accumulation :
  forall (table : list (list (list Z))) (depth row : Z),
    0 <= row ->
    ThreeIndex table depth row 0 = 1 -> row < Zlength (Znth depth table []).
Proof.
  intros table depth row Hrow Hvalue.
  destruct (Z_lt_ge_dec row (Zlength (Znth depth table []))) as [Hok | Hbad]; [exact Hok |].
  exfalso.
  unfold ThreeIndex, TwoIndex in Hvalue.
  rewrite (Znth_overflow__coefficient_accumulation row (Znth depth table []) []) in Hvalue by lia.
  rewrite (Znth_overflow__coefficient_accumulation 0 [] 0) in Hvalue by (rewrite Zlength_nil; lia).
  unfold Znth in Hvalue.
  simpl in Hvalue.
  lia.
Qed.
Lemma SequenceEvaluation_full__coefficient_accumulation :
  forall (count last_exponent point : Z) (weights : list Z) (exponent : Z),
    SequenceEvaluation count last_exponent point weights exponent count 0 = 1.
Proof.
  intros.
  unfold SequenceEvaluation.
  replace (count - count) with 0 by lia.
  simpl.
  unfold ExponentSumFrom, SequenceWeight, BinaryWeight, ZInterval, SequenceModulus.
  simpl.
  reflexivity.
Qed.
Lemma ZInterval_succ__coefficient_accumulation :
  forall (upper : Z), 0 <= upper ->
    ZInterval 0 (upper + 1) = ZInterval 0 upper ++ [upper].
Proof.
  intros upper Hupper.
  unfold ZInterval.
  replace (upper + 1 - 0) with (upper + 1) by lia.
  replace (upper - 0) with upper by lia.
  assert (Hnat : Z.to_nat (upper + 1) = S (Z.to_nat upper)) by lia.
  rewrite Hnat, seq_S, map_app.
  simpl.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.
Lemma fold_right_add_acc__coefficient_accumulation :
  forall (values : list Z) (accumulator : Z),
    fold_right Z.add accumulator values = fold_right Z.add 0 values + accumulator.
Proof.
  induction values as [|value values IH]; intros accumulator; simpl.
  - lia.
  - rewrite IH.
    lia.
Qed.
Lemma SequenceEvaluation_range__coefficient_accumulation :
  forall (count last_exponent point : Z) (weights : list Z) (exponent used carry : Z),
    0 <= SequenceEvaluation count last_exponent point weights exponent used carry <
    SequenceModulus.
Proof.
  intros.
  unfold SequenceEvaluation.
  apply Z.mod_pos_bound.
  unfold SequenceModulus.
  lia.
Qed.
Lemma add_mod_product__coefficient_accumulation :
  forall (summand binomial power evaluation : Z),
    (summand + binomial mod SequenceModulus * (power mod SequenceModulus) * evaluation)
      mod SequenceModulus =
    (summand + binomial * power * evaluation) mod SequenceModulus.
Proof.
  intros.
  assert (Hmodulus : SequenceModulus <> 0) by (unfold SequenceModulus; lia).
  assert (Hbp :
    ((binomial mod SequenceModulus * (power mod SequenceModulus)) mod SequenceModulus) =
    ((binomial * power) mod SequenceModulus)) by
    (transitivity ((binomial mod SequenceModulus * power) mod SequenceModulus);
     [apply Z.mul_mod_idemp_r; assumption | apply Z.mul_mod_idemp_l; assumption]).
  assert (Hprod :
    ((binomial mod SequenceModulus * (power mod SequenceModulus) * evaluation)
      mod SequenceModulus) =
    ((binomial * power * evaluation) mod SequenceModulus)) by
    (transitivity
      (((binomial mod SequenceModulus * (power mod SequenceModulus)) mod SequenceModulus *
        evaluation) mod SequenceModulus);
     [symmetry; apply Z.mul_mod_idemp_l; assumption |
      rewrite Hbp; apply Z.mul_mod_idemp_l; assumption]).
  transitivity
    ((summand +
       (binomial mod SequenceModulus * (power mod SequenceModulus) * evaluation)
         mod SequenceModulus) mod SequenceModulus).
  - symmetry; apply Z.add_mod_idemp_r; assumption.
  - rewrite Hprod.
    apply Z.add_mod_idemp_r; assumption.
Qed.
Lemma add_mod_product_point__coefficient_accumulation :
  forall (summand binomial power evaluation point : Z),
    (summand + (binomial * power) mod SequenceModulus * evaluation * point)
      mod SequenceModulus =
    (summand + binomial * power * point * evaluation) mod SequenceModulus.
Proof.
  intros.
  assert (Hmodulus : SequenceModulus <> 0) by (unfold SequenceModulus; lia).
  assert (Hprode :
    (((binomial * power) mod SequenceModulus * evaluation)
      mod SequenceModulus) =
    ((binomial * power * evaluation) mod SequenceModulus)) by
    (apply Z.mul_mod_idemp_l; assumption).
  assert (Hprod :
    (((binomial * power) mod SequenceModulus * evaluation * point)
      mod SequenceModulus) =
    ((binomial * power * evaluation * point) mod SequenceModulus)) by
    (transitivity
      ((((binomial * power) mod SequenceModulus * evaluation)
        mod SequenceModulus * point) mod SequenceModulus);
     [symmetry; apply Z.mul_mod_idemp_l; assumption |
      rewrite Hprode; apply Z.mul_mod_idemp_l; assumption]).
  transitivity
    ((summand +
       ((binomial * power) mod SequenceModulus * evaluation * point)
         mod SequenceModulus) mod SequenceModulus).
  - symmetry; apply Z.add_mod_idemp_r; assumption.
  - rewrite Hprod.
    transitivity ((summand + binomial * power * evaluation * point) mod SequenceModulus).
    + apply Z.add_mod_idemp_r; assumption.
    + replace (summand + binomial * power * evaluation * point) with
        (summand + binomial * power * point * evaluation) by ring.
      reflexivity.
Qed.
Lemma modular_step_mul_mod__coefficient_accumulation :
  forall (summand binomial power evaluation : Z),
    ((summand mod 998244353) +
      (((binomial mod 998244353 * (power mod 998244353)) mod 998244353 *
        evaluation) mod 998244353)) mod 998244353 =
    (summand + binomial mod 998244353 * (power mod 998244353) * evaluation)
      mod 998244353.
Proof.
  intros.
  repeat rewrite Z.mul_mod_idemp_l by lia.
  repeat rewrite Z.mul_mod_idemp_r by lia.
  rewrite Z.add_mod_idemp_l by lia.
  rewrite Z.add_mod_idemp_r by lia.
  apply f_equal; ring.
Qed.
Lemma modular_step_mul_point_mod__coefficient_accumulation :
  forall (summand binomial power evaluation point : Z),
    ((summand mod 998244353) +
      ((((binomial mod 998244353 * (power mod 998244353)) mod 998244353 *
        evaluation) mod 998244353 * point) mod 998244353)) mod 998244353 =
    (summand + (binomial * power) mod 998244353 * evaluation * point)
      mod 998244353.
Proof.
  intros.
  repeat rewrite Z.mul_mod_idemp_l by lia.
  repeat rewrite Z.mul_mod_idemp_r by lia.
  rewrite Z.add_mod_idemp_l by lia.
  rewrite Z.add_mod_idemp_r by lia.
  apply f_equal; ring.
Qed.
Lemma modular_step_mul__coefficient_accumulation :
  forall (summand binomial power evaluation : Z),
    0 <= evaluation ->
    (Z.rem
      ((summand mod 998244353) +
        (Z.rem
          (((binomial mod 998244353 * (power mod 998244353)) mod 998244353 *
            evaluation))
          998244353))
      998244353) =
    (summand + binomial * power * evaluation) mod 998244353.
Proof.
  intros summand binomial power evaluation Hevaluation.
  assert (Hmodulus : 0 < 998244353) by lia.
  pose proof (Z.mod_pos_bound binomial 998244353 Hmodulus) as Hbinomial.
  pose proof (Z.mod_pos_bound power 998244353 Hmodulus) as Hpower.
  pose proof (Z.mod_pos_bound
    (binomial mod 998244353 * (power mod 998244353)) 998244353 Hmodulus) as Hfactor.
  assert (Hinner_nonneg :
    0 <= ((binomial mod 998244353 * (power mod 998244353)) mod 998244353 * evaluation)) by lia.
  destruct (Z.rem_bound_pos_pos
    (((binomial mod 998244353 * (power mod 998244353)) mod 998244353 * evaluation))
    998244353 Hmodulus Hinner_nonneg) as [Hinner_rem _].
  pose proof (Z.mod_pos_bound summand 998244353 Hmodulus) as Hsummand.
  assert (Houter_nonneg :
    0 <= summand mod 998244353 +
      (Z.rem
        (((binomial mod 998244353 * (power mod 998244353)) mod 998244353 * evaluation))
        998244353)) by lia.
  rewrite (Z.rem_mod_nonneg
    (summand mod 998244353 +
      (Z.rem
        (((binomial mod 998244353 * (power mod 998244353)) mod 998244353 * evaluation))
        998244353)) 998244353 Houter_nonneg Hmodulus).
  rewrite (Z.rem_mod_nonneg
    (((binomial mod 998244353 * (power mod 998244353)) mod 998244353 * evaluation))
    998244353 Hinner_nonneg Hmodulus).
  transitivity
    ((summand + binomial mod SequenceModulus * (power mod SequenceModulus) * evaluation)
      mod SequenceModulus).
  - apply modular_step_mul_mod__coefficient_accumulation.
  - apply add_mod_product__coefficient_accumulation.
Qed.
Lemma modular_step_mul_point__coefficient_accumulation :
  forall (summand binomial power evaluation point : Z),
    0 <= evaluation -> 0 <= point ->
    (Z.rem
      ((summand mod 998244353) +
        (Z.rem
          ((((binomial mod 998244353 * (power mod 998244353)) mod 998244353 *
             evaluation) mod 998244353 * point))
          998244353))
      998244353) =
    (summand + binomial * power * point * evaluation) mod 998244353.
Proof.
  intros summand binomial power evaluation point Hevaluation Hpoint.
  assert (Hmodulus : 0 < 998244353) by lia.
  pose proof (Z.mod_pos_bound binomial 998244353 Hmodulus) as Hbinomial.
  pose proof (Z.mod_pos_bound power 998244353 Hmodulus) as Hpower.
  pose proof (Z.mod_pos_bound
    (binomial mod 998244353 * (power mod 998244353)) 998244353 Hmodulus) as Hfactor.
  pose proof (Z.mod_pos_bound
    ((binomial mod 998244353 * (power mod 998244353)) mod 998244353 * evaluation)
    998244353 Hmodulus) as Hpartial.
  assert (Hinner_nonneg :
    0 <= (((binomial mod 998244353 * (power mod 998244353)) mod 998244353 * evaluation)
      mod 998244353 * point)) by lia.
  destruct (Z.rem_bound_pos_pos
    ((((binomial mod 998244353 * (power mod 998244353)) mod 998244353 * evaluation)
      mod 998244353 * point)) 998244353 Hmodulus Hinner_nonneg) as [Hinner_rem _].
  pose proof (Z.mod_pos_bound summand 998244353 Hmodulus) as Hsummand.
  assert (Houter_nonneg :
    0 <= summand mod 998244353 +
      (Z.rem
        ((((binomial mod 998244353 * (power mod 998244353)) mod 998244353 * evaluation)
          mod 998244353 * point))
        998244353)) by lia.
  rewrite (Z.rem_mod_nonneg
    (summand mod 998244353 +
      (Z.rem
        ((((binomial mod 998244353 * (power mod 998244353)) mod 998244353 * evaluation)
          mod 998244353 * point))
        998244353)) 998244353 Houter_nonneg Hmodulus).
  rewrite (Z.rem_mod_nonneg
    ((((binomial mod 998244353 * (power mod 998244353)) mod 998244353 * evaluation)
      mod 998244353 * point)) 998244353 Hinner_nonneg Hmodulus).
  transitivity
    ((summand + (binomial * power) mod SequenceModulus * evaluation * point)
      mod SequenceModulus).
  - apply modular_step_mul_point_mod__coefficient_accumulation.
  - apply add_mod_product_point__coefficient_accumulation.
Qed.
Lemma Zlength_replace_Znth__binomial_update {A : Type} :
  forall (position : Z) (value : A) (items : list A),
    Zlength (replace_Znth position value items) = Zlength items.
Proof.
  intros position value items.
  rewrite !Zlength_correct.
  apply (proj2 (Nat2Z.inj_iff
    (length (replace_Znth position value items)) (length items))).
  unfold replace_Znth.
  set (offset := Z.to_nat position).
  clearbody offset.
  revert offset.
  induction items as [|item remaining_items induction_hypothesis]; intros offset.
  - destruct offset; simpl; reflexivity.
  - destruct offset as [|offset]; simpl.
    + reflexivity.
    + f_equal.
      apply (induction_hypothesis offset).
Qed.
Lemma Binomial_upper_zero__binomial_update :
  forall total picked : nat, (total < picked)%nat -> Binomial total picked = 0.
Proof.
  induction total as [|total induction_hypothesis]; intros picked upper_bound.
  - destruct picked as [|picked]; simpl; lia.
  - destruct picked as [|picked].
    + lia.
    + simpl.
      rewrite (induction_hypothesis picked) by lia.
      rewrite (induction_hypothesis (S picked)) by lia.
      lia.
Qed.
Lemma Binomial_self__binomial_update :
  forall total : nat, Binomial total total = 1.
Proof.
  induction total as [|total induction_hypothesis].
  - simpl. reflexivity.
  - simpl.
    rewrite induction_hypothesis.
    rewrite Binomial_upper_zero__binomial_update by lia.
    lia.
Qed.
Lemma Binomial_zero__binomial_update :
  forall total : nat, Binomial total 0 = 1.
Proof.
  intros total.
  destruct total; simpl; reflexivity.
Qed.
Lemma BinomialTablePrefix_zero__binomial_update :
  forall (table : list (list Z)) (total : Z) (row_default : list Z),
    Zlength table = 31 ->
    Zlength (Znth total table row_default) = 31 ->
    0 <= total -> total < 31 ->
    BinomialTablePrefix table total 0 ->
    BinomialTablePrefix
      (replace_Znth total (replace_Znth 0 1 (Znth total table row_default)) table)
      total 1.
Proof.
  intros table total row_default outer_length row_length total_nonnegative
    total_bound prefix.
  unfold BinomialTablePrefix in *.
  intros queried_row queried_column row_range column_range update_domain.
  destruct update_domain as [row_before | [same_row column_before]].
  - unfold TwoIndex.
    rewrite (Znth_replace_Znth_Diff (@nil Z) table total queried_row
      (replace_Znth 0 1 (Znth total table row_default))) by lia.
    apply (prefix queried_row queried_column row_range column_range
      ltac:(left; exact row_before)).
  - subst queried_row.
    assert (queried_column = 0) by lia.
    subst queried_column.
    unfold TwoIndex.
    rewrite (Znth_replace_Znth_Same (@nil Z) table total
      (replace_Znth 0 1 (Znth total table row_default))) by lia.
    rewrite (Znth_replace_Znth_Same (0 : Z) (Znth total table row_default) 0 1)
      by lia.
    replace (Z.to_nat 0) with 0%nat by reflexivity.
    rewrite Binomial_zero__binomial_update.
    unfold SequenceModulus.
    rewrite Z.mod_small by lia.
    reflexivity.
Qed.
Lemma BinomialTablePrefix_step__binomial_update :
  forall (table : list (list Z)) (total picked retval : Z) (row_default : list Z),
    Zlength table = 31 ->
    Zlength (Znth total table row_default) = 31 ->
    Zlength (Znth (total - 1) table row_default) = 31 ->
    retval =
      ((Znth (picked - 1) (Znth (total - 1) table row_default) 0 +
        Znth picked (Znth (total - 1) table row_default) 0) mod 998244353) ->
    1 <= picked -> picked < total -> total < 31 ->
    BinomialTablePrefix table total picked ->
    BinomialTablePrefix
      (replace_Znth total (replace_Znth picked retval (Znth total table row_default)) table)
      total (picked + 1).
Proof.
  intros table total picked retval row_default outer_length current_row_length
    previous_row_length return_equation picked_positive picked_bound total_bound prefix.
  assert (previous_row_independent :
    Znth (total - 1) table row_default = Znth (total - 1) table (@nil Z)) by
    (apply Znth_indep; lia).
  rewrite previous_row_independent in return_equation.
  assert (previous_left := prefix (total - 1) (picked - 1)
    ltac:(lia) ltac:(lia) ltac:(left; lia)).
  assert (previous_right := prefix (total - 1) picked
    ltac:(lia) ltac:(lia) ltac:(left; lia)).
  unfold TwoIndex in previous_left, previous_right.
  unfold BinomialTablePrefix in *.
  intros queried_row queried_column row_range column_range update_domain.
  destruct update_domain as [row_before | [same_row column_before]].
  - unfold TwoIndex.
    rewrite (Znth_replace_Znth_Diff (@nil Z) table total queried_row
      (replace_Znth picked retval (Znth total table row_default))) by lia.
    apply (prefix queried_row queried_column row_range column_range
      ltac:(left; exact row_before)).
  - subst queried_row.
    assert (column_case : queried_column < picked \/ queried_column = picked) by lia.
    destruct column_case as [column_old | same_column].
    + unfold TwoIndex.
      rewrite (Znth_replace_Znth_Same (@nil Z) table total
        (replace_Znth picked retval (Znth total table row_default))) by lia.
      rewrite (Znth_replace_Znth_Diff (0 : Z) (Znth total table row_default)
        picked queried_column retval) by lia.
      assert (current_row_independent :
        Znth total table row_default = Znth total table (@nil Z)) by
        (apply Znth_indep; lia).
      rewrite current_row_independent.
      apply (prefix total queried_column row_range column_range
        ltac:(right; split; [reflexivity | exact column_old])).
    + subst queried_column.
      unfold TwoIndex.
      rewrite (Znth_replace_Znth_Same (@nil Z) table total
        (replace_Znth picked retval (Znth total table row_default))) by lia.
      rewrite (Znth_replace_Znth_Same (0 : Z) (Znth total table row_default)
        picked retval) by lia.
      rewrite return_equation.
      rewrite previous_left, previous_right.
      replace (Z.to_nat total) with (S (Z.to_nat (total - 1))) by lia.
      replace (Z.to_nat picked) with (S (Z.to_nat (picked - 1))) by lia.
      simpl.
      unfold SequenceModulus in *.
      symmetry.
      rewrite Z.add_mod by lia.
      reflexivity.
Qed.
Lemma BinomialTablePrefix_diagonal__binomial_update :
  forall (table : list (list Z)) (total picked : Z) (row_default : list Z),
    Zlength table = 31 ->
    Zlength (Znth total table row_default) = 31 ->
    0 <= total -> total < 31 ->
    total <= picked -> picked <= total + 1 ->
    BinomialTablePrefix table total picked ->
    BinomialTablePrefix
      (replace_Znth total (replace_Znth total 1 (Znth total table row_default)) table)
      (total + 1) 0.
Proof.
  intros table total picked row_default outer_length row_length total_nonnegative
    total_bound picked_lower picked_upper prefix.
  unfold BinomialTablePrefix in *.
  intros queried_row queried_column row_range column_range update_domain.
  destruct update_domain as [row_before | [same_row column_before]].
  - assert (row_case : queried_row < total \/ queried_row = total) by lia.
    destruct row_case as [row_strictly_before | same_current_row].
    + unfold TwoIndex.
      rewrite (Znth_replace_Znth_Diff (@nil Z) table total queried_row
        (replace_Znth total 1 (Znth total table row_default))) by lia.
      apply (prefix queried_row queried_column row_range column_range
        ltac:(left; exact row_strictly_before)).
    + subst queried_row.
      assert (column_case : queried_column < total \/ queried_column = total) by lia.
      destruct column_case as [column_before_diagonal | same_column].
      * unfold TwoIndex.
        rewrite (Znth_replace_Znth_Same (@nil Z) table total
          (replace_Znth total 1 (Znth total table row_default))) by lia.
        rewrite (Znth_replace_Znth_Diff (0 : Z) (Znth total table row_default)
          total queried_column 1) by lia.
        assert (current_row_independent :
          Znth total table row_default = Znth total table (@nil Z)) by
          (apply Znth_indep; lia).
        rewrite current_row_independent.
        apply (prefix total queried_column row_range column_range
          ltac:(right; split; [reflexivity | lia])).
      * subst queried_column.
        unfold TwoIndex.
        rewrite (Znth_replace_Znth_Same (@nil Z) table total
          (replace_Znth total 1 (Znth total table row_default))) by lia.
        rewrite (Znth_replace_Znth_Same (0 : Z) (Znth total table row_default)
          total 1) by lia.
        rewrite Binomial_self__binomial_update.
        unfold SequenceModulus.
        rewrite Z.mod_small by lia.
        reflexivity.
  - lia.
Qed.
Lemma Znth_in_range_of_value__evaluation_frontiers :
  forall {A : Type} (index : Z) (values : list A) (default value : A),
    0 <= index ->
    Znth index values default = value ->
    value <> default ->
    index < Zlength values.
Proof.
  intros type index values default value Hnonnegative Hlookup Hdifferent.
  destruct (Z_lt_ge_dec index (Zlength values)) as [Hin | Hout]; [exact Hin |].
  exfalso.
  apply Hdifferent.
  rewrite <- Hlookup.
  unfold Znth.
  apply nth_overflow.
  rewrite Zlength_correct in Hout.
  apply Nat2Z.inj_le.
  rewrite Z2Nat.id by lia.
  lia.
Qed.
Lemma ThreeIndex_defaults_eq__evaluation_frontiers :
  forall (table : list (list (list Z)))
    (outer_default : list (list Z)) (row_default : list Z),
    0 < Zlength table ->
    0 < Zlength (Znth 0 table []) ->
    Znth 0 (Znth 0 (Znth 0 table outer_default) row_default) 0 =
      ThreeIndex table 0 0 0.
Proof.
  intros table outer_default row_default Houter Hrow.
  destruct table as [| depth rest];
    [rewrite Zlength_correct in Houter; simpl in Houter; lia |].
  rewrite Znth0_cons in Hrow.
  destruct depth as [| row rows];
    [rewrite Zlength_correct in Hrow; simpl in Hrow; lia |].
  unfold ThreeIndex, TwoIndex.
  rewrite !Znth0_cons.
  reflexivity.
Qed.
Lemma SequenceEvaluation_empty_suffix__evaluation_frontiers :
  forall (count last_exponent point : Z) (weights : list Z) (exponent : Z),
    SequenceEvaluation count last_exponent point weights exponent count 0 = 1.
Proof.
  intros count last_exponent point weights exponent.
  unfold SequenceEvaluation.
  replace (count - count) with 0 by lia.
  unfold ExponentSequences, SequenceWeight, ExponentSumFrom.
  simpl.
  unfold BinaryWeight, ZInterval.
  vm_compute.
  reflexivity.
Qed.
Lemma EvaluationTableProgress_return_cell__evaluation_frontiers :
  forall (table : list (list (list Z))) (count last_exponent point : Z)
    (weights : list Z) (exponent : Z),
    1 <= count ->
    0 <= last_exponent ->
    exponent < 0 ->
    EvaluationTableProgress table count last_exponent point weights exponent 0 0 ->
    forall (outer_default : list (list Z)) (row_default : list Z),
      Znth 0 (Znth 0 (Znth 0 table outer_default) row_default) 0 =
        SequenceEvaluation count last_exponent point weights 0 0 0.
Proof.
  intros table count last_exponent point weights exponent Hcount Hlast Hexit Hprogress.
  assert (Htail : ThreeIndex table 0 count 0 =
      SequenceEvaluation count last_exponent point weights 0 count 0).
  { unfold EvaluationTableProgress in Hprogress.
    apply Hprogress.
    - lia.
    - lia.
    - assert (Hdiv : 0 <= count / 2) by (apply (Z.div_le_lower_bound count 2 0); lia).
      split; [lia | exact Hdiv].
    - left; lia. }
  assert (HtailOne : SequenceEvaluation count last_exponent point weights 0 count 0 = 1)
    by apply SequenceEvaluation_empty_suffix__evaluation_frontiers.
  assert (HrowNonempty : Znth count (Znth 0 table []) [] <> []).
  { intro Hrow.
    unfold ThreeIndex, TwoIndex in Htail.
    rewrite Hrow in Htail.
    rewrite HtailOne in Htail.
    unfold Znth in Htail.
    simpl in Htail.
    lia. }
  assert (HrowIndex : count < Zlength (Znth 0 table [])).
  { eapply Znth_in_range_of_value__evaluation_frontiers
      with (value := Znth count (Znth 0 table []) []).
    - lia.
    - reflexivity.
    - exact HrowNonempty. }
  assert (HrowPositive : 0 < Zlength (Znth 0 table [])) by lia.
  assert (HouterPositive : 0 < Zlength table).
  { destruct table as [| depth rest].
    - unfold Znth in HrowPositive.
      simpl in HrowPositive.
      rewrite Zlength_nil in HrowPositive.
      lia.
    - rewrite Zlength_cons.
      pose proof (Zlength_nonneg rest).
      lia. }
  assert (Hcell : ThreeIndex table 0 0 0 =
      SequenceEvaluation count last_exponent point weights 0 0 0).
  { apply Hprogress.
    - lia.
    - lia.
    - split; [lia | rewrite Zdiv_small by lia; lia].
    - left; lia. }
  intros outer_default row_default.
  assert (Hdefaults := ThreeIndex_defaults_eq__evaluation_frontiers
    table outer_default row_default HouterPositive HrowPositive).
  rewrite Hdefaults.
  exact Hcell.
Qed.
Lemma In_ZInterval_bounds__root_accumulation :
  forall lower upper value : Z,
    In value (ZInterval lower upper) -> lower <= value /\ value < upper.
Proof.
  intros lower upper value Hvalue.
  unfold ZInterval in Hvalue.
  apply in_map_iff in Hvalue.
  destruct Hvalue as [offset [Hvalue Hoffset]].
  apply in_seq in Hoffset.
  simpl in Hoffset.
  subst value.
  destruct (Z_le_gt_dec lower upper) as [Hle | Hgt].
  - assert (Hzlt : Z.of_nat offset < Z.of_nat (Z.to_nat (upper - lower))).
    { apply Nat2Z.inj_lt. exact (proj2 Hoffset). }
    rewrite Z2Nat.id in Hzlt by lia.
    split; lia.
  - replace (Z.to_nat (upper - lower)) with 0%nat in Hoffset by lia.
    lia.
Qed.
Lemma Znth_ZInterval_zero__root_accumulation :
  forall upper index : Z,
    0 <= index -> index < upper ->
    Znth index (ZInterval 0 upper) 0 = index.
Proof.
  intros upper index Hnonnegative Hupper.
  unfold ZInterval, Znth.
  assert (Hnat : (Z.to_nat index < Z.to_nat upper)%nat).
  { apply Z2Nat.inj_lt; lia. }
  replace (Z.to_nat (upper - 0)) with (Z.to_nat upper) by (f_equal; lia).
  rewrite nth_map with (d := 0%nat) (d' := 0%Z) by (rewrite length_seq; exact Hnat).
  rewrite seq_nth by exact Hnat.
  simpl.
  rewrite Z2Nat.id by lia.
  lia.
Qed.
Lemma Znth_EvaluationWeights__root_accumulation :
  forall (powers : list (list Z)) (last_exponent index : Z),
    0 <= index -> index < last_exponent + 1 ->
    Znth index (EvaluationWeights powers last_exponent) 0 =
      TwoIndex powers index 1.
Proof.
  intros powers last_exponent index Hnonnegative Hupper.
  unfold EvaluationWeights.
  unfold Znth at 1.
  assert (Hnat : (Z.to_nat index < length (ZInterval 0 (last_exponent + 1)))%nat).
  { unfold ZInterval. rewrite length_map, length_seq.
    replace (last_exponent + 1 - 0) with (last_exponent + 1) by lia.
    apply Z2Nat.inj_lt; lia. }
  rewrite nth_map with (d := 0%Z) (d' := 0%Z) by exact Hnat.
  pose proof (Znth_ZInterval_zero__root_accumulation (last_exponent + 1) index
    Hnonnegative Hupper) as Hinterval.
  unfold Znth in Hinterval.
  rewrite Hinterval.
  reflexivity.
Qed.
Lemma ZInterval_zero_succ__root_accumulation :
  forall index : Z,
    0 <= index -> ZInterval 0 (index + 1) = ZInterval 0 index ++ [index].
Proof.
  intros index Hnonnegative.
  unfold ZInterval.
  assert (Hnat : Z.to_nat (index + 1 - 0) = (Z.to_nat (index - 0) + 1)%nat).
  { replace (index + 1 - 0) with ((index - 0) + 1) by lia.
    rewrite Z2Nat.inj_add by lia.
    reflexivity. }
  rewrite Hnat.
  rewrite seq_app.
  rewrite map_app.
  simpl.
  rewrite (Z2Nat.id (index - 0)) by lia.
  replace (index - 0) with index by lia.
  reflexivity.
Qed.
Lemma fold_right_add_app_singleton__root_accumulation :
  forall (values : list Z) (last_value : Z),
    fold_right Z.add 0 (values ++ [last_value]) =
      fold_right Z.add 0 values + last_value.
Proof.
  induction values as [|value tail IH]; intros last_value; simpl.
  - lia.
  - rewrite IH.
    lia.
Qed.
Lemma add_mod_right__root_accumulation :
  forall a b modulus : Z,
    (a + b mod modulus) mod modulus = (a + b) mod modulus.
Proof.
  intros a b modulus.
  transitivity ((a mod modulus + (b mod modulus) mod modulus) mod modulus).
  { apply (Zplus_mod a (b mod modulus) modulus). }
  rewrite Zmod_mod.
  symmetry.
  apply (Zplus_mod a b modulus).
Qed.
Lemma rem_add_mod_right__root_accumulation :
  forall a b modulus : Z,
    0 <= a -> 0 <= b -> 0 < modulus ->
    Z.rem (a + Z.rem b modulus) modulus = (a + b) mod modulus.
Proof.
  intros a b modulus Ha Hb Hmodulus.
  assert (Hinner : 0 <= Z.rem b modulus).
  { apply Z.rem_nonneg; [lia | exact Hb]. }
  rewrite Z.rem_mod_nonneg by lia.
  rewrite Z.rem_mod_nonneg by lia.
  apply add_mod_right__root_accumulation.
Qed.
Lemma RootFilterPrefix_succ__root_accumulation :
  forall count last_exponent limit : Z, forall weights : list Z, forall index : Z,
    0 <= index ->
    RootFilterPrefix count last_exponent limit weights (index + 1) =
      (RootFilterPrefix count last_exponent limit weights index +
        SequenceEvaluation count last_exponent (ForwardRootPower index)
                           weights 0 0 0 *
        DegreeFilterPrefix (limit + 1) (InverseRootPower index)) mod SequenceModulus.
Proof.
  intros count last_exponent limit weights index Hnonnegative.
  unfold RootFilterPrefix.
  rewrite (ZInterval_zero_succ__root_accumulation index Hnonnegative).
  rewrite map_app.
  simpl.
  rewrite fold_right_add_app_singleton__root_accumulation.
  symmetry.
  apply Zplus_mod_idemp_l.
Qed.
Lemma ForwardRootPower_succ__root_accumulation :
  forall index : Z,
    0 <= index ->
    (ForwardRootPower index * 452798380) mod SequenceModulus =
      ForwardRootPower (index + 1).
Proof.
  intros index Hnonnegative.
  unfold ForwardRootPower.
  replace (index + 1) with (Z.succ index) by reflexivity.
  rewrite Z.pow_succ_r by lia.
  rewrite (Z.mul_comm 452798380 (452798380 ^ index)).
  apply (Zmult_mod_idemp_l (452798380 ^ index) 452798380 SequenceModulus).
Qed.
Lemma InverseRootPower_succ__root_accumulation :
  forall index : Z,
    0 <= index ->
    (InverseRootPower index * 87557064) mod SequenceModulus =
      InverseRootPower (index + 1).
Proof.
  intros index Hnonnegative.
  unfold InverseRootPower.
  replace (index + 1) with (Z.succ index) by reflexivity.
  rewrite Z.pow_succ_r by lia.
  rewrite (Z.mul_comm 87557064 (87557064 ^ index)).
  apply (Zmult_mod_idemp_l (87557064 ^ index) 87557064 SequenceModulus).
Qed.
Lemma ExponentSequences_mem__root_accumulation :
  forall (length : nat) (available indices : list Z) (exponent : Z),
    In indices (ExponentSequences length available) ->
    In exponent indices -> In exponent available.
Proof.
  induction length as [|preceding IH]; intros available indices exponent Hsequence Hexponent.
  - simpl in Hsequence.
    destruct Hsequence as [Hsequence | Hsequence]; [|contradiction].
    subst indices.
    contradiction.
  - simpl in Hsequence.
    apply in_flat_map in Hsequence.
    destruct Hsequence as [leading [Hleading Hmapped]].
    apply in_map_iff in Hmapped.
    destruct Hmapped as [tail [Htail Hindices]].
    subst indices.
    simpl in Hexponent.
    destruct Hexponent as [Hexponent | Hexponent].
    + subst exponent.
      exact Hleading.
    + eapply IH; eauto.
Qed.
Lemma SequenceWeight_mod_eq__root_accumulation :
  forall weights1 weights2 indices : list Z,
    (forall exponent : Z, In exponent indices ->
      Znth exponent weights1 0 mod SequenceModulus =
        Znth exponent weights2 0 mod SequenceModulus) ->
    SequenceWeight weights1 indices mod SequenceModulus =
      SequenceWeight weights2 indices mod SequenceModulus.
Proof.
  intros weights1 weights2 indices Hagree.
  unfold SequenceWeight.
  induction indices as [|exponent tail IH].
  - reflexivity.
  - simpl.
    pose proof (Hagree exponent (or_introl eq_refl)) as Hhead.
    assert (Htail : (fold_right Z.mul 1 (map (fun e => Znth e weights1 0) tail)) mod SequenceModulus =
        (fold_right Z.mul 1 (map (fun e => Znth e weights2 0) tail)) mod SequenceModulus).
    { apply IH. intros e He. apply Hagree. exact (or_intror He). }
    rewrite Zmult_mod.
    rewrite Hhead, Htail.
    symmetry.
    apply Zmult_mod.
Qed.
Lemma fold_sum_mod_eq__root_accumulation :
  forall (items : list (list Z)) (function1 function2 : list Z -> Z),
    (forall item : list Z, In item items ->
      function1 item mod SequenceModulus = function2 item mod SequenceModulus) ->
    fold_right Z.add 0 (map function1 items) mod SequenceModulus =
      fold_right Z.add 0 (map function2 items) mod SequenceModulus.
Proof.
  induction items as [|item tail IH]; intros function1 function2 Hagree.
  - reflexivity.
  - simpl.
    pose proof (Hagree item (or_introl eq_refl)) as Hhead.
    assert (Htail : fold_right Z.add 0 (map function1 tail) mod SequenceModulus =
        fold_right Z.add 0 (map function2 tail) mod SequenceModulus).
    { apply IH. intros element Helement. apply Hagree. exact (or_intror Helement). }
    rewrite Zplus_mod.
    rewrite Hhead, Htail.
    symmetry.
    apply Zplus_mod.
Qed.
Lemma SequenceEvaluation_eq_mod_weights__root_accumulation :
  forall count last_exponent point : Z, forall weights1 weights2 : list Z,
  forall exponent used carry : Z,
    (forall position : Z, In position (ZInterval exponent (last_exponent + 1)) ->
      Znth position weights1 0 mod SequenceModulus =
        Znth position weights2 0 mod SequenceModulus) ->
    SequenceEvaluation count last_exponent point weights1 exponent used carry =
      SequenceEvaluation count last_exponent point weights2 exponent used carry.
Proof.
  intros count last_exponent point weights1 weights2 exponent used carry Hagree.
  unfold SequenceEvaluation.
  apply fold_sum_mod_eq__root_accumulation.
  intros indices Hindices.
  assert (Hweight : SequenceWeight weights1 indices mod SequenceModulus =
      SequenceWeight weights2 indices mod SequenceModulus).
  { apply SequenceWeight_mod_eq__root_accumulation.
    intros position Hposition.
    apply Hagree.
    eapply ExponentSequences_mem__root_accumulation; eauto. }
  rewrite Zmult_mod.
  rewrite Hweight.
  symmetry.
  apply Zmult_mod.
Qed.
Lemma pow_mod_base_congruence__root_accumulation :
  forall base exponent : Z,
    0 <= exponent ->
    base ^ exponent mod SequenceModulus =
      (base mod SequenceModulus) ^ exponent mod SequenceModulus.
Proof.
  intros base exponent Hnonnegative.
  remember (Z.to_nat exponent) as nat_exponent.
  assert (Hexponent : exponent = Z.of_nat nat_exponent).
  { subst nat_exponent. symmetry. apply Z2Nat.id; lia. }
  subst exponent.
  clear Hnonnegative Heqnat_exponent.
  induction nat_exponent as [|preceding IH].
  - simpl. reflexivity.
  - rewrite Nat2Z.inj_succ.
    transitivity ((base ^ Z.of_nat preceding * base) mod SequenceModulus).
    { rewrite Z.pow_succ_r by lia.
      rewrite (Z.mul_comm base (base ^ Z.of_nat preceding)).
      reflexivity. }
    rewrite Z.pow_succ_r by lia.
    rewrite (Z.mul_comm (base mod SequenceModulus)
      ((base mod SequenceModulus) ^ Z.of_nat preceding)).
    rewrite Zmult_mod.
    rewrite IH.
    apply Zmult_mod_idemp_l.
Qed.
Lemma WeightPowerTableConsistent_of_prefix__root_accumulation :
  forall (powers : list (list Z)) (values : list Z) (count last_exponent : Z),
    1 <= count ->
    WeightPowerTablePrefix powers values count (last_exponent + 1) 0 ->
    WeightPowerTableConsistent powers last_exponent count.
Proof.
  intros powers values count last_exponent Hcount Hprefix.
  unfold WeightPowerTableConsistent, WeightPowerTablePrefix in *.
  intros row column Hrow Hcolumn Horder.
  assert (Hrow_prefix : row < last_exponent + 1).
  { destruct Horder as [Hrow_prefix | [Hrow_eq Hcolumn_negative]].
    - exact Hrow_prefix.
    - lia. }
  pose proof (Hprefix row column Hrow Hcolumn Horder) as Hcell.
  assert (Hbase : Znth row (EvaluationWeights powers last_exponent) 0 =
      Znth row values 0 mod SequenceModulus).
  { rewrite Znth_EvaluationWeights__root_accumulation by lia.
    assert (Hcolumn_one : TwoIndex powers row 1 =
        (Znth row values 0 ^ 1) mod SequenceModulus).
    { apply (Hprefix row 1); [lia | lia | left; lia]. }
    rewrite Hcolumn_one.
    rewrite Z.pow_1_r.
    reflexivity. }
  rewrite Hcell, Hbase.
  apply pow_mod_base_congruence__root_accumulation.
  lia.
Qed.
