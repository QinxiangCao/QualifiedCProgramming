From Stdlib Require Import ZArith List.
Require Export SimpleC.EE.LLM_bench.Codeforces.SpecHelpers.
Require Export SimpleC.EE.LLM_bench.Algorithms.lucas_theorem.lucas_theorem_lib.
Require Import SumLib.ZRect.
Import ListNotations.
Local Open Scope Z_scope.

(** Count mathematical binomial coefficients divisible by k in the requested rectangle. *)
Definition BinomialRectangleCount (n m k answer : Z) : Prop :=
  answer = #(fun ij : Z * Z =>
    0 <= fst ij < n + 1 /\ 0 <= snd ij < m + 1 /\ snd ij <= fst ij /\ (k | LucasBinomialCoefficient (fst ij) (snd ij))).

(** Every already materialized cell has its mathematical value, independently
    of the order or recurrence used to construct the tables. *)
Definition PascalPrefixTable (limit k upto : Z) (coeff counts : list Z) : Prop :=
  forall r c, 0 <= r <= limit -> 0 <= c <= limit ->
    r * (limit + 1) + c < upto ->
    Znth (r * (limit + 1) + c) coeff 0 =
      (if c <=? r then LucasBinomialCoefficient r c mod k else 0) /\ BinomialRectangleCount r c k (Znth (r * (limit + 1) + c) counts 0).


From Stdlib Require Import Lia Ring.
From Stdlib Require Import Lia FunctionalExtensionality.
From Stdlib Require Import Lia.
Lemma filter_count__pascal_interior {A : Type} (P : A -> Prop) (l : list A) :
  fold_right (fun _ acc => 1 + acc) 0
    (filter (fun x => if prop_dec (P x) then true else false) l) =
  fold_right (fun x acc => (if prop_dec (P x) then 1 else 0) + acc) 0 l.
Proof.
  induction l as [|x l IH]; [reflexivity |].
  cbn [filter fold_right]. destruct (prop_dec (P x));
    cbn [fold_right]; rewrite IH; reflexivity.
Qed.
Lemma rectangle_sum__pascal_interior n m k :
  #(fun ij : Z * Z => 0 <= fst ij < n+1 /\ 0 <= snd ij < m+1 /\
     snd ij <= fst ij /\ (k | LucasBinomialCoefficient (fst ij) (snd ij))) =
  Sum.sum (fun r => 0 <= r < n+1)
    (fun r => Sum.sum (fun c => 0 <= c < m+1)
      (fun c => if prop_dec (c <= r /\ (k | LucasBinomialCoefficient r c)) then 1 else 0)).
Proof.
  unfold set_card, Sum.sum. cbn [finite_Z_rect' enum].
  rewrite filter_count__pascal_interior.
  unfold Zrect. cbn [finite_Z_range enum].
  exact (fold_Zsum_flat_map_rect (Zrange 0 (n+1)) (Zrange 0 (m+1))
    (fun r c => if prop_dec (c <= r /\ (k | LucasBinomialCoefficient r c)) then 1 else 0)).
Qed.
Lemma binomial_pascal_mod__pascal_interior i j k :
  0 < j < i -> 2 <= k ->
  LucasBinomialCoefficient i j mod k =
  ((LucasBinomialCoefficient (i-1) (j-1) mod k +
    LucasBinomialCoefficient (i-1) j mod k) mod k).
Proof.
  intros Hij Hk.
  assert (Hi : Z.to_nat i = S (Z.to_nat (i-1))) by
    (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
  assert (Hj : Z.to_nat j = S (Z.to_nat (j-1))) by
    (rewrite <- Z2Nat.inj_succ by lia; f_equal; lia).
  unfold LucasBinomialCoefficient.
  rewrite Hi, Hj. simpl LucasNatBinomial. rewrite Nat2Z.inj_add.
  rewrite <- Hj. apply Z.add_mod. lia.
Qed.
Lemma rectangle_step__pascal_interior i j k top left diag :
  0 < i -> 0 < j ->
  BinomialRectangleCount (i-1) j k top ->
  BinomialRectangleCount i (j-1) k left ->
  BinomialRectangleCount (i-1) (j-1) k diag ->
  BinomialRectangleCount i j k
    ((if prop_dec (j<=i /\ (k | LucasBinomialCoefficient i j)) then 1 else 0)+top+left-diag).
Proof.
  intros Hi Hj Ht Hl Hd. unfold BinomialRectangleCount in *.
  rewrite rectangle_sum__pascal_interior in *.
  replace (i-1+1) with i in * by lia.
  replace (j-1+1) with j in * by lia.
  subst top left diag.
  repeat rewrite (sum_Z_range_extend_right 0 i) by lia.
  rewrite (sum_Z_range_extend_right 0 j
    (fun c => if prop_dec (c<=i /\ (k | LucasBinomialCoefficient i c)) then 1 else 0)) by lia.
  ring.
Qed.
Lemma pascal_prefix_write__pascal_interior limit k i j coeff counts v answer :
  0<=limit -> 0<=i<=limit -> 0<=j<=limit ->
  Zlength coeff=(limit+1)*(limit+1) ->
  Zlength counts=(limit+1)*(limit+1) ->
  PascalPrefixTable limit k (i*(limit+1)+j) coeff counts ->
  v=(if j<=?i then LucasBinomialCoefficient i j mod k else 0) ->
  BinomialRectangleCount i j k answer ->
  PascalPrefixTable limit k (i*(limit+1)+(j+1))
    (replace_Znth (i*(limit+1)+j) v coeff)
    (replace_Znth (i*(limit+1)+j) answer counts).
Proof.
  intros Hlim Hi Hj Hlc Hlt Hprefix Hv Ha r c Hr Hc Hidx.
  assert (Hnew:0<=i*(limit+1)+j<(limit+1)*(limit+1)) by nia.
  assert (Hold:0<=r*(limit+1)+c<(limit+1)*(limit+1)) by nia.
  destruct (Z.eq_dec (r*(limit+1)+c) (i*(limit+1)+j)) as [Heq|Hneq].
  - assert (r=i) by nia. assert (c=j) by nia. subst r c.
    rewrite !Znth_replace_Znth_Same by lia. split; assumption.
  - rewrite !Znth_replace_Znth_Diff by lia.
    apply Hprefix; try assumption; lia.
Qed.
Lemma interior_write__pascal_interior limit k i j coeff counts bit :
  0<=limit -> 0<i<=limit -> 0<j<i -> 2<=k ->
  Zlength coeff=(limit+1)*(limit+1) ->
  Zlength counts=(limit+1)*(limit+1) ->
  PascalPrefixTable limit k (i*(limit+1)+j) coeff counts ->
  let value := Z.rem (Znth ((i-1)*(limit+1)+j-1) coeff 0 +
                       Znth ((i-1)*(limit+1)+j) coeff 0) k in
  ((value=0 /\ bit=1) \/ (value<>0 /\ bit=0)) ->
  PascalPrefixTable limit k (i*(limit+1)+(j+1))
    (replace_Znth (i*(limit+1)+j) value coeff)
    (replace_Znth (i*(limit+1)+j)
      (bit + Znth ((i-1)*(limit+1)+j) counts 0 +
       Znth (i*(limit+1)+j-1) counts 0 -
       Znth ((i-1)*(limit+1)+j-1) counts 0) counts).
Proof.
  intros Hlim Hi Hj Hk Hlc Hlt Hprefix value Hbit.
  pose proof (Hprefix (i-1) (j-1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hcd Hnd].
  pose proof (Hprefix (i-1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [Hct Hnt].
  pose proof (Hprefix i (j-1) ltac:(lia) ltac:(lia) ltac:(nia)) as [Hcl Hnl].
  rewrite (proj2 (Z.leb_le (j-1) (i-1)) ltac:(lia)) in Hcd.
  rewrite (proj2 (Z.leb_le j (i-1)) ltac:(lia)) in Hct.
  assert (HR:value=LucasBinomialCoefficient i j mod k).
  { unfold value. replace ((i-1)*(limit+1)+j-1) with ((i-1)*(limit+1)+(j-1)) by ring.
    rewrite Hcd,Hct. rewrite Z.rem_mod_nonneg.
    - symmetry. apply binomial_pascal_mod__pascal_interior; assumption.
    - pose proof (Z.mod_pos_bound (LucasBinomialCoefficient (i-1) (j-1)) k ltac:(lia)).
      pose proof (Z.mod_pos_bound (LucasBinomialCoefficient (i-1) j) k ltac:(lia)). lia.
    - lia. }
  assert (Hhit:(if prop_dec (j<=i /\ (k | LucasBinomialCoefficient i j)) then 1 else 0)=bit).
  { destruct (prop_dec (j<=i /\ (k | LucasBinomialCoefficient i j))) as [[Hji Hdiv]|Hnot].
    - assert (Hmod:LucasBinomialCoefficient i j mod k=0) by (apply Z.mod_divide; [lia | exact Hdiv]).
      destruct Hbit as [[H0 Hb]|[H0 Hb]]; lia.
    - assert (Hmod:LucasBinomialCoefficient i j mod k<>0).
      { intro Hzero. apply Hnot. split; [lia|]. apply Z.mod_divide; [lia | exact Hzero]. }
      destruct Hbit as [[H0 Hb]|[H0 Hb]]; lia. }
  apply pascal_prefix_write__pascal_interior; try assumption; try lia.
  - rewrite (proj2 (Z.leb_le j i) ltac:(lia)). exact HR.
  - replace (i*(limit+1)+j-1) with (i*(limit+1)+(j-1)) by ring.
    replace ((i-1)*(limit+1)+j-1) with ((i-1)*(limit+1)+(j-1)) by ring.
    rewrite <- Hhit. eapply rectangle_step__pascal_interior; eauto; lia.
Qed.
Lemma set_card_Z_rect_filter_as_nested_sum__prefix_boundaries :
  forall (xl xh yl yh : Z) (P : Z * Z -> Prop),
    #(fun p : Z * Z =>
        xl <= fst p < xh /\ yl <= snd p < yh /\ P p) =
    SumLib.Sum.sum (fun x : Z => xl <= x < xh)
      (fun x => SumLib.Sum.sum (fun y : Z => yl <= y < yh)
        (fun y => if prop_dec (P (x, y)) then 1 else 0)).
Proof.
  intros xl xh yl yh P.
  transitivity
    (@SumLib.Sum.sum (Z * Z)
      (fun p : Z * Z => xl <= fst p < xh /\ yl <= snd p < yh)
      (finite_Z_rect xl xh yl yh)
      (fun p => if prop_dec (P p) then 1 else 0)).
  - unfold set_card, SumLib.Sum.sum. simpl.
    induction (Zrect xl xh yl yh) as [|p ps IH]; simpl.
    + reflexivity.
    + destruct (prop_dec (P p)); simpl; rewrite IH; reflexivity.
  - set (f := fun x y : Z => if prop_dec (P (x, y)) then 1 else 0).
    replace (fun p : Z * Z => if prop_dec (P p) then 1 else 0)
      with (fun p : Z * Z => f (fst p) (snd p)).
    2: {
      apply functional_extensionality. intros [x y]. reflexivity.
    }
    change
      (SumLib.Sum.sum
         (fun p : Z * Z => xl <= fst p < xh /\ yl <= snd p < yh)
         (fun p => f (fst p) (snd p)) =
       SumLib.Sum.sum (fun x : Z => xl <= x < xh)
         (fun x => SumLib.Sum.sum (fun y : Z => yl <= y < yh) (f x))).
    apply sum_Z_rect_nested.
Qed.
Lemma binomial_boundary_values__prefix_boundaries : forall r c,
  0 <= r ->
  LucasBinomialCoefficient r 0 = 1 /\
  LucasBinomialCoefficient r r = 1 /\
  (r < c -> LucasBinomialCoefficient r c = 0).
Proof.
  intros r c Hr. unfold LucasBinomialCoefficient.
  repeat split.
  - rewrite lucas_nat_binomial_zero__digit_final_residue. reflexivity.
  - rewrite lucas_nat_binomial_diagonal__digit_final_residue. reflexivity.
  - intro Hc. rewrite lucas_nat_binomial_above__digit_final_residue by lia.
    reflexivity.
Qed.
Lemma binomial_rectangle_step__prefix_boundaries : forall r c k top left diag,
  0 <= r -> 0 <= c ->
  BinomialRectangleCount (r-1) c k top ->
  BinomialRectangleCount r (c-1) k left ->
  BinomialRectangleCount (r-1) (c-1) k diag ->
  BinomialRectangleCount r c k
    ((if prop_dec (c <= r /\ (k | LucasBinomialCoefficient r c)) then 1 else 0)
      + top + left - diag).
Proof.
  intros r c k top left diag Hr Hc Htop Hleft Hdiag.
  unfold BinomialRectangleCount in *.
  rewrite !set_card_Z_rect_filter_as_nested_sum__prefix_boundaries in *.
  replace (r-1+1) with r in * by lia.
  replace (c-1+1) with c in * by lia.
  set (f := fun x y => if prop_dec (y <= x /\ (k | LucasBinomialCoefficient x y)) then 1 else 0) in *.
  change
    (f r c + top + left - diag =
      SumLib.Sum.sum (fun x => 0 <= x < r+1)
        (fun x => SumLib.Sum.sum (fun y => 0 <= y < c+1) (f x))).
  rewrite (sum_Z_range_extend_right 0 r) by lia.
  rewrite (sum_Z_range_extend_right 0 c) by lia.
  change (left = SumLib.Sum.sum (fun x => 0 <= x < r+1)
    (fun x => SumLib.Sum.sum (fun y => 0 <= y < c) (f x))) in Hleft.
  rewrite (sum_Z_range_extend_right 0 r) in Hleft by lia.
  change (top = SumLib.Sum.sum (fun x => 0 <= x < r)
    (fun x => SumLib.Sum.sum (fun y => 0 <= y < c+1) (f x))) in Htop.
  change (diag = SumLib.Sum.sum (fun x => 0 <= x < r)
    (fun x => SumLib.Sum.sum (fun y => 0 <= y < c) (f x))) in Hdiag.
  lia.
Qed.
Lemma rectangle_axes_zero__prefix_boundaries : forall n m k,
  0 <= n -> 0 <= m -> 2 <= k ->
  BinomialRectangleCount 0 m k 0 /\ BinomialRectangleCount n 0 k 0.
Proof.
  intros n m k Hn Hm Hk. unfold BinomialRectangleCount.
  rewrite !set_card_Z_rect_filter_as_nested_sum__prefix_boundaries.
  split; symmetry; apply sum_Z_range_eq_zero; intros x Hx;
    apply sum_Z_range_eq_zero; intros y Hy; cbn [fst snd];
    destruct (prop_dec (y <= x /\ (k | LucasBinomialCoefficient x y))) as [[Hyx Hd]|Hno]; try reflexivity.
  - assert (x=0 /\ y=0) by lia. destruct H as [-> ->].
    change (k | 1) in Hd. apply Z.divide_pos_le in Hd; lia.
  - assert (y=0) by lia. subst y.
    rewrite (proj1 (binomial_boundary_values__prefix_boundaries x 0 ltac:(lia))) in Hd.
    apply Z.divide_pos_le in Hd; lia.
Qed.
Lemma pascal_prefix_write__prefix_boundaries : forall limit k i j coeff counts v count,
  0 <= i <= limit -> 0 <= j <= limit ->
  Zlength coeff = (limit+1)*(limit+1) ->
  Zlength counts = (limit+1)*(limit+1) ->
  PascalPrefixTable limit k (i*(limit+1)+j) coeff counts ->
  v = (if j <=? i then LucasBinomialCoefficient i j mod k else 0) ->
  BinomialRectangleCount i j k count ->
  PascalPrefixTable limit k (i*(limit+1)+(j+1))
    (replace_Znth (i*(limit+1)+j) v coeff)
    (replace_Znth (i*(limit+1)+j) count counts).
Proof.
  intros limit k i j coeff counts v count Hi Hj Hlc Hlp Hprefix Hv Hcount.
  intros r c Hr Hc Hidx.
  assert (Hiidx: 0 <= i*(limit+1)+j < (limit+1)*(limit+1)) by nia.
  assert (Hridx: 0 <= r*(limit+1)+c < (limit+1)*(limit+1)) by nia.
  destruct (Z.eq_dec (i*(limit+1)+j) (r*(limit+1)+c)) as [Heq|Hne].
  - assert (r=i) by (destruct (Z_lt_ge_dec r i); [assert (r+1<=i) by lia; nia|]; destruct (Z_lt_ge_dec i r); [assert (i+1<=r) by lia; nia|lia]). subst r. assert (c=j) by nia. subst c.
    rewrite !Znth_replace_Znth_Same by lia. auto.
  - rewrite !Znth_replace_Znth_Diff by lia.
    apply Hprefix; try lia; nia.
Qed.
Lemma boundary_interior_cell__prefix_boundaries : forall limit k i j coeff counts v,
  0 < i <= limit -> 0 < j <= limit -> i <= j -> 2 <= k ->
  PascalPrefixTable limit k (i*(limit+1)+j) coeff counts ->
  v = (if j <=? i then LucasBinomialCoefficient i j mod k else 0) ->
  BinomialRectangleCount i j k
     (0 + Znth ((i-1)*(limit+1)+j) counts 0 +
       Znth (i*(limit+1)+j-1) counts 0 -
       Znth ((i-1)*(limit+1)+j-1) counts 0).
Proof.
  intros limit k i j coeff counts v Hi Hj Hij Hk Hp Hv.
  pose proof (proj2 (Hp (i-1) j ltac:(lia) ltac:(lia) ltac:(nia))) as Htop.
  pose proof (proj2 (Hp i (j-1) ltac:(lia) ltac:(lia) ltac:(nia))) as Hleft.
  pose proof (proj2 (Hp (i-1) (j-1) ltac:(lia) ltac:(lia) ltac:(nia))) as Hdiag.
  replace (i*(limit+1)+j-1) with (i*(limit+1)+(j-1)) by ring.
  replace ((i-1)*(limit+1)+j-1) with ((i-1)*(limit+1)+(j-1)) by ring.
  pose proof (binomial_rectangle_step__prefix_boundaries i j k _ _ _ ltac:(lia) ltac:(lia) Htop Hleft Hdiag) as Hstep.
  destruct (prop_dec (j <= i /\ (k | LucasBinomialCoefficient i j))) as [[Hji Hd]|Hnot].
  - assert (j=i) by lia. subst j.
    rewrite (proj1 (proj2 (binomial_boundary_values__prefix_boundaries i i ltac:(lia)))) in Hd.
    apply Z.divide_pos_le in Hd; lia.
  - exact Hstep.
Qed.
Lemma boundary_coefficient__prefix_boundaries : forall k i j,
  0 <= i -> 0 <= j -> 2 <= k -> i <= j ->
  (if j <=? i then LucasBinomialCoefficient i j mod k else 0) =
    (if i <? j then 0 else 1).
Proof.
  intros k i j Hi Hj Hk Hij.
  destruct (Z.ltb_spec i j), (Z.leb_spec j i); try lia; try reflexivity.
  assert (i=j) by lia. subst j.
  rewrite (proj1 (proj2 (binomial_boundary_values__prefix_boundaries i i Hi))).
  apply Z.mod_small. lia.
Qed.
Theorem replace_length__prefix_boundaries : forall {A : Type} (l : list A) n (v : A),
   Zlength (replace_Znth n v l) = Zlength l.
Proof.
  intros.
  revert n.
  induction l ; simpl in * ; intros ; auto.
  unfold replace_Znth in *.
  destruct (Z.to_nat n).
  + simpl. do 2 rewrite Zlength_cons. lia.
  + simpl. do 2 rewrite Zlength_cons.
    specialize (IHl (Z.of_nat n0)).
    replace (Z.to_nat (Z.of_nat n0)) with n0 in IHl by lia.
    rewrite IHl. lia.
Qed.
Lemma nth_zero_outside__prefix_boundaries : forall (l:list Z) t,
  0 <= t -> Zlength l <= t -> Znth t l 0 = 0.
Proof.
  intros l t Ht Hlen. unfold Znth. apply nth_overflow.
  rewrite Zlength_correct in Hlen. lia.
Qed.
Lemma replace_nth_diff_any__prefix_boundaries : forall (l:list Z) t u v,
  0 <= t -> 0 <= u -> t <> u ->
  Znth u (replace_Znth t v l) 0 = Znth u l 0.
Proof.
  intros l t u v Ht Hu Hne.
  destruct (Z_lt_dec t (Zlength l)).
  - destruct (Z_lt_dec u (Zlength l)).
    + apply Znth_replace_Znth_Diff; lia.
    + rewrite (nth_zero_outside__prefix_boundaries l u Hu ltac:(lia)). apply nth_zero_outside__prefix_boundaries; [lia|rewrite replace_length__prefix_boundaries; lia].
  - rewrite replace_Znth_nothing by lia. reflexivity.
Qed.
Lemma replace_zero_same_any__prefix_boundaries : forall (l:list Z) t,
  0 <= t -> Znth t (replace_Znth t 0 l) 0 = 0.
Proof.
  intros l t Ht. destruct (Z_lt_dec t (Zlength l)).
  - apply Znth_replace_Znth_Same; lia.
  - apply nth_zero_outside__prefix_boundaries; rewrite ?replace_length__prefix_boundaries; lia.
Qed.
Lemma first_row_zero_write__prefix_boundaries : forall limit k j coeff counts,
  0 < j <= limit -> 2 <= k ->
  PascalPrefixTable limit k j coeff counts ->
  PascalPrefixTable limit k (j+1)
    (replace_Znth j 0 coeff) (replace_Znth j (0+Znth (j-1) counts 0) counts).
Proof.
  intros limit k j coeff counts Hj Hk Hp.
  pose proof (proj2 (Hp 0 (j-1) ltac:(lia) ltac:(lia) ltac:(nia))) as Hleft.
  simpl in Hleft. replace (0*(limit+1)+(j-1)) with (j-1) in Hleft by ring.
  pose proof (proj1 (rectangle_axes_zero__prefix_boundaries 0 (j-1) k ltac:(lia) ltac:(lia) Hk)) as Hz.
  unfold BinomialRectangleCount in Hleft, Hz.
  assert (Hleft0: Znth (j-1) counts 0=0) by lia. rewrite Hleft0. simpl.
  intros r c Hr Hc Hidx.
  assert (r=0) by nia. subst r. replace (0*(limit+1)+c) with c in * by ring.
  destruct (Z.eq_dec c j) as [->|Hne].
  - rewrite !replace_zero_same_any__prefix_boundaries by lia.
    split.
    + destruct (Z.leb_spec j 0); [lia|reflexivity].
    + apply (proj1 (rectangle_axes_zero__prefix_boundaries 0 j k ltac:(lia) ltac:(lia) Hk)).
  - rewrite !replace_nth_diff_any__prefix_boundaries by lia.
    apply (Hp 0 c); try lia; nia.
Qed.
Lemma boundary_prefix_step__prefix_boundaries : forall limit k i j coeff counts v,
  0 < i <= limit -> 0 < j <= limit -> i <= j -> 2 <= k ->
  Zlength coeff = (limit+1)*(limit+1) ->
  Zlength counts = (limit+1)*(limit+1) ->
  PascalPrefixTable limit k (i*(limit+1)+j) coeff counts ->
  v = (if i <? j then 0 else 1) ->
  PascalPrefixTable limit k (i*(limit+1)+(j+1))
    (replace_Znth (i*(limit+1)+j) v coeff)
    (replace_Znth (i*(limit+1)+j)
       (0+Znth ((i-1)*(limit+1)+j) counts 0+
        Znth (i*(limit+1)+j-1) counts 0-
        Znth ((i-1)*(limit+1)+j-1) counts 0) counts).
Proof.
  intros limit k i j coeff counts v Hi Hj Hij Hk Hlc Hlp Hp Hv.
  assert (Hvalue: v=(if j <=? i then LucasBinomialCoefficient i j mod k else 0)).
  { rewrite boundary_coefficient__prefix_boundaries by lia. exact Hv. }
  apply pascal_prefix_write__prefix_boundaries; try lia; auto.
  eapply boundary_interior_cell__prefix_boundaries; eauto.
Qed.
Lemma first_column_step__prefix_boundaries : forall limit k i coeff counts,
  0 < i <= limit -> 2 <= k ->
  Zlength coeff = (limit+1)*(limit+1) ->
  Zlength counts = (limit+1)*(limit+1) ->
  PascalPrefixTable limit k (i*(limit+1)) coeff counts ->
  PascalPrefixTable limit k (i*(limit+1)+1)
    (replace_Znth (i*(limit+1)) 1 coeff)
    (replace_Znth (i*(limit+1)) (0+Znth ((i-1)*(limit+1)) counts 0) counts).
Proof.
  intros limit k i coeff counts Hi Hk Hlc Hlp Hp.
  assert (Hp0: PascalPrefixTable limit k (i*(limit+1)+0) coeff counts) by (rewrite Z.add_0_r; exact Hp).
  pose proof (pascal_prefix_write__prefix_boundaries limit k i 0 coeff counts 1
    (0+Znth ((i-1)*(limit+1)) counts 0) ltac:(lia) ltac:(lia) Hlc Hlp Hp0) as Hw.
  rewrite !Z.add_0_r in Hw. apply Hw.
  - destruct (Z.leb_spec 0 i); [|lia].
    rewrite (proj1 (binomial_boundary_values__prefix_boundaries i 0 ltac:(lia))).
    symmetry. apply Z.mod_small. lia.
  - pose proof (proj2 (Hp (i-1) 0 ltac:(lia) ltac:(lia) ltac:(nia))) as Htop.
    pose proof (proj2 (rectangle_axes_zero__prefix_boundaries (i-1) 0 k ltac:(lia) ltac:(lia) Hk)) as Hzero.
    unfold BinomialRectangleCount in Htop,Hzero.
    replace ((i-1)*(limit+1)+0) with ((i-1)*(limit+1)) in Htop by ring.
    assert (H: Znth ((i-1)*(limit+1)) counts 0=0) by lia. rewrite H.
    apply (proj2 (rectangle_axes_zero__prefix_boundaries i 0 k ltac:(lia) ltac:(lia) Hk)).
Qed.
Lemma origin_step__prefix_boundaries : forall limit k coeff counts,
  0 <= limit -> 2 <= k ->
  Zlength coeff = (limit+1)*(limit+1) ->
  Zlength counts = (limit+1)*(limit+1) ->
  PascalPrefixTable limit k 0 coeff counts ->
  PascalPrefixTable limit k 1 (replace_Znth 0 1 coeff) (replace_Znth 0 0 counts).
Proof.
  intros limit k coeff counts Hl Hk Hlc Hlp Hp.
  change (PascalPrefixTable limit k (0*(limit+1)+(0+1))
    (replace_Znth (0*(limit+1)+0) 1 coeff) (replace_Znth (0*(limit+1)+0) 0 counts)).
  apply pascal_prefix_write__prefix_boundaries; try lia; auto.
  - cbn [LucasBinomialCoefficient LucasNatBinomial]. symmetry. apply Z.mod_small. lia.
  - apply (proj1 (rectangle_axes_zero__prefix_boundaries 0 0 k ltac:(lia) ltac:(lia) Hk)).
Qed.
Lemma pascal_coeff_range__initialization_and_coeff_safety : forall limit k upto coeff counts r c,
  0 <= limit -> 2 <= k -> 0 <= r <= limit -> 0 <= c <= limit ->
  r * (limit + 1) + c < upto -> PascalPrefixTable limit k upto coeff counts ->
  0 <= Znth (r * (limit + 1) + c) coeff 0 < k.
Proof.
 intros limit k upto coeff counts r c Hl Hk Hr Hc Hidx Htable.
 destruct (Htable r c Hr Hc Hidx) as [Hval _]. rewrite Hval.
 destruct (c <=? r); [apply Z.mod_pos_bound; lia | lia].
Qed.
Lemma pascal_prefix_zero__initialization_and_coeff_safety : forall limit k coeff counts,
  0 <= limit -> PascalPrefixTable limit k 0 coeff counts.
Proof.
 unfold PascalPrefixTable. intros limit k coeff counts Hl r c Hr Hc Hidx. nia.
Qed.
Lemma finite_cardinality_as_length__prefix_safety_first :
  forall (A : Type) (P : A -> Prop) (finite : Finite P),
    @set_card A P finite = Z.of_nat (length (@enum A P finite)).
Proof.
  intros A P finite.
  unfold set_card, sum.
  induction (@enum A P finite) as [|x xs IH].
  - reflexivity.
  - change (1 + fold_right (fun (_ : A) (acc : Z) => 1 + acc) 0 xs =
            Z.of_nat (S (length xs))).
    rewrite IH, Nat2Z.inj_succ.
    lia.
Qed.
Lemma finite_cardinality_mono__prefix_safety_first :
  forall (A : Type) (P Q : A -> Prop)
         (finite_p : Finite P) (finite_q : Finite Q),
    (forall x, P x -> Q x) ->
    @set_card A P finite_p <= @set_card A Q finite_q.
Proof.
  intros A P Q finite_p finite_q Hsubset.
  rewrite !finite_cardinality_as_length__prefix_safety_first.
  apply Nat2Z.inj_le, NoDup_incl_length.
  - exact (@enum_nodup A P finite_p).
  - intros x Hin.
    apply (proj1 (@enum_ok A Q finite_q x)), Hsubset.
    exact (proj2 (@enum_ok A P finite_p x) Hin).
Qed.
Lemma binomial_rectangle_bounds__prefix_safety_first :
  forall r c k count,
    0 <= r ->
    0 <= c ->
    BinomialRectangleCount r c k count ->
    0 <= count <= (r + 1) * (c + 1).
Proof.
  intros r c k count Hr Hc Hcount.
  unfold BinomialRectangleCount in Hcount.
  rewrite Hcount.
  split.
  - unfold set_card.
    apply sum_nonneg. intros. lia.
  - set (rectangle := fun ij : Z * Z =>
      0 <= fst ij < r + 1 /\ 0 <= snd ij < c + 1).
    assert (Hcard : # rectangle = (r + 1) * (c + 1)).
    {
      unfold rectangle, set_card.
      rewrite (sum_Z_rect_nested 0 (r + 1) 0 (c + 1) (fun _ _ => 1)).
      rewrite (sum_Z_range_const 0 (c + 1) 1) by lia.
      rewrite sum_Z_range_const by lia.
      ring.
    }
    rewrite <- Hcard.
    apply finite_cardinality_mono__prefix_safety_first.
    intros ij (Hrow & Hcol & _).
    exact (conj Hrow Hcol).
Qed.
Lemma pascal_prefix_cell_bounds__prefix_safety_first :
  forall limit k upto coeff counts r c,
    PascalPrefixTable limit k upto coeff counts ->
    limit <= 2000 ->
    0 <= r <= limit ->
    0 <= c <= limit ->
    r * (limit + 1) + c < upto ->
    0 <= Znth (r * (limit + 1) + c) counts 0 <= 4004001.
Proof.
  intros limit k upto coeff counts r c Htable Hlimit Hr Hc Hindex.
  specialize (Htable r c Hr Hc Hindex) as [_ Hcount].
  pose proof (binomial_rectangle_bounds__prefix_safety_first
    r c k _ ltac:(lia) ltac:(lia) Hcount).
  assert ((r + 1) * (c + 1) <= 2001 * 2001).
  { apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.
Lemma finite_card_as_length__prefix_safety_add :
  forall (A : Type) (P : A -> Prop) (finite : Finite P),
    @set_card A P finite = Z.of_nat (length (@enum A P finite)).
Proof.
  intros A P finite.
  unfold set_card, sum.
  induction (@enum A P finite) as [|x xs IH].
  - reflexivity.
  - change (1 + fold_right (fun (_ : A) acc => 1 + acc) 0 xs =
      Z.of_nat (S (length xs))).
    rewrite Nat2Z.inj_succ, IH. lia.
Qed.
Lemma binomial_rectangle_bounds__prefix_safety_add :
  forall r c k z,
    0 <= r <= 2000 -> 0 <= c <= 2000 ->
    BinomialRectangleCount r c k z ->
    0 <= z <= (r + 1) * (c + 1) /\ (r + 1) * (c + 1) <= 4004001.
Proof.
  intros r c k z Hr Hc Hz.
  set (rectangle := fun ij : Z * Z =>
    0 <= fst ij < r + 1 /\ 0 <= snd ij < c + 1).
  set (included := fun ij : Z * Z =>
    0 <= fst ij < r + 1 /\ 0 <= snd ij < c + 1 /\
    snd ij <= fst ij /\ (k | LucasBinomialCoefficient (fst ij) (snd ij))).
  unfold BinomialRectangleCount in Hz.
  fold included in Hz.
  assert (Hcard : set_card included <= set_card rectangle).
  {
    rewrite !finite_card_as_length__prefix_safety_add.
    apply Nat2Z.inj_le, NoDup_incl_length.
    - apply enum_nodup.
    - intros point Hpoint.
      apply (proj1 (enum_ok point)).
      pose proof (proj2 (enum_ok point) Hpoint) as Hinside.
      unfold included in Hinside.
      unfold rectangle.
      tauto.
  }
  assert (Hrect : set_card rectangle = (r + 1) * (c + 1)).
  {
    unfold set_card, rectangle.
    change (sum (fun p : Z * Z =>
      0 <= fst p < r + 1 /\ 0 <= snd p < c + 1)
      (fun p => (fun _ _ : Z => 1) (fst p) (snd p)) = (r + 1) * (c + 1)).
    rewrite sum_Z_rect_nested.
    rewrite !sum_Z_range_const by lia.
    ring.
  }
  assert (Hnonneg : 0 <= set_card included).
  { unfold set_card. apply sum_nonneg. intros point Hpoint. lia. }
  rewrite Hz.
  split; [lia | nia].
Qed.
Lemma prefix_neighbor_sum_bounds__prefix_safety_add :
  forall limit k coeff counts i j width indicator,
    0 <= limit <= 2000 ->
    0 < i <= limit -> 0 < j <= limit -> width = limit + 1 ->
    PascalPrefixTable limit k (i * width + j) coeff counts ->
    0 <= indicator <= 1 ->
    0 <= indicator + Znth ((i - 1) * width + j) counts 0 +
           Znth (i * width + j - 1) counts 0 <= 8008003.
Proof.
  intros limit k coeff counts i j width indicator Hlimit Hi Hj Hwidth Htable Hind.
  subst width.
  destruct (Htable (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia)) as [_ Htop].
  destruct (Htable i (j - 1) ltac:(lia) ltac:(lia) ltac:(nia)) as [_ Hleft].
  destruct (binomial_rectangle_bounds__prefix_safety_add (i - 1) j k
    (Znth ((i - 1) * (limit + 1) + j) counts 0)
    ltac:(lia) ltac:(lia) Htop) as [Htop_bounds Htop_area].
  destruct (binomial_rectangle_bounds__prefix_safety_add i (j - 1) k
    (Znth (i * (limit + 1) + (j - 1)) counts 0)
    ltac:(lia) ltac:(lia) Hleft) as [Hleft_bounds Hleft_area].
  replace (i * (limit + 1) + j - 1) with (i * (limit + 1) + (j - 1)) by ring.
  lia.
Qed.
Lemma binomial_rectangle_bounds__prefix_safety_subtract :
  forall r c k answer,
    0 <= r <= 2000 -> 0 <= c <= 2000 ->
    BinomialRectangleCount r c k answer ->
    0 <= answer <= (r + 1) * (c + 1) /\ (r + 1) * (c + 1) <= 4004001.
Proof.
  intros r c k answer Hr Hc Hcount.
  set (P := fun ij : Z * Z =>
    0 <= fst ij < r + 1 /\ 0 <= snd ij < c + 1 /\
    snd ij <= fst ij /\ (k | LucasBinomialCoefficient (fst ij) (snd ij))).
  set (Q := fun ij : Z * Z =>
    0 <= fst ij < r + 1 /\ 0 <= snd ij < c + 1).
  unfold BinomialRectangleCount in Hcount.
  fold P in Hcount.
  assert (Hsub : forall p, P p -> Q p) by (unfold P, Q; tauto).
  assert (Hcard : #P <= @set_card _ Q (finite_Z_rect 0 (r + 1) 0 (c + 1))).
  {
    assert (Hfold : forall (xs : list (Z * Z)),
      fold_right (fun _ (acc : Z) => 1 + acc) 0 xs = Z.of_nat (length xs)).
    {
      induction xs as [|x xs IH]; [reflexivity |].
      change (1 + fold_right (fun _ (acc : Z) => 1 + acc) 0 xs =
        Z.of_nat (S (length xs))).
      rewrite IH, Nat2Z.inj_succ. lia.
    }
    unfold set_card, sum. rewrite !Hfold.
    apply Nat2Z.inj_le, NoDup_incl_length.
    - apply enum_nodup.
    - intros p Hin. apply enum_ok, Hsub. apply enum_ok. exact Hin.
  }
  assert (HQ : @set_card _ Q (finite_Z_rect 0 (r + 1) 0 (c + 1)) =
    (r + 1) * (c + 1)).
  {
    unfold set_card, Q. rewrite (sum_Z_rect_nested 0 (r + 1) 0 (c + 1) (fun _ _ => 1)).
    erewrite sum_ext with (g := fun _ => c + 1).
    - rewrite sum_Z_range_const by lia. lia.
    - intros x Hx. rewrite sum_Z_range_const by lia. lia.
  }
  assert (Hnonneg : 0 <= #P).
  { unfold set_card. apply sum_nonneg. intros p Hp. lia. }
  rewrite HQ in Hcard.
  split; [lia | nia].
Qed.
Lemma prefix_subtraction_bounds__prefix_safety_subtract :
  forall limit k coeff counts i j width indicator,
    0 < i <= limit -> 0 < j <= limit ->
    limit <= 2000 -> width = limit + 1 ->
    0 <= indicator <= 1 ->
    PascalPrefixTable limit k (i * width + j) coeff counts ->
    -2147483648 <=
      indicator + Znth ((i - 1) * width + j) counts 0 +
      Znth (i * width + j - 1) counts 0 -
      Znth ((i - 1) * width + j - 1) counts 0 <= 2147483647.
Proof.
  intros limit k coeff counts i j width indicator Hi Hj Hlim Hwidth Hind Htable.
  subst width.
  pose proof (proj2 (Htable (i - 1) j ltac:(lia) ltac:(lia) ltac:(nia))) as Htop.
  pose proof (proj2 (Htable i (j - 1) ltac:(lia) ltac:(lia) ltac:(lia))) as Hleft.
  pose proof (proj2 (Htable (i - 1) (j - 1) ltac:(lia) ltac:(lia) ltac:(nia))) as Hdiag.
  pose proof (binomial_rectangle_bounds__prefix_safety_subtract (i - 1) j k _
    ltac:(lia) ltac:(lia) Htop) as Btop.
  pose proof (binomial_rectangle_bounds__prefix_safety_subtract i (j - 1) k _
    ltac:(lia) ltac:(lia) Hleft) as Bleft.
  pose proof (binomial_rectangle_bounds__prefix_safety_subtract (i - 1) (j - 1) k _
    ltac:(lia) ltac:(lia) Hdiag) as Bdiag.
  replace (i * (limit + 1) + j - 1) with (i * (limit + 1) + (j - 1)) by ring.
  replace ((i - 1) * (limit + 1) + j - 1) with
    ((i - 1) * (limit + 1) + (j - 1)) by ring.
  lia.
Qed.
