From Stdlib Require Import ZArith List.
From AUXLib Require Export ListLib.
From SumLib Require Import Sum ZRange ZRect.
Require Export SimpleC.EE.LLM_bench.Algorithms.lucas_theorem.lucas_theorem_lib.
Import ListNotations.
Local Open Scope Z_scope.

(** Mathematical combinations reuse the repository's established
    [LucasBinomialCoefficient]. Its underlying natural coefficient is proved
    equivalent to the factorial formula by
    [lucas_nat_binomial_factorial__lucas_digit_transition]. *)

(** Original question: number of pairs in the requested rectangle for which
    a mathematical binomial coefficient is divisible by [k]. *)
Definition BinomialDivisibleCount (k n m : Z) : Z :=
  Sum.sum (fun r => 0 <= r < n + 1)
    (fun r => Sum.sum (fun c => 0 <= c < m + 1)
      (fun c => if Sum.prop_dec
          (c <= r /\ (k | LucasBinomialCoefficient r c))
        then 1 else 0)).

(** Shared build/query meaning. The matrix layout is supplied by Array2Lib. *)
Definition BinomialTable (k limit : Z) (table : list (list Z)) : Prop :=
  forall r c, 0 <= r <= limit -> 0 <= c <= limit ->
    Znth c (Znth r table nil) 0 = BinomialDivisibleCount k r c.

(** In-place Pascal row: columns through [cut] retain degree-1 and columns
    after it already hold degree. No C execution is replayed here. *)
Definition RollingBinomialResidues
    (k degree extent cut : Z) (row : list Z) : Prop :=
  forall c, 0 <= c < extent ->
    Znth c row 0 =
      (if Z_le_dec c cut
       then LucasBinomialCoefficient (degree - 1) c
       else LucasBinomialCoefficient degree c) mod k.

(** Mathematical contents of the completed row-major prefix. The native
    matrix passes [concat rows] here; its ownership stays in [IntArray2.full]
    and uncomputed cells may retain arbitrary initialized values. *)
Definition BinomialPrefix
    (k width done : Z) (prefix : list Z) : Prop :=
  forall r c, 0 <= r < width -> 0 <= c < width ->
    r * width + c < done ->
    Znth (r * width + c) prefix 0 = BinomialDivisibleCount k r c.

From Stdlib Require Import Lia.
Lemma binomial_count_rectangle_step__prefix_count : forall k i j,
  1 <= i -> 1 <= j ->
  BinomialDivisibleCount k i j =
  BinomialDivisibleCount k (i-1) j +
  BinomialDivisibleCount k i (j-1) -
  BinomialDivisibleCount k (i-1) (j-1) +
  (if Sum.prop_dec (j <= i /\ (k | LucasBinomialCoefficient i j))
   then 1 else 0).
Proof.
  intros k i j Hi Hj. unfold BinomialDivisibleCount.
  replace (i-1+1) with i by lia.
  replace (j-1+1) with j by lia.
  rewrite !(sum_Z_range_extend_right 0 i) by lia.
  rewrite (sum_Z_range_extend_right 0 j
    (fun c => if Sum.prop_dec (c <= i /\ (k | LucasBinomialCoefficient i c))
              then 1 else 0)) by lia.
  ring.
Qed.
Lemma binomial_count_bounds__prefix_count : forall k r c,
  0 <= r <= 2000 -> 0 <= c <= 2000 ->
  0 <= BinomialDivisibleCount k r c <= 4004001.
Proof.
  intros k r c Hr Hc. unfold BinomialDivisibleCount.
  assert (Hinner : forall x, 0 <= x < r+1 ->
    0 <= Sum.sum (fun y => 0 <= y < c+1)
      (fun y => if Sum.prop_dec (y <= x /\ (k | LucasBinomialCoefficient x y))
                then 1 else 0) <= c+1).
  { intros x Hx.
    pose proof (sum_Z_range_bounds 0 (c+1)
      (fun y => if Sum.prop_dec (y <= x /\ (k | LucasBinomialCoefficient x y))
                then 1 else 0) 0 1) as H.
    assert (Hbit : forall y, 0 <= y < c+1 ->
      0 <= (if Sum.prop_dec (y <= x /\ (k | LucasBinomialCoefficient x y))
             then 1 else 0) <= 1).
    { intros y Hy. destruct (Sum.prop_dec _); lia. }
    specialize (H ltac:(lia) Hbit). lia. }
  pose proof (sum_Z_range_bounds 0 (r+1)
    (fun x => Sum.sum (fun y => 0 <= y < c+1)
      (fun y => if Sum.prop_dec (y <= x /\ (k | LucasBinomialCoefficient x y))
                then 1 else 0)) 0 (c+1) ltac:(lia) Hinner) as Houter.
  assert (Hprod : (r+1)*(c+1) <= 2001*2001).
  { apply Z.mul_le_mono_nonneg; lia. }
  lia.
Qed.
Lemma rolling_zero_divisibility__prefix_count : forall k i width rs j,
  0 < k -> 0 < j < width ->
  RollingBinomialResidues k i width 0 rs ->
  (Znth j rs 0 = 0 <-> (k | LucasBinomialCoefficient i j)).
Proof.
  intros k i width rs j Hk Hj Hrow.
  unfold RollingBinomialResidues in Hrow.
  specialize (Hrow j ltac:(lia)).
  destruct (Z_le_dec j 0); [lia|].
  rewrite Hrow. apply Z.mod_divide. lia.
Qed.
Lemma flat_index_unique__prefix_count : forall width r c i j,
  0 < width -> 0 <= c < width -> 0 <= j < width ->
  r * width + c = i * width + j -> r=i /\ c=j.
Proof.
  intros width r c i j Hw Hc Hj Heq.
  assert (Hr : r=i).
  { destruct (Z_lt_ge_dec r i) as [Hlt|Hge].
    - assert (Hmul : (r+1)*width <= i*width).
      { apply Z.mul_le_mono_nonneg_r; lia. }
      replace ((r+1)*width) with (r*width+width) in Hmul by ring.
      lia.
    - destruct (Z.eq_dec r i); [assumption|].
      assert (Hmul : (i+1)*width <= r*width).
      { apply Z.mul_le_mono_nonneg_r; lia. }
      replace ((i+1)*width) with (i*width+width) in Hmul by ring.
      lia. }
  split; lia.
Qed.
Lemma binomial_prefix_append__prefix_count : forall k width i j ps v,
  0 < width -> 0 <= i < width -> 0 <= j < width ->
  Zlength ps = i*width+j ->
  BinomialPrefix k width (i*width+j) ps ->
  (forall p, 0 <= p < i*width+j -> 0 <= Znth p ps 0 <= 4004001) ->
  v = BinomialDivisibleCount k i j -> 0 <= v <= 4004001 ->
  BinomialPrefix k width (i*width+(j+1)) (ps++[v]) /\
  (forall p, 0 <= p < i*width+(j+1) ->
     0 <= Znth p (ps++[v]) 0 <= 4004001).
Proof.
  intros k width i j ps v Hw Hi Hj Hlen Hpre Hbound Hv Hvb.
  split.
  - unfold BinomialPrefix in *. intros r c Hr Hc Hp.
    assert (Hnonneg : 0 <= r*width+c).
    { pose proof (Z.mul_nonneg_nonneg r width ltac:(lia) ltac:(lia)); lia. }
    destruct (Z_lt_ge_dec (r*width+c) (i*width+j)) as [Hold|Hnew].
    + rewrite app_Znth1 by lia. apply Hpre; assumption.
    + assert (Heq : r*width+c=i*width+j) by lia.
      destruct (flat_index_unique__prefix_count width r c i j Hw Hc Hj Heq)
        as [Hr' Hc']. subst r c.
      rewrite app_Znth2 by lia. rewrite Hlen.
      replace (i*width+j-(i*width+j)) with 0 by lia. exact Hv.
  - intros p Hp. destruct (Z_lt_ge_dec p (i*width+j)) as [Hold|Hnew].
    + rewrite app_Znth1 by lia. apply Hbound. lia.
    + assert (Heq : p=i*width+j) by lia. subst p.
      rewrite app_Znth2 by lia. rewrite Hlen.
      replace (i*width+j-(i*width+j)) with 0 by lia. exact Hvb.
Qed.
Lemma binomial_prefix_next_value__prefix_count : forall k width i j ps bit,
  0 < width -> 1 <= i < width -> 1 <= j < width ->
  BinomialPrefix k width (i*width+j) ps ->
  (if Sum.prop_dec (j<=i /\ (k | LucasBinomialCoefficient i j))
   then 1 else 0) = bit ->
  Znth ((i-1)*width+j) ps 0 + Znth (i*width+j-1) ps 0 -
    Znth ((i-1)*width+j-1) ps 0 + bit = BinomialDivisibleCount k i j.
Proof.
  intros k width i j ps bit Hw Hi Hj Hpre Hbit.
  unfold BinomialPrefix in Hpre.
  assert (Hup : Znth ((i-1)*width+j) ps 0 = BinomialDivisibleCount k (i-1) j).
  { apply Hpre; lia. }
  assert (Hleft : Znth (i*width+j-1) ps 0 = BinomialDivisibleCount k i (j-1)).
  { replace (i*width+j-1) with (i*width+(j-1)) by ring.
    apply Hpre; lia. }
  assert (Hdiag : Znth ((i-1)*width+j-1) ps 0 = BinomialDivisibleCount k (i-1) (j-1)).
  { replace ((i-1)*width+j-1) with ((i-1)*width+(j-1)) by ring.
    apply Hpre; lia. }
  rewrite Hup, Hleft, Hdiag.
  pose proof (binomial_count_rectangle_step__prefix_count k i j ltac:(lia) ltac:(lia)) as Hstep.
  rewrite Hbit in Hstep. lia.
Qed.
Lemma binomial_rows_chunks__table_result : forall (n : nat) m (flat : list Z),
  0 <= m -> Zlength flat = Z.of_nat n * m ->
  exists rows : list (list Z),
    Zlength rows = Z.of_nat n /\
    Forall (fun row => Zlength row = m) rows /\
    concat rows = flat /\
    (forall r c, 0 <= r < Z.of_nat n -> 0 <= c < m ->
      Znth c (Znth r rows nil) 0 = Znth (r*m+c) flat 0).
Proof.
  induction n as [|n IH]; intros m flat Hm Hlen.
  - assert (flat = nil) as ->.
    { destruct flat; auto. rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg flat). simpl in Hlen. lia. }
    exists nil. repeat split; try reflexivity; try constructor; intros; lia.
  - assert (Hnm : 0 <= Z.of_nat n) by lia.
    assert (Hmle : m <= Zlength flat) by (rewrite Hlen, Nat2Z.inj_succ; nia).
    assert (Htail : Zlength (sublist m (Zlength flat) flat) = Z.of_nat n * m).
    { rewrite Zlength_sublist by lia. rewrite Hlen, Nat2Z.inj_succ. ring. }
    destruct (IH m (sublist m (Zlength flat) flat) Hm Htail)
      as [rows [Hr [Hshape [Hconcat Hobs]]]].
    exists (sublist 0 m flat :: rows).
    split; [rewrite Zlength_cons, Hr, Nat2Z.inj_succ; lia|].
    split.
    { constructor; [rewrite Zlength_sublist by lia; lia|exact Hshape]. }
    split.
    { simpl. rewrite Hconcat.
      rewrite <- (sublist_split 0 (Zlength flat) m flat) by lia.
      apply sublist_self. reflexivity. }
    intros r c Hrng Hc.
    destruct (Z.eq_dec r 0) as [->|Hnz].
    + rewrite Znth0_cons. rewrite Znth_sublist0 by lia.
      f_equal; ring.
    + rewrite Znth_cons by lia.
      rewrite Hobs by (rewrite ?Nat2Z.inj_succ in Hrng; lia).
      rewrite Znth_sublist by (rewrite ?Hlen, ?Nat2Z.inj_succ; nia).
      f_equal; ring.
Qed.
Lemma binomial_concat_length__table_result : forall rows m,
  Forall (fun row : list Z => Zlength row = m) rows ->
  Zlength (concat rows) = Zlength rows * m.
Proof.
  intros rows m H. induction H; simpl.
  - rewrite Zlength_nil. ring.
  - rewrite Zlength_app, Zlength_cons, H, IHForall. ring.
Qed.
Lemma binomial_prefix_to_table__table_result : forall k limit flat rows,
  0 <= limit ->
  BinomialPrefix k (limit+1) ((limit+1)*(limit+1)) flat ->
  (forall r c, 0 <= r < limit+1 -> 0 <= c < limit+1 ->
    Znth c (Znth r rows nil) 0 = Znth (r*(limit+1)+c) flat 0) ->
  (forall p, 0 <= p < (limit+1)*(limit+1) ->
    0 <= Znth p flat 0 <= 4004001) ->
  BinomialTable k limit rows /\
  (forall r c, 0 <= r <= limit -> 0 <= c <= limit ->
    0 <= Znth c (Znth r rows nil) 0 <= 4004001).
Proof.
  intros k limit flat rows Hl Hprefix Hobs Hbound.
  assert (Hindex : forall r c, 0 <= r <= limit -> 0 <= c <= limit ->
    0 <= r*(limit+1)+c < (limit+1)*(limit+1)).
  { intros r c Hr Hc. nia. }
  split.
  - unfold BinomialTable. intros r c Hr Hc.
    rewrite Hobs by lia. apply Hprefix; try lia.
    apply (proj2 (Hindex r c Hr Hc)).
  - intros r c Hr Hc. rewrite Hobs by lia. apply Hbound, Hindex; assumption.
Qed.
Lemma binomial_pascal_z__rolling_pascal :
  forall degree column,
    1 <= degree -> 1 <= column ->
    LucasBinomialCoefficient degree column =
      LucasBinomialCoefficient (degree - 1) column +
      LucasBinomialCoefficient (degree - 1) (column - 1).
Proof.
  intros degree column Hd Hc.
  unfold LucasBinomialCoefficient.
  assert (Hd' : Z.to_nat degree = S (Z.to_nat (degree - 1))).
  { replace degree with (Z.succ (degree - 1)) at 1 by lia.
    rewrite Z2Nat.inj_succ by lia. reflexivity. }
  assert (Hc' : Z.to_nat column = S (Z.to_nat (column - 1))).
  { replace column with (Z.succ (column - 1)) at 1 by lia.
    rewrite Z2Nat.inj_succ by lia. reflexivity. }
  rewrite Hd', Hc'.
  cbn [LucasNatBinomial].
  rewrite Nat2Z.inj_add. lia.
Qed.
Lemma rolling_residues_replace_step__rolling_pascal :
  forall k degree extent cut row,
    0 < k -> 1 <= degree -> 1 <= cut < extent ->
    Zlength row = extent ->
    RollingBinomialResidues k degree extent cut row ->
    (forall c, 0 <= c < extent -> 0 <= Znth c row 0 < k) ->
    let value := Z.rem (Znth cut row 0 + Znth (cut - 1) row 0) k in
    RollingBinomialResidues k degree extent (cut - 1)
      (replace_Znth cut value row) /\
    (forall c, 0 <= c < extent ->
      0 <= Znth c (replace_Znth cut value row) 0 < k).
Proof.
  intros k degree extent cut row Hk Hd Hcut Hlen Hroll Hrange value.
  pose proof (Hrange cut ltac:(lia)) as Hcur.
  pose proof (Hrange (cut - 1) ltac:(lia)) as Hprev.
  assert (Hvalue : value = LucasBinomialCoefficient degree cut mod k).
  { unfold value.
    rewrite Z.rem_mod_nonneg by lia.
    unfold RollingBinomialResidues in Hroll.
    pose proof (Hroll cut ltac:(lia)) as Hcur'.
    pose proof (Hroll (cut - 1) ltac:(lia)) as Hprev'.
    destruct (Z_le_dec cut cut); [|lia].
    destruct (Z_le_dec (cut - 1) cut); [|lia].
    rewrite Hcur', Hprev'.
    rewrite <- Z.add_mod by lia.
    rewrite (binomial_pascal_z__rolling_pascal degree cut Hd ltac:(lia)).
    reflexivity. }
  split.
  - intros c Hc.
    destruct (Z.eq_dec c cut) as [->|Hneq].
    + rewrite Znth_replace_Znth_Same by lia.
      destruct (Z_le_dec cut (cut - 1)); [lia|exact Hvalue].
    + rewrite Znth_replace_Znth_Diff by lia.
      specialize (Hroll c Hc).
      unfold RollingBinomialResidues in Hroll.
      destruct (Z_le_dec c (cut - 1));
        destruct (Z_le_dec c cut); try lia; exact Hroll.
  - intros c Hc.
    destruct (Z.eq_dec c cut) as [->|Hneq].
    + rewrite Znth_replace_Znth_Same by lia.
      rewrite Hvalue. apply Z.mod_pos_bound. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply Hrange; exact Hc.
Qed.
Lemma binomial_count_first_row_zero__initialization :
  forall k m, 2 <= k -> 0 <= m ->
    BinomialDivisibleCount k 0 m = 0.
Proof.
  intros k m Hk Hm.
  unfold BinomialDivisibleCount.
  apply sum_Z_range_eq_zero. intros r Hr.
  assert (r = 0) by lia. subst r.
  apply sum_Z_range_eq_zero. intros c Hc.
  destruct (Sum.prop_dec (c <= 0 /\ (k | LucasBinomialCoefficient 0 c)))
    as [[Hcle Hdiv] | Hnot]; [|reflexivity].
  assert (c = 0) by lia. subst c.
  change (k | 1) in Hdiv.
  assert (Hmod : 1 mod k = 0).
  { apply (proj2 (Z.mod_divide 1 k ltac:(lia))). exact Hdiv. }
  rewrite Z.mod_small in Hmod by lia. lia.
Qed.
Lemma binomial_initial_row__initialization :
  forall k limit rs,
    0 <= limit -> 2 <= k ->
    Zlength rs = limit + 1 ->
    (forall c, 0 <= c < limit + 1 -> Znth c rs 0 = 0) ->
    RollingBinomialResidues k 1 (limit + 1) limit (replace_Znth 0 1 rs) /\
    (forall c, 0 <= c < limit + 1 ->
      0 <= Znth c (replace_Znth 0 1 rs) 0 < k).
Proof.
  intros k limit rs Hlim Hk Hlen Hzero.
  assert (Hobs : forall c, 0 <= c < limit + 1 ->
    Znth c (replace_Znth 0 1 rs) 0 =
      (if Z.eq_dec c 0 then 1 else 0)).
  { intros c Hc. destruct (Z.eq_dec c 0) as [->|Hne].
    - apply Znth_replace_Znth_Same. lia.
    - rewrite Znth_replace_Znth_Diff by lia. apply Hzero; exact Hc. }
  split.
  - unfold RollingBinomialResidues. intros c Hc.
    rewrite Hobs by exact Hc.
    destruct (Z_le_dec c limit) as [Hle|Hle]; [|lia].
    replace (1 - 1) with 0 by lia.
    destruct (Z.eq_dec c 0) as [->|Hne].
    + change (1 = 1 mod k). symmetry. apply Z.mod_small. lia.
    + unfold LucasBinomialCoefficient.
      change (0 = Z.of_nat (LucasNatBinomial 0 (Z.to_nat c)) mod k).
      destruct (Z.to_nat c) eqn:Hnat; [lia|].
      simpl LucasNatBinomial. rewrite Z.mod_0_l by lia. reflexivity.
  - intros c Hc. rewrite Hobs by exact Hc.
    destruct (Z.eq_dec c 0); lia.
Qed.
Lemma binomial_initial_prefix__initialization :
  forall k width ps,
    2 <= k -> 0 < width ->
    (forall c, 0 <= c < width -> Znth c ps 0 = 0) ->
    BinomialPrefix k width width ps.
Proof.
  intros k width ps Hk Hw Hzero.
  unfold BinomialPrefix. intros r c Hr Hc Hindex.
  assert (r = 0) by nia. subst r.
  replace (0 * width + c) with c by ring.
  rewrite Hzero by exact Hc.
  symmetry. apply binomial_count_first_row_zero__initialization; lia.
Qed.
Lemma binomial_coefficient_zero__loop_boundaries :
  forall n, LucasBinomialCoefficient n 0 = 1.
Proof.
  intros n. unfold LucasBinomialCoefficient.
  change (Z.of_nat (LucasNatBinomial (Z.to_nat n) 0) = 1).
  rewrite lucas_nat_binomial_zero__digit_final_residue. reflexivity.
Qed.
Lemma binomial_count_first_column_zero__loop_boundaries :
  forall k n, 2 <= k -> 0 <= n -> BinomialDivisibleCount k n 0 = 0.
Proof.
  intros k n Hk Hn. unfold BinomialDivisibleCount.
  apply sum_Z_range_eq_zero. intros r Hr.
  rewrite sum_Z_range_single.
  destruct (Sum.prop_dec (0 <= r /\ (k | LucasBinomialCoefficient r 0)))
    as [[Hrange Hdiv] | Hnot]; [|reflexivity].
  rewrite binomial_coefficient_zero__loop_boundaries in Hdiv.
  pose proof (Z.divide_pos_le k 1 ltac:(lia) Hdiv). lia.
Qed.
Lemma binomial_row_start_unique__loop_boundaries :
  forall r i width c,
    0 <= r -> 0 <= i -> 0 < width -> 0 <= c < width ->
    r * width + c = i * width -> r = i /\ c = 0.
Proof.
  intros r i width c Hr Hi Hw Hc Heq.
  destruct (Z_lt_ge_dec r i) as [Hlt|Hge].
  - assert (Hm : (r + 1) * width <= i * width).
    { apply Z.mul_le_mono_nonneg_r; lia. }
    replace ((r + 1) * width) with (r * width + width) in Hm by ring.
    lia.
  - destruct (Z_lt_ge_dec i r) as [Hlt|Hge2].
    + assert (Hm : (i + 1) * width <= r * width).
      { apply Z.mul_le_mono_nonneg_r; lia. }
      replace ((i + 1) * width) with (i * width + width) in Hm by ring.
      lia.
    + assert (r = i) by lia. subst r. split; [reflexivity|lia].
Qed.
Lemma binomial_prefix_append_zero_column__loop_boundaries :
  forall k i width ps,
    2 <= k -> 0 <= i < width -> 0 < width ->
    Zlength ps = i * width ->
    BinomialPrefix k width (i * width) ps ->
    (forall p, 0 <= p < i * width -> 0 <= Znth p ps 0 <= 4004001) ->
    BinomialPrefix k width (i * width + 1) (ps ++ [0]) /\
    (forall p, 0 <= p < i * width + 1 ->
      0 <= Znth p (ps ++ [0]) 0 <= 4004001).
Proof.
  intros k i width ps Hk Hi Hw Hlen Hprefix Hbounds.
  split.
  - intros r c Hr Hc Hdone.
    assert (Hidx : 0 <= r * width + c).
    { pose proof (Z.mul_nonneg_nonneg r width ltac:(lia) ltac:(lia)). lia. }
    destruct (Z_lt_ge_dec (r * width + c) (i * width)) as [Hold|Hnew].
    + rewrite app_Znth1 by lia. apply Hprefix; assumption.
    + assert (Heq : r * width + c = i * width) by lia.
      destruct (binomial_row_start_unique__loop_boundaries
        r i width c ltac:(lia) ltac:(lia) Hw Hc Heq) as [Hri Hc0].
      subst r c. rewrite app_Znth2 by lia.
      replace (i * width + 0 - Zlength ps) with 0 by lia.
      rewrite Znth0_cons. symmetry.
      apply binomial_count_first_column_zero__loop_boundaries; lia.
  - intros p Hp.
    destruct (Z_lt_ge_dec p (i * width)) as [Hold|Hnew].
    + rewrite app_Znth1 by lia. apply Hbounds. lia.
    + assert (Hp0 : p - Zlength ps = 0) by lia.
      rewrite app_Znth2 by lia. rewrite Hp0, Znth0_cons. lia.
Qed.
Lemma rolling_residues_degree_advance__loop_boundaries :
  forall k i width limit row,
    1 <= i -> width = limit + 1 -> 0 < width ->
    RollingBinomialResidues k i width 0 row ->
    RollingBinomialResidues k (i + 1) width limit row.
Proof.
  intros k i width limit row Hi Hwidth Hw Hrow c Hc.
  specialize (Hrow c Hc). rewrite Hrow.
  destruct (Z_le_dec c limit) as [Hcle|Hcgt]; [|lia].
  destruct (Z_le_dec c 0) as [Hc0|Hcpos].
  - assert (c = 0) by lia. subst c.
    rewrite !binomial_coefficient_zero__loop_boundaries. reflexivity.
  - replace (i + 1 - 1) with i by lia. reflexivity.
Qed.
Lemma binomial_loop_address_bounds__loop_boundaries :
  forall limit i width,
    0 <= limit -> width = limit + 1 -> 1 <= i <= limit ->
    0 <= i * width /\ i * width < width * width /\
    i * width + width <= width * width /\
    0 <= (i - 1) * width /\ i + 1 <= width.
Proof.
  intros limit i width Hlimit Hwidth Hi.
  assert (Hw : 0 < width) by lia.
  assert (Hm : (i + 1) * width <= width * width).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  replace ((i + 1) * width) with (i * width + width) in Hm by ring.
  assert (H0 : 0 <= i * width).
  { apply Z.mul_nonneg_nonneg; lia. }
  assert (Hprev : 0 <= (i - 1) * width).
  { apply Z.mul_nonneg_nonneg; lia. }
  repeat split; lia.
Qed.

Lemma sum_ge_term__query_semantic_length : forall low high f x,
  low <= x < high ->
  (forall y, low <= y < high -> 0 <= f y) ->
  f x <= Sum.sum (fun y => low <= y < high) f.
Proof.
  intros low high f x Hx Hnonneg.
  rewrite (sum_Z_range_split low x high f) by lia.
  rewrite (sum_Z_range_cons x high f) by lia.
  pose proof (sum_Z_range_lower_bound low x f 0 ltac:(lia)
    ltac:(intros y Hy; apply Hnonneg; lia)) as Hleft.
  pose proof (sum_Z_range_lower_bound (x+1) high f 0 ltac:(lia)
    ltac:(intros y Hy; apply Hnonneg; lia)) as Hright.
  lia.
Qed.
Lemma binomial_count_positive__query_semantic_length : forall k n m,
  2 <= k <= 21 -> k <= n -> 1 <= m ->
  0 < BinomialDivisibleCount k n m.
Proof.
  intros k n m Hk Hn Hm.
  assert (Hcoef : LucasBinomialCoefficient k 1 = k).
  { unfold LucasBinomialCoefficient.
    change (Z.of_nat (LucasNatBinomial (Z.to_nat k) 1) = k).
    rewrite lucas_nat_binomial_one__digit_final_residue.
    apply Z2Nat.id. lia. }
  unfold BinomialDivisibleCount.
  assert (Hnonneg : forall r c,
    0 <= (if Sum.prop_dec (c <= r /\ (k | LucasBinomialCoefficient r c))
           then 1 else 0)).
  { intros r c. destruct (Sum.prop_dec _); lia. }
  pose proof (sum_ge_term__query_semantic_length 0 (m+1)
    (fun c => if Sum.prop_dec (c <= k /\ (k | LucasBinomialCoefficient k c))
              then 1 else 0) 1 ltac:(lia)
    ltac:(intros c Hc; apply Hnonneg)) as Hinner.
  assert (Hone :
    (if Sum.prop_dec (1 <= k /\ (k | LucasBinomialCoefficient k 1))
     then 1 else 0) = 1).
  { destruct (Sum.prop_dec _) as [Hyes|Hno]; [reflexivity|].
    exfalso. apply Hno. split; [lia|]. rewrite Hcoef. apply Z.divide_refl. }
  cbv beta in Hinner. rewrite Hone in Hinner.
  pose proof (sum_ge_term__query_semantic_length 0 (n+1)
    (fun r => Sum.sum (fun c => 0 <= c < m+1)
      (fun c => if Sum.prop_dec (c <= r /\ (k | LucasBinomialCoefficient r c))
                then 1 else 0)) k ltac:(lia)
    ltac:(intros r Hr;
      pose proof (sum_Z_range_lower_bound 0 (m+1)
        (fun c => if Sum.prop_dec (c <= r /\ (k | LucasBinomialCoefficient r c))
                  then 1 else 0) 0 ltac:(lia)
        ltac:(intros c Hc; apply Hnonneg)); lia)) as Houter.
  cbv beta in Houter. lia.
Qed.
Lemma binomial_table_outer_length__query_semantic_length : forall k table,
  2 <= k <= 21 -> BinomialTable k 2000 table ->
  2000 < Zlength table.
Proof.
  intros k table Hk Htable.
  destruct (Z_lt_ge_dec 2000 (Zlength table)) as [Hlt|Hge]; [exact Hlt|].
  pose proof (binomial_count_positive__query_semantic_length
    k 2000 2000 Hk ltac:(lia) ltac:(lia)) as Hpositive.
  specialize (Htable 2000 2000 ltac:(lia) ltac:(lia)).
  assert (Hnil : Znth 2000 table nil = nil).
  { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Hge. lia. }
  rewrite Hnil in Htable. change (0 = BinomialDivisibleCount k 2000 2000) in Htable.
  lia.
Qed.
Lemma binomial_concat_observe__native_prefix_transition : forall rows w r c d,
  Forall (fun row : list Z => Zlength row = w) rows ->
  0 < w -> 0 <= r < Zlength rows -> 0 <= c < w ->
  Znth c (Znth r rows d) 0 = Znth (r*w+c) (concat rows) 0.
Proof.
  intros rows w r c d Hshape. revert r c.
  induction Hshape as [|row rows Hrow Hrows IH]; intros r c Hw Hr Hc.
  - rewrite Zlength_nil in Hr. lia.
  - simpl concat. rewrite Zlength_cons in Hr.
    destruct (Z.eq_dec r 0) as [->|Hnz].
    + rewrite Znth0_cons. replace (0*w+c) with c by ring.
      rewrite app_Znth1 by lia. reflexivity.
    + rewrite Znth_cons by lia. rewrite IH by lia.
      rewrite app_Znth2 by nia. rewrite Hrow.
      f_equal; ring.
Qed.
Lemma binomial_concat_nested_update__native_prefix_transition : forall rows w i j v d,
  Forall (fun row : list Z => Zlength row = w) rows ->
  0 < w -> 0 <= i < Zlength rows -> 0 <= j < w ->
  concat (replace_Znth i (replace_Znth j v (Znth i rows d)) rows) =
  replace_Znth (i*w+j) v (concat rows).
Proof.
  intros rows w i j v d Hshape. revert i.
  induction Hshape as [|row rows Hrow Hrows IH]; intros i Hw Hi Hj.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi.
    destruct (Z.eq_dec i 0) as [->|Hnz].
    + rewrite Znth0_cons. change (replace_Znth j v row ++ concat rows =
        replace_Znth (0*w+j) v (row ++ concat rows)).
      replace (0*w+j) with j by ring.
      rewrite replace_Znth_app_l by lia. reflexivity.
    + rewrite Znth_cons by lia. rewrite replace_Znth_cons by lia.
      simpl concat. rewrite IH by lia.
      rewrite replace_Znth_app_r by nia.
      rewrite (replace_Znth_nothing (i*w+j) row v ltac:(nia)). rewrite Hrow.
      replace (i*w+j-w) with ((i-1)*w+j) by ring. reflexivity.
Qed.
Lemma binomial_prefix_replace_step__native_prefix_transition : forall k w i j flat v,
  0 < w -> 0 <= i < w -> 0 <= j < w ->
  i*w+j < Zlength flat ->
  BinomialPrefix k w (i*w+j) flat ->
  (forall p, 0 <= p < i*w+j -> 0 <= Znth p flat 0 <= 4004001) ->
  v = BinomialDivisibleCount k i j -> 0 <= v <= 4004001 ->
  BinomialPrefix k w (i*w+j+1) (replace_Znth (i*w+j) v flat) /\
  (forall p, 0 <= p < i*w+j+1 ->
    0 <= Znth p (replace_Znth (i*w+j) v flat) 0 <= 4004001).
Proof.
  intros k w i j flat v Hw Hi Hj Hlen Hprefix Hbounds Hv Hvb.
  assert (Hidx : 0 <= i*w+j) by nia.
  split.
  - intros r c Hr Hc Hp.
    destruct (Z_lt_ge_dec (r*w+c) (i*w+j)) as [Hold|Hnew].
    + rewrite Znth_replace_Znth_Diff by nia. apply Hprefix; assumption.
    + assert (Heq : r*w+c=i*w+j) by lia.
      destruct (flat_index_unique__prefix_count w r c i j Hw Hc Hj Heq)
        as [-> ->]. rewrite Znth_replace_Znth_Same by lia. exact Hv.
  - intros p Hp. destruct (Z_lt_ge_dec p (i*w+j)) as [Hold|Hnew].
    + rewrite Znth_replace_Znth_Diff by lia. apply Hbounds; lia.
    + assert (p=i*w+j) as -> by lia.
      rewrite Znth_replace_Znth_Same by lia. exact Hvb.
Qed.
Lemma binomial_update_shape_undo__native_prefix_transition : forall rows i j v d w,
  0 <= i < Zlength rows ->
  Forall (fun row : list Z => Zlength row = w)
    (replace_Znth i (replace_Znth j v (Znth i rows d)) rows) ->
  Forall (fun row : list Z => Zlength row = w) rows.
Proof.
  induction rows as [|row rows IH]; intros i j v d w Hi Hshape.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi.
    destruct (Z.eq_dec i 0) as [->|Hnz].
    + rewrite Znth0_cons in Hshape.
      change (Forall (fun row : list Z => Zlength row = w)
        (replace_Znth j v row :: rows)) in Hshape.
      apply Forall_cons_iff in Hshape. destruct Hshape as [Hhead Htail].
      constructor; [rewrite Zlength_replace_Znth in Hhead; exact Hhead|exact Htail].
    + rewrite Znth_cons in Hshape by lia.
      rewrite replace_Znth_cons in Hshape by lia.
      apply Forall_cons_iff in Hshape. destruct Hshape as [Hhead Htail].
      constructor; [exact Hhead|]. eapply IH; eauto; lia.
Qed.
Lemma binomial_concat_observation__matrix_safety : forall rows w r c d,
  Forall (fun row : list Z => Zlength row = w) rows ->
  0 <= r < Zlength rows -> 0 <= c < w ->
  Znth c (Znth r rows d) 0 = Znth (r*w+c) (concat rows) 0.
Proof.
  intros rows w. induction rows as [|row rows IH]; intros r c d Hshape Hr Hc.
  - rewrite Zlength_nil in Hr. lia.
  - inversion Hshape as [|a l Hrow Hrows].
    rewrite Zlength_cons in Hr. simpl concat.
    destruct (Z.eq_dec r 0) as [->|Hnz].
    + rewrite Znth0_cons. rewrite app_Znth1 by (rewrite Hrow; lia).
      f_equal; ring.
    + rewrite Znth_cons by lia.
      rewrite app_Znth2 by (rewrite Hrow; nia).
      rewrite Hrow.
      replace (r*w+c-w) with ((r-1)*w+c) by ring.
      apply IH; try assumption; lia.
Qed.
Lemma binomial_native_completed_bounds__matrix_safety : forall w rows done,
  Forall (fun row : list Z => Zlength row = w) rows -> Zlength rows = w ->
  (forall p, 0 <= p < done -> 0 <= Znth p (concat rows) 0 <= 4004001) ->
  forall r c d, 0 <= r < w -> 0 <= c < w ->
      0 <= r*w+c < done -> 0 <= Znth c (Znth r rows d) 0 <= 4004001.
Proof.
  intros w rows done Hshape Hlen Hbound r c d Hr Hc Hidx.
  rewrite (binomial_concat_observation__matrix_safety rows w r c d Hshape) by lia.
  apply Hbound. exact Hidx.
Qed.
Lemma binomial_first_row_concat__matrix_initialization : forall rows width c,
  0 < width -> Zlength (Znth 0 rows nil) = width ->
  0 <= c < width ->
  Znth c (concat rows) 0 = Znth c (Znth 0 rows nil) 0.
Proof.
  intros rows width c Hw Hlen Hc.
  destruct rows as [|head tail].
  - simpl in Hlen. rewrite Zlength_nil in Hlen. lia.
  - rewrite Znth0_cons in *. simpl concat.
    rewrite app_Znth1 by lia. reflexivity.
Qed.
Lemma binomial_concat_observation__matrix_final_result : forall rows m,
  0 < m -> Forall (fun row : list Z => Zlength row = m) rows ->
  forall r c, 0 <= r < Zlength rows -> 0 <= c < m ->
    Znth c (Znth r rows nil) 0 = Znth (r*m+c) (concat rows) 0.
Proof.
  intros rows m Hm Hshape. induction Hshape as [|row rows Hrow Hrows IH].
  - intros r c Hr Hc. rewrite Zlength_nil in Hr. lia.
  - intros r c Hr Hc. rewrite Zlength_cons in Hr. simpl concat.
    destruct (Z.eq_dec r 0) as [->|Hnz].
    + rewrite Znth0_cons, app_Znth1 by lia.
      replace (0*m+c) with c by ring. reflexivity.
    + rewrite Znth_cons by lia. rewrite IH by lia.
      rewrite app_Znth2 by (rewrite Hrow; nia).
      rewrite Hrow. f_equal; ring.
Qed.
