From Stdlib Require Import ZArith List.
From AUXLib Require Export ListLib.
From SumLib Require Export Sum ZRange FiniteExtra.
Require Export SimpleC.EE.LLM_bench.Codeforces.GridGraphInstances.
Require Export GraphLib.reachable.vpath.
Import ListNotations.
Local Open Scope Z_scope.

(* The vertices are the cells of the original rectangle.  An edge is one
   right or down move; this graph does not mention the implementation. *)
Definition game_grid (n m : Z) : GridGraph :=
  {| gv := fun p => 0 <= fst p < n /\ 0 <= snd p < m;
     ge := fun p q =>
       (fst q = fst p /\ snd q = snd p + 1) \/
       (fst q = fst p + 1 /\ snd q = snd p) |}.

(* Equal-length lexicographic comparison, with the original integer codes.
   In particular D = 68 and R = 82, so R is larger than D. *)
Definition game_lex_lt (a b : list Z) : Prop :=
  Zlength a = Zlength b /\
  exists k, 0 <= k < Zlength a /\
    sublist 0 k a = sublist 0 k b /\ Znth k a 0 < Znth k b 0.

Definition game_moves (p : list (Z * Z)) : list Z :=
  map (fun edge =>
    if Z.eq_dec (fst (fst edge)) (fst (snd edge)) then 82 else 68)
    (combine p (tl p)).

Definition game_digits (board : list (list Z))
    (p : list (Z * Z)) : list Z :=
  map (fun cell => Znth (snd cell) (Znth (fst cell) board []) 0) p.

Definition game_ordered_paths (n m : Z) (board : list (list Z)) : Prop :=
  forall p q,
    valid_vpath (game_grid n m) (0, 0) p (n - 1, m - 1) ->
    valid_vpath (game_grid n m) (0, 0) q (n - 1, m - 1) ->
    game_lex_lt (game_moves q) (game_moves p) ->
    game_digits board p = game_digits board q \/
    game_lex_lt (game_digits board p) (game_digits board q).

(* A filling is an ordered collection of rows; each cell is an integer 0/1.
   The path condition is precisely the condition in the problem statement. *)
Definition game_filling (n m : Z) (board : list (list Z)) : Prop :=
  (Zlength board = n /\
   Forall (fun row => Zlength row = m /\ Forall (fun digit => 0 <= digit < 2) row) board) /\
  game_ordered_paths n m board.

#[export] Instance game_filling_finite (n m : Z) : Finite (game_filling n m) :=
  @Finite_subset (list (list Z))
    (fun board => Zlength board = n /\
      Forall (fun row => Zlength row = m /\ Forall (fun digit => 0 <= digit < 2) row) board)
    (game_ordered_paths n m)
    (@Finite_bounded_lists (list Z) n
      (fun row => Zlength row = m /\ Forall (fun digit => 0 <= digit < 2) row)
      (@Finite_bounded_lists Z m (fun digit => 0 <= digit < 2) (finite_Z_range 0 2))).

Definition game_count (n m : Z) : Z :=
  Sum.sum (game_filling n m) (fun _ => 1).

Definition game_spec (n m answer : Z) : Prop :=
  answer = game_count n m mod 1000000007.

(* Semantic automaton state: the first column and the largest bottom suffix
   of starting rows from which all complete path digit strings coincide.
   This describes boards, rather than a record of DP execution. *)
Definition game_boundary (n m mask equal : Z)
    (board : list (list Z)) : Prop :=
  game_filling n m board /\ 0 <= mask < 2 ^ n /\ 0 <= equal < n /\
  (forall row, 0 <= row < n ->
    Znth 0 (Znth row board []) 0 = (mask / 2 ^ row) mod 2) /\
  (forall row, 0 <= row < n ->
    (n - 1 - equal <= row <->
      forall p q,
        valid_vpath (game_grid n m) (row, 0) p (n - 1, m - 1) ->
        valid_vpath (game_grid n m) (row, 0) q (n - 1, m - 1) ->
        game_digits board p = game_digits board q)).

Definition game_boundary_count (n m mask equal : Z) : Z :=
  @Sum.sum (list (list Z))
    (fun board => game_filling n m board /\ game_boundary n m mask equal board)
    (Finite_subset (game_filling n m) (game_boundary n m mask equal))
    (fun _ => 1).

Definition game_power (base exponent : Z) : Z :=
  base ^ exponent mod 1000000007.

(* A column extension is accepted when every right/down first divergence
   is ordered. Equal first digits require an equal suffix below it. *)
Definition game_column_order (n old equal column upto : Z) : Prop :=
  forall row, 0 <= row < upto ->
    (old / 2 ^ row) mod 2 <= (column / 2 ^ (row + 1)) mod 2 /\
    ((old / 2 ^ row) mod 2 = (column / 2 ^ (row + 1)) mod 2 ->
       n - 1 - equal <= row + 1).

Definition game_transition (n old equal column new_equal : Z) : Prop :=
  game_column_order n old equal column (n - 1) /\
  0 <= new_equal <= equal /\
  (forall row, n - 1 - new_equal <= row < n - 1 ->
    (old / 2 ^ row) mod 2 = (column / 2 ^ (row + 1)) mod 2) /\
  (new_equal < equal ->
    (old / 2 ^ (n - 2 - new_equal)) mod 2 <>
    (column / 2 ^ (n - 1 - new_equal)) mod 2).

Definition game_successors (n equal old limit : Z) : list Z :=
  filter (fun column =>
    if prop_dec (game_column_order n old equal column (n - 1)) then true else false)
    (Zrange 0 limit).

(* All completed states, and the current state's columns before [limit],
   are an ordered enumeration of admissible column extensions. *)
Definition game_table_prefix (n equal old limit : Z)
    (degrees : list (list Z)) (masks equals : list (list (list Z))) : Prop :=
  Zlength degrees = 8 /\ Forall (fun row => Zlength row = 256) degrees /\
  Zlength masks = 8 /\
  Forall (fun plane => Zlength plane = 256 /\
    Forall (fun row => Zlength row = 256) plane) masks /\
  Zlength equals = 8 /\
  Forall (fun plane => Zlength plane = 256 /\
    Forall (fun row => Zlength row = 256) plane) equals /\
  forall e a,
    0 <= e < n -> 0 <= a < 2 ^ n ->
    (e < equal \/ (e = equal /\ (a < old \/ (a = old /\ 0 <= limit)))) ->
    let bound := if Z.eq_dec e equal then
                   if Z.eq_dec a old then limit else 2 ^ n
                 else 2 ^ n in
    Znth a (Znth e degrees []) 0 = Zlength (game_successors n e a bound) /\
    forall j, 0 <= j < Znth a (Znth e degrees []) 0 ->
      Znth j (Znth a (Znth e masks []) []) 0 =
        Znth j (game_successors n e a bound) 0 /\
      game_transition n a e
        (Znth j (Znth a (Znth e masks []) []) 0)
        (Znth j (Znth a (Znth e equals []) []) 0).

Definition game_distribution (n width : Z) (counts : list (list Z)) : Prop :=
  Zlength counts = 8 /\ Forall (fun row => Zlength row = 256) counts /\
  (forall e mask, 0 <= e < 8 -> 0 <= mask < 256 ->
    0 <= Znth mask (Znth e counts []) 0 < 1000000007) /\
  (forall e mask, 0 <= e < n -> 0 <= mask < 2 ^ n ->
    Znth mask (Znth e counts []) 0 =
      game_boundary_count n width mask e mod 1000000007).

(* Partial finite predecessor sum, independent of the order of C updates.
   A complete pass corresponds to [equal = n, mask = 0, edge = 0]. *)
Definition game_predecessor_sum (n equal mask edge target_e target_m : Z)
    (counts degrees : list (list Z))
    (masks equals : list (list (list Z))) : Z :=
  Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
      Sum.sum (fun j => 0 <= j < Znth a (Znth e degrees []) 0) (fun j =>
        if prop_dec
          ((e < equal \/ (e = equal /\ a < mask) \/
              (e = equal /\ a = mask /\ j < edge)) /\
           Znth j (Znth a (Znth e masks []) []) 0 = target_m /\
           Znth j (Znth a (Znth e equals []) []) 0 = target_e)
        then Znth a (Znth e counts []) 0 else 0))).

Definition game_accumulation (n equal mask edge : Z)
    (counts next degrees : list (list Z))
    (masks equals : list (list (list Z))) : Prop :=
  Zlength next = 8 /\ Forall (fun row => Zlength row = 256) next /\
  forall e a, 0 <= e < 8 -> 0 <= a < 256 ->
    0 <= Znth a (Znth e next []) 0 < 1000000007 /\
    (e < n /\ a < 2 ^ n ->
      Znth a (Znth e next []) 0 =
      game_predecessor_sum n equal mask edge e a counts degrees masks equals
        mod 1000000007).

Definition game_partial_total (n equal mask : Z)
    (counts : list (list Z)) : Z :=
  Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
      if prop_dec (e < equal \/ (e = equal /\ a < mask))
      then Znth a (Znth e counts []) 0 else 0)) mod 1000000007.

Definition game_streak (n width streak : Z) : Prop :=
  0 <= streak <= width - 1 /\
  forall w, width - streak <= w < width ->
    game_count n (w + 1) mod 1000000007 =
      3 * game_count n w mod 1000000007.

From Stdlib Require Import Lia.
From Stdlib Require Import ZArith.Zquot.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.micromega.Lia.
From Stdlib Require Import Lia Ring.
From Stdlib Require Import Lia Setoid.
From Stdlib Require Import Lia Psatz Ring ZArith.Zquot.
From Stdlib Require Import Lia Psatz Ring Bool.
From Stdlib Require Import Lia Sorting.Permutation.
Lemma game_indexed_Forall__shape_comparison {A : Type} (P : A -> Prop) l d :
  (forall i, 0 <= i < Zlength l -> P (Znth i l d)) -> Forall P l.
Proof.
  intro H. apply Forall_nth. intros i d' Hi.
  specialize (H (Z.of_nat i) ltac:(rewrite Zlength_correct; lia)).
  unfold Znth in H. rewrite Nat2Z.id in H.
  rewrite (nth_indep l d d' Hi) in H. exact H.
Qed.
Lemma game_indexed_shape_table_init__shape_comparison :
  forall n (de : list (list Z)) (em ee : list (list (list Z))) d dd,
  Zlength de = 8 ->
  (forall r, 0 <= r < 8 -> Zlength (Znth r de d) = 256) ->
  Zlength em = 8 ->
  (forall p, 0 <= p < 8 -> Zlength (Znth p em dd) = 256 /\
    forall r, 0 <= r < 256 -> Zlength (Znth r (Znth p em dd) d) = 256) ->
  Zlength ee = 8 ->
  (forall p, 0 <= p < 8 -> Zlength (Znth p ee dd) = 256 /\
    forall r, 0 <= r < 256 -> Zlength (Znth r (Znth p ee dd) d) = 256) ->
  game_table_prefix n 0 0 (-1) de em ee.
Proof.
  intros n de em ee d dd Hde Hd Hem Hm Hee He.
  unfold game_table_prefix.
  refine (conj Hde (conj _ (conj Hem (conj _ (conj Hee (conj _ _)))))).
  - eapply game_indexed_Forall__shape_comparison with (d := d).
    intros i Hi. apply Hd. lia.
  - eapply game_indexed_Forall__shape_comparison with (d := dd).
    intros i Hi. destruct (Hm i ltac:(lia)) as [Hlen Hrows].
    split; [exact Hlen|].
    eapply game_indexed_Forall__shape_comparison with (d := d).
    intros r Hr. apply Hrows. lia.
  - eapply game_indexed_Forall__shape_comparison with (d := dd).
    intros i Hi. destruct (He i ltac:(lia)) as [Hlen Hrows].
    split; [exact Hlen|].
    eapply game_indexed_Forall__shape_comparison with (d := d).
    intros r Hr. apply Hrows. lia.
  - intros e a Hrange_e Hrange_a Hguard. lia.
Qed.
Lemma game_pow_mod__power_mod : forall x e, 0 <= e ->
  (x mod 1000000007)^e mod 1000000007 = x^e mod 1000000007.
Proof.
 intros x e He. rewrite <- (Z2Nat.id e He).
 induction (Z.to_nat e) as [|n IH].
 - reflexivity.
 - rewrite Nat2Z.inj_succ, !Z.pow_succ_r by lia.
   rewrite (Z.mul_mod (x mod 1000000007)), Z.mod_mod, IH by lia.
   rewrite <- Z.mul_mod by lia. reflexivity.
Qed.
Lemma game_power_range__power_mod : forall b e,
  0 <= b -> 0 <= e -> 0 <= game_power b e < 1000000007.
Proof. intros. unfold game_power. apply Z.mod_pos_bound. lia. Qed.
Lemma game_power_square__power_mod : forall b q, 0 <= q ->
  game_power (b*b mod 1000000007) q = game_power b (2*q).
Proof.
 intros b q Hq. unfold game_power. rewrite game_pow_mod__power_mod by lia.
 replace (b*b) with (b^2) by ring.
 rewrite <- Z.pow_mul_r by lia. reflexivity.
Qed.
Lemma game_shift_bounds__power_mod : forall e, 0 <= e ->
  0 <= Z.shiftr e 1 <= e.
Proof.
 intros e He. rewrite Z.shiftr_div_pow2 by lia.
 change (0 <= e/2 <= e). split.
 - apply Z.div_pos; lia.
 - apply Z.div_le_upper_bound; lia.
Qed.
Lemma game_parity_decompose__power_mod : forall e,
  e = 2 * (e/2) + Z.land e 1 /\ 0 <= Z.land e 1 < 2.
Proof.
 intro e. replace 1 with (Z.ones 1) by reflexivity.
 rewrite Z.land_ones by lia. change (e = 2*(e/2)+e mod 2 /\ 0 <= e mod 2 < 2).
 split. apply Z.div_mod; lia. apply Z.mod_pos_bound; lia.
Qed.
Lemma game_power_mul_step__power_mod : forall a b e,
  0 <= e -> Z.land e 1 <> 0 ->
  ((a*b mod 1000000007)*game_power (b*b mod 1000000007) (Z.shiftr e 1)) mod 1000000007 =
  (a*game_power b e) mod 1000000007.
Proof.
 intros a b e He Ho.
 pose proof (game_parity_decompose__power_mod e) as [Hd Hr].
 assert (Heq: e = Z.succ (2*(e/2))) by lia.
 rewrite Z.shiftr_div_pow2 by lia. change (2^1) with 2.
 rewrite game_power_square__power_mod by (apply Z.div_pos; lia).
 unfold game_power.
 rewrite Z.mul_mod_idemp_l, !Z.mul_mod_idemp_r by lia.
 assert (Hp: b^e = b*b^(2*(e/2))).
 { rewrite Heq at 1. rewrite Z.pow_succ_r by (pose proof (Z.div_pos e 2 He ltac:(lia)); lia). reflexivity. }
 rewrite Hp. f_equal. ring.
Qed.
Lemma game_power_even_step__power_mod : forall a b e,
  0 <= e -> Z.land e 1 = 0 ->
  (a*game_power (b*b mod 1000000007) (Z.shiftr e 1)) mod 1000000007 =
  (a*game_power b e) mod 1000000007.
Proof.
 intros a b e He Ho.
 pose proof (game_parity_decompose__power_mod e) as [Hd Hr].
 rewrite Z.shiftr_div_pow2 by lia. change (2^1) with 2.
 rewrite game_power_square__power_mod by (apply Z.div_pos; lia).
 replace (2*(e/2)) with e by lia. reflexivity.
Qed.
Lemma game_power_nonneg__power_mod : forall b e, 0 <= game_power b e.
Proof. intros. unfold game_power. pose proof (Z.mod_pos_bound (b^e) 1000000007 ltac:(lia)). lia. Qed.
Lemma game_rem_mod__power_mod : forall x, 0 <= x ->
  Z.rem x 1000000007 = x mod 1000000007.
Proof. intros. apply Zrem_Zmod_pos; lia. Qed.
Lemma Zlength_filter_le__bt_reset : forall (A : Type) (f : A -> bool) (l : list A),
  Zlength (filter f l) <= Zlength l.
Proof.
  intros A f l. induction l as [|x xs IH]; simpl.
  - rewrite Zlength_nil; lia.
  - destruct (f x); simpl; rewrite !Zlength_cons; lia.
Qed.
Lemma Zlength_Zrange_aux__bt_reset : forall low n,
  Zlength (Zrange_aux low n) = Z.of_nat n.
Proof.
  intros low n; revert low; induction n as [|n IH]; intros low; simpl.
  - rewrite Zlength_nil; lia.
  - rewrite Zlength_cons, IH; lia.
Qed.
Lemma Zlength_Zrange__bt_reset : forall low high,
  low <= high -> Zlength (Zrange low high) = high - low.
Proof.
  intros low high Hle. unfold Zrange.
  rewrite Zlength_Zrange_aux__bt_reset.
  rewrite Z2Nat.id by lia. lia.
Qed.
Lemma Forall_replace_Znth__bt_reset : forall (A : Type) (P : A -> Prop) i v l,
  0 <= i ->
  P v ->
  Forall P l ->
  Forall P (replace_Znth i v l).
Proof.
  intros A P i v l Hi Hv Hl.
  revert i Hi.
  induction Hl as [|x xs Hx Hxs IH]; intros i Hi.
  - apply Forall_nil.
  - destruct (Z.eq_dec i 0) as [-> | Hnz].
    + apply Forall_cons; [exact Hv | exact Hxs].
    + assert (Hipos : 0 < i) by lia.
      rewrite replace_Znth_cons by lia.
      apply Forall_cons; [exact Hx | apply IH; lia].
Qed.
Lemma game_table_reset_degree__bt_reset :
  forall n equal old de em ee dz,
  game_table_prefix n equal old (-1) de em ee ->
  0 <= equal < n ->
  0 <= old < 2 ^ n ->
  n <= 8 ->
  game_table_prefix n equal old 0
    (replace_Znth equal (replace_Znth old 0 (Znth equal de dz)) de) em ee.
Proof.
  intros n equal old de em ee dz Hp Heq Hold Hn8.
  destruct Hp as (Hde_len & Hde_row & Hem_len & Hem_pl & Hee_len & Hee_pl & Hclause).
  assert (Hpow : 2 ^ n <= 256).
  { replace 256 with (2 ^ 8) by reflexivity. apply Z.pow_le_mono_r; lia. }
  assert (Hold256 : 0 <= old < 256) by lia.
  assert (HrowDe : Zlength (Znth equal de dz) = 256).
  { apply (@Forall_Znth_Zlength (list Z) (fun row => Zlength row = 256) de dz equal Hde_row).
    rewrite Hde_len. lia. }
  unfold game_table_prefix.
  split.
  { rewrite !Zlength_replace_Znth. exact Hde_len. }
  split.
  { apply (@Forall_replace_Znth__bt_reset (list Z) (fun row => Zlength row = 256)).
    - lia.
    - rewrite Zlength_replace_Znth. exact HrowDe.
    - exact Hde_row. }
  split.
  { exact Hem_len. }
  split.
  { exact Hem_pl. }
  split.
  { exact Hee_len. }
  split.
  { exact Hee_pl. }

  intros e0 a0 He Ha Hcond.
    rename e0 into e. rename a0 into a.
    destruct (Z.eq_dec e equal) as [Heqe | Hnee].
    + subst e.
      destruct (Z.eq_dec a old) as [Hao | Hnao].
      * subst a.
        rewrite (@Znth_replace_Znth_Same (list Z) (@nil Z) de equal (replace_Znth old 0 (Znth equal de dz)))
          by (try rewrite Hde_len; lia).
        rewrite (@Znth_replace_Znth_Same Z 0 (Znth equal de dz) old 0)
          by (try rewrite HrowDe; lia).
        assert (Hs : Zlength (game_successors n equal old 0) = 0).
        { unfold game_successors.
          pose proof (Zlength_nonneg (filter (fun column : Z => if prop_dec (game_column_order n old equal column (n - 1)) then true else false) (Zrange 0 0))) as Hnn.
          pose proof (@Zlength_filter_le__bt_reset Z (fun column : Z => if prop_dec (game_column_order n old equal column (n - 1)) then true else false) (Zrange 0 0)) as Hz.
          rewrite (Zlength_Zrange__bt_reset 0 0) in Hz by lia. lia. }
        rewrite Hs.
        split.
        -- reflexivity.
        -- intros j Hj. lia.
      * assert (Hlt : a < old).
        { destruct Hcond as [Hc | [Hc1 Hrest]]; [lia |].
          destruct Hrest as [Hc2 | [Hc2 _]]; [lia | exfalso; exact (Hnao Hc2)]. }
        assert (Ha256 : a < 256) by lia.
        assert (He' : 0 <= equal < n) by lia.
        assert (Ha' : 0 <= a < 2 ^ n) by lia.
        specialize (Hclause equal a He' Ha').
        assert (Hc : equal < equal \/ (equal = equal /\ (a < old \/ (a = old /\ 0 <= -1))))
          by (right; split; [reflexivity | left; exact Hlt]).
        specialize (Hclause Hc).
        destruct (Z.eq_dec equal equal) as [_ | Hc']; [| exfalso; exact (Hc' eq_refl)].
        destruct (Z.eq_dec a old) as [Hao | _]; [exfalso; exact (Hnao Hao) |].
        simpl in Hclause.
        assert (Hdeg : Znth a (Znth equal (replace_Znth equal (replace_Znth old 0 (Znth equal de dz)) de) (@nil Z)) 0
                     = Znth a (Znth equal de (@nil Z)) 0).
        { rewrite (@Znth_replace_Znth_Same (list Z) (@nil Z) de equal (replace_Znth old 0 (Znth equal de dz)))
            by (try rewrite Hde_len; lia).
          rewrite (@Znth_replace_Znth_Diff Z 0 (Znth equal de dz) old a 0)
            by (try rewrite HrowDe; lia).
          rewrite (@Znth_indep (list Z) de equal dz (@nil Z)) by (try rewrite Hde_len; lia).
          reflexivity. }
        rewrite Hdeg. exact Hclause.
    + assert (Hlt : e < equal).
      { destruct Hcond as [Hc | [Hc1 _]]; [lia | exfalso; exact (Hnee Hc1)]. }
      assert (Hnd : a < 256) by lia.
      assert (He' : 0 <= e < n) by lia.
      assert (Ha' : 0 <= a < 2 ^ n) by lia.
      specialize (Hclause e a He' Ha').
      assert (Hc : e < equal \/ (e = equal /\ (a < old \/ (a = old /\ 0 <= -1)))) by (left; exact Hlt).
      specialize (Hclause Hc).
      destruct (Z.eq_dec e equal) as [Heqe' | _]; [exfalso; exact (Hnee Heqe') |].
      simpl in Hclause.
      assert (Hdeg : Znth a (Znth e (replace_Znth equal (replace_Znth old 0 (Znth equal de dz)) de) (@nil Z)) 0
                   = Znth a (Znth e de (@nil Z)) 0).
      { rewrite (@Znth_replace_Znth_Diff (list Z) (@nil Z) de equal e (replace_Znth old 0 (Znth equal de dz)))
          by (try rewrite Hde_len; lia).
        reflexivity. }
      rewrite Hdeg. exact Hclause.
Qed.
Lemma game_zero_degree__bt_reset : forall n e a de em ee dz,
  game_table_prefix n e a (-1) de em ee ->
  0 <= e < n -> n <= 8 -> 0 <= a < 256 ->
  Znth a (Znth e (replace_Znth e (replace_Znth a 0 (Znth e de dz)) de) dz) 0 = 0.
Proof.
  intros n e a de em ee dz Hp He Hn Ha.
  destruct Hp as (Hd & Hdr & _).
  assert (Hr : Zlength (Znth e de dz) = 256).
  { apply (@Forall_Znth_Zlength _ _ de dz e Hdr). lia. }
  rewrite Znth_replace_Znth_Same by lia.
  rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.
Lemma game_bit_shift_div__bt_row_check : forall a r,
  0 <= r -> Z.land (Z.shiftr a r) 1 = (a / 2 ^ r) mod 2.
Proof.
  intros a r Hr.
  replace 1 with (Z.ones 1) by reflexivity.
  rewrite Z.land_ones by lia.
  rewrite Z.shiftr_div_pow2 by lia.
  reflexivity.
Qed.
Lemma game_column_order_extend__bt_row_check : forall n old equal column row,
  game_column_order n old equal column row ->
  (old / 2 ^ row) mod 2 <= (column / 2 ^ (row + 1)) mod 2 ->
  ((old / 2 ^ row) mod 2 = (column / 2 ^ (row + 1)) mod 2 ->
    n - 1 - equal <= row + 1) ->
  game_column_order n old equal column (row + 1).
Proof.
  unfold game_column_order. intros n old equal column row Hprev Hle Heq r Hr.
  destruct (Z.eq_dec r row) as [-> | Hne].
  - split; assumption.
  - apply Hprev. lia.
Qed.
Lemma game_Zrange_snoc__bt_row_check : forall limit,
  0 <= limit -> Zrange 0 (limit + 1) = Zrange 0 limit ++ [limit].
Proof.
  intros limit Hlimit. unfold Zrange.
  replace (Z.to_nat (limit + 1 - 0)) with
    (Z.to_nat (limit - 0) + 1)%nat by lia.
  rewrite Zrange_aux_app.
  replace (0 + Z.of_nat (Z.to_nat (limit - 0))) with limit by lia.
  reflexivity.
Qed.
Lemma game_successors_reject_step__bt_row_check : forall n equal old column,
  0 <= column -> ~ game_column_order n old equal column (n - 1) ->
  game_successors n equal old (column + 1) = game_successors n equal old column.
Proof.
  intros n equal old column Hcolumn Hno. unfold game_successors.
  rewrite game_Zrange_snoc__bt_row_check by lia.
  rewrite filter_app. simpl.
  destruct (prop_dec (game_column_order n old equal column (n - 1))) as [Hyes|Hnot].
  - contradiction.
  - apply app_nil_r.
Qed.
Lemma game_table_skip__bt_row_check : forall n equal old column degrees masks equals,
  0 <= column ->
  ~ game_column_order n old equal column (n - 1) ->
  game_table_prefix n equal old column degrees masks equals ->
  game_table_prefix n equal old (column + 1) degrees masks equals.
Proof.
  intros n equal old column degrees masks equals Hcolumn Hno Hprefix.
  unfold game_table_prefix in *.
  destruct Hprefix as (Hd & Hdr & Hm & Hmr & He & Her & Hall).
  refine (conj Hd (conj Hdr (conj Hm (conj Hmr (conj He (conj Her _)))))).
  intros e a Hea Haa Hdone.
  specialize (Hall e a Hea Haa).
  assert (Hdone0 : e < equal \/ (e = equal /\ (a < old \/ (a = old /\ 0 <= column)))) by lia.
  specialize (Hall Hdone0).
  destruct (Z.eq_dec e equal) as [-> | Hne]; [|exact Hall].
  destruct (Z.eq_dec a old) as [-> | Hna]; [|exact Hall].
  rewrite game_successors_reject_step__bt_row_check by assumption.
  exact Hall.
Qed.
Lemma Zrange_snoc__bt_append : forall low high,
  low <= high -> Zrange low (high + 1) = Zrange low high ++ (high :: nil).
Proof.
  intros low high Hle.
  unfold Zrange.
  replace (high + 1 - low) with ((high - low) + 1) by lia.
  rewrite Z2Nat.inj_add by lia.
  replace (Z.to_nat 1) with 1%nat by reflexivity.
  rewrite Zrange_aux_app.
  rewrite Z2Nat.id by lia.
  replace (low + (high - low)) with high by lia.
  simpl. reflexivity.
Qed.
Lemma filter_singleton_true__bt_append : forall (A : Type) (f : A -> bool) a,
  f a = true -> filter f (a :: nil) = (a :: nil).
Proof. intros. simpl. rewrite H. reflexivity. Qed.
Lemma game_successors_snoc__bt_append : forall n old equal column,
  0 <= column ->
  game_column_order n old equal column (n - 1) ->
  game_successors n equal old (column + 1) =
    game_successors n equal old column ++ (column :: nil).
Proof.
  intros n old equal column Hc Ho.
  unfold game_successors.
  rewrite Zrange_snoc__bt_append by lia.
  rewrite filter_app.
  assert (Hfc : (fun x : Z => if prop_dec (game_column_order n old equal x (n - 1)) then true else false) column = true).
  { simpl. destruct (prop_dec (game_column_order n old equal column (n - 1))) as [H|H]; [reflexivity | contradiction]. }
  rewrite (filter_singleton_true__bt_append _ _ _ Hfc).
  reflexivity.
Qed.
Lemma Zlength_filter_le__bt_append : forall (A : Type) (f : A -> bool) (l : list A),
  Zlength (filter f l) <= Zlength l.
Proof.
  intros A f l. induction l as [|x xs IH]; simpl.
  - rewrite Zlength_nil; lia.
  - destruct (f x); simpl; rewrite !Zlength_cons; lia.
Qed.
Lemma Zlength_Zrange_aux__bt_append : forall low n,
  Zlength (Zrange_aux low n) = Z.of_nat n.
Proof.
  intros low n; revert low; induction n as [|n IH]; intros low; simpl.
  - rewrite Zlength_nil; lia.
  - rewrite Zlength_cons, IH; lia.
Qed.
Lemma Zlength_Zrange__bt_append : forall low high,
  low <= high -> Zlength (Zrange low high) = high - low.
Proof.
  intros low high Hle. unfold Zrange.
  rewrite Zlength_Zrange_aux__bt_append.
  rewrite Z2Nat.id by lia. lia.
Qed.
Lemma Zlength_game_successors_le__bt_append : forall n equal old limit,
  0 <= limit ->
  Zlength (game_successors n equal old limit) <= limit.
Proof.
  intros. unfold game_successors.
  eapply Z.le_trans.
  - apply Zlength_filter_le__bt_append.
  - rewrite Zlength_Zrange__bt_append by lia. lia.
Qed.
Lemma Forall_replace_Znth__bt_append : forall (A : Type) (P : A -> Prop) i v l,
  0 <= i ->
  P v ->
  Forall P l ->
  Forall P (replace_Znth i v l).
Proof.
  intros A P i v l Hi Hv Hl.
  revert i Hi.
  induction Hl as [|x xs Hx Hxs IH]; intros i Hi.
  - apply Forall_nil.
  - destruct (Z.eq_dec i 0) as [-> | Hnz].
    + apply Forall_cons; [exact Hv | exact Hxs].
    + assert (Hipos : 0 < i) by lia.
      rewrite replace_Znth_cons by lia.
      apply Forall_cons; [exact Hx | apply IH; lia].
Qed.
Lemma game_table_prefix_degree_bounds__bt_append :
  forall n equal old limit de em ee dz,
  game_table_prefix n equal old limit de em ee ->
  0 <= equal < n ->
  0 <= old < 2 ^ n ->
  0 <= limit ->
  n <= 8 ->
  0 <= Znth old (Znth equal de dz) 0 /\ Znth old (Znth equal de dz) 0 <= limit.
Proof.
  intros n equal old limit de em ee dz Hp Heq Hold Hlim Hn8.
  destruct Hp as (Hde_len & Hde_row & _ & _ & _ & _ & Hclause).
  assert (HrowDe : Zlength (Znth equal de dz) = 256).
  { apply (@Forall_Znth_Zlength (list Z) (fun row => Zlength row = 256) de dz equal Hde_row).
    rewrite Hde_len. lia. }
  assert (Heq' : 0 <= equal < n) by lia.
  assert (Hold' : 0 <= old < 2 ^ n) by lia.
  specialize (Hclause equal old Heq' Hold').
  assert (Hc : equal < equal \/ (equal = equal /\ (old < old \/ (old = old /\ 0 <= limit)))) by lia.
  specialize (Hclause Hc).
  destruct (Z.eq_dec equal equal) as [_ | Hc']; [| congruence].
  destruct (Z.eq_dec old old) as [_ | Hc']; [| congruence].
  simpl in Hclause.
  assert (Hd : Znth old (Znth equal de dz) 0 = Zlength (game_successors n equal old limit)).
  { rewrite (@Znth_indep (list Z) de equal dz (@nil Z)) by (try rewrite Hde_len; lia).
    destruct Hclause as [Hcl _]. exact Hcl. }
  split.
  - rewrite Hd. apply Zlength_nonneg.
  - rewrite Hd. apply Zlength_game_successors_le__bt_append. lia.
Qed.
Lemma game_table_prefix_append__bt_append :
  forall n equal old column new_equal
    (de : list (list Z)) (em ee : list (list (list Z))),
  game_table_prefix n equal old column de em ee ->
  0 <= equal < n ->
  0 <= old < 2 ^ n ->
  0 <= column < 2 ^ n ->
  n <= 8 ->
  game_column_order n old equal column (n - 1) ->
  0 <= new_equal <= equal ->
  (forall row, n - 1 - new_equal <= row < n - 1 ->
     (old / 2 ^ row) mod 2 = (column / 2 ^ (row + 1)) mod 2) ->
  (new_equal < equal ->
     (old / 2 ^ (n - 2 - new_equal)) mod 2 <>
     (column / 2 ^ (n - 1 - new_equal)) mod 2) ->
  game_table_prefix n equal old (column + 1)
    (replace_Znth equal (replace_Znth old (Znth old (Znth equal de (@nil Z)) 0 + 1) (Znth equal de (@nil Z))) de)
    (replace_Znth equal (replace_Znth old
       (replace_Znth (Znth old (Znth equal de (@nil Z)) 0) column
         (Znth old (Znth equal em (@nil (list Z))) (@nil Z)))
       (Znth equal em (@nil (list Z)))) em)
    (replace_Znth equal (replace_Znth old
       (replace_Znth (Znth old (Znth equal de (@nil Z)) 0) new_equal
         (Znth old (Znth equal ee (@nil (list Z))) (@nil Z)))
       (Znth equal ee (@nil (list Z)))) ee).
Proof.
  intros n equal old column new_equal de em ee Hp Heq Hold Hcol Hn8 Hord Hne Hbits Hdiff.
  destruct Hp as (Hde_len & Hde_row & Hem_len & Hem_pl & Hee_len & Hee_pl & Hclause).
  assert (Hpow : 2 ^ n <= 256).
  { replace 256 with (2 ^ 8) by reflexivity. apply Z.pow_le_mono_r; lia. }
  assert (Hold256 : 0 <= old < 256) by lia.
  assert (Hcol256 : 0 <= column < 256) by lia.
  assert (HrowDe : Zlength (Znth equal de (@nil Z)) = 256).
  { apply (@Forall_Znth_Zlength (list Z) (fun row => Zlength row = 256) de (@nil Z) equal Hde_row).
    rewrite Hde_len. lia. }
  assert (HplEm : Zlength (Znth equal em (@nil (list Z))) = 256 /\
                  Forall (fun row => Zlength row = 256) (Znth equal em (@nil (list Z)))).
  { apply (@Forall_Znth_Zlength (list (list Z)) (fun plane => Zlength plane = 256 /\ Forall (fun row => Zlength row = 256) plane) em (@nil (list Z)) equal Hem_pl).
    rewrite Hem_len. lia. }
  destruct HplEm as (HplEm_len & HplEm_forall).
  assert (HrowEm : Zlength (Znth old (Znth equal em (@nil (list Z))) (@nil Z)) = 256).
  { apply (@Forall_Znth_Zlength (list Z) (fun row => Zlength row = 256) (Znth equal em (@nil (list Z))) (@nil Z) old HplEm_forall).
    split; [lia|]. rewrite HplEm_len. lia. }
  assert (HplEe : Zlength (Znth equal ee (@nil (list Z))) = 256 /\
                  Forall (fun row => Zlength row = 256) (Znth equal ee (@nil (list Z)))).
  { apply (@Forall_Znth_Zlength (list (list Z)) (fun plane => Zlength plane = 256 /\ Forall (fun row => Zlength row = 256) plane) ee (@nil (list Z)) equal Hee_pl).
    rewrite Hee_len. lia. }
  destruct HplEe as (HplEe_len & HplEe_forall).
  assert (HrowEe : Zlength (Znth old (Znth equal ee (@nil (list Z))) (@nil Z)) = 256).
  { apply (@Forall_Znth_Zlength (list Z) (fun row => Zlength row = 256) (Znth equal ee (@nil (list Z))) (@nil Z) old HplEe_forall).
    split; [lia|]. rewrite HplEe_len. lia. }
  remember (Znth old (Znth equal de (@nil Z)) 0) as d eqn:Hd.
  remember (Znth equal de (@nil Z)) as rDe eqn:HrDe.
  remember (Znth old (Znth equal em (@nil (list Z))) (@nil Z)) as rEm eqn:HrEm.
  remember (Znth equal em (@nil (list Z))) as plEm eqn:HplEm_eq.
  remember (Znth old (Znth equal ee (@nil (list Z))) (@nil Z)) as rEe eqn:HrEe.
  remember (Znth equal ee (@nil (list Z))) as plEe eqn:HplEe_eq.
  assert (HrDe_len : Zlength rDe = 256) by exact HrowDe.
  assert (HplEm_len_r : Zlength plEm = 256) by exact HplEm_len.
  assert (HrEm_len : Zlength rEm = 256) by exact HrowEm.
  assert (HplEe_len_r : Zlength plEe = 256) by exact HplEe_len.
  assert (HrEe_len : Zlength rEe = 256) by exact HrowEe.
  assert (Hcl_eq_old : Znth old (Znth equal de (@nil Z)) 0 = Zlength (game_successors n equal old column) /\
      (forall j, 0 <= j < Znth old (Znth equal de (@nil Z)) 0 ->
         Znth j (Znth old (Znth equal em (@nil (list Z))) (@nil Z)) 0 = Znth j (game_successors n equal old column) 0 /\
         game_transition n old equal (Znth j (Znth old (Znth equal em (@nil (list Z))) (@nil Z)) 0)
           (Znth j (Znth old (Znth equal ee (@nil (list Z))) (@nil Z)) 0))).
  { pose proof (Hclause equal old Heq Hold) as Hx.
    assert (Hc : equal < equal \/ (equal = equal /\ (old < old \/ (old = old /\ 0 <= column))))
      by (right; split; [reflexivity | right; split; [reflexivity | lia]]).
    specialize (Hx Hc).
    destruct (Z.eq_dec equal equal) as [_ | Hc1]; [| exfalso; exact (Hc1 eq_refl)].
    destruct (Z.eq_dec old old) as [_ | Hc1]; [| exfalso; exact (Hc1 eq_refl)].
    exact Hx. }
  assert (Hd_len : d = Zlength (game_successors n equal old column)).
  { rewrite Hd. rewrite HrDe. exact (proj1 Hcl_eq_old). }
  assert (Hdb : 0 <= d < 256).
  { pose proof (Zlength_nonneg (game_successors n equal old column)).
    pose proof (Zlength_game_successors_le__bt_append n equal old column (proj1 Hcol)). lia. }
  unfold game_table_prefix.
  split.
  { rewrite !Zlength_replace_Znth. exact Hde_len. }
  split.
  { apply (@Forall_replace_Znth__bt_append (list Z) (fun row => Zlength row = 256)).
    - lia.
    - rewrite Zlength_replace_Znth. exact HrDe_len.
    - exact Hde_row. }
  split.
  { rewrite Zlength_replace_Znth. exact Hem_len. }
  split.
  { apply (@Forall_replace_Znth__bt_append (list (list Z)) (fun plane => Zlength plane = 256 /\ Forall (fun row => Zlength row = 256) plane)).
    - lia.
    - split.
      + rewrite Zlength_replace_Znth. exact HplEm_len.
      + apply (@Forall_replace_Znth__bt_append (list Z) (fun row => Zlength row = 256)).
        * lia.
        * rewrite Zlength_replace_Znth. exact HrEm_len.
        * exact HplEm_forall.
    - exact Hem_pl. }
  split.
  { rewrite Zlength_replace_Znth. exact Hee_len. }
  split.
  { apply (@Forall_replace_Znth__bt_append (list (list Z)) (fun plane => Zlength plane = 256 /\ Forall (fun row => Zlength row = 256) plane)).
    - lia.
    - split.
      + rewrite Zlength_replace_Znth. exact HplEe_len.
      + apply (@Forall_replace_Znth__bt_append (list Z) (fun row => Zlength row = 256)).
        * lia.
        * rewrite Zlength_replace_Znth. exact HrEe_len.
        * exact HplEe_forall.
    - exact Hee_pl. }
  intros e0 a0 He Ha Hcond. rename e0 into e. rename a0 into a.
  destruct (Z.eq_dec e equal) as [Heqe | Hnee].
  { subst e.
    destruct (Z.eq_dec a old) as [Hao | Hnao].
    { subst a.
      assert (Hsucc : Zlength (game_successors n equal old (column + 1)) = d + 1).
      { rewrite (game_successors_snoc__bt_append n old equal column (proj1 Hcol) Hord).
        rewrite Zlength_app, Zlength_cons, Zlength_nil.
        lia. }
      assert (Hdeg_eq : Znth old (Znth equal (replace_Znth equal (replace_Znth old (d + 1) rDe) de) (@nil Z)) 0 = d + 1).
      { rewrite (@Znth_replace_Znth_Same (list Z) (@nil Z) de equal (replace_Znth old (d + 1) rDe))
          by (try rewrite Hde_len; lia).
        rewrite (@Znth_replace_Znth_Same Z 0 rDe old (d + 1)) by (try rewrite HrDe_len; lia).
        reflexivity. }
      split.
      - rewrite Hdeg_eq. symmetry. exact Hsucc.
      - intros j Hj. rewrite Hdeg_eq in Hj.
        destruct (Z.eq_dec j d) as [-> | Hjd].
        + assert (Hmask_d : Znth d (Znth old (Znth equal (replace_Znth equal (replace_Znth old (replace_Znth d column rEm) plEm) em) (@nil (list Z))) (@nil Z)) 0 = column).
          { rewrite (@Znth_replace_Znth_Same (list (list Z)) (@nil (list Z)) em equal (replace_Znth old (replace_Znth d column rEm) plEm))
              by (try rewrite Hem_len; lia).
            rewrite (@Znth_replace_Znth_Same (list Z) (@nil Z) plEm old (replace_Znth d column rEm))
              by (try rewrite HplEm_len_r; lia).
            rewrite (@Znth_replace_Znth_Same Z 0 rEm d column) by (try rewrite HrEm_len; lia).
            reflexivity. }
          assert (Hsucc_d : Znth d (game_successors n equal old (column + 1)) 0 = column).
          { rewrite (game_successors_snoc__bt_append n old equal column (proj1 Hcol) Hord).
            rewrite (@app_Znth2 Z 0 (game_successors n equal old column) (column :: nil) d) by lia.
            replace (d - Zlength (game_successors n equal old column)) with 0 by lia.
            unfold Znth. simpl. reflexivity. }
          assert (Heq_d : Znth d (Znth old (Znth equal (replace_Znth equal (replace_Znth old (replace_Znth d new_equal rEe) plEe) ee) (@nil (list Z))) (@nil Z)) 0 = new_equal).
          { rewrite (@Znth_replace_Znth_Same (list (list Z)) (@nil (list Z)) ee equal (replace_Znth old (replace_Znth d new_equal rEe) plEe))
              by (try rewrite Hee_len; lia).
            rewrite (@Znth_replace_Znth_Same (list Z) (@nil Z) plEe old (replace_Znth d new_equal rEe))
              by (try rewrite HplEe_len_r; lia).
            rewrite (@Znth_replace_Znth_Same Z 0 rEe d new_equal) by (try rewrite HrEe_len; lia).
            reflexivity. }
          split.
          -- rewrite Hmask_d, Hsucc_d. reflexivity.
          -- rewrite Hmask_d, Heq_d. unfold game_transition.
             split; [exact Hord |]. split; [exact Hne |]. split; [exact Hbits | exact Hdiff].
        + assert (Hj' : 0 <= j < d) by lia.
          assert (Hj_m : 0 <= j < Znth old (Znth equal de (@nil Z)) 0) by (try rewrite <- HrDe; rewrite <- Hd; lia).
          destruct (proj2 Hcl_eq_old j Hj_m) as [Hmask_old Htrans_old].
          assert (Hmask_j : Znth j (Znth old (Znth equal (replace_Znth equal (replace_Znth old (replace_Znth d column rEm) plEm) em) (@nil (list Z))) (@nil Z)) 0
                          = Znth j (Znth old (Znth equal em (@nil (list Z))) (@nil Z)) 0).
          { rewrite (@Znth_replace_Znth_Same (list (list Z)) (@nil (list Z)) em equal (replace_Znth old (replace_Znth d column rEm) plEm))
              by (try rewrite Hem_len; lia).
            rewrite (@Znth_replace_Znth_Same (list Z) (@nil Z) plEm old (replace_Znth d column rEm))
              by (try rewrite HplEm_len_r; lia).
            rewrite (@Znth_replace_Znth_Diff Z 0 rEm d j column) by (try rewrite HrEm_len; lia).
            rewrite HrEm, HplEm_eq. reflexivity. }
          assert (Hsucc_j : Znth j (game_successors n equal old (column + 1)) 0 = Znth j (game_successors n equal old column) 0).
          { rewrite (game_successors_snoc__bt_append n old equal column (proj1 Hcol) Hord).
            rewrite (@app_Znth1 Z 0 (game_successors n equal old column) (column :: nil) j) by lia.
            reflexivity. }
          assert (Heq_j : Znth j (Znth old (Znth equal (replace_Znth equal (replace_Znth old (replace_Znth d new_equal rEe) plEe) ee) (@nil (list Z))) (@nil Z)) 0
                        = Znth j (Znth old (Znth equal ee (@nil (list Z))) (@nil Z)) 0).
          { rewrite (@Znth_replace_Znth_Same (list (list Z)) (@nil (list Z)) ee equal (replace_Znth old (replace_Znth d new_equal rEe) plEe))
              by (try rewrite Hee_len; lia).
            rewrite (@Znth_replace_Znth_Same (list Z) (@nil Z) plEe old (replace_Znth d new_equal rEe))
              by (try rewrite HplEe_len_r; lia).
            rewrite (@Znth_replace_Znth_Diff Z 0 rEe d j new_equal) by (try rewrite HrEe_len; lia).
            rewrite HrEe, HplEe_eq. reflexivity. }
          split.
          -- rewrite Hmask_j, Hsucc_j. exact Hmask_old.
          -- rewrite Hmask_j, Heq_j. exact Htrans_old. }
    { assert (Hlt : a < old).
      { destruct Hcond as [Hc | [Hc1 Hrest]]; [lia |].
        destruct Hrest as [Hc2 | [Hc2 _]]; [lia | exfalso; exact (Hnao Hc2)]. }
      assert (Ha256 : a < 256) by lia.
      pose proof (Hclause equal a He Ha) as Hx.
      assert (Hc : equal < equal \/ (equal = equal /\ (a < old \/ (a = old /\ 0 <= column))))
        by (right; split; [reflexivity|left; exact Hlt]).
      specialize (Hx Hc).
      destruct (Z.eq_dec equal equal) as [_ | Hc1]; [| exfalso; exact (Hc1 eq_refl)].
      destruct (Z.eq_dec a old) as [Hao | _]; [exfalso; exact (Hnao Hao) |].
      assert (Hdeg_a : Znth a (Znth equal (replace_Znth equal (replace_Znth old (d + 1) rDe) de) (@nil Z)) 0
                     = Znth a (Znth equal de (@nil Z)) 0).
      { rewrite (@Znth_replace_Znth_Same (list Z) (@nil Z) de equal (replace_Znth old (d + 1) rDe))
          by (try rewrite Hde_len; lia).
        rewrite (@Znth_replace_Znth_Diff Z 0 rDe old a (d + 1)) by (try rewrite HrDe_len; lia).
        rewrite HrDe. reflexivity. }
      split.
      - rewrite Hdeg_a. exact (proj1 Hx).
      - intros j Hj. rewrite Hdeg_a in Hj.
        destruct (proj2 Hx j Hj) as [Hmask_old Htrans_old].
        assert (Hmask_a : Znth j (Znth a (Znth equal (replace_Znth equal (replace_Znth old (replace_Znth d column rEm) plEm) em) (@nil (list Z))) (@nil Z)) 0
                        = Znth j (Znth a (Znth equal em (@nil (list Z))) (@nil Z)) 0).
        { rewrite (@Znth_replace_Znth_Same (list (list Z)) (@nil (list Z)) em equal (replace_Znth old (replace_Znth d column rEm) plEm))
            by (try rewrite Hem_len; lia).
          rewrite (@Znth_replace_Znth_Diff (list Z) (@nil Z) plEm old a (replace_Znth d column rEm))
            by (try rewrite HplEm_len_r; lia).
          rewrite HplEm_eq. reflexivity. }
        assert (Heq_a : Znth j (Znth a (Znth equal (replace_Znth equal (replace_Znth old (replace_Znth d new_equal rEe) plEe) ee) (@nil (list Z))) (@nil Z)) 0
                      = Znth j (Znth a (Znth equal ee (@nil (list Z))) (@nil Z)) 0).
        { rewrite (@Znth_replace_Znth_Same (list (list Z)) (@nil (list Z)) ee equal (replace_Znth old (replace_Znth d new_equal rEe) plEe))
            by (try rewrite Hee_len; lia).
          rewrite (@Znth_replace_Znth_Diff (list Z) (@nil Z) plEe old a (replace_Znth d new_equal rEe))
            by (try rewrite HplEe_len_r; lia).
          rewrite HplEe_eq. reflexivity. }
        split; [rewrite Hmask_a; exact Hmask_old | rewrite Hmask_a, Heq_a; exact Htrans_old]. }
  }
  { assert (Hlt : e < equal).
    { destruct Hcond as [Hc | [Hc1 _]]; [lia | exfalso; exact (Hnee Hc1)]. }
    assert (He8 : e < 8) by lia.
    assert (Ha256 : a < 256) by lia.
    pose proof (Hclause e a ltac:(lia) ltac:(lia)) as Hx.
    assert (Hc : e < equal \/ (e = equal /\ (a < old \/ (a = old /\ 0 <= column))))
      by (left; exact Hlt).
    specialize (Hx Hc).
    destruct (Z.eq_dec e equal) as [Heq1 | _]; [exfalso; exact (Hnee Heq1) |].
    assert (Hdeg_e : Znth a (Znth e (replace_Znth equal (replace_Znth old (d + 1) rDe) de) (@nil Z)) 0
                   = Znth a (Znth e de (@nil Z)) 0).
    { rewrite (@Znth_replace_Znth_Diff (list Z) (@nil Z) de equal e (replace_Znth old (d + 1) rDe))
        by (try rewrite Hde_len; lia).
      reflexivity. }
    split.
    - rewrite Hdeg_e. exact (proj1 Hx).
    - intros j Hj. rewrite Hdeg_e in Hj.
      destruct (proj2 Hx j Hj) as [Hmask_old Htrans_old].
      assert (Hmask_e : Znth j (Znth a (Znth e (replace_Znth equal (replace_Znth old (replace_Znth d column rEm) plEm) em) (@nil (list Z))) (@nil Z)) 0
                      = Znth j (Znth a (Znth e em (@nil (list Z))) (@nil Z)) 0).
      { rewrite (@Znth_replace_Znth_Diff (list (list Z)) (@nil (list Z)) em equal e (replace_Znth old (replace_Znth d column rEm) plEm))
          by (try rewrite Hem_len; lia).
        reflexivity. }
      assert (Heq_e : Znth j (Znth a (Znth e (replace_Znth equal (replace_Znth old (replace_Znth d new_equal rEe) plEe) ee) (@nil (list Z))) (@nil Z)) 0
                    = Znth j (Znth a (Znth e ee (@nil (list Z))) (@nil Z)) 0).
      { rewrite (@Znth_replace_Znth_Diff (list (list Z)) (@nil (list Z)) ee equal e (replace_Znth old (replace_Znth d new_equal rEe) plEe))
          by (try rewrite Hee_len; lia).
        reflexivity. }
      split; [rewrite Hmask_e; exact Hmask_old | rewrite Hmask_e, Heq_e; exact Htrans_old]. }
Qed.
Lemma game_bit__bt_append : forall x r,
  0 <= r -> Z.land (Z.shiftr x r) 1 = (x / 2 ^ r) mod 2.
Proof.
  intros x r Hr.
  replace 1 with (Z.ones 1) by reflexivity.
  rewrite Z.land_ones by lia.
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma game_prefix_defaults__bt_append : forall n e a lim de em ee dz dp,
  game_table_prefix n e a lim de em ee ->
  0 <= e < n -> n <= 8 -> 0 <= a < 256 ->
  Znth e de dz = Znth e de nil /\
  Znth e em dp = Znth e em nil /\
  Znth e ee dp = Znth e ee nil /\
  Znth a (Znth e em nil) dz = Znth a (Znth e em nil) nil /\
  Znth a (Znth e ee nil) dz = Znth a (Znth e ee nil) nil.
Proof.
  intros n e a lim de em ee dz dp Hp He Hn Ha.
  destruct Hp as (Hd & Hdr & Hm & Hmr & Hq & Hqr & Hcl).
  assert (Hmp : Zlength (Znth e em nil) = 256).
  { pose proof (@Forall_Znth_Zlength _ _ em nil e Hmr ltac:(lia)) as H. exact (proj1 H). }
  assert (Hqp : Zlength (Znth e ee nil) = 256).
  { pose proof (@Forall_Znth_Zlength _ _ ee nil e Hqr ltac:(lia)) as H. exact (proj1 H). }
  repeat split; apply Znth_indep; lia.
Qed.
Lemma game_table_prefix_next_equal__bt_exits
    n equal old degrees masks equals :
  2 ^ n <= old ->
  game_table_prefix n equal old (-1) degrees masks equals ->
  game_table_prefix n (equal + 1) 0 (-1) degrees masks equals.
Proof.
  unfold game_table_prefix.
  intros Hold (Hd & Hdr & Hm & Hmr & Heq & Heqr & Hprefix).
  refine (conj Hd (conj Hdr (conj Hm (conj Hmr (conj Heq (conj Heqr _)))))).
  intros e a He Ha Hdone.
  assert (Hdone0 : e < equal \/
      (e = equal /\ (a < old \/ (a = old /\ 0 <= -1)))) by lia.
  specialize (Hprefix e a He Ha Hdone0).
  cbn zeta in *.
  destruct (Z.eq_dec e (equal + 1));
  destruct (Z.eq_dec e equal);
  destruct (Z.eq_dec a 0);
  destruct (Z.eq_dec a old); try lia; exact Hprefix.
Qed.
Lemma game_table_prefix_next_old__bt_exits
    n equal old column degrees masks equals :
  0 <= column -> column = 2 ^ n ->
  game_table_prefix n equal old column degrees masks equals ->
  game_table_prefix n equal (old + 1) (-1) degrees masks equals.
Proof.
  unfold game_table_prefix.
  intros Hcolumn Hlimit (Hd & Hdr & Hm & Hmr & Heq & Heqr & Hprefix).
  refine (conj Hd (conj Hdr (conj Hm (conj Hmr (conj Heq (conj Heqr _)))))).
  intros e a He Ha Hdone.
  assert (Hdone0 : e < equal \/
      (e = equal /\ (a < old \/ (a = old /\ 0 <= column)))) by lia.
  specialize (Hprefix e a He Ha Hdone0).
  cbn zeta in *.
  destruct (Z.eq_dec e equal);
  destruct (Z.eq_dec a (old + 1));
  destruct (Z.eq_dec a old); try lia; subst column; exact Hprefix.
Qed.
Lemma small_shift_product__shift_safety : forall n,
  1 <= n <= 8 ->
  0 <= Z.shiftl 1 n <= 256 /\ 0 <= n * Z.shiftl 1 n <= 2048.
Proof.
  intros n Hn.
  assert (n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8) as Hcases by lia.
  repeat destruct Hcases as [Hcases | Hcases]; subst n;
    vm_compute; intuition congruence.
Qed.
Lemma small_shift__cf_enter_clear : forall n,
  2 <= n <= 8 -> 4 <= Z.shiftl 1 n <= 256.
Proof.
  intros n Hn.
  assert (n = 2 \/ n = 3 \/ n = 4 \/ n = 5 \/ n = 6 \/ n = 7 \/ n = 8) as Hcases by lia.
  repeat destruct Hcases as [Hcases | Hcases]; subst n;
    vm_compute; intuition congruence.
Qed.
Lemma game_path_length__cf_distribution :
  forall n m u p v,
    valid_vpath (game_grid n m) u p v ->
    Zlength p = fst v + snd v - fst u - snd u + 1.
Proof.
  intros n m.
  apply valid_vpath_ind_1n.
  - intros v. rewrite Zlength_cons, Zlength_nil. lia.
  - intros u v p w [edge Hstep] Hp IH.
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    destruct Hstep as [_ [_ [Hedge _]]].
    change ((fst v = fst u /\ snd v = snd u + 1) \/
      (fst v = fst u + 1 /\ snd v = snd u)) in Hedge.
    rewrite Zlength_cons. destruct Hedge as [[? ?] | [? ?]]; lia.
Qed.
Lemma game_path_monotone__cf_distribution :
  forall n m u p v,
    valid_vpath (game_grid n m) u p v ->
    fst u <= fst v /\ snd u <= snd v.
Proof.
  intros n m. apply valid_vpath_ind_1n.
  - intros v. lia.
  - intros u v p w [edge Hstep] Hp IH.
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    destruct Hstep as [_ [_ [Hedge _]]].
    change ((fst v = fst u /\ snd v = snd u + 1) \/
      (fst v = fst u + 1 /\ snd v = snd u)) in Hedge.
    destruct Hedge as [[? ?] | [? ?]]; lia.
Qed.
Lemma game_lex_irreflexive__cf_distribution :
  forall a, ~ game_lex_lt a a.
Proof.
  intros a [_ [k [_ [_ Hlt]]]]. lia.
Qed.
Lemma game_binary_mask_unique__cf_distribution :
  forall n a b, 0 <= n ->
    0 <= a < 2 ^ n -> 0 <= b < 2 ^ n ->
    (forall row, 0 <= row < n ->
      (a / 2 ^ row) mod 2 = (b / 2 ^ row) mod 2) -> a = b.
Proof.
  intros n a b Hn Ha Hb Hbits.
  apply Z.bits_inj'. intros row Hrow. apply Z.b2z_inj.
  rewrite !Z.testbit_spec' by lia.
  destruct (Z_lt_ge_dec row n) as [Hinside | Houtside].
  - apply Hbits. lia.
  - assert (Hpow : 2 ^ n <= 2 ^ row).
    { apply Z.pow_le_mono_r; lia. }
    rewrite (Z.div_small a (2 ^ row)) by lia.
    rewrite (Z.div_small b (2 ^ row)) by lia.
    reflexivity.
Qed.
Lemma game_binary_mask_exists__cf_distribution :
  forall (k : nat) (digit : Z -> Z),
    (forall row, 0 <= row < Z.of_nat k -> 0 <= digit row < 2) ->
    exists mask, 0 <= mask < 2 ^ Z.of_nat k /\
      forall row, 0 <= row < Z.of_nat k ->
        (mask / 2 ^ row) mod 2 = digit row.
Proof.
  induction k as [|k IH]; intros digit Hdigits.
  - exists 0. split; [simpl; lia | intros row Hrow; simpl in Hrow; lia].
  - rewrite Nat2Z.inj_succ in Hdigits |- *.
    assert (Hhead : 0 <= digit 0 < 2) by (apply Hdigits; lia).
    assert (Htail : forall row, 0 <= row < Z.of_nat k ->
      0 <= digit (row + 1) < 2).
    { intros row Hrow. apply Hdigits. lia. }
    destruct (IH (fun row => digit (row + 1)) Htail)
      as [old [Hold Hbits]].
    exists (old * 2 + digit 0). split.
    + rewrite Z.pow_succ_r by lia. lia.
    + intros row Hrow. destruct (Z.eq_dec row 0) as [-> | Hnonzero].
      * rewrite Z.pow_0_r, Z.div_1_r.
        rewrite Z.add_mod by lia. rewrite Z.mod_mul by lia.
        rewrite (Z.mod_small (digit 0) 2) by lia. simpl.
        apply Z.mod_small. exact Hhead.
      * assert (Hpow : 2 ^ row = 2 * 2 ^ (row - 1)).
        { replace row with (Z.succ (row - 1)) at 1 by lia.
          rewrite Z.pow_succ_r by lia. reflexivity. }
        rewrite Hpow.
        rewrite <- Z.div_div by (first [lia | apply Z.pow_pos_nonneg; lia]).
        rewrite Z.div_add_l by lia.
        rewrite (Z.div_small (digit 0) 2) by lia. rewrite Z.add_0_r.
        specialize (Hbits (row - 1) ltac:(lia)).
        replace (row - 1 + 1) with row in Hbits by lia. exact Hbits.
Qed.
Lemma game_filling_mask_exists__cf_distribution :
  forall n m board, 0 <= n -> 0 < m -> game_filling n m board ->
    exists mask, 0 <= mask < 2 ^ n /\
      forall row, 0 <= row < n ->
        Znth 0 (Znth row board nil) 0 = (mask / 2 ^ row) mod 2.
Proof.
  intros n m board Hn Hm [[Hlen Hrows] Hpaths].
  assert (Hnat : Z.of_nat (Z.to_nat n) = n) by (apply Z2Nat.id; lia).
  assert (Hdigits : forall row, 0 <= row < Z.of_nat (Z.to_nat n) ->
    0 <= Znth 0 (Znth row board nil) 0 < 2).
  { intros row Hrow. rewrite Hnat in Hrow.
    pose proof (Forall_Znth_Zlength
      (fun line => Zlength line = m /\ Forall (fun d => 0 <= d < 2) line)
      board nil row Hrows ltac:(lia)) as [Hline Hlinebits].
    exact (Forall_Znth_Zlength (fun d => 0 <= d < 2)
      (Znth row board nil) 0 0 Hlinebits ltac:(lia)).
  }
  destruct (game_binary_mask_exists__cf_distribution (Z.to_nat n)
    (fun row => Znth 0 (Znth row board nil) 0) Hdigits)
    as [mask [Hmask Hbits]].
  rewrite Hnat in Hmask, Hbits. exists mask. split; [exact Hmask |].
  intros row Hrow. symmetry. apply Hbits. exact Hrow.
Qed.
Lemma game_sum_subset_indicator__cf_distribution :
  forall (A : Type) (P Q : A -> Prop) (FP : Finite P) (f : A -> Z),
    @Sum.sum A (fun x => P x /\ Q x) (@Finite_subset A P Q FP) f =
    @Sum.sum A P FP (fun x => if prop_dec (Q x) then f x else 0).
Proof.
  intros A P Q FP f. unfold Sum.sum.
  change (fold_right (fun x acc => f x + acc) 0
    (filter (fun x => if prop_dec (Q x) then true else false) (@enum A P FP)) =
    fold_right (fun x acc => (if prop_dec (Q x) then f x else 0) + acc) 0
      (@enum A P FP)).
  induction (@enum A P FP) as [|a l IH]; simpl; [reflexivity |].
  destruct (prop_dec (Q a)); simpl; lia.
Qed.
Lemma game_sum_swap__cf_distribution :
  forall (A B : Type) (P : A -> Prop) (Q : B -> Prop)
    (FP : Finite P) (FQ : Finite Q) (f : A -> B -> Z),
    @Sum.sum A P FP (fun a => @Sum.sum B Q FQ (fun b => f a b)) =
    @Sum.sum B Q FQ (fun b => @Sum.sum A P FP (fun a => f a b)).
Proof.
  intros A B P Q FP FQ f. unfold Sum.sum.
  remember (@enum A P FP) as la eqn:Ha.
  remember (@enum B Q FQ) as lb eqn:Hb. clear Ha Hb.
  induction la as [|a la IH]; simpl.
  - induction lb; simpl; lia.
  - rewrite IH.
    assert (Hdist : forall l : list B,
      fold_right (fun b acc => f a b + acc) 0 l +
      fold_right (fun b acc =>
        fold_right (fun a acc => f a b + acc) 0 la + acc) 0 l =
      fold_right (fun b acc => f a b +
        fold_right (fun a acc => f a b + acc) 0 la + acc) 0 l).
    { intros l. induction l; simpl; lia. }
    apply Hdist.
Qed.
Lemma game_sum_kronecker__cf_distribution :
  forall (A : Type) (P : A -> Prop) (FP : Finite P) x0,
    P x0 ->
    @Sum.sum A P FP (fun x => if prop_dec (x = x0) then 1 else 0) = 1.
Proof.
  intros A P FP x0 Hx0.
  assert (Hzero : forall l : list A, ~ In x0 l ->
    fold_right (fun x acc => (if prop_dec (x = x0) then 1 else 0) + acc) 0 l = 0).
  { intros l. induction l as [|a l IH]; intros Hnot; simpl; [reflexivity |].
    destruct (prop_dec (a = x0)) as [-> | Hneq].
    - exfalso. apply Hnot. left. reflexivity.
    - simpl. apply IH. intro Hin. apply Hnot. right. exact Hin.
  }
  pose proof (@enum_nodup A P FP) as Hnodup.
  pose proof (proj1 (@enum_ok A P FP x0) Hx0) as Hin.
  unfold Sum.sum. revert Hnodup Hin.
  induction (@enum A P FP) as [|a l IH]; intros Hnodup Hin; simpl in *.
  - contradiction.
  - inversion Hnodup as [|? ? Hnot Htail]; subst.
    destruct (prop_dec (a = x0)) as [-> | Hneq].
    + rewrite Hzero by exact Hnot. lia.
    + simpl. apply IH; [exact Htail |]. destruct Hin as [Heq | Hin]; [congruence | exact Hin].
Qed.
Lemma game_sum_unique_indicator__cf_distribution :
  forall (A : Type) (P : A -> Prop) (FP : Finite P) (R : A -> Prop) x0,
    P x0 -> R x0 -> (forall x, P x -> R x -> x = x0) ->
    @Sum.sum A P FP (fun x => if prop_dec (R x) then 1 else 0) = 1.
Proof.
  intros A P FP R x0 HP HR Hunique.
  transitivity (@Sum.sum A P FP (fun x => if prop_dec (x = x0) then 1 else 0)).
  - apply Sum.sum_ext. intros x Hx.
    destruct (prop_dec (R x)) as [Hyes | Hno];
      destruct (prop_dec (x = x0)) as [Heq | Hneq]; try reflexivity.
    + exfalso. apply Hneq. apply Hunique; assumption.
    + subst x. contradiction.
  - apply game_sum_kronecker__cf_distribution. exact HP.
Qed.
Lemma game_same_column_path_unique__cf_initial_distribution :
  forall n m u p v,
    valid_vpath (game_grid n m) u p v ->
    forall q, valid_vpath (game_grid n m) u q v ->
      snd u = snd v -> p = q.
Proof.
  intros n m.
  refine (valid_vpath_ind_1n (game_grid n m)
    (fun u p v => forall q, valid_vpath (game_grid n m) u q v ->
      snd u = snd v -> p = q) _ _).
  - intros v q Hq Heq.
    pose proof (game_path_length__cf_distribution n m v q v Hq) as Hlen.
    destruct (valid_vpath_start (game_grid n m) v q v Hq) as [qs ->].
    rewrite Zlength_cons, Zlength_correct in Hlen.
    assert (Hnil : qs = nil).
    { apply length_zero_iff_nil. lia. }
    subst qs. reflexivity.
  - intros u v p w Hstep Hp IH q Hq Hrow.
    pose proof (game_path_monotone__cf_distribution n m v p w Hp) as Hmon.
    destruct Hstep as [edge Hstep].
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    destruct Hstep as [_ [_ [Hedge _]]].
    change ((fst v = fst u /\ snd v = snd u + 1) \/
      (fst v = fst u + 1 /\ snd v = snd u)) in Hedge.
    assert (Hvrow : snd v = snd u) by (destruct Hedge as [[? ?] | [? ?]]; lia).
    assert (Hvcol : fst v = fst u + 1) by (destruct Hedge as [[? ?] | [? ?]]; lia).
    destruct (valid_vpath_inv_1n (game_grid n m) u q w Hq)
      as [[Hqshape Huw] | [v2 [q' [Hqshape [Hstep2 Hq']]]]].
    + subst w. lia.
    + pose proof (game_path_monotone__cf_distribution n m v2 q' w Hq') as Hmon2.
      destruct Hstep2 as [edge2 Hstep2].
      change (gstep_aux (game_grid n m) edge2 u v2) in Hstep2.
      destruct Hstep2 as [_ [_ [Hedge2 _]]].
      change ((fst v2 = fst u /\ snd v2 = snd u + 1) \/
        (fst v2 = fst u + 1 /\ snd v2 = snd u)) in Hedge2.
      assert (Hv2row : snd v2 = snd u) by (destruct Hedge2 as [[? ?] | [? ?]]; lia).
      assert (Hv2col : fst v2 = fst u + 1) by (destruct Hedge2 as [[? ?] | [? ?]]; lia).
      assert (Hv2 : v2 = v).
      { destruct v2 as [r2 c2], v as [r c]. simpl in *. f_equal; lia. }
      subst v2 q. f_equal. apply IH; [exact Hq' | lia].
Qed.
Lemma game_single_column_ordered__cf_initial_distribution :
  forall n board, game_ordered_paths n 1 board.
Proof.
  intros n board p q Hp Hq Hlex.
  assert (p = q).
  { eapply game_same_column_path_unique__cf_initial_distribution;
      [exact Hp | exact Hq | simpl; lia]. }
  subst q. exfalso. exact (game_lex_irreflexive__cf_distribution _ Hlex).
Qed.
Lemma game_single_column_boundary__cf_initial_distribution :
  forall n mask e board, 0 < n ->
  (game_boundary n 1 mask e board <->
    (Zlength board = n /\
      Forall (fun row => Zlength row = 1 /\ Forall (fun d => 0 <= d < 2) row) board) /\
    0 <= mask < 2 ^ n /\ e = n - 1 /\
    (forall row, 0 <= row < n ->
      Znth 0 (Znth row board []) 0 = (mask / 2 ^ row) mod 2)).
Proof.
  intros n mask e board Hn. split.
  - intros [[Hshape Hordered] [Hmask [He [Hbits Hsuffix]]]].
    split; [exact Hshape |]. split; [exact Hmask |]. split; [|exact Hbits].
    assert (Hsame : forall p q,
      valid_vpath (game_grid n 1) (0, 0) p (n - 1, 1 - 1) ->
      valid_vpath (game_grid n 1) (0, 0) q (n - 1, 1 - 1) ->
      game_digits board p = game_digits board q).
    { intros p q Hp Hq. assert (p = q).
      { eapply game_same_column_path_unique__cf_initial_distribution;
          [exact Hp | exact Hq | simpl; lia]. }
      subst q. reflexivity. }
    pose proof (proj2 (Hsuffix 0 ltac:(lia)) Hsame). lia.
  - intros [Hshape [Hmask [-> Hbits]]].
    unfold game_boundary. split.
    + split; [exact Hshape | apply game_single_column_ordered__cf_initial_distribution].
    + split; [exact Hmask |]. split; [lia |]. split; [exact Hbits |].
      intros row Hrow. split; [|lia]. intros _ p q Hp Hq.
      assert (p = q).
      { eapply game_same_column_path_unique__cf_initial_distribution;
          [exact Hp | exact Hq | simpl; lia]. }
      subst q. reflexivity.
Qed.
Lemma game_column_rows__cf_initial_distribution :
  forall (k : nat) (digit : Z -> Z),
  (forall row, 0 <= row < Z.of_nat k -> 0 <= digit row < 2) ->
  exists board, Zlength board = Z.of_nat k /\
    Forall (fun line => Zlength line = 1 /\ Forall (fun d => 0 <= d < 2) line) board /\
    forall row, 0 <= row < Z.of_nat k -> Znth 0 (Znth row board []) 0 = digit row.
Proof.
  induction k as [|k IH]; intros digit Hdigits.
  - exists []. split; [reflexivity |]. split; [constructor |].
    intros row Hrow. simpl in Hrow. lia.
  - rewrite Nat2Z.inj_succ in Hdigits |- *.
    destruct (IH (fun row => digit (row + 1)) ltac:(intros; apply Hdigits; lia))
      as [board [Hlen [Hrows Hheads]]].
    exists ([digit 0] :: board). split; [rewrite Zlength_cons; lia |].
    split.
    + constructor; [|exact Hrows]. split; [reflexivity |].
      constructor; [apply Hdigits; lia | constructor].
    + intros row Hrow. destruct (Z.eq_dec row 0) as [-> | Hneq].
      * repeat rewrite Znth0_cons. reflexivity.
      * rewrite Znth_cons by lia. specialize (Hheads (row - 1) ltac:(lia)).
        replace (row - 1 + 1) with row in Hheads by lia. exact Hheads.
Qed.
Lemma game_single_column_exists__cf_initial_distribution :
  forall n mask, 0 < n -> 0 <= mask < 2 ^ n ->
  exists board, game_boundary n 1 mask (n - 1) board.
Proof.
  intros n mask Hn Hmask.
  assert (Hnat : Z.of_nat (Z.to_nat n) = n) by (apply Z2Nat.id; lia).
  destruct (game_column_rows__cf_initial_distribution (Z.to_nat n)
    (fun row => (mask / 2 ^ row) mod 2)
    ltac:(intros row Hrow; apply Z.mod_pos_bound; lia))
    as [board [Hlen [Hrows Hbits]]].
  rewrite Hnat in Hlen, Hbits. exists board.
  apply (proj2 (game_single_column_boundary__cf_initial_distribution n mask (n - 1) board Hn)).
  split; [split; assumption |]. split; [exact Hmask |].
  split; [reflexivity | exact Hbits].
Qed.
Lemma game_single_column_unique__cf_initial_distribution :
  forall n mask e b1 b2, 0 < n ->
    game_boundary n 1 mask e b1 -> game_boundary n 1 mask e b2 -> b1 = b2.
Proof.
  intros n mask e b1 b2 Hn HB1 HB2.
  destruct (proj1 (game_single_column_boundary__cf_initial_distribution n mask e b1 Hn) HB1)
    as [[Hlen1 Hrows1] [_ [_ Hbits1]]].
  destruct (proj1 (game_single_column_boundary__cf_initial_distribution n mask e b2 Hn) HB2)
    as [[Hlen2 Hrows2] [_ [_ Hbits2]]].
  apply (proj2 (list_eq_ext b1 b2 [])). split; [lia |].
  intros row Hrow.
  pose proof (Forall_Znth_Zlength _ b1 [] row Hrows1 Hrow) as [Hr1 _].
  pose proof (Forall_Znth_Zlength _ b2 [] row Hrows2 ltac:(lia)) as [Hr2 _].
  apply (proj2 (list_eq_ext (Znth row b1 []) (Znth row b2 []) 0)).
  split; [lia |]. intros c Hc. assert (c = 0) by lia. subst c.
  rewrite (Hbits1 row ltac:(lia)), (Hbits2 row ltac:(lia)). reflexivity.
Qed.
Lemma game_single_column_boundary_count__cf_initial_distribution :
  forall n mask e, 0 < n -> 0 <= mask < 2 ^ n ->
  game_boundary_count n 1 mask e = if Z.eq_dec e (n - 1) then 1 else 0.
Proof.
  intros n mask e Hn Hmask.
  unfold game_boundary_count. rewrite game_sum_subset_indicator__cf_distribution.
  destruct (Z.eq_dec e (n - 1)) as [-> | Hneq].
  - destruct (game_single_column_exists__cf_initial_distribution n mask Hn Hmask) as [b HB].
    apply (game_sum_unique_indicator__cf_distribution _ _ _ _ b).
    + exact (proj1 HB).
    + exact HB.
    + intros x Hfill Hbound. eapply game_single_column_unique__cf_initial_distribution;
        [exact Hn | exact Hbound | exact HB].
  - transitivity (Sum.sum (game_filling n 1) (fun _ => 0)).
    + apply Sum.sum_ext. intros b Hfill.
      destruct (prop_dec (game_boundary n 1 mask e b)) as [HB | Hnot]; [|reflexivity].
      exfalso. apply Hneq.
      exact (proj1 (proj2 (proj2
        (proj1 (game_single_column_boundary__cf_initial_distribution n mask e b Hn) HB)))).
    + apply Sum.sum_zero.
Qed.
Lemma game_single_column_counts__cf_initial_distribution :
  forall n, 0 < n -> game_count n 1 = 2 ^ n /\
    forall mask e, 0 <= mask < 2 ^ n ->
      game_boundary_count n 1 mask e = if Z.eq_dec e (n - 1) then 1 else 0.
Proof.
  intros n Hn. split; [|intros; apply game_single_column_boundary_count__cf_initial_distribution; assumption].
  assert (Hpow : 0 < 2 ^ n) by (apply Z.pow_pos_nonneg; lia).
  transitivity (Sum.sum (fun a => 0 <= a < 2 ^ n)
    (fun a => game_boundary_count n 1 a (n - 1))).
  - unfold game_count.
    transitivity (Sum.sum (fun a => 0 <= a < 2 ^ n)
      (fun a => Sum.sum (game_filling n 1)
        (fun b => if prop_dec (game_boundary n 1 a (n - 1) b) then 1 else 0))).
    + rewrite game_sum_swap__cf_distribution.
      apply Sum.sum_ext. intros b Hfill. symmetry.
      destruct (game_filling_mask_exists__cf_distribution n 1 b ltac:(lia) ltac:(lia) Hfill)
        as [mask [Hmask Hbits]].
      assert (HB : game_boundary n 1 mask (n - 1) b).
      { apply (proj2 (game_single_column_boundary__cf_initial_distribution n mask (n - 1) b Hn)).
        split; [exact (proj1 Hfill) |]. split; [exact Hmask |]. split; [reflexivity | exact Hbits]. }
      apply (game_sum_unique_indicator__cf_distribution _ _ _ _ mask);
        [exact Hmask | exact HB |].
      intros a Ha HBa.
      destruct HB as [_ [_ [_ [Hbits0 _]]]].
      destruct HBa as [_ [_ [_ [Hbitsa _]]]].
      apply (game_binary_mask_unique__cf_distribution n a mask ltac:(lia) Ha Hmask).
      intros row Hrow. rewrite <- (Hbitsa row Hrow), <- (Hbits0 row Hrow). reflexivity.
    + apply Sum.sum_ext. intros a Ha. unfold game_boundary_count.
      symmetry. apply game_sum_subset_indicator__cf_distribution.
  - transitivity (Sum.sum (fun a => 0 <= a < 2 ^ n) (fun _ => 1)).
    + apply Sum.sum_ext. intros a Ha.
      rewrite game_single_column_boundary_count__cf_initial_distribution by assumption.
      destruct (Z.eq_dec (n - 1) (n - 1)); congruence.
    + rewrite sum_Z_range_const by lia. lia.
Qed.
Lemma game_initial_distribution__cf_initial_distribution :
  forall n cu (d : list Z), 0 < n <= 8 -> 2 ^ n <= 256 ->
  Zlength cu = 8 -> Forall (fun row => Zlength row = 256) cu ->
  (forall r c, 0 <= r < 8 -> 0 <= c < 256 ->
    (r = n - 1 /\ c < 2 ^ n -> Znth c (Znth r cu d) 0 = 1) /\
    (r <> n - 1 \/ 2 ^ n <= c -> Znth c (Znth r cu d) 0 = 0)) ->
  game_distribution n 1 cu.
Proof.
  intros n cu d Hn Hpow Hlen Hrows Hinit.
  assert (Hcells : forall e a, 0 <= e < 8 -> 0 <= a < 256 ->
    Znth a (Znth e cu []) 0 =
      if Z.eq_dec e (n - 1) then if Z_lt_dec a (2 ^ n) then 1 else 0 else 0).
  { intros e a He Ha. rewrite (Znth_indep cu e [] d) by lia.
    destruct (Z.eq_dec e (n - 1)) as [Heq | Hneq].
    - destruct (Z_lt_dec a (2 ^ n)) as [Hlt | Hge].
      + apply (proj1 (Hinit e a He Ha)). split; assumption.
      + apply (proj2 (Hinit e a He Ha)). right. lia.
    - apply (proj2 (Hinit e a He Ha)). left. exact Hneq. }
  unfold game_distribution. split; [exact Hlen |]. split; [exact Hrows |]. split.
  - intros e a He Ha. rewrite Hcells by assumption.
    destruct (Z.eq_dec e (n - 1)); [destruct (Z_lt_dec a (2 ^ n)) |]; lia.
  - intros e a He Ha. rewrite Hcells by lia.
    rewrite game_single_column_boundary_count__cf_initial_distribution by lia.
    destruct (Z.eq_dec e (n - 1)); [destruct (Z_lt_dec a (2 ^ n)) |];
      try lia; reflexivity.
Qed.
Lemma game_accumulation_zero__cf_accumulation_start : forall n counts next degrees masks equals d,
  Zlength next = 8 -> Forall (fun row => Zlength row = 256) next ->
  (forall e a, 0 <= e < 8 -> 0 <= a < 256 ->
    Znth a (Znth e next d) 0 = 0) ->
  game_accumulation n 0 0 0 counts next degrees masks equals.
Proof.
  intros n counts next degrees masks equals d Hlen Hrows Hzero.
  unfold game_accumulation. split; [exact Hlen|]. split; [exact Hrows|].
  intros e a He Ha.
  rewrite (Znth_indep next e [] d) by lia.
  rewrite Hzero by assumption. split; [lia|]. intros _.
  unfold game_predecessor_sum.
  assert (Hz : forall (P : Z -> Prop) (fin : Finite P) f,
    (forall z, P z -> f z = 0) -> @Sum.sum Z P fin f = 0).
  { intros P fin f Hf. rewrite (sum_ext P f (fun _ => 0)) by exact Hf. apply sum_zero. }
  rewrite Hz; [reflexivity|]. intros e' He'.
  apply Hz. intros a' Ha'. apply Hz. intros j Hj.
  destruct (prop_dec _); [exfalso; lia|reflexivity].
Qed.
Lemma game_filter_bound__cf_accumulation_start : forall (p : Z -> bool) xs,
  Zlength (filter p xs) <= Zlength xs.
Proof.
  intros p xs. induction xs as [|x xs IH].
  - reflexivity.
  - change (Zlength (if p x then x :: filter p xs else filter p xs) <= Zlength (x :: xs)).
    destruct (p x); rewrite !Zlength_cons; lia.
Qed.
Lemma game_range_length__cf_accumulation_start : forall lo hi,
  lo <= hi -> Zlength (Zrange lo hi) = hi - lo.
Proof.
  intros lo hi H. unfold Zrange.
  assert (Haux : forall k start, Zlength (Zrange_aux start k) = Z.of_nat k).
  { induction k; intros start; simpl; rewrite ?Zlength_nil, ?Zlength_cons, ?IHk; lia. }
  rewrite Haux, Z2Nat.id by lia. reflexivity.
Qed.
Lemma game_table_bounds__cf_accumulation_start : forall n degrees masks equals e a d dd,
  game_table_prefix n n 0 (-1) degrees masks equals ->
  0 <= e < n -> n <= 8 -> 2 ^ n <= 256 -> 0 <= a < 2 ^ n ->
  0 <= Znth a (Znth e degrees d) 0 <= 2 ^ n /\
  (0 < Znth a (Znth e degrees d) 0 ->
    0 <= Znth 0 (Znth a (Znth e masks dd) d) 0 < 2 ^ n /\
    0 <= Znth 0 (Znth a (Znth e equals dd) d) 0 < n).
Proof.
  intros n degrees masks equals e a d dd Htab He Hn Hpow Ha.
  destruct Htab as (Hld & Hrd & Hlm & Hrm & Hle & Hre & Htab).
  rewrite (Znth_indep degrees e d []) by lia.
  rewrite (Znth_indep masks e dd []) by lia.
  rewrite (Znth_indep equals e dd []) by lia.
  pose proof (Forall_Znth_Zlength _ masks [] e Hrm ltac:(lia)) as Hm.
  pose proof (Forall_Znth_Zlength _ equals [] e Hre ltac:(lia)) as Hq.
  destruct Hm as [Hm _]. destruct Hq as [Hq _].
  rewrite (Znth_indep (Znth e masks []) a d []) by lia.
  rewrite (Znth_indep (Znth e equals []) a d []) by lia.
  specialize (Htab e a He Ha ltac:(left; lia)).
  destruct (Z.eq_dec e n); [lia|]. simpl in Htab.
  destruct Htab as [Hdeg Hedges]. rewrite Hdeg.
  assert (Hlim : 0 <= 2 ^ n) by (apply Z.pow_nonneg; lia).
  assert (Hb : 0 <= Zlength (game_successors n e a (2 ^ n)) <= 2 ^ n).
  { split; [apply Zlength_nonneg|]. unfold game_successors.
    eapply Z.le_trans; [apply game_filter_bound__cf_accumulation_start|].
    rewrite game_range_length__cf_accumulation_start by lia. lia. }
  split; [exact Hb|]. intro Hpos.
  specialize (Hedges 0 ltac:(lia)). destruct Hedges as [Hmask Htrans].
  split.
  - rewrite Hmask. pose proof (Znth_In_Zlength (game_successors n e a (2 ^ n)) 0 0 ltac:(lia)) as Hin.
    unfold game_successors in Hin. apply filter_In in Hin as [Hin _].
    apply In_Zrange in Hin. exact Hin.
  - unfold game_transition in Htrans. destruct Htrans as [_ [Hnew _]]. lia.
Qed.
Lemma sum_Z_range_single_point__cf_edge_update :
  forall lo hi i c,
    lo <= i < hi ->
    sum (fun x => lo <= x < hi) (fun x => if Z.eq_dec x i then c else 0) = c.
Proof.
  intros lo hi i c Hi.
  rewrite (sum_Z_range_split lo i hi) by lia.
  rewrite (sum_Z_range_split i (i + 1) hi) by lia.
  assert (Hleft : sum (fun x => lo <= x < i) (fun x => if Z.eq_dec x i then c else 0) = 0).
  { apply sum_Z_range_eq_zero. intros x Hx.
    destruct (Z.eq_dec x i) as [-> | Hne]; [lia | reflexivity]. }
  assert (Hmid : sum (fun x => i <= x < i + 1) (fun x => if Z.eq_dec x i then c else 0) = c).
  { rewrite sum_Z_range_single.
    destruct (Z.eq_dec i i) as [Heq | Hne]; [reflexivity | exfalso; apply Hne; reflexivity]. }
  assert (Hright : sum (fun x => i + 1 <= x < hi) (fun x => if Z.eq_dec x i then c else 0) = 0).
  { apply sum_Z_range_eq_zero. intros x Hx.
    destruct (Z.eq_dec x i) as [-> | Hne]; [lia | reflexivity]. }
  rewrite Hleft, Hmid, Hright. ring.
Qed.
Lemma Z_shiftl_1_pow__cf_edge_update :
  forall n, 0 <= n -> Z.shiftl 1 n = 2 ^ n.
Proof.
  intros n Hn. destruct n as [|p|p]; cbn.
  - reflexivity.
  - reflexivity.
  - lia.
Qed.
Lemma mod_wrap__cf_edge_update :
  forall a b, 0 < b -> b <= a < 2 * b -> a mod b = a - b.
Proof.
  intros a b Hb [Hge Hlt].
  symmetry. apply Z.mod_unique with (q := 1); lia.
Qed.
Lemma mod_no_wrap__cf_edge_update :
  forall a b, 0 <= a < b -> a mod b = a.
Proof.
  intros a b H. apply Z.mod_small. lia.
Qed.
Lemma Forall_replace_Znth__cf_edge_update :
  forall {A : Type} (P : A -> Prop) i v l,
    Forall P l -> P v -> Forall P (replace_Znth i v l).
Proof.
  intros A P i v l H.
  revert i.
  induction H as [|x xs Hx Hxs IH]; intros i Hv.
  - constructor.
  - destruct (Z_lt_le_dec 0 i) as [Hpos | Hnonpos].
    + rewrite replace_Znth_cons by lia.
      constructor; [exact Hx | apply IH; exact Hv].
    + assert (Hto : Z.to_nat i = 0%nat) by lia.
      replace (replace_Znth i v (x :: xs)) with (v :: xs).
      * constructor; assumption.
      * unfold replace_Znth. rewrite Hto. reflexivity.
Qed.
Lemma nth_default__cf_edge_update :
  forall {A : Type} (l : list A) i d1 d2,
    0 <= i < Zlength l -> Znth i l d1 = Znth i l d2.
Proof.
  intros A l i d1 d2 H.
  unfold Znth. apply nth_indep.
  rewrite Zlength_correct in H. lia.
Qed.
Lemma game_predecessor_edge_step__cf_edge_update :
  forall n equal mask edge te tm counts degrees masks equals,
    0 <= equal < n -> 0 <= mask < 2 ^ n ->
    0 <= edge < Znth mask (Znth equal degrees []) 0 ->
    game_predecessor_sum n equal mask (edge + 1) te tm counts degrees masks equals =
    game_predecessor_sum n equal mask edge te tm counts degrees masks equals +
    (if prop_dec (Znth edge (Znth mask (Znth equal masks []) []) 0 = tm /\
                  Znth edge (Znth mask (Znth equal equals []) []) 0 = te)
     then Znth mask (Znth equal counts []) 0 else 0).
Proof.
  intros n equal mask edge te tm counts degrees masks equals He Ha Hj.
  set (v := if prop_dec
    (Znth edge (Znth mask (Znth equal masks []) []) 0 = tm /\
     Znth edge (Znth mask (Znth equal equals []) []) 0 = te)
    then Znth mask (Znth equal counts []) 0 else 0).
  assert (Hdelta :
    sum (fun e => 0 <= e < n) (fun e =>
      sum (fun a => 0 <= a < 2 ^ n) (fun a =>
        sum (fun j => 0 <= j < Znth a (Znth e degrees []) 0) (fun j =>
          if Z.eq_dec e equal then
            if Z.eq_dec a mask then if Z.eq_dec j edge then v else 0 else 0
          else 0))) = v).
  {
    transitivity (sum (fun e => 0 <= e < n)
      (fun e => if Z.eq_dec e equal then v else 0)).
    - apply sum_Z_range_ext. intros e He'.
      destruct (Z.eq_dec e equal) as [->|Hne].
      + transitivity (sum (fun a => 0 <= a < 2 ^ n)
          (fun a => if Z.eq_dec a mask then v else 0)).
        * apply sum_Z_range_ext. intros a Ha'.
          destruct (Z.eq_dec a mask) as [->|Hne'].
          -- apply sum_Z_range_single_point__cf_edge_update. exact Hj.
          -- apply sum_Z_range_zero.
        * apply sum_Z_range_single_point__cf_edge_update. exact Ha.
      + rewrite (sum_Z_range_eq_zero 0 (2 ^ n)); [reflexivity|].
        intros a Ha'. apply sum_Z_range_zero.
    - apply sum_Z_range_single_point__cf_edge_update. exact He.
  }
  unfold game_predecessor_sum.
  rewrite <- Hdelta. rewrite <- sum_Z_range_add.
  apply sum_Z_range_ext. intros e He'.
  rewrite <- sum_Z_range_add.
  apply sum_Z_range_ext. intros a Ha'.
  rewrite <- sum_Z_range_add.
  apply sum_Z_range_ext. intros j Hj'.
  unfold v.
  destruct (Z.eq_dec e equal) as [Heq|Hne];
  destruct (Z.eq_dec a mask) as [Haeq|Hane];
  destruct (Z.eq_dec j edge) as [Hjeq|Hjne];
  subst;
  repeat match goal with
  | |- context [if prop_dec ?P then _ else _] => destruct (prop_dec P)
  end;
  try ring; exfalso; intuition lia.
Qed.
Lemma game_accumulation_edge_update__cf_edge_update :
  forall n equal mask edge counts next degrees masks equals,
    0 <= n <= 8 -> 2 ^ n <= 256 ->
    0 <= equal < n -> 0 <= mask < 2 ^ n ->
    0 <= edge < Znth mask (Znth equal degrees []) 0 ->
    let te := Znth edge (Znth mask (Znth equal equals []) []) 0 in
    let tm := Znth edge (Znth mask (Znth equal masks []) []) 0 in
    0 <= te < n -> 0 <= tm < 2 ^ n ->
    game_accumulation n equal mask edge counts next degrees masks equals ->
    game_accumulation n equal mask (edge + 1) counts
      (replace_Znth te (replace_Znth tm
        ((Znth tm (Znth te next []) 0 + Znth mask (Znth equal counts []) 0)
           mod 1000000007) (Znth te next [])) next)
      degrees masks equals.
Proof.
  intros n equal mask edge counts next degrees masks equals Hn Hpow He Ha Hj
    te tm Hte Htm [Hlen [Hrows Hacc]].
  assert (Hte8 : 0 <= te < 8) by lia.
  assert (Htm256 : 0 <= tm < 256) by lia.
  assert (Htlen : Zlength (Znth te next []) = 256).
  { eapply Forall_Znth_Zlength; [exact Hrows|rewrite Hlen; lia]. }
  split.
  - rewrite Zlength_replace_Znth. exact Hlen.
  - split.
    + apply Forall_replace_Znth__cf_edge_update; [exact Hrows|].
      rewrite Zlength_replace_Znth. exact Htlen.
    + intros e a He8 Ha256.
      assert (Helen : 0 <= e < Zlength next) by lia.
      assert (Htelen : 0 <= te < Zlength next) by lia.
      destruct (Hacc e a He8 Ha256) as [Hbound Hval].
      destruct (Z.eq_dec e te) as [->|Hene].
      * rewrite Znth_replace_Znth_Same by exact Htelen.
        destruct (Z.eq_dec a tm) as [->|Hane].
        -- rewrite Znth_replace_Znth_Same by lia.
           split; [apply Z.mod_pos_bound; lia|].
           intros Hvalid.
           rewrite game_predecessor_edge_step__cf_edge_update by assumption.
           fold te tm.
           destruct (prop_dec (tm = tm /\ te = te)) as [_|Hbad]; [|tauto].
           rewrite (Hval Hvalid).
           rewrite Z.add_mod_idemp_l by lia. reflexivity.
        -- rewrite Znth_replace_Znth_Diff by lia.
           split; [exact Hbound|]. intros Hvalid.
           rewrite game_predecessor_edge_step__cf_edge_update by assumption.
           fold te tm.
           destruct (prop_dec (tm = a /\ te = te)) as [Hbad|_]; [intuition|].
           rewrite Z.add_0_r. apply Hval. exact Hvalid.
      * rewrite Znth_replace_Znth_Diff by lia.
        split; [exact Hbound|]. intros Hvalid.
        rewrite game_predecessor_edge_step__cf_edge_update by assumption.
        fold te tm.
        destruct (prop_dec (tm = a /\ te = e)) as [Hbad|_]; [intuition|].
        rewrite Z.add_0_r. apply Hval. exact Hvalid.
Qed.
Lemma game_3d_default__cf_edge_update :
  forall (l : list (list (list Z))) e a d2 d1,
    Zlength l = 8 ->
    Forall (fun plane => Zlength plane = 256 /\
      Forall (fun row => Zlength row = 256) plane) l ->
    0 <= e < 8 -> 0 <= a < 256 ->
    Znth a (Znth e l d2) d1 = Znth a (Znth e l []) [].
Proof.
  intros l e a d2 d1 Hlen Hrows He Ha.
  rewrite (nth_default__cf_edge_update l e d2 []) by lia.
  apply nth_default__cf_edge_update.
  pose proof (Forall_Znth_Zlength _ l [] e Hrows ltac:(lia)) as Hr.
  destruct Hr as [Hr _]. rewrite Hr. exact Ha.
Qed.
Lemma game_table_next_edge_bounds__cf_edge_update :
  forall n degrees masks equals e a j,
    game_table_prefix n n 0 (-1) degrees masks equals ->
    0 <= e < n -> 0 <= a < 2 ^ n ->
    0 <= j < Znth a (Znth e degrees []) 0 ->
    ((0 <= Znth j (Znth a (Znth e masks []) []) 0 < 2 ^ n /\
      0 <= Znth j (Znth a (Znth e equals []) []) 0) /\
      Znth j (Znth a (Znth e equals []) []) 0 < n).
Proof.
  intros n degrees masks equals e a j
    [_ [_ [_ [_ [_ [_ HT]]]]]] He Ha Hj.
  specialize (HT e a He Ha (or_introl (proj2 He))).
  cbn zeta in HT.
  destruct (Z.eq_dec e n) as [Hbad|Hne]; [lia|].
  destruct HT as [Hdeg Hedge].
  destruct (Hedge j Hj) as [Hmask Htransition].
  assert (Hrange : 0 <= Znth j (Znth a (Znth e masks []) []) 0 < 2 ^ n).
  { rewrite Hmask. apply In_Zrange.
    pose proof (Znth_In_Zlength (game_successors n e a (2 ^ n)) 0 j
      ltac:(rewrite <- Hdeg; exact Hj)) as Hin.
    unfold game_successors in Hin. apply filter_In in Hin. tauto. }
  destruct Htransition as [_ [Hnew _]]. intuition lia.
Qed.
Lemma if_dec_iff__cf_accumulation_boundaries : forall (P Q : Prop) (c : Z),
  (P <-> Q) ->
  (if prop_dec P then c else 0) = (if prop_dec Q then c else 0).
Proof.
  intros P Q c Hiff.
  destruct (prop_dec P) as [HP | HP]; destruct (prop_dec Q) as [HQ | HQ].
  - reflexivity.
  - exfalso. apply HQ, Hiff, HP.
  - exfalso. apply HP, Hiff, HQ.
  - reflexivity.
Qed.
Lemma Z_shiftl_1_pow__cf_accumulation_boundaries :
  forall n, 0 <= n -> Z.shiftl 1 n = 2 ^ n.
Proof.
  intros n Hn. destruct n as [|p|p]; cbn.
  - reflexivity.
  - reflexivity.
  - lia.
Qed.
Lemma game_predecessor_sum_advance__cf_accumulation_boundaries :
  forall n equal mask counts degrees masks equals,
    mask >= 2 ^ n ->
    forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
      game_predecessor_sum n equal mask 0 e a counts degrees masks equals =
      game_predecessor_sum n (equal + 1) 0 0 e a counts degrees masks equals.
Proof.
  intros n equal mask counts degrees masks equals Hmask e a He Ha.
  unfold game_predecessor_sum.
  apply sum_Z_range_ext; intros e' He'.
  apply sum_Z_range_ext; intros a' Ha'.
  apply sum_Z_range_ext; intros j Hj.
  apply if_dec_iff__cf_accumulation_boundaries.
  split.
  - intros [Hsrc [Hm Heq]].
    assert (Hsrc' : e' < equal + 1).
    { destruct Hsrc as [H1 | [H1 | [H1 H2]]]; lia. }
    split; [left; exact Hsrc' | split; assumption].
  - intros [Hsrc [Hm Heq]].
    assert (Hsrc' : e' < equal \/ (e' = equal /\ a' < mask) \/ (e' = equal /\ a' = mask /\ j < 0)).
    { destruct (Z_lt_ge_dec e' equal) as [Hlt | Hge].
      - left. exact Hlt.
      - right. left. split; [lia | lia]. }
    split; [exact Hsrc' | split; assumption].
Qed.
Lemma game_accumulation_congr__cf_accumulation_boundaries :
  forall n equal1 mask1 edge1 equal2 mask2 edge2 counts next degrees masks equals,
    game_accumulation n equal1 mask1 edge1 counts next degrees masks equals ->
    (forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
       game_predecessor_sum n equal1 mask1 edge1 e a counts degrees masks equals =
       game_predecessor_sum n equal2 mask2 edge2 e a counts degrees masks equals) ->
    game_accumulation n equal2 mask2 edge2 counts next degrees masks equals.
Proof.
  intros n equal1 mask1 edge1 equal2 mask2 edge2 counts next degrees masks equals
    GA Heq.
  destruct GA as [Hlen [Hforall Hbody]].
  split; [exact Hlen | split; [exact Hforall |]].
  intros e a H8 H256.
  destruct (Hbody e a H8 H256) as [Hb Hnext].
  split; [exact Hb |].
  intros [Hen Han].
  assert (He0 : 0 <= e < n) by lia.
  assert (Ha0 : 0 <= a < 2 ^ n) by lia.
  rewrite <- (Heq e a He0 Ha0).
  apply Hnext. split; assumption.
Qed.
Lemma if_dec_weaken__cf_accumulation_boundaries : forall (P Q : Prop) (c : Z),
  (P -> Q) -> (Q -> P \/ c = 0) ->
  (if prop_dec P then c else 0) = (if prop_dec Q then c else 0).
Proof.
  intros P Q c HPQ HQ.
  destruct (prop_dec P) as [HP | HP]; destruct (prop_dec Q) as [HQ' | HQ'].
  - reflexivity.
  - exfalso. apply HQ'. apply HPQ. exact HP.
  - destruct (HQ HQ') as [HP' | Hc]; [exfalso; apply HP; exact HP' | symmetry; exact Hc].
  - reflexivity.
Qed.
Lemma game_predecessor_sum_edge_full__cf_accumulation_boundaries :
  forall n equal mask edge counts degrees masks equals,
    edge >= Znth mask (Znth equal degrees nil) 0 ->
    0 <= mask ->
    forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
      game_predecessor_sum n equal mask edge e a counts degrees masks equals =
      game_predecessor_sum n equal (mask + 1) 0 e a counts degrees masks equals.
Proof.
  intros n equal mask edge counts degrees masks equals Hedge Hmask0 e a He Ha.
  unfold game_predecessor_sum.
  apply sum_Z_range_ext; intros e' He'.
  apply sum_Z_range_ext; intros a' Ha'.
  apply sum_Z_range_ext; intros j Hj.
  apply if_dec_iff__cf_accumulation_boundaries.
  split.
  - intros [Hsrc [Hm Heq]].
    assert (Hsrc' : e' < equal \/ e' = equal /\ a' < mask + 1 \/ e' = equal /\ a' = mask + 1 /\ j < 0).
    { destruct Hsrc as [H1 | [H1 | [H1 H2]]].
      - left; lia.
      - right; left; lia.
      - right; left; lia. }
    split; [exact Hsrc' | split; assumption].
  - intros [Hsrc [Hm Heq]].
    assert (Hsrc' : e' < equal \/ e' = equal /\ a' < mask \/ e' = equal /\ a' = mask /\ j < edge).
    { destruct Hsrc as [H1 | [H2 | [H3 H4]]].
      - left; exact H1.
      - destruct (Z_lt_ge_dec a' mask) as [Hlt | Hge].
        + right; left; split; [exact (proj1 H2) | lia].
        + assert (Hae : a' = mask) by lia.
          subst a'.
          right; right. split; [exact (proj1 H2) |].
          rewrite (proj1 H2) in Hj. lia.
      - exfalso. destruct H4 as [H4a H4b]. lia. }
    split; [exact Hsrc' | split; assumption].
Qed.
Lemma game_predecessor_sum_zero_skip__cf_accumulation_boundaries :
  forall n equal mask counts degrees masks equals,
    0 <= mask ->
    Znth mask (Znth equal counts nil) 0 = 0 ->
    forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
      game_predecessor_sum n equal mask 0 e a counts degrees masks equals =
      game_predecessor_sum n equal (mask + 1) 0 e a counts degrees masks equals.
Proof.
  intros n equal mask counts degrees masks equals Hmask0 Hzero e a He Ha.
  unfold game_predecessor_sum.
  apply sum_Z_range_ext; intros e' He'.
  apply sum_Z_range_ext; intros a' Ha'.
  apply sum_Z_range_ext; intros j Hj.
  apply if_dec_weaken__cf_accumulation_boundaries.
  - intros [Hsrc [Hm Heq]].
    assert (Hsrc' : e' < equal \/ e' = equal /\ a' < mask + 1 \/ e' = equal /\ a' = mask + 1 /\ j < 0).
    { destruct Hsrc as [H1 | [H1 | [H1 H2]]].
      - left; lia.
      - right; left; lia.
      - exfalso; lia. }
    split; [exact Hsrc' | split; assumption].
  - intros [Hsrc [Hm Heq]].
    destruct Hsrc as [H1 | [H2 | [H3 H4]]].
    + left. split; [left; exact H1|split; assumption].
    + destruct (Z_lt_ge_dec a' mask) as [Hlt | Hge].
      * left. split; [right; left; split; [exact (proj1 H2)|lia]|split; assumption].
      * right. assert (Hae : a' = mask) by lia. subst a'.
        rewrite (proj1 H2). exact Hzero.
    + exfalso. destruct H4 as [H4a H4b]. lia.
Qed.
Lemma nth_default__cf_accumulation_boundaries :
  forall {A : Type} (l : list A) i d1 d2,
    0 <= i < Zlength l -> Znth i l d1 = Znth i l d2.
Proof.
  intros A l i d1 d2 H.
  unfold Znth. apply nth_indep.
  rewrite Zlength_correct in H. lia.
Qed.
Lemma game_transition_unique__cf_distribution :
  forall n old equal column x y,
    game_transition n old equal column x ->
    game_transition n old equal column y -> x = y.
Proof.
  intros n old equal column x y
    [Hox [Hbx [Hex Hnx]]] [Hoy [Hby [Hey Hny]]].
  destruct (Z.lt_trichotomy x y) as [Hxy | [Heq | Hyx]]; auto.
  - exfalso.
    specialize (Hnx ltac:(lia)).
    specialize (Hey (n - 2 - x) ltac:(lia)).
    replace (n - 2 - x + 1) with (n - 1 - x) in Hey by lia.
    exact (Hnx Hey).
  - exfalso.
    specialize (Hny ltac:(lia)).
    specialize (Hex (n - 2 - y) ltac:(lia)).
    replace (n - 2 - y + 1) with (n - 1 - y) in Hex by lia.
    exact (Hny Hex).
Qed.
Lemma game_successors_membership__cf_distribution :
  forall n equal old limit column,
    In column (game_successors n equal old limit) <->
    0 <= column < limit /\
    game_column_order n old equal column (n - 1).
Proof.
  intros n equal old limit column. unfold game_successors.
  rewrite filter_In, <- In_Zrange.
  destruct (prop_dec (game_column_order n old equal column (n - 1)));
    simpl; intuition congruence.
Qed.
Lemma game_successors_nodup__cf_distribution :
  forall n equal old limit, NoDup (game_successors n equal old limit).
Proof.
  intros. unfold game_successors.
  apply NoDup_filter. apply NoDup_Zrange.
Qed.
Lemma game_path_equality_downward__cf_distribution :
  forall n m board u v target,
    reachable_basic.step (game_grid n m) u v ->
    (forall p q,
      valid_vpath (game_grid n m) u p target ->
      valid_vpath (game_grid n m) u q target ->
      game_digits board p = game_digits board q) ->
    forall p q,
      valid_vpath (game_grid n m) v p target ->
      valid_vpath (game_grid n m) v q target ->
      game_digits board p = game_digits board q.
Proof.
  intros n m board u v target Hstep Hequal p q Hp Hq.
  specialize (Hequal (u :: p) (u :: q)
    (valid_vpath_cons (game_grid n m) u v p target Hstep Hp)
    (valid_vpath_cons (game_grid n m) u v q target Hstep Hq)).
  unfold game_digits in *. simpl in Hequal. injection Hequal. auto.
Qed.
Lemma game_boundary_equal_unique__cf_distribution :
  forall n m mask1 mask2 x y board,
    game_boundary n m mask1 x board ->
    game_boundary n m mask2 y board -> x = y.
Proof.
  intros n m mask1 mask2 x y board
    [_ [_ [Hx [_ Hex]]]] [_ [_ [Hy [_ Hey]]]].
  destruct (Z.lt_trichotomy x y) as [Hxy | [Heq | Hyx]]; auto.
  - specialize (Hex (n - 1 - y) ltac:(lia)).
    specialize (Hey (n - 1 - y) ltac:(lia)).
    assert (Hstate : n - 1 - x <= n - 1 - y).
    { apply Hex. apply Hey. lia. }
    lia.
  - specialize (Hex (n - 1 - x) ltac:(lia)).
    specialize (Hey (n - 1 - x) ltac:(lia)).
    assert (Hstate : n - 1 - y <= n - 1 - x).
    { apply Hey. apply Hex. lia. }
    lia.
Qed.
Lemma game_same_row_path_unique__cf_distribution :
  forall n m u p v,
    valid_vpath (game_grid n m) u p v ->
    forall q, valid_vpath (game_grid n m) u q v ->
      fst u = fst v -> p = q.
Proof.
  intros n m.
  refine (valid_vpath_ind_1n (game_grid n m)
    (fun u p v => forall q, valid_vpath (game_grid n m) u q v ->
      fst u = fst v -> p = q) _ _).
  - intros v q Hq Heq.
    pose proof (game_path_length__cf_distribution n m v q v Hq) as Hlen.
    destruct (valid_vpath_start (game_grid n m) v q v Hq) as [qs ->].
    rewrite Zlength_cons, Zlength_correct in Hlen.
    assert (Hnil : qs = nil).
    { apply length_zero_iff_nil. lia. }
    subst qs. reflexivity.
  - intros u v p w Hstep Hp IH q Hq Hrow.
    pose proof (game_path_monotone__cf_distribution n m v p w Hp) as Hmon.
    destruct Hstep as [edge Hstep].
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    destruct Hstep as [_ [_ [Hedge _]]].
    change ((fst v = fst u /\ snd v = snd u + 1) \/
      (fst v = fst u + 1 /\ snd v = snd u)) in Hedge.
    assert (Hvrow : fst v = fst u) by (destruct Hedge as [[? ?] | [? ?]]; lia).
    assert (Hvcol : snd v = snd u + 1) by (destruct Hedge as [[? ?] | [? ?]]; lia).
    destruct (valid_vpath_inv_1n (game_grid n m) u q w Hq)
      as [[Hqshape Huw] | [v2 [q' [Hqshape [Hstep2 Hq']]]]].
    + subst w. lia.
    + pose proof (game_path_monotone__cf_distribution n m v2 q' w Hq') as Hmon2.
      destruct Hstep2 as [edge2 Hstep2].
      change (gstep_aux (game_grid n m) edge2 u v2) in Hstep2.
      destruct Hstep2 as [_ [_ [Hedge2 _]]].
      change ((fst v2 = fst u /\ snd v2 = snd u + 1) \/
        (fst v2 = fst u + 1 /\ snd v2 = snd u)) in Hedge2.
      assert (Hv2row : fst v2 = fst u) by (destruct Hedge2 as [[? ?] | [? ?]]; lia).
      assert (Hv2col : snd v2 = snd u + 1) by (destruct Hedge2 as [[? ?] | [? ?]]; lia).
      assert (Hv2 : v2 = v).
      { destruct v2 as [r2 c2], v as [r c]. simpl in *. f_equal; lia. }
      subst v2 q. f_equal. apply IH; [exact Hq' | lia].
Qed.
Lemma game_bottom_paths_equal__cf_distribution :
  forall n m board column p q,
    valid_vpath (game_grid n m) (n - 1, column) p (n - 1, m - 1) ->
    valid_vpath (game_grid n m) (n - 1, column) q (n - 1, m - 1) ->
    game_digits board p = game_digits board q.
Proof.
  intros n m board column p q Hp Hq.
  f_equal. exact (game_same_row_path_unique__cf_distribution
    n m (n - 1, column) p (n - 1, m - 1) Hp q Hq eq_refl).
Qed.
Lemma game_monotone_suffix_cutoff__cf_distribution :
  forall (k : nat) (P : Z -> Prop),
    P (Z.of_nat k) ->
    (forall i j, 0 <= i <= j -> j <= Z.of_nat k -> P i -> P j) ->
    exists first, 0 <= first <= Z.of_nat k /\
      forall row, 0 <= row <= Z.of_nat k -> (first <= row <-> P row).
Proof.
  induction k as [|k IH]; intros P Hlast Hmono.
  - exists 0. split; [lia |].
    intros row Hrow. assert (row = 0) by (simpl in Hrow; lia).
    subst row. simpl in Hlast. intuition lia.
  - rewrite Nat2Z.inj_succ in *.
    destruct (prop_dec (P 0)) as [Hfirst | Hnot].
    + exists 0. split; [lia |].
      intros row Hrow. split; [intro Hnonneg | intro Htrue; lia].
      apply (Hmono 0 row); auto; lia.
    + assert (Hshift : P (Z.of_nat k + 1)).
      { replace (Z.of_nat k + 1) with (Z.succ (Z.of_nat k)) by lia. exact Hlast. }
      assert (Hmonoshift : forall i j, 0 <= i <= j ->
        j <= Z.of_nat k -> P (i + 1) -> P (j + 1)).
      { intros i j Hij Hj HP. apply (Hmono (i + 1) (j + 1)); auto; lia. }
      destruct (IH (fun row => P (row + 1)) Hshift Hmonoshift)
        as [first [Hbounds Hcut]].
      exists (first + 1). split; [lia |].
      intros row Hrow.
      destruct (Z.eq_dec row 0) as [-> | Hnonzero].
      * split; [lia | intro HP; contradiction].
      * specialize (Hcut (row - 1) ltac:(lia)).
        replace (row - 1 + 1) with row in Hcut by lia.
        split; intro HP.
        -- apply Hcut. lia.
        -- apply Hcut in HP. lia.
Qed.
Lemma game_row_path_equality_monotone__cf_distribution :
  forall n m board row1 row2,
    0 <= row1 <= row2 -> row2 < n -> 0 < m ->
    (forall p q,
      valid_vpath (game_grid n m) (row1, 0) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row1, 0) q (n - 1, m - 1) ->
      game_digits board p = game_digits board q) ->
    forall p q,
      valid_vpath (game_grid n m) (row2, 0) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row2, 0) q (n - 1, m - 1) ->
      game_digits board p = game_digits board q.
Proof.
  intros n m board row1 row2 Hrows Hlast Hm Hequal.
  set (P := fun row => forall p q,
    valid_vpath (game_grid n m) (row, 0) p (n - 1, m - 1) ->
    valid_vpath (game_grid n m) (row, 0) q (n - 1, m - 1) ->
    game_digits board p = game_digits board q).
  change (P row2). change (P row1) in Hequal.
  assert (Hind : forall (k : nat) row,
    0 <= row -> row + Z.of_nat k < n -> P row -> P (row + Z.of_nat k)).
  { induction k as [|k IH]; intros row Hrow Hbound HP.
    - simpl. replace (row + 0) with row by lia. exact HP.
    - rewrite Nat2Z.inj_succ in Hbound |- *.
      replace (row + Z.succ (Z.of_nat k))
        with ((row + 1) + Z.of_nat k) by lia.
      apply IH; [lia | lia |].
      assert (Hstep : reachable_basic.step (game_grid n m) (row, 0) (row + 1, 0)).
      { exists ((row, 0), (row + 1, 0)).
        change (gstep_aux (game_grid n m) ((row, 0), (row + 1, 0))
          (row, 0) (row + 1, 0)).
        unfold gstep_aux. cbn [game_grid].
        split; [reflexivity |]. split; [reflexivity |]. split.
        - right. split; simpl; lia.
        - repeat split; simpl; lia.
      }
      unfold P in *. eapply game_path_equality_downward__cf_distribution;
        [exact Hstep | exact HP].
  }
  assert (Hnat : Z.of_nat (Z.to_nat (row2 - row1)) = row2 - row1).
  { apply Z2Nat.id. lia. }
  replace row2 with (row1 + Z.of_nat (Z.to_nat (row2 - row1))) by lia.
  apply Hind; [lia | lia | exact Hequal].
Qed.
Lemma game_path_equality_suffix_exists__cf_distribution :
  forall n m board, 0 < n -> 0 < m ->
    exists equal, 0 <= equal < n /\
    forall row, 0 <= row < n ->
      (n - 1 - equal <= row <->
       forall p q,
         valid_vpath (game_grid n m) (row, 0) p (n - 1, m - 1) ->
         valid_vpath (game_grid n m) (row, 0) q (n - 1, m - 1) ->
         game_digits board p = game_digits board q).
Proof.
  intros n m board Hn Hm.
  set (P := fun row => forall p q,
    valid_vpath (game_grid n m) (row, 0) p (n - 1, m - 1) ->
    valid_vpath (game_grid n m) (row, 0) q (n - 1, m - 1) ->
    game_digits board p = game_digits board q).
  assert (Hnat : Z.of_nat (Z.to_nat (n - 1)) = n - 1).
  { apply Z2Nat.id. lia. }
  assert (Hbottom : P (Z.of_nat (Z.to_nat (n - 1)))).
  { rewrite Hnat. unfold P. intros p q Hp Hq.
    exact (game_bottom_paths_equal__cf_distribution n m board 0 p q Hp Hq). }
  assert (Hmono : forall i j, 0 <= i <= j ->
    j <= Z.of_nat (Z.to_nat (n - 1)) -> P i -> P j).
  { intros i j Hij Hj HP. unfold P in *.
    apply (game_row_path_equality_monotone__cf_distribution n m board i j);
      [exact Hij | lia | exact Hm | exact HP]. }
  destruct (game_monotone_suffix_cutoff__cf_distribution
    (Z.to_nat (n - 1)) P Hbottom Hmono) as [first [Hfirst Hcut]].
  exists (n - 1 - first). split; [lia |].
  intros row Hrow.
  replace (n - 1 - (n - 1 - first)) with first by lia.
  apply Hcut. lia.
Qed.
Lemma game_remove_first_column_path__cf_distribution :
  forall n m u p v,
    valid_vpath (game_grid n (m + 1)) u p v ->
    1 <= snd u ->
    valid_vpath (game_grid n m) (fst u, snd u - 1)
      (map (fun cell => (fst cell, snd cell - 1)) p)
      (fst v, snd v - 1).
Proof.
  intros n m.
  refine (valid_vpath_ind_1n (game_grid n (m + 1))
    (fun u p v => 1 <= snd u ->
      valid_vpath (game_grid n m) (fst u, snd u - 1)
        (map (fun cell => (fst cell, snd cell - 1)) p)
        (fst v, snd v - 1)) _ _).
  - intros v Hv. simpl. apply valid_vpath_empty.
  - intros u v p w [edge Hstep] Hp IH Hu.
    change (gstep_aux (game_grid n (m + 1)) edge u v) in Hstep.
    destruct Hstep as [_ [_ [Hedge [Hub Hvb]]]].
    cbn [game_grid] in Hedge, Hub, Hvb.
    assert (Hv : 1 <= snd v).
    { destruct Hedge as [[? ?] | [? ?]]; lia. }
    simpl. apply (valid_vpath_cons (game_grid n m)
      (fst u, snd u - 1) (fst v, snd v - 1)
      (map (fun cell => (fst cell, snd cell - 1)) p)
      (fst w, snd w - 1)).
    + exists ((fst u, snd u - 1), (fst v, snd v - 1)).
      change (gstep_aux (game_grid n m)
        ((fst u, snd u - 1), (fst v, snd v - 1))
        (fst u, snd u - 1) (fst v, snd v - 1)).
      unfold gstep_aux. cbn [game_grid].
      split; [reflexivity |]. split; [reflexivity |]. split.
      * destruct Hedge as [[Hr Hc] | [Hr Hc]];
          [left | right]; split; simpl; lia.
      * repeat split; simpl in *; lia.
    + apply IH. exact Hv.
Qed.
Lemma game_shift_path_right__cf_distribution :
  forall n m u p v,
    valid_vpath (game_grid n m) u p v ->
    valid_vpath (game_grid n (m + 1)) (fst u, snd u + 1)
      (map (fun cell => (fst cell, snd cell + 1)) p)
      (fst v, snd v + 1).
Proof.
  intros n m. apply valid_vpath_ind_1n.
  - intros v. simpl. apply valid_vpath_empty.
  - intros u v p w [edge Hstep] Hp IH.
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    destruct Hstep as [_ [_ [Hedge [Hub Hvb]]]].
    cbn [game_grid] in Hedge, Hub, Hvb.
    simpl. apply (valid_vpath_cons (game_grid n (m + 1))
      (fst u, snd u + 1) (fst v, snd v + 1)
      (map (fun cell => (fst cell, snd cell + 1)) p)
      (fst w, snd w + 1)).
    + exists ((fst u, snd u + 1), (fst v, snd v + 1)).
      change (gstep_aux (game_grid n (m + 1))
        ((fst u, snd u + 1), (fst v, snd v + 1))
        (fst u, snd u + 1) (fst v, snd v + 1)).
      unfold gstep_aux. cbn [game_grid].
      split; [reflexivity |]. split; [reflexivity |]. split.
      * destruct Hedge as [[Hr Hc] | [Hr Hc]];
          [left | right]; split; simpl; lia.
      * repeat split; simpl in *; lia.
    + exact IH.
Qed.
Lemma game_boundary_mask_unique__cf_distribution :
  forall n m a b x y board,
    game_boundary n m a x board ->
    game_boundary n m b y board -> a = b.
Proof.
  intros n m a b x y board
    [_ [Ha [Hx [Hbitsa _]]]] [_ [Hb [Hy [Hbitsb _]]]].
  apply (game_binary_mask_unique__cf_distribution n a b);
    [lia | exact Ha | exact Hb |].
  intros row Hrow.
  rewrite <- (Hbitsa row Hrow), <- (Hbitsb row Hrow). reflexivity.
Qed.
Lemma game_filling_boundary_exists__cf_distribution :
  forall n m board, 0 < n -> 0 < m -> game_filling n m board ->
    exists mask equal, game_boundary n m mask equal board.
Proof.
  intros n m board Hn Hm Hfill.
  destruct (game_filling_mask_exists__cf_distribution n m board ltac:(lia) Hm Hfill)
    as [mask [Hmask Hbits]].
  destruct (game_path_equality_suffix_exists__cf_distribution n m board Hn Hm)
    as [equal [Hequal Hsuffix]].
  exists mask, equal. unfold game_boundary.
  split; [exact Hfill |]. split; [exact Hmask |].
  split; [exact Hequal |]. split; assumption.
Qed.
Lemma game_one_boundary_indicator__cf_distribution :
  forall n m board, 0 < n -> 0 < m -> game_filling n m board ->
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun mask => 0 <= mask < 2 ^ n) (fun mask =>
        if prop_dec (game_boundary n m mask e board) then 1 else 0)) = 1.
Proof.
  intros n m board Hn Hm Hfill.
  destruct (game_filling_boundary_exists__cf_distribution n m board Hn Hm Hfill)
    as [mask0 [equal0 HB]].
  pose proof HB as HBshape. destruct HBshape as [_ [Hmask0 [Hequal0 _]]].
  assert (Hiff : forall e mask, game_boundary n m mask e board <->
    mask = mask0 /\ e = equal0).
  { intros e mask. split.
    - intro H. split.
      + exact (game_boundary_mask_unique__cf_distribution n m mask mask0 e equal0 board H HB).
      + exact (game_boundary_equal_unique__cf_distribution n m mask mask0 e equal0 board H HB).
    - intros [-> ->]. exact HB.
  }
  transitivity (Sum.sum (fun e => 0 <= e < n)
    (fun e => if prop_dec (e = equal0) then 1 else 0)).
  - apply Sum.sum_ext. intros e He.
    destruct (prop_dec (e = equal0)) as [-> | Hneq].
    + transitivity (Sum.sum (fun mask => 0 <= mask < 2 ^ n)
        (fun mask => if prop_dec (mask = mask0) then 1 else 0)).
      * apply Sum.sum_ext. intros mask Hmask.
        destruct (prop_dec (game_boundary n m mask equal0 board)) as [Hyes | Hno];
          destruct (prop_dec (mask = mask0)) as [Hsame | Hdiff]; try reflexivity.
        -- exfalso. apply Hdiff. apply Hiff in Hyes. tauto.
        -- exfalso. apply Hno. apply Hiff. auto.
      * apply game_sum_kronecker__cf_distribution. exact Hmask0.
    + transitivity (Sum.sum (fun mask => 0 <= mask < 2 ^ n) (fun _ => 0)).
      * apply Sum.sum_ext. intros mask Hmask.
        destruct (prop_dec (game_boundary n m mask e board)) as [Hyes | Hno]; [|reflexivity].
        exfalso. apply Hneq. apply Hiff in Hyes. tauto.
      * apply Sum.sum_zero.
  - apply game_sum_kronecker__cf_distribution. exact Hequal0.
Qed.
Lemma game_lex_cons__cf_distribution :
  forall x y a b,
    game_lex_lt (x :: a) (y :: b) <->
    Zlength a = Zlength b /\
    (x < y \/ (x = y /\ game_lex_lt a b)).
Proof.
  intros x y a b. split.
  - intros [Hlength [k [Hk [Hprefix Hlt]]]].
    repeat rewrite Zlength_cons in Hlength. rewrite Zlength_cons in Hk.
    split; [lia |].
    destruct (Z.eq_dec k 0) as [-> | Hnonzero].
    + left. repeat rewrite Znth0_cons in Hlt. exact Hlt.
    + right. repeat rewrite sublist_cons1 in Hprefix by lia.
      injection Hprefix as Hxy Htail. split; [exact Hxy |].
      split; [lia |]. exists (k - 1). split; [lia |]. split; [exact Htail |].
      repeat rewrite Znth_cons in Hlt by lia. exact Hlt.
  - intros [Hlength [Hhead | [Hhead Htail]]].
    + split; [repeat rewrite Zlength_cons; lia |].
      exists 0. split; [rewrite Zlength_cons; pose proof (Zlength_nonneg a); lia |].
      split; [reflexivity |]. repeat rewrite Znth0_cons. exact Hhead.
    + destruct Htail as [HtailLen [k [Hk [Hprefix Hlt]]]].
      subst y. split; [repeat rewrite Zlength_cons; lia |].
      exists (k + 1). split; [rewrite Zlength_cons; lia |]. split.
      * repeat rewrite sublist_cons1 by lia.
        replace (k + 1 - 1) with k by lia. f_equal. exact Hprefix.
      * repeat rewrite Znth_cons by lia.
        replace (k + 1 - 1) with k by lia. exact Hlt.
Qed.
Lemma game_lex_transitive__cf_distribution :
  forall a b c, game_lex_lt a b -> game_lex_lt b c -> game_lex_lt a c.
Proof.
  induction a as [|x a IH]; intros b c Hab Hbc.
  - destruct Hab as [_ [k [Hk _]]]. rewrite Zlength_nil in Hk. lia.
  - destruct b as [|y b].
    { destruct Hab as [Hlength _]. rewrite Zlength_cons, Zlength_nil in Hlength.
      pose proof (Zlength_nonneg a). lia. }
    destruct c as [|z c].
    { destruct Hbc as [Hlength _]. rewrite Zlength_cons, Zlength_nil in Hlength.
      pose proof (Zlength_nonneg b). lia. }
    apply game_lex_cons__cf_distribution in Hab, Hbc.
    destruct Hab as [Hlength1 Hab], Hbc as [Hlength2 Hbc].
    apply game_lex_cons__cf_distribution. split; [lia |].
    destruct Hab as [Hxy | [Hxy Hab]];
      destruct Hbc as [Hyz | [Hyz Hbc]]; try (left; lia).
    right. split; [lia |]. eapply IH; eauto.
Qed.
Lemma game_lex_asymmetric__cf_distribution :
  forall a b, game_lex_lt a b -> ~ game_lex_lt b a.
Proof.
  intros a b Hab Hba.
  apply (game_lex_irreflexive__cf_distribution a).
  eapply game_lex_transitive__cf_distribution; eauto.
Qed.
Lemma game_lex_nonstrict_transitive__cf_distribution :
  forall a b c,
    (a = b \/ game_lex_lt a b) ->
    (b = c \/ game_lex_lt b c) ->
    a = c \/ game_lex_lt a c.
Proof.
  intros a b c Hab Hbc.
  destruct Hab as [Hab | Hab]; destruct Hbc as [Hbc | Hbc]; subst; auto.
  right. eapply game_lex_transitive__cf_distribution; eauto.
Qed.
Lemma game_lex_nonstrict_antisymmetric__cf_distribution :
  forall a b,
    (a = b \/ game_lex_lt a b) ->
    (b = a \/ game_lex_lt b a) -> a = b.
Proof.
  intros a b Hab Hba. destruct Hab as [Heq | Hlt]; [exact Heq |].
  destruct Hba as [Heq | Hrev]; [symmetry; exact Heq |].
  exfalso. exact (game_lex_asymmetric__cf_distribution a b Hlt Hrev).
Qed.
Lemma game_lex_nonstrict_cons_same__cf_distribution :
  forall head a b,
    ((head :: a = head :: b) \/ game_lex_lt (head :: a) (head :: b)) <->
    (a = b \/ game_lex_lt a b).
Proof.
  intros head a b. split.
  - intros [Heq | Hlt].
    + left. injection Heq. auto.
    + apply game_lex_cons__cf_distribution in Hlt.
      destruct Hlt as [_ [Himpossible | [_ Htail]]]; [lia | right; exact Htail].
  - intros [Heq | Hlt].
    + left. f_equal. exact Heq.
    + right. apply game_lex_cons__cf_distribution.
      split; [exact (proj1 Hlt) | right; split; [reflexivity | exact Hlt]].
Qed.
Lemma game_path_order_downward__cf_distribution :
  forall n m board u v target,
    reachable_basic.step (game_grid n m) u v ->
    (forall p q,
      valid_vpath (game_grid n m) u p target ->
      valid_vpath (game_grid n m) u q target ->
      game_lex_lt (game_moves q) (game_moves p) ->
      game_digits board p = game_digits board q \/
      game_lex_lt (game_digits board p) (game_digits board q)) ->
    forall p q,
      valid_vpath (game_grid n m) v p target ->
      valid_vpath (game_grid n m) v q target ->
      game_lex_lt (game_moves q) (game_moves p) ->
      game_digits board p = game_digits board q \/
      game_lex_lt (game_digits board p) (game_digits board q).
Proof.
  intros n m board u v target Hstep Horder p q Hp Hq Hlex.
  destruct (valid_vpath_start (game_grid n m) v p target Hp) as [ps ->].
  destruct (valid_vpath_start (game_grid n m) v q target Hq) as [qs ->].
  assert (Hmoves : game_lex_lt (game_moves (u :: v :: qs))
    (game_moves (u :: v :: ps))).
  { change (game_lex_lt
      ((if Z.eq_dec (fst u) (fst v) then 82 else 68) :: game_moves (v :: qs))
      ((if Z.eq_dec (fst u) (fst v) then 82 else 68) :: game_moves (v :: ps))).
    apply game_lex_cons__cf_distribution. split; [exact (proj1 Hlex) |].
    right. split; [reflexivity | exact Hlex].
  }
  specialize (Horder (u :: v :: ps) (u :: v :: qs)
    (valid_vpath_cons (game_grid n m) u v (v :: ps) target Hstep Hp)
    (valid_vpath_cons (game_grid n m) u v (v :: qs) target Hstep Hq) Hmoves).
  change ((Znth (snd u) (Znth (fst u) board nil) 0 :: game_digits board (v :: ps) =
    Znth (snd u) (Znth (fst u) board nil) 0 :: game_digits board (v :: qs)) \/
    game_lex_lt
      (Znth (snd u) (Znth (fst u) board nil) 0 :: game_digits board (v :: ps))
      (Znth (snd u) (Znth (fst u) board nil) 0 :: game_digits board (v :: qs))) in Horder.
  destruct Horder as [Heq | Hlt].
  - left. exact (f_equal (@tl Z) Heq).
  - apply game_lex_cons__cf_distribution in Hlt.
    destruct Hlt as [_ [Himpossible | [_ Htail]]]; [lia | right; exact Htail].
Qed.
Lemma game_Znth_map_tl__cf_distribution :
  forall row board,
    Znth row (map (@tl Z) board) nil = tl (Znth row board nil).
Proof.
  intros row board. unfold Znth.
  change (nth (Z.to_nat row) (map (@tl Z) board) (tl nil) =
    tl (nth (Z.to_nat row) board nil)).
  apply map_nth.
Qed.
Lemma game_Znth_tl__cf_distribution :
  forall column line, 0 <= column ->
    Znth column (tl line) 0 = Znth (column + 1) line 0.
Proof.
  intros column line Hcolumn. unfold Znth.
  assert (Hindex : Z.to_nat (column + 1) = S (Z.to_nat column)) by lia.
  rewrite Hindex. destruct line; destruct (Z.to_nat column); reflexivity.
Qed.
Lemma game_digits_remove_first_column__cf_distribution :
  forall board p,
    Forall (fun cell : Z * Z => 0 <= snd cell) p ->
    game_digits (map (@tl Z) board) p =
    game_digits board (map (fun cell => (fst cell, snd cell + 1)) p).
Proof.
  intros board p Hcolumns. unfold game_digits. rewrite map_map.
  apply map_ext_in. intros [row column] Hin. simpl.
  rewrite game_Znth_map_tl__cf_distribution.
  apply game_Znth_tl__cf_distribution.
  apply Forall_forall with (x := (row, column)) in Hcolumns; [exact Hcolumns | exact Hin].
Qed.
Lemma game_path_vertices_valid__cf_distribution :
  forall n m u p v,
    valid_vpath (game_grid n m) u p v ->
    (0 <= fst v < n /\ 0 <= snd v < m) ->
    Forall (fun cell => 0 <= fst cell < n /\ 0 <= snd cell < m) p.
Proof.
  intros n m.
  refine (valid_vpath_ind_1n (game_grid n m)
    (fun u p v => (0 <= fst v < n /\ 0 <= snd v < m) ->
      Forall (fun cell => 0 <= fst cell < n /\ 0 <= snd cell < m) p) _ _).
  - intros v Hv. constructor; [exact Hv | constructor].
  - intros u v p w [edge Hstep] Hp IH Hw.
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    destruct Hstep as [_ [_ [_ [Hu _]]]].
    constructor; [exact Hu | apply IH; exact Hw].
Qed.
Lemma game_moves_shift_column__cf_distribution :
  forall shift p,
    game_moves (map (fun cell => (fst cell, snd cell + shift)) p) = game_moves p.
Proof.
  intros shift p. induction p as [|u p IH]; [reflexivity |].
  destruct p as [|v ps]; [reflexivity |].
  change (((if Z.eq_dec (fst u) (fst v) then 82 else 68) ::
      game_moves (map (fun cell => (fst cell, snd cell + shift)) (v :: ps))) =
    ((if Z.eq_dec (fst u) (fst v) then 82 else 68) :: game_moves (v :: ps))).
  f_equal. exact IH.
Qed.
Lemma game_moves_length__cf_distribution :
  forall p, p <> nil -> Zlength (game_moves p) = Zlength p - 1.
Proof.
  induction p as [|u p IH]; intros Hnonempty; [contradiction |].
  destruct p as [|v ps].
  - change (Zlength (@nil Z) = Zlength (u :: nil) - 1).
    rewrite Zlength_cons. repeat rewrite Zlength_nil. lia.
  - change (Zlength ((if Z.eq_dec (fst u) (fst v) then 82 else 68) ::
      game_moves (v :: ps)) = Zlength (u :: v :: ps) - 1).
    specialize (IH ltac:(discriminate)).
    repeat rewrite Zlength_cons in IH. repeat rewrite Zlength_cons. lia.
Qed.
Lemma game_path_moves_equal_length__cf_distribution :
  forall n m u p q v,
    valid_vpath (game_grid n m) u p v ->
    valid_vpath (game_grid n m) u q v ->
    Zlength (game_moves p) = Zlength (game_moves q).
Proof.
  intros n m u p q v Hp Hq.
  rewrite (game_moves_length__cf_distribution p
    (valid_vpath_not_nil (game_grid n m) u p v Hp)).
  rewrite (game_moves_length__cf_distribution q
    (valid_vpath_not_nil (game_grid n m) u q v Hq)).
  rewrite (game_path_length__cf_distribution n m u p v Hp),
    (game_path_length__cf_distribution n m u q v Hq). reflexivity.
Qed.
Lemma game_horizontal_path_exists__cf_distribution :
  forall (k : nat) n m row column,
    0 <= row < n -> 0 <= column -> column + Z.of_nat k < m ->
    exists p, valid_vpath (game_grid n m) (row, column) p (row, column + Z.of_nat k).
Proof.
  induction k as [|k IH]; intros n m row column Hrow Hcolumn Hbound.
  - simpl. replace (column + 0) with column by lia.
    exists ((row, column) :: nil). apply valid_vpath_empty.
  - rewrite Nat2Z.inj_succ in Hbound |- *.
    destruct (IH n m row (column + 1) Hrow ltac:(lia) ltac:(lia)) as [p Hp].
    exists ((row, column) :: p).
    replace (column + Z.succ (Z.of_nat k))
      with ((column + 1) + Z.of_nat k) by lia.
    apply (valid_vpath_cons (game_grid n m) (row, column) (row, column + 1)
      p (row, column + 1 + Z.of_nat k)); [|exact Hp].
    exists ((row, column), (row, column + 1)).
    change (gstep_aux (game_grid n m) ((row, column), (row, column + 1))
      (row, column) (row, column + 1)).
    unfold gstep_aux. cbn [game_grid].
    split; [reflexivity |]. split; [reflexivity |]. split.
    + left. split; simpl; lia.
    + repeat split; simpl; lia.
Qed.
Lemma game_vertical_path_exists__cf_distribution :
  forall (k : nat) n m row column,
    0 <= column < m -> 0 <= row -> row + Z.of_nat k < n ->
    exists p, valid_vpath (game_grid n m) (row, column) p (row + Z.of_nat k, column).
Proof.
  induction k as [|k IH]; intros n m row column Hcolumn Hrow Hbound.
  - simpl. replace (row + 0) with row by lia.
    exists ((row, column) :: nil). apply valid_vpath_empty.
  - rewrite Nat2Z.inj_succ in Hbound |- *.
    destruct (IH n m (row + 1) column Hcolumn ltac:(lia) ltac:(lia)) as [p Hp].
    exists ((row, column) :: p).
    replace (row + Z.succ (Z.of_nat k))
      with ((row + 1) + Z.of_nat k) by lia.
    apply (valid_vpath_cons (game_grid n m) (row, column) (row + 1, column)
      p (row + 1 + Z.of_nat k, column)); [|exact Hp].
    exists ((row, column), (row + 1, column)).
    change (gstep_aux (game_grid n m) ((row, column), (row + 1, column))
      (row, column) (row + 1, column)).
    unfold gstep_aux. cbn [game_grid].
    split; [reflexivity |]. split; [reflexivity |]. split.
    + right. split; simpl; lia.
    + repeat split; simpl; lia.
Qed.
Lemma game_path_exists__cf_distribution :
  forall n m row column,
    0 <= row < n -> 0 <= column < m ->
    exists p, valid_vpath (game_grid n m) (row, column) p (n - 1, m - 1).
Proof.
  intros n m row column Hrow Hcolumn.
  assert (Hdown : Z.of_nat (Z.to_nat (n - 1 - row)) = n - 1 - row)
    by (apply Z2Nat.id; lia).
  assert (Hright : Z.of_nat (Z.to_nat (m - 1 - column)) = m - 1 - column)
    by (apply Z2Nat.id; lia).
  destruct (game_vertical_path_exists__cf_distribution
    (Z.to_nat (n - 1 - row)) n m row column Hcolumn ltac:(lia) ltac:(lia))
    as [down Hdownpath].
  replace (row + Z.of_nat (Z.to_nat (n - 1 - row))) with (n - 1) in Hdownpath by lia.
  destruct (game_horizontal_path_exists__cf_distribution
    (Z.to_nat (m - 1 - column)) n m (n - 1) column ltac:(lia) ltac:(lia) ltac:(lia))
    as [right Hrightpath].
  replace (column + Z.of_nat (Z.to_nat (m - 1 - column))) with (m - 1) in Hrightpath by lia.
  exists (down ++ tl right).
  exact (valid_vpath_app (game_grid n m) (row, column) down (n - 1, column)
    right (n - 1, m - 1) Hdownpath Hrightpath).
Qed.
Lemma game_path_first_step__cf_distribution :
  forall n m row column p target,
    valid_vpath (game_grid n m) (row, column) p target ->
    (row, column) <> target ->
    exists rest, p = (row, column) :: rest /\
      (valid_vpath (game_grid n m) (row, column + 1) rest target \/
       valid_vpath (game_grid n m) (row + 1, column) rest target).
Proof.
  intros n m row column p target Hp Hneq.
  destruct (valid_vpath_inv_1n (game_grid n m) (row, column) p target Hp)
    as [[Hshape Heq] | [v [rest [Hshape [Hstep Hrest]]]]].
  - contradiction.
  - exists rest. split; [exact Hshape |].
    destruct Hstep as [edge Hstep].
    change (gstep_aux (game_grid n m) edge (row, column) v) in Hstep.
    destruct Hstep as [_ [_ [Hedge _]]].
    change ((fst v = row /\ snd v = column + 1) \/
      (fst v = row + 1 /\ snd v = column)) in Hedge.
    destruct v as [r c]. simpl in Hedge.
    destruct Hedge as [[-> ->] | [-> ->]]; auto.
Qed.
Lemma game_filling_remove_first_column__cf_distribution :
  forall n m board, 0 < n -> 0 < m ->
    game_filling n (m + 1) board ->
    game_filling n m (map (@tl Z) board).
Proof.
  intros n m board Hn Hm [[Hlength Hrows] Horder].
  split.
  - split.
    + rewrite Zlength_correct, length_map.
      rewrite Zlength_correct in Hlength. exact Hlength.
    + apply Forall_forall. intros line Hin.
      apply in_map_iff in Hin as [old [Hline Hin]]. subst line.
      apply Forall_forall with (x := old) in Hrows; [|exact Hin].
      destruct Hrows as [Hlen Hbits]. destruct old as [|head tail].
      * rewrite Zlength_nil in Hlen. lia.
      * simpl. rewrite Zlength_cons in Hlen. split; [lia |].
        inversion Hbits. assumption.
  - unfold game_ordered_paths in *.
    replace (m + 1 - 1) with m in Horder by lia.
    assert (Hstep : reachable_basic.step (game_grid n (m + 1)) (0, 0) (0, 1)).
    { exists ((0, 0), (0, 1)).
      change (gstep_aux (game_grid n (m + 1)) ((0, 0), (0, 1)) (0, 0) (0, 1)).
      unfold gstep_aux. cbn [game_grid].
      split; [reflexivity |]. split; [reflexivity |]. split.
      - left. split; reflexivity.
      - repeat split; simpl; lia.
    }
    pose proof (game_path_order_downward__cf_distribution n (m + 1) board
      (0, 0) (0, 1) (n - 1, m) Hstep Horder) as Hright.
    intros p q Hp Hq Hmoves.
    pose proof (game_shift_path_right__cf_distribution n m (0, 0) p (n - 1, m - 1) Hp) as Hps.
    pose proof (game_shift_path_right__cf_distribution n m (0, 0) q (n - 1, m - 1) Hq) as Hqs.
    cbn [fst snd] in Hps, Hqs.
    replace (m - 1 + 1) with m in Hps, Hqs by lia.
    assert (Hcolp : Forall (fun cell : Z * Z => 0 <= snd cell) p).
    { pose proof (game_path_vertices_valid__cf_distribution n m (0, 0) p
        (n - 1, m - 1) Hp ltac:(simpl; lia)) as Hvertices.
      eapply Forall_impl; [|exact Hvertices]. intros cell [_ [Hnonnegative _]]. exact Hnonnegative. }
    assert (Hcolq : Forall (fun cell : Z * Z => 0 <= snd cell) q).
    { pose proof (game_path_vertices_valid__cf_distribution n m (0, 0) q
        (n - 1, m - 1) Hq ltac:(simpl; lia)) as Hvertices.
      eapply Forall_impl; [|exact Hvertices]. intros cell [_ [Hnonnegative _]]. exact Hnonnegative. }
    assert (Hmovesshift : game_lex_lt
      (game_moves (map (fun cell => (fst cell, snd cell + 1)) q))
      (game_moves (map (fun cell => (fst cell, snd cell + 1)) p))).
    { repeat rewrite game_moves_shift_column__cf_distribution. exact Hmoves. }
    specialize (Hright _ _ Hps Hqs Hmovesshift).
    rewrite <- (game_digits_remove_first_column__cf_distribution board p Hcolp),
      <- (game_digits_remove_first_column__cf_distribution board q Hcolq) in Hright.
    exact Hright.
Qed.
Lemma game_row_path_order__cf_distribution :
  forall n m board, 0 < n -> 0 < m -> game_ordered_paths n m board ->
    forall row, 0 <= row < n ->
    forall p q,
      valid_vpath (game_grid n m) (row, 0) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row, 0) q (n - 1, m - 1) ->
      game_lex_lt (game_moves q) (game_moves p) ->
      game_digits board p = game_digits board q \/
      game_lex_lt (game_digits board p) (game_digits board q).
Proof.
  intros n m board Hn Hm Horder row Hrow.
  set (P := fun r => forall p q,
    valid_vpath (game_grid n m) (r, 0) p (n - 1, m - 1) ->
    valid_vpath (game_grid n m) (r, 0) q (n - 1, m - 1) ->
    game_lex_lt (game_moves q) (game_moves p) ->
    game_digits board p = game_digits board q \/
    game_lex_lt (game_digits board p) (game_digits board q)).
  change (P row).
  assert (Hstart : P 0) by exact Horder.
  assert (Hind : forall (k : nat) r,
    0 <= r -> r + Z.of_nat k < n -> P r -> P (r + Z.of_nat k)).
  { induction k as [|k IH]; intros r Hr Hbound HP.
    - simpl. replace (r + 0) with r by lia. exact HP.
    - rewrite Nat2Z.inj_succ in Hbound |- *.
      replace (r + Z.succ (Z.of_nat k)) with ((r + 1) + Z.of_nat k) by lia.
      apply IH; [lia | lia |].
      assert (Hstep : reachable_basic.step (game_grid n m) (r, 0) (r + 1, 0)).
      { exists ((r, 0), (r + 1, 0)).
        change (gstep_aux (game_grid n m) ((r, 0), (r + 1, 0)) (r, 0) (r + 1, 0)).
        unfold gstep_aux. cbn [game_grid].
        split; [reflexivity |]. split; [reflexivity |]. split.
        - right. split; simpl; lia.
        - repeat split; simpl; lia.
      }
      unfold P in *. eapply game_path_order_downward__cf_distribution;
        [exact Hstep | exact HP].
  }
  assert (Hnat : Z.of_nat (Z.to_nat row) = row) by (apply Z2Nat.id; lia).
  replace row with (0 + Z.of_nat (Z.to_nat row)) by lia.
  apply Hind; [lia | lia | exact Hstart].
Qed.
Lemma game_right_step__cf_distribution :
  forall n m row column, 0 <= row < n -> 0 <= column < m - 1 ->
    reachable_basic.step (game_grid n m) (row, column) (row, column + 1).
Proof.
  intros n m row column Hrow Hcolumn.
  exists ((row, column), (row, column + 1)).
  change (gstep_aux (game_grid n m) ((row, column), (row, column + 1))
    (row, column) (row, column + 1)).
  unfold gstep_aux. cbn [game_grid].
  split; [reflexivity |]. split; [reflexivity |]. split.
  - left. split; simpl; lia.
  - repeat split; simpl; lia.
Qed.
Lemma game_down_step__cf_distribution :
  forall n m row column, 0 <= row < n - 1 -> 0 <= column < m ->
    reachable_basic.step (game_grid n m) (row, column) (row + 1, column).
Proof.
  intros n m row column Hrow Hcolumn.
  exists ((row, column), (row + 1, column)).
  change (gstep_aux (game_grid n m) ((row, column), (row + 1, column))
    (row, column) (row + 1, column)).
  unfold gstep_aux. cbn [game_grid].
  split; [reflexivity |]. split; [reflexivity |]. split.
  - right. split; simpl; lia.
  - repeat split; simpl; lia.
Qed.
Lemma game_ordered_diamond__cf_distribution :
  forall n m board row column,
    0 <= row < n - 1 -> 0 <= column < m - 1 ->
    (forall p q,
      valid_vpath (game_grid n m) (row, column) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row, column) q (n - 1, m - 1) ->
      game_lex_lt (game_moves q) (game_moves p) ->
      game_digits board p = game_digits board q \/
      game_lex_lt (game_digits board p) (game_digits board q)) ->
    forall p q,
      valid_vpath (game_grid n m) (row + 1, column + 1) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row + 1, column + 1) q (n - 1, m - 1) ->
      (Znth (column + 1) (Znth row board nil) 0 :: game_digits board p =
       Znth column (Znth (row + 1) board nil) 0 :: game_digits board q) \/
      game_lex_lt
        (Znth (column + 1) (Znth row board nil) 0 :: game_digits board p)
        (Znth column (Znth (row + 1) board nil) 0 :: game_digits board q).
Proof.
  intros n m board row column Hrow Hcolumn Horder p q Hp Hq.
  pose proof (game_right_step__cf_distribution n m row column ltac:(lia) Hcolumn) as HR.
  pose proof (game_down_step__cf_distribution n m row column Hrow ltac:(lia)) as HD.
  pose proof (game_down_step__cf_distribution n m row (column + 1) Hrow ltac:(lia)) as HRD.
  pose proof (game_right_step__cf_distribution n m (row + 1) column ltac:(lia) Hcolumn) as HDR.
  pose proof (valid_vpath_cons (game_grid n m) (row, column + 1)
    (row + 1, column + 1) p (n - 1, m - 1) HRD Hp) as HpR.
  pose proof (valid_vpath_cons (game_grid n m) (row + 1, column)
    (row + 1, column + 1) q (n - 1, m - 1) HDR Hq) as HqD.
  pose proof (valid_vpath_cons (game_grid n m) (row, column)
    (row, column + 1) ((row, column + 1) :: p) (n - 1, m - 1) HR HpR) as HpRoot.
  pose proof (valid_vpath_cons (game_grid n m) (row, column)
    (row + 1, column) ((row + 1, column) :: q) (n - 1, m - 1) HD HqD) as HqRoot.
  pose proof (game_path_moves_equal_length__cf_distribution n m (row, column)
    ((row, column) :: (row, column + 1) :: p)
    ((row, column) :: (row + 1, column) :: q) (n - 1, m - 1) HpRoot HqRoot) as Hlength.
  change (Zlength ((if Z.eq_dec row row then 82 else 68) ::
      game_moves ((row, column + 1) :: p)) =
    Zlength ((if Z.eq_dec row (row + 1) then 82 else 68) ::
      game_moves ((row + 1, column) :: q))) in Hlength.
  assert (Hmoves : game_lex_lt
    (game_moves ((row, column) :: (row + 1, column) :: q))
    (game_moves ((row, column) :: (row, column + 1) :: p))).
  { change (game_lex_lt
      ((if Z.eq_dec row (row + 1) then 82 else 68) :: game_moves ((row + 1, column) :: q))
      ((if Z.eq_dec row row then 82 else 68) :: game_moves ((row, column + 1) :: p))).
    destruct (Z.eq_dec row row) as [Heq | Hneq]; [|contradiction].
    destruct (Z.eq_dec row (row + 1)) as [Hbad | Hneq]; [lia |].
    apply game_lex_cons__cf_distribution. split.
    - repeat rewrite Zlength_cons in Hlength. lia.
    - left. lia.
  }
  specialize (Horder _ _ HpRoot HqRoot Hmoves).
  change ((Znth column (Znth row board nil) 0 ::
      Znth (column + 1) (Znth row board nil) 0 :: game_digits board p =
    Znth column (Znth row board nil) 0 ::
      Znth column (Znth (row + 1) board nil) 0 :: game_digits board q) \/
    game_lex_lt
      (Znth column (Znth row board nil) 0 ::
        Znth (column + 1) (Znth row board nil) 0 :: game_digits board p)
      (Znth column (Znth row board nil) 0 ::
        Znth column (Znth (row + 1) board nil) 0 :: game_digits board q)) in Horder.
  apply game_lex_nonstrict_cons_same__cf_distribution in Horder. exact Horder.
Qed.
Lemma game_ordered_diamond_condition__cf_distribution :
  forall n m board row,
    0 < n -> 1 < m -> game_ordered_paths n m board -> 0 <= row < n - 1 ->
    Znth 1 (Znth row board nil) 0 <= Znth 0 (Znth (row + 1) board nil) 0 /\
    (Znth 1 (Znth row board nil) 0 = Znth 0 (Znth (row + 1) board nil) 0 ->
      forall p q,
        valid_vpath (game_grid n m) (row + 1, 1) p (n - 1, m - 1) ->
        valid_vpath (game_grid n m) (row + 1, 1) q (n - 1, m - 1) ->
        game_digits board p = game_digits board q).
Proof.
  intros n m board row Hn Hm Horder Hrow.
  pose proof (game_row_path_order__cf_distribution n m board Hn ltac:(lia)
    Horder row ltac:(lia)) as Hlocal.
  pose proof (game_ordered_diamond__cf_distribution n m board row 0
    Hrow ltac:(lia) Hlocal) as Hdiamond.
  replace (0 + 1) with 1 in Hdiamond by lia.
  destruct (game_path_exists__cf_distribution n m (row + 1) 1 ltac:(lia) ltac:(lia))
    as [tail Htail].
  split.
  - destruct (Hdiamond tail tail Htail Htail) as [Heq | Hlt].
    + pose proof (f_equal (hd 0) Heq) as Hheads. simpl in Hheads. lia.
    + apply game_lex_cons__cf_distribution in Hlt.
      destruct Hlt as [_ [Hstrict | [Heq _]]]; lia.
  - intros Hheads p q Hp Hq.
    apply game_lex_nonstrict_antisymmetric__cf_distribution.
    + pose proof (Hdiamond p q Hp Hq) as Hcompare.
      rewrite Hheads in Hcompare.
      apply game_lex_nonstrict_cons_same__cf_distribution in Hcompare. exact Hcompare.
    + pose proof (Hdiamond q p Hq Hp) as Hcompare.
      rewrite Hheads in Hcompare.
      apply game_lex_nonstrict_cons_same__cf_distribution in Hcompare. exact Hcompare.
Qed.
Lemma game_boundary_column_order__cf_distribution :
  forall n m board old equal column new_equal,
    0 < n -> 0 < m ->
    game_boundary n (m + 1) column new_equal board ->
    game_boundary n m old equal (map (@tl Z) board) ->
    game_column_order n old equal column (n - 1).
Proof.
  intros n m board old equal column new_equal Hn Hm
    [Hfill [Hcolumn [Hnew [Hnewbits Hnewequal]]]]
    [Holdfill [Hold [Hequal [Holdbits Holdequal]]]].
  intros row Hrow.
  pose proof (game_ordered_diamond_condition__cf_distribution n (m + 1) board row
    Hn ltac:(lia) (proj2 Hfill) Hrow) as [Hle Hsame].
  pose proof (Holdbits row ltac:(lia)) as Hbitold.
  rewrite game_Znth_map_tl__cf_distribution in Hbitold.
  rewrite (game_Znth_tl__cf_distribution 0 (Znth row board nil) ltac:(lia)) in Hbitold.
  simpl in Hbitold.
  pose proof (Hnewbits (row + 1) ltac:(lia)) as Hbitnew.
  rewrite <- Hbitold, <- Hbitnew. split; [exact Hle |].
  intro Hheads. apply (proj2 (Holdequal (row + 1) ltac:(lia))).
  intros p q Hp Hq.
  pose proof (game_shift_path_right__cf_distribution n m (row + 1, 0) p
    (n - 1, m - 1) Hp) as Hps.
  pose proof (game_shift_path_right__cf_distribution n m (row + 1, 0) q
    (n - 1, m - 1) Hq) as Hqs.
  cbn [fst snd] in Hps, Hqs.
  replace (m - 1 + 1) with m in Hps, Hqs by lia.
  replace (m + 1 - 1) with m in Hsame by lia.
  assert (Hcolp : Forall (fun cell : Z * Z => 0 <= snd cell) p).
  { pose proof (game_path_vertices_valid__cf_distribution n m (row + 1, 0) p
      (n - 1, m - 1) Hp ltac:(simpl; lia)) as Hvertices.
    eapply Forall_impl; [|exact Hvertices]. intros cell [_ [Hnonnegative _]]. exact Hnonnegative. }
  assert (Hcolq : Forall (fun cell : Z * Z => 0 <= snd cell) q).
  { pose proof (game_path_vertices_valid__cf_distribution n m (row + 1, 0) q
      (n - 1, m - 1) Hq ltac:(simpl; lia)) as Hvertices.
    eapply Forall_impl; [|exact Hvertices]. intros cell [_ [Hnonnegative _]]. exact Hnonnegative. }
  repeat rewrite game_digits_remove_first_column__cf_distribution by assumption.
  exact (Hsame Hheads _ _ Hps Hqs).
Qed.
Lemma game_uniform_diamond__cf_distribution :
  forall n m board row column,
    0 <= row < n - 1 -> 0 <= column < m - 1 ->
    ((forall p q,
      valid_vpath (game_grid n m) (row, column) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row, column) q (n - 1, m - 1) ->
      game_digits board p = game_digits board q) <->
    (forall p q,
      valid_vpath (game_grid n m) (row, column + 1) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row, column + 1) q (n - 1, m - 1) ->
      game_digits board p = game_digits board q) /\
    (forall p q,
      valid_vpath (game_grid n m) (row + 1, column) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row + 1, column) q (n - 1, m - 1) ->
      game_digits board p = game_digits board q) /\
    Znth (column + 1) (Znth row board nil) 0 =
      Znth column (Znth (row + 1) board nil) 0).
Proof.
  intros n m board row column Hrow Hcolumn.
  pose proof (game_right_step__cf_distribution n m row column ltac:(lia) Hcolumn) as HR.
  pose proof (game_down_step__cf_distribution n m row column Hrow ltac:(lia)) as HD.
  pose proof (game_down_step__cf_distribution n m row (column + 1) Hrow ltac:(lia)) as HRD.
  pose proof (game_right_step__cf_distribution n m (row + 1) column ltac:(lia) Hcolumn) as HDR.
  destruct (game_path_exists__cf_distribution n m (row + 1) (column + 1)
    ltac:(lia) ltac:(lia)) as [tail Htail].
  pose proof (valid_vpath_cons (game_grid n m) (row, column + 1)
    (row + 1, column + 1) tail (n - 1, m - 1) HRD Htail) as HrefR.
  pose proof (valid_vpath_cons (game_grid n m) (row + 1, column)
    (row + 1, column + 1) tail (n - 1, m - 1) HDR Htail) as HrefD.
  split.
  - intro Huni. split.
    + eapply game_path_equality_downward__cf_distribution; [exact HR | exact Huni].
    + split.
      * eapply game_path_equality_downward__cf_distribution; [exact HD | exact Huni].
      * specialize (Huni _ _
          (valid_vpath_cons (game_grid n m) (row, column) (row, column + 1)
            _ (n - 1, m - 1) HR HrefR)
          (valid_vpath_cons (game_grid n m) (row, column) (row + 1, column)
            _ (n - 1, m - 1) HD HrefD)).
        change (Znth column (Znth row board nil) 0 ::
          Znth (column + 1) (Znth row board nil) 0 :: game_digits board tail =
          Znth column (Znth row board nil) 0 ::
          Znth column (Znth (row + 1) board nil) 0 :: game_digits board tail) in Huni.
        congruence.
  - intros [Hright [Hdown Hheads]] p q Hp Hq.
    destruct (game_path_first_step__cf_distribution n m row column p (n - 1, m - 1)
      Hp ltac:(intro Hbad; inversion Hbad; lia)) as [ps [-> Hps]].
    destruct (game_path_first_step__cf_distribution n m row column q (n - 1, m - 1)
      Hq ltac:(intro Hbad; inversion Hbad; lia)) as [qs [-> Hqs]].
    change (Znth column (Znth row board nil) 0 :: game_digits board ps =
      Znth column (Znth row board nil) 0 :: game_digits board qs).
    f_equal.
    destruct Hps as [Hps | Hps]; destruct Hqs as [Hqs | Hqs].
    + exact (Hright _ _ Hps Hqs).
    + rewrite (Hright _ _ Hps HrefR), (Hdown _ _ Hqs HrefD).
      change (Znth (column + 1) (Znth row board nil) 0 :: game_digits board tail =
        Znth column (Znth (row + 1) board nil) 0 :: game_digits board tail).
      rewrite Hheads. reflexivity.
    + rewrite (Hdown _ _ Hps HrefD), (Hright _ _ Hqs HrefR).
      change (Znth column (Znth (row + 1) board nil) 0 :: game_digits board tail =
        Znth (column + 1) (Znth row board nil) 0 :: game_digits board tail).
      rewrite Hheads. reflexivity.
    + exact (Hdown _ _ Hps Hqs).
Qed.
Lemma game_digits_shift_left__cf_distribution :
  forall board p,
    Forall (fun cell : Z * Z => 1 <= snd cell) p ->
    game_digits board p = game_digits (map (@tl Z) board)
      (map (fun cell => (fst cell, snd cell - 1)) p).
Proof.
  intros board p Hcols. unfold game_digits. rewrite map_map.
  apply map_ext_in. intros [row column] Hin. simpl.
  rewrite game_Znth_map_tl__cf_distribution.
  assert (Hcolumn : 1 <= column).
  { apply Forall_forall with (x := (row, column)) in Hcols; [exact Hcols | exact Hin]. }
  rewrite game_Znth_tl__cf_distribution by lia.
  replace (column - 1 + 1) with column by lia. reflexivity.
Qed.
Lemma game_path_vertices_lower__cf_distribution :
  forall n m u p v,
    valid_vpath (game_grid n m) u p v ->
    forall cell, In cell p -> fst u <= fst cell /\ snd u <= snd cell.
Proof.
  intros n m. refine (valid_vpath_ind_1n (game_grid n m)
    (fun u p v => forall cell, In cell p -> fst u <= fst cell /\ snd u <= snd cell) _ _).
  - intros v cell [<- | Hbad]; [lia | contradiction].
  - intros u v p w [edge Hstep] Hp IH cell [<- | Hin]; [lia |].
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    destruct Hstep as [_ [_ [Hedge _]]].
    change ((fst v = fst u /\ snd v = snd u + 1) \/
      (fst v = fst u + 1 /\ snd v = snd u)) in Hedge.
    specialize (IH cell Hin). destruct Hedge as [[? ?] | [? ?]]; lia.
Qed.
Lemma game_uniform_shift_iff__cf_distribution :
  forall n m board row, 0 < n -> 0 < m -> 0 <= row < n ->
    ((forall p q,
      valid_vpath (game_grid n m) (row, 0) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row, 0) q (n - 1, m - 1) ->
      game_digits (map (@tl Z) board) p = game_digits (map (@tl Z) board) q) <->
    (forall p q,
      valid_vpath (game_grid n (m + 1)) (row, 1) p (n - 1, m) ->
      valid_vpath (game_grid n (m + 1)) (row, 1) q (n - 1, m) ->
      game_digits board p = game_digits board q)).
Proof.
  intros n m board row Hn Hm Hrow. split.
  - intros Huni p q Hp Hq.
    pose proof (game_remove_first_column_path__cf_distribution n m (row, 1) p
      (n - 1, m) Hp ltac:(simpl; lia)) as Hps.
    pose proof (game_remove_first_column_path__cf_distribution n m (row, 1) q
      (n - 1, m) Hq ltac:(simpl; lia)) as Hqs.
    cbn [fst snd] in Hps, Hqs.
    assert (Hcols : forall path,
      valid_vpath (game_grid n (m + 1)) (row, 1) path (n - 1, m) ->
      Forall (fun cell : Z * Z => 1 <= snd cell) path).
    { intros path Hpath. apply Forall_forall. intros cell Hin.
      pose proof (game_path_vertices_lower__cf_distribution n (m + 1) (row, 1) path
        (n - 1, m) Hpath cell Hin) as Hmono. simpl in Hmono. lia. }
    rewrite (game_digits_shift_left__cf_distribution board p (Hcols p Hp)),
      (game_digits_shift_left__cf_distribution board q (Hcols q Hq)).
    apply Huni; assumption.
  - intros Huni p q Hp Hq.
    pose proof (game_shift_path_right__cf_distribution n m (row, 0) p
      (n - 1, m - 1) Hp) as Hps.
    pose proof (game_shift_path_right__cf_distribution n m (row, 0) q
      (n - 1, m - 1) Hq) as Hqs.
    cbn [fst snd] in Hps, Hqs.
    replace (m - 1 + 1) with m in Hps, Hqs by lia.
    assert (Hcols : forall path,
      valid_vpath (game_grid n m) (row, 0) path (n - 1, m - 1) ->
      Forall (fun cell : Z * Z => 0 <= snd cell) path).
    { intros path Hpath.
      pose proof (game_path_vertices_valid__cf_distribution n m (row, 0) path
        (n - 1, m - 1) Hpath ltac:(simpl; lia)) as Hvertices.
      eapply Forall_impl; [|exact Hvertices]. intros cell [_ [Hnonnegative _]]. exact Hnonnegative. }
    rewrite (game_digits_remove_first_column__cf_distribution board p (Hcols p Hp)),
      (game_digits_remove_first_column__cf_distribution board q (Hcols q Hq)).
    apply Huni; assumption.
Qed.
Lemma game_boundary_transition__cf_distribution :
  forall n m board old equal column new_equal,
    0 < n -> 0 < m ->
    game_boundary n (m + 1) column new_equal board ->
    game_boundary n m old equal (map (@tl Z) board) ->
    game_transition n old equal column new_equal.
Proof.
  intros n m board old equal column new_equal Hn Hm Hnew Hold.
  pose proof (game_boundary_column_order__cf_distribution n m board old equal column new_equal
    Hn Hm Hnew Hold) as Horder.
  destruct Hnew as [Hfill [Hcolumn [Hne [Hnb Hnu]]]].
  destruct Hold as [Hofill [Homask [Hoe [Hob Hou]]]].
  replace (m + 1 - 1) with m in Hnu by lia.
  assert (Hright : forall row, 0 <= row < n ->
    ((n - 1 - equal <= row) <->
      forall p q,
      valid_vpath (game_grid n (m + 1)) (row, 1) p (n - 1, m) ->
      valid_vpath (game_grid n (m + 1)) (row, 1) q (n - 1, m) ->
      game_digits board p = game_digits board q)).
  { intros row Hrow. rewrite (Hou row Hrow).
    apply game_uniform_shift_iff__cf_distribution; assumption. }
  assert (Hnewbound : new_equal <= equal).
  { specialize (Hnu (n - 1 - new_equal) ltac:(lia)).
    assert (Huni : forall p q,
      valid_vpath (game_grid n (m + 1)) (n - 1 - new_equal, 0) p (n - 1, m) ->
      valid_vpath (game_grid n (m + 1)) (n - 1 - new_equal, 0) q (n - 1, m) ->
      game_digits board p = game_digits board q).
    { apply (proj1 Hnu). lia. }
    assert (Holduni : forall p q,
      valid_vpath (game_grid n (m + 1)) (n - 1 - new_equal, 1) p (n - 1, m) ->
      valid_vpath (game_grid n (m + 1)) (n - 1 - new_equal, 1) q (n - 1, m) ->
      game_digits board p = game_digits board q).
    { eapply (game_path_equality_downward__cf_distribution n (m + 1) board
        (n - 1 - new_equal, 0) (n - 1 - new_equal, 1) (n - 1, m)).
      - apply game_right_step__cf_distribution; lia.
      - exact Huni. }
    apply (proj2 (Hright (n - 1 - new_equal) ltac:(lia))) in Holduni. lia. }
  assert (Hbits : forall row, 0 <= row < n - 1 ->
    ((old / 2 ^ row) mod 2 = (column / 2 ^ (row + 1)) mod 2 <->
      Znth 1 (Znth row board nil) 0 = Znth 0 (Znth (row + 1) board nil) 0)).
  { intros row Hrow. pose proof (Hob row ltac:(lia)) as Hb.
    rewrite game_Znth_map_tl__cf_distribution in Hb.
    rewrite game_Znth_tl__cf_distribution in Hb by lia.
    replace (0 + 1) with 1 in Hb by lia.
    rewrite <- Hb, <- (Hnb (row + 1) ltac:(lia)). tauto. }
  split; [exact Horder |]. split; [lia |]. split.
  - intros row Hrow. apply (proj2 (Hbits row ltac:(lia))).
    pose proof (proj1 (Hnu row ltac:(lia)) ltac:(lia)) as Huni.
    replace (m + 1 - 1) with m in Huni by lia.
    pose proof (game_uniform_diamond__cf_distribution n (m + 1) board row 0
      ltac:(lia) ltac:(lia)) as Hdiamond.
    replace (m + 1 - 1) with m in Hdiamond by lia.
    pose proof (proj1 Hdiamond Huni) as [_ [_ Hheads]].
    exact Hheads.
  - intros Hlt Hbad.
    set (row := n - 2 - new_equal).
    assert (Hrow : 0 <= row < n - 1) by (unfold row; lia).
    assert (Hhead : Znth 1 (Znth row board nil) 0 = Znth 0 (Znth (row + 1) board nil) 0).
    { apply (proj1 (Hbits row Hrow)). unfold row.
      replace (n - 2 - new_equal + 1) with (n - 1 - new_equal) by lia. exact Hbad. }
    assert (Huni : forall p q,
      valid_vpath (game_grid n (m + 1)) (row, 0) p (n - 1, m) ->
      valid_vpath (game_grid n (m + 1)) (row, 0) q (n - 1, m) ->
      game_digits board p = game_digits board q).
    { pose proof (game_uniform_diamond__cf_distribution n (m + 1) board row 0
        Hrow ltac:(lia)) as Hdiamond.
      replace (m + 1 - 1) with m in Hdiamond by lia.
      apply (proj2 Hdiamond).
      split.
      - apply (proj1 (Hright row ltac:(lia))). unfold row. lia.
      - split.
        + apply (proj1 (Hnu (row + 1) ltac:(lia))). unfold row. lia.
        + exact Hhead. }
    apply (proj2 (Hnu row ltac:(lia))) in Huni. unfold row in Huni. lia.
Qed.
Lemma game_moves_cons_valid__cf_distribution :
  forall n m u v p target,
    valid_vpath (game_grid n m) v p target ->
    game_moves (u :: p) =
      (if Z.eq_dec (fst u) (fst v) then 82 else 68) :: game_moves p.
Proof.
  intros n m u v p target Hp.
  destruct (valid_vpath_start (game_grid n m) v p target Hp) as [rest ->]. reflexivity.
Qed.
Lemma game_ordered_down_extreme__cf_distribution :
  forall n m board row column tail,
    0 <= row < n - 1 -> 0 <= column < m ->
    (forall p q,
      valid_vpath (game_grid n m) (row, column) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row, column) q (n - 1, m - 1) ->
      game_lex_lt (game_moves q) (game_moves p) ->
      game_digits board p = game_digits board q \/ game_lex_lt (game_digits board p) (game_digits board q)) ->
    (forall p q,
      valid_vpath (game_grid n m) (row + 1, column) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row + 1, column) q (n - 1, m - 1) ->
      game_digits board p = game_digits board q) ->
    valid_vpath (game_grid n m) (row + 1, column) tail (n - 1, m - 1) ->
    forall p, valid_vpath (game_grid n m) (row, column) p (n - 1, m - 1) ->
    game_digits board p = game_digits board ((row, column) :: tail) \/
      game_lex_lt (game_digits board p) (game_digits board ((row, column) :: tail)).
Proof.
  intros n m board row column tail Hrow Hcolumn Horder Huni Htail p Hp.
  pose proof (valid_vpath_cons (game_grid n m) (row, column) (row + 1, column)
    tail (n - 1, m - 1) (game_down_step__cf_distribution n m row column Hrow Hcolumn) Htail) as Href.
  destruct (game_path_first_step__cf_distribution n m row column p (n - 1, m - 1)
    Hp ltac:(intro Hbad; inversion Hbad; lia)) as [ps [Heq Hps]]. subst p.
  destruct Hps as [Hright | Hdown].
  - apply Horder; [exact Hp | exact Href |].
    pose proof (game_path_moves_equal_length__cf_distribution n m (row, column)
      ((row, column) :: tail) ((row, column) :: ps) (n - 1, m - 1) Href Hp) as Hlength.
    rewrite (game_moves_cons_valid__cf_distribution n m (row, column) (row + 1, column)
      tail (n - 1, m - 1) Htail),
      (game_moves_cons_valid__cf_distribution n m (row, column) (row, column + 1)
      ps (n - 1, m - 1) Hright) in Hlength |- *.
    cbn [fst snd] in Hlength |- *.
    destruct (Z.eq_dec row (row + 1)); [lia |]. destruct (Z.eq_dec row row); [|contradiction].
    apply game_lex_cons__cf_distribution. split.
    + repeat rewrite Zlength_cons in Hlength. lia.
    + left. lia.
  - left. change (Znth column (Znth row board nil) 0 :: game_digits board ps =
      Znth column (Znth row board nil) 0 :: game_digits board tail).
    f_equal. apply Huni; assumption.
Qed.
Lemma game_ordered_right_extreme__cf_distribution :
  forall n m board row column tail,
    0 <= row < n -> 0 <= column < m - 1 ->
    (forall p q,
      valid_vpath (game_grid n m) (row, column) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row, column) q (n - 1, m - 1) ->
      game_lex_lt (game_moves q) (game_moves p) ->
      game_digits board p = game_digits board q \/ game_lex_lt (game_digits board p) (game_digits board q)) ->
    (forall p q,
      valid_vpath (game_grid n m) (row, column + 1) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row, column + 1) q (n - 1, m - 1) ->
      game_digits board p = game_digits board q) ->
    valid_vpath (game_grid n m) (row, column + 1) tail (n - 1, m - 1) ->
    forall p, valid_vpath (game_grid n m) (row, column) p (n - 1, m - 1) ->
    game_digits board ((row, column) :: tail) = game_digits board p \/
      game_lex_lt (game_digits board ((row, column) :: tail)) (game_digits board p).
Proof.
  intros n m board row column tail Hrow Hcolumn Horder Huni Htail p Hp.
  pose proof (valid_vpath_cons (game_grid n m) (row, column) (row, column + 1)
    tail (n - 1, m - 1) (game_right_step__cf_distribution n m row column Hrow Hcolumn) Htail) as Href.
  destruct (game_path_first_step__cf_distribution n m row column p (n - 1, m - 1)
    Hp ltac:(intro Hbad; inversion Hbad; lia)) as [ps [Heq Hps]]. subst p.
  destruct Hps as [Hright | Hdown].
  - left. change (Znth column (Znth row board nil) 0 :: game_digits board tail =
      Znth column (Znth row board nil) 0 :: game_digits board ps).
    f_equal. apply Huni; assumption.
  - apply Horder; [exact Href | exact Hp |].
    pose proof (game_path_moves_equal_length__cf_distribution n m (row, column)
      ((row, column) :: ps) ((row, column) :: tail) (n - 1, m - 1) Hp Href) as Hlength.
    rewrite (game_moves_cons_valid__cf_distribution n m (row, column) (row + 1, column)
      ps (n - 1, m - 1) Hdown),
      (game_moves_cons_valid__cf_distribution n m (row, column) (row, column + 1)
      tail (n - 1, m - 1) Htail) in Hlength |- *.
    cbn [fst snd] in Hlength |- *.
    destruct (Z.eq_dec row (row + 1)); [lia |]. destruct (Z.eq_dec row row); [|contradiction].
    apply game_lex_cons__cf_distribution. split.
    + repeat rewrite Zlength_cons in Hlength. lia.
    + left. lia.
Qed.
Lemma game_order_shift_right__cf_distribution :
  forall n m board, 0 < n -> 0 < m ->
    game_ordered_paths n m (map (@tl Z) board) ->
    forall row, 0 <= row < n -> forall p q,
      valid_vpath (game_grid n (m + 1)) (row, 1) p (n - 1, m) ->
      valid_vpath (game_grid n (m + 1)) (row, 1) q (n - 1, m) ->
      game_lex_lt (game_moves q) (game_moves p) ->
      game_digits board p = game_digits board q \/
      game_lex_lt (game_digits board p) (game_digits board q).
Proof.
  intros n m board Hn Hm Horder row Hrow p q Hp Hq Hmoves.
  pose proof (game_row_path_order__cf_distribution n m (map (@tl Z) board)
    Hn Hm Horder row Hrow) as Hlocal.
  pose proof (game_remove_first_column_path__cf_distribution n m (row, 1) p
    (n - 1, m) Hp ltac:(simpl; lia)) as Hps.
  pose proof (game_remove_first_column_path__cf_distribution n m (row, 1) q
    (n - 1, m) Hq ltac:(simpl; lia)) as Hqs.
  cbn [fst snd] in Hps, Hqs.
  assert (Hcols : forall path,
    valid_vpath (game_grid n (m + 1)) (row, 1) path (n - 1, m) ->
    Forall (fun cell : Z * Z => 1 <= snd cell) path).
  { intros path Hpath. apply Forall_forall. intros cell Hin.
    pose proof (game_path_vertices_lower__cf_distribution n (m + 1) (row, 1) path
      (n - 1, m) Hpath cell Hin) as Hmono. simpl in Hmono. lia. }
  assert (Hshift : game_lex_lt
    (game_moves (map (fun cell => (fst cell, snd cell - 1)) q))
    (game_moves (map (fun cell => (fst cell, snd cell - 1)) p))).
  { change (game_lex_lt
      (game_moves (map (fun cell => (fst cell, snd cell + -1)) q))
      (game_moves (map (fun cell => (fst cell, snd cell + -1)) p))).
    repeat rewrite game_moves_shift_column__cf_distribution. exact Hmoves. }
  pose proof (Hlocal _ _ Hps Hqs Hshift) as Hresult.
  rewrite <- (game_digits_shift_left__cf_distribution board p (Hcols p Hp)),
    <- (game_digits_shift_left__cf_distribution board q (Hcols q Hq)) in Hresult.
  exact Hresult.
Qed.
Lemma game_ordered_join__cf_distribution :
  forall n m board row column,
    0 <= row < n - 1 -> 0 <= column < m - 1 ->
    (forall p q,
      valid_vpath (game_grid n m) (row, column + 1) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row, column + 1) q (n - 1, m - 1) ->
      game_lex_lt (game_moves q) (game_moves p) ->
      game_digits board p = game_digits board q \/ game_lex_lt (game_digits board p) (game_digits board q)) ->
    (forall p q,
      valid_vpath (game_grid n m) (row + 1, column) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row + 1, column) q (n - 1, m - 1) ->
      game_lex_lt (game_moves q) (game_moves p) ->
      game_digits board p = game_digits board q \/ game_lex_lt (game_digits board p) (game_digits board q)) ->
    (forall p q,
      valid_vpath (game_grid n m) (row, column + 1) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row + 1, column) q (n - 1, m - 1) ->
      game_digits board p = game_digits board q \/ game_lex_lt (game_digits board p) (game_digits board q)) ->
    forall p q,
      valid_vpath (game_grid n m) (row, column) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row, column) q (n - 1, m - 1) ->
      game_lex_lt (game_moves q) (game_moves p) ->
      game_digits board p = game_digits board q \/ game_lex_lt (game_digits board p) (game_digits board q).
Proof.
  intros n m board row column Hrow Hcolumn Hright Hdown Hcross p q Hp Hq Hmoves.
  destruct (game_path_first_step__cf_distribution n m row column p (n - 1, m - 1)
    Hp ltac:(intro Hbad; inversion Hbad; lia)) as [ps [Heq Hps]]. subst p.
  destruct (game_path_first_step__cf_distribution n m row column q (n - 1, m - 1)
    Hq ltac:(intro Hbad; inversion Hbad; lia)) as [qs [Heq Hqs]]. subst q.
  change (Znth column (Znth row board nil) 0 :: game_digits board ps =
      Znth column (Znth row board nil) 0 :: game_digits board qs \/
    game_lex_lt (Znth column (Znth row board nil) 0 :: game_digits board ps)
      (Znth column (Znth row board nil) 0 :: game_digits board qs)).
  apply game_lex_nonstrict_cons_same__cf_distribution.
  destruct Hps as [Hps | Hps]; destruct Hqs as [Hqs | Hqs].
  - apply Hright; [exact Hps | exact Hqs |].
    rewrite (game_moves_cons_valid__cf_distribution n m (row, column) (row, column + 1)
      qs (n - 1, m - 1) Hqs),
      (game_moves_cons_valid__cf_distribution n m (row, column) (row, column + 1)
      ps (n - 1, m - 1) Hps) in Hmoves.
    cbn [fst snd] in Hmoves. destruct (Z.eq_dec row row); [|contradiction].
    apply game_lex_cons__cf_distribution in Hmoves. destruct Hmoves as [_ [Hbad | [_ Htail]]]; [lia | exact Htail].
  - apply Hcross; assumption.
  - exfalso.
    rewrite (game_moves_cons_valid__cf_distribution n m (row, column) (row, column + 1)
      qs (n - 1, m - 1) Hqs),
      (game_moves_cons_valid__cf_distribution n m (row, column) (row + 1, column)
      ps (n - 1, m - 1) Hps) in Hmoves.
    cbn [fst snd] in Hmoves. destruct (Z.eq_dec row row); [|contradiction].
    destruct (Z.eq_dec row (row + 1)); [lia |].
    apply game_lex_cons__cf_distribution in Hmoves. destruct Hmoves as [_ [Hbad | [Hbad _]]]; lia.
  - apply Hdown; [exact Hps | exact Hqs |].
    rewrite (game_moves_cons_valid__cf_distribution n m (row, column) (row + 1, column)
      qs (n - 1, m - 1) Hqs),
      (game_moves_cons_valid__cf_distribution n m (row, column) (row + 1, column)
      ps (n - 1, m - 1) Hps) in Hmoves.
    cbn [fst snd] in Hmoves. destruct (Z.eq_dec row (row + 1)); [lia |].
    apply game_lex_cons__cf_distribution in Hmoves. destruct Hmoves as [_ [Hbad | [_ Htail]]]; [lia | exact Htail].
Qed.
Lemma game_digits_length__cf_distribution :
  forall board p, Zlength (game_digits board p) = Zlength p.
Proof.
  intros board p. unfold game_digits. repeat rewrite Zlength_correct. rewrite length_map. reflexivity.
Qed.
Lemma game_digits_head_strict__cf_distribution :
  forall n m board u v p q target,
    valid_vpath (game_grid n m) u p target ->
    valid_vpath (game_grid n m) v q target ->
    fst u + snd u = fst v + snd v ->
    Znth (snd u) (Znth (fst u) board nil) 0 <
      Znth (snd v) (Znth (fst v) board nil) 0 ->
    game_lex_lt (game_digits board p) (game_digits board q).
Proof.
  intros n m board u v p q target Hp Hq Hcoord Hhead.
  assert (Hlength : Zlength p = Zlength q).
  { rewrite (game_path_length__cf_distribution n m u p target Hp),
      (game_path_length__cf_distribution n m v q target Hq). lia. }
  destruct (valid_vpath_start (game_grid n m) u p target Hp) as [ps ->].
  destruct (valid_vpath_start (game_grid n m) v q target Hq) as [qs ->].
  change (game_lex_lt
    (Znth (snd u) (Znth (fst u) board nil) 0 :: game_digits board ps)
    (Znth (snd v) (Znth (fst v) board nil) 0 :: game_digits board qs)).
  apply game_lex_cons__cf_distribution. split.
  - repeat rewrite game_digits_length__cf_distribution.
    repeat rewrite Zlength_cons in Hlength. lia.
  - left. exact Hhead.
Qed.
Lemma game_column_order_ordered__cf_distribution :
  forall n m board old equal column,
    0 < n -> 0 < m ->
    game_boundary n m old equal (map (@tl Z) board) ->
    (forall row, 0 <= row < n ->
      Znth 0 (Znth row board nil) 0 = (column / 2 ^ row) mod 2) ->
    game_column_order n old equal column (n - 1) ->
    game_ordered_paths n (m + 1) board.
Proof.
  intros n m board old equal column Hn Hm
    [Hfill [Hold [Hequal [Hob Hou]]]] Hnb Hcolumn.
  pose proof (game_order_shift_right__cf_distribution n m board Hn Hm (proj2 Hfill)) as Hright.
  assert (Huni : forall row, 0 <= row < n -> n - 1 - equal <= row ->
    forall p q,
      valid_vpath (game_grid n (m + 1)) (row, 1) p (n - 1, m) ->
      valid_vpath (game_grid n (m + 1)) (row, 1) q (n - 1, m) ->
      game_digits board p = game_digits board q).
  { intros row Hrow Hcut.
    apply (proj1 (game_uniform_shift_iff__cf_distribution n m board row Hn Hm Hrow)).
    apply (proj1 (Hou row Hrow)). exact Hcut. }
  set (P := fun row => forall p q,
    valid_vpath (game_grid n (m + 1)) (row, 0) p (n - 1, m) ->
    valid_vpath (game_grid n (m + 1)) (row, 0) q (n - 1, m) ->
    game_lex_lt (game_moves q) (game_moves p) ->
    game_digits board p = game_digits board q \/ game_lex_lt (game_digits board p) (game_digits board q)).
  assert (Hind : forall (k : nat) row, 0 <= row -> row + Z.of_nat k = n - 1 -> P row).
  { induction k as [|k IH]; intros row Hr Hsum.
    - simpl in Hsum. assert (row = n - 1) by lia. subst row.
      unfold P. intros p q Hp Hq Hmoves. left.
      pose proof (game_bottom_paths_equal__cf_distribution n (m + 1) board 0) as Hbottom.
      replace (m + 1 - 1) with m in Hbottom by lia. eapply Hbottom; eauto.
    - rewrite Nat2Z.inj_succ in Hsum.
      assert (Hrow : 0 <= row < n - 1) by (pose proof (Nat2Z.is_nonneg k); lia).
      pose proof (IH (row + 1) ltac:(lia) ltac:(lia)) as Hdown.
      unfold P in Hdown |- *.
      pose proof (game_ordered_join__cf_distribution n (m + 1) board row 0
        Hrow ltac:(lia)) as Hjoin.
      replace (m + 1 - 1) with m in Hjoin by lia.
      apply Hjoin; [apply Hright; lia | exact Hdown |].
      intros p q Hp Hq.
      destruct (Hcolumn row Hrow) as [Hle Hsame].
      pose proof (Hob row ltac:(lia)) as Hbit.
      rewrite game_Znth_map_tl__cf_distribution in Hbit.
      rewrite game_Znth_tl__cf_distribution in Hbit by lia.
      replace (0 + 1) with 1 in Hbit by lia.
      rewrite <- Hbit, <- (Hnb (row + 1) ltac:(lia)) in Hle, Hsame.
      destruct (Z.lt_trichotomy (Znth 1 (Znth row board nil) 0)
        (Znth 0 (Znth (row + 1) board nil) 0)) as [Hlt | [Hhead | Hbad]].
      + right. eapply (game_digits_head_strict__cf_distribution n (m + 1) board
          (row, 1) (row + 1, 0) p q (n - 1, m)); [exact Hp | exact Hq | simpl; lia | exact Hlt].
      + assert (Hlower : forall a b,
          valid_vpath (game_grid n (m + 1)) (row + 1, 1) a (n - 1, m) ->
          valid_vpath (game_grid n (m + 1)) (row + 1, 1) b (n - 1, m) ->
          game_digits board a = game_digits board b).
        { apply Huni; [lia | apply Hsame; exact Hhead]. }
        destruct (game_path_exists__cf_distribution n (m + 1) (row + 1) 1
          ltac:(lia) ltac:(lia)) as [tail Htail].
        replace (m + 1 - 1) with m in Htail by lia.
        pose proof (game_ordered_down_extreme__cf_distribution n (m + 1) board row 1 tail
          Hrow ltac:(lia)) as Hupper.
        replace (m + 1 - 1) with m in Hupper by lia.
        specialize (Hupper (Hright row ltac:(lia)) Hlower Htail p Hp).
        pose proof (game_ordered_right_extreme__cf_distribution n (m + 1) board (row + 1) 0 tail
          ltac:(lia) ltac:(lia)) as Hlowerbound.
        replace (m + 1 - 1) with m in Hlowerbound by lia.
        specialize (Hlowerbound Hdown Hlower Htail q Hq).
        assert (Href : game_digits board ((row, 1) :: tail) =
          game_digits board ((row + 1, 0) :: tail)).
        { change (Znth 1 (Znth row board nil) 0 :: game_digits board tail =
            Znth 0 (Znth (row + 1) board nil) 0 :: game_digits board tail).
          rewrite Hhead. reflexivity. }
        rewrite <- Href in Hlowerbound.
        eapply game_lex_nonstrict_transitive__cf_distribution; [exact Hupper | exact Hlowerbound].
      + lia.
  }
  unfold game_ordered_paths.
  replace (m + 1 - 1) with m by lia.
  change (P 0).
  apply (Hind (Z.to_nat (n - 1)) 0); [lia | rewrite Z2Nat.id by lia; lia].
Qed.
Lemma game_prepend_rows__cf_distribution :
  forall old m (digit : Z -> Z),
    Forall (fun line => Zlength line = m /\ Forall (fun d => 0 <= d < 2) line) old ->
    (forall row, 0 <= row < Zlength old -> 0 <= digit row < 2) ->
    exists board,
      Zlength board = Zlength old /\ map (@tl Z) board = old /\
      Forall (fun line => Zlength line = m + 1 /\ Forall (fun d => 0 <= d < 2) line) board /\
      forall row, 0 <= row < Zlength old -> Znth 0 (Znth row board nil) 0 = digit row.
Proof.
  induction old as [|line old IH]; intros m digit Hrows Hdigits.
  - exists nil. split; [reflexivity |]. split; [reflexivity |].
    split; [constructor |]. intros row Hrow. rewrite Zlength_nil in Hrow. lia.
  - inversion Hrows as [|? ? Hline Htail]; subst.
    destruct Hline as [Hlinelen Hlinebits].
    assert (Hshift : forall row, 0 <= row < Zlength old -> 0 <= digit (row + 1) < 2).
    { intros row Hrow. apply Hdigits. rewrite Zlength_cons. lia. }
    destruct (IH m (fun row => digit (row + 1)) Htail Hshift)
      as [board [Hlength [Hdelete [Hnewrows Hheads]]]].
    exists ((digit 0 :: line) :: board).
    split; [repeat rewrite Zlength_cons; lia |].
    split; [simpl; rewrite Hdelete; reflexivity |].
    split.
    + constructor.
      * split; [rewrite Zlength_cons; lia |]. constructor; [|exact Hlinebits].
        apply Hdigits. rewrite Zlength_cons. pose proof (Zlength_nonneg old). lia.
      * exact Hnewrows.
    + intros row Hrow. destruct (Z.eq_dec row 0) as [-> | Hnonzero].
      * repeat rewrite Znth0_cons. reflexivity.
      * rewrite Zlength_cons in Hrow. rewrite Znth_cons by lia.
        specialize (Hheads (row - 1) ltac:(lia)).
        replace (row - 1 + 1) with row in Hheads by lia. exact Hheads.
Qed.
Lemma game_prepend_unique__cf_distribution :
  forall n m board1 board2,
    0 < m -> game_filling n m board1 -> game_filling n m board2 ->
    map (@tl Z) board1 = map (@tl Z) board2 ->
    (forall row, 0 <= row < n ->
      Znth 0 (Znth row board1 nil) 0 = Znth 0 (Znth row board2 nil) 0) ->
    board1 = board2.
Proof.
  intros n m board1 board2 Hm [[Hlen1 Hrows1] _] [[Hlen2 Hrows2] _] Hdelete Hheads.
  apply (proj2 (list_eq_ext board1 board2 nil)). split; [lia |].
  intros row Hrow.
  pose proof (Forall_Znth_Zlength
    (fun line => Zlength line = m /\ Forall (fun d => 0 <= d < 2) line)
    board1 nil row Hrows1 Hrow) as [Hline1 _].
  pose proof (Forall_Znth_Zlength
    (fun line => Zlength line = m /\ Forall (fun d => 0 <= d < 2) line)
    board2 nil row Hrows2 ltac:(lia)) as [Hline2 _].
  pose proof (f_equal (fun b => Znth row b nil) Hdelete) as Htails.
  change (Znth row (map (@tl Z) board1) nil = Znth row (map (@tl Z) board2) nil) in Htails.
  repeat rewrite game_Znth_map_tl__cf_distribution in Htails.
  specialize (Hheads row ltac:(lia)).
  remember (Znth row board1 nil) as line1 eqn:E1 in *.
  remember (Znth row board2 nil) as line2 eqn:E2 in *.
  destruct line1 as [|a left]; destruct line2 as [|b right].
  - reflexivity.
  - rewrite Zlength_nil in Hline1. lia.
  - rewrite Zlength_nil in Hline2. lia.
  - change (left = right) in Htails.
    repeat rewrite Znth0_cons in Hheads. subst. reflexivity.
Qed.
Lemma game_transition_prepend_exists__cf_distribution :
  forall n m old_board old equal column new_equal,
    0 < n -> 0 < m ->
    game_boundary n m old equal old_board ->
    0 <= column < 2 ^ n ->
    game_transition n old equal column new_equal ->
    exists board, map (@tl Z) board = old_board /\
      game_boundary n (m + 1) column new_equal board.
Proof.
  intros n m old_board old equal column new_equal Hn Hm Hold Hcolumn Htransition.
  pose proof Hold as [[Hshape Horder] _]. destruct Hshape as [Hlength Hrows].
  assert (Hdigits : forall row, 0 <= row < Zlength old_board ->
    0 <= (column / 2 ^ row) mod 2 < 2).
  { intros row Hrow. apply Z.mod_pos_bound. lia. }
  destruct (game_prepend_rows__cf_distribution old_board m
    (fun row => (column / 2 ^ row) mod 2) Hrows Hdigits)
    as [board [Hnewlength [Hdelete [Hnewrows Hnewbits]]]].
  assert (Hbits : forall row, 0 <= row < n ->
    Znth 0 (Znth row board nil) 0 = (column / 2 ^ row) mod 2).
  { intros row Hrow. apply Hnewbits. lia. }
  assert (Hnewfill : game_filling n (m + 1) board).
  { split; [split; [lia | exact Hnewrows] |].
    eapply game_column_order_ordered__cf_distribution;
      [exact Hn | exact Hm | | exact Hbits | exact (proj1 Htransition)].
    rewrite Hdelete. exact Hold. }
  destruct (game_filling_boundary_exists__cf_distribution n (m + 1) board Hn ltac:(lia) Hnewfill)
    as [mask [eq HB]].
  assert (Hmask : mask = column).
  { destruct HB as [_ [Hmask [_ [HBbits _]]]].
    apply (game_binary_mask_unique__cf_distribution n mask column); [lia | exact Hmask | exact Hcolumn |].
    intros row Hrow. rewrite <- (HBbits row Hrow), <- (Hbits row Hrow). reflexivity. }
  subst mask.
  assert (Heq : eq = new_equal).
  { apply (game_transition_unique__cf_distribution n old equal column eq new_equal).
    - eapply game_boundary_transition__cf_distribution; [exact Hn | exact Hm | exact HB |].
      rewrite Hdelete. exact Hold.
    - exact Htransition. }
  subst eq. exists board. auto.
Qed.
Lemma game_extension_count__cf_distribution :
  forall n m old_board old equal column new_equal,
    0 < n -> 0 < m -> game_boundary n m old equal old_board ->
    0 <= column < 2 ^ n ->
    Sum.sum (game_filling n (m + 1)) (fun board =>
      if prop_dec (game_boundary n (m + 1) column new_equal board /\
        map (@tl Z) board = old_board) then 1 else 0) =
    if prop_dec (game_transition n old equal column new_equal) then 1 else 0.
Proof.
  intros n m old_board old equal column new_equal Hn Hm Hold Hcolumn.
  destruct (prop_dec (game_transition n old equal column new_equal)) as [HT | Hnot].
  - destruct (game_transition_prepend_exists__cf_distribution n m old_board old equal column new_equal
      Hn Hm Hold Hcolumn HT) as [board [Hdelete HB]].
    eapply (game_sum_unique_indicator__cf_distribution
      (list (list Z)) (game_filling n (m + 1)) (game_filling_finite n (m + 1))
      (fun b => game_boundary n (m + 1) column new_equal b /\ map (@tl Z) b = old_board) board).
    + exact (proj1 HB).
    + auto.
    + intros other Hother [HOB HOD].
      apply (game_prepend_unique__cf_distribution n (m + 1) other board
        ltac:(lia) Hother (proj1 HB)); [congruence |].
      destruct HOB as [_ [_ [_ [Hobits _]]]].
      destruct HB as [_ [_ [_ [Hbbits _]]]].
      intros row Hrow. rewrite (Hobits row Hrow), (Hbbits row Hrow). reflexivity.
  - transitivity (Sum.sum (game_filling n (m + 1)) (fun _ => 0)).
    + apply Sum.sum_ext. intros board Hfill.
      destruct (prop_dec (game_boundary n (m + 1) column new_equal board /\
        map (@tl Z) board = old_board)) as [[HB Hdelete] | Hno]; [|reflexivity].
      exfalso. apply Hnot.
      apply (game_boundary_transition__cf_distribution n m board old equal column new_equal Hn Hm HB).
      rewrite Hdelete. exact Hold.
    + apply Sum.sum_zero.
Qed.
Lemma game_state_transition_indicator__cf_distribution :
  forall n m old_board old equal column new_equal,
    0 < n -> 0 < m -> game_boundary n m old equal old_board ->
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
        if prop_dec (game_transition n a e column new_equal) then
          if prop_dec (game_boundary n m a e old_board) then 1 else 0
        else 0)) =
    if prop_dec (game_transition n old equal column new_equal) then 1 else 0.
Proof.
  intros n m old_board old equal column new_equal Hn Hm Hold.
  assert (Hunique : forall e a, game_boundary n m a e old_board -> a = old /\ e = equal).
  { intros e a HB. split.
    - exact (game_boundary_mask_unique__cf_distribution n m a old e equal old_board HB Hold).
    - exact (game_boundary_equal_unique__cf_distribution n m a old e equal old_board HB Hold). }
  destruct (prop_dec (game_transition n old equal column new_equal)) as [HT | Hnot].
  - transitivity (Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
        if prop_dec (game_boundary n m a e old_board) then 1 else 0))).
    + apply Sum.sum_ext. intros e He. apply Sum.sum_ext. intros a Ha.
      destruct (prop_dec (game_transition n a e column new_equal)) as [Hyes | Hno];
        destruct (prop_dec (game_boundary n m a e old_board)) as [HB | Hbad]; try reflexivity.
      exfalso. destruct (Hunique e a HB) as [-> ->]. contradiction.
    + apply game_one_boundary_indicator__cf_distribution; [exact Hn | exact Hm | exact (proj1 Hold)].
  - transitivity (Sum.sum (fun e => 0 <= e < n) (fun _ => 0)).
    + apply Sum.sum_ext. intros e He.
      transitivity (Sum.sum (fun a => 0 <= a < 2 ^ n) (fun _ => 0)).
      * apply Sum.sum_ext. intros a Ha.
        destruct (prop_dec (game_transition n a e column new_equal)) as [Hyes | Hno]; [|reflexivity].
        destruct (prop_dec (game_boundary n m a e old_board)) as [HB | Hbad]; [|reflexivity].
        exfalso. destruct (Hunique e a HB) as [-> ->]. contradiction.
      * apply Sum.sum_zero.
    + apply Sum.sum_zero.
Qed.
Lemma game_boundary_count_predecessors__cf_distribution :
  forall n m column new_equal,
    0 < n -> 0 < m -> 0 <= column < 2 ^ n ->
    game_boundary_count n (m + 1) column new_equal =
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
        if prop_dec (game_transition n a e column new_equal)
        then game_boundary_count n m a e else 0)).
Proof.
  intros n m column new_equal Hn Hm Hcolumn.
  assert (Hdelete_count : game_boundary_count n (m + 1) column new_equal =
    Sum.sum (game_filling n m) (fun old_board =>
      Sum.sum (game_filling n (m + 1)) (fun board =>
        if prop_dec (game_boundary n (m + 1) column new_equal board /\
          map (@tl Z) board = old_board) then 1 else 0))).
  { unfold game_boundary_count at 1.
    rewrite game_sum_subset_indicator__cf_distribution.
    transitivity (Sum.sum (game_filling n (m + 1)) (fun board =>
      Sum.sum (game_filling n m) (fun old_board =>
        if prop_dec (game_boundary n (m + 1) column new_equal board /\
          map (@tl Z) board = old_board) then 1 else 0))).
    - apply Sum.sum_ext. intros board Hfill.
      destruct (prop_dec (game_boundary n (m + 1) column new_equal board)) as [HB | Hnot].
      + symmetry. transitivity (Sum.sum (game_filling n m) (fun old_board =>
          if prop_dec (old_board = map (@tl Z) board) then 1 else 0)).
        * apply Sum.sum_ext. intros old_board Holdfill.
          destruct (prop_dec (game_boundary n (m + 1) column new_equal board /\
            map (@tl Z) board = old_board)) as [[Hyes Hdelete] | Hno];
            destruct (prop_dec (old_board = map (@tl Z) board)) as [Heq | Hneq]; try reflexivity.
          -- congruence.
          -- exfalso. apply Hno. split; [exact HB | congruence].
        * apply game_sum_kronecker__cf_distribution.
          apply game_filling_remove_first_column__cf_distribution; assumption.
      + symmetry. transitivity (Sum.sum (game_filling n m) (fun _ => 0)).
        * apply Sum.sum_ext. intros old_board Holdfill.
          destruct (prop_dec (game_boundary n (m + 1) column new_equal board /\
            map (@tl Z) board = old_board)) as [[HB Hdel] | Hno]; [contradiction | reflexivity].
        * apply Sum.sum_zero.
    - apply game_sum_swap__cf_distribution. }
  rewrite Hdelete_count.
  transitivity (Sum.sum (game_filling n m) (fun old_board =>
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
        if prop_dec (game_transition n a e column new_equal) then
          if prop_dec (game_boundary n m a e old_board) then 1 else 0
        else 0)))).
  - apply Sum.sum_ext. intros old_board Hfill.
    destruct (game_filling_boundary_exists__cf_distribution n m old_board Hn Hm Hfill)
      as [old [equal HB]].
    rewrite (game_extension_count__cf_distribution n m old_board old equal column new_equal
      Hn Hm HB Hcolumn).
    symmetry. apply game_state_transition_indicator__cf_distribution; assumption.
  - symmetry. transitivity (Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
        Sum.sum (game_filling n m) (fun old_board =>
          if prop_dec (game_transition n a e column new_equal) then
            if prop_dec (game_boundary n m a e old_board) then 1 else 0
          else 0)))).
    + apply Sum.sum_ext. intros e He. apply Sum.sum_ext. intros a Ha.
      destruct (prop_dec (game_transition n a e column new_equal)) as [HT | Hnot].
      * unfold game_boundary_count. apply game_sum_subset_indicator__cf_distribution.
      * symmetry. apply Sum.sum_zero.
    + transitivity (Sum.sum (fun e => 0 <= e < n) (fun e =>
        Sum.sum (game_filling n m) (fun old_board =>
          Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
            if prop_dec (game_transition n a e column new_equal) then
              if prop_dec (game_boundary n m a e old_board) then 1 else 0
            else 0)))).
      * apply Sum.sum_ext. intros e He. apply game_sum_swap__cf_distribution.
      * apply game_sum_swap__cf_distribution.
Qed.
Lemma game_list_unique_index__cf_distribution :
  forall (A : Type) (d : A) (l : list A) x,
    NoDup l -> In x l ->
    exists j, 0 <= j < Zlength l /\ Znth j l d = x /\
      forall k, 0 <= k < Zlength l -> Znth k l d = x -> k = j.
Proof.
  intros A d l x Hnodup Hin.
  destruct (@In_nth A l x d Hin) as [idx [Hidx Hnth]].
  exists (Z.of_nat idx). split.
  - rewrite Zlength_correct. lia.
  - split.
    + unfold Znth. rewrite Nat2Z.id. exact Hnth.
    + intros k Hk Hvalue. rewrite Zlength_correct in Hk.
      assert (Hnat : Z.to_nat k = idx).
      { apply (proj1 (@NoDup_nth A l d) Hnodup (Z.to_nat k) idx); [lia | exact Hidx |].
        unfold Znth in Hvalue. rewrite Hvalue, Hnth. reflexivity. }
      pose proof (f_equal Z.of_nat Hnat) as Hz. rewrite Z2Nat.id in Hz by lia. exact Hz.
Qed.
Lemma game_sum_unique_weight__cf_distribution :
  forall (A : Type) (P : A -> Prop) (FP : Finite P) (R : A -> Prop) x0 weight,
    P x0 -> R x0 -> (forall x, P x -> R x -> x = x0) ->
    @Sum.sum A P FP (fun x => if prop_dec (R x) then weight else 0) = weight.
Proof.
  intros A P FP R x0 weight HP HR Hunique.
  transitivity (@Sum.sum A P FP (fun x => (if prop_dec (R x) then 1 else 0) * weight)).
  - apply Sum.sum_ext. intros x Hx. destruct (prop_dec (R x)); ring.
  - rewrite Sum.sum_factor_r.
    rewrite (game_sum_unique_indicator__cf_distribution A P FP R x0 HP HR Hunique). ring.
Qed.
Lemma game_successor_edge_sum__cf_distribution :
  forall n equal old column new_equal degree edges edge_equals weight,
    0 <= column < 2 ^ n ->
    degree = Zlength (game_successors n equal old (2 ^ n)) ->
    (forall j, 0 <= j < degree ->
      Znth j edges 0 = Znth j (game_successors n equal old (2 ^ n)) 0 /\
      game_transition n old equal (Znth j edges 0) (Znth j edge_equals 0)) ->
    Sum.sum (fun j => 0 <= j < degree) (fun j =>
      if prop_dec (Znth j edges 0 = column /\ Znth j edge_equals 0 = new_equal)
      then weight else 0) =
    if prop_dec (game_transition n old equal column new_equal) then weight else 0.
Proof.
  intros n equal old column new_equal degree edges edge_equals weight Hcolumn Hdegree Hedges.
  destruct (prop_dec (game_transition n old equal column new_equal)) as [HT | Hnot].
  - assert (Hin : In column (game_successors n equal old (2 ^ n))).
    { apply game_successors_membership__cf_distribution. split; [exact Hcolumn | exact (proj1 HT)]. }
    destruct (game_list_unique_index__cf_distribution Z 0
      (game_successors n equal old (2 ^ n)) column
      (game_successors_nodup__cf_distribution n equal old (2 ^ n)) Hin)
      as [j0 [Hj0 [Hmask0 Hunique]]].
    assert (Hj0degree : 0 <= j0 < degree) by (rewrite Hdegree; exact Hj0).
    destruct (Hedges j0 Hj0degree) as [Hm0 HT0].
    assert (Hmask : Znth j0 edges 0 = column) by congruence.
    rewrite Hmask in HT0.
    assert (Hequal : Znth j0 edge_equals 0 = new_equal).
    { exact (game_transition_unique__cf_distribution n old equal column
        (Znth j0 edge_equals 0) new_equal HT0 HT). }
    eapply (game_sum_unique_weight__cf_distribution Z (fun j => 0 <= j < degree)
      (finite_Z_range 0 degree)
      (fun j => Znth j edges 0 = column /\ Znth j edge_equals 0 = new_equal) j0 weight).
    + exact Hj0degree.
    + auto.
    + intros j Hj [Hmj Hej]. apply Hunique; [rewrite <- Hdegree; exact Hj |].
      destruct (Hedges j Hj) as [Hmap _]. congruence.
  - transitivity (Sum.sum (fun j => 0 <= j < degree) (fun _ => 0)).
    + apply Sum.sum_ext. intros j Hj.
      destruct (prop_dec (Znth j edges 0 = column /\ Znth j edge_equals 0 = new_equal))
        as [[Hmask Hequal] | Hno]; [|reflexivity].
      exfalso. apply Hnot. destruct (Hedges j Hj) as [_ HT]. rewrite Hmask, Hequal in HT. exact HT.
    + apply Sum.sum_zero.
Qed.
Lemma game_predecessor_sum_full__cf_distribution :
  forall n target_e target_m counts degrees masks equals,
    game_table_prefix n n 0 (-1) degrees masks equals ->
    0 <= target_m < 2 ^ n ->
    game_predecessor_sum n n 0 0 target_e target_m counts degrees masks equals =
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
        if prop_dec (game_transition n a e target_m target_e)
        then Znth a (Znth e counts nil) 0 else 0)).
Proof.
  intros n target_e target_m counts degrees masks equals Htable Htarget.
  destruct Htable as [_ [_ [_ [_ [_ [_ Htable]]]]]].
  unfold game_predecessor_sum.
  apply Sum.sum_ext. intros e He. apply Sum.sum_ext. intros a Ha.
  pose proof (Htable e a He Ha (or_introl (proj2 He))) as Hentry.
  cbn zeta in Hentry.
  destruct (Z.eq_dec e n) as [Hbad | Hneq]; [lia |].
  destruct Hentry as [Hdegree Hedges].
  transitivity (Sum.sum (fun j => 0 <= j < Znth a (Znth e degrees nil) 0) (fun j =>
    if prop_dec (Znth j (Znth a (Znth e masks nil) nil) 0 = target_m /\
      Znth j (Znth a (Znth e equals nil) nil) 0 = target_e)
    then Znth a (Znth e counts nil) 0 else 0)).
  - apply Sum.sum_ext. intros j Hj.
    destruct (prop_dec
      ((e < n \/ (e = n /\ a < 0) \/ (e = n /\ a = 0 /\ j < 0)) /\
        Znth j (Znth a (Znth e masks nil) nil) 0 = target_m /\
        Znth j (Znth a (Znth e equals nil) nil) 0 = target_e));
      destruct (prop_dec (Znth j (Znth a (Znth e masks nil) nil) 0 = target_m /\
        Znth j (Znth a (Znth e equals nil) nil) 0 = target_e)); try reflexivity; exfalso; tauto.
  - apply game_successor_edge_sum__cf_distribution; assumption.
Qed.
Lemma game_sum_mod_congruent__cf_distribution :
  forall (A : Type) (P : A -> Prop) (FP : Finite P) (f g : A -> Z) modulus,
    modulus <> 0 -> (forall x, P x -> f x mod modulus = g x mod modulus) ->
    (@Sum.sum A P FP f) mod modulus = (@Sum.sum A P FP g) mod modulus.
Proof.
  intros A P FP f g modulus Hmod Hext.
  assert (Hfold : forall l : list A, (forall x, In x l -> P x) ->
    (fold_right (fun x acc => f x + acc) 0 l) mod modulus =
    (fold_right (fun x acc => g x + acc) 0 l) mod modulus).
  { induction l as [|a l IH]; intros Hmem; simpl; [reflexivity |].
    rewrite (Z.add_mod (f a) (fold_right (fun x acc => f x + acc) 0 l) modulus Hmod),
      (Z.add_mod (g a) (fold_right (fun x acc => g x + acc) 0 l) modulus Hmod).
    rewrite (Hext a (Hmem a (or_introl eq_refl))).
    rewrite IH; [reflexivity |]. intros x Hin. apply Hmem. right. exact Hin. }
  unfold Sum.sum. apply Hfold. intros x Hin. apply (proj2 (@enum_ok A P FP x)). exact Hin.
Qed.
Lemma game_accumulation_full_to_distribution__cf_distribution :
  forall n width cu nx de em ee,
    0 < n <= 8 -> 1 < width ->
    game_distribution n (width - 1) cu ->
    game_accumulation n n 0 0 cu nx de em ee ->
    game_table_prefix n n 0 (-1) de em ee ->
    game_distribution n width nx.
Proof.
  intros n width cu nx de em ee Hn Hwidth
    [Hculen [Hcurows [Hcubounds Hcuvalues]]]
    [Hnxlen [Hnxrows Hnext]] Htable.
  assert (Hpower : 2 ^ n <= 256).
  { change (2 ^ n <= 2 ^ 8). apply Z.pow_le_mono_r; lia. }
  split; [exact Hnxlen |]. split; [exact Hnxrows |]. split.
  - intros e a He Ha. exact (proj1 (Hnext e a He Ha)).
  - intros e a He Ha.
    rewrite (proj2 (Hnext e a ltac:(lia) ltac:(lia)) ltac:(split; lia)).
    rewrite (game_predecessor_sum_full__cf_distribution n e a cu de em ee Htable Ha).
    transitivity ((Sum.sum (fun old_e => 0 <= old_e < n) (fun old_e =>
      Sum.sum (fun old_a => 0 <= old_a < 2 ^ n) (fun old_a =>
        if prop_dec (game_transition n old_a old_e a e)
        then game_boundary_count n (width - 1) old_a old_e else 0))) mod 1000000007).
    + apply game_sum_mod_congruent__cf_distribution; [lia |].
      intros old_e Hoe. apply game_sum_mod_congruent__cf_distribution; [lia |].
      intros old_a Hoa.
      destruct (prop_dec (game_transition n old_a old_e a e)); [|reflexivity].
      rewrite (Hcuvalues old_e old_a Hoe Hoa). rewrite Z.mod_mod by lia. reflexivity.
    + rewrite <- (game_boundary_count_predecessors__cf_distribution n (width - 1) a e
        ltac:(lia) ltac:(lia) Ha).
      replace (width - 1 + 1) with width by lia. reflexivity.
Qed.
Lemma game_partial_total_zero__cf_distribution :
  forall n counts, game_partial_total n 0 0 counts = 0.
Proof.
  intros n counts. unfold game_partial_total.
  assert (Hsum :
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
        if prop_dec (e < 0 \/ (e = 0 /\ a < 0))
        then Znth a (Znth e counts []) 0 else 0)) = 0).
  { transitivity (Sum.sum (fun e => 0 <= e < n) (fun _ => 0)).
    - apply Sum.sum_ext. intros e He.
      transitivity (Sum.sum (fun a => 0 <= a < 2 ^ n) (fun _ => 0)).
      + apply Sum.sum_ext. intros a Ha.
        destruct (prop_dec (e < 0 \/ (e = 0 /\ a < 0))); [exfalso; lia | reflexivity].
      + apply Sum.sum_zero.
    - apply Sum.sum_zero.
  }
  rewrite Hsum. reflexivity.
Qed.
Lemma game_partial_total_row_boundary__cf_copy_boundaries :
  forall n equal counts,
  game_partial_total n equal (2 ^ n) counts =
  game_partial_total n (equal + 1) 0 counts.
Proof.
  intros n equal counts.
  unfold game_partial_total.
  f_equal.
  apply Sum.sum_ext. intros e He.
  apply Sum.sum_ext. intros a Ha.
  repeat match goal with |- context [prop_dec ?P] => destruct (prop_dec P) end; try reflexivity; exfalso; lia.
Qed.
Lemma game_sum_point__cf_copy_update : forall lo hi k v,
  lo <= k < hi ->
  Sum.sum (fun x => lo <= x < hi)
    (fun x => if Z.eq_dec x k then v else 0) = v.
Proof.
  intros lo hi k v Hk.
  rewrite (sum_Z_range_split lo k hi) by lia.
  rewrite (sum_Z_range_split k (k+1) hi) by lia.
  rewrite sum_Z_range_single.
  rewrite (sum_Z_range_eq_zero lo k) by
    (intros x Hx; destruct (Z.eq_dec x k); lia).
  rewrite (sum_Z_range_eq_zero (k+1) hi) by
    (intros x Hx; destruct (Z.eq_dec x k); lia).
  destruct (Z.eq_dec k k); lia.
Qed.
Lemma game_partial_total_cell_step__cf_copy_update : forall n equal mask counts,
  0 <= equal < n -> 0 <= mask < 2 ^ n ->
  game_partial_total n equal (mask+1) counts =
    (game_partial_total n equal mask counts +
      Znth mask (Znth equal counts []) 0) mod 1000000007.
Proof.
  intros n equal mask counts He Hm.
  unfold game_partial_total.
  set (old := fun e a => if prop_dec (e < equal \/ (e = equal /\ a < mask))
                        then Znth a (Znth e counts []) 0 else 0).
  set (delta := fun e a => if Z.eq_dec e equal then
                    if Z.eq_dec a mask then Znth mask (Znth equal counts []) 0 else 0
                    else 0).
  assert (Hext : Sum.sum (fun e => 0 <= e < n)
    (fun e => Sum.sum (fun a => 0 <= a < 2^n)
      (fun a => if prop_dec (e < equal \/ (e = equal /\ a < mask+1))
                then Znth a (Znth e counts []) 0 else 0)) =
    Sum.sum (fun e => 0 <= e < n)
      (fun e => Sum.sum (fun a => 0 <= a < 2^n)
        (fun a => old e a + delta e a))).
  { apply sum_ext. intros e He'. apply sum_ext. intros a Ha.
    unfold old, delta.
    destruct (Z.eq_dec e equal); destruct (Z.eq_dec a mask); subst;
      repeat destruct prop_dec; try lia. }
  rewrite Hext.
  assert (Hinner : forall e, Sum.sum (fun a => 0 <= a < 2^n)
      (fun a => old e a + delta e a) =
    Sum.sum (fun a => 0 <= a < 2^n) (old e) +
      (if Z.eq_dec e equal then Znth mask (Znth equal counts []) 0 else 0)).
  { intros e. rewrite sum_add. f_equal. unfold delta.
    destruct (Z.eq_dec e equal).
    - apply game_sum_point__cf_copy_update. exact Hm.
    - apply sum_zero. }
  assert (Houter : Sum.sum (fun e => 0 <= e < n)
    (fun e => Sum.sum (fun a => 0 <= a < 2^n)
      (fun a => old e a + delta e a)) =
    Sum.sum (fun e => 0 <= e < n)
      (fun e => Sum.sum (fun a => 0 <= a < 2^n) (old e) +
        (if Z.eq_dec e equal then Znth mask (Znth equal counts []) 0 else 0))).
  { apply sum_ext. intros e He'. apply Hinner. }
  rewrite Houter.
  rewrite sum_add.
  rewrite game_sum_point__cf_copy_update by exact He.
  unfold old.
  rewrite Z.add_mod_idemp_l by lia.
  reflexivity.
Qed.
Lemma game_replace_lookup__cf_copy_update : forall cu d e a v r c,
  Zlength cu = 8 -> Zlength (Znth e cu d) = 256 ->
  0 <= e < 8 -> 0 <= a < 256 -> 0 <= r < 8 -> 0 <= c < 256 ->
  Znth c (Znth r (replace_Znth e (replace_Znth a v (Znth e cu d)) cu) d) 0 =
    if Z.eq_dec r e then if Z.eq_dec c a then v else Znth c (Znth r cu d) 0
    else Znth c (Znth r cu d) 0.
Proof.
  intros cu d e a v r c Hcu Hrow He Ha Hr Hc.
  destruct (Z.eq_dec r e); subst.
  - rewrite Znth_replace_Znth_Same by lia.
    destruct (Z.eq_dec c a); subst.
    + rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma game_mod_wrap__cf_copy_update : forall x y,
  0 <= x < 1000000007 -> 0 <= y < 1000000007 ->
  1000000007 <= x+y -> (x+y) mod 1000000007 = x+y-1000000007.
Proof.
  intros x y Hx Hy Hxy.
  replace (x+y) with ((x+y-1000000007)+1*1000000007) at 1 by lia.
  rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.
Lemma game_update_range__cf_copy_update : forall cu d e a v,
  Zlength cu = 8 -> Zlength (Znth e cu d) = 256 ->
  0 <= e < 8 -> 0 <= a < 256 -> 0 <= v < 1000000007 ->
  (forall r c, 0 <= r < 8 -> 0 <= c < 256 ->
     0 <= Znth c (Znth r cu d) 0 < 1000000007) ->
  forall r c, 0 <= r < 8 -> 0 <= c < 256 ->
    0 <= Znth c
      (Znth r (replace_Znth e (replace_Znth a v (Znth e cu d)) cu) d) 0
       < 1000000007.
Proof.
  intros cu d e a v Hcu Hr He Ha Hv Hold r c Hrr Hcc.
  rewrite game_replace_lookup__cf_copy_update by lia.
  destruct (Z.eq_dec r e); destruct (Z.eq_dec c a); subst; auto.
Qed.
Lemma game_copy_cell_preserves_prefix__cf_copy_update : forall n masks cu nx d e a,
  n <= 8 -> masks <= 256 ->
  Zlength cu = 8 -> Zlength (Znth e cu d) = 256 ->
  0 <= e < n -> 0 <= a < masks ->
  (forall r c, 0 <= r < n -> 0 <= c < masks ->
    (r < e \/ (r=e /\ c<a)) ->
    Znth c (Znth r cu d) 0 = Znth c (Znth r nx d) 0) ->
  forall r c, 0 <= r < n -> 0 <= c < masks ->
    (r < e \/ (r=e /\ c<a+1)) ->
    Znth c (Znth r
      (replace_Znth e (replace_Znth a (Znth a (Znth e nx d) 0) (Znth e cu d)) cu) d) 0
       = Znth c (Znth r nx d) 0.
Proof.
  intros n masks cu nx d e a Hn Hm Hcu Hr He Ha Hold r c Hrr Hcc Hp.
  rewrite game_replace_lookup__cf_copy_update by lia.
  destruct (Z.eq_dec r e); destruct (Z.eq_dec c a); subst; auto;
    apply Hold; try lia.
Qed.
Lemma game_rem_mod_nonneg__cf_streak_loop : forall a b,
  0 <= a -> 0 < b -> Z.rem a b = a mod b.
Proof.
  exact Zrem_Zmod_pos.
Qed.
Lemma game_count_nonneg__cf_streak_loop : forall n m,
  0 <= game_count n m.
Proof.
  intros n m. unfold game_count. apply sum_nonneg. intros board Hboard. lia.
Qed.
Lemma game_count_rem_mod__cf_streak_loop : forall n m,
  Z.rem (game_count n m) 1000000007 = game_count n m mod 1000000007.
Proof.
  intros n m. apply game_rem_mod_nonneg__cf_streak_loop;
    [apply game_count_nonneg__cf_streak_loop|lia].
Qed.
Lemma game_streak_step__cf_streak_loop : forall n width streak,
  game_streak n (width - 1) streak ->
  game_count n width mod 1000000007 =
    (game_count n (width - 1) mod 1000000007 * 3) mod 1000000007 ->
  game_streak n width (streak + 1).
Proof.
  intros n width streak [Hbounds Hsteps] Hnew.
  split; [lia|]. intros w Hw.
  destruct (Z.eq_dec w (width - 1)) as [Heq|Hne].
  - subst w. replace (width - 1 + 1) with width by lia.
    rewrite Hnew.
    rewrite Z.mul_mod_idemp_l by lia.
    f_equal. ring.
  - apply Hsteps. lia.
Qed.
Lemma game_streak_zero__cf_streak_loop : forall n width,
  1 <= width -> game_streak n width 0.
Proof.
  intros n width Hwidth. split; [lia|]. intros w Hw. lia.
Qed.
Lemma game_distribution_copy__cf_streak_loop : forall n width counts fresh,
  game_distribution n width counts ->
  Zlength fresh = 8 ->
  Forall (fun row => Zlength row = 256) fresh ->
  (forall e mask, 0 <= e < 8 -> 0 <= mask < 256 ->
    0 <= Znth mask (Znth e fresh []) 0 < 1000000007) ->
  (forall e mask, 0 <= e < n -> 0 <= mask < 2 ^ n ->
    Znth mask (Znth e fresh []) 0 = Znth mask (Znth e counts []) 0) ->
  game_distribution n width fresh.
Proof.
  intros n width counts fresh [Hlen [Hrows [Hrange Hsemantic]]]
    Hfreshlen Hfreshrows Hfreshrange Heq.
  split; [exact Hfreshlen|]. split; [exact Hfreshrows|].
  split; [exact Hfreshrange|].
  intros e mask He Hmask. rewrite Heq by assumption.
  apply Hsemantic; assumption.
Qed.
Lemma game_Znth_default__cf_streak_loop : forall (A : Type) (l : list A) i d d',
  0 <= i < Zlength l -> Znth i l d = Znth i l d'.
Proof.
  intros A l i d d' Hi. unfold Znth. apply nth_indep.
  rewrite Zlength_correct in Hi. lia.
Qed.
Lemma game_partial_total_complete__cf_streak_loop : forall n counts,
  game_partial_total n n 0 counts =
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n)
        (fun a => Znth a (Znth e counts []) 0)) mod 1000000007.
Proof.
  intros n counts. unfold game_partial_total. f_equal.
  apply sum_ext. intros e He. apply sum_ext. intros a Ha.
  destruct (prop_dec (e < n \/ e = n /\ a < 0)); [reflexivity|].
  exfalso. apply n0. left. lia.
Qed.
Lemma game_sum_mod__cf_streak_loop : forall (A : Type) (P : A -> Prop)
    (FP : Finite P) (f : A -> Z) modulus,
  modulus <> 0 ->
  @Sum.sum A P FP (fun a => f a mod modulus) mod modulus =
    @Sum.sum A P FP f mod modulus.
Proof.
  intros A P FP f modulus Hmod. unfold Sum.sum.
  induction (@enum A P FP) as [|a l IH]; simpl; [reflexivity|].
  rewrite Z.add_mod by assumption. rewrite IH.
  rewrite Z.mod_mod by assumption.
  symmetry. apply Z.add_mod. assumption.
Qed.
Lemma game_distribution_total_mod__cf_streak_loop : forall n width counts,
  game_distribution n width counts ->
  game_partial_total n n 0 counts =
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n)
        (fun a => game_boundary_count n width a e)) mod 1000000007.
Proof.
  intros n width counts [_ [_ [_ Hsemantic]]].
  rewrite game_partial_total_complete__cf_streak_loop.
  transitivity
    (Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n)
        (fun a => game_boundary_count n width a e mod 1000000007))
      mod 1000000007).
  - f_equal. apply sum_ext. intros e He.
    apply sum_ext. intros a Ha. apply Hsemantic; assumption.
  - rewrite <- (game_sum_mod__cf_streak_loop Z (fun e => 0 <= e < n) _
      (fun e => Sum.sum (fun a => 0 <= a < 2 ^ n)
        (fun a => game_boundary_count n width a e)) 1000000007) by lia.
    rewrite <- (game_sum_mod__cf_streak_loop Z (fun e => 0 <= e < n) _
      (fun e => Sum.sum (fun a => 0 <= a < 2 ^ n)
        (fun a => game_boundary_count n width a e mod 1000000007)) 1000000007) by lia.
    f_equal. apply sum_ext. intros e He.
    apply game_sum_mod__cf_streak_loop. lia.
Qed.
Lemma game_mask_exists_nat__cf_streak_loop : forall k (digit : Z -> Z),
  (forall row, 0 <= row < Z.of_nat k -> 0 <= digit row < 2) ->
  exists mask, 0 <= mask < 2 ^ Z.of_nat k /\
    forall row, 0 <= row < Z.of_nat k ->
      digit row = (mask / 2 ^ row) mod 2.
Proof.
  induction k as [|k IH]; intros digit Hdigits.
  - exists 0. split; [cbn; lia|]. intros row Hrow. cbn in Hrow. lia.
  - assert (Hd0 : 0 <= digit 0 < 2) by (apply Hdigits; lia).
    destruct (IH (fun row => digit (row + 1))) as [mask [Hmask Hbits]].
    { intros row Hrow. apply Hdigits. lia. }
    exists (2 * mask + digit 0). split.
    + rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. nia.
    + intros row Hrow. destruct (Z.eq_dec row 0) as [Heq|Hne].
      * subst row. rewrite Z.pow_0_r, Z.div_1_r.
        apply Z.mod_unique with mask; [left; exact Hd0|ring].
      * assert (Hpow : 2 ^ row = 2 * 2 ^ (row - 1)).
        { replace row with (Z.succ (row - 1)) at 1 by lia.
          apply Z.pow_succ_r. lia. }
        assert (Hdiv : mask = (2 * mask + digit 0) / 2).
        { apply Z.div_unique with (digit 0); [left; exact Hd0|ring]. }
        rewrite Hpow, <- Z.div_div by (try lia; apply Z.pow_pos_nonneg; lia).
        rewrite <- Hdiv. specialize (Hbits (row - 1) ltac:(lia)).
        replace (row - 1 + 1) with row in Hbits by lia.
        exact Hbits.
Qed.
Lemma game_cutoff_exists_nat__cf_streak_loop : forall k (P : Z -> Prop),
  (0 < Z.of_nat k) -> P (Z.of_nat k - 1) ->
  (forall row, 0 <= row < Z.of_nat k - 1 -> P row -> P (row + 1)) ->
  exists equal, 0 <= equal < Z.of_nat k /\
    forall row, 0 <= row < Z.of_nat k ->
      (Z.of_nat k - 1 - equal <= row <-> P row).
Proof.
  induction k as [|k IH]; intros P Hpositive Hlast Hstep.
  - cbn in Hpositive. lia.
  - destruct k as [|k].
    + exists 0. split; [cbn; lia|]. intros row Hrow.
      assert (row = 0) by (cbn in Hrow; lia). subst row.
      split; intros; [exact Hlast|cbn; lia].
    + destruct (prop_dec (P 0)) as [Hzero|Hzero].
      * exists (Z.of_nat (S (S k)) - 1). split; [lia|].
        intros row Hrow. split; [|lia]. intros _.
        assert (Hnat : forall j, (Z.of_nat j < Z.of_nat (S (S k))) -> P (Z.of_nat j)).
        { induction j as [|j IHj]; intros Hj.
          - exact Hzero.
          - rewrite Nat2Z.inj_succ. apply Hstep; [lia|]. apply IHj. lia. }
        replace row with (Z.of_nat (Z.to_nat row)) by lia.
        apply Hnat. lia.
      * destruct (IH (fun row => P (row + 1))) as [equal [Hequal Hcut]].
        { lia. }
        { replace (Z.of_nat (S k) - 1 + 1) with
            (Z.of_nat (S (S k)) - 1) by lia. exact Hlast. }
        { intros row Hrow HP. replace (row + 1 + 1) with ((row + 1) + 1) by lia.
          apply Hstep; [lia|exact HP]. }
        exists equal. split; [lia|]. intros row Hrow.
        destruct (Z.eq_dec row 0) as [Heq|Hne].
        -- subst row. split; [lia|contradiction].
        -- specialize (Hcut (row - 1) ltac:(lia)).
           replace (row - 1 + 1) with row in Hcut by lia.
           rewrite <- Hcut. lia.
Qed.
Lemma game_path_monotone__cf_streak_loop : forall n m u p v,
  valid_vpath (game_grid n m) u p v ->
  fst u <= fst v /\ snd u <= snd v.
Proof.
  intros n m. apply (valid_vpath_ind_1n (game_grid n m)
    (fun u p v => fst u <= fst v /\ snd u <= snd v)).
  - intros v. split; lia.
  - intros u v p w Hstep Hpath IH.
    destruct Hstep as [edge Hstep].
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    unfold gstep_aux, game_grid in Hstep. cbn in Hstep.
    destruct Hstep as [_ [_ [[Hright|Hdown] _]]]; destruct IH; destruct Hright || destruct Hdown; split; lia.
Qed.
Lemma game_same_row_paths_unique__cf_streak_loop : forall n m u p v,
  valid_vpath (game_grid n m) u p v -> fst u = fst v ->
  forall q, valid_vpath (game_grid n m) u q v -> p = q.
Proof.
  intros n m. apply (valid_vpath_ind_1n (game_grid n m)
    (fun u p v => fst u = fst v ->
      forall q, valid_vpath (game_grid n m) u q v -> p = q)).
  - intros u Heq q Hq.
    destruct (valid_vpath_inv_1n _ _ _ _ Hq) as [[_ Hqeq]|[w [q' [Hqeq [Hstep Htail]]]]].
    + exact (eq_sym Hqeq).
    + pose proof (game_path_monotone__cf_streak_loop n m w q' u Htail) as Hmono.
      destruct Hstep as [edge Hstep].
      change (gstep_aux (game_grid n m) edge u w) in Hstep.
      unfold gstep_aux, game_grid in Hstep. cbn in Hstep.
      destruct Hstep as [_ [_ [[Hright|Hdown] _]]]; destruct Hmono;
        destruct Hright || destruct Hdown; lia.
  - intros u w p v Hstep Htail IH Heq q Hq.
    pose proof (game_path_monotone__cf_streak_loop n m w p v Htail) as Hmono.
    assert (Hw : fst w = fst u /\ snd w = snd u + 1).
    { destruct Hstep as [edge Hstep].
      change (gstep_aux (game_grid n m) edge u w) in Hstep.
      unfold gstep_aux, game_grid in Hstep. cbn in Hstep.
      destruct Hstep as [_ [_ [[Hright|Hdown] _]]]; destruct Hmono;
        [exact Hright|destruct Hdown; lia]. }
    destruct (valid_vpath_inv_1n _ _ _ _ Hq) as [[Huv Hqeq]|[w' [q' [Hqeq [Hstep' Htail']]]]].
    + subst v. destruct Hw, Hmono. lia.
    + assert (Hw' : fst w' = fst u /\ snd w' = snd u + 1).
      { pose proof (game_path_monotone__cf_streak_loop n m w' q' v Htail') as Hmono'.
        destruct Hstep' as [edge Hstep'].
        change (gstep_aux (game_grid n m) edge u w') in Hstep'.
        unfold gstep_aux, game_grid in Hstep'. cbn in Hstep'.
        destruct Hstep' as [_ [_ [[Hright|Hdown] _]]]; destruct Hmono';
          [exact Hright|destruct Hdown; lia]. }
      assert (w' = w) by (destruct w, w'; cbn in *; destruct Hw, Hw'; f_equal; lia).
      subst w'. rewrite Hqeq. f_equal. apply IH; [lia|exact Htail'].
Qed.
Lemma game_row_equal_step__cf_streak_loop : forall n m board row,
  0 < m -> 0 <= row < n - 1 ->
  (forall p q,
    valid_vpath (game_grid n m) (row, 0) p (n - 1, m - 1) ->
    valid_vpath (game_grid n m) (row, 0) q (n - 1, m - 1) ->
    game_digits board p = game_digits board q) ->
  forall p q,
    valid_vpath (game_grid n m) (row + 1, 0) p (n - 1, m - 1) ->
    valid_vpath (game_grid n m) (row + 1, 0) q (n - 1, m - 1) ->
    game_digits board p = game_digits board q.
Proof.
  intros n m board row Hm Hrow Hequal p q Hp Hq.
  assert (Hstep : reachable_basic.step (game_grid n m) (row, 0) (row + 1, 0)).
  { exists ((row, 0), (row + 1, 0)).
    change (gstep_aux (game_grid n m) ((row, 0), (row + 1, 0))
      (row, 0) (row + 1, 0)).
    unfold gstep_aux, game_grid. cbn.
    split; [reflexivity|]. split; [reflexivity|].
    split; [right; split; lia|]. split; split; lia. }
  specialize (Hequal ((row, 0) :: p) ((row, 0) :: q)
    (valid_vpath_cons _ _ _ _ _ Hstep Hp)
    (valid_vpath_cons _ _ _ _ _ Hstep Hq)).
  unfold game_digits in *. cbn in Hequal. injection Hequal. auto.
Qed.
Lemma game_filling_boundary_exists__cf_streak_loop : forall n m board,
  0 < n -> 0 < m -> game_filling n m board ->
  exists mask equal, game_boundary n m mask equal board.
Proof.
  intros n m board Hn Hm Hfilling.
  destruct Hfilling as [[Hlen Hrows] Hordered].
  assert (Hdigits : forall row, 0 <= row < n ->
    0 <= Znth 0 (Znth row board []) 0 < 2).
  { intros row Hrow.
    pose proof (Forall_Znth_Zlength _ board [] row Hrows ltac:(lia))
      as [Hrowlen Hrowdigits].
    apply (Forall_Znth_Zlength _ _ 0 0 Hrowdigits). lia. }
  destruct (game_mask_exists_nat__cf_streak_loop (Z.to_nat n)
    (fun row => Znth 0 (Znth row board []) 0)) as [mask [Hmask Hbits]].
  { rewrite Z2Nat.id by lia. exact Hdigits. }
  rewrite Z2Nat.id in Hmask, Hbits by lia.
  destruct (game_cutoff_exists_nat__cf_streak_loop (Z.to_nat n)
    (fun row => forall p q,
      valid_vpath (game_grid n m) (row, 0) p (n - 1, m - 1) ->
      valid_vpath (game_grid n m) (row, 0) q (n - 1, m - 1) ->
      game_digits board p = game_digits board q))
      as [equal [Hequal Hcut]].
  { rewrite Z2Nat.id by lia. exact Hn. }
  { rewrite Z2Nat.id by lia. intros p q Hp Hq.
    rewrite (game_same_row_paths_unique__cf_streak_loop n m
      (n - 1, 0) p (n - 1, m - 1) Hp eq_refl q Hq). reflexivity. }
  { rewrite Z2Nat.id by lia. intros row Hrow Heq.
    eapply game_row_equal_step__cf_streak_loop; eauto. }
  rewrite Z2Nat.id in Hequal, Hcut by lia.
  exists mask, equal. unfold game_boundary.
  split; [split; [split; assumption|exact Hordered]|].
  split; [exact Hmask|]. split; [exact Hequal|].
  split; [exact Hbits|exact Hcut].
Qed.
Lemma game_boundary_equal_unique__cf_streak_loop : forall n m board mask mask' equal equal',
  game_boundary n m mask equal board ->
  game_boundary n m mask' equal' board -> equal = equal'.
Proof.
  intros n m board mask mask' equal equal'
    [_ [_ [Hequal [_ Hcut]]]] [_ [_ [Hequal' [_ Hcut']]]].
  assert (Hleft : n - 1 - equal <= n - 1 - equal').
  { apply (proj2 (Hcut (n - 1 - equal') ltac:(lia))).
    apply (proj1 (Hcut' (n - 1 - equal') ltac:(lia))). lia. }
  assert (Hright : n - 1 - equal' <= n - 1 - equal).
  { apply (proj2 (Hcut' (n - 1 - equal) ltac:(lia))).
    apply (proj1 (Hcut (n - 1 - equal) ltac:(lia))). lia. }
  lia.
Qed.
Lemma game_mask_unique_nat__cf_streak_loop : forall k x y,
  0 <= x < 2 ^ Z.of_nat k -> 0 <= y < 2 ^ Z.of_nat k ->
  (forall row, 0 <= row < Z.of_nat k ->
    (x / 2 ^ row) mod 2 = (y / 2 ^ row) mod 2) -> x = y.
Proof.
  induction k as [|k IH]; intros x y Hx Hy Hbits.
  - cbn in Hx, Hy. lia.
  - assert (Hpow : 2 ^ Z.of_nat (S k) = 2 * 2 ^ Z.of_nat k).
    { rewrite Nat2Z.inj_succ. apply Z.pow_succ_r. lia. }
    assert (Hxq : 0 <= x / 2 < 2 ^ Z.of_nat k).
    { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; rewrite Hpow in Hx; lia. }
    assert (Hyq : 0 <= y / 2 < 2 ^ Z.of_nat k).
    { split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; rewrite Hpow in Hy; lia. }
    assert (Hquotient : x / 2 = y / 2).
    { apply IH; [exact Hxq|exact Hyq|]. intros row Hrow.
      specialize (Hbits (row + 1) ltac:(lia)).
      rewrite Z.pow_add_r in Hbits by lia. cbn in Hbits.
      rewrite !Z.div_div by (try lia; apply Z.pow_pos_nonneg; lia).
      replace (2 * 2 ^ row) with (2 ^ row * 2) by ring.
      exact Hbits. }
    specialize (Hbits 0 ltac:(lia)).
    rewrite Z.pow_0_r, !Z.div_1_r in Hbits.
    pose proof (Z.div_mod x 2 ltac:(lia)).
    pose proof (Z.div_mod y 2 ltac:(lia)). lia.
Qed.
Lemma game_boundary_mask_unique__cf_streak_loop : forall n m board mask mask' equal equal',
  0 <= n ->
  game_boundary n m mask equal board ->
  game_boundary n m mask' equal' board -> mask = mask'.
Proof.
  intros n m board mask mask' equal equal' Hn
    [_ [Hmask [_ [Hfirst _]]]] [_ [Hmask' [_ [Hfirst' _]]]].
  apply (game_mask_unique_nat__cf_streak_loop (Z.to_nat n));
    rewrite Z2Nat.id by lia; try assumption.
  intros row Hrow. rewrite <- Hfirst, <- Hfirst' by assumption. reflexivity.
Qed.
Lemma game_sum_swap__cf_streak_loop : forall (A B : Type)
    (P : A -> Prop) (Q : B -> Prop) (FP : Finite P) (FQ : Finite Q)
    (f : A -> B -> Z),
  @Sum.sum A P FP (fun a => @Sum.sum B Q FQ (f a)) =
  @Sum.sum B Q FQ (fun b => @Sum.sum A P FP (fun a => f a b)).
Proof.
  intros A B P Q FP FQ f. unfold Sum.sum.
  generalize (@enum A P FP), (@enum B Q FQ).
  intros la lb. revert lb. induction la as [|a la IH]; intros lb; cbn.
  - induction lb; cbn; lia.
  - rewrite IH. induction lb; cbn in *; lia.
Qed.
Lemma game_subset_indicator__cf_streak_loop : forall (A : Type)
    (P Q : A -> Prop) (FP : Finite P),
  @Sum.sum A (fun x => P x /\ Q x) (@Finite_subset A P Q FP) (fun _ => 1) =
  @Sum.sum A P FP (fun x => if prop_dec (Q x) then 1 else 0).
Proof.
  intros A P Q FP.
  change (fold_right (fun _ acc => 1 + acc) 0
    (filter (fun x => if prop_dec (Q x) then true else false) (@enum A P FP)) =
    fold_right (fun x acc => (if prop_dec (Q x) then 1 else 0) + acc)
      0 (@enum A P FP)).
  induction (@enum A P FP) as [|a l IH]; [reflexivity|].
  change (fold_right (fun _ acc => 1 + acc) 0
    (if (if prop_dec (Q a) then true else false)
      then a :: filter (fun x => if prop_dec (Q x) then true else false) l
      else filter (fun x => if prop_dec (Q x) then true else false) l) =
    (if prop_dec (Q a) then 1 else 0) +
      fold_right (fun x acc => (if prop_dec (Q x) then 1 else 0) + acc) 0 l).
  destruct (prop_dec (Q a)).
  - change (1 + fold_right (fun _ acc => 1 + acc) 0
      (filter (fun x => if prop_dec (Q x) then true else false) l) =
      1 + fold_right (fun x acc => (if prop_dec (Q x) then 1 else 0) + acc) 0 l).
    exact (f_equal (fun z : Z => 1 + z) IH).
  - exact IH.
Qed.
Lemma game_sum_delta__cf_streak_loop : forall (A : Type)
    (P : A -> Prop) (FP : Finite P) target,
  P target ->
  @Sum.sum A P FP (fun x => if prop_dec (x = target) then 1 else 0) = 1.
Proof.
  intros A P FP target Htarget.
  assert (Hzero : forall l,
    ~ In target l ->
    fold_right (fun x acc => (if prop_dec (x = target) then 1 else 0) + acc) 0 l = 0).
  { induction l as [|a l IH]; cbn; intros Hnot; [reflexivity|].
    destruct (prop_dec (a = target)) as [Heq|Hne].
    - subst a. exfalso. apply Hnot. left. reflexivity.
    - rewrite IH; [lia|]. intros Hin. apply Hnot. right. exact Hin. }
  unfold Sum.sum.
  assert (Hlist : forall l, NoDup l -> In target l ->
    fold_right (fun x acc => (if prop_dec (x = target) then 1 else 0) + acc) 0 l = 1).
  { induction l as [|a l IH]; cbn; intros Hnd Hin; [contradiction|].
    inversion Hnd as [|? ? Hnot Hnd']; subst.
    destruct (prop_dec (a = target)) as [Heq|Hne].
    - subst a. rewrite Hzero by assumption. lia.
    - rewrite IH; [lia|exact Hnd'|]. destruct Hin; [congruence|assumption]. }
  apply Hlist; [apply enum_nodup|]. apply (proj1 (enum_ok target)). exact Htarget.
Qed.
Lemma game_boundary_indicator_total__cf_streak_loop : forall n m board,
  0 < n -> 0 < m -> game_filling n m board ->
  Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun a => 0 <= a < 2 ^ n)
      (fun a => if prop_dec (game_boundary n m a e board) then 1 else 0)) = 1.
Proof.
  intros n m board Hn Hm Hboard.
  destruct (game_filling_boundary_exists__cf_streak_loop n m board Hn Hm Hboard)
    as [mask [equal Hboundary]].
  pose proof Hboundary as [_ [Hmask [Hequal _]]].
  transitivity (Sum.sum (fun e => 0 <= e < n)
    (fun e => if prop_dec (e = equal) then 1 else 0)).
  - apply sum_ext. intros e He.
    destruct (prop_dec (e = equal)) as [Heq|Hne].
    + subst e.
      transitivity (Sum.sum (fun a => 0 <= a < 2 ^ n)
        (fun a => if prop_dec (a = mask) then 1 else 0)).
      * apply sum_ext. intros a Ha.
        assert (Hiff : game_boundary n m a equal board <-> a = mask).
        { split; intros H.
          - eapply game_boundary_mask_unique__cf_streak_loop; eauto; lia.
          - subst a. exact Hboundary. }
        destruct (prop_dec (game_boundary n m a equal board)),
          (prop_dec (a = mask)); try reflexivity; exfalso; tauto.
      * apply game_sum_delta__cf_streak_loop. exact Hmask.
    + transitivity (Sum.sum (fun a => 0 <= a < 2 ^ n) (fun _ => 0)).
      * apply sum_ext. intros a Ha.
        destruct (prop_dec (game_boundary n m a e board)) as [Hb|Hb]; [|reflexivity].
        exfalso. apply Hne.
        eapply game_boundary_equal_unique__cf_streak_loop; eauto.
      * apply sum_zero.
  - apply game_sum_delta__cf_streak_loop. exact Hequal.
Qed.
Lemma game_count_boundary_partition__cf_streak_loop : forall n m,
  0 < n -> 0 < m ->
  Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun a => 0 <= a < 2 ^ n)
      (fun a => game_boundary_count n m a e)) = game_count n m.
Proof.
  intros n m Hn Hm. unfold game_count.
  transitivity
    (Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
        Sum.sum (game_filling n m)
          (fun board => if prop_dec (game_boundary n m a e board) then 1 else 0)))).
  - apply sum_ext. intros e He. apply sum_ext. intros a Ha.
    unfold game_boundary_count. apply game_subset_indicator__cf_streak_loop.
  - transitivity
      (Sum.sum (fun e => 0 <= e < n) (fun e =>
        Sum.sum (game_filling n m) (fun board =>
          Sum.sum (fun a => 0 <= a < 2 ^ n)
            (fun a => if prop_dec (game_boundary n m a e board) then 1 else 0)))).
    + apply sum_ext. intros e He. apply game_sum_swap__cf_streak_loop.
    + transitivity
        (Sum.sum (game_filling n m) (fun board =>
          Sum.sum (fun e => 0 <= e < n) (fun e =>
            Sum.sum (fun a => 0 <= a < 2 ^ n)
              (fun a => if prop_dec (game_boundary n m a e board) then 1 else 0)))).
      * apply game_sum_swap__cf_streak_loop.
      * apply sum_ext. intros board Hboard.
        apply game_boundary_indicator_total__cf_streak_loop; assumption.
Qed.
Lemma game_distribution_total__cf_streak_loop : forall n width counts,
  0 < n -> 0 < width -> game_distribution n width counts ->
  game_partial_total n n 0 counts = game_count n width mod 1000000007.
Proof.
  intros n width counts Hn Hwidth Hcounts.
  rewrite (game_distribution_total_mod__cf_streak_loop n width counts Hcounts).
  rewrite (game_count_boundary_partition__cf_streak_loop n width Hn Hwidth). reflexivity.
Qed.
Lemma read_write_same_or_old__cf_addition_safety : forall {A : Type}
  (d : A) (l : list A) i v,
  Znth i (replace_Znth i v l) d = v \/
  Znth i (replace_Znth i v l) d = Znth i l d.
Proof.
  intros A d l i v.
  unfold Znth, replace_Znth.
  generalize (Z.to_nat i) as k.
  induction l; intros [|k]; simpl; auto.
Qed.
Lemma read_default_irrelevant__cf_addition_safety : forall {A : Type}
  (l : list A) i (d1 d2 : A),
  0 <= i < Zlength l -> Znth i l d1 = Znth i l d2.
Proof.
  intros A l i d1 d2 Hi.
  unfold Znth. apply nth_indep.
  rewrite Zlength_correct in Hi. lia.
Qed.
Lemma game_boundary_partition__cf_early_return :
  forall n m, 0 < n -> 0 < m ->
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun mask => 0 <= mask < 2 ^ n) (fun mask =>
        game_boundary_count n m mask e)) = game_count n m.
Proof.
  intros n m Hn Hm.
  transitivity (Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun mask => 0 <= mask < 2 ^ n) (fun mask =>
      Sum.sum (game_filling n m) (fun board =>
        if prop_dec (game_boundary n m mask e board) then 1 else 0)))).
  - apply Sum.sum_ext. intros e He. apply Sum.sum_ext. intros mask Hmask.
    unfold game_boundary_count. apply game_sum_subset_indicator__cf_distribution.
  - transitivity (Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (game_filling n m) (fun board =>
        Sum.sum (fun mask => 0 <= mask < 2 ^ n) (fun mask =>
          if prop_dec (game_boundary n m mask e board) then 1 else 0)))).
    + apply Sum.sum_ext. intros e He. apply game_sum_swap__cf_distribution.
    + rewrite game_sum_swap__cf_distribution.
      unfold game_count. apply Sum.sum_ext. intros board Hboard.
      apply game_one_boundary_indicator__cf_distribution; assumption.
Qed.
Lemma game_partial_total_complete__cf_early_return : forall n counts,
  game_partial_total n n 0 counts =
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n)
        (fun a => Znth a (Znth e counts []) 0)) mod 1000000007.
Proof.
  intros n counts. unfold game_partial_total. f_equal.
  apply sum_ext. intros e He. apply sum_ext. intros a Ha.
  destruct (prop_dec (e < n \/ e = n /\ a < 0)); [reflexivity|].
  exfalso. apply n0. left. lia.
Qed.
Lemma game_sum_mod__cf_early_return : forall (A : Type) (P : A -> Prop)
    (FP : Finite P) (f : A -> Z) modulus,
  modulus <> 0 ->
  @Sum.sum A P FP (fun a => f a mod modulus) mod modulus =
    @Sum.sum A P FP f mod modulus.
Proof.
  intros A P FP f modulus Hmod. unfold Sum.sum.
  induction (@enum A P FP) as [|a l IH]; simpl; [reflexivity|].
  rewrite Z.add_mod by assumption. rewrite IH.
  rewrite Z.mod_mod by assumption.
  symmetry. apply Z.add_mod. assumption.
Qed.
Lemma game_distribution_total_mod__cf_early_return : forall n width counts,
  game_distribution n width counts ->
  game_partial_total n n 0 counts =
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n)
        (fun a => game_boundary_count n width a e)) mod 1000000007.
Proof.
  intros n width counts [_ [_ [_ Hsemantic]]].
  rewrite game_partial_total_complete__cf_early_return.
  transitivity
    (Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n)
        (fun a => game_boundary_count n width a e mod 1000000007))
      mod 1000000007).
  - f_equal. apply sum_ext. intros e He.
    apply sum_ext. intros a Ha. apply Hsemantic; assumption.
  - rewrite <- (game_sum_mod__cf_early_return Z (fun e => 0 <= e < n) _
      (fun e => Sum.sum (fun a => 0 <= a < 2 ^ n)
        (fun a => game_boundary_count n width a e)) 1000000007) by lia.
    rewrite <- (game_sum_mod__cf_early_return Z (fun e => 0 <= e < n) _
      (fun e => Sum.sum (fun a => 0 <= a < 2 ^ n)
        (fun a => game_boundary_count n width a e mod 1000000007)) 1000000007) by lia.
    f_equal. apply sum_ext. intros e He.
    apply game_sum_mod__cf_early_return. lia.
Qed.
Lemma game_distribution_total__cf_early_return : forall n width counts,
  0 < n -> 0 < width -> game_distribution n width counts ->
  game_partial_total n n 0 counts = game_count n width mod 1000000007.
Proof.
  intros n width counts Hn Hw Hd.
  rewrite (game_distribution_total_mod__cf_early_return n width counts Hd).
  rewrite game_boundary_partition__cf_early_return by assumption.
  reflexivity.
Qed.
Lemma game_forallb_range__cf_early_return : forall (f : Z -> bool) lo hi,
  forallb f (Zrange lo hi) = true <->
  forall x, lo <= x < hi -> f x = true.
Proof.
  intros f lo hi. rewrite forallb_forall. split; intros H x Hx.
  - apply H. apply In_Zrange. exact Hx.
  - apply H. apply In_Zrange. exact Hx.
Qed.
Lemma game_check2__cf_early_return : forall n masks (f : Z -> Z -> Z),
  forallb (fun e => forallb (fun a => Z.eqb (f e a) 0)
    (Zrange 0 masks)) (Zrange 0 n) = true ->
  forall e a, 0 <= e < n -> 0 <= a < masks -> f e a = 0.
Proof.
  intros n masks f H e a He Ha.
  apply game_forallb_range__cf_early_return with (x := e) in H; [|exact He].
  apply game_forallb_range__cf_early_return with (x := a) in H; [|exact Ha].
  apply Z.eqb_eq. exact H.
Qed.
Lemma game_scan_correct__cf_early_return :
  forall (same : Z -> bool) (scan : nat -> Z),
  scan O = 0 ->
  (forall k, scan (S k) =
    if Z.eqb (scan k) (Z.of_nat k) && same (Z.of_nat k)
    then scan k + 1 else scan k) ->
  forall k,
    0 <= scan k <= Z.of_nat k /\
    (forall j, 0 <= j < scan k -> same j = true) /\
    (scan k < Z.of_nat k -> same (scan k) = false).
Proof.
  intros same scan Hzero Hstep k. induction k as [|k [Hb [He Hne]]].
  - rewrite Hzero. simpl. split; [lia|]. split; intros; lia.
  - rewrite Hstep, Nat2Z.inj_succ.
    destruct (Z.eqb (scan k) (Z.of_nat k)) eqn:Hk;
      destruct (same (Z.of_nat k)) eqn:Hs; simpl.
    + apply Z.eqb_eq in Hk. split; [lia|]. split.
      * intros j Hj. destruct (Z.lt_trichotomy j (scan k)) as [Hlt|[->|Hgt]].
        -- apply He. lia.
        -- rewrite Hk. exact Hs.
        -- lia.
      * lia.
    + apply Z.eqb_eq in Hk. split; [lia|]. split; [exact He|].
      intros _. rewrite Hk. exact Hs.
    + apply Z.eqb_neq in Hk. split; [lia|]. split; [exact He|].
      intros _. apply Hne. lia.
    + apply Z.eqb_neq in Hk. split; [lia|]. split; [exact He|].
      intros _. apply Hne. lia.
Qed.
Lemma game_accept_correct__cf_early_return : forall n a e b,
  forallb (fun r =>
    Z.leb ((a / 2 ^ r) mod 2) ((b / 2 ^ (r + 1)) mod 2) &&
    (negb (Z.eqb ((a / 2 ^ r) mod 2) ((b / 2 ^ (r + 1)) mod 2)) ||
      Z.leb (n - 1 - e) (r + 1))) (Zrange 0 (n - 1)) = true <->
  game_column_order n a e b (n - 1).
Proof.
  intros n a e b. rewrite game_forallb_range__cf_early_return.
  unfold game_column_order. split; intros H r Hr; specialize (H r Hr).
  - apply andb_true_iff in H as [Hle Hcond]. apply Z.leb_le in Hle.
    split; [exact Hle|]. intros Heq.
    apply orb_true_iff in Hcond. destruct Hcond as [Hno|Hyes].
    + apply negb_true_iff in Hno. apply Z.eqb_neq in Hno. contradiction.
    + apply Z.leb_le in Hyes. exact Hyes.
  - destruct H as [Hle Hcond]. apply andb_true_iff. split.
    + apply Z.leb_le. exact Hle.
    + destruct (Z.eq_dec ((a / 2 ^ r) mod 2) ((b / 2 ^ (r + 1)) mod 2)) as [Heq|Hne].
      * apply orb_true_iff. right. apply Z.leb_le. apply Hcond. exact Heq.
      * apply orb_true_iff. left. apply negb_true_iff. apply Z.eqb_neq. exact Hne.
Qed.
Lemma game_scan_transition__cf_early_return : forall n a e b,
  0 <= e ->
  game_column_order n a e b (n - 1) ->
  let scan := fix scan (k : nat) : Z :=
    match k with
    | O => 0
    | S j => let v := scan j in
      if Z.eqb v (Z.of_nat j) &&
        Z.eqb ((a / 2 ^ (n - 2 - Z.of_nat j)) mod 2)
          ((b / 2 ^ (n - 1 - Z.of_nat j)) mod 2)
      then v + 1 else v
    end in
  game_transition n a e b (scan (Z.to_nat e)).
Proof.
  intros n a e b He Horder scan.
  pose proof (game_scan_correct__cf_early_return
    (fun j => Z.eqb ((a / 2 ^ (n - 2 - j)) mod 2)
      ((b / 2 ^ (n - 1 - j)) mod 2)) scan eq_refl
    ltac:(intro k; reflexivity) (Z.to_nat e)) as [Hb [Hyes Hno]].
  rewrite Z2Nat.id in * by exact He.
  unfold game_transition. split; [exact Horder|]. split; [exact Hb|]. split.
  - intros r Hr. specialize (Hyes (n - 2 - r) ltac:(lia)).
    replace (n - 2 - (n - 2 - r)) with r in Hyes by lia.
    replace (n - 1 - (n - 2 - r)) with (r + 1) in Hyes by lia.
    apply Z.eqb_eq. exact Hyes.
  - intros Hlt. specialize (Hno Hlt). apply Z.eqb_neq. exact Hno.
Qed.
Lemma game_check3__cf_early_return : forall kmax n masks (f : Z -> Z -> Z -> Z),
  forallb (fun k => forallb (fun e => forallb (fun a => Z.eqb (f k e a) 0)
    (Zrange 0 masks)) (Zrange 0 n)) (Zrange 0 kmax) = true ->
  forall k, 0 <= k < kmax ->
  forall e a, 0 <= e < n -> 0 <= a < masks -> f k e a = 0.
Proof.
  intros kmax n masks f H k Hk.
  apply game_forallb_range__cf_early_return with (x := k) in H; [|exact Hk].
  apply game_check2__cf_early_return. exact H.
Qed.
Lemma game_Zlength_Zrange_aux__cf_early_return : forall k low,
  Zlength (Zrange_aux low k) = Z.of_nat k.
Proof.
  induction k as [|k IH]; intros low.
  - reflexivity.
  - change (Zlength (low :: Zrange_aux (low + 1) k) = Z.of_nat (S k)).
    rewrite Zlength_cons, IH, Nat2Z.inj_succ. lia.
Qed.
Lemma game_Zlength_Zrange__cf_early_return : forall n,
  0 <= n -> Zlength (Zrange 0 n) = n.
Proof.
  intros n Hn. unfold Zrange. rewrite game_Zlength_Zrange_aux__cf_early_return.
  rewrite Z2Nat.id by lia. lia.
Qed.
Lemma game_Znth_Zrange_aux__cf_early_return : forall k low i,
  0 <= i < Z.of_nat k -> Znth i (Zrange_aux low k) 0 = low + i.
Proof.
  induction k as [|k IH]; intros low i Hi; [simpl in Hi; lia|].
  simpl Zrange_aux. destruct (Z.eq_dec i 0) as [->|Hne].
  - rewrite Znth0_cons. lia.
  - rewrite Znth_cons by lia. rewrite IH by (rewrite Nat2Z.inj_succ in Hi; lia). lia.
Qed.
Lemma game_Znth_Zrange__cf_early_return : forall n i,
  0 <= i < n -> Znth i (Zrange 0 n) 0 = i.
Proof.
  intros n i Hi. unfold Zrange.
  rewrite game_Znth_Zrange_aux__cf_early_return.
  - lia.
  - rewrite Z2Nat.id by lia. lia.
Qed.
Lemma game_Znth_map_range__cf_early_return : forall (A : Type) (d : A) n
    (f : Z -> A) i,
  0 <= i < n -> Znth i (map f (Zrange 0 n)) d = f i.
Proof.
  intros A d n f i Hi.
  assert (Hlen : (Z.to_nat i < length (map f (Zrange 0 n)))%nat).
  { rewrite length_map. pose proof (game_Zlength_Zrange__cf_early_return n ltac:(lia)) as H.
    rewrite Zlength_correct in H. lia. }
  unfold Znth.
  transitivity (nth (Z.to_nat i) (map f (Zrange 0 n)) (f 0)).
  - apply nth_indep. exact Hlen.
  - rewrite map_nth. f_equal. apply game_Znth_Zrange__cf_early_return. exact Hi.
Qed.
Lemma game_fold_filter__cf_early_return : forall (l : list Z) (p : Z -> bool)
    (f : Z -> Z),
  fold_right (fun x acc => (if p x then f x else 0) + acc) 0 l =
    fold_right (fun x acc => f x + acc) 0 (filter p l).
Proof.
  intros l p f. induction l as [|x l IH]; simpl; [reflexivity|].
  destruct (p x); simpl; rewrite IH; ring.
Qed.
Lemma game_fold_map__cf_early_return : forall (A B C : Type) (f : A -> B)
    (g : B -> C -> C) (z : C) (l : list A),
  fold_right g z (map f l) = fold_right (fun x acc => g (f x) acc) z l.
Proof.
  intros A B C f g z l. induction l as [|x l IH]; simpl; [reflexivity|].
  rewrite IH. reflexivity.
Qed.
Lemma game_cached_successor_sum__cf_early_return :
  forall n masks (accept : Z -> Z -> Z -> bool) (next : Z -> Z -> Z -> Z)
    (v : list (list Z)) e a,
  0 <= e < n -> 0 <= a < masks ->
  let edges := map (fun e => map (fun a =>
    map (fun b => (next e a b, b)) (filter (accept e a) (Zrange 0 masks)))
    (Zrange 0 masks)) (Zrange 0 n) in
  Sum.sum (fun b => 0 <= b < masks) (fun b =>
    if accept e a b then Znth b (Znth (next e a b) v []) 0 else 0) =
  fold_right (fun edge acc => Znth (snd edge) (Znth (fst edge) v []) 0 + acc)
    0 (Znth a (Znth e edges []) []).
Proof.
  intros n masks accept next v e a He Ha edges.
  unfold edges. rewrite game_Znth_map_range__cf_early_return by exact He.
  rewrite game_Znth_map_range__cf_early_return by exact Ha.
  rewrite sum_range_unfold, game_fold_map__cf_early_return.
  apply game_fold_filter__cf_early_return.
Qed.
Lemma game_streak_step__cf_outer_step : forall n width streak,
  game_streak n (width - 1) streak ->
  game_count n width mod 1000000007 =
    (game_count n (width - 1) mod 1000000007 * 3) mod 1000000007 ->
  game_streak n width (streak + 1).
Proof.
  intros n width streak [Hbounds Hsteps] Hnew.
  split; [lia|]. intros w Hw.
  destruct (Z.eq_dec w (width - 1)) as [Heq|Hne].
  - subst w. replace (width - 1 + 1) with width by lia.
    rewrite Hnew.
    rewrite Z.mul_mod_idemp_l by lia.
    f_equal. ring.
  - apply Hsteps. lia.
Qed.
Lemma game_sum_four_swap__cf_early_return : forall n masks
    (f : Z -> Z -> Z -> Z -> Z),
  Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun a => 0 <= a < masks) (fun a =>
      Sum.sum (fun j => 0 <= j < n) (fun j =>
        Sum.sum (fun b => 0 <= b < masks) (fun b => f e a j b)))) =
  Sum.sum (fun j => 0 <= j < n) (fun j =>
    Sum.sum (fun b => 0 <= b < masks) (fun b =>
      Sum.sum (fun e => 0 <= e < n) (fun e =>
        Sum.sum (fun a => 0 <= a < masks) (fun a => f e a j b)))).
Proof.
  intros n masks f.
  transitivity (Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun j => 0 <= j < n) (fun j =>
      Sum.sum (fun a => 0 <= a < masks) (fun a =>
        Sum.sum (fun b => 0 <= b < masks) (fun b => f e a j b))))).
  - apply Sum.sum_ext. intros e He. apply game_sum_swap__cf_distribution.
  - rewrite game_sum_swap__cf_distribution.
    apply Sum.sum_ext. intros j Hj.
    transitivity (Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun b => 0 <= b < masks) (fun b =>
        Sum.sum (fun a => 0 <= a < masks) (fun a => f e a j b)))).
    + apply Sum.sum_ext. intros e He. apply game_sum_swap__cf_distribution.
    + apply game_sum_swap__cf_distribution.
Qed.
Lemma game_successor_functional__cf_early_return :
  forall n (accept : Z -> Z -> Z -> bool) (next : Z -> Z -> Z -> Z),
  (forall e a b, 0 <= e < n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n ->
    (accept e a b = true <-> game_column_order n a e b (n - 1))) ->
  (forall e a b, 0 <= e < n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n ->
    accept e a b = true -> game_transition n a e b (next e a b)) ->
  forall (weight : Z -> Z -> Z) e a,
  0 <= e < n -> 0 <= a < 2 ^ n ->
  Sum.sum (fun j => 0 <= j < n) (fun j =>
    Sum.sum (fun b => 0 <= b < 2 ^ n) (fun b =>
      if prop_dec (game_transition n a e b j) then weight j b else 0)) =
  Sum.sum (fun b => 0 <= b < 2 ^ n) (fun b =>
    if accept e a b then weight (next e a b) b else 0).
Proof.
  intros n accept next Haccept Hnext weight e a He Ha.
  rewrite game_sum_swap__cf_distribution. apply Sum.sum_ext. intros b Hb.
  destruct (accept e a b) eqn:Hab.
  - pose proof (Hnext e a b He Ha Hb Hab) as HT.
    pose proof (proj1 (proj2 HT)) as Hbounds.
    transitivity (Sum.sum (fun j => 0 <= j < n) (fun j =>
      if prop_dec (game_transition n a e b j) then weight (next e a b) b else 0)).
    + apply Sum.sum_ext. intros j Hj.
      destruct (prop_dec (game_transition n a e b j)) as [HjT|HjN]; [|reflexivity].
      rewrite (game_transition_unique__cf_distribution n a e b j (next e a b) HjT HT).
      reflexivity.
    + apply (game_sum_unique_weight__cf_distribution Z (fun j => 0 <= j < n) _
        (game_transition n a e b) (next e a b) (weight (next e a b) b)).
      * lia.
      * exact HT.
      * intros j Hj HjT. eapply game_transition_unique__cf_distribution; eauto.
  - transitivity (Sum.sum (fun j => 0 <= j < n) (fun _ => 0)).
    + apply Sum.sum_ext. intros j Hj.
      destruct (prop_dec (game_transition n a e b j)) as [HjT|HjN]; [|reflexivity].
      exfalso. pose proof (proj1 HjT) as Horder.
      apply (proj2 (Haccept e a b He Ha Hb)) in Horder. congruence.
    + apply Sum.sum_zero.
Qed.
Lemma game_weighted_transfer__cf_early_return :
  forall n width (accept : Z -> Z -> Z -> bool) (next : Z -> Z -> Z -> Z),
  0 < n -> 0 < width ->
  (forall e a b, 0 <= e < n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n ->
    (accept e a b = true <-> game_column_order n a e b (n - 1))) ->
  (forall e a b, 0 <= e < n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n ->
    accept e a b = true -> game_transition n a e b (next e a b)) ->
  forall (weight : Z -> Z -> Z),
  Sum.sum (fun j => 0 <= j < n) (fun j =>
    Sum.sum (fun b => 0 <= b < 2 ^ n) (fun b =>
      weight j b * game_boundary_count n (width + 1) b j)) =
  Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
      Sum.sum (fun b => 0 <= b < 2 ^ n) (fun b =>
        if accept e a b then weight (next e a b) b else 0) *
      game_boundary_count n width a e)).
Proof.
  intros n width accept next Hn Hw Haccept Hnext weight.
  transitivity (Sum.sum (fun j => 0 <= j < n) (fun j =>
    Sum.sum (fun b => 0 <= b < 2 ^ n) (fun b =>
      Sum.sum (fun e => 0 <= e < n) (fun e =>
        Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
          if prop_dec (game_transition n a e b j)
          then weight j b * game_boundary_count n width a e else 0))))).
  - apply Sum.sum_ext. intros j Hj. apply Sum.sum_ext. intros b Hb.
    rewrite game_boundary_count_predecessors__cf_distribution by assumption.
    rewrite <- Sum.sum_factor_l. apply Sum.sum_ext. intros e He.
    rewrite <- Sum.sum_factor_l. apply Sum.sum_ext. intros a Ha.
    destruct (prop_dec (game_transition n a e b j)); ring.
  - rewrite game_sum_four_swap__cf_early_return.
    apply Sum.sum_ext. intros e He. apply Sum.sum_ext. intros a Ha.
    transitivity (Sum.sum (fun j => 0 <= j < n) (fun j =>
      Sum.sum (fun b => 0 <= b < 2 ^ n) (fun b =>
        if prop_dec (game_transition n a e b j) then weight j b else 0)) *
        game_boundary_count n width a e).
    + rewrite <- Sum.sum_factor_r. apply Sum.sum_ext. intros j Hj.
      rewrite <- Sum.sum_factor_r. apply Sum.sum_ext. intros b Hb.
      destruct (prop_dec (game_transition n a e b j)); ring.
    + rewrite (game_successor_functional__cf_early_return n accept next Haccept Hnext weight e a He Ha).
      reflexivity.
Qed.
Lemma game_table_representation__cf_early_return :
  forall n d (tab : list (list (list Z)))
    (accept : Z -> Z -> Z -> bool) (next : Z -> Z -> Z -> Z)
    (step : list (list Z) -> Z -> Z -> Z),
  0 < n ->
  (forall e a b, 0 <= e < n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n ->
    (accept e a b = true <-> game_column_order n a e b (n - 1))) ->
  (forall e a b, 0 <= e < n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n ->
    accept e a b = true -> game_transition n a e b (next e a b)) ->
  (forall v e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
    step v e a = Sum.sum (fun b => 0 <= b < 2 ^ n) (fun b =>
      if accept e a b then Znth b (Znth (next e a b) v []) 0 else 0)) ->
  (forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
    Znth a (Znth e (Znth 0 tab []) []) 0 - 1 = 0) ->
  (forall k, 0 <= k < Z.of_nat d ->
    forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
      Znth a (Znth e (Znth (k + 1) tab []) []) 0 - step (Znth k tab []) e a = 0) ->
  forall k, (k <= d)%nat -> forall width, 0 < width ->
    game_count n (width + Z.of_nat k) =
    Sum.sum (fun e => 0 <= e < n) (fun e =>
      Sum.sum (fun a => 0 <= a < 2 ^ n) (fun a =>
        Znth a (Znth e (Znth (Z.of_nat k) tab []) []) 0 *
        game_boundary_count n width a e)).
Proof.
  intros n d tab accept next step Hn Haccept Hnext Hstep Hbase Hrows k.
  induction k as [|k IH]; intros Hkd width Hw.
  - rewrite Z.add_0_r.
    rewrite <- (game_boundary_partition__cf_early_return n width Hn Hw).
    apply Sum.sum_ext. intros e He. apply Sum.sum_ext. intros a Ha.
    pose proof (Hbase e a He Ha) as Hzero.
    assert (Hvalue : Znth a (Znth e (Znth 0 tab []) []) 0 = 1) by lia.
    change (Z.of_nat O) with 0.
    rewrite Hvalue. ring.
  - rewrite Nat2Z.inj_succ.
    replace (width + Z.succ (Z.of_nat k)) with ((width + 1) + Z.of_nat k) by lia.
    rewrite (IH ltac:(lia) (width + 1) ltac:(lia)).
    rewrite (game_weighted_transfer__cf_early_return n width accept next Hn Hw Haccept Hnext).
    apply Sum.sum_ext. intros e He. apply Sum.sum_ext. intros a Ha.
    rewrite <- (Hstep (Znth (Z.of_nat k) tab []) e a He Ha).
    pose proof (Hrows (Z.of_nat k) ltac:(lia) e a He Ha) as Hr.
    replace (Z.of_nat k + 1) with (Z.succ (Z.of_nat k)) in Hr by lia.
    assert (Hvalue : Znth a (Znth e (Znth (Z.succ (Z.of_nat k)) tab []) []) 0 =
      step (Znth (Z.of_nat k) tab []) e a) by lia.
    change (step (Znth (Z.of_nat k) tab []) e a * game_boundary_count n width a e =
      Znth a (Znth e (Znth (Z.succ (Z.of_nat k)) tab []) []) 0 * game_boundary_count n width a e).
    rewrite Hvalue. reflexivity.
Qed.
Lemma game_geometric_from_second_order__cf_early_return :
  forall (c : Z -> Z) width modulus,
  modulus <> 0 ->
  (forall w, width - 1 <= w -> c (w + 2) - 4 * c (w + 1) + 3 * c w = 0) ->
  c width mod modulus = (3 * c (width - 1)) mod modulus ->
  forall r, 0 <= r ->
  c (width + r) mod modulus = (c width * 3 ^ r) mod modulus.
Proof.
  intros c width modulus HM Hrec Hlast.
  assert (Hdiff : forall k, c (width + Z.of_nat k + 1) =
    3 * c (width + Z.of_nat k) + (c width - 3 * c (width - 1))).
  { intro k. induction k as [|k IH].
    - change (Z.of_nat O) with 0. rewrite !Z.add_0_r.
      pose proof (Hrec (width - 1) ltac:(lia)) as H.
      replace (width - 1 + 2) with (width + 1) in H by lia.
      replace (width - 1 + 1) with width in H by lia. lia.
    - rewrite Nat2Z.inj_succ.
      replace (width + Z.succ (Z.of_nat k) + 1) with (width + Z.of_nat k + 2) by lia.
      replace (width + Z.succ (Z.of_nat k)) with (width + Z.of_nat k + 1) by lia.
      pose proof (Hrec (width + Z.of_nat k) ltac:(lia)) as H. lia. }
  assert (HD : (c width - 3 * c (width - 1)) mod modulus = 0).
  { rewrite Zminus_mod, Hlast, Z.sub_diag. apply Z.mod_0_l. exact HM. }
  assert (Hmul : forall k, c (width + Z.of_nat k + 1) mod modulus =
    (3 * c (width + Z.of_nat k)) mod modulus).
  { intro k. rewrite Hdiff, Z.add_mod, HD, Z.add_0_r, Z.mod_mod by exact HM.
    reflexivity. }
  intros r Hr. replace r with (Z.of_nat (Z.to_nat r)) by (rewrite Z2Nat.id by exact Hr; reflexivity).
  induction (Z.to_nat r) as [|k IH].
  - change (c (width + 0) mod modulus = (c width * 1) mod modulus).
    rewrite Z.add_0_r, Z.mul_1_r. reflexivity.
  - rewrite Nat2Z.inj_succ.
    replace (width + Z.succ (Z.of_nat k)) with (width + Z.of_nat k + 1) by lia.
    rewrite Hmul.
    rewrite <- (Z.mul_mod_idemp_r 3 (c (width + Z.of_nat k)) modulus) by exact HM.
    rewrite IH. rewrite Z.mul_mod_idemp_r by exact HM.
    rewrite Z.pow_succ_r by lia. f_equal. ring.
Qed.
Lemma game_Zlength_map__cf_early_return : forall (A B : Type) (f : A -> B) l,
  Zlength (map f l) = Zlength l.
Proof. intros. rewrite !Zlength_correct, length_map. reflexivity. Qed.
Lemma game_list_ext__cf_early_return : forall (A : Type) (d : A) (l r : list A),
  Zlength l = Zlength r ->
  (forall i, 0 <= i < Zlength l -> Znth i l d = Znth i r d) -> l = r.
Proof.
  intros A d l r Hlen Hnth.
  apply nth_ext with (d := d) (d' := d).
  - rewrite !Zlength_correct in Hlen. lia.
  - intros k Hk. specialize (Hnth (Z.of_nat k) ltac:(rewrite Zlength_correct; lia)).
    unfold Znth in Hnth. rewrite Nat2Z.id in Hnth. exact Hnth.
Qed.
Lemma game_swap_map_involution__cf_early_return : forall p : list (Z * Z),
  map (fun c => (snd c, fst c)) (map (fun c => (snd c, fst c)) p) = p.
Proof.
  induction p as [|[r c] p IH]; simpl; [reflexivity|]. f_equal. exact IH.
Qed.
Lemma game_lex_complement__cf_early_return : forall c a b,
  game_lex_lt a b -> game_lex_lt (map (fun x => c - x) b) (map (fun x => c - x) a).
Proof.
  intros c a. induction a as [|x a IH]; intros b Hlt.
  - destruct Hlt as [Hlen [k [Hk _]]]. rewrite Zlength_nil in Hk. lia.
  - destruct b as [|y b].
    + destruct Hlt as [Hlen _]. rewrite Zlength_nil, Zlength_cons in Hlen.
      pose proof (Zlength_nonneg a). lia.
    + apply game_lex_cons__cf_distribution in Hlt as [Hlen [Hxy|[Hxy Htail]]].
      * simpl. apply game_lex_cons__cf_distribution. split.
        -- rewrite !game_Zlength_map__cf_early_return. lia.
        -- left. lia.
      * simpl. apply game_lex_cons__cf_distribution. split.
        -- rewrite !game_Zlength_map__cf_early_return. lia.
        -- right. split; [lia|]. apply IH. exact Htail.
Qed.
Lemma game_transpose_path__cf_early_return : forall n m u p v,
  valid_vpath (game_grid n m) u p v ->
  valid_vpath (game_grid m n) (snd u, fst u)
    (map (fun c => (snd c, fst c)) p) (snd v, fst v).
Proof.
  intros n m. apply valid_vpath_ind_1n.
  - intros v. simpl. apply valid_vpath_empty.
  - intros u v p w [edge Hstep] Hp IH.
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    destruct Hstep as [_ [_ [Hedge [Hub Hvb]]]].
    cbn [game_grid] in Hedge, Hub, Hvb.
    simpl. apply (valid_vpath_cons (game_grid m n)
      (snd u, fst u) (snd v, fst v) (map (fun c => (snd c, fst c)) p) (snd w, fst w)).
    + exists ((snd u, fst u), (snd v, fst v)).
      change (gstep_aux (game_grid m n) ((snd u, fst u), (snd v, fst v))
        (snd u, fst u) (snd v, fst v)).
      unfold gstep_aux. cbn [game_grid].
      split; [reflexivity|]. split; [reflexivity|]. split.
      * destruct Hedge as [[Hr Hc]|[Hr Hc]]; [right|left]; split; simpl; lia.
      * repeat split; simpl in *; lia.
    + exact IH.
Qed.
Lemma game_transpose_moves__cf_early_return : forall n m u p v,
  valid_vpath (game_grid n m) u p v ->
  game_moves (map (fun c => (snd c, fst c)) p) =
    map (fun x => 150 - x) (game_moves p).
Proof.
  intros n m. apply valid_vpath_ind_1n.
  - intros v. reflexivity.
  - intros u v p w [edge Hstep] Hp IH.
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    destruct Hstep as [_ [_ [Hedge [Hub Hvb]]]].
    cbn [game_grid] in Hedge.
    pose proof (game_transpose_path__cf_early_return n m v p w Hp) as Hpt.
    change (game_moves ((snd u, fst u) :: map (fun c => (snd c, fst c)) p) =
      map (fun x => 150 - x) (game_moves (u :: p))).
    rewrite (game_moves_cons_valid__cf_distribution m n (snd u, fst u) (snd v, fst v) _ _ Hpt).
    rewrite (game_moves_cons_valid__cf_distribution n m u v _ _ Hp).
    simpl map. rewrite IH. f_equal.
    cbn [fst]. destruct Hedge as [[Hr Hc]|[Hr Hc]];
      destruct (Z.eq_dec (snd u) (snd v)); destruct (Z.eq_dec (fst u) (fst v)); simpl; lia.
Qed.
Lemma game_transpose_cell__cf_early_return : forall n m board r c,
  0 <= r < n -> 0 <= c < m ->
  let tr := map (fun c => map (fun r => 1 - Znth c (Znth r board []) 0)
    (Zrange 0 n)) (Zrange 0 m) in
  Znth r (Znth c tr []) 0 = 1 - Znth c (Znth r board []) 0.
Proof.
  intros n m board r c Hr Hc tr. unfold tr.
  rewrite game_Znth_map_range__cf_early_return by exact Hc.
  rewrite game_Znth_map_range__cf_early_return by exact Hr. reflexivity.
Qed.
Lemma game_transpose_shape__cf_early_return : forall n m board,
  0 < n -> 0 < m ->
  (Zlength board = n /\
    Forall (fun row => Zlength row = m /\ Forall (fun digit => 0 <= digit < 2) row) board) ->
  let tr := map (fun c => map (fun r => 1 - Znth c (Znth r board []) 0)
    (Zrange 0 n)) (Zrange 0 m) in
  Zlength tr = m /\
    Forall (fun row => Zlength row = n /\ Forall (fun digit => 0 <= digit < 2) row) tr.
Proof.
  intros n m board Hn Hm [Hlen Hrows] tr. unfold tr. split.
  - rewrite game_Zlength_map__cf_early_return, game_Zlength_Zrange__cf_early_return by lia.
    reflexivity.
  - apply Forall_forall. intros row Hin.
    apply in_map_iff in Hin as [c [Heq Hc]]. subst row. apply In_Zrange in Hc.
    split.
    + rewrite game_Zlength_map__cf_early_return, game_Zlength_Zrange__cf_early_return by lia.
      reflexivity.
    + apply Forall_forall. intros digit Hin.
      apply in_map_iff in Hin as [r [Heq Hr]]. subst digit. apply In_Zrange in Hr.
      pose proof (Forall_Znth_Zlength
        (fun row => Zlength row = m /\ Forall (fun digit => 0 <= digit < 2) row)
        board [] r Hrows ltac:(lia)) as [Hrow Hbits].
      pose proof (Forall_Znth_Zlength (fun digit => 0 <= digit < 2)
        (Znth r board []) 0 c Hbits ltac:(lia)) as Hdigit.
      change (0 <= Znth c (Znth r board []) 0 < 2) in Hdigit.
      change (0 <= 1 - Znth c (Znth r board []) 0 < 2). lia.
Qed.
Lemma game_transpose_digits__cf_early_return : forall n m board p,
  Forall (fun cell : Z * Z => 0 <= fst cell < m /\ 0 <= snd cell < n) p ->
  let tr := map (fun c => map (fun r => 1 - Znth c (Znth r board []) 0)
    (Zrange 0 n)) (Zrange 0 m) in
  game_digits tr p = map (fun x => 1 - x)
    (game_digits board (map (fun c => (snd c, fst c)) p)).
Proof.
  intros n m board p Hcells tr. unfold game_digits. rewrite !map_map.
  apply map_ext_in. intros [r c] Hin. cbn [fst snd].
  apply Forall_forall with (x := (r,c)) in Hcells; [|exact Hin].
  destruct Hcells as [Hr Hc]. cbn [fst snd] in Hr, Hc.
  apply game_transpose_cell__cf_early_return; assumption.
Qed.
Lemma game_transpose_filling__cf_early_return : forall n m board,
  0 < n -> 0 < m -> game_filling n m board ->
  let tr := map (fun c => map (fun r => 1 - Znth c (Znth r board []) 0)
    (Zrange 0 n)) (Zrange 0 m) in
  game_filling m n tr.
Proof.
  intros n m board Hn Hm [Hshape Horder] tr. split.
  - apply game_transpose_shape__cf_early_return; assumption.
  - unfold game_ordered_paths in *. intros p q Hp Hq Hmov.
    pose proof (game_transpose_path__cf_early_return m n (0,0) p (m-1,n-1) Hp) as Hps.
    pose proof (game_transpose_path__cf_early_return m n (0,0) q (m-1,n-1) Hq) as Hqs.
    cbn [fst snd] in Hps, Hqs.
    pose proof (game_lex_complement__cf_early_return 150 _ _ Hmov) as Hrev.
    rewrite <- (game_transpose_moves__cf_early_return m n (0,0) p (m-1,n-1) Hp),
      <- (game_transpose_moves__cf_early_return m n (0,0) q (m-1,n-1) Hq) in Hrev.
    specialize (Horder _ _ Hqs Hps Hrev).
    pose proof (game_path_vertices_valid__cf_distribution m n (0,0) p (m-1,n-1) Hp
      ltac:(simpl; lia)) as Hpcells.
    pose proof (game_path_vertices_valid__cf_distribution m n (0,0) q (m-1,n-1) Hq
      ltac:(simpl; lia)) as Hqcells.
    unfold tr.
    rewrite (game_transpose_digits__cf_early_return n m board p Hpcells),
      (game_transpose_digits__cf_early_return n m board q Hqcells).
    destruct Horder as [Heq|Hlt].
    + left. rewrite Heq. reflexivity.
    + right. apply game_lex_complement__cf_early_return. exact Hlt.
Qed.
Lemma game_transpose_involution__cf_early_return : forall n m board,
  0 < n -> 0 < m ->
  (Zlength board = n /\
    Forall (fun row => Zlength row = m /\ Forall (fun digit => 0 <= digit < 2) row) board) ->
  let tr := map (fun c => map (fun r => 1 - Znth c (Znth r board []) 0)
    (Zrange 0 n)) (Zrange 0 m) in
  let back := map (fun c => map (fun r => 1 - Znth c (Znth r tr []) 0)
    (Zrange 0 m)) (Zrange 0 n) in
  back = board.
Proof.
  intros n m board Hn Hm Hshape tr back.
  pose proof (game_transpose_shape__cf_early_return n m board Hn Hm Hshape) as Htr.
  change (Zlength tr = m /\
    Forall (fun row => Zlength row = n /\ Forall (fun digit => 0 <= digit < 2) row) tr) in Htr.
  pose proof (game_transpose_shape__cf_early_return m n tr Hm Hn Htr) as Hback.
  change (Zlength back = n /\
    Forall (fun row => Zlength row = m /\ Forall (fun digit => 0 <= digit < 2) row) back) in Hback.
  destruct Hshape as [Hlen Hrows]. destruct Hback as [Hbacklen Hbackrows].
  apply (game_list_ext__cf_early_return (list Z) []); [lia|]. intros r Hr.
  pose proof (Forall_Znth_Zlength
    (fun row => Zlength row = m /\ Forall (fun digit => 0 <= digit < 2) row)
    board [] r Hrows ltac:(lia)) as [Hrow Hbits].
  pose proof (Forall_Znth_Zlength
    (fun row => Zlength row = m /\ Forall (fun digit => 0 <= digit < 2) row)
    back [] r Hbackrows ltac:(lia)) as [Hbackrow Hbackbits].
  apply (game_list_ext__cf_early_return Z 0); [lia|]. intros c Hc.
  pose proof (game_transpose_cell__cf_early_return m n tr c r ltac:(lia) ltac:(lia)) as Hcellback.
  change (Znth c (Znth r back []) 0 = 1 - Znth r (Znth c tr []) 0) in Hcellback.
  pose proof (game_transpose_cell__cf_early_return n m board r c ltac:(lia) ltac:(lia)) as Hcelltr.
  change (Znth r (Znth c tr []) 0 = 1 - Znth c (Znth r board []) 0) in Hcelltr.
  lia.
Qed.
Lemma game_card_bijection__cf_early_return :
  forall (A B : Type) (P : A -> Prop) (Q : B -> Prop) (FP : Finite P) (FQ : Finite Q)
    (f : A -> B) (g : B -> A),
  (forall x, P x -> Q (f x)) -> (forall y, Q y -> P (g y)) ->
  (forall x, P x -> g (f x) = x) -> (forall y, Q y -> f (g y) = y) ->
  @Sum.sum A P FP (fun _ => 1) = @Sum.sum B Q FQ (fun _ => 1).
Proof.
  intros A B P Q FP FQ f g Hf Hg Hgf Hfg.
  transitivity (@Sum.sum A P FP (fun x =>
    @Sum.sum B Q FQ (fun y => if prop_dec (y = f x) then 1 else 0))).
  - apply Sum.sum_ext. intros x Hx. symmetry.
    apply game_sum_kronecker__cf_distribution. apply Hf. exact Hx.
  - rewrite game_sum_swap__cf_distribution. apply Sum.sum_ext. intros y Hy.
    transitivity (@Sum.sum A P FP (fun x => if prop_dec (x = g y) then 1 else 0)).
    + apply Sum.sum_ext. intros x Hx.
      destruct (prop_dec (y = f x)) as [Heq|Hne];
        destruct (prop_dec (x = g y)) as [Heq'|Hne']; try reflexivity.
      * exfalso. apply Hne'. rewrite Heq. symmetry. apply Hgf. exact Hx.
      * exfalso. apply Hne. rewrite Heq'. symmetry. apply Hfg. exact Hy.
    + apply game_sum_kronecker__cf_distribution. apply Hg. exact Hy.
Qed.
Lemma game_count_transpose__cf_early_return : forall n m,
  0 < n -> 0 < m -> game_count n m = game_count m n.
Proof.
  intros n m Hn Hm. unfold game_count.
  apply (game_card_bijection__cf_early_return (list (list Z)) (list (list Z))
    (game_filling n m) (game_filling m n) _ _
    (fun board => map (fun c => map (fun r => 1 - Znth c (Znth r board []) 0)
      (Zrange 0 n)) (Zrange 0 m))
    (fun board => map (fun c => map (fun r => 1 - Znth c (Znth r board []) 0)
      (Zrange 0 m)) (Zrange 0 n))).
  - intros board Hfill. apply game_transpose_filling__cf_early_return; assumption.
  - intros board Hfill. apply game_transpose_filling__cf_early_return; assumption.
  - intros board Hfill. apply game_transpose_involution__cf_early_return; [assumption|assumption|].
    exact (proj1 Hfill).
  - intros board Hfill. apply game_transpose_involution__cf_early_return; [assumption|assumption|].
    exact (proj1 Hfill).
Qed.
Lemma game_sum_three_zero__cf_early_return : forall (A : Type) (P : A -> Prop)
    (FP : Finite P) (f g h : A -> Z),
  (forall x, P x -> f x - 4 * g x + 3 * h x = 0) ->
  @Sum.sum A P FP f - 4 * @Sum.sum A P FP g + 3 * @Sum.sum A P FP h = 0.
Proof.
  intros A P FP f g h Hz.
  transitivity (@Sum.sum A P FP (fun x => f x - 4 * g x + 3 * h x)).
  - symmetry. rewrite Sum.sum_add, Sum.sum_sub, !Sum.sum_factor_l. reflexivity.
  - transitivity (@Sum.sum A P FP (fun _ => 0)).
    + apply Sum.sum_ext. exact Hz.
    + apply Sum.sum_zero.
Qed.
Lemma game_sum_two_zero__cf_early_return : forall (A : Type) (P : A -> Prop)
    (FP : Finite P) (f g : A -> Z),
  (forall x, P x -> f x - 3 * g x = 0) ->
  @Sum.sum A P FP f - 3 * @Sum.sum A P FP g = 0.
Proof.
  intros A P FP f g Hz.
  transitivity (@Sum.sum A P FP (fun x => f x - 3 * g x)).
  - symmetry. rewrite Sum.sum_sub, Sum.sum_factor_l. reflexivity.
  - transitivity (@Sum.sum A P FP (fun _ => 0)).
    + apply Sum.sum_ext. exact Hz.
    + apply Sum.sum_zero.
Qed.
Lemma game_weighted_three_zero__cf_early_return : forall n masks
    (u v w weight : Z -> Z -> Z),
  (forall e a, 0 <= e < n -> 0 <= a < masks -> u e a - 4 * v e a + 3 * w e a = 0) ->
  Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun a => 0 <= a < masks) (fun a => u e a * weight e a)) -
  4 * Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun a => 0 <= a < masks) (fun a => v e a * weight e a)) +
  3 * Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun a => 0 <= a < masks) (fun a => w e a * weight e a)) = 0.
Proof.
  intros n masks u v w weight Hz. apply game_sum_three_zero__cf_early_return.
  intros e He. apply game_sum_three_zero__cf_early_return. intros a Ha.
  replace (u e a * weight e a - 4 * (v e a * weight e a) + 3 * (w e a * weight e a))
    with ((u e a - 4 * v e a + 3 * w e a) * weight e a) by ring.
  rewrite Hz by assumption. ring.
Qed.
Lemma game_weighted_two_zero__cf_early_return : forall n masks
    (u v weight : Z -> Z -> Z),
  (forall e a, 0 <= e < n -> 0 <= a < masks -> u e a - 3 * v e a = 0) ->
  Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun a => 0 <= a < masks) (fun a => u e a * weight e a)) -
  3 * Sum.sum (fun e => 0 <= e < n) (fun e =>
    Sum.sum (fun a => 0 <= a < masks) (fun a => v e a * weight e a)) = 0.
Proof.
  intros n masks u v weight Hz. apply game_sum_two_zero__cf_early_return.
  intros e He. apply game_sum_two_zero__cf_early_return. intros a Ha.
  replace (u e a * weight e a - 3 * (v e a * weight e a))
    with ((u e a - 3 * v e a) * weight e a) by ring.
  rewrite Hz by assumption. ring.
Qed.
Lemma game_krylov_certificate__cf_early_return : forall n,
  3 <= n <= 8 ->
  let accept := fun e a b => forallb (fun r =>
    Z.leb ((a / 2 ^ r) mod 2) ((b / 2 ^ (r + 1)) mod 2) &&
    (negb (Z.eqb ((a / 2 ^ r) mod 2) ((b / 2 ^ (r + 1)) mod 2)) ||
      Z.leb (n - 1 - e) (r + 1))) (Zrange 0 (n - 1)) in
  let next := fun e a b =>
    (fix scan (k : nat) : Z := match k with
      | O => 0
      | S j => let v := scan j in
        if Z.eqb v (Z.of_nat j) &&
          Z.eqb ((a / 2 ^ (n - 2 - Z.of_nat j)) mod 2)
            ((b / 2 ^ (n - 1 - Z.of_nat j)) mod 2)
        then v + 1 else v
      end) (Z.to_nat e) in
  let edges := map (fun e => map (fun a =>
    map (fun b => (next e a b, b)) (filter (accept e a) (Zrange 0 (2 ^ n))))
    (Zrange 0 (2 ^ n))) (Zrange 0 n) in
  let step := fun (v : list (list Z)) e a =>
    fold_right (fun edge acc => Znth (snd edge) (Znth (fst edge) v []) 0 + acc)
      0 (Znth a (Znth e edges []) []) in
  exists tab : list (list (list Z)),
    (forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
      Znth a (Znth e (Znth 0 tab []) []) 0 - 1 = 0) /\
    (forall k, 0 <= k < 11 ->
      forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
        Znth a (Znth e (Znth (k + 1) tab []) []) 0 -
        step (Znth k tab []) e a = 0) /\
    (forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
      Znth a (Znth e (Znth 11 tab []) []) 0 - 4 * Znth a (Znth e (Znth 10 tab []) []) 0 + 3 * Znth a (Znth e (Znth 9 tab []) []) 0 = 0).
Proof.
  intros n Hn accept next edges step.
  assert (Hcases : n=3 \/ n=4 \/ n=5 \/ n=6 \/ n=7 \/ n=8) by lia.
  destruct Hcases as [Hn3|[Hn4|[Hn5|[Hn6|[Hn7|Hn8]]]]]; subst n.
  - pose (tab := ([[[1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1]];[[4;0;2;0;4;0;2;0];[8;4;4;2;8;4;4;2];[8;4;4;2;8;4;4;2]];[[4;0;2;0;4;0;2;0];[24;8;18;6;24;8;18;6];[24;8;18;6;24;8;18;6]];[[4;0;2;0;4;0;2;0];[62;26;56;24;62;26;56;24];[62;26;56;24;62;26;56;24]];[[4;0;2;0;4;0;2;0];[174;82;168;80;174;82;168;80];[174;82;168;80;174;82;168;80]];[[4;0;2;0;4;0;2;0];[510;250;504;248;510;250;504;248];[510;250;504;248;510;250;504;248]];[[4;0;2;0;4;0;2;0];[1518;754;1512;752;1518;754;1512;752];[1518;754;1512;752;1518;754;1512;752]];[[4;0;2;0;4;0;2;0];[4542;2266;4536;2264;4542;2266;4536;2264];[4542;2266;4536;2264;4542;2266;4536;2264]];[[4;0;2;0;4;0;2;0];[13614;6802;13608;6800;13614;6802;13608;6800];[13614;6802;13608;6800;13614;6802;13608;6800]];[[4;0;2;0;4;0;2;0];[40830;20410;40824;20408;40830;20410;40824;20408];[40830;20410;40824;20408;40830;20410;40824;20408]];[[4;0;2;0;4;0;2;0];[122478;61234;122472;61232;122478;61234;122472;61232];[122478;61234;122472;61232;122478;61234;122472;61232]];[[4;0;2;0;4;0;2;0];[367422;183706;367416;183704;367422;183706;367416;183704];[367422;183706;367416;183704;367422;183706;367416;183704]]] : list (list (list Z)))).
    exists tab.
    split.
    + apply game_check2__cf_early_return. vm_compute. reflexivity.
    + split.
      * apply game_check3__cf_early_return. vm_compute. reflexivity.
      * apply game_check2__cf_early_return. vm_compute. reflexivity.
  - pose (tab := ([[[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]];[[4;0;0;0;2;0;0;0;4;0;0;0;2;0;0;0];[8;0;4;0;4;0;2;0;8;0;4;0;4;0;2;0];[16;8;8;4;8;4;4;2;16;8;8;4;8;4;4;2];[16;8;8;4;8;4;4;2;16;8;8;4;8;4;4;2]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0];[48;14;20;6;42;14;18;6;48;14;20;6;42;14;18;6];[48;14;20;6;42;14;18;6;48;14;20;6;42;14;18;6]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[96;28;80;24;96;28;80;24;96;28;80;24;96;28;80;24];[96;28;80;24;96;28;80;24;96;28;80;24;96;28;80;24]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[234;106;228;104;234;106;228;104;234;106;228;104;234;106;228;104];[234;106;228;104;234;106;228;104;234;106;228;104;234;106;228;104]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[678;334;672;332;678;334;672;332;678;334;672;332;678;334;672;332];[678;334;672;332;678;334;672;332;678;334;672;332;678;334;672;332]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[2022;1006;2016;1004;2022;1006;2016;1004;2022;1006;2016;1004;2022;1006;2016;1004];[2022;1006;2016;1004;2022;1006;2016;1004;2022;1006;2016;1004;2022;1006;2016;1004]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[6054;3022;6048;3020;6054;3022;6048;3020;6054;3022;6048;3020;6054;3022;6048;3020];[6054;3022;6048;3020;6054;3022;6048;3020;6054;3022;6048;3020;6054;3022;6048;3020]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[18150;9070;18144;9068;18150;9070;18144;9068;18150;9070;18144;9068;18150;9070;18144;9068];[18150;9070;18144;9068;18150;9070;18144;9068;18150;9070;18144;9068;18150;9070;18144;9068]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[54438;27214;54432;27212;54438;27214;54432;27212;54438;27214;54432;27212;54438;27214;54432;27212];[54438;27214;54432;27212;54438;27214;54432;27212;54438;27214;54432;27212;54438;27214;54432;27212]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[163302;81646;163296;81644;163302;81646;163296;81644;163302;81646;163296;81644;163302;81646;163296;81644];[163302;81646;163296;81644;163302;81646;163296;81644;163302;81646;163296;81644;163302;81646;163296;81644]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[489894;244942;489888;244940;489894;244942;489888;244940;489894;244942;489888;244940;489894;244942;489888;244940];[489894;244942;489888;244940;489894;244942;489888;244940;489894;244942;489888;244940;489894;244942;489888;244940]]] : list (list (list Z)))).
    exists tab.
    split.
    + apply game_check2__cf_early_return. vm_compute. reflexivity.
    + split.
      * apply game_check3__cf_early_return. vm_compute. reflexivity.
      * apply game_check2__cf_early_return. vm_compute. reflexivity.
  - pose (tab := ([[[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]];[[4;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0];[8;0;0;0;4;0;0;0;4;0;0;0;2;0;0;0;8;0;0;0;4;0;0;0;4;0;0;0;2;0;0;0];[16;0;8;0;8;0;4;0;8;0;4;0;4;0;2;0;16;0;8;0;8;0;4;0;8;0;4;0;4;0;2;0];[32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2];[32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0];[96;28;38;12;44;14;18;6;90;28;38;12;42;14;18;6;96;28;38;12;44;14;18;6;90;28;38;12;42;14;18;6];[96;28;38;12;44;14;18;6;90;28;38;12;42;14;18;6;96;28;38;12;44;14;18;6;90;28;38;12;42;14;18;6]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0];[182;52;82;24;176;52;80;24;182;52;82;24;176;52;80;24;182;52;82;24;176;52;80;24;182;52;82;24;176;52;80;24];[182;52;82;24;176;52;80;24;182;52;82;24;176;52;80;24;182;52;82;24;176;52;80;24;182;52;82;24;176;52;80;24]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[348;108;332;104;348;108;332;104;348;108;332;104;348;108;332;104;348;108;332;104;348;108;332;104;348;108;332;104;348;108;332;104];[348;108;332;104;348;108;332;104;348;108;332;104;348;108;332;104;348;108;332;104;348;108;332;104;348;108;332;104;348;108;332;104]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[898;438;892;436;898;438;892;436;898;438;892;436;898;438;892;436;898;438;892;436;898;438;892;436;898;438;892;436;898;438;892;436];[898;438;892;436;898;438;892;436;898;438;892;436;898;438;892;436;898;438;892;436;898;438;892;436;898;438;892;436;898;438;892;436]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328];[2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328;2670;1330;2664;1328]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992];[7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992;7998;3994;7992;3992]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984];[23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984;23982;11986;23976;11984]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960];[71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960;71934;35962;71928;35960]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888];[215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888;215790;107890;215784;107888]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672];[647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672;647358;323674;647352;323672]]] : list (list (list Z)))).
    exists tab.
    split.
    + apply game_check2__cf_early_return. vm_compute. reflexivity.
    + split.
      * apply game_check3__cf_early_return. vm_compute. reflexivity.
      * apply game_check2__cf_early_return. vm_compute. reflexivity.
  - pose (tab := ([[[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]];[[4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0];[16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;8;0;0;0;4;0;0;0;4;0;0;0;2;0;0;0;16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;8;0;0;0;4;0;0;0;4;0;0;0;2;0;0;0];[32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;16;0;8;0;8;0;4;0;8;0;4;0;4;0;2;0;32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;16;0;8;0;8;0;4;0;8;0;4;0;4;0;2;0];[64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2];[64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0];[192;56;76;24;86;28;36;12;92;28;38;12;42;14;18;6;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;192;56;76;24;86;28;36;12;92;28;38;12;42;14;18;6;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6];[192;56;76;24;86;28;36;12;92;28;38;12;42;14;18;6;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;192;56;76;24;86;28;36;12;92;28;38;12;42;14;18;6;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0];[364;104;162;48;178;52;80;24;358;104;162;48;176;52;80;24;364;104;162;48;178;52;80;24;358;104;162;48;176;52;80;24;364;104;162;48;178;52;80;24;358;104;162;48;176;52;80;24;364;104;162;48;178;52;80;24;358;104;162;48;176;52;80;24];[364;104;162;48;178;52;80;24;358;104;162;48;176;52;80;24;364;104;162;48;178;52;80;24;358;104;162;48;176;52;80;24;364;104;162;48;178;52;80;24;358;104;162;48;176;52;80;24;364;104;162;48;178;52;80;24;358;104;162;48;176;52;80;24]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0];[686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104];[686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104;686;212;334;104;680;212;332;104]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436];[1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436;1344;440;1328;436]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764];[3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764;3554;1766;3548;1764]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312];[10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312;10638;5314;10632;5312]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944];[31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944;31902;15946;31896;15944]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840];[95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840;95694;47842;95688;47840]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528];[287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528;287070;143530;287064;143528]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592];[861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592;861198;430594;861192;430592]]] : list (list (list Z)))).
    exists tab.
    split.
    + apply game_check2__cf_early_return. vm_compute. reflexivity.
    + split.
      * apply game_check3__cf_early_return. vm_compute. reflexivity.
      * apply game_check2__cf_early_return. vm_compute. reflexivity.
  - pose (tab := ([[[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]];[[4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[8;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[16;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;16;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0];[32;0;0;0;16;0;0;0;16;0;0;0;8;0;0;0;16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;8;0;0;0;4;0;0;0;4;0;0;0;2;0;0;0;32;0;0;0;16;0;0;0;16;0;0;0;8;0;0;0;16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;8;0;0;0;4;0;0;0;4;0;0;0;2;0;0;0];[64;0;32;0;32;0;16;0;32;0;16;0;16;0;8;0;32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;16;0;8;0;8;0;4;0;8;0;4;0;4;0;2;0;64;0;32;0;32;0;16;0;32;0;16;0;16;0;8;0;32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;16;0;8;0;8;0;4;0;8;0;4;0;4;0;2;0];[128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2];[128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0];[384;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;188;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;378;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;384;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;188;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;378;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6];[384;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;188;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;378;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;384;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;188;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;378;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0];[728;208;324;96;354;104;160;48;360;104;162;48;176;52;80;24;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;728;208;324;96;354;104;160;48;360;104;162;48;176;52;80;24;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;728;208;324;96;354;104;160;48;360;104;162;48;176;52;80;24;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;728;208;324;96;354;104;160;48;360;104;162;48;176;52;80;24;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24];[728;208;324;96;354;104;160;48;360;104;162;48;176;52;80;24;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;728;208;324;96;354;104;160;48;360;104;162;48;176;52;80;24;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;728;208;324;96;354;104;160;48;360;104;162;48;176;52;80;24;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;728;208;324;96;354;104;160;48;360;104;162;48;176;52;80;24;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0];[1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104];[1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104;1372;424;666;208;682;212;332;104;1366;424;666;208;680;212;332;104]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0];[2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436];[2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436;2678;876;1330;436;2672;876;1328;436]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764];[5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764;5328;1768;5312;1764]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076];[14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076;14178;7078;14172;7076]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248];[42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248;42510;21250;42504;21248]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752];[127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752;127518;63754;127512;63752]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264];[382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264;382542;191266;382536;191264]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800];[1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800;1147614;573802;1147608;573800]]] : list (list (list Z)))).
    exists tab.
    split.
    + apply game_check2__cf_early_return. vm_compute. reflexivity.
    + split.
      * apply game_check3__cf_early_return. vm_compute. reflexivity.
      * apply game_check2__cf_early_return. vm_compute. reflexivity.
  - pose (tab := ([[[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1];[1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1;1]];[[4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[8;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[16;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;16;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[32;0;0;0;0;0;0;0;16;0;0;0;0;0;0;0;16;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;16;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;16;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0;32;0;0;0;0;0;0;0;16;0;0;0;0;0;0;0;16;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;16;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;16;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;8;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;4;0;0;0;0;0;0;0;2;0;0;0;0;0;0;0];[64;0;0;0;32;0;0;0;32;0;0;0;16;0;0;0;32;0;0;0;16;0;0;0;16;0;0;0;8;0;0;0;32;0;0;0;16;0;0;0;16;0;0;0;8;0;0;0;16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;32;0;0;0;16;0;0;0;16;0;0;0;8;0;0;0;16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;8;0;0;0;4;0;0;0;4;0;0;0;2;0;0;0;64;0;0;0;32;0;0;0;32;0;0;0;16;0;0;0;32;0;0;0;16;0;0;0;16;0;0;0;8;0;0;0;32;0;0;0;16;0;0;0;16;0;0;0;8;0;0;0;16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;32;0;0;0;16;0;0;0;16;0;0;0;8;0;0;0;16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;16;0;0;0;8;0;0;0;8;0;0;0;4;0;0;0;8;0;0;0;4;0;0;0;4;0;0;0;2;0;0;0];[128;0;64;0;64;0;32;0;64;0;32;0;32;0;16;0;64;0;32;0;32;0;16;0;32;0;16;0;16;0;8;0;64;0;32;0;32;0;16;0;32;0;16;0;16;0;8;0;32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;64;0;32;0;32;0;16;0;32;0;16;0;16;0;8;0;32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;16;0;8;0;8;0;4;0;8;0;4;0;4;0;2;0;128;0;64;0;64;0;32;0;64;0;32;0;32;0;16;0;64;0;32;0;32;0;16;0;32;0;16;0;16;0;8;0;64;0;32;0;32;0;16;0;32;0;16;0;16;0;8;0;32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;64;0;32;0;32;0;16;0;32;0;16;0;16;0;8;0;32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;32;0;16;0;16;0;8;0;16;0;8;0;8;0;4;0;16;0;8;0;8;0;4;0;8;0;4;0;4;0;2;0];[256;128;128;64;128;64;64;32;128;64;64;32;64;32;32;16;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2;256;128;128;64;128;64;64;32;128;64;64;32;64;32;32;16;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2];[256;128;128;64;128;64;64;32;128;64;64;32;64;32;32;16;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2;256;128;128;64;128;64;64;32;128;64;64;32;64;32;32;16;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;128;64;64;32;64;32;32;16;64;32;32;16;32;16;16;8;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;64;32;32;16;32;16;16;8;32;16;16;8;16;8;8;4;32;16;16;8;16;8;8;4;16;8;8;4;8;4;4;2]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[96;0;32;0;48;0;16;0;48;0;16;0;24;0;8;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;96;0;32;0;48;0;16;0;48;0;16;0;24;0;8;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;96;0;32;0;48;0;16;0;48;0;16;0;24;0;8;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;96;0;32;0;48;0;16;0;48;0;16;0;24;0;8;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0];[768;224;304;96;344;112;144;48;364;112;152;48;168;56;72;24;374;112;152;48;172;56;72;24;180;56;76;24;84;28;36;12;380;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;762;224;304;96;344;112;144;48;364;112;152;48;168;56;72;24;374;112;152;48;172;56;72;24;180;56;76;24;84;28;36;12;378;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;768;224;304;96;344;112;144;48;364;112;152;48;168;56;72;24;374;112;152;48;172;56;72;24;180;56;76;24;84;28;36;12;380;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;762;224;304;96;344;112;144;48;364;112;152;48;168;56;72;24;374;112;152;48;172;56;72;24;180;56;76;24;84;28;36;12;378;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6];[768;224;304;96;344;112;144;48;364;112;152;48;168;56;72;24;374;112;152;48;172;56;72;24;180;56;76;24;84;28;36;12;380;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;762;224;304;96;344;112;144;48;364;112;152;48;168;56;72;24;374;112;152;48;172;56;72;24;180;56;76;24;84;28;36;12;378;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;768;224;304;96;344;112;144;48;364;112;152;48;168;56;72;24;374;112;152;48;172;56;72;24;180;56;76;24;84;28;36;12;380;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6;762;224;304;96;344;112;144;48;364;112;152;48;168;56;72;24;374;112;152;48;172;56;72;24;180;56;76;24;84;28;36;12;378;112;152;48;172;56;72;24;182;56;76;24;84;28;36;12;186;56;76;24;86;28;36;12;90;28;38;12;42;14;18;6]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;48;0;16;0;24;0;8;0;24;0;8;0;12;0;4;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0];[1456;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;724;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1450;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1456;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;724;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1450;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1456;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;724;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1450;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1456;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;724;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1450;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24];[1456;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;724;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1450;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1456;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;724;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1450;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1456;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;724;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1450;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1456;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;724;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24;1450;416;648;192;708;208;320;96;718;208;324;96;352;104;160;48;722;208;324;96;354;104;160;48;358;104;162;48;176;52;80;24]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0;24;0;8;0;12;0;4;0;12;0;4;0;6;0;2;0];[2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104];[2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104;2744;848;1332;416;1362;424;664;208;1368;424;666;208;680;212;332;104;2738;848;1332;416;1362;424;664;208;1366;424;666;208;680;212;332;104]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0;12;0;4;0;6;0;2;0];[5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436];[5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436;5356;1752;2658;872;2674;876;1328;436;5350;1752;2658;872;2672;876;1328;436]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0;6;0;2;0];[10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764];[10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764;10646;3532;5314;1764;10640;3532;5312;1764]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076];[21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076;21264;7080;21248;7076]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324];[56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324;56674;28326;56668;28324]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992];[169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992;169998;84994;169992;84992]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984];[509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984;509982;254986;509976;254984]];[[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0];[4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0;4;0;2;0];[1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960];[1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960;1529934;764962;1529928;764960]]] : list (list (list Z)))).
    exists tab.
    split.
    + apply game_check2__cf_early_return. vm_compute. reflexivity.
    + split.
      * apply game_check3__cf_early_return. vm_compute. reflexivity.
      * apply game_check2__cf_early_return. vm_compute. reflexivity.
Qed.
Lemma game_krylov_two_certificate__cf_early_return :
  let n := 2 in
  let accept := fun e a b => forallb (fun r =>
    Z.leb ((a / 2 ^ r) mod 2) ((b / 2 ^ (r + 1)) mod 2) &&
    (negb (Z.eqb ((a / 2 ^ r) mod 2) ((b / 2 ^ (r + 1)) mod 2)) ||
      Z.leb (n - 1 - e) (r + 1))) (Zrange 0 (n - 1)) in
  let next := fun e a b =>
    (fix scan (k : nat) : Z := match k with
      | O => 0
      | S j => let v := scan j in
        if Z.eqb v (Z.of_nat j) &&
          Z.eqb ((a / 2 ^ (n - 2 - Z.of_nat j)) mod 2)
            ((b / 2 ^ (n - 1 - Z.of_nat j)) mod 2)
        then v + 1 else v
      end) (Z.to_nat e) in
  let edges := map (fun e => map (fun a =>
    map (fun b => (next e a b, b)) (filter (accept e a) (Zrange 0 (2 ^ n))))
    (Zrange 0 (2 ^ n))) (Zrange 0 n) in
  let step := fun (v : list (list Z)) e a =>
    fold_right (fun edge acc => Znth (snd edge) (Znth (fst edge) v []) 0 + acc)
      0 (Znth a (Znth e edges []) []) in
  exists tab : list (list (list Z)),
    (forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
      Znth a (Znth e (Znth 0 tab []) []) 0 - 1 = 0) /\
    (forall k, 0 <= k < 2 ->
      forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
        Znth a (Znth e (Znth (k + 1) tab []) []) 0 -
        step (Znth k tab []) e a = 0) /\
    (forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
      Znth a (Znth e (Znth 2 tab []) []) 0 - 3 * Znth a (Znth e (Znth 1 tab []) []) 0 = 0).
Proof.
  intros n accept next edges step.
  pose (tab := ([[[1;1;1;1];[1;1;1;1]];[[4;2;4;2];[4;2;4;2]];[[12;6;12;6];[12;6;12;6]]] : list (list (list Z)))).
  exists tab.
  split.
  - apply game_check2__cf_early_return. vm_compute. reflexivity.
  - split.
    + apply game_check3__cf_early_return. vm_compute. reflexivity.
    + apply game_check2__cf_early_return. vm_compute. reflexivity.
Qed.
Lemma game_count_linear_representation__cf_early_return : forall n,
  3 <= n <= 8 -> forall width, 0 < width ->
  game_count n (width + 11) - 4 * game_count n (width + 10) + 3 * game_count n (width + 9) = 0.
Proof.
  intros n Hn width Hw.

  set (accept := fun e a b : Z => forallb (fun r =>
    Z.leb ((a / 2 ^ r) mod 2) ((b / 2 ^ (r + 1)) mod 2) &&
    (negb (Z.eqb ((a / 2 ^ r) mod 2) ((b / 2 ^ (r + 1)) mod 2)) ||
      Z.leb (n - 1 - e) (r + 1))) (Zrange 0 (n - 1))).
  set (next := fun e a b : Z =>
    (fix scan (k : nat) : Z := match k with
      | O => 0
      | S j => let v := scan j in
        if Z.eqb v (Z.of_nat j) &&
          Z.eqb ((a / 2 ^ (n - 2 - Z.of_nat j)) mod 2)
            ((b / 2 ^ (n - 1 - Z.of_nat j)) mod 2)
        then v + 1 else v
      end) (Z.to_nat e)).
  set (edges := map (fun e => map (fun a =>
    map (fun b => (next e a b, b)) (filter (accept e a) (Zrange 0 (2 ^ n))))
    (Zrange 0 (2 ^ n))) (Zrange 0 n)).
  set (step := fun (v : list (list Z)) e a =>
    fold_right (fun edge acc => Znth (snd edge) (Znth (fst edge) v []) 0 + acc)
      0 (Znth a (Znth e edges []) [])).
  pose proof (game_krylov_certificate__cf_early_return n Hn) as Hcert.

  change (exists tab : list (list (list Z)),
    (forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
      Znth a (Znth e (Znth 0 tab []) []) 0 - 1 = 0) /\
    (forall k, 0 <= k < 11 ->
      forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
        Znth a (Znth e (Znth (k + 1) tab []) []) 0 - step (Znth k tab []) e a = 0) /\
    (forall e a, 0 <= e < n -> 0 <= a < 2 ^ n -> Znth a (Znth e (Znth 11 tab []) []) 0 - 4 * Znth a (Znth e (Znth 10 tab []) []) 0 + 3 * Znth a (Znth e (Znth 9 tab []) []) 0 = 0)) in Hcert.
  destruct Hcert as [tab [Hbase [Hrows Hrel]]].

  assert (Haccept : forall e a b, 0 <= e < n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n ->
    (accept e a b = true <-> game_column_order n a e b (n - 1))).
  { intros e a b He Ha Hb. apply game_accept_correct__cf_early_return. }
  assert (Hnext : forall e a b, 0 <= e < n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n ->
    accept e a b = true -> game_transition n a e b (next e a b)).
  { intros e a b He Ha Hb Hab. apply game_scan_transition__cf_early_return; [lia|].
    apply game_accept_correct__cf_early_return. exact Hab. }
  assert (Hstep : forall v e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
    step v e a = Sum.sum (fun b => 0 <= b < 2 ^ n) (fun b =>
      if accept e a b then Znth b (Znth (next e a b) v []) 0 else 0)).
  { intros v e a He Ha. symmetry. apply game_cached_successor_sum__cf_early_return; assumption. }

  pose proof (game_table_representation__cf_early_return n 11 tab accept next step
    ltac:(lia) Haccept Hnext Hstep Hbase Hrows) as Hrepr.
  pose proof (Hrepr 11%nat ltac:(lia) width Hw) as H11.
  pose proof (Hrepr 10%nat ltac:(lia) width Hw) as H10.
  pose proof (Hrepr 9%nat ltac:(lia) width Hw) as H9.
  change (Z.of_nat 11%nat) with 11 in H11.
  change (Z.of_nat 10%nat) with 10 in H10.
  change (Z.of_nat 9%nat) with 9 in H9.
  rewrite H11, H10, H9. apply game_weighted_three_zero__cf_early_return. exact Hrel.
Qed.
Lemma game_count_two_geometric_step__cf_early_return : forall w,
  2 <= w -> game_count 2 (w + 1) = 3 * game_count 2 w.
Proof.
  intros w Hw. set (n := 2).

  set (accept := fun e a b : Z => forallb (fun r =>
    Z.leb ((a / 2 ^ r) mod 2) ((b / 2 ^ (r + 1)) mod 2) &&
    (negb (Z.eqb ((a / 2 ^ r) mod 2) ((b / 2 ^ (r + 1)) mod 2)) ||
      Z.leb (n - 1 - e) (r + 1))) (Zrange 0 (n - 1))).
  set (next := fun e a b : Z =>
    (fix scan (k : nat) : Z := match k with
      | O => 0
      | S j => let v := scan j in
        if Z.eqb v (Z.of_nat j) &&
          Z.eqb ((a / 2 ^ (n - 2 - Z.of_nat j)) mod 2)
            ((b / 2 ^ (n - 1 - Z.of_nat j)) mod 2)
        then v + 1 else v
      end) (Z.to_nat e)).
  set (edges := map (fun e => map (fun a =>
    map (fun b => (next e a b, b)) (filter (accept e a) (Zrange 0 (2 ^ n))))
    (Zrange 0 (2 ^ n))) (Zrange 0 n)).
  set (step := fun (v : list (list Z)) e a =>
    fold_right (fun edge acc => Znth (snd edge) (Znth (fst edge) v []) 0 + acc)
      0 (Znth a (Znth e edges []) [])).
  pose proof game_krylov_two_certificate__cf_early_return as Hcert.

  change (exists tab : list (list (list Z)),
    (forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
      Znth a (Znth e (Znth 0 tab []) []) 0 - 1 = 0) /\
    (forall k, 0 <= k < 2 ->
      forall e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
        Znth a (Znth e (Znth (k + 1) tab []) []) 0 - step (Znth k tab []) e a = 0) /\
    (forall e a, 0 <= e < n -> 0 <= a < 2 ^ n -> Znth a (Znth e (Znth 2 tab []) []) 0 - 3 * Znth a (Znth e (Znth 1 tab []) []) 0 = 0)) in Hcert.
  destruct Hcert as [tab [Hbase [Hrows Hrel]]].

  assert (Haccept : forall e a b, 0 <= e < n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n ->
    (accept e a b = true <-> game_column_order n a e b (n - 1))).
  { intros e a b He Ha Hb. apply game_accept_correct__cf_early_return. }
  assert (Hnext : forall e a b, 0 <= e < n -> 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n ->
    accept e a b = true -> game_transition n a e b (next e a b)).
  { intros e a b He Ha Hb Hab. apply game_scan_transition__cf_early_return; [lia|].
    apply game_accept_correct__cf_early_return. exact Hab. }
  assert (Hstep : forall v e a, 0 <= e < n -> 0 <= a < 2 ^ n ->
    step v e a = Sum.sum (fun b => 0 <= b < 2 ^ n) (fun b =>
      if accept e a b then Znth b (Znth (next e a b) v []) 0 else 0)).
  { intros v e a He Ha. symmetry. apply game_cached_successor_sum__cf_early_return; assumption. }

  pose proof (game_table_representation__cf_early_return n 2 tab accept next step
    ltac:(unfold n; lia) Haccept Hnext Hstep Hbase Hrows) as Hrepr.
  pose proof (Hrepr 2%nat ltac:(lia) (w - 1) ltac:(lia)) as H2.
  pose proof (Hrepr 1%nat ltac:(lia) (w - 1) ltac:(lia)) as H1.
  change (Z.of_nat 2%nat) with 2 in H2.
  change (Z.of_nat 1%nat) with 1 in H1.
  replace (w - 1 + 2) with (w + 1) in H2 by lia.
  replace (w - 1 + 1) with w in H1 by lia.
  change (game_count n (w + 1) = 3 * game_count n w).
  assert (Hz : game_count n (w + 1) - 3 * game_count n w = 0).
  { rewrite H2, H1. apply game_weighted_two_zero__cf_early_return. exact Hrel. }
  lia.
Qed.
Lemma game_count_second_order__cf_early_return : forall n w,
  2 <= n <= 8 -> 2 <= w -> (n = 2 \/ 10 <= w) ->
  game_count n (w + 2) - 4 * game_count n (w + 1) + 3 * game_count n w = 0.
Proof.
  intros n w Hn Hw Hchoice. destruct (Z.eq_dec n 2) as [->|Hne].
  - pose proof (game_count_two_geometric_step__cf_early_return w Hw) as H1.
    pose proof (game_count_two_geometric_step__cf_early_return (w+1) ltac:(lia)) as H2.
    replace (w + 1 + 1) with (w + 2) in H2 by lia. lia.
  - assert (Hten : 10 <= w) by tauto.
    pose proof (game_count_linear_representation__cf_early_return n ltac:(lia) (w - 9) ltac:(lia)) as H.
    replace (w - 9 + 11) with (w + 2) in H by lia.
    replace (w - 9 + 10) with (w + 1) in H by lia.
    replace (w - 9 + 9) with w in H by lia. exact H.
Qed.
Lemma game_streak_geometric_tail__cf_early_return : forall n width,
  2 <= n <= 8 -> game_streak n width (n * 2 ^ n) ->
  forall r, 0 <= r -> game_count n (width + r) mod 1000000007 =
    (game_count n width * 3 ^ r) mod 1000000007.
Proof.
  intros n width Hn [Hbounds Hzeros] r Hr.
  assert (Hpow : 4 <= 2 ^ n).
  { change (2 ^ 2 <= 2 ^ n). apply Z.pow_le_mono_r; lia. }
  assert (Hwidth : 9 <= width) by nia.
  assert (Hchoice : n = 2 \/ 10 <= width - 1).
  { destruct (Z.eq_dec n 2) as [Heq|Hne]; [left; exact Heq|right; nia]. }
  assert (Hlast : game_count n width mod 1000000007 =
    (3 * game_count n (width - 1)) mod 1000000007).
  { specialize (Hzeros (width - 1) ltac:(nia)).
    replace (width - 1 + 1) with width in Hzeros by lia. exact Hzeros. }
  apply (game_geometric_from_second_order__cf_early_return (game_count n) width
    1000000007 ltac:(lia)); [|exact Hlast|exact Hr].
  intros w Hw. apply game_count_second_order__cf_early_return; [exact Hn|lia|].
  destruct Hchoice; [left; assumption|right; lia].
Qed.
Lemma game_early_return_value__cf_early_return : forall n final width total retval,
  2 <= n <= 8 -> width <= final ->
  game_streak n width (n * 2 ^ n) ->
  total = game_count n width mod 1000000007 ->
  retval = game_power 3 (final - width) ->
  (total * retval) mod 1000000007 = game_count n final mod 1000000007.
Proof.
  intros n final width total retval Hn Hwidth Hstreak Htotal Hretval.
  pose proof (game_streak_geometric_tail__cf_early_return n width Hn Hstreak
    (final - width) ltac:(lia)) as Htail.
  replace (width + (final - width)) with final in Htail by lia.
  rewrite Htotal, Hretval. unfold game_power.
  rewrite Z.mul_mod_idemp_l, Z.mul_mod_idemp_r by lia. symmetry. exact Htail.
Qed.
Lemma game_rem_mod__cf_early_return : forall x, 0 <= x ->
  Z.rem x 1000000007 = x mod 1000000007.
Proof. intros. apply Zrem_Zmod_pos; lia. Qed.
Lemma game_count_nonneg__cf_early_return : forall n m,
  0 <= game_count n m.
Proof.
  intros n m. unfold game_count. apply Sum.sum_nonneg. intros board Hboard. lia.
Qed.
Lemma game_count_rem_mod__cf_early_return : forall n m,
  Z.rem (game_count n m) 1000000007 = game_count n m mod 1000000007.
Proof.
  intros n m. apply game_rem_mod__cf_early_return. apply game_count_nonneg__cf_early_return.
Qed.
Lemma game_count_nonneg__cf_ordinary_results : forall n m, 0 <= game_count n m.
Proof.
  intros n m. unfold game_count. apply sum_nonneg. intros; lia.
Qed.
Lemma game_card_length__cf_ordinary_results :
  forall (A : Type) (P : A -> Prop) (FP : Finite P),
  @Sum.sum A P FP (fun _ => 1) = Z.of_nat (length (@enum A P FP)).
Proof.
  intros A P FP. unfold Sum.sum.
  induction (@enum A P FP) as [|x xs IH]; [reflexivity|].
  change (1 + fold_right (fun (_ : A) acc => 1 + acc) 0 xs = Z.of_nat (S (length xs))).
  rewrite Nat2Z.inj_succ, IH. lia.
Qed.
Lemma game_card_equiv__cf_ordinary_results :
  forall (A : Type) (P Q : A -> Prop) (FP : Finite P) (FQ : Finite Q),
  (forall x, P x <-> Q x) ->
  @Sum.sum A P FP (fun _ => 1) = @Sum.sum A Q FQ (fun _ => 1).
Proof.
  intros A P Q FP FQ Hiff.
  rewrite !game_card_length__cf_ordinary_results.
  f_equal. apply Permutation_length, NoDup_Permutation.
  - apply enum_nodup.
  - apply enum_nodup.
  - intros x. rewrite <- !enum_ok. apply Hiff.
Qed.
Lemma game_all_lists_length__cf_ordinary_results :
  forall (A : Type) (k : nat) (l : list A),
  length (all_lists k l) = Nat.pow (length l) k.
Proof.
  intros A k. induction k as [|k IH]; intros l; simpl; [reflexivity|].
  assert (Hflat : forall xs : list A,
    length (flat_map (fun x => map (cons x) (all_lists k l)) xs) =
    (length xs * length (all_lists k l))%nat).
  { induction xs; simpl; [reflexivity|]. rewrite length_app, length_map, IHxs. lia. }
  rewrite Hflat, IH. reflexivity.
Qed.
Lemma game_card_lists__cf_ordinary_results :
  forall (A : Type) (P : A -> Prop) (FP : Finite P) n,
  0 <= n ->
  @Sum.sum (list A) (fun l => Zlength l = n /\ Forall P l)
    (@Finite_bounded_lists A n P FP) (fun _ => 1) =
  (@Sum.sum A P FP (fun _ => 1)) ^ n.
Proof.
  intros A P FP n Hn.
  rewrite !game_card_length__cf_ordinary_results.
  change (Z.of_nat (length (if n <? 0 then [] else all_lists (Z.to_nat n) (@enum A P FP))) =
    Z.of_nat (length (@enum A P FP)) ^ n).
  rewrite (proj2 (Z.ltb_ge n 0) Hn), game_all_lists_length__cf_ordinary_results.
  rewrite Nat2Z.inj_pow. rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma game_path_transpose__cf_ordinary_results :
  forall n m u p v,
  valid_vpath (game_grid n m) u p v ->
  valid_vpath (game_grid m n) (snd u, fst u)
    (map (fun c => (snd c, fst c)) p) (snd v, fst v).
Proof.
  intros n m. apply valid_vpath_ind_1n.
  - intros v. simpl. apply valid_vpath_empty.
  - intros u v p w [edge Hstep] Hp IH. simpl.
    eapply valid_vpath_cons; [|exact IH].
    exists ((snd u, fst u), (snd v, fst v)).
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    destruct Hstep as [_ [_ [Hedge [Hu Hv]]]].
    unfold gstep_aux, game_grid in *. simpl in *.
    split; [reflexivity|]. split; [reflexivity|].
    split.
    + destruct Hedge as [[Hr Hc]|[Hr Hc]].
      * right. split; assumption.
      * left. split; assumption.
    + change ((0 <= snd u < m /\ 0 <= fst u < n) /\
        (0 <= snd v < m /\ 0 <= fst v < n)).
      change (0 <= fst u < n /\ 0 <= snd u < m) in Hu.
      change (0 <= fst v < n /\ 0 <= snd v < m) in Hv.
      tauto.
Qed.
Lemma game_single_dimension_ordered__cf_ordinary_results :
  forall n m board, n = 1 \/ m = 1 -> game_ordered_paths n m board.
Proof.
  intros n m board Hdim p q Hp Hq Hlex.
  assert (Heq : p = q).
  { destruct Hdim as [-> | ->].
    - exact (game_same_row_path_unique__cf_distribution 1 m (0,0) p (0,m-1) Hp q Hq eq_refl).
    - pose proof (game_path_transpose__cf_ordinary_results n 1 _ _ _ Hp) as Hp'.
      pose proof (game_path_transpose__cf_ordinary_results n 1 _ _ _ Hq) as Hq'.
      assert (Heq : map (fun c : Z*Z => (snd c, fst c)) p =
        map (fun c : Z*Z => (snd c, fst c)) q).
      { exact (game_same_row_path_unique__cf_distribution 1 n (0,0) _ (0,n-1) Hp' _ Hq' eq_refl). }
      apply (f_equal (map (fun c : Z*Z => (snd c, fst c)))) in Heq.
      assert (Hinv : forall l : list (Z*Z),
        map (fun c : Z*Z => (snd c, fst c))
          (map (fun c : Z*Z => (snd c, fst c)) l) = l).
      { intros l. induction l as [|[a b] l IH]; simpl; congruence. }
      rewrite !Hinv in Heq. exact Heq. }
  subst q. left. reflexivity.
Qed.
Lemma game_count_shape__cf_ordinary_results :
  forall n m, 0 <= n -> 0 <= m -> n = 1 \/ m = 1 ->
  game_count n m = (2 ^ m) ^ n.
Proof.
  intros n m Hn Hm Hdim. unfold game_count.
  transitivity (@Sum.sum (list (list Z))
    (fun board => Zlength board = n /\
      Forall (fun row => Zlength row = m /\ Forall (fun digit => 0 <= digit < 2) row) board)
    (@Finite_bounded_lists (list Z) n
      (fun row => Zlength row = m /\ Forall (fun digit => 0 <= digit < 2) row)
      (@Finite_bounded_lists Z m (fun digit => 0 <= digit < 2) (finite_Z_range 0 2)))
    (fun _ => 1)).
  - apply game_card_equiv__cf_ordinary_results. intros board.
    unfold game_filling. split; [tauto|]. intros Hshape.
    split; [exact Hshape|apply game_single_dimension_ordered__cf_ordinary_results; exact Hdim].
  - rewrite !game_card_lists__cf_ordinary_results by lia.
    reflexivity.
Qed.
Lemma game_count_one_dimensional__cf_ordinary_results :
  forall k, 1 <= k -> game_count k 1 = 2 ^ k /\ game_count 1 k = 2 ^ k.
Proof.
  intros k Hk. split.
  - rewrite game_count_shape__cf_ordinary_results by (lia || tauto). reflexivity.
  - rewrite game_count_shape__cf_ordinary_results by (lia || tauto).
    rewrite Z.pow_1_r. reflexivity.
Qed.
Lemma game_Znth_map__cf_ordinary_results :
  forall (A B : Type) (f : A -> B) l da db i,
  0 <= i < Zlength l -> Znth i (map f l) db = f (Znth i l da).
Proof.
  intros A B f l da db i Hi. unfold Znth.
  rewrite (nth_indep (map f l) db (f da)) by
    (rewrite length_map; rewrite Zlength_correct in Hi; lia).
  apply map_nth.
Qed.
Lemma game_Zlength_map__cf_ordinary_results :
  forall (A B : Type) (f : A -> B) l, Zlength (map f l) = Zlength l.
Proof. intros. rewrite !Zlength_correct, length_map. reflexivity. Qed.
Lemma game_Zrange_shape__cf_ordinary_results :
  forall m, 0 <= m -> Zlength (Zrange 0 m) = m /\
    forall i, 0 <= i < m -> Znth i (Zrange 0 m) 0 = i.
Proof.
  assert (Haux : forall k low,
    Zlength (Zrange_aux low k) = Z.of_nat k /\
    forall i, 0 <= i < Z.of_nat k -> Znth i (Zrange_aux low k) 0 = low + i).
  { induction k as [|k IH]; intros low.
    - simpl. split; [reflexivity|intros; lia].
    - simpl Zrange_aux. rewrite Zlength_cons, Nat2Z.inj_succ.
      destruct (IH (low + 1)) as [Hlen Hnth]. split; [lia|].
      intros i Hi. destruct (Z.eq_dec i 0) as [-> | Hi0].
      + rewrite Znth0_cons. lia.
      + rewrite Znth_cons by lia. rewrite Hnth by lia. lia. }
  intros m Hm. unfold Zrange. rewrite Z.sub_0_r.
  destruct (Haux (Z.to_nat m) 0) as [Hlen Hnth].
  rewrite Z2Nat.id in * by lia. split; [exact Hlen|].
  intros i Hi. specialize (Hnth i Hi). lia.
Qed.
Lemma game_transposed_shape__cf_ordinary_results :
  forall n m board,
  0 <= n -> 0 <= m ->
  Zlength board = n ->
  Forall (fun row => Zlength row = m /\ Forall (fun d => 0 <= d < 2) row) board ->
  let trans := map (fun j => map (fun row => 1 - Znth j row 0) board) (Zrange 0 m) in
  Zlength trans = m /\
  Forall (fun row => Zlength row = n /\ Forall (fun d => 0 <= d < 2) row) trans /\
  forall i j, 0 <= i < n -> 0 <= j < m ->
    Znth i (Znth j trans []) 0 = 1 - Znth j (Znth i board []) 0.
Proof.
  intros n m board Hn Hm Hlen Hrows trans.
  destruct (game_Zrange_shape__cf_ordinary_results m Hm) as [Hr Hnth].
  split.
  - unfold trans. rewrite game_Zlength_map__cf_ordinary_results. exact Hr.
  - split.
    + unfold trans. apply Forall_forall. intros row Hin.
      apply in_map_iff in Hin as [j [<- Hj]]. rewrite <- In_Zrange in Hj.
      split.
      * rewrite game_Zlength_map__cf_ordinary_results. exact Hlen.
      * apply Forall_forall. intros d Hd.
        apply in_map_iff in Hd as [line [<- Hline]].
        apply Forall_forall with (x:=line) in Hrows; [|exact Hline].
        destruct Hrows as [Hlinelen Hbits].
        pose proof (Forall_Znth_Zlength _ _ 0 j Hbits ltac:(lia)) as Hbit.
        change (0 <= Znth j line 0 < 2) in Hbit.
        change (0 <= 1 - Znth j line 0 < 2). lia.
    + intros i j Hi Hj. unfold trans.
      rewrite game_Znth_map__cf_ordinary_results with (da:=0) by lia.
      rewrite Hnth by lia.
      rewrite game_Znth_map__cf_ordinary_results with (da:=[]) by lia.
      reflexivity.
Qed.
Lemma game_transpose_involution__cf_ordinary_results :
  forall n m board, 0 <= n -> 0 <= m -> Zlength board = n ->
  Forall (fun row => Zlength row = m /\ Forall (fun d => 0 <= d < 2) row) board ->
  map (fun i => map (fun row => 1 - Znth i row 0)
    (map (fun j => map (fun row => 1 - Znth j row 0) board) (Zrange 0 m)))
    (Zrange 0 n) = board.
Proof.
  intros n m board Hn Hm Hlen Hrows.
  pose proof (game_transposed_shape__cf_ordinary_results n m board Hn Hm Hlen Hrows)
    as [Htlen [Htrows Htcell]].
  pose proof (game_transposed_shape__cf_ordinary_results m n _ Hm Hn Htlen Htrows)
    as [Httlen [Httrows Httcell]].
  apply (proj2 (list_eq_ext _ _ [])). split; [lia|].
  intros i Hi. rewrite Httlen in Hi.
  pose proof (Forall_Znth_Zlength _ _ [] i Hrows ltac:(lia)) as [Hrow Hbits].
  pose proof (Forall_Znth_Zlength _ _ [] i Httrows ltac:(lia)) as [Httrow Httbits].
  apply (proj2 (list_eq_ext _ _ 0)). split; [lia|].
  intros j Hj. rewrite Httrow in Hj.
  rewrite Httcell by lia. rewrite Htcell by lia. lia.
Qed.
Lemma game_lex_complement__cf_ordinary_results :
  forall a b c, game_lex_lt a b ->
  game_lex_lt (map (fun x => c - x) b) (map (fun x => c - x) a).
Proof.
  induction a as [|x a IH]; intros b c Hlex.
  - destruct Hlex as [_ [k [Hk _]]]. rewrite Zlength_nil in Hk. lia.
  - destruct b as [|y b].
    + destruct Hlex as [Hlen _]. rewrite Zlength_cons, Zlength_nil in Hlen.
      pose proof (Zlength_nonneg a). lia.
    + apply game_lex_cons__cf_distribution in Hlex as [Hlen [Hlt|[Heq Htail]]];
        simpl; apply game_lex_cons__cf_distribution; split;
        try (rewrite !game_Zlength_map__cf_ordinary_results; lia).
      * left. lia.
      * right. split; [lia|apply IH; exact Htail].
Qed.
Lemma game_moves_transpose__cf_ordinary_results :
  forall n m u p v, valid_vpath (game_grid n m) u p v ->
  game_moves (map (fun c => (snd c, fst c)) p) =
    map (fun x => 150 - x) (game_moves p).
Proof.
  intros n m. apply valid_vpath_ind_1n.
  - intros v. reflexivity.
  - intros u v p w [edge Hstep] Hp IH.
    destruct (valid_vpath_start _ _ _ _ Hp) as [tail ->].
    change ((if Z.eq_dec (snd u) (snd v) then 82 else 68) ::
      game_moves (map (fun c : Z*Z => (snd c, fst c)) (v :: tail)) =
      (150 - (if Z.eq_dec (fst u) (fst v) then 82 else 68)) ::
      map (fun x => 150 - x) (game_moves (v :: tail))).
    rewrite IH. f_equal.
    change (gstep_aux (game_grid n m) edge u v) in Hstep.
    destruct Hstep as [_ [_ [Hedge _]]].
    change ((fst v = fst u /\ snd v = snd u + 1) \/
      (fst v = fst u + 1 /\ snd v = snd u)) in Hedge.
    destruct (Z.eq_dec (snd u) (snd v));
    destruct (Z.eq_dec (fst u) (fst v)); destruct Hedge as [[? ?]|[? ?]]; simpl; lia.
Qed.
Lemma game_digits_transpose__cf_ordinary_results :
  forall n m board p,
  0 <= n -> 0 <= m -> Zlength board = n ->
  Forall (fun row => Zlength row = m /\ Forall (fun d => 0 <= d < 2) row) board ->
  Forall (fun cell => 0 <= fst cell < n /\ 0 <= snd cell < m) p ->
  game_digits (map (fun j => map (fun row => 1 - Znth j row 0) board) (Zrange 0 m))
    (map (fun c => (snd c, fst c)) p) = map (fun x => 1 - x) (game_digits board p).
Proof.
  intros n m board p Hn Hm Hlen Hrows Hp.
  pose proof (game_transposed_shape__cf_ordinary_results n m board Hn Hm Hlen Hrows)
    as [_ [_ Hcell]].
  unfold game_digits. rewrite !map_map. apply map_ext_in.
  intros [i j] Hij. apply Forall_forall with (x:=(i,j)) in Hp; [|exact Hij].
  simpl in *. apply Hcell; tauto.
Qed.
Lemma game_transposed_filling__cf_ordinary_results :
  forall n m board, 1 <= n -> 1 <= m -> game_filling n m board ->
  game_filling m n
    (map (fun j => map (fun row => 1 - Znth j row 0) board) (Zrange 0 m)).
Proof.
  intros n m board Hn Hm [[Hlen Hrows] Horder].
  pose proof (game_transposed_shape__cf_ordinary_results n m board ltac:(lia) ltac:(lia) Hlen Hrows)
    as [Htlen [Htrows Hcell]].
  split; [split; assumption|].
  intros p q Hp Hq Hlex.
  pose proof (game_path_transpose__cf_ordinary_results m n _ _ _ Hp) as Hp'.
  pose proof (game_path_transpose__cf_ordinary_results m n _ _ _ Hq) as Hq'.
  simpl in Hp', Hq'.
  pose proof (game_moves_transpose__cf_ordinary_results m n _ _ _ Hp) as Hmp.
  pose proof (game_moves_transpose__cf_ordinary_results m n _ _ _ Hq) as Hmq.
  pose proof (game_lex_complement__cf_ordinary_results _ _ 150 Hlex) as Hlex'.
  rewrite <- Hmp, <- Hmq in Hlex'.
  specialize (Horder _ _ Hq' Hp' Hlex').
  assert (Hpp : Forall (fun cell => 0 <= fst cell < n /\ 0 <= snd cell < m)
    (map (fun c : Z*Z => (snd c, fst c)) p)).
  { eapply game_path_vertices_valid__cf_distribution; [exact Hp'|simpl; lia]. }
  assert (Hqq : Forall (fun cell => 0 <= fst cell < n /\ 0 <= snd cell < m)
    (map (fun c : Z*Z => (snd c, fst c)) q)).
  { eapply game_path_vertices_valid__cf_distribution; [exact Hq'|simpl; lia]. }
  pose proof (game_digits_transpose__cf_ordinary_results n m board _ ltac:(lia) ltac:(lia) Hlen Hrows Hpp) as Hdp.
  pose proof (game_digits_transpose__cf_ordinary_results n m board _ ltac:(lia) ltac:(lia) Hlen Hrows Hqq) as Hdq.
  assert (Hinv : forall l : list (Z*Z),
    map (fun c : Z*Z => (snd c, fst c)) (map (fun c : Z*Z => (snd c, fst c)) l) = l).
  { intros l. induction l as [|[a b] l IH]; simpl; congruence. }
  rewrite Hinv in Hdp, Hdq.
  destruct Horder as [Heq|Hlt].
  - left. rewrite Hdp, Hdq, Heq. reflexivity.
  - right. rewrite Hdp, Hdq. apply game_lex_complement__cf_ordinary_results. exact Hlt.
Qed.
Lemma game_card_injection__cf_ordinary_results :
  forall (A B : Type) (P : A -> Prop) (Q : B -> Prop)
    (FP : Finite P) (FQ : Finite Q) (f : A -> B),
  (forall x, P x -> Q (f x)) ->
  (forall x y, P x -> P y -> f x = f y -> x = y) ->
  @Sum.sum A P FP (fun _ => 1) <= @Sum.sum B Q FQ (fun _ => 1).
Proof.
  intros A B P Q FP FQ f Hpres Hinj.
  rewrite !game_card_length__cf_ordinary_results.
  apply Nat2Z.inj_le.
  rewrite <- (length_map f (@enum A P FP)).
  apply NoDup_incl_length.
  - apply Injective_map_NoDup_in; [|apply enum_nodup].
    intros x y Hx Hy Heq. apply Hinj; try assumption; apply enum_ok; assumption.
  - intros y Hy. apply in_map_iff in Hy as [x [<- Hx]].
    apply enum_ok, Hpres, enum_ok. exact Hx.
Qed.
Lemma game_count_transpose__cf_ordinary_results :
  forall n m, 1 <= n -> 1 <= m -> game_count n m = game_count m n.
Proof.
  assert (Hle : forall n m, 1 <= n -> 1 <= m -> game_count n m <= game_count m n).
  { intros n m Hn Hm. unfold game_count.
    eapply game_card_injection__cf_ordinary_results with
      (f:=fun board => map (fun j => map (fun row => 1 - Znth j row 0) board) (Zrange 0 m)).
    - intros board Hb. apply game_transposed_filling__cf_ordinary_results; assumption.
    - intros x y Hx Hy Heq.
      destruct Hx as [[Hxl Hxr] Hxo], Hy as [[Hyl Hyr] Hyo].
      pose proof (game_transpose_involution__cf_ordinary_results n m x ltac:(lia) ltac:(lia) Hxl Hxr) as Hx.
      pose proof (game_transpose_involution__cf_ordinary_results n m y ltac:(lia) ltac:(lia) Hyl Hyr) as Hy.
      rewrite Heq in Hx. congruence. }
  intros n m Hn Hm. pose proof (Hle n m Hn Hm). pose proof (Hle m n Hm Hn). lia.
Qed.
