From Stdlib Require Import ZArith List.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* The period after a simultaneous nonnegative delay is the genuine lcm. *)
Definition ChordMinimum (a b result : Z) : Prop :=
  min_value_of_subset Z.le (fun x : Z => 0 <= x)
    (fun x => Z.lcm (a + x) (b + x)) result.

(* Least nonnegative delay aligning the first period to a divisor. *)
Definition alignment (a d : Z) : Z := (d - a mod d) mod d.

Definition aligned_lcm (a b d : Z) : Z :=
  Z.lcm (a + alignment a d) (b + alignment a d).

(* An attainable answer bounds all divisor alignments whose smaller paired
   factor lies below the current frontier. This is a mathematical coverage
   property, independent of how the factors are visited. *)
Definition ChordDivisorsCovered (a b frontier answer : Z) : Prop :=
  (exists x, 0 <= x /\ answer = Z.lcm (a+x) (b+x)) /\
  forall d, 0 < d -> (d | Z.abs (a-b)) ->
    (d < frontier \/ Z.abs (a-b) / d < frontier) ->
    answer <= aligned_lcm a b d.

From Stdlib Require Import Lia Psatz.
From Stdlib Require Import Lia.
Lemma chord_alignment_divides__global_minimum : forall a d,
  0 < d -> (d | a + alignment a d).
Proof.
  intros a d Hd. unfold alignment.
  pose proof (Z.div_mod a d ltac:(lia)) as H1.
  pose proof (Z.div_mod (d - a mod d) d ltac:(lia)) as H2.
  exists (a / d + 1 - (d - a mod d) / d). nia.
Qed.
Lemma chord_alignment_le__global_minimum : forall a d x,
  0 < d -> 0 <= x -> (d | a+x) ->
  0 <= alignment a d /\ alignment a d <= x.
Proof.
  intros a d x Hd Hx Hdiv.
  pose proof (Z.mod_pos_bound (d-a mod d) d Hd) as Ht.
  change (0 <= alignment a d < d) in Ht.
  pose proof (chord_alignment_divides__global_minimum a d Hd) as Hdt.
  destruct Hdiv as [k Hk]. destruct Hdt as [j Hj].
  split; [lia|]. destruct (Z_le_gt_dec (alignment a d) x); [lia|].
  assert (k-j <= -1) by nia. nia.
Qed.
Lemma chord_gcd_positive__global_minimum : forall a b,
  0 < a -> 0 < Z.gcd a b.
Proof.
  intros a b Ha. pose proof (Z.gcd_nonneg a b).
  destruct (Z.eq_dec (Z.gcd a b) 0) as [Hz|Hz]; [|lia].
  apply Z.gcd_eq_0_l in Hz. lia.
Qed.
Lemma chord_lcm_product__global_minimum : forall a b,
  0 < a -> 0 < b -> Z.gcd a b * Z.lcm a b = a*b.
Proof.
  intros a b Ha Hb.
  pose proof (chord_gcd_positive__global_minimum a b Ha) as Hg.
  pose proof (Z.gcd_divide_r a b) as Hdiv.
  apply (proj2 (Z.mod_divide b (Z.gcd a b) ltac:(lia))) in Hdiv.
  apply (proj2 (Z.div_exact b (Z.gcd a b) ltac:(lia))) in Hdiv.
  pose proof (Z.div_pos b (Z.gcd a b) ltac:(lia) Hg) as Hq.
  unfold Z.lcm. rewrite Z.abs_eq by nia. nia.
Qed.
Lemma chord_aligned_dominates__global_minimum : forall a b x,
  0 < a -> 0 < b -> 0 <= x ->
  aligned_lcm a b (Z.gcd (a+x) (b+x)) <= Z.lcm (a+x) (b+x).
Proof.
  intros a b x Ha Hb Hx.
  set (g := Z.gcd (a+x) (b+x)).
  assert (Hg : 0 < g) by (unfold g; apply chord_gcd_positive__global_minimum; lia).
  assert (Hga : (g | a+x)) by (unfold g; apply Z.gcd_divide_l).
  assert (Hgb : (g | b+x)) by (unfold g; apply Z.gcd_divide_r).
  pose proof (chord_alignment_le__global_minimum a g x Hg Hx Hga) as [Ht Htx].
  set (t := alignment a g) in *.
  assert (Hgat : (g | a+t)) by (unfold t; apply chord_alignment_divides__global_minimum; exact Hg).
  assert (Hdiff : (g | b-a)).
  { replace (b-a) with ((b+x)-(a+x)) by ring. apply Z.divide_sub_r; assumption. }
  assert (Hgbt : (g | b+t)).
  { replace (b+t) with ((b-a)+(a+t)) by ring. apply Z.divide_add_r; assumption. }
  assert (HgG : (g | Z.gcd (a+t) (b+t))) by (apply Z.gcd_greatest; assumption).
  assert (HG : 0 < Z.gcd (a+t) (b+t)) by (apply chord_gcd_positive__global_minimum; lia).
  pose proof (Z.divide_pos_le g (Z.gcd (a+t) (b+t)) HG HgG) as Hle.
  pose proof (chord_lcm_product__global_minimum (a+t) (b+t) ltac:(lia) ltac:(lia)) as HPt.
  pose proof (chord_lcm_product__global_minimum (a+x) (b+x) ltac:(lia) ltac:(lia)) as HPx.
  fold g in HPx.
  pose proof (Z.lcm_nonneg (a+t) (b+t)) as HLt.
  assert (Hp : (a+t)*(b+t) <= (a+x)*(b+x)) by nia.
  assert (Hmult : g * Z.lcm (a+t) (b+t) <= Z.gcd (a+t) (b+t) * Z.lcm (a+t) (b+t)) by nia.
  unfold aligned_lcm. fold g. fold t. nia.
Qed.
Lemma chord_factor_below_frontier__global_minimum : forall n f d,
  0 < n -> 0 < f -> 0 < d -> (d|n) -> f*f > n ->
  d < f \/ n/d < f.
Proof.
  intros n f d Hn Hf Hd Hdiv Hsquare.
  apply (proj2 (Z.mod_divide n d ltac:(lia))) in Hdiv.
  apply (proj2 (Z.div_exact n d ltac:(lia))) in Hdiv.
  destruct (Z_lt_ge_dec d f); [left; lia|right].
  destruct (Z_lt_ge_dec (n/d) f); [lia|].
  assert (f*f <= d*(n/d)) by nia. nia.
Qed.
Lemma chord_coverage_minimum__global_minimum : forall a b f answer,
  0 < a -> 0 < b -> 0 < Z.abs (a-b) -> 0 < f ->
  f*f > Z.abs (a-b) -> ChordDivisorsCovered a b f answer ->
  ChordMinimum a b answer.
Proof.
  intros a b f answer Ha Hb Hdiff Hf Hsquare [[delay [Hdelay Heq]] Hcover].
  unfold ChordMinimum, min_value_of_subset, min_object_of_subset.
  exists delay. split.
  - split; [exact Hdelay|]. intros x Hx. change (0 <= x) in Hx.
    rewrite <- Heq.
    set (g := Z.gcd (a+x) (b+x)).
    assert (Hg : 0 < g) by (unfold g; apply chord_gcd_positive__global_minimum; lia).
    assert (Hga : (g | a+x)) by (unfold g; apply Z.gcd_divide_l).
    assert (Hgb : (g | b+x)) by (unfold g; apply Z.gcd_divide_r).
    assert (Hgd : (g | Z.abs (a-b))).
    { apply Z.divide_abs_r. replace (a-b) with ((a+x)-(b+x)) by ring.
      apply Z.divide_sub_r; assumption. }
    pose proof (chord_factor_below_frontier__global_minimum (Z.abs (a-b)) f g Hdiff Hf Hg Hgd Hsquare) as Hfront.
    pose proof (Hcover g Hg Hgd Hfront) as Hbound.
    pose proof (chord_aligned_dominates__global_minimum a b x Ha Hb Hx) as Hdom.
    fold g in Hdom. lia.
  - symmetry. exact Heq.
Qed.
Lemma chord_equal_minimum__global_minimum : forall b,
  0 < b -> ChordMinimum b b b.
Proof.
  intros b Hb. unfold ChordMinimum, min_value_of_subset, min_object_of_subset.
  exists 0. split.
  - split; [change (0 <= 0); lia|]. intros x Hx. change (0 <= x) in Hx.
    rewrite Z.add_0_r, !Z.lcm_diag_nonneg by lia. lia.
  - rewrite Z.add_0_r, Z.lcm_diag_nonneg by lia. reflexivity.
Qed.
Lemma chord_divisor_quotient_pair__coverage_transitions :
  forall n d : Z, 0 < n -> 0 < d -> (d | n) ->
    0 < n / d /\ d * (n / d) = n /\
    n / (n / d) = d /\ (n / d | n).
Proof.
  intros n d Hn Hd [k Hk].
  assert (Hkp : 0 < k) by nia.
  assert (Hq : n / d = k).
  { rewrite Hk, Z.div_mul by lia. reflexivity. }
  rewrite Hq.
  split; [exact Hkp |].
  split; [nia |].
  split.
  - rewrite Hk, Z.mul_comm, Z.div_mul by lia. reflexivity.
  - exists d. nia.
Qed.
Lemma chord_coverage_pair_step__coverage_transitions :
  forall a b p old new : Z,
    0 < p -> 0 < Z.abs (a-b) -> (p | Z.abs (a-b)) ->
    ChordDivisorsCovered a b p old ->
    (exists x, 0 <= x /\ new = Z.lcm (a+x) (b+x)) ->
    new <= old -> new <= aligned_lcm a b p ->
    new <= aligned_lcm a b (Z.abs (a-b) / p) ->
    ChordDivisorsCovered a b (p+1) new.
Proof.
  intros a b p old new Hp Hn Hpd [Hatt Hcov]
    Hnew Hle Hleft Hright.
  split; [exact Hnew |].
  intros d Hd Hdn [Hrange | Hrange].
  - destruct (Z_lt_ge_dec d p) as [Hlt | Hge].
    + specialize (Hcov d Hd Hdn (or_introl Hlt)). lia.
    + assert (d = p) by lia. subst d. exact Hleft.
  - destruct (Z_lt_ge_dec (Z.abs (a-b) / d) p) as [Hlt | Hge].
    + specialize (Hcov d Hd Hdn (or_intror Hlt)). lia.
    + assert (Heq : Z.abs (a-b) / d = p) by lia.
      destruct (chord_divisor_quotient_pair__coverage_transitions
        (Z.abs (a-b)) d Hn Hd Hdn) as [_ [_ [Hinv _]]].
      rewrite Heq in Hinv. rewrite <- Hinv. exact Hright.
Qed.
Lemma chord_alignment_attainable__coverage_transitions :
  forall a b d, 0 < d ->
  exists x, 0 <= x /\ aligned_lcm a b d = Z.lcm (a+x) (b+x).
Proof.
  intros a b d Hd. exists (alignment a d).
  split; [unfold alignment; pose proof (Z.mod_pos_bound (d - a mod d) d Hd); lia | reflexivity].
Qed.
Lemma chord_coverage_skip_step__coverage_transitions :
  forall a b p answer, 0 < p -> 0 < Z.abs (a-b) ->
    Z.rem (Z.abs (a-b)) p <> 0 ->
    ChordDivisorsCovered a b p answer ->
    ChordDivisorsCovered a b (p+1) answer.
Proof.
  intros a b p answer Hp Hn Hrem [Hatt Hcov].
  assert (Hnp : ~ (p | Z.abs (a-b))).
  { intros Hdiv. apply Hrem.
    rewrite Z.rem_mod_nonneg by lia.
    apply Z.mod_divide; [lia | exact Hdiv]. }
  split; [exact Hatt |].
  intros d Hd Hdiv [Hrange | Hrange].
  - apply Hcov; try assumption. left.
    destruct (Z_lt_ge_dec d p); [assumption |].
    assert (d = p) by lia. subst d. contradiction.
  - apply Hcov; try assumption. right.
    destruct (Z_lt_ge_dec (Z.abs (a-b) / d) p); [assumption |].
    assert (Heq : Z.abs (a-b) / d = p) by lia.
    destruct (chord_divisor_quotient_pair__coverage_transitions
      (Z.abs (a-b)) d Hn Hd Hdiv) as [_ [_ [_ Hpair]]].
    rewrite Heq in Hpair. contradiction.
Qed.
Lemma chord_positive_lcm_formula__candidate_lcm_result :
  forall u v : Z, 0 < u -> 0 < v ->
  0 < Z.gcd u v /\ 1 <= Z.quot u (Z.gcd u v) /\
  Z.quot u (Z.gcd u v) * v = Z.lcm u v.
Proof.
  intros u v Hu Hv.
  assert (Hg : 0 < Z.gcd u v).
  { pose proof (Z.gcd_nonneg u v).
    assert (Z.gcd u v <> 0).
    { intro Hzero. apply Z.gcd_eq_0_l in Hzero. lia. }
    lia. }
  assert (Hgu : Z.gcd u v <= u).
  { apply Z.divide_pos_le; [exact Hu | apply Z.gcd_divide_l]. }
  assert (Hq : 1 <= Z.quot u (Z.gcd u v)).
  { pose proof (Z.quot_str_pos u (Z.gcd u v) ltac:(lia)). lia. }
  split; [exact Hg | split; [exact Hq |]].
  rewrite Z.quot_div_nonneg by lia.
  unfold Z.lcm.
  rewrite <- Z.gcd_div_swap.
  symmetry. apply Z.abs_eq.
  assert (0 <= u / Z.gcd u v) by (apply Z.div_pos; lia).
  nia.
Qed.
Lemma chord_alignment_bounds__candidate_lcm_result :
  forall a d : Z, 0 <= a -> 0 < d ->
  0 <= Z.rem (d - Z.rem a d) d < d /\
  Z.rem (d - Z.rem a d) d = alignment a d.
Proof.
  intros a d Ha Hd.
  rewrite (Z.rem_mod_nonneg a d Ha Hd).
  pose proof (Z.mod_pos_bound a d Hd) as Hmod.
  rewrite Z.rem_mod_nonneg by lia.
  split; [apply Z.mod_pos_bound; exact Hd | reflexivity].
Qed.
Lemma chord_candidate_properties__candidate_lcm_result :
  forall a b d : Z,
  1 <= a -> a <= 1000000000 ->
  1 <= b -> b <= 1000000000 ->
  1 <= d -> d <= 999999999 ->
  let r := Z.rem (d - Z.rem a d) d in
  0 < Z.gcd (a+r) (b+r) /\
  1 <= Z.quot (a+r) (Z.gcd (a+r) (b+r)) * (b+r) /\
  Z.quot (a+r) (Z.gcd (a+r) (b+r)) * (b+r) < 4000000000000000000 /\
  Z.quot (a+r) (Z.gcd (a+r) (b+r)) * (b+r) = aligned_lcm a b d.
Proof.
  intros a b d Ha Hua Hb Hub Hd Hud r.
  destruct (chord_alignment_bounds__candidate_lcm_result a d ltac:(lia) ltac:(lia))
    as [Hr Heq].
  fold r in Hr, Heq.
  assert (Hu : 0 < a+r) by lia.
  assert (Hv : 0 < b+r) by lia.
  destruct (chord_positive_lcm_formula__candidate_lcm_result (a+r) (b+r) Hu Hv)
    as [Hg [Hq He]].
  assert (Hqu : Z.quot (a+r) (Z.gcd (a+r) (b+r)) <= a+r).
  { apply Z.quot_le_upper_bound; [exact Hg | nia]. }
  assert (Hprod : Z.quot (a+r) (Z.gcd (a+r) (b+r)) * (b+r) <= (a+r)*(b+r)).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  assert (Hbound : (a+r)*(b+r) <= 1999999998*1999999998).
  { apply Z.mul_le_mono_nonneg; lia. }
  split; [exact Hg | split; [nia | split; [nia |]]].
  rewrite He. unfold aligned_lcm. now rewrite Heq.
Qed.
Lemma chord_initial_lcm_formula__shortest_initial_and_call_bounds :
  forall a b : Z, 0 < a -> 0 < b ->
  0 < Z.gcd a b /\ 1 <= Z.quot a (Z.gcd a b) /\
  Z.quot a (Z.gcd a b) * b = Z.lcm a b.
Proof.
  intros a b Ha Hb.
  assert (Hg : 0 < Z.gcd a b).
  { pose proof (Z.gcd_nonneg a b).
    destruct (Z.eq_dec (Z.gcd a b) 0) as [Hz|Hz]; [|lia].
    apply Z.gcd_eq_0 in Hz. lia. }
  assert (Hga : Z.gcd a b <= a).
  { apply Z.divide_pos_le; [lia|apply Z.gcd_divide_l]. }
  assert (Hq : 1 <= Z.quot a (Z.gcd a b)).
  { apply Z.quot_le_lower_bound; nia. }
  split; [exact Hg|]. split; [exact Hq|].
  rewrite Z.quot_div_nonneg by lia.
  unfold Z.lcm. rewrite <- Z.gcd_div_swap.
  rewrite Z.abs_eq; [reflexivity|].
  rewrite <- Z.quot_div_nonneg by lia. nia.
Qed.
Lemma chord_quot_bounds__shortest_initial_and_call_bounds :
  forall a d : Z, 0 <= a -> 1 <= d ->
  0 <= Z.quot a d <= a.
Proof.
  intros a d Ha Hd. split.
  - apply Z.quot_pos; lia.
  - apply Z.quot_le_upper_bound; nia.
Qed.
Lemma chord_square_quot_bounds__shortest_initial_and_call_bounds :
  forall n d : Z, 1 <= d -> d*d <= n -> n <= 999999999 ->
  1 <= Z.quot n d <= 999999999.
Proof.
  intros n d Hd Hsq Hn.
  assert (Hdn : d <= n) by nia.
  pose proof (chord_quot_bounds__shortest_initial_and_call_bounds n d ltac:(lia) Hd).
  split; [apply Z.quot_le_lower_bound; nia|lia].
Qed.
Lemma chord_initial_coverage__shortest_initial_and_call_bounds :
  forall a b : Z, 0 < a -> 0 < b -> a <> b ->
  ChordDivisorsCovered a b 1 (Z.quot a (Z.gcd a b) * b).
Proof.
  intros a b Ha Hb Hne.
  destruct (chord_initial_lcm_formula__shortest_initial_and_call_bounds a b Ha Hb)
    as [Hg [Hq Hlc]].
  unfold ChordDivisorsCovered. split.
  - exists 0. split; [lia|]. rewrite !Z.add_0_r. exact Hlc.
  - intros d Hd Hdiv [Hlt|Hlt]; [lia|].
    assert (Habs : 0 < Z.abs (a-b)).
    { destruct (Z_le_gt_dec 0 (a-b));
      [rewrite Z.abs_eq by lia|rewrite Z.abs_neq by lia]; lia. }
    assert (Hdn : d <= Z.abs (a-b)).
    { apply Z.divide_pos_le; assumption. }
    pose proof (Z.div_str_pos (Z.abs (a-b)) d ltac:(lia)). lia.
Qed.
