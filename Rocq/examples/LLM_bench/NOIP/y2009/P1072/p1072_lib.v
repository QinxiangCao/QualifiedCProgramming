From Stdlib Require Import ZArith List Bool.
Import ListNotations.
Open Scope Z_scope.
Definition p1072_valid (a0 a1 b0 b1 x : Z) : bool :=
  (0 <? x) && (Z.gcd x a0 =? a1) && (Z.lcm x b0 =? b1).
Definition p1072_candidates (b1 : Z) : list Z :=
  map Z.of_nat (seq 1 (Z.to_nat b1)).
Definition p1072_count (a0 a1 b0 b1 : Z) : Z :=
  Z.of_nat (length (filter (p1072_valid a0 a1 b0 b1) (p1072_candidates b1))).
(* Every solution divides b1. A divisor pair has been processed iff its
   smaller member is below next_divisor. The OR prevents square duplication. *)
Definition count_processed_hankson_divisors (a0 a1 b0 b1 next_divisor : Z) : Z :=
  Z.of_nat (length (filter (fun x =>
    p1072_valid a0 a1 b0 b1 x &&
    ((x <? next_divisor) || (b1 / x <? next_divisor)))
    (p1072_candidates b1))).
Definition hankson_solution_indicator (a0 a1 b0 b1 x : Z) : Z :=
  if p1072_valid a0 a1 b0 b1 x then 1 else 0.
(* Full domain: no compatibility beyond the official divisibility promises. *)
Definition p1072_pre (a0 a1 b0 b1 : Z) : Prop :=
  1 <= a0 <= 2000000000 /\ 1 <= a1 <= 2000000000 /\
  1 <= b0 <= 2000000000 /\ 1 <= b1 <= 2000000000 /\
  a0 mod a1 = 0 /\ b1 mod b0 = 0.
Definition p1072_spec (a0 a1 b0 b1 answer : Z) : Prop :=
  answer = p1072_count a0 a1 b0 b1.
From Stdlib Require Import ZArith.Zquot.
From Stdlib Require Import ZArith.Znumtheory.
From Stdlib Require Import Lia.
From Stdlib Require Import Psatz.

Lemma p1072_pre_bounds : forall a0 a1 b0 b1,
  p1072_pre a0 a1 b0 b1 ->
  1 <= a0 /\ a0 <= 2000000000 /\
  1 <= a1 /\ a1 <= 2000000000 /\
  1 <= b0 /\ b0 <= 2000000000 /\
  1 <= b1 /\ b1 <= 2000000000 /\
  a0 mod a1 = 0 /\ b1 mod b0 = 0.
Proof.
  intros. unfold p1072_pre in H. tauto.
Qed.

Lemma p1072_pre_b0_pos : forall a0 a1 b0 b1,
  p1072_pre a0 a1 b0 b1 -> 0 < b0.
Proof.
  intros a0 a1 b0 b1 H.
  pose proof (p1072_pre_bounds a0 a1 b0 b1 H) as Hbounds.
  destruct Hbounds as (Ha0 & Ha0max & Ha1 & Ha1max & Hb0 & Hb0max & Hb1 & Hb1max & Hdiva & Hdivb).
  lia.
Qed.

Lemma p1072_pre_b1_pos : forall a0 a1 b0 b1,
  p1072_pre a0 a1 b0 b1 -> 0 < b1.
Proof.
  intros a0 a1 b0 b1 H.
  pose proof (p1072_pre_bounds a0 a1 b0 b1 H) as Hbounds.
  destruct Hbounds as (Ha0 & Ha0max & Ha1 & Ha1max & Hb0 & Hb0max & Hb1 & Hb1max & Hdiva & Hdivb).
  lia.
Qed.

Lemma p1072_pre_b1_nonneg : forall a0 a1 b0 b1,
  p1072_pre a0 a1 b0 b1 -> 0 <= b1.
Proof.
  intros; pose proof (p1072_pre_b1_pos a0 a1 b0 b1 H); lia.
Qed.

Lemma p1072_pre_b1_bound : forall a0 a1 b0 b1,
  p1072_pre a0 a1 b0 b1 -> b1 <= 2000000000.
Proof.
  intros a0 a1 b0 b1 H.
  pose proof (p1072_pre_bounds a0 a1 b0 b1 H) as Hbounds.
  destruct Hbounds as (Ha0 & Ha0max & Ha1 & Ha1max & Hb0 & Hb0max & Hb1 & Hb1max & Hdiva & Hdivb).
  lia.
Qed.

Lemma p1072_pre_b0_divides_b1 : forall a0 a1 b0 b1,
  p1072_pre a0 a1 b0 b1 -> b1 mod b0 = 0.
Proof.
  intros a0 a1 b0 b1 H.
  pose proof (p1072_pre_bounds a0 a1 b0 b1 H) as Hbounds.
  destruct Hbounds as (Ha0 & Ha0max & Ha1 & Ha1max & Hb0 & Hb0max & Hb1 & Hb1max & Hdiva & Hdivb).
  exact Hdivb.
Qed.

Lemma p1072_cand_In : forall b1 x,
  1 <= x <= b1 -> In x (p1072_candidates b1).
Proof.
  intros b1 x Hx.
  unfold p1072_candidates.
  apply in_map_iff. exists (Z.to_nat x).
  split.
  - apply Z2Nat.id; lia.
  - apply in_seq. lia.
Qed.

Lemma p1072_cand_bounds : forall b1 x,
  In x (p1072_candidates b1) -> 1 <= x <= b1.
Proof.
  intros b1 x Hx.
  unfold p1072_candidates in Hx.
  apply in_map_iff in Hx. destruct Hx as [n [Hxn Hn]].
  apply in_seq in Hn.
  split; lia.
Qed.

Lemma p1072_cand_pos : forall b1 x,
  In x (p1072_candidates b1) -> 0 < x.
Proof.
  intros. apply p1072_cand_bounds in H. lia.
Qed.

Lemma p1072_valid_divides : forall a0 a1 b0 b1 x,
  p1072_valid a0 a1 b0 b1 x = true -> b1 mod x = 0.
Proof.
  intros a0 a1 b0 b1 x Hv.
  unfold p1072_valid in Hv.
  destruct (0 <? x) eqn:Hx; simpl in Hv; try discriminate.
  destruct (Z.gcd x a0 =? a1) eqn:Hg; simpl in Hv; try discriminate.
  destruct (Z.lcm x b0 =? b1) eqn:Hl; simpl in Hv; try discriminate.
  apply Z.eqb_eq in Hl.
  rewrite <- Hl.
  destruct (Z.divide_lcm_l x b0) as [k Hk].
  rewrite Hk.
  apply Z.mod_mul; lia.
Qed.

Lemma p1072_valid_lt : forall a0 a1 b0 b1 x,
  p1072_valid a0 a1 b0 b1 x = true -> 0 < x.
Proof.
  intros a0 a1 b0 b1 x Hv.
  unfold p1072_valid in Hv.
  destruct (0 <? x) eqn:Hx; simpl in Hv; try discriminate.
  apply Z.ltb_lt in Hx. auto.
Qed.

Lemma p1072_valid_gcd : forall a0 a1 b0 b1 x,
  p1072_valid a0 a1 b0 b1 x = true -> Z.gcd x a0 = a1.
Proof.
  intros a0 a1 b0 b1 x Hv.
  unfold p1072_valid in Hv.
  destruct (0 <? x); simpl in Hv; try discriminate.
  destruct (Z.gcd x a0 =? a1) eqn:Hg; simpl in Hv; try discriminate.
  apply Z.eqb_eq in Hg. auto.
Qed.

Lemma p1072_valid_lcm : forall a0 a1 b0 b1 x,
  p1072_valid a0 a1 b0 b1 x = true -> Z.lcm x b0 = b1.
Proof.
  intros a0 a1 b0 b1 x Hv.
  unfold p1072_valid in Hv.
  destruct (0 <? x); simpl in Hv; try discriminate.
  destruct (Z.gcd x a0 =? a1); simpl in Hv; try discriminate.
  destruct (Z.lcm x b0 =? b1) eqn:Hl; simpl in Hv; try discriminate.
  apply Z.eqb_eq in Hl. auto.
Qed.

Lemma p1072_indicator_of_valid_true : forall a0 a1 b0 b1 x,
  p1072_valid a0 a1 b0 b1 x = true ->
  hankson_solution_indicator a0 a1 b0 b1 x = 1.
Proof.
  intros. unfold hankson_solution_indicator. rewrite H. reflexivity.
Qed.

Lemma p1072_indicator_of_valid_false : forall a0 a1 b0 b1 x,
  p1072_valid a0 a1 b0 b1 x = false ->
  hankson_solution_indicator a0 a1 b0 b1 x = 0.
Proof.
  intros. unfold hankson_solution_indicator. rewrite H. reflexivity.
Qed.

Lemma p1072_indicator_bounds : forall a0 a1 b0 b1 x,
  0 <= hankson_solution_indicator a0 a1 b0 b1 x <= 1.
Proof.
  intros. unfold hankson_solution_indicator.
  destruct (p1072_valid a0 a1 b0 b1 x); simpl; lia.
Qed.

Lemma p1072_div_exact_mul : forall a b,
  b <> 0 -> a mod b = 0 -> a = a / b * b.
Proof.
  intros a b Hb Hm.
  pose proof (Z.div_mod a b Hb) as Hdm.
  rewrite Hm in Hdm.
  nia.
Qed.

Lemma p1072_lcm_quot_iff : forall x b0 b1,
  0 < x -> 0 < b0 -> b1 mod b0 = 0 ->
  (x / Z.gcd x b0 = b1 / b0 <-> Z.lcm x b0 = b1).
Proof.
  intros x b0 b1 Hx Hb0 Hdiv.
  assert (Hg_ne : Z.gcd x b0 <> 0) by
    (intro Hz; apply Z.gcd_eq_0 in Hz; lia).
  assert (Hgpos : 0 < Z.gcd x b0) by
    (pose proof (Z.gcd_nonneg x b0); lia).
  assert (Hlcm_formula : Z.lcm x b0 = x / Z.gcd x b0 * b0).
  { unfold Z.lcm.
    assert (Hquot_pos : 0 < b0 / Z.gcd x b0).
    { apply Z.div_str_pos.
      split; [exact Hgpos |].
      apply Z.divide_pos_le; [exact Hb0 | apply Z.gcd_divide_r]. }
    rewrite Z.abs_eq by nia.
    rewrite Z.lcm_equiv1 by exact Hg_ne.
    symmetry.
    apply Z.lcm_equiv2.
    exact Hg_ne. }
  split; intro Hq.
  - rewrite Hlcm_formula.
    assert (Hb1 : b1 / b0 * b0 = b1) by
      (symmetry; apply p1072_div_exact_mul; [lia | exact Hdiv]).
    rewrite Hq. exact Hb1.
  - rewrite Hlcm_formula in Hq.
    assert (Hb1 : b1 / b0 * b0 = b1) by
      (symmetry; apply p1072_div_exact_mul; [lia | exact Hdiv]).
    assert (Hmul : (x / Z.gcd x b0) * b0 = (b1 / b0) * b0) by
      (rewrite Hb1; exact Hq).
    nia.
Qed.

Lemma p1072_indicator_zero_gcd : forall a0 a1 b0 b1 x g,
  g = Z.gcd x a0 -> g <> a1 -> hankson_solution_indicator a0 a1 b0 b1 x = 0.
Proof.
  intros a0 a1 b0 b1 x g Hg Hne.
  unfold hankson_solution_indicator.
  destruct (p1072_valid a0 a1 b0 b1 x) eqn:Hv; simpl.
  - exfalso. apply Hne.
    rewrite Hg.
    apply p1072_valid_gcd in Hv. exact Hv.
  - reflexivity.
Qed.

Lemma p1072_indicator_zero_quot : forall a0 a1 b0 b1 x g,
  p1072_pre a0 a1 b0 b1 -> 1 <= x -> g = Z.gcd x b0 ->
  x / g <> b1 / b0 -> hankson_solution_indicator a0 a1 b0 b1 x = 0.
Proof.
  intros a0 a1 b0 b1 x g Hpre Hx Hg Hne.
  unfold hankson_solution_indicator.
  destruct (p1072_valid a0 a1 b0 b1 x) eqn:Hv; simpl.
  - apply p1072_valid_lcm in Hv.
    assert (Hb : 0 < b0) by (pose proof (p1072_pre_b0_pos a0 a1 b0 b1 Hpre); auto).
    assert (Hdiv : b1 mod b0 = 0) by (pose proof (p1072_pre_b0_divides_b1 a0 a1 b0 b1 Hpre); auto).
    assert (Hiff := p1072_lcm_quot_iff x b0 b1 (ltac:(lia)) Hb Hdiv).
    destruct Hiff as [_ Hif].
    exfalso. apply Hne.
    rewrite Hg.
    apply Hif. auto.
  - reflexivity.
Qed.

Lemma p1072_indicator_one_tests : forall a0 a1 b0 b1 x g h,
  p1072_pre a0 a1 b0 b1 -> 1 <= x ->
  g = Z.gcd x a0 -> g = a1 ->
  h = Z.gcd x b0 -> x / h = b1 / b0 ->
  hankson_solution_indicator a0 a1 b0 b1 x = 1.
Proof.
  intros a0 a1 b0 b1 x g h Hpre Hx Hg Hga Hh Hq.
  apply p1072_indicator_of_valid_true.
  unfold p1072_valid.
  assert (Hpos : (0 <? x) = true) by (apply Z.ltb_lt; lia).
  assert (Hgb : (Z.gcd x a0 =? a1) = true) by (apply Z.eqb_eq; congruence).
  assert (Hb : 0 < b0) by (pose proof (p1072_pre_b0_pos a0 a1 b0 b1 Hpre); auto).
  assert (Hdiv : b1 mod b0 = 0) by (pose proof (p1072_pre_b0_divides_b1 a0 a1 b0 b1 Hpre); auto).
  assert (Hiff := p1072_lcm_quot_iff x b0 b1 (ltac:(lia)) Hb Hdiv).
  assert (Hl : Z.lcm x b0 = b1).
  { destruct Hiff as [Hif _]. apply Hif. rewrite <- Hh. auto. }
  assert (Hlbool : (Z.lcm x b0 =? b1) = true) by (apply Z.eqb_eq; auto).
  rewrite Hpos, Hgb, Hlbool. reflexivity.
Qed.

Lemma p1072_candidates_nodup : forall b1, NoDup (p1072_candidates b1).
Proof.
  intros. unfold p1072_candidates.
  assert (Hseq : NoDup (seq 1 (Z.to_nat b1))) by apply seq_NoDup.
  induction Hseq as [|n l Hnotin Hnod IH].
  - constructor.
  - simpl. constructor.
    + intro Hin.
      apply in_map_iff in Hin. destruct Hin as [m [Hmn Hm]].
      apply Nat2Z.inj in Hmn. subst. auto.
    + apply IH.
Qed.

Lemma p1072_length_filter_ext : forall (l : list Z) f g,
  (forall x, In x l -> f x = g x) ->
  length (filter f l) = length (filter g l).
Proof.
  induction l as [|a l IH]; intros f g H.
  - reflexivity.
  - simpl.
    assert (Ha := H a (or_introl eq_refl)).
    rewrite Ha.
    destruct (g a).
    + simpl. rewrite (IH f g); [reflexivity |
        intros y Hy; apply H; exact (or_intror Hy)].
    + simpl. rewrite (IH f g); [reflexivity |
        intros y Hy; apply H; exact (or_intror Hy)].
Qed.

Lemma p1072_filter_length_le : forall (l : list Z) f,
  (length (filter f l) <= length l)%nat.
Proof.
  induction l as [|a l IH]; intros f.
  - simpl. lia.
  - simpl. specialize (IH f). destruct (f a); simpl; lia.
Qed.

Lemma p1072_partner_eq : forall b1 divisor x,
  0 <= b1 -> 0 < divisor -> 0 < x ->
  b1 mod divisor = 0 -> b1 mod x = 0 ->
  b1 / divisor <> divisor -> b1 / x = divisor ->
  x = b1 / divisor.
Proof.
  intros b1 divisor x Hb1 Hd Hx Hdivd Hdivx Hneq Hqx.
  assert (Hb : b1 = (b1 / divisor) * divisor).
  { apply p1072_div_exact_mul; [lia | exact Hdivd]. }
  assert (Hb' : b1 = (b1 / x) * x).
  { apply p1072_div_exact_mul; [lia | exact Hdivx]. }
  rewrite Hqx in Hb'.
  nia.
Qed.

Lemma p1072_square_eq : forall b1 divisor x,
  0 <= b1 -> 0 < divisor -> 0 < x ->
  b1 mod divisor = 0 -> b1 / divisor = divisor ->
  b1 mod x = 0 -> b1 / x = divisor ->
  x = divisor.
Proof.
  intros b1 divisor x Hb1 Hd Hx Hmod Hsq Hmodx Hqx.
  assert (Hb : b1 = divisor * divisor).
  { assert (Hb' := p1072_div_exact_mul b1 divisor (ltac:(lia)) Hmod).
    rewrite Hsq in Hb'. nia. }
  assert (Hb' : b1 = divisor * x).
  { assert (Hb'' := p1072_div_exact_mul b1 x (ltac:(lia)) Hmodx).
    rewrite Hqx in Hb''. nia. }
  nia.
Qed.

Lemma p1072_ltb_succ_eq : forall x divisor,
  x <> divisor -> (x <? divisor + 1) = (x <? divisor).
Proof.
  intros x d Hne.
  destruct (Z_lt_dec x d) as [Hlt | Hge].
  - replace (x <? d) with true by (symmetry; apply (proj2 (Z.ltb_lt x d)); lia).
    replace (x <? d + 1) with true by (symmetry; apply (proj2 (Z.ltb_lt x (d + 1))); lia).
    reflexivity.
  - replace (x <? d) with false by (symmetry; apply (proj2 (Z.ltb_ge x d)); lia).
    replace (x <? d + 1) with false by (symmetry; apply (proj2 (Z.ltb_ge x (d + 1))); lia).
    reflexivity.
Qed.

Lemma p1072_processed_zero : forall a0 a1 b0 b1,
  p1072_pre a0 a1 b0 b1 ->
  count_processed_hankson_divisors a0 a1 b0 b1 1 = 0.
Proof.
  intros a0 a1 b0 b1 Hpre.
  unfold count_processed_hankson_divisors.
  assert (Hnone : forall x, In x (p1072_candidates b1) ->
      p1072_valid a0 a1 b0 b1 x && ((x <? 1) || (b1 / x <? 1)) = false).
  { intros x Hx.
    assert (Hxb := p1072_cand_bounds b1 x Hx).
    assert (Hfirst : (x <? 1) = false) by (apply (proj2 (Z.ltb_ge x 1)); lia).
    assert (Hsecond : (b1 / x <? 1) = false).
    { apply (proj2 (Z.ltb_ge (b1 / x) 1)).
      apply Z.div_le_lower_bound; lia. }
    rewrite Hfirst, Hsecond. simpl.
    destruct (p1072_valid a0 a1 b0 b1 x); simpl; auto. }
  assert (Hfilter : forall l : list Z,
      (forall x, In x l -> p1072_valid a0 a1 b0 b1 x &&
          ((x <? 1) || (b1 / x <? 1)) = false) ->
      filter (fun x => p1072_valid a0 a1 b0 b1 x &&
          ((x <? 1) || (b1 / x <? 1))) l = []).
  { induction l as [|x l IH]; intros Hall.
    - reflexivity.
    - simpl.
      assert (Hx := Hall x (or_introl eq_refl)).
      rewrite Hx. simpl.
      apply IH. intros y Hy. apply Hall. simpl. auto. }
  rewrite Hfilter by auto. reflexivity.
Qed.

Lemma p1072_length_filter_add_point_valid : forall (l : list Z) z f p,
  NoDup l -> In z l ->
  length (filter (fun x => f x || (p x && Z.eqb x z)) l) =
    (length (filter f l) + (if p z && negb (f z) then 1 else 0))%nat.
Proof.
  induction l as [|a l IH]; intros z f p Hnodup Hin.
  - contradiction.
  - inversion Hnodup as [|? ? Hnotin Htail]. subst.
    destruct Hin as [Haz | Hin].
    + subst a.
      assert (Heqtail : length (filter (fun y => f y || (p y && Z.eqb y z)) l) =
          length (filter f l)).
      { apply p1072_length_filter_ext. intros y Hy.
        assert (Hyz : y <> z) by (intro Hyz; subst; auto).
        assert (Hey : Z.eqb y z = false) by (apply Z.eqb_neq; auto).
        rewrite Hey. simpl. destruct (f y); destruct (p y); reflexivity. }
      cbn [filter].
      rewrite Z.eqb_refl.
      destruct (f z); destruct (p z); simpl; rewrite Heqtail; lia.
    + simpl.
      assert (Haeq : Z.eqb a z = false) by
        (apply Z.eqb_neq; intro Haz; subst; auto).
      rewrite Haeq. simpl.
      specialize (IH z f p Htail Hin).
      destruct (f a); simpl.
      * rewrite IH. reflexivity.
      * destruct (p a); simpl; exact IH.
Qed.

Lemma p1072_processed_nondivisor : forall a0 a1 b0 b1 divisor,
  p1072_pre a0 a1 b0 b1 -> 1 <= divisor ->
  b1 mod divisor <> 0 ->
  count_processed_hankson_divisors a0 a1 b0 b1 (divisor + 1) =
  count_processed_hankson_divisors a0 a1 b0 b1 divisor.
Proof.
  intros a0 a1 b0 b1 d Hpre Hd Hnd.
  unfold count_processed_hankson_divisors.
  apply f_equal with (f := Z.of_nat).
  apply p1072_length_filter_ext.
  intros x Hx.
  destruct (p1072_valid a0 a1 b0 b1 x) eqn:Hv; simpl.
  - assert (Hxb := p1072_cand_bounds b1 x Hx).
    assert (Hxpos : 0 < x) by lia.
    assert (Hdivx : b1 mod x = 0) by (apply p1072_valid_divides in Hv; auto).
    assert (Hsame : (x <? d + 1) = (x <? d)).
    { apply p1072_ltb_succ_eq.
      intro Hxeq; subst; apply Hnd; exact Hdivx. }
    assert (Hsame2 : (b1 / x <? d + 1) = (b1 / x <? d)).
    { apply p1072_ltb_succ_eq.
      intro Hqeq.
      pose proof (p1072_div_exact_mul b1 x (ltac:(lia)) Hdivx) as Hexact.
      rewrite Hqeq in Hexact.
      assert (Hmodd : b1 mod d = 0) by
        (rewrite Hexact; rewrite Z.mul_comm; apply Z.mod_mul; lia).
      contradiction. }
    rewrite Hsame, Hsame2. reflexivity.
  - reflexivity.
Qed.

Lemma p1072_processed_square : forall a0 a1 b0 b1 divisor,
  p1072_pre a0 a1 b0 b1 -> 1 <= divisor -> b1 mod divisor = 0 ->
  b1 / divisor = divisor ->
  count_processed_hankson_divisors a0 a1 b0 b1 (divisor + 1) =
  count_processed_hankson_divisors a0 a1 b0 b1 divisor +
    hankson_solution_indicator a0 a1 b0 b1 divisor.
Proof.
  intros a0 a1 b0 b1 d Hpre Hd Hmodd Hsq.
  assert (Hin : In d (p1072_candidates b1)).
  { apply p1072_cand_In.
    assert (Hb1 : 1 <= b1) by (pose proof (p1072_pre_b1_pos a0 a1 b0 b1 Hpre); lia).
    split.
    - auto.
    - assert (Hb := p1072_div_exact_mul b1 d (ltac:(lia)) Hmodd).
      rewrite Hsq in Hb; nia. }
  unfold count_processed_hankson_divisors.
  set (F := fun x => p1072_valid a0 a1 b0 b1 x && ((x <? d) || (b1 / x <? d))).
  set (P := p1072_valid a0 a1 b0 b1).
  assert (Hext : forall x, In x (p1072_candidates b1) ->
      p1072_valid a0 a1 b0 b1 x && ((x <? d+1) || (b1 / x <? d+1)) =
      F x || (P x && Z.eqb x d)).
  { intros x Hx. unfold F, P.
    destruct (p1072_valid a0 a1 b0 b1 x) eqn:Hv; simpl.
    -
    assert (Hxb := p1072_cand_bounds b1 x Hx).
    assert (Hxpos : 0 < x) by lia.
    assert (Hdivx : b1 mod x = 0) by (apply p1072_valid_divides in Hv; auto).
    destruct (Z.eq_dec x d) as [Hxd | Hxd].
    + subst.
      replace (Z.eqb d d) with true by (symmetry; apply Z.eqb_refl).
      replace (d <? d) with false by (symmetry; apply (proj2 (Z.ltb_ge d d)); lia).
      replace (d <? d + 1) with true by (symmetry; apply (proj2 (Z.ltb_lt d (d + 1))); lia).
      replace (b1 / d <? d) with false by (symmetry; apply (proj2 (Z.ltb_ge (b1 / d) d)); lia).
      reflexivity.
    + replace (Z.eqb x d) with false by (symmetry; apply Z.eqb_neq; exact Hxd).
      rewrite orb_false_r.
      assert (H1 : (x <? d + 1) = (x <? d)).
      { exact (p1072_ltb_succ_eq x d Hxd). }
      assert (H2 : (b1 / x <? d + 1) = (b1 / x <? d)).
      { apply p1072_ltb_succ_eq.
        intro Hqeq.
        assert (Hb1nonneg : 0 <= b1) by (pose proof (p1072_pre_b1_nonneg a0 a1 b0 b1 Hpre); auto).
        assert (Hx_eq : x = d) by
          (exact (p1072_square_eq b1 d x Hb1nonneg (ltac:(lia)) Hxpos Hmodd Hsq Hdivx Hqeq)).
        contradiction. }
      rewrite H1, H2. reflexivity.
    - reflexivity. }
  assert (Hlenext := p1072_length_filter_ext (p1072_candidates b1)
    (fun x => p1072_valid a0 a1 b0 b1 x && ((x <? d+1) || (b1 / x <? d+1)))
    (fun x => F x || (P x && Z.eqb x d)) Hext).
  unfold P at 1.
  rewrite Hlenext.
  assert (Hadd := p1072_length_filter_add_point_valid
    (p1072_candidates b1) d F P (p1072_candidates_nodup b1) Hin).
  rewrite Hadd.
  unfold F at 2.
  assert (Holdd : p1072_valid a0 a1 b0 b1 d && ((d <? d) || (b1 / d <? d)) = false).
  { rewrite (Z.ltb_irrefl d). replace (b1 / d <? d) with false by (symmetry; apply (proj2 (Z.ltb_ge (b1 / d) d)); lia). simpl.
    destruct (p1072_valid a0 a1 b0 b1 d); simpl; auto. }
  rewrite Holdd. simpl.
  unfold P.
  rewrite Nat2Z.inj_add.
  unfold hankson_solution_indicator.
  destruct (p1072_valid a0 a1 b0 b1 d); simpl; lia.
Qed.

Lemma p1072_processed_pair : forall a0 a1 b0 b1 divisor,
  p1072_pre a0 a1 b0 b1 -> 1 <= divisor ->
  b1 / divisor <> divisor -> b1 mod divisor = 0 ->
  divisor <= b1 / divisor ->
  count_processed_hankson_divisors a0 a1 b0 b1 (divisor + 1) =
    count_processed_hankson_divisors a0 a1 b0 b1 divisor +
    hankson_solution_indicator a0 a1 b0 b1 divisor +
    hankson_solution_indicator a0 a1 b0 b1 (b1 / divisor).
Proof.
  intros a0 a1 b0 b1 d Hpre Hd Hneq Hmodd Hle.
  set (u := b1 / d).
  assert (Hb1pos : 0 < b1) by (pose proof (p1072_pre_b1_pos a0 a1 b0 b1 Hpre); auto).
  assert (Huexact : b1 = u * d) by
    (unfold u; apply p1072_div_exact_mul; lia).
  assert (Hupos : 0 < u) by nia.
  assert (Hule : u <= b1) by nia.
  assert (Humod : b1 mod u = 0) by
    (rewrite Huexact; rewrite Z.mul_comm; apply Z.mod_mul; lia).
  assert (Hin_d : In d (p1072_candidates b1)) by
    (apply p1072_cand_In; split; nia).
  assert (Hin_u : In u (p1072_candidates b1)) by
    (apply p1072_cand_In; split; lia).
  assert (Hdu : d <> u) by
    (unfold u; intro Heq; apply Hneq; symmetry; exact Heq).
  unfold count_processed_hankson_divisors.
  set (F := fun x => p1072_valid a0 a1 b0 b1 x && ((x <? d) || (b1 / x <? d))).
  set (P := p1072_valid a0 a1 b0 b1).
  assert (Hext : forall x, In x (p1072_candidates b1) ->
      p1072_valid a0 a1 b0 b1 x && ((x <? d+1) || (b1 / x <? d+1)) =
      (F x || (P x && Z.eqb x d)) || (P x && Z.eqb x u)).
  { intros x Hx. unfold F, P, u in *.
    destruct (p1072_valid a0 a1 b0 b1 x) eqn:Hv; simpl.
    -
    assert (Hxb := p1072_cand_bounds b1 x Hx).
    assert (Hxpos : 0 < x) by lia.
    assert (Hdivx : b1 mod x = 0) by (apply p1072_valid_divides in Hv; auto).
    destruct (Z.eq_dec x (b1 / d)) as [Hxu | Hxu].
    + subst.
      assert (Hqexact : b1 = (b1 / (b1/d)) * (b1/d)) by
        (apply p1072_div_exact_mul; [lia | exact Humod]).
      assert (Hql : (b1 / (b1/d)) = d) by
        (pose proof Huexact; nia).
      replace (Z.eqb (b1 / d) (b1 / d)) with true by (symmetry; apply Z.eqb_refl).
      replace (Z.eqb (b1 / d) d) with false by (symmetry; apply Z.eqb_neq; exact Hneq).
      replace (b1 / d <? d) with false by (symmetry; apply (proj2 (Z.ltb_ge (b1 / d) d)); lia).
      replace (b1 / d <? d + 1) with false by (symmetry; apply (proj2 (Z.ltb_ge (b1 / d) (d + 1))); lia).
      rewrite Hql.
      replace (d <? d) with false by (symmetry; apply (proj2 (Z.ltb_ge d d)); lia).
      replace (d <? d + 1) with true by (symmetry; apply (proj2 (Z.ltb_lt d (d + 1))); lia).
      reflexivity.
    + replace (Z.eqb x (b1 / d)) with false by (symmetry; apply Z.eqb_neq; exact Hxu).
      rewrite orb_false_r.
      destruct (Z.eq_dec x d) as [Hxd | Hxd].
      * subst.
        replace (Z.eqb d d) with true by (symmetry; apply Z.eqb_refl).
        rewrite orb_true_r.
        replace (d <? d + 1) with true by (symmetry; apply (proj2 (Z.ltb_lt d (d + 1))); lia).
        reflexivity.
      * replace (Z.eqb x d) with false by (symmetry; apply Z.eqb_neq; exact Hxd).
        repeat rewrite orb_false_r.
        assert (H1 : (x <? d + 1) = (x <? d)).
        { exact (p1072_ltb_succ_eq x d Hxd). }
        assert (H2 : (b1 / x <? d + 1) = (b1 / x <? d)).
        { apply p1072_ltb_succ_eq.
          intro Hqeq.
          assert (Hx_eq : x = u) by
            (exact (p1072_partner_eq b1 d x (ltac:(lia)) (ltac:(lia)) Hxpos Hmodd Hdivx Hneq Hqeq)).
          contradiction. }
        rewrite H1, H2. reflexivity.
    - reflexivity. }
  assert (Hlenext := p1072_length_filter_ext (p1072_candidates b1)
    (fun x => p1072_valid a0 a1 b0 b1 x && ((x <? d+1) || (b1 / x <? d+1)))
    (fun x => (F x || (P x && Z.eqb x d)) || (P x && Z.eqb x u)) Hext).
  unfold P at 1.
  rewrite Hlenext.
  assert (Haddu := p1072_length_filter_add_point_valid
    (p1072_candidates b1) u
    (fun x => F x || (P x && Z.eqb x d)) P
    (p1072_candidates_nodup b1) Hin_u).
  rewrite Haddu.
  assert (HF1u : F u || (P u && Z.eqb u d) = false).
  { unfold F, P.
    assert (Hqexact : b1 = (b1 / u) * u) by
      (apply p1072_div_exact_mul; [lia | exact Humod]).
    assert (Hquot : b1 / u = d) by (pose proof Huexact; nia).
    rewrite Hquot.
    replace (u <? d) with false by (symmetry; apply (proj2 (Z.ltb_ge u d)); lia).
    rewrite (Z.ltb_irrefl d). simpl.
    replace (Z.eqb u d) with false by
      (symmetry; apply Z.eqb_neq; intro Hud; apply Hdu; symmetry; exact Hud). simpl.
    destruct (p1072_valid a0 a1 b0 b1 u); simpl; auto. }
  rewrite HF1u. simpl.
  assert (Haddd := p1072_length_filter_add_point_valid
    (p1072_candidates b1) d F P (p1072_candidates_nodup b1) Hin_d).
  rewrite Haddd.
  assert (HFd : F d = false).
  { unfold F, P.
    rewrite (Z.ltb_irrefl d).
    replace (b1 / d <? d) with false by (symmetry; apply (proj2 (Z.ltb_ge (b1 / d) d)); lia). simpl.
    destruct (p1072_valid a0 a1 b0 b1 d); simpl; auto. }
  rewrite HFd. simpl.
  unfold P.
  repeat rewrite Nat2Z.inj_add.
  unfold hankson_solution_indicator.
  destruct (p1072_valid a0 a1 b0 b1 d);
  destruct (p1072_valid a0 a1 b0 b1 u); simpl; lia.
Qed.

Lemma p1072_processed_complete : forall a0 a1 b0 b1 divisor,
  p1072_pre a0 a1 b0 b1 -> 1 <= divisor -> divisor > b1 / divisor ->
  count_processed_hankson_divisors a0 a1 b0 b1 divisor = p1072_count a0 a1 b0 b1.
Proof.
  intros a0 a1 b0 b1 d Hpre Hd Hexit.
  assert (Hb1pos : 0 < b1) by (pose proof (p1072_pre_b1_pos a0 a1 b0 b1 Hpre); auto).
  unfold count_processed_hankson_divisors, p1072_count.
  apply f_equal with (f := Z.of_nat).
  apply p1072_length_filter_ext.
  intros x Hx.
  destruct (p1072_valid a0 a1 b0 b1 x) eqn:Hv; simpl.
  - assert (Hxb := p1072_cand_bounds b1 x Hx).
    assert (Hxpos : 0 < x) by lia.
    assert (Hdivx : b1 mod x = 0) by (apply p1072_valid_divides in Hv; auto).
    assert (Hcond : ((x <? d) || (b1 / x <? d)) = true).
    { destruct (Z_lt_dec x d) as [Hlt | Hge].
      - apply orb_true_intro; left; apply Z.ltb_lt; lia.
      - apply orb_true_intro; right; apply Z.ltb_lt.
        pose proof (p1072_div_exact_mul b1 x (ltac:(lia)) Hdivx) as Hbx.
        pose proof (Z.div_mod b1 d (ltac:(lia))) as Hbd.
        assert (Hr : 0 <= b1 mod d < d) by (apply Z.mod_pos_bound; lia).
        nia. }
    rewrite Hcond. simpl. reflexivity.
  - reflexivity.
Qed.

Lemma p1072_count_le_b1 : forall a0 a1 b0 b1,
  p1072_pre a0 a1 b0 b1 -> p1072_count a0 a1 b0 b1 <= b1.
Proof.
  intros a0 a1 b0 b1 Hpre.
  assert (Hb1 : 0 <= b1) by (pose proof (p1072_pre_b1_nonneg a0 a1 b0 b1 Hpre); auto).
  unfold p1072_count, p1072_candidates.
  replace b1 with (Z.of_nat (Z.to_nat b1)) at 3 by
    (apply Z2Nat.id; lia).
  apply Nat2Z.inj_le.
  pose proof (p1072_filter_length_le
    (map Z.of_nat (seq 1 (Z.to_nat b1)))
    (p1072_valid a0 a1 b0 b1)) as Hle.
  rewrite map_length, seq_length in Hle.
  exact Hle.
Qed.

Lemma p1072_divisor_le_b1 : forall b1 divisor,
  0 <= b1 -> 1 <= divisor -> divisor <= b1 / divisor -> divisor <= b1.
Proof.
  intros b1 d Hb1 Hd Hle.
  pose proof (Z.div_mod b1 d (ltac:(lia))) as Hdm.
  assert (Hr : 0 <= b1 mod d < d) by (apply Z.mod_pos_bound; lia).
  nia.
Qed.

Lemma p1072_partner_bounds : forall b1 divisor,
  0 <= b1 -> 1 <= divisor -> b1 mod divisor = 0 ->
  divisor <= b1 / divisor ->
  1 <= b1 / divisor <= b1 /\ b1 mod (b1 / divisor) = 0.
Proof.
  intros b1 d Hb1 Hd Hmod Hle.
  set (u := b1 / d).
  assert (Hbexact : b1 = u * d) by (unfold u; apply p1072_div_exact_mul; lia).
  assert (Hupos : 1 <= u) by nia.
  assert (Hule : u <= b1) by nia.
  assert (Hpmod : b1 mod u = 0) by
    (rewrite Hbexact; rewrite Z.mul_comm; apply Z.mod_mul; lia).
  split; [split; auto | auto].
Qed.

Lemma p1072_partner_le_b1 : forall b1 divisor,
  0 <= b1 -> 1 <= divisor -> b1 mod divisor = 0 ->
  divisor <= b1 / divisor -> b1 / divisor <= b1.
Proof.
  intros b1 d Hb1 Hd Hmod Hle.
  pose proof (p1072_partner_bounds b1 d Hb1 Hd Hmod Hle) as Hp.
  tauto.
Qed.

Lemma p1072_partner_mod_zero : forall b1 divisor,
  0 <= b1 -> 1 <= divisor -> b1 mod divisor = 0 ->
  divisor <= b1 / divisor -> b1 mod (b1 / divisor) = 0.
Proof.
  intros b1 d Hb1 Hd Hmod Hle.
  pose proof (p1072_partner_bounds b1 d Hb1 Hd Hmod Hle) as Hp.
  tauto.
Qed.

Lemma p1072_next_bound : forall a0 a1 b0 b1 divisor,
  p1072_pre a0 a1 b0 b1 -> 1 <= divisor -> divisor <= 44722 ->
  divisor <= b1 / divisor -> divisor + 1 <= 44722 /\ divisor * divisor <= b1.
Proof.
  intros a0 a1 b0 b1 d Hpre Hd Hdmax Hle.
  assert (Hb1lo : 1 <= b1) by (pose proof (p1072_pre_b1_pos a0 a1 b0 b1 Hpre); lia).
  assert (Hb1hi : b1 <= 2000000000) by (pose proof (p1072_pre_b1_bound a0 a1 b0 b1 Hpre); auto).
  pose proof (Z.div_mod b1 d (ltac:(lia))) as Hdm.
  assert (Hr : 0 <= b1 mod d < d) by (apply Z.mod_pos_bound; lia).
  split; nia.
Qed.

Lemma p1072_divisor_le_b1_c : forall b1 divisor,
  0 <= b1 -> 1 <= divisor -> divisor <= Z.quot b1 divisor -> divisor <= b1.
Proof.
  intros b1 d Hb1 Hd Hle.
  apply p1072_divisor_le_b1.
  - exact Hb1.
  - exact Hd.
  - assert (Hq : Z.quot b1 d = b1 / d) by (apply Z.quot_div_nonneg; lia).
    rewrite <- Hq. exact Hle.
Qed.

Lemma p1072_partner_bounds_c : forall b1 divisor,
  0 <= b1 -> 1 <= divisor -> Z.rem b1 divisor = 0 ->
  divisor <= Z.quot b1 divisor ->
  1 <= Z.quot b1 divisor <= b1 /\ Z.rem b1 (Z.quot b1 divisor) = 0.
Proof.
  intros b1 d Hb1 Hd Hmod Hle.
  assert (Hq : Z.quot b1 d = b1 / d) by (apply Z.quot_div_nonneg; lia).
  assert (Hr : Z.rem b1 d = b1 mod d) by (apply Z.rem_mod_nonneg; lia).
  assert (Hmoddiv : b1 mod d = 0) by (rewrite <- Hr; exact Hmod).
  assert (Hlediv : d <= b1 / d) by (rewrite <- Hq; exact Hle).
  assert (Hpmod : b1 mod (b1 / d) = 0).
  { apply p1072_partner_mod_zero.
    - exact Hb1.
    - exact Hd.
    - exact Hmoddiv.
    - exact Hlediv. }
  assert (Hupos : 1 <= b1 / d) by lia.
  assert (Hule : b1 / d <= b1) by
    (exact (p1072_partner_le_b1 b1 d Hb1 Hd Hmoddiv Hlediv)).
  split.
  - rewrite Hq. split; [exact Hupos | exact Hule].
  - rewrite Hq.
    rewrite Z.rem_mod_nonneg by lia.
    exact Hpmod.
Qed.

Lemma p1072_partner_le_b1_c : forall b1 divisor,
  0 <= b1 -> 1 <= divisor -> Z.rem b1 divisor = 0 ->
  divisor <= Z.quot b1 divisor -> Z.quot b1 divisor <= b1.
Proof.
  intros b1 d Hb1 Hd Hmod Hle.
  pose proof (p1072_partner_bounds_c b1 d Hb1 Hd Hmod Hle) as Hp.
  tauto.
Qed.

Lemma p1072_partner_mod_zero_c : forall b1 divisor,
  0 <= b1 -> 1 <= divisor -> Z.rem b1 divisor = 0 ->
  divisor <= Z.quot b1 divisor -> Z.rem b1 (Z.quot b1 divisor) = 0.
Proof.
  intros b1 d Hb1 Hd Hmod Hle.
  pose proof (p1072_partner_bounds_c b1 d Hb1 Hd Hmod Hle) as Hp.
  tauto.
Qed.

Lemma p1072_next_bound_c : forall a0 a1 b0 b1 divisor,
  p1072_pre a0 a1 b0 b1 -> 1 <= divisor -> divisor <= 44722 ->
  divisor <= Z.quot b1 divisor -> divisor + 1 <= 44722 /\ divisor * divisor <= b1.
Proof.
  intros a0 a1 b0 b1 d Hpre Hd Hdmax Hle.
  apply (p1072_next_bound a0 a1 b0 b1 d).
  - exact Hpre.
  - exact Hd.
  - exact Hdmax.
  - assert (Hq : Z.quot b1 d = b1 / d) by
      (apply Z.quot_div_nonneg; pose proof (p1072_pre_b1_nonneg a0 a1 b0 b1 Hpre); lia).
    rewrite <- Hq. exact Hle.
Qed.

Lemma p1072_processed_complete_c : forall a0 a1 b0 b1 divisor,
  p1072_pre a0 a1 b0 b1 -> 1 <= divisor -> divisor > Z.quot b1 divisor ->
  count_processed_hankson_divisors a0 a1 b0 b1 divisor = p1072_count a0 a1 b0 b1.
Proof.
  intros a0 a1 b0 b1 d Hpre Hd Hexit.
  apply p1072_processed_complete.
  - exact Hpre.
  - exact Hd.
  - assert (Hq : Z.quot b1 d = b1 / d) by
      (apply Z.quot_div_nonneg; pose proof (p1072_pre_b1_nonneg a0 a1 b0 b1 Hpre); lia).
    rewrite <- Hq. exact Hexit.
Qed.

Lemma p1072_processed_nondivisor_c : forall a0 a1 b0 b1 divisor,
  p1072_pre a0 a1 b0 b1 -> 1 <= divisor ->
  Z.rem b1 divisor <> 0 ->
  count_processed_hankson_divisors a0 a1 b0 b1 (divisor + 1) =
  count_processed_hankson_divisors a0 a1 b0 b1 divisor.
Proof.
  intros a0 a1 b0 b1 d Hpre Hd Hnd.
  apply p1072_processed_nondivisor.
  - exact Hpre.
  - exact Hd.
  - assert (Hr : Z.rem b1 d = b1 mod d) by
      (apply Z.rem_mod_nonneg; pose proof (p1072_pre_b1_nonneg a0 a1 b0 b1 Hpre); lia).
    rewrite <- Hr. exact Hnd.
Qed.

Lemma p1072_processed_square_c : forall a0 a1 b0 b1 divisor,
  p1072_pre a0 a1 b0 b1 -> 1 <= divisor -> Z.rem b1 divisor = 0 ->
  Z.quot b1 divisor = divisor ->
  count_processed_hankson_divisors a0 a1 b0 b1 (divisor + 1) =
  count_processed_hankson_divisors a0 a1 b0 b1 divisor +
    hankson_solution_indicator a0 a1 b0 b1 divisor.
Proof.
  intros a0 a1 b0 b1 d Hpre Hd Hmodd Hsq.
  apply p1072_processed_square.
  - exact Hpre.
  - exact Hd.
  - assert (Hr : Z.rem b1 d = b1 mod d) by
      (apply Z.rem_mod_nonneg; pose proof (p1072_pre_b1_nonneg a0 a1 b0 b1 Hpre); lia).
    rewrite <- Hr. exact Hmodd.
  - assert (Hq : Z.quot b1 d = b1 / d) by
      (apply Z.quot_div_nonneg; pose proof (p1072_pre_b1_nonneg a0 a1 b0 b1 Hpre); lia).
    rewrite <- Hq. exact Hsq.
Qed.

Lemma p1072_processed_pair_c : forall a0 a1 b0 b1 divisor,
  p1072_pre a0 a1 b0 b1 -> 1 <= divisor ->
  Z.quot b1 divisor <> divisor -> Z.rem b1 divisor = 0 ->
  divisor <= Z.quot b1 divisor ->
  count_processed_hankson_divisors a0 a1 b0 b1 (divisor + 1) =
    count_processed_hankson_divisors a0 a1 b0 b1 divisor +
    hankson_solution_indicator a0 a1 b0 b1 divisor +
    hankson_solution_indicator a0 a1 b0 b1 (Z.quot b1 divisor).
Proof.
  intros a0 a1 b0 b1 d Hpre Hd Hneq Hmodd Hle.
  assert (Hb1 : 0 <= b1) by (apply p1072_pre_b1_nonneg in Hpre; exact Hpre).
  assert (Hq : Z.quot b1 d = b1 / d) by (apply Z.quot_div_nonneg; lia).
  assert (Hr : Z.rem b1 d = b1 mod d) by (apply Z.rem_mod_nonneg; lia).
  pose proof (p1072_processed_pair a0 a1 b0 b1 d Hpre Hd
    (ltac:(rewrite <- Hq; exact Hneq))
    (ltac:(rewrite <- Hr; exact Hmodd))
    (ltac:(rewrite <- Hq; exact Hle))) as Hstep.
  rewrite Hq.
  exact Hstep.
Qed.

Lemma p1072_indicator_zero_quot_c : forall a0 a1 b0 b1 x g,
  p1072_pre a0 a1 b0 b1 -> 1 <= x -> g = Z.gcd x b0 ->
  Z.quot x g <> Z.quot b1 b0 -> hankson_solution_indicator a0 a1 b0 b1 x = 0.
Proof.
  intros a0 a1 b0 b1 x g Hpre Hx Hg Hne.
  assert (Hb0pos : 0 < b0) by (apply p1072_pre_b0_pos in Hpre; auto).
  assert (Hb0 : 0 <= b0) by lia.
  assert (Hb1 : 0 <= b1) by (apply p1072_pre_b1_nonneg in Hpre; exact Hpre).
  assert (Hgpos : 0 < g).
  { rewrite Hg.
    assert (Hg_ne : Z.gcd x b0 <> 0) by
      (intro Hz; apply Z.gcd_eq_0 in Hz; lia).
    pose proof (Z.gcd_nonneg x b0). lia. }
  assert (Hg0 : 0 <= g) by lia.
  eapply p1072_indicator_zero_quot.
  - exact Hpre.
  - exact Hx.
  - exact Hg.
  - intro Heq. apply Hne.
    rewrite (Z.quot_div_nonneg x g) by lia.
    rewrite (Z.quot_div_nonneg b1 b0) by lia.
    exact Heq.
Qed.

Lemma p1072_indicator_one_tests_c : forall a0 a1 b0 b1 x g h,
  p1072_pre a0 a1 b0 b1 -> 1 <= x ->
  g = Z.gcd x a0 -> g = a1 ->
  h = Z.gcd x b0 -> Z.quot x h = Z.quot b1 b0 ->
  hankson_solution_indicator a0 a1 b0 b1 x = 1.
Proof.
  intros a0 a1 b0 b1 x g h Hpre Hx Hg Hga Hh Hq.
  assert (Hb0pos : 0 < b0) by (apply p1072_pre_b0_pos in Hpre; auto).
  assert (Hb0 : 0 <= b0) by lia.
  assert (Hb1 : 0 <= b1) by (apply p1072_pre_b1_nonneg in Hpre; exact Hpre).
  assert (Hhpos : 0 < h).
  { rewrite Hh.
    assert (Hh_ne : Z.gcd x b0 <> 0) by
      (intro Hz; apply Z.gcd_eq_0 in Hz; lia).
    pose proof (Z.gcd_nonneg x b0). lia. }
  assert (Hh0 : 0 <= h) by lia.
  eapply p1072_indicator_one_tests.
  - exact Hpre.
  - exact Hx.
  - exact Hg.
  - exact Hga.
  - exact Hh.
  - rewrite (Z.quot_div_nonneg x h) in Hq by lia.
    rewrite (Z.quot_div_nonneg b1 b0) in Hq by lia.
    exact Hq.
Qed.
