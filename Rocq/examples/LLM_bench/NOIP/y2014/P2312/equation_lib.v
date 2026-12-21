From Stdlib Require Export ZArith List.
From AUXLib Require Export ListLib MonotonicList.
From SumLib Require Export Sum ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(* The source uses flat decimal rows, and its helper ABI passes a flat
   allocation with an explicit row offset.  This is a representation bridge;
   the problem itself is stated over the independent coefficient sequence. *)
Definition EquationDecimal (digits : list Z) (offset len : Z) : Z :=
  Sum.sum (fun i : Z => 0 <= i < len)
    (fun i => Znth (offset+i) digits 0 * 10^i).

Definition EquationMagnitude (digits : list Z) (offset len : Z) : Prop :=
  1 <= len /\
  (forall i, 0 <= i < len -> 0 <= Znth (offset+i) digits 0 <= 9) /\
  (len = 1 \/ Znth (offset+len-1) digits 0 <> 0).

Definition EquationSignedDigits (digits : list Z) (len sign : Z) : Prop :=
  EquationMagnitude digits 0 len /\ -1 <= sign <= 1 /\
  (sign = 0 <-> EquationDecimal digits 0 len = 0).

Definition EquationCoefficients (digits lengths signs : list Z) (n : Z) : list Z :=
  map (fun i => Znth i signs 0 * EquationDecimal digits (i*10001) (Znth i lengths 0))
    (Zrange 0 (n+1)).

Definition EquationRepresentation (digits lengths signs coeffs : list Z) (n : Z) : Prop :=
  coeffs = EquationCoefficients digits lengths signs n /\
  Zlength coeffs = n+1 /\
  forall i, 0 <= i <= n ->
    1 <= Znth i lengths 0 <= 10001 /\
    EquationMagnitude digits (i*10001) (Znth i lengths 0) /\
    -1 <= Znth i signs 0 <= 1 /\
    (Znth i signs 0 = 0 <-> EquationDecimal digits (i*10001) (Znth i lengths 0) = 0) /\
    Znth i coeffs 0 = Znth i signs 0 * EquationDecimal digits (i*10001) (Znth i lengths 0).

Definition EquationPre (coeffs : list Z) (n m : Z) : Prop :=
  1 <= n <= 100 /\ 1 <= m < 1000000 /\ Zlength coeffs = n+1 /\
  Forall (fun a => Z.abs a <= 10^10000) coeffs /\ Znth n coeffs 0 <> 0.

Definition EquationPolynomial (coeffs : list Z) (x : Z) : Z :=
  Sum.sum (fun i : Z => 0 <= i < Zlength coeffs)
    (fun i => Znth i coeffs 0 * x^i).

(* A polynomial suffix is a mathematical polynomial, not an execution trace. *)
Definition EquationSuffix (coeffs : list Z) (degree n x : Z) : Z :=
  Sum.sum (fun i : Z => degree+1 <= i < n+1)
    (fun i => Znth i coeffs 0 * x^(i-degree-1)).

Definition EquationSpec (coeffs : list Z) (m count : Z) (roots : list Z) : Prop :=
  Zlength roots = count /\ mono_inc roots /\
  forall x, In x roots <-> 1 <= x <= m /\ EquationPolynomial coeffs x = 0.

From Stdlib Require Import Lia Psatz.
Require Import Stdlib.micromega.Lia.
From Stdlib Require Import Lia.
Require Import Stdlib.micromega.Psatz.
Lemma suffix_step__modular_horner_and_rejection : forall c d n x,
  0 <= d <= n ->
  EquationSuffix c (d-1) n x = Znth d c 0 + EquationSuffix c d n x * x.
Proof.
  intros c d n x Hd. unfold EquationSuffix.
  replace (d-1+1) with d by lia.
  rewrite sum_Z_range_cons by lia.
  replace (d-(d-1)-1) with 0 by lia. simpl Z.pow.
  rewrite <- sum_Z_range_factor_r.
  rewrite Z.mul_1_r. f_equal. apply sum_Z_range_ext. intros j Hj.
  replace (j-(d-1)-1) with ((j-d-1)+1) by lia.
  rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. ring.
Qed.
Lemma root_spec_skip__modular_horner_and_rejection : forall coeffs x count roots,
  EquationSpec coeffs (x-1) count roots ->
  EquationPolynomial coeffs x <> 0 ->
  EquationSpec coeffs x count roots.
Proof.
  intros coeffs x count roots [Hlen [Hmono Hmem]] Hnonroot.
  unfold EquationSpec. split; [exact Hlen|]. split; [exact Hmono|].
  intro y. rewrite Hmem. split.
  - intros [Hy Hr]. split; [lia|exact Hr].
  - intros [Hy Hr]. split; [|exact Hr].
    destruct (Z.eq_dec y x); [subst; contradiction|lia].
Qed.
Lemma suffix_polynomial__modular_horner_and_rejection : forall cs n x,
 Zlength cs=n+1 -> EquationSuffix cs (-1) n x=EquationPolynomial cs x.
Proof.
 intros cs n x Hl. unfold EquationSuffix, EquationPolynomial.
 rewrite Hl. apply sum_Z_range_ext. intros j Hj.
 replace (j- -1-1) with j by lia. reflexivity.
Qed.
Lemma modular_horner_step__modular_horner_and_rejection : forall p v r s c x,
 0<p -> 0<=v -> 0<=r -> 0<=x ->
 v=Z.modulo s p -> r=Z.modulo c p ->
 Z.rem (v*x+r) p=Z.modulo (s*x+c) p.
Proof.
 intros p v r s c x Hp Hv Hr Hx Hvs Hrc.
 rewrite Z.rem_mod_nonneg by nia.
 rewrite Hvs,Hrc.
 rewrite (Z.add_mod (Z.modulo s p*x) (Z.modulo c p) p) by lia.
 rewrite (Z.add_mod (s*x) c p) by lia.
 rewrite (Z.mul_mod (Z.modulo s p) x p) by lia.
 repeat rewrite Z.mod_mod by lia.
 rewrite <- (Z.mul_mod s x p) by lia. reflexivity.
Qed.
Lemma decimal_prefix_step__capacity_and_positive_addition : forall a off len,
  0 <= len -> EquationDecimal a off (len+1) =
  EquationDecimal a off len + Znth (off+len) a 0 * 10^len.
Proof.
  intros. unfold EquationDecimal.
  exact (sum_Z_range_extend_right 0 len (fun j => Znth (off+j) a 0 * 10^j) H).
Qed.
Lemma decimal_ext__capacity_and_positive_addition : forall a b oa ob len,
  (forall j, 0 <= j < len -> Znth (oa+j) a 0 = Znth (ob+j) b 0) ->
  EquationDecimal a oa len = EquationDecimal b ob len.
Proof.
  intros. unfold EquationDecimal. apply sum_Z_range_ext. intros; f_equal; auto.
Qed.
Lemma decimal_magnitude_bounds__capacity_and_positive_addition : forall a off len,
  0 <= len ->
  (forall j, 0 <= j < len -> 0 <= Znth (off+j) a 0 <= 9) ->
  0 <= EquationDecimal a off len < 10^len.
Proof.
  intros a off len Hl Hd.
  replace len with (Z.of_nat (Z.to_nat len)) in * by (rewrite Z2Nat.id; lia).
  remember (Z.to_nat len) as k eqn:He. clear He len Hl.
  revert Hd. induction k as [|k IH]; intros Hd.
  - change (0 <= EquationDecimal a off 0 < 1).
    unfold EquationDecimal. rewrite sum_Z_range_empty by lia. lia.
  - rewrite Nat2Z.inj_succ in *.
    replace (Z.succ (Z.of_nat k)) with (Z.of_nat k+1) in * by lia.
    rewrite decimal_prefix_step__capacity_and_positive_addition by lia.
    specialize (IH ltac:(intros; apply Hd; lia)).
    specialize (Hd (Z.of_nat k) ltac:(lia)).
    rewrite Z.pow_add_r by lia. simpl Z.pow. nia.
Qed.
Lemma decimal_last_lower__capacity_and_positive_addition : forall a off len,
  1 <= len ->
  (forall j, 0 <= j < len -> 0 <= Znth (off+j) a 0 <= 9) ->
  Znth (off+len-1) a 0 <> 0 ->
  10^(len-1) <= EquationDecimal a off len.
Proof.
  intros a off len Hl Hd Hnz.
  pose proof (decimal_prefix_step__capacity_and_positive_addition a off (len-1) ltac:(lia)) as Hstep.
  replace (len-1+1) with len in Hstep by lia. rewrite Hstep.
  pose proof (decimal_magnitude_bounds__capacity_and_positive_addition a off (len-1) ltac:(lia) ltac:(intros; apply Hd; lia)).
  specialize (Hd (len-1) ltac:(lia)).
  replace (off+(len-1)) with (off+len-1) in * by lia.
  pose proof (Z.pow_pos_nonneg 10 (len-1) ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma signed_nonzero__capacity_and_positive_addition : forall a len s,
  1 <= len -> (forall j, 0 <= j < len -> 0 <= Znth j a 0 <= 9) ->
  Znth (len-1) a 0 <> 0 -> -1 <= s <= 1 -> s <> 0 ->
  EquationSignedDigits a len s.
Proof.
  intros a len s Hl Hd Hnz Hs Hsnz.
  assert (Hp : 0 < EquationDecimal a 0 len).
  { pose proof (decimal_last_lower__capacity_and_positive_addition a 0 len Hl ltac:(intros; simpl; auto) ltac:(simpl; exact Hnz)).
    pose proof (Z.pow_pos_nonneg 10 (len-1) ltac:(lia) ltac:(lia)). lia. }
  unfold EquationSignedDigits. split.
  - unfold EquationMagnitude. split; [exact Hl|]. split.
    + intros j Hj. replace (0+j) with j by lia. apply Hd; auto.
    + right. replace (0+len-1) with (len-1) by lia. exact Hnz.
  - split; [exact Hs|]. split; lia.
Qed.
Lemma suffix_step__capacity_and_positive_addition : forall c d n x,
  0 <= d <= n ->
  EquationSuffix c (d-1) n x = Znth d c 0 + EquationSuffix c d n x * x.
Proof.
  intros c d n x Hd. unfold EquationSuffix.
  replace (d-1+1) with d by lia.
  rewrite sum_Z_range_cons by lia.
  replace (d-(d-1)-1) with 0 by lia. simpl Z.pow.
  rewrite <- sum_Z_range_factor_r.
  rewrite Z.mul_1_r. f_equal. apply sum_Z_range_ext. intros j Hj.
  replace (j-(d-1)-1) with ((j-d-1)+1) by lia.
  rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. ring.
Qed.
Lemma suffix_bound__capacity_and_positive_addition : forall c n x d,
  EquationPre c n x -> -1 <= d <= n -> 1 <= x < 1000000 ->
  Z.abs (EquationSuffix c d n x) <= 10^(10000+6*(n-d)).
Proof.
  intros c n x d Hp Hd Hx.
  destruct Hp as [Hn [Hm [Hlen [Hall Hlead]]]].
  assert (Hcoeff : forall j, 0 <= j <= n -> Z.abs (Znth j c 0) <= 10^10000).
  { intros j Hj. rewrite Forall_forall in Hall. apply Hall.
    apply Znth_In_Zlength. clear - Hlen Hj. lia. }
  assert (Hk : forall k d, -1 <= d <= n -> n-d = Z.of_nat k ->
    Z.abs (EquationSuffix c d n x) <= 10^(10000+6*(n-d))).
  { induction k as [|k IH]; intros d0 Hd0 He.
    - assert (d0=n) by (clear - He; simpl in He; lia). subst d0.
      unfold EquationSuffix. rewrite sum_Z_range_empty by (clear; lia).
      rewrite Z.abs_0. apply Z.pow_nonneg; clear; lia.
    - assert (He' : n-(d0+1)=Z.of_nat k) by (clear - He; rewrite Nat2Z.inj_succ in He; lia).
      assert (Hrange : 0 <= d0+1 <= n) by (clear - He Hd0; rewrite Nat2Z.inj_succ in He; lia).
      specialize (IH (d0+1) ltac:(clear - Hrange; lia) He').
      pose proof (Hcoeff (d0+1) Hrange) as Hc.
      pose proof (suffix_step__capacity_and_positive_addition c (d0+1) n x Hrange) as Hs.
      replace (d0+1-1) with d0 in Hs by (clear; lia). rewrite Hs.
      eapply Z.le_trans; [apply Z.abs_triangle|].
      rewrite Z.abs_mul, (Z.abs_eq x ltac:(clear - Hx; lia)).
      assert (Hmono : 10^10000 <= 10^(10000+6*(n-(d0+1)))) by (apply Z.pow_le_mono_r; clear - Hrange; lia).
      replace (10000+6*(n-d0)) with ((10000+6*(n-(d0+1)))+6) by (clear; lia).
      rewrite Z.pow_add_r by (clear - Hrange; lia).
      change (10^6) with 1000000.
      pose proof (Z.abs_nonneg (EquationSuffix c (d0+1) n x)).
      set (cap := 10^10000) in Hc, Hmono. clearbody cap.
      clear Hcoeff Hall. nia. }
  apply (Hk (Z.to_nat (n-d)) d Hd). rewrite Z2Nat.id; lia.
Qed.
Lemma suffix_capacity__capacity_and_positive_addition : forall c n x d a len s,
  EquationPre c n x -> -1 <= d <= n -> 1 <= x < 1000000 ->
  EquationMagnitude a 0 len -> -1 <= s <= 1 -> s <> 0 ->
  s * EquationDecimal a 0 len = EquationSuffix c d n x ->
  len <= 10001+6*(n-d).
Proof.
  intros c n x d a len s Hp Hd Hx [Hl [Hdigits Htop]] Hsign Hsnz Heq.
  destruct (Z_le_gt_dec len 1); [lia|].
  destruct Htop as [Htop|Htop]; [lia|].
  pose proof (decimal_last_lower__capacity_and_positive_addition a 0 len Hl Hdigits Htop) as Hlo.
  pose proof (decimal_magnitude_bounds__capacity_and_positive_addition a 0 len ltac:(lia) Hdigits) as Hpos.
  pose proof (suffix_bound__capacity_and_positive_addition c n x d Hp Hd Hx) as Hb.
  rewrite <- Heq, Z.abs_mul in Hb.
  rewrite (Z.abs_eq (EquationDecimal a 0 len)) in Hb by lia.
  assert (Hsabs : Z.abs s=1).
  { destruct (Z_le_gt_dec 0 s).
    - rewrite Z.abs_eq by lia. lia.
    - rewrite Z.abs_neq by lia. lia. }
  rewrite Hsabs in Hb. rewrite Z.mul_1_l in Hb.
  destruct (Z_le_gt_dec len (10001+6*(n-d))); [assumption|].
  pose proof (Z.pow_lt_mono_r 10 (10000+6*(n-d)) (len-1) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma positive_addition_normalization__capacity_and_positive_addition : forall a b old off la lb lim s,
  EquationMagnitude old 0 la -> EquationMagnitude b off lb ->
  0 < EquationDecimal b off lb -> -1 <= s <= 1 -> s <> 0 ->
  lim = Z.max la lb ->
  (forall j, 0 <= j < lim -> 0 <= Znth j a 0 <= 9) ->
  EquationDecimal a 0 lim = EquationDecimal old 0 la + EquationDecimal b off lb ->
  EquationSignedDigits a lim s.
Proof.
  intros a b old off la lb lim s [Hla [Hda Hta]] [Hlb [Hdb Htb]] Hbp Hs Hsnz Hlim Hdigits Heq.
  assert (Hlimpos : 1 <= lim) by (subst lim; apply Z.max_case; lia).
  pose proof (decimal_magnitude_bounds__capacity_and_positive_addition old 0 la ltac:(lia) Hda) as Hapos.
  assert (Hlower : 10^(lim-1) <= EquationDecimal a 0 lim).
  { destruct (Z_le_gt_dec la lb).
    - assert (Hlimb : lim=lb) by (rewrite Hlim; rewrite Z.max_r; lia). rewrite Hlimb in *. clear Hlimb Hlim lim.
      destruct (Z.eq_dec lb 1).
      + subst lb. change (1 <= EquationDecimal a 0 1). lia.
      + destruct Htb; [contradiction|].
        pose proof (decimal_last_lower__capacity_and_positive_addition b off lb Hlb Hdb H). lia.
    - assert (Hlima : lim=la) by (rewrite Hlim; rewrite Z.max_l; lia). rewrite Hlima in *. clear Hlima Hlim lim.
      destruct (Z.eq_dec la 1).
      + subst la. change (1 <= EquationDecimal a 0 1). lia.
      + destruct Hta; [contradiction|].
        pose proof (decimal_last_lower__capacity_and_positive_addition old 0 la Hla Hda H). lia. }
  apply signed_nonzero__capacity_and_positive_addition; try assumption.
  intro Hz.
  pose proof (decimal_prefix_step__capacity_and_positive_addition a 0 (lim-1) ltac:(lia)) as Hstep.
  replace (lim-1+1) with lim in Hstep by lia.
  replace (0+(lim-1)) with (lim-1) in Hstep by lia.
  rewrite Hz in Hstep.
  pose proof (decimal_magnitude_bounds__capacity_and_positive_addition a 0 (lim-1) ltac:(lia) ltac:(intros j Hj; replace (0+j) with j by lia; apply Hdigits; lia)). nia.
Qed.
Lemma decimal_update_prefix__capacity_and_positive_addition : forall a k v,
  0 <= k < Zlength a ->
  EquationDecimal (replace_Znth k v a) 0 (k+1) = EquationDecimal a 0 k + v*10^k.
Proof.
  intros a k v Hk. rewrite decimal_prefix_step__capacity_and_positive_addition by lia.
  replace (0+k) with k by lia. rewrite Znth_replace_Znth_Same by assumption.
  f_equal. apply decimal_ext__capacity_and_positive_addition. intros j Hj.
  replace (0+j) with j by lia. rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma decimal_zero__decimal_multiplication_step : forall a off,
  EquationDecimal a off 0 = 0.
Proof. intros; unfold EquationDecimal; apply sum_Z_range_empty; lia. Qed.
Lemma decimal_prefix_step__decimal_multiplication_step : forall a off k,
  0 <= k ->
  EquationDecimal a off (k+1) =
  EquationDecimal a off k + Znth (off+k) a 0 * 10^k.
Proof.
  intros a off k Hk. unfold EquationDecimal.
  rewrite (sum_Z_range_split 0 k (k+1)) by lia.
  rewrite (sum_Z_range_cons k (k+1)) by lia.
  rewrite (sum_Z_range_empty (k+1) (k+1)) by lia. ring.
Qed.
Lemma decimal_ext__decimal_multiplication_step : forall a b off k,
  (forall j, 0 <= j < k -> Znth (off+j) a 0 = Znth (off+j) b 0) ->
  EquationDecimal a off k = EquationDecimal b off k.
Proof.
  intros; unfold EquationDecimal. apply sum_Z_range_ext.
  intros; rewrite H by assumption; reflexivity.
Qed.
Lemma decimal_update__decimal_multiplication_step : forall a i v,
  0 <= i < Zlength a ->
  EquationDecimal (replace_Znth i v a) 0 (i+1) =
  EquationDecimal a 0 i + v*10^i.
Proof.
  intros a i v Hi. rewrite decimal_prefix_step__decimal_multiplication_step by lia.
  rewrite Z.add_0_l, Znth_replace_Znth_Same by assumption.
  assert (Hprefix: EquationDecimal (replace_Znth i v a) 0 i = EquationDecimal a 0 i).
  { apply decimal_ext__decimal_multiplication_step. intros j Hj.
    rewrite Z.add_0_l. apply Znth_replace_Znth_Diff; lia. }
  rewrite Hprefix; reflexivity.
Qed.
Lemma multiplication_step__decimal_multiplication_step : forall a old i len x carry,
  0 <= i < len -> len <= Zlength a -> 1 <= x -> 0 <= carry < x ->
  (forall j, 0 <= j < len -> 0 <= Znth j a 0 <= 9) ->
  (forall j, i <= j < len -> Znth j a 0 = Znth j old 0) ->
  EquationDecimal a 0 i + carry*10^i = EquationDecimal old 0 i*x ->
  let t := Znth i a 0*x+carry in
  0 <= Z.quot t 10 < x /\
  EquationDecimal (replace_Znth i (Z.rem t 10) a) 0 (i+1) +
    Z.quot t 10 * 10^(i+1) = EquationDecimal old 0 (i+1)*x /\
  (forall j, i+1 <= j < len ->
    Znth j (replace_Znth i (Z.rem t 10) a) 0 = Znth j old 0) /\
  (forall j, 0 <= j < len ->
    0 <= Znth j (replace_Znth i (Z.rem t 10) a) 0 <= 9).
Proof.
  intros a old i len x carry Hi Hlen Hx Hcarry Hdigits Hsuffix Heq t.
  pose proof (Hdigits i Hi) as Hd.
  assert (Ht: 0 <= t < 10*x) by (unfold t; nia).
  rewrite Z.quot_div_nonneg by lia.
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound t 10 ltac:(lia)) as Hr.
  pose proof (Z.div_mod t 10 ltac:(lia)) as Hdm.
  assert (Hdiv: 0 <= t/10 < x).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  split; [exact Hdiv|]. split.
  - rewrite decimal_update__decimal_multiplication_step by lia.
    rewrite decimal_prefix_step__decimal_multiplication_step by lia.
    rewrite Z.add_0_l.
    rewrite <- (Hsuffix i ltac:(lia)).
    rewrite Z.pow_add_r by lia. cbn [Z.pow]. nia.
  - split.
    + intros j Hj. rewrite Znth_replace_Znth_Diff by lia. apply Hsuffix; lia.
    + intros j Hj. destruct (Z.eq_dec i j) as [He|Hne].
      * subst j. rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hdigits; assumption.
Qed.
Lemma decimal_prefix_step__decimal_multiplication_carry : forall a off k,
  0 <= k -> EquationDecimal a off (k+1) =
  EquationDecimal a off k + Znth (off+k) a 0 * 10^k.
Proof. intros; unfold EquationDecimal; rewrite (sum_Z_range_extend_right 0 k (fun i => Znth (off+i) a 0 * 10^i)) by lia; reflexivity. Qed.
Lemma decimal_zero__decimal_multiplication_carry : forall a off,
 EquationDecimal a off 0 = 0.
Proof. intros; unfold EquationDecimal; apply sum_Z_range_empty; lia. Qed.
Lemma decimal_one__decimal_multiplication_carry : forall a off,
 EquationDecimal a off 1 = Znth off a 0.
Proof.
 intros; replace 1 with (0+1) by lia.
 rewrite decimal_prefix_step__decimal_multiplication_carry by lia.
 rewrite decimal_zero__decimal_multiplication_carry. cbn. rewrite Z.add_0_r. ring.
Qed.
Lemma decimal_bounds__decimal_multiplication_carry : forall k a off,
 0 <= k -> (forall j, 0 <= j < k -> 0 <= Znth (off+j) a 0 <= 9) ->
 0 <= EquationDecimal a off k < 10^k.
Proof.
 intros k. assert (HH : forall t:nat, forall a off,
 (forall j, 0 <= j < Z.of_nat t -> 0 <= Znth (off+j) a 0 <= 9) ->
 0 <= EquationDecimal a off (Z.of_nat t) < 10^(Z.of_nat t)).
 { induction t as [|t IH]; intros a off Hd.
   - rewrite decimal_zero__decimal_multiplication_carry; cbn; lia.
   - rewrite Nat2Z.inj_succ; change (Z.succ (Z.of_nat t)) with (Z.of_nat t+1).
     rewrite decimal_prefix_step__decimal_multiplication_carry by lia.
     specialize (IH a off ltac:(intros; apply Hd; lia)).
     specialize (Hd (Z.of_nat t) ltac:(lia)).
     rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. nia. }
 intros a off Hk Hd. rewrite <- (Z2Nat.id k Hk). apply HH.
 intros j Hj; apply Hd; rewrite Z2Nat.id in Hj by lia; exact Hj.
Qed.
Lemma decimal_magnitude_bounds__decimal_multiplication_carry : forall a off k,
 EquationMagnitude a off k ->
 0 <= EquationDecimal a off k < 10^k /\
 (k > 1 -> 10^(k-1) <= EquationDecimal a off k).
Proof.
 intros a off k [Hk [Hd Hlead]]. split.
 - apply decimal_bounds__decimal_multiplication_carry; auto; lia.
 - intros Hgt. replace k with ((k-1)+1) at 2 by lia.
   rewrite decimal_prefix_step__decimal_multiplication_carry by lia.
   pose proof (decimal_bounds__decimal_multiplication_carry (k-1) a off ltac:(lia)
     ltac:(intros; apply Hd; lia)) as Hb.
   specialize (Hd (k-1) ltac:(lia)).
   destruct Hlead as [Heq|Hlead]; [lia|].
   replace (off+(k-1)) with (off+k-1) in * by lia.
   pose proof (Z.pow_pos_nonneg 10 (k-1) ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma decimal_canonical_zero__decimal_multiplication_carry : forall a off k,
 EquationMagnitude a off k -> EquationDecimal a off k = 0 ->
 k=1 /\ Znth off a 0=0.
Proof.
 intros a off k Hmag Hz.
 pose proof (decimal_magnitude_bounds__decimal_multiplication_carry a off k Hmag) as [_ Hlo].
 destruct Hmag as [Hk _]. assert (k=1).
 { destruct (Z.eq_dec k 1); auto. specialize (Hlo ltac:(lia)).
   pose proof (Z.pow_pos_nonneg 10 (k-1) ltac:(lia) ltac:(lia)). nia. }
 subst k. rewrite decimal_one__decimal_multiplication_carry in Hz. auto.
Qed.
Lemma decimal_update__decimal_multiplication_carry : forall a k v,
 0<=k<Zlength a -> EquationDecimal (replace_Znth k v a) 0 (k+1) =
 EquationDecimal a 0 k + v*10^k.
Proof.
 intros a k v Hk. rewrite decimal_prefix_step__decimal_multiplication_carry by lia.
 replace (0+k) with k by lia. rewrite Znth_replace_Znth_Same by lia.
 unfold EquationDecimal. f_equal. apply sum_Z_range_ext. intros j Hj.
 rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma multiplication_normalization__decimal_multiplication_carry : forall a old k x,
 EquationMagnitude old 0 k -> 1<=x ->
 (forall j,0<=j<k -> 0<=Znth j a 0<=9) ->
 EquationDecimal a 0 k = EquationDecimal old 0 k*x -> EquationMagnitude a 0 k.
Proof.
 intros a old k x Hold Hx Ha Heq. destruct Hold as [Hk [Hdigits Hlead]].
 split; [lia|]. split; [intros j Hj; replace (0+j) with j by lia; auto|].
 destruct (Z.eq_dec k 1) as [->|Hne]; [auto|]. right. intros Hzero.
 assert (Hmag : EquationMagnitude old 0 k) by (exact (conj Hk (conj Hdigits Hlead))).
 pose proof (decimal_magnitude_bounds__decimal_multiplication_carry old 0 k Hmag) as [Hb Hlo].
 specialize (Hlo ltac:(lia)).
 replace k with ((k-1)+1) in Heq at 1 by lia.
 rewrite decimal_prefix_step__decimal_multiplication_carry in Heq by lia.
 replace (0+(k-1)) with (0+k-1) in Heq by lia. rewrite Hzero in Heq.
 pose proof (decimal_bounds__decimal_multiplication_carry (k-1) a 0 ltac:(lia)
  ltac:(intros j Hj; replace (0+j) with j by lia; apply Ha; lia)). nia.
Qed.
Lemma carry_decomposition__decimal_multiplication_carry : forall a k c,
 0<=k<Zlength a -> 0<=c ->
 EquationDecimal (replace_Znth k (Z.rem c 10) a) 0 (k+1) +
 (c ÷ 10)*10^(k+1) = EquationDecimal a 0 k + c*10^k.
Proof.
 intros a k c Hk Hc. rewrite Z.rem_mod_nonneg by lia. rewrite decimal_update__decimal_multiplication_carry by lia.
 rewrite Z.quot_div_nonneg by lia. rewrite Z.pow_add_r by lia.
 pose proof (Z.div_mod c 10 ltac:(lia)). cbn. nia.
Qed.
Lemma scaled_carry__decimal_multiplication_carry : forall c k i,
 0<c -> i<=k -> c*10^(k-i)<1000000 -> k+1<=i+6.
Proof.
 intros c k i Hc Hki Hbound. destruct (Z_le_gt_dec (k+1) (i+6)); auto.
 pose proof (Z.pow_le_mono_r 10 6 (k-i) ltac:(lia) ltac:(lia)) as Hpow.
 change (1000000 <= 10^(k-i)) in Hpow. nia.
Qed.
Lemma decimal_empty__decimal_addition_entry : forall digits offset,
  EquationDecimal digits offset 0 = 0.
Proof.
  intros digits offset. unfold EquationDecimal.
  apply sum_Z_range_empty. apply Z.le_refl.
Qed.
Lemma decimal_prefix_step__decimal_addition_step : forall ds o i,
  0 <= i -> EquationDecimal ds o (i+1) =
  EquationDecimal ds o i + Znth (o+i) ds 0 * 10^i.
Proof.
  intros ds o i Hi. unfold EquationDecimal.
  rewrite sum_Z_range_extend_right by lia. reflexivity.
Qed.
Lemma decimal_ext__decimal_addition_step : forall ds es o p len,
  (forall j, 0 <= j < len -> Znth (o+j) ds 0 = Znth (p+j) es 0) ->
  EquationDecimal ds o len = EquationDecimal es p len.
Proof.
  intros ds es o p len H. unfold EquationDecimal.
  apply Sum.sum_ext. intros j Hj. rewrite H by exact Hj. reflexivity.
Qed.
Lemma decimal_update__decimal_addition_step : forall a i d,
  0 <= i < Zlength a ->
  EquationDecimal (replace_Znth i d a) 0 (i+1) =
  EquationDecimal a 0 i + d*10^i.
Proof.
  intros a i d Hi.
  rewrite decimal_prefix_step__decimal_addition_step by lia.
  rewrite Z.add_0_l, Znth_replace_Znth_Same by lia.
  f_equal. apply decimal_ext__decimal_addition_step.
  intros j Hj. rewrite !Z.add_0_l.
  rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma decimal_truncated_step__decimal_addition_step : forall ds o i len d,
  0 <= i -> 0 <= len ->
  (i < len -> d = Znth (o+i) ds 0) -> (len <= i -> d = 0) ->
  EquationDecimal ds o (Z.min (i+1) len) =
  EquationDecimal ds o (Z.min i len) + d*10^i.
Proof.
  intros ds o i len d Hi Hl Hd Hz.
  destruct (Z_lt_ge_dec i len).
  - rewrite !Z.min_l by lia. rewrite Hd by lia.
    apply decimal_prefix_step__decimal_addition_step; lia.
  - rewrite !Z.min_r by lia. rewrite Hz by lia. ring.
Qed.
Lemma decimal_add_step__decimal_addition_step : forall a old ds o al bl i c da db,
  0 <= i < Zlength a -> 0 <= al <= Zlength a -> 0 <= bl -> 0 <= c <= 1 ->
  0 <= da <= 9 -> 0 <= db <= 9 ->
  (i < al -> da = Znth i a 0) -> (al <= i -> da = 0) ->
  (i < bl -> db = Znth (o+i) ds 0) -> (bl <= i -> db = 0) ->
  EquationDecimal a 0 i + c*10^i =
    EquationDecimal old 0 (Z.min i al) + EquationDecimal ds o (Z.min i bl) ->
  (forall j, i <= j < al -> Znth j a 0 = Znth j old 0) ->
  (forall j, 0 <= j < i -> 0 <= Znth j a 0 <= 9) ->
  0 <= Z.quot (da+db+c) 10 <= 1 /\
  EquationDecimal (replace_Znth i (Z.rem (da+db+c) 10) a) 0 (i+1) +
    Z.quot (da+db+c) 10 * 10^(i+1) =
    EquationDecimal old 0 (Z.min (i+1) al) + EquationDecimal ds o (Z.min (i+1) bl) /\
  (forall j, i+1 <= j < al ->
    Znth j (replace_Znth i (Z.rem (da+db+c) 10) a) 0 = Znth j old 0) /\
  (forall j, 0 <= j < i+1 ->
    0 <= Znth j (replace_Znth i (Z.rem (da+db+c) 10) a) 0 <= 9).
Proof.
  intros a old ds o al bl i c da db Hi Hal Hbl Hc Ha Hb Hda Hza Hdb Hzb
    Heq Hsuffix Hdigits.
  assert (Hs : 0 <= da+db+c < 20) by lia.
  assert (Hq : 0 <= Z.quot (da+db+c) 10 <= 1).
  { rewrite Z.quot_div_nonneg by lia. split.
    - apply Z.div_pos; lia.
    - assert (Z.div (da+db+c) 10 < 2).
      { apply Z.div_lt_upper_bound; lia. } lia. }
  assert (Hr : 0 <= Z.rem (da+db+c) 10 <= 9).
  { rewrite Z.rem_mod_nonneg by lia.
    pose proof (Z.mod_pos_bound (da+db+c) 10 ltac:(lia)). lia. }
  split; [exact Hq|]. split.
  - rewrite decimal_update__decimal_addition_step by exact Hi.
    rewrite (decimal_truncated_step__decimal_addition_step old 0 i al da)
      by (try lia; intros; rewrite Z.add_0_l; rewrite <- Hsuffix by lia; apply Hda; lia).
    rewrite (decimal_truncated_step__decimal_addition_step ds o i bl db)
      by (try lia; assumption).
    assert (Hp : 10^(i+1) = 10 * 10^i).
    { replace (i+1) with (Z.succ i) by lia. apply Z.pow_succ_r; lia. }
    rewrite Hp, Z.quot_div_nonneg, Z.rem_mod_nonneg by lia.
    pose proof (Z.div_mod (da+db+c) 10 ltac:(lia)) as Hdiv. nia.
  - split.
    + intros j Hj. rewrite Znth_replace_Znth_Diff by lia. apply Hsuffix; lia.
    + intros j Hj. destruct (Z.eq_dec j i); subst.
      * rewrite Znth_replace_Znth_Same by exact Hi. exact Hr.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hdigits; lia.
Qed.
Lemma decimal_prefix_step__decimal_subtraction_accumulator : forall ds off i,
  0 <= i ->
  EquationDecimal ds off (i+1) = EquationDecimal ds off i + Znth (off+i) ds 0 * 10^i.
Proof.
  intros ds off i Hi. unfold EquationDecimal. exact (sum_Z_range_extend_right 0 i (fun j => Znth (off+j) ds 0 * 10^j) Hi).
Qed.
Lemma decimal_ext__decimal_subtraction_accumulator : forall a b off len,
  (forall j, 0 <= j < len -> Znth (off+j) a 0 = Znth (off+j) b 0) ->
  EquationDecimal a off len = EquationDecimal b off len.
Proof.
  intros a b off len H. unfold EquationDecimal.
  apply sum_Z_range_ext. intros j Hj. rewrite H by exact Hj. reflexivity.
Qed.
Lemma decimal_zero__decimal_subtraction_accumulator : forall ds off,
  EquationDecimal ds off 0 = 0.
Proof. intros. unfold EquationDecimal. apply sum_Z_range_empty. lia. Qed.
Lemma decimal_replace_step__decimal_subtraction_accumulator : forall a i v,
  0 <= i < Zlength a ->
  EquationDecimal (replace_Znth i v a) 0 (i+1) = EquationDecimal a 0 i + v*10^i.
Proof.
  intros a i v Hi.
  rewrite decimal_prefix_step__decimal_subtraction_accumulator by lia.
  rewrite Z.add_0_l, Znth_replace_Znth_Same by lia.
  f_equal. apply decimal_ext__decimal_subtraction_accumulator.
  intros j Hj. rewrite Z.add_0_l.
  apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma decimal_capped_step__decimal_subtraction_accumulator : forall ds off i blen db,
  0 <= i -> 0 <= blen ->
  (i < blen /\ db = Znth (off+i) ds 0 \/ blen <= i /\ db = 0) ->
  EquationDecimal ds off (Z.min (i+1) blen) =
  EquationDecimal ds off (Z.min i blen) + db*10^i.
Proof.
  intros ds off i blen db Hi Hb [[Hlt ->]|[Hge ->]].
  - rewrite !Z.min_l by lia. apply decimal_prefix_step__decimal_subtraction_accumulator. lia.
  - rewrite !Z.min_r by lia. ring.
Qed.
Lemma decimal_sub_step__decimal_subtraction_accumulator : forall a old ds off alen blen i borrow db v nb,
  0 <= i < alen -> alen <= Zlength a -> 0 <= blen ->
  EquationDecimal a 0 i - borrow*10^i =
    EquationDecimal old 0 i - EquationDecimal ds off (Z.min i blen) ->
  (forall j, i <= j < alen -> Znth j a 0 = Znth j old 0) ->
  (forall j, 0 <= j < i -> 0 <= Znth j a 0 <= 9) ->
  (i < blen /\ db = Znth (off+i) ds 0 \/ blen <= i /\ db = 0) ->
  0 <= v <= 9 ->
  v - nb*10 = Znth i a 0 - db - borrow ->
  (EquationDecimal (replace_Znth i v a) 0 (i+1) - nb*10^(i+1) =
    EquationDecimal old 0 (i+1) - EquationDecimal ds off (Z.min (i+1) blen)) /\
  (forall j, i+1 <= j < alen -> Znth j (replace_Znth i v a) 0 = Znth j old 0) /\
  (forall j, 0 <= j < i+1 -> 0 <= Znth j (replace_Znth i v a) 0 <= 9).
Proof.
  intros a old ds off alen blen i borrow db v nb Hi Hlen Hb Heq Hsame Hbound Hdb Hv Hstep.
  split.
  - rewrite decimal_replace_step__decimal_subtraction_accumulator by lia.
    rewrite decimal_prefix_step__decimal_subtraction_accumulator by lia.
    rewrite (decimal_capped_step__decimal_subtraction_accumulator ds off i blen db ltac:(lia) Hb Hdb).
    rewrite Z.add_0_l, <- Hsame by lia.
    rewrite Z.pow_add_r by lia. cbn [Z.pow]. nia.
  - split.
    + intros j Hj. rewrite Znth_replace_Znth_Diff by lia. apply Hsame. lia.
    + intros j Hj. destruct (Z.eq_dec i j) as [<-|Hne].
      * rewrite Znth_replace_Znth_Same by lia. exact Hv.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hbound. lia.
Qed.
Lemma decimal_zero__decimal_subtraction_coefficient : forall ds off,
  EquationDecimal ds off 0 = 0.
Proof. intros. unfold EquationDecimal. apply sum_Z_range_empty. lia. Qed.
Lemma decimal_prefix_step__decimal_subtraction_coefficient : forall ds off i,
  0 <= i -> EquationDecimal ds off (i+1) =
  EquationDecimal ds off i + Znth (off+i) ds 0 * 10^i.
Proof.
  intros. unfold EquationDecimal.
  rewrite (sum_Z_range_extend_right 0 i (fun j => Znth (off+j) ds 0 * 10^j)) by lia.
  reflexivity.
Qed.
Lemma decimal_ext__decimal_subtraction_coefficient : forall a b off i,
  (forall j, 0 <= j < i -> Znth (off+j) a 0 = Znth (off+j) b 0) ->
  EquationDecimal a off i = EquationDecimal b off i.
Proof. intros. unfold EquationDecimal. apply sum_ext. intros. rewrite H by assumption. reflexivity. Qed.
Lemma decimal_replace_prefix__decimal_subtraction_coefficient : forall a i v,
  0 <= i < Zlength a ->
  EquationDecimal (replace_Znth i v a) 0 (i+1) = EquationDecimal a 0 i + v*10^i.
Proof.
  intros a i v Hi. rewrite decimal_prefix_step__decimal_subtraction_coefficient by lia.
  replace (0+i) with i by lia. rewrite Znth_replace_Znth_Same by lia.
  rewrite (decimal_ext__decimal_subtraction_coefficient (replace_Znth i v a) a 0 i).
  - reflexivity.
  - intros j Hj. replace (0+j) with j by lia.
    apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma decimal_reverse_sub_step__decimal_subtraction_coefficient :
  forall ds a old off len i borrow u v next,
  0 <= i < Zlength a -> 0 <= len <= Zlength a ->
  0 <= v <= 9 ->
  (i < len -> u = Znth i a 0) -> (len <= i -> u = 0) ->
  (forall j, i <= j < len -> Znth j a 0 = Znth j old 0) ->
  (forall j, 0 <= j < i -> 0 <= Znth j a 0 <= 9) ->
  EquationDecimal a 0 i - borrow*10^i =
    EquationDecimal ds off i - EquationDecimal old 0 (Z.min i len) ->
  v = Znth (off+i) ds 0-u-borrow+10*next ->
  (EquationDecimal (replace_Znth i v a) 0 (i+1) - next*10^(i+1) =
    EquationDecimal ds off (i+1)-EquationDecimal old 0 (Z.min (i+1) len)) /\
  (forall j, i+1 <= j < len -> Znth j (replace_Znth i v a) 0 = Znth j old 0) /\
  (forall j, 0 <= j < i+1 -> 0 <= Znth j (replace_Znth i v a) 0 <= 9).
Proof.
  intros ds a old off len i borrow u v next Hi Hl Hv Hu Hz Hsuffix Hdigits Heq Hupd.
  split.
  - rewrite decimal_replace_prefix__decimal_subtraction_coefficient by lia.
    rewrite decimal_prefix_step__decimal_subtraction_coefficient by lia.
    rewrite Z.pow_add_r by lia. change (10^1) with 10.
    destruct (Z_lt_ge_dec i len) as [Hlt|Hge].
    + rewrite Z.min_l in Heq by lia. rewrite Z.min_l by lia.
      rewrite decimal_prefix_step__decimal_subtraction_coefficient by lia.
      replace (0+i) with i by lia.
      specialize (Hu Hlt). specialize (Hsuffix i ltac:(lia)). nia.
    + rewrite Z.min_r in Heq by lia. rewrite Z.min_r by lia.
      specialize (Hz ltac:(lia)). nia.
  - split.
    + intros j Hj. rewrite Znth_replace_Znth_Diff by lia. apply Hsuffix. lia.
    + intros j Hj. destruct (Z.eq_dec j i) as [->|Hne].
      * rewrite Znth_replace_Znth_Same by lia. exact Hv.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hdigits. lia.
Qed.
Lemma decimal_prefix_step__decimal_subtraction_exits : forall ds o k,
  0 <= k -> EquationDecimal ds o (k+1) =
  EquationDecimal ds o k + Znth (o+k) ds 0 * 10^k.
Proof.
  intros. unfold EquationDecimal. rewrite sum_Z_range_extend_right by lia. reflexivity.
Qed.
Lemma decimal_magnitude_bounds__decimal_subtraction_exits : forall ds o k,
  0 <= k -> (forall j, 0 <= j < k -> 0 <= Znth (o+j) ds 0 <= 9) ->
  0 <= EquationDecimal ds o k < 10^k.
Proof.
  intros ds o k Hk. remember (Z.to_nat k) as t eqn:Ht.
  assert (k=Z.of_nat t) by lia. subst k. clear Ht Hk. induction t as [|t IH].
  - intros. unfold EquationDecimal. rewrite sum_Z_range_empty by lia. simpl. lia.
  - intros Hb. rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat t)) with (Z.of_nat t+1) in * by lia.
    rewrite decimal_prefix_step__decimal_subtraction_exits by lia.
    specialize (IH ltac:(intros; apply Hb; lia)).
    specialize (Hb (Z.of_nat t) ltac:(lia)).
    rewrite Z.pow_add_r by lia. simpl. pose proof (Z.pow_pos_nonneg 10 (Z.of_nat t) ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma canonical_lower__decimal_subtraction_exits : forall ds o k,
  EquationMagnitude ds o k -> 1 < k -> 10^(k-1) <= EquationDecimal ds o k.
Proof.
  intros ds o k [Hk [Hb Hlead]] Hgt.
  replace k with ((k-1)+1) at 2 by lia.
  rewrite decimal_prefix_step__decimal_subtraction_exits by lia.
  pose proof (decimal_magnitude_bounds__decimal_subtraction_exits ds o (k-1) ltac:(lia)
    ltac:(intros; apply Hb; lia)) as Hp.
  specialize (Hb (k-1) ltac:(lia)).
  replace (o+(k-1)) with (o+k-1) in * by lia.
  destruct Hlead; [lia|]. pose proof (Z.pow_pos_nonneg 10 (k-1) ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma canonical_length_order__decimal_subtraction_exits : forall a b oa ob la lb,
  EquationMagnitude a oa la -> EquationMagnitude b ob lb ->
  EquationDecimal a oa la <= EquationDecimal b ob lb -> la <= lb.
Proof.
  intros a b oa ob la lb Ha Hb Hle.
  destruct (Z_le_gt_dec la lb); auto.
  pose proof Ha as [Hla [Hda _]]. pose proof Hb as [Hlb [Hdb _]].
  pose proof (decimal_magnitude_bounds__decimal_subtraction_exits b ob lb ltac:(lia) Hdb).
  pose proof (canonical_lower__decimal_subtraction_exits a oa la Ha ltac:(lia)).
  assert (10^lb <= 10^(la-1)). { apply Z.pow_le_mono_r; lia. }
  lia.
Qed.
Lemma suffix_step__decimal_subtraction_exits : forall c d n x,
  0 <= d <= n -> EquationSuffix c (d-1) n x =
  Znth d c 0 + EquationSuffix c d n x * x.
Proof.
  intros c d n x Hd. unfold EquationSuffix.
  replace (d-1+1) with d by lia.
  rewrite sum_Z_range_cons by lia.
  replace (d-(d-1)-1) with 0 by lia. rewrite Z.pow_0_r, Z.mul_1_r.
  f_equal.
  rewrite <- sum_Z_range_factor_r.
  apply sum_Z_range_ext. intros j Hj.
  replace (j-(d-1)-1) with ((j-d-1)+1) by lia.
  rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. ring.
Qed.
Lemma completed_subtraction__decimal_subtraction_exits : forall a l b u v,
  0 <= l -> (forall j, 0 <= j < l -> 0 <= Znth j a 0 <= 9) ->
  0 <= b <= 1 -> 0 <= u-v ->
  EquationDecimal a 0 l - b*10^l = u-v -> b=0.
Proof.
  intros a l b u v Hl Hb Hbor Hdiff Heq.
  pose proof (decimal_magnitude_bounds__decimal_subtraction_exits a 0 l Hl
    ltac:(intros; replace (0+j) with j by lia; auto)).
  destruct (Z.eq_dec b 0); auto. assert (b=1) by lia. subst. nia.
Qed.
Lemma decimal_prefix_step__decimal_trimming_and_zero : forall ds off len,
  0 <= len ->
  EquationDecimal ds off (len+1) =
  EquationDecimal ds off len + Znth (off+len) ds 0 * 10^len.
Proof.
  intros ds off len Hlen. unfold EquationDecimal.
  exact (sum_Z_range_extend_right 0 len (fun i => Znth (off+i) ds 0 * 10^i) Hlen).
Qed.
Lemma decimal_one__decimal_trimming_and_zero : forall ds off,
  EquationDecimal ds off 1 = Znth off ds 0.
Proof.
  intros ds off.
  replace 1 with (0+1) by lia.
  rewrite decimal_prefix_step__decimal_trimming_and_zero by lia.
  unfold EquationDecimal.
  rewrite sum_Z_range_empty by lia.
  replace (off+0) with off by lia. simpl. lia.
Qed.
Lemma signed_one__decimal_trimming_and_zero : forall ds sign,
  0 <= Znth 0 ds 0 <= 9 -> -1 <= sign <= 1 ->
  (sign = 0 <-> Znth 0 ds 0 = 0) ->
  EquationSignedDigits ds 1 sign.
Proof.
  intros ds sign Hd Hs Hz. unfold EquationSignedDigits, EquationMagnitude.
  rewrite decimal_one__decimal_trimming_and_zero.
  split.
  - split; [lia|]. split.
    + intros j Hj. assert (j=0) by lia. subst j. exact Hd.
    + left. reflexivity.
  - split; assumption.
Qed.
Lemma decimal_ext__coefficient_copy_and_zero : forall a b oa ob len,
  (forall j, 0 <= j < len -> Znth (oa+j) a 0 = Znth (ob+j) b 0) ->
  EquationDecimal a oa len = EquationDecimal b ob len.
Proof.
  intros a b oa ob len H. unfold EquationDecimal.
  apply sum_Z_range_ext. intros j Hj. rewrite H by exact Hj. reflexivity.
Qed.
Lemma suffix_step__coefficient_copy_and_zero : forall cs d n x,
  0 <= d <= n ->
  EquationSuffix cs (d-1) n x = Znth d cs 0 + EquationSuffix cs d n x * x.
Proof.
  intros cs d n x Hd. unfold EquationSuffix.
  replace (d-1+1) with d by lia.
  rewrite (sum_Z_range_cons d (n+1)) by lia.
  replace (d-(d-1)-1) with 0 by lia.
  rewrite Z.pow_0_r, Z.mul_1_r.
  f_equal. rewrite <- sum_Z_range_factor_r.
  apply sum_Z_range_ext. intros j Hj.
  replace (j-(d-1)-1) with ((j-d-1)+1) by lia.
  rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. ring.
Qed.
Lemma copied_coefficient__coefficient_copy_and_zero : forall ds ls ss cs n d a,
  EquationRepresentation ds ls ss cs n -> 0 <= d <= n ->
  (forall j, 0 <= j < Znth d ls 0 -> Znth j a 0 = Znth (d*10001+j) ds 0) ->
  EquationSignedDigits a (Znth d ls 0) (Znth d ss 0) /\
  Znth d ss 0 * EquationDecimal a 0 (Znth d ls 0) = Znth d cs 0.
Proof.
  intros ds ls ss cs n d a Hrep Hd Hcopy.
  destruct Hrep as [_ [_ Hrep]].
  specialize (Hrep d Hd). destruct Hrep as [Hlen [Hmag [Hsign [Hz Hval]]]].
  assert (Heq : EquationDecimal a 0 (Znth d ls 0) = EquationDecimal ds (d*10001) (Znth d ls 0)).
  { apply decimal_ext__coefficient_copy_and_zero. intros j Hj.
    replace (0+j) with j by lia. apply Hcopy; exact Hj. }
  split.
  - unfold EquationSignedDigits. split.
    + destruct Hmag as [Hpos [Hdigits Htop]]. unfold EquationMagnitude.
      split; [exact Hpos|]. split.
      * intros j Hj. replace (0+j) with j by lia. rewrite Hcopy by exact Hj. exact (Hdigits j Hj).
      * destruct Htop as [Hone|Htop]; [left; exact Hone|right].
        replace (0+Znth d ls 0-1) with (Znth d ls 0-1) by lia.
        rewrite Hcopy by lia.
        replace (d*10001+(Znth d ls 0-1)) with (d*10001+Znth d ls 0-1) by lia.
        exact Htop.
    + split; [exact Hsign|]. rewrite Heq. exact Hz.
  - rewrite Heq. symmetry. exact Hval.
Qed.
Lemma decimal_zero_digit__exact_initial_and_final : forall a,
  0 < Zlength (replace_Znth 0 0 a) ->
  EquationSignedDigits (replace_Znth 0 0 a) 1 0.
Proof.
  intros a Hlen.
  destruct a as [|head tail].
  - cbn in Hlen. lia.
  - assert (Hd : Znth 0 (replace_Znth 0 0 (head :: tail)) 0 = 0)
      by reflexivity.
    assert (Hv : EquationDecimal (replace_Znth 0 0 (head :: tail)) 0 1 = 0).
    { unfold EquationDecimal.
      rewrite sum_Z_range_cons by lia.
      rewrite sum_Z_range_empty by lia.
      cbn. reflexivity. }
    unfold EquationSignedDigits, EquationMagnitude.
    split.
    + split; [lia|]. split.
      * intros i Hi. assert (i=0) by lia. subst. cbn. lia.
      * left. reflexivity.
    + split; [lia|]. rewrite Hv. tauto.
Qed.
Lemma suffix_empty_and_polynomial__exact_initial_and_final : forall coeffs n x,
  Zlength coeffs = n+1 ->
  EquationSuffix coeffs n n x = 0 /\
  EquationSuffix coeffs (-1) n x = EquationPolynomial coeffs x.
Proof.
  intros coeffs n x Hlen. unfold EquationSuffix, EquationPolynomial.
  split.
  - apply sum_Z_range_empty. lia.
  - replace (-1+1) with 0 by lia.
    replace (n+1) with (Zlength coeffs) by lia.
    apply sum_Z_range_ext. intros i Hi.
    replace (i - -1 - 1) with i by lia. reflexivity.
Qed.
Lemma signed_final_zero__exact_initial_and_final : forall coeffs a len sign degree n x,
  Zlength coeffs = n+1 -> -1 <= degree -> degree < 0 ->
  EquationSignedDigits a len sign ->
  sign * EquationDecimal a 0 len = EquationSuffix coeffs degree n x ->
  (sign = 0 <-> EquationPolynomial coeffs x = 0).
Proof.
  intros coeffs a len sign degree n x Hlen Hlo Hhi Hsigned Heq.
  assert (degree = -1) by lia. subst degree.
  destruct (suffix_empty_and_polynomial__exact_initial_and_final coeffs n x Hlen)
    as [_ Hpoly]. rewrite Hpoly in Heq.
  destruct Hsigned as [Hmag [Hsign Hz]].
  split.
  - intro Hzero. subst sign. simpl in Heq. lia.
  - intro Hzero. rewrite Hzero in Heq.
    destruct (Z.eq_dec sign 0); [assumption|].
    assert (EquationDecimal a 0 len = 0) by nia.
    apply Hz. assumption.
Qed.
Lemma decimal_prefix_step__decimal_comparison : forall ds off n,
  0 <= n -> EquationDecimal ds off (n+1) =
  EquationDecimal ds off n + Znth (off+n) ds 0 * 10^n.
Proof.
  intros ds off n Hn. unfold EquationDecimal.
  rewrite (sum_Z_range_extend_right 0 n (fun i => Znth (off+i) ds 0 * 10^i)) by lia.
  reflexivity.
Qed.
Lemma decimal_prefix_bounds__decimal_comparison : forall ds off n,
  0 <= n ->
  (forall j, 0 <= j < n -> 0 <= Znth (off+j) ds 0 <= 9) ->
  0 <= EquationDecimal ds off n < 10^n.
Proof.
  intros ds off n Hn.
  assert (H : forall k : nat,
    (forall j, 0 <= j < Z.of_nat k -> 0 <= Znth (off+j) ds 0 <= 9) ->
    0 <= EquationDecimal ds off (Z.of_nat k) < 10^(Z.of_nat k)).
  { induction k as [|k IH]; intros Hd.
    - unfold EquationDecimal. rewrite sum_Z_range_empty by lia. simpl. lia.
    - rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat k)) with (Z.of_nat k+1) by lia.
      rewrite decimal_prefix_step__decimal_comparison by lia.
      specialize (IH ltac:(intros; apply Hd; lia)).
      specialize (Hd (Z.of_nat k) ltac:(lia)).
      rewrite Z.pow_add_r by lia. simpl.
      pose proof (Z.pow_pos_nonneg 10 (Z.of_nat k) ltac:(lia) ltac:(lia)). nia. }
  rewrite <- (Z2Nat.id n Hn). apply H.
Qed.
Lemma decimal_magnitude_bounds__decimal_comparison : forall ds off n,
  EquationMagnitude ds off n ->
  0 <= EquationDecimal ds off n < 10^n /\
  (1 < n -> 10^(n-1) <= EquationDecimal ds off n).
Proof.
  intros ds off n [Hn [Hd Htop]].
  split.
  - apply decimal_prefix_bounds__decimal_comparison; [lia|exact Hd].
  - intros Hbig.
    pose proof (decimal_prefix_bounds__decimal_comparison ds off (n-1) ltac:(lia)
      ltac:(intros; apply Hd; lia)) as Hlow.
    replace n with ((n-1)+1) at 2 by lia.
    rewrite decimal_prefix_step__decimal_comparison by lia.
    replace (n-1+1-1) with (n-1) by lia.
    pose proof (Hd (n-1) ltac:(lia)) as Hdigit.
    replace (off+(n-1)) with (off+n-1) in * by lia.
    destruct Htop as [Heq|Hnz]; [lia|].
    pose proof (Z.pow_pos_nonneg 10 (n-1) ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma decimal_length_lt__decimal_comparison : forall a b oa ob na nb,
  EquationMagnitude a oa na -> EquationMagnitude b ob nb -> na < nb ->
  EquationDecimal a oa na < EquationDecimal b ob nb.
Proof.
  intros a b oa ob na nb Ha Hb Hlt.
  pose proof (decimal_magnitude_bounds__decimal_comparison a oa na Ha) as [[_ Hupper] _].
  pose proof (decimal_magnitude_bounds__decimal_comparison b ob nb Hb) as [_ Hlower].
  pose proof Ha as [Hna _].
  specialize (Hlower ltac:(lia)).
  pose proof (Z.pow_le_mono_r 10 na (nb-1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma decimal_equal__decimal_comparison : forall a b oa ob n,
  (forall j, 0 <= j < n -> Znth (oa+j) a 0 = Znth (ob+j) b 0) ->
  EquationDecimal a oa n = EquationDecimal b ob n.
Proof.
  intros a b oa ob n H. unfold EquationDecimal.
  apply sum_Z_range_ext. intros j Hj. rewrite (H j Hj). reflexivity.
Qed.
Lemma decimal_lexicographic__decimal_comparison : forall a b oa ob n i,
  0 <= i < n ->
  (forall j, 0 <= j < n -> 0 <= Znth (oa+j) a 0 <= 9) ->
  (forall j, 0 <= j < n -> 0 <= Znth (ob+j) b 0 <= 9) ->
  (forall j, i < j < n -> Znth (oa+j) a 0 = Znth (ob+j) b 0) ->
  Znth (oa+i) a 0 < Znth (ob+i) b 0 ->
  EquationDecimal a oa n < EquationDecimal b ob n.
Proof.
  intros a b oa ob n i Hi Ha Hb Heq Hlt.
  pose proof (decimal_prefix_bounds__decimal_comparison a oa i ltac:(lia)
    ltac:(intros; apply Ha; lia)) as HlowA.
  pose proof (decimal_prefix_bounds__decimal_comparison b ob i ltac:(lia)
    ltac:(intros; apply Hb; lia)) as HlowB.
  assert (Hhigh : Sum.sum (fun j : Z => i+1 <= j < n)
      (fun j => Znth (oa+j) a 0 * 10^j) =
    Sum.sum (fun j : Z => i+1 <= j < n)
      (fun j => Znth (ob+j) b 0 * 10^j)).
  { apply sum_Z_range_ext. intros j Hj. rewrite Heq by lia. reflexivity. }
  unfold EquationDecimal at 1 2.
  rewrite (sum_Z_range_split 0 (i+1) n (fun j => Znth (oa+j) a 0 * 10^j)) by lia.
  rewrite (sum_Z_range_split 0 (i+1) n (fun j => Znth (ob+j) b 0 * 10^j)) by lia.
  rewrite Hhigh.
  change (EquationDecimal a oa (i+1) +
    Sum.sum (fun j : Z => i+1 <= j < n) (fun j => Znth (ob+j) b 0 * 10^j) <
    EquationDecimal b ob (i+1) +
    Sum.sum (fun j : Z => i+1 <= j < n) (fun j => Znth (ob+j) b 0 * 10^j)).
  rewrite !decimal_prefix_step__decimal_comparison by lia.
  pose proof (Z.pow_pos_nonneg 10 i ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma decimal_empty__decimal_modular_filter : forall ds offset,
  EquationDecimal ds offset 0 = 0.
Proof.
  intros. unfold EquationDecimal. apply sum_Z_range_empty. lia.
Qed.
Lemma decimal_nonneg__decimal_modular_filter : forall ds offset len,
  (forall j, 0 <= j < len -> 0 <= Znth (offset+j) ds 0) ->
  0 <= EquationDecimal ds offset len.
Proof.
  intros ds offset len Hd. unfold EquationDecimal.
  apply Sum.sum_nonneg. intros j Hj.
  apply Z.mul_nonneg_nonneg; [apply Hd; exact Hj | apply Z.pow_nonneg; lia].
Qed.
Lemma decimal_suffix_recurrence__decimal_modular_filter : forall ds offset len,
  0 <= len ->
  EquationDecimal ds offset (len+1) =
    Znth offset ds 0 + 10 * EquationDecimal ds (offset+1) len.
Proof.
  intros ds offset len Hlen. unfold EquationDecimal.
  rewrite (sum_Z_range_cons 0 (len+1)) by lia.
  replace (Znth (offset+0) ds 0 * 10^0) with (Znth offset ds 0)
    by (rewrite Z.add_0_r; simpl; ring).
  rewrite sum_Z_range_shift_1.
  rewrite <- sum_Z_range_factor_l.
  f_equal. apply sum_Z_range_ext. intros j Hj.
  replace (offset+(j+1)) with (offset+1+j) by lia.
  replace (j+1) with (Z.succ j) by lia.
  rewrite Z.pow_succ_r by lia. ring.
Qed.
Lemma decimal_rem_step__decimal_modular_filter : forall p a d,
  0 < p -> 0 <= a -> 0 <= d ->
  Z.rem (Z.rem a p * 10 + d) p = Z.rem (d+10*a) p.
Proof.
  intros p a d Hp Ha Hd.
  pose proof (Z.rem_bound_pos a p Ha Hp) as Hr.
  rewrite (Z.rem_mod_nonneg (Z.rem a p*10+d) p) by lia.
  rewrite (Z.rem_mod_nonneg (d+10*a) p) by lia.
  rewrite (Z.rem_mod_nonneg a p) by lia.
  rewrite Z.add_comm.
  rewrite Z.add_mod by lia.
  rewrite (Z.add_mod d (10*a) p) by lia.
  rewrite (Z.mul_mod (a mod p) 10 p) by lia.
  rewrite (Z.mul_mod 10 a p) by lia.
  rewrite Z.mod_mod by lia.
  replace (a mod p * (10 mod p)) with ((10 mod p) * (a mod p)) by ring.
  reflexivity.
Qed.
Lemma decimal_suffix_nonneg__decimal_modular_filter : forall ds offset len start,
  0 <= start <= len ->
  (forall j, 0 <= j < len -> 0 <= Znth (offset+j) ds 0 <= 9) ->
  0 <= EquationDecimal ds (offset+start) (len-start).
Proof.
  intros ds offset len start Hstart Hd.
  apply decimal_nonneg__decimal_modular_filter. intros j Hj.
  replace (offset+start+j) with (offset+(start+j)) by lia.
  specialize (Hd (start+j) ltac:(lia)). lia.
Qed.
Lemma decimal_scan_step__decimal_modular_filter : forall ds offset len i value p,
  0 <= i < len -> 0 < p ->
  (forall j, 0 <= j < len -> 0 <= Znth (offset+j) ds 0 <= 9) ->
  value = Z.rem (EquationDecimal ds (offset+i+1) (len-i-1)) p ->
  Z.rem (value*10+Znth (offset+i) ds 0) p =
    Z.rem (EquationDecimal ds (offset+(i-1)+1) (len-(i-1)-1)) p.
Proof.
  intros ds offset len i value p Hi Hp Hd Hv.
  replace (offset+(i-1)+1) with (offset+i) by lia.
  replace (len-(i-1)-1) with ((len-i-1)+1) by lia.
  rewrite decimal_suffix_recurrence__decimal_modular_filter by lia.
  rewrite Hv. apply decimal_rem_step__decimal_modular_filter; [exact Hp | |].
  - replace (offset+i+1) with (offset+(i+1)) by lia.
    replace (len-i-1) with (len-(i+1)) by lia.
    apply decimal_suffix_nonneg__decimal_modular_filter; [lia | exact Hd].
  - specialize (Hd i Hi). lia.
Qed.
Lemma empty_root_spec__root_enumeration_initialization :
  forall coeffs, EquationSpec coeffs 0 0 [].
Proof.
  intros coeffs. unfold EquationSpec.
  split; [reflexivity |]. split; [apply mono_inc_nil |].
  intros x. simpl. split; [tauto | intros H; lia].
Qed.
Lemma suffix_empty__root_enumeration_initialization :
  forall coeffs n x, EquationSuffix coeffs n n x = 0.
Proof.
  intros coeffs n x. unfold EquationSuffix.
  apply sum_Z_range_empty. lia.
Qed.
Lemma decoded_coefficients__exact_root_enumeration : forall ds ls ss coeffs n,
  EquationRepresentation ds ls ss coeffs n ->
  EquationCoefficients ds ls ss n = coeffs.
Proof. intros ds ls ss coeffs n H. exact (eq_sym (proj1 H)). Qed.
Lemma root_spec_append__exact_root_enumeration : forall coeffs x count roots,
  1 <= x -> EquationSpec coeffs (x-1) count roots ->
  EquationPolynomial coeffs x = 0 ->
  EquationSpec coeffs x (count+1) (roots ++ [x]).
Proof.
  intros coeffs x count roots Hx [Hlen [Hmono Hmem]] Hroot.
  unfold EquationSpec. split.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil, Hlen. lia.
  - split.
    + apply mono_inc_iff_ind. apply mono_inc_ind_app. split.
      * apply mono_inc_iff_ind. exact Hmono.
      * split.
        -- apply mono_inc_iff_ind. apply mono_inc_single.
        -- intros a b Ha Hb. apply Hmem in Ha. simpl in Hb.
           destruct Hb as [Hb|Hb]; [subst b; lia|contradiction].
    + intro y. rewrite in_app_iff. simpl. split.
      * intros [Hy|[Hy|Hy]].
        -- apply Hmem in Hy. split; [lia|tauto].
        -- subst y. split; [lia|exact Hroot].
        -- contradiction.
      * intros [Hy Hr]. destruct (Z.eq_dec y x) as [->|Hneq].
        -- right. auto.
        -- left. apply Hmem. split; [lia|exact Hr].
Qed.
Lemma root_spec_skip__exact_root_enumeration : forall coeffs x count roots,
  EquationSpec coeffs (x-1) count roots ->
  EquationPolynomial coeffs x <> 0 ->
  EquationSpec coeffs x count roots.
Proof.
  intros coeffs x count roots [Hlen [Hmono Hmem]] Hnonroot.
  unfold EquationSpec. split; [exact Hlen|]. split; [exact Hmono|].
  intro y. rewrite Hmem. split.
  - intros [Hy Hr]. split; [lia|exact Hr].
  - intros [Hy Hr]. split; [|exact Hr].
    destruct (Z.eq_dec y x); [subst; contradiction|lia].
Qed.
Lemma root_prefix_update__exact_root_enumeration : forall (out : list Z) count x,
  0 <= count < Zlength out ->
  sublist 0 (count+1) (replace_Znth count x out) =
  sublist 0 count out ++ [x].
Proof.
  intros out count x Hbound.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite Zlength_sublist by (rewrite Zlength_replace_Znth; lia).
    rewrite Zlength_app, Zlength_sublist by lia.
    rewrite Zlength_cons, Zlength_nil. lia.
  - intros i Hi. rewrite Zlength_sublist in Hi by (rewrite Zlength_replace_Znth; lia).
    rewrite Znth_sublist0 by lia.
    destruct (Z.eq_dec i count) as [->|Hneq].
    + rewrite Znth_replace_Znth_Same by lia.
      rewrite app_Znth2 by (rewrite Zlength_sublist; lia).
      rewrite Zlength_sublist by lia. replace (count-(count-0)) with 0 by lia.
      rewrite Znth0_cons. reflexivity.
    + rewrite app_Znth1 by (rewrite Zlength_sublist; lia).
      rewrite Znth_sublist0 by lia.
      apply Znth_replace_Znth_Diff; lia.
Qed.
