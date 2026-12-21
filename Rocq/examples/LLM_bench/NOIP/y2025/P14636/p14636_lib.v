From Stdlib Require Import ZArith List Bool Sorting.Permutation ClassicalDescription.
From AUXLib Require Export ListLib.
From SumLib Require Import ZRange.
From MaxMinLib Require Import MaxMin.
Import ListNotations.
Local Open Scope Z_scope.
Definition sale_before (a w:list Z) (i j:Z) : Prop :=
 Znth i a 0 * Znth j w 0 > Znth j a 0 * Znth i w 0 \/
 (Znth i a 0 * Znth j w 0 = Znth j a 0 * Znth i w 0 /\
 (Znth i a 0>Znth j a 0 \/ (Znth i a 0=Znth j a 0 /\ i<j))).
Definition sale_purchase (a w order:list Z) (money:Z) : Z := snd
 (fold_left (fun state i => if Z.leb (Znth i w 0) (fst state)
 then (fst state-Znth i w 0,snd state+Znth i a 0) else state) order (money,0)).
Definition sale_good (a w:list Z) (m:Z) : Prop := exists order,
 Permutation order (Zrange 0 (Zlength a)) /\
 (forall i j,0<=i<j -> j<Zlength order -> sale_before a w (Znth i order 0) (Znth j order 0)) /\
 max_value_of_subset Z.le
 (fun chosen:list Z => NoDup chosen /\
  (forall i,In i chosen -> 0<=i<Zlength a) /\
  AUXLib.ListLib.sum (map (fun i=>Znth i w 0) chosen)<=m)
 (fun chosen => AUXLib.ListLib.sum (map (fun i=>Znth i a 0) chosen))
 (sale_purchase a w order m).
Definition sale_prices (n:Z) : list (list Z) :=
 fold_right (fun (_:Z) acc => map (cons 1) acc ++ map (cons 2) acc) [[]] (Zrange 0 n).
Definition optimal_pricing_count (a:list Z) (m answer:Z) : Prop :=
 answer=Zlength(filter (fun w=>if excluded_middle_informative(sale_good a w m) then true else false) (sale_prices (Zlength a))) mod 998244353.
Definition sale_factorials (f:list Z) (done:Z) : Prop :=
 forall k,0<=k<done -> Znth k f 0=factorial k mod 998244353.
Definition sale_powers (p:list Z) (done:Z) : Prop :=
 forall k,0<=k<done -> Znth k p 0=2^k mod 998244353.
Definition sale_inverse_factorials (g:list Z) (lo hi:Z) : Prop :=
 forall k,lo<=k<hi -> Znth k g 0=(factorial k mod 998244353)^998244351 mod 998244353.
Definition sale_choose (n r:Z) : Z :=
 if (0<=?r) && (r<=?n) then factorial n / (factorial r * factorial (n-r)) else 0.
Definition sale_bad_term (a:list Z) (m i j:Z) : Z :=
 if (Znth j a 0 <? Znth i a 0) && (Znth i a 0 <? 2*Znth j a 0)
 then sale_choose (j-1) (m-i-2) *
 2^(Zlength(filter (fun x=>x <? Znth i a 0-Znth j a 0) a)) else 0.
(* Pair-set sums: complete rows before i, and the current row before j. *)
Definition sale_bad_prefix (a:list Z) (m i j:Z) : Z :=
 (AUXLib.ListLib.sum (map (fun x=>AUXLib.ListLib.sum
 (map (fun y=>sale_bad_term a m x y) (Zrange (x+1) (Zlength a)))) (Zrange 0 i)) +
 AUXLib.ListLib.sum(map (fun y=>sale_bad_term a m i y) (Zrange (i+1) j))) mod 998244353.

Definition sale_modpow (b e:Z) : Z := b^e mod 998244353.

From Stdlib Require Import Lia.
From SimpleC.SL Require Import IntLib.
Local Open Scope Z_scope.

Lemma sale_rem_bound : forall x y:Z,
  0 <= x -> 0 < y -> 0 <= Z.rem x y < y.
Proof.
  intros x y Hx Hy.
  exact (Z.rem_bound_pos_pos x y Hy Hx).
Qed.

Lemma sale_mod_bound : forall x y:Z,
  0 < y -> 0 <= Z.modulo x y < y.
Proof.
  intros x y Hy.
  exact (Z.mod_pos_bound x y Hy).
Qed.

Lemma sale_factorial_nonneg : forall n:Z, 0 <= factorial n.
Proof.
  intros n.
  unfold factorial.
  lia.
Qed.

Lemma sale_Zlength_replace_Znth : forall (l:list Z) (i v:Z),
  Zlength (replace_Znth i v l) = Zlength l.
Proof.
  intros. apply Zlength_replace_Znth.
Qed.

Lemma sale_Znth_replace_same : forall (l:list Z) (i v d:Z),
  0 <= i < Zlength l -> Znth i (replace_Znth i v l) d = v.
Proof.
  intros. apply Znth_replace_Znth_Same; auto.
Qed.

Lemma sale_Znth_replace_diff : forall (l:list Z) (i j v d:Z),
  0 <= i < Zlength l -> 0 <= j < Zlength l -> i <> j ->
  Znth i (replace_Znth j v l) d = Znth i l d.
Proof.
  intros l i j v d Hi Hj Hij.
  rewrite Znth_replace_Znth_Diff with (i := j) (j := i)
    by (try (intro; apply Hij; lia); lia).
  reflexivity.
Qed.

Lemma signed_last_nbits_small_mod : forall x:Z,
  0 <= x < 998244353 -> signed_last_nbits x 32 = x.
Proof.
  intros x Hx.
  apply signed_last_nbits_eq.
  - lia.
  - split.
    + assert (Hpow : 0 < 2 ^ (32 - 1)) by (apply Z.pow_pos_nonneg; lia).
      lia.
    + assert (Hpow : 998244353 < 2 ^ (32 - 1)) by (vm_compute; reflexivity).
      lia.
Qed.

Lemma sale_cast_mod : forall x:Z,
  0 <= x < 998244353 -> signed_last_nbits x 32 = x.
Proof.
  exact signed_last_nbits_small_mod.
Qed.

Lemma sale_cast_mul_mod : forall x y:Z,
  0 <= x -> 0 <= y ->
  signed_last_nbits (Z.rem (x*y) 998244353) 32 = Z.rem (x*y) 998244353.
Proof.
  intros x y Hx0 Hy0.
  apply signed_last_nbits_small_mod.
  apply sale_rem_bound.
  - apply Z.mul_nonneg_nonneg; assumption.
  - lia.
Qed.

Lemma sale_powers_range : forall (p:list Z) (done k:Z),
  sale_powers p done -> 0 <= k < done ->
  0 <= Znth k p 0 /\ Znth k p 0 < 998244353.
Proof.
  intros p done k Hp Hk.
  rewrite Hp by lia.
  apply sale_mod_bound; lia.
Qed.

Lemma sale_factorials_range : forall (f:list Z) (done k:Z),
  sale_factorials f done -> 0 <= k < done ->
  0 <= Znth k f 0 /\ Znth k f 0 < 998244353.
Proof.
  intros f done k Hf Hk.
  rewrite Hf by lia.
  apply sale_mod_bound; lia.
Qed.

Lemma sale_powers_step : forall (p:list Z) (done:Z),
  0 < done -> done < Zlength p -> sale_powers p done ->
  sale_powers (replace_Znth done (signed_last_nbits (Z.rem (Znth (done-1) p 0 * 2) 998244353) 32) p) (done+1).
Proof.
  intros p done Hpos Hlen Hp k Hk.
  destruct (Z.eq_dec k done) as [Hkd | Hkd].
  - subst k.
    rewrite sale_Znth_replace_same by lia.
    rewrite sale_cast_mul_mod.
    + rewrite Hp by lia.
      rewrite <- (Z.rem_mod_nonneg (2 ^ (done - 1)) 998244353
        ltac:(apply Z.pow_nonneg; lia) ltac:(lia)).
      rewrite Z.mul_rem_idemp_l by lia.
      rewrite (Z.rem_mod_nonneg (2 ^ (done - 1) * 2) 998244353
        ltac:(apply Z.mul_nonneg_nonneg; [apply Z.pow_nonneg | lia]; lia) ltac:(lia)).
      replace (2 ^ (done - 1) * 2) with (2 * 2 ^ (done - 1)) by (apply Z.mul_comm).
      rewrite <- Z.pow_succ_r by lia.
      replace (Z.succ (done - 1)) with done by lia.
      reflexivity.
    + exact (proj1 (sale_powers_range p done (done-1) Hp ltac:(lia))).
    + lia.
  - rewrite sale_Znth_replace_diff by (try exact Hkd; lia).
    apply Hp. lia.
Qed.

Lemma sale_powers_range_updated : forall (p:list Z) (done k:Z),
  0 < done -> done < Zlength p -> sale_powers p done ->
  0 <= k < done+1 ->
  0 <= Znth k (replace_Znth done (signed_last_nbits (Z.rem (Znth (done-1) p 0 * 2) 998244353) 32) p) 0 /\
  Znth k (replace_Znth done (signed_last_nbits (Z.rem (Znth (done-1) p 0 * 2) 998244353) 32) p) 0 < 998244353.
Proof.
  intros p done k Hpos Hlen Hp Hk.
  pose proof sale_powers_step p done Hpos Hlen Hp as Hstep.
  apply sale_powers_range with (done := done+1) (k := k); auto.
Qed.

Lemma sale_factorials_step : forall (f:list Z) (done:Z),
  0 < done -> done < Zlength f -> sale_factorials f done ->
  sale_factorials (replace_Znth done (signed_last_nbits (Z.rem (Znth (done-1) f 0 * done) 998244353) 32) f) (done+1).
Proof.
  intros f done Hpos Hlen Hf k Hk.
  destruct (Z.eq_dec k done) as [Hkd | Hkd].
  - subst k.
    rewrite sale_Znth_replace_same by lia.
    rewrite sale_cast_mul_mod.
    + rewrite Hf by lia.
      rewrite <- (Z.rem_mod_nonneg (factorial (done - 1)) 998244353
        (sale_factorial_nonneg (done - 1)) ltac:(lia)).
      rewrite Z.mul_rem_idemp_l by lia.
      rewrite (Z.rem_mod_nonneg (factorial (done - 1) * done) 998244353
        ltac:(apply Z.mul_nonneg_nonneg; [apply sale_factorial_nonneg | lia]) ltac:(lia)).
      replace (factorial (done - 1) * done) with
        (factorial (done - 1) * ((done - 1) + 1)) by (f_equal; lia).
      rewrite <- factorial_inc by lia.
      replace (done - 1 + 1) with done by lia.
      reflexivity.
    + exact (proj1 (sale_factorials_range f done (done-1) Hf ltac:(lia))).
    + lia.
  - rewrite sale_Znth_replace_diff by (try exact Hkd; lia).
    apply Hf. lia.
Qed.

Lemma sale_factorials_range_updated : forall (f:list Z) (done k:Z),
  0 < done -> done < Zlength f -> sale_factorials f done ->
  0 <= k < done+1 ->
  0 <= Znth k (replace_Znth done (signed_last_nbits (Z.rem (Znth (done-1) f 0 * done) 998244353) 32) f) 0 /\
  Znth k (replace_Znth done (signed_last_nbits (Z.rem (Znth (done-1) f 0 * done) 998244353) 32) f) 0 < 998244353.
Proof.
  intros f done k Hpos Hlen Hf Hk.
  pose proof sale_factorials_step f done Hpos Hlen Hf as Hstep.
  apply sale_factorials_range with (done := done+1) (k := k); auto.
Qed.

Lemma sale_modpow_bound : forall base exponent:Z,
  0 <= base -> base < 998244353 -> 0 <= exponent ->
  0 <= sale_modpow base exponent /\ sale_modpow base exponent < 998244353.
Proof.
  intros base exponent Hb0 Hb1 He0.
  unfold sale_modpow.
  apply sale_mod_bound; lia.
Qed.

Lemma sale_modpow_cast_base_update : forall base:Z,
  0 <= base -> base < 998244353 ->
  signed_last_nbits (Z.rem (base*base) 998244353) 32 = Z.rem (base*base) 998244353 /\
  0 <= signed_last_nbits (Z.rem (base*base) 998244353) 32 /\
  signed_last_nbits (Z.rem (base*base) 998244353) 32 < 998244353.
Proof.
  intros base Hb0 Hb1.
  assert (Hm : 0 <= Z.rem (base*base) 998244353 < 998244353).
  { apply sale_rem_bound.
    - apply Z.mul_nonneg_nonneg; assumption.
    - lia. }
  rewrite sale_cast_mul_mod by lia.
  auto.
Qed.

Lemma sale_modpow_cast_result_update : forall result base:Z,
  0 <= result -> result < 998244353 -> 0 <= base -> base < 998244353 ->
  signed_last_nbits (Z.rem (result*base) 998244353) 32 = Z.rem (result*base) 998244353 /\
  0 <= signed_last_nbits (Z.rem (result*base) 998244353) 32 /\
  signed_last_nbits (Z.rem (result*base) 998244353) 32 < 998244353.
Proof.
  intros result base Hr0 Hr1 Hb0 Hb1.
  assert (Hm : 0 <= Z.rem (result*base) 998244353 < 998244353).
  { apply sale_rem_bound.
    - apply Z.mul_nonneg_nonneg; assumption.
    - lia. }
  rewrite sale_cast_mul_mod by lia.
  auto.
Qed.

Lemma sale_pow_square_formula : forall base q:Z,
  0 <= q -> (base * base) ^ q = base ^ (2 * q).
Proof.
  intros base q Hq.
  rewrite Z.pow_mul_l.
  rewrite <- Z.pow_add_r by lia.
  replace (q + q) with (2 * q) by lia.
  reflexivity.
Qed.

Lemma sale_modpow_base_mod : forall base exponent:Z,
  sale_modpow base exponent = sale_modpow (Z.modulo base 998244353) exponent.
Proof.
  intros base exponent.
  unfold sale_modpow.
  exact (Zpow_facts.Zpower_mod base exponent 998244353 ltac:(lia)).
Qed.

Lemma sale_modpow_square : forall base q:Z,
  0 <= q -> sale_modpow (base * base) q = sale_modpow base (2 * q).
Proof.
  intros base q Hq.
  unfold sale_modpow.
  rewrite (sale_pow_square_formula base q Hq).
  reflexivity.
Qed.

Lemma sale_modpow_init : forall b e:Z,
  Z.rem (1 * sale_modpow b e) 998244353 = sale_modpow b e.
Proof.
  intros b e.
  unfold sale_modpow.
  rewrite Z.mul_1_l.
  rewrite Z.rem_small by (apply sale_mod_bound; lia).
  reflexivity.
Qed.

Lemma sale_modpow_return : forall b e result exponent base:Z,
  exponent <= 0 -> 0 <= base -> base < 998244353 ->
  0 <= exponent -> exponent <= 998244351 ->
  0 <= result -> result < 998244353 ->
  Z.rem (result * sale_modpow base exponent) 998244353 = sale_modpow b e ->
  result = sale_modpow b e.
Proof.
  intros b e result exponent base Hexit Hb0 Hb1 Hex0 Hex1 Hr0 Hr1 Hinv.
  assert (Hex : exponent = 0) by lia.
  subst exponent.
  assert (Hpow : sale_modpow base 0 = 1).
  { unfold sale_modpow.
    rewrite Z.pow_0_r.
    rewrite Z.mod_small by lia.
    reflexivity. }
  rewrite Hpow in Hinv.
  rewrite Z.mul_1_r in Hinv.
  rewrite Z.rem_small in Hinv by lia.
  exact Hinv.
Qed.

Lemma sale_modpow_step_odd : forall b e result exponent base:Z,
  Z.rem exponent 2 = 1 -> exponent > 0 ->
  0 <= base -> base < 998244353 ->
  0 <= exponent -> exponent <= 998244351 ->
  0 <= result -> result < 998244353 ->
  Z.rem (result * sale_modpow base exponent) 998244353 = sale_modpow b e ->
  Z.rem
    (signed_last_nbits (Z.rem (result * base) 998244353) 32 *
      sale_modpow (signed_last_nbits (Z.rem (base * base) 998244353) 32)
        (Z.quot exponent 2)) 998244353 = sale_modpow b e.
Proof.
  intros b e result exponent base Hodd HexpPos Hb0 Hb1 Hex0 Hex1 Hr0 Hr1 Hinv.
  rewrite (sale_cast_mul_mod result base Hr0 Hb0).
  rewrite (sale_cast_mul_mod base base Hb0 Hb0).
  remember (Z.quot exponent 2) as quot eqn:Hquot.
  assert (Hq0 : 0 <= quot).
  { rewrite Hquot.
    apply Z.quot_pos; lia. }
  assert (Hexp : exponent = 2 * quot + 1).
  { pose proof (Z.quot_rem exponent 2 ltac:(lia)) as Hqr. lia. }
  rewrite (Z.rem_mod_nonneg (base * base) 998244353
    ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)).
  rewrite <- (sale_modpow_base_mod (base * base) quot).
  rewrite (sale_modpow_square base quot Hq0).
  rewrite Z.mul_rem_idemp_l by lia.
  unfold sale_modpow in Hinv.
  rewrite <- (Z.rem_mod_nonneg (base ^ exponent) 998244353
    ltac:(apply Z.pow_nonneg; lia) ltac:(lia)) in Hinv.
  rewrite Z.mul_rem_idemp_r in Hinv by lia.
  unfold sale_modpow.
  rewrite <- (Z.rem_mod_nonneg (base ^ (2 * quot)) 998244353
    ltac:(apply Z.pow_nonneg; lia) ltac:(lia)).
  rewrite Z.mul_rem_idemp_r by lia.
  assert (Hpowexp : base ^ exponent = base ^ (2 * quot) * base).
  { replace exponent with (2 * quot + 1) by (rewrite <- Hexp at 1; reflexivity).
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_1_r.
    reflexivity. }
  assert (Hprod : (result * base) * base ^ (2 * quot) =
      result * base ^ exponent).
  { rewrite Hpowexp.
    ring. }
  rewrite Hprod.
  exact Hinv.
Qed.

Lemma sale_modpow_step_even : forall b e result exponent base:Z,
  Z.rem exponent 2 <> 1 -> exponent > 0 ->
  0 <= base -> base < 998244353 ->
  0 <= exponent -> exponent <= 998244351 ->
  0 <= result -> result < 998244353 ->
  Z.rem (result * sale_modpow base exponent) 998244353 = sale_modpow b e ->
  Z.rem
    (result *
      sale_modpow (signed_last_nbits (Z.rem (base * base) 998244353) 32)
        (Z.quot exponent 2)) 998244353 = sale_modpow b e.
Proof.
  intros b e result exponent base Hnotodd HexpPos Hb0 Hb1 Hex0 Hex1 Hr0 Hr1 Hinv.
  rewrite (sale_cast_mul_mod base base Hb0 Hb0).
  remember (Z.quot exponent 2) as quot eqn:Hquot.
  assert (Hq0 : 0 <= quot).
  { rewrite Hquot.
    apply Z.quot_pos; lia. }
  assert (Hremrange : 0 <= Z.rem exponent 2 < 2).
  { exact (Z.rem_bound_pos_pos exponent 2 ltac:(lia) ltac:(lia)). }
  assert (Heven : Z.rem exponent 2 = 0) by lia.
  assert (Hexp : exponent = 2 * quot).
  { pose proof (Z.quot_rem exponent 2 ltac:(lia)) as Hqr. lia. }
  rewrite (Z.rem_mod_nonneg (base * base) 998244353
    ltac:(apply Z.mul_nonneg_nonneg; lia) ltac:(lia)).
  rewrite <- (sale_modpow_base_mod (base * base) quot).
  rewrite (sale_modpow_square base quot Hq0).
  unfold sale_modpow in Hinv.
  rewrite <- (Z.rem_mod_nonneg (base ^ exponent) 998244353
    ltac:(apply Z.pow_nonneg; lia) ltac:(lia)) in Hinv.
  rewrite Z.mul_rem_idemp_r in Hinv by lia.
  unfold sale_modpow.
  rewrite <- (Z.rem_mod_nonneg (base ^ (2 * quot)) 998244353
    ltac:(apply Z.pow_nonneg; lia) ltac:(lia)).
  rewrite Z.mul_rem_idemp_r by lia.
  assert (Hprod : result * base ^ (2 * quot) =
      result * base ^ exponent).
  { rewrite Hexp. reflexivity. }
  rewrite Hprod.
  exact Hinv.
Qed.


Lemma sale_quot_two_le_upper : forall x y:Z,
  0 <= x -> x <= y -> Z.quot x 2 <= y.
Proof.
  intros x y Hx Hxy.
  pose proof (Z.quot_rem x 2 ltac:(lia)) as Hdecomp.
  pose proof (Z.rem_bound_pos_pos x 2 ltac:(lia) Hx) as Hrem.
  lia.
Qed.

Lemma sale_decreasing_of_index : forall (l:list Z) (d:Z),
  (forall i j, 0 <= i -> i < j -> Znth j l d <= Znth i l d) ->
  decreasing l.
Proof.
  induction l as [|x l IH]; intros d H.
  - simpl. exact I.
  - destruct l as [|y l].
    + simpl. exact I.
    + simpl. split.
      * pose proof (H 0 1 ltac:(lia) ltac:(lia)) as Hxy.
        simpl in Hxy. exact Hxy.
      * change (decreasing (y :: l)).
        apply (IH d).
        intros i j Hi Hij.
        pose proof (H (i+1) (j+1) ltac:(lia) ltac:(lia)) as Hxy.
        rewrite (Znth_cons d (j+1) x (y::l) ltac:(lia)) in Hxy.
        rewrite (Znth_cons d (i+1) x (y::l) ltac:(lia)) in Hxy.
        replace (j + 1 - 1) with j in Hxy by lia.
        replace (i + 1 - 1) with i in Hxy by lia.
        exact Hxy.
Qed.
From Stdlib Require Import micromega.Lia.
From Stdlib Require Import Sorting.Mergesort.
From Stdlib Require Import Program.Wf.


Lemma sale_prices_fold_length__count_semantics: forall (k:nat) (lo:Z) acc,
  Zlength (fold_right (fun (_ : Z) (acc : list (list Z)) => map (cons 1) acc ++ map (cons 2) acc) acc (Zrange_aux lo k)) = 2^(Z.of_nat k) * Zlength acc.
Proof.
  induction k as [|k IH]; intros lo acc; simpl.
  - destruct (Zlength acc); reflexivity.
  - rewrite Zlength_app, !Zlength_map, IH.
    change (2 ^ Z.of_nat k * Zlength acc + 2 ^ Z.of_nat k * Zlength acc = 2 ^ Z.pos (Pos.of_succ_nat k) * Zlength acc).
    rewrite Zpos_P_of_succ_nat.
    rewrite Z.pow_succ_r by lia.
    ring.
Qed.

Lemma sale_prices_fold_mem_length__count_semantics: forall (k:nat) (lo:Z) w,
  In w (fold_right (fun (_ : Z) (acc : list (list Z)) => map (cons 1) acc ++ map (cons 2) acc) [[]] (Zrange_aux lo k)) -> Zlength w = Z.of_nat k.
Proof.
  induction k as [|k IH]; intros lo w Hw; simpl in Hw.
  - destruct Hw as [Hw|Hw]; [|contradiction].
    subst w. change (0 = Z.of_nat O). reflexivity.
  - rewrite in_app_iff in Hw. destruct Hw as [Hw|Hw].
    + apply in_map_iff in Hw as [t [Ht Hin]]. subst.
      specialize (IH (lo+1) t Hin). rewrite Zlength_cons, IH.
      change (Z.of_nat k + 1 = Z.pos (Pos.of_succ_nat k)).
      rewrite Zpos_P_of_succ_nat. lia.
    + apply in_map_iff in Hw as [t [Ht Hin]]. subst.
      specialize (IH (lo+1) t Hin). rewrite Zlength_cons, IH.
      change (Z.of_nat k + 1 = Z.pos (Pos.of_succ_nat k)).
      rewrite Zpos_P_of_succ_nat. lia.
Qed.

Lemma sale_prices_length__count_semantics: forall n,
  0 <= n -> Zlength (sale_prices n) = 2^n.
Proof.
  intros n Hn. unfold sale_prices, Zrange. rewrite Z.sub_0_r.
  specialize (sale_prices_fold_length__count_semantics (Z.to_nat n) 0 [[]]) as H.
  rewrite H. change (2 ^ Z.of_nat (Z.to_nat n) * 1 = 2^n).
  rewrite Z2Nat.id by lia. rewrite Z.mul_1_r. reflexivity.
Qed.

Lemma sale_prices_mem_length__count_semantics: forall n w,
  0 <= n -> In w (sale_prices n) -> Zlength w = n.
Proof.
  intros n w Hn Hw.
  unfold sale_prices, Zrange in Hw. rewrite Z.sub_0_r in Hw.
  pose proof (sale_prices_fold_mem_length__count_semantics (Z.to_nat n) 0 w Hw) as Hlen.
  rewrite Z2Nat.id in Hlen by lia. exact Hlen.
Qed.


Lemma Znth_In__count_semantics: forall {A:Type} (l:list A) (i:Z) (d:A),
  0 <= i < Zlength l -> In (Znth i l d) l.
Proof.
  induction l as [|x xs IH]; intros i d Hi.
  - rewrite Zlength_nil in Hi. lia.
  - destruct (Z.eq_dec i 0) as [Hi0|Hi0].
    + subst i. left. reflexivity.
    + right. rewrite Znth_cons by lia.
      apply IH. rewrite Zlength_cons in Hi. lia.
Qed.

Lemma In_Znth_index__count_semantics: forall {A:Type} (l:list A) (x d:A),
  In x l -> exists k, 0 <= k < Zlength l /\ Znth k l d = x.
Proof.
  intros A l. induction l as [|y ys IH]; intros x d Hin.
  - contradiction.
  - destruct Hin as [Hxy|Hin].
    + exists 0. split.
      * pose proof (Zlength_nonneg ys). rewrite Zlength_cons. lia.
      * simpl. exact Hxy.
    + specialize (IH x d Hin) as [k [Hk Hkx]].
      exists (k+1). rewrite Znth_cons by lia. rewrite Zlength_cons.
      split; [lia|replace (k + 1 - 1) with k by lia; exact Hkx].
Qed.

Lemma increasing_Znth__count_semantics: forall l i j,
  increasing l -> 0 <= i -> i <= j -> j < Zlength l -> Znth i l 0 <= Znth j l 0.
Proof.
  induction l as [|x xs IH]; intros i j Hinc Hi Hij Hj.
  - rewrite Zlength_nil in Hj. lia.
  - simpl in Hinc.
    destruct (Z.eq_dec i 0) as [Hi0|Hi0].
    + subst i. rewrite Znth0_cons.
      destruct (Z.eq_dec j 0) as [Hj0|Hj0].
      * subst j. apply Z.le_refl.
      * rewrite Znth_cons by lia.
        eapply increasing_aux_head_le_all_In; eauto.
        apply Znth_In__count_semantics. rewrite Zlength_cons in Hj. lia.
    + destruct (Z.eq_dec j 0) as [Hj0|Hj0].
      * subst j. lia.
      * rewrite Znth_cons by lia.
        rewrite Znth_cons by lia.
        apply IH.
        { eapply increasing_aux_tail_increasing; eauto. }
        { lia. }
        { lia. }
        { rewrite Zlength_cons in Hj. lia. }
Qed.

Lemma decreasing_Znth__count_semantics: forall l i j,
  decreasing l -> 0 <= i -> i <= j -> j < Zlength l -> Znth j l 0 <= Znth i l 0.
Proof.
  induction l as [|x xs IH]; intros i j Hdec Hi Hij Hj.
  - rewrite Zlength_nil in Hj. lia.
  - simpl in Hdec.
    destruct (Z.eq_dec i 0) as [Hi0|Hi0].
    + subst i. rewrite Znth0_cons.
      destruct (Z.eq_dec j 0) as [Hj0|Hj0].
      * subst j. apply Z.le_refl.
      * rewrite Znth_cons by lia.
        eapply decreasing_aux_head_ge_all_In; eauto.
        apply Znth_In__count_semantics. rewrite Zlength_cons in Hj. lia.
    + destruct (Z.eq_dec j 0) as [Hj0|Hj0].
      * subst j. lia.
      * rewrite Znth_cons by lia.
        rewrite Znth_cons by lia.
        apply IH.
        { eapply decreasing_aux_tail_decreasing; eauto. }
        { lia. }
        { lia. }
        { rewrite Zlength_cons in Hj. lia. }
Qed.

Lemma Zrange_aux_mem__count_semantics: forall (k:nat) (lo x:Z),
  In x (Zrange_aux lo k) <-> lo <= x < lo + Z.of_nat k.
Proof.
  induction k as [|k IH]; intros lo x; simpl.
  - lia.
  - rewrite IH. lia.
Qed.

Lemma Zrange_mem__count_semantics: forall lo hi x,
  lo <= x < hi <-> In x (Zrange lo hi).
Proof.
  intros lo hi x. unfold Zrange. rewrite Zrange_aux_mem__count_semantics. lia.
Qed.

Lemma Zrange_aux_NoDup__count_semantics: forall (k:nat) lo, NoDup (Zrange_aux lo k).
Proof.
  induction k as [|k IH]; intros lo; simpl.
  - constructor.
  - constructor.
    + rewrite Zrange_aux_mem__count_semantics. lia.
    + apply IH.
Qed.

Lemma Zrange_NoDup__count_semantics: forall lo hi, NoDup (Zrange lo hi).
Proof. intros lo hi. unfold Zrange. apply Zrange_aux_NoDup__count_semantics. Qed.

Lemma Permutation_Zlength__count_semantics: forall {A:Type} (l l':list A),
  Permutation l l' -> Zlength l = Zlength l'.
Proof.
  intros A l l' H. induction H as [|x l l' H IH|x y l|l l' l'' H1 IH1 H2 IH2].
  - reflexivity.
  - rewrite !Zlength_cons. lia.
  - rewrite !Zlength_cons. lia.
  - rewrite IH1, IH2. reflexivity.
Qed.

Lemma Zrange_aux_length__count_semantics: forall (k:nat) lo,
  Zlength (Zrange_aux lo k) = Z.of_nat k.
Proof.
  induction k as [|k IH]; intros lo; simpl.
  - change (0 = Z.of_nat O). reflexivity.
  - rewrite Zlength_cons, IH.
    change (Z.of_nat k + 1 = Z.pos (Pos.of_succ_nat k)).
    rewrite Zpos_P_of_succ_nat. lia.
Qed.

Lemma Zrange_length_nonneg__count_semantics: forall n,
  0 <= n -> Zlength (Zrange 0 n) = n.
Proof.
  intros n Hn. unfold Zrange. rewrite Z.sub_0_r.
  rewrite Zrange_aux_length__count_semantics. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma NoDup_Znth_ne__count_semantics: forall {A:Type} (l:list A) (d:A) i j,
  NoDup l -> 0 <= i < Zlength l -> 0 <= j < Zlength l -> i <> j -> Znth i l d <> Znth j l d.
Proof.
  induction l as [|x xs IH]; intros d i j Hnd Hi Hj Hne.
  - rewrite Zlength_nil in Hi. lia.
  - inversion Hnd as [|y ys Hnin Htail]; subst y ys.
    destruct (Z.eq_dec i 0) as [Hi0|Hi0]; destruct (Z.eq_dec j 0) as [Hj0|Hj0].
    + subst i j. contradiction.
    + subst i. rewrite Znth0_cons. rewrite Znth_cons by lia.
      intro Heq. apply Hnin. rewrite Heq. apply Znth_In__count_semantics.
      rewrite Zlength_cons in Hj. lia.
    + subst j. rewrite Znth0_cons. rewrite Znth_cons by lia.
      intro Heq. apply Hnin. rewrite <- Heq. apply Znth_In__count_semantics.
      rewrite Zlength_cons in Hi. lia.
    + rewrite Znth_cons by lia. rewrite Znth_cons by lia.
      intro Heq.
      assert (Hne' : i - 1 <> j - 1) by lia.
      refine ((IH d (i-1) (j-1) Htail _ _ Hne') Heq).
      * rewrite Zlength_cons in Hi. lia.
      * rewrite Zlength_cons in Hj. lia.
Qed.

Lemma sale_encode_decode__count_semantics: forall a w i,
  0 <= i -> i < 1000000001 ->
  let enc := fun k:Z =>
    k + ((1000000000 - Znth k a 0) +
       1000000001 *
         (2000000000 - Znth k a 0 * (3 - Znth k w 0))) *
      1000000001 in
  enc i mod 1000000001 = i.
Proof.
  intros a w i Hi HiB. cbv beta zeta.
  rewrite Z.mod_add by lia.
  apply Z.mod_small. lia.
Qed.

Lemma sale_encode_order__count_semantics: forall a w n i j,
  0 <= i < n -> 0 <= j < n -> n <= 5000 -> i <> j ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  let enc := fun k:Z =>
    k + ((1000000000 - Znth k a 0) +
       1000000001 *
         (2000000000 - Znth k a 0 * (3 - Znth k w 0))) *
      1000000001 in
  enc i <= enc j -> sale_before a w i j.
Proof.
  intros a w n i j Hi Hj Hn Hne Ha Hw. cbv beta zeta.
  intro Hle.
  pose proof (Ha i Hi) as Hai. pose proof (Ha j Hj) as Haj.
  destruct (Hw i Hi) as [Hwi|Hwi]; destruct (Hw j Hj) as [Hwj|Hwj].
  - unfold sale_before. rewrite Hwi, Hwj in Hle |- *.
    destruct (Z.lt_trichotomy (Znth i a 0) (Znth j a 0)) as [Hv|[Hv|Hv]].
    + exfalso. lia.
    + assert (Hij : i < j).
      { rewrite Hv in Hle; lia. }
      right. split; [lia|]. right. split; [exact Hv|exact Hij].
    + left. lia.
  - unfold sale_before. rewrite Hwi, Hwj in Hle |- *.
    destruct (Z.lt_trichotomy (2 * Znth i a 0) (Znth j a 0)) as [Hk|[Hk|Hk]].
    + exfalso. lia.
    + exfalso. lia.
    + left. lia.
  - unfold sale_before. rewrite Hwi, Hwj in Hle |- *.
    destruct (Z.lt_trichotomy (Znth i a 0) (2 * Znth j a 0)) as [Hk|[Hk|Hk]].
    + exfalso. lia.
    + right. split; [lia|]. left. lia.
    + left. lia.
  - unfold sale_before. rewrite Hwi, Hwj in Hle |- *.
    destruct (Z.lt_trichotomy (Znth i a 0) (Znth j a 0)) as [Hv|[Hv|Hv]].
    + exfalso. lia.
    + assert (Hij : i < j).
      { rewrite Hv in Hle; lia. }
      right. split; [lia|]. right. split; [exact Hv|exact Hij].
    + left. lia.
Qed.

Lemma sale_density_order_exists__count_semantics: forall a w n,
  0 <= n -> n <= 5000 -> Zlength a = n -> Zlength w = n ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  exists order,
    Permutation order (Zrange 0 n) /\
    (forall u v, 0 <= u < v -> v < Zlength order ->
      sale_before a w (Znth u order 0) (Znth v order 0)).
Proof.
  intros a w n Hn Hnmax Hlena Hlenw Ha Hw.
  set (enc := fun k : Z =>
    k + ((1000000000 - Znth k a 0) +
       1000000001 * (2000000000 - Znth k a 0 * (3 - Znth k w 0))) *
      1000000001).
  set (dec := fun z : Z => z mod 1000000001).
  set (codes := map enc (Zrange 0 n)).
  set (sc := sort codes).
  set (order := map dec sc).
  assert (Hdecenc : forall k, 0 <= k < n -> dec (enc k) = k).
  { intros k Hk. unfold dec, enc.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  assert (Hperm_sc : Permutation codes sc).
  { unfold sc. apply sort_list_perm. }
  assert (Hinc_sc : increasing sc).
  { unfold sc. apply sort_list_increasing. }
  assert (Hperm_map : Permutation (map dec codes) order).
  { unfold order. apply Permutation_map. exact Hperm_sc. }
  assert (Hmap_id : map dec codes = Zrange 0 n).
  { unfold codes. rewrite map_map.
    transitivity (map (fun x:Z => x) (Zrange 0 n)).
    + apply map_ext_in. intros x Hx. apply Hdecenc.
      apply (proj2 (Zrange_mem__count_semantics 0 n x)). exact Hx.
    + apply map_id. }
  assert (Hperm_order : Permutation order (Zrange 0 n)).
  { pose proof (Permutation_sym Hperm_map) as H.
    rewrite Hmap_id in H. exact H. }
  assert (Hnd_order : NoDup order).
  { pose proof (Permutation_sym Hperm_order) as H.
    eapply Permutation_NoDup; [exact H|]. apply Zrange_NoDup__count_semantics. }
  assert (Hlen_codes : Zlength codes = n).
  { unfold codes. rewrite Zlength_map. apply Zrange_length_nonneg__count_semantics; lia. }
  assert (Hlen_sc : Zlength sc = n).
  { pose proof (Permutation_Zlength__count_semantics codes sc Hperm_sc). lia. }
  assert (Hlen_order : Zlength order = n).
  { unfold order. rewrite Zlength_map. exact Hlen_sc. }
  exists order. split; [exact Hperm_order|].
  intros u v Huv Hvorder. destruct Huv as [Hu Huv].
  assert (Hvsc : v < Zlength sc).
  { unfold order in Hvorder. rewrite Zlength_map in Hvorder. exact Hvorder. }
  assert (Husc : 0 <= u < Zlength sc) by lia.
  assert (Hvsc' : 0 <= v < Zlength sc) by lia.
  assert (Hcode_le : Znth u sc 0 <= Znth v sc 0).
  { apply increasing_Znth__count_semantics with (l:=sc) (i:=u) (j:=v); auto; lia. }
  set (i := Znth u order 0). set (j := Znth v order 0).
  assert (Hi_dec : i = dec (Znth u sc 0)).
  { unfold i, order. rewrite Znth_map with (d:=0) by lia. reflexivity. }
  assert (Hj_dec : j = dec (Znth v sc 0)).
  { unfold j, order. rewrite Znth_map with (d:=0) by lia. reflexivity. }
  assert (Hci_in_codes : In (Znth u sc 0) codes).
  { assert (Hperm : Permutation sc codes) by (apply Permutation_sym; exact Hperm_sc).
    eapply (@Permutation_in Z sc codes (Znth u sc 0) Hperm).
    apply Znth_In__count_semantics with (d:=0). lia. }
  assert (Hcj_in_codes : In (Znth v sc 0) codes).
  { assert (Hperm : Permutation sc codes) by (apply Permutation_sym; exact Hperm_sc).
    eapply (@Permutation_in Z sc codes (Znth v sc 0) Hperm).
    apply Znth_In__count_semantics with (d:=0). lia. }
  unfold codes in Hci_in_codes, Hcj_in_codes.
  apply in_map_iff in Hci_in_codes as [ki [Hki_code Hki_range]].
  apply in_map_iff in Hcj_in_codes as [kj [Hkj_code Hkj_range]].
  assert (Hki_bounds : 0 <= ki < n).
  { apply (proj2 (Zrange_mem__count_semantics 0 n ki)). exact Hki_range. }
  assert (Hkj_bounds : 0 <= kj < n).
  { apply (proj2 (Zrange_mem__count_semantics 0 n kj)). exact Hkj_range. }
  assert (Hik : i = ki).
  { rewrite Hi_dec. rewrite <- Hki_code. apply Hdecenc. exact Hki_bounds. }
  assert (Hjk : j = kj).
  { rewrite Hj_dec. rewrite <- Hkj_code. apply Hdecenc. exact Hkj_bounds. }
  assert (Hi_bounds : 0 <= i < n) by lia.
  assert (Hj_bounds : 0 <= j < n) by lia.
  assert (Hij_ne : i <> j).
  { apply NoDup_Znth_ne__count_semantics with (l:=order) (d:=0); auto.
    - rewrite Hlen_order. lia.
    - rewrite Hlen_order. lia.
    - lia. }
  assert (Henc_i : enc i = Znth u sc 0).
  { rewrite Hik. exact Hki_code. }
  assert (Henc_j : enc j = Znth v sc 0).
  { rewrite Hjk. exact Hkj_code. }
  assert (Henc_le : enc i <= enc j).
  { rewrite Henc_i, Henc_j. exact Hcode_le. }
  apply (sale_encode_order__count_semantics a w n i j Hi_bounds Hj_bounds Hnmax Hij_ne Ha Hw).
  cbv beta zeta. unfold enc in Henc_le. exact Henc_le.
Qed.

Lemma Zrange_Permutation_index_bounds__count_semantics: forall (order:list Z) n k,
  Permutation order (Zrange 0 n) -> 0 <= k < Zlength order ->
  0 <= Znth k order 0 < n.
Proof.
  intros order n k Hperm Hk.
  assert (Hk' : 0 <= k < Zlength (Zrange 0 n)).
  { pose proof (Permutation_Zlength__count_semantics order (Zrange 0 n) Hperm). lia. }
  assert (Hin : In (Znth k order 0) (Zrange 0 n)).
  { eapply (@Permutation_in Z order (Zrange 0 n) (Znth k order 0) Hperm).
    apply Znth_In__count_semantics with (d:=0). lia. }
  apply (proj2 (Zrange_mem__count_semantics 0 n (Znth k order 0))). exact Hin.
Qed.

Lemma Permutation_Zrange_find_inverse__count_semantics: forall (order:list Z) n i,
  Permutation order (Zrange 0 n) -> 0 <= i < n ->
  exists k, 0 <= k < Zlength order /\ Znth k order 0 = i.
Proof.
  intros order n i Hperm Hi.
  assert (Hin : In i order).
  { eapply (@Permutation_in Z (Zrange 0 n) order i).
    + apply Permutation_sym. exact Hperm.
    + apply (proj1 (Zrange_mem__count_semantics 0 n i)). lia. }
  assert (Hex : exists k, 0 <= k < Zlength order /\ Znth k order 0 = i) by
    (apply In_Znth_index__count_semantics; exact Hin).
  destruct Hex as [k [Hk Hkval]].
  exists k. split; auto.
Qed.

Lemma Znth_Permutation_index_eq__count_semantics: forall (order:list Z) n k l,
  Permutation order (Zrange 0 n) -> 0 <= k < Zlength order ->
  0 <= l < Zlength order -> Znth k order 0 = Znth l order 0 -> k = l.
Proof.
  intros order n k l Hperm Hk Hl Heq.
  assert (Hnd : NoDup order).
  { eapply (@Permutation_NoDup Z (Zrange 0 n) order).
    + apply Permutation_sym. exact Hperm.
    + apply Zrange_NoDup__count_semantics. }
  destruct (Z.eq_dec k l) as [Hkl|Hkl]; [exact Hkl|].
  exfalso.
  assert (Hne : Znth k order 0 <> Znth l order 0).
  { apply NoDup_Znth_ne__count_semantics with (d:=0); auto. }
  apply Hne. exact Heq.
Qed.

Lemma sale_before_antisym__count_semantics: forall a w n i j,
  0 <= i < n -> 0 <= j < n -> i <> j ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  ~ (sale_before a w i j /\ sale_before a w j i).
Proof.
  intros a w n i j Hi Hj Hne Ha Hw [Hbij Hbji].
  unfold sale_before in Hbij,Hbji.
  pose proof (Ha i Hi) as Hai. pose proof (Ha j Hj) as Haj.
  pose proof (Hw i Hi) as Hwi. pose proof (Hw j Hj) as Hwj.
  destruct Hwi as [Hwi|Hwi]; destruct Hwj as [Hwj|Hwj];
  rewrite Hwi, Hwj in Hbij,Hbji; lia.
Qed.

Lemma sale_density_order_unique__count_semantics: forall a w n order u v,
  0 <= n -> Permutation order (Zrange 0 n) ->
  (forall p q, 0 <= p < q -> q < Zlength order ->
    sale_before a w (Znth p order 0) (Znth q order 0)) ->
  0 <= u < v -> v < Zlength order ->
  u < Zlength order ->
  sale_before a w (Znth u order 0) (Znth v order 0).
Proof.
  intros a w n order u v Hn Hperm Hsorted Huv Hv Hu.
  apply Hsorted. exact Huv. exact Hv.
Qed.

Lemma sale_sorted_order_unique__count_semantics: forall a w n order order',
  Zlength a = n -> Zlength w = n ->
  (forall idx, In idx order -> 0 <= idx < n) ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  NoDup order -> NoDup order' -> Permutation order order' ->
  (forall u v, 0 <= u < v -> v < Zlength order ->
    sale_before a w (Znth u order 0) (Znth v order 0)) ->
  (forall u v, 0 <= u < v -> v < Zlength order' ->
    sale_before a w (Znth u order' 0) (Znth v order' 0)) ->
  order = order'.
Proof.
  intros a w n order. induction order as [|x xs IH]; intros order' Hlena Hlenw Hidx Ha Hw Hnd Hnd' Hperm Hsorted Hsorted'.
  - destruct order' as [|y ys].
    + reflexivity.
    + exfalso. apply Permutation_nil in Hperm. discriminate Hperm.
  - destruct order' as [|y ys].
    + exfalso. apply Permutation_sym in Hperm. apply Permutation_nil in Hperm. discriminate Hperm.
    + inversion Hnd as [|xx xxs Hxnot Hndxs]; subst xx xxs.
      inversion Hnd' as [|yy yys Hynot Hndys]; subst yy yys.
      assert (Hx_bounds : 0 <= x < n) by (apply Hidx; left; reflexivity).
      assert (Hy_bounds : 0 <= y < n).
      { apply Hidx. eapply (@Permutation_in Z (y::ys) (x::xs) y).
        + apply Permutation_sym. exact Hperm.
        + left. reflexivity. }
      destruct (Z.eq_dec x y) as [Hxy|Hxy].
      * subst y. f_equal.
        apply (IH ys Hlena Hlenw).
        { intros idx Hidxmem. apply Hidx. right. exact Hidxmem. }
        { exact Ha. }
        { exact Hw. }
        { exact Hndxs. }
        { exact Hndys. }
        { apply (@Permutation_cons_inv Z xs ys x). exact Hperm. }
        { intros u v Huv Hv.
          assert (Huv' : 0 <= u+1 < v+1) by lia.
          assert (Hv' : v+1 < Zlength (x::xs)).
          { rewrite Zlength_cons. pose proof (Zlength_nonneg xs). lia. }
          pose proof (Hsorted (u+1) (v+1) Huv' Hv') as H.
          rewrite Znth_cons in H by lia. rewrite Znth_cons in H by lia.
          replace (u+1-1) with u in H by lia. replace (v+1-1) with v in H by lia.
          exact H. }
        { intros u v Huv Hv.
          assert (Huv' : 0 <= u+1 < v+1) by lia.
          assert (Hv' : v+1 < Zlength (x::ys)).
          { rewrite Zlength_cons. pose proof (Zlength_nonneg ys). lia. }
          pose proof (Hsorted' (u+1) (v+1) Huv' Hv') as H.
          rewrite Znth_cons in H by lia. rewrite Znth_cons in H by lia.
          replace (u+1-1) with u in H by lia. replace (v+1-1) with v in H by lia.
          exact H. }
      * exfalso.
        assert (Hxmem : In x (y::ys)).
        { eapply (@Permutation_in Z (x::xs) (y::ys) x Hperm). left. reflexivity. }
        destruct (In_Znth_index__count_semantics (y::ys) x 0 Hxmem) as [p [Hp Hpx]].
        assert (Hppos : p <> 0).
        { intro Hp0. subst p. simpl in Hpx. apply Hxy. exact (eq_sym Hpx). }
        assert (Hymem : In y (x::xs)).
        { eapply (@Permutation_in Z (y::ys) (x::xs) y). apply Permutation_sym. exact Hperm. left. reflexivity. }
        destruct (In_Znth_index__count_semantics (x::xs) y 0 Hymem) as [q [Hq Hqy]].
        assert (Hqpos : q <> 0).
        { intro Hq0. subst q. simpl in Hqy. apply Hxy. exact Hqy. }
        assert (Hyx_before : sale_before a w y x).
        { assert (H0p : 0 <= 0 < p) by lia.
          assert (Hp' : p < Zlength (y::ys)) by exact (proj2 Hp).
          pose proof (Hsorted' 0 p H0p Hp') as H.
          simpl in H. rewrite Hpx in H. exact H. }
        assert (Hxy_before : sale_before a w x y).
        { assert (H0q : 0 <= 0 < q) by lia.
          assert (Hq' : q < Zlength (x::xs)) by exact (proj2 Hq).
          pose proof (Hsorted 0 q H0q Hq') as H.
          simpl in H. rewrite Hqy in H. exact H. }
        apply (sale_before_antisym__count_semantics a w n x y Hx_bounds Hy_bounds Hxy Ha Hw).
        split; assumption.
Qed.

Lemma sale_good_canonical__count_semantics: forall a w m n order,
  Zlength a = n -> Zlength w = n ->
  (forall k, 0 <= k < n -> 1 <= Znth k a 0 <= 1000000000) ->
  (forall k, 0 <= k < n -> Znth k w 0 = 1 \/ Znth k w 0 = 2) ->
  Permutation order (Zrange 0 n) ->
  (forall u v, 0 <= u < v -> v < Zlength order ->
    sale_before a w (Znth u order 0) (Znth v order 0)) ->
  sale_good a w m <->
  max_value_of_subset Z.le
  (fun chosen:list Z => NoDup chosen /\
    (forall i, In i chosen -> 0<=i<Zlength a) /\
    sum (map (fun i=>Znth i w 0) chosen)<=m)
  (fun chosen => sum (map (fun i=>Znth i a 0) chosen))
  (sale_purchase a w order m).
Proof.
  intros a w m n order Hlena Hlenw Ha Hw Hperm Hsorted.
  unfold sale_good. split.
  - intros [order0 [Hperm0 [Hsorted0 Hmax0]]].
    rewrite Hlena in Hperm0.
    assert (Hnd : NoDup order).
    { eapply (@Permutation_NoDup Z (Zrange 0 n) order).
      + apply Permutation_sym. exact Hperm.
      + apply Zrange_NoDup__count_semantics. }
    assert (Hnd0 : NoDup order0).
    { eapply (@Permutation_NoDup Z (Zrange 0 n) order0).
      + apply Permutation_sym. exact Hperm0.
      + apply Zrange_NoDup__count_semantics. }
    assert (Hperm00 : Permutation order order0).
    { eapply Permutation_trans; [exact Hperm|]. apply Permutation_sym. exact Hperm0. }
    assert (Hidx : forall idx, In idx order -> 0 <= idx < n).
    { intros idx Hidx.
      assert (Hin_range : In idx (Zrange 0 n)).
      { eapply (@Permutation_in Z order (Zrange 0 n) idx Hperm). exact Hidx. }
      apply (proj2 (Zrange_mem__count_semantics 0 n idx)). exact Hin_range. }
    pose proof (sale_sorted_order_unique__count_semantics a w n order order0
      Hlena Hlenw Hidx Ha Hw Hnd Hnd0 Hperm00 Hsorted Hsorted0) as Huniq.
    rewrite Huniq. exact Hmax0.
  - intro Hmax. exists order. split; [rewrite Hlena; exact Hperm|]. split; [exact Hsorted|exact Hmax].
Qed.


Lemma sale_perm_pull_nth_replace_nat : forall {A:Type} (l:list A) (i:nat) (x d:A),
  (i < length l)%nat ->
  Permutation (nth i l d :: replace_nth i l x) (x :: l).
Proof.
  induction l as [|a t IH]; intros i x d Hi.
  - simpl in Hi. lia.
  - destruct i as [|i].
    + simpl. apply perm_swap.
    + simpl in Hi. simpl.
      assert (Hi' : (i < length t)%nat) by lia.
      apply Permutation_trans with (l' := a :: nth i t d :: replace_nth i t x).
      * apply perm_swap.
      * apply Permutation_trans with (l' := a :: x :: t).
        -- change (Permutation ([a] ++ (nth i t d :: replace_nth i t x))
                    ([a] ++ (x :: t))).
           apply Permutation_app_head.
           exact (IH i x d Hi').
        -- apply perm_swap.
Qed.

Lemma sale_perm_replace_nth_swap_nat : forall {A:Type} (l:list A) (i j:nat) (d:A),
  (i < length l)%nat -> (j < length l)%nat ->
  Permutation (replace_nth i (replace_nth j l (nth i l d)) (nth j l d)) l.
Proof.
  induction l as [|a t IH]; intros i j d Hi Hj.
  - simpl in Hi. lia.
  - destruct i as [|i]; destruct j as [|j].
    + simpl. apply Permutation_refl.
    + simpl in Hi. simpl in Hj. simpl.
      assert (Hjn : (j < length t)%nat) by lia.
      exact (sale_perm_pull_nth_replace_nat t j a d Hjn).
    + simpl in Hi. simpl in Hj. simpl.
      assert (Hin : (i < length t)%nat) by lia.
      exact (sale_perm_pull_nth_replace_nat t i a d Hin).
    + simpl in Hi. simpl in Hj. simpl.
      assert (Hin : (i < length t)%nat) by lia.
      assert (Hjn : (j < length t)%nat) by lia.
      change (Permutation ([a] ++ replace_nth i (replace_nth j t (nth i t d)) (nth j t d))
                ([a] ++ t)).
      apply Permutation_app_head.
      exact (IH i j d Hin Hjn).
Qed.

Lemma sale_perm_swap_Z : forall (l:list Z) (i j d:Z),
  0 <= i < Zlength l -> 0 <= j < Zlength l ->
  Permutation (replace_Znth j (Znth i l d) (replace_Znth i (Znth j l d) l)) l.
Proof.
  intros l i j d Hi Hj.
  unfold replace_Znth.
  assert (Hin : (Z.to_nat i < length l)%nat).
  { rewrite Zlength_correct in Hi. apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. exact (proj2 Hi). }
  assert (Hjn : (Z.to_nat j < length l)%nat).
  { rewrite Zlength_correct in Hj. apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. exact (proj2 Hj). }
  replace (Znth i l d) with (nth (Z.to_nat i) l d) by reflexivity.
  replace (Znth j l d) with (nth (Z.to_nat j) l d) by reflexivity.
  exact (sale_perm_replace_nth_swap_nat l (Z.to_nat j) (Z.to_nat i) d Hjn Hin).
Qed.

From Stdlib Require Import Znumtheory.
Local Lemma sale_fermat_residue_certificate :
  forallb (fun u => Z.eqb (Zpow_facts.Zpow_mod u (998244353 - 1) 998244353) 1)
    (Zrange 1 5001) = true.
Proof.
  vm_compute.
  reflexivity.
Qed.

Lemma sale_pow_pred_mod_bound : forall u e:Z,
  e = 998244353 - 1 -> 1 <= u <= 5000 -> u ^ e mod 998244353 = 1.
Proof.
  intros u e He Hu.
  subst e.
  assert (Hin : In u (Zrange 1 5001)).
  { apply (proj1 (In_Zrange 1 5001 u)). lia. }
  pose proof sale_fermat_residue_certificate as Hchecked.
  apply forallb_forall with (x := u) in Hchecked.
  - apply Z.eqb_eq in Hchecked.
    rewrite Zpow_facts.Zpow_mod_correct in Hchecked by lia.
    exact Hchecked.
  - exact Hin.
Qed.

Lemma sale_inverse_factorials_descend : forall (g:list Z) (u hi:Z),
  0 < u -> u <= 5000 -> u < hi -> hi <= Zlength g ->
  (forall v, u <= v < hi -> 0 <= Znth v g 0 /\ Znth v g 0 < 998244353) ->
  sale_inverse_factorials g u hi ->
  sale_inverse_factorials
    (replace_Znth (u-1) (signed_last_nbits (Z.rem (Znth u g 0 * u) 998244353) 32) g)
    (u-1) hi.
Proof.
  intros g u hi Hupos Hubound Huhi HhiLen Hrange Hinvg.
  unfold sale_inverse_factorials in *.
  remember 998244351 as E in *.
  intros k Hk.
  destruct (Z.eq_dec k (u-1)) as [Hkcase | Hkcase].
  - subst k.
    assert (HguRange : 0 <= Znth u g 0 /\ Znth u g 0 < 998244353)
      by (apply Hrange; lia).
    rewrite sale_Znth_replace_same by lia.
    assert (Hcast : signed_last_nbits (Z.rem (Znth u g 0 * u) 998244353) 32 =
        Z.rem (Znth u g 0 * u) 998244353)
      by (apply sale_cast_mul_mod; [exact (proj1 HguRange) | lia]).
    rewrite Hcast.
    rewrite (Hinvg u) by lia.
    rewrite <- (Z.rem_mod_nonneg ((factorial u mod 998244353) ^ E) 998244353
      ltac:(apply Z.pow_nonneg; apply sale_mod_bound; lia) ltac:(lia)).
    rewrite Z.mul_rem_idemp_l by lia.
    rewrite <- Z.mul_rem_idemp_l by lia.
    rewrite (Z.rem_mod_nonneg ((factorial u mod 998244353) ^ E) 998244353
      ltac:(apply Z.pow_nonneg; apply sale_mod_bound; lia) ltac:(lia)).
    rewrite <- (Zpow_facts.Zpower_mod (factorial u) E 998244353) by lia.
    rewrite <- (Z.rem_mod_nonneg ((factorial u) ^ E) 998244353
      ltac:(apply Z.pow_nonneg; apply sale_factorial_nonneg) ltac:(lia)).
    rewrite Z.mul_rem_idemp_l by lia.
    pose proof (factorial_inc (u-1) ltac:(lia)) as Hfac.
    replace (u - 1 + 1) with u in Hfac by lia.
    rewrite Hfac.
    rewrite (Zpow_facts.Zmult_power (factorial (u-1)) u E) by lia.
    replace (factorial (u-1) ^ E * u ^ E * u) with
      (factorial (u-1) ^ E * (u ^ E * u)) by
      (rewrite <- Z.mul_assoc; reflexivity).
    replace (u ^ E * u) with (u * u ^ E) by (apply Z.mul_comm).
    rewrite <- Z.pow_succ_r by lia.
    replace (factorial (u-1) ^ E * u ^ (Z.succ E)) with
      (u ^ (Z.succ E) * factorial (u-1) ^ E) by (apply Z.mul_comm).
    rewrite <- Z.mul_rem_idemp_l by lia.
    rewrite (Z.rem_mod_nonneg (u ^ (Z.succ E)) 998244353
      ltac:(apply Z.pow_nonneg; lia) ltac:(lia)).
    assert (HuFerm : u ^ (Z.succ E) mod 998244353 = 1)
      by (apply sale_pow_pred_mod_bound; lia).
    rewrite HuFerm.
    rewrite Z.mul_1_l.
    rewrite (Z.rem_mod_nonneg (factorial (u-1) ^ E) 998244353
      ltac:(apply Z.pow_nonneg; apply sale_factorial_nonneg) ltac:(lia)).
    rewrite (Zpow_facts.Zpower_mod (factorial (u-1)) E 998244353) by lia.
    reflexivity.
  - rewrite sale_Znth_replace_diff by (try exact Hkcase; lia).
    apply Hinvg; lia.
Qed.



Lemma sale_Znth_In_default : forall {A:Type} (l:list A) (i:Z) (d:A),
  0 <= i < Zlength l -> In (Znth i l d) l.
Proof.
  intros A l. induction l as [|x t IH]; intros i d Hi.
  - rewrite Zlength_nil in Hi; lia.
  - rewrite Zlength_cons in Hi.
    destruct (Z.eq_dec i 0) as [->|Hi0].
    + left. reflexivity.
    + right. rewrite Znth_cons by lia.
      apply IH with (i := i-1). lia.
Qed.
Lemma sale_decreasing_indexed : forall (l:list Z),
  decreasing l -> forall i j:Z, 0 <= i < j -> j < Zlength l -> Znth j l 0 <= Znth i l 0.
Proof.
  intros l Hdec. induction l as [|x t IH]; intros i j Hij Hj.
  - simpl in Hj; rewrite Zlength_nil in Hj; lia.
  - simpl in Hdec. simpl in Hj. rewrite Zlength_cons in Hj.
    destruct (Z.eq_dec i 0) as [->|Hi0].
    + replace (Znth j (x :: t) 0) with (Znth (j-1) t 0)
        by (symmetry; apply Znth_cons; lia).
      replace (Znth 0 (x :: t) 0) with x by reflexivity.
      eapply decreasing_aux_head_ge_all_In with (x := x) (y := Znth (j-1) t 0).
      * exact Hdec.
      * apply sale_Znth_In_default. lia.
    + assert (0 < i) by lia.
      assert (0 < j) by lia.
      replace (Znth i (x :: t) 0) with (Znth (i-1) t 0)
        by (symmetry; apply Znth_cons; lia).
      replace (Znth j (x :: t) 0) with (Znth (j-1) t 0)
        by (symmetry; apply Znth_cons; lia).
      apply IH with (i := i-1) (j := j-1).
      * exact (decreasing_aux_tail_decreasing t x Hdec).
      * lia.
      * lia.
Qed.

Lemma sale_indexed_decreasing : forall (l:list Z),
  (forall i j:Z, 0 <= i < j -> j < Zlength l -> Znth j l 0 <= Znth i l 0) ->
  decreasing l.
Proof.
  intros l. induction l as [|x t IH]; intros Hidx.
  - simpl; auto.
  - destruct t as [|y t]; simpl; auto.
    simpl. split.
    + assert (Hp0 : 0 <= 0 /\ 0 < 1) by (split; lia).
      assert (Hp1 : 1 < Zlength (x :: y :: t)).
      { assert (HlenXYT : Zlength (x :: y :: t) = Z.succ (Z.succ (Zlength t))).
        { rewrite Zlength_cons. rewrite Zlength_cons. reflexivity. }
        rewrite HlenXYT. pose proof (Zlength_nonneg t). lia. }
      pose proof (Hidx 0 1 Hp0 Hp1) as Hh.
      simpl in Hh. exact Hh.
    + apply IH.
      intros i j Hij Hj.
      assert (Hp0 : 0 <= i+1 /\ i+1 < j+1) by lia.
      assert (Hp1 : j+1 < Zlength (x :: y :: t)).
      { assert (HlenYT : Zlength (y :: t) = Z.succ (Zlength t)).
        { rewrite Zlength_cons. reflexivity. }
        assert (HlenXYT : Zlength (x :: y :: t) = Z.succ (Zlength (y :: t))).
        { rewrite Zlength_cons. reflexivity. }
        rewrite HlenYT in Hj. rewrite HlenXYT, HlenYT.
        pose proof (Zlength_nonneg t). lia. }
      pose proof (Hidx (i+1) (j+1) Hp0 Hp1) as Hh.
      replace (Znth (i+1) (x :: y :: t) 0) with (Znth i (y :: t) 0) in Hh
        by (symmetry; rewrite Znth_cons by lia; replace (i+1-1) with i by lia; reflexivity).
      replace (Znth (j+1) (x :: y :: t) 0) with (Znth j (y :: t) 0) in Hh
        by (symmetry; rewrite Znth_cons by lia; replace (j+1-1) with j by lia; reflexivity).
      exact Hh.
Qed.

Lemma sale_swap_progress_preserves : forall (l:list Z) (n s pick q:Z),
  Zlength l = n ->
  0 <= s -> s < n -> s <= pick -> pick < n -> s + 1 <= q -> q <= n -> q >= n ->
  (forall v:Z, 0 <= v < n -> 1 <= Znth v l 0 <= 1000000000) ->
  decreasing (sublist 0 s l) ->
  (forall x y:Z, (0 <= x < s /\ s <= y) /\ y < n -> Znth y l 0 <= Znth x l 0) ->
  (forall x:Z, s <= x < q -> Znth x l 0 <= Znth pick l 0) ->
  let l' := replace_Znth pick (Znth s l 0) (replace_Znth s (Znth pick l 0) l) in
  (forall v:Z, 0 <= v < n -> 1 <= Znth v l' 0 <= 1000000000) /\
  decreasing (sublist 0 (s+1) l') /\
  (forall x y:Z, (0 <= x < s+1 /\ s+1 <= y) /\ y < n -> Znth y l' 0 <= Znth x l' 0).
Proof.
  intros l n s pick q Hlen Hs0 Hsn Hsp Hpn Hsq Hqn Hqge Hbound Hdec Hdom Hmax.
  cbv zeta. set (l' := replace_Znth pick (Znth s l 0) (replace_Znth s (Znth pick l 0) l)).
  assert (HsL : 0 <= s < Zlength l) by lia.
  assert (HpL : 0 <= pick < Zlength l) by lia.
  pose proof (sale_Zlength_replace_Znth l s (Znth pick l 0)) as HlenS.
  pose proof (sale_Zlength_replace_Znth (replace_Znth s (Znth pick l 0) l) pick
              (Znth s l 0)) as HlenP0.
  assert (HlenP : Zlength (replace_Znth pick (Znth s l 0)
              (replace_Znth s (Znth pick l 0) l)) = Zlength l) by lia.
  assert (Hsl : Znth s l' 0 = Znth pick l 0).
  { unfold l'. destruct (Z.eq_dec pick s) as [Hps|Hps].
    - subst pick. rewrite !sale_Znth_replace_same by lia. reflexivity.
    - rewrite sale_Znth_replace_diff by lia. rewrite sale_Znth_replace_same by lia. reflexivity. }
  assert (Hpl : Znth pick l' 0 = Znth s l 0).
  { unfold l'. destruct (Z.eq_dec pick s) as [Hps|Hps].
    - subst pick. rewrite !sale_Znth_replace_same by lia. reflexivity.
    - rewrite sale_Znth_replace_same by lia. reflexivity. }
  assert (Hother : forall k:Z, 0 <= k < n -> k <> s -> k <> pick -> Znth k l' 0 = Znth k l 0).
  { intros k Hk Hks Hkp. unfold l'. rewrite sale_Znth_replace_diff by lia.
    rewrite sale_Znth_replace_diff by lia. reflexivity. }
  assert (HidxOld : forall i j:Z, 0 <= i < j -> j < s -> Znth j l 0 <= Znth i l 0).
  { intros i j Hij Hjs.
    pose proof (sale_decreasing_indexed (sublist 0 s l) Hdec i j Hij) as Hh.
    assert (Hsok : 0 <= s <= Zlength l) by lia.
    rewrite Zlength_sublist in Hh by lia.
    replace (s - 0) with s in Hh by lia.
    rewrite !Znth_sublist in Hh by lia.
    replace (j + 0) with j in Hh by lia.
    replace (i + 0) with i in Hh by lia.
    exact (Hh Hjs). }
  split; [|split].
  - intros v Hv. destruct (Z.eq_dec v s) as [->|Hvs].
    + rewrite Hsl. apply Hbound; lia.
    + destruct (Z.eq_dec v pick) as [->|Hvp].
      * rewrite Hpl. apply Hbound; lia.
      * rewrite (Hother v Hv Hvs Hvp). apply Hbound; lia.
  - apply sale_indexed_decreasing.
    assert (Hsok : 0 <= s + 1 <= Zlength l') by (unfold l'; rewrite sale_Zlength_replace_Znth, sale_Zlength_replace_Znth, Hlen; lia).
    intros i j Hij Hj.
    rewrite Zlength_sublist in Hj by lia.
    replace (s + 1 - 0) with (s+1) in Hj by lia.
    rewrite !Znth_sublist by lia.
    replace (i + 0) with i by lia.
    replace (j + 0) with j by lia.
    assert (His : i <> s) by lia.
    assert (Hjle : j <= s) by lia.
    destruct (Z.eq_dec j s) as [->|Hjs].
    + rewrite Hsl.
      assert (Hip : i <> pick) by lia.
      rewrite (Hother i ltac:(lia) His Hip).
      apply Hdom. lia.
    + destruct (Z.eq_dec j pick) as [->|Hjp]; [lia|].
      assert (Hip : i <> pick) by lia.
      rewrite (Hother i ltac:(lia) His Hip).
      rewrite (Hother j ltac:(lia) Hjs Hjp).
      apply HidxOld; lia.
  - intros x y Hxy.
    destruct (Z.eq_dec x s) as [->|Hxs].
    + assert (Hys : y <> s) by lia.
      destruct (Z.eq_dec y pick) as [->|Hyp].
      * rewrite Hsl. rewrite Hpl. apply Hmax. lia.
      * rewrite Hsl. rewrite (Hother y ltac:(lia) Hys Hyp). apply Hmax. lia.
    + assert (Hxs0 : 0 <= x < s) by lia.
      assert (Hxp : x <> pick) by lia.
      assert (Hys : y <> s) by lia.
      rewrite (Hother x ltac:(lia) Hxs Hxp).
      destruct (Z.eq_dec y pick) as [->|Hyp].
      * rewrite Hpl. apply Hdom. lia.
      * rewrite (Hother y ltac:(lia) Hys Hyp). apply Hdom. lia.
Qed.

Lemma sale_Zrange_extend_right : forall lo hi:Z,
  lo <= hi -> Zrange lo (hi+1) = Zrange lo hi ++ [hi].
Proof.
  intros lo hi Hle. unfold Zrange.
  replace (Z.to_nat (hi + 1 - lo)) with (Z.to_nat (hi - lo) + 1)%nat by lia.
  rewrite Zrange_aux_app.
  replace (lo + Z.of_nat (Z.to_nat (hi - lo))) with hi.
  - reflexivity.
  - rewrite Z2Nat.id by lia. lia.
Qed.

Lemma sale_bad_prefix_succ : forall (a:list Z) (m i j:Z),
  i + 1 <= j ->
  sale_bad_prefix a m i (j+1) =
    (sale_bad_prefix a m i j + sale_bad_term a m i j) mod 998244353.
Proof.
  intros a m i j Hij.
  unfold sale_bad_prefix.
  rewrite (sale_Zrange_extend_right (i+1) j) by lia.
  rewrite map_app.
  rewrite AUXLib.ListLib.sum_app.
  simpl.
  symmetry.
  rewrite Z.add_mod_idemp_l by lia.
  f_equal; ring.
Qed.

Lemma sale_bad_term_zero_range : forall (a:list Z) (m i j:Z),
  m - i - 2 < 0 \/ j - 1 < m - i - 2 ->
  sale_bad_term a m i j = 0.
Proof.
  intros a m i j Hrange.
  unfold sale_bad_term.
  destruct ((Znth j a 0 <? Znth i a 0) && (Znth i a 0 <? 2 * Znth j a 0)) eqn:Hcond; [|reflexivity].
  unfold sale_choose.
  destruct ((0 <=? m - i - 2) && (m - i - 2 <=? j - 1)) eqn:Hvalid; [|reflexivity].
  apply andb_true_iff in Hvalid as [Hlo Hhi].
  apply Z.leb_le in Hlo. apply Z.leb_le in Hhi.
  exfalso. destruct Hrange as [Hr|Hr]; lia.
Qed.

Lemma sale_Zrange_empty : forall lo:Z, Zrange lo lo = [].
Proof.
  intros lo. unfold Zrange.
  replace (Z.to_nat (lo - lo)) with 0%nat by lia.
  reflexivity.
Qed.

Lemma sale_list_sum_map_zero : forall (l:list Z) (f:Z -> Z),
  (forall x:Z, In x l -> f x = 0) ->
  AUXLib.ListLib.sum (map f l) = 0.
Proof.
  induction l as [|x t IH]; intros f H.
  - reflexivity.
  - simpl. rewrite H by (left; reflexivity). rewrite IH by (intros; apply H; right; assumption). lia.
Qed.

Lemma sale_bad_term_zero_value_ge : forall (a:list Z) (m i j:Z),
  Znth i a 0 <= Znth j a 0 -> sale_bad_term a m i j = 0.
Proof.
  intros a m i j Hle.
  unfold sale_bad_term.
  destruct ((Znth j a 0 <? Znth i a 0) && (Znth i a 0 <? 2 * Znth j a 0)) eqn:Hcond; [|reflexivity].
  apply andb_true_iff in Hcond as [Hji _].
  apply Z.ltb_lt in Hji. exfalso. lia.
Qed.

Lemma sale_bad_term_zero_two_ge : forall (a:list Z) (m i j:Z),
  2 * Znth j a 0 <= Znth i a 0 -> sale_bad_term a m i j = 0.
Proof.
  intros a m i j Hle.
  unfold sale_bad_term.
  destruct ((Znth j a 0 <? Znth i a 0) && (Znth i a 0 <? 2 * Znth j a 0)) eqn:Hcond; [|reflexivity].
  apply andb_true_iff in Hcond as [_ Hi2].
  apply Z.ltb_lt in Hi2. exfalso. lia.
Qed.

Lemma sale_bad_prefix_next_row_invalid : forall (a:list Z) (m i:Z),
  0 <= i -> m - i - 2 < 0 ->
  sale_bad_prefix a m (i+1) (i+2) = sale_bad_prefix a m i (i+1).
Proof.
  intros a m i Hi0 Hr.
  unfold sale_bad_prefix.
  rewrite (sale_Zrange_extend_right 0 i) by lia.
  rewrite (sale_Zrange_empty (i+1)).
  replace ((i + 1) + 1) with (i+2) by ring.
  rewrite (sale_Zrange_empty (i+2)).
  simpl.
  rewrite map_app.
  rewrite AUXLib.ListLib.sum_app.
  simpl.
  assert (Hrow : AUXLib.ListLib.sum
    (map (fun y => sale_bad_term a m i y) (Zrange (i+1) (Zlength a))) = 0).
  { apply sale_list_sum_map_zero.
    intros y Hy. apply sale_bad_term_zero_range. left. exact Hr. }
  rewrite Hrow.
  f_equal; ring.
Qed.

Lemma sale_factorial_zero : factorial 0 = 1.
Proof.
  unfold factorial; reflexivity.
Qed.

Lemma sale_factorial_pos : forall n:Z, 0 < factorial n.
Proof.
  intros n.
  unfold factorial.
  pose proof (lt_O_fact (Z.to_nat n)) as Hpos.
  destruct (fact (Z.to_nat n)) as [|m].
  - exfalso; lia.
  - simpl; lia.
Qed.

Lemma sale_mul_pos : forall a b:Z, 0 < a -> 0 < b -> 0 < a*b.
Proof.
  intros a b Ha Hb.
  apply (proj2 (Z.mul_pos a b)).
  left; split; assumption.
Qed.

Lemma sale_Z_of_nat_succ : forall n:nat, Z.of_nat (S n) = Z.of_nat n + 1.
Proof.
  intros n.
  change (Z.pos (Pos.of_succ_nat n) = Z.of_nat n + 1).
  rewrite Zpos_P_of_succ_nat.
  lia.
Qed.

Lemma sale_of_nat_nonneg : forall n:nat, 0 <= Z.of_nat n.
Proof.
  induction n as [|n IH].
  - reflexivity.
  - rewrite sale_Z_of_nat_succ; lia.
Qed.

Lemma sale_of_nat_le_z : forall a b:nat, (a <= b)%nat -> Z.of_nat a <= Z.of_nat b.
Proof.
  intros a b Hab.
  destruct (Z_le_gt_dec (Z.of_nat a) (Z.of_nat b)) as [Hz|Hz].
  - exact Hz.
  - assert (Hzlt : Z.of_nat b < Z.of_nat a) by lia.
    assert (Hbalt : (b < a)%nat) by exact (proj2 (Nat2Z.inj_lt b a) Hzlt).
    lia.
Qed.

Lemma sale_of_nat_lt_z : forall a b:nat, (a < b)%nat -> Z.of_nat a < Z.of_nat b.
Proof.
  intros a b Hab.
  destruct (Z_le_gt_dec (Z.of_nat b) (Z.of_nat a)) as [Hz|Hz].
  - assert (Hba : (b <= a)%nat) by exact (proj2 (Nat2Z.inj_le b a) Hz).
    lia.
  - assert (Hzlt : Z.of_nat a < Z.of_nat b) by lia.
    exact Hzlt.
Qed.

Lemma sale_choose_of_valid : forall n r:Z, 0 <= r -> r <= n ->
  sale_choose n r = factorial n / (factorial r * factorial (n-r)).
Proof.
  intros n r Hr0 Hrn.
  unfold sale_choose.
  assert (Hrb : 0 <=? r = true) by (apply Z.leb_le; lia).
  assert (Hrnb : r <=? n = true) by (apply Z.leb_le; lia).
  rewrite Hrb, Hrnb.
  reflexivity.
Qed.

Lemma sale_choose_mul_den_zero : forall n:Z, 0 <= n ->
  sale_choose n 0 * (factorial 0 * factorial (n-0)) = factorial n.
Proof.
  intros n Hn0.
  assert (Hn0z : 0 <= n) by lia.
  rewrite sale_choose_of_valid by lia.
  replace (n-0) with n by lia.
  rewrite sale_factorial_zero.
  replace (1 * factorial n) with (factorial n) by ring.
  assert (Hq : factorial n / factorial n = 1).
  { transitivity ((1 * factorial n) / factorial n).
    - f_equal; ring.
    - rewrite Z.div_mul by (pose proof (sale_factorial_pos n); lia).
      reflexivity. }
  rewrite Hq.
  ring.
Qed.

Lemma sale_choose_mul_den_diag : forall n:Z, 0 <= n ->
  sale_choose n n * (factorial n * factorial (n-n)) = factorial n.
Proof.
  intros n Hn0.
  rewrite sale_choose_of_valid by lia.
  replace (n-n) with 0 by lia.
  rewrite sale_factorial_zero.
  replace (factorial n * 1) with (factorial n) by ring.
  assert (Hq : factorial n / factorial n = 1).
  { transitivity ((1 * factorial n) / factorial n).
    - f_equal; ring.
    - rewrite Z.div_mul by (pose proof (sale_factorial_pos n); lia).
      reflexivity. }
  rewrite Hq.
  ring.
Qed.

Lemma sale_choose_mul_den_nat : forall nn rr:nat, (rr <= nn)%nat ->
  sale_choose (Z.of_nat nn) (Z.of_nat rr) *
    (factorial (Z.of_nat rr) * factorial (Z.of_nat nn - Z.of_nat rr)) =
  factorial (Z.of_nat nn).
Proof.
  induction nn as [|nn IH]; intros rr Hrr.
  - assert (rr = 0)%nat by lia; subst rr.
    apply sale_choose_mul_den_zero; lia.
  - destruct rr as [|rr].
    + apply sale_choose_mul_den_zero; lia.
    + destruct (lt_eq_lt_dec rr nn) as [[Hlt|Heq]|Hgt].
      * assert (HsN : Z.of_nat (S nn) = Z.of_nat nn + 1) by apply sale_Z_of_nat_succ.
        assert (HsR : Z.of_nat (S rr) = Z.of_nat rr + 1) by apply sale_Z_of_nat_succ.
        assert (HNR : Z.of_nat (S nn) - Z.of_nat (S rr) = Z.of_nat nn - Z.of_nat rr)
          by (rewrite HsN, HsR; lia).
        assert (HR0 : 0 <= Z.of_nat (S rr)) by apply sale_of_nat_nonneg.
        assert (HRN : Z.of_nat (S rr) <= Z.of_nat (S nn))
          by (apply sale_of_nat_le_z; lia).
        assert (Hc1 := IH rr ltac:(lia)).
        assert (Hc2 := IH (S rr) ltac:(lia)).
        assert (HfactN : factorial (Z.of_nat (S nn)) =
            factorial (Z.of_nat nn) * (Z.of_nat nn + 1)).
        { rewrite HsN. apply factorial_inc; lia. }
        assert (HfactR : factorial (Z.of_nat (S rr)) =
            factorial (Z.of_nat rr) * (Z.of_nat rr + 1)).
        { rewrite HsR. apply factorial_inc; lia. }
        assert (HfactNR : factorial (Z.of_nat nn - Z.of_nat rr) =
            factorial (Z.of_nat nn - Z.of_nat (S rr)) *
              (Z.of_nat nn - Z.of_nat rr)).
        { assert (Hx : 0 <= Z.of_nat nn - Z.of_nat (S rr)) by (rewrite HsR; lia).
          assert (Hinc := factorial_inc (Z.of_nat nn - Z.of_nat (S rr)) ltac:(lia)).
          assert (Hs : (Z.of_nat nn - Z.of_nat (S rr)) + 1 =
              Z.of_nat nn - Z.of_nat rr) by (rewrite HsR; lia).
          rewrite Hs in Hinc.
          exact Hinc. }
        assert (Hnum : factorial (Z.of_nat (S nn)) =
            (sale_choose (Z.of_nat nn) (Z.of_nat rr) +
             sale_choose (Z.of_nat nn) (Z.of_nat (S rr))) *
            (factorial (Z.of_nat (S rr)) *
             factorial (Z.of_nat (S nn) - Z.of_nat (S rr)))).
        { assert (Hterm1 :
              sale_choose (Z.of_nat nn) (Z.of_nat rr) *
                (factorial (Z.of_nat (S rr)) * factorial (Z.of_nat (S nn) - Z.of_nat (S rr))) =
              factorial (Z.of_nat nn) * (Z.of_nat rr + 1)).
          { rewrite HNR, HfactR.
            replace (sale_choose (Z.of_nat nn) (Z.of_nat rr) *
                ((factorial (Z.of_nat rr) * (Z.of_nat rr + 1)) * factorial (Z.of_nat nn - Z.of_nat rr)))
              with ((sale_choose (Z.of_nat nn) (Z.of_nat rr) *
                (factorial (Z.of_nat rr) * factorial (Z.of_nat nn - Z.of_nat rr))) *
                (Z.of_nat rr + 1)) by ring.
            rewrite Hc1.
            ring. }
          assert (Hterm2 :
              sale_choose (Z.of_nat nn) (Z.of_nat (S rr)) *
                (factorial (Z.of_nat (S rr)) * factorial (Z.of_nat (S nn) - Z.of_nat (S rr))) =
              factorial (Z.of_nat nn) * (Z.of_nat nn - Z.of_nat rr)).
          { rewrite HNR, HfactNR.
            replace (sale_choose (Z.of_nat nn) (Z.of_nat (S rr)) *
                (factorial (Z.of_nat (S rr)) *
                  (factorial (Z.of_nat nn - Z.of_nat (S rr)) * (Z.of_nat nn - Z.of_nat rr))))
              with ((sale_choose (Z.of_nat nn) (Z.of_nat (S rr)) *
                (factorial (Z.of_nat (S rr)) * factorial (Z.of_nat nn - Z.of_nat (S rr)))) *
                (Z.of_nat nn - Z.of_nat rr)) by ring.
            rewrite Hc2.
            ring. }
          rewrite HfactN.
          replace ((sale_choose (Z.of_nat nn) (Z.of_nat rr) +
              sale_choose (Z.of_nat nn) (Z.of_nat (S rr))) *
              (factorial (Z.of_nat (S rr)) * factorial (Z.of_nat (S nn) - Z.of_nat (S rr))))
            with (sale_choose (Z.of_nat nn) (Z.of_nat rr) *
                (factorial (Z.of_nat (S rr)) * factorial (Z.of_nat (S nn) - Z.of_nat (S rr))) +
                 sale_choose (Z.of_nat nn) (Z.of_nat (S rr)) *
                (factorial (Z.of_nat (S rr)) * factorial (Z.of_nat (S nn) - Z.of_nat (S rr)))) by ring.
          rewrite Hterm1, Hterm2.
          ring. }
        rewrite sale_choose_of_valid by lia.
        assert (HDpos : 0 < factorial (Z.of_nat (S rr)) *
            factorial (Z.of_nat (S nn) - Z.of_nat (S rr))).
        { exact (sale_mul_pos _ _ (sale_factorial_pos (Z.of_nat (S rr)))
            (sale_factorial_pos (Z.of_nat (S nn) - Z.of_nat (S rr)))). }
        assert (Hdiv : factorial (Z.of_nat (S nn)) /
            (factorial (Z.of_nat (S rr)) * factorial (Z.of_nat (S nn) - Z.of_nat (S rr))) =
            sale_choose (Z.of_nat nn) (Z.of_nat rr) + sale_choose (Z.of_nat nn) (Z.of_nat (S rr))).
        { rewrite Hnum.
          rewrite Z.div_mul by lia.
          reflexivity. }
        rewrite Hdiv.
        symmetry.
        exact Hnum.
      * subst rr.
        apply sale_choose_mul_den_diag; lia.
      * exfalso; lia.
Qed.

Lemma sale_choose_mul_den : forall n r:Z, 0 <= r -> r <= n ->
  sale_choose n r * (factorial r * factorial (n-r)) = factorial n.
Proof.
  intros n r Hr0 Hrn.
  remember (Z.to_nat n) as nn eqn:Hnn.
  remember (Z.to_nat r) as rr eqn:Hrr.
  assert (HnEq : Z.of_nat nn = n) by (rewrite Hnn; apply Z2Nat.id; lia).
  assert (HrEq : Z.of_nat rr = r) by (rewrite Hrr; apply Z2Nat.id; lia).
  assert (HleNat : (rr <= nn)%nat).
  { assert (Hz : Z.of_nat rr <= Z.of_nat nn) by (rewrite HnEq, HrEq; exact Hrn).
    exact (proj2 (Nat2Z.inj_le rr nn) Hz). }
  rewrite <- HnEq, <- HrEq.
  apply sale_choose_mul_den_nat; exact HleNat.
Qed.

Lemma sale_factorials_entry_rem : forall (f:list Z) (done k:Z),
  sale_factorials f done -> 0 <= k < done ->
  Znth k f 0 = factorial k % 998244353.
Proof.
  intros f done k Hf Hk.
  rewrite Hf by lia.
  symmetry.
  apply Z.rem_mod_nonneg.
  - apply sale_factorial_nonneg.
  - lia.
Qed.

Lemma sale_powers_entry_rem : forall (p:list Z) (done k:Z),
  sale_powers p done -> 0 <= k < done ->
  Znth k p 0 = 2 ^ k % 998244353.
Proof.
  intros p done k Hp Hk.
  rewrite Hp by lia.
  symmetry.
  apply Z.rem_mod_nonneg.
  - apply Z.pow_nonneg; lia.
  - lia.
Qed.

Lemma sale_inverse_factorials_entry_rem : forall (g:list Z) (hi k:Z),
  sale_inverse_factorials g 0 hi -> 0 <= k < hi ->
  Znth k g 0 = ((factorial k % 998244353) ^ 998244351) % 998244353.
Proof.
  intros g hi k Hg Hk.
  rewrite Hg by lia.
  assert (Hfac0 : 0 <= factorial k) by apply sale_factorial_nonneg.
  rewrite <- (Z.rem_mod_nonneg (factorial k) 998244353 Hfac0 ltac:(lia)).
  assert (Hrem0 : 0 <= factorial k % 998244353 /\ factorial k % 998244353 < 998244353)
    by (apply sale_rem_bound; lia).
  symmetry.
  apply Z.rem_mod_nonneg.
  - apply Z.pow_nonneg. exact (proj1 Hrem0).
  - lia.
Qed.

Lemma sale_choose_nonneg : forall n r:Z, 0 <= sale_choose n r.
Proof.
  intros n r.
  unfold sale_choose.
  destruct ((0 <=? r) && (r <=? n)) eqn:Hbool.
  - assert (HboolCopy := Hbool).
    apply andb_true_iff in Hbool as [Hrb Hrnb].
    apply Z.leb_le in Hrb. apply Z.leb_le in Hrnb.
    assert (Hexact := sale_choose_mul_den n r Hrb Hrnb).
    unfold sale_choose in Hexact.
    rewrite HboolCopy in Hexact.
    assert (Hdenpos : 0 < factorial r * factorial (n-r))
      by exact (sale_mul_pos _ _ (sale_factorial_pos r) (sale_factorial_pos (n-r))).
    pose proof (sale_factorial_pos n) as Hfacpos.
    destruct (Z_le_gt_dec 0 (factorial n / (factorial r * factorial (n-r)))) as [Hnon|Hneg].
    + exact Hnon.
    + assert (Hqneg : factorial n / (factorial r * factorial (n-r)) < 0) by lia.
      assert (HposNeg : 0 < (-(factorial n / (factorial r * factorial (n-r)))) *
          (factorial r * factorial (n-r)))
        by (apply sale_mul_pos; [lia | exact Hdenpos]).
      assert (HeqNeg : (-(factorial n / (factorial r * factorial (n-r)))) *
          (factorial r * factorial (n-r)) =
          -((factorial n / (factorial r * factorial (n-r))) *
          (factorial r * factorial (n-r)))) by ring.
      rewrite HeqNeg in HposNeg.
      assert (Hprodneg : (factorial n / (factorial r * factorial (n-r))) *
          (factorial r * factorial (n-r)) < 0) by lia.
      lia.
  - lia.
Qed.

Lemma sale_bad_term_nonneg : forall (a:list Z) (m i j:Z),
  0 <= sale_bad_term a m i j.
Proof.
  intros a m i j.
  unfold sale_bad_term.
  destruct ((Znth j a 0 <? Znth i a 0) && (Znth i a 0 <? 2 * Znth j a 0)) eqn:Hbool.
  - pose proof (sale_choose_nonneg (j-1) (m-i-2)) as Hchoose.
    assert (Hpow : 0 <= 2 ^ Zlength (filter (fun x => x <? Znth i a 0 - Znth j a 0) a))
      by (apply Z.pow_nonneg; lia).
    exact (Z.mul_nonneg_nonneg _ _ Hchoose Hpow).
  - lia.
Qed.

Lemma sale_pow_succ_mod : forall x e:Z, 0 <= e ->
  ((x ^ e % 998244353) * x) % 998244353 = x ^ (e+1) % 998244353.
Proof.
  intros x e He.
  replace (e+1) with (Z.succ e) by lia.
  rewrite Z.pow_succ_r by lia.
  rewrite Z.mul_rem_idemp_l by lia.
  rewrite (Z.mul_comm x (x^e)).
  reflexivity.
Qed.

Lemma sale_modpow_succ_residue : forall x e:Z, 0 <= x -> 0 <= e ->
  (((x % 998244353) ^ e % 998244353) * (x % 998244353)) % 998244353 =
  x ^ (e+1) % 998244353.
Proof.
  intros x e Hx He.
  rewrite sale_pow_succ_mod by lia.
  assert (Hremx : 0 <= x % 998244353 /\ x % 998244353 < 998244353)
    by (apply sale_rem_bound; lia).
  assert (Hpowrem : 0 <= (x % 998244353) ^ (e+1)) by (apply Z.pow_nonneg; lia).
  assert (Hpowx : 0 <= x ^ (e+1)) by (apply Z.pow_nonneg; lia).
  rewrite (Z.rem_mod_nonneg ((x % 998244353) ^ (e+1)) 998244353 Hpowrem ltac:(lia)).
  rewrite (Z.rem_mod_nonneg (x ^ (e+1)) 998244353 Hpowx ltac:(lia)).
  rewrite (Z.rem_mod_nonneg x 998244353 Hx ltac:(lia)).
  rewrite <- (Zpow_facts.Zpower_mod x (e+1) 998244353) by lia.
  reflexivity.
Qed.

Local Lemma sale_power_product_rem_one : forall x y e : Z,
  0 <= e ->
  x ^ e % 998244353 = 1 ->
  y ^ e % 998244353 = 1 ->
  (x * y) ^ e % 998244353 = 1.
Proof.
  intros x y e He Hx Hy.
  rewrite Z.pow_mul_l by exact He.
  rewrite (Z.mul_rem (x ^ e) (y ^ e) 998244353) by lia.
  rewrite Hx, Hy.
  reflexivity.
Qed.

Lemma sale_invfac_mul_fac_mod_nat : forall (nn:nat) (hi:Z) (g:list Z),
  sale_inverse_factorials g 0 hi -> Z.of_nat nn < hi -> Z.of_nat nn <= 5000 ->
  (Znth (Z.of_nat nn) g 0 * (factorial (Z.of_nat nn) % 998244353)) % 998244353 = 1.
Proof.
  induction nn as [|nn IH]; intros hi g Hg Hhi Hbnd.
  - change (0 < hi) in Hhi.
    assert (Hzero : 0 <= 0 < hi) by lia.
    assert (Hone : 1 % 998244353 = 1) by reflexivity.
    change ((Znth 0 g 0 * (factorial 0 % 998244353)) % 998244353 = 1).
    rewrite (sale_inverse_factorials_entry_rem g hi 0 Hg Hzero).
    rewrite sale_factorial_zero, Hone.
    rewrite Z.pow_1_l by lia.
    exact Hone.
  - assert (Hsucc := sale_Z_of_nat_succ nn).
    assert (HprevNonneg := sale_of_nat_nonneg nn).
    assert (HprevHi : Z.of_nat nn < hi) by (rewrite Hsucc in Hhi; lia).
    assert (HprevB : Z.of_nat nn <= 5000) by (rewrite Hsucc in Hbnd; lia).
    assert (HstepRange : 1 <= Z.of_nat (S nn) <= 5000) by (rewrite Hsucc; lia).
    assert (HstepIndex : 0 <= Z.of_nat (S nn) < hi) by (rewrite Hsucc; lia).
    assert (Hexp : 0 <= 998244351) by lia.
    assert (HpowExp : 0 <= 998244351 + 1) by lia.
    assert (HexpEq : 998244351 + 1 = 998244353 - 1) by reflexivity.
    assert (Hfac : factorial (Z.of_nat (S nn)) =
        factorial (Z.of_nat nn) * Z.of_nat (S nn)).
    { rewrite Hsucc. apply factorial_inc; lia. }
    assert (Hmod : 0 < 998244353) by reflexivity.
    pose proof (IH hi g Hg HprevHi HprevB) as Hprev.
    pose proof (sale_modpow_succ_residue (factorial (Z.of_nat nn)) 998244351
                  (sale_factorial_nonneg _) Hexp) as HprevConvert.
    pose proof (sale_inverse_factorials_entry_rem g hi (Z.of_nat nn)
                  Hg (conj HprevNonneg HprevHi)) as HprevEntry.
    rewrite HprevEntry in Hprev.
    pose proof (eq_trans (eq_sym HprevConvert) Hprev) as HprevPow.
    pose proof (sale_pow_pred_mod_bound (Z.of_nat (S nn)) (998244351 + 1)
                  HexpEq HstepRange) as HkPowMod.
    pose proof (Z.pow_nonneg (Z.of_nat (S nn)) (998244351 + 1)
                  (proj1 HstepIndex)) as HkPowNonneg.
    pose proof (eq_trans
      (Z.rem_mod_nonneg (Z.of_nat (S nn) ^ (998244351 + 1)) 998244353 HkPowNonneg Hmod)
      HkPowMod) as HkPow.
    pose proof (sale_modpow_succ_residue (factorial (Z.of_nat (S nn))) 998244351
                  (sale_factorial_nonneg _) Hexp) as HnextConvert.
    pose proof (sale_inverse_factorials_entry_rem g hi (Z.of_nat (S nn)) Hg HstepIndex)
      as HnextEntry.
    pose proof (f_equal
      (fun inverse => (inverse * (factorial (Z.of_nat (S nn)) % 998244353)) % 998244353)
      HnextEntry) as HentryProduct.
    pose proof (f_equal (fun f => f ^ (998244351 + 1) % 998244353) Hfac) as HfacPow.
    exact (eq_trans HentryProduct (eq_trans HnextConvert (eq_trans HfacPow
      (sale_power_product_rem_one (factorial (Z.of_nat nn)) (Z.of_nat (S nn))
        (998244351 + 1) HpowExp HprevPow HkPow)))).
Qed.

Lemma sale_invfac_mul_fac_mod : forall (g:list Z) (hi k:Z),
  sale_inverse_factorials g 0 hi -> 0 <= k < hi -> k <= 5000 ->
  (Znth k g 0 * (factorial k % 998244353)) % 998244353 = 1.
Proof.
  intros g hi k Hg Hk Hbnd.
  remember (Z.to_nat k) as nn eqn:Hnn.
  assert (HkEq : Z.of_nat nn = k) by (rewrite Hnn; apply Z2Nat.id; lia).
  rewrite <- HkEq.
  apply sale_invfac_mul_fac_mod_nat with (hi:=hi).
  - exact Hg.
  - rewrite HkEq; lia.
  - rewrite HkEq; lia.
Qed.

Lemma sale_inverse_factorials_range : forall (g:list Z) (hi k:Z),
  sale_inverse_factorials g 0 hi -> 0 <= k < hi ->
  0 <= Znth k g 0 /\ Znth k g 0 < 998244353.
Proof.
  intros g hi k Hg Hk.
  assert (Hmod : 0 < 998244353) by reflexivity.
  rewrite (Hg k Hk).
  exact (Z.mod_pos_bound ((factorial k mod 998244353) ^ 998244351) 998244353 Hmod).
Qed.

Lemma sale_choose_mod_tables : forall (f g:list Z) (hi n r:Z),
  sale_factorials f hi -> sale_inverse_factorials g 0 hi ->
  0 <= r -> r <= n -> n < hi -> n <= 5000 ->
  (((Znth n f 0 * Znth r g 0) % 998244353) * Znth (n-r) g 0) % 998244353 =
  sale_choose n r % 998244353.
Proof.
  intros f g hi n r Hf Hg Hr0 Hrn HnHi HnBound.
  assert (HrHi : r < hi) by lia.
  assert (Hnr0 : 0 <= n-r) by lia.
  assert (HnrHi : n-r < hi) by lia.
  assert (HrBound : r <= 5000) by lia.
  assert (HnrBound : n-r <= 5000) by lia.
  assert (HfN : Znth n f 0 = factorial n % 998244353)
    by exact (sale_factorials_entry_rem f hi n Hf ltac:(lia)).
  assert (HinvR := sale_invfac_mul_fac_mod g hi r Hg ltac:(lia) HrBound).
  assert (HinvNR := sale_invfac_mul_fac_mod g hi (n-r) Hg ltac:(lia) HnrBound).
  assert (Hexact := sale_choose_mul_den n r Hr0 Hrn).
  assert (HBR : (factorial r * Znth r g 0) % 998244353 = 1).
  { assert (Htmp : ((factorial r % 998244353) * Znth r g 0) % 998244353 = 1)
      by (rewrite Z.mul_comm; exact HinvR).
    rewrite Z.mul_rem_idemp_l in Htmp by lia.
    exact Htmp. }
  assert (HBNR : (factorial (n-r) * Znth (n-r) g 0) % 998244353 = 1).
  { assert (Htmp : ((factorial (n-r) % 998244353) * Znth (n-r) g 0) % 998244353 = 1)
      by (rewrite Z.mul_comm; exact HinvNR).
    rewrite Z.mul_rem_idemp_l in Htmp by lia.
    exact Htmp. }
  rewrite HfN.
  transitivity (((factorial n % 998244353) * Znth r g 0 * Znth (n-r) g 0) % 998244353).
  { apply Z.mul_rem_idemp_l. lia. }
  replace ((factorial n % 998244353) * Znth r g 0 * Znth (n-r) g 0)
    with ((factorial n % 998244353) * (Znth r g 0 * Znth (n-r) g 0)) by ring.
  rewrite Z.mul_rem_idemp_l by lia.
  rewrite <- Hexact.
  replace (sale_choose n r * (factorial r * factorial (n-r)) * (Znth r g 0 * Znth (n-r) g 0))
    with (sale_choose n r * ((factorial r * Znth r g 0) * (factorial (n-r) * Znth (n-r) g 0)))
    by ring.
  assert (Hstep1 :
      (sale_choose n r * ((factorial r * Znth r g 0) * (factorial (n-r) * Znth (n-r) g 0))) % 998244353 =
      (sale_choose n r * (((factorial r * Znth r g 0) * (factorial (n-r) * Znth (n-r) g 0)) % 998244353)) % 998244353).
  { rewrite Z.mul_rem_idemp_r by lia; reflexivity. }
  assert (Hstep2 :
      ((factorial r * Znth r g 0) * (factorial (n-r) * Znth (n-r) g 0)) % 998244353 =
      (((factorial r * Znth r g 0) % 998244353) * ((factorial (n-r) * Znth (n-r) g 0) % 998244353)) % 998244353).
  { apply Z.mul_rem. lia. }
  rewrite Hstep1, Hstep2, HBR, HBNR.
  replace ((1 * 1) % 998244353) with 1 by reflexivity.
  rewrite Z.mul_1_r.
  reflexivity.
Qed.

Lemma sale_filter_all_low : forall (l:list Z) (cutoff:Z),
  (forall x:Z, 0 <= x < Zlength l -> Znth x l 0 < cutoff) ->
  Zlength (filter (fun x => x <? cutoff) l) = Zlength l.
Proof.
  induction l as [|x t IH]; intros cutoff Hlow.
  - reflexivity.
  - assert (Hx : Znth 0 (x::t) 0 < cutoff) by (apply Hlow; rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia).
    simpl in Hx.
    assert (Hxb : (x <? cutoff) = true) by (apply Z.ltb_lt; exact Hx).
    assert (Htail : forall y:Z, 0 <= y < Zlength t -> Znth y t 0 < cutoff).
    { intros y Hy.
      assert (Hcyt : 0 <= y+1 < Zlength (x::t)).
      { rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia. }
      pose proof (Hlow (y+1) Hcyt) as Hyv.
      rewrite (Znth_cons 0 (y+1) x t ltac:(lia)) in Hyv.
      replace (y+1-1) with y in Hyv by lia.
      exact Hyv. }
    specialize (IH cutoff Htail).
    simpl.
    rewrite Hxb.
    rewrite !Zlength_cons.
    lia.
Qed.

Lemma sale_filter_count_cut_nat : forall (m:nat) (l:list Z) (cutoff:Z),
  Z.of_nat m <= Zlength l ->
  (forall x:Z, 0 <= x < Z.of_nat m -> cutoff <= Znth x l 0) ->
  (forall x:Z, Z.of_nat m <= x < Zlength l -> Znth x l 0 < cutoff) ->
  Zlength (filter (fun x => x <? cutoff) l) = Zlength l - Z.of_nat m.
Proof.
  induction m as [|m IH]; intros l cutoff Hlen Hpre Hsuf.
  - rewrite sale_filter_all_low; [replace (Z.of_nat 0) with 0 by reflexivity; lia |].
    intros x Hx.
    apply Hsuf.
    replace (Z.of_nat 0) with 0 in Hx by reflexivity.
    lia.
  - destruct l as [|x t].
    + simpl in Hlen.
      assert (Hs := sale_Z_of_nat_succ m).
      rewrite Zlength_nil in Hlen.
      lia.
    + assert (Hs := sale_Z_of_nat_succ m).
      assert (HlenTail : Z.of_nat m <= Zlength t).
      { rewrite Zlength_cons in Hlen. rewrite Hs in Hlen. lia. }
      assert (Hhead : cutoff <= x).
      { assert (Hx := Hpre 0).
        assert (Hbounds : 0 <= 0 < Z.of_nat (S m)).
        { rewrite Hs. pose proof (sale_of_nat_nonneg m); lia. }
        specialize (Hx Hbounds).
        simpl in Hx.
        exact Hx. }
      assert (HpreTail : forall y:Z, 0 <= y < Z.of_nat m -> cutoff <= Znth y t 0).
      { intros y Hy.
        assert (Hbounds : 0 <= y+1 < Z.of_nat (S m)).
        { rewrite Hs; lia. }
        pose proof (Hpre (y+1) Hbounds) as Hyv.
        rewrite (Znth_cons 0 (y+1) x t ltac:(lia)) in Hyv.
        replace (y+1-1) with y in Hyv by lia.
        exact Hyv. }
      assert (HsufTail : forall y:Z, Z.of_nat m <= y < Zlength t -> Znth y t 0 < cutoff).
      { intros y Hy.
        assert (Hbounds : Z.of_nat (S m) <= y+1 < Zlength (x::t)).
        { rewrite Hs. rewrite Zlength_cons. lia. }
        pose proof (Hsuf (y+1) Hbounds) as Hyv.
        rewrite (Znth_cons 0 (y+1) x t ltac:(lia)) in Hyv.
        replace (y+1-1) with y in Hyv by lia.
        exact Hyv. }
      specialize (IH t cutoff HlenTail HpreTail HsufTail).
      assert (Hxb : (x <? cutoff) = false).
      { destruct (x <? cutoff) eqn:Hx.
        - apply Z.ltb_lt in Hx; exfalso; lia.
        - reflexivity. }
      cbn [filter].
      rewrite Hxb.
      rewrite IH.
      rewrite !Zlength_cons.
      rewrite Hs.
      lia.
Qed.

Lemma sale_filter_count_cut : forall (l:list Z) (b cutoff:Z),
  0 <= b -> b <= Zlength l ->
  (forall x:Z, 0 <= x < b -> cutoff <= Znth x l 0) ->
  (forall x:Z, b <= x < Zlength l -> Znth x l 0 < cutoff) ->
  Zlength (filter (fun x => x <? cutoff) l) = Zlength l - b.
Proof.
  intros l b cutoff Hb0 Hblen Hpre Hsuf.
  remember (Z.to_nat b) as m eqn:Hm.
  assert (HbEq : Z.of_nat m = b) by (rewrite Hm; apply Z2Nat.id; lia).
  rewrite <- HbEq in *.
  apply sale_filter_count_cut_nat; assumption.
Qed.

Lemma sale_bad_term_program : forall (f g p a:list Z) (n m i j boundary r:Z),
  Zlength a = n ->
  sale_factorials f (n+1) -> sale_inverse_factorials g 0 (n+1) ->
  sale_powers p (n+1) ->
  0 <= i -> i+1 <= j -> j < n -> r = m-i-2 -> 0 <= r -> r <= j-1 ->
  0 <= boundary -> boundary <= n -> n <= 5000 ->
  Znth j a 0 < Znth i a 0 -> Znth i a 0 < 2 * Znth j a 0 ->
  Zlength (filter (fun x => x <? Znth i a 0 - Znth j a 0) a) = n - boundary ->
  let first := signed_last_nbits ((Znth (j-1) f 0 * Znth r g 0) % 998244353) 32 in
  let ways := signed_last_nbits ((first * Znth (j-1-r) g 0) % 998244353) 32 in
  signed_last_nbits ((ways * Znth (n-boundary) p 0) % 998244353) 32 =
  sale_bad_term a m i j % 998244353.
Proof.
  intros f g p a n m i j boundary r Hlen Hf Hg Hp Hi0 Hij Hjn Hr Hr0 Hrk Hb0 Hbn HnBound
    Hji Hi2j Hfilter.
  assert (Hmod : 0 < 998244353) by reflexivity.
  assert (HfacIndex : 0 <= j-1 < n+1) by lia.
  assert (HinvIndex : 0 <= r < n+1) by lia.
  assert (HinvOtherIndex : 0 <= j-1-r < n+1) by lia.
  assert (HpowIndex : 0 <= n-boundary < n+1) by lia.
  pose proof (sale_factorials_range f (n+1) (j-1) Hf HfacIndex) as [Hfac0 _].
  pose proof (sale_inverse_factorials_range g (n+1) r Hg HinvIndex) as [Hinv0 _].
  pose proof (sale_inverse_factorials_range g (n+1) (j-1-r) Hg HinvOtherIndex)
    as [HinvOther0 _].
  pose proof (sale_powers_range p (n+1) (n-boundary) Hp HpowIndex) as [Hpow0 _].
  cbv zeta.
  rewrite (sale_cast_mul_mod (Znth (j-1) f 0) (Znth r g 0) Hfac0 Hinv0).
  set (first := (Znth (j-1) f 0 * Znth r g 0) % 998244353).
  assert (Hfirst0 : 0 <= first).
  { unfold first. apply sale_rem_bound; [apply Z.mul_nonneg_nonneg |]; assumption. }
  rewrite (sale_cast_mul_mod first (Znth (j-1-r) g 0) Hfirst0 HinvOther0).
  set (ways := (first * Znth (j-1-r) g 0) % 998244353).
  assert (Hways0 : 0 <= ways).
  { unfold ways. apply sale_rem_bound; [apply Z.mul_nonneg_nonneg |]; assumption. }
  rewrite (sale_cast_mul_mod ways (Znth (n-boundary) p 0) Hways0 Hpow0).
  unfold ways, first.
  assert (Hj : j-1 < n+1) by lia.
  assert (HjBound : j-1 <= 5000) by lia.
  rewrite (sale_choose_mod_tables f g (n+1) (j-1) r Hf Hg Hr0 Hrk Hj HjBound).
  rewrite (sale_powers_entry_rem p (n+1) (n-boundary) Hp HpowIndex).
  assert (Hcond1 : (Znth j a 0 <? Znth i a 0) = true) by (apply Z.ltb_lt; exact Hji).
  assert (Hcond2 : (Znth i a 0 <? 2 * Znth j a 0) = true) by (apply Z.ltb_lt; exact Hi2j).
  unfold sale_bad_term.
  rewrite Hcond1, Hcond2.
  rewrite <- Hr, Hfilter.
  rewrite Z.mul_rem_idemp_l by lia.
  rewrite Z.mul_rem_idemp_r by lia.
  reflexivity.
Qed.
