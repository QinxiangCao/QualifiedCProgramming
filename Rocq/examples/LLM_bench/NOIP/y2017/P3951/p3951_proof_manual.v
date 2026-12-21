Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3951 Require Import p3951_goal.

Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2017.P3951.p3951_lib.
Local Open Scope sac.
Require Import Stdlib.ZArith.Znumtheory.


(* Fast path for generated conjunctions. Leaf solver is supplied by the proof.
   No normalization or unbounded search; use ordinary tactics for other shapes. *)
Ltac qcp_fast_parts leaf :=
  lazymatch goal with
  | |- _ |-- ?A && ?B => apply _derivable1_andp_intros; qcp_fast_parts leaf
  | |- _ |-- “ _ ” => apply dump_spatial_left; leaf
  | _ => cancel
  end.

(* Bound exploratory solvers locally; timeout leaves the obligation unproved. *)
Ltac qcp_try_arith := first [assumption | reflexivity | timeout 2 lia | timeout 3 nia].

Lemma validcoins_first_gt_one : forall first second,
  ValidCoins first second -> 1 < first.
Proof.
  intros first second Hvalid.
  unfold ValidCoins in Hvalid.
  destruct Hvalid as [[Hfirst_ge Hfirst_le] [[Hsecond_ge Hsecond_le] [Hgcd Hexists]]].
  destruct Hexists as [price [Hprice_pos Hprice_unpayable]].
  assert (first <> 1) as Hfirst_ne_one.
  { intro Hfirst_eq.
    apply Hprice_unpayable.
    unfold Payable.
    exists price, 0.
    subst first.
    split; [lia|].
    split; [lia|].
    nia. }
  lia.
Qed.

Lemma validcoins_second_gt_one : forall first second,
  ValidCoins first second -> 1 < second.
Proof.
  intros first second Hvalid.
  unfold ValidCoins in Hvalid.
  destruct Hvalid as [[Hfirst_ge Hfirst_le] [[Hsecond_ge Hsecond_le] [Hgcd Hexists]]].
  destruct Hexists as [price [Hprice_pos Hprice_unpayable]].
  assert (second <> 1) as Hsecond_ne_one.
  { intro Hsecond_eq.
    apply Hprice_unpayable.
    unfold Payable.
    exists 0, price.
    subst second.
    split; [lia|].
    split; [lia|].
    nia. }
  lia.
Qed.

Lemma frobenius_positive : forall first second,
  ValidCoins first second -> 0 < first * second - first - second.
Proof.
  intros first second Hvalid.
  assert (1 < first) as Hfirst by exact (validcoins_first_gt_one first second Hvalid).
  assert (1 < second) as Hsecond by exact (validcoins_second_gt_one first second Hvalid).
  assert (Hsecond2 : 2 <= second) by lia.
  pose proof Hvalid as Hvalid_copy.
  unfold ValidCoins in Hvalid_copy.
  destruct Hvalid_copy as [[Hfirst_ge Hfirst_le] [[Hsecond_ge Hsecond_le] [Hgcd _]]].
  destruct (Z.eq_dec first 2) as [Hfirst_eq2 | Hfirst_ne2].
  { subst first.
    destruct (Z.eq_dec second 2) as [Hsecond_eq2 | Hsecond_ne2].
    - subst second.
      vm_compute in Hgcd.
      discriminate.
    - assert (3 <= second) as Hsecond3 by lia.
      nia. }
  { assert (3 <= first) as Hfirst3 by lia.
    assert (0 <= first) as Hfirst_nonneg by lia.
    assert (0 <= second) as Hsecond_nonneg by lia.
    pose proof (Z.mul_le_mono_nonneg_r 2 second first Hfirst_nonneg Hsecond2) as Hp1raw.
    assert (2 * first <= first * second) as Hp1.
    { rewrite (Z.mul_comm first second). exact Hp1raw. }
    pose proof (Z.mul_le_mono_nonneg_r 3 first second Hsecond_nonneg Hfirst3) as Hp2.
    nia. }
Qed.

Lemma frobenius_unpayable : forall first second,
  ValidCoins first second ->
  ~ Payable first second (first * second - first - second).
Proof.
  intros first second Hvalid Hpayable.
  assert (1 < first) as Hfirst_gt_one by exact (validcoins_first_gt_one first second Hvalid).
  assert (1 < second) as Hsecond_gt_one by exact (validcoins_second_gt_one first second Hvalid).
  assert (0 < first) as Hfirst_pos by lia.
  assert (0 < second) as Hsecond_pos by lia.
  unfold ValidCoins in Hvalid.
  destruct Hvalid as [[Hfirst_ge Hfirst_le] [[Hsecond_ge Hsecond_le] [Hgcd _]]].
  unfold Payable in Hpayable.
  destruct Hpayable as [first_count [second_count [Hfirst_nonneg [Hsecond_nonneg Hprice]]]].
  assert (rel_prime first second) as Hrel.
  { apply Zgcd_1_rel_prime. exact Hgcd. }
  assert (first | second * (second_count + 1)) as Hdivprod.
  { exists (second - 1 - first_count).
    nia. }
  pose proof (Gauss first second (second_count + 1) Hdivprod Hrel) as Hdiv.
  destruct Hdiv as [k Hk].
  assert (0 < k) as Hk_pos by nia.
  assert (1 <= k) as Hk_ge_one by lia.
  assert (1 <= first) as Hfirst_ge_one by lia.
  assert (0 <= second) as Hsecond_coin_nonneg by lia.
  assert (second = second * 1) as Hsecond_mul_one by lia.
  pose proof (Z.mul_le_mono_nonneg_l 1 k second Hsecond_coin_nonneg Hk_ge_one) as Hsecond_k_bound.
  assert (0 <= second * k) as Hsecond_k_nonneg by lia.
  pose proof (Z.mul_le_mono_nonneg_r 1 first (second * k) Hsecond_k_nonneg Hfirst_ge_one) as Hfirst_k_bound.
  assert (second_count = first * k - 1) as Hsc_eq by nia.
  subst second_count.
  nia.
Qed.

Lemma frobenius_all_greater_payable : forall first second price,
  ValidCoins first second ->
  first * second - first - second < price ->
  Payable first second price.
Proof.
  intros first second price Hvalid Hprice_gt.
  assert (1 < first) as Hfirst_gt_one by exact (validcoins_first_gt_one first second Hvalid).
  assert (1 < second) as Hsecond_gt_one by exact (validcoins_second_gt_one first second Hvalid).
  assert (0 < first) as Hfirst_pos by lia.
  assert (0 < second) as Hsecond_pos by lia.
  pose proof (Hvalid) as Hvalid_copy.
  unfold ValidCoins in Hvalid_copy.
  destruct Hvalid_copy as [[Hfirst_ge Hfirst_le] [[Hsecond_ge Hsecond_le] [Hgcd _]]].
  pose proof (Zis_gcd_bezout first second (Z.gcd first second) (Zgcd_is_gcd first second)) as Hbezout.
  destruct Hbezout as [u v Huv].
  rewrite Hgcd in Huv.
  set (t := (v * price) / first).
  set (r := (v * price) mod first).
  assert (first <> 0) as Hfirst_ne_zero by lia.
  pose proof (Z.div_mod (v * price) first Hfirst_ne_zero) as Hdivv.
  fold t r in Hdivv.
  set (q := u * price + second * t).
  assert (price = first * (u * price) + second * (v * price)) as Hinitial.
  { transitivity (1 * price); [lia|].
    rewrite <- Huv.
    ring. }
  assert (price = first * q + second * r) as Hrepr.
  { rewrite Hinitial.
    rewrite Hdivv.
    unfold q.
    ring. }
  pose proof (Z.mod_pos_bound (v * price) first Hfirst_pos) as Hrmod.
  fold r in Hrmod.
  destruct Hrmod as [Hr_nonneg Hr_lt].
  assert (r <= first - 1) as Hr_le by lia.
  assert (0 <= q) as Hq_nonneg.
  { destruct (Ztrichotomy q 0) as [Hq_neg | [Hq_zero | Hq_pos]]; [exfalso | lia | lia].
    assert (q <= -1) as Hq_le_neg_one by lia.
    assert (0 <= first) as Hfirst_nonneg by lia.
    assert (0 <= second) as Hsecond_nonneg by lia.
    pose proof (Z.mul_le_mono_nonneg_r q (-1) first Hfirst_nonneg Hq_le_neg_one) as Hqfirst_raw.
    assert (first * q <= -first) as Hqfirst.
    { rewrite (Z.mul_comm q first) in Hqfirst_raw.
      assert ((-1) * first = -first) as Hneg_one by lia.
      rewrite Hneg_one in Hqfirst_raw.
      exact Hqfirst_raw. }
    pose proof (Z.mul_le_mono_nonneg_l r (first - 1) second Hsecond_nonneg Hr_le) as Hsecond_r_raw.
    assert (second * r <= first * second - second) as Hsecond_r.
    { assert (second * (first - 1) = first * second - second) as Hexpand by ring.
      rewrite Hexpand in Hsecond_r_raw.
      exact Hsecond_r_raw. }
    nia. }
  unfold Payable.
  exists q, r.
  split; [exact Hq_nonneg|].
  split; [exact Hr_nonneg|].
  exact Hrepr.
Qed.

Lemma proof_of_largest_unpayable_return_wit_1 : largest_unpayable_return_wit_1.
Proof.
  unfold largest_unpayable_return_wit_1.
  left.
  intros first second PreH1 PreH2 PreH3 PreH4 PreH5.
  assert (LargestUnpayable first second
      (first * second - first - second)) as Hlargest.
  { unfold LargestUnpayable.
    split; [apply frobenius_positive; exact PreH5|].
    split.
    - apply frobenius_unpayable; exact PreH5.
    - intros price Hgt.
      exact (frobenius_all_greater_payable first second price PreH5 Hgt). }
  assert (0 < first * second - first - second) as Hpos.
  { apply frobenius_positive; exact PreH5. }
  assert (0 <= first) as Hfirst_nonneg by lia.
  assert (0 <= second) as Hsecond_nonneg by lia.
  pose proof (Z.mul_le_mono_nonneg first 1000000000 second 1000000000
      Hfirst_nonneg PreH2 Hsecond_nonneg PreH4) as Hproduct_upper.
  assert (first * second - first - second < 1000000000000000000) as Hupper.
  { nia. }
  qcp_fast_parts ltac:(first [exact Hlargest | exact Hpos | exact Hupper | reflexivity | qcp_try_arith]).
  apply derivable1_andp_elim2.
Qed.

Module CheckedAutomaticObligations.

Lemma proof_of_largest_unpayable_safety_wit_1 : largest_unpayable_safety_wit_1.
Proof.
  unfold largest_unpayable_safety_wit_1.
  intros second first PreH1 PreH2 PreH3 PreH4 PreH5.
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_largest_unpayable_safety_wit_2 : largest_unpayable_safety_wit_2.
Proof.
  unfold largest_unpayable_safety_wit_2.
  intros second first PreH1 PreH2 PreH3 PreH4 PreH5.
  qcp_fast_parts qcp_try_arith.
Qed.

Lemma proof_of_largest_unpayable_safety_wit_3 : largest_unpayable_safety_wit_3.
Proof.
  unfold largest_unpayable_safety_wit_3.
  intros second first PreH1 PreH2 PreH3 PreH4 PreH5.
  qcp_fast_parts qcp_try_arith.
Qed.

End CheckedAutomaticObligations.
