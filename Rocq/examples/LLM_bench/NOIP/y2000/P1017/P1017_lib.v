From Stdlib Require Export ZArith List.
Require Export AUXLib.ListLib.
Require Export SumLib.Sum SumLib.ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(** Positional value, with the least significant numerical digit first. *)
Definition NegBaseValue (base : Z) (digits : list Z) : Z :=
  Sum.sum (fun i : Z => 0 <= i < Zlength digits)
    (fun i => Znth i digits 0 * base ^ i).

(** A canonical numerical representation in the given negative base. *)
Definition NegativeBaseRepresentation (number base : Z) (digits : list Z) : Prop :=
  digits <> [] /\
  Forall (fun d => 0 <= d < -base) digits /\
  NegBaseValue base digits = number /\
  (number = 0 -> digits = [0]) /\
  (number <> 0 -> Znth (Zlength digits - 1) digits 0 <> 0).

(** A nonnegative asymmetric magnitude suited to alternating-sign positional bases. *)
Definition NegBaseMagnitude (number : Z) : Z :=
  if number =? 0 then 0 else
  if 0 <? number then 3 * number - 2 else -3 * number - 1.

From Stdlib Require Import Lia Psatz.
From Stdlib Require Import Lia.
Lemma quotient_machine_bound__initialization_safety n base :
  -37336 <= n <= 37336 -> -20 <= base <= -2 ->
  -37336 <= Z.quot n base <= 37336.
Proof.
  intros Hn Hb.
  pose proof (Z.quot_rem n base ltac:(lia)) as Heq.
  pose proof (Z.rem_bound_abs n base ltac:(lia)) as Hr.
  rewrite (Z.abs_neq base ltac:(lia)) in Hr.
  apply Z.abs_lt in Hr.
  nia.
Qed.
Lemma empty_value__initialization_safety base :
  NegBaseValue base [] = 0.
Proof.
  unfold NegBaseValue. change (Sum.sum (fun i : Z => 0 <= i < 0)
    (fun i => Znth i [] 0 * base ^ i) = 0).
  apply sum_Z_range_empty. lia.
Qed.
Lemma division__digit_transition n b q d :
 -37336 <= n <= 37336 -> -20 <= b <= -2 ->
 n = b*q+d -> 0 <= d < -b ->
 -37336 <= q <= 37336 /\ 2*NegBaseMagnitude q <= NegBaseMagnitude n.
Proof.
 intros Hn Hb He Hd.
 assert (Hq : -37336 <= q <= 37336) by
  (destruct (Z_le_gt_dec 0 q); nia).
 split; [exact Hq|].
 unfold NegBaseMagnitude.
 repeat match goal with |- context [if ?x then _ else _] => destruct x eqn:? end;
 repeat match goal with H : Z.eqb _ _ = _ |- _ => apply Z.eqb_eq in H || apply Z.eqb_neq in H
 | H : Z.ltb _ _ = _ |- _ => apply Z.ltb_lt in H || apply Z.ltb_ge in H end; nia.
Qed.
Lemma prefix__digit_transition (l:list Z) len d :
 Zlength l=32 -> 0<=len<32 ->
 sublist 0 (len+1) (replace_Znth len d l)= sublist 0 len l ++ [d].
Proof.
 intros Hl Hlen. assert (Hu : Zlength (replace_Znth len d l) = 32) by (rewrite Zlength_replace_Znth; exact Hl). apply (proj2 (list_eq_ext _ _ 0)).
 split.
 - rewrite Zlength_app, !Zlength_sublist, Zlength_cons, Zlength_nil by lia. lia.
 - intros i Hi.
   rewrite Zlength_sublist in Hi by lia.
   rewrite Znth_sublist0 by lia.
   destruct (Z_lt_ge_dec i len).
   + rewrite app_Znth1 by (rewrite Zlength_sublist by lia; lia).
     rewrite Znth_sublist0 by lia.
     apply Znth_replace_Znth_Diff; lia.
   + assert(i=len) by lia. subst.
     rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
     rewrite Zlength_sublist by lia. replace (len-(len-0)) with 0 by lia.
     rewrite Znth0_cons.
     apply Znth_replace_Znth_Same; lia.
Qed.
Lemma value_append__digit_transition b (l:list Z) d :
 NegBaseValue b (l++[d]) = NegBaseValue b l + d*b^(Zlength l).
Proof.
 unfold NegBaseValue.
 rewrite Zlength_app, Zlength_cons, Zlength_nil.
 replace (Zlength l+(1+0)) with (Zlength l+1) by lia.
 rewrite sum_Z_range_extend_right by (pose proof (Zlength_nonneg l); lia).
 rewrite app_Znth2 by lia.
 replace (Zlength l-Zlength l) with 0 by lia. rewrite Znth0_cons.
 f_equal.
 apply sum_Z_range_ext. intros i Hi.
 rewrite app_Znth1 by lia. reflexivity.
Qed.
Lemma capacity__digit_transition len n :
 0<=len<32 -> (len=0 \/ n<>0) ->
 2^len * NegBaseMagnitude n <=112008 -> len+1<32.
Proof.
 intros Hl Hg Hm. destruct (Z_lt_ge_dec len 31); [lia|].
 assert (Hn : n<>0) by (destruct Hg; lia).
 assert (HM:1<=NegBaseMagnitude n).
 { unfold NegBaseMagnitude. destruct (n=?0) eqn:E; [apply Z.eqb_eq in E; contradiction|].
   destruct (0<?n) eqn:F; [apply Z.ltb_lt in F|apply Z.ltb_ge in F]; lia. }
 assert (HP:2^31<=2^len) by (apply Z.pow_le_mono_r; lia).
 change (2147483648 <= 2^len) in HP. nia.
Qed.
Lemma step__digit_transition b number n len (l:list Z) q d :
 -20<=b<=-2 -> -37336<=n<=37336 -> 0<=len<32 ->
 Zlength l=32 -> (len=0 \/ n<>0) ->
 n=b*q+d -> 0<=d< -b ->
 2^len*NegBaseMagnitude n<=112008 ->
 NegBaseValue b (sublist 0 len l)+b^len*n=number ->
 Forall (Z.le 0) (sublist 0 len l) ->
 Forall (Z.gt (-b)) (sublist 0 len l) ->
 (number=0 -> n=0 /\ len<=1) ->
 -37336<=q<=37336 /\ 0<=len+1<32 /\
 2^(len+1)*NegBaseMagnitude q<=112008 /\
 NegBaseValue b (sublist 0 (len+1) (replace_Znth len d l))+b^(len+1)*q=number /\
 Forall (Z.le 0) (sublist 0 (len+1) (replace_Znth len d l)) /\
 Forall (Z.gt (-b)) (sublist 0 (len+1) (replace_Znth len d l)) /\
 (number=0 -> q=0 /\ len+1<=1) /\
 (0<len+1 /\ q=0 /\ number<>0 ->
    Znth (len+1-1) (replace_Znth len d l) 0 <> 0).
Proof.
 intros Hb Hn Hl Hlength Hg He Hd Hmetric Hvalue Flo Fhi Hzero.
 pose proof (division__digit_transition n b q d Hn Hb He Hd) as [Hq Hcontract].
 pose proof (capacity__digit_transition len n Hl Hg Hmetric) as Hcap.
 assert (Hpow:0<=2^len) by (apply Z.pow_nonneg; lia).
 assert (Hpowstep : 2^(len+1)=2*2^len) by (replace (len+1) with (Z.succ len) by lia; rewrite Z.pow_succ_r by lia; ring).
 assert (Hbpow : b^(len+1)=b*b^len) by (replace (len+1) with (Z.succ len) by lia; rewrite Z.pow_succ_r by lia; ring).
 rewrite (prefix__digit_transition l len d Hlength Hl).
 split; [exact Hq|].
 split; [lia|].
 split; [rewrite Hpowstep; nia|].
 split.
 - rewrite value_append__digit_transition, Zlength_sublist by lia.
   replace (len-0) with len by lia. rewrite Hbpow. nia.
 - split.
   + apply Forall_app. split; [exact Flo|]. constructor; [lia|constructor].
   + split.
     * apply Forall_app. split; [exact Fhi|]. constructor; [lia|constructor].
     * split.
       -- intros Hnum. specialize (Hzero Hnum). destruct Hzero as [Hnn Hll].
          assert (Hqq:q=0) by (destruct(Z_le_gt_dec 0 q); nia).
          split; [exact Hqq|]. destruct Hg; [lia|contradiction].
       -- intros [Hpos [Hqq Hnumber]]. subst q.
          replace (len+1-1) with len by lia.
          rewrite Znth_replace_Znth_Same by lia.
          intro Hdz. subst d. assert (Hnn:n=0) by nia.
          destruct Hg as [Hlen|Hnonzero]; [|contradiction].
          subst len. change (NegBaseValue b [] + b^0*n=number) in Hvalue.
          unfold NegBaseValue in Hvalue.
          rewrite Zlength_nil, sum_Z_range_empty in Hvalue by lia.
          rewrite Z.pow_0_r in Hvalue. nia.
Qed.
Lemma singleton_value__final_result base d :
  NegBaseValue base [d] = d.
Proof.
  unfold NegBaseValue.
  change (Sum.sum (fun i : Z => 0 <= i < 0 + 1)
    (fun i => Znth i [d] 0 * base ^ i) = d).
  rewrite sum_Z_range_single.
  cbn. ring.
Qed.
Lemma representation_from_exit__final_result number base contents len :
  Zlength contents = 32 ->
  0 < len < 32 ->
  Forall (Z.le 0) (sublist 0 len contents) ->
  Forall (Z.gt (-base)) (sublist 0 len contents) ->
  NegBaseValue base (sublist 0 len contents) = number ->
  (number = 0 -> len <= 1) ->
  (number <> 0 -> Znth (len - 1) contents 0 <> 0) ->
  NegativeBaseRepresentation number base (sublist 0 len contents).
Proof.
  intros Hlength Hlen Hlo Hhi Hvalue Hzero Hlast.
  assert (Hprefix : Zlength (sublist 0 len contents) = len).
  { rewrite Zlength_sublist by lia. lia. }
  unfold NegativeBaseRepresentation.
  split.
  { intro Hnil. rewrite Hnil, Zlength_nil in Hprefix. lia. }
  split.
  { rewrite Forall_forall in Hlo, Hhi |- *.
    intros d Hin. specialize (Hlo d Hin). specialize (Hhi d Hin). split; lia. }
  split; [exact Hvalue |].
  split.
  - intro Hnumber. assert (Hone : len = 1) by (specialize (Hzero Hnumber); lia).
    set (prefix := sublist 0 len contents) in *.
    assert (Hp : Zlength prefix = 1) by lia.
    destruct prefix as [|d tail].
    { rewrite Zlength_nil in Hp. lia. }
    destruct tail as [|e rest].
    + rewrite singleton_value__final_result in Hvalue.
      subst number. assert (d = 0) by lia. subst d. reflexivity.
    + rewrite !Zlength_cons in Hp. pose proof (Zlength_nonneg rest). lia.
  - intro Hnumber.
    rewrite Hprefix.
    rewrite Znth_sublist by lia.
    replace (len - 1 + 0) with (len - 1) by lia.
    apply Hlast. exact Hnumber.
Qed.
