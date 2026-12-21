From Stdlib Require Export ZArith List String.
From AUXLib Require Export ListLib.
Require Export SimpleC.EE.LLM_bench.NOIP.y2014.P2312.equation_lib.
Require Export SimpleC.EE.LLM_bench.NOIP.y2012.P1080.kings_game_lib.
From SimpleC.SL Require Import Mem SeparationLogic ArrayLib.
Require Import Logic.LogicGenerator.demo932.Interface.
Import ListNotations.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope string.
Local Open Scope sac.

(** Decode one object's active digits. No other object's storage participates. *)
Definition EquationObjectValue (sign : Z) (active : list Z) : Z :=
  sign * decimal_value active.

(** A signed canonical decimal object. Inactive cells are unrestricted scratch.
    DecimalRep supplies validity and decoding; canonicality is additional. *)
Definition EquationObjectRep (digits : list Z) (len sign value : Z) : Prop :=
  1 <= len <= 10610 /\
  DecimalRep len (sublist 0 len digits) (Z.abs value) /\
  value = EquationObjectValue sign (sublist 0 len digits) /\
  ((sign = 0 /\ len = 1 /\ Znth 0 digits 0 = 0) \/
   ((sign = -1 \/ sign = 1) /\ Znth (len-1) digits 0 <> 0)).

Section WithCEnv.
Context {cenv_inst : CNotation.CEnv}.

(** Every object owns its actual fields and its own embedded buffer. *)
Definition EquationObject (p value : Z) : Assertion :=
  EX sign len : Z, EX digits : list Z,
    “ EquationObjectRep digits len sign value ” &&
    (&(p # struct "EquationBigInt" ->ₛ "sign") # Int |-> sign **
     &(p # struct "EquationBigInt" ->ₛ "length") # Int |-> len **
     IntArray.full (&(p # struct "EquationBigInt" ->ₛ "digits")) 10610 digits).

(** Separate ownership of all coefficient objects in [lo,hi).
    The caller also owns PtrArray.full(table,n+1,addresses). *)
Definition EquationCoefficientObjects (addresses values : list Z) (lo hi : Z) : Assertion :=
  iter_sepcon (map (fun i => EquationObject (Znth i addresses 0) (Znth i values 0))
    (Zrange lo hi)).

From Stdlib Require Import Lia.
From Stdlib Require Import Lia Psatz.
From Stdlib Require Import Psatz.
From Stdlib Require Import micromega.Psatz.
Lemma object_equal_active__comparison_loop : forall aa bb len sa sb av bv,
  EquationObjectRep aa len sa av -> EquationObjectRep bb len sb bv ->
  (forall j, 0 <= j < len -> Znth j aa 0 = Znth j bb 0) ->
  Z.abs av = Z.abs bv.
Proof.
  intros aa bb len sa sb av bv Ha Hb Hnth.
  destruct Ha as [_ [Ha _]]. destruct Hb as [_ [Hb _]].
  unfold DecimalRep in Ha, Hb.
  destruct Ha as [Hal [_ Hav]]. destruct Hb as [Hbl [_ Hbv]].
  assert (Heq : sublist 0 len aa = sublist 0 len bb).
  { apply (proj2 (list_eq_ext _ _ 0)). split.
    - lia.
    - intros j Hj. rewrite Hal in Hj.
      rewrite !Znth_sublist0 by lia. apply Hnth. lia. }
  rewrite Heq in Hav. lia.
Qed.
Lemma object_lex_active__comparison_loop : forall aa bb len sa sb av bv i,
  EquationObjectRep aa len sa av -> EquationObjectRep bb len sb bv ->
  0 <= i < len ->
  (forall j, i < j < len -> Znth j aa 0 = Znth j bb 0) ->
  Znth i aa 0 < Znth i bb 0 -> Z.abs av < Z.abs bv.
Proof.
  intros aa bb len sa sb av bv i Ha Hb Hi Hsuffix Hlt.
  destruct Ha as [_ [Ha _]]. destruct Hb as [_ [Hb _]].
  unfold DecimalRep, BigInteger in Ha, Hb.
  destruct Ha as [Hal [Had Hav]]. destruct Hb as [Hbl [Hbd Hbv]].
  rewrite <- Hav, <- Hbv.
  eapply (decimal_digits_compare__maximum_result
    (sublist 0 len aa) (sublist 0 len bb) i).
  - exact Had.
  - exact Hbd.
  - lia.
  - lia.
  - rewrite Hal.
    apply (proj2 (list_eq_ext _ _ 0)). split.
    + rewrite !Zlength_sublist by lia. reflexivity.
    + intros j Hj. rewrite Zlength_sublist in Hj by lia.
      rewrite !Znth_sublist by lia. apply Hsuffix. lia.
  - rewrite !Znth_sublist0 by lia. exact Hlt.
Qed.
Lemma decimal_prefix_sum__comparison_length : forall ds k,
  0 <= k <= Zlength ds ->
  decimal_value (sublist 0 k ds) = EquationDecimal ds 0 k.
Proof.
  intros ds k Hk.
  assert (Hnat : forall n : nat, Z.of_nat n <= Zlength ds ->
    decimal_value (sublist 0 (Z.of_nat n) ds) =
    EquationDecimal ds 0 (Z.of_nat n)).
  { induction n as [|n IH]; intro Hn.
    - rewrite Zsublist_nil by lia. unfold decimal_value, EquationDecimal.
      rewrite sum_Z_range_empty by lia. reflexivity.
    - rewrite Nat2Z.inj_succ in *.
      replace (Z.succ (Z.of_nat n)) with (Z.of_nat n + 1) in * by lia.
      rewrite prefix_digit__multiply_transition by lia.
      rewrite decimal_prefix_step__capacity_and_positive_addition by lia.
      rewrite IH by lia. f_equal. simpl. ring. }
  rewrite <- (Z2Nat.id k ltac:(lia)). apply Hnat. rewrite Z2Nat.id by lia. lia.
Qed.
Lemma object_facts__comparison_length : forall ds len s v,
  EquationObjectRep ds len s v ->
  EquationMagnitude ds 0 len /\ EquationSignedDigits ds len s /\
  v = s * EquationDecimal ds 0 len /\ (s = 0 <-> v = 0).
Proof.
  intros ds len s v [Hbounds [Hrep [Hv Hcanon]]].
  pose proof Hrep as [Hlength [Hdigits Hdecode]].
  assert (Hlen : len <= Zlength ds).
  { rewrite Zlength_sublist' in Hlength. simpl in Hlength.
    pose proof (Nat.le_min_r (Z.to_nat len) (List.length ds)).
    rewrite Zlength_correct. lia. }
  pose proof (decimal_prefix_sum__comparison_length ds len ltac:(lia)) as Hprefix.
  assert (Hvalue : EquationDecimal ds 0 len = Z.abs v) by lia.
  assert (Hmag : EquationMagnitude ds 0 len).
  { split; [lia|]. split.
    - intros i Hi.
      pose proof (decimal_digit_bounds__decimal_safety len (sublist 0 len ds)
        (Z.abs v) i Hrep Hi) as Hd.
      rewrite Znth_sublist0 in Hd by lia. simpl. exact Hd.
    - destruct Hcanon as [[Hs [Hl Hz]]|[Hs Htop]].
      + left; exact Hl.
      + right. simpl. exact Htop. }
  assert (Hsrange : -1 <= s <= 1).
  { destruct Hcanon as [[Hs _]|[[Hs|Hs] _]]; lia. }
  unfold EquationObjectValue in Hv. rewrite Hprefix in Hv.
  assert (Hsz : s = 0 <-> EquationDecimal ds 0 len = 0).
  { split.
    - intros Hs. rewrite Hs in Hv. assert (v = 0) by lia.
      subst v. simpl in Hvalue. exact Hvalue.
    - intros Hz. destruct Hcanon as [[Hs _]|[Hs Htop]]; [exact Hs|].
      pose proof (decimal_last_lower__capacity_and_positive_addition ds 0 len
        ltac:(lia) (proj1 (proj2 Hmag)) ltac:(simpl; exact Htop)) as Hlower.
      pose proof (Z.pow_pos_nonneg 10 (len-1) ltac:(lia) ltac:(lia)). lia. }
  split; [exact Hmag|]. split.
  - unfold EquationSignedDigits. auto.
  - split; [exact Hv|]. split.
    + intros Hs. rewrite Hs in Hv. lia.
    + intros Hzero. apply Hsz. rewrite Hvalue, Hzero. reflexivity.
Qed.
Lemma object_length_order__comparison_length : forall aa bb la lb sa sb av bv,
  EquationObjectRep aa la sa av -> EquationObjectRep bb lb sb bv ->
  la < lb -> Z.abs av < Z.abs bv.
Proof.
  intros aa bb la lb sa sb av bv Ha Hb Hlt.
  pose proof (object_facts__comparison_length aa la sa av Ha) as [Hma _].
  pose proof (object_facts__comparison_length bb lb sb bv Hb) as [Hmb _].
  pose proof (decimal_length_lt__decimal_comparison aa bb 0 0 la lb Hma Hmb Hlt) as Hdec.
  destruct Ha as [Hab [[Hal [_ Hda]] _]].
  destruct Hb as [Hbb [[Hbl [_ Hdb]] _]].
  assert (Hla : 0 <= la <= Zlength aa).
  { rewrite Zlength_sublist' in Hal. simpl in Hal.
    pose proof (Nat.le_min_r (Z.to_nat la) (List.length aa)).
    rewrite Zlength_correct. lia. }
  assert (Hlb : 0 <= lb <= Zlength bb).
  { rewrite Zlength_sublist' in Hbl. simpl in Hbl.
    pose proof (Nat.le_min_r (Z.to_nat lb) (List.length bb)).
    rewrite Zlength_correct. lia. }
  rewrite decimal_prefix_sum__comparison_length in Hda by exact Hla.
  rewrite decimal_prefix_sum__comparison_length in Hdb by exact Hlb.
  lia.
Qed.
Lemma object_digit_bounds__modular_digit : forall ds len s v j,
 EquationObjectRep ds len s v -> 0<=j<len -> 0<=Znth j ds 0<=9.
Proof.
 intros ds len s v j [_ [Hr _]] Hj.
 pose proof (decimal_digit_bounds__decimal_safety len (sublist 0 len ds) (Z.abs v) j Hr Hj) as H.
 rewrite Znth_sublist in H by lia. rewrite Z.add_0_r in H. exact H.
Qed.
Lemma decimal_suffix_cons__modular_digit : forall ds i len,
 0<=i<len -> len<=Zlength ds ->
 decimal_value(sublist i len ds)=Znth i ds 0+10*decimal_value(sublist (i+1) len ds).
Proof.
 intros ds i len Hi Hl.
 rewrite (sublist_split i len (i+1)) by lia.
 rewrite (sublist_single 0 i ds) by lia. reflexivity.
Qed.
Lemma suffix_nonneg__modular_digit : forall ds len s v i,
 EquationObjectRep ds len s v -> 0<=i<=len -> len<=Zlength ds ->
 0<=decimal_value(sublist i len ds).
Proof.
 intros ds len s v i Hr Hi Hl.
 apply decimal_value_nonnegative__multiply_transition.
 apply Forall_forall. intros d Hin.
 destruct (In_nth (sublist i len ds) d 0 Hin) as [n [Hn Hd]].
 assert (Hnz: 0<=Z.of_nat n<len-i).
 { assert (Hz : Z.of_nat n < Zlength (sublist i len ds)) by (rewrite Zlength_correct; lia). rewrite Zlength_sublist in Hz by lia. lia. }
 assert (He: Znth (Z.of_nat n) (sublist i len ds) 0=d).
 { unfold Znth. rewrite Nat2Z.id. exact Hd. }
 rewrite Znth_sublist in He by lia.
 pose proof (object_digit_bounds__modular_digit ds len s v (Z.of_nat n+i) Hr ltac:(lia)) as Hb.
 rewrite He in Hb. exact Hb.
Qed.
Lemma rem_step__modular_digit : forall ds len s v i p a,
 EquationObjectRep ds len s v -> 0<=i<len -> len<=Zlength ds -> 0<p ->
 a=Z.rem (decimal_value(sublist (i+1) len ds)) p ->
 Z.rem (a*10+Znth i ds 0) p=Z.rem (decimal_value(sublist i len ds)) p.
Proof.
 intros ds len s v i p a Hr Hi Hl Hp Ha.
 rewrite (decimal_suffix_cons__modular_digit ds i len Hi Hl), Ha.
 apply decimal_rem_step__decimal_modular_filter; [exact Hp| |].
 - eapply suffix_nonneg__modular_digit; eauto; lia.
 - pose proof (object_digit_bounds__modular_digit ds len s v i Hr Hi). lia.
Qed.
Lemma decimal_prefix_sum__multiplication_step : forall ds k,
  0 <= k <= Zlength ds ->
  decimal_value (sublist 0 k ds) = EquationDecimal ds 0 k.
Proof.
  intros ds k Hk. remember (Z.to_nat k) as nk eqn:Enk.
  assert (Ek : k = Z.of_nat nk) by lia. subst k.
  revert Hk. induction nk as [|nk IH]; intros Hk.
  - rewrite Zsublist_nil by lia.
    rewrite decimal_zero__decimal_multiplication_step. reflexivity.
  - rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat nk)) with (Z.of_nat nk + 1) in * by lia.
    rewrite prefix_digit__multiply_transition by lia.
    rewrite decimal_prefix_step__decimal_multiplication_step by lia.
    rewrite IH by lia. rewrite Z.add_0_l. ring.
Qed.
Lemma object_length__multiplication_step : forall ds len s v,
  EquationObjectRep ds len s v -> len <= Zlength ds.
Proof.
  intros ds len s v [_ [[HL _] _]].
  rewrite Zlength_sublist' in HL. simpl in HL.
  pose proof (Nat.le_min_r (Z.to_nat len) (List.length ds)).
  rewrite Zlength_correct. lia.
Qed.
Lemma object_facts__multiplication_step : forall ds len s v,
  EquationObjectRep ds len s v ->
  EquationMagnitude ds 0 len /\ EquationSignedDigits ds len s /\
  v = s * EquationDecimal ds 0 len /\ (s = 0 <-> v = 0).
Proof.
  intros ds len s v HR.
  pose proof (object_length__multiplication_step ds len s v HR) as Hlen.
  destruct HR as [HL [[HA [HD HV]] [HE HC]]].
  unfold BigInteger in HD.
  assert (HG : forall j, 0 <= j < len -> 0 <= Znth j ds 0 <= 9).
  { intros j Hj.
    pose proof (proj1 (Forall_Znth (fun d : Z => 0 <= d <= 9) 0
      (sublist 0 len ds)) HD j ltac:(rewrite HA; lia)) as HjD.
    rewrite Znth_sublist in HjD by lia. rewrite Z.add_0_r in HjD.
    exact HjD. }
  assert (HM : EquationMagnitude ds 0 len).
  { unfold EquationMagnitude. split; [lia|]. split.
    - intros j Hj. rewrite Z.add_0_l. apply HG; exact Hj.
    - destruct HC as [[_ [H1 _]]|[_ Htop]]; [left; exact H1|].
      right. replace (0+len-1) with (len-1) by lia. exact Htop. }
  assert (HS : -1 <= s <= 1).
  { destruct HC as [[Hz _]|[[Hz|Hz] _]]; lia. }
  assert (HZ : s = 0 <-> EquationDecimal ds 0 len = 0).
  { split.
    - intro Hz. destruct HC as [[_ [H1 H0]]|[[Hs|Hs] _]]; try lia.
      subst len. rewrite decimal_one__decimal_multiplication_carry. exact H0.
    - intro Hz. destruct HC as [[Hs _]|[Hs Htop]]; [exact Hs|].
      destruct (decimal_canonical_zero__decimal_multiplication_carry ds 0 len HM Hz)
        as [H1 H0]. subst len. cbn in Htop. contradiction. }
  unfold EquationObjectValue in HE.
  rewrite decimal_prefix_sum__multiplication_step in HE by lia.
  split; [exact HM|]. split.
  - unfold EquationSignedDigits. auto.
  - split; [exact HE|]. rewrite HE. split.
    + intros ->. ring.
    + intro Hz. apply Z.mul_eq_0 in Hz. destruct Hz as [Hz|Hz]; [exact Hz|].
      apply (proj2 HZ). exact Hz.
Qed.
Lemma multiplication_prefix_step__multiplication_step : forall a old i len x carry,
  0 <= i < len -> len <= Zlength a -> len <= Zlength old ->
  1 <= x -> 0 <= carry < x ->
  (forall j, 0 <= j < len -> 0 <= Znth j a 0 <= 9) ->
  (forall j, i <= j < len -> Znth j a 0 = Znth j old 0) ->
  decimal_value (sublist 0 i a) + carry * 10^i =
    decimal_value (sublist 0 i old) * x ->
  let t := Znth i a 0 * x + carry in
  0 <= Z.quot t 10 < x /\
  decimal_value (sublist 0 (i+1) (replace_Znth i (Z.rem t 10) a)) +
    Z.quot t 10 * 10^(i+1) = decimal_value (sublist 0 (i+1) old) * x /\
  (forall j, i+1 <= j < len ->
    Znth j (replace_Znth i (Z.rem t 10) a) 0 = Znth j old 0) /\
  (forall j, 0 <= j < len ->
    0 <= Znth j (replace_Znth i (Z.rem t 10) a) 0 <= 9).
Proof.
  intros a old i len x carry HI HA HO HX HC HD HS HE t.
  rewrite !decimal_prefix_sum__multiplication_step in HE by lia.
  pose proof (multiplication_step__decimal_multiplication_step
    a old i len x carry HI HA HX HC HD HS HE) as HH.
  cbn zeta in HH. unfold t.
  rewrite !decimal_prefix_sum__multiplication_step by
    (rewrite ?Zlength_replace_Znth; lia).
  exact HH.
Qed.
Lemma decimal_prefix_sum__multiplication_carry : forall ds k,
  0 <= k <= Zlength ds ->
  decimal_value (sublist 0 k ds) = EquationDecimal ds 0 k.
Proof.
  intros ds k Hk.
  assert (HH : forall t : nat, Z.of_nat t <= Zlength ds ->
    decimal_value (sublist 0 (Z.of_nat t) ds) = EquationDecimal ds 0 (Z.of_nat t)).
  { induction t as [|t IH]; intros Ht.
    - rewrite Zsublist_nil by lia. rewrite decimal_zero__decimal_multiplication_carry. reflexivity.
    - rewrite Nat2Z.inj_succ. change (Z.succ (Z.of_nat t)) with (Z.of_nat t+1).
      rewrite prefix_digit__multiply_transition by lia.
      rewrite decimal_prefix_step__decimal_multiplication_carry by lia.
      rewrite IH by lia. replace (0+Z.of_nat t) with (Z.of_nat t) by lia. ring. }
  rewrite <- (Z2Nat.id k ltac:(lia)). apply HH. rewrite Z2Nat.id by lia. lia.
Qed.
Lemma object_facts__multiplication_carry : forall ds len s v,
  EquationObjectRep ds len s v ->
  EquationMagnitude ds 0 len /\ EquationSignedDigits ds len s /\
  v = s * EquationDecimal ds 0 len /\ (s=0 <-> v=0).
Proof.
  intros ds len s v [Hl [Hr [Hv Hcan]]].
  destruct Hr as [Hlen [Hd Hvalue]].
  assert (Hfit : len <= Zlength ds).
  { rewrite Zlength_sublist' in Hlen. cbn [Z.to_nat] in Hlen.
    pose proof (Nat.le_min_r (Z.to_nat len) (length ds)).
    rewrite Zlength_correct. lia. }
  assert (Hdigits : forall j, 0<=j<len -> 0<=Znth j ds 0<=9).
  { intros j Hj. pose proof (digit_lookup__multiply_transition (sublist 0 len ds) j Hd ltac:(lia)) as H.
    rewrite Znth_sublist in H by lia. replace (j+0) with j in H by lia. exact H. }
  assert (Hmag : EquationMagnitude ds 0 len).
  { unfold EquationMagnitude. split; [lia|]. split.
    - intros j Hj. replace (0+j) with j by lia. apply Hdigits; lia.
    - destruct Hcan as [[Hs [He Hz]]|[Hs Hnz]]; [left; exact He|right].
      replace (0+len-1) with (len-1) by lia. exact Hnz. }
  assert (Hdec : decimal_value (sublist 0 len ds) = EquationDecimal ds 0 len)
    by (apply decimal_prefix_sum__multiplication_carry; lia).
  unfold EquationObjectValue in Hv. rewrite Hdec in Hv.
  assert (Hsign : -1<=s<=1) by (destruct Hcan as [[? _]|[[?|?] _]]; lia).
  assert (Hz : s=0 <-> EquationDecimal ds 0 len=0).
  { split.
    - intros ->. assert (v=0) by nia. subst v. rewrite Hdec in Hvalue. cbn in Hvalue. exact Hvalue.
    - intros Hzero. destruct Hcan as [[Hs _]|[[Hs|Hs] Hnz]]; auto;
        pose proof (decimal_canonical_zero__decimal_multiplication_carry ds 0 len Hmag Hzero) as [He Hd0];
        subst len; cbn in Hnz; contradiction. }
  split; [exact Hmag|]. split.
  - unfold EquationSignedDigits. auto.
  - split; [exact Hv|]. split; [intro; nia|]. intro Hv0.
    destruct (Z.eq_dec s 0); auto. assert (EquationDecimal ds 0 len=0) by nia.
    apply Hz in H. contradiction.
Qed.
Lemma signed_object__multiplication_carry : forall ds len s v,
  Zlength ds = 10610 -> 1<=len<=10610 ->
  EquationSignedDigits ds len s -> v=s*EquationDecimal ds 0 len ->
  EquationObjectRep ds len s v.
Proof.
  intros ds len s v Hlen Hl [Hmag [Hs Hz]] Hv.
  destruct Hmag as [Hpos [Hd Htop]].
  assert (Hdec : decimal_value (sublist 0 len ds)=EquationDecimal ds 0 len)
    by (apply decimal_prefix_sum__multiplication_carry; lia).
  pose proof (decimal_bounds__decimal_multiplication_carry len ds 0 ltac:(lia) Hd) as Hb.
  unfold EquationObjectRep. split; [exact Hl|]. split.
  - unfold DecimalRep. split; [rewrite Zlength_sublist by lia; lia|]. split.
    + unfold BigInteger. apply (proj2 (Forall_Znth _ 0 _)). intros j Hj.
      rewrite Zlength_sublist in Hj by lia. rewrite Znth_sublist by lia.
      replace (j+0) with (0+j) by lia. apply Hd. lia.
    + rewrite Hdec, Hv. destruct (Z.eq_dec s 0) as [->|Hnz].
      * pose proof (proj1 Hz eq_refl) as Hzero. rewrite Hzero. cbn. reflexivity.
      * assert (s = -1 \/ s = 1) by lia. destruct H as [He | He]; subst s; rewrite ?Z.mul_1_l, ?Z.mul_opp_l, ?Z.mul_1_l;
          rewrite ?Z.abs_opp; rewrite Z.abs_eq by lia; reflexivity.
  - split.
    + unfold EquationObjectValue. rewrite Hdec. exact Hv.
    + destruct (Z.eq_dec s 0) as [Hs0|Hnz].
      * left. pose proof (proj1 Hz Hs0) as Hzero.
        pose proof (decimal_canonical_zero__decimal_multiplication_carry ds 0 len
          (conj Hpos (conj Hd Htop)) Hzero) as [He Hd0]. auto.
      * right. split; [lia|]. destruct Htop as [He|Htop].
        -- subst len. rewrite decimal_one__decimal_multiplication_carry in Hz.
           cbn. intro Hzero. apply (proj2 Hz) in Hzero. contradiction.
        -- replace (0+len-1) with (len-1) in Htop by lia. exact Htop.
Qed.
Lemma object_active_ext__coefficient_copy : forall a b len s v,
  Zlength a = 10610 -> EquationObjectRep b len s v ->
  (forall j, 0 <= j < len -> Znth j a 0 = Znth j b 0) ->
  EquationObjectRep a len s v.
Proof.
  intros a b len s v Ha [Hl [HD [HV HC]]] HE.
  assert (HP : sublist 0 len a = sublist 0 len b).
  { apply (proj2 (list_eq_ext _ _ 0)). split.
    - rewrite Zlength_sublist by lia.
      destruct HD as [HD _]. lia.
    - intros j Hj. rewrite Zlength_sublist in Hj by lia.
      rewrite !Znth_sublist by lia.
      replace (j+0) with j by lia. apply HE. lia. }
  unfold EquationObjectRep. split; [exact Hl|].
  split; [rewrite HP; exact HD|].
  split; [rewrite HP; exact HV|].
  destruct HC as [[Hs [Hlen Hz]] | [Hs Htop]].
  - left. repeat split; auto. rewrite HE by lia. exact Hz.
  - right. split; auto. rewrite HE by lia. exact Htop.
Qed.
Lemma range_split__coefficient_copy : forall lo i hi,
  lo <= i < hi ->
  Zrange lo hi = (Zrange lo i ++ [i] ++ Zrange (i+1) hi)%list.
Proof.
  intros lo i hi H. unfold Zrange.
  replace (Z.to_nat (hi-lo)) with
    (Z.to_nat (i-lo) + S (Z.to_nat (hi-i-1)))%nat by lia.
  rewrite Zrange_aux_app.
  rewrite Z2Nat.id by lia.
  replace (lo + (i-lo)) with i by lia.
  simpl Zrange_aux.
  replace (hi-(i+1)) with (hi-i-1) by lia.
  reflexivity.
Qed.
Lemma singleton__coefficient_copy : forall P : Assertion,
  P |-- iter_sepcon [P].
Proof.
  intros P. change (P |-- emp ** P).
  LLM_pre_process ltac:(lia).
Qed.
Lemma coefficient_objects_join__coefficient_copy : forall ps cs lo i hi,
  lo <= i < hi ->
  EquationCoefficientObjects ps cs lo i **
  EquationObject (Znth i ps 0) (Znth i cs 0) **
  EquationCoefficientObjects ps cs (i+1) hi |--
  EquationCoefficientObjects ps cs lo hi.
Proof.
  intros ps cs lo i hi Hrange.
  unfold EquationCoefficientObjects.
  rewrite (range_split__coefficient_copy lo i hi Hrange).
  rewrite !map_app. simpl map.
  sep_apply_r_atomic (derivable1_iter_sepcon_app1
    (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0))
      (Zrange lo i))
    ([EquationObject (Znth i ps 0) (Znth i cs 0)] ++
      map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0))
        (Zrange (i+1) hi))%list).
  sep_apply_r_atomic (derivable1_iter_sepcon_app1
    [EquationObject (Znth i ps 0) (Znth i cs 0)]
    (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0))
      (Zrange (i+1) hi))).
  LLM_pre_process ltac:(lia).
  set (L := iter_sepcon (map
    (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange lo i))).
  set (R := iter_sepcon (map
    (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
  set (P := EquationObject (Znth i ps 0) (Znth i cs 0)).
  change (L ** (P ** R) |-- (emp ** P) ** (R ** L)).
  LLM_pre_process ltac:(lia).
Qed.
Lemma object_fields_fold__coefficient_copy : forall p v ds len s,
  EquationObjectRep ds len s v ->
  (&(p # struct "EquationBigInt" ->ₛ "sign") # Int |-> s **
   &(p # struct "EquationBigInt" ->ₛ "length") # Int |-> len **
   IntArray.full (&(p # struct "EquationBigInt" ->ₛ "digits")) 10610 ds)
  |-- EquationObject p v.
Proof.
  intros p v ds len s HR. unfold EquationObject.
  Exists s len ds. LLM_pre_process ltac:(lia).
Qed.
Lemma object_sign_bound__positive_add_entry : forall ds len s v,
  EquationObjectRep ds len s v -> -1 <= s <= 1.
Proof.
  intros ds len s v [_ [_ [_ [[Hs _] | [[Hs | Hs] _]]]]]; lia.
Qed.
Lemma entry_frame__positive_add_entry :
  forall (P1 P2 P3 P4 P5 P6 P7 P8 P9 P10
          P11 P12 P13 P14 P15 P16 P17 P18 P19 P20 : Assertion),
  (P1 ** (P2 ** (P3 ** (P4 ** (P5 ** (P6 ** (P7 ** (P8 ** (P9 ** (P10 ** (P11 ** (P12 ** (P13 ** (P14 ** (P15 ** (P16 ** (P17 ** (P18 ** (P19 ** P20))))))))))))))))))) |--
  (((((((((((((((((((P7 ** P8) ** P9) ** P10) ** P11) ** P6) ** P4) ** P3) ** P2) ** P13) ** P12) ** P5) ** P14) ** P15) ** P16) ** P17) ** P18) ** P19) ** P20) ** P1).
Proof.
  intros.
  do 20 (try cancel).
  all: LLM_pre_process ltac:(assumption).
Qed.
Lemma decimal_prefix_sum__positive_add_step : forall ds k,
  0 <= k <= Zlength ds ->
  decimal_value (sublist 0 k ds) = EquationDecimal ds 0 k.
Proof.
  intros ds k Hk.
  replace k with (Z.of_nat (Z.to_nat k)) in * by (rewrite Z2Nat.id; lia).
  remember (Z.to_nat k) as q eqn:Hq. clear Hq k.
  induction q as [|q IH].
  - rewrite Zsublist_nil by lia. unfold decimal_value, EquationDecimal.
    cbn [fold_right]. rewrite sum_Z_range_empty by lia. reflexivity.
  - rewrite Nat2Z.inj_succ in *.
    replace (Z.succ (Z.of_nat q)) with (Z.of_nat q+1) in * by lia.
    rewrite prefix_digit__multiply_transition by lia.
    rewrite decimal_prefix_step__decimal_addition_step by lia.
    rewrite IH by lia. rewrite Z.add_0_l. ring.
Qed.
Lemma object_length__positive_add_step : forall ds len s v,
  EquationObjectRep ds len s v -> 1 <= len <= Zlength ds.
Proof.
  intros ds len s v [Hl [[Hlen [_ Hval]] Hrest]].
  unfold sublist in Hlen.
  rewrite Zlength_correct, length_skipn, length_firstn in Hlen.
  cbn in Hlen. rewrite Nat.sub_0_r in Hlen.
  pose proof (Nat.le_min_r (Z.to_nat len) (List.length ds)).
  rewrite Zlength_correct. lia.
Qed.
Lemma object_facts__positive_add_step : forall ds len s v,
  EquationObjectRep ds len s v ->
  EquationMagnitude ds 0 len /\ EquationSignedDigits ds len s /\
  v = s * EquationDecimal ds 0 len /\ (s=0 <-> v=0).
Proof.
  intros ds len s v HR.
  pose proof (object_length__positive_add_step ds len s v HR) as HL.
  destruct HR as [Hlen [Hrep [Hv Hcanon]]].
  assert (Hd : forall j, 0 <= j < len -> 0 <= Znth j ds 0 <= 9).
  { intros j Hj.
    pose proof (decimal_digit_bounds__decimal_safety len (sublist 0 len ds)
      (Z.abs v) j Hrep Hj) as H.
    rewrite Znth_sublist in H by lia. rewrite Z.add_0_r in H. exact H. }
  assert (Hvalue : v = s * EquationDecimal ds 0 len).
  { unfold EquationObjectValue in Hv. rewrite decimal_prefix_sum__positive_add_step in Hv by lia. exact Hv. }
  destruct Hcanon as [[Hs [Hl Hz]]|[Hs Hnz]].
  - subst s len. assert (HD : EquationDecimal ds 0 1 = 0).
    { assert (Hv0 : v = 0) by lia. subst v.
      destruct Hrep as [_ [_ Hdec]].
      rewrite decimal_prefix_sum__positive_add_step in Hdec by lia. exact Hdec. }
    assert (HM : EquationMagnitude ds 0 1).
    { unfold EquationMagnitude. split; [lia|]. split.
      - intros j Hj. rewrite Z.add_0_l. apply Hd; auto.
      - left; reflexivity. }
    split; [exact HM|]. split.
    + unfold EquationSignedDigits. split; [exact HM|]. split; [lia|]. split; auto.
    + split; [exact Hvalue|]. lia.
  - assert (HS : -1 <= s <= 1 /\ s <> 0) by (destruct Hs; lia).
    pose proof (signed_nonzero__capacity_and_positive_addition ds len s
      ltac:(lia) Hd Hnz (proj1 HS) (proj2 HS)) as Hsigned.
    split; [exact (proj1 Hsigned)|]. split; [exact Hsigned|].
    split; [exact Hvalue|].
    pose proof (decimal_last_lower__capacity_and_positive_addition ds 0 len
      ltac:(lia) ltac:(intros; rewrite Z.add_0_l; auto)
      ltac:(replace (0+len-1) with (len-1) by lia; exact Hnz)) as Hp.
    pose proof (Z.pow_pos_nonneg 10 (len-1) ltac:(lia) ltac:(lia)).
    destruct Hs; subst s; lia.
Qed.
Lemma addition_step__positive_add_step : forall a old b al bl i carry da db,
  0 <= i < Zlength a -> 0 <= al <= Zlength old -> al <= Zlength a ->
  0 <= bl <= Zlength b -> 0 <= carry <= 1 ->
  0 <= da <= 9 -> 0 <= db <= 9 ->
  (i < al -> da = Znth i a 0) -> (al <= i -> da = 0) ->
  (i < bl -> db = Znth i b 0) -> (bl <= i -> db = 0) ->
  decimal_value (sublist 0 i a) + carry * 10^i =
    decimal_value (sublist 0 (Z.min i al) old) + decimal_value (sublist 0 (Z.min i bl) b) ->
  (forall j, i <= j < al -> Znth j a 0 = Znth j old 0) ->
  (forall j, 0 <= j < i -> 0 <= Znth j a 0 <= 9) ->
  0 <= Z.quot (da+db+carry) 10 <= 1 /\
  decimal_value (sublist 0 (i+1) (replace_Znth i (Z.rem (da+db+carry) 10) a)) +
    Z.quot (da+db+carry) 10 * 10^(i+1) =
    decimal_value (sublist 0 (Z.min (i+1) al) old) + decimal_value (sublist 0 (Z.min (i+1) bl) b) /\
  (forall j, i+1 <= j < al -> Znth j (replace_Znth i (Z.rem (da+db+carry) 10) a) 0 = Znth j old 0) /\
  (forall j, 0 <= j < i+1 -> 0 <= Znth j (replace_Znth i (Z.rem (da+db+carry) 10) a) 0 <= 9).
Proof.
  intros a old b al bl i carry da db Hi Hal Hala Hbl Hc Hda Hdb Ha Haz Hb Hbz Heq Hs Hd.
  rewrite !decimal_prefix_sum__positive_add_step in Heq by (pose proof (Z.le_min_l i al); pose proof (Z.le_min_r i al); pose proof (Z.le_min_l i bl); pose proof (Z.le_min_r i bl); lia).
  pose proof (decimal_add_step__decimal_addition_step a old b 0 al bl i carry da db
    Hi ltac:(lia) ltac:(lia) Hc Hda Hdb Ha Haz
    ltac:(intros; rewrite Z.add_0_l; apply Hb; auto) Hbz Heq Hs Hd) as H.
  rewrite !decimal_prefix_sum__positive_add_step by
    (rewrite ?Zlength_replace_Znth; pose proof (Z.le_min_l (i+1) al); pose proof (Z.le_min_r (i+1) al); pose proof (Z.le_min_l (i+1) bl); pose proof (Z.le_min_r (i+1) bl); lia).
  exact H.
Qed.
Lemma object_digit__positive_add_step : forall ds len s v j,
  EquationObjectRep ds len s v -> 0 <= j < len ->
  0 <= Znth j ds 0 <= 9.
Proof.
  intros ds len s v j HR Hj.
  destruct (object_facts__positive_add_step ds len s v HR) as [[_ [Hd _]] _].
  specialize (Hd j Hj). rewrite Z.add_0_l in Hd. exact Hd.
Qed.
Lemma decimal_prefix_sum__positive_add_result : forall ds k,
  0 <= k <= Zlength ds ->
  decimal_value (sublist 0 k ds) = EquationDecimal ds 0 k.
Proof.
  intros ds k Hk.
  replace k with (Z.of_nat (Z.to_nat k)) in * by (rewrite Z2Nat.id; lia).
  remember (Z.to_nat k) as t. clear Heqt k.
  induction t as [|t IH].
  - change (0 = EquationDecimal ds 0 0). rewrite decimal_zero__decimal_multiplication_carry. reflexivity.
  - rewrite Nat2Z.inj_succ in *.
    replace (Z.succ (Z.of_nat t)) with (Z.of_nat t+1) in * by lia.
    rewrite prefix_digit__multiply_transition by lia.
    rewrite decimal_prefix_step__capacity_and_positive_addition by lia.
    rewrite IH by lia. replace (0+Z.of_nat t) with (Z.of_nat t) by lia. ring.
Qed.
Lemma object_length__positive_add_result : forall ds len s v,
  EquationObjectRep ds len s v -> 1 <= len <= Zlength ds.
Proof.
  intros ds len s v [Hl [[He _] _]]. split; [lia|].
  rewrite Zlength_sublist' in He. simpl in He.
  pose proof (Nat.le_min_r (Z.to_nat len) (length ds)).
  rewrite Zlength_correct. lia.
Qed.
Lemma object_facts__positive_add_result : forall ds len s v,
  EquationObjectRep ds len s v ->
  EquationMagnitude ds 0 len /\ EquationSignedDigits ds len s /\
  v = s * EquationDecimal ds 0 len /\ (s=0 <-> v=0).
Proof.
  intros ds len s v Ho.
  pose proof (object_length__positive_add_result ds len s v Ho) as Hlen.
  destruct Ho as [Hcap [[Hactive [Hdigits Hdecode]] [Hv Hcanon]]].
  unfold EquationObjectValue in Hv.
  rewrite decimal_prefix_sum__positive_add_result in Hv by lia.
  assert (Hd : forall j, 0<=j<len -> 0<=Znth (0+j) ds 0<=9).
  { intros j Hj. unfold BigInteger in Hdigits.
    pose proof (digit_lookup__multiply_transition (sublist 0 len ds) j Hdigits ltac:(lia)) as HH.
    rewrite Znth_sublist0 in HH by lia. replace (0+j) with j by lia. exact HH. }
  assert (Hmag : EquationMagnitude ds 0 len).
  { unfold EquationMagnitude. split; [lia|]. split; [exact Hd|].
    destruct Hcanon as [[_ [He _]]|[_ Htop]]; [left; exact He|].
    right. replace (0+len-1) with (len-1) by lia. exact Htop. }
  assert (Hs : -1 <= s <= 1) by (destruct Hcanon as [[Hs _]|[[Hs|Hs] _]]; lia).
  assert (Hz : s=0 <-> EquationDecimal ds 0 len=0).
  { destruct Hcanon as [[Hs0 [Hl1 Hd0]]|[[Hs1|Hs1] Hnz]].
    - subst s len. rewrite decimal_one__decimal_multiplication_carry, Hd0. tauto.
    - pose proof (decimal_last_lower__capacity_and_positive_addition ds 0 len ltac:(lia) Hd ltac:(replace (0+len-1) with (len-1) by lia; exact Hnz)).
      pose proof (Z.pow_pos_nonneg 10 (len-1) ltac:(lia) ltac:(lia)). subst s. split; lia.
    - pose proof (decimal_last_lower__capacity_and_positive_addition ds 0 len ltac:(lia) Hd ltac:(replace (0+len-1) with (len-1) by lia; exact Hnz)).
      pose proof (Z.pow_pos_nonneg 10 (len-1) ltac:(lia) ltac:(lia)). subst s. split; lia. }
  split; [exact Hmag|]. split.
  - unfold EquationSignedDigits. auto.
  - split; [exact Hv|]. rewrite Hv. split; intro HH.
    + rewrite HH. ring.
    + apply Z.mul_eq_0 in HH. destruct HH as [HH|HH]; [exact HH|apply Hz; exact HH].
Qed.
Lemma signed_object__positive_add_result : forall ds len s v,
  Zlength ds=10610 -> 1<=len<=10610 ->
  EquationSignedDigits ds len s -> v=s*EquationDecimal ds 0 len ->
  EquationObjectRep ds len s v.
Proof.
  intros ds len s v Hlen Hl Hsigned Hv.
  destruct Hsigned as [Hmag [Hs Hz]].
  destruct Hmag as [Hpos [Hd Htop]].
  pose proof (decimal_magnitude_bounds__capacity_and_positive_addition ds 0 len ltac:(lia) Hd) as Hb.
  assert (Hdigits : BigInteger (sublist 0 len ds)).
  { unfold BigInteger. apply Forall_forall. intros digit Hin.
    apply In_nth with (d:=0) in Hin. destruct Hin as [j [Hj He]].
    assert (Hjz : 0 <= Z.of_nat j < len).
    { rewrite <- (Zlength_sublist0 len ds ltac:(lia)). rewrite Zlength_correct. lia. }
    pose proof (Hd (Z.of_nat j) Hjz) as HH.
    replace (0+Z.of_nat j) with (Z.of_nat j) in HH by lia.
    rewrite <- (Znth_sublist0 0 (Z.of_nat j) len ds) in HH by lia.
    unfold Znth in HH. rewrite Nat2Z.id in HH. rewrite He in HH. exact HH. }
  assert (Habs : decimal_value (sublist 0 len ds) = Z.abs v).
  { rewrite decimal_prefix_sum__positive_add_result by lia. rewrite Hv.
    destruct (Z.eq_dec s 0) as [He|He].
    - subst s. rewrite Z.mul_0_l, Z.abs_0. apply Hz. reflexivity.
    - rewrite Z.abs_mul, (Z.abs_eq (EquationDecimal ds 0 len) ltac:(lia)).
      assert (Hsa : Z.abs s = 1).
      { destruct (Z_le_gt_dec 0 s); [rewrite Z.abs_eq by lia|rewrite Z.abs_neq by lia]; lia. }
      rewrite Hsa. ring. }
  unfold EquationObjectRep. split; [exact Hl|]. split.
  - unfold DecimalRep. split; [apply Zlength_sublist0; lia|]. auto.
  - split.
    + unfold EquationObjectValue. rewrite decimal_prefix_sum__positive_add_result by lia. exact Hv.
    + destruct (Z.eq_dec s 0) as [He|He].
      * left. split; [exact He|]. apply decimal_canonical_zero__decimal_multiplication_carry.
        -- unfold EquationMagnitude; auto.
        -- apply Hz; exact He.
      * right. split; [lia|]. destruct Htop as [Hone|Htop]; [|replace (0+len-1) with (len-1) in Htop by lia; exact Htop].
        subst len. replace (1-1) with 0 by lia. intro HH. apply He. apply Hz.
        rewrite decimal_one__decimal_multiplication_carry, HH. reflexivity.
Qed.
Lemma range_split__positive_add_result : forall lo i hi,
  lo<=i<hi -> Zrange lo hi = (Zrange lo i ++ i :: Zrange (i+1) hi)%list.
Proof.
  intros lo i hi Hr. unfold Zrange.
  replace (Z.to_nat (hi-lo)) with ((Z.to_nat (i-lo) + Z.to_nat (hi-i))%nat) by (rewrite <- Z2Nat.inj_add by lia; f_equal; lia).
  rewrite Zrange_aux_app. rewrite Z2Nat.id by lia.
  replace (lo+(i-lo)) with i by lia.
  replace (Z.to_nat (hi-i)) with (S (Z.to_nat (hi-(i+1)))) by lia.
  reflexivity.
Qed.
Lemma coefficient_objects_join__positive_add_result : forall ps cs lo i hi,
  lo<=i<hi ->
  EquationCoefficientObjects ps cs lo i ** EquationObject (Znth i ps 0) (Znth i cs 0) **
  EquationCoefficientObjects ps cs (i+1) hi |-- EquationCoefficientObjects ps cs lo hi.
Proof.
  intros ps cs lo i hi Hr. unfold EquationCoefficientObjects.
  rewrite (range_split__positive_add_result lo i hi Hr), map_app. simpl map.
  sep_apply_r_atomic (derivable1_iter_sepcon_app1
    (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange lo i))
    (EquationObject (Znth i ps 0) (Znth i cs 0) ::
      map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
  cancel (iter_sepcon (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange lo i))).
  change (EquationObject (Znth i ps 0) (Znth i cs 0) **
    iter_sepcon (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi)) |--
    iter_sepcon ([EquationObject (Znth i ps 0) (Znth i cs 0)] ++
      map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))%list).
  sep_apply_r_atomic (derivable1_iter_sepcon_app1
    [EquationObject (Znth i ps 0) (Znth i cs 0)]
    (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
  cancel (iter_sepcon (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
  unfold iter_sepcon. simpl.
  cancel (EquationObject (Znth i ps 0) (Znth i cs 0)). cancel.
Qed.
Lemma sum_no_carry__positive_add_result : forall a old b la lb lim s va vb,
  Zlength a=10610 -> 1<=la -> 1<=lb -> s<>0 -> lim=Z.max la lb -> lim<=10607 ->
  EquationObjectRep old la s va -> EquationObjectRep b lb s vb ->
  (forall j, 0<=j<lim -> 0<=Znth j a 0<=9) ->
  decimal_value(sublist 0 lim a) = decimal_value(sublist 0 la old)+decimal_value(sublist 0 lb b) ->
  EquationObjectRep a lim s (va+vb).
Proof.
  intros a old b la lb lim s va vb Ha Hla Hlb Hsn Hlim Hbound Ho Hb Hd Heq.
  pose proof (object_length__positive_add_result old la s va Ho) as Hlo.
  pose proof (object_length__positive_add_result b lb s vb Hb) as Hlb0.
  destruct (object_facts__positive_add_result old la s va Ho) as [Hmo [Hso [Hvo Hzo]]].
  destruct (object_facts__positive_add_result b lb s vb Hb) as [Hmb [Hsb [Hvb Hzb]]].
  assert (Hlimpos : 1<=lim) by (rewrite Hlim; apply Z.max_case; lia).
  rewrite !decimal_prefix_sum__positive_add_result in Heq by lia.
  assert (Hbp : 0<EquationDecimal b 0 lb).
  { destruct Hsb as [_ [_ Hz]].
    destruct Hmb as [_ [Hdb _]].
    pose proof (decimal_magnitude_bounds__capacity_and_positive_addition b 0 lb ltac:(lia) Hdb).
    assert (EquationDecimal b 0 lb<>0) by (intro HH; apply Hsn; apply Hz; exact HH). lia. }
  assert (Hs : -1<=s<=1) by (destruct Hso as [_ [HH _]]; exact HH).
  apply signed_object__positive_add_result; [exact Ha|lia| |].
  - eapply positive_addition_normalization__capacity_and_positive_addition with (old:=old) (b:=b) (off:=0) (la:=la) (lb:=lb); eauto.
  - rewrite Hvo,Hvb,Heq. ring.
Qed.
Lemma sum_with_carry__positive_add_result : forall a old b la lb lim s va vb,
  Zlength a=10610 -> 1<=la -> 1<=lb -> s<>0 -> lim=Z.max la lb -> lim<=10607 ->
  EquationObjectRep old la s va -> EquationObjectRep b lb s vb ->
  (forall j, 0<=j<lim -> 0<=Znth j a 0<=9) ->
  decimal_value(sublist 0 lim a)+10^lim = decimal_value(sublist 0 la old)+decimal_value(sublist 0 lb b) ->
  EquationObjectRep (replace_Znth lim 1 a) (lim+1) s (va+vb).
Proof.
  intros a old b la lb lim s va vb Ha Hla Hlb Hsn Hlim Hbound Ho Hb Hd Heq.
  pose proof (object_length__positive_add_result old la s va Ho) as Hlo.
  pose proof (object_length__positive_add_result b lb s vb Hb) as Hlb0.
  destruct (object_facts__positive_add_result old la s va Ho) as [Hmo [Hso [Hvo Hzo]]].
  destruct (object_facts__positive_add_result b lb s vb Hb) as [Hmb [Hsb [Hvb Hzb]]].
  assert (Hlimpos : 1<=lim) by (rewrite Hlim; apply Z.max_case; lia).
  rewrite !decimal_prefix_sum__positive_add_result in Heq by lia.
  assert (Hs : -1<=s<=1) by (destruct Hso as [_ [HH _]]; exact HH).
  apply signed_object__positive_add_result.
  - rewrite Zlength_replace_Znth. exact Ha.
  - lia.
  - apply signed_nonzero__capacity_and_positive_addition; try assumption; try lia.
    + intros j Hj. destruct (Z.eq_dec j lim) as [He|He].
      * subst j. rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hd; lia.
    + replace (lim+1-1) with lim by lia. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite decimal_update_prefix__capacity_and_positive_addition by lia.
    rewrite Hvo,Hvb. nia.
Qed.
Lemma object_capacity__positive_add_result : forall cs n x d a len s,
  EquationPre cs n x -> -1<=d<=n -> 1<=x<1000000 -> s<>0 ->
  EquationObjectRep a len s (EquationSuffix cs d n x) -> len<=10001+6*(n-d).
Proof.
  intros cs n x d a len s Hp Hd Hx Hsn Ho.
  destruct (object_facts__positive_add_result a len s _ Ho) as [Hm [Hs [Hv Hz]]].
  destruct Hs as [_ [Hsign _]].
  eapply suffix_capacity__capacity_and_positive_addition; eauto.
Qed.
Lemma horner_add_no_carry__positive_add_result : forall cs n x d a old b la lb lim s,
  EquationPre cs n x -> 0<=d<=n -> 1<=x<1000000 ->
  Zlength a=10610 -> s<>0 -> lim=Z.max la lb -> lim<=10607 ->
  EquationObjectRep old la s (EquationSuffix cs d n x*x) ->
  EquationObjectRep b lb s (Znth d cs 0) ->
  (forall j, 0<=j<lim -> 0<=Znth j a 0<=9) ->
  decimal_value(sublist 0 lim a) = decimal_value(sublist 0 la old)+decimal_value(sublist 0 lb b) ->
  EquationObjectRep a lim s (EquationSuffix cs (d-1) n x) /\ lim<=10001+6*(n-(d-1)).
Proof.
  intros cs n x d a old b la lb lim s Hp Hd Hx Ha Hsn Hlim Hbound Ho Hb Hdigits Hsum.
  pose proof (object_length__positive_add_result old la s _ Ho) as Hla.
  pose proof (object_length__positive_add_result b lb s _ Hb) as Hlb.
  assert (Hr : EquationObjectRep a lim s (EquationSuffix cs d n x*x+Znth d cs 0)).
  { eapply sum_no_carry__positive_add_result; eauto; lia. }
  replace (EquationSuffix cs d n x*x+Znth d cs 0) with (EquationSuffix cs (d-1) n x) in Hr.
  - split; [exact Hr|]. eapply object_capacity__positive_add_result; eauto; lia.
  - rewrite suffix_step__capacity_and_positive_addition by lia. ring.
Qed.
Lemma horner_add_with_carry__positive_add_result : forall cs n x d a old b la lb lim s,
  EquationPre cs n x -> 0<=d<=n -> 1<=x<1000000 ->
  Zlength a=10610 -> s<>0 -> lim=Z.max la lb -> lim<=10607 ->
  EquationObjectRep old la s (EquationSuffix cs d n x*x) ->
  EquationObjectRep b lb s (Znth d cs 0) ->
  (forall j, 0<=j<lim -> 0<=Znth j a 0<=9) ->
  decimal_value(sublist 0 lim a)+10^lim = decimal_value(sublist 0 la old)+decimal_value(sublist 0 lb b) ->
  EquationObjectRep (replace_Znth lim 1 a) (lim+1) s (EquationSuffix cs (d-1) n x) /\
  lim+1<=10001+6*(n-(d-1)).
Proof.
  intros cs n x d a old b la lb lim s Hp Hd Hx Ha Hsn Hlim Hbound Ho Hb Hdigits Hsum.
  pose proof (object_length__positive_add_result old la s _ Ho) as Hla.
  pose proof (object_length__positive_add_result b lb s _ Hb) as Hlb.
  assert (Hr : EquationObjectRep (replace_Znth lim 1 a) (lim+1) s (EquationSuffix cs d n x*x+Znth d cs 0)).
  { eapply sum_with_carry__positive_add_result; eauto; lia. }
  replace (EquationSuffix cs d n x*x+Znth d cs 0) with (EquationSuffix cs (d-1) n x) in Hr.
  - split; [exact Hr|]. eapply object_capacity__positive_add_result; eauto; lia.
  - rewrite suffix_step__capacity_and_positive_addition by lia. ring.
Qed.
Lemma opposite_object_values__subtraction_entry :
  forall a alen asign av b blen bsign bv,
  EquationObjectRep a alen asign av ->
  EquationObjectRep b blen bsign bv ->
  asign <> 0 -> bsign <> 0 -> asign <> bsign ->
  bsign = -asign /\ -1 <= bsign <= 1 /\
  decimal_value (sublist 0 alen a) = Z.abs av /\
  decimal_value (sublist 0 blen b) = Z.abs bv.
Proof.
  intros a alen asign av b blen bsign bv Ha Hb Hanz Hbnz Hneq.
  destruct Ha as [Halen [Hadec [Hav Hasign]]].
  destruct Hb as [Hblen [Hbdec [Hbv Hbsign]]].
  unfold DecimalRep in Hadec, Hbdec.
  destruct Hadec as [_ [_ Hadec]].
  destruct Hbdec as [_ [_ Hbdec]].
  assert (Has : asign = -1 \/ asign = 1).
  { destruct Hasign as [[Hz _] | [Hs _]]; [contradiction | exact Hs]. }
  assert (Hbs : bsign = -1 \/ bsign = 1).
  { destruct Hbsign as [[Hz _] | [Hs _]]; [contradiction | exact Hs]. }
  split.
  - destruct Has, Hbs; lia.
  - split.
    + destruct Hbs; lia.
    + split; assumption.
Qed.
Lemma decimal_empty__subtraction_entry : forall ds : list Z,
  decimal_value (sublist 0 0 ds) = 0.
Proof.
  intros ds. rewrite Zsublist_nil by lia. reflexivity.
Qed.
Lemma decimal_prefix_sum__subtraction_accumulator : forall ds k,
  0 <= k <= Zlength ds ->
  decimal_value (sublist 0 k ds) = EquationDecimal ds 0 k.
Proof.
  intros ds k Hk.
  assert (Hnat : forall n : nat, Z.of_nat n <= Zlength ds ->
    decimal_value (sublist 0 (Z.of_nat n) ds) = EquationDecimal ds 0 (Z.of_nat n)).
  { induction n as [|n IH]; intro Hn.
    - change (decimal_value (sublist 0 0 ds) = EquationDecimal ds 0 0).
      rewrite Zsublist_nil by lia. cbn [decimal_value].
      symmetry. apply decimal_zero__decimal_subtraction_accumulator.
    - rewrite Nat2Z.inj_succ in *.
      replace (Z.succ (Z.of_nat n)) with (Z.of_nat n+1) in * by lia.
      rewrite prefix_digit__multiply_transition by lia.
      rewrite decimal_prefix_step__decimal_subtraction_accumulator by lia.
      rewrite IH by lia. rewrite Z.add_0_l. ring. }
  replace k with (Z.of_nat (Z.to_nat k)) by (rewrite Z2Nat.id; lia).
  apply Hnat. rewrite Z2Nat.id; lia.
Qed.
Lemma object_length__subtraction_accumulator : forall ds len s v,
  EquationObjectRep ds len s v -> len <= Zlength ds.
Proof.
  intros ds len s v [_ [[Hsz _] _]].
  rewrite Zlength_sublist' in Hsz.
  rewrite Nat.sub_0_r in Hsz.
  rewrite Zlength_correct.
  pose proof (Nat.le_min_r (Z.to_nat len) (length ds)). lia.
Qed.
Lemma object_facts__subtraction_accumulator : forall ds len s v,
  EquationObjectRep ds len s v ->
  EquationMagnitude ds 0 len /\ EquationSignedDigits ds len s /\
  v = s * EquationDecimal ds 0 len /\ (s=0 <-> v=0).
Proof.
  intros ds len s v HR.
  pose proof (object_length__subtraction_accumulator ds len s v HR) as Hlength.
  unfold EquationObjectRep, DecimalRep, BigInteger, EquationObjectValue in HR.
  destruct HR as [HL [[Hsz [HD HA]] [HV HC]]].
  assert (Hd : forall j, 0 <= j < len -> 0 <= Znth j ds 0 <= 9).
  { intros j Hj.
    pose proof ((proj1 (Forall_Znth (fun d : Z => 0<=d<=9) 0 (sublist 0 len ds)))
      HD j ltac:(rewrite Hsz; lia)) as Hj'.
    rewrite Znth_sublist0 in Hj' by lia. exact Hj'. }
  rewrite decimal_prefix_sum__subtraction_accumulator in HV by lia.
  assert (HM : EquationMagnitude ds 0 len).
  { unfold EquationMagnitude. split; [lia|]. split.
    - intros j Hj. rewrite Z.add_0_l. apply Hd; lia.
    - destruct HC as [[_ [-> _]]|[_ Hnz]]; [left; reflexivity|].
      right. replace (0+len-1) with (len-1) by lia. exact Hnz. }
  assert (HS : EquationSignedDigits ds len s).
  { destruct HC as [[-> [-> Hz]]|[Hs Hnz]].
    - unfold EquationSignedDigits. split; [exact HM|]. split; [lia|].
      rewrite decimal_one__decimal_trimming_and_zero, Hz. tauto.
    - apply signed_nonzero__capacity_and_positive_addition; auto; lia. }
  split; [exact HM|]. split; [exact HS|]. split; [exact HV|].
  destruct HS as [_ [_ Hzero]]. split; intro Hz.
  - rewrite Hz in HV. lia.
  - rewrite Hz in HV. symmetry in HV. apply Z.mul_eq_0 in HV.
    destruct HV as [HV|HV]; [exact HV|apply (proj2 Hzero); exact HV].
Qed.
Lemma decoded_sub_step__subtraction_accumulator : forall a old ds al bl i b db v nb,
  0 <= i < al -> al <= Zlength a -> al <= Zlength old ->
  0 <= bl <= Zlength ds ->
  decimal_value (sublist 0 i a) - b*10^i =
    decimal_value (sublist 0 i old) - decimal_value (sublist 0 (Z.min i bl) ds) ->
  (forall j, i<=j<al -> Znth j a 0 = Znth j old 0) ->
  (forall j, 0<=j<i -> 0<=Znth j a 0<=9) ->
  (i<bl /\ db=Znth i ds 0 \/ bl<=i /\ db=0) ->
  0<=v<=9 -> v-nb*10=Znth i a 0-db-b ->
  (decimal_value (sublist 0 (i+1) (replace_Znth i v a)) - nb*10^(i+1) =
    decimal_value (sublist 0 (i+1) old) - decimal_value (sublist 0 (Z.min (i+1) bl) ds)) /\
  (forall j, i+1<=j<al -> Znth j (replace_Znth i v a) 0=Znth j old 0) /\
  (forall j, 0<=j<i+1 -> 0<=Znth j (replace_Znth i v a) 0<=9).
Proof.
  intros a old ds al bl i b db v nb Hi Hal Hold Hbl HE Hsame Hbound Hdb Hv Hstep.
  rewrite !decimal_prefix_sum__subtraction_accumulator in HE by lia.
  pose proof (decimal_sub_step__decimal_subtraction_accumulator
    a old ds 0 al bl i b db v nb Hi Hal ltac:(lia) HE Hsame Hbound
    ltac:(rewrite Z.add_0_l; exact Hdb) Hv Hstep) as [HR [HT HB]].
  split.
  - rewrite !decimal_prefix_sum__subtraction_accumulator by
      (rewrite ?Zlength_replace_Znth; lia).
    exact HR.
  - split; assumption.
Qed.
Lemma decimal_prefix_sum__subtraction_coefficient : forall ds k,
  0 <= k <= Zlength ds ->
  decimal_value (sublist 0 k ds) = EquationDecimal ds 0 k.
Proof.
  assert (H : forall t : nat, forall ds,
    Z.of_nat t <= Zlength ds ->
    decimal_value (sublist 0 (Z.of_nat t) ds) =
      EquationDecimal ds 0 (Z.of_nat t)).
  { induction t as [|t IH]; intros ds Hlen.
    - rewrite Zsublist_nil by lia.
      rewrite decimal_zero__decimal_subtraction_coefficient. reflexivity.
    - rewrite Nat2Z.inj_succ.
      change (decimal_value (sublist 0 (Z.of_nat t+1) ds) =
        EquationDecimal ds 0 (Z.of_nat t+1)).
      rewrite prefix_digit__multiply_transition by lia.
      rewrite decimal_prefix_step__decimal_subtraction_coefficient by lia.
      rewrite IH by lia. replace (0 + Z.of_nat t) with (Z.of_nat t) by lia.
      ring. }
  intros ds k Hk. rewrite <- (Z2Nat.id k ltac:(lia)).
  apply H. rewrite Z2Nat.id by lia. lia.
Qed.
Lemma object_length__subtraction_coefficient : forall ds len s v,
  EquationObjectRep ds len s v -> 1 <= len <= Zlength ds.
Proof.
  intros ds len s v [[Hlo Hhi] [Hrep Hrest]].
  destruct Hrep as [Hlen _].
  rewrite Zlength_sublist' in Hlen. simpl in Hlen.
  pose proof (Nat.le_min_r (Z.to_nat len) (List.length ds)) as Hmin.
  rewrite Zlength_correct. lia.
Qed.
Lemma object_facts__subtraction_coefficient : forall ds len s v,
  EquationObjectRep ds len s v ->
  EquationMagnitude ds 0 len /\ EquationSignedDigits ds len s /\
  v = s * EquationDecimal ds 0 len /\ (s = 0 <-> v = 0).
Proof.
  intros ds len s v Hobj.
  pose proof (object_length__subtraction_coefficient ds len s v Hobj) as Hlen.
  destruct Hobj as [Hb [Hrep [Hv Hcan]]].
  destruct Hrep as [Hactive [Hdigits Habs]].
  unfold BigInteger in Hdigits.
  assert (Hd : forall j, 0 <= j < len -> 0 <= Znth j ds 0 <= 9).
  { intros j Hj.
    pose proof (proj1 (Forall_Znth (fun z : Z => 0 <= z <= 9) 0
      (sublist 0 len ds)) Hdigits j ltac:(lia)) as H.
    rewrite Znth_sublist0 in H by lia. exact H. }
  assert (Hmag : EquationMagnitude ds 0 len).
  { unfold EquationMagnitude. split; [lia|]. split.
    - intros j Hj. replace (0+j) with j by lia. apply Hd; exact Hj.
    - destruct Hcan as [[Hs [Hl Hz]]|[Hs Htop]].
      + left; exact Hl.
      + right. replace (0+len-1) with (len-1) by lia. exact Htop. }
  assert (Hs : -1 <= s <= 1).
  { destruct Hcan as [[H0 _]|[[Hneg|Hpos] _]]; lia. }
  unfold EquationObjectValue in Hv.
  rewrite decimal_prefix_sum__subtraction_coefficient in Hv by lia.
  assert (Hsz : s = 0 <-> EquationDecimal ds 0 len = 0).
  { split.
    - intros H0. destruct Hcan as [[H0' [Hl Hz]]|[[Hn|Hp] Htop]];
        try lia.
      subst len. rewrite decimal_one__decimal_multiplication_carry. exact Hz.
    - intros Hz.
      destruct Hcan as [[H0 _]|[Hsign Htop]]; [exact H0|].
      pose proof (decimal_canonical_zero__decimal_multiplication_carry ds 0 len Hmag Hz)
        as [Hl Hd0]. subst len. simpl in Htop. contradiction. }
  split; [exact Hmag|]. split.
  - unfold EquationSignedDigits. auto.
  - split; [exact Hv|]. split; intros H0.
    + rewrite H0 in Hv. lia.
    + destruct (Z.eq_dec s 0); auto.
      assert (EquationDecimal ds 0 len <> 0) by (intro Hz; apply n; apply Hsz; exact Hz).
      nia.
Qed.
Lemma reverse_sub_step__subtraction_coefficient :
  forall ds a old len i borrow u v next,
  0 <= i < Zlength a -> i < Zlength ds ->
  0 <= len <= Zlength a -> len <= Zlength old ->
  0 <= v <= 9 ->
  (i < len -> u = Znth i a 0) -> (len <= i -> u = 0) ->
  (forall j, i <= j < len -> Znth j a 0 = Znth j old 0) ->
  (forall j, 0 <= j < i -> 0 <= Znth j a 0 <= 9) ->
  decimal_value (sublist 0 i a) - borrow*10^i =
    decimal_value (sublist 0 i ds) - decimal_value (sublist 0 (Z.min i len) old) ->
  v = Znth i ds 0-u-borrow+10*next ->
  (decimal_value (sublist 0 (i+1) (replace_Znth i v a)) - next*10^(i+1) =
    decimal_value (sublist 0 (i+1) ds) -
      decimal_value (sublist 0 (Z.min (i+1) len) old)) /\
  (forall j, i+1 <= j < len -> Znth j (replace_Znth i v a) 0 = Znth j old 0) /\
  (forall j, 0 <= j < i+1 -> 0 <= Znth j (replace_Znth i v a) 0 <= 9).
Proof.
  intros ds a old len i borrow u v next Hi Hds Hl Hold Hv Hu Hz Hsuffix Hd Heq Hupd.
  assert (Hm : 0 <= Z.min i len) by (apply Z.min_glb; lia).
  assert (Hmn : 0 <= Z.min (i+1) len) by (apply Z.min_glb; lia).
  pose proof (Z.le_min_r i len) as Hml.
  pose proof (Z.le_min_r (i+1) len) as Hmnl.
  rewrite !decimal_prefix_sum__subtraction_coefficient in Heq by lia.
  pose proof (decimal_reverse_sub_step__decimal_subtraction_coefficient
    ds a old 0 len i borrow u v next Hi Hl Hv Hu Hz Hsuffix Hd Heq
    ltac:(replace (0+i) with i by lia; exact Hupd)) as Hstep.
  rewrite !decimal_prefix_sum__subtraction_coefficient by
    (rewrite ?Zlength_replace_Znth; lia).
  exact Hstep.
Qed.
Lemma decimal_prefix_sum__subtraction_result : forall ds k,
  0 <= k <= Zlength ds ->
  decimal_value (sublist 0 k ds) = EquationDecimal ds 0 k.
Proof.
  intros ds k Hk.
  remember (Z.to_nat k) as t eqn:Ht.
  assert (Hkt : k = Z.of_nat t) by lia.
  subst k. clear Ht. revert Hk.
  induction t as [|t IH]; intros Hk.
  - rewrite Zsublist_nil by lia.
    change (0 = EquationDecimal ds 0 0).
    unfold EquationDecimal. rewrite sum_Z_range_empty by lia. reflexivity.
  - rewrite Nat2Z.inj_succ in *.
    replace (Z.succ (Z.of_nat t)) with (Z.of_nat t+1) in * by lia.
    rewrite prefix_digit__multiply_transition by lia.
    rewrite IH by lia.
    rewrite decimal_prefix_step__decimal_subtraction_exits by lia.
    replace (0+Z.of_nat t) with (Z.of_nat t) by lia. ring.
Qed.
Lemma object_length__subtraction_result : forall ds len s v,
  EquationObjectRep ds len s v -> len <= Zlength ds.
Proof.
  intros ds len s v [_ [[Hlen _] _]].
  rewrite Zlength_sublist' in Hlen.
  rewrite Nat.sub_0_r in Hlen.
  change (Z.of_nat (Nat.min (Z.to_nat len) (List.length ds)) = len) in Hlen.
  pose proof (Nat.le_min_r (Z.to_nat len) (List.length ds)).
  rewrite Zlength_correct. lia.
Qed.
Lemma object_facts__subtraction_result : forall ds len s v,
  EquationObjectRep ds len s v ->
  EquationMagnitude ds 0 len /\ EquationSignedDigits ds len s /\
  v = s * EquationDecimal ds 0 len /\ (s=0 <-> v=0).
Proof.
  intros ds len s v Hrep.
  pose proof (object_length__subtraction_result ds len s v Hrep) as Hlength.
  destruct Hrep as [Hlen [[Hactive [Hdigits Hdecode]] [Hvalue Hcanonical]]].
  unfold BigInteger in Hdigits.
  unfold EquationObjectValue in Hvalue.
  rewrite decimal_prefix_sum__subtraction_result in Hdecode, Hvalue by lia.
  assert (Hbounds : forall j, 0 <= j < len -> 0 <= Znth j ds 0 <= 9).
  { intros j Hj.
    pose proof ((proj1 (Forall_Znth (fun z:Z => 0<=z<=9) 0
      (sublist 0 len ds))) Hdigits j ltac:(lia)) as Hdigit.
    rewrite Znth_sublist0 in Hdigit by lia. exact Hdigit. }
  assert (Hmag : EquationMagnitude ds 0 len).
  { unfold EquationMagnitude. split; [lia|]. split.
    - intros j Hj. replace (0+j) with j by lia. apply Hbounds; exact Hj.
    - destruct Hcanonical as [[_ [Hl _]]|[_ Htop]].
      + left; exact Hl.
      + right. replace (0+len-1) with (len-1) by lia. exact Htop. }
  assert (Hsign : -1 <= s <= 1).
  { destruct Hcanonical as [[Hs _]|[[Hs|Hs] _]]; lia. }
  assert (Hzero : s=0 <-> EquationDecimal ds 0 len=0).
  { split.
    - intros Hs. rewrite Hs in Hvalue. simpl in Hvalue.
      rewrite Hvalue, Z.abs_0 in Hdecode. lia.
    - intros Hz.
      pose proof (decimal_canonical_zero__decimal_multiplication_carry
        ds 0 len Hmag Hz) as [Hl Hd].
      destruct Hcanonical as [[Hs _]|[_ Htop]]; [exact Hs|].
      subst len. replace (1-1) with 0 in Htop by lia. contradiction. }
  split; [exact Hmag|]. split.
  - unfold EquationSignedDigits. exact (conj Hmag (conj Hsign Hzero)).
  - split; [exact Hvalue|]. split.
    + intros Hs. rewrite Hs in Hvalue. lia.
    + intros Hv. apply Hzero. rewrite Hv, Z.abs_0 in Hdecode. lia.
Qed.
Lemma finish_difference__subtraction_result : forall a big small la lb sa sb u v borrow,
  la <= Zlength a ->
  EquationObjectRep big la sa u -> EquationObjectRep small lb sb v ->
  sa <> 0 -> sb = -sa ->
  decimal_value (sublist 0 lb small) <= decimal_value (sublist 0 la big) ->
  (forall j, 0 <= j < la -> 0 <= Znth j a 0 <= 9) ->
  0 <= borrow <= 1 ->
  decimal_value (sublist 0 la a) - borrow * 10^la =
    decimal_value (sublist 0 la big) - decimal_value (sublist 0 (Z.min la lb) small) ->
  borrow=0 /\ -1<=sa<=1 /\ sb<>0 /\
  sa * decimal_value (sublist 0 la a) = u+v.
Proof.
  intros a big small la lb sa sb u v borrow Ha Hbig Hsmall Hsnz Hopp Hcmp Hd Hb Heq.
  pose proof (object_length__subtraction_result big la sa u Hbig) as Hla.
  pose proof (object_length__subtraction_result small lb sb v Hsmall) as Hlb.
  pose proof (object_facts__subtraction_result big la sa u Hbig)
    as [Hmagbig [Hsignedbig [Hu _]]].
  pose proof (object_facts__subtraction_result small lb sb v Hsmall)
    as [Hmagsmall [_ [Hv _]]].
  pose proof Hmagbig as [Hpos _].
  pose proof Hmagsmall as [Hposb _].
  rewrite !decimal_prefix_sum__subtraction_result in Hcmp by lia.
  assert (Hlength : lb <= la).
  { eapply canonical_length_order__decimal_subtraction_exits; eauto. }
  rewrite Z.min_r in Heq by lia.
  rewrite !decimal_prefix_sum__subtraction_result in Heq by lia.
  assert (Hborrow : borrow=0).
  { eapply (completed_subtraction__decimal_subtraction_exits a la borrow
      (EquationDecimal big 0 la) (EquationDecimal small 0 lb)); eauto; lia. }
  assert (Hs : -1 <= sa <= 1) by (destruct Hsignedbig as [_ [Hs _]]; exact Hs).
  split; [exact Hborrow|]. split; [exact Hs|]. split; [lia|].
  rewrite decimal_prefix_sum__subtraction_result by lia.
  rewrite Hborrow in Heq. simpl in Heq.
  rewrite Z.sub_0_r in Heq.
  rewrite Hu, Hv, Hopp, Heq. ring.
Qed.
Lemma decimal_prefix_sum__trimming_and_zero : forall ds k,
  0 <= k <= Zlength ds ->
  decimal_value (sublist 0 k ds) = EquationDecimal ds 0 k.
Proof.
  intros ds k Hk.
  replace k with (Z.of_nat (Z.to_nat k)) in * by (rewrite Z2Nat.id; lia).
  remember (Z.to_nat k) as t. clear Heqt k.
  induction t as [|t IH].
  - change (decimal_value (sublist 0 0 ds) = EquationDecimal ds 0 0).
    rewrite Zsublist_nil by lia. unfold decimal_value, EquationDecimal.
    rewrite sum_Z_range_empty by lia. reflexivity.
  - rewrite Nat2Z.inj_succ in *.
    replace (Z.succ (Z.of_nat t)) with (Z.of_nat t + 1) in * by lia.
    rewrite prefix_digit__multiply_transition by lia.
    rewrite decimal_prefix_step__capacity_and_positive_addition by lia.
    rewrite IH by lia. replace (0 + Z.of_nat t) with (Z.of_nat t) by lia. ring.
Qed.
Lemma object_length__trimming_and_zero : forall ds len s v,
  EquationObjectRep ds len s v -> len <= Zlength ds.
Proof.
  intros ds len s v [_ [[Hlen _] _]].
  rewrite Zlength_sublist' in Hlen. simpl in Hlen.
  pose proof (Nat.le_min_r (Z.to_nat len) (List.length ds)).
  rewrite Zlength_correct. lia.
Qed.
Lemma object_facts__trimming_and_zero : forall ds len s v,
  EquationObjectRep ds len s v ->
  EquationMagnitude ds 0 len /\ EquationSignedDigits ds len s /\
  v = s * EquationDecimal ds 0 len /\ (s = 0 <-> v = 0).
Proof.
  intros ds len s v Hr.
  pose proof (object_length__trimming_and_zero ds len s v Hr) as Hlen.
  destruct Hr as [Hb [[Hactive [Hd Hv]] [He Hcanon]]].
  unfold BigInteger in Hd. unfold EquationObjectValue in He.
  rewrite decimal_prefix_sum__trimming_and_zero in He by lia.
  assert (Hdigits : forall j, 0 <= j < len -> 0 <= Znth j ds 0 <= 9).
  { intros j Hj.
    pose proof (proj1 (Forall_Znth (fun d : Z => 0 <= d <= 9) 0 (sublist 0 len ds)) Hd j ltac:(lia)) as H.
    rewrite Znth_sublist in H by lia. replace (j+0) with j in H by lia. exact H. }
  assert (Hmag : EquationMagnitude ds 0 len).
  { unfold EquationMagnitude. split; [lia|]. split.
    - intros j Hj. replace (0+j) with j by lia. apply Hdigits; exact Hj.
    - destruct Hcanon as [[_ [Hone _]]|[_ Htop]].
      + left; exact Hone.
      + right. replace (0+len-1) with (len-1) by lia. exact Htop. }
  assert (Hs : -1 <= s <= 1).
  { destruct Hcanon as [[-> _] | [[-> | ->] _]]; lia. }
  assert (Hz : s=0 <-> EquationDecimal ds 0 len=0).
  { destruct Hcanon as [[Hs0 [Hone Hz]]|[Hsn Htop]].
    - subst s len. rewrite decimal_one__decimal_trimming_and_zero, Hz. tauto.
    - assert (Hpos : 0 < EquationDecimal ds 0 len).
      { pose proof (decimal_last_lower__capacity_and_positive_addition ds 0 len ltac:(lia)
          ltac:(intros; replace (0+j) with j by lia; apply Hdigits; assumption)
          ltac:(replace (0+len-1) with (len-1) by lia; exact Htop)).
        pose proof (Z.pow_pos_nonneg 10 (len-1) ltac:(lia) ltac:(lia)). lia. }
      destruct Hsn; lia. }
  split; [exact Hmag|]. split.
  - unfold EquationSignedDigits. tauto.
  - split; [exact He|]. rewrite He. split; intro H.
    + rewrite H; ring.
    + apply Z.mul_eq_0 in H. destruct H; [assumption|apply Hz; assumption].
Qed.
Lemma signed_object__trimming_and_zero : forall ds len s v,
  Zlength ds = 10610 -> 1 <= len <= 10610 ->
  EquationSignedDigits ds len s -> v = s * EquationDecimal ds 0 len ->
  EquationObjectRep ds len s v.
Proof.
  intros ds len s v Hlen Hb [Hmag [Hs Hz]] He.
  destruct Hmag as [Hl [Hd Htop]].
  assert (Hprefix : decimal_value (sublist 0 len ds) = EquationDecimal ds 0 len).
  { apply decimal_prefix_sum__trimming_and_zero; lia. }
  assert (Hdigits : Forall (fun d : Z => 0 <= d <= 9) (sublist 0 len ds)).
  { apply (proj2 (Forall_Znth _ 0 _)). intros j Hj.
    rewrite Zlength_sublist in Hj by lia.
    rewrite Znth_sublist by lia. replace (j+0) with (0+j) by lia. apply Hd; lia. }
  pose proof (decimal_magnitude_bounds__capacity_and_positive_addition ds 0 len ltac:(lia) Hd) as Hbound.
  assert (Hab : Z.abs v = EquationDecimal ds 0 len).
  { destruct (Z.eq_dec s 0) as [->|Hnz].
    - assert (EquationDecimal ds 0 len=0) by (apply Hz; reflexivity).
      rewrite He, H; reflexivity.
    - assert (s=-1 \/ s=1) by lia. destruct H as [-> | ->]; rewrite He.
      + replace (-1 * EquationDecimal ds 0 len) with (- EquationDecimal ds 0 len) by ring.
        rewrite Z.abs_opp, Z.abs_eq by lia. reflexivity.
      + rewrite Z.mul_1_l, Z.abs_eq by lia. reflexivity. }
  unfold EquationObjectRep. split; [exact Hb|]. split.
  - unfold DecimalRep, BigInteger. rewrite Zlength_sublist by lia.
    split; [lia|]. split; [exact Hdigits|]. rewrite Hprefix; symmetry; exact Hab.
  - split.
    + unfold EquationObjectValue. rewrite Hprefix; exact He.
    + destruct (Z.eq_dec s 0) as [Hs0|Hnz].
      * left. split; [exact Hs0|].
        apply (decimal_canonical_zero__decimal_multiplication_carry ds 0 len).
        -- unfold EquationMagnitude; auto.
        -- apply Hz; exact Hs0.
      * right. split; [lia|].
        destruct Htop as [Hone|Htop]; [|replace (0+len-1) with (len-1) in Htop by lia; exact Htop].
        subst len. rewrite decimal_one__decimal_trimming_and_zero in Hz.
        replace (1-1) with 0 by lia. intro Hzero. apply Hnz. apply Hz; exact Hzero.
Qed.
Lemma range_cut__trimming_and_zero : forall lo i hi,
  lo <= i < hi ->
  Zrange lo hi = (Zrange lo i ++ [i] ++ Zrange (i+1) hi)%list.
Proof.
  intros lo i hi H.
  unfold Zrange.
  replace (Z.to_nat (hi-lo)) with ((Z.to_nat (i-lo) + 1) + Z.to_nat (hi-(i+1)))%nat by lia.
  rewrite Zrange_aux_app.
  rewrite Zrange_aux_app.
  rewrite !Z2Nat.id by lia.
  replace (lo+(i-lo)) with i by lia.
  replace (lo+Z.of_nat (Z.to_nat (i-lo)+1)) with (i+1) by lia.
  simpl Zrange_aux. rewrite app_assoc. reflexivity.
Qed.
Lemma trimmed_signed__trimming_and_zero : forall ds len s,
  1 <= len -> (forall j, 0 <= j < len -> 0 <= Znth j ds 0 <= 9) ->
  Znth (len-1) ds 0 <> 0 -> -1 <= s <= 1 -> s <> 0 ->
  EquationSignedDigits ds len s.
Proof.
  intros ds len s Hl Hd Htop Hs Hsn.
  pose proof (decimal_last_lower__capacity_and_positive_addition ds 0 len Hl
    ltac:(intros j Hj; replace (0+j) with j by lia; apply Hd; exact Hj)
    ltac:(replace (0+len-1) with (len-1) by lia; exact Htop)) as Hlower.
  pose proof (Z.pow_pos_nonneg 10 (len-1) ltac:(lia) ltac:(lia)).
  unfold EquationSignedDigits, EquationMagnitude.
  split.
  - split; [exact Hl|]. split.
    + intros j Hj. replace (0+j) with j by lia. apply Hd; exact Hj.
    + right. replace (0+len-1) with (len-1) by lia. exact Htop.
  - split; [exact Hs|]. lia.
Qed.
Lemma coefficient_objects_join__trimming_and_zero : forall ps cs lo i hi,
  lo <= i < hi ->
  EquationCoefficientObjects ps cs lo i ** EquationObject (Znth i ps 0) (Znth i cs 0) **
  EquationCoefficientObjects ps cs (i+1) hi |-- EquationCoefficientObjects ps cs lo hi.
Proof.
  intros ps cs lo i hi H.
  unfold EquationCoefficientObjects.
  rewrite (range_cut__trimming_and_zero lo i hi H), !map_app.
  sep_apply_r_atomic (derivable1_iter_sepcon_app1
    (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange lo i))
    (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) ([i] ++ Zrange (i+1) hi))).
  cancel (iter_sepcon (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange lo i))).
  rewrite map_app.
  sep_apply_r_atomic (derivable1_iter_sepcon_app1
    [EquationObject (Znth i ps 0) (Znth i cs 0)]
    (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
  cancel (iter_sepcon (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
  sep_apply_r_atomic (derivable1_iter_sepcon_r [EquationObject (Znth i ps 0) (Znth i cs 0)]).
  simpl.
  LLM_pre_process ltac:(assumption).
Qed.
Lemma coefficient_fields_join__trimming_and_zero : forall ps cs lo i hi p ds len s,
  lo <= i < hi -> p = Znth i ps 0 -> EquationObjectRep ds len s (Znth i cs 0) ->
  EquationCoefficientObjects ps cs lo i ** EquationCoefficientObjects ps cs (i+1) hi **
  (&(p # struct "EquationBigInt" ->ₛ "sign") # Int |-> s) **
  (&(p # struct "EquationBigInt" ->ₛ "length") # Int |-> len) **
  IntArray.full (&(p # struct "EquationBigInt" ->ₛ "digits")) 10610 ds
  |-- EquationCoefficientObjects ps cs lo hi.
Proof.
  intros ps cs lo i hi p ds len s Hrange Hp Hrep.
  sep_apply_r_atomic (coefficient_objects_join__trimming_and_zero ps cs lo i hi Hrange).
  cancel (EquationCoefficientObjects ps cs lo i).
  cancel (EquationCoefficientObjects ps cs (i+1) hi).
  rewrite <- Hp.
  unfold EquationObject. Exists s len ds.
  LLM_pre_process ltac:(assumption).
Qed.
Lemma trim_value__trimming_and_zero : forall ds len,
  1 < len <= Zlength ds -> Znth (len-1) ds 0 = 0 ->
  decimal_value (sublist 0 (len-1) ds) = decimal_value (sublist 0 len ds).
Proof.
  intros ds len Hb Hz.
  pose proof (prefix_digit__multiply_transition ds (len-1) ltac:(lia)) as H.
  replace (len-1+1) with len in H by lia. rewrite Hz in H. lia.
Qed.
Lemma zero_result__trimming_and_zero : forall ds len s v,
  Zlength ds=10610 -> len=1 -> Znth 0 ds 0=0 ->
  s * decimal_value (sublist 0 len ds) = v ->
  EquationObjectRep ds 1 0 v.
Proof.
  intros ds len s v Hl -> Hz He.
  rewrite decimal_prefix_sum__trimming_and_zero in He by lia.
  rewrite decimal_one__decimal_trimming_and_zero, Hz in He.
  assert (v=0) by lia. subst v.
  apply signed_object__trimming_and_zero; try lia.
  - apply signed_one__decimal_trimming_and_zero; lia.
Qed.
Lemma nonzero_result__trimming_and_zero : forall ds len s v,
  Zlength ds=10610 -> 1<=len<=10610 ->
  (forall j, 0<=j<len -> 0<=Znth j ds 0<=9) ->
  Znth (len-1) ds 0<>0 -> -1<=s<=1 -> s<>0 ->
  s * decimal_value (sublist 0 len ds) = v ->
  EquationObjectRep ds len s v.
Proof.
  intros ds len s v Hl Hb Hd Htop Hs Hnz He.
  apply signed_object__trimming_and_zero; auto.
  - apply trimmed_signed__trimming_and_zero; auto; lia.
  - rewrite decimal_prefix_sum__trimming_and_zero in He by lia. symmetry; exact He.
Qed.
Lemma normalized_capacity__trimming_and_zero : forall cs n x d ds len s,
  EquationPre cs n x -> -1<=d<=n -> 1<=x<1000000 ->
  Zlength ds=10610 -> 1<=len<=10610 ->
  (forall j, 0<=j<len -> 0<=Znth j ds 0<=9) ->
  Znth (len-1) ds 0<>0 -> -1<=s<=1 -> s<>0 ->
  s * decimal_value (sublist 0 len ds) = EquationSuffix cs d n x ->
  len <= 10001+6*(n-d).
Proof.
  intros cs n x d ds len s Hp Hd Hx Hl Hb Hdigits Htop Hs Hnz He.
  pose proof (trimmed_signed__trimming_and_zero ds len s ltac:(lia) Hdigits Htop Hs Hnz) as [Hm _].
  eapply suffix_capacity__capacity_and_positive_addition; eauto.
  rewrite decimal_prefix_sum__trimming_and_zero in He by lia. exact He.
Qed.
Lemma decimal_prefix_sum__exact_control : forall ds k,
  0 <= k <= Zlength ds ->
  decimal_value (sublist 0 k ds) = EquationDecimal ds 0 k.
Proof.
  intros ds k Hk.
  replace k with (Z.of_nat (Z.to_nat k)) in * by (rewrite Z2Nat.id; lia).
  remember (Z.to_nat k) as count eqn:Hcount. clear Hcount k.
  induction count as [|count IH].
  - change (0 = EquationDecimal ds 0 0). unfold EquationDecimal.
    rewrite sum_Z_range_empty by lia. reflexivity.
  - rewrite Nat2Z.inj_succ in *.
    replace (Z.succ (Z.of_nat count)) with (Z.of_nat count+1) in * by lia.
    rewrite prefix_digit__multiply_transition by lia.
    rewrite decimal_prefix_step__capacity_and_positive_addition by lia.
    rewrite IH by lia. replace (0+Z.of_nat count) with (Z.of_nat count) by lia.
    ring.
Qed.
Lemma object_facts__exact_control : forall ds len s v,
  EquationObjectRep ds len s v ->
  EquationMagnitude ds 0 len /\ EquationSignedDigits ds len s /\
  v = s * EquationDecimal ds 0 len /\ (s=0 <-> v=0).
Proof.
  intros ds len s v [Hlen [[Hactive [Hdigits Hdecode]] [Hvalue Hcanon]]].
  assert (Hbound : len <= Zlength ds).
  { unfold sublist in Hactive. simpl in Hactive.
    rewrite Zlength_correct, length_firstn in Hactive.
    pose proof (Nat.le_min_r (Z.to_nat len) (length ds)).
    rewrite Zlength_correct. lia. }
  assert (Hd : forall j, 0 <= j < len -> 0 <= Znth j ds 0 <= 9).
  { intros j Hj.
    pose proof (digit_lookup__multiply_transition (sublist 0 len ds) j Hdigits ltac:(lia)) as H.
    rewrite Znth_sublist in H by lia.
    replace (j+0) with j in H by lia. exact H. }
  assert (Hm : EquationMagnitude ds 0 len).
  { unfold EquationMagnitude. split; [lia|]. split.
    - intros j Hj. replace (0+j) with j by lia. apply Hd; lia.
    - destruct Hcanon as [[Hs [Hl Hz]]|[Hs Htop]].
      + left; exact Hl.
      + right. replace (0+len-1) with (len-1) by lia. exact Htop. }
  assert (Hsum := decimal_prefix_sum__exact_control ds len ltac:(lia)).
  unfold EquationObjectValue in Hvalue. rewrite Hsum in Hdecode, Hvalue.
  assert (Hs : -1 <= s <= 1).
  { destruct Hcanon as [[? [? ?]]|[[?|?] ?]]; lia. }
  assert (Hz : s=0 <-> v=0).
  { split.
    - intro H; rewrite H in Hvalue; lia.
    - intro H; rewrite H, Z.abs_0 in Hdecode.
      pose proof (decimal_canonical_zero__decimal_multiplication_carry ds 0 len Hm Hdecode) as [Hl Hd0].
      destruct Hcanon as [[Hs0 _]|[Hsn Htop]]; [exact Hs0|].
      rewrite Hl in Htop. simpl in Htop. contradiction. }
  split; [exact Hm|]. split.
  - unfold EquationSignedDigits. split; [exact Hm|]. split; [exact Hs|].
    split.
    + intro H. apply Hz in H. rewrite H, Z.abs_0 in Hdecode. exact Hdecode.
    + intro H. apply Hz. rewrite H in Hvalue. lia.
  - split; assumption.
Qed.
Lemma signed_object__exact_control : forall ds len s v,
  Zlength ds = 10610 -> 1 <= len <= 10610 ->
  EquationSignedDigits ds len s ->
  v = s * EquationDecimal ds 0 len ->
  EquationObjectRep ds len s v.
Proof.
  intros ds len s v Hds Hlen Hsigned Hvalue.
  destruct Hsigned as [Hm [Hs Hz]].
  destruct Hm as [Hpositive [Hdigits Htop]].
  assert (Hsum := decimal_prefix_sum__exact_control ds len ltac:(lia)).
  assert (Hdec : 0 <= EquationDecimal ds 0 len).
  { pose proof (decimal_magnitude_bounds__capacity_and_positive_addition ds 0 len ltac:(lia) Hdigits). lia. }
  assert (Habs : Z.abs v = EquationDecimal ds 0 len).
  { destruct (Z.eq_dec s 0) as [He|He].
    - apply Hz in He. rewrite He in Hvalue. replace v with 0 by nia.
      rewrite Z.abs_0. lia.
    - assert (s = -1 \/ s=1) by lia. destruct H as [H|H];
        rewrite H in Hvalue; rewrite Hvalue, Z.abs_mul;
        rewrite (Z.abs_eq (EquationDecimal ds 0 len)) by lia;
        cbn [Z.abs]; ring. }
  unfold EquationObjectRep. split; [exact Hlen|]. split.
  - unfold DecimalRep. split.
    + rewrite Zlength_sublist by lia. lia.
    + split.
      * unfold BigInteger. apply (proj2 (Forall_Znth _ 0 _)).
        intros j Hj. rewrite Zlength_sublist in Hj by lia.
        rewrite Znth_sublist by lia. replace (j+0) with j by lia.
        specialize (Hdigits j ltac:(lia)). simpl in Hdigits. exact Hdigits.
      * rewrite Hsum, Habs. reflexivity.
  - split.
    + unfold EquationObjectValue. rewrite Hsum. exact Hvalue.
    + destruct (Z.eq_dec s 0) as [He|He].
      * left. split; [exact He|].
        apply (decimal_canonical_zero__decimal_multiplication_carry ds 0 len).
        -- unfold EquationMagnitude. split; [exact Hpositive|].
           split; [exact Hdigits|exact Htop].
        -- apply Hz; exact He.
      * right. split; [lia|].
        destruct Htop as [Hl|Ht].
        -- subst len. rewrite decimal_one__decimal_multiplication_carry in Hz.
           simpl. intro Hzero. apply He. apply Hz; exact Hzero.
        -- simpl in Ht. exact Ht.
Qed.
Lemma coefficient_objects_join__exact_control : forall ps cs lo i hi,
  lo <= i < hi ->
  EquationCoefficientObjects ps cs lo i **
  EquationObject (Znth i ps 0) (Znth i cs 0) **
  EquationCoefficientObjects ps cs (i+1) hi |--
  EquationCoefficientObjects ps cs lo hi.
Proof.
  intros ps cs lo i hi Hrange.
  assert (Hr : Zrange lo hi = (Zrange lo i ++ i :: Zrange (i+1) hi)%list).
  { unfold Zrange.
    replace (Z.to_nat (hi-lo)) with
      (Z.to_nat (i-lo) + S (Z.to_nat (hi-(i+1))))%nat by lia.
    rewrite Zrange_aux_app. rewrite Z2Nat.id by lia.
    replace (lo+(i-lo)) with i by lia. reflexivity. }
  unfold EquationCoefficientObjects. rewrite Hr, map_app. simpl map.
  sep_apply_r_atomic (derivable1_iter_sepcon_app1
    (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange lo i))
    (EquationObject (Znth i ps 0) (Znth i cs 0) ::
      map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
  cancel (iter_sepcon (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange lo i))).
  sep_apply_r_atomic (derivable1_iter_sepcon_app1
    [EquationObject (Znth i ps 0) (Znth i cs 0)]
    (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
  cancel (iter_sepcon (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
  unfold iter_sepcon. simpl.
  cancel (EquationObject (Znth i ps 0) (Znth i cs 0)).
  LLM_pre_process ltac:(lia).
Qed.
Lemma object_digit_bounds__addition_safety : forall ds len s v j,
  EquationObjectRep ds len s v ->
  0 <= j < len -> 0 <= Znth j ds 0 <= 9.
Proof.
  intros ds len s v j Hrep Hj.
  destruct Hrep as [Hlen [Hdec Hrest]].
  unfold DecimalRep in Hdec.
  destruct Hdec as [Hlength [Hdigits Hvalue]].
  unfold BigInteger in Hdigits.
  assert (Hin : In (Znth j (sublist 0 len ds) 0) (sublist 0 len ds)).
  { unfold Znth.
    apply nth_In.
    apply (proj2 (Nat2Z.inj_lt _ _)).
    rewrite Z2Nat.id by lia.
    rewrite Zlength_correct in Hlength.
    lia. }
  rewrite Forall_forall in Hdigits.
  specialize (Hdigits _ Hin).
  rewrite Znth_sublist0 in Hdigits by lia.
  exact Hdigits.
Qed.
Lemma object_digit_bounds__subtraction_acc_safety :
  forall (ds : list Z) (len s v j : Z),
    EquationObjectRep ds len s v ->
    0 <= j < len -> 0 <= Znth j ds 0 <= 9.
Proof.
  intros ds len s v j Hobj Hj.
  unfold EquationObjectRep in Hobj.
  destruct Hobj as [Hlen [Hdec [Hvalue Hcanonical]]].
  unfold DecimalRep in Hdec.
  destruct Hdec as [Hwidth [Hdigits Hdecoded]].
  unfold BigInteger in Hdigits.
  rewrite Forall_forall in Hdigits.
  assert (Hdigit :
    0 <= nth (Z.to_nat j) (sublist 0 len ds) 0 <= 9).
  { apply Hdigits. apply nth_In.
    rewrite Zlength_correct in Hwidth. lia. }
  change (0 <= Znth j (sublist 0 len ds) 0 <= 9) in Hdigit.
  rewrite Znth_sublist0 in Hdigit by lia.
  exact Hdigit.
Qed.
Lemma object_digit_bounds__subtraction_coeff_safety : forall ds len s v j,
  EquationObjectRep ds len s v -> 0 <= j < len ->
  0 <= Znth j ds 0 <= 9.
Proof.
  intros ds len s v j HR Hj.
  destruct HR as [Hlen [[Hsize [Hdigits Hvalue]] Hrest]].
  unfold BigInteger in Hdigits.
  rewrite Forall_forall in Hdigits.
  assert (Hin : In (Znth j (sublist 0 len ds) 0) (sublist 0 len ds)).
  { unfold Znth. apply nth_In. rewrite Zlength_correct in Hsize. lia. }
  specialize (Hdigits _ Hin).
  rewrite Znth_sublist0 in Hdigits by lia.
  exact Hdigits.
Qed.
Lemma decimal_prefix_sum__coefficient_objects : forall ds k,
  0 <= k <= Zlength ds ->
  decimal_value (sublist 0 k ds) = EquationDecimal ds 0 k.
Proof.
  intros ds k Hk.
  replace k with (Z.of_nat (Z.to_nat k)) in * by (rewrite Z2Nat.id; lia).
  remember (Z.to_nat k) as t. clear Heqt k.
  induction t as [|t IH].
  - rewrite Zsublist_nil by lia. unfold decimal_value, EquationDecimal.
    cbn [fold_right]. rewrite sum_Z_range_empty by lia. reflexivity.
  - rewrite Nat2Z.inj_succ in *.
    replace (Z.succ (Z.of_nat t)) with (Z.of_nat t + 1) in * by lia.
    rewrite prefix_digit__multiply_transition by lia.
    rewrite decimal_prefix_step__capacity_and_positive_addition by lia.
    rewrite IH by lia. replace (0 + Z.of_nat t) with (Z.of_nat t) by lia.
    ring.
Qed.
Lemma object_length__coefficient_objects : forall ds len s v,
  EquationObjectRep ds len s v -> len <= Zlength ds.
Proof.
  intros ds len s v [[Hl Hcap] [[Hlength _] _]].
  unfold sublist in Hlength.
  rewrite Zlength_correct, length_skipn, length_firstn in Hlength.
  cbn in Hlength.
  pose proof (Nat.le_min_r (Z.to_nat len) (List.length ds)).
  rewrite Zlength_correct. lia.
Qed.
Lemma object_facts__coefficient_objects : forall ds len s v,
  EquationObjectRep ds len s v ->
  EquationMagnitude ds 0 len /\ EquationSignedDigits ds len s /\
  v = s * EquationDecimal ds 0 len /\ (s = 0 <-> v = 0).
Proof.
  intros ds len s v Hrep.
  pose proof (object_length__coefficient_objects ds len s v Hrep) as Hlen.
  destruct Hrep as [[Hl Hcap] [[Hlength [Hdigits Hdecode]] [Hvalue Hcanon]]].
  unfold BigInteger in Hdigits.
  assert (Hd : forall j, 0 <= j < len -> 0 <= Znth j ds 0 <= 9).
  { intros j Hj.
    pose proof ((proj1 (Forall_Znth (fun d : Z => 0 <= d <= 9) 0
      (sublist 0 len ds))) Hdigits j ltac:(lia)) as H.
    rewrite Znth_sublist0 in H by lia. exact H. }
  assert (Hsum : decimal_value (sublist 0 len ds) = EquationDecimal ds 0 len)
    by (apply decimal_prefix_sum__coefficient_objects; lia).
  unfold EquationObjectValue in Hvalue. rewrite Hsum in Hvalue, Hdecode.
  assert (Hmag : EquationMagnitude ds 0 len).
  { unfold EquationMagnitude. split; [lia|]. split.
    - intros j Hj. replace (0+j) with j by lia. apply Hd; exact Hj.
    - destruct Hcanon as [[Hs [Hone Hz]] | [Hs Hnz]].
      + left; exact Hone.
      + right. replace (0+len-1) with (len-1) by lia. exact Hnz. }
  assert (Hs : -1 <= s <= 1).
  { destruct Hcanon as [[-> _] | [[-> | ->] _]]; lia. }
  assert (Hz : s = 0 <-> EquationDecimal ds 0 len = 0).
  { split.
    - intros Hzero. rewrite Hzero in Hvalue. assert (Hv0 : v=0) by nia.
      rewrite Hv0, Z.abs_0 in Hdecode. exact Hdecode.
    - intros Hzero. destruct Hcanon as [[Hz _] | [Hsgn Hnz]]; [exact Hz|].
      pose proof (decimal_last_lower__capacity_and_positive_addition ds 0 len
        Hl ltac:(intros; replace (0+j) with j by lia; apply Hd; assumption)
        ltac:(replace (0+len-1) with (len-1) by lia; exact Hnz)) as Hlower.
      pose proof (Z.pow_pos_nonneg 10 (len-1) ltac:(lia) ltac:(lia)). lia. }
  split; [exact Hmag|]. split.
  - unfold EquationSignedDigits. tauto.
  - split; [exact Hvalue|]. split.
    + intros ->; nia.
    + intros Hv. apply Hz. rewrite Hv, Z.abs_0 in Hdecode. exact Hdecode.
Qed.
Lemma object_exponent_length__coefficient_objects : forall ds len s v exponent,
  EquationObjectRep ds len s v -> Z.abs v <= 10^exponent ->
  0 <= exponent -> len <= exponent+1.
Proof.
  intros ds len s v exponent Hrep Hb He.
  pose proof (object_facts__coefficient_objects ds len s v Hrep)
    as [Hmag [Hsigned [Hvalue Hz]]].
  pose proof (object_length__coefficient_objects ds len s v Hrep) as Hlen.
  destruct Hrep as [[Hl Hcap] [[Hwidth [Hdigits Hdecode]] [Hv Hcanon]]].
  rewrite (decimal_prefix_sum__coefficient_objects ds len ltac:(lia)) in Hdecode.
  destruct Hcanon as [[Hs [Hone Hzero]] | [Hs Hnz]]; [lia|].
  destruct Hmag as [Hm [Hd Htop]].
  pose proof (decimal_last_lower__capacity_and_positive_addition ds 0 len Hl Hd
    ltac:(replace (0+len-1) with (len-1) by lia; exact Hnz)) as Hlower.
  destruct (Z_le_gt_dec len (exponent+1)); [assumption|].
  pose proof (Z.pow_lt_mono_r 10 exponent (len-1) ltac:(lia) ltac:(lia) ltac:(lia)).
  lia.
Qed.
Lemma object_coefficient_length__coefficient_objects : forall ds len s v,
  EquationObjectRep ds len s v -> Z.abs v <= 10^10000 -> len <= 10001.
Proof.
  intros ds len s v Hrep Hb.
  apply (object_exponent_length__coefficient_objects ds len s v 10000 Hrep Hb).
  vm_compute. congruence.
Qed.
Lemma range_split__coefficient_objects : forall lo mid hi,
  lo <= mid <= hi -> Zrange lo hi = (Zrange lo mid ++ Zrange mid hi)%list.
Proof.
  intros lo mid hi Hmid. unfold Zrange.
  replace (Z.to_nat (hi-lo)) with
    (Z.to_nat (mid-lo)+Z.to_nat (hi-mid))%nat by lia.
  rewrite Zrange_aux_app.
  replace (lo+Z.of_nat (Z.to_nat (mid-lo))) with mid by lia.
  reflexivity.
Qed.
Lemma range_single__coefficient_objects : forall i, Zrange i (i+1) = [i].
Proof.
  intros i. unfold Zrange. replace (i+1-i) with 1 by lia. reflexivity.
Qed.
Lemma coefficient_objects_extract__coefficient_objects : forall ps cs lo i hi,
  lo <= i < hi ->
  EquationCoefficientObjects ps cs lo hi |--
    EquationCoefficientObjects ps cs lo i **
    EquationObject (Znth i ps 0) (Znth i cs 0) **
    EquationCoefficientObjects ps cs (i+1) hi.
Proof.
  intros ps cs lo i hi Hrange. unfold EquationCoefficientObjects.
  rewrite (range_split__coefficient_objects lo i hi) by lia.
  rewrite map_app. rewrite derivable1_iter_sepcon_app2.
  rewrite (range_split__coefficient_objects i (i+1) hi) by lia.
  rewrite map_app, range_single__coefficient_objects.
  cbn [map].
  sep_apply (derivable1_iter_sepcon_app2
    [EquationObject (Znth i ps 0) (Znth i cs 0)]
    (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
  sep_apply (derivable1_iter_sepcon_l [EquationObject (Znth i ps 0) (Znth i cs 0)]).
  cbn [fold_left]. LLM_pre_process ltac:(assumption).
Qed.
Lemma pre_bound__coefficient_objects : forall cs n m i,
  EquationPre cs n m -> 0 <= i <= n -> Z.abs (Znth i cs 0) <= 10^10000.
Proof.
  intros cs n m i [_ [_ [Hlength [Hbounds Hnz]]]] Hi.
  apply (proj1 (Forall_Znth (fun a => Z.abs a <= 10^10000) 0 cs) Hbounds).
  lia.
Qed.
Lemma range_split_at__coefficient_residues : forall lo i hi,
 lo <= i < hi ->
 Zrange lo hi = (Zrange lo i ++ i :: Zrange (i+1) hi)%list.
Proof.
 intros lo i hi H. unfold Zrange.
 replace (Z.to_nat (hi-lo)) with
   (Z.to_nat (i-lo) + S (Z.to_nat (hi-(i+1))))%nat by lia.
 rewrite Zrange_aux_app.
 replace (lo + Z.of_nat (Z.to_nat (i-lo))) with i by lia.
 reflexivity.
Qed.
Lemma singleton_iter__coefficient_residues : forall P : Assertion,
 P |-- iter_sepcon [P].
Proof.
 intros P. unfold iter_sepcon. simpl.
 LLM_pre_process ltac:(assumption).
Qed.
Lemma coefficient_objects_join__coefficient_residues : forall ps cs lo i hi,
 lo <= i < hi ->
 EquationCoefficientObjects ps cs lo i **
 EquationObject (Znth i ps 0) (Znth i cs 0) **
 EquationCoefficientObjects ps cs (i+1) hi |--
 EquationCoefficientObjects ps cs lo hi.
Proof.
 intros ps cs lo i hi Hrange. unfold EquationCoefficientObjects.
 rewrite (range_split_at__coefficient_residues lo i hi Hrange), map_app.
 cbn [map].
 sep_apply_r_atomic (derivable1_iter_sepcon_app1
   (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange lo i))
   (EquationObject (Znth i ps 0) (Znth i cs 0) ::
    map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
 change (EquationObject (Znth i ps 0) (Znth i cs 0) ::
   map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))
   with ([EquationObject (Znth i ps 0) (Znth i cs 0)] ++
   map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))%list.
 sep_apply_r_atomic (derivable1_iter_sepcon_app1
   [EquationObject (Znth i ps 0) (Znth i cs 0)]
   (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
 cancel (iter_sepcon (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange lo i))).
 cancel (iter_sepcon (map (fun j => EquationObject (Znth j ps 0) (Znth j cs 0)) (Zrange (i+1) hi))).
 apply singleton_iter__coefficient_residues.
Qed.
Lemma coefficient_fields_join__coefficient_residues :
 forall ps cs lo i hi ds len sign,
 lo <= i < hi -> EquationObjectRep ds len sign (Znth i cs 0) ->
 (&(((Znth i ps 0)) # struct "EquationBigInt" ->ₛ "sign") # Int |-> sign) **
 (&(((Znth i ps 0)) # struct "EquationBigInt" ->ₛ "length") # Int |-> len) **
 IntArray.full (&(((Znth i ps 0)) # struct "EquationBigInt" ->ₛ "digits")) 10610 ds **
 EquationCoefficientObjects ps cs lo i **
 EquationCoefficientObjects ps cs (i+1) hi |--
 EquationCoefficientObjects ps cs lo hi.
Proof.
 intros ps cs lo i hi ds len sign Hrange Hrep.
 sep_apply_r_atomic (coefficient_objects_join__coefficient_residues ps cs lo i hi Hrange).
 unfold EquationObject. Exists sign len ds.
 LLM_pre_process ltac:(assumption).
Qed.
Lemma signed_residue__coefficient_residues : forall ds len sign v p r,
 EquationObjectRep ds len sign v -> 0 < p -> 0 <= r < p ->
 r = Z.rem (decimal_value (sublist 0 len ds)) p ->
 (sign < 0 /\ r <> 0 -> 0 <= p-r < p /\ p-r = Z.modulo v p) /\
 (0 <= sign \/ r = 0 -> 0 <= r < p /\ r = Z.modulo v p).
Proof.
 intros ds len sign v p r Hrep Hp Hr Heqr.
 destruct Hrep as [Hlen [Hdec [Hv Hcanon]]].
 destruct Hdec as [Hwidth [Hdigits Hmag]].
 unfold EquationObjectValue in Hv.
 assert (Hnonneg : 0 <= decimal_value (sublist 0 len ds)).
 { rewrite Hmag. apply Z.abs_nonneg. }
 assert (Hrmod : r = Z.modulo (decimal_value (sublist 0 len ds)) p).
 { rewrite <- Z.rem_mod_nonneg by lia. exact Heqr. }
 destruct Hcanon as [[Hs Hz] | [[Hs | Hs] Hlast]]; subst sign.
 - rewrite Z.mul_0_l in Hv. subst v.
   simpl in Hmag. rewrite Hmag, Z.rem_0_l in Heqr by lia. subst r.
   split; [intros [Hbad _]; lia | intros _; split; [lia | rewrite Z.mod_0_l by lia; reflexivity]].
 - replace (-1 * decimal_value (sublist 0 len ds)) with
     (- decimal_value (sublist 0 len ds)) in Hv by ring. subst v.
   split.
   + intros [_ Hnz]. split; [lia |].
     rewrite Z.mod_opp_l_nz by lia. lia.
   + intros [Hbad | Hz]; [lia |].
     split; [exact Hr |]. rewrite Hz. symmetry. apply Z.mod_opp_l_z; lia.
 - rewrite Z.mul_1_l in Hv. subst v.
   split; [intros [Hbad _]; lia | intros _; split; assumption].
Qed.
Lemma residue_prefix_update__coefficient_residues : forall rs cs i p v,
 0 <= i < Zlength rs ->
 (forall j, 0 <= j < i -> 0 <= Znth j rs 0 < p /\
   Znth j rs 0 = Z.modulo (Znth j cs 0) p) ->
 0 <= v < p /\ v = Z.modulo (Znth i cs 0) p ->
 forall j, 0 <= j < i+1 ->
 0 <= Znth j (replace_Znth i v rs) 0 < p /\
 Znth j (replace_Znth i v rs) 0 = Z.modulo (Znth j cs 0) p.
Proof.
 intros rs cs i p v Hi Hprefix Hv j Hj.
 destruct (Z.eq_dec j i) as [-> | Hne].
 - rewrite Znth_replace_Znth_Same by lia. exact Hv.
 - rewrite Znth_replace_Znth_Diff by lia. apply Hprefix. lia.
Qed.
Lemma horner_cast__modular_horner : forall cs rs d n x v p,
  0 <= d <= n -> 0 <= x -> 0 < p <= 2000000 -> 0 <= v ->
  v = Z.modulo (EquationSuffix cs d n x) p ->
  (forall j, 0 <= j <= n -> 0 <= Znth j rs 0 < p /\ Znth j rs 0 = Z.modulo (Znth j cs 0) p) ->
  signed_last_nbits (Z.rem (v*x+Znth d rs 0) p) 32 = Z.modulo (EquationSuffix cs (d-1) n x) p.
Proof.
 intros cs rs d n x v p Hd Hx Hp Hv He Hr.
 specialize (Hr d Hd). destruct Hr as [[Hr0 Hrp] Hreq].
 rewrite (suffix_step__modular_horner_and_rejection cs d n x Hd).
 replace (Znth d cs 0 + EquationSuffix cs d n x * x) with (EquationSuffix cs d n x * x + Znth d cs 0) by ring.
 rewrite (modular_horner_step__modular_horner_and_rejection p v (Znth d rs 0) (EquationSuffix cs d n x) (Znth d cs 0) x) by (try lia; assumption).
 rewrite signed_last_nbits_eq; [reflexivity|lia|].
 pose proof (Z.mod_pos_bound (EquationSuffix cs d n x*x+Znth d cs 0) p ltac:(lia)).
 change (-2147483648 <= Z.modulo (EquationSuffix cs d n x*x+Znth d cs 0) p < 2147483648). lia.
Qed.

End WithCEnv.
