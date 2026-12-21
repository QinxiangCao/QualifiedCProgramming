From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* Heights are positions at integer times 0,...,steps; clicks describe each
   complete unit of time. These are the rules of the game, not a DP trace. *)
Definition FlappyFlight (xs ys lows highs : list Z) (m steps : Z)
    (heights clicks : list Z) : Prop :=
  0 <= steps /\ Zlength heights = steps + 1 /\ Zlength clicks = steps /\
  (forall t, 0 <= t <= steps -> 1 <= Znth t heights 0 <= m) /\
  (forall t, 0 <= t < steps ->
    0 <= Znth t clicks 0 /\
    ((Znth t clicks 0 = 0 /\
       Znth (t + 1) heights 0 = Znth t heights 0 - Znth t ys 0) \/
     (0 < Znth t clicks 0 /\
       Znth (t + 1) heights 0 =
         Z.min m (Znth t heights 0 + Znth t clicks 0 * Znth t xs 0))) /\
    Znth t lows 0 < Znth (t + 1) heights 0 < Znth t highs 0).

Definition FlappyCost (steps : Z) (clicks : list Z) : Z :=
  Sum.sum (fun t : Z => 0 <= t < steps) (fun t => Znth t clicks 0).

Definition FlappyPipes (highs : list Z) (m steps : Z) : Z :=
  Sum.sum (fun t : Z => 0 <= t < steps)
    (fun t => if Znth t highs 0 <=? m then 1 else 0).

Definition FlappyPre (xs ys lows highs : list Z) (n m : Z) : Prop :=
  5 <= n <= 10000 /\ 5 <= m <= 1000 /\
  Zlength xs = n /\ Zlength ys = n /\
  Zlength lows = n /\ Zlength highs = n /\
  (forall t, 0 <= t < n ->
    1 <= Znth t xs 0 < m /\ 1 <= Znth t ys 0 < m /\
    0 <= Znth t lows 0 /\ Znth t lows 0 + 1 < Znth t highs 0 /\
    Znth t highs 0 <= m + 1 /\
    (Znth t highs 0 = m + 1 -> Znth t lows 0 = 0)) /\
  Znth (n - 1) lows 0 = 0 /\ Znth (n - 1) highs 0 = m + 1.

Definition FlappySpec (xs ys lows highs : list Z)
    (n m success value : Z) : Prop :=
  (success = 1 /\
   min_value_of_subset Z.le
     (fun flight : list Z * list Z =>
       FlappyFlight xs ys lows highs m n (fst flight) (snd flight))
     (fun flight => FlappyCost n (snd flight)) value) \/
  (success = 0 /\
   ~ (exists heights clicks, FlappyFlight xs ys lows highs m n heights clicks) /\
   max_value_of_subset Z.le
     (fun steps => 0 <= steps <= n /\
       exists heights clicks, FlappyFlight xs ys lows highs m steps heights clicks)
     (fun steps => FlappyPipes highs m steps) value).

(* A positive-click path has its final pre-click height below frontier.
   Bounding this genuine height gives the ascending relaxation's progress. *)
Definition FlappyFlapMinimum (prev : list Z)
    (m up frontier height value : Z) : Prop :=
  min_value_of_subset_with_default Z.le
    (fun sc : Z * Z =>
      1 <= fst sc <= m /\ 1 <= snd sc /\
      Z.min m (fst sc + (snd sc - 1) * up) < frontier /\
      height = Z.min m (fst sc + snd sc * up))
    (fun sc => Znth (fst sc) prev 0 + snd sc) 1000000000 value.

(* All positive-click moves and zero-click moves whose source is below
   frontier have been considered. This is an optimum over game moves. *)
Definition FlappyMoveMinimum (prev : list Z)
    (m up down frontier height value : Z) : Prop :=
  min_value_of_subset_with_default Z.le
    (fun sc : Z * Z =>
      1 <= fst sc <= m /\ 0 <= snd sc /\
      ((snd sc = 0 /\ fst sc < frontier /\ height = fst sc - down) \/
       (0 < snd sc /\ height = Z.min m (fst sc + snd sc * up))))
    (fun sc => Znth (fst sc) prev 0 + snd sc) 1000000000 value.

(* Already scanned heights obey the pipe constraint; the remaining heights
   still contain the unfiltered one-unit move optimum. *)
Definition FlappyFilteredStep (prev cur : list Z)
    (m up down low high prefix answer : Z) : Prop :=
  Znth 0 cur 0 = 1000000000 /\
  (forall height, 1 <= height <= m ->
    (height < prefix /\ ~ (low < height < high) ->
      Znth height cur 0 = 1000000000) /\
    (~ (height < prefix /\ ~ (low < height < high)) ->
      FlappyMoveMinimum prev m up down (m + 1) height (Znth height cur 0))) /\
  min_value_of_subset_with_default Z.le
    (fun height => 1 <= height < prefix)
    (fun height => Znth height cur 0) 1000000000 answer.

(* Rolling table entries are optima over actual complete game prefixes. *)
Definition FlappyPrefixOpt (xs ys lows highs table : list Z)
    (m steps answer : Z) : Prop :=
  Znth 0 table 0 = 1000000000 /\
  (forall height, 1 <= height <= m ->
    min_value_of_subset_with_default Z.le
      (fun flight : list Z * list Z =>
        FlappyFlight xs ys lows highs m steps (fst flight) (snd flight) /\
        Znth steps (fst flight) 0 = height)
      (fun flight => FlappyCost steps (snd flight)) 1000000000
      (Znth height table 0)) /\
  min_value_of_subset_with_default Z.le
    (fun flight : list Z * list Z =>
      FlappyFlight xs ys lows highs m steps (fst flight) (snd flight))
    (fun flight => FlappyCost steps (snd flight)) 1000000000 answer.

Require Import Stdlib.micromega.Lia.
From Stdlib Require Import Lia.
Require Import Stdlib.micromega.Psatz.
Lemma flappy_snoc_nth__trajectory_transition : forall (l:list Z) z t,
  0 <= t <= Zlength l ->
  Znth t (l ++ [z]) 0 = if Z_lt_dec t (Zlength l) then Znth t l 0 else z.
Proof.
  intros l z t Ht. unfold Znth.
  destruct (Z_lt_dec t (Zlength l)).
  - rewrite app_nth1; auto. rewrite Zlength_correct in *. lia.
  - assert (t = Zlength l) by lia. subst t.
    rewrite Zlength_correct, Nat2Z.id. apply nth_middle.
Qed.
Lemma flappy_min_char__trajectory_transition : forall (A:Type) (P:A->Prop) f D z,
  min_value_of_subset_with_default Z.le P f D z <->
  z <= D /\ (forall x, P x -> z <= f x) /\
  (z = D \/ exists x, P x /\ f x = z).
Proof.
  intros A P f D z. unfold min_value_of_subset_with_default,
    min_value_of_subset, min_object_of_subset. split.
  - intros [[[x [[HP Hb] Heq]] HD]|[Hb ->]].
    + subst z. split; [exact HD|]. split; [exact Hb|]. right. exists x. split; [exact HP|reflexivity].
    + split; [lia|]. split; [exact Hb|]. left; reflexivity.
  - intros [HD [Hb [->|[x [HP Heq]]]]].
    + right; auto.
    + left. split; [|exact HD]. exists x. split; [|exact Heq].
      split; [exact HP|]. intros y Hy. rewrite Heq. apply Hb; exact Hy.
Qed.
Lemma flappy_clip_nth__trajectory_transition : forall m cs t,
  0 <= m -> Znth t (map (fun d => Z.min m d) cs) 0 = Z.min m (Znth t cs 0).
Proof.
  intros m cs t Hm. unfold Znth. generalize (Z.to_nat t).
  induction cs as [|a cs IH]; intros [|j]; simpl; auto; try (rewrite Z.min_r by lia; reflexivity).
Qed.
Lemma flappy_flight_cost_bound__trajectory_transition : forall xs ys ls hs n m s heights clicks,
  FlappyPre xs ys ls hs n m -> 0 <= s <= n ->
  FlappyFlight xs ys ls hs m s heights clicks ->
  exists bounded, FlappyFlight xs ys ls hs m s heights bounded /\
    0 <= FlappyCost s bounded <= s*m.
Proof.
  intros xs ys ls hs n m s heights clicks Hpre Hs Hflight.
  destruct Hpre as [Hn [Hm [Hxl [Hyl [Hll [Hhl [Hinput Hlast]]]]]]].
  destruct Hflight as [Hs0 [Hheight [Hclick [Hbounds Hsteps]]]].
  exists (map (fun d => Z.min m d) clicks). split.
  - unfold FlappyFlight. split; [lia|]. split; [exact Hheight|].
    split.
    + rewrite !Zlength_correct, length_map. rewrite Zlength_correct in Hclick; exact Hclick.
    + split; [exact Hbounds|]. intros t Ht.
      rewrite flappy_clip_nth__trajectory_transition by lia.
      specialize (Hsteps t Ht). destruct Hsteps as [Hd [Hmove Hgap]].
      pose proof (Hinput t ltac:(lia)) as [Hx Hy].
      pose proof (Hbounds t ltac:(lia)) as Hb.
      split; [apply Z.min_glb; lia|]. split; [|exact Hgap].
      destruct Hmove as [[Hz He]|[Hz He]].
      * left. rewrite Hz, Z.min_r by lia. auto.
      * right. split; [apply Z.min_glb_lt; lia|].
        destruct (Z_le_dec (Znth t clicks 0) m).
        -- rewrite (Z.min_r m (Znth t clicks 0)) by lia. exact He.
        -- rewrite (Z.min_l m (Znth t clicks 0)) by lia. rewrite Z.min_l in He by nia.
           rewrite Z.min_l by nia. exact He.
  - unfold FlappyCost.
    pose proof (sum_Z_range_bounds 0 s
      (fun t => Znth t (map (fun d => Z.min m d) clicks) 0) 0 m ltac:(lia)) as H.
    assert (Hpt: forall t, 0 <= t < s ->
      0 <= Znth t (map (fun d => Z.min m d) clicks) 0 <= m).
    { intros t Ht. rewrite flappy_clip_nth__trajectory_transition by lia.
      pose proof (Hsteps t Ht) as [Hd _]. split; [apply Z.min_glb; lia|apply Z.le_min_l]. }
    specialize (H Hpt).
    rewrite Z.sub_0_r, Z.mul_0_r in H. exact H.
Qed.
Lemma flappy_cost_succ__trajectory_transition : forall s cs c,
  0 <= s -> Zlength cs = s ->
  FlappyCost (s+1) (cs ++ [c]) = FlappyCost s cs + c.
Proof.
  intros s cs c Hs Hl. unfold FlappyCost.
  rewrite sum_Z_range_extend_right by lia.
  rewrite flappy_snoc_nth__trajectory_transition by lia.
  destruct (Z_lt_dec s (Zlength cs)); try lia.
  f_equal. apply sum_Z_range_ext. intros t Ht.
  rewrite flappy_snoc_nth__trajectory_transition by lia.
  destruct (Z_lt_dec t (Zlength cs)); auto; lia.
Qed.
Lemma flappy_pipes_step__trajectory_transition : forall hs m s,
  0 <= s -> FlappyPipes hs m (s+1) = FlappyPipes hs m s +
    (if Znth s hs 0 <=? m then 1 else 0).
Proof. intros. unfold FlappyPipes. apply sum_Z_range_extend_right; lia. Qed.
Lemma flappy_pipes_monotone__trajectory_transition : forall hs m s t,
  0 <= s <= t -> FlappyPipes hs m s <= FlappyPipes hs m t.
Proof.
  intros hs m s t Hst. unfold FlappyPipes.
  rewrite (sum_Z_range_split 0 s t) by lia.
  assert (0 <= Sum.sum (fun z:Z => s <= z < t)
    (fun z => if Znth z hs 0 <=? m then 1 else 0)).
  { pose proof (sum_Z_range_lower_bound s t
      (fun z => if Znth z hs 0 <=? m then 1 else 0) 0 ltac:(lia)) as H.
    rewrite Z.mul_0_r in H. apply H. intros z Hz.
    destruct (Znth z hs 0 <=? m); lia. }
  lia.
Qed.
Lemma flappy_flight_restrict__trajectory_transition : forall xs ys ls hs m s h c t,
  FlappyFlight xs ys ls hs m s h c -> 0 <= t <= s ->
  FlappyFlight xs ys ls hs m t (sublist 0 (t+1) h) (sublist 0 t c).
Proof.
  intros xs ys ls hs m s h c t [Hs [Hh [Hc [Hb Hstep]]]] Ht.
  unfold FlappyFlight. split; [lia|].
  rewrite !Zlength_sublist0 by lia. split; [reflexivity|].
  split; [reflexivity|]. split.
  - intros z Hz. rewrite Znth_sublist0 by lia. apply Hb; lia.
  - intros z Hz. rewrite !Znth_sublist0 by lia. apply Hstep; lia.
Qed.
Lemma flappy_flight_split_append__trajectory_transition : forall xs ys ls hs m s h c v d,
  0 <= s -> FlappyFlight xs ys ls hs m s h c ->
  1 <= v <= m -> 0 <= d ->
  ((d=0 /\ v=Znth s h 0 - Znth s ys 0) \/
   (0<d /\ v=Z.min m (Znth s h 0 + d*Znth s xs 0))) ->
  Znth s ls 0 < v < Znth s hs 0 ->
  FlappyFlight xs ys ls hs m (s+1) (h ++ [v]) (c ++ [d]).
Proof.
  intros xs ys ls hs m s h c v d Hs [Hs' [Hh [Hc [Hb Hstep]]]] Hv Hd Hmove Hgap.
  unfold FlappyFlight. split; [lia|].
  rewrite !Zlength_app, !Zlength_cons, !Zlength_nil. split; [lia|]. split; [lia|].
  split.
  - intros z Hz. rewrite flappy_snoc_nth__trajectory_transition by lia.
    destruct (Z_lt_dec z (Zlength h)); [apply Hb; lia|]. exact Hv.
  - intros z Hz. destruct (Z.eq_dec z s) as [->|Hneq].
    + rewrite !flappy_snoc_nth__trajectory_transition by lia.
      destruct (Z_lt_dec s (Zlength c)); [lia|].
      destruct (Z_lt_dec (s+1) (Zlength h)); [lia|].
      destruct (Z_lt_dec s (Zlength h)); [|lia]. auto.
    + rewrite !flappy_snoc_nth__trajectory_transition by lia.
      destruct (Z_lt_dec z (Zlength c)); [|lia].
      destruct (Z_lt_dec (z+1) (Zlength h)); [|lia].
      destruct (Z_lt_dec z (Zlength h)); [|lia]. apply Hstep; lia.
Qed.
Lemma flappy_flight_last__trajectory_transition : forall xs ys ls hs m s h c,
  0 <= s -> FlappyFlight xs ys ls hs m (s+1) h c ->
  FlappyFlight xs ys ls hs m s (sublist 0 (s+1) h) (sublist 0 s c) /\
  1 <= Znth s h 0 <= m /\ 1 <= Znth (s+1) h 0 <= m /\
  0 <= Znth s c 0 /\
  ((Znth s c 0=0 /\ Znth (s+1) h 0=Znth s h 0-Znth s ys 0) \/
   (0<Znth s c 0 /\ Znth (s+1) h 0=Z.min m (Znth s h 0+Znth s c 0*Znth s xs 0))) /\
  Znth s ls 0 < Znth (s+1) h 0 < Znth s hs 0 /\
  FlappyCost (s+1) c = FlappyCost s (sublist 0 s c) + Znth s c 0.
Proof.
  intros xs ys ls hs m s h c Hs HF.
  pose proof (flappy_flight_restrict__trajectory_transition xs ys ls hs m (s+1) h c s HF ltac:(lia)) as HR.
  destruct HF as [Hnn [Hh [Hc [Hb Hstep]]]].
  specialize (Hstep s ltac:(lia)). destruct Hstep as [Hd [HM HG]].
  split; [exact HR|]. split; [apply Hb; lia|]. split; [apply Hb; lia|].
  split; [exact Hd|]. split; [exact HM|]. split; [exact HG|].
  unfold FlappyCost. rewrite sum_Z_range_extend_right by lia. f_equal.
  apply sum_Z_range_ext. intros t Ht. rewrite Znth_sublist0 by lia. reflexivity.
Qed.
Lemma flappy_endpoint_step__trajectory_transition : forall xs ys ls hs a m s v z,
  0 <= s -> 1 <= v <= m ->
  (forall q, 1 <= q <= m -> min_value_of_subset_with_default Z.le
    (fun f:list Z*list Z => FlappyFlight xs ys ls hs m s (fst f) (snd f) /\ Znth s (fst f) 0=q)
    (fun f => FlappyCost s (snd f)) 1000000000 (Znth q a 0)) ->
  Znth s ls 0 < v < Znth s hs 0 ->
  FlappyMoveMinimum a m (Znth s xs 0) (Znth s ys 0) (m+1) v z ->
  min_value_of_subset_with_default Z.le
    (fun f:list Z*list Z => FlappyFlight xs ys ls hs m (s+1) (fst f) (snd f) /\ Znth (s+1) (fst f) 0=v)
    (fun f => FlappyCost (s+1) (snd f)) 1000000000 z.
Proof.
  intros xs ys ls hs a m s v z Hs Hv HA HG HM.
  unfold FlappyMoveMinimum in HM.
  apply flappy_min_char__trajectory_transition in HM. destruct HM as [Hz [HL HE]].
  apply flappy_min_char__trajectory_transition. split; [exact Hz|]. split.
  - intros [h c] [HF He]. simpl in *.
    pose proof (flappy_flight_last__trajectory_transition xs ys ls hs m s h c Hs HF)
      as [HP [Hb [Hb' [Hd [Hmove [Hgap Hcost]]]]]].
    pose proof (HA (Znth s h 0) Hb) as HMold.
    apply flappy_min_char__trajectory_transition in HMold.
    destruct HMold as [_ [Hold _]].
    specialize (Hold (sublist 0 (s+1) h, sublist 0 s c)). simpl in Hold.
    assert (HX: Znth s (sublist 0 (s+1) h) 0 = Znth s h 0).
    { rewrite Znth_sublist0 by lia. reflexivity. }
    specialize (Hold ltac:(split; [exact HP|exact HX])).
    pose proof (HL (Znth s h 0,Znth s c 0)) as Hnew. simpl in Hnew.
    assert (Hlegal: 1 <= Znth s h 0 <= m /\ 0 <= Znth s c 0 /\
      ((Znth s c 0=0 /\ Znth s h 0<m+1 /\ v=Znth s h 0-Znth s ys 0) \/
       (0<Znth s c 0 /\ v=Z.min m (Znth s h 0+Znth s c 0*Znth s xs 0)))).
    { subst v. destruct Hmove as [[-> HH]|[HC HH]]; repeat split; auto; try lia. }
    specialize (Hnew Hlegal). lia.
  - destruct HE as [HE|[[q d] [HP Hcost]]]; [left; exact HE|]. simpl in *.
    destruct HP as [Hq [Hd HM]].
    pose proof (HA q Hq) as HO. apply flappy_min_char__trajectory_transition in HO.
    destruct HO as [HO [HB [HD|[[hh cc] [[HF Hlast] HC]]]]]; simpl in *.
    + left. lia.
    + right. exists (hh++[v],cc++[d]). simpl. split.
      * split.
        -- apply flappy_flight_split_append__trajectory_transition; auto.
           rewrite Hlast. destruct HM as [[HZ [_ HT]]|[HZ HT]]; [left|right]; auto.
        -- destruct HF as [_ [Hlen _]].
           rewrite flappy_snoc_nth__trajectory_transition by lia.
           destruct (Z_lt_dec (s+1) (Zlength hh)); [lia|reflexivity].
      * assert (Hlen: Zlength cc=s) by (destruct HF as [_ [_ [Hlen _]]]; exact Hlen).
        rewrite (flappy_cost_succ__trajectory_transition s cc d Hs Hlen). lia.
Qed.
Lemma flappy_prefix_step__trajectory_transition : forall xs ys ls hs a b m s old answer,
  0 <= s -> FlappyPrefixOpt xs ys ls hs a m s old ->
  FlappyFilteredStep a b m (Znth s xs 0) (Znth s ys 0)
    (Znth s ls 0) (Znth s hs 0) (m+1) answer ->
  FlappyPrefixOpt xs ys ls hs b m (s+1) answer.
Proof.
  intros xs ys ls hs a b m s old answer Hs [HA0 [HA HAm]] [HB0 [HB HM]].
  assert (HE: forall v, 1 <= v <= m ->
    min_value_of_subset_with_default Z.le
      (fun f:list Z*list Z => FlappyFlight xs ys ls hs m (s+1) (fst f) (snd f) /\ Znth (s+1) (fst f) 0=v)
      (fun f => FlappyCost (s+1) (snd f)) 1000000000 (Znth v b 0)).
  { intros v Hv. destruct (HB v Hv) as [Hbad Hgood].
    destruct (Z_lt_dec (Znth s ls 0) v), (Z_lt_dec v (Znth s hs 0)).
    - eapply flappy_endpoint_step__trajectory_transition with (a:=a); eauto. apply Hgood; lia.
    - rewrite Hbad by lia. apply flappy_min_char__trajectory_transition.
      split; [lia|]. split; [|left; reflexivity].
      intros [hh cc] [HF Hend]. simpl in *.
      destruct HF as [_ [_ [_ [_ HH]]]]. specialize (HH s ltac:(lia)). destruct HH as [_ [_ HG]]; lia.
    - rewrite Hbad by lia. apply flappy_min_char__trajectory_transition.
      split; [lia|]. split; [|left; reflexivity].
      intros [hh cc] [HF Hend]. simpl in *.
      destruct HF as [_ [_ [_ [_ HH]]]]. specialize (HH s ltac:(lia)). destruct HH as [_ [_ HG]]; lia.
    - rewrite Hbad by lia. apply flappy_min_char__trajectory_transition.
      split; [lia|]. split; [|left; reflexivity].
      intros [hh cc] [HF Hend]. simpl in *.
      destruct HF as [_ [_ [_ [_ HH]]]]. specialize (HH s ltac:(lia)). destruct HH as [_ [_ HG]]; lia. }
  unfold FlappyPrefixOpt. split; [exact HB0|]. split; [exact HE|].
  apply flappy_min_char__trajectory_transition in HM. destruct HM as [HD [HL HW]].
  apply flappy_min_char__trajectory_transition. split; [exact HD|]. split.
  - intros [hh cc] HF. simpl in *.
    pose proof HF as HC. destruct HC as [_ [_ [_ [Hb _]]]].
    pose proof (Hb (s+1) ltac:(lia)) as Hheight.
    pose proof (HE (Znth (s+1) hh 0) Hheight) as HX.
    apply flappy_min_char__trajectory_transition in HX. destruct HX as [_ [HX _]].
    specialize (HX (hh,cc) ltac:(split; [exact HF|reflexivity])). simpl in HX.
    pose proof (HL (Znth (s+1) hh 0) ltac:(lia)). lia.
  - destruct HW as [HW|[v [Hv Hvval]]]; [left; exact HW|].
    pose proof (HE v ltac:(lia)) as HX. apply flappy_min_char__trajectory_transition in HX.
    destruct HX as [_ [HXlower [HXdefault|[f [HF Hval]]]]].
    + left; lia.
    + right. exists f. destruct HF as [HF Hend]. split; auto; lia.
Qed.
Lemma flappy_failure_result__trajectory_transition : forall xs ys ls hs a b n m s old passed,
  FlappyPre xs ys ls hs n m -> 0 <= s < n ->
  FlappyPrefixOpt xs ys ls hs a m s old -> old < 1000000000 ->
  FlappyFilteredStep a b m (Znth s xs 0) (Znth s ys 0)
    (Znth s ls 0) (Znth s hs 0) (m+1) 1000000000 ->
  passed = FlappyPipes hs m s -> FlappySpec xs ys ls hs n m 0 passed.
Proof.
  intros xs ys ls hs a b n m s old passed HP Hs HO Hlt HF Hpassed.
  pose proof (flappy_prefix_step__trajectory_transition xs ys ls hs a b m s old 1000000000 ltac:(lia) HO HF) as Hnext.
  destruct Hnext as [_ [_ Hnext]]. apply flappy_min_char__trajectory_transition in Hnext.
  destruct Hnext as [_ [Hlower _]].
  assert (Hnone: ~ exists heights clicks, FlappyFlight xs ys ls hs m (s+1) heights clicks).
  { intros [hh [cc HH]].
    pose proof (flappy_flight_cost_bound__trajectory_transition xs ys ls hs n m (s+1) hh cc HP ltac:(lia) HH)
      as [bounded [HB Hcost]].
    specialize (Hlower (hh,bounded) HB). simpl in Hlower.
    destruct HP as [Hn [Hm _]]. nia. }
  assert (Hatt: exists heights clicks, FlappyFlight xs ys ls hs m s heights clicks).
  { destruct HO as [_ [_ HO]]. apply flappy_min_char__trajectory_transition in HO.
    destruct HO as [_ [_ [Heq|[[hh cc] [HH _]]]]]; simpl in *; [lia|eauto]. }
  assert (Hmax: forall t, 0 <= t <= n ->
    (exists hh cc, FlappyFlight xs ys ls hs m t hh cc) -> t <= s).
  { intros t Ht [hh [cc HH]]. destruct (Z_le_dec t s); [lia|].
    exfalso. apply Hnone. exists (sublist 0 (s+2) hh), (sublist 0 (s+1) cc).
    replace (s+2) with ((s+1)+1) by lia.
    eapply flappy_flight_restrict__trajectory_transition; eauto; lia. }
  unfold FlappySpec. right. split; [reflexivity|]. split.
  - intros [hh [cc HH]]. pose proof (Hmax n ltac:(lia) ltac:(eauto)). lia.
  - unfold max_value_of_subset, max_object_of_subset.
    exists s. split; [|symmetry; exact Hpassed]. split.
    + split; [lia|exact Hatt].
    + intros t [Ht HH]. simpl.
      apply flappy_pipes_monotone__trajectory_transition. split; [lia|]. apply Hmax; auto.
Qed.
Lemma capped_min_character__filter_scan {A : Type} (P : A -> Prop)
    (f : A -> Z) D a :
  min_value_of_subset_with_default Z.le P f D a <->
  a <= D /\ (forall x, P x -> a <= f x) /\
  (a = D \/ exists x, P x /\ f x = a).
Proof.
  unfold min_value_of_subset_with_default, min_value_of_subset,
    min_object_of_subset; simpl.
  split.
  - intros [[[x [[Hx Hbound] Heq]] Ha] | [Hbound Heq]].
    + subst a. split; [exact Ha|]. split; [exact Hbound|].
      right. exists x. auto.
    + subst a. split; [lia|]. split; [exact Hbound|left; reflexivity].
  - intros [Ha [Hbound [Heq | [x [Hx Heq]]]]].
    + right. split; [subst a; exact Hbound|exact Heq].
    + left. split; [|exact Ha]. exists x. split.
      * split; [exact Hx|]. intros y Hy. rewrite Heq. apply Hbound. exact Hy.
      * exact Heq.
Qed.
Lemma flappy_filter_advance__filter_scan prev cur fresh m up down low high h answer :
  1 <= h <= m -> Zlength cur = m + 1 ->
  FlappyFilteredStep prev cur m up down low high h answer ->
  (forall q, 0 <= q <= m -> q <> h -> Znth q fresh 0 = Znth q cur 0) ->
  (low < h < high -> Znth h fresh 0 = Znth h cur 0) ->
  (~ (low < h < high) -> Znth h fresh 0 = 1000000000) ->
  FlappyFilteredStep prev fresh m up down low high (h+1)
    (Z.min answer (Znth h fresh 0)).
Proof.
  intros Hh Hlen [Hz [Hcells Hmin]] Heq Hvalid Hinvalid.
  unfold FlappyFilteredStep.
  split.
  - rewrite Heq by lia. exact Hz.
  - split.
    + intros q Hq. specialize (Hcells q Hq).
      destruct (Z.eq_dec q h) as [-> | Hneq].
      * split.
        -- intros [_ Hout]. apply Hinvalid. exact Hout.
        -- intros Hnot. rewrite Hvalid by lia.
           apply (proj2 Hcells). lia.
      * rewrite Heq by lia. destruct Hcells as [Hbad Hgood].
        split.
        -- intros [Hlt Hout]. apply Hbad. split; [lia|exact Hout].
        -- intros Hnot. apply Hgood. intros [Hlt Hout].
           apply Hnot. split; [lia|exact Hout].
    + apply capped_min_character__filter_scan in Hmin.
      apply capped_min_character__filter_scan.
      destruct Hmin as [Ha [Hb Hw]].
      split.
      * eapply Z.le_trans; [apply Z.le_min_l|exact Ha].
      * split.
        -- intros q Hq. change (1 <= q < h + 1) in Hq.
           destruct (Z.eq_dec q h) as [-> | Hneq].
           ++ apply Z.le_min_r.
           ++ rewrite (Heq q ltac:(lia) Hneq).
              eapply Z.le_trans; [apply Z.le_min_l|].
              apply Hb. change (1 <= q < h). lia.
        -- destruct (Z_le_dec answer (Znth h fresh 0)) as [Hle | Hgt].
           ++ rewrite Z.min_l by exact Hle.
              destruct Hw as [-> | [q [Hq Hvalue]]]; [left; reflexivity|].
              change (1 <= q < h) in Hq.
              right. exists q. split; [change (1 <= q < h+1); lia|].
              rewrite Heq by lia. exact Hvalue.
           ++ rewrite Z.min_r by lia. right. exists h. split; [lia|reflexivity].
Qed.
Lemma flappy_cost_zero__program_initialization : forall clicks,
  FlappyCost 0 clicks = 0.
Proof. intros. unfold FlappyCost. apply sum_Z_range_empty. lia. Qed.
Lemma flappy_flight_zero__program_initialization : forall xs ys ls hs m h,
  1 <= h <= m -> FlappyFlight xs ys ls hs m 0 [h] [].
Proof.
  intros. unfold FlappyFlight. rewrite Zlength_cons, !Zlength_nil.
  split; [lia|]. split; [lia|]. split; [lia|]. split.
  - intros t Ht. assert (t=0) by lia. subst. rewrite Znth0_cons. lia.
  - intros t Ht. lia.
Qed.
Lemma flappy_pipes_zero__program_initialization : forall hs m,
  FlappyPipes hs m 0 = 0.
Proof. intros. unfold FlappyPipes. apply sum_Z_range_empty. lia. Qed.
Lemma flappy_prefix_zero__program_initialization : forall xs ys ls hs table m,
  1 <= m -> Znth 0 table 0 = 1000000000 ->
  (forall h, 1 <= h <= m -> Znth h table 0 = 0) ->
  FlappyPrefixOpt xs ys ls hs table m 0 0.
Proof.
  intros xs ys ls hs table m Hm Hz Htable.
  unfold FlappyPrefixOpt. split; [exact Hz|]. split.
  - intros h Hh. rewrite Htable by exact Hh.
    unfold min_value_of_subset_with_default. left. split; [|lia].
    unfold min_value_of_subset, min_object_of_subset.
    exists ([h], []). cbn [fst snd]. split.
    + split.
      * split; [apply flappy_flight_zero__program_initialization; exact Hh|].
        reflexivity.
      * intros f Hf. rewrite !flappy_cost_zero__program_initialization. lia.
    + apply flappy_cost_zero__program_initialization.
  - unfold min_value_of_subset_with_default. left. split; [|lia].
    unfold min_value_of_subset, min_object_of_subset.
    exists ([1], []). cbn [fst snd]. split.
    + split.
      * apply flappy_flight_zero__program_initialization. lia.
      * intros f Hf. rewrite !flappy_cost_zero__program_initialization. lia.
    + apply flappy_cost_zero__program_initialization.
Qed.
Lemma flappy_replace_length__program_initialization : forall (l:list Z) i v,
 Zlength (replace_Znth i v l) = Zlength l.
Proof.
 intros l i v. rewrite !Zlength_correct. unfold replace_Znth. f_equal.
 generalize (Z.to_nat i). induction l; intros [|k]; simpl; try reflexivity.
 f_equal. apply IHl.
Qed.
Lemma flappy_flap_empty__step_setup : forall prev m up height,
  1 <= m -> 1 <= up ->
  FlappyFlapMinimum prev m up 1 height 1000000000.
Proof.
  intros prev m up height Hm Hu. unfold FlappyFlapMinimum.
  apply min_default_default. intros [s c] H. cbn in H.
  destruct H as [Hs [Hc [Hbefore Hend]]].
  assert (0 <= (c-1)*up) by nia.
  assert (1 <= Z.min m (s+(c-1)*up)) by (apply Z.min_glb; lia).
  lia.
Qed.
Lemma flappy_flap_to_move__step_setup : forall prev m up down height value,
  1 <= height <= m ->
  FlappyFlapMinimum prev m up (m+1) height value ->
  FlappyMoveMinimum prev m up down (down+1) height value.
Proof.
  intros prev m up down height value Hheight Hmin.
  unfold FlappyFlapMinimum in Hmin. unfold FlappyMoveMinimum.
  eapply min_default_eq_forward; [exact Zle_TotalOrder|exact Hmin| |].
  - intros [s c] H. cbn in H. exists (s,c). cbn.
    destruct H as [Hs [Hc [Hb He]]]. split; [|lia].
    split; [exact Hs|]. split; [lia|]. right. split; [lia|exact He].
  - intros [s c] H. cbn in H. exists (s,c). cbn.
    destruct H as [Hs [Hc [Hd|Hu]]].
    + destruct Hd as [Hc0 [Hs0 He]]. exfalso. lia.
    + destruct Hu as [Hcp He]. split; [|lia].
      split; [exact Hs|]. split; [lia|]. split; [|exact He].
      pose proof (Z.le_min_l m (s+(c-1)*up)). lia.
Qed.
Lemma flappy_filter_empty__step_setup : forall prev cur m up down low high,
  Znth 0 cur 0 = 1000000000 ->
  (forall height, 1 <= height <= m ->
    FlappyMoveMinimum prev m up down (m+1) height (Znth height cur 0)) ->
  FlappyFilteredStep prev cur m up down low high 1 1000000000.
Proof.
  intros prev cur m up down low high Hz Hrows.
  unfold FlappyFilteredStep. split; [exact Hz|]. split.
  - intros height Hheight. split; [intros H; exfalso; lia|].
    intros _. apply Hrows. exact Hheight.
  - apply min_default_default. intros height H. lia.
Qed.
Lemma flappy_success_result__success_and_calls :
  forall xs ys lows highs table m n answer,
  FlappyPrefixOpt xs ys lows highs table m n answer ->
  answer < 1000000000 ->
  FlappySpec xs ys lows highs n m 1 answer.
Proof.
  intros xs ys lows highs table m n answer Hprefix Hlt.
  destruct Hprefix as [_ [_ Hminimum]].
  unfold min_value_of_subset_with_default in Hminimum.
  destruct Hminimum as [[Hminimum Hcap] | [Hlower Heq]].
  - unfold FlappySpec. left. split; [reflexivity | exact Hminimum].
  - lia.
Qed.

Lemma flappy_clip_add__relaxation : forall m x d,
  0 <= d -> Z.min m (Z.min m x + d) = Z.min m (x + d).
Proof.
  intros m x d Hd.
  destruct (Z_le_dec m x).
  - rewrite (Z.min_l m x) by lia.
    rewrite !Z.min_l by lia. reflexivity.
  - rewrite (Z.min_r m x) by lia. reflexivity.
Qed.

Lemma flappy_flap_advance__relaxation : forall prev m up h (old fresh : Z -> Z),
  1 <= h <= m -> 1 <= up ->
  (forall q, 1 <= q <= m -> FlappyFlapMinimum prev m up h q (old q)) ->
  (forall q, 1 <= q <= m ->
    fresh q = if Z.eq_dec q (Z.min m (h + up))
      then Z.min (old q) (Z.min (Znth h prev 0 + 1) (old h + 1))
      else old q) ->
  forall q, 1 <= q <= m -> FlappyFlapMinimum prev m up (h + 1) q (fresh q).
Proof.
  intros prev m up h old fresh Hh Hup Hold Hfresh.
  set (target := Z.min m (h + up)).
  assert (Ht : 1 <= target <= m).
  { unfold target. split; [apply Z.min_glb; lia | apply Z.le_min_l]. }
  assert (Hchar : forall q, 1 <= q <= m ->
    old q <= 1000000000 /\
    (forall s c, 1 <= s <= m -> 1 <= c ->
       Z.min m (s + (c - 1) * up) < h -> q = Z.min m (s + c * up) ->
       old q <= Znth s prev 0 + c) /\
    (old q = 1000000000 \/ exists s c,
       1 <= s <= m /\ 1 <= c /\ Z.min m (s + (c - 1) * up) < h /\
       q = Z.min m (s + c * up) /\ Znth s prev 0 + c = old q)).
  { intros q Hq. specialize (Hold q Hq). unfold FlappyFlapMinimum in Hold.
    apply flappy_min_char__trajectory_transition in Hold.
    destruct Hold as [HD [HB HA]]. split; [exact HD|]. split.
    - intros s c Hs Hc Hp He. apply (HB (s,c)). cbn. auto.
    - destruct HA as [HA|[[s c] [HP HE]]]; [left; exact HA|].
      right. cbn in HP, HE. exists s, c. tauto. }
  assert (Hleold : forall q, 1 <= q <= m -> fresh q <= old q).
  { intros q Hq. rewrite Hfresh by exact Hq.
    destruct (Z.eq_dec q (Z.min m (h + up))); [apply Z.le_min_l|lia]. }
  assert (Htnew : fresh target <= Znth h prev 0 + 1 /\ fresh target <= old h + 1).
  { rewrite Hfresh by exact Ht. fold target.
    destruct (Z.eq_dec target target); [|contradiction].
    pose proof (Z.le_min_r (old target) (Z.min (Znth h prev 0 + 1) (old h + 1))).
    pose proof (Z.le_min_l (Znth h prev 0 + 1) (old h + 1)).
    pose proof (Z.le_min_r (Znth h prev 0 + 1) (old h + 1)). lia. }
  assert (Hlower : forall c, 0 <= c -> forall s q,
    1 <= s <= m -> 1 <= c -> Z.min m (s + (c - 1) * up) < h + 1 ->
    q = Z.min m (s + c * up) -> fresh q <= Znth s prev 0 + c).
  { apply (Z_lt_induction (fun c => forall s q,
      1 <= s <= m -> 1 <= c -> Z.min m (s + (c - 1) * up) < h + 1 ->
      q = Z.min m (s + c * up) -> fresh q <= Znth s prev 0 + c)).
    intros c IH s q Hs Hc Hp He.
    assert (Hq : 1 <= q <= m).
    { rewrite He. split; [apply Z.min_glb; nia|apply Z.le_min_l]. }
    destruct (Z_lt_ge_dec (Z.min m (s + (c - 1) * up)) h) as [Hbefore|Hlast].
    - destruct (Hchar q Hq) as [_ [HB _]].
      pose proof (HB s c Hs Hc Hbefore He). pose proof (Hleold q Hq). lia.
    - assert (Hu : Z.min m (s + (c - 1) * up) = h) by lia.
      assert (Hqt : q = target).
      { rewrite He. unfold target.
        replace (s + c * up) with ((s + (c - 1) * up) + up) by ring.
        rewrite <- flappy_clip_add__relaxation by lia. rewrite Hu. reflexivity. }
      destruct (Z.eq_dec c 1) as [Hone|Hmany].
      + subst c. replace (s + (1 - 1) * up) with s in Hu by ring.
        rewrite Z.min_r in Hu by lia. rewrite Hqt. replace s with h by lia. exact (proj1 Htnew).
      + set (previous := Z.min m (s + (c - 2) * up)).
        assert (Hprevious : previous <= h).
        { unfold previous. rewrite <- Hu.
          destruct (Z.min_spec m (s + (c - 2) * up)) as [[? ->]|[? ->]];
          destruct (Z.min_spec m (s + (c - 1) * up)) as [[? ->]|[? ->]]; nia. }
        destruct (Z_lt_ge_dec previous h) as [Hstrict|Hsame].
        * destruct (Hchar h Hh) as [_ [HB _]].
          assert (Hbound : old h <= Znth s prev 0 + (c - 1)).
          { apply HB; try lia. }
          rewrite Hqt. lia.
        * assert (Hhm : h = m).
          { unfold previous in Hprevious, Hsame.
            destruct (Z.min_spec m (s + (c - 2) * up)) as [[? HH]|[? HH]];
            destruct (Z.min_spec m (s + (c - 1) * up)) as [[? HU]|[? HU]];
            rewrite HH in Hsame; rewrite HU in Hu; nia. }
          assert (Hbound : fresh h <= Znth s prev 0 + (c - 1)).
          { apply (IH (c - 1) ltac:(lia) s h); try lia. }
          assert (Htarget : target = h) by (unfold target; rewrite Hhm; apply Z.min_l; lia).
          rewrite Hqt, Htarget. lia. }
  intros q Hq. unfold FlappyFlapMinimum.
  apply flappy_min_char__trajectory_transition.
  destruct (Hchar q Hq) as [HD [HB HA]].
  assert (HF : fresh q <= 1000000000) by (pose proof (Hleold q Hq); lia).
  split; [exact HF|]. split.
  - intros [s c] HP. cbn in *. destruct HP as [Hs [Hc [Hp He]]].
    apply (Hlower c ltac:(lia) s q Hs Hc Hp He).
  - assert (Hchoice : fresh q = old q \/
      (q = target /\ fresh q = Znth h prev 0 + 1) \/
      (q = target /\ fresh q = old h + 1)).
    { rewrite Hfresh by exact Hq. fold target.
      destruct (Z.eq_dec q target) as [Heq|Hneq]; [|auto].
      destruct (Z.min_spec (old q) (Z.min (Znth h prev 0 + 1) (old h + 1))) as [[? ->]|[? ->]]; [auto|].
      destruct (Z.min_spec (Znth h prev 0 + 1) (old h + 1)) as [[? ->]|[? ->]]; auto. }
    destruct Hchoice as [Hsame|[[Hqt Hdirect]|[Hqt Hextend]]].
    + destruct HA as [HA|[s [c [Hs [Hc [Hp [He Hcost]]]]]]].
      * left. lia.
      * right. exists (s,c). cbn. split; [repeat split; try lia; assumption|lia].
    + right. exists (h,1).
      change ((1 <= h <= m /\ 1 <= 1 /\
        Z.min m (h + (1 - 1) * up) < h + 1 /\
        q = Z.min m (h + 1 * up)) /\ Znth h prev 0 + 1 = fresh q).
      split; [|lia]. split; [exact Hh|]. split; [lia|]. split.
      * replace (h + (1 - 1) * up) with h by ring. rewrite Z.min_r by lia. lia.
      * rewrite Hqt. unfold target. f_equal. ring.
    + destruct (Hchar h Hh) as [_ [_ [Hdefault|[s [c [Hs [Hc [Hp [He Hcost]]]]]]]]].
      * lia.
      * right. exists (s,c+1). cbn. split; [|lia].
        repeat split; try lia.
Qed.

Lemma flappy_lookup_replace__relaxation : forall (l : list Z) i v q,
  0 <= i < Zlength l -> 0 <= q < Zlength l ->
  Znth q (replace_Znth i v l) 0 = if Z.eq_dec q i then v else Znth q l 0.
Proof.
  intros l i v q Hi Hq. destruct (Z.eq_dec q i) as [Heq|Hneq].
  - subst q. apply Znth_replace_Znth_Same; lia.
  - apply Znth_replace_Znth_Diff; lia.
Qed.

Lemma flappy_move_advance__relaxation : forall prev m up down h (old fresh : Z -> Z),
  1 <= down < h -> h <= m ->
  (forall q, 1 <= q <= m -> FlappyMoveMinimum prev m up down h q (old q)) ->
  (forall q, 1 <= q <= m -> fresh q =
    if Z.eq_dec q (h - down) then Z.min (old q) (Znth h prev 0) else old q) ->
  forall q, 1 <= q <= m -> FlappyMoveMinimum prev m up down (h + 1) q (fresh q).
Proof.
  intros prev m up down h old fresh Hdh Hhm Hold Hfresh q Hq.
  specialize (Hold q Hq). unfold FlappyMoveMinimum in *.
  apply flappy_min_char__trajectory_transition in Hold.
  destruct Hold as [HD [HB HA]].
  assert (Hleold : fresh q <= old q).
  { rewrite Hfresh by exact Hq. destruct (Z.eq_dec q (h - down)); [apply Z.le_min_l|lia]. }
  assert (Hdirect : q = h - down -> fresh q <= Znth h prev 0).
  { intro Heq. rewrite Hfresh by exact Hq.
    destruct (Z.eq_dec q (h - down)); [apply Z.le_min_r|contradiction]. }
  apply flappy_min_char__trajectory_transition.
  split; [lia|]. split.
  - intros [s c] HP. cbn in HP |- *.
    destruct HP as [Hs [Hc [[Hz [Hlt He]]|[Hpos He]]]].
    + destruct (Z_lt_ge_dec s h) as [Hbefore|Hat].
      * assert (old q <= Znth s prev 0 + c) by
          (apply (HB (s,c)); cbn; repeat split; try lia; auto).
        lia.
      * assert (s = h) by lia. subst s. specialize (Hdirect He). lia.
    + assert (old q <= Znth s prev 0 + c).
      { apply (HB (s,c)). cbn. split; [exact Hs|]. split; [exact Hc|]. auto. }
      lia.
  - assert (Hchoice : fresh q = old q \/ (q = h - down /\ fresh q = Znth h prev 0)).
    { rewrite Hfresh by exact Hq. destruct (Z.eq_dec q (h - down)); [|auto].
      destruct (Z.min_spec (old q) (Znth h prev 0)) as [[? ->]|[? ->]]; auto. }
    destruct Hchoice as [Heq|[Htarget Heq]].
    + destruct HA as [HA|[[s c] [HP HE]]].
      * left. lia.
      * right. exists (s,c). cbn in *. split; [|lia].
        destruct HP as [Hs [Hc [[Hz [Hlt Hend]]|[Hpos Hend]]]].
        -- split; [exact Hs|]. split; [exact Hc|]. left. repeat split; lia.
        -- split; [exact Hs|]. split; [exact Hc|]. right. auto.
    + right. exists (h,0). cbn. split; [|lia].
      split; [lia|]. split; [lia|]. left. repeat split; lia.
Qed.
