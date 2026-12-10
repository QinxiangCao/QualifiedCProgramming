From Stdlib Require Export ZArith List Lia.
From AUXLib Require Export ListLib.
From MaxMinLib Require Export MaxMin.
From SumLib Require Export ZRange.
From SetsClass Require Export SetsClass.
Import ListNotations.
Local Open Scope Z_scope.

(* One physical move: a positive number of cards travels between adjacent
   valid piles. Both states have nonnegative counts, and the donor owns
   the transferred cards. Indices use the zero-based list representation. *)
Definition card_move (a b : list Z) : Prop :=
  exists i j q,
    0 <= i < Zlength a /\ 0 <= j < Zlength a /\
    (j = i + 1 \/ i = j + 1) /\
    0 < q <= Znth i a 0 /\
    Forall (Z.le 0) a /\ Forall (Z.le 0) b /\
    b = replace_Znth j (Znth j a 0 + q)
          (replace_Znth i (Znth i a 0 - q) a).

(* The second coordinate counts moves; using the existing reflexive
   transitive closure permits any finite legal sequence, including zero. *)
Definition counted_card_move (x y : list Z * Z) : Prop :=
  card_move (fst x) (fst y) /\ snd y = snd x + 1.

(* The requested answer is the minimum cost of a finite legal sequence
   ending with equally sized piles. The target count is existential,
   because it is not provided as an input by the problem. *)
Definition MinimumCardMoves (a : list Z) (out : Z) : Prop :=
  min_value_of_subset Z.le
    (fun cost : Z => exists b q,
      Zlength b = Zlength a /\ Forall (eq q) b /\
      SetsClass.RelsDomain.clos_refl_trans counted_card_move (a, 0) (b, cost))
    (fun cost : Z => cost) out.

(* Number of nonzero imbalances across the first k boundaries, when each
   final pile contains avg cards. This is mathematical scan progress;
   its equality to the optimum remains a theorem to prove, not an axiom. *)
Definition prefix_imbalance_count (a : list Z) (avg k : Z) : Z :=
  AUXLib.ListLib.sum
    (map (fun j => if Z.eqb (AUXLib.ListLib.sum (sublist 0 j a)) (j * avg)
                   then 0 else 1) (Zrange 1 (k + 1))).


Lemma potential_exists__optimality :
  exists P : list Z -> Z -> Z -> Z,
    (forall avg d, P [] avg d = 0) /\
    (forall x xs avg d, P (x::xs) avg d =
      (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)).
Proof.
  exists (fix p (a:list Z) (avg d:Z) {struct a} : Z :=
    match a with [] => 0 | x::xs =>
      (if Z.eqb (d+x-avg) 0 then 0 else 1) + p xs avg (d+x-avg) end).
  split; intros; reflexivity.
Qed.
Lemma nz_bounds__optimality : forall d, 0 <= (if Z.eqb d 0 then 0 else 1) <= 1.
Proof. intros; destruct (Z.eqb d 0); lia. Qed.
Lemma potential_nonnegative__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall a avg d, 0 <= P a avg d.
Proof.
  intros P Hnil Hcons. induction a as [|x xs IH]; intros.
  - rewrite Hnil; lia.
  - rewrite Hcons. pose proof (nz_bounds__optimality (d+x-avg)).
    specialize (IH avg (d+x-avg)); lia.
Qed.
Lemma move_cons__optimality : forall a b x,
  card_move a b -> 0 <= x -> card_move (x::a) (x::b).
Proof.
  intros a b x (i&j&q&Hi&Hj&Hadj&Hq&Ha&Hb&Heq) Hx.
  exists (i+1), (j+1), q.
  rewrite !Zlength_cons.
  repeat split; try lia.
  - rewrite Znth_cons by lia. replace (i+1-1) with i by lia. lia.
  - constructor; auto.
  - constructor; auto.
  - rewrite !Znth_cons by lia.
    rewrite !replace_Znth_cons by lia.
    replace (i+1-1) with i by lia.
    replace (j+1-1) with j by lia.
    congruence.
Qed.
Lemma move_right__optimality : forall x y xs q,
  0 <= x -> 0 <= y -> Forall (Z.le 0) xs -> 0 < q <= x ->
  card_move (x::y::xs) ((x-q)::(y+q)::xs).
Proof.
  intros. exists 0, 1, q. unfold Znth, replace_Znth. simpl.
  rewrite !Zlength_cons. pose proof (Zlength_nonneg xs).
  repeat split; try lia; try (left; lia); try (repeat constructor; auto; lia).
Qed.
Lemma move_left__optimality : forall x y xs q,
  0 <= x -> 0 <= y -> Forall (Z.le 0) xs -> 0 < q <= y ->
  card_move (x::y::xs) ((x+q)::(y-q)::xs).
Proof.
  intros. exists 1, 0, q. unfold Znth, replace_Znth. simpl.
  rewrite !Zlength_cons. pose proof (Zlength_nonneg xs).
  repeat split; try lia; try (right; lia); try (repeat constructor; auto; lia).
Qed.
Lemma negative_clear__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall xs x avg d,
  0 <= avg -> Forall (Z.le 0) (x::xs) -> d+x-avg < 0 ->
  0 <= d + sum (x::xs) - Zlength (x::xs)*avg ->
  exists b, card_move (x::xs) b /\ P b avg d = P (x::xs) avg d - 1.
Proof.
  intros P Hnil Hcons. induction xs as [|y ys IH]; intros x avg d Hav Hnon Hneg Hend.
  - simpl sum in Hend. rewrite Zlength_cons, Zlength_nil in Hend. nia.
  - inversion Hnon as [|? ? Hx Htail]; subst.
    inversion Htail as [|? ? Hy Hys]; subst.
    destruct (Z_le_gt_dec 0 (d+x-avg+y-avg)) as [Hcross|Hcross].
    + exists ((x+ -(d+x-avg))::(y- -(d+x-avg))::ys).
      split.
      * apply move_left__optimality; auto; lia.
      * rewrite !Hcons.
        replace (d+(x+ -(d+x-avg))-avg) with 0 by ring.
        replace (0+(y- -(d+x-avg))-avg) with (d+x-avg+y-avg) by ring.
        rewrite Z.eqb_refl.
        assert (Z.eqb (d+x-avg) 0 = false) by (apply Z.eqb_neq; lia).
        rewrite H. lia.
    + destruct (IH y avg (d+x-avg) Hav Htail ltac:(lia)) as [b [Hm Hp]].
      { simpl sum in *. rewrite !Zlength_cons in *. nia. }
      exists (x::b). split.
      * apply move_cons__optimality; auto.
      * rewrite Hcons in Hp. rewrite !Hcons. rewrite Hp. lia.
Qed.
Lemma potential_decrease__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall a avg,
  0 <= avg -> Forall (Z.le 0) a -> sum a = Zlength a*avg ->
  0 < P a avg 0 ->
  exists b, card_move a b /\ P b avg 0 = P a avg 0 - 1.
Proof.
  intros P Hnil Hcons. induction a as [|x xs IH]; intros avg Hav Ha Hsum Hpot.
  - rewrite Hnil in Hpot; lia.
  - inversion Ha as [|? ? Hx Hxs]; subst.
    destruct (Z.compare_spec x avg) as [Heq|Hlt|Hgt].
    + subst x. rewrite Hcons in Hpot.
      replace (0+avg-avg) with 0 in Hpot by ring.
      simpl (Z.eqb 0 0) in Hpot.
      destruct (IH avg Hav Hxs) as [b [Hm Hp]].
      { simpl sum in Hsum. rewrite Zlength_cons in Hsum. nia. }
      { lia. }
      exists (avg::b). split; [apply move_cons__optimality; auto|].
      rewrite !Hcons. replace (0+avg-avg) with 0 by ring. rewrite Hp. lia.
    + apply (negative_clear__optimality P Hnil Hcons xs x avg 0); auto; try lia.
    + destruct xs as [|y ys].
      { simpl sum in Hsum. rewrite Zlength_cons, Zlength_nil in Hsum. nia. }
      inversion Hxs as [|? ? Hy Hys]; subst.
      exists (avg::(y+(x-avg))::ys). split.
      * replace avg with (x-(x-avg)) at 1 by ring.
        apply move_right__optimality; auto; lia.
      * rewrite !Hcons.
        replace (0+avg-avg) with 0 by ring.
        replace (0+(y+(x-avg))-avg) with (0+x-avg+y-avg) by ring.
        rewrite Z.eqb_refl.
        assert (Z.eqb (0+x-avg) 0 = false) by (apply Z.eqb_neq; lia).
        rewrite H. lia.
Qed.
Lemma potential_zero__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall a avg, P a avg 0 = 0 -> Forall (eq avg) a.
Proof.
  intros P Hnil Hcons. induction a as [|x xs IH]; intros avg Hp; [constructor|].
  rewrite Hcons in Hp.
  pose proof (potential_nonnegative__optimality P Hnil Hcons xs avg (0+x-avg)).
  assert (x=avg).
  { destruct (Z.eq_dec x avg); auto.
    assert (Z.eqb (0+x-avg) 0 = false) by (apply Z.eqb_neq; lia).
    rewrite H0 in Hp. lia. }
  subst x. constructor; auto.
  apply IH. replace (0+avg-avg) with 0 in Hp by ring. simpl in Hp. lia.
Qed.
Lemma adjacent_metrics__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall a i j q avg d,
    0 <= i < Zlength a -> 0 <= j < Zlength a ->
    (j=i+1 \/ i=j+1) ->
    let b := replace_Znth j (Znth j a 0+q) (replace_Znth i (Znth i a 0-q) a) in
    Zlength b = Zlength a /\ sum b = sum a /\ P a avg d <= P b avg d+1.
Proof.
  intros P Hnil Hcons. induction a as [|x xs IH]; intros i j q avg d Hi Hj Hadj.
  - rewrite Zlength_nil in Hi. lia.
  - destruct (Z.eq_dec i 0) as [->|Hiz].
    + assert (j=1) by lia. subst j.
      destruct xs as [|y ys].
      { rewrite Zlength_cons, Zlength_nil in Hj; lia. }
      cbn zeta. unfold Znth, replace_Znth. simpl.
      split; [reflexivity|]. split.
      * unfold sum; simpl; ring.
      * rewrite !Hcons.
        replace (d+(x-q)-avg+(y+q)-avg) with (d+x-avg+y-avg) by ring.
        pose proof (nz_bounds__optimality (d+x-avg)).
        pose proof (nz_bounds__optimality (d+(x-q)-avg)). lia.
    + destruct (Z.eq_dec j 0) as [->|Hjz].
      * assert (i=1) by lia. subst i.
        destruct xs as [|y ys].
        { rewrite Zlength_cons, Zlength_nil in Hi; lia. }
        cbn zeta. unfold Znth, replace_Znth. simpl.
        split; [reflexivity|]. split.
        -- unfold sum; simpl; ring.
        -- rewrite !Hcons.
           replace (d+(x+q)-avg+(y-q)-avg) with (d+x-avg+y-avg) by ring.
           pose proof (nz_bounds__optimality (d+x-avg)).
           pose proof (nz_bounds__optimality (d+(x+q)-avg)). lia.
      * cbn zeta. rewrite !Znth_cons by lia.
        rewrite !replace_Znth_cons by lia.
        destruct (IH (i-1) (j-1) q avg (d+x-avg)) as [Hl [Hs Hp]].
        { rewrite Zlength_cons in Hi; lia. }
        { rewrite Zlength_cons in Hj; lia. }
        { lia. }
        repeat split.
        -- rewrite !Zlength_cons, Hl; reflexivity.
        -- change (x+sum (replace_Znth (j-1) (Znth (j-1) xs 0+q)
             (replace_Znth (i-1) (Znth (i-1) xs 0-q) xs)) = x+sum xs).
           rewrite Hs; reflexivity.
        -- rewrite !Hcons. lia.
Qed.
Lemma move_metrics__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall a b avg d, card_move a b ->
    Zlength b = Zlength a /\ sum b = sum a /\ P a avg d <= P b avg d+1.
Proof.
  intros P Hnil Hcons a b avg d (i&j&q&Hi&Hj&Hadj&Hq&Ha&Hb&->).
  apply adjacent_metrics__optimality; auto.
Qed.
Lemma nsteps_metrics__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall n a b c e avg,
  SetsClass.RelsDomain.nsteps counted_card_move n (a,c) (b,e) ->
  Zlength b = Zlength a /\ sum b = sum a /\ P a avg 0 <= P b avg 0+(e-c).
Proof.
  intros P Hnil Hcons n. induction n as [|n IH]; intros a b c e avg Hsteps.
  - change ((a,c)=(b,e)) in Hsteps. inversion Hsteps; subst. repeat split; lia.
  - change (exists z, counted_card_move (a,c) z /\
      SetsClass.RelsDomain.nsteps counted_card_move n z (b,e)) in Hsteps.
    destruct Hsteps as [[m f] [Hm Hr]].
    destruct Hm as [Hm Hf]. simpl in Hm,Hf.
    destruct (move_metrics__optimality P Hnil Hcons a m avg 0 Hm) as [Hl [Hs Hp]].
    destruct (IH m b f e avg Hr) as [Hl' [Hs' Hp']]. repeat split; lia.
Qed.
Lemma sum_equal__optimality : forall a q, Forall (eq q) a -> sum a = Zlength a*q.
Proof.
  induction a as [|x xs IH]; intros q Ha.
  - rewrite Zlength_nil. reflexivity.
  - inversion Ha as [|? ? Heq Htail]; subst x. specialize (IH q Htail).
    change (q+sum xs=(Zlength (q::xs))*q). rewrite Zlength_cons. nia.
Qed.
Lemma equal_potential__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall a avg, Forall (eq avg) a -> P a avg 0=0.
Proof.
  intros P Hnil Hcons. induction a as [|x xs IH]; intros avg Ha.
  - apply Hnil.
  - inversion Ha as [|? ? Heq Htail]; subst x. rewrite Hcons.
    replace (0+avg-avg) with 0 by ring. simpl. apply IH; auto.
Qed.
Lemma upper_bound__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall a avg c,
  0 <= avg -> Forall (Z.le 0) a -> sum a = Zlength a*avg ->
  exists b, Zlength b=Zlength a /\ Forall (eq avg) b /\
    SetsClass.RelsDomain.clos_refl_trans counted_card_move (a,c) (b,c+P a avg 0).
Proof.
  intros P Hnil Hcons.
  assert (Hstrong : forall k a avg c, Z.to_nat (P a avg 0)=k ->
    0<=avg -> Forall (Z.le 0) a -> sum a=Zlength a*avg ->
    exists b, Zlength b=Zlength a /\ Forall (eq avg) b /\
      SetsClass.RelsDomain.clos_refl_trans counted_card_move (a,c) (b,c+P a avg 0)).
  { induction k using lt_wf_ind. intros a avg c Hk Hav Ha Hsum.
    pose proof (potential_nonnegative__optimality P Hnil Hcons a avg 0) as Hnon.
    destruct (Z.eq_dec (P a avg 0) 0) as [Hz|Hnz].
    - exists a. split; [reflexivity|]. split.
      + apply (potential_zero__optimality P Hnil Hcons); auto.
      + rewrite Hz, Z.add_0_r. exists O. reflexivity.
    - destruct (potential_decrease__optimality P Hnil Hcons a avg Hav Ha Hsum ltac:(lia))
        as [b [Hm Hp]].
      destruct (move_metrics__optimality P Hnil Hcons a b avg 0 Hm) as [Hl [Hs _]].
      assert (Hb : Forall (Z.le 0) b).
      { destruct Hm as (i&j&q&Hi&Hj&Had&Hq&Ha'&Hb&Heq). exact Hb. }
      destruct (H (Z.to_nat (P b avg 0)) ltac:(rewrite Hp; lia) b avg (c+1)
        eq_refl Hav Hb ltac:(rewrite Hl,Hs; auto)) as [z [Hlen [Heq Hr]]].
      exists z. split; [congruence|]. split; [exact Heq|].
      replace (c+P a avg 0) with (c+1+P b avg 0) by lia.
      destruct Hr as [n Hr]. exists (S n).
      change (exists mid, counted_card_move (a,c) mid /\
        SetsClass.RelsDomain.nsteps counted_card_move n mid (z,c+1+P b avg 0)).
      exists (b,c+1). split; [split; simpl; auto|exact Hr]. }
  intros a avg c. apply (Hstrong (Z.to_nat (P a avg 0)) a avg c eq_refl).
Qed.
Lemma potential_optimal__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall a avg, 0<Zlength a -> 0<=avg -> Forall (Z.le 0) a ->
  sum a=Zlength a*avg -> MinimumCardMoves a (P a avg 0).
Proof.
  intros P Hnil Hcons a avg Hlen Hav Ha Hsum.
  unfold MinimumCardMoves, min_value_of_subset, min_object_of_subset.
  exists (P a avg 0). split; [split|reflexivity].
  - destruct (upper_bound__optimality P Hnil Hcons a avg 0 Hav Ha Hsum)
      as [b [Hl [He Hr]]].
    exists b,avg. repeat split; auto.
  - intros cost (b&q&Hl&He&n&Hsteps).
    destruct (nsteps_metrics__optimality P Hnil Hcons n a b 0 cost avg Hsteps)
      as [Hlen' [Hsum' Hp]].
    pose proof (sum_equal__optimality b q He) as Hsq.
    assert (q=avg) by nia. subst q.
    rewrite (equal_potential__optimality P Hnil Hcons b avg He) in Hp. lia.
Qed.
Lemma eqb_difference__optimality : forall u v, Z.eqb (u-v) 0=Z.eqb u v.
Proof.
  intros u v. destruct (Z.eq_dec u v) as [->|Hneq].
  - rewrite Z.sub_diag, !Z.eqb_refl. reflexivity.
  - assert (Z.eqb (u-v) 0=false) by (apply Z.eqb_neq; lia).
    assert (Z.eqb u v=false) by (apply Z.eqb_neq; auto). congruence.
Qed.
Lemma sum_range_shift__optimality : forall n low f,
  sum (map f (Zrange_aux (low+1) n)) =
  sum (map (fun j => f (j+1)) (Zrange_aux low n)).
Proof.
  induction n as [|n IH]; intros low f.
  - reflexivity.
  - change (f (low+1)+sum (map f (Zrange_aux (low+1+1) n)) =
      f (low+1)+sum (map (fun j => f (j+1)) (Zrange_aux (low+1) n))).
    rewrite IH. reflexivity.
Qed.
Lemma potential_range__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall a avg d, P a avg d =
    sum (map (fun j => if Z.eqb (d+sum(sublist 0 j a)-j*avg) 0 then 0 else 1)
      (Zrange_aux 1 (length a))).
Proof.
  intros P Hnil Hcons. induction a as [|x xs IH]; intros avg d.
  - rewrite Hnil. reflexivity.
  - rewrite Hcons.
    change ((if Z.eqb (d+x-avg) 0 then 0 else 1)+P xs avg (d+x-avg) =
      (if Z.eqb (d+sum(sublist 0 1 (x::xs))-1*avg) 0 then 0 else 1)+
      sum (map (fun j => if Z.eqb (d+sum(sublist 0 j (x::xs))-j*avg) 0 then 0 else 1)
        (Zrange_aux 2 (length xs)))).
    replace (sublist 0 1 (x::xs)) with [x] by (unfold sublist; reflexivity).
    replace (sum [x]) with x by (unfold sum; simpl; lia). rewrite Z.mul_1_l.
    f_equal. rewrite IH.
    replace 2 with (1+1) by lia. rewrite sum_range_shift__optimality.
    f_equal. apply map_ext_in. intros j Hj.
    pose proof (proj1 (In_Zrange_aux (length xs) 1 j) Hj) as Hjrange.
    rewrite sublist_cons1 by lia.
    replace (j+1-1) with j by lia.
    change (sum (x::sublist 0 j xs)) with (x+sum(sublist 0 j xs)).
    replace (d+(x+sum(sublist 0 j xs))-(j+1)*avg)
      with (d+x-avg+sum(sublist 0 j xs)-j*avg) by ring.
    reflexivity.
Qed.
Lemma potential_prefix_count__optimality : forall P : list Z -> Z -> Z -> Z,
  (forall avg d, P [] avg d = 0) ->
  (forall x xs avg d, P (x::xs) avg d =
    (if Z.eqb (d+x-avg) 0 then 0 else 1) + P xs avg (d+x-avg)) ->
  forall a avg, 0<Zlength a -> sum a=Zlength a*avg ->
    P a avg 0=prefix_imbalance_count a avg (Zlength a-1).
Proof.
  intros P Hnil Hcons a avg Hlen Hsum.
  rewrite (potential_range__optimality P Hnil Hcons a avg 0).
  assert (Hnat : length a=(Z.to_nat (Zlength a-1)+1)%nat).
  { rewrite Zlength_correct in *. lia. }
  rewrite Hnat, Zrange_aux_app, map_app, sum_app.
  replace (1+Z.of_nat (Z.to_nat (Zlength a-1))) with (Zlength a) by lia.
  change (sum (map
    (fun j => if Z.eqb (0+sum(sublist 0 j a)-j*avg) 0 then 0 else 1)
    (Zrange_aux 1 (Z.to_nat (Zlength a-1)))) +
    ((if Z.eqb (0+sum(sublist 0 (Zlength a) a)-Zlength a*avg) 0 then 0 else 1)+0)
    = prefix_imbalance_count a avg (Zlength a-1)).
  rewrite sublist_self by lia. rewrite Hsum.
  replace (0+Zlength a*avg-Zlength a*avg) with 0 by ring.
  simpl (Z.eqb 0 0). rewrite !Z.add_0_r.
  unfold prefix_imbalance_count, Zrange.
  replace (Zlength a-1+1-1) with (Zlength a-1) by ring.
  f_equal. apply map_ext. intros j.
  rewrite Z.add_0_l, eqb_difference__optimality. reflexivity.
Qed.
Lemma prefix_count_optimal__optimality : forall a avg,
  0<Zlength a -> Forall (Z.le 0) a -> 0<=avg -> sum a=Zlength a*avg ->
  MinimumCardMoves a (prefix_imbalance_count a avg (Zlength a-1)).
Proof.
  intros a avg Hlen Ha Hav Hsum.
  destruct potential_exists__optimality as [P [Hnil Hcons]].
  rewrite <- (potential_prefix_count__optimality P Hnil Hcons a avg Hlen Hsum).
  apply (potential_optimal__optimality P Hnil Hcons); auto.
Qed.
Lemma nth_bounds__sum_init : forall a k,
  Forall (Z.le 1) a -> Forall (Z.ge 10000) a ->
  0 <= nth k a 0 <= 10000.
Proof.
  intros a; induction a as [|x xs IH]; intros [|k] Hl Hu; simpl; try lia.
  - inversion Hl; inversion Hu; lia.
  - apply IH; inversion Hl; inversion Hu; assumption.
Qed.
Lemma bounded_observation__sum_init : forall a i,
  Forall (Z.le 1) a -> Forall (Z.ge 10000) a ->
  0 <= Znth i a 0 <= 10000.
Proof. intros; unfold Znth; apply nth_bounds__sum_init; assumption. Qed.
Lemma firstn_sum_step__sum_init : forall k a,
  AUXLib.ListLib.sum (firstn (S k) a) =
  AUXLib.ListLib.sum (firstn k a) + nth k a 0.
Proof.
  induction k; intros a.
  - destruct a; simpl; lia.
  - destruct a as [|x xs].
    + rewrite !firstn_nil. unfold AUXLib.ListLib.sum.
      destruct k; reflexivity.
    + change (x + AUXLib.ListLib.sum (firstn (S k) xs) =
        x + AUXLib.ListLib.sum (firstn k xs) + nth k xs 0).
      rewrite IHk; lia.
Qed.
Lemma prefix_sum_step__sum_init : forall a i, 0 <= i ->
  AUXLib.ListLib.sum (sublist 0 (i+1) a) =
  AUXLib.ListLib.sum (sublist 0 i a) + Znth i a 0.
Proof.
  intros a i Hi; unfold sublist, Znth; simpl.
  replace (Z.to_nat (i+1)) with (S (Z.to_nat i)) by lia.
  apply firstn_sum_step__sum_init.
Qed.
Lemma sum_bounds__sum_init : forall a,
  Forall (Z.le 1) a -> Forall (Z.ge 10000) a ->
  Zlength a <= AUXLib.ListLib.sum a <= 10000 * Zlength a.
Proof.
  induction a as [|x xs IH]; intros Hl Hu.
  - rewrite Zlength_nil; simpl; lia.
  - inversion Hl; inversion Hu; subst.
    specialize (IH ltac:(assumption) ltac:(assumption)).
    rewrite Zlength_cons.
    change (Zlength xs + 1 <= x + AUXLib.ListLib.sum xs <=
      10000 * (Zlength xs + 1)).
    lia.
Qed.
Lemma prefix_zero__sum_init : forall a avg,
  prefix_imbalance_count a avg 0 = 0.
Proof. intros; reflexivity. Qed.
Lemma bounded_observation__scan_step : forall a i,
  Forall (Z.le 1) a -> Forall (Z.ge 10000) a ->
  0 <= Znth i a 0 <= 10000.
Proof.
  intros a i Hlo Hhi. unfold Znth.
  destruct (lt_dec (Z.to_nat i) (length a)) as [Hin | Hout].
  - assert (Hmem : In (nth (Z.to_nat i) a 0) a) by (apply nth_In; exact Hin).
    rewrite Forall_forall in Hlo, Hhi.
    specialize (Hlo _ Hmem). specialize (Hhi _ Hmem). change (1 <= nth (Z.to_nat i) a 0) in Hlo. apply Z.ge_le in Hhi. lia.
  - rewrite nth_overflow by lia. lia.
Qed.
Lemma firstn_sum_step__scan_step : forall a m,
  AUXLib.ListLib.sum (firstn (S m) a) =
  AUXLib.ListLib.sum (firstn m a) + nth m a 0.
Proof.
  induction a as [|x a IH]; intros m.
  - destruct m; simpl; [ring |]. destruct m; reflexivity.
  - destruct m; [simpl; ring |]. change (x + AUXLib.ListLib.sum (firstn (S m) a) = x + AUXLib.ListLib.sum (firstn m a) + nth m a 0). rewrite IH. ring.
Qed.
Lemma prefix_sum_step__scan_step : forall a i, 0 <= i ->
  AUXLib.ListLib.sum (sublist 0 (i+1) a) =
  AUXLib.ListLib.sum (sublist 0 i a) + Znth i a 0.
Proof.
  intros a i Hi. unfold sublist, Znth. simpl.
  replace (Z.to_nat (i+1)) with (S (Z.to_nat i)) by lia.
  apply firstn_sum_step__scan_step.
Qed.
Lemma range_snoc__scan_step : forall k, 0 <= k ->
  Zrange 1 (k+1+1) = Zrange 1 (k+1) ++ [k+1].
Proof.
  intros k Hk. unfold Zrange.
  replace (Z.to_nat (k+1+1-1)) with (Z.to_nat (k+1-1)+1)%nat by lia.
  rewrite Zrange_aux_app.
  change (Zrange_aux 1 (Z.to_nat (k+1-1)) ++ [1 + Z.of_nat (Z.to_nat (k+1-1))] = Zrange_aux 1 (Z.to_nat (k+1-1)) ++ [k+1]).
  f_equal. f_equal. lia.
Qed.
Lemma prefix_count_step__scan_step : forall a avg k, 0 <= k ->
  prefix_imbalance_count a avg (k+1) = prefix_imbalance_count a avg k +
  (if Z.eqb (AUXLib.ListLib.sum (sublist 0 (k+1) a)) ((k+1)*avg) then 0 else 1).
Proof.
  intros a avg k Hk. unfold prefix_imbalance_count.
  rewrite range_snoc__scan_step by lia.
  rewrite map_app, AUXLib.ListLib.sum_app. simpl.
  destruct (Z.eqb _ _); ring.
Qed.
