From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* Frequency of a card value in an ordered multiset representation. *)
Definition CardFrequency (moves : list Z) (kind : Z) : Z :=
  Zlength (filter (Z.eqb kind) moves).

(* Exactly the two card-list conditions shared by counting and its progress.
   The resource, rather than this pure predicate, supplies Zlength moves = m. *)
Definition CardsAdmissible (moves : list Z) (m : Z) : Prop :=
  (forall i, 0 <= i < m -> 1 <= Znth i moves 0 <= 4) /\
  (forall k, 1 <= k <= 4 -> CardFrequency moves k <= 40).

(* Pure cell interface: stride sizes, coordinate sizes and card-count bound. *)
Definition TurtleCellShape (stride1 stride2 stride3 a b c d : Z) : Prop :=
  1 <= stride1 <= 68921 /\ 1 <= stride2 <= 1681 /\
  1 <= stride3 <= 41 /\
  0 <= a <= 40 /\ 0 <= b <= 40 /\
  0 <= c <= 40 /\ 0 <= d <= 40 /\ a+b+c+d <= 120.

(* The game's full mathematical domain; no scratch resource is included. *)
Definition TurtleInstance (board : list Z) (n c1 c2 c3 c4 : Z) : Prop :=
  1 <= n <= 350 /\
  0 <= c1 <= 40 /\ 0 <= c2 <= 40 /\
  0 <= c3 <= 40 /\ 0 <= c4 <= 40 /\
  1 <= c1+c2+c3+c4 <= 120 /\
  c1+2*c2+3*c3+4*c4 = n-1 /\
  (forall i, 0 <= i < n -> 0 <= Znth i board 0 <= 100).

(* Concrete row-major representation, separate from game semantics. *)
Definition TurtleLayout (c1 c2 c3 c4 stride1 stride2 stride3 total : Z) : Prop :=
  stride3 = c4+1 /\ stride2 = (c3+1)*stride3 /\
  stride1 = (c2+1)*stride2 /\ total = (c1+1)*stride1 /\
  1 <= stride3 <= 41 /\ 1 <= stride2 <= 1681 /\
  1 <= stride1 <= 68921 /\ 1 <= total <= 2825761.

(* Decoding and the represented game position, with the original bounds. *)
Definition TurtleCoordinates
    (n c1 c2 c3 c4 stride1 stride2 stride3 index a b c d : Z) : Prop :=
  a = index / stride1 /\ b = (index / stride2) mod (c2+1) /\
  c = (index / stride3) mod (c3+1) /\ d = index mod stride3 /\
  index = a*stride1+b*stride2+c*stride3+d /\
  0 <= a <= c1 /\ 0 <= b <= c2 /\
  0 <= c <= c3 /\ 0 <= d <= c4 /\
  0 <= a+2*b+3*c+4*d < n.

(* Every predecessor actually used is in the already-completed prefix, and
   has the score bound required by the shared cell interface. *)
Definition TurtlePredecessorsBounded (values : list Z)
    (index stride1 stride2 stride3 a b c d : Z) : Prop :=
  (0 < a -> 0 <= index-stride1 < index /\
    0 <= Znth (index-stride1) values 0 <= 100*(a+b+c+d)) /\
  (0 < b -> 0 <= index-stride2 < index /\
    0 <= Znth (index-stride2) values 0 <= 100*(a+b+c+d)) /\
  (0 < c -> 0 <= index-stride3 < index /\
    0 <= Znth (index-stride3) values 0 <= 100*(a+b+c+d)) /\
  (0 < d -> 0 <= index-1 < index /\
    0 <= Znth (index-1) values 0 <= 100*(a+b+c+d)).

(* The order is unrestricted; all four multiplicities are exact. *)
Definition TurtleMoves (moves : list Z) (c1 c2 c3 c4 : Z) : Prop :=
  Forall (fun k => 1 <= k <= 4) moves /\
  CardFrequency moves 1 = c1 /\ CardFrequency moves 2 = c2 /\
  CardFrequency moves 3 = c3 /\ CardFrequency moves 4 = c4.

(* Prefix zero contributes the starting square, and the final prefix
   contributes the endpoint. Every actual visited square is counted once. *)
Definition TurtleScore (board moves : list Z) : Z :=
  ListLib.sum
    (map (fun k => Znth (ListLib.sum (sublist 0 k moves)) board 0)
         (Zrange 0 (Zlength moves + 1))).

Definition TurtleOptimal (board : list Z) (c1 c2 c3 c4 answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun moves => TurtleMoves moves c1 c2 c3 c4)
    (TurtleScore board) answer.

(* The prefix length is a memory boundary; each entry's meaning is the
   independent game optimum for the multiset represented by that entry. *)
Definition TurtleTablePrefix (board values : list Z)
    (c1 c2 c3 c4 upto : Z) : Prop :=
  forall a b c d,
    0 <= a <= c1 -> 0 <= b <= c2 ->
    0 <= c <= c3 -> 0 <= d <= c4 ->
    let index := ((a * (c2+1) + b) * (c3+1) + c) * (c4+1) + d in
    index < upto ->
    TurtleOptimal board a b c d (Znth index values 0) /\
    0 <= Znth index values 0 <= 100 * (a+b+c+d+1).

(* Candidate zero handles the empty multiset. For a nonempty multiset,
   nonnegative board scores ensure it cannot increase the true maximum. *)
Definition TurtlePredecessorMaximum (values : list Z)
    (stride1 stride2 stride3 a b c d stage best : Z) : Prop :=
  let index := a*stride1+b*stride2+c*stride3+d in
  max_value_of_subset Z.le
    (fun kind : Z => kind = 0 \/
      (kind = 1 /\ 1 <= stage /\ 0 < a) \/
      (kind = 2 /\ 2 <= stage /\ 0 < b) \/
      (kind = 3 /\ 3 <= stage /\ 0 < c) \/
      (kind = 4 /\ 4 <= stage /\ 0 < d))
    (fun kind =>
      if Z.eqb kind 0 then 0 else
      Znth (index - (if Z.eqb kind 1 then stride1 else
                    if Z.eqb kind 2 then stride2 else
                    if Z.eqb kind 3 then stride3 else 1)) values 0)
    best.

From Stdlib Require Import Lia.
From Stdlib Require Import Lia Psatz.
Lemma card_frequency_nonnegative__card_counting : forall xs k,
  0 <= CardFrequency xs k.
Proof. intros; unfold CardFrequency; apply Zlength_nonneg. Qed.
Lemma card_frequency_prefix_step__card_counting : forall xs i k,
  0 <= i < Zlength xs ->
  CardFrequency (sublist 0 (i+1) xs) k =
  CardFrequency (sublist 0 i xs) k +
  (if Z.eqb k (Znth i xs 0) then 1 else 0).
Proof.
  intros xs i k Hi.
  rewrite (sublist_split 0 (i+1) i xs) by lia.
  rewrite (sublist_single 0 i xs) by lia.
  unfold CardFrequency; rewrite filter_app, Zlength_app.
  simpl; destruct (Z.eqb k (Znth i xs 0)); simpl; reflexivity.
Qed.
Lemma card_frequency_prefix_le__card_counting : forall xs i k,
  0 <= i <= Zlength xs ->
  CardFrequency (sublist 0 i xs) k <= CardFrequency xs k.
Proof.
  intros xs i k Hi.
  pose proof (sublist_split 0 (Zlength xs) i xs ltac:(lia) ltac:(lia)) as Hsplit.
  rewrite (sublist_self xs (Zlength xs) eq_refl) in Hsplit.
  unfold CardFrequency.
  rewrite Hsplit at 2.
  rewrite filter_app, Zlength_app.
  pose proof (Zlength_nonneg (filter (Z.eqb k) (sublist i (Zlength xs) xs))).
  lia.
Qed.
Lemma card_frequency_app__dp_step : forall xs ys k,
 CardFrequency (xs++ys) k = CardFrequency xs k + CardFrequency ys k.
Proof. intros; unfold CardFrequency; rewrite filter_app, Zlength_app; reflexivity. Qed.
Lemma card_frequency_nonneg__dp_step : forall xs k, 0 <= CardFrequency xs k.
Proof. intros; apply Zlength_nonneg. Qed.
Lemma turtle_moves_length_sum__dp_step : forall xs a b c d,
 TurtleMoves xs a b c d ->
 Zlength xs = a+b+c+d /\ ListLib.sum xs = a+2*b+3*c+4*d.
Proof.
 intros xs. induction xs as [|k xs IH]; intros a b c d [Hall [H1 [H2 [H3 H4]]]].
 - unfold CardFrequency in *; simpl in *; subst; split; reflexivity.
 - inversion Hall as [|? ? Hk Hxs].
   specialize (IH (CardFrequency xs 1) (CardFrequency xs 2)
    (CardFrequency xs 3) (CardFrequency xs 4) ltac:(unfold TurtleMoves; auto)).
   assert (Hcase: k=1 \/ k=2 \/ k=3 \/ k=4) by lia.
   destruct Hcase as [-> | [-> | [-> | ->]]];
   unfold CardFrequency in IH,H1,H2,H3,H4; simpl in H1,H2,H3,H4;
   repeat rewrite Zlength_cons in *;
   unfold ListLib.sum in *; cbn [fold_right] in *; destruct IH; split; lia.
Qed.
Lemma turtle_moves_empty__dp_step : forall xs,
 TurtleMoves xs 0 0 0 0 <-> xs=[].
Proof.
 intros xs; split.
 - intro H; pose proof (turtle_moves_length_sum__dp_step _ _ _ _ _ H).
   destruct xs; auto; rewrite Zlength_cons in H0; pose proof (Zlength_nonneg xs); lia.
 - intros ->; unfold TurtleMoves, CardFrequency; simpl; repeat split; constructor.
Qed.
Lemma turtle_moves_snoc__dp_step : forall xs a b c d k,
 TurtleMoves xs a b c d -> 1<=k<=4 ->
 TurtleMoves (xs++[k]) (a + if k=?1 then 1 else 0)
  (b + if k=?2 then 1 else 0) (c + if k=?3 then 1 else 0)
  (d + if k=?4 then 1 else 0).
Proof.
 intros xs a b c d k [HF [H1 [H2 [H3 H4]]]] Hk.
 unfold TurtleMoves; split; [apply Forall_app; split; auto; constructor; auto; constructor|].
 rewrite !card_frequency_app__dp_step.
 assert (Hcase: k=1 \/ k=2 \/ k=3 \/ k=4) by lia.
 destruct Hcase as [-> | [-> | [-> | ->]]];
 unfold CardFrequency in *; cbn; repeat split; lia.
Qed.
Lemma turtle_moves_last__dp_step : forall xs a b c d,
 TurtleMoves xs a b c d -> xs<>[] ->
 exists ys k, xs=ys++[k] /\ 1<=k<=4 /\
 TurtleMoves ys (a-if k=?1 then 1 else 0)
 (b-if k=?2 then 1 else 0) (c-if k=?3 then 1 else 0)
 (d-if k=?4 then 1 else 0) /\
 (k=1 -> 0<a) /\ (k=2 -> 0<b) /\ (k=3 -> 0<c) /\ (k=4 -> 0<d).
Proof.
 intros xs a b c d Hm Hne.
 destruct (exists_last Hne) as [ys [k Heq]]. subst xs.
 destruct Hm as [HF [H1 [H2 [H3 H4]]]].
 apply Forall_app in HF; destruct HF as [HF HK]; inversion HK as [|? ? Hk Hnil].
 exists ys,k; split; [reflexivity|]; split; [assumption|].
 rewrite !card_frequency_app__dp_step in H1,H2,H3,H4.
 pose proof (card_frequency_nonneg__dp_step ys 1).
 pose proof (card_frequency_nonneg__dp_step ys 2).
 pose proof (card_frequency_nonneg__dp_step ys 3).
 pose proof (card_frequency_nonneg__dp_step ys 4).
 assert (Hcase: k=1 \/ k=2 \/ k=3 \/ k=4) by lia.
 destruct Hcase as [-> | [-> | [-> | ->]]];
 unfold CardFrequency in *; cbn in *;
 (split; [unfold TurtleMoves, CardFrequency; repeat split; auto; lia|repeat split; lia]).
Qed.
Lemma turtle_score_nil__dp_step : forall board,
 TurtleScore board [] = Znth 0 board 0.
Proof. intros; unfold TurtleScore; rewrite Zlength_nil; change (Znth 0 board 0 + 0 = Znth 0 board 0); ring. Qed.
Lemma range_snoc__dp_step : forall h, 0<=h -> Zrange 0 (h+1)=Zrange 0 h++[h].
Proof.
 intros h Hh; unfold Zrange.
 replace (Z.to_nat (h+1-0)) with (Z.to_nat (h-0)+1)%nat by lia.
 rewrite Zrange_aux_app; replace (0+Z.of_nat (Z.to_nat (h-0))) with h by lia.
 reflexivity.
Qed.
Lemma turtle_score_snoc__dp_step : forall board xs k,
 TurtleScore board (xs++[k]) = TurtleScore board xs + Znth (ListLib.sum xs+k) board 0.
Proof.
 intros board xs k; unfold TurtleScore.
 rewrite Zlength_app_cons, range_snoc__dp_step by (pose proof (Zlength_nonneg xs); lia).
 rewrite map_app, ListLib.sum_app.
 assert (Hmap: map (fun i => Znth (ListLib.sum (sublist 0 i (xs++[k]))) board 0)
      (Zrange 0 (Zlength xs+1)) =
    map (fun i => Znth (ListLib.sum (sublist 0 i xs)) board 0)
      (Zrange 0 (Zlength xs+1))).
 { apply map_ext_in; intros i Hi; apply In_Zrange in Hi.
   rewrite sublist_split_app_l by lia; reflexivity. }
 rewrite Hmap.
 cbn [map].
 rewrite sublist_self by (rewrite Zlength_app_cons; lia).
 rewrite ListLib.sum_app; cbn [map].
assert (Hsum: forall z:Z, ListLib.sum [z]=z) by (intro z; change (z+0=z); lia).
rewrite !Hsum; reflexivity.
Qed.
Lemma turtle_optimal_characterization__dp_step : forall board a b c d v,
 TurtleOptimal board a b c d v <->
 (forall xs, TurtleMoves xs a b c d -> TurtleScore board xs <= v) /\
 (exists xs, TurtleMoves xs a b c d /\ TurtleScore board xs=v).
Proof.
 intros; unfold TurtleOptimal, max_value_of_subset, max_object_of_subset.
 split.
 - intros [xs [[Hm Hb] He]]; split; [intros ys Hy; specialize (Hb ys Hy); lia|exists xs; split; assumption].
 - intros [Hb [xs [Hm He]]]; exists xs; split; [split; [exact Hm|intros ys Hy; rewrite He; apply Hb; exact Hy]|exact He].
Qed.
Lemma turtle_optimal_empty__dp_step : forall board,
 TurtleOptimal board 0 0 0 0 (Znth 0 board 0).
Proof.
 intro; apply turtle_optimal_characterization__dp_step; split.
 - intros xs Hx; apply turtle_moves_empty__dp_step in Hx; subst; rewrite turtle_score_nil__dp_step; lia.
 - exists []; split; [apply turtle_moves_empty__dp_step; reflexivity|apply turtle_score_nil__dp_step].
Qed.
Lemma radix_digit_unique__dp_step : forall base x y r s,
 0<base -> 0<=r<base -> 0<=s<base -> x*base+r=y*base+s -> x=y /\ r=s.
Proof. intros; assert (x=y) by nia; split; nia. Qed.
Lemma turtle_encode_injective__dp_step : forall c2 c3 c4 a b c d a' b' c' d',
 0<=b<=c2 -> 0<=b'<=c2 -> 0<=c<=c3 -> 0<=c'<=c3 ->
 0<=d<=c4 -> 0<=d'<=c4 ->
 ((a*(c2+1)+b)*(c3+1)+c)*(c4+1)+d =
 ((a'*(c2+1)+b')*(c3+1)+c')*(c4+1)+d' ->
 a=a' /\ b=b' /\ c=c' /\ d=d'.
Proof.
 intros c2 c3 c4 a b c d a' b' c' d' Hb Hb' Hc Hc' Hd Hd' He.
 destruct (radix_digit_unique__dp_step (c4+1) _ _ d d' ltac:(lia) ltac:(lia) ltac:(lia) He) as [Hcc Hdd].
 destruct (radix_digit_unique__dp_step (c3+1) _ _ c c' ltac:(lia) ltac:(lia) ltac:(lia) Hcc) as [Hbb Hce].
 destruct (radix_digit_unique__dp_step (c2+1) a a' b b' ltac:(lia) ltac:(lia) ltac:(lia) Hbb).
 auto.
Qed.
Lemma turtle_encode_nonneg__dp_step : forall c2 c3 c4 a b c d,
 0<=c2 -> 0<=c3 -> 0<=c4 -> 0<=a -> 0<=b -> 0<=c -> 0<=d ->
 0<=((a*(c2+1)+b)*(c3+1)+c)*(c4+1)+d.
Proof.
 intros; assert (0<=a*(c2+1)+b) by nia.
 assert (0<=(a*(c2+1)+b)*(c3+1)+c) by nia; nia.
Qed.
Lemma turtle_encode_predecessors__dp_step : forall board values n c1 c2 c3 c4 s1 s2 s3 total index a b c d,
 TurtleLayout c1 c2 c3 c4 s1 s2 s3 total ->
 TurtleCoordinates n c1 c2 c3 c4 s1 s2 s3 index a b c d ->
 TurtleTablePrefix board values c1 c2 c3 c4 index ->
 (0<a -> TurtleOptimal board (a-1) b c d (Znth (index-s1) values 0) /\ 0<=Znth (index-s1) values 0) /\
 (0<b -> TurtleOptimal board a (b-1) c d (Znth (index-s2) values 0) /\ 0<=Znth (index-s2) values 0) /\
 (0<c -> TurtleOptimal board a b (c-1) d (Znth (index-s3) values 0) /\ 0<=Znth (index-s3) values 0) /\
 (0<d -> TurtleOptimal board a b c (d-1) (Znth (index-1) values 0) /\ 0<=Znth (index-1) values 0).
Proof.
 intros board values n c1 c2 c3 c4 s1 s2 s3 total index a b c d Hl Hc Hp.
 destruct Hl as [E3 [E2 [E1 [Et [Hs3 [Hs2 [Hs1 Ht]]]]]]].
 destruct Hc as [Da [Db [Dc [Dd [Ei [Ha [Hb [Hc [Hd Hw]]]]]]]]].
 unfold TurtleTablePrefix in Hp.
 split; [|split; [|split]]; intro Hpos.
 - pose proof (Hp (a-1) b c d ltac:(lia) Hb Hc Hd) as H.
   cbn zeta in H.
   replace (((((a-1)*(c2+1)+b)*(c3+1)+c)*(c4+1))+d) with (index-s1) in H by (rewrite Ei,E1,E2,E3; ring).
   specialize (H ltac:(lia)); tauto.
 - pose proof (Hp a (b-1) c d Ha ltac:(lia) Hc Hd) as H.
   cbn zeta in H.
   replace (((((a*(c2+1)+(b-1))*(c3+1)+c)*(c4+1))+d)) with (index-s2) in H by (rewrite Ei,E1,E2,E3; ring).
   specialize (H ltac:(lia)); tauto.
 - pose proof (Hp a b (c-1) d Ha Hb ltac:(lia) Hd) as H.
   cbn zeta in H.
   replace (((((a*(c2+1)+b)*(c3+1)+(c-1))*(c4+1))+d)) with (index-s3) in H by (rewrite Ei,E1,E2,E3; ring).
   specialize (H ltac:(lia)); tauto.
 - pose proof (Hp a b c (d-1) Ha Hb Hc ltac:(lia)) as H.
   cbn zeta in H.
   replace (((((a*(c2+1)+b)*(c3+1)+c)*(c4+1))+(d-1))) with (index-1) in H by (rewrite Ei,E1,E2,E3; ring).
   specialize (H ltac:(lia)); tauto.
Qed.
Lemma turtle_score_snoc_at__dp_step : forall board xs k a b c d,
 TurtleMoves (xs++[k]) a b c d ->
 TurtleScore board (xs++[k]) = TurtleScore board xs + Znth (a+2*b+3*c+4*d) board 0.
Proof.
 intros board xs k a b c d Hm.
 pose proof (turtle_moves_length_sum__dp_step _ _ _ _ _ Hm) as [_ Hs].
 rewrite ListLib.sum_app in Hs; change (ListLib.sum [k]) with (k+0) in Hs.
 rewrite turtle_score_snoc__dp_step.
 replace (ListLib.sum xs+k) with (a+2*b+3*c+4*d) by lia; reflexivity.
Qed.
Lemma turtle_append_attains__dp_step : forall board a b c d k v,
 1<=k<=4 -> TurtleOptimal board
 (a-if k=?1 then 1 else 0) (b-if k=?2 then 1 else 0)
 (c-if k=?3 then 1 else 0) (d-if k=?4 then 1 else 0) v ->
 exists xs, TurtleMoves xs a b c d /\
 TurtleScore board xs = v+Znth (a+2*b+3*c+4*d) board 0.
Proof.
 intros board a b c d k v Hk Ho.
 apply turtle_optimal_characterization__dp_step in Ho.
 destruct Ho as [_ [ys [Hm Hscore]]].
 pose proof (turtle_moves_snoc__dp_step _ _ _ _ _ _ Hm Hk) as Hsnoc.
 replace (a-(if k=?1 then 1 else 0)+(if k=?1 then 1 else 0)) with a in Hsnoc by lia.
 replace (b-(if k=?2 then 1 else 0)+(if k=?2 then 1 else 0)) with b in Hsnoc by lia.
 replace (c-(if k=?3 then 1 else 0)+(if k=?3 then 1 else 0)) with c in Hsnoc by lia.
 replace (d-(if k=?4 then 1 else 0)+(if k=?4 then 1 else 0)) with d in Hsnoc by lia.
 exists (ys++[k]); split; [exact Hsnoc|].
 rewrite (turtle_score_snoc_at__dp_step _ _ _ _ _ _ _ Hsnoc), Hscore; reflexivity.
Qed.
Lemma turtle_optimal_recurrence__dp_step : forall board values n c1 c2 c3 c4 s1 s2 s3 total index a b c d best,
 TurtleLayout c1 c2 c3 c4 s1 s2 s3 total ->
 TurtleCoordinates n c1 c2 c3 c4 s1 s2 s3 index a b c d ->
 TurtleTablePrefix board values c1 c2 c3 c4 index ->
 TurtlePredecessorMaximum values s1 s2 s3 a b c d 4 best ->
 TurtleOptimal board a b c d (best+Znth (a+2*b+3*c+4*d) board 0).
Proof.
 intros board values n c1 c2 c3 c4 s1 s2 s3 total index a b c d best Hl Hco Hp Hmax.
 pose proof (turtle_encode_predecessors__dp_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hco Hp) as [Hpa [Hpb [Hpc Hpd]]].
 destruct Hco as [Da [Db [Dc [Dd [Ei [Ha [Hb [Hc [Hd Hw]]]]]]]]].
 set (v := fun k:Z => Znth (index-(if k=?1 then s1 else if k=?2 then s2 else if k=?3 then s3 else 1)) values 0).
 assert (Hpred: forall k, (k=1 /\ 0<a) \/ (k=2 /\ 0<b) \/ (k=3 /\ 0<c) \/ (k=4 /\ 0<d) ->
  TurtleOptimal board (a-if k=?1 then 1 else 0) (b-if k=?2 then 1 else 0)
   (c-if k=?3 then 1 else 0) (d-if k=?4 then 1 else 0) (v k) /\ 0<=v k).
 { intros k HK; destruct HK as [[-> HK]|[[-> HK]|[[-> HK]|[-> HK]]]];
   unfold v; cbn; rewrite !Z.sub_0_r; auto. }
 unfold TurtlePredecessorMaximum in Hmax; cbn zeta in Hmax; rewrite <- Ei in Hmax.
 unfold max_value_of_subset, max_object_of_subset in Hmax.
 destruct Hmax as [kind [[Hkind Hupper] Heq]].
 rewrite Heq in Hupper.
 assert (Hbest: forall k, (k=1 /\ 0<a) \/ (k=2 /\ 0<b) \/ (k=3 /\ 0<c) \/ (k=4 /\ 0<d) -> v k<=best).
 { intros k HK; destruct HK as [[-> HK]|[[-> HK]|[[-> HK]|[-> HK]]]]; unfold v; cbn.
   - specialize (Hupper 1 ltac:(right; left; repeat split; lia)); cbn in Hupper; exact Hupper.
   - specialize (Hupper 2 ltac:(right; right; left; repeat split; lia)); cbn in Hupper; exact Hupper.
   - specialize (Hupper 3 ltac:(right; right; right; left; repeat split; lia)); cbn in Hupper; exact Hupper.
   - specialize (Hupper 4 ltac:(right; right; right; right; repeat split; lia)); cbn in Hupper; exact Hupper. }
 destruct (Z.eq_dec (a+b+c+d) 0) as [Hz|Hnz].
 - assert (a=0 /\ b=0 /\ c=0 /\ d=0) as [-> [-> [-> ->]]] by lia.
   assert (kind=0) by (destruct Hkind as [?|[[? [? ?]]|[[? [? ?]]|[[? [? ?]]|[? [? ?]]]]]]; lia).
   subst kind; cbn in Heq; subst best; cbn; apply turtle_optimal_empty__dp_step.
 - assert (Hsome: exists k, (k=1 /\ 0<a) \/ (k=2 /\ 0<b) \/ (k=3 /\ 0<c) \/ (k=4 /\ 0<d)).
   { destruct (Z_lt_dec 0 a); [exists 1; tauto|].
     destruct (Z_lt_dec 0 b); [exists 2; tauto|].
     destruct (Z_lt_dec 0 c); [exists 3; tauto|].
     exists 4; right; right; right; split; lia. }
   assert (Hatt: exists k, ((k=1 /\ 0<a) \/ (k=2 /\ 0<b) \/ (k=3 /\ 0<c) \/ (k=4 /\ 0<d)) /\ v k=best).
   { destruct Hkind as [H0|[[H1 [Hs Hpos]]|[[H2 [Hs Hpos]]|[[H3 [Hs Hpos]]|[H4 [Hs Hpos]]]]]].
     - subst kind; cbn in Heq; destruct Hsome as [k HK]; exists k; split; [exact HK|].
       pose proof (Hbest k HK); destruct (Hpred k HK) as [_ Hnonneg]; lia.
     - subst kind; exists 1; split; [tauto|exact Heq].
     - subst kind; exists 2; split; [tauto|exact Heq].
     - subst kind; exists 3; split; [tauto|exact Heq].
     - subst kind; exists 4; split; [tauto|exact Heq]. }
   apply turtle_optimal_characterization__dp_step; split.
   + intros xs Hm.
     assert (Hne: xs<>[]).
     { intro E; subst xs; pose proof (turtle_moves_length_sum__dp_step _ _ _ _ _ Hm) as [Hlen _]; rewrite Zlength_nil in Hlen; lia. }
     destruct (turtle_moves_last__dp_step _ _ _ _ _ Hm Hne)
       as [ys [k [Ex [Hk [Hy [H1 [H2 [H3 H4]]]]]]]].
     assert (HK: (k=1 /\ 0<a) \/ (k=2 /\ 0<b) \/ (k=3 /\ 0<c) \/ (k=4 /\ 0<d)).
     { assert (k=1 \/ k=2 \/ k=3 \/ k=4) by lia; destruct H as [-> | [-> | [-> | ->]]]; tauto. }
     destruct (Hpred k HK) as [Ho _]; apply turtle_optimal_characterization__dp_step in Ho.
     destruct Ho as [Hu _]; specialize (Hu ys Hy); pose proof (Hbest k HK).
     subst xs; rewrite (turtle_score_snoc_at__dp_step _ _ _ _ _ _ _ Hm); lia.
   + destruct Hatt as [k [HK He]].
     destruct (Hpred k HK) as [Ho _].
     assert (1<=k<=4) by (destruct HK as [[? ?]|[[? ?]|[[? ?]|[? ?]]]]; lia).
     destruct (turtle_append_attains__dp_step _ _ _ _ _ _ _ H Ho) as [xs [Hm Hs]].
     exists xs; split; [exact Hm|lia].
Qed.
Lemma turtle_prefix_update__dp_step : forall board values n c1 c2 c3 c4 s1 s2 s3 total index a b c d best retval,
 TurtleLayout c1 c2 c3 c4 s1 s2 s3 total ->
 TurtleCoordinates n c1 c2 c3 c4 s1 s2 s3 index a b c d ->
 TurtleTablePrefix board values c1 c2 c3 c4 index ->
 TurtlePredecessorMaximum values s1 s2 s3 a b c d 4 best ->
 0<=index<total -> Zlength (replace_Znth index retval values)=total ->
 retval=best+Znth (a+2*b+3*c+4*d) board 0 ->
 0<=retval<=100*(a+b+c+d+1) ->
 TurtleTablePrefix board (replace_Znth index retval values) c1 c2 c3 c4 (index+1).
Proof.
 intros board values n c1 c2 c3 c4 s1 s2 s3 total index a b c d best retval Hl Hco Hp Hmax Hi Hlen Hr Hbound.
 pose proof (turtle_optimal_recurrence__dp_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hl Hco Hp Hmax) as Hopt.
 rewrite Zlength_replace_Znth in Hlen.
 destruct Hl as [E3 [E2 [E1 [Et Hstrides]]]].
 destruct Hco as [Da [Db [Dc [Dd [Ei [Ha [Hb [Hc [Hd Hw]]]]]]]]].
 assert (Eencode: ((a*(c2+1)+b)*(c3+1)+c)*(c4+1)+d=index) by (rewrite Ei,E1,E2,E3; ring).
 unfold TurtleTablePrefix in *.
 intros aa bb cc dd Haa Hbb Hcc Hdd; cbn zeta.
 set (j:=((aa*(c2+1)+bb)*(c3+1)+cc)*(c4+1)+dd).
 intro Hj.
 assert (Hj0: 0<=j) by (unfold j; apply turtle_encode_nonneg__dp_step; lia).
 destruct (Z_lt_dec j index) as [Hlt|Hge].
 - rewrite Znth_replace_Znth_Diff by lia.
   apply Hp; assumption.
 - assert (Ej: j=index) by lia.
   assert (Etup: aa=a /\ bb=b /\ cc=c /\ dd=d).
   { apply (turtle_encode_injective__dp_step c2 c3 c4 aa bb cc dd a b c d); try assumption.
     change (j=((a*(c2+1)+b)*(c3+1)+c)*(c4+1)+d); rewrite Eencode; exact Ej. }
   rewrite Ej, Znth_replace_Znth_Same by lia.
   destruct Etup as [-> [-> [-> ->]]].
   split; [rewrite Hr; exact Hopt|exact Hbound].
Qed.
Lemma turtle_mixed_radix_decode__mixed_radix :
  forall board n c1 c2 c3 c4 s1 s2 s3 total i,
  TurtleInstance board n c1 c2 c3 c4 ->
  TurtleLayout c1 c2 c3 c4 s1 s2 s3 total ->
  0 <= i < total ->
  TurtleCoordinates n c1 c2 c3 c4 s1 s2 s3 i
    (Z.quot i s1) (Z.rem (Z.quot i s2) (c2+1))
    (Z.rem (Z.quot i s3) (c3+1)) (Z.rem i s3).
Proof.
  intros board n c1 c2 c3 c4 s1 s2 s3 total i HI HL Hi.
  unfold TurtleInstance in HI.
  destruct HI as [Hn [H1 [H2 [H3 [H4 [Hsum [Hweight Hboard]]]]]]].
  unfold TurtleLayout in HL.
  destruct HL as [E3 [E2 [E1 [Et [S3 [S2 [S1 St]]]]]]].
  unfold TurtleCoordinates.
  rewrite !Z.quot_div_nonneg by lia.
  assert (Q2 : 0 <= i / s2) by (apply Z.div_pos; lia).
  assert (Q3 : 0 <= i / s3) by (apply Z.div_pos; lia).
  rewrite !Z.rem_mod_nonneg by lia.
  assert (A : 0 <= i / s1 <= c1).
  { split; [apply Z.div_pos; lia|].
    assert (i / s1 < c1+1).
    { apply Z.div_lt_upper_bound; [lia|]. rewrite Z.mul_comm, <- Et. lia. }
    lia. }
  pose proof (Z.mod_pos_bound (i / s2) (c2+1) ltac:(lia)) as B.
  pose proof (Z.mod_pos_bound (i / s3) (c3+1) ltac:(lia)) as C.
  pose proof (Z.mod_pos_bound i s3 ltac:(lia)) as D.
  assert (Ediv2 : i / s2 / (c2+1) = i / s1).
  { rewrite Z.div_div by lia. replace (s2*(c2+1)) with s1 by (rewrite E1; ring). reflexivity. }
  assert (Ediv3 : i / s3 / (c3+1) = i / s2).
  { rewrite Z.div_div by lia. replace (s3*(c3+1)) with s2 by (rewrite E2; ring). reflexivity. }
  pose proof (Z.div_mod (i / s2) (c2+1) ltac:(lia)) as R2.
  pose proof (Z.div_mod (i / s3) (c3+1) ltac:(lia)) as R3.
  pose proof (Z.div_mod i s3 ltac:(lia)) as R4.
  rewrite Ediv2 in R2. rewrite Ediv3 in R3.
  rewrite R3, R2 in R4.
  assert (Eencode : i = (i/s1)*s1 + ((i/s2) mod (c2+1))*s2 +
    ((i/s3) mod (c3+1))*s3 + i mod s3).
  { transitivity (s3 * ((c3+1) * ((c2+1)*(i/s1) + (i/s2) mod (c2+1)) +
      (i/s3) mod (c3+1)) + i mod s3).
    - exact R4.
    - rewrite E1, E2. ring. }
  repeat split; try reflexivity; lia.
Qed.
Lemma turtle_predecessor_bounds__mixed_radix :
  forall board values n c1 c2 c3 c4 s1 s2 s3 total i a b c d,
  TurtleLayout c1 c2 c3 c4 s1 s2 s3 total ->
  TurtleCoordinates n c1 c2 c3 c4 s1 s2 s3 i a b c d ->
  TurtleTablePrefix board values c1 c2 c3 c4 i ->
  TurtlePredecessorsBounded values i s1 s2 s3 a b c d.
Proof.
  intros board values n c1 c2 c3 c4 s1 s2 s3 total i a b c d HL HC HP.
  unfold TurtleLayout in HL.
  destruct HL as [E3 [E2 [E1 [Et [S3 [S2 [S1 St]]]]]]].
  unfold TurtleCoordinates in HC.
  destruct HC as [Ea [Eb [Ec [Ed [Ei [Ha [Hb [Hc [Hd Hpos]]]]]]]]].
  unfold TurtlePredecessorsBounded.
  assert (Na : 0 <= a*s1) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Nb : 0 <= b*s2) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Nc : 0 <= c*s3) by (apply Z.mul_nonneg_nonneg; lia).
  split; [|split; [|split]]; intros Hpositive; split.
  - assert (s1 <= a*s1) by (clear - Hpositive S1; nia). lia.
  - assert (He : (((a-1)*(c2+1)+b)*(c3+1)+c)*(c4+1)+d = i-s1).
    { rewrite Ei, E1, E2, E3. ring. }
    specialize (HP (a-1) b c d ltac:(lia) Hb Hc Hd).
    cbv zeta in HP. rewrite He in HP.
    specialize (HP ltac:(lia)). destruct HP as [_ Hbound]. lia.
  - assert (s2 <= b*s2) by (clear - Hpositive S2; nia). lia.
  - assert (He : ((a*(c2+1)+(b-1))*(c3+1)+c)*(c4+1)+d = i-s2).
    { rewrite Ei, E1, E2, E3. ring. }
    specialize (HP a (b-1) c d Ha ltac:(lia) Hc Hd).
    cbv zeta in HP. rewrite He in HP.
    specialize (HP ltac:(lia)). destruct HP as [_ Hbound]. lia.
  - assert (s3 <= c*s3) by (clear - Hpositive S3; nia). lia.
  - assert (He : ((a*(c2+1)+b)*(c3+1)+(c-1))*(c4+1)+d = i-s3).
    { rewrite Ei, E1, E2, E3. ring. }
    specialize (HP a b (c-1) d Ha Hb ltac:(lia) Hd).
    cbv zeta in HP. rewrite He in HP.
    specialize (HP ltac:(lia)). destruct HP as [_ Hbound]. lia.
  - lia.
  - assert (He : ((a*(c2+1)+b)*(c3+1)+c)*(c4+1)+(d-1) = i-1).
    { rewrite Ei, E1, E2, E3. ring. }
    specialize (HP a b c (d-1) Ha Hb Hc ltac:(lia)).
    cbv zeta in HP. rewrite He in HP.
    specialize (HP ltac:(lia)). destruct HP as [_ Hbound]. lia.
Qed.
Lemma turtle_candidate_maximum__cell_returns_a :
  forall (values : list Z) s1 s2 s3 a b c d index x1 x2 x3 x4,
  0 <= a -> 0 <= b -> 0 <= c -> 0 <= d ->
  index = a*s1+b*s2+c*s3+d ->
  (0 < a -> x1 = Znth (index-s1) values 0) -> (a=0 -> x1=0) ->
  (0 < b -> x2 = Znth (index-s2) values 0) -> (b=0 -> x2=0) ->
  (0 < c -> x3 = Znth (index-s3) values 0) -> (c=0 -> x3=0) ->
  (0 < d -> x4 = Znth (index-1) values 0) -> (d=0 -> x4=0) ->
  TurtlePredecessorMaximum values s1 s2 s3 a b c d 4
    (Z.max (Z.max (Z.max (Z.max 0 x1) x2) x3) x4).
Proof.
  intros values s1 s2 s3 a b c d index x1 x2 x3 x4
    Ha Hb Hc Hd Hi H1 H10 H2 H20 H3 H30 H4 H40.
  unfold TurtlePredecessorMaximum. cbn zeta. rewrite <- Hi.
  set (C := fun k : Z => k=0 \/ (k=1 /\ 1<=4 /\ 0<a) \/
    (k=2 /\ 2<=4 /\ 0<b) \/ (k=3 /\ 3<=4 /\ 0<c) \/
    (k=4 /\ 4<=4 /\ 0<d)).
  set (F := fun k : Z => if Z.eqb k 0 then 0 else
    Znth (index-(if Z.eqb k 1 then s1 else if Z.eqb k 2 then s2
      else if Z.eqb k 3 then s3 else 1)) values 0).
  set (M := Z.max (Z.max (Z.max (Z.max 0 x1) x2) x3) x4).
  change (exists k, (C k /\ forall j, C j -> F j <= F k) /\ F k=M).
  assert (Hcan0 : exists k, C k /\ F k=0).
  { exists 0. unfold C,F. simpl. auto. }
  assert (Hcan1 : exists k, C k /\ F k=x1).
  { destruct (Z.eq_dec a 0) as [E|E].
    - rewrite (H10 E). exact Hcan0.
    - exists 1. unfold C,F. simpl. split; [right; left; lia|symmetry; apply H1; lia]. }
  assert (Hcan2 : exists k, C k /\ F k=x2).
  { destruct (Z.eq_dec b 0) as [E|E].
    - rewrite (H20 E). exact Hcan0.
    - exists 2. unfold C,F. simpl. split; [right; right; left; lia|symmetry; apply H2; lia]. }
  assert (Hcan3 : exists k, C k /\ F k=x3).
  { destruct (Z.eq_dec c 0) as [E|E].
    - rewrite (H30 E). exact Hcan0.
    - exists 3. unfold C,F. simpl. split; [right; right; right; left; lia|symmetry; apply H3; lia]. }
  assert (Hcan4 : exists k, C k /\ F k=x4).
  { destruct (Z.eq_dec d 0) as [E|E].
    - rewrite (H40 E). exact Hcan0.
    - exists 4. unfold C,F. simpl. split; [right; right; right; right; lia|symmetry; apply H4; lia]. }
  pose proof (Z.le_max_l 0 x1). pose proof (Z.le_max_r 0 x1).
  pose proof (Z.le_max_l (Z.max 0 x1) x2).
  pose proof (Z.le_max_r (Z.max 0 x1) x2).
  pose proof (Z.le_max_l (Z.max (Z.max 0 x1) x2) x3).
  pose proof (Z.le_max_r (Z.max (Z.max 0 x1) x2) x3).
  pose proof (Z.le_max_l (Z.max (Z.max (Z.max 0 x1) x2) x3) x4).
  pose proof (Z.le_max_r (Z.max (Z.max (Z.max 0 x1) x2) x3) x4).
  assert (HU : forall j, C j -> F j<=M).
  { intros j Hj. unfold C in Hj. unfold F.
    destruct Hj as [->|[[-> [_ Hj]]|[[-> [_ Hj]]|[[-> [_ Hj]]|[-> [_ Hj]]]]]];
      simpl; unfold M; try rewrite <- H1 by exact Hj;
      try rewrite <- H2 by exact Hj; try rewrite <- H3 by exact Hj;
      try rewrite <- H4 by exact Hj; lia. }
  assert (HM : M=0 \/ M=x1 \/ M=x2 \/ M=x3 \/ M=x4).
  { unfold M.
    destruct (Z.max_spec 0 x1) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max 0 x1) x2) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max 0 x1) x2) x3) as [[? ?]|[? ?]];
    destruct (Z.max_spec (Z.max (Z.max (Z.max 0 x1) x2) x3) x4) as [[? ?]|[? ?]];
    intuition lia. }
  destruct HM as [E|[E|[E|[E|E]]]];
    [destruct Hcan0 as [k [Hk Ek]]|destruct Hcan1 as [k [Hk Ek]]|
     destruct Hcan2 as [k [Hk Ek]]|destruct Hcan3 as [k [Hk Ek]]|
     destruct Hcan4 as [k [Hk Ek]]].
  all:
    exists k; split; [split; [exact Hk|intros j Hj; rewrite Ek, <- E; apply HU; exact Hj]|lia].
Qed.
Lemma turtle_candidate_bound__cell_returns_a :
  forall (values : list Z) s1 s2 s3 a b c d index x1 x2 x3 x4 score,
  TurtleCellShape s1 s2 s3 a b c d ->
  TurtlePredecessorsBounded values index s1 s2 s3 a b c d ->
  (0 < a -> x1 = Znth (index-s1) values 0) -> (a=0 -> x1=0) ->
  (0 < b -> x2 = Znth (index-s2) values 0) -> (b=0 -> x2=0) ->
  (0 < c -> x3 = Znth (index-s3) values 0) -> (c=0 -> x3=0) ->
  (0 < d -> x4 = Znth (index-1) values 0) -> (d=0 -> x4=0) ->
  0 <= score <= 100 ->
  0 <= Z.max (Z.max (Z.max (Z.max 0 x1) x2) x3) x4 + score <=
    100*(a+b+c+d+1).
Proof.
  intros values s1 s2 s3 a b c d index x1 x2 x3 x4 score
    HS HP H1 H10 H2 H20 H3 H30 H4 H40 Hscore.
  unfold TurtleCellShape in HS. destruct HS as [? [? [? [Ha [Hb [Hc [Hd ?]]]]]]].
  unfold TurtlePredecessorsBounded in HP. destruct HP as [P1 [P2 [P3 P4]]].
  assert (B1 : 0<=x1<=100*(a+b+c+d)).
  { destruct (Z.eq_dec a 0) as [E|E]; [rewrite (H10 E); lia|rewrite H1 by lia; specialize (P1 ltac:(lia)); lia]. }
  assert (B2 : 0<=x2<=100*(a+b+c+d)).
  { destruct (Z.eq_dec b 0) as [E|E]; [rewrite (H20 E); lia|rewrite H2 by lia; specialize (P2 ltac:(lia)); lia]. }
  assert (B3 : 0<=x3<=100*(a+b+c+d)).
  { destruct (Z.eq_dec c 0) as [E|E]; [rewrite (H30 E); lia|rewrite H3 by lia; specialize (P3 ltac:(lia)); lia]. }
  assert (B4 : 0<=x4<=100*(a+b+c+d)).
  { destruct (Z.eq_dec d 0) as [E|E]; [rewrite (H40 E); lia|rewrite H4 by lia; specialize (P4 ltac:(lia)); lia]. }
  assert (BU : Z.max (Z.max (Z.max (Z.max 0 x1) x2) x3) x4 <=100*(a+b+c+d)).
  { repeat apply Z.max_lub; lia. }
  pose proof (Z.le_max_r (Z.max (Z.max (Z.max 0 x1) x2) x3) x4). lia.
Qed.
Lemma turtle_candidate_maximum__cell_returns_b :
  forall values s1 s2 s3 a b c d index x1 x2 x3 x4,
  0 <= a -> 0 <= b -> 0 <= c -> 0 <= d ->
  index = a*s1+b*s2+c*s3+d ->
  (0 < a -> x1 = Znth (index-s1) values 0) -> (a = 0 -> x1 = 0) ->
  (0 < b -> x2 = Znth (index-s2) values 0) -> (b = 0 -> x2 = 0) ->
  (0 < c -> x3 = Znth (index-s3) values 0) -> (c = 0 -> x3 = 0) ->
  (0 < d -> x4 = Znth (index-1) values 0) -> (d = 0 -> x4 = 0) ->
  TurtlePredecessorMaximum values s1 s2 s3 a b c d 4
    (Z.max (Z.max (Z.max (Z.max 0 x1) x2) x3) x4).
Proof.
  intros values s1 s2 s3 a b c d index x1 x2 x3 x4
    Ha Hb Hc Hd Hi H1 H10 H2 H20 H3 H30 H4 H40.
  subst index.
  set (m1 := Z.max 0 x1).
  set (m2 := Z.max m1 x2).
  set (m3 := Z.max m2 x3).
  set (m4 := Z.max m3 x4).
  assert (HU : 0 <= m4 /\ x1 <= m4 /\ x2 <= m4 /\ x3 <= m4 /\ x4 <= m4).
  { pose proof (Z.le_max_l 0 x1); pose proof (Z.le_max_r 0 x1).
    pose proof (Z.le_max_l m1 x2); pose proof (Z.le_max_r m1 x2).
    pose proof (Z.le_max_l m2 x3); pose proof (Z.le_max_r m2 x3).
    pose proof (Z.le_max_l m3 x4); pose proof (Z.le_max_r m3 x4).
    unfold m4, m3, m2, m1 in *. lia. }
  assert (HE : m4 = 0 \/ m4 = x1 \/ m4 = x2 \/ m4 = x3 \/ m4 = x4).
  { unfold m4, m3, m2, m1.
    repeat match goal with |- context [Z.max ?u ?v] =>
      let E := fresh "Emax" in destruct (Z.max_dec u v) as [E|E]; rewrite E end; intuition congruence. }
  unfold TurtlePredecessorMaximum, max_value_of_subset, max_object_of_subset.
  fold m1 m2 m3 m4.
  assert (HB : forall k : Z,
    (k = 0 \/ (k = 1 /\ 1 <= 4 /\ 0 < a) \/
      (k = 2 /\ 2 <= 4 /\ 0 < b) \/
      (k = 3 /\ 3 <= 4 /\ 0 < c) \/
      (k = 4 /\ 4 <= 4 /\ 0 < d)) ->
    (if Z.eqb k 0 then 0 else
      Znth (a*s1+b*s2+c*s3+d -
        (if Z.eqb k 1 then s1 else if Z.eqb k 2 then s2 else
          if Z.eqb k 3 then s3 else 1)) values 0) <= m4).
  { intros k [->|[(-> & _ & Hpa)|[(-> & _ & Hpb)|[(-> & _ & Hpc)|(-> & _ & Hpd)]]]];
      cbn; [lia|rewrite <- (H1 Hpa)|rewrite <- (H2 Hpb)|rewrite <- (H3 Hpc)|rewrite <- (H4 Hpd)]; lia. }
  destruct HE as [HE|[HE|[HE|[HE|HE]]]].
  - exists 0. split; [split; [left; reflexivity|intros k HK; specialize (HB k HK); cbn; lia]|cbn; lia].
  - destruct (Z.eq_dec a 0) as [Hz|Hz].
    + specialize (H10 Hz). exists 0. split; [split; [left; reflexivity|intros k HK; specialize (HB k HK); cbn; lia]|cbn; lia].
    + exists 1. split; [split; [right; left; repeat split; lia|intros k HK; specialize (HB k HK); cbn; rewrite <- H1 by lia; lia]|cbn; rewrite <- H1 by lia; lia].
  - destruct (Z.eq_dec b 0) as [Hz|Hz].
    + specialize (H20 Hz). exists 0. split; [split; [left; reflexivity|intros k HK; specialize (HB k HK); cbn; lia]|cbn; lia].
    + exists 2. split; [split; [right; right; left; repeat split; lia|intros k HK; specialize (HB k HK); cbn; rewrite <- H2 by lia; lia]|cbn; rewrite <- H2 by lia; lia].
  - destruct (Z.eq_dec c 0) as [Hz|Hz].
    + specialize (H30 Hz). exists 0. split; [split; [left; reflexivity|intros k HK; specialize (HB k HK); cbn; lia]|cbn; lia].
    + exists 3. split; [split; [right; right; right; left; repeat split; lia|intros k HK; specialize (HB k HK); cbn; rewrite <- H3 by lia; lia]|cbn; rewrite <- H3 by lia; lia].
  - destruct (Z.eq_dec d 0) as [Hz|Hz].
    + specialize (H40 Hz). exists 0. split; [split; [left; reflexivity|intros k HK; specialize (HB k HK); cbn; lia]|cbn; lia].
    + exists 4. split; [split; [right; right; right; right; repeat split; lia|intros k HK; specialize (HB k HK); cbn; rewrite <- H4 by lia; lia]|cbn; rewrite <- H4 by lia; lia].
Qed.
Lemma turtle_candidate_bound__cell_returns_b :
  forall values s1 s2 s3 a b c d index x1 x2 x3 x4 score,
  TurtleCellShape s1 s2 s3 a b c d ->
  TurtlePredecessorsBounded values index s1 s2 s3 a b c d ->
  (0 < a -> x1 = Znth (index-s1) values 0) -> (a = 0 -> x1 = 0) ->
  (0 < b -> x2 = Znth (index-s2) values 0) -> (b = 0 -> x2 = 0) ->
  (0 < c -> x3 = Znth (index-s3) values 0) -> (c = 0 -> x3 = 0) ->
  (0 < d -> x4 = Znth (index-1) values 0) -> (d = 0 -> x4 = 0) ->
  0 <= score <= 100 ->
  0 <= Z.max (Z.max (Z.max (Z.max 0 x1) x2) x3) x4 + score <=
    100*(a+b+c+d+1).
Proof.
  intros values s1 s2 s3 a b c d index x1 x2 x3 x4 score
    HS HP H1 H10 H2 H20 H3 H30 H4 H40 Hscore.
  unfold TurtleCellShape in HS.
  unfold TurtlePredecessorsBounded in HP.
  destruct HP as (HP1 & HP2 & HP3 & HP4).
  assert (B1 : 0 <= x1 <= 100*(a+b+c+d)).
  { destruct (Z.eq_dec a 0); [rewrite H10 by auto|rewrite H1 by lia; specialize (HP1 ltac:(lia))]; tauto || lia. }
  assert (B2 : 0 <= x2 <= 100*(a+b+c+d)).
  { destruct (Z.eq_dec b 0); [rewrite H20 by auto|rewrite H2 by lia; specialize (HP2 ltac:(lia))]; tauto || lia. }
  assert (B3 : 0 <= x3 <= 100*(a+b+c+d)).
  { destruct (Z.eq_dec c 0); [rewrite H30 by auto|rewrite H3 by lia; specialize (HP3 ltac:(lia))]; tauto || lia. }
  assert (B4 : 0 <= x4 <= 100*(a+b+c+d)).
  { destruct (Z.eq_dec d 0); [rewrite H40 by auto|rewrite H4 by lia; specialize (HP4 ltac:(lia))]; tauto || lia. }
  repeat match goal with |- context [Z.max ?u ?v] =>
    let E := fresh "Emax" in destruct (Z.max_dec u v) as [E|E]; rewrite E end; lia.
Qed.
Lemma turtle_five_maximum__cell_returns_c
    (P : Z -> Prop) (f : Z -> Z) x1 x2 x3 x4 :
  (exists k, P k /\ f k = 0) ->
  (exists k, P k /\ f k = x1) ->
  (exists k, P k /\ f k = x2) ->
  (exists k, P k /\ f k = x3) ->
  (exists k, P k /\ f k = x4) ->
  (forall k, P k -> f k = 0 \/ f k = x1 \/ f k = x2 \/ f k = x3 \/ f k = x4) ->
  max_value_of_subset Z.le P f
    (Z.max (Z.max (Z.max (Z.max 0 x1) x2) x3) x4).
Proof.
  intros H0 H1 H2 H3 H4 Hall.
  set (m := Z.max (Z.max (Z.max (Z.max 0 x1) x2) x3) x4).
  assert (Hm : 0 <= m /\ x1 <= m /\ x2 <= m /\ x3 <= m /\ x4 <= m).
  { pose proof (Z.le_max_l 0 x1). pose proof (Z.le_max_r 0 x1).
    pose proof (Z.le_max_l (Z.max 0 x1) x2). pose proof (Z.le_max_r (Z.max 0 x1) x2).
    pose proof (Z.le_max_l (Z.max (Z.max 0 x1) x2) x3).
    pose proof (Z.le_max_r (Z.max (Z.max 0 x1) x2) x3).
    pose proof (Z.le_max_l (Z.max (Z.max (Z.max 0 x1) x2) x3) x4).
    pose proof (Z.le_max_r (Z.max (Z.max (Z.max 0 x1) x2) x3) x4).
    unfold m; lia. }
  assert (Heq : m = 0 \/ m = x1 \/ m = x2 \/ m = x3 \/ m = x4).
  { unfold m. repeat destruct Z.max_spec as [[? ?]|[? ?]]; lia. }
  assert (Hex : exists k, P k /\ f k = m).
  { destruct Heq as [-> | [-> | [-> | [-> | ->]]]]; assumption. }
  destruct Hex as [k [Hk Hfk]].
  exists k. split; [split; [exact Hk|]|exact Hfk].
  intros j Hj. specialize (Hall j Hj).
  destruct Hall as [-> | [-> | [-> | [-> | ->]]]]; lia.
Qed.
Lemma turtle_candidate_maximum__cell_returns_c
    values s1 s2 s3 a b c d index x1 x2 x3 x4 :
  0 <= a -> 0 <= b -> 0 <= c -> 0 <= d ->
  index = a*s1+b*s2+c*s3+d ->
  (0 < a -> x1 = Znth (index-s1) values 0) -> (a=0 -> x1=0) ->
  (0 < b -> x2 = Znth (index-s2) values 0) -> (b=0 -> x2=0) ->
  (0 < c -> x3 = Znth (index-s3) values 0) -> (c=0 -> x3=0) ->
  (0 < d -> x4 = Znth (index-1) values 0) -> (d=0 -> x4=0) ->
  TurtlePredecessorMaximum values s1 s2 s3 a b c d 4
    (Z.max (Z.max (Z.max (Z.max 0 x1) x2) x3) x4).
Proof.
  intros Ha Hb Hc Hd Hi H1 H10 H2 H20 H3 H30 H4 H40.
  unfold TurtlePredecessorMaximum. rewrite <- Hi.
  apply turtle_five_maximum__cell_returns_c.
  - exists 0. cbn. split; [tauto | symmetry; auto].
  - destruct (Z.eq_dec a 0) as [Hz|Hz].
    + exists 0. cbn. split; [tauto | symmetry; auto].
    + exists 1. cbn. split; [lia|symmetry; apply H1; lia].
  - destruct (Z.eq_dec b 0) as [Hz|Hz].
    + exists 0. cbn. split; [tauto | symmetry; auto].
    + exists 2. cbn. split; [lia|symmetry; apply H2; lia].
  - destruct (Z.eq_dec c 0) as [Hz|Hz].
    + exists 0. cbn. split; [tauto | symmetry; auto].
    + exists 3. cbn. split; [lia|symmetry; apply H3; lia].
  - destruct (Z.eq_dec d 0) as [Hz|Hz].
    + exists 0. cbn. split; [tauto | symmetry; auto].
    + exists 4. cbn. split; [lia|symmetry; apply H4; lia].
  - intros k [->|[[-> [_ Hpos]]|[[-> [_ Hpos]]|[[-> [_ Hpos]]|[-> [_ Hpos]]]]]];
      cbn; firstorder congruence.
Qed.
Lemma turtle_candidate_bound__cell_returns_c
    values s1 s2 s3 a b c d index x1 x2 x3 x4 score :
  TurtleCellShape s1 s2 s3 a b c d ->
  TurtlePredecessorsBounded values index s1 s2 s3 a b c d ->
  (0 < a -> x1 = Znth (index-s1) values 0) -> (a=0 -> x1=0) ->
  (0 < b -> x2 = Znth (index-s2) values 0) -> (b=0 -> x2=0) ->
  (0 < c -> x3 = Znth (index-s3) values 0) -> (c=0 -> x3=0) ->
  (0 < d -> x4 = Znth (index-1) values 0) -> (d=0 -> x4=0) ->
  0 <= score <= 100 ->
  0 <= Z.max (Z.max (Z.max (Z.max 0 x1) x2) x3) x4 + score <=
    100*(a+b+c+d+1).
Proof.
  unfold TurtleCellShape, TurtlePredecessorsBounded.
  intros Hshape [Ha [Hb [Hc Hd]]] H1 H10 H2 H20 H3 H30 H4 H40 Hscore.
  assert (Hxa : 0 <= x1 <= 100*(a+b+c+d)).
  { destruct (Z.eq_dec a 0); [rewrite H10 by assumption; lia|].
    rewrite H1 by lia. specialize (Ha ltac:(lia)). tauto. }
  assert (Hxb : 0 <= x2 <= 100*(a+b+c+d)).
  { destruct (Z.eq_dec b 0); [rewrite H20 by assumption; lia|].
    rewrite H2 by lia. specialize (Hb ltac:(lia)). tauto. }
  assert (Hxc : 0 <= x3 <= 100*(a+b+c+d)).
  { destruct (Z.eq_dec c 0); [rewrite H30 by assumption; lia|].
    rewrite H3 by lia. specialize (Hc ltac:(lia)). tauto. }
  assert (Hxd : 0 <= x4 <= 100*(a+b+c+d)).
  { destruct (Z.eq_dec d 0); [rewrite H40 by assumption; lia|].
    rewrite H4 by lia. specialize (Hd ltac:(lia)). tauto. }
  repeat destruct Z.max_spec as [[? ?]|[? ?]]; lia.
Qed.
Lemma turtle_layout_bounds__layout_initialization :
  forall board n c1 c2 c3 c4,
  TurtleInstance board n c1 c2 c3 c4 ->
  1 <= c1+1 <= 41 /\ 1 <= c2+1 <= 41 /\
  1 <= c3+1 <= 41 /\ 1 <= c4+1 <= 41 /\
  1 <= (c3+1)*(c4+1) <= 1681 /\
  1 <= (c2+1)*((c3+1)*(c4+1)) <= 68921 /\
  1 <= (c1+1)*((c2+1)*((c3+1)*(c4+1))) <= 2825761.
Proof.
  intros board n c1 c2 c3 c4 H.
  unfold TurtleInstance in H.
  destruct H as (Hn & H1 & H2 & H3 & H4 & Hrest).
  assert (B1 : 1 <= c1+1 <= 41) by lia.
  assert (B2 : 1 <= c2+1 <= 41) by lia.
  assert (B3 : 1 <= c3+1 <= 41) by lia.
  assert (B4 : 1 <= c4+1 <= 41) by lia.
  assert (B34 : 1 <= (c3+1)*(c4+1) <= 1681) by nia.
  assert (B234 : 1 <= (c2+1)*((c3+1)*(c4+1)) <= 68921) by nia.
  assert (B1234 : 1 <= (c1+1)*((c2+1)*((c3+1)*(c4+1))) <= 2825761) by nia.
  tauto.
Qed.
