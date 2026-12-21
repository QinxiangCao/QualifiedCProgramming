From Stdlib Require Import ZArith List Sorting.Permutation.
From AUXLib Require Export ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(* Symbolic capacities keep array tactics from evaluating enormous constants. *)
Definition BallLogCapacity : Z := 820000.

(* The input supplies full stacks on poles 1..n and an empty pole n+1.
   Height is workspace, so its entry contents are ignored on precisely
   those initialized poles and retained everywhere else. *)
Definition BallInitialHeights (n m : Z) (old : list Z) : list Z :=
  sublist 0 1 old ++
  map (fun _ => m) (sublist 1 (n + 1) old) ++
  [0] ++ sublist (n + 2) 52 old.

(* Concrete representation: only a pole's active prefix is a stack. *)
Definition BallStacks (b : list (list Z)) (h : list Z) : list (list Z) :=
  map (fun bh => sublist 0 (snd bh) (fst bh)) (combine b h).

Definition BallMultiplicity (c : Z) (xs : list Z) : Z :=
  Zlength (filter (Z.eqb c) xs).

Definition BallStorage (b : list (list Z)) (h : list Z) : Prop :=
  Zlength b = 52 /\ Forall (fun row => Zlength row = 400) b /\
  Zlength h = 52.

Definition BallState (n m : Z) (b : list (list Z)) (h : list Z) : Prop :=
  BallStorage b h /\
  forall p, 1 <= p <= n + 1 ->
    0 <= Znth p h 0 <= m /\
    Forall (fun c => 1 <= c <= n) (Znth p (BallStacks b h) []).

(* One legal move, including the mandatory top-to-top order. *)
Definition BallStep (n m : Z) (op : list Z)
    (s t : list (list Z)) : Prop :=
  exists x y,
    op = [x; y] /\ 1 <= x <= n + 1 /\ 1 <= y <= n + 1 /\ x <> y /\
    0 < Zlength (Znth x s []) /\ Zlength (Znth y s []) < m /\
    t = replace_Znth y
      (Znth y s [] ++ [Znth (Zlength (Znth x s []) - 1) (Znth x s []) 0])
      (replace_Znth x (sublist 0 (Zlength (Znth x s []) - 1) (Znth x s [])) s).

(* An ordered legal operation sequence; intermediate states are witnesses,
   not an interpreter for the C algorithm. *)
Definition BallRun (n m : Z) (s : list (list Z)) (ops : list (list Z))
    (t : list (list Z)) : Prop :=
  exists states : list (list (list Z)),
    Zlength states = Zlength ops + 1 /\
    Znth 0 states [] = s /\ Znth (Zlength ops) states [] = t /\
    forall j, 0 <= j < Zlength ops ->
      BallStep n m (Znth j ops []) (Znth j states []) (Znth (j + 1) states []).

(* Every endpoint in a helper's actual log belongs to its footprint. This
   lets a helper use the fixed physical array bound while callers retain
   their narrower problem-level pole range. *)
Definition BallLogIn (region : list Z) (ops : list (list Z)) : Prop :=
  Forall (fun op => exists x y, op = [x; y] /\ In x region /\ In y region) ops.

Definition BallSolved (n m : Z) (s : list (list Z)) : Prop :=
  (forall p, 1 <= p <= n + 1 ->
    Znth p s [] = [] \/
    exists c, 1 <= c <= n /\ Zlength (Znth p s []) = m /\
      Forall (fun v => v = c) (Znth p s [])) /\
  forall c, 1 <= c <= n ->
    exists p, 1 <= p <= n + 1 /\ Zlength (Znth p s []) = m /\
      Forall (fun v => v = c) (Znth p s []).

Definition BallGameSpec (n m : Z) (input : list (list Z)) (k : Z)
    (log b : list (list Z)) (h : list Z) : Prop :=
  0 <= k <= 820000 /\ BallState n m b h /\
  BallRun n m input (sublist 0 k log) (BallStacks b h) /\
  BallSolved n m (BallStacks b h).

(* A helper's footprint is expressed on mathematical stacks, while the
   existing Array/Array2 predicates carry all concrete ownership. *)
Definition BallFrame {A : Type} (region : list Z) (s t : list A) : Prop :=
  forall p, 0 <= p -> ~ In p region ->
    sublist p (p + 1) t = sublist p (p + 1) s.

(* Actual height cells, restricted to the operated region. Unused physical
   poles are workspace and are deliberately not constrained here. *)
Definition BallRegionHeights (m : Z) (region : list Z) (e : Z)
    (h : list Z) : Prop :=
  forall p, In p region ->
    (p = e /\ Znth p h 0 = 0) \/ (p <> e /\ Znth p h 0 = m).

Definition BallContents (region : list Z) (s : list (list Z)) : list Z :=
  concat (map (fun p => Znth p s []) region).

(* A recursive color subproblem: one empty pole and one full pole per
   available color. The multiplicity condition is retained under moves. *)
Definition BallRegion (m lo hi : Z) (region : list Z) (e : Z)
    (s : list (list Z)) : Prop :=
  NoDup region /\ Zlength region = hi - lo + 2 /\ In e region /\
  Znth e s [] = [] /\
  (forall p, In p region -> p <> e ->
    Zlength (Znth p s []) = m /\ Forall (fun c => lo <= c <= hi) (Znth p s [])) /\
  forall c, lo <= c <= hi -> BallMultiplicity c (BallContents region s) = m.

Definition BallSide (mid side : Z) (xs : list Z) : Prop :=
  Forall (fun c => (side = 1 /\ c <= mid) \/ (side = 0 /\ mid < c)) xs.

(* Sorted output for one region, allowing the empty pole to move. *)
Definition BallRegionSolved (m lo hi : Z) (region : list Z) (e : Z)
    (s : list (list Z)) : Prop :=
  BallRegion m lo hi region e s /\
  forall p, In p region -> p <> e ->
    exists c, lo <= c <= hi /\ Forall (fun v => v = c) (Znth p s []).

Definition BallSortBudget (m lo hi : Z) : Z :=
  6 * m * (hi - lo + 1) * Z.log2_up (hi - lo + 1).

(* All marks select balls on the chosen threshold side; unmarked cells
   remain available. Marks are an indexed subset, hence never lose order. *)
Definition BallMarked (mid side upto : Z) (xs marks : list Z) : Prop :=
  Zlength marks = 400 /\
  (forall j, 0 <= j < 400 -> Znth j marks 0 = 0 \/ Znth j marks 0 = 1) /\
  (forall j, upto <= j < 400 -> Znth j marks 0 = 0) /\
  forall j, 0 <= j < upto -> Znth j marks 0 = 1 ->
    (side = 1 /\ Znth j xs 0 <= mid) \/ (side = 0 /\ mid < Znth j xs 0).

Definition BallMarkedPart (xs marks : list Z) (lo hi bit : Z) : list Z :=
  map fst (filter (fun vm => Z.eqb (snd vm) bit)
    (combine (sublist lo hi xs) (sublist lo hi marks))).

Definition BallSideCount (mid : Z) (xs : list Z) : Z :=
  Zlength (filter (fun c => Z.leb c mid) xs).

Definition BallChosenCount (mid side : Z) (xs : list Z) : Z :=
  if Z.eqb side 1 then BallSideCount mid xs
  else Zlength xs - BallSideCount mid xs.

Definition BallSelection (mid side m : Z) (xs ys mx my : list Z)
    (kx : Z) : Prop :=
  (side = 0 \/ side = 1) /\ 0 <= kx <= m /\
  Zlength xs = m /\ Zlength ys = m /\
  BallMarked mid side m xs mx /\ BallMarked mid side m ys my /\
  Zlength (BallMarkedPart xs mx 0 m 1) = kx /\
  Zlength (BallMarkedPart xs mx 0 m 0) = m - kx /\
  Zlength (BallMarkedPart ys my 0 m 1) = m - kx /\
  Zlength (BallMarkedPart ys my 0 m 0) = kx.

(* During partition, completed poles belong to their threshold half;
   carry and the untouched suffix retain the whole color interval. *)
Definition BallPartition (m lo hi mid : Z) (region : list Z)
    (carry : Z) (left right todo : list Z) (e : Z)
    (s : list (list Z)) : Prop :=
  BallRegion m lo hi region e s /\
  Permutation (carry :: left ++ right ++ todo ++ [e]) region /\
  Forall (fun p => BallSide mid 1 (Znth p s [])) left /\
  Forall (fun p => BallSide mid 0 (Znth p s [])) right.

Definition BallBipartition (m lo hi mid : Z) (region left right : list Z)
    (e : Z) (s : list (list Z)) : Prop :=
  BallRegion m lo hi region e s /\
  Permutation (left ++ right ++ [e]) region /\
  Zlength left = mid - lo + 1 /\ Zlength right = hi - mid /\
  Forall (fun p => BallSide mid 1 (Znth p s [])) left /\
  Forall (fun p => BallSide mid 0 (Znth p s [])) right.

From Stdlib Require Import Lia.
From Stdlib Require Import Lia ZArith.Zquot.
Lemma ball_count_step__sort_partition_exit : forall xs t,
  BallSideCount t xs = BallSideCount (t-1) xs + BallMultiplicity t xs.
Proof.
  intros xs t. unfold BallSideCount, BallMultiplicity.
  induction xs as [|x xs IH].
  - simpl. rewrite Zlength_nil. lia.
  - cbn [filter].
    destruct (Z.leb x t) eqn:Ha;
    destruct (Z.leb x (t-1)) eqn:Hb;
    destruct (Z.eqb t x) eqn:Hc;
    rewrite ?Zlength_cons;
    apply Z.leb_le in Ha || apply Z.leb_gt in Ha;
    apply Z.leb_le in Hb || apply Z.leb_gt in Hb;
    apply Z.eqb_eq in Hc || apply Z.eqb_neq in Hc; lia.
Qed.
Lemma ball_count_lower__sort_partition_exit : forall xs lo t,
  Forall (fun c => lo <= c) xs -> t < lo -> BallSideCount t xs = 0.
Proof.
  intros xs lo t H Ht. unfold BallSideCount.
  induction H as [|x xs Hx Hxs IH].
  - apply Zlength_nil.
  - cbn [filter]. assert (Z.leb x t = false) as He by (apply Z.leb_gt; lia).
    rewrite He. exact IH.
Qed.
Lemma ball_count_interval__sort_partition_exit : forall n lo xs m,
  Forall (fun c => lo <= c) xs ->
  (forall c, lo <= c < lo + Z.of_nat n -> BallMultiplicity c xs = m) ->
  BallSideCount (lo + Z.of_nat n - 1) xs = m * Z.of_nat n.
Proof.
  induction n as [|n IH]; intros lo xs m Hlo Hmult.
  - simpl. rewrite ball_count_lower__sort_partition_exit with (lo:=lo) by (auto; lia). lia.
  - rewrite Nat2Z.inj_succ.
    replace (lo + Z.succ (Z.of_nat n) - 1) with (lo + Z.of_nat n) by lia.
    rewrite ball_count_step__sort_partition_exit.
    rewrite (IH lo xs m Hlo) by (intros; apply Hmult; rewrite Nat2Z.inj_succ; lia).
    rewrite Hmult by (rewrite Nat2Z.inj_succ; lia). lia.
Qed.
Lemma ball_count_bounds__sort_partition_exit : forall xs mid,
  0 <= BallSideCount mid xs <= Zlength xs.
Proof.
  intros xs mid. unfold BallSideCount. induction xs as [|x xs IH].
  - simpl. rewrite Zlength_nil. lia.
  - cbn [filter]. destruct (Z.leb x mid); rewrite ?Zlength_cons; lia.
Qed.
Lemma ball_count_extreme__sort_partition_exit : forall xs mid,
  (BallSideCount mid xs = 0 -> BallSide mid 0 xs) /\
  (BallSideCount mid xs = Zlength xs -> BallSide mid 1 xs).
Proof.
  intros xs mid. unfold BallSide, BallSideCount.
  induction xs as [|x xs IH].
  - split; intros; constructor.
  - cbn [filter]. destruct (Z.leb x mid) eqn:Hx;
      rewrite ?Zlength_cons; destruct IH as [IH0 IH1];
      pose proof (ball_count_bounds__sort_partition_exit xs mid) as Hb;
      unfold BallSideCount in Hb.
    + split; intros H; [lia|]. constructor.
      * left. split; [reflexivity|apply Z.leb_le; exact Hx].
      * apply IH1. lia.
    + split; intros H.
      * constructor.
        -- right. split; [reflexivity|apply Z.leb_gt; exact Hx].
        -- apply IH0. exact H.
      * lia.
Qed.
Lemma ball_count_side__sort_partition_exit : forall xs mid side,
  BallSide mid side xs ->
  (side = 1 -> BallSideCount mid xs = Zlength xs) /\
  (side = 0 -> BallSideCount mid xs = 0).
Proof.
  intros xs mid side H. unfold BallSide in H. unfold BallSideCount.
  induction H as [|x xs Hx Hxs IH].
  - simpl. rewrite Zlength_nil. auto.
  - cbn [filter]. destruct Hx as [[Hs Hx]|[Hs Hx]]; subst side;
      destruct IH as [IH1 IH0];
      assert (Z.leb x mid = true \/ Z.leb x mid = false) as Hb by (destruct (Z.leb x mid); auto);
      destruct Hb as [Hb|Hb]; rewrite Hb; rewrite ?Zlength_cons;
      try (apply Z.leb_le in Hb); try (apply Z.leb_gt in Hb); split; intros; try lia;
      specialize (IH1 eq_refl) || specialize (IH0 eq_refl); lia.
Qed.
Lemma ball_count_app__sort_partition_exit : forall xs ys mid,
  BallSideCount mid (xs ++ ys) = BallSideCount mid xs + BallSideCount mid ys.
Proof. intros. unfold BallSideCount. rewrite filter_app, Zlength_app. reflexivity. Qed.
Lemma ball_region_count__sort_partition_exit : forall m lo hi mid region e s,
  lo <= mid <= hi -> BallRegion m lo hi region e s ->
  BallSideCount mid (BallContents region s) = m * (mid-lo+1).
Proof.
  intros m lo hi mid region e s Hmid Hr.
  destruct Hr as [Hnd [Hlen [He [Hem [Hfull Hmult]]]]].
  assert (Forall (fun c => lo <= c) (BallContents region s)) as Hlo.
  { apply Forall_forall. intros c Hc. unfold BallContents in Hc.
    apply in_concat in Hc. destruct Hc as [xs [Hxs Hc]].
    apply in_map_iff in Hxs. destruct Hxs as [p [Hxs Hp]]. subst xs.
    destruct (Z.eq_dec p e) as [->|Hne].
    - rewrite Hem in Hc. contradiction.
    - destruct (Hfull p Hp Hne) as [_ Hrange].
      apply Forall_forall with (x:=c) in Hrange; auto. lia. }
  pose proof (ball_count_interval__sort_partition_exit (Z.to_nat (mid-lo+1)) lo
      (BallContents region s) m Hlo) as Hcount.
  rewrite Z2Nat.id in Hcount by lia.
  replace (lo+(mid-lo+1)-1) with mid in Hcount by lia.
  apply Hcount. intros c Hc. apply Hmult. lia.
Qed.
Lemma ball_contents_count_side__sort_partition_exit : forall ps mid side m s,
  Forall (fun p => BallSide mid side (Znth p s [])) ps ->
  (forall p, In p ps -> Zlength (Znth p s []) = m) ->
  (side = 1 -> BallSideCount mid (BallContents ps s) = m * Zlength ps) /\
  (side = 0 -> BallSideCount mid (BallContents ps s) = 0).
Proof.
  intros ps mid side m s Hside. induction Hside as [|p ps Hp Hps IH]; intros Hlen.
  - unfold BallContents, BallSideCount. simpl. rewrite Zlength_nil. split; intros; lia.
  - destruct (IH (fun q Hq => Hlen q (or_intror Hq))) as [IH1 IH0].
    unfold BallContents. cbn [map concat]. rewrite ball_count_app__sort_partition_exit.
    fold (BallContents ps s).
    destruct (ball_count_side__sort_partition_exit _ _ _ Hp) as [Hp1 Hp0].
    split; intros Hs.
    + rewrite (Hp1 Hs), (IH1 Hs), (Hlen p (or_introl eq_refl)), Zlength_cons. ring.
    + rewrite (Hp0 Hs), (IH0 Hs). lia.
Qed.
Lemma ball_nodup_last__sort_partition_exit : forall (ps:list Z) e,
  NoDup (ps ++ [e]) -> forall p, In p ps -> p <> e.
Proof.
  induction ps as [|x ps IH]; intros e Hnd p Hp; simpl in Hp; [contradiction|].
  inversion Hnd as [|a l Hnot Htail]; subst.
  destruct Hp as [<-|Hp].
  - intros ->. apply Hnot. apply in_or_app. right. simpl. auto.
  - eapply IH; eauto.
Qed.
Lemma ball_contents_perm_count__sort_partition_exit : forall ps qs s mid,
  Permutation ps qs ->
  BallSideCount mid (BallContents ps s) = BallSideCount mid (BallContents qs s).
Proof.
  intros ps qs s mid Hp.
  induction Hp as [|x ps qs Hp IH|x y ps|ps qs rs Hp IH Hq JH].
  - reflexivity.
  - change (BallSideCount mid (Znth x s [] ++ BallContents ps s) =
            BallSideCount mid (Znth x s [] ++ BallContents qs s)).
    rewrite !ball_count_app__sort_partition_exit, IH. reflexivity.
  - cbn [BallContents map concat]. rewrite !ball_count_app__sort_partition_exit. lia.
  - etransitivity; eassumption.
Qed.
Lemma ball_residual_side__sort_partition_exit : forall m lo hi mid region carry left right e s,
  0 < m -> lo <= mid < hi ->
  BallPartition m lo hi mid region carry left right [] e s ->
  (BallSide mid 1 (Znth carry s []) /\
   Zlength left + 1 = mid-lo+1 /\ Zlength right = hi-mid /\
   BallBipartition m lo hi mid region (left ++ [carry]) right e s) \/
  (BallSide mid 0 (Znth carry s []) /\
   Zlength left = mid-lo+1 /\ Zlength right + 1 = hi-mid /\
   BallBipartition m lo hi mid region left (right ++ [carry]) e s).
Proof.
  intros m lo hi mid region carry left right e s Hm Hmid Hpart.
  destruct Hpart as [Hr [Hp [Hl Hright]]].
  pose proof Hr as Hrcopy.
  destruct Hr as [Hnd [Hlen [He [Hem [Hfull Hmult]]]]].
  simpl app in Hp.
  assert (Permutation ((carry :: left ++ right) ++ [e]) region) as Hperm.
  { simpl app. rewrite <- app_assoc. exact Hp. }
  assert (NoDup ((carry :: left ++ right) ++ [e])) as Hndp.
  { eapply Permutation_NoDup; [apply Permutation_sym; exact Hperm|exact Hnd]. }
  assert (forall p, In p (carry :: left ++ right) ->
      Zlength (Znth p s []) = m) as Hsizes.
  { intros p Hin.
    assert (In p region) as Hmem by
      (eapply Permutation_in; [exact Hperm|]; apply in_or_app; left; exact Hin).
    assert (p <> e) as Hne by (eapply ball_nodup_last__sort_partition_exit; eauto).
    exact (proj1 (Hfull p Hmem Hne)). }
  assert (Zlength (Znth carry s []) = m) as Hcarry by (apply Hsizes; simpl; auto).
  assert (forall p, In p left -> Zlength (Znth p s []) = m) as Hls.
  { intros p Hin. apply Hsizes. simpl. right. apply in_or_app. left. exact Hin. }
  assert (forall p, In p right -> Zlength (Znth p s []) = m) as Hrs.
  { intros p Hin. apply Hsizes. simpl. right. apply in_or_app. right. exact Hin. }
  pose proof (ball_region_count__sort_partition_exit m lo hi mid region e s ltac:(lia) Hrcopy) as Htotal.
  rewrite <- (ball_contents_perm_count__sort_partition_exit _ _ s mid Hperm) in Htotal.
  unfold BallContents in Htotal. rewrite map_app, concat_app in Htotal.
  cbn [map concat] in Htotal. rewrite Hem, !app_nil_r in Htotal.
  rewrite ball_count_app__sort_partition_exit in Htotal.
  rewrite map_app, concat_app, ball_count_app__sort_partition_exit in Htotal.
  fold (BallContents left s) (BallContents right s) in Htotal.
  destruct (ball_contents_count_side__sort_partition_exit left mid 1 m s Hl Hls) as [Hlc _].
  destruct (ball_contents_count_side__sort_partition_exit right mid 0 m s Hright Hrs) as [_ Hrc].
  rewrite (Hlc eq_refl), (Hrc eq_refl) in Htotal.
  pose proof (ball_count_bounds__sort_partition_exit (Znth carry s []) mid) as Hb.
  rewrite Hcarry in Hb.
  assert (Zlength left + Zlength right + 2 = hi-lo+2) as Hlength.
  { pose proof (Permutation_length Hperm) as Hnat.
    apply (f_equal Z.of_nat) in Hnat.
    rewrite <- !Zlength_correct in Hnat.
    rewrite Zlength_app, Zlength_cons, Zlength_app, Zlength_cons, Zlength_nil in Hnat.
    lia. }
  assert (Zlength left = mid-lo \/ Zlength left = mid-lo+1) as Htwo by nia.
  destruct Htwo as [Hleft|Hleft].
  - assert (BallSide mid 1 (Znth carry s [])) as Hside.
    { apply (proj2 (ball_count_extreme__sort_partition_exit _ _)). rewrite Hcarry. nia. }
    left. split; [exact Hside|]. split; [lia|]. split; [lia|].
    unfold BallBipartition. split; [exact Hrcopy|]. split.
    + eapply Permutation_trans; [|exact Hperm].
      rewrite (app_assoc (left ++ [carry]) right [e]). apply Permutation_app_tail.
      rewrite <- app_assoc. simpl.
      apply Permutation_sym. apply Permutation_middle.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      split; [lia|]. split; [lia|]. split; [|exact Hright].
      apply Forall_app. split; [exact Hl|]. constructor; [exact Hside|constructor].
  - assert (BallSide mid 0 (Znth carry s [])) as Hside.
    { apply (proj1 (ball_count_extreme__sort_partition_exit _ _)). nia. }
    right. split; [exact Hside|]. split; [lia|]. split; [lia|].
    unfold BallBipartition. split; [exact Hrcopy|]. split.
    + eapply Permutation_trans; [|exact Hperm].
      rewrite (app_assoc left (right ++ [carry]) [e]). apply Permutation_app_tail.
      rewrite app_assoc. apply Permutation_sym.
      pose proof (Permutation_middle (left ++ right) [] carry) as Hmove.
      rewrite app_nil_r in Hmove. exact Hmove.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      split; [lia|]. split; [lia|]. split; [exact Hl|].
      apply Forall_app. split; [exact Hright|]. constructor; [exact Hside|constructor].
Qed.
Lemma ball_stack_projection__sort_partition_exit : forall b h p,
  BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros b h p [Hb [Hrows Hh]] Hp.
  unfold BallStacks, Znth.
  change (nth (Z.to_nat p)
    (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) ([],0)) =
    sublist 0 (nth (Z.to_nat p) h 0) (nth (Z.to_nat p) b [])).
  rewrite map_nth, combine_nth.
  - reflexivity.
  - rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_partition_carry_full__sort_partition_exit : forall m lo hi mid region carry left right todo e s,
  BallPartition m lo hi mid region carry left right todo e s ->
  carry <> e /\ In carry region /\ Zlength (Znth carry s []) = m.
Proof.
  intros m lo hi mid region carry left right todo e s [Hr [Hp Hs]].
  destruct Hr as [Hnd [Hlen [He [Hem [Hfull Hmult]]]]].
  assert (In carry region) as Hin by (eapply Permutation_in; [exact Hp|simpl; auto]).
  assert (NoDup (carry :: left ++ right ++ todo ++ [e])) as Hndp.
  { eapply Permutation_NoDup; [apply Permutation_sym; exact Hp|exact Hnd]. }
  inversion Hndp as [|a l Hnot Htail]; subst.
  assert (carry <> e) as Hne.
  { intros ->. apply Hnot. repeat (apply in_or_app; right). simpl. auto. }
  split; [exact Hne|]. split; [exact Hin|]. exact (proj1 (Hfull carry Hin Hne)).
Qed.
Lemma ball_side_first__sort_partition_exit : forall xs mid side,
  BallSide mid side xs -> 0 < Zlength xs ->
  (side = 1 /\ Znth 0 xs 0 <= mid) \/ (side = 0 /\ mid < Znth 0 xs 0).
Proof.
  intros xs mid side Hs Hlen. destruct xs as [|x xs].
  - rewrite Zlength_nil in Hlen. lia.
  - unfold BallSide in Hs. inversion Hs as [|a l Hx Htail]; subst.
    rewrite Znth0_cons. exact Hx.
Qed.
Lemma ball_finish_concrete__sort_partition_exit : forall m lo hi mid region carry left right e b h d,
  0 < m -> lo <= mid < hi -> 0 <= carry < 52 ->
  BallStorage b h -> BallRegionHeights m region e h ->
  BallPartition m lo hi mid region carry left right [] e (BallStacks b h) ->
  (Znth 0 (Znth carry b d) 0 <= mid ->
    Zlength left + 1 = mid-lo+1 /\ Zlength right = hi-mid /\
    BallBipartition m lo hi mid region (left ++ [carry]) right e (BallStacks b h)) /\
  (mid < Znth 0 (Znth carry b d) 0 ->
    Zlength left = mid-lo+1 /\ Zlength right + 1 = hi-mid /\
    BallBipartition m lo hi mid region left (right ++ [carry]) e (BallStacks b h)).
Proof.
  intros m lo hi mid region carry left right e b h d Hm Hmid Hcarry Hstorage Hheights Hpart.
  destruct (ball_partition_carry_full__sort_partition_exit _ _ _ _ _ _ _ _ _ _ _ Hpart)
    as [Hne [Hin Hfull]].
  assert (Znth carry h 0 = m) as Hheight.
  { destruct (Hheights carry Hin) as [[He _]|[_ Hh]]; [contradiction|exact Hh]. }
  assert (Znth 0 (Znth carry (BallStacks b h) []) 0 = Znth 0 (Znth carry b d) 0) as Hfirst.
  { rewrite ball_stack_projection__sort_partition_exit by assumption.
    rewrite Hheight, Znth_sublist0 by lia.
    destruct Hstorage as [Hb _]. rewrite (Znth_indep b carry [] d) by lia. reflexivity. }
  destruct (ball_residual_side__sort_partition_exit _ _ _ _ _ _ _ _ _ _ Hm Hmid Hpart)
    as [[Hs [Hl [Hr Hb]]]|[Hs [Hl [Hr Hb]]]].
  - split; intros Hbranch.
    + exact (conj Hl (conj Hr Hb)).
    + pose proof (ball_side_first__sort_partition_exit _ _ _ Hs ltac:(lia)) as Hf.
      rewrite Hfirst in Hf. destruct Hf as [[Hside Hf]|[Hside Hf]]; lia.
  - split; intros Hbranch.
    + pose proof (ball_side_first__sort_partition_exit _ _ _ Hs ltac:(lia)) as Hf.
      rewrite Hfirst in Hf. destruct Hf as [[Hside Hf]|[Hside Hf]]; lia.
    + exact (conj Hl (conj Hr Hb)).
Qed.
Lemma ball_forall_replace__move_core {A} (P:A->Prop) l i v :
  Forall P l -> P v -> Forall P (replace_Znth i v l).
Proof.
  intros H Hv. unfold replace_Znth. generalize (Z.to_nat i).
  induction H; intros [|j]; simpl; constructor; auto.
Qed.
Lemma ball_row__move_core b h p d : BallStorage b h -> 0 <= p < 52 ->
  Zlength (Znth p b d) = 400.
Proof.
  intros (Hb & Hr & Hh) Hp. rewrite Forall_forall in Hr. apply Hr.
  unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia.
Qed.
Lemma ball_stacks_length__move_core b h : BallStorage b h -> Zlength (BallStacks b h) = 52.
Proof.
  intros (Hb & Hr & Hh). unfold BallStacks. rewrite !Zlength_correct in *.
  rewrite length_map, length_combine. lia.
Qed.
Lemma ball_stacks_nth__move_core b h p : BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros (Hb & Hr & Hh) Hp. unfold BallStacks, Znth.
  change (nth (Z.to_nat p) (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) ([],0)) =
    sublist 0 (nth (Z.to_nat p) h 0) (nth (Z.to_nat p) b [])).
  rewrite map_nth, combine_nth; [reflexivity|].
  rewrite !Zlength_correct in *. lia.
Qed.
Lemma ball_prefix_replace__move_core {A} (l:list A) i v k (d:A) :
  0 <= k <= i -> i < Zlength l ->
  sublist 0 k (replace_Znth i v l) = sublist 0 k l.
Proof.
  intros Hk Hi. apply (proj2 (list_eq_ext _ _ d)). split.
  - rewrite !Zlength_sublist by (rewrite ?Zlength_replace_Znth; lia). reflexivity.
  - intros j Hj. rewrite Zlength_sublist in Hj by (rewrite ?Zlength_replace_Znth; lia).
    rewrite !Znth_sublist0 by lia.
    rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma ball_sublist_replace_snoc__move_core (l:list Z) (h v:Z) :
  0 <= h < Zlength l ->
  sublist 0 (h+1) (replace_Znth h v l) = sublist 0 h l ++ [v].
Proof.
  intros H. rewrite (sublist_split 0 (h+1) h) by (rewrite ?Zlength_replace_Znth; lia).
  rewrite (ball_prefix_replace__move_core l h v h 0) by lia.
  rewrite (sublist_single 0 h) by (rewrite Zlength_replace_Znth; lia).
  rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.
Lemma ball_log_pair_write__move_core log k src dst d :
  Zlength log = BallLogCapacity -> 0 <= k < BallLogCapacity ->
  (forall j, 0 <= j < BallLogCapacity -> Zlength (Znth j log []) = 2) ->
  let l1 := replace_Znth k (replace_Znth 0 src (Znth k log d)) log in
  let l2 := replace_Znth k (replace_Znth 1 dst (Znth k l1 d)) l1 in
  Zlength l2 = BallLogCapacity /\
  (forall j, 0 <= j < BallLogCapacity -> Zlength (Znth j l2 []) = 2) /\
  Znth k l2 [] = [src;dst] /\ sublist 0 k l2 = sublist 0 k log /\
  BallLogIn [src;dst] (sublist k (k+1) l2).
Proof.
  intros Hl Hk Hr l1 l2.
  assert (Hrow : Zlength (Znth k log d) = 2).
  { rewrite (Znth_indep log k d []) by lia. apply Hr. lia. }
  assert (Hpair : replace_Znth 1 dst (replace_Znth 0 src (Znth k log d)) = [src;dst]).
  { destruct (Znth k log d) as [|a [|b [|c tl]]]; simpl in Hrow;
      rewrite ?Zlength_cons, ?Zlength_nil in Hrow; try (pose proof (Zlength_nonneg tl)); try lia.
    reflexivity. }
  assert (Hread : Znth k l1 d = replace_Znth 0 src (Znth k log d)).
  { unfold l1. rewrite Znth_replace_Znth_Same by lia. reflexivity. }
  assert (Hlen1 : Zlength l1 = BallLogCapacity) by (unfold l1; rewrite Zlength_replace_Znth; auto).
  assert (Hlen2 : Zlength l2 = BallLogCapacity) by (unfold l2; rewrite Zlength_replace_Znth; auto).
  assert (Hread2 : Znth k l2 [] = [src;dst]).
  { unfold l2. rewrite Znth_replace_Znth_Same by lia. rewrite Hread. exact Hpair. }
  repeat split; auto.
  - intros j Hj. destruct (Z.eq_dec k j) as [->|Hne].
    + rewrite Hread2. reflexivity.
    + unfold l2. rewrite Znth_replace_Znth_Diff by lia.
      unfold l1. rewrite Znth_replace_Znth_Diff by lia. apply Hr. auto.
  - unfold l2. rewrite (ball_prefix_replace__move_core l1 k _ k []) by lia.
    unfold l1. apply (ball_prefix_replace__move_core log k _ k []); lia.
  - rewrite (sublist_single [] k l2) by lia. rewrite Hread2.
    unfold BallLogIn. constructor; [exists src,dst; simpl; auto|constructor].
Qed.
Lemma ball_storage_update__move_core b h src dst color hd hs d :
  BallStorage b h -> 0 <= dst < 52 ->
  BallStorage (replace_Znth dst (replace_Znth hd color (Znth dst b d)) b)
    (replace_Znth dst (hd+1) (replace_Znth src hs h)).
Proof.
  intros Hs Hd. destruct Hs as (Hb & Hr & Hh).
  unfold BallStorage. rewrite !Zlength_replace_Znth. repeat split; auto.
  apply ball_forall_replace__move_core; auto. rewrite Zlength_replace_Znth.
  apply ball_row__move_core with (h:=h).
  - unfold BallStorage. auto.
  - exact Hd.
Qed.
Lemma ball_stack_update__move_core b h src dst m d :
  BallStorage b h -> 1 <= src <= 51 -> 1 <= dst <= 51 -> src <> dst ->
  0 < Znth src h 0 <= m -> 0 <= Znth dst h 0 < m -> m <= 400 ->
  BallStep 50 m [src;dst] (BallStacks b h)
    (BallStacks (replace_Znth dst
      (replace_Znth (Znth dst h 0) (Znth (Znth src h 0-1) (Znth src b d) 0) (Znth dst b d)) b)
      (replace_Znth dst (Znth dst h 0+1) (replace_Znth src (Znth src h 0-1) h))).
Proof.
  intros Hsto Hsrc Hdst Hne Hhs Hhd Hm.
  destruct Hsto as (Hb & Hr & Hh).
  assert (Hsto : BallStorage b h) by (unfold BallStorage; auto).
  assert (Hsr : Zlength (Znth src b []) = 400) by (eapply ball_row__move_core; eauto; lia).
  assert (Hdr : Zlength (Znth dst b []) = 400) by (eapply ball_row__move_core; eauto; lia).
  assert (Es : Znth src b d = Znth src b []) by (apply Znth_indep; lia).
  assert (Ed : Znth dst b d = Znth dst b []) by (apply Znth_indep; lia).
  rewrite Es, Ed.
  set (c := Znth (Znth src h 0-1) (Znth src b []) 0).
  set (b1 := replace_Znth dst (replace_Znth (Znth dst h 0) c (Znth dst b [])) b).
  set (h1 := replace_Znth dst (Znth dst h 0+1) (replace_Znth src (Znth src h 0-1) h)).
  assert (Hs1 : BallStorage b1 h1).
  { unfold b1,h1. apply ball_storage_update__move_core; auto; lia. }
  assert (Ssrc : Znth src (BallStacks b h) [] = sublist 0 (Znth src h 0) (Znth src b [])).
  { apply ball_stacks_nth__move_core; auto; lia. }
  assert (Sdst : Znth dst (BallStacks b h) [] = sublist 0 (Znth dst h 0) (Znth dst b [])).
  { apply ball_stacks_nth__move_core; auto; lia. }
  assert (Lsrc : Zlength (Znth src (BallStacks b h) []) = Znth src h 0).
  { rewrite Ssrc, Zlength_sublist by lia. lia. }
  assert (Ldst : Zlength (Znth dst (BallStacks b h) []) = Znth dst h 0).
  { rewrite Sdst, Zlength_sublist by lia. lia. }
  assert (Hlen : Zlength (BallStacks b h) = 52) by (apply ball_stacks_length__move_core; auto).
  unfold BallStep. exists src,dst. repeat split; auto; try lia.
  rewrite Lsrc, Ssrc, Sdst, Znth_sublist0 by lia.
  apply (proj2 (list_eq_ext _ _ [])). split.
  - rewrite !Zlength_replace_Znth, (ball_stacks_length__move_core _ _ Hsto),
      (ball_stacks_length__move_core _ _ Hs1). reflexivity.
  - intros p Hp. rewrite (ball_stacks_length__move_core _ _ Hs1) in Hp.
    rewrite (ball_stacks_nth__move_core b1 h1 p Hs1) by lia.
    unfold b1,h1.
    destruct (Z.eq_dec p dst) as [->|Hpd].
    + rewrite !Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
      rewrite (ball_sublist_replace_snoc__move_core _ _ c) by lia.
      reflexivity.
    + destruct (Z.eq_dec p src) as [->|Hps].
      * repeat first [rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia)
          | rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia)].
        rewrite Zsublist_Zsublist00 by lia. reflexivity.
      * rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
        rewrite (ball_stacks_nth__move_core b h p Hsto) by lia. reflexivity.
Qed.
Lemma ball_zeros_append__mark_initialization :
  forall i : Z, 0 <= i ->
    zeros i ++ [0] = zeros (i + 1).
Proof.
  intros i Hi. unfold zeros.
  rewrite Z2Nat.inj_add by lia.
  rewrite repeat_app. reflexivity.
Qed.
Lemma ball_stack_row__threshold_count : forall b h p (d : list Z),
  BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b d).
Proof.
  intros b h p d [Hb [Hrows Hh]] Hp.
  unfold BallStacks, Znth.
  change (nth (Z.to_nat p)
    (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (d, 0)) =
    sublist 0 (nth (Z.to_nat p) h 0) (nth (Z.to_nat p) b d)).
  rewrite map_nth.
  rewrite combine_nth.
  - reflexivity.
  - rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stack_observe__threshold_count : forall b h p m i (d : list Z),
  BallStorage b h -> 0 <= p < 52 -> Znth p h 0 = m ->
  0 <= m <= 400 -> 0 <= i < m ->
  Zlength (Znth p (BallStacks b h) []) = m /\
  Znth i (Znth p (BallStacks b h) []) 0 = Znth i (Znth p b d) 0.
Proof.
  intros b h p m i d HS Hp Hm Hmb Hi.
  rewrite (ball_stack_row__threshold_count b h p d HS Hp), Hm.
  assert (Hr : Zlength (Znth p b d) = 400).
  { destruct HS as [Hb [Hrows Hh]].
    rewrite Forall_forall in Hrows. apply Hrows.
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia. }
  split.
  - rewrite Zlength_sublist by lia. lia.
  - apply Znth_sublist0. lia.
Qed.
Lemma ball_side_count_snoc__threshold_count : forall mid xs i,
  0 <= i < Zlength xs ->
  BallSideCount mid (sublist 0 (i + 1) xs) =
  BallSideCount mid (sublist 0 i xs) +
  (if Z.leb (Znth i xs 0) mid then 1 else 0).
Proof.
  intros mid xs i Hi.
  rewrite (sublist_split 0 (i + 1) i xs) by lia.
  rewrite (sublist_single 0 i xs) by lia.
  unfold BallSideCount.
  rewrite filter_app, Zlength_app. simpl.
  destruct (Z.leb (Znth i xs 0) mid); simpl; rewrite ?Zlength_cons, ?Zlength_nil; lia.
Qed.
Lemma ball_stack_length__choose_side : forall b h p m,
  BallStorage b h -> 0 <= p < 52 -> 0 <= m <= 400 ->
  Znth p h 0 = m -> Zlength (Znth p (BallStacks b h) nil) = m.
Proof.
  intros b h p m [Hb [Hrows Hh]] Hp Hm Hheight.
  assert (Hlen : length b = length h).
  { rewrite Zlength_correct in Hb, Hh. lia. }
  assert (Hpn : (Z.to_nat p < length b)%nat).
  { rewrite Zlength_correct in Hb. lia. }
  assert (Hrow : Zlength (Znth p b nil) = 400).
  { rewrite Forall_forall in Hrows. apply Hrows.
    unfold Znth. apply nth_In. exact Hpn. }
  unfold BallStacks, Znth.
  rewrite (map_nth_len _ _ _ _ _ _ (nil, 0)).
  2: { rewrite length_combine, Hlen, Nat.min_id. lia. }
  rewrite combine_nth by exact Hlen.
  simpl fst. simpl snd.
  change (Zlength (sublist 0 (Znth p h 0) (Znth p b nil)) = m).
  rewrite Hheight. rewrite Zlength_sublist by lia. lia.
Qed.
Lemma ball_zero_marked__choose_side : forall mid side xs,
  BallMarked mid side 0 xs (zeros 400).
Proof.
  intros. unfold BallMarked. split.
  - reflexivity.
  - split.
    + intros j Hj. left. unfold zeros. apply Znth_repeat.
    + split.
      * intros j Hj. unfold zeros. apply Znth_repeat.
      * intros j Hj. lia.
Qed.
Lemma ball_chosen_majority__choose_side : forall mid side m xs ys lc,
  Zlength xs = m -> Zlength ys = m ->
  lc = BallSideCount mid xs + BallSideCount mid ys ->
  ((side = 1 /\ m <= lc) \/ (side = 0 /\ lc < m)) ->
  m <= BallChosenCount mid side (xs ++ ys).
Proof.
  intros mid side m xs ys lc Hx Hy Hlc [[Hs Hle]|[Hs Hlt]].
  - subst side. change (m <= BallSideCount mid (xs ++ ys)).
    unfold BallSideCount. rewrite filter_app, Zlength_app.
    fold (BallSideCount mid xs) (BallSideCount mid ys). lia.
  - subst side.
    change (m <= Zlength (xs ++ ys) - BallSideCount mid (xs ++ ys)).
    unfold BallSideCount. rewrite filter_app, !Zlength_app.
    fold (BallSideCount mid xs) (BallSideCount mid ys). lia.
Qed.
Lemma ball_stack_row__mark_x : forall b h p m d,
  BallStorage b h -> 0 <= p < 52 -> Znth p h 0 = m ->
  Znth p (BallStacks b h) (@nil Z) = sublist 0 m (Znth p b d).
Proof.
  intros b h p m d [Hb [Hr Hh]] Hp Hm.
  unfold BallStacks, Znth.
  change (nth (Z.to_nat p)
    (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    (sublist 0 0 (@nil Z)) = sublist 0 m (nth (Z.to_nat p) b d)).
  transitivity ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh))
    (nth (Z.to_nat p) (combine b h) ((@nil Z), 0))).
  - exact (map_nth (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh))
      (combine b h) ((@nil Z), 0) (Z.to_nat p)).
  - rewrite combine_nth by (rewrite Zlength_correct in Hb, Hh; lia).
    simpl. change (sublist 0 (Znth p h 0) (Znth p b (@nil Z)) = sublist 0 m (Znth p b d)).
    rewrite Hm. f_equal. unfold Znth.
    apply nth_indep. rewrite Zlength_correct in Hb. lia.
Qed.
Lemma ball_stack_access__mark_x : forall b h p m i d,
  BallStorage b h -> 0 <= p < 52 -> Znth p h 0 = m ->
  0 <= i < m -> 0 <= m <= 400 ->
  Zlength (Znth p (BallStacks b h) (@nil Z)) = m /\
  Znth i (Znth p (BallStacks b h) (@nil Z)) 0 = Znth i (Znth p b d) 0.
Proof.
  intros b h p m i d Hs Hp Hm Hi Hmb.
  rewrite (ball_stack_row__mark_x b h p m d Hs Hp Hm).
  split.
  - apply Zlength_sublist0. split; [lia|].
    destruct Hs as [Hb [Hr Hh]].
    rewrite Forall_forall in Hr.
    assert (Hin : In (Znth p b d) b).
    { unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia. }
    specialize (Hr _ Hin). lia.
  - rewrite Znth_sublist0 by lia. reflexivity.
Qed.
Lemma ball_mark_prefix_step__mark_x : forall mid side i xs marks,
  0 <= i < 400 -> BallMarked mid side i xs marks ->
  ((side = 1 /\ Znth i xs 0 <= mid) \/ (side = 0 /\ mid < Znth i xs 0)) ->
  BallMarked mid side (i+1) xs (replace_Znth i 1 marks).
Proof.
  intros mid side i xs marks Hi [Hl [Hb [Hz Hs]]] He.
  unfold BallMarked. rewrite Zlength_replace_Znth.
  split; [exact Hl|]. split.
  - intros j Hj. destruct (Z.eq_dec i j) as [->|Hne].
    + right. apply Znth_replace_Znth_Same. lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply Hb. exact Hj.
  - split.
    + intros j Hj. rewrite Znth_replace_Znth_Diff by lia. apply Hz. lia.
    + intros j Hj Hmark. destruct (Z.eq_dec i j) as [->|Hne].
      * exact He.
      * rewrite Znth_replace_Znth_Diff in Hmark by lia. apply Hs; [lia|exact Hmark].
Qed.
Lemma ball_mark_skip__mark_x : forall mid side i xs marks,
  0 <= i < 400 -> BallMarked mid side i xs marks ->
  BallMarked mid side (i+1) xs marks.
Proof.
  intros mid side i xs marks Hi [Hl [Hb [Hz Hs]]].
  unfold BallMarked. split; [exact Hl|]. split; [exact Hb|]. split.
  - intros j Hj. apply Hz. lia.
  - intros j Hj Hmark. destruct (Z.eq_dec i j) as [->|Hne].
    + specialize (Hz j ltac:(lia)). lia.
    + apply Hs; [lia|exact Hmark].
Qed.
Lemma ball_sum_replace_nat__mark_x : forall l n v,
  (n < length l)%nat ->
  sum (replace_nth n l v) = sum l - nth n l 0 + v.
Proof.
  induction l as [|a l IH]; intros n v Hn; [simpl in Hn; lia|].
  destruct n as [|n]; simpl in *; unfold sum in *; simpl in *.
  - lia.
  - specialize (IH n v ltac:(lia)). lia.
Qed.
Lemma ball_mark_sum_step__mark_x : forall mid side i xs marks,
  0 <= i < 400 -> BallMarked mid side i xs marks ->
  sum (replace_Znth i 1 marks) = sum marks + 1.
Proof.
  intros mid side i xs marks Hi [Hl [Hb [Hz Hs]]].
  specialize (Hz i ltac:(lia)).
  unfold replace_Znth. rewrite ball_sum_replace_nat__mark_x.
  - change (sum marks - Znth i marks 0 + 1 = sum marks + 1). lia.
  - rewrite Zlength_correct in Hl. lia.
Qed.
Lemma ball_chosen_snoc__mark_x : forall mid side xs v,
  BallChosenCount mid side (xs ++ [v]) = BallChosenCount mid side xs +
  (if Z.eqb side 1 then (if Z.leb v mid then 1 else 0)
   else (if Z.leb v mid then 0 else 1)).
Proof.
  intros. unfold BallChosenCount, BallSideCount.
  rewrite filter_app, !Zlength_app.
  destruct (Z.eqb side 1) eqn:Hside; destruct (Z.leb v mid) eqn:Hv;
    cbn [filter]; rewrite ?Hv; rewrite ?Zlength_cons, ?Zlength_nil; lia.
Qed.
Lemma ball_prefix_chosen__mark_x : forall mid side xs i,
  0 <= i < Zlength xs ->
  BallChosenCount mid side (sublist 0 (i+1) xs) =
  BallChosenCount mid side (sublist 0 i xs) +
  (if Z.eqb side 1 then (if Z.leb (Znth i xs 0) mid then 1 else 0)
   else (if Z.leb (Znth i xs 0) mid then 0 else 1)).
Proof.
  intros. rewrite (sublist_split 0 (i+1) i xs) by lia.
  rewrite (sublist_single 0 i xs) by lia.
  apply ball_chosen_snoc__mark_x.
Qed.
Lemma ball_min_succ__mark_x : forall a m c,
  a < m -> a = Z.min m c -> a+1 = Z.min m (c+1).
Proof.
  intros a m c Ha He. destruct (Z_le_dec m c).
  - rewrite Z.min_l in He by lia. lia.
  - rewrite Z.min_r in He by lia. rewrite Z.min_r by lia. lia.
Qed.
Lemma ball_mark_zero__mark_y_entry : forall mid side xs,
  BallMarked mid side 0 xs (zeros 400).
Proof.
  intros. unfold BallMarked, zeros.
  split; [reflexivity |].
  split; [intros; left; apply Znth_repeat |].
  split; [intros; apply Znth_repeat |].
  intros. lia.
Qed.
Lemma ball_zero_sum__mark_y_entry : sum (zeros 400) = 0.
Proof. reflexivity. Qed.
Lemma ball_mark_complete_early__mark_y_entry : forall mid side i m xs marks,
  0 <= i <= m -> m <= 400 ->
  BallMarked mid side i xs marks -> BallMarked mid side m xs marks.
Proof.
  intros mid side i m xs marks Hi Hm [Hlen [Hbit [Hz Hsel]]].
  unfold BallMarked. split; [exact Hlen |].
  split; [exact Hbit |]. split.
  - intros j Hj. apply Hz. lia.
  - intros j Hj Hone. destruct (Z_lt_ge_dec j i).
    + apply Hsel; auto; lia.
    + pose proof (Hz j ltac:(lia)). lia.
Qed.
Lemma ball_stack_length__mark_y_entry : forall b h p m,
  BallStorage b h -> 0 <= p < 52 -> 0 <= m <= 400 ->
  Znth p h 0 = m -> Zlength (Znth p (BallStacks b h) nil) = m.
Proof.
  intros b h p m [Hb [Hrows Hh]] Hp Hm Hheight.
  assert (Hnat : (Z.to_nat p < length b)%nat).
  { rewrite Zlength_correct in Hb. lia. }
  assert (Heq : length b = length h).
  { rewrite Zlength_correct in Hb, Hh. lia. }
  assert (Hrow : Zlength (nth (Z.to_nat p) b nil) = 400).
  { rewrite Forall_forall in Hrows. apply Hrows. apply nth_In. exact Hnat. }
  unfold BallStacks, Znth.
  change (Zlength (nth (Z.to_nat p)
    (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (nil, 0))) = m).
  rewrite map_nth, combine_nth by exact Heq.
  simpl fst. simpl snd. fold (Znth p h 0). rewrite Hheight.
  rewrite Zlength_sublist by lia. lia.
Qed.
Lemma ball_side_bounds__mark_y_entry : forall mid xs,
  0 <= BallSideCount mid xs <= Zlength xs.
Proof.
  intros mid xs. unfold BallSideCount. rewrite !Zlength_correct.
  induction xs as [|a xs IH].
  - simpl. lia.
  - simpl. destruct (Z.leb a mid); simpl; lia.
Qed.
Lemma ball_chosen_nonnegative__mark_y_entry : forall mid side xs,
  0 <= BallChosenCount mid side xs.
Proof.
  intros. unfold BallChosenCount.
  pose proof (ball_side_bounds__mark_y_entry mid xs).
  destruct (Z.eqb side 1); lia.
Qed.
Lemma ball_chosen_app__mark_y_entry : forall mid side xs ys,
  BallChosenCount mid side (xs ++ ys) =
  BallChosenCount mid side xs + BallChosenCount mid side ys.
Proof.
  intros. unfold BallChosenCount, BallSideCount.
  rewrite filter_app, !Zlength_app. destruct (Z.eqb side 1); lia.
Qed.
Lemma ball_chosen_prefix__mark_y_entry : forall mid side i xs,
  0 <= i <= Zlength xs ->
  BallChosenCount mid side (sublist 0 i xs) <= BallChosenCount mid side xs.
Proof.
  intros mid side i xs Hi.
  pose proof (ball_chosen_nonnegative__mark_y_entry mid side
    (sublist i (Zlength xs) xs)) as Hnonneg.
  rewrite <- (sublist_self xs (Zlength xs) eq_refl) at 2.
  rewrite (sublist_split 0 (Zlength xs) i xs) by lia.
  rewrite ball_chosen_app__mark_y_entry. lia.
Qed.
Lemma ball_cap_complete__mark_y_entry : forall mid side i m xs selected,
  Zlength xs = m -> 0 <= i <= m ->
  selected = Z.min m (BallChosenCount mid side (sublist 0 i xs)) ->
  (i = m \/ selected = m) ->
  selected = Z.min m (BallChosenCount mid side xs).
Proof.
  intros mid side i m xs selected Hlen Hi Hcap Hexit.
  destruct Hexit as [-> | ->].
  - rewrite sublist_self in Hcap by lia. exact Hcap.
  - pose proof (ball_chosen_prefix__mark_y_entry mid side i xs ltac:(lia)).
    pose proof (Z.le_min_r m (BallChosenCount mid side (sublist 0 i xs))).
    rewrite Z.min_l by lia. reflexivity.
Qed.
Lemma ball_stack_nth_nat__mark_y : forall b h k d,
  length b = length h -> (k < length b)%nat ->
  nth k (BallStacks b h) [] = sublist 0 (nth k h 0) (nth k b d).
Proof.
  induction b as [|row b IH]; intros h k d Hlen Hk;
    destruct h as [|height h]; simpl in Hlen, Hk; try lia.
  destruct k; simpl; [reflexivity|].
  apply IH; lia.
Qed.
Lemma ball_stack_row__mark_y : forall b h p m d,
  BallStorage b h -> 0 <= p < 52 -> Znth p h 0 = m ->
  Znth p (BallStacks b h) [] = sublist 0 m (Znth p b d) /\
  Zlength (Znth p b d) = 400.
Proof.
  intros b h p m d [Hb [Hrows Hh]] Hp Hm.
  assert (Hlen : length b = length h) by
    (rewrite Zlength_correct in Hb, Hh; lia).
  assert (Hk : (Z.to_nat p < length b)%nat) by
    (rewrite Zlength_correct in Hb; lia).
  split.
  - unfold Znth in *.
    rewrite (ball_stack_nth_nat__mark_y b h (Z.to_nat p) d Hlen Hk), Hm.
    reflexivity.
  - rewrite Forall_forall in Hrows. apply Hrows.
    unfold Znth. apply nth_In. exact Hk.
Qed.
Lemma ball_stack_value__mark_y : forall b h p m i d,
  BallStorage b h -> 0 <= p < 52 -> Znth p h 0 = m ->
  0 <= i < m -> m <= 400 ->
  Zlength (Znth p (BallStacks b h) []) = m /\
  Znth i (Znth p (BallStacks b h) []) 0 = Znth i (Znth p b d) 0.
Proof.
  intros b h p m i d HS Hp Hm Hi Hcap.
  destruct (ball_stack_row__mark_y b h p m d HS Hp Hm) as [Hr Hl].
  rewrite Hr. split.
  - rewrite Zlength_sublist; lia.
  - apply Znth_sublist0; lia.
Qed.
Lemma ball_replace_length__mark_y : forall (l : list Z) k v,
  Zlength (replace_Znth k v l) = Zlength l.
Proof.
  intros l k v. unfold replace_Znth. rewrite !Zlength_correct. f_equal.
  generalize (Z.to_nat k). clear k.
  induction l as [|a l IH]; intros [|n]; simpl; try reflexivity.
  rewrite IH. reflexivity.
Qed.
Lemma ball_replace_sum_nat__mark_y : forall (l : list Z) k v,
  (k < length l)%nat ->
  sum (replace_nth k l v) = sum l - nth k l 0 + v.
Proof.
  induction l as [|a l IH]; intros k v Hk; destruct k; simpl in Hk; try lia.
  - unfold sum; simpl; lia.
  - change (a + sum (replace_nth k l v) = a + sum l - nth k l 0 + v).
    rewrite IH by lia. lia.
Qed.
Lemma ball_replace_sum__mark_y : forall (l : list Z) i v,
  0 <= i < Zlength l ->
  sum (replace_Znth i v l) = sum l - Znth i l 0 + v.
Proof.
  intros l i v Hi. unfold replace_Znth, Znth.
  apply ball_replace_sum_nat__mark_y. rewrite Zlength_correct in Hi. lia.
Qed.
Lemma ball_mark_prefix_step__mark_y : forall mid side i xs marks,
  0 <= i < 400 -> BallMarked mid side i xs marks ->
  ((side = 1 /\ Znth i xs 0 <= mid) \/ (side = 0 /\ mid < Znth i xs 0)) ->
  BallMarked mid side (i + 1) xs (replace_Znth i 1 marks) /\
  sum (replace_Znth i 1 marks) = sum marks + 1.
Proof.
  intros mid side i xs marks Hi [Hlen [Hbit [Hz Hside]]] Hchosen.
  assert (Hzero : Znth i marks 0 = 0) by (apply Hz; lia).
  split.
  - unfold BallMarked. rewrite ball_replace_length__mark_y.
    split; [exact Hlen|]. split.
    + intros j Hj. destruct (Z.eq_dec i j) as [Heq|Hne].
      * subst j. rewrite Znth_replace_Znth_Same by lia. auto.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hbit; lia.
    + split.
      * intros j Hj. rewrite Znth_replace_Znth_Diff by lia. apply Hz; lia.
      * intros j Hj Hmark. destruct (Z.eq_dec i j) as [Heq|Hne].
        -- subst j. exact Hchosen.
        -- rewrite Znth_replace_Znth_Diff in Hmark by lia.
           apply Hside; [lia|exact Hmark].
  - rewrite ball_replace_sum__mark_y by lia. rewrite Hzero. lia.
Qed.
Lemma ball_mark_skip__mark_y : forall mid side i xs marks,
  0 <= i < 400 -> BallMarked mid side i xs marks ->
  BallMarked mid side (i + 1) xs marks.
Proof.
  intros mid side i xs marks Hi [Hlen [Hbit [Hz Hside]]].
  unfold BallMarked. split; [exact Hlen|]. split; [exact Hbit|].
  split.
  - intros j Hj. apply Hz; lia.
  - intros j Hj Hmark. destruct (Z.eq_dec j i).
    + subst j. specialize (Hz i ltac:(lia)). lia.
    + apply Hside; [lia|exact Hmark].
Qed.
Lemma ball_chosen_snoc__mark_y : forall mid side xs v,
  BallChosenCount mid side (xs ++ [v]) = BallChosenCount mid side xs +
    (if Z.eqb side 1 then if Z.leb v mid then 1 else 0
     else if Z.leb v mid then 0 else 1).
Proof.
  intros mid side xs v.
  unfold BallChosenCount, BallSideCount.
  rewrite filter_app, !Zlength_app. simpl.
  destruct (Z.eqb side 1), (Z.leb v mid); simpl;
    rewrite ?Zlength_cons, ?Zlength_nil; lia.
Qed.
Lemma ball_chosen_prefix__mark_y : forall mid side i xs,
  0 <= i < Zlength xs ->
  BallChosenCount mid side (sublist 0 (i + 1) xs) =
    BallChosenCount mid side (sublist 0 i xs) +
    (if Z.eqb side 1 then if Z.leb (Znth i xs 0) mid then 1 else 0
     else if Z.leb (Znth i xs 0) mid then 0 else 1).
Proof.
  intros mid side i xs Hi.
  rewrite (sublist_split 0 (i + 1) i xs) by lia.
  rewrite (sublist_single 0 i xs) by lia.
  apply ball_chosen_snoc__mark_y.
Qed.
Lemma ball_count_selected__mark_y : forall mid side i xs,
  0 <= i < Zlength xs ->
  ((side = 1 /\ Znth i xs 0 <= mid) \/ (side = 0 /\ mid < Znth i xs 0)) ->
  BallChosenCount mid side (sublist 0 (i + 1) xs) =
    BallChosenCount mid side (sublist 0 i xs) + 1.
Proof.
  intros mid side i xs Hi Hchosen.
  rewrite ball_chosen_prefix__mark_y by exact Hi.
  destruct Hchosen as [[Hs Hv]|[Hs Hv]]; subst side; simpl;
    destruct (Z.leb (Znth i xs 0) mid) eqn:Htest;
    [apply Z.leb_le in Htest|apply Z.leb_gt in Htest|
     apply Z.leb_le in Htest|apply Z.leb_gt in Htest]; lia.
Qed.
Lemma ball_count_skipped__mark_y : forall mid side i xs,
  0 <= i < Zlength xs ->
  ((side = 0 /\ Znth i xs 0 <= mid) \/ (side = 1 /\ mid < Znth i xs 0)) ->
  BallChosenCount mid side (sublist 0 (i + 1) xs) =
    BallChosenCount mid side (sublist 0 i xs).
Proof.
  intros mid side i xs Hi Hskip.
  rewrite ball_chosen_prefix__mark_y by exact Hi.
  destruct Hskip as [[Hs Hv]|[Hs Hv]]; subst side; simpl;
    destruct (Z.leb (Znth i xs 0) mid) eqn:Htest;
    [apply Z.leb_le in Htest|apply Z.leb_gt in Htest|
     apply Z.leb_le in Htest|apply Z.leb_gt in Htest]; lia.
Qed.
Lemma ball_min_increment__mark_y : forall quota count total,
  total = Z.min quota count -> total < quota ->
  total + 1 = Z.min quota (count + 1).
Proof.
  intros quota count total Heq Hlt.
  destruct (Z_le_dec quota count).
  - rewrite Z.min_l in Heq by lia. lia.
  - rewrite Z.min_r in Heq by lia. rewrite Z.min_r by lia. lia.
Qed.
Lemma ball_sum_zero__selection_exit : forall marks,
  (forall j, 0 <= j < Zlength marks -> Znth j marks 0 = 0) ->
  sum marks = 0.
Proof.
  induction marks as [|v marks IH]; intros Hz; [reflexivity|].
  assert (Hv : v = 0) by (apply (Hz 0); rewrite Zlength_cons; pose proof (Zlength_nonneg marks); simpl; lia).
  assert (Ht : sum marks = 0).
  { apply IH. intros j Hj. specialize (Hz (j+1)).
    rewrite Zlength_cons in Hz. rewrite Znth_cons in Hz by lia.
    replace (j+1-1) with j in Hz by lia. apply Hz; lia. }
  unfold sum in *. simpl. lia.
Qed.
Lemma ball_mask_counts__selection_exit : forall xs marks,
  Zlength xs = Zlength marks ->
  (forall j, 0 <= j < Zlength marks -> Znth j marks 0 = 0 \/ Znth j marks 0 = 1) ->
  Zlength (map fst (filter (fun vm : Z*Z => Z.eqb (snd vm) 1) (combine xs marks))) = sum marks /\
  Zlength (map fst (filter (fun vm : Z*Z => Z.eqb (snd vm) 0) (combine xs marks))) = Zlength xs - sum marks.
Proof.
  induction xs as [|x xs IH]; destruct marks as [|v marks]; intros Hlen Hb;
    try (rewrite !Zlength_correct in Hlen; simpl in Hlen; lia).
  - split; reflexivity.
  - rewrite !Zlength_cons in Hlen.
    assert (Hv : v = 0 \/ v = 1).
    { specialize (Hb 0). rewrite Zlength_cons in Hb. simpl in Hb.
      apply Hb. pose proof (Zlength_nonneg marks). lia. }
    assert (Ht : forall j, 0 <= j < Zlength marks -> Znth j marks 0 = 0 \/ Znth j marks 0 = 1).
    { intros j Hj. specialize (Hb (j+1)). rewrite Zlength_cons in Hb.
      rewrite Znth_cons in Hb by lia. replace (j+1-1) with j in Hb by lia. apply Hb; lia. }
    destruct (IH marks ltac:(lia) Ht) as [H1 H0].
    destruct Hv as [Hv | Hv]; subst v.
    + change (Zlength (map fst (filter (fun vm : Z*Z => Z.eqb (snd vm) 1) (combine xs marks))) = sum marks /\
        Zlength (x :: map fst (filter (fun vm : Z*Z => Z.eqb (snd vm) 0) (combine xs marks))) = Zlength (x::xs) - sum marks).
      rewrite !Zlength_cons. split; lia.
    + change (Zlength (x :: map fst (filter (fun vm : Z*Z => Z.eqb (snd vm) 1) (combine xs marks))) = 1 + sum marks /\
        Zlength (map fst (filter (fun vm : Z*Z => Z.eqb (snd vm) 0) (combine xs marks))) = Zlength (x::xs) - (1 + sum marks)).
      rewrite !Zlength_cons. split; lia.
Qed.
Lemma ball_marked_counts__selection_exit : forall mid side upto m xs marks,
  0 <= upto <= m -> 0 <= m <= 400 -> Zlength xs = m ->
  BallMarked mid side upto xs marks ->
  Zlength (BallMarkedPart xs marks 0 m 1) = sum marks /\
  Zlength (BallMarkedPart xs marks 0 m 0) = m - sum marks.
Proof.
  intros mid side upto m xs marks Hu Hm Hx (Hl & Hb & Hz & Hside).
  assert (Hpre : sum (sublist 0 m marks) = sum marks).
  { assert (Hsplit : marks = sublist 0 m marks ++ sublist m 400 marks).
    { rewrite <- (sublist_self marks 400 (eq_sym Hl)) at 1. apply sublist_split; lia. }
    assert (Hzero : sum (sublist m 400 marks) = 0).
    { apply ball_sum_zero__selection_exit. intros j Hj.
      rewrite Zlength_sublist in Hj by lia.
      rewrite Znth_sublist by lia. apply Hz; lia. }
    rewrite Hsplit at 2. rewrite sum_app, Hzero. lia. }
  unfold BallMarkedPart. rewrite (sublist_self xs m (eq_sym Hx)).
  assert (Hlen : Zlength xs = Zlength (sublist 0 m marks)).
  { rewrite Zlength_sublist by lia. lia. }
  assert (Hbpre : forall j, 0 <= j < Zlength (sublist 0 m marks) ->
    Znth j (sublist 0 m marks) 0 = 0 \/ Znth j (sublist 0 m marks) 0 = 1).
  { intros j Hj. rewrite Zlength_sublist in Hj by lia.
    rewrite Znth_sublist0 by lia. apply Hb; lia.
  }
  destruct (ball_mask_counts__selection_exit xs (sublist 0 m marks) Hlen Hbpre) as [H1 H0].
  rewrite Hpre in H1, H0. rewrite Hx in H0. auto.
Qed.
Lemma ball_marked_extend__selection_exit : forall mid side i m xs marks,
  0 <= i <= m -> m <= 400 -> BallMarked mid side i xs marks ->
  BallMarked mid side m xs marks.
Proof.
  intros mid side i m xs marks Hi Hm (Hl & Hb & Hz & Hs).
  repeat split; auto.
  - intros; apply Hz; lia.
  - intros j Hj Hmark. destruct (Z_lt_ge_dec j i).
    + apply Hs; auto; lia.
    + specialize (Hz j ltac:(lia)). lia.
Qed.
Lemma ball_chosen_app__selection_exit : forall mid side xs ys,
  BallChosenCount mid side (xs ++ ys) = BallChosenCount mid side xs + BallChosenCount mid side ys.
Proof.
  intros. unfold BallChosenCount, BallSideCount.
  rewrite filter_app, !Zlength_app. destruct (Z.eqb side 1); lia.
Qed.
Lemma ball_selection_complete__selection_exit : forall mid side m xs ys mx my kx selected i,
  0 <= m <= 400 -> 0 <= i <= m -> (side = 0 \/ side = 1) ->
  Zlength xs = m -> Zlength ys = m ->
  0 <= kx <= selected -> selected <= m ->
  kx = sum mx -> kx = Z.min m (BallChosenCount mid side xs) ->
  selected = kx + sum my ->
  sum my = Z.min (m-kx) (BallChosenCount mid side (sublist 0 i ys)) ->
  m <= BallChosenCount mid side (xs ++ ys) ->
  BallMarked mid side m xs mx -> BallMarked mid side i ys my ->
  (i = m \/ selected = m) ->
  selected = m /\ BallSelection mid side m xs ys mx my kx.
Proof.
  intros mid side m xs ys mx my kx selected i Hm Hi Hside Hx Hy Hkx Hsel Hsumx Hcapx Hsumy Hcapy Hmajor Hmx Hmy Hexit.
  assert (Hdone : selected = m).
  { destruct Hexit as [->|Hdone]; auto.
    rewrite (sublist_self ys m (eq_sym Hy)) in Hcapy.
    rewrite ball_chosen_app__selection_exit in Hmajor.
    destruct (Z_le_gt_dec m (BallChosenCount mid side xs)).
    - rewrite Z.min_l in Hcapx by lia. lia.
    - rewrite Z.min_r in Hcapx by lia.
      rewrite Z.min_l in Hcapy by lia. lia. }
  assert (Hmy' : BallMarked mid side m ys my) by (eapply ball_marked_extend__selection_exit; eauto; lia).
  pose proof (ball_marked_counts__selection_exit mid side m m xs mx ltac:(lia) Hm Hx Hmx) as [Hx1 Hx0].
  pose proof (ball_marked_counts__selection_exit mid side m m ys my ltac:(lia) Hm Hy Hmy') as [Hy1 Hy0].
  split; [exact Hdone|]. unfold BallSelection.
  split; [exact Hside|]. split; [lia|].
  split; [exact Hx|]. split; [exact Hy|].
  split; [exact Hmx|]. split; [exact Hmy'|].
  repeat split; lia.
Qed.
Lemma ball_run_empty__selection_exit : forall n m st,
  BallRun n m st [] st.
Proof.
  intros n m st. unfold BallRun. exists [st].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros j Hj. rewrite Zlength_nil in Hj. lia.
Qed.
Lemma ball_stack_cell__selection_exit : forall b h p,
  BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros b h p (Hb & Hrows & Hh) Hp.
  unfold BallStacks, Znth.
  change (nth (Z.to_nat p) (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) ([],0)) =
    sublist 0 (nth (Z.to_nat p) h 0) (nth (Z.to_nat p) b [])).
  rewrite map_nth, combine_nth; auto.
  rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stack_length__selection_exit : forall b h p m,
  BallStorage b h -> 0 <= p < 52 -> 0 <= m <= 400 -> Znth p h 0 = m ->
  Zlength (Znth p (BallStacks b h) []) = m.
Proof.
  intros b h p m Hstore Hp Hm Hheight.
  rewrite (ball_stack_cell__selection_exit b h p Hstore Hp), Hheight.
  destruct Hstore as (Hb & Hrows & Hh).
  assert (Hr : Zlength (Znth p b []) = 400).
  { rewrite Forall_forall in Hrows. apply Hrows.
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia. }
  rewrite Zlength_sublist; lia.
Qed.
Lemma ball_side_bound__selection_exit : forall mid xs,
  0 <= BallSideCount mid xs <= Zlength xs.
Proof.
  intros mid xs. unfold BallSideCount. split; [apply Zlength_nonneg|].
  induction xs as [|v xs IH]; [change (0 <= 0); lia|].
  rewrite Zlength_cons. cbn [filter].
  destruct (Z.leb v mid); rewrite ?Zlength_cons; lia.
Qed.
Lemma ball_stacks_length__pair_shift_y : forall b h,
  BallStorage b h -> Zlength (BallStacks b h) = 52.
Proof.
  intros b h (Hb & Hr & Hh). unfold BallStacks.
  rewrite !Zlength_correct, length_map, length_combine.
  rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stacks_nth__pair_shift_y : forall b h p,
  BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros b h p (Hb & Hr & Hh) Hp.
  unfold BallStacks, Znth.
  change (nth (Z.to_nat p)
    (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) ([],0)) = sublist 0 (nth (Z.to_nat p) h 0) (nth (Z.to_nat p) b [])).
  rewrite map_nth, combine_nth.
  - reflexivity.
  - rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stack_height__pair_shift_y : forall b h p,
  BallStorage b h -> 0 <= p < 52 -> 0 <= Znth p h 0 <= 400 ->
  Zlength (Znth p (BallStacks b h) []) = Znth p h 0.
Proof.
  intros b h p Hs Hp Hheight.
  rewrite ball_stacks_nth__pair_shift_y by assumption.
  destruct Hs as (Hb & Hr & Hh).
  assert (Zlength (Znth p b []) = 400) as Hrow.
  { rewrite Forall_forall in Hr. apply Hr.
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia. }
  rewrite Zlength_sublist; lia.
Qed.
Lemma ball_prefix_restrict__pair_shift_y : forall {A} (l1 l2 : list A) k q,
  0 <= q <= k -> sublist 0 k l1 = sublist 0 k l2 ->
  sublist 0 q l1 = sublist 0 q l2.
Proof.
  intros A l1 l2 k q Hq Heq.
  rewrite <- (Zsublist_Zsublist00 q k l1) by lia.
  rewrite <- (Zsublist_Zsublist00 q k l2) by lia.
  now rewrite Heq.
Qed.
Lemma ball_slice_prefix__pair_shift_y : forall {A} (l1 l2 : list A) lo k,
  0 <= lo <= k -> sublist 0 k l1 = sublist 0 k l2 ->
  sublist lo k l1 = sublist lo k l2.
Proof.
  intros A l1 l2 lo k Hlo Heq.
  rewrite <- (Zsublist_Zsublist0 k k lo l1) by lia.
  rewrite <- (Zsublist_Zsublist0 k k lo l2) by lia.
  now rewrite Heq.
Qed.
Lemma ball_slice_snoc__pair_shift_y : forall {A} (d : A) (old new : list A) lo k,
  0 <= lo <= k -> k < Zlength new ->
  sublist 0 k new = sublist 0 k old ->
  sublist lo (k+1) new = sublist lo k old ++ [Znth k new d].
Proof.
  intros A d old new lo k Hlo Hk Heq.
  rewrite (sublist_split lo (k+1) k new) by lia.
  rewrite (sublist_single d k new) by lia.
  rewrite (ball_slice_prefix__pair_shift_y new old lo k Hlo Heq).
  reflexivity.
Qed.
Lemma ball_run_extend__pair_shift_y : forall n m s ops u op t,
  BallRun n m s ops u -> BallStep n m op u t ->
  BallRun n m s (ops ++ [op]) t.
Proof.
  intros n m s ops u op t (states & Hlen & Hfirst & Hlast & Hsteps) Hstep.
  exists (states ++ [t]).
  rewrite !Zlength_app, !Zlength_cons, !Zlength_nil.
  repeat split.
  - lia.
  - rewrite app_Znth1; [exact Hfirst | pose proof (Zlength_nonneg ops); lia].
  - rewrite app_Znth2 by lia.
    assert (Hend : Zlength ops + Z.succ 0 - Zlength states = 0) by lia.
    rewrite Hend.
    reflexivity.
  - intros j Hj. destruct (Z_lt_ge_dec j (Zlength ops)) as [Hlt|Hge].
    + rewrite (app_Znth1 [] ops [op] j) by lia.
      rewrite (app_Znth1 [] states [t] j) by lia.
      rewrite (app_Znth1 [] states [t] (j+1)) by lia.
      apply Hsteps. lia.
    + assert (j = Zlength ops) by lia. subst j.
      rewrite (app_Znth2 [] ops [op]) by lia.
      replace (Zlength ops - Zlength ops) with 0 by lia.
      rewrite (app_Znth1 [] states [t] (Zlength ops)) by lia.
      rewrite (app_Znth2 [] states [t] (Zlength ops+1)) by lia.
      replace (Zlength ops + 1 - Zlength states) with 0 by lia.
      change (BallStep n m op (Znth (Zlength ops) states []) t).
      rewrite Hlast. exact Hstep.
Qed.
Lemma ball_step_shape__pair_shift_y : forall n m y e s t,
  BallStep n m [y;e] s t ->
  0 < Zlength (Znth y s []) /\ Zlength (Znth e s []) < m /\
  t = replace_Znth e (Znth e s [] ++ [Znth (Zlength (Znth y s [])-1) (Znth y s []) 0])
    (replace_Znth y (sublist 0 (Zlength (Znth y s [])-1) (Znth y s [])) s).
Proof.
  intros n m y e s t (a & b & Hop & Ha & Hb & Hne & Hpos & Hroom & Ht).
  inversion Hop; subst. auto.
Qed.
Lemma ball_transfer_step__pair_shift_y : forall m i x y e s t ys,
  Zlength s = 52 -> 0 <= x < 52 -> 0 <= y < 52 -> 0 <= e < 52 ->
  x <> y -> x <> e -> y <> e ->
  0 <= i < m -> Zlength ys = m ->
  Znth y s [] = sublist 0 (m-i) ys ->
  Znth e s [] = rev (sublist (m-i) m ys) ->
  BallStep 50 m [y;e] s t ->
  Znth e t [] = rev (sublist (m-(i+1)) m ys) /\
  Znth y t [] = sublist 0 (m-(i+1)) ys /\
  Znth x t [] = Znth x s [].
Proof.
  intros m i x y e s t ys Hs Hx Hy He Hxy Hxe Hye Hi Hys Hsy Hse Hstep.
  destruct (ball_step_shape__pair_shift_y 50 m y e s t Hstep) as (Hpos & Hroom & Ht).
  assert (Zlength (Znth y s []) = m-i) as Hlen.
  { rewrite Hsy, Zlength_sublist; lia. }
  rewrite Hlen in Ht. subst t.
  rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
  rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  rewrite Znth_replace_Znth_Same by lia.
  rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  rewrite Hsy, Hse.
  split.
  - replace (m-(i+1)) with (m-i-1) by lia.
    rewrite (sublist_split (m-i-1) m (m-i) ys) by lia.
    assert (Hsingle : sublist (m-i-1) (m-i) ys = [Znth (m-i-1) ys 0]).
    { transitivity (sublist (m-i-1) ((m-i-1)+1) ys).
      - f_equal; lia.
      - apply sublist_single; lia. }
    rewrite Hsingle.
    rewrite rev_app_distr. cbn [rev].
    rewrite Znth_sublist0 by lia. reflexivity.
  - split.
    + rewrite Zsublist_Zsublist00 by lia. f_equal; lia.
    + reflexivity.
Qed.
Lemma ball_sublist_oob__pair_shift_y : forall {A} (l : list A) p,
  Zlength l <= p -> sublist p (p+1) l = [].
Proof.
  intros A l p H. unfold sublist. apply skipn_all2.
  rewrite length_firstn. rewrite Zlength_correct in H. lia.
Qed.
Lemma ball_frame_trans__pair_shift_y : forall {A} region (s t u : list A),
  BallFrame region s t -> BallFrame region t u -> BallFrame region s u.
Proof.
  unfold BallFrame. intros A region s t u Hst Htu p Hp Hout.
  rewrite Htu, Hst; auto.
Qed.
Lemma ball_frame_replace__pair_shift_y : forall {A} region (s : list A) p v,
  Zlength s = 52 -> 0 <= p < 52 -> In p region ->
  BallFrame region s (replace_Znth p v s).
Proof.
  intros A region s p v Hs Hp Hin q Hq Hout.
  destruct (Z_lt_ge_dec q 52).
  - rewrite (sublist_single v q (replace_Znth p v s)) by (rewrite Zlength_replace_Znth; lia).
    rewrite (sublist_single v q s) by lia.
    rewrite Znth_replace_Znth_Diff by (try lia; intro Heq; subst; contradiction).
    reflexivity.
  - rewrite !ball_sublist_oob__pair_shift_y by (rewrite ?Zlength_replace_Znth; lia).
    reflexivity.
Qed.
Lemma ball_step_frame__pair_shift_y : forall n m x y e s t,
  Zlength s = 52 -> 0 <= y < 52 -> 0 <= e < 52 ->
  BallStep n m [y;e] s t -> BallFrame [x;y;e] s t.
Proof.
  intros n m x y e s t Hs Hy He Hstep.
  destruct (ball_step_shape__pair_shift_y n m y e s t Hstep) as (_ & _ & ->).
  eapply (ball_frame_trans__pair_shift_y [x;y;e] s
    (replace_Znth y (sublist 0 (Zlength (Znth y s [])-1) (Znth y s [])) s)).
  - apply ball_frame_replace__pair_shift_y; [exact Hs | exact Hy | simpl; auto].
  - apply ball_frame_replace__pair_shift_y.
    + rewrite Zlength_replace_Znth. exact Hs.
    + exact He.
    + simpl; auto.
Qed.
Lemma ball_login_snoc__pair_shift_y : forall x y e ops,
  BallLogIn [x;y;e] ops -> BallLogIn [x;y;e] (ops ++ [[y;e]]).
Proof.
  intros x y e ops H. unfold BallLogIn in *. apply Forall_app. split; auto.
  constructor.
  - exists y,e. split; [reflexivity |]. split.
    + right. left. reflexivity.
    + right. right. left. reflexivity.
  - constructor.
Qed.
Lemma ball_heights_shift__pair_shift_y : forall m y e b h h1 t,
  BallStorage b h -> 0 <= y < 52 -> 0 <= e < 52 -> y <> e ->
  0 <= Znth y h 0 <= m -> 0 <= Znth e h 0 <= m -> m <= 400 ->
  BallStep 50 m [y;e] (BallStacks b h) t ->
  h1 = replace_Znth e (Znth e h 0+1) (replace_Znth y (Znth y h 0-1) h) ->
  0 <= Znth y h1 0 <= m /\ 0 <= Znth e h1 0 <= m.
Proof.
  intros m y e b h h1 t Hstore Hy He Hye Hhy Hhe Hm Hstep Hh1.
  destruct (ball_step_shape__pair_shift_y 50 m y e _ _ Hstep) as (Hpos & Hroom & _).
  rewrite ball_stack_height__pair_shift_y in Hpos by (auto; lia).
  rewrite ball_stack_height__pair_shift_y in Hroom by (auto; lia).
  destruct Hstore as (_ & _ & Hh). subst h1.
  rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
  rewrite !Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
  lia.
Qed.
Lemma ball_Zlength_rev__pair_shift_y : forall {A} (l : list A),
  Zlength (rev l) = Zlength l.
Proof. intros A l. rewrite !Zlength_correct, rev_length. reflexivity. Qed.
Lemma ball_stage_heights__pair_shift_y : forall m i y e b h ys,
  BallStorage b h -> 0 <= y < 52 -> 0 <= e < 52 ->
  0 <= Znth y h 0 <= m -> 0 <= Znth e h 0 <= m -> m <= 400 ->
  0 <= i <= m -> Zlength ys = m ->
  Znth y (BallStacks b h) [] = sublist 0 (m-i) ys ->
  Znth e (BallStacks b h) [] = rev (sublist (m-i) m ys) ->
  Znth y h 0 = m-i /\ Znth e h 0 = i.
Proof.
  intros m i y e b h ys Hstore Hy He Hhy Hhe Hm Hi Hys Hsy Hse.
  pose proof (ball_stack_height__pair_shift_y b h y Hstore Hy ltac:(lia)) as Hly.
  pose proof (ball_stack_height__pair_shift_y b h e Hstore He ltac:(lia)) as Hle.
  rewrite Hsy, Zlength_sublist in Hly by lia.
  rewrite Hse, ball_Zlength_rev__pair_shift_y, Zlength_sublist in Hle by lia.
  lia.
Qed.
Lemma ball_marked_empty__pair_shift_y : forall xs marks lo hi bit,
  hi <= lo -> BallMarkedPart xs marks lo hi bit = [].
Proof.
  intros xs marks lo hi bit H. unfold BallMarkedPart.
  rewrite (Zsublist_nil xs lo hi H). reflexivity.
Qed.
Lemma ball_selection_lengths__pair_shift_y : forall mid side m xs ys mx my k,
  BallSelection mid side m xs ys mx my k -> Zlength xs = m /\ Zlength ys = m.
Proof. intros. unfold BallSelection in H. tauto. Qed.
Lemma ball_stacks_length__pair_route_x : forall b h,
  BallStorage b h -> Zlength (BallStacks b h) = 52.
Proof.
  intros b h (Hb & Hr & Hh). unfold BallStacks.
  rewrite !Zlength_correct, length_map, length_combine.
  rewrite Zlength_correct in Hb,Hh. lia.
Qed.
Lemma ball_stack_at__pair_route_x : forall b h p,
  BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros b h p (Hb & Hr & Hh) Hp.
  unfold BallStacks, Znth.
  change (nth (Z.to_nat p)
    (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) ([],0)) = sublist 0 (nth (Z.to_nat p) h 0) (nth (Z.to_nat p) b [])).
  rewrite map_nth, combine_nth.
  - reflexivity.
  - rewrite Zlength_correct in Hb,Hh. lia.
Qed.
Lemma ball_stack_height__pair_route_x : forall b h p,
  BallStorage b h -> 0 <= p < 52 -> 0 <= Znth p h 0 <= 400 ->
  Zlength (Znth p (BallStacks b h) []) = Znth p h 0.
Proof.
  intros b h p Hs Hp Hh. rewrite ball_stack_at__pair_route_x by auto.
  destruct Hs as (Hb & Hr & Hl).
  assert (Zlength (Znth p b []) = 400).
  { apply Forall_forall with (x:=Znth p b []) in Hr; auto.
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia. }
  rewrite Zlength_sublist by lia. lia.
Qed.
Lemma ball_prefix_transport__pair_route_x : forall A (l l' : list A) a b c,
  0 <= a -> a <= b -> b <= c ->
  sublist 0 c l = sublist 0 c l' -> sublist a b l = sublist a b l'.
Proof.
  intros. rewrite <- (Zsublist_Zsublist0 b c a l) by lia.
  rewrite H2. rewrite Zsublist_Zsublist0 by lia. reflexivity.
Qed.
Lemma ball_cell_replace__pair_route_x : forall A (l : list A) (d:A) i p v,
  0 <= i < Zlength l -> 0 <= p -> p <> i ->
  sublist p (p+1) (replace_Znth i v l) = sublist p (p+1) l.
Proof.
  intros A l d i p v Hi Hp Hpi.
  destruct (Z_lt_ge_dec p (Zlength l)).
  - rewrite (sublist_single d) by (rewrite ?Zlength_replace_Znth; lia).
    rewrite (sublist_single d) by lia.
    rewrite Znth_replace_Znth_Diff by lia. reflexivity.
  - unfold sublist. apply eq_trans with ([] : list A).
    + apply skipn_all2. rewrite length_firstn.
      pose proof (Zlength_replace_Znth l i v). rewrite !Zlength_correct in *. lia.
    + symmetry. apply skipn_all2. rewrite length_firstn.
      rewrite Zlength_correct in *. lia.
Qed.
Lemma ball_step_shape__pair_route_x : forall n m x y s t,
  BallStep n m [x;y] s t ->
  x <> y /\ 0 < Zlength (Znth x s []) /\ Zlength (Znth y s []) < m /\
  t = replace_Znth y (Znth y s [] ++ [Znth (Zlength (Znth x s [])-1) (Znth x s []) 0])
      (replace_Znth x (sublist 0 (Zlength (Znth x s [])-1) (Znth x s [])) s).
Proof.
  intros n m x y s t (a & b & Hop & Ha & Hb & Hab & Hx & Hy & Ht).
  inversion Hop; subst. auto.
Qed.
Lemma ball_marked_split__pair_route_x : forall xs marks lo mid hi bit,
  0 <= lo <= mid -> mid <= hi -> hi <= Zlength xs -> hi <= Zlength marks ->
  BallMarkedPart xs marks lo hi bit =
    BallMarkedPart xs marks lo mid bit ++ BallMarkedPart xs marks mid hi bit.
Proof.
  intros. unfold BallMarkedPart.
  rewrite (sublist_split lo hi mid xs) by lia.
  rewrite (sublist_split lo hi mid marks) by lia.
  rewrite combine_app.
  - rewrite filter_app, map_app. reflexivity.
  - rewrite !sublist_length by lia. reflexivity.
Qed.
Lemma ball_marked_suffix_step__pair_route_x : forall xs marks i m bit,
  0 <= i < m -> m <= Zlength xs -> m <= Zlength marks ->
  BallMarkedPart xs marks i m bit =
    (if Z.eqb (Znth i marks 0) bit then [Znth i xs 0] else []) ++
    BallMarkedPart xs marks (i+1) m bit.
Proof.
  intros. rewrite (ball_marked_split__pair_route_x xs marks i (i+1) m bit) by lia.
  unfold BallMarkedPart at 1.
  rewrite (sublist_single 0) by lia. rewrite (sublist_single 0) by lia.
  simpl. destruct (Z.eqb (Znth i marks 0) bit); reflexivity.
Qed.
Lemma ball_marked_suffix_bound__pair_route_x : forall xs marks i m bit total,
  0 <= i < m -> m <= Zlength xs -> m <= Zlength marks ->
  Znth i marks 0 = bit ->
  Zlength (BallMarkedPart xs marks 0 m bit) = total ->
  Zlength (BallMarkedPart xs marks (i+1) m bit) < total.
Proof.
  intros xs marks i m bit total Hi Hx Hm He Hlen.
  rewrite (ball_marked_split__pair_route_x xs marks 0 i m bit) in Hlen by lia.
  rewrite (ball_marked_suffix_step__pair_route_x xs marks i m bit) in Hlen by lia.
  rewrite He,Z.eqb_refl in Hlen.
  rewrite !Zlength_app, Zlength_cons,Zlength_nil in Hlen.
  pose proof (Zlength_nonneg (BallMarkedPart xs marks 0 i bit)). lia.
Qed.
Lemma ball_run_extend__pair_route_x : forall n m s ops t u op,
  BallRun n m s ops t -> BallStep n m op t u -> BallRun n m s (ops++[op]) u.
Proof.
  intros n m s ops t u op (states & Hlen & Hstart & Hend & Hsteps) Hstep.
  exists (states++[u]).
  rewrite !Zlength_app, !Zlength_cons, !Zlength_nil.
  split; [lia|]. split.
  - rewrite app_Znth1 by (pose proof (Zlength_nonneg ops); lia). exact Hstart.
  - split.
    + replace (Zlength ops + (1+0)) with (Zlength states) by lia.
      rewrite app_Znth2 by lia. replace (Zlength states-Zlength states) with 0 by lia.
      change (Znth (Zlength ops+1-Zlength states) [u] [] = u).
      replace (Zlength ops+1-Zlength states) with 0 by lia. reflexivity.
    + intros j Hj. destruct (Z_lt_ge_dec j (Zlength ops)).
      * rewrite app_Znth1 by lia.
        rewrite !app_Znth1 by lia. apply Hsteps. lia.
      * assert (j = Zlength ops) by lia. subst j.
        rewrite app_Znth2 by lia. replace (Zlength ops-Zlength ops) with 0 by lia.
        rewrite app_Znth1 by lia.
        replace (Zlength ops+1) with (Zlength states) by lia.
        rewrite app_Znth2 by lia. replace (Zlength states-Zlength states) with 0 by lia.
        simpl. rewrite Hend. exact Hstep.
Qed.
Lemma ball_frame_trans__pair_route_x : forall A region (s t u:list A),
  BallFrame region s t -> BallFrame region t u -> BallFrame region s u.
Proof.
  unfold BallFrame. intros A region s t u Hst Htu p Hp Hout.
  transitivity (sublist p (p+1) t); [apply Htu|apply Hst]; auto.
Qed.
Lemma ball_frame_replace__pair_route_x : forall A region (s:list A) (d:A) i v,
  0 <= i < Zlength s -> In i region -> BallFrame region s (replace_Znth i v s).
Proof.
  unfold BallFrame. intros A region s d i v Hi Hin p Hp Hout.
  apply (ball_cell_replace__pair_route_x A s d); auto. intros E; subst. contradiction.
Qed.
Lemma ball_step_frame__pair_route_x : forall n m x y e s t,
  0 <= x < Zlength s -> 0 <= y < Zlength s ->
  BallStep n m [x;y] s t -> BallFrame [x;y;e] s t.
Proof.
  intros n m x y e s t Hx Hy Hstep.
  apply ball_step_shape__pair_route_x in Hstep.
  destruct Hstep as (_ & _ & _ & ->).
  eapply ball_frame_trans__pair_route_x with (t:=replace_Znth x (sublist 0 (Zlength (Znth x s [])-1) (Znth x s [])) s).
  - apply (ball_frame_replace__pair_route_x _ _ _ []); simpl; auto.
  - apply (ball_frame_replace__pair_route_x _ _ _ []); simpl; auto.
    rewrite Zlength_replace_Znth. exact Hy.
Qed.
Lemma ball_step_stacks__pair_route_x : forall n m x y e s t,
  0 <= x < Zlength s -> 0 <= y < Zlength s -> 0 <= e < Zlength s ->
  x <> e -> y <> e -> BallStep n m [x;y] s t ->
  Znth x t [] = sublist 0 (Zlength (Znth x s [])-1) (Znth x s []) /\
  Znth y t [] = Znth y s [] ++ [Znth (Zlength (Znth x s [])-1) (Znth x s []) 0] /\
  Znth e t [] = Znth e s [].
Proof.
  intros n m x y e s t Hx Hy He Hxe Hye Hstep.
  apply ball_step_shape__pair_route_x in Hstep.
  destruct Hstep as (Hxy & _ & _ & ->).
  split.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - split.
    + rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia). reflexivity.
    + rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia). reflexivity.
Qed.
Lemma ball_step_heights__pair_route_x : forall n m x y e b h b' h',
  BallStorage b h -> 0 <= x < 52 -> 0 <= y < 52 -> 0 <= e < 52 ->
  x <> y -> x <> e -> y <> e -> m <= 400 ->
  0 <= Znth x h 0 <= m -> 0 <= Znth y h 0 <= m -> 0 <= Znth e h 0 <= m ->
  BallStep n m [x;y] (BallStacks b h) (BallStacks b' h') ->
  h' = replace_Znth y (Znth y h 0+1) (replace_Znth x (Znth x h 0-1) h) ->
  (0 <= Znth x h' 0 <= m) /\ (0 <= Znth y h' 0 <= m) /\ (0 <= Znth e h' 0 <= m).
Proof.
  intros n m x y e b h b' h' Hs Hx Hy He Hxy Hxe Hye Hm Hhx Hhy Hhe Hstep ->.
  apply ball_step_shape__pair_route_x in Hstep.
  destruct Hstep as (_ & Hpos & Hroom & _).
  rewrite (ball_stack_height__pair_route_x b h x) in Hpos by (auto; lia).
  rewrite (ball_stack_height__pair_route_x b h y) in Hroom by (auto; lia).
  destruct Hs as (_ & _ & Hlen).
  repeat first [rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia) | rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia)].
  lia.
Qed.
Lemma ball_slice_extend__pair_route_x : forall A (old new : list A) d a k,
  0 <= a <= k -> k < Zlength new ->
  sublist 0 k new = sublist 0 k old ->
  sublist a (k+1) new = sublist a k old ++ [Znth k new d].
Proof.
  intros. rewrite (sublist_split a (k+1) k new) by lia.
  rewrite (ball_prefix_transport__pair_route_x A new old a k k) by (auto; lia).
  rewrite (sublist_single d) by lia. reflexivity.
Qed.
Lemma ball_log_extend__pair_route_x : forall old new a k x y e,
  0 <= a <= k -> k < Zlength new ->
  sublist 0 k new = sublist 0 k old -> Znth k new [] = [x;y] ->
  BallLogIn [x;y;e] (sublist a k old) ->
  BallLogIn [x;y;e] (sublist a (k+1) new).
Proof.
  intros. rewrite (ball_slice_extend__pair_route_x _ old new [] a k) by auto.
  rewrite H2. unfold BallLogIn in *. apply Forall_app. split; auto.
  constructor; [exists x,y; simpl; auto|constructor].
Qed.
Lemma ball_selection_marks__pair_route_x : forall mid side m xs ys mx my k i,
  BallSelection mid side m xs ys mx my k -> 0 <= i < m -> m <= 400 ->
  Zlength xs = m /\ Zlength ys = m /\ Zlength mx = 400 /\
  (Znth i mx 0 = 0 \/ Znth i mx 0 = 1).
Proof.
  intros mid side m xs ys mx my k i H Hi Hm.
  destruct H as (_ & _ & Hx & Hy & Hmx & _).
  destruct Hmx as (Hlen & Hb & _). repeat split; auto. apply Hb; lia.
Qed.
Lemma ball_rev_length__pair_route_x : forall A (l:list A), Zlength (rev l) = Zlength l.
Proof. intros. rewrite !Zlength_correct, length_rev. reflexivity. Qed.
Lemma ball_frame_mono__pair_route_x : forall A (r r':list Z) (s t:list A),
  incl r r' -> BallFrame r s t -> BallFrame r' s t.
Proof. unfold incl,BallFrame. intros A r r' s t Hi Hf p Hp Hout.
  apply Hf; auto.
Qed.
Lemma ball_stack_length__pair_restore_unmarked b h p :
  BallStorage b h -> 0 <= p < 52 -> 0 <= Znth p h 0 <= 400 ->
  Zlength (Znth p (BallStacks b h) []) = Znth p h 0.
Proof.
  intros (Hb & Hr & Hh) Hp Hph.
  assert (Heq : length b = length h) by (rewrite !Zlength_correct in *; lia).
  assert (Hrow : Zlength (Znth p b []) = 400).
  { rewrite Forall_forall in Hr. apply Hr. unfold Znth. apply nth_In.
    rewrite Zlength_correct in Hb. lia. }
  unfold BallStacks, Znth.
  change (Zlength (nth (Z.to_nat p)
    (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) ([],0))) =
    nth (Z.to_nat p) h 0).
  rewrite map_nth, combine_nth by exact Heq.
  simpl fst; simpl snd. apply Zlength_sublist0. unfold Znth in *. lia.
Qed.
Lemma ball_stacks_length__pair_restore_unmarked b h :
  BallStorage b h -> Zlength (BallStacks b h) = 52.
Proof.
  intros (Hb & Hr & Hh). unfold BallStacks.
  rewrite !Zlength_correct, length_map, length_combine.
  rewrite Zlength_correct in Hb,Hh. lia.
Qed.
Lemma ball_sublist_empty__pair_restore_unmarked {A} (l : list A) a b :
  b <= a -> sublist a b l = [].
Proof.
  intros H. unfold sublist. apply skipn_all2. rewrite length_firstn. lia.
Qed.
Lemma ball_prefix_restrict__pair_restore_unmarked {A} (l r : list A) a b :
  0 <= a <= b -> sublist 0 b l = sublist 0 b r ->
  sublist 0 a l = sublist 0 a r.
Proof.
  intros Hab H. unfold sublist in *. simpl in *.
  apply (f_equal (firstn (Z.to_nat a))) in H.
  rewrite !firstn_firstn, Nat.min_l in H by lia. exact H.
Qed.
Lemma ball_slice_prefix__pair_restore_unmarked {A} (l r : list A) a b :
  sublist 0 b l = sublist 0 b r -> sublist a b l = sublist a b r.
Proof.
  unfold sublist. simpl. intros H. rewrite H. reflexivity.
Qed.
Lemma ball_onecell_replace__pair_restore_unmarked {A} (l : list A) i p v :
  0 <= i < Zlength l -> 0 <= p -> i <> p ->
  sublist p (p+1) (replace_Znth i v l) = sublist p (p+1) l.
Proof.
  intros Hi Hp Hne. destruct (Z_lt_ge_dec p (Zlength l)).
  - rewrite (sublist_single v), (sublist_single v) by
      (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Diff by lia. reflexivity.
  - assert (HR : length (replace_Znth i v l) = length l).
    { pose proof (Zlength_replace_Znth l i v). rewrite !Zlength_correct in *. lia. }
    unfold sublist. rewrite !skipn_all2; auto;
      rewrite length_firstn; rewrite ?HR; rewrite !Zlength_correct in *; lia.
Qed.
Lemma ball_frame_replace__pair_restore_unmarked {A} (l : list A) region i v :
  In i region -> 0 <= i < Zlength l ->
  BallFrame region l (replace_Znth i v l).
Proof.
  intros Hin Hi p Hp Hout. apply ball_onecell_replace__pair_restore_unmarked;
    auto. intros Heq; subst; contradiction.
Qed.
Lemma ball_frame_trans__pair_restore_unmarked {A} region (s t u : list A) :
  BallFrame region s t -> BallFrame region t u -> BallFrame region s u.
Proof. intros Hst Htu p Hp Hout. rewrite Htu,Hst; auto. Qed.
Lemma ball_step_shape__pair_restore_unmarked n m x y s t :
  BallStep n m [x;y] s t ->
  0 < Zlength (Znth x s []) /\ Zlength (Znth y s []) < m /\
  t = replace_Znth y
    (Znth y s [] ++ [Znth (Zlength (Znth x s []) - 1) (Znth x s []) 0])
    (replace_Znth x (sublist 0 (Zlength (Znth x s []) - 1) (Znth x s [])) s).
Proof.
  intros (a & b & Heq & Ha & Hb & Hne & Hpos & Hcap & Ht).
  inversion Heq; subst. auto.
Qed.
Lemma ball_run_snoc__pair_restore_unmarked n m s ops t u op :
  BallRun n m s ops t -> BallStep n m op t u ->
  BallRun n m s (ops ++ [op]) u.
Proof.
  intros (states & Hlen & Hfirst & Hlast & Hsteps) Hstep.
  exists (states ++ [u]).
  assert (Hops : 0 <= Zlength ops) by apply Zlength_nonneg.
  repeat split.
  - rewrite !Zlength_app, !Zlength_cons, !Zlength_nil. lia.
  - unfold Znth in *. rewrite app_nth1 by (rewrite !Zlength_correct in *; lia). exact Hfirst.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    unfold Znth. rewrite app_nth2 by (rewrite !Zlength_correct in *; lia).
    match goal with |- nth ?idx _ _ = _ =>
      assert (Hidx : idx = 0%nat) by (rewrite !Zlength_correct in *; lia);
      rewrite Hidx
    end. reflexivity.
  - intros j Hj. rewrite Zlength_app,Zlength_cons,Zlength_nil in Hj.
    destruct (Z_lt_ge_dec j (Zlength ops)).
    + unfold Znth in *. rewrite !app_nth1 by (rewrite !Zlength_correct in *; lia).
      apply Hsteps. lia.
    + assert (Hj_eq : j = Zlength ops) by lia. subst j.
      unfold Znth in *. rewrite (app_nth2 ops [op]) by (rewrite !Zlength_correct in *; lia).
      rewrite (app_nth1 states [u]) by (rewrite !Zlength_correct in *; lia).
      rewrite (app_nth2 states [u]) by (rewrite !Zlength_correct in *; lia).
      replace (Z.to_nat (Zlength ops) - length ops)%nat with 0%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength ops + 1) - length states)%nat with 0%nat by
        (rewrite !Zlength_correct in *; lia).
      simpl. rewrite Hlast. exact Hstep.
Qed.
Lemma ball_run_extend__pair_restore_unmarked n m s t u oldlog newlog a k op :
  0 <= a <= k -> k+1 <= Zlength newlog ->
  sublist 0 k newlog = sublist 0 k oldlog -> Znth k newlog [] = op ->
  BallRun n m s (sublist a k oldlog) t -> BallStep n m op t u ->
  BallRun n m s (sublist a (k+1) newlog) u.
Proof.
  intros Hab Hlen Hprefix Hrow Hrun Hstep.
  rewrite (sublist_split a (k+1) k) by lia.
  rewrite (ball_slice_prefix__pair_restore_unmarked newlog oldlog a k Hprefix).
  rewrite (sublist_single []) by lia. rewrite Hrow.
  eapply ball_run_snoc__pair_restore_unmarked; eauto.
Qed.
Lemma ball_rev_length__pair_restore_unmarked {A} (l : list A) :
  Zlength (rev l) = Zlength l.
Proof. rewrite !Zlength_correct, length_rev. reflexivity. Qed.
Lemma ball_pop_snoc__pair_restore_unmarked (l : list Z) v :
  sublist 0 (Zlength (l++[v])-1) (l++[v]) = l /\
  Znth (Zlength (l++[v])-1) (l++[v]) 0 = v.
Proof.
  rewrite Zlength_app,Zlength_cons,Zlength_nil.
  match goal with |- sublist 0 ?k _ = _ /\ _ =>
    assert (Hk : k = Zlength l) by lia; rewrite Hk
  end.
  split; [apply sublist_app_exact1|].
  unfold Znth. rewrite app_nth2 by (rewrite Zlength_correct; lia).
  rewrite Zlength_correct,Nat2Z.id,Nat.sub_diag. reflexivity.
Qed.
Lemma ball_restore_unmarked_step__pair_restore_unmarked n m x y e s t A B C i L :
  Zlength s = 52 -> 0 <= x < 52 -> 0 <= y < 52 -> 0 <= e < 52 ->
  x <> y -> x <> e -> y <> e -> Zlength A = L -> 0 <= i < L ->
  Znth x s [] = sublist 0 i A -> Znth y s [] = B ->
  Znth e s [] = C ++ rev (sublist i L A) ->
  BallStep n m [e;x] s t ->
  Znth e t [] = C ++ rev (sublist (i+1) L A) /\
  Znth y t [] = B /\ Znth x t [] = sublist 0 (i+1) A.
Proof.
  intros Hlen Hx Hy He Hxy Hxe Hye HA Hi SX SY SE Step.
  destruct (ball_step_shape__pair_restore_unmarked n m e x s t Step)
    as (Hpos & Hcap & ST).
  assert (SU : sublist i L A = [Znth i A 0] ++ sublist (i+1) L A).
  { rewrite (sublist_split i L (i+1)) by lia.
    rewrite (sublist_single 0) by lia. reflexivity. }
  assert (SV : Znth e s [] = (C ++ rev (sublist (i+1) L A)) ++ [Znth i A 0]).
  { rewrite SE,SU,rev_app_distr. simpl. rewrite app_assoc. reflexivity. }
  destruct (ball_pop_snoc__pair_restore_unmarked
    (C ++ rev (sublist (i+1) L A)) (Znth i A 0)) as (Pop & Top).
  rewrite ST. repeat split.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Same by lia. rewrite SV. exact Pop.
  - rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    exact SY.
  - rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
    rewrite SX,SV,Top. rewrite (sublist_split 0 (i+1) i) by lia.
    rewrite (sublist_single 0) by lia. reflexivity.
Qed.
Lemma ball_step_frame__pair_restore_unmarked n m x y region s t :
  Zlength s = 52 -> 0 <= x < 52 -> 0 <= y < 52 ->
  In x region -> In y region -> BallStep n m [x;y] s t ->
  BallFrame region s t.
Proof.
  intros Hlen Hx Hy Xin Yin Hstep.
  destruct (ball_step_shape__pair_restore_unmarked n m x y s t Hstep)
    as (_ & _ & Ht). rewrite Ht.
  eapply ball_frame_trans__pair_restore_unmarked with
    (t := replace_Znth x (sublist 0 (Zlength (Znth x s []) - 1) (Znth x s [])) s).
  - apply ball_frame_replace__pair_restore_unmarked; eauto; lia.
  - apply ball_frame_replace__pair_restore_unmarked; eauto.
    rewrite Zlength_replace_Znth. lia.
Qed.
Lemma ball_log_extend__pair_restore_unmarked region oldlog newlog a k x y :
  0 <= a <= k -> k+1 <= Zlength newlog ->
  sublist 0 k newlog = sublist 0 k oldlog -> Znth k newlog [] = [x;y] ->
  In x region -> In y region -> BallLogIn region (sublist a k oldlog) ->
  BallLogIn region (sublist a (k+1) newlog).
Proof.
  intros Hab Hlen Hprefix Hrow Hx Hy Hlog.
  rewrite (sublist_split a (k+1) k) by lia.
  rewrite (ball_slice_prefix__pair_restore_unmarked newlog oldlog a k Hprefix).
  rewrite (sublist_single []) by lia. rewrite Hrow.
  apply Forall_app. split; [exact Hlog|]. constructor; [|constructor].
  exists x,y. auto.
Qed.
Lemma ball_call_heights__pair_restore_unmarked b h x e A C i L m :
  BallStorage b h -> 0 <= x < 52 -> 0 <= e < 52 ->
  0 <= Znth x h 0 <= m -> 0 <= Znth e h 0 <= m -> m <= 400 ->
  Zlength A = L -> 0 <= i < L -> L <= m ->
  Znth x (BallStacks b h) [] = sublist 0 i A ->
  Znth e (BallStacks b h) [] = C ++ rev (sublist i L A) ->
  0 < Znth e h 0 /\ Znth x h 0 < m.
Proof.
  intros Storage Hx He Hhx Hhe Hm HA Hi HL SX SE.
  pose proof (ball_stack_length__pair_restore_unmarked b h x Storage Hx ltac:(lia)) as LX.
  pose proof (ball_stack_length__pair_restore_unmarked b h e Storage He ltac:(lia)) as LE.
  rewrite SX, Zlength_sublist in LX by lia.
  rewrite SE,Zlength_app,ball_rev_length__pair_restore_unmarked,Zlength_sublist in LE by lia.
  pose proof (Zlength_nonneg C). lia.
Qed.
Lemma ball_frame_trans__pair_restore_marked {A : Type}
    (r : list Z) (s t u : list A) :
  BallFrame r s t -> BallFrame r t u -> BallFrame r s u.
Proof.
  unfold BallFrame. intros Hst Htu p Hp Hout.
  rewrite (Htu p Hp Hout). apply Hst; assumption.
Qed.
Lemma ball_log_in_app__pair_restore_marked r a b :
  BallLogIn r a -> BallLogIn r b -> BallLogIn r (a ++ b).
Proof.
  unfold BallLogIn. intros Ha Hb. apply Forall_app. split; assumption.
Qed.
Lemma ball_step_unroll__pair_restore_marked n m x y s t :
  BallStep n m [x; y] s t ->
  0 < Zlength (Znth x s []) /\ Zlength (Znth y s []) < m /\
  t = replace_Znth y
    (Znth y s [] ++ [Znth (Zlength (Znth x s []) - 1) (Znth x s []) 0])
    (replace_Znth x (sublist 0 (Zlength (Znth x s []) - 1) (Znth x s [])) s).
Proof.
  unfold BallStep. intros (a & b & Hop & Ha & Hb & Hab & Hx & Hy & Ht).
  inversion Hop; subst. repeat split; assumption.
Qed.
Lemma ball_nth_combine__pair_restore_marked {A B : Type}
    (l : list A) (h : list B) n d e :
  length l = length h ->
  nth n (combine l h) (d,e) = (nth n l d, nth n h e).
Proof.
  revert l h. induction n; intros l h Hlen; destruct l, h;
    simpl in *; try congruence; auto.
Qed.
Lemma ball_stacks_length__pair_restore_marked b h :
  BallStorage b h -> Zlength (BallStacks b h) = 52.
Proof.
  intros (Hb & Hrows & Hh). unfold BallStacks.
  rewrite !Zlength_correct in *. rewrite length_map, length_combine. lia.
Qed.
Lemma ball_stacks_cell__pair_restore_marked b h p :
  BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros (Hb & Hrows & Hh) Hp.
  rewrite !Zlength_correct in Hb, Hh.
  unfold BallStacks, Znth.
  rewrite (map_nth_len _ _ _ _ _ (@nil Z) (@nil Z,0)).
  - rewrite ball_nth_combine__pair_restore_marked by lia. reflexivity.
  - rewrite length_combine. lia.
Qed.
Lemma ball_stack_height__pair_restore_marked b h p :
  BallStorage b h -> 0 <= p < 52 -> 0 <= Znth p h 0 <= 400 ->
  Zlength (Znth p (BallStacks b h) []) = Znth p h 0.
Proof.
  intros Hs Hp Hheight.
  rewrite ball_stacks_cell__pair_restore_marked by assumption.
  destruct Hs as (Hb & Hrows & Hh).
  assert (Hrow : Zlength (Znth p b []) = 400).
  { rewrite Forall_forall in Hrows. apply Hrows.
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia. }
  rewrite Zlength_sublist by lia. lia.
Qed.
Lemma ball_Zlength_rev__pair_restore_marked {A : Type} (a : list A) :
  Zlength (rev a) = Zlength a.
Proof. rewrite !Zlength_correct, length_rev. reflexivity. Qed.
Lemma ball_sublist_out__pair_restore_marked {A : Type} (l : list A) lo hi :
  Zlength l <= lo -> sublist lo hi l = [].
Proof.
  intros H. unfold sublist. apply skipn_all2.
  rewrite length_firstn, Zlength_correct in *. lia.
Qed.
Lemma ball_frame_replace__pair_restore_marked {A : Type}
    (r : list Z) (l : list A) i v :
  0 <= i < Zlength l -> In i r -> BallFrame r l (replace_Znth i v l).
Proof.
  intros Hi Hin p Hp Hout.
  assert (Hneq : i <> p) by (intro Heq; subst; contradiction).
  destruct (Z_lt_ge_dec p (Zlength l)).
  - rewrite !sublist_single with (d:=v) by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Diff by lia. reflexivity.
  - rewrite !ball_sublist_out__pair_restore_marked by
      (rewrite ?Zlength_replace_Znth; lia). reflexivity.
Qed.
Lemma ball_prefix_restrict__pair_restore_marked {A : Type}
    (l q : list A) a k :
  0 <= a <= k -> sublist 0 k l = sublist 0 k q ->
  sublist 0 a l = sublist 0 a q.
Proof.
  intros H Hprefix.
  rewrite <- (Zsublist_Zsublist00 a k l) by lia.
  rewrite Hprefix. rewrite Zsublist_Zsublist00 by lia. reflexivity.
Qed.
Lemma ball_restore_marked_heights__pair_restore_marked b h x y U A B m c i :
  BallStorage b h -> 0 <= x < 52 -> 0 <= y < 52 ->
  0 <= Znth x h 0 <= 400 -> 0 <= Znth y h 0 <= 400 ->
  0 <= i <= c -> c <= m ->
  Zlength U = m - c -> Zlength A = c -> Zlength B = m ->
  Znth x (BallStacks b h) [] = U ++ sublist 0 i A ->
  Znth y (BallStacks b h) [] = sublist 0 (m-c) B ++ rev (sublist i c A) ->
  Znth x h 0 = m-c+i /\ Znth y h 0 = m-i.
Proof.
  intros Hs Hx Hy Hhx Hhy Hi Hc HU HA HB Ex Ey.
  pose proof (ball_stack_height__pair_restore_marked b h x Hs Hx Hhx) as Lx.
  pose proof (ball_stack_height__pair_restore_marked b h y Hs Hy Hhy) as Ly.
  rewrite Ex, Zlength_app, Zlength_sublist in Lx by lia.
  rewrite Ey, Zlength_app, ball_Zlength_rev__pair_restore_marked in Ly.
  rewrite !Zlength_sublist in Ly by lia.
  split; lia.
Qed.
Lemma ball_prefix_snoc__pair_restore_marked (a : list Z) i :
  0 <= i < Zlength a ->
  sublist 0 (i+1) a = sublist 0 i a ++ [Znth i a 0].
Proof.
  intros Hi. rewrite (sublist_split 0 (i+1) i a) by lia.
  rewrite sublist_single with (d:=0) by lia. reflexivity.
Qed.
Lemma ball_suffix_cons__pair_restore_marked (a : list Z) i c :
  0 <= i < c -> c <= Zlength a ->
  sublist i c a = Znth i a 0 :: sublist (i+1) c a.
Proof.
  intros Hi Hc. rewrite (sublist_split i c (i+1) a) by lia.
  rewrite sublist_single with (d:=0) by lia. reflexivity.
Qed.
Lemma ball_snoc_top__pair_restore_marked (l : list Z) v :
  Znth (Zlength (l ++ [v])-1) (l ++ [v]) 0 = v.
Proof.
  rewrite Zlength_app_cons.
  replace (Zlength l + 1 - 1) with (Zlength l) by lia.
  rewrite app_Znth2 by lia.
  replace (Zlength l-Zlength l) with 0 by lia. reflexivity.
Qed.
Lemma ball_snoc_pop__pair_restore_marked (l : list Z) v :
  sublist 0 (Zlength (l ++ [v])-1) (l ++ [v]) = l.
Proof.
  rewrite Zlength_app_cons.
  replace (Zlength l+1-1) with (Zlength l) by lia.
  apply sublist_app_exact1.
Qed.
Lemma ball_step_effect__pair_restore_marked n m src dst s t :
  Zlength s = 52 -> 0 <= src < 52 -> 0 <= dst < 52 -> src <> dst ->
  BallStep n m [src;dst] s t ->
  Znth src t [] = sublist 0 (Zlength (Znth src s [])-1) (Znth src s []) /\
  Znth dst t [] = Znth dst s [] ++
      [Znth (Zlength (Znth src s [])-1) (Znth src s []) 0] /\
  BallFrame [src;dst] s t /\
  (forall p, 0 <= p < 52 -> p <> src -> p <> dst -> Znth p t [] = Znth p s []).
Proof.
  intros Hlen Hsrc Hdst Hneq Hstep.
  destruct (ball_step_unroll__pair_restore_marked n m src dst s t Hstep)
    as (Hpop & Hpush & Ht).
  rewrite Ht. repeat split.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    reflexivity.
  - eapply ball_frame_trans__pair_restore_marked with
      (t:=replace_Znth src (sublist 0 (Zlength (Znth src s [])-1) (Znth src s [])) s).
    + apply ball_frame_replace__pair_restore_marked; simpl; auto; lia.
    + apply ball_frame_replace__pair_restore_marked; rewrite ?Zlength_replace_Znth;
        simpl; auto; lia.
  - intros p Hp Hps Hpd.
    rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    reflexivity.
Qed.
Lemma ball_restore_marked_step__pair_restore_marked n m x y s t U A B c i :
  Zlength s = 52 -> 0 <= x < 52 -> 0 <= y < 52 -> x <> y ->
  0 <= i < c -> c <= Zlength A ->
  Znth x s [] = U ++ sublist 0 i A ->
  Znth y s [] = B ++ rev (sublist i c A) ->
  BallStep n m [y;x] s t ->
  Znth y t [] = B ++ rev (sublist (i+1) c A) /\
  Znth x t [] = U ++ sublist 0 (i+1) A.
Proof.
  intros Hlen Hx Hy Hxy Hi Hc Ex Ey Hstep.
  destruct (ball_step_effect__pair_restore_marked n m y x s t Hlen Hy Hx
    ltac:(lia) Hstep) as (EtY & EtX & Hframe & Hother).
  assert (Ey' : Znth y s [] =
      (B ++ rev (sublist (i+1) c A)) ++ [Znth i A 0]).
  { rewrite Ey, (ball_suffix_cons__pair_restore_marked A i c Hi Hc).
    simpl. rewrite app_assoc. reflexivity. }
  rewrite Ey', ball_snoc_pop__pair_restore_marked in EtY.
  rewrite Ey', ball_snoc_top__pair_restore_marked, Ex in EtX.
  split; [exact EtY |].
  rewrite ball_prefix_snoc__pair_restore_marked by lia.
  rewrite app_assoc. exact EtX.
Qed.
Lemma ball_run_snoc__pair_restore_marked n m s ops t op u :
  BallRun n m s ops t -> BallStep n m op t u ->
  BallRun n m s (ops ++ [op]) u.
Proof.
  intros (states & Hlen & Hfirst & Hlast & Hsteps) Hstep.
  exists (states ++ [u]). repeat split.
  - rewrite !Zlength_app_cons. lia.
  - rewrite app_Znth1 by (pose proof (Zlength_nonneg ops); lia). exact Hfirst.
  - rewrite Zlength_app_cons, app_Znth2 by lia.
    replace (Zlength ops+1-Zlength states) with 0 by lia. reflexivity.
  - intros j Hj. rewrite Zlength_app_cons in Hj.
    destruct (Z_lt_ge_dec j (Zlength ops)) as [Hlt|Hge].
    + rewrite !app_Znth1 by lia. apply Hsteps. lia.
    + assert (Hj' : j = Zlength ops) by lia. subst j.
      rewrite app_Znth2 by lia.
      replace (Zlength ops-Zlength ops) with 0 by lia.
      change (BallStep n m op (Znth (Zlength ops) (states ++ [u]) [])
        (Znth (Zlength ops+1) (states ++ [u]) [])).
      rewrite app_Znth1 by (pose proof (Zlength_nonneg ops); lia).
      rewrite app_Znth2 by lia.
      replace (Zlength ops+1-Zlength states) with 0 by lia.
      change (BallStep n m op (Znth (Zlength ops) states []) u).
      rewrite Hlast. exact Hstep.
Qed.
Lemma ball_log_extend_slice__pair_restore_marked
    (old new : list (list Z)) a k op :
  0 <= a <= k -> k < Zlength new ->
  sublist 0 k new = sublist 0 k old -> Znth k new [] = op ->
  sublist a (k+1) new = sublist a k old ++ [op].
Proof.
  intros Hak Hk Hpre Hop.
  rewrite (sublist_split a (k+1) k new) by lia.
  rewrite sublist_single with (d:=@nil Z) by lia.
  rewrite Hop. f_equal.
  rewrite <- (Zsublist_Zsublist0 k k a new) by lia.
  rewrite Hpre. rewrite Zsublist_Zsublist0 by lia. reflexivity.
Qed.
Lemma ball_run_extend__pair_restore_marked n m s t u old new a k op :
  0 <= a <= k -> k < Zlength new ->
  sublist 0 k new = sublist 0 k old -> Znth k new [] = op ->
  BallRun n m s (sublist a k old) t -> BallStep n m op t u ->
  BallRun n m s (sublist a (k+1) new) u.
Proof.
  intros Hak Hk Hpre Hop Hrun Hstep.
  rewrite (ball_log_extend_slice__pair_restore_marked old new a k op Hak Hk Hpre Hop).
  eapply ball_run_snoc__pair_restore_marked; eauto.
Qed.
Lemma ball_frame_mono__pair_restore_marked {A : Type} r q (s t : list A) :
  (forall p, In p r -> In p q) -> BallFrame r s t -> BallFrame q s t.
Proof.
  intros Hin Hframe p Hp Hout. apply Hframe; [exact Hp|].
  intro Hpr. apply Hout. apply Hin. exact Hpr.
Qed.
Lemma ball_stacks_length__pair_restore_y b h :
  BallStorage b h -> Zlength (BallStacks b h) = 52.
Proof.
  intros [Hb [Hr Hh]]. unfold BallStacks.
  rewrite !Zlength_correct, length_map, length_combine.
  rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stacks_nth__pair_restore_y b h p :
  BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros [Hb [Hr Hh]] Hp. unfold BallStacks, Znth.
  rewrite (map_nth_len _ _ _ _ _ [] ([],0)).
  - rewrite combine_nth; [reflexivity|].
    rewrite Zlength_correct in Hb, Hh. lia.
  - rewrite length_combine. rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stack_height__pair_restore_y b h p :
  BallStorage b h -> 0 <= p < 52 -> 0 <= Znth p h 0 <= 400 ->
  Zlength (Znth p (BallStacks b h) []) = Znth p h 0.
Proof.
  intros Hs Hp Hh. rewrite ball_stacks_nth__pair_restore_y by auto.
  destruct Hs as [Hb [Hr Hhl]].
  assert (Zlength (Znth p b []) = 400) as Hl.
  { rewrite Forall_forall in Hr. apply Hr.
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia. }
  rewrite Zlength_sublist by lia. lia.
Qed.
Lemma ball_step_fields__pair_restore_y n m x y s t :
  BallStep n m [x;y] s t ->
  t = replace_Znth y (Znth y s [] ++ [Znth (Zlength (Znth x s [])-1) (Znth x s []) 0])
    (replace_Znth x (sublist 0 (Zlength (Znth x s [])-1) (Znth x s [])) s).
Proof.
  intros [u [v [Hop [Hu [Hv [Hne [Hs [Ht Heq]]]]]]]].
  inversion Hop; subst. reflexivity.
Qed.
Lemma ball_sublist_oob__pair_restore_y {A} (l:list A) lo hi :
  Zlength l <= lo -> sublist lo hi l = [].
Proof.
  intros H. unfold sublist. apply skipn_all2.
  rewrite length_firstn. rewrite Zlength_correct in H. lia.
Qed.
Lemma ball_frame_replace__pair_restore_y {A} (region:list Z) (l:list A) i v :
  0 <= i < Zlength l -> In i region ->
  BallFrame region l (replace_Znth i v l).
Proof.
  intros Hi Hin p Hp Hout.
  destruct (Z_lt_ge_dec p (Zlength l)).
  - rewrite (sublist_single v), (sublist_single v) by
      (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Diff by (try lia; intro; subst; contradiction).
    reflexivity.
  - rewrite !ball_sublist_oob__pair_restore_y by
      (rewrite ?Zlength_replace_Znth; lia). reflexivity.
Qed.
Lemma ball_frame_trans__pair_restore_y {A} region (s u t:list A) :
  BallFrame region s u -> BallFrame region u t -> BallFrame region s t.
Proof. intros H1 H2 p Hp Hn. rewrite H2, H1 by auto. reflexivity. Qed.
Lemma ball_step_frame__pair_restore_y n m x y s t region :
  0 <= x < Zlength s -> 0 <= y < Zlength s ->
  In x region -> In y region ->
  BallStep n m [x;y] s t -> BallFrame region s t.
Proof.
  intros Hx Hy Hxi Hyi Hstep.
  rewrite (ball_step_fields__pair_restore_y _ _ _ _ _ _ Hstep).
  eapply ball_frame_trans__pair_restore_y with
    (u:=replace_Znth x (sublist 0 (Zlength (Znth x s [])-1) (Znth x s [])) s).
  - apply ball_frame_replace__pair_restore_y; eauto.
  - apply ball_frame_replace__pair_restore_y; auto.
    rewrite Zlength_replace_Znth. exact Hy.
Qed.
Lemma ball_prefix_slice__pair_restore_y {A} (l l':list A) a k :
  0 <= a <= k -> sublist 0 k l = sublist 0 k l' ->
  sublist a k l = sublist a k l'.
Proof.
  intros Ha Heq. pose proof (f_equal (sublist a k) Heq) as H.
  rewrite !Zsublist_Zsublist0 in H by lia. exact H.
Qed.
Lemma ball_prefix_restrict__pair_restore_y {A} (l l':list A) a k :
  0 <= a <= k -> sublist 0 k l = sublist 0 k l' ->
  sublist 0 a l = sublist 0 a l'.
Proof.
  intros Ha Heq. pose proof (f_equal (sublist 0 a) Heq) as H.
  rewrite !Zsublist_Zsublist00 in H by lia. exact H.
Qed.
Lemma ball_log_slice_extend__pair_restore_y {A} (l l':list A) a k op :
  0 <= a <= k -> k < Zlength l' ->
  sublist 0 k l' = sublist 0 k l -> Znth k l' op = op ->
  sublist a (k+1) l' = sublist a k l ++ [op].
Proof.
  intros Ha Hk Hp Ho. rewrite (sublist_split a (k+1) k) by lia.
  rewrite (ball_prefix_slice__pair_restore_y l' l a k Ha Hp).
  rewrite (sublist_single op) by lia. rewrite Ho. reflexivity.
Qed.
Lemma ball_run_append_step__pair_restore_y n m s ops u op t :
  BallRun n m s ops u -> BallStep n m op u t -> BallRun n m s (ops++[op]) t.
Proof.
  intros [states [Hlen [Hstart [Hend Hsteps]]]] Hstep.
  exists (states++[t]).
  rewrite !Zlength_app. change (Zlength [t]) with 1. change (Zlength [op]) with 1.
  split; [lia|]. split.
  - rewrite app_Znth1 by (pose proof (Zlength_nonneg ops); lia). exact Hstart.
  - split.
    + rewrite app_Znth2 by lia. replace (Zlength ops+1-Zlength states) with 0 by lia.
      reflexivity.
    + intros j Hj. destruct (Z_lt_ge_dec j (Zlength ops)).
      * rewrite (app_Znth1 [] ops [op] j) by lia.
        rewrite (app_Znth1 [] states [t] j) by lia.
        rewrite (app_Znth1 [] states [t] (j+1)) by lia.
        apply Hsteps. lia.
      * assert (j=Zlength ops) by lia. subst j.
        rewrite (app_Znth2 [] ops [op] (Zlength ops)) by lia.
        replace (Zlength ops-Zlength ops) with 0 by lia.
        rewrite (app_Znth1 [] states [t] (Zlength ops)) by lia.
        rewrite Hend.
        rewrite (app_Znth2 [] states [t] (Zlength ops+1)) by lia.
        replace (Zlength ops+1-Zlength states) with 0 by lia.
        exact Hstep.
Qed.
Lemma ball_run_extend__pair_restore_y n m s u t log log' a k op :
  0 <= a <= k -> k < Zlength log' ->
  sublist 0 k log' = sublist 0 k log -> Znth k log' [] = op ->
  BallRun n m s (sublist a k log) u -> BallStep n m op u t ->
  BallRun n m s (sublist a (k+1) log') t.
Proof.
  intros Ha Hk Hp Ho Hr Hs.
  assert (Znth k log' op = op) as Ho'.
  { rewrite <- Ho. apply Znth_indep. lia. }
  rewrite (ball_log_slice_extend__pair_restore_y log log' a k op Ha Hk Hp Ho').
  eapply ball_run_append_step__pair_restore_y; eauto.
Qed.
Lemma ball_log_extend__pair_restore_y region log log' a k x y :
  0 <= a <= k -> k < Zlength log' ->
  sublist 0 k log' = sublist 0 k log -> Znth k log' [] = [x;y] ->
  In x region -> In y region -> BallLogIn region (sublist a k log) ->
  BallLogIn region (sublist a (k+1) log').
Proof.
  intros Ha Hk Hp Ho Hx Hy Hr.
  assert (Znth k log' [x;y] = [x;y]) as Ho'.
  { rewrite <- Ho. apply Znth_indep. lia. }
  rewrite (ball_log_slice_extend__pair_restore_y log log' a k [x;y] Ha Hk Hp Ho').
  unfold BallLogIn in *. apply Forall_app. split; auto.
  constructor; [exists x,y; auto|constructor].
Qed.
Lemma ball_rev_snoc__pair_restore_y l a :
  sublist 0 (Zlength (l++[a])-1) (l++[a]) = l /\
  Znth (Zlength (l++[a])-1) (l++[a]) 0 = a.
Proof.
  rewrite Zlength_app. change (Zlength [a]) with 1.
  replace (Zlength l+1-1) with (Zlength l) by lia.
  split; [apply sublist_app_exact1|].
  rewrite app_Znth2 by lia. replace (Zlength l-Zlength l) with 0 by lia.
  reflexivity.
Qed.
Lemma ball_restore_y_step__pair_restore_y m x y e i c ys s t :
  0 <= x < Zlength s -> 0 <= y < Zlength s -> 0 <= e < Zlength s ->
  x<>y -> x<>e -> y<>e -> 0 <= i < c -> c <= Zlength ys ->
  Znth e s [] = rev (sublist i c ys) ->
  BallStep 50 m [e;y] s t ->
  Znth e t [] = rev (sublist (i+1) c ys) /\
  Znth y t [] = Znth y s [] ++ [Znth i ys 0] /\
  Znth x t [] = Znth x s [].
Proof.
  intros Hx Hy He Hxy Hxe Hye Hi Hc Hstack Hstep.
  assert (sublist i c ys = [Znth i ys 0] ++ sublist (i+1) c ys) as Hsplit.
  { rewrite (sublist_split i c (i+1)) by lia.
    rewrite (sublist_single 0) by lia. reflexivity. }
  rewrite Hsplit, rev_app_distr in Hstack. simpl in Hstack.
  pose proof (ball_rev_snoc__pair_restore_y (rev (sublist (i+1) c ys)) (Znth i ys 0)) as [Hpop Htop].
  rewrite (ball_step_fields__pair_restore_y _ _ _ _ _ _ Hstep).
  rewrite Hstack, Hpop, Htop.
  split.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - split.
    + rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia). reflexivity.
    + rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia). reflexivity.
Qed.
Lemma ball_prefix_snoc__pair_restore_y (l:list Z) i :
  0 <= i < Zlength l -> sublist 0 (i+1) l = sublist 0 i l ++ [Znth i l 0].
Proof.
  intros H. rewrite (sublist_split 0 (i+1) i) by lia.
  rewrite (sublist_single 0) by lia. reflexivity.
Qed.
Lemma ball_Zlength_rev__pair_restore_y {A} (l:list A) : Zlength (rev l) = Zlength l.
Proof. rewrite !Zlength_correct, rev_length. reflexivity. Qed.
Lemma ball_height_step_bounds__pair_restore_y b h h' t m x y e :
  BallStorage b h -> 0 <= x < 52 -> 0 <= y < 52 -> 0 <= e < 52 ->
  x<>y -> x<>e -> y<>e -> m<=400 ->
  0 <= Znth x h 0 <= m -> 0 <= Znth y h 0 <= m -> 0 <= Znth e h 0 <= m ->
  h' = replace_Znth y (Znth y h 0+1) (replace_Znth e (Znth e h 0-1) h) ->
  BallStep 50 m [e;y] (BallStacks b h) t ->
  (0 <= Znth x h' 0 <= m) /\ (0 <= Znth y h' 0 <= m) /\ (0 <= Znth e h' 0 <= m).
Proof.
  intros Hs Hx Hy He Hxy Hxe Hye Hm Hxh Hyh Heh Hwrite Hstep.
  pose proof (ball_stack_height__pair_restore_y b h e Hs He ltac:(lia)) as Hle.
  pose proof (ball_stack_height__pair_restore_y b h y Hs Hy ltac:(lia)) as Hly.
  destruct Hstep as [u [v [Hop [Hu [Hv [Hne [Hpos [Hroom Hout]]]]]]]].
  injection Hop as Hu' Hv'. rewrite <- Hu' in Hpos. rewrite <- Hv' in Hroom.
  rewrite Hle in Hpos. rewrite Hly in Hroom.
  destruct Hs as [Hb [Hr Hh]]. subst h'.
  repeat first [rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia)
               |rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia)].
  repeat split; lia.
Qed.
Lemma ball_stack_count__pair_empty_x b h :
  BallStorage b h -> Zlength (BallStacks b h) = 52.
Proof.
  intros [Hb [Hr Hh]]. unfold BallStacks.
  rewrite !Zlength_correct, length_map, length_combine.
  rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stack_nth__pair_empty_x b h p :
  BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros [Hb [Hr Hh]] Hp. unfold BallStacks, Znth.
  rewrite (map_nth_len _ _ _ _ _ _ ([],0)).
  - rewrite combine_nth; [reflexivity |].
    rewrite Zlength_correct in Hb, Hh. lia.
  - rewrite length_combine. rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stack_height__pair_empty_x b h p :
  BallStorage b h -> 0 <= p < 52 -> 0 <= Znth p h 0 <= 400 ->
  Zlength (Znth p (BallStacks b h) []) = Znth p h 0.
Proof.
  intros HS Hp Hph. rewrite ball_stack_nth__pair_empty_x by assumption.
  destruct HS as [Hb [Hr Hh]].
  assert (HL : Zlength (Znth p b []) = 400).
  { apply Forall_forall with (x := Znth p b []) in Hr; [exact Hr |].
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia. }
  rewrite Zlength_sublist; lia.
Qed.
Lemma ball_len_rev__pair_empty_x {A} (xs:list A) :
  Zlength (rev xs) = Zlength xs.
Proof. rewrite !Zlength_correct, length_rev. reflexivity. Qed.
Lemma ball_mark_empty__pair_empty_x xs marks m bit :
  BallMarkedPart xs marks m m bit = [].
Proof. unfold BallMarkedPart. rewrite !Zsublist_nil by lia. reflexivity. Qed.
Lemma ball_prefix_transport__pair_empty_x {A} (a b:list A) k0 k :
  0 <= k0 <= k -> sublist 0 k a = sublist 0 k b ->
  sublist 0 k0 a = sublist 0 k0 b.
Proof.
  intros H E. apply (f_equal (sublist 0 k0)) in E.
  rewrite !Zsublist_Zsublist00 in E by lia. exact E.
Qed.
Lemma ball_one_outside__pair_empty_x {A} (xs:list A) p :
  Zlength xs <= p -> sublist p (p+1) xs = [].
Proof.
  intros H. unfold sublist. apply skipn_all2.
  rewrite length_firstn, Zlength_correct in *. lia.
Qed.
Lemma ball_cell_replace__pair_empty_x {A} (d:A) (xs:list A) q p v :
  0 <= q < Zlength xs -> 0 <= p -> p <> q ->
  sublist p (p+1) (replace_Znth q v xs) = sublist p (p+1) xs.
Proof.
  intros Hq Hp Hne. destruct (Z_lt_ge_dec p (Zlength xs)).
  - rewrite !(sublist_single d) by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Diff by lia. reflexivity.
  - rewrite !ball_one_outside__pair_empty_x by
      (rewrite ?Zlength_replace_Znth; lia). reflexivity.
Qed.
Lemma ball_pop_snoc__pair_empty_x (xs:list Z) v :
  sublist 0 (Zlength (xs ++ [v])-1) (xs ++ [v]) = xs /\
  Znth (Zlength (xs ++ [v])-1) (xs ++ [v]) 0 = v.
Proof.
  rewrite Zlength_app_cons. replace (Zlength xs+1-1) with (Zlength xs) by lia.
  split; [apply sublist_app_exact1 |].
  rewrite app_Znth2 by lia. replace (Zlength xs-Zlength xs) with 0 by lia.
  reflexivity.
Qed.
Lemma ball_prefix_snoc__pair_empty_x (xs:list Z) r :
  0 < r <= Zlength xs ->
  sublist 0 r xs = sublist 0 (r-1) xs ++ [Znth (r-1) xs 0].
Proof.
  intros Hr. rewrite (sublist_split 0 r (r-1)) by lia.
  assert (Es : sublist (r-1) r xs = [Znth (r-1) xs 0]).
  { replace r with ((r-1)+1) at 2 by lia. apply sublist_single. lia. }
  rewrite Es. reflexivity.
Qed.
Lemma ball_rev_suffix__pair_empty_x (xs:list Z) r c :
  0 < r <= c -> c <= Zlength xs ->
  rev (sublist r c xs) ++ [Znth (r-1) xs 0] = rev (sublist (r-1) c xs).
Proof.
  intros Hr Hc. rewrite (sublist_split (r-1) c r) by lia.
  assert (Es : sublist (r-1) r xs = [Znth (r-1) xs 0]).
  { replace r with ((r-1)+1) at 2 by lia. apply sublist_single. lia. }
  rewrite Es, rev_app_distr. reflexivity.
Qed.
Lemma ball_empty_marked_step__pair_empty_x m x y e s t (a q ys:list Z) c i :
  Zlength s = 52 -> 1 <= x <= 51 -> 1 <= y <= 51 -> 1 <= e <= 51 ->
  x <> y -> x <> e -> y <> e ->
  Zlength q = c -> 0 <= i < c ->
  Znth x s [] = a ++ sublist 0 (c-i) q ->
  Znth y s [] = ys -> Znth e s [] = rev (sublist (c-i) c q) ->
  BallStep 50 m [x;e] s t ->
  Znth x t [] = a ++ sublist 0 (c-(i+1)) q /\
  Znth y t [] = ys /\
  Znth e t [] = rev (sublist (c-(i+1)) c q).
Proof.
  intros Hlen Hx Hy He Hxy Hxe Hye Hq Hi Ex Ey Ee HS.
  destruct HS as (u & v & E & Hu & Hv & Huv & Hpos & Hcap & Et).
  inversion E; subst u v. clear E. subst t.
  assert (Hsnoc : Znth x s [] =
    (a ++ sublist 0 (c-i-1) q) ++ [Znth (c-i-1) q 0]).
  { rewrite Ex, ball_prefix_snoc__pair_empty_x by lia. rewrite app_assoc. reflexivity. }
  rewrite Hsnoc.
  destruct (ball_pop_snoc__pair_empty_x (a ++ sublist 0 (c-i-1) q)
      (Znth (c-i-1) q 0)) as [Epop Etop]. rewrite Epop, Etop.
  replace (c-(i+1)) with (c-i-1) by lia.
  split.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - split.
    + rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
      exact Ey.
    + rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
      rewrite Ee. apply ball_rev_suffix__pair_empty_x; lia.
Qed.
Lemma ball_step_frame__pair_empty_x m x y e s t s0 :
  Zlength s = 52 -> 1 <= x <= 51 -> 1 <= e <= 51 ->
  BallFrame [x;y;e] s0 s -> BallStep 50 m [x;e] s t ->
  BallFrame [x;y;e] s0 t.
Proof.
  intros Hl Hx He HF HS.
  destruct HS as (u & v & E & Hu & Hv & Huv & Hpos & Hcap & Et).
  inversion E; subst u v. clear E. subst t.
  intros p Hp Hnot. assert (p<>x /\ p<>e) as [Hpx Hpe] by
    (simpl in Hnot; intuition congruence).
  rewrite !(ball_cell_replace__pair_empty_x (@nil Z)) by
    (rewrite ?Zlength_replace_Znth; lia).
  apply HF; assumption.
Qed.
Lemma ball_height_frame__pair_empty_x x y e h h1 h0 :
  Zlength h = 52 -> 1 <= x <= 51 -> 1 <= e <= 51 ->
  BallFrame [x;y;e] h0 h ->
  h1 = replace_Znth e (Znth e h 0+1) (replace_Znth x (Znth x h 0-1) h) ->
  BallFrame [x;y;e] h0 h1.
Proof.
  intros Hl Hx He HF E. subst h1. intros p Hp Hnot.
  assert (p<>x /\ p<>e) as [Hpx Hpe] by (simpl in Hnot; intuition congruence).
  rewrite !(ball_cell_replace__pair_empty_x 0) by
    (rewrite ?Zlength_replace_Znth; lia). apply HF; assumption.
Qed.
Lemma ball_move_heights__pair_empty_x m x y e b h h1 t :
  BallStorage b h -> 1 <= x <= 51 -> 1 <= y <= 51 -> 1 <= e <= 51 ->
  x<>y -> x<>e -> y<>e -> m<=400 ->
  0 <= Znth x h 0 <= m -> 0 <= Znth y h 0 <= m -> 0 <= Znth e h 0 <= m ->
  BallStep 50 m [x;e] (BallStacks b h) t ->
  h1 = replace_Znth e (Znth e h 0+1) (replace_Znth x (Znth x h 0-1) h) ->
  0 <= Znth x h1 0 <= m /\ 0 <= Znth y h1 0 <= m /\ 0 <= Znth e h1 0 <= m.
Proof.
  intros HS Hx Hy He Hxy Hxe Hye Hm Hhx Hhy Hhe Hstep E.
  pose proof (ball_stack_height__pair_empty_x b h x HS ltac:(lia) ltac:(lia)) as Lx.
  pose proof (ball_stack_height__pair_empty_x b h e HS ltac:(lia) ltac:(lia)) as Le.
  destruct Hstep as (u & v & Hop & Hu & Hv & Huv & Hpos & Hcap & Et).
  inversion Hop; subst u v. rewrite Lx in Hpos. rewrite Le in Hcap.
  destruct HS as [Hb [Hr Hh]]. subst h1.
  assert (Ex : Znth x (replace_Znth e (Znth e h 0+1)
      (replace_Znth x (Znth x h 0-1) h)) 0 = Znth x h 0-1).
  { rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Same by lia. reflexivity. }
  assert (Ey : Znth y (replace_Znth e (Znth e h 0+1)
      (replace_Znth x (Znth x h 0-1) h)) 0 = Znth y h 0).
  { rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    reflexivity. }
  assert (Ee : Znth e (replace_Znth e (Znth e h 0+1)
      (replace_Znth x (Znth x h 0-1) h)) 0 = Znth e h 0+1).
  { rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
    reflexivity. }
  rewrite Ex, Ey, Ee. repeat split; lia.
Qed.
Lemma ball_slice_extend__pair_empty_x {A} (d:A) (old new:list A) k0 k op :
  0 <= k0 <= k -> k < Zlength new ->
  sublist 0 k new = sublist 0 k old -> Znth k new d = op ->
  sublist k0 (k+1) new = sublist k0 k old ++ [op].
Proof.
  intros Hk Hlen E Eop. rewrite (sublist_split k0 (k+1) k) by lia.
  rewrite (sublist_single d) by lia. rewrite Eop. f_equal.
  apply (f_equal (sublist k0 k)) in E.
  rewrite !Zsublist_Zsublist0 in E by lia. exact E.
Qed.
Lemma ball_log_extend__pair_empty_x x y e (old new:list (list Z)) k0 k :
  0 <= k0 <= k -> k < Zlength new ->
  sublist 0 k new = sublist 0 k old -> Znth k new [] = [x;e] ->
  BallLogIn [x;y;e] (sublist k0 k old) ->
  BallLogIn [x;y;e] (sublist k0 (k+1) new).
Proof.
  intros Hk Hlen E Eop HL.
  rewrite (ball_slice_extend__pair_empty_x (@nil Z) old new k0 k [x;e]) by assumption.
  apply Forall_app. split; [exact HL |]. constructor; [|constructor].
  exists x,e. split; [reflexivity |]. split; simpl; auto.
Qed.
Lemma ball_run_snoc__pair_empty_x n m s t u ops op :
  BallRun n m s ops t -> BallStep n m op t u -> BallRun n m s (ops++[op]) u.
Proof.
  intros (states & HL & Hs & Ht & Hsteps) Hstep.
  exists (states ++ [u]). rewrite !Zlength_app_cons.
  split; [lia|]. split.
  - rewrite app_Znth1; [exact Hs|]. pose proof (Zlength_nonneg ops). lia.
  - split.
    + rewrite app_Znth2 by lia. replace (Zlength ops+1-Zlength states) with 0 by lia.
      reflexivity.
    + intros j Hj. destruct (Z_lt_ge_dec j (Zlength ops)).
      * rewrite app_Znth1 by lia.
        rewrite !app_Znth1 by lia. apply Hsteps. lia.
      * assert (Ej:j=Zlength ops) by lia. subst j.
        rewrite app_Znth2 by lia.
        replace (Zlength ops-Zlength ops) with 0 by lia. simpl.
        rewrite app_Znth1 by lia. rewrite Ht.
        rewrite app_Znth2 by lia.
        replace (Zlength ops+1-Zlength states) with 0 by lia. exact Hstep.
Qed.
Lemma ball_run_extend__pair_empty_x n m s t u (old new:list (list Z)) k0 k op :
  0 <= k0 <= k -> k < Zlength new ->
  sublist 0 k new = sublist 0 k old -> Znth k new [] = op ->
  BallRun n m s (sublist k0 k old) t -> BallStep n m op t u ->
  BallRun n m s (sublist k0 (k+1) new) u.
Proof.
  intros Hk Hlen E Eop HR HS.
  rewrite (ball_slice_extend__pair_empty_x (@nil Z) old new k0 k op) by assumption.
  eapply ball_run_snoc__pair_empty_x; eauto.
Qed.
Lemma ball_stacks_length__pair_route_y b h :
  BallStorage b h -> Zlength (BallStacks b h) = 52.
Proof.
  intros [Hb [_ Hh]]. unfold BallStacks. rewrite !Zlength_correct in *.
  rewrite length_map, length_combine. lia.
Qed.
Lemma ball_stack_at__pair_route_y b h p :
  BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros [Hb [_ Hh]] Hp. unfold BallStacks, Znth.
  rewrite (map_nth_len _ _ _ _ _ [] ([],0)).
  - rewrite combine_nth by (rewrite Zlength_correct in Hb,Hh; lia). reflexivity.
  - rewrite length_combine. rewrite Zlength_correct in Hb,Hh. lia.
Qed.
Lemma ball_stack_height__pair_route_y b h p :
  BallStorage b h -> 0 <= p < 52 -> 0 <= Znth p h 0 <= 400 ->
  Zlength (Znth p (BallStacks b h) []) = Znth p h 0.
Proof.
  intros Hs Hp Hh. rewrite ball_stack_at__pair_route_y by auto.
  destruct Hs as [Hb [Hr _]].
  assert (Zlength (Znth p b []) = 400).
  { rewrite Forall_forall in Hr. apply Hr.
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia. }
  rewrite Zlength_sublist by lia. lia.
Qed.
Lemma ball_sub_prefix__pair_route_y {A} (l:list A) lo hi k :
  0 <= hi <= k ->
  sublist lo hi (sublist 0 k l) = sublist lo hi l.
Proof.
  intros H. unfold sublist. simpl. rewrite firstn_firstn.
  replace (Nat.min (Z.to_nat hi) (Z.to_nat k)) with (Z.to_nat hi) by lia.
  reflexivity.
Qed.
Lemma ball_prefix_restrict__pair_route_y {A} (a b:list A) k j :
  0 <= j <= k -> sublist 0 k a = sublist 0 k b ->
  sublist 0 j a = sublist 0 j b.
Proof.
  intros Hj H. apply (f_equal (sublist 0 j)) in H.
  rewrite !ball_sub_prefix__pair_route_y in H by lia. exact H.
Qed.
Lemma ball_slice_prefix__pair_route_y {A} (a b:list A) lo k :
  0 <= k -> sublist 0 k a = sublist 0 k b ->
  sublist lo k a = sublist lo k b.
Proof.
  intros Hk H. apply (f_equal (sublist lo k)) in H.
  rewrite !ball_sub_prefix__pair_route_y in H by lia. exact H.
Qed.
Lemma ball_sub_empty__pair_route_y {A} (l:list A) lo hi :
  Zlength l <= lo -> sublist lo hi l = [].
Proof.
  intros H. unfold sublist. apply skipn_all2.
  rewrite length_firstn. rewrite Zlength_correct in H. lia.
Qed.
Lemma ball_nth_replace_diff__pair_route_y {A} (l:list A) (v d:A) i j :
  0 <= i -> 0 <= j -> i <> j ->
  Znth j (replace_Znth i v l) d = Znth j l d.
Proof.
  intros Hi Hj Hij. unfold Znth, replace_Znth.
  assert (Z.to_nat i <> Z.to_nat j) by lia.
  generalize dependent (Z.to_nat j). generalize dependent (Z.to_nat i).
  induction l as [|head tail IH]; intros [|ii] [|jj] H; simpl; try reflexivity; try congruence.
  apply IH. congruence.
Qed.
Lemma ball_replace_frame__pair_route_y {A} (l:list A) (v:A) i p :
  0 <= i -> 0 <= p -> p <> i ->
  sublist p (p+1) (replace_Znth i v l) = sublist p (p+1) l.
Proof.
  intros Hi Hp Hpi. destruct (Z_lt_ge_dec p (Zlength l)).
  - rewrite !sublist_single with (d:=v) by (rewrite ?Zlength_replace_Znth; lia).
    rewrite ball_nth_replace_diff__pair_route_y by lia. reflexivity.
  - rewrite !ball_sub_empty__pair_route_y by (rewrite ?Zlength_replace_Znth; lia).
    reflexivity.
Qed.
Lemma ball_step_equation__pair_route_y n m a d s t :
  BallStep n m [a;d] s t ->
  0 < Zlength (Znth a s []) /\ Zlength (Znth d s []) < m /\
  t = replace_Znth d
    (Znth d s [] ++ [Znth (Zlength (Znth a s [])-1) (Znth a s []) 0])
    (replace_Znth a (sublist 0 (Zlength (Znth a s [])-1) (Znth a s [])) s).
Proof.
  intros [x [y [He [_ [_ [_ [Ha [Hd Ht]]]]]]]].
  inversion He; subst. auto.
Qed.
Lemma ball_step_frame__pair_route_y n m a d s t r :
  0 <= a -> 0 <= d -> In a r -> In d r ->
  BallStep n m [a;d] s t -> BallFrame r s t.
Proof.
  intros Ha Hd Hain Hdin Hstep p Hp Hout.
  destruct (ball_step_equation__pair_route_y _ _ _ _ _ _ Hstep) as [_ [_ ->]].
  assert (Hpa:p<>a) by (intro E; apply Hout; now rewrite E).
  assert (Hpd:p<>d) by (intro E; apply Hout; now rewrite E).
  rewrite !ball_replace_frame__pair_route_y by lia.
  reflexivity.
Qed.
Lemma ball_frame_trans__pair_route_y {A} r (a b c:list A) :
  BallFrame r a b -> BallFrame r b c -> BallFrame r a c.
Proof. unfold BallFrame. intros Hab Hbc p Hp Hout. rewrite Hbc,Hab; auto. Qed.
Lemma ball_nth_app_l__pair_route_y {A} (a b:list A) d j :
  0 <= j < Zlength a -> Znth j (a++b) d = Znth j a d.
Proof. intros H. unfold Znth. apply app_nth1. rewrite Zlength_correct in H. lia. Qed.
Lemma ball_nth_snoc__pair_route_y {A} (a:list A) v d :
  Znth (Zlength a) (a++[v]) d = v.
Proof.
  unfold Znth. rewrite Zlength_correct, Nat2Z.id, app_nth2 by lia.
  replace (length a-length a)%nat with 0%nat by lia. reflexivity.
Qed.
Lemma ball_run_snoc__pair_route_y n m s t u ops op :
  BallRun n m s ops t -> BallStep n m op t u ->
  BallRun n m s (ops++[op]) u.
Proof.
  intros [st [Hl [Hfirst [Hlast Hsteps]]]] Hstep.
  pose proof (Zlength_nonneg ops) as Hops.
  exists (st++[u]). rewrite !Zlength_app, !Zlength_cons, !Zlength_nil.
  change (Z.succ 0) with 1.
  split; [lia|]. split.
  - rewrite ball_nth_app_l__pair_route_y by lia. exact Hfirst.
  - split.
    + replace (Zlength ops+1) with (Zlength st) by lia.
      apply ball_nth_snoc__pair_route_y.
    + intros j Hj. destruct (Z_lt_ge_dec j (Zlength ops)).
      * rewrite !ball_nth_app_l__pair_route_y by lia. apply Hsteps. lia.
      * assert (j=Zlength ops) by lia. subst j.
        rewrite ball_nth_snoc__pair_route_y.
        rewrite ball_nth_app_l__pair_route_y by lia.
        replace (Zlength ops+1) with (Zlength st) by lia.
        rewrite ball_nth_snoc__pair_route_y,Hlast. exact Hstep.
Qed.
Lemma ball_log_slice_snoc__pair_route_y {A} (old new:list A) k0 k d :
  0 <= k0 <= k -> k < Zlength new ->
  sublist 0 k new = sublist 0 k old ->
  sublist k0 (k+1) new = sublist k0 k old ++ [Znth k new d].
Proof.
  intros Hk Hlen Heq. rewrite sublist_split with (mid:=k) by lia.
  rewrite sublist_single with (d:=d) by lia.
  rewrite (ball_slice_prefix__pair_route_y new old k0 k ltac:(lia) Heq).
  reflexivity.
Qed.
Lemma ball_run_extend__pair_route_y n m s t u old new k0 k op :
  0 <= k0 <= k -> k < Zlength new ->
  sublist 0 k new = sublist 0 k old -> Znth k new [] = op ->
  BallRun n m s (sublist k0 k old) t -> BallStep n m op t u ->
  BallRun n m s (sublist k0 (k+1) new) u.
Proof.
  intros Hk Hlen Heq Hop Hrun Hstep.
  rewrite (ball_log_slice_snoc__pair_route_y old new k0 k [] Hk Hlen Heq),Hop.
  eapply ball_run_snoc__pair_route_y; eauto.
Qed.
Lemma ball_marked_suffix_step__pair_route_y xs marks i m bit :
  0 <= i < m -> m <= Zlength xs -> m <= Zlength marks ->
  BallMarkedPart xs marks i m bit =
  if Z.eqb (Znth i marks 0) bit
  then Znth i xs 0 :: BallMarkedPart xs marks (i+1) m bit
  else BallMarkedPart xs marks (i+1) m bit.
Proof.
  intros Hi Hx Hm. unfold BallMarkedPart.
  rewrite (sublist_split i m (i+1) xs) by lia.
  rewrite (sublist_split i m (i+1) marks) by lia.
  rewrite !sublist_single with (d:=0) by lia.
  rewrite combine_app by reflexivity. simpl.
  destruct (Z.eqb (Znth i marks 0) bit); reflexivity.
Qed.
Lemma ball_marked_split__pair_route_y xs marks i m bit :
  0 <= i <= m -> m <= Zlength xs -> m <= Zlength marks ->
  BallMarkedPart xs marks 0 m bit =
  BallMarkedPart xs marks 0 i bit ++ BallMarkedPart xs marks i m bit.
Proof.
  intros Hi Hx Hm. unfold BallMarkedPart.
  rewrite (sublist_split 0 m i xs) by lia.
  rewrite (sublist_split 0 m i marks) by lia.
  rewrite combine_app.
  - rewrite filter_app,map_app. reflexivity.
  - apply Nat2Z.inj. rewrite <- !Zlength_correct.
    rewrite !Zlength_sublist by lia. reflexivity.
Qed.
Lemma ball_marked_room__pair_route_y xs marks i m bit :
  0 <= i < m -> m <= Zlength xs -> m <= Zlength marks ->
  Znth i marks 0 = bit ->
  Zlength (BallMarkedPart xs marks (i+1) m bit) <
  Zlength (BallMarkedPart xs marks 0 m bit).
Proof.
  intros Hi Hx Hm Hbit.
  rewrite (ball_marked_split__pair_route_y xs marks i m bit) by lia.
  rewrite (ball_marked_suffix_step__pair_route_y xs marks i m bit) by lia.
  rewrite Hbit,Z.eqb_refl,Zlength_app,Zlength_cons.
  pose proof (Zlength_nonneg (BallMarkedPart xs marks 0 i bit)). lia.
Qed.
Lemma ball_route_room__pair_route_y mid side m xs ys mx my kx i :
  BallSelection mid side m xs ys mx my kx -> 0 <= i < m -> m <= 400 ->
  (Znth i my 0 <> 0 ->
    Zlength (rev (BallMarkedPart xs mx 0 m 1) ++
      rev (BallMarkedPart ys my (i+1) m 1)) < m) /\
  (Znth i my 0 = 0 ->
    Zlength (BallMarkedPart xs mx 0 m 0 ++
      rev (BallMarkedPart ys my (i+1) m 0)) < m).
Proof.
  intros [Hs [Hkx [Hxs [Hys [Hmx [Hmy [Hx1 [Hx0 [Hy1 Hy0]]]]]]]]] Hi Hm.
  destruct Hmy as [Hmy [Hbinary Hrest]].
  specialize (Hbinary i ltac:(lia)). split; intros Hbit.
  - assert (Hone: Znth i my 0 = 1) by tauto.
    pose proof (ball_marked_room__pair_route_y ys my i m 1 Hi ltac:(lia) ltac:(lia) Hone).
    rewrite Zlength_app, !Zlength_correct, !rev_length, <- !Zlength_correct. lia.
  - pose proof (ball_marked_room__pair_route_y ys my i m 0 Hi ltac:(lia) ltac:(lia) Hbit).
    rewrite Zlength_app, !Zlength_correct, rev_length, <- !Zlength_correct. lia.
Qed.
Lemma ball_step_at__pair_route_y n m a d s t :
  Zlength s = 52 -> 0 <= a < 52 -> 0 <= d < 52 -> a <> d ->
  BallStep n m [a;d] s t ->
  Znth a t [] = sublist 0 (Zlength (Znth a s [])-1) (Znth a s []) /\
  Znth d t [] = Znth d s [] ++ [Znth (Zlength (Znth a s [])-1) (Znth a s []) 0] /\
  (forall p, 0 <= p < 52 -> p <> a -> p <> d -> Znth p t [] = Znth p s []).
Proof.
  intros Hlen Ha Hd Had Hstep.
  destruct (ball_step_equation__pair_route_y _ _ _ _ _ _ Hstep) as [_ [_ ->]].
  split.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    apply Znth_replace_Znth_Same. lia.
  - split.
    + apply Znth_replace_Znth_Same. rewrite Zlength_replace_Znth. lia.
    + intros p Hp Hpa Hpd. rewrite !ball_nth_replace_diff__pair_route_y by lia.
      reflexivity.
Qed.
Lemma ball_pop_prefix__pair_route_y ys i m :
  Zlength ys = m -> 0 <= i < m ->
  sublist 0 (Zlength (sublist 0 (i+1) ys)-1) (sublist 0 (i+1) ys) = sublist 0 i ys /\
  Znth (Zlength (sublist 0 (i+1) ys)-1) (sublist 0 (i+1) ys) 0 = Znth i ys 0.
Proof.
  intros Hlen Hi. rewrite Zlength_sublist by lia.
  replace (i+1-0-1) with i by lia. split.
  - apply ball_sub_prefix__pair_route_y. lia.
  - apply Znth_sublist0. lia.
Qed.
Lemma ball_marked_revs__pair_route_y mid side m xs ys mx my kx i :
  BallSelection mid side m xs ys mx my kx -> 0 <= i < m -> m <= 400 ->
  (Znth i my 0 <> 0 ->
    rev (BallMarkedPart ys my i m 1) =
      rev (BallMarkedPart ys my (i+1) m 1) ++ [Znth i ys 0] /\
    BallMarkedPart ys my i m 0 = BallMarkedPart ys my (i+1) m 0) /\
  (Znth i my 0 = 0 ->
    rev (BallMarkedPart ys my i m 0) =
      rev (BallMarkedPart ys my (i+1) m 0) ++ [Znth i ys 0] /\
    BallMarkedPart ys my i m 1 = BallMarkedPart ys my (i+1) m 1).
Proof.
  intros [_ [_ [_ [Hy [_ [[Hm [Hb Hr]] Hrest]]]]]] Hi Hcap.
  specialize (Hb i ltac:(lia)).
  assert (H1:=ball_marked_suffix_step__pair_route_y ys my i m 1 Hi ltac:(lia) ltac:(lia)).
  assert (H0:=ball_marked_suffix_step__pair_route_y ys my i m 0 Hi ltac:(lia) ltac:(lia)).
  split; intros Hbit.
  - assert (Hone: Znth i my 0 = 1) by tauto.
    rewrite Hone in H1,H0. simpl in H1,H0. rewrite H1,H0. split; reflexivity.
  - rewrite Hbit in H1,H0. simpl in H1,H0. rewrite H1,H0. split; reflexivity.
Qed.
Lemma ball_height_at__pair_route_y h a d h1 :
  Zlength h = 52 -> 0 <= a < 52 -> 0 <= d < 52 -> a <> d ->
  h1 = replace_Znth d (Znth d h 0+1) (replace_Znth a (Znth a h 0-1) h) ->
  Znth a h1 0 = Znth a h 0-1 /\ Znth d h1 0 = Znth d h 0+1 /\
  (forall p, 0 <= p < 52 -> p <> a -> p <> d -> Znth p h1 0 = Znth p h 0).
Proof.
  intros Hlen Ha Hd Had ->. split.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    apply Znth_replace_Znth_Same. lia.
  - split.
    + apply Znth_replace_Znth_Same. rewrite Zlength_replace_Znth. lia.
    + intros p Hp Hpa Hpd. rewrite !ball_nth_replace_diff__pair_route_y by lia.
      reflexivity.
Qed.
Lemma ball_height_bounds__pair_route_y b h b1 h1 a d m :
  BallStorage b h -> 0 <= a < 52 -> 0 <= d < 52 -> a <> d ->
  0 <= Znth a h 0 <= m -> 0 <= Znth d h 0 <= m -> m <= 400 ->
  h1 = replace_Znth d (Znth d h 0+1) (replace_Znth a (Znth a h 0-1) h) ->
  BallStep 50 m [a;d] (BallStacks b h) (BallStacks b1 h1) ->
  0 <= Znth a h1 0 <= m /\ 0 <= Znth d h1 0 <= m /\
  (forall p, 0 <= p < 52 -> p <> a -> p <> d -> Znth p h1 0 = Znth p h 0).
Proof.
  intros Hs Ha Hd Had Hah Hdh Hcap Heq Hstep.
  pose proof (ball_stack_height__pair_route_y b h a Hs Ha ltac:(lia)) as La.
  pose proof (ball_stack_height__pair_route_y b h d Hs Hd ltac:(lia)) as Ld.
  destruct (ball_step_equation__pair_route_y _ _ _ _ _ _ Hstep) as [Hapos [Hdroom _]].
  destruct Hs as [_ [_ Hlen]].
  destruct (ball_height_at__pair_route_y h a d h1 Hlen Ha Hd Had Heq) as [Ha1 [Hd1 Hp]].
  split; [lia|]. split; [lia|exact Hp].
Qed.
Lemma ball_height_frame__pair_route_y h h1 h0 a d r :
  0 <= a -> 0 <= d -> In a r -> In d r ->
  h1 = replace_Znth d (Znth d h 0+1) (replace_Znth a (Znth a h 0-1) h) ->
  BallFrame r h0 h -> BallFrame r h0 h1.
Proof.
  intros Ha Hd Har Hdr -> Hframe p Hp Hout.
  assert (Hpa:p<>a) by (intro E; apply Hout; now rewrite E).
  assert (Hpd:p<>d) by (intro E; apply Hout; now rewrite E).
  rewrite !ball_replace_frame__pair_route_y by lia.
  apply Hframe; auto.
Qed.
Lemma ball_log_extend__pair_route_y r old new k0 k a d :
  0 <= k0 <= k -> k < Zlength new ->
  sublist 0 k new = sublist 0 k old -> Znth k new [] = [a;d] ->
  In a r -> In d r -> BallLogIn r (sublist k0 k old) ->
  BallLogIn r (sublist k0 (k+1) new).
Proof.
  intros Hk Hlen Heq Hop Har Hdr Hlog.
  rewrite (ball_log_slice_snoc__pair_route_y old new k0 k [] Hk Hlen Heq),Hop.
  unfold BallLogIn in *. apply Forall_app. split; auto.
  constructor; [exists a,d; auto|constructor].
Qed.
Lemma ball_route_source__pair_route_y b h ys y i m :
  BallStorage b h -> 0 <= y < 52 -> 0 <= Znth y h 0 <= 400 ->
  Zlength ys = m -> 0 <= i < m ->
  Znth y (BallStacks b h) [] = sublist 0 (i+1) ys -> 0 < Znth y h 0.
Proof.
  intros Hs Hy Hh Hys Hi Heq.
  pose proof (ball_stack_height__pair_route_y b h y Hs Hy Hh) as Hlen.
  rewrite Heq,Zlength_sublist in Hlen by lia. lia.
Qed.
Lemma ball_stack_nth__pair_result b h p :
  BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros [Hb [Hrows Hh]] Hp.
  unfold BallStacks, Znth.
  change (nth (Z.to_nat p)
    (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    (sublist 0 (snd (([],0) : list Z * Z)) (fst (([],0) : list Z * Z))) =
      sublist 0 (nth (Z.to_nat p) h 0) (nth (Z.to_nat p) b [])).
  rewrite (map_nth (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh))
    (combine b h) ([],0) (Z.to_nat p)).
  rewrite combine_nth; [reflexivity |].
  rewrite !Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stack_length__pair_result b h p m :
  BallStorage b h -> 0 <= p < 52 -> 0 <= Znth p h 0 <= m -> m <= 400 ->
  Zlength (Znth p (BallStacks b h) []) = Znth p h 0.
Proof.
  intros Hs Hp Hph Hm.
  rewrite (ball_stack_nth__pair_result b h p Hs Hp).
  destruct Hs as [Hb [Hr Hh]].
  assert (Zlength (Znth p b []) = 400) as Hrow.
  { rewrite Forall_forall in Hr. apply Hr. unfold Znth. apply nth_In.
    rewrite Zlength_correct in Hb. lia. }
  apply Zlength_sublist0. lia.
Qed.
Lemma ball_marked_side__pair_result mid side m xs marks :
  0 <= m <= 400 -> Zlength xs = m -> BallMarked mid side m xs marks ->
  BallSide mid side (BallMarkedPart xs marks 0 m 1).
Proof.
  intros Hm Hxs [Hmarks [Hbits [Hzero Hselected]]].
  unfold BallSide, BallMarkedPart.
  apply Forall_forall. intros v Hv.
  apply in_map_iff in Hv. destruct Hv as [[a bit] [Hv Hin]]. simpl in Hv. subst v.
  apply filter_In in Hin. destruct Hin as [Hin Hbit]. simpl in Hbit.
  apply Z.eqb_eq in Hbit. subst bit.
  apply In_nth with (d := (0,0)) in Hin.
  destruct Hin as [j [Hj Heq]].
  assert (Zlength (sublist 0 m xs) = m) as Lx by (apply Zlength_sublist0; lia).
  assert (Zlength (sublist 0 m marks) = m) as Ly by (apply Zlength_sublist0; lia).
  assert (length (sublist 0 m xs) = length (sublist 0 m marks)) as Lxy.
  { rewrite !Zlength_correct in Lx, Ly. lia. }
  rewrite length_combine, <- Lxy, Nat.min_id in Hj.
  rewrite combine_nth in Heq by exact Lxy.
  assert (0 <= Z.of_nat j < m) as Hjz by (rewrite Zlength_correct in Lx; lia).
  assert (Znth (Z.of_nat j) xs 0 = a /\ Znth (Z.of_nat j) marks 0 = 1) as [Ha Hb].
  { assert ((Znth (Z.of_nat j) (sublist 0 m xs) 0,
       Znth (Z.of_nat j) (sublist 0 m marks) 0) = (a,1)) as Heqz.
    { unfold Znth. rewrite Nat2Z.id. exact Heq. }
    rewrite !Znth_sublist0 in Heqz by exact Hjz.
    inversion Heqz. auto. }
  specialize (Hselected (Z.of_nat j) Hjz Hb). rewrite Ha in Hselected. exact Hselected.
Qed.
Lemma ball_replace_length__pair_result {A} (l : list A) p v :
  Zlength (replace_Znth p v l) = Zlength l.
Proof.
  assert (forall n, length (replace_nth n l v) = length l) as Hlen.
  { induction l as [|a l IH]; intros [|n]; simpl; try reflexivity. now rewrite IH. }
  unfold replace_Znth. rewrite !Zlength_correct, Hlen. reflexivity.
Qed.
Lemma ball_pair_finished__pair_result
    b0 h0 b h x y e m mid side mx my count_x :
  0 <= m <= 400 -> 0 <= x < 52 -> 0 <= y < 52 -> 0 <= e < 52 ->
  x <> y -> x <> e -> y <> e ->
  BallStorage b0 h0 -> BallStorage b h -> Znth x h0 0 = m ->
  0 <= Znth x h 0 <= m -> 0 <= Znth y h 0 <= m -> 0 <= Znth e h 0 <= m ->
  BallFrame [x;y;e] h0 h ->
  BallSelection mid side m (Znth x (BallStacks b0 h0) [])
    (Znth y (BallStacks b0 h0) []) mx my count_x ->
  Znth x (BallStacks b h) [] =
    BallMarkedPart (Znth x (BallStacks b0 h0) []) mx 0 m 0 ++
    rev (BallMarkedPart (Znth y (BallStacks b0 h0) []) my 0 m 0) ->
  Znth y (BallStacks b h) [] = [] ->
  Znth e (BallStacks b h) [] =
    rev (BallMarkedPart (Znth x (BallStacks b0 h0) []) mx 0 m 1) ++
    rev (BallMarkedPart (Znth y (BallStacks b0 h0) []) my 0 m 1) ->
  h = replace_Znth e m (replace_Znth y 0 h0) /\
  Znth x h 0 = m /\ Znth y h 0 = 0 /\ Znth e h 0 = m /\
  BallSide mid side (Znth e (BallStacks b h) []).
Proof.
  intros Hm Hx Hy He Hxy Hxe Hye Hs0 Hs Hx0 Hxh Hyh Heh Hframe Hsel Hxeq Hyeq Heeq.
  destruct Hsel as [Hside [Hcount [Lxs [Lys [Mxs [Mys [Lx1 [Lx0 [Ly1 Ly0]]]]]]]]].
  assert (Znth x h 0 = m) as Hxf.
  { pose proof (ball_stack_length__pair_result b h x m Hs Hx Hxh (proj2 Hm)) as Hlen.
    rewrite Hxeq, Zlength_app, !Zlength_correct, length_rev in Hlen.
    rewrite Zlength_correct in Lx0, Ly0. lia. }
  assert (Znth y h 0 = 0) as Hyf.
  { pose proof (ball_stack_length__pair_result b h y m Hs Hy Hyh (proj2 Hm)) as Hlen.
    rewrite Hyeq, Zlength_correct in Hlen.
    change (0 = Znth y h 0) in Hlen. symmetry. exact Hlen. }
  assert (Znth e h 0 = m) as Hef.
  { pose proof (ball_stack_length__pair_result b h e m Hs He Heh (proj2 Hm)) as Hlen.
    rewrite Heeq, Zlength_app, !Zlength_correct, !length_rev in Hlen.
    rewrite Zlength_correct in Lx1, Ly1. lia. }
  split.
  - destruct Hs0 as [Hb0 [Hr0 Hh0]]. destruct Hs as [Hb [Hr Hh]].
    apply (proj2 (list_eq_ext _ _ 0)). split.
    + rewrite !ball_replace_length__pair_result. lia.
    + intros p Hp. rewrite Hh in Hp.
      destruct (Z.eq_dec p e) as [->|Hpe].
      * rewrite Znth_replace_Znth_Same by (rewrite ball_replace_length__pair_result; lia). exact Hef.
      * rewrite Znth_replace_Znth_Diff by (rewrite ?ball_replace_length__pair_result; lia).
        destruct (Z.eq_dec p y) as [->|Hpy].
        -- rewrite Znth_replace_Znth_Same by lia. exact Hyf.
        -- rewrite Znth_replace_Znth_Diff by lia.
           destruct (Z.eq_dec p x) as [->|Hpx].
           ++ congruence.
           ++ specialize (Hframe p (proj1 Hp)).
              assert (~ In p [x;y;e]) as Hout by (simpl; intuition congruence).
              specialize (Hframe Hout).
              rewrite (sublist_single 0 p h), (sublist_single 0 p h0) in Hframe by lia.
              inversion Hframe. reflexivity.
  - repeat split; try assumption.
    rewrite Heeq. unfold BallSide.
    apply Forall_app. split; apply Forall_rev;
      eapply ball_marked_side__pair_result; eauto; lia.
Qed.
Lemma ball_nth_in__sort_entry (ps : list Z) (i : Z) :
  0 <= i < Zlength ps -> In (Znth i ps 0) ps.
Proof.
  intros Hi. unfold Znth. apply nth_In.
  rewrite Zlength_correct in Hi. lia.
Qed.
Lemma ball_partition_entry__sort_entry m lo hi mid ps e s :
  1 <= Zlength ps -> BallRegion m lo hi (ps ++ [e]) e s ->
  BallPartition m lo hi mid (ps ++ [e]) (Znth 0 ps 0) [] []
    (sublist 1 (Zlength ps) ps) e s.
Proof.
  intros Hlen Hreg. unfold BallPartition. split; [exact Hreg|].
  assert (Heq : ps = Znth 0 ps 0 :: sublist 1 (Zlength ps) ps).
  { destruct ps as [|a ps].
    - rewrite Zlength_nil in Hlen. lia.
    - rewrite Znth0_cons. unfold sublist.
      rewrite Zlength_correct, Nat2Z.id, firstn_all. reflexivity. }
  split.
  - change (Permutation ((Znth 0 ps 0 :: sublist 1 (Zlength ps) ps) ++ [e]) (ps ++ [e])).
    rewrite <- Heq. apply Permutation_refl.
  - split; constructor.
Qed.
Lemma ball_nodup_cross__sort_entry (l r : list Z) x :
  NoDup (l ++ r) -> In x l -> ~ In x r.
Proof.
  induction l as [|a l IH]; simpl; intros Hnd Hin; [contradiction|].
  inversion Hnd as [|? ? Hnot Htail]; subst.
  destruct Hin as [Heq|Hin].
  - subst a. intro Hxr. apply Hnot. apply in_or_app. right. exact Hxr.
  - eapply IH; eauto.
Qed.
Lemma ball_partition_call__sort_entry m lo hi mid region carry lp rp todo e s h y :
  BallPartition m lo hi mid region carry lp rp todo e s ->
  BallRegionHeights m region e h -> In y todo ->
  carry <> y /\ carry <> e /\ y <> e /\ Znth carry h 0 = m /\ Znth y h 0 = m /\ Znth e h 0 = 0.
Proof.
  intros [Hreg [Hperm Hsides]] Hheights Hy.
  destruct Hreg as [Hnd [_ [He Hrest]]].
  assert (Hndall : NoDup (carry :: lp ++ rp ++ todo ++ [e])).
  { eapply Permutation_NoDup; [apply Permutation_sym; exact Hperm|exact Hnd]. }
  inversion Hndall as [|? ? Hcarry Htail]; subst.
  assert (Hcy : carry <> y).
  { intro E. subst y. apply Hcarry. apply in_or_app. right.
    apply in_or_app. right. apply in_or_app. left. exact Hy. }
  assert (Hce : carry <> e).
  { intro E. subst carry. apply Hcarry. apply in_or_app. right.
    apply in_or_app. right. apply in_or_app. right. simpl; auto. }
  assert (Hye : y <> e).
  { intro E. subst y.
    pose proof (ball_nodup_cross__sort_entry (lp ++ rp ++ todo) [e] e) as Hcross.
    apply Hcross.
    - rewrite <- !app_assoc. exact Htail.
    - apply in_or_app. right. apply in_or_app. right. exact Hy.
    - simpl; auto. }
  assert (Hinc : In carry region).
  { eapply Permutation_in; [exact Hperm|simpl; auto]. }
  assert (Hiny : In y region).
  { eapply Permutation_in; [exact Hperm|]. simpl. right.
    apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. left. exact Hy. }
  pose proof (Hheights carry Hinc) as Hhc.
  pose proof (Hheights y Hiny) as Hhy.
  pose proof (Hheights e He) as Hhe.
  repeat split; try assumption; tauto.
Qed.
Lemma ball_sort_call_budget__sort_entry m lo hi i k0 k :
  0 <= m -> lo < hi -> 1 <= i <= hi-lo ->
  k <= k0 + 6*m*(i-1) ->
  k0 + BallSortBudget m lo hi <= BallLogCapacity ->
  k + 6*m <= BallLogCapacity.
Proof.
  intros Hm Hlt Hi Hk Hb.
  assert (Hlog : 1 <= Z.log2_up (hi-lo+1)).
  { assert (0 < Z.log2_up (hi-lo+1)) by (apply Z.log2_up_pos; lia). lia. }
  unfold BallSortBudget in Hb. nia.
Qed.
Lemma ball_midpoint__sort_entry lo hi :
  1 <= lo -> lo < hi -> lo <= Z.quot (lo+hi) 2 < hi.
Proof.
  intros Hlo Hhi.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_mod (lo+hi) 2 ltac:(lia)).
  pose proof (Z.mod_pos_bound (lo+hi) 2 ltac:(lia)). lia.
Qed.
Lemma ball_prefix_restrict__sort_partition_update {A} (a b : list A) i j :
  0 <= i <= j -> sublist 0 j a = sublist 0 j b ->
  sublist 0 i a = sublist 0 i b.
Proof.
  intros H E. rewrite <- (Zsublist_Zsublist00 i j a H),
    <- (Zsublist_Zsublist00 i j b H). now rewrite E.
Qed.
Lemma ball_slice_prefix__sort_partition_update {A} (a b : list A) i j k :
  0 <= i <= j -> j <= k -> sublist 0 k a = sublist 0 k b ->
  sublist i j a = sublist i j b.
Proof.
  intros H Hk E. rewrite <- (Zsublist_Zsublist0 j k i a ltac:(lia) ltac:(lia)),
    <- (Zsublist_Zsublist0 j k i b ltac:(lia) ltac:(lia)). now rewrite E.
Qed.
Lemma ball_stacks_length__sort_partition_update b h :
  BallStorage b h -> Zlength (BallStacks b h) = 52.
Proof.
  intros [Hb [Hr Hh]]. unfold BallStacks.
  rewrite Zlength_correct, map_length, combine_length.
  rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stacks_nth__sort_partition_update b h p :
  BallStorage b h ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros [Hb [Hr Hh]]. unfold BallStacks, Znth.
  change (nth (Z.to_nat p)
    (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) ([],0)) =
    sublist 0 (nth (Z.to_nat p) h 0) (nth (Z.to_nat p) b [])).
  rewrite map_nth, combine_nth; [reflexivity|].
  rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stacks_height__sort_partition_update b h p m :
  BallStorage b h -> 0 <= p < 52 -> 0 <= Znth p h 0 <= m -> m <= 400 ->
  Zlength (Znth p (BallStacks b h) []) = Znth p h 0.
Proof.
  intros HS Hp Hh Hm. rewrite ball_stacks_nth__sort_partition_update by auto.
  rewrite Zlength_sublist; [lia|]. split; [lia|].
  destruct HS as [Hb [Hr Hlen]].
  rewrite Forall_forall in Hr.
  assert (Hin : In (Znth p b []) b).
  { unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia. }
  specialize (Hr _ Hin). lia.
Qed.
Lemma ball_frame_trans__sort_partition_update {A} r (s t u : list A) :
  BallFrame r s t -> BallFrame r t u -> BallFrame r s u.
Proof. unfold BallFrame. intros H1 H2 p Hp Hnot. rewrite H2 by auto. apply H1; auto. Qed.
Lemma ball_frame_widen__sort_partition_update {A} r r' (s t : list A) :
  (forall p, In p r -> In p r') -> BallFrame r s t -> BallFrame r' s t.
Proof. unfold BallFrame. intros Hin H p Hp Hnot. apply H; auto. Qed.
Lemma ball_frame_nth__sort_partition_update {A} r (s t : list A) d p :
  Zlength s = Zlength t -> 0 <= p < Zlength s ->
  BallFrame r s t -> ~ In p r -> Znth p t d = Znth p s d.
Proof.
  intros Hlen Hp HF Hnot. specialize (HF p ltac:(lia) Hnot).
  rewrite (sublist_single d) in HF by lia.
  rewrite (sublist_single d) in HF by lia. now inversion HF.
Qed.
Lemma ball_run_compose__sort_partition_update n m s t u ops1 ops2 :
  BallRun n m s ops1 t -> BallRun n m t ops2 u ->
  BallRun n m s (ops1 ++ ops2) u.
Proof.
  intros [ss [Hlen [Hs [Ht Hstep]]]] [tt [Klen [Kt [Ku Kstep]]]].
  pose proof (Zlength_nonneg ops1) as Hpos.
  pose proof (Zlength_nonneg ops2) as Kpos.
  set (rr := sublist 0 (Zlength ops1) ss ++ tt).
  assert (Hsub : Zlength (sublist 0 (Zlength ops1) ss) = Zlength ops1).
  { rewrite Zlength_sublist by lia. lia. }
  assert (Hleft : forall j, 0 <= j <= Zlength ops1 -> Znth j rr [] = Znth j ss []).
  { intros j Hj. unfold rr.
    destruct (Z_lt_ge_dec j (Zlength ops1)).
    - rewrite app_Znth1 by lia. rewrite Znth_sublist by lia. f_equal; lia.
    - rewrite app_Znth2 by lia. assert (j = Zlength ops1) by lia. subst j.
      rewrite Hsub, Z.sub_diag. now rewrite Kt, Ht.
  }
  assert (Hright : forall j, Zlength ops1 <= j ->
      Znth j rr [] = Znth (j - Zlength ops1) tt []).
  { intros j Hj. unfold rr. rewrite app_Znth2 by lia. now rewrite Hsub. }
  exists rr. rewrite Zlength_app. split.
  - unfold rr. rewrite Zlength_app, Hsub. lia.
  - split.
    + rewrite Hleft by lia. exact Hs.
    + split.
      * rewrite Hright by lia. replace (Zlength ops1 + Zlength ops2 - Zlength ops1)
          with (Zlength ops2) by lia. exact Ku.
      * intros j Hj. destruct (Z_lt_ge_dec j (Zlength ops1)).
        -- rewrite app_Znth1 by lia. rewrite !Hleft by lia. apply Hstep; lia.
        -- rewrite app_Znth2 by lia. rewrite !Hright by lia.
           replace (j + 1 - Zlength ops1) with (j - Zlength ops1 + 1) by lia.
           apply Kstep; lia.
Qed.
Lemma ball_log_widen__sort_partition_update r r' ops :
  (forall p, In p r -> In p r') -> BallLogIn r ops -> BallLogIn r' ops.
Proof.
  unfold BallLogIn. intros Hin H. rewrite Forall_forall in *.
  intros op Hop. destruct (H op Hop) as [x [y [E [Hx Hy]]]].
  exists x,y. repeat split; auto.
Qed.
Lemma ball_todo_head__sort_partition_update ps i hi :
  0 <= i < hi -> hi = Zlength ps ->
  sublist i hi ps = Znth i ps 0 :: sublist (i+1) hi ps.
Proof.
  intros H E. rewrite (sublist_split i hi (i+1)) by lia.
  rewrite (sublist_single 0) by lia. reflexivity.
Qed.
Lemma ball_contents_perm_region__sort_partition_update r r' s :
  Permutation r r' -> Permutation (BallContents r s) (BallContents r' s).
Proof.
  intros H. unfold BallContents. induction H; simpl; auto.
  - apply Permutation_app_head; auto.
  - rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
  - etransitivity; eauto.
Qed.
Lemma ball_region_extract__sort_partition_update (r : list Z) x y :
  NoDup r -> In x r -> In y r -> x <> y ->
  exists rr, Permutation r (x :: y :: rr) /\ ~ In x rr /\ ~ In y rr.
Proof.
  intros Hnd Hx Hy Hxy. apply in_split in Hx. destruct Hx as [a [b E]]. subst r.
  assert (P : Permutation (a ++ x :: b) (x :: a ++ b)).
  { apply Permutation_sym. apply Permutation_middle. }
  assert (Hnd' : NoDup (x :: a ++ b)) by (eapply Permutation_NoDup; eauto).
  assert (Hy' : In y (a ++ b)).
  { apply (Permutation_in y P) in Hy. simpl in Hy. destruct Hy; [congruence|auto]. }
  apply in_split in Hy'. destruct Hy' as [c [d E]].
  exists (c ++ d). assert (P' : Permutation (a ++ x :: b) (x :: y :: c ++ d)).
  { eapply Permutation_trans; [exact P|]. rewrite E. constructor.
    apply Permutation_sym. apply Permutation_middle. }
  split; [exact P'|]. assert (HN : NoDup (x :: y :: c ++ d)).
  { eapply Permutation_NoDup; eauto. }
  inversion HN as [|? ? Hnot Htail]; subst.
  inversion Htail; subst. split; simpl in *; tauto.
Qed.
Lemma ball_contents_update_outside__sort_partition_update r s p v :
  0 <= p < Zlength s -> (forall q, In q r -> 0 <= q < Zlength s /\ q <> p) ->
  BallContents r (replace_Znth p v s) = BallContents r s.
Proof.
  intros Hp Hr. unfold BallContents. f_equal. apply map_ext_in.
  intros q Hq. destruct (Hr q Hq). apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma ball_contents_two__sort_partition_update r rr s x y :
  Permutation r (x :: y :: rr) ->
  Permutation (BallContents r s) (Znth x s [] ++ Znth y s [] ++ BallContents rr s).
Proof.
  intro H. pose proof (ball_contents_perm_region__sort_partition_update r (x::y::rr) s H).
  exact H0.
Qed.
Lemma ball_step_contents__sort_partition_update n m r s t op :
  NoDup r -> (forall p, In p r -> 0 <= p < Zlength s) ->
  BallStep n m op s t ->
  (exists x y, op = [x;y] /\ In x r /\ In y r) ->
  Zlength t = Zlength s /\ Permutation (BallContents r s) (BallContents r t).
Proof.
  intros Hnd Hr [x [y [Hop [Hx [Hy [Hxy [Hfull [Hspace Et]]]]]]]]
    [x' [y' [Hop' [HinX HinY]]]].
  assert (HxyEq : x'=x /\ y'=y) by (rewrite Hop in Hop'; inversion Hop'; auto).
  destruct HxyEq as [E1 E2]. subst x' y'.
  destruct (Hr x HinX) as [Hxp Hxl]. destruct (Hr y HinY) as [Hyp Hyl].
  destruct (ball_region_extract__sort_partition_update r x y Hnd HinX HinY Hxy)
    as [rr [HP [Hnotx Hnoty]]].
  subst t. split; [now rewrite !Zlength_replace_Znth|].
  set (xx := sublist 0 (Zlength (Znth x s []) - 1) (Znth x s [])).
  set (v := Znth (Zlength (Znth x s []) - 1) (Znth x s []) 0).
  assert (HX : Znth x s [] = xx ++ [v]).
  { unfold xx,v. rewrite <- (sublist_self (Znth x s []) (Zlength (Znth x s [])) eq_refl) at 1.
    rewrite (sublist_split 0 (Zlength (Znth x s [])) (Zlength (Znth x s [])-1)) by lia.
    assert (Hlast : sublist (Zlength (Znth x s [])-1) (Zlength (Znth x s [])) (Znth x s []) =
      [Znth (Zlength (Znth x s [])-1) (Znth x s []) 0]).
    { replace (Zlength (Znth x s [])) with ((Zlength (Znth x s [])-1)+1) at 2 by lia.
      apply sublist_single. lia. }
    rewrite Hlast. reflexivity. }
  eapply Permutation_trans; [apply ball_contents_two__sort_partition_update; exact HP|].
  apply Permutation_sym.
  eapply Permutation_trans; [apply ball_contents_two__sort_partition_update; exact HP|].
  rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth;lia).
  rewrite Znth_replace_Znth_Same by lia.
  rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
  assert (HRR : forall q, In q rr -> 0 <= q < Zlength s /\ q <> x /\ q <> y).
  { intros q Hq. split.
    - apply Hr. eapply Permutation_in; [apply Permutation_sym; exact HP|]. simpl;auto.
    - split; intro E; subst q; [apply Hnotx|apply Hnoty]; exact Hq. }
  assert (Hinner : BallContents rr (replace_Znth x xx s) = BallContents rr s).
  { apply ball_contents_update_outside__sort_partition_update; [lia|].
    intros q Hq. destruct (HRR q Hq) as [Hb [Hqx Hqy]]. auto. }
  assert (Houter : BallContents rr (replace_Znth y (Znth y s []++[v]) (replace_Znth x xx s)) =
      BallContents rr (replace_Znth x xx s)).
  { apply ball_contents_update_outside__sort_partition_update; [rewrite Zlength_replace_Znth;lia|].
    intros q Hq. destruct (HRR q Hq) as [Hb [Hqx Hqy]]. rewrite Zlength_replace_Znth. auto. }
  rewrite Houter,Hinner.
  fold xx v. rewrite HX. rewrite !app_assoc.
  apply Permutation_app_tail.
  rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
Qed.
Lemma ball_run_preserves__sort_partition_update n m r s ops t :
  NoDup r -> (forall p, In p r -> 0 <= p < Zlength s) ->
  BallRun n m s ops t -> BallLogIn r ops ->
  Zlength t = Zlength s /\ Permutation (BallContents r s) (BallContents r t).
Proof.
  intros Hnd Hr [ss [Hlen [Hs [Ht Hstep]]]] Hlog.
  assert (Hinv : forall j : nat, Z.of_nat j <= Zlength ops ->
    Zlength (Znth (Z.of_nat j) ss []) = Zlength s /\
    Permutation (BallContents r s) (BallContents r (Znth (Z.of_nat j) ss []))).
  { induction j as [|j IH]; intro Hj.
    - simpl. rewrite Hs. split; auto.
    - destruct (IH ltac:(lia)) as [HL HP].
      assert (HS := Hstep (Z.of_nat j) ltac:(lia)).
      assert (Hlogj : exists x y, Znth (Z.of_nat j) ops [] = [x;y] /\ In x r /\ In y r).
      { unfold BallLogIn in Hlog. rewrite Forall_forall in Hlog. apply Hlog.
        unfold Znth. apply nth_In. rewrite Zlength_correct in Hj. lia. }
      destruct (ball_step_contents__sort_partition_update n m r
        (Znth (Z.of_nat j) ss []) (Znth (Z.of_nat j+1) ss [])
        (Znth (Z.of_nat j) ops []) Hnd ltac:(intros; rewrite HL; auto) HS Hlogj)
        as [HL' HP'].
      replace (Z.of_nat (S j)) with (Z.of_nat j+1) by lia.
      split; [lia|]. etransitivity; eauto.
  }
  pose proof (Zlength_nonneg ops).
  specialize (Hinv (Z.to_nat (Zlength ops)) ltac:(lia)).
  rewrite Z2Nat.id in Hinv by lia. now rewrite Ht in Hinv.
Qed.
Lemma ball_filter_perm__sort_partition_update {A} (f : A -> bool) a b :
  Permutation a b -> Permutation (filter f a) (filter f b).
Proof.
  intros H. induction H; simpl.
  - constructor.
  - destruct (f x); simpl; [constructor;auto|auto].
  - destruct (f x), (f y); simpl; auto using perm_swap.
  - etransitivity; eauto.
Qed.
Lemma ball_contents_forall__sort_partition_update (P : Z -> Prop) r s :
  Forall P (BallContents r s) <-> forall p, In p r -> Forall P (Znth p s []).
Proof.
  unfold BallContents. split.
  - intros H p Hp. rewrite Forall_forall in H. rewrite Forall_forall. intros v Hv. apply H.
    apply in_concat. exists (Znth p s []). split; [apply in_map_iff; exists p;split;auto|auto].
  - intros H. rewrite Forall_forall. intros v Hv. apply in_concat in Hv. destruct Hv as [xs [Hxs Hv]].
    apply in_map_iff in Hxs. destruct Hxs as [p [E Hp]]. subst xs.
    specialize (H p Hp). rewrite Forall_forall in H. auto.
Qed.
Lemma ball_region_run__sort_partition_update n m lo hi r e e' s t ops :
  BallRegion m lo hi r e s ->
  (forall p, In p r -> 0 <= p < Zlength s) ->
  BallRun n m s ops t -> BallLogIn r ops ->
  In e' r -> Znth e' t [] = [] ->
  (forall p, In p r -> p <> e' -> Zlength (Znth p t []) = m) ->
  BallRegion m lo hi r e' t.
Proof.
  intros HR Hb HRUN HLOG He' Hempty Hfull.
  destruct HR as [Hnd [Hlen [He [HE [HS HM]]]]].
  destruct (ball_run_preserves__sort_partition_update n m r s ops t Hnd Hb HRUN HLOG)
    as [HL HP].
  assert (Hall : Forall (fun c => lo <= c <= hi) (BallContents r s)).
  { apply ball_contents_forall__sort_partition_update. intros p Hp.
    destruct (Z.eq_dec p e) as [E|Hne]; [subst; rewrite HE; constructor|apply (HS p Hp Hne)]. }
  assert (Hall' : Forall (fun c => lo <= c <= hi) (BallContents r t)).
  { eapply Permutation_Forall; eauto. }
  split; [exact Hnd|]. split; [exact Hlen|]. split; [exact He'|].
  split; [exact Hempty|]. split.
  - intros p Hp Hne. split; [auto|].
    apply (proj1 (ball_contents_forall__sort_partition_update _ _ _) Hall' p Hp).
  - intros c Hc. unfold BallMultiplicity in *.
    pose proof (Permutation_length (ball_filter_perm__sort_partition_update (Z.eqb c) _ _ HP)).
    rewrite !Zlength_correct. specialize (HM c Hc). rewrite Zlength_correct in HM. lia.
Qed.
Lemma ball_nodup_app_disjoint__sort_partition_update {A} (a b : list A) :
  NoDup (a ++ b) -> forall x, In x a -> ~ In x b.
Proof.
  induction a as [|v a IH]; simpl; intros Hnd x Hx; [contradiction|].
  inversion Hnd as [|? ? Hnot Htail]; subst. destruct Hx as [<-|Hx].
  - intro Hin. apply Hnot. apply in_or_app. auto.
  - eapply IH; eauto.
Qed.
Lemma ball_partition_footprint__sort_partition_update m lo hi mid r carry l rr y todo e s :
  BallPartition m lo hi mid r carry l rr (y::todo) e s ->
  In carry r /\ In y r /\ In e r /\
  (forall p, In p (l++rr) -> ~ In p [carry;y;e]).
Proof.
  intros [[Hnd Hreg] [HP Hsides]].
  assert (HN : NoDup (carry :: l ++ rr ++ (y::todo) ++ [e])).
  { eapply Permutation_NoDup; [apply Permutation_sym; exact HP|exact Hnd]. }
  assert (HI : forall p, In p (carry :: l ++ rr ++ (y::todo) ++ [e]) -> In p r).
  { intros. eapply Permutation_in; eauto. }
  split; [apply HI; simpl; tauto|].
  split; [apply HI; right; apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; simpl;auto|].
  split; [apply HI; right; apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; simpl;auto|].
  intros p Hp. inversion HN as [|? ? Hc Htail]; subst.
  assert (HD : NoDup ((l ++ rr) ++ ((y::todo) ++ [e]))).
  { rewrite <- app_assoc. exact Htail. }
  pose proof (ball_nodup_app_disjoint__sort_partition_update (l++rr) ((y::todo)++[e]) HD p Hp) as Hdis.
  simpl. intros [E|[E|[E|Hfalse]]]; [subst|subst|subst|contradiction].
  - apply Hc. repeat rewrite in_app_iff. apply in_app_iff in Hp. tauto.
  - apply Hdis. simpl; auto.
  - apply Hdis. simpl. right. apply in_or_app. right. simpl; auto.
Qed.
Lemma ball_partition_reorder_left__sort_partition_update (l r todo : list Z) e y :
  Permutation ((l++[e])++r++todo++[y]) (l++r++(y::todo)++[e]).
Proof.
  rewrite <- app_assoc. apply Permutation_app_head. simpl.
  transitivity ((r++todo++[y])++[e]).
  - apply Permutation_cons_append.
  - rewrite <- app_assoc. apply Permutation_app_head.
    change (Permutation ((todo++[y])++[e]) ((y::todo)++[e])).
    apply (@Permutation_app_tail Z (todo++[y]) (y::todo) [e]).
    apply Permutation_sym. apply Permutation_cons_append.
Qed.
Lemma ball_partition_reorder_right__sort_partition_update (l r todo : list Z) e y :
  Permutation (l++(r++[e])++todo++[y]) (l++r++(y::todo)++[e]).
Proof.
  apply Permutation_app_head. rewrite <- app_assoc. apply Permutation_app_head. simpl.
  transitivity ((todo++[y])++[e]).
  - apply Permutation_cons_append.
  - change (Permutation ((todo++[y])++[e]) ((y::todo)++[e])).
    apply (@Permutation_app_tail Z (todo++[y]) (y::todo) [e]). apply Permutation_sym. apply Permutation_cons_append.
Qed.
Lemma ball_partition_step__sort_partition_update m lo hi mid r carry l rr y todo e s t side :
  BallPartition m lo hi mid r carry l rr (y::todo) e s ->
  BallRegion m lo hi r y t ->
  Zlength s = Zlength t -> (forall p, In p r -> 0 <= p < Zlength s) ->
  BallFrame [carry;y;e] s t -> BallSide mid side (Znth e t []) ->
  (side = 0 \/ side = 1) ->
  BallPartition m lo hi mid r carry
    (if Z.eqb side 1 then l++[e] else l)
    (if Z.eqb side 1 then rr else rr++[e]) todo y t.
Proof.
  intros HP HR HL Hb HF HE Hside.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ HP)
    as [Hcarry [Hy [He Hdis]]].
  destruct HP as [Hreg [Hperm [Hl Hr]]].
  assert (Hkeep : forall p, In p (l++rr) -> Znth p t [] = Znth p s []).
  { intros p Hp. apply (ball_frame_nth__sort_partition_update [carry;y;e] s t [] p HL).
    - apply Hb. eapply Permutation_in; [exact Hperm|]. simpl. right.
      repeat rewrite in_app_iff. apply in_app_iff in Hp. tauto.
    - exact HF.
    - apply Hdis; auto.
  }
  assert (Hl' : Forall (fun p => BallSide mid 1 (Znth p t [])) l).
  { rewrite Forall_forall in *. intros p Hp. rewrite Hkeep; [auto|apply in_or_app;auto]. }
  assert (Hr' : Forall (fun p => BallSide mid 0 (Znth p t [])) rr).
  { rewrite Forall_forall in *. intros p Hp. rewrite Hkeep; [auto|apply in_or_app;auto]. }
  destruct Hside as [Hside0 | Hside1]; subst side; simpl.
  - split; [exact HR|]. split.
    + eapply Permutation_trans; [|exact Hperm]. constructor.
      apply ball_partition_reorder_right__sort_partition_update.
    + split; [exact Hl'|]. apply Forall_app. split; [exact Hr'|]. constructor; [exact HE|constructor].
  - split; [exact HR|]. split.
    + eapply Permutation_trans; [|exact Hperm]. constructor.
      apply ball_partition_reorder_left__sort_partition_update.
    + split; [|exact Hr']. apply Forall_app. split; [exact Hl'|]. constructor; [exact HE|constructor].
Qed.
Lemma ball_sublist_beyond__sort_partition_update {A} (l : list A) p q :
  0 <= p -> Zlength l <= p -> sublist p q l = [].
Proof.
  intros Hp Hl. unfold sublist. apply skipn_all2.
  rewrite length_firstn. rewrite Zlength_correct in Hl. lia.
Qed.
Lemma ball_frame_replace__sort_partition_update (r h : list Z) (p v : Z) :
  0 <= p < Zlength h -> In p r -> BallFrame r h (replace_Znth p v h).
Proof.
  intros Hp Hin q Hq Hnot.
  destruct (Z_lt_ge_dec q (Zlength h)).
  - rewrite (sublist_single 0) by (rewrite ?Zlength_replace_Znth;lia).
    rewrite (sublist_single 0) by lia. f_equal.
    apply Znth_replace_Znth_Diff; [exact Hp|lia|]. intro E. subst q. contradiction.
  - rewrite !ball_sublist_beyond__sort_partition_update by (rewrite ?Zlength_replace_Znth;lia).
    reflexivity.
Qed.
Lemma ball_heights_update__sort_partition_update m r e y h h' :
  BallRegionHeights m r e h ->
  (forall p, In p r -> 0 <= p < Zlength h) ->
  0 <= e < Zlength h -> 0 <= y < Zlength h -> e <> y ->
  h' = replace_Znth e m (replace_Znth y 0 h) ->
  BallRegionHeights m r y h'.
Proof.
  intros HR Hb He Hy Hne -> p Hp. pose proof (Hb p Hp) as Hpb.
  destruct (Z.eq_dec p y) as [-> | Hpy].
  - left. split; [reflexivity|]. rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth;lia).
    apply Znth_replace_Znth_Same; auto.
  - right. split; [exact Hpy|]. destruct (Z.eq_dec p e) as [-> | Hpe].
    + apply Znth_replace_Znth_Same. rewrite Zlength_replace_Znth;lia.
    + destruct (HR p Hp) as [[E H0]|[E Hm]]; [congruence|].
      rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth;lia). exact Hm.
Qed.
Lemma ball_call_budget__sort_partition_update m lo hi i k0 k k1 :
  2 <= m -> lo < hi -> 1 <= i <= hi-lo ->
  k <= k0 + 6*m*(i-1) -> k1 <= k+6*m ->
  k1 <= k0+BallSortBudget m lo hi.
Proof.
  intros Hm Hlo Hi Hk Hk1.
  assert (HL : 0 < Z.log2_up (hi-lo+1)) by (apply Z.log2_up_pos;lia).
  unfold BallSortBudget. nia.
Qed.
Lemma ball_log_compose__sort_partition_update r r' a b i j k :
  0 <= i <= j -> j <= k <= Zlength b ->
  sublist 0 j b = sublist 0 j a ->
  BallLogIn r (sublist i j a) -> BallLogIn r' (sublist j k b) ->
  (forall p, In p r' -> In p r) -> BallLogIn r (sublist i k b).
Proof.
  intros Hij Hjk HE HA HB HI. rewrite (sublist_split i k j) by lia.
  unfold BallLogIn. apply Forall_app. split.
  - rewrite (ball_slice_prefix__sort_partition_update b a i j j) by (auto;lia). exact HA.
  - eapply ball_log_widen__sort_partition_update; eauto.
Qed.
Lemma ball_run_log_compose__sort_partition_update n m s t u a b i j k :
  0 <= i <= j -> j <= k <= Zlength b ->
  sublist 0 j b = sublist 0 j a ->
  BallRun n m s (sublist i j a) t -> BallRun n m t (sublist j k b) u ->
  BallRun n m s (sublist i k b) u.
Proof.
  intros Hij Hjk HE HA HB. rewrite (sublist_split i k j) by lia.
  rewrite (ball_slice_prefix__sort_partition_update b a i j j) by (auto;lia).
  eapply ball_run_compose__sort_partition_update; eauto.
Qed.
Lemma ball_region_bounds__sort_partition_update ps e0 :
  (forall j, 0 <= j < Zlength ps -> 1 <= Znth j ps 0 <= 51) ->
  1 <= e0 <= 51 ->
  forall p, In p (ps++[e0]) -> 0 <= p < 52.
Proof.
  intros Hps He p Hp. apply in_app_iff in Hp. destruct Hp as [Hp|[<-|[]]]; [|lia].
  destruct (@In_nth Z ps p 0 Hp) as [j [Hj E]].
  specialize (Hps (Z.of_nat j) ltac:(rewrite Zlength_correct;lia)).
  unfold Znth in Hps. rewrite Nat2Z.id in Hps. rewrite E in Hps. lia.
Qed.
Lemma ball_sort_partition_result__sort_partition_update n m lo hi mid r carry l rr y todo e b h b' h' ops side :
  2 <= m <= 400 ->
  BallPartition m lo hi mid r carry l rr (y::todo) e (BallStacks b h) ->
  (forall p, In p r -> 0 <= p < 52) ->
  BallStorage b h -> BallStorage b' h' ->
  BallRegionHeights m r e h ->
  h' = replace_Znth e m (replace_Znth y 0 h) ->
  Znth y h' 0 = 0 -> Znth e h' 0 = m ->
  BallSide mid side (Znth e (BallStacks b' h') []) ->
  BallFrame [carry;y;e] (BallStacks b h) (BallStacks b' h') ->
  BallRun n m (BallStacks b h) ops (BallStacks b' h') -> BallLogIn [carry;y;e] ops ->
  (side = 0 \/ side = 1) ->
  BallPartition m lo hi mid r carry
    (if Z.eqb side 1 then l++[e] else l)
    (if Z.eqb side 1 then rr else rr++[e]) todo y (BallStacks b' h') /\
  BallRegionHeights m r y h'.
Proof.
  intros Hm HP Hb HS HT HH HE Hy He Hside HF Hrun Hlog H01.
  destruct (ball_partition_footprint__sort_partition_update _ _ _ _ _ _ _ _ _ _ _ _ HP)
    as [Hcarry [Hiny [Hine Hdis]]].
  assert (Hne : e <> y) by (intro E; subst;lia).
  assert (Hh : Zlength h = 52) by (destruct HS as [_ [_ H]];auto).
  assert (Ht : Zlength h' = 52) by (destruct HT as [_ [_ H]];auto).
  assert (HLs : Zlength (BallStacks b h) = 52) by (apply ball_stacks_length__sort_partition_update;auto).
  assert (HLt : Zlength (BallStacks b' h') = 52) by (apply ball_stacks_length__sort_partition_update;auto).
  assert (HH' : BallRegionHeights m r y h').
  { eapply ball_heights_update__sort_partition_update; eauto; rewrite Hh; auto. }
  assert (HR' : BallRegion m lo hi r y (BallStacks b' h')).
  { eapply (ball_region_run__sort_partition_update n m lo hi r e y (BallStacks b h)
      (BallStacks b' h') ops).
    - exact (proj1 HP).
    - intros p Hp. rewrite HLs. apply Hb; auto.
    - exact Hrun.
    - eapply ball_log_widen__sort_partition_update; [|exact Hlog].
      intros p [-> | [-> | [-> | []]]]; auto.
    - exact Hiny.
    - rewrite ball_stacks_nth__sort_partition_update by auto. rewrite Hy. apply Zsublist_nil;lia.
    - intros p Hp Hpy. destruct (HH' p Hp) as [[E H0]|[E Hm']]; [congruence|].
      rewrite ball_stacks_height__sort_partition_update with (m:=m) by (auto;try apply Hb;lia).
      exact Hm'.
  }
  split; [|exact HH']. eapply ball_partition_step__sort_partition_update; eauto; try lia.
  intros p Hp. rewrite HLs. auto.
Qed.
Lemma ball_sort_partition_left__sort_partition_update n m lo hi mid r carry l rr y todo e b h b' h' ops :
  2 <= m <= 400 ->
  BallPartition m lo hi mid r carry l rr (y::todo) e (BallStacks b h) ->
  (forall p, In p r -> 0 <= p < 52) ->
  BallStorage b h -> BallStorage b' h' -> BallRegionHeights m r e h ->
  h' = replace_Znth e m (replace_Znth y 0 h) ->
  Znth y h' 0 = 0 -> Znth e h' 0 = m ->
  BallSide mid 1 (Znth e (BallStacks b' h') []) ->
  BallFrame [carry;y;e] (BallStacks b h) (BallStacks b' h') ->
  BallRun n m (BallStacks b h) ops (BallStacks b' h') -> BallLogIn [carry;y;e] ops ->
  BallPartition m lo hi mid r carry (l++[e]) rr todo y (BallStacks b' h').
Proof.
  intros Hm HP Hb HS HT HH HE Hy He Hside HF Hrun Hlog.
  destruct (ball_sort_partition_result__sort_partition_update n m lo hi mid r carry l rr y todo e b h b' h' ops 1 Hm HP Hb HS HT HH HE Hy He Hside HF Hrun Hlog (or_intror eq_refl)) as [H _]. exact H.
Qed.
Lemma ball_sort_partition_right__sort_partition_update n m lo hi mid r carry l rr y todo e b h b' h' ops :
  2 <= m <= 400 ->
  BallPartition m lo hi mid r carry l rr (y::todo) e (BallStacks b h) ->
  (forall p, In p r -> 0 <= p < 52) ->
  BallStorage b h -> BallStorage b' h' -> BallRegionHeights m r e h ->
  h' = replace_Znth e m (replace_Znth y 0 h) ->
  Znth y h' 0 = 0 -> Znth e h' 0 = m ->
  BallSide mid 0 (Znth e (BallStacks b' h') []) ->
  BallFrame [carry;y;e] (BallStacks b h) (BallStacks b' h') ->
  BallRun n m (BallStacks b h) ops (BallStacks b' h') -> BallLogIn [carry;y;e] ops ->
  BallPartition m lo hi mid r carry l (rr++[e]) todo y (BallStacks b' h').
Proof.
  intros Hm HP Hb HS HT HH HE Hy He Hside HF Hrun Hlog.
  destruct (ball_sort_partition_result__sort_partition_update n m lo hi mid r carry l rr y todo e b h b' h' ops 0 Hm HP Hb HS HT HH HE Hy He Hside HF Hrun Hlog (or_introl eq_refl)) as [H _]. exact H.
Qed.
Lemma ball_budget_width__sort_recursive_pre : forall m w k,
  0 <= m -> 2 <= w <= 50 -> 2 * k - 1 <= w <= 2 * k ->
  6*m*(w-1) + 6*m*k*Z.log2_up k +
  6*m*(w-k)*Z.log2_up (w-k) <= 6*m*w*Z.log2_up w.
Proof.
  intros m w k Hm Hw Hk.
  assert (Hcases : w = 2 \/ w = 3 \/ w = 4 \/ w = 5 \/ w = 6 \/ w = 7 \/ w = 8 \/ w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15 \/ w = 16 \/ w = 17 \/ w = 18 \/ w = 19 \/ w = 20 \/ w = 21 \/ w = 22 \/ w = 23 \/ w = 24 \/ w = 25 \/ w = 26 \/ w = 27 \/ w = 28 \/ w = 29 \/ w = 30 \/ w = 31 \/ w = 32 \/ w = 33 \/ w = 34 \/ w = 35 \/ w = 36 \/ w = 37 \/ w = 38 \/ w = 39 \/ w = 40 \/ w = 41 \/ w = 42 \/ w = 43 \/ w = 44 \/ w = 45 \/ w = 46 \/ w = 47 \/ w = 48 \/ w = 49 \/ w = 50) by lia.
  decompose [or] Hcases; clear Hcases;
  match goal with He : w = ?v |- _ =>
    let kv := eval vm_compute in ((v + 1) / 2) in
    let lk := eval vm_compute in (Z.log2_up kv) in
    let lr := eval vm_compute in (Z.log2_up (v-kv)) in
    let lw := eval vm_compute in (Z.log2_up v) in
    subst w; assert (k = kv) by lia; subst k;
    change (6*m*(v-1) + 6*m*kv*lk + 6*m*(v-kv)*lr <= 6*m*v*lw); nia
  end.
Qed.
Lemma ball_sort_budget__sort_recursive_pre : forall m lo hi,
  0 <= m -> 1 <= lo < hi -> hi <= 50 ->
  6*m*(hi-lo) + BallSortBudget m lo ((lo+hi)/2) +
  BallSortBudget m ((lo+hi)/2+1) hi <= BallSortBudget m lo hi.
Proof.
  intros m lo hi Hm Hlo Hhi.
  pose proof (Z.div_mod (lo+hi) 2 ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound (lo+hi) 2 ltac:(lia)) as Hmod.
  pose proof (ball_budget_width__sort_recursive_pre m (hi-lo+1)
    ((lo+hi)/2-lo+1) Hm ltac:(lia) ltac:(lia)) as Hbudget.
  replace (hi-lo+1-1) with (hi-lo) in Hbudget by lia.
  unfold BallSortBudget.
  replace (hi - ((lo + hi) / 2 + 1) + 1)
    with ((hi-lo+1)-((lo+hi)/2-lo+1)) by lia.
  exact Hbudget.
Qed.
Lemma ball_contents_app__sort_recursive_pre : forall a b s,
  BallContents (a ++ b) s = BallContents a s ++ BallContents b s.
Proof. intros. unfold BallContents. rewrite map_app, concat_app. reflexivity. Qed.
Lemma ball_mult_app__sort_recursive_pre : forall c a b,
  BallMultiplicity c (a ++ b) = BallMultiplicity c a + BallMultiplicity c b.
Proof. intros. unfold BallMultiplicity. rewrite filter_app, Zlength_app. reflexivity. Qed.
Lemma ball_mult_absent__sort_recursive_pre : forall c xs,
  Forall (fun x => x <> c) xs -> BallMultiplicity c xs = 0.
Proof.
  intros c xs H. induction H; unfold BallMultiplicity in *; simpl; auto.
  destruct (Z.eqb c x) eqn:He; simpl; [apply Z.eqb_eq in He; congruence|exact IHForall].
Qed.
Lemma ball_nodup_app__sort_recursive_pre : forall (a b : list Z),
  NoDup (a ++ b) -> NoDup a /\ NoDup b /\
  (forall p, In p a -> ~ In p b).
Proof.
  induction a as [|x a IH]; simpl; intros b Hnd.
  - split; [constructor|]. split; [exact Hnd|tauto].
  - inversion Hnd as [|? ? Hnot Htail]; subst.
    destruct (IH b Htail) as [Ha [Hb Hd]].
    split; [constructor; [intro Hin; apply Hnot; apply in_or_app; auto|exact Ha]|].
    split; [exact Hb|]. intros p [Hp|Hp] Hpb.
    + subst p. apply Hnot. apply in_or_app; auto.
    + exact (Hd p Hp Hpb).
Qed.
Lemma ball_stack_nth__sort_recursive_pre : forall b h p,
  BallStorage b h -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros b h p [Hb [Hrows Hh]] Hp.
  unfold BallStacks, Znth.
  change (nth (Z.to_nat p)
    (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) ([],0)) =
    sublist 0 (nth (Z.to_nat p) h 0) (nth (Z.to_nat p) b [])).
  rewrite map_nth, combine_nth.
  - reflexivity.
  - rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma ball_stacks_length__sort_recursive_pre : forall b h,
  BallStorage b h -> Zlength (BallStacks b h) = 52.
Proof.
  intros b h [Hb [Hrows Hh]]. unfold BallStacks.
  rewrite Zlength_correct, length_map, length_combine.
  rewrite Zlength_correct in Hb, Hh.
  assert (length b = 52%nat) by lia.
  assert (length h = 52%nat) by lia.
  rewrite H, H0. reflexivity.
Qed.
Lemma ball_frame_nth__sort_recursive_pre : forall (A : Type)
  (r : list Z) (s t : list A) p d,
  BallFrame r s t -> 0 <= p < Zlength s -> 0 <= p < Zlength t ->
  ~ In p r -> Znth p t d = Znth p s d.
Proof.
  intros A r s t p d Hf Hs Ht Hnot.
  specialize (Hf p ltac:(lia) Hnot).
  rewrite (sublist_single d p t Ht), (sublist_single d p s Hs) in Hf.
  inversion Hf. reflexivity.
Qed.
Lemma ball_mult_contents_perm__sort_recursive_pre : forall c a b s,
  Permutation a b ->
  BallMultiplicity c (BallContents a s) = BallMultiplicity c (BallContents b s).
Proof.
  intros c a b s Hp. induction Hp as [|x a b Hp IH|x y a|a b d Hp1 IH1 Hp2 IH2].
  - reflexivity.
  - change (BallMultiplicity c (Znth x s [] ++ BallContents a s) =
      BallMultiplicity c (Znth x s [] ++ BallContents b s)).
    rewrite !ball_mult_app__sort_recursive_pre, IH. reflexivity.
  - change (BallMultiplicity c (Znth y s [] ++ Znth x s [] ++ BallContents a s) =
      BallMultiplicity c (Znth x s [] ++ Znth y s [] ++ BallContents a s)).
    rewrite !ball_mult_app__sort_recursive_pre. lia.
  - lia.
Qed.
Lemma ball_nodup_join__sort_recursive_pre : forall (a b : list Z),
  NoDup a -> NoDup b -> (forall p, In p a -> ~ In p b) -> NoDup (a ++ b).
Proof.
  intros a b Ha. induction Ha as [|x a Hnot Ha IH]; intros Hb Hd; simpl.
  - exact Hb.
  - constructor.
    + intro Hx. apply in_app_or in Hx. destruct Hx as [Hx|Hx].
      * exact (Hnot Hx).
      * exact (Hd x (or_introl eq_refl) Hx).
    + apply IH; [exact Hb|]. intros p Hp. apply Hd. right; exact Hp.
Qed.
Lemma ball_contents_forall__sort_recursive_pre : forall (P : Z -> Prop) r s,
  (forall p, In p r -> Forall P (Znth p s [])) -> Forall P (BallContents r s).
Proof.
  intros P r s. induction r as [|p r IH]; intros H; simpl.
  - constructor.
  - change (Forall P (Znth p s [] ++ BallContents r s)).
    apply Forall_app. split.
    + apply H. left; reflexivity.
    + apply IH. intros q Hq. apply H. right; exact Hq.
Qed.
Lemma ball_bipartition_subregions__sort_recursive_pre : forall m lo hi mid region left right e s,
  lo <= mid < hi -> BallBipartition m lo hi mid region left right e s ->
  BallRegion m lo mid (left ++ [e]) e s /\
  BallRegion m (mid+1) hi (right ++ [e]) e s.
Proof.
  intros m lo hi mid region left right e s Hmid
    [[Hnd [Hlen [Hein [Hempty [Hfull Hcount]]]]]
      [Hperm [Hllen [Hrlen [HsideL HsideR]]]]].
  assert (Hndall : NoDup (left ++ right ++ [e])).
  { eapply Permutation_NoDup; [apply Permutation_sym; exact Hperm|exact Hnd]. }
  destruct (ball_nodup_app__sort_recursive_pre left (right ++ [e]) Hndall)
    as [HndL [HndRE Hdis]].
  destruct (ball_nodup_app__sort_recursive_pre right [e] HndRE)
    as [HndR [HndE HdisRE]].
  assert (HnotL : ~ In e left).
  { intro He. apply (Hdis e He). apply in_or_app. right; simpl; auto. }
  assert (HnotR : ~ In e right).
  { intro He. apply (HdisRE e He). simpl; auto. }
  assert (HndLE : NoDup (left ++ [e])).
  { apply ball_nodup_join__sort_recursive_pre; auto.
    intros p Hp [Hpe|Hpfalse]; [subst p; exact (HnotL Hp)|contradiction]. }
  assert (HmemL : forall p, In p left -> In p region).
  { intros p Hp. eapply Permutation_in; [exact Hperm|]. apply in_or_app. left; exact Hp. }
  assert (HmemR : forall p, In p right -> In p region).
  { intros p Hp. eapply Permutation_in; [exact Hperm|]. apply in_or_app. right.
    apply in_or_app. left; exact Hp. }
  assert (Hcontents : BallContents (left ++ right ++ [e]) s =
    BallContents left s ++ BallContents right s).
  { rewrite !ball_contents_app__sort_recursive_pre.
    change (BallContents left s ++ (BallContents right s ++ (Znth e s [] ++ [])) =
      BallContents left s ++ BallContents right s).
    rewrite Hempty. simpl. rewrite app_nil_r. reflexivity. }
  assert (HcontentsL : BallContents (left ++ [e]) s = BallContents left s).
  { rewrite ball_contents_app__sort_recursive_pre.
    change (BallContents left s ++ (Znth e s [] ++ []) = BallContents left s).
    rewrite Hempty. simpl. apply app_nil_r. }
  assert (HcontentsR : BallContents (right ++ [e]) s = BallContents right s).
  { rewrite ball_contents_app__sort_recursive_pre.
    change (BallContents right s ++ (Znth e s [] ++ []) = BallContents right s).
    rewrite Hempty. simpl. apply app_nil_r. }
  split.
  - unfold BallRegion. split; [exact HndLE|].
    split; [rewrite Zlength_app; change (Zlength left + 1 = mid-lo+2); lia|].
    split; [apply in_or_app; right; simpl; auto|].
    split; [exact Hempty|]. split.
    + intros p Hp Hpe. apply in_app_or in Hp. destruct Hp as [Hp|[Hp|Hp]];
        [|congruence|contradiction].
      destruct (Hfull p (HmemL p Hp) Hpe) as [Hheight Hcolors].
      split; [exact Hheight|].
      apply Forall_forall. intros c Hc.
      apply Forall_forall with (x:=c) in Hcolors; [|exact Hc].
      pose proof (proj1 (Forall_forall _ _) HsideL p Hp) as Hside.
      unfold BallSide in Hside. apply Forall_forall with (x:=c) in Hside; [|exact Hc].
      destruct Hside as [[_ Hside]|[Hbad _]]; lia.
    + intros c Hc. rewrite HcontentsL.
      pose proof (ball_mult_contents_perm__sort_recursive_pre c _ _ s Hperm) as Hmc.
      rewrite Hcontents, ball_mult_app__sort_recursive_pre in Hmc.
      rewrite (Hcount c ltac:(lia)) in Hmc.
      assert (Hzero : BallMultiplicity c (BallContents right s) = 0).
      { apply ball_mult_absent__sort_recursive_pre. apply ball_contents_forall__sort_recursive_pre.
        intros p Hp. pose proof (proj1 (Forall_forall _ _) HsideR p Hp) as Hside.
        unfold BallSide in Hside. apply Forall_forall. intros v Hv.
        apply Forall_forall with (x:=v) in Hside; [|exact Hv].
        destruct Hside as [[Hbad _]|[_ Hgt]]; lia. }
      lia.
  - unfold BallRegion. split; [exact HndRE|].
    split; [rewrite Zlength_app; change (Zlength right + 1 = hi-(mid+1)+2); lia|].
    split; [apply in_or_app; right; simpl; auto|].
    split; [exact Hempty|]. split.
    + intros p Hp Hpe. apply in_app_or in Hp. destruct Hp as [Hp|[Hp|Hp]];
        [|congruence|contradiction].
      destruct (Hfull p (HmemR p Hp) Hpe) as [Hheight Hcolors].
      split; [exact Hheight|].
      apply Forall_forall. intros c Hc.
      apply Forall_forall with (x:=c) in Hcolors; [|exact Hc].
      pose proof (proj1 (Forall_forall _ _) HsideR p Hp) as Hside.
      unfold BallSide in Hside. apply Forall_forall with (x:=c) in Hside; [|exact Hc].
      destruct Hside as [[Hbad _]|[_ Hside]]; lia.
    + intros c Hc. rewrite HcontentsR.
      pose proof (ball_mult_contents_perm__sort_recursive_pre c _ _ s Hperm) as Hmc.
      rewrite Hcontents, ball_mult_app__sort_recursive_pre in Hmc.
      rewrite (Hcount c ltac:(lia)) in Hmc.
      assert (Hzero : BallMultiplicity c (BallContents left s) = 0).
      { apply ball_mult_absent__sort_recursive_pre. apply ball_contents_forall__sort_recursive_pre.
        intros p Hp. pose proof (proj1 (Forall_forall _ _) HsideL p Hp) as Hside.
        unfold BallSide in Hside. apply Forall_forall. intros v Hv.
        apply Forall_forall with (x:=v) in Hside; [|exact Hv].
        destruct Hside as [[_ Hle]|[Hbad _]]; lia. }
      lia.
Qed.
Lemma ball_budget_nonnegative__sort_recursive_pre : forall m lo hi,
  0 <= m -> lo <= hi -> 0 <= BallSortBudget m lo hi.
Proof.
  intros m lo hi Hm Hlo.
  pose proof (Z.log2_up_nonneg (hi-lo+1)). unfold BallSortBudget. nia.
Qed.
Lemma ball_list_bounds__sort_recursive_pre : forall (ps : list Z) lo hi,
  (forall j, 0 <= j < Zlength ps -> lo <= Znth j ps 0 <= hi) ->
  forall p, In p ps -> lo <= p <= hi.
Proof.
  intros ps lo hi Hb p Hp.
  destruct (In_nth ps p 0 Hp) as [j [Hj Heq]].
  specialize (Hb (Z.of_nat j)).
  rewrite Zlength_correct in Hb.
  specialize (Hb ltac:(lia)). unfold Znth in Hb. rewrite Nat2Z.id in Hb.
  rewrite Heq in Hb. exact Hb.
Qed.
Lemma ball_nth_member__sort_recursive_pre : forall (ps : list Z) j,
  0 <= j < Zlength ps -> In (Znth j ps 0) ps.
Proof.
  intros ps j Hj. unfold Znth. apply nth_In. rewrite Zlength_correct in Hj. lia.
Qed.
Lemma ball_split_disjoint__sort_recursive_pre : forall (left right : list Z) (e : Z),
  NoDup (left ++ right ++ [e]) ->
  forall p, In p right -> ~ In p (left ++ [e]).
Proof.
  intros left right e Hnd p Hp Hbad.
  destruct (ball_nodup_app__sort_recursive_pre left (right ++ [e]) Hnd)
    as [HL [HRE Hd]].
  destruct (ball_nodup_app__sort_recursive_pre right [e] HRE)
    as [HR [HE HdRE]].
  apply in_app_or in Hbad. destruct Hbad as [Hbad|Hbad].
  - apply (Hd p Hbad). apply in_or_app. left; exact Hp.
  - exact (HdRE p Hp Hbad).
Qed.
Lemma ball_contents_pointwise__sort_recursive_pre : forall r s t,
  (forall p, In p r -> Znth p t [] = Znth p s []) ->
  BallContents r t = BallContents r s.
Proof.
  intros r s t H. unfold BallContents. f_equal.
  apply map_ext_in. exact H.
Qed.
Lemma ball_region_change_empty__sort_recursive_pre : forall m lo hi r e e1 s t,
  BallRegion m lo hi (r ++ [e]) e s -> ~ In e1 r ->
  Znth e1 t [] = [] ->
  (forall p, In p r -> Znth p t [] = Znth p s []) ->
  BallRegion m lo hi (r ++ [e1]) e1 t.
Proof.
  intros m lo hi r e e1 s t [Hnd [Hlen [He [Hempty [Hfull Hcount]]]]]
    Hnot Hempty1 Hframe.
  destruct (ball_nodup_app__sort_recursive_pre r [e] Hnd)
    as [Hnr [Hne Hd]].
  assert (HeR : ~ In e r).
  { intro Hin. apply (Hd e Hin). simpl; auto. }
  assert (HCs : BallContents (r ++ [e]) s = BallContents r s).
  { rewrite ball_contents_app__sort_recursive_pre.
    change (BallContents r s ++ (Znth e s [] ++ []) = BallContents r s).
    rewrite Hempty. simpl. apply app_nil_r. }
  assert (HCt : BallContents (r ++ [e1]) t = BallContents r s).
  { rewrite ball_contents_app__sort_recursive_pre.
    change (BallContents r t ++ (Znth e1 t [] ++ []) = BallContents r s).
    rewrite Hempty1. simpl. rewrite app_nil_r.
    apply ball_contents_pointwise__sort_recursive_pre; exact Hframe. }
  unfold BallRegion. split.
  - apply ball_nodup_join__sort_recursive_pre; [exact Hnr|constructor; [simpl; tauto|constructor]|].
    intros p Hp [Heq|Hfalse]; [subst p; exact (Hnot Hp)|contradiction].
  - split.
    + rewrite Zlength_app in Hlen |- *. change (Zlength r + 1 = hi-lo+2) in Hlen |- *.
      exact Hlen.
    + split; [apply in_or_app; right; simpl; auto|].
      split; [exact Hempty1|]. split.
      * intros p Hp Hpe. apply in_app_or in Hp. destruct Hp as [Hp|[Hp|Hp]];
          [|congruence|contradiction].
        rewrite Hframe by exact Hp. apply Hfull.
        -- apply in_or_app. left; exact Hp.
        -- intro Heq. subst p. exact (HeR Hp).
      * intros c Hc. rewrite HCt. specialize (Hcount c Hc). rewrite HCs in Hcount. exact Hcount.
Qed.
Lemma ball_region_heights_restrict__sort_recursive_pre : forall m r r1 e h,
  BallRegionHeights m r e h -> (forall p, In p r1 -> In p r) ->
  BallRegionHeights m r1 e h.
Proof. intros m r r1 e h H Hsub p Hp. apply H. apply Hsub. exact Hp. Qed.
Lemma ball_region_heights_change_empty__sort_recursive_pre : forall m r e e1 h h1,
  BallRegionHeights m (r ++ [e]) e h -> ~ In e r ->
  ~ In e1 r -> Znth e1 h1 0 = 0 ->
  (forall p, In p r -> Znth p h1 0 = Znth p h 0) ->
  BallRegionHeights m (r ++ [e1]) e1 h1.
Proof.
  intros m r e e1 h h1 Hr Holdnot Hnot He Hframe p Hp.
  apply in_app_or in Hp. destruct Hp as [Hp|[Hp|Hp]]; [|subst p; left; auto|contradiction].
  right. split; [intro Heq; subst p; contradiction|].
  rewrite Hframe by exact Hp.
  assert (Hpin : In p (r ++ [e])) by (apply in_or_app; left; exact Hp).
  specialize (Hr p Hpin).
  destruct Hr as [[Hpe Hzero]|[Hpe Hm]].
  - subst p. exfalso. exact (Holdnot Hp).
  - exact Hm.
Qed.
Lemma ball_after_left__sort_recursive_pre : forall m lo hi mid region left right e e1 s t h h1,
  lo <= mid < hi ->
  BallBipartition m lo hi mid region left right e s ->
  BallRegion m lo mid (left ++ [e]) e1 t ->
  BallRegionHeights m region e h ->
  BallRegionHeights m (left ++ [e]) e1 h1 ->
  BallFrame (left ++ [e]) s t -> BallFrame (left ++ [e]) h h1 ->
  Zlength s = 52 -> Zlength t = 52 -> Zlength h = 52 -> Zlength h1 = 52 ->
  (forall p, In p region -> 0 <= p < 52) ->
  BallRegionHeights m (right ++ [e1]) e1 h1 /\
  BallRegion m (mid+1) hi (right ++ [e1]) e1 t.
Proof.
  intros m lo hi mid region left right e e1 s t h h1 Hmid Hpart Hleft
    Hheights Hleftheights Hsf Hhf Hs Ht Hh Hh1 Hbounds.
  destruct (ball_bipartition_subregions__sort_recursive_pre _ _ _ _ _ _ _ _ _ Hmid Hpart)
    as [Hleftold Hrightold].
  destruct Hpart as [Hregion [Hperm Hpartrest]].
  destruct Hregion as [Hnd Hregionrest].
  assert (Hndall : NoDup (left ++ right ++ [e])).
  { eapply Permutation_NoDup; [apply Permutation_sym; exact Hperm|exact Hnd]. }
  assert (HmemR : forall p, In p right -> In p region).
  { intros p Hp. eapply Permutation_in; [exact Hperm|].
    apply in_or_app; right. apply in_or_app; left; exact Hp. }
  assert (Hdis : forall p, In p right -> ~ In p (left ++ [e])).
  { apply ball_split_disjoint__sort_recursive_pre; exact Hndall. }
  destruct Hleft as [Hndleft [Hlenleft [He1in [He1empty Hleftrest]]]].
  assert (Heinleft : In e (left ++ [e])) by (apply in_or_app; right; simpl; auto).
  assert (Henotin : ~ In e right) by (intro H; exact (Hdis e H Heinleft)).
  assert (He1notin : ~ In e1 right) by (intro H; exact (Hdis e1 H He1in)).
  assert (HSR : forall p, In p right -> Znth p t [] = Znth p s []).
  { intros p Hp. pose proof (Hbounds p (HmemR p Hp)) as Hb.
    eapply ball_frame_nth__sort_recursive_pre; eauto; lia. }
  assert (HHR : forall p, In p right -> Znth p h1 0 = Znth p h 0).
  { intros p Hp. pose proof (Hbounds p (HmemR p Hp)) as Hb.
    eapply ball_frame_nth__sort_recursive_pre; eauto; lia. }
  split.
  - apply (ball_region_heights_change_empty__sort_recursive_pre m right e e1 h h1).
    + eapply ball_region_heights_restrict__sort_recursive_pre; [exact Hheights|].
      intros p Hp. eapply Permutation_in; [exact Hperm|].
      apply in_or_app; right; exact Hp.
    + exact Henotin.
    + exact He1notin.
    + specialize (Hleftheights e1 He1in).
      destruct Hleftheights as [[_ Hz]|[Hbad _]]; [exact Hz|contradiction].
    + exact HHR.
  - exact (ball_region_change_empty__sort_recursive_pre m (mid+1) hi right e e1 s t
      Hrightold He1notin He1empty HSR).
Qed.
Lemma ball_original_bounds__sort_recursive_pre : forall ps e,
  (forall j, 0 <= j < Zlength ps -> 1 <= Znth j ps 0 <= 51) ->
  1 <= e <= 51 -> forall p, In p (ps ++ [e]) -> 1 <= p <= 51.
Proof.
  intros ps e Hps He p Hp. apply in_app_or in Hp.
  destruct Hp as [Hp|[Hp|Hp]].
  - pose proof (ball_list_bounds__sort_recursive_pre ps 1 51 Hps p Hp). lia.
  - subst p. lia.
  - contradiction.
Qed.
Lemma ball_sort_quot_budget__sort_recursive_pre : forall m lo hi,
  0 <= m -> 1 <= lo < hi -> hi <= 50 ->
  6*m*(hi-lo) + BallSortBudget m lo (Z.quot (lo+hi) 2) +
  BallSortBudget m (Z.quot (lo+hi) 2+1) hi <= BallSortBudget m lo hi.
Proof.
  intros m lo hi Hm Hlo Hhi.
  rewrite Z.quot_div_nonneg by lia.
  apply ball_sort_budget__sort_recursive_pre; assumption.
Qed.
Lemma ball_poles_positive__sort_results ps e w :
  0<=e -> Zlength ps=w ->
  (forall j, 0<=j<w -> 1<=Znth j ps 0<=51) ->
  forall p, In p (ps++[e]) -> 0<=p.
Proof.
  intros He Hlen Hbounds p Hin. apply in_app_or in Hin. destruct Hin as [Hp|Hp].
  - apply In_nth with (d:=0) in Hp. destruct Hp as (i&Hi&Hp).
    specialize (Hbounds (Z.of_nat i)).
    assert (Hib:0<=Z.of_nat i<w) by (rewrite <- Hlen, Zlength_correct; lia).
    specialize (Hbounds Hib). unfold Znth in Hbounds. rewrite Nat2Z.id in Hbounds.
    lia.
  - simpl in Hp. destruct Hp as [<-|[]]; exact He.
Qed.
Lemma ball_solved_empty_in__sort_results m lo hi r e s :
  BallRegionSolved m lo hi r e s -> In e r.
Proof. intros ((_&_&H&_)&_). exact H. Qed.
Lemma ball_frame_cell__sort_results {A} (d:A) r (s t:list A) p :
  BallFrame r s t -> 0 <= p -> ~ In p r -> Znth p t d = Znth p s d.
Proof.
  intros H Hp Hout. specialize (H p Hp Hout).
  apply (f_equal (fun l => Znth 0 l d)) in H.
  rewrite !Znth_sublist in H by lia. exact H.
Qed.
Lemma ball_budget_coeff__sort_results x y :
  1<=x -> 1<=y -> x+y<=50 -> -1<=x-y<=1 ->
  x+y-1+x*Z.log2_up x+y*Z.log2_up y <= (x+y)*Z.log2_up(x+y).
Proof.
  intros Hx Hy Hsum Hbal.
  assert (Hx25:x<=25) by lia.
  assert (Hcases:x=1 \/ x=2 \/ x=3 \/ x=4 \/ x=5 \/ x=6 \/ x=7 \/
      x=8 \/ x=9 \/ x=10 \/ x=11 \/ x=12 \/ x=13 \/ x=14 \/ x=15 \/
      x=16 \/ x=17 \/ x=18 \/ x=19 \/ x=20 \/ x=21 \/ x=22 \/ x=23 \/ x=24 \/ x=25) by lia.
  assert (Hycases:y=x-1 \/ y=x \/ y=x+1) by lia.
  repeat destruct Hcases as [Hcases|Hcases]; subst x;
    destruct Hycases as [Hycases|[Hycases|Hycases]]; subst y;
    vm_compute; congruence.
Qed.
Lemma ball_sort_budget__sort_results m lo hi mid :
  0<=m -> 1<=lo<hi -> hi<=50 -> mid=Z.quot (lo+hi) 2 ->
  6*m*(hi-lo)+BallSortBudget m lo mid+BallSortBudget m (mid+1) hi <=
    BallSortBudget m lo hi.
Proof.
  intros Hm Hlo Hhi Hmid.
  rewrite Zquot_Zdiv_pos in Hmid by lia.
  pose proof (Z.div_mod (lo+hi) 2 ltac:(lia)) as Hdiv.
  pose proof (Z.mod_pos_bound (lo+hi) 2 ltac:(lia)) as Hmod.
  assert (Hrange:1<=mid-lo+1 /\ 1<=hi-mid /\ (mid-lo+1)+(hi-mid)<=50 /\
    -1<=(mid-lo+1)-(hi-mid)<=1) by lia.
  pose proof (ball_budget_coeff__sort_results (mid-lo+1) (hi-mid)
    (proj1 Hrange) (proj1 (proj2 Hrange)) (proj1 (proj2 (proj2 Hrange)))
    (proj2 (proj2 (proj2 Hrange)))) as Hcoef.
  unfold BallSortBudget.
  replace (hi-(mid+1)+1) with (hi-mid) by lia.
  replace (hi-lo+1) with ((mid-lo+1)+(hi-mid)) by lia. nia.
Qed.
Lemma ball_frame_chain__sort_results {A} r a b (s t u v:list A) :
  (forall p, In p a -> In p r) ->
  (forall p, In p b -> In p r) ->
  BallFrame r s t -> BallFrame a t u -> BallFrame b u v -> BallFrame r s v.
Proof.
  intros Ha Hb H1 H2 H3 p Hp Hout.
  rewrite (H3 p Hp), (H2 p Hp), (H1 p Hp); auto.
Qed.
Lemma ball_base_solved__sort_results m c r e s :
  BallRegion m c c r e s -> BallRegionSolved m c c r e s.
Proof.
  intro H. split; [exact H|].
  intros p Hp Hne. exists c. split; [lia|].
  destruct H as (_&_&_&_&H&_). specialize (H p Hp Hne).
  apply Forall_impl with (P:=fun x:Z => c<=x<=c).
  - intros x [Hx Hy]; lia.
  - exact (proj2 H).
Qed.
Lemma ball_empty_run__sort_results n m s : BallRun n m s [] s.
Proof.
  exists [s]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. intros j Hj. change (0<=j<0) in Hj. lia.
Qed.
Lemma ball_run_compose__sort_results n m s t u xs ys :
  BallRun n m s xs t -> BallRun n m t ys u -> BallRun n m s (xs++ys) u.
Proof.
  intros (a&Ha&Hs&Ht&Hstep) (b&Hb&Ht'&Hu&Hstep').
  pose proof (Zlength_nonneg xs) as Hx.
  pose proof (Zlength_nonneg ys) as Hy.
  set (pre := sublist 0 (Zlength xs) a).
  assert (Hp : Zlength pre = Zlength xs).
  { unfold pre. rewrite Zlength_sublist by lia. lia. }
  assert (Hnth : forall i, 0 <= i <= Zlength xs ->
      Znth i (pre++b) [] = Znth i a []).
  { intros i Hi. destruct (Z_lt_dec i (Zlength xs)).
    - rewrite app_Znth1 by lia. unfold pre. rewrite Znth_sublist by lia.
      f_equal; lia.
    - assert (i=Zlength xs) by lia. subst i.
      rewrite app_Znth2 by lia. rewrite Hp, Z.sub_diag. congruence. }
  exists (pre++b). rewrite !Zlength_app. split; [lia|].
  split.
  - rewrite Hnth by lia. exact Hs.
  - split.
    + rewrite app_Znth2 by lia. rewrite Hp.
      replace (Zlength xs + Zlength ys - Zlength xs) with (Zlength ys) by lia.
      exact Hu.
    + intros j Hj. destruct (Z_lt_dec j (Zlength xs)).
      * rewrite app_Znth1 by lia. rewrite !Hnth by lia.
        apply Hstep; lia.
      * rewrite app_Znth2 by lia.
        rewrite (app_Znth2 [] pre b j) by lia.
        rewrite (app_Znth2 [] pre b (j+1)) by lia. rewrite Hp.
        replace (j+1-Zlength xs) with (j-Zlength xs+1) by lia.
        apply Hstep'; lia.
Qed.
Lemma ball_slice_prefix__sort_results {A} (a b:list A) k lo hi :
  0 <= lo <= hi -> hi <= k -> sublist 0 k a = sublist 0 k b ->
  sublist lo hi a = sublist lo hi b.
Proof.
  intros H Hk Heq.
  rewrite <- (Zsublist_Zsublist0 hi k lo a) by lia.
  rewrite Heq. apply Zsublist_Zsublist0; lia.
Qed.
Lemma ball_run_slices__sort_results n m s t u log log' k0 k1 k2 :
  0 <= k0 <= k1 -> k1 <= k2 <= Zlength log' ->
  sublist 0 k1 log' = sublist 0 k1 log ->
  BallRun n m s (sublist k0 k1 log) t ->
  BallRun n m t (sublist k1 k2 log') u ->
  BallRun n m s (sublist k0 k2 log') u.
Proof.
  intros H1 H2 Heq Hr Hr'.
  rewrite (sublist_split k0 k2 k1 log') by lia.
  rewrite (ball_slice_prefix__sort_results log' log k1 k0 k1 H1 ltac:(lia) Heq).
  eapply ball_run_compose__sort_results; eauto.
Qed.
Lemma ball_log_widen__sort_results a b ops :
  (forall p, In p a -> In p b) -> BallLogIn a ops -> BallLogIn b ops.
Proof.
  intros Hin H. unfold BallLogIn in *. apply Forall_forall. intros op Hop.
  rewrite Forall_forall in H. destruct (H op Hop) as (x&y&Heq&Hx&Hy).
  exists x,y. repeat split; auto.
Qed.
Lemma ball_log_slices__sort_results r log log' k0 k1 k2 :
  0 <= k0 <= k1 -> k1 <= k2 <= Zlength log' ->
  sublist 0 k1 log' = sublist 0 k1 log ->
  BallLogIn r (sublist k0 k1 log) -> BallLogIn r (sublist k1 k2 log') ->
  BallLogIn r (sublist k0 k2 log').
Proof.
  intros H1 H2 Heq Hr Hr'.
  rewrite (sublist_split k0 k2 k1 log') by lia.
  rewrite (ball_slice_prefix__sort_results log' log k1 k0 k1 H1 ltac:(lia) Heq).
  apply Forall_app; auto.
Qed.
Lemma ball_region_inclusions__sort_results m lo hi mid r lp rp e s e1 t :
  BallBipartition m lo hi mid r lp rp e s ->
  BallRegionSolved m lo mid (lp++[e]) e1 t ->
  (forall p, In p (lp++[e]) -> In p r) /\
  (forall p, In p (rp++[e1]) -> In p r).
Proof.
  intros (_&Hp&_) (( _&_&He1&_)&_). split.
  - intros p Hin. eapply Permutation_in; [exact Hp|].
    repeat rewrite in_app_iff in *. simpl in *. tauto.
  - intros p Hin. eapply Permutation_in; [exact Hp|].
    repeat rewrite in_app_iff in *. simpl in *.
    destruct Hin as [Hin|[<-|[]]]; tauto.
Qed.
Lemma ball_merge_heights__sort_results m lo hi mid r lp rp e e1 e2 s t h1 h2 :
  (forall p, In p r -> 0<=p) ->
  BallBipartition m lo hi mid r lp rp e s ->
  BallRegionSolved m lo mid (lp++[e]) e1 t ->
  In e2 (rp++[e1]) ->
  BallRegionHeights m (lp++[e]) e1 h1 ->
  BallRegionHeights m (rp++[e1]) e2 h2 ->
  BallFrame (rp++[e1]) h1 h2 -> BallRegionHeights m r e2 h2.
Proof.
  intros Hpos (_&Hp&_) HL He2 H1 H2 HF p Hin.
  destruct (in_dec Z.eq_dec p (rp++[e1])) as [HB|HB]; [apply H2; exact HB|].
  assert (HA:In p (lp++[e])).
  { assert (Hfull:In p (lp++rp++[e])).
    { eapply Permutation_in; [apply Permutation_sym; exact Hp|exact Hin]. }
    repeat rewrite in_app_iff in *. simpl in *. tauto. }
  assert (Hne:p<>e1).
  { intro He; subst. apply HB. apply in_or_app; right; simpl; auto. }
  specialize (H1 p HA). destruct H1 as [(He&_)|(_&Hheight)]; [contradiction|].
  right. split; [intro He; subst; contradiction|].
  rewrite (ball_frame_cell__sort_results 0 (rp++[e1]) h1 h2 p HF (Hpos p Hin) HB).
  exact Hheight.
Qed.
Lemma ball_contents_app__sort_results a b s :
  BallContents (a++b) s = BallContents a s ++ BallContents b s.
Proof. unfold BallContents. rewrite map_app, concat_app. reflexivity. Qed.
Lemma ball_contents_perm__sort_results a b s :
  Permutation a b -> Permutation (BallContents a s) (BallContents b s).
Proof.
  intro H. unfold BallContents. rewrite <- !flat_map_concat_map. apply Permutation_flat_map, H.
Qed.
Lemma ball_mult_app__sort_results c a b :
  BallMultiplicity c (a++b) = BallMultiplicity c a + BallMultiplicity c b.
Proof. unfold BallMultiplicity. rewrite filter_app, Zlength_app. reflexivity. Qed.
Lemma ball_mult_perm__sort_results c a b :
  Permutation a b -> BallMultiplicity c a = BallMultiplicity c b.
Proof.
  intro H. unfold BallMultiplicity. rewrite !Zlength_correct. f_equal.
  apply Permutation_length.
  induction H as [|x a b H IH|x y a|a b d H IH H' IH']; simpl.
  - constructor.
  - destruct (Z.eqb c x); simpl; auto using perm_skip.
  - destruct (Z.eqb c x), (Z.eqb c y); simpl; auto using perm_swap, Permutation_refl.
  - eapply Permutation_trans; eauto.
Qed.
Lemma ball_mult_out__sort_results c lo hi xs :
  Forall (fun x => lo<=x<=hi) xs -> (c<lo \/ hi<c) -> BallMultiplicity c xs=0.
Proof.
  intros H Hout. induction H; simpl; auto.
  unfold BallMultiplicity in *. simpl.
  destruct (Z.eqb c x) eqn:Heq; [apply Z.eqb_eq in Heq; lia|auto].
Qed.
Lemma ball_contents_range__sort_results m lo hi r e s :
  BallRegion m lo hi r e s ->
  Forall (fun c=>lo<=c<=hi) (BallContents r s).
Proof.
  intros (_&_&_&He&Hfull&_). unfold BallContents.
  rewrite Forall_concat. apply Forall_forall. intros xs Hxs.
  apply in_map_iff in Hxs. destruct Hxs as (p&<-&Hp).
  destruct (Z.eq_dec p e); subst; [rewrite He; constructor|].
  exact (proj2 (Hfull p Hp n)).
Qed.
Lemma ball_contents_cells__sort_results r s t :
  (forall p, In p r -> Znth p s [] = Znth p t []) ->
  BallContents r s = BallContents r t.
Proof.
  intro H. unfold BallContents. f_equal. apply map_ext_in. exact H.
Qed.
Lemma ball_merge_solved_regions__sort_results m lo hi mid r lp rp e e1 e2 s t u :
  (forall p, In p r -> 0<=p) ->
  BallBipartition m lo hi mid r lp rp e s ->
  BallRegionSolved m lo mid (lp++[e]) e1 t ->
  BallRegionSolved m (mid+1) hi (rp++[e1]) e2 u ->
  BallFrame (rp++[e1]) t u ->
  BallRegionSolved m lo hi r e2 u.
Proof.
  intros Hpos Hpart HL HR HF.
  pose proof (ball_region_inclusions__sort_results m lo hi mid r lp rp e s e1 t Hpart HL)
    as (Hain&Hbin).
  destruct Hpart as ((Hnd&Hlen&_)&Hperm&_).
  destruct HL as (HL&HmonoL). destruct HR as (HR&HmonoR).
  pose proof HL as HregionL. pose proof HR as HregionR.
  destruct HL as (HndA&HlenA&He1&Hempty1&HfullL&HcountL).
  destruct HR as (HndB&HlenB&He2&Hempty2&HfullR&HcountR).
  pose proof (Zlength_nonneg lp) as Hlpnonneg.
  pose proof (Zlength_nonneg rp) as Hrpnonneg.
  assert (Hmidbounds:lo<=mid+1 /\ mid<=hi).
  { rewrite !Zlength_app, !Zlength_cons, !Zlength_nil in HlenA, HlenB. lia. }
  apply in_split in He1. destruct He1 as (a&b&Heq).
  set (C:=a++b). set (B:=rp++[e1]).
  assert (Hcover: Permutation (C++B) r).
  { eapply Permutation_trans; [|exact Hperm].
    eapply Permutation_trans with (l':=(lp++[e])++rp).
    - rewrite Heq. unfold C, B. repeat rewrite <- app_assoc. simpl.
      apply Permutation_app_head. rewrite app_assoc. apply Permutation_sym. apply Permutation_cons_append.
    - rewrite <- !app_assoc. apply Permutation_app_head.
      apply Permutation_app_comm. }
  assert (HndCB:NoDup (C++B)).
  { eapply Permutation_NoDup; [apply Permutation_sym; exact Hcover|exact Hnd]. }
  assert (HCin:forall p, In p C -> In p (lp++[e])).
  { intros p Hp. rewrite Heq. unfold C in Hp.
    repeat rewrite in_app_iff in *. simpl. tauto. }
  assert (HCout:forall p, In p C -> ~ In p B).
  { intros p Hp Hq. revert p Hp Hq HndCB.
    clearbody C B. clear - C B. induction C as [|x C IH]; simpl; intros p Hp Hq Hnd; [contradiction|].
    inversion Hnd as [|? ? Hnot Htail]; subst.
    destruct Hp as [<-|Hp].
    - apply Hnot, in_or_app; right; exact Hq.
    - eapply IH; eauto. }
  assert (HCe1:forall p, In p C -> p<>e1).
  { intros p Hp He. apply (HCout p Hp). unfold B. apply in_or_app; right.
    simpl. left; symmetry; exact He. }
  assert (Hcell:forall p, In p C -> Znth p u [] = Znth p t []).
  { intros p Hp.
    exact (ball_frame_cell__sort_results [] B t u p HF
      (Hpos p (Hain p (HCin p Hp))) (HCout p Hp)). }
  assert (Hcontent:BallContents C u = BallContents (lp++[e]) t).
  { rewrite (ball_contents_cells__sort_results C u t Hcell).
    rewrite Heq. unfold C, BallContents. rewrite !map_app, !concat_app.
    simpl. rewrite Hempty1. simpl. reflexivity. }
  assert (HrangeL:Forall (fun c=>lo<=c<=mid) (BallContents (lp++[e]) t)).
  { exact (ball_contents_range__sort_results m lo mid (lp++[e]) e1 t HregionL). }
  assert (HrangeR:Forall (fun c=>mid+1<=c<=hi) (BallContents B u)).
  { exact (ball_contents_range__sort_results m (mid+1) hi B e2 u HregionR). }
  assert (Hmembers:forall p, In p r -> In p C \/ In p B).
  { intros p Hp. apply in_app_iff. eapply Permutation_in; [apply Permutation_sym; exact Hcover|exact Hp]. }
  split.
  - split; [exact Hnd|]. split; [exact Hlen|].
    split; [apply Hbin; exact He2|]. split; [exact Hempty2|]. split.
    + intros p Hp Hne. destruct (Hmembers p Hp) as [HC|HB].
      * rewrite Hcell by exact HC. specialize (HfullL p (HCin p HC) (HCe1 p HC)).
        destruct HfullL as (Hlength&Hrange). split; [exact Hlength|].
        apply Forall_forall. intros x Hxin. rewrite Forall_forall in Hrange. specialize (Hrange x Hxin). lia.
      * specialize (HfullR p HB Hne). destruct HfullR as (Hlength&Hrange).
        split; [exact Hlength|]. apply Forall_forall. intros x Hxin. rewrite Forall_forall in Hrange. specialize (Hrange x Hxin). lia.
    + intros c Hc.
      rewrite <- (ball_mult_perm__sort_results c _ _ (ball_contents_perm__sort_results _ _ u Hcover)).
      rewrite ball_contents_app__sort_results, ball_mult_app__sort_results, Hcontent.
      destruct (Z_le_dec c mid).
      * rewrite HcountL by lia. rewrite (ball_mult_out__sort_results c (mid+1) hi _ HrangeR) by lia. lia.
      * rewrite (ball_mult_out__sort_results c lo mid _ HrangeL) by lia.
        rewrite HcountR by lia. lia.
  - intros p Hp Hne. destruct (Hmembers p Hp) as [HC|HB].
    + rewrite Hcell by exact HC.
      destruct (HmonoL p (HCin p HC) (HCe1 p HC)) as (c&Hc&Hcmono).
      exists c; split; auto; lia.
    + destruct (HmonoR p HB Hne) as (c&Hc&Hcmono).
      exists c; split; auto; lia.
Qed.
Lemma zlength_map__solve_setup {A B} (f:A->B) xs :
  Zlength (map f xs) = Zlength xs.
Proof. rewrite !Zlength_correct, length_map. reflexivity. Qed.
Lemma znth_map__solve_setup {A B} (f:A->B) xs i d :
  Znth i (map f xs) (f d) = f (Znth i xs d).
Proof. unfold Znth. apply map_nth. Qed.
Lemma initial_length__solve_setup n m h :
  2 <= n <= 50 -> Zlength h = 52 ->
  Zlength (BallInitialHeights n m h) = 52.
Proof.
  intros Hn Hh. unfold BallInitialHeights.
  rewrite !Zlength_app, zlength_map__solve_setup, Zlength_cons, Zlength_nil.
  rewrite !Zlength_sublist by lia. lia.
Qed.
Lemma initial_nth__solve_setup n m h p :
  2 <= n <= 50 -> Zlength h = 52 -> 0 <= p < 52 ->
  Znth p (BallInitialHeights n m h) 0 =
    if Z_lt_dec p 1 then Znth p h 0 else
    if Z_le_dec p n then m else
    if Z.eq_dec p (n+1) then 0 else Znth p h 0.
Proof.
  intros Hn Hh Hp. unfold BallInitialHeights.
  assert (Ha : Zlength (sublist 0 1 h) = 1) by (rewrite Zlength_sublist; lia).
  assert (Hb : Zlength (map (fun _ : Z => m) (sublist 1 (n+1) h)) = n).
  { rewrite zlength_map__solve_setup, Zlength_sublist; lia. }
  destruct (Z_lt_dec p 1) as [H1|H1].
  - rewrite app_Znth1 by lia. rewrite Znth_sublist by lia. f_equal. lia.
  - rewrite app_Znth2 by lia. rewrite Ha.
    destruct (Z_le_dec p n) as [H2|H2].
    + rewrite app_Znth1 by lia.
      rewrite (Znth_indep _ (p-1) 0 m) by (rewrite Hb; lia).
      change (Znth (p-1) (map (fun _ : Z => m) (sublist 1 (n+1) h)) ((fun _ : Z => m) 0) = m).
      rewrite znth_map__solve_setup. reflexivity.
    + rewrite app_Znth2 by lia. rewrite Hb.
      destruct (Z.eq_dec p (n+1)) as [He|He].
      * subst p. replace (n+1-1-n) with 0 by lia. reflexivity.
      * rewrite app_Znth2 by (rewrite Zlength_cons, Zlength_nil; lia).
        rewrite Zlength_cons, Zlength_nil.
        rewrite Znth_sublist by lia. f_equal. lia.
Qed.
Lemma ball_initial_heights__solve_setup n m h0 hcur :
  2 <= n <= 50 -> Zlength h0 = 52 -> Zlength hcur = 52 ->
  (forall p, 1 <= p < n+1 -> Znth p hcur 0 = m) ->
  (forall p, (0 <= p < 52) /\ (p < 1 \/ n+1 <= p) -> Znth p hcur 0 = Znth p h0 0) ->
  replace_Znth (n+1) 0 hcur = BallInitialHeights n m h0.
Proof.
  intros Hn H0 Hcur Hfull Hkeep.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite Zlength_replace_Znth, initial_length__solve_setup by auto. lia.
  - intros p Hp. rewrite Zlength_replace_Znth in Hp.
    rewrite initial_nth__solve_setup by lia.
    destruct (Z_lt_dec p 1), (Z_le_dec p n), (Z.eq_dec p (n+1)); subst;
      try rewrite Znth_replace_Znth_Same by lia;
      try rewrite Znth_replace_Znth_Diff by lia;
      try apply Hfull; try apply Hkeep; try lia.
Qed.
Lemma ball_global_budget__solve_setup n m :
  2 <= n <= 50 -> 2 <= m <= 400 ->
  BallSortBudget m 1 n <= BallLogCapacity.
Proof.
  intros Hn Hm. unfold BallSortBudget, BallLogCapacity.
  replace (n-1+1) with n by lia.
  assert (Hlog : Z.log2_up n <= 6).
  { change (Z.log2_up n <= Z.log2_up 64). apply Z.log2_up_le_mono. lia. }
  assert (0 <= Z.log2_up n) by apply Z.log2_up_nonneg.
  assert (Hmn : 0 <= m*n <= 20000) by nia.
  assert (Hprod : (m*n)*Z.log2_up n <= 120000) by nia.
  nia.
Qed.
Lemma stack_nth__solve_setup b h p :
  Zlength b = 52 -> Zlength h = 52 -> 0 <= p < 52 ->
  Znth p (BallStacks b h) [] = sublist 0 (Znth p h 0) (Znth p b []).
Proof.
  intros Hb Hh Hp. unfold BallStacks, Znth.
  change (nth (Z.to_nat p)
    (map (fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) (combine b h))
    ((fun bh : list Z * Z => sublist 0 (snd bh) (fst bh)) ([],0)) =
    sublist 0 (nth (Z.to_nat p) h 0) (nth (Z.to_nat p) b [])).
  rewrite map_nth, combine_nth.
  - reflexivity.
  - rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma stack_length__solve_setup b h :
  Zlength b = 52 -> Zlength h = 52 -> Zlength (BallStacks b h) = 52.
Proof.
  intros Hb Hh. unfold BallStacks.
  rewrite zlength_map__solve_setup, Zlength_correct, length_combine.
  rewrite Zlength_correct in Hb, Hh. lia.
Qed.
Lemma initial_state__solve_setup n m b h :
  2 <= n <= 50 -> 2 <= m <= 400 -> Zlength b = 52 -> Zlength h = 52 ->
  (forall p, 0 <= p < 52 -> Zlength (Znth p b []) = 400) ->
  (forall p j, ((1 <= p <= n) /\ 0 <= j) /\ j < m ->
    1 <= Znth j (Znth p b []) 0 <= n) ->
  BallState n m b (BallInitialHeights n m h).
Proof.
  intros Hn Hm Hb Hh Hrows Hcolors.
  assert (Hlen : Zlength (BallInitialHeights n m h) = 52)
    by (apply initial_length__solve_setup; auto).
  split.
  - unfold BallStorage. repeat split; auto.
    apply Forall_forall. intros row Hin.
    apply In_nth with (d:=[]) in Hin. destruct Hin as [i [Hi Heq]].
    subst row. replace i with (Z.to_nat (Z.of_nat i)) by lia. change (Zlength (Znth (Z.of_nat i) b []) = 400).
    apply Hrows. rewrite Zlength_correct in Hb. lia.
  - intros p Hp.
    rewrite stack_nth__solve_setup by lia.
    rewrite initial_nth__solve_setup by lia.
    destruct (Z_lt_dec p 1); try lia.
    destruct (Z_le_dec p n).
    + split; try lia. apply Forall_forall. intros c Hc.
      apply In_nth with (d:=0) in Hc. destruct Hc as [i [Hi Heq]].
      subst c. replace i with (Z.to_nat (Z.of_nat i)) by lia. change (1 <= Znth (Z.of_nat i) (sublist 0 m (Znth p b [])) 0 <= n).
      pose proof (Hrows p ltac:(lia)) as Hrowp.
      pose proof (Zlength_sublist 0 m (Znth p b []) ltac:(lia)) as Hsl.
      rewrite Zlength_correct in Hsl.
      rewrite Znth_sublist by lia. replace (Z.of_nat i+0) with (Z.of_nat i) by lia.
      apply Hcolors. lia.
    + destruct (Z.eq_dec p (n+1)); try lia. split; try lia. constructor.
Qed.
Lemma ps_member__solve_setup ps n p :
  Zlength ps = n ->
  (forall j, 0 <= j < n -> Znth j ps 0 = j+1) ->
  In p ps -> 1 <= p <= n.
Proof.
  intros Hlen Hidx Hin. apply In_nth with (d:=0) in Hin.
  destruct Hin as [i [Hi Heq]].
  assert (Hzi : 0 <= Z.of_nat i < n) by (rewrite Zlength_correct in Hlen; lia).
  specialize (Hidx (Z.of_nat i) Hzi).
  unfold Znth in Hidx. rewrite Nat2Z.id in Hidx. lia.
Qed.
Lemma numbered_nodup__solve_setup ps a :
  (forall j, 0 <= j < Zlength ps -> Znth j ps 0 = j+a) -> NoDup ps.
Proof.
  revert a. induction ps as [|x xs IH]; intros a Hidx; constructor.
  - intro Hin. apply In_nth with (d:=0) in Hin.
    destruct Hin as [i [Hi Heq]].
    pose proof (Hidx 0 ltac:(rewrite Zlength_cons; pose proof (Zlength_nonneg xs); lia)) as Hhead.
    rewrite Znth0_cons in Hhead.
    pose proof (Hidx (Z.of_nat i+1) ltac:(rewrite Zlength_cons, Zlength_correct; lia)) as Htail.
    rewrite Znth_cons in Htail by lia.
    replace (Z.of_nat i+1-1) with (Z.of_nat i) in Htail by lia.
    unfold Znth in Htail. rewrite Nat2Z.id in Htail. lia.
  - apply (IH (a+1)). intros j Hj.
    specialize (Hidx (j+1) ltac:(rewrite Zlength_cons; lia)).
    rewrite Znth_cons in Hidx by lia.
    replace (j+1-1) with j in Hidx by lia. lia.
Qed.
Lemma region_rows__solve_setup ps n (s:list (list Z)) :
  2 <= n <= 50 -> Zlength ps = n -> Zlength s = 52 ->
  (forall j, 0 <= j < n -> Znth j ps 0 = j+1) ->
  map (fun p => Znth p s []) ps = sublist 1 (n+1) s.
Proof.
  intros Hn Hps Hs Hidx. apply (proj2 (list_eq_ext _ _ [])).
  split.
  - rewrite zlength_map__solve_setup, Zlength_sublist by lia. lia.
  - intros j Hj. rewrite zlength_map__solve_setup in Hj.
    rewrite (Znth_indep _ j [] (Znth 0 s [])) by (rewrite zlength_map__solve_setup; lia).
    rewrite (znth_map__solve_setup (fun p => Znth p s []) ps j 0), Hidx by lia.
    rewrite Znth_sublist by lia. reflexivity.
Qed.
Lemma nodup_snoc__solve_setup {A} (xs:list A) x :
  NoDup xs -> ~ In x xs -> NoDup (xs ++ [x]).
Proof.
  intros Hnd. induction Hnd as [|a xs Hnot Hnd IH]; intros Hx; simpl.
  - constructor; [simpl; tauto|constructor].
  - constructor.
    + intro Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      * contradiction.
      * simpl in Hin. destruct Hin as [Heq|[]]. subst a. apply Hx. left. reflexivity.
    + apply IH. intro Hin. apply Hx. right. exact Hin.
Qed.
Lemma ball_initial_region__solve_setup n m b h ps :
  2 <= n <= 50 -> 2 <= m <= 400 ->
  Zlength ps = n -> (forall j, 0 <= j < n -> Znth j ps 0 = j+1) ->
  BallState n m b h ->
  (forall p, 1 <= p <= n -> Znth p h 0 = m) -> Znth (n+1) h 0 = 0 ->
  (forall c, 1 <= c <= n -> BallMultiplicity c (concat (sublist 1 (n+1) (BallStacks b h))) = m) ->
  BallRegion m 1 n (ps ++ [n+1]) (n+1) (BallStacks b h) /\
  BallRegionHeights m (ps ++ [n+1]) (n+1) h.
Proof.
  intros Hn Hm Hps Hidx Hstate Hfull Hempty Hmult.
  destruct Hstate as [[Hb [Hrows Hh]] Hstate].
  assert (Hs : Zlength (BallStacks b h) = 52) by (apply stack_length__solve_setup; auto).
  assert (He : Znth (n+1) (BallStacks b h) [] = []).
  { rewrite stack_nth__solve_setup by lia. rewrite Hempty. reflexivity. }
  assert (Hmember : forall p, In p ps -> 1 <= p <= n).
  { intros. eapply ps_member__solve_setup; eauto. }
  split.
  - unfold BallRegion. refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    + apply nodup_snoc__solve_setup.
      * apply (numbered_nodup__solve_setup ps 1). intros. apply Hidx. lia.
      * intro Hin. specialize (Hmember _ Hin). lia.
    + rewrite Zlength_app_cons. lia.
    + apply in_or_app. right. simpl. auto.
    + exact He.
    + intros p Hin Hne. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
      * pose proof (Hmember p Hin) as Hp.
        split.
        -- rewrite stack_nth__solve_setup, Hfull by lia.
           assert (Hrowp : Zlength (Znth p b []) = 400).
           { apply (proj1 (Forall_forall _ _) Hrows). unfold Znth. apply nth_In.
             rewrite Zlength_correct in Hb. lia. }
           rewrite Zlength_sublist by lia.
           lia.
        -- exact (proj2 (Hstate p ltac:(lia))).
      * simpl in Hin. destruct Hin as [Heq|[]]. lia.
    + intros c Hc. unfold BallContents. rewrite map_app, concat_app. simpl.
      rewrite He. simpl. rewrite app_nil_r.
      rewrite (region_rows__solve_setup ps n (BallStacks b h) Hn Hps Hs Hidx). apply Hmult. auto.
  - unfold BallRegionHeights. intros p Hin.
    apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + pose proof (Hmember p Hin). right. split; [lia|apply Hfull; lia].
    + simpl in Hin. destruct Hin as [Heq|[]]. subst p. left. auto.
Qed.
Lemma ball_Znth_in__solve_result {A : Type} (l : list A) (i : Z) (d : A) :
  0 <= i < Zlength l -> In (Znth i l d) l.
Proof.
  intros Hi. unfold Znth. apply nth_In.
  apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia.
  rewrite Zlength_correct in Hi. lia.
Qed.
Lemma ball_enum__solve_result n ps :
  Zlength ps = n ->
  (forall j, 0 <= j < n -> Znth j ps 0 = j + 1) ->
  forall p, In p (ps ++ [n+1]) <-> 1 <= p <= n+1.
Proof.
  intros Hlen Hen p. pose proof (Zlength_nonneg ps) as Hn.
  rewrite in_app_iff. simpl. split.
  - intros [Hp | [Hp | Hp]]; try contradiction; try lia.
    apply In_nth with (d := 0) in Hp.
    destruct Hp as [j [Hj Heq]].
    specialize (Hen (Z.of_nat j)).
    assert (0 <= Z.of_nat j < n) as Hjz.
    { rewrite Zlength_correct in Hlen. lia. }
    specialize (Hen Hjz). unfold Znth in Hen. rewrite Nat2Z.id in Hen. lia.
  - intros Hp. destruct (Z.eq_dec p (n+1)) as [Heq | Hneq].
    + right. left. lia.
    + left. assert (0 <= p-1 < n) as Hj by lia.
      pose proof (Hen (p-1) Hj) as Heq.
      replace p with (Znth (p-1) ps 0) by lia.
      apply ball_Znth_in__solve_result. lia.
Qed.
Lemma ball_narrow_run__solve_result n m region s ops t :
  (forall p, In p region -> 1 <= p <= n+1) ->
  BallRun 50 m s ops t -> BallLogIn region ops -> BallRun n m s ops t.
Proof.
  intros Hbounds [states [Hlen [Hs [Ht Hsteps]]]] Hlog.
  exists states. split; [exact Hlen|]. split; [exact Hs|]. split; [exact Ht|].
  intros j Hj. specialize (Hsteps j Hj).
  unfold BallLogIn in Hlog. rewrite Forall_forall in Hlog.
  specialize (Hlog _ (ball_Znth_in__solve_result ops j [] Hj)).
  destruct Hlog as [x [y [Hop [Hx Hy]]]].
  destruct Hsteps as [a [b [Hab [Ha [Hb [Hne [Hsrc [Hdst Hmove]]]]]]]].
  rewrite Hop in Hab. inversion Hab; subst a b.
  exists x, y. split; [exact Hop|]. split; [apply Hbounds; exact Hx|].
  split; [apply Hbounds; exact Hy|]. repeat split; assumption.
Qed.
Lemma ball_occurs__solve_result c xs :
  0 < BallMultiplicity c xs -> In c xs.
Proof.
  unfold BallMultiplicity. intros H.
  destruct (filter (Z.eqb c) xs) as [|v vs] eqn:Hfilter.
  - rewrite Zlength_nil in H. lia.
  - assert (In v (filter (Z.eqb c) xs)) as Hv by (rewrite Hfilter; simpl; auto).
    apply filter_In in Hv. destruct Hv as [Hv Heq].
    apply Z.eqb_eq in Heq. subst. exact Hv.
Qed.
Lemma ball_global_result__solve_result n m ps e b h :
  0 < m -> Zlength ps = n ->
  (forall j, 0 <= j < n -> Znth j ps 0 = j+1) ->
  BallStorage b h -> BallRegionHeights m (ps ++ [n+1]) e h ->
  BallRegionSolved m 1 n (ps ++ [n+1]) e (BallStacks b h) ->
  BallState n m b h /\ BallSolved n m (BallStacks b h).
Proof.
  intros Hm Hlen Hen Hstore Hheights [[Hnd [Hrl [He [Hempty [Hfull Hmult]]]]] Hsorted].
  assert (forall p, In p (ps ++ [n+1]) <-> 1 <= p <= n+1) as Hmem.
  { apply ball_enum__solve_result; assumption. }
  split.
  - split; [exact Hstore|]. intros p Hp.
    assert (In p (ps ++ [n+1])) as Hin by (apply Hmem; exact Hp).
    specialize (Hheights p Hin).
    destruct (Z.eq_dec p e) as [Heq | Hneq].
    + subst p. rewrite Hempty. split; [destruct Hheights as [[_ Hh]|[Hbad _]]; [rewrite Hh; lia|contradiction]|constructor].
    + destruct (Hfull p Hin Hneq) as [Hlength Hcolors].
      split; [destruct Hheights as [[Hbad _]|[_ Hh]]; [contradiction|rewrite Hh;lia]|exact Hcolors].
  - split.
    + intros p Hp. assert (In p (ps ++ [n+1])) as Hin by (apply Hmem; exact Hp).
      destruct (Z.eq_dec p e) as [Heq | Hneq].
      * subst. left. exact Hempty.
      * right. destruct (Hsorted p Hin Hneq) as [c [Hc Hmono]].
        exists c. split; [exact Hc|]. split; [exact (proj1 (Hfull p Hin Hneq))|exact Hmono].
    + intros c Hc. specialize (Hmult c Hc).
      assert (In c (BallContents (ps ++ [n+1]) (BallStacks b h))) as Hocc.
      { apply ball_occurs__solve_result. lia. }
      unfold BallContents in Hocc. apply in_concat in Hocc.
      destruct Hocc as [row [Hrow Hinc]]. apply in_map_iff in Hrow.
      destruct Hrow as [p [Hrow Hp]]. subst row.
      assert (p <> e) as Hne.
      { intros Heq. subst p. rewrite Hempty in Hinc. inversion Hinc. }
      destruct (Hsorted p Hp Hne) as [d [Hd Hmono]].
      assert (c = d) as Heq.
      { rewrite Forall_forall in Hmono. apply Hmono. exact Hinc. }
      subst d. exists p. split; [apply Hmem;exact Hp|].
      split; [exact (proj1 (Hfull p Hp Hne))|exact Hmono].
Qed.
Lemma ball_budget__solve_result n m :
  2 <= n <= 50 -> 2 <= m <= 400 -> BallSortBudget m 1 n <= 820000.
Proof.
  intros Hn Hm.
  pose proof (Z.log2_up_le_mono n 50 (proj2 Hn)) as Hlog.
  change (Z.log2_up n <= 6) in Hlog.
  pose proof (Z.log2_up_nonneg n) as Hlog0.
  unfold BallSortBudget. replace (n - 1 + 1) with n by lia.
  assert (0 <= m*n <= 20000) by nia.
  assert (0 <= m*n*Z.log2_up n <= 120000) by nia. nia.
Qed.
