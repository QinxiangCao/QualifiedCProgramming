From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(* Pure layout facts, explicitly retained because a pure split VC has no
   spatial full-array premise from which to recover them. *)
Definition MeowRows (rows : list (list Z)) (count width : Z) : Prop :=
  Zlength rows = count /\
  forall i, 0 <= i < count -> Zlength (Znth i rows []) = width.

(* Independent game semantics. Stack lists are ordered bottom to top; index 0
   of a board is a dummy empty stack. A push tag ignores its third coordinate. *)
Definition MeowPush (pile : list Z) (color : Z) : list Z :=
  if Z.eqb (Zlength pile) 0 then [color]
  else if Z.eqb (Znth (Zlength pile - 1) pile 0) color
       then sublist 0 (Zlength pile - 1) pile else pile ++ [color].

Definition MeowStep (deck : list Z) (n : Z) (op : list Z)
    (pos : Z) (board : list (list Z))
    (pos' : Z) (board' : list (list Z)) : Prop :=
  Zlength op = 3 /\ Zlength board = n + 1 /\
  ((Znth 0 op 0 = 1 /\ 0 <= pos < Zlength deck /\
    1 <= Znth 1 op 0 <= n /\ pos' = pos + 1 /\
    board' = replace_Znth (Znth 1 op 0)
      (MeowPush (Znth (Znth 1 op 0) board []) (Znth pos deck 0)) board) \/
   (Znth 0 op 0 = 2 /\ 1 <= Znth 1 op 0 <= n /\
    1 <= Znth 2 op 0 <= n /\ Znth 1 op 0 <> Znth 2 op 0 /\
    pos' = pos /\
    board' =
      if ((0 <? Zlength (Znth (Znth 1 op 0) board [])) &&
          (0 <? Zlength (Znth (Znth 2 op 0) board [])) &&
          Z.eqb (Znth 0 (Znth (Znth 1 op 0) board []) 0)
                 (Znth 0 (Znth (Znth 2 op 0) board []) 0))%bool
      then replace_Znth (Znth 1 op 0)
        (sublist 1 (Zlength (Znth (Znth 1 op 0) board []))
          (Znth (Znth 1 op 0) board []))
        (replace_Znth (Znth 2 op 0)
          (sublist 1 (Zlength (Znth (Znth 2 op 0) board []))
            (Znth (Znth 2 op 0) board [])) board)
      else board)).

Definition MeowTrace (deck : list Z) (n : Z) (ops : list (list Z))
    (pos : Z) (board : list (list Z)) : Prop :=
  exists (positions : list Z) (boards : list (list (list Z))),
    Zlength positions = Zlength ops + 1 /\
    Zlength boards = Zlength ops + 1 /\
    Znth 0 positions 0 = 0 /\
    Znth 0 boards [] = map (fun _ : Z => []) (Zrange 0 (n + 1)) /\
    Znth (Zlength ops) positions 0 = pos /\
    Znth (Zlength ops) boards [] = board /\
    forall t, 0 <= t < Zlength ops ->
      MeowStep deck n (Znth t ops [])
        (Znth t positions 0) (Znth t boards [])
        (Znth (t + 1) positions 0) (Znth (t + 1) boards []).

Definition MeowSpec (deck : list Z) (n count : Z)
    (log : list (list Z)) : Prop :=
  Zlength deck <= count <= 2 * Zlength deck /\
  count <= Zlength log /\
  MeowTrace deck n (sublist 0 count log) (Zlength deck)
    (map (fun _ : Z => []) (Zrange 0 (n + 1))).

Definition MeowEvenCards (deck : list Z) : Prop :=
  forall color, exists q : Z,
    Zlength (filter (Z.eqb color) deck) = 2 * q.

Definition MeowPre (deck : list Z) (n m k : Z) : Prop :=
  1 <= n <= 300 /\ 1 <= m <= 2000000 /\ 1 <= k <= 2 * n - 1 /\
  Zlength deck = m /\ Forall (fun c => 1 <= c <= k) deck /\
  MeowEvenCards deck.

Definition MeowBoard (table : list (list Z)) (sizes : list Z) (n : Z)
    : list (list Z) :=
  map (fun s => sublist 0 (Znth s sizes 0) (Znth s table []))
    (Zrange 0 (n + 1)).

Definition MeowNextAt (deck : list Z) (start color pos : Z) : Prop :=
  start <= pos <= Zlength deck /\
  (pos = Zlength deck \/ Znth pos deck 0 = color) /\
  forall j, start <= j < pos -> Znth j deck 0 <> color.

Definition MeowNextTable (deck : list Z) (start k : Z) (next : list Z) : Prop :=
  forall color, 1 <= color <= k ->
    MeowNextAt deck start color (Znth color next 0).

(* Every live card has exactly its one recorded location. *)
Definition MeowLocations (n k : Z) (table : list (list Z))
    (sizes locations : list Z) : Prop :=
  Znth 0 sizes 0 = 0 /\
  (forall s, 1 <= s <= n -> 0 <= Znth s sizes 0 <= 3) /\
  (forall s j, 1 <= s <= n -> 0 <= j < Znth s sizes 0 ->
    1 <= Znth j (Znth s table []) 0 <= k /\
    Znth (Znth j (Znth s table []) 0) locations 0 = s) /\
  (forall color, 1 <= color <= k ->
    (Znth color locations 0 = 0 /\
      forall s j, 1 <= s <= n -> 0 <= j < Znth s sizes 0 ->
        Znth j (Znth s table []) 0 <> color) \/
    (exists s j, 1 <= s <= n /\ 0 <= j < Znth s sizes 0 /\
      Znth j (Znth s table []) 0 = color /\
      Znth color locations 0 = s /\
      forall t h, 1 <= t <= n -> 0 <= h < Znth t sizes 0 ->
        Znth h (Znth t table []) 0 = color -> t = s /\ h = j)).

Definition MeowWanted (s spare : Z) (sizes : list Z) : Z :=
  if (negb (Z.eqb s spare) && Z.ltb (Znth s sizes 0) 2)%bool then 1 else 0.

(* Inactive links are deliberately unconstrained. The witness covers every
   member, excludes duplicates, and fixes both links including the endpoints. *)
Definition MeowAvailable (n : Z) (prev next flags : list Z) (head : Z) : Prop :=
  exists chain : list Z,
    NoDup chain /\ Forall (fun s => 1 <= s <= n) chain /\
    head = Znth 0 chain 0 /\
    (forall s, 1 <= s <= n ->
      (Znth s flags 0 = 0 \/ Znth s flags 0 = 1) /\
      (Znth s flags 0 = 1 <-> In s chain)) /\
    forall j, 0 <= j < Zlength chain ->
      Znth (Znth j chain 0) prev 0 =
        (if Z.eqb j 0 then 0 else Znth (j - 1) chain 0) /\
      Znth (Znth j chain 0) next 0 = Znth (j + 1) chain 0.

(* Package geometry and the actual future occurrence deadlines. The three
   alternatives are normal, one triple, or a nonempty reserved stack. *)
Definition MeowPackages (n : Z) (table : list (list Z))
    (sizes : list Z) (spare : Z) (next : list Z) : Prop :=
  (Znth spare sizes 0 = 0 /\
   forall s, 1 <= s <= n -> s <> spare -> Znth s sizes 0 <= 2) \/
  (Znth spare sizes 0 = 0 /\ exists triple,
    1 <= triple <= n /\ triple <> spare /\ Znth triple sizes 0 = 3 /\
    (forall s, 1 <= s <= n -> s <> spare -> s <> triple ->
       1 <= Znth s sizes 0 <= 2) /\
    Znth (Znth 0 (Znth triple table []) 0) next 0 <
      Znth (Znth 1 (Znth triple table []) 0) next 0 /\
    Znth (Znth 0 (Znth triple table []) 0) next 0 <
      Znth (Znth 2 (Znth triple table []) 0) next 0 /\
    (forall s, 1 <= s <= n -> s <> triple -> 1 <= Znth s sizes 0 ->
       Znth (Znth 0 (Znth triple table []) 0) next 0 <
         Znth (Znth 0 (Znth s table []) 0) next 0)) \/
  (1 <= Znth spare sizes 0 <= 2 /\
    (forall s, 1 <= s <= n -> s <> spare -> 1 <= Znth s sizes 0 <= 2) /\
    (forall s, 1 <= s <= n -> s <> spare -> 1 <= Znth s sizes 0 ->
       Znth (Znth 0 (Znth spare table []) 0) next 0 <
         Znth (Znth 0 (Znth s table []) 0) next 0) /\
    (Znth spare sizes 0 = 2 ->
       Znth (Znth 1 (Znth spare table []) 0) next 0 <
         Znth (Znth 0 (Znth spare table []) 0) next 0)).

(* The push helper is also used with a temporarily duplicated bottom color.
   Its interface therefore gives the concrete update, without Locations. *)
Definition MeowPushUpdate (s c : Z) (sizes : list Z)
    (table : list (list Z)) (locations : list Z)
    (sizes' : list Z) (table' : list (list Z)) (locations' : list Z) : Prop :=
  (0 < Znth s sizes 0 /\
   Znth (Znth s sizes 0 - 1) (Znth s table []) 0 = c /\
   sizes' = replace_Znth s (Znth s sizes 0 - 1) sizes /\
   table' = table /\ locations' = replace_Znth c 0 locations) \/
  ((Znth s sizes 0 = 0 \/
     Znth (Znth s sizes 0 - 1) (Znth s table []) 0 <> c) /\
   sizes' = replace_Znth s (Znth s sizes 0 + 1) sizes /\
   table' = replace_Znth s
      (replace_Znth (Znth s sizes 0) c (Znth s table [])) table /\
   locations' = replace_Znth c s locations).

Definition MeowBottomUpdate (s auxiliary c : Z) (sizes : list Z)
    (table : list (list Z)) (locations : list Z)
    (sizes' : list Z) (table' : list (list Z)) (locations' : list Z) : Prop :=
  sizes' = replace_Znth s (Znth s sizes 0 - 1) sizes /\
  locations' = replace_Znth c 0 locations /\
  forall t j, 0 <= t < 301 -> 0 <= j < 3 ->
    Znth j (Znth t table' []) 0 =
      if (Z.eqb t auxiliary && Z.eqb j 0)%bool then c
      else if (Z.eqb t s && Z.ltb j (Znth s sizes 0 - 1))%bool
           then Znth (j + 1) (Znth t table []) 0
           else Znth j (Znth t table []) 0.

From Stdlib Require Import Lia Bool.Bool.
From Stdlib Require Import Lia Bool.Bool Classical_Prop.
From Stdlib Require Import Lia.
Lemma meow_filter_app__final_result : forall c (xs ys : list Z),
  Zlength (filter (Z.eqb c) (xs ++ ys)) =
  Zlength (filter (Z.eqb c) xs) + Zlength (filter (Z.eqb c) ys).
Proof. intros. rewrite filter_app, Zlength_app. reflexivity. Qed.
Lemma meow_filter_cons__final_result : forall c x (xs : list Z),
  Zlength (filter (Z.eqb c) (x :: xs)) =
  (if Z.eqb c x then 1 else 0) + Zlength (filter (Z.eqb c) xs).
Proof.
  intros. simpl filter. destruct (Z.eqb c x); rewrite ?Zlength_cons; lia.
Qed.
Lemma meow_concat_replace_nat__final_result : forall (b : list (list Z)) j row c,
  (j < length b)%nat ->
  Zlength (filter (Z.eqb c) (concat (replace_nth j b row))) =
  Zlength (filter (Z.eqb c) (concat b)) -
    Zlength (filter (Z.eqb c) (nth j b [])) +
    Zlength (filter (Z.eqb c) row).
Proof.
  induction b as [|a b IH]; intros [|j] row c H; simpl in H; try lia;
    simpl replace_nth; simpl concat; simpl nth;
    rewrite !meow_filter_app__final_result; try lia.
  rewrite IH by lia. lia.
Qed.
Lemma meow_concat_replace__final_result : forall b s row c,
  0 <= s < Zlength b ->
  Zlength (filter (Z.eqb c) (concat (replace_Znth s row b))) =
  Zlength (filter (Z.eqb c) (concat b)) -
    Zlength (filter (Z.eqb c) (Znth s b [])) +
    Zlength (filter (Z.eqb c) row).
Proof.
  intros. unfold replace_Znth, Znth.
  apply meow_concat_replace_nat__final_result.
  rewrite Zlength_correct in H. lia.
Qed.
Lemma meow_prefix_snoc__final_result : forall (xs : list Z) p,
  0 <= p < Zlength xs ->
  sublist 0 (p+1) xs = sublist 0 p xs ++ [Znth p xs 0].
Proof.
  intros. rewrite (sublist_split 0 (p+1) p xs) by lia.
  rewrite (sublist_single 0 p xs) by lia. reflexivity.
Qed.
Lemma meow_last_decomposition__final_result : forall (xs : list Z),
  0 < Zlength xs ->
  xs = sublist 0 (Zlength xs-1) xs ++ [Znth (Zlength xs-1) xs 0].
Proof.
  intros xs H. rewrite <- (sublist_self xs (Zlength xs)) at 1 by reflexivity.
  replace (Zlength xs) with ((Zlength xs-1)+1) at 1 by lia.
  apply meow_prefix_snoc__final_result. lia.
Qed.
Lemma meow_tail_decomposition__final_result : forall (xs : list Z),
  0 < Zlength xs ->
  xs = Znth 0 xs 0 :: sublist 1 (Zlength xs) xs.
Proof.
  intros [|a xs] H; [rewrite Zlength_nil in H; lia|].
  rewrite Znth0_cons. unfold sublist.
  rewrite Zlength_correct, Nat2Z.id, firstn_all. reflexivity.
Qed.
Lemma meow_push_count__final_result : forall xs x c,
  exists q : Z,
  Zlength (filter (Z.eqb c) (MeowPush xs x)) =
  Zlength (filter (Z.eqb c) xs) + (if Z.eqb c x then 1 else 0) - 2*q.
Proof.
  intros xs x c. unfold MeowPush.
  destruct (Z.eqb (Zlength xs) 0) eqn:He.
  - apply Z.eqb_eq in He.
    assert (xs = []) by (destruct xs; auto; rewrite Zlength_cons in He;
      pose proof (Zlength_nonneg xs); lia).
    subst xs. exists 0. rewrite meow_filter_cons__final_result.
    rewrite Zlength_nil. lia.
  - apply Z.eqb_neq in He.
    pose proof (Zlength_nonneg xs) as Hlen.
    destruct (Z.eqb (Znth (Zlength xs-1) xs 0) x) eqn:Ht.
    + apply Z.eqb_eq in Ht.
      exists (if Z.eqb c x then 1 else 0).
      pose proof (meow_last_decomposition__final_result xs ltac:(lia)) as Hd.
      assert (Hcount : Zlength (filter (Z.eqb c) xs) =
        Zlength (filter (Z.eqb c) (sublist 0 (Zlength xs-1) xs)) +
        (if Z.eqb c x then 1 else 0)).
      { rewrite Hd at 1. rewrite meow_filter_app__final_result.
        rewrite meow_filter_cons__final_result, Zlength_nil, Ht. lia. }
      lia.
    + exists 0. rewrite meow_filter_app__final_result.
      rewrite meow_filter_cons__final_result, Zlength_nil. lia.
Qed.
Lemma meow_step_count__final_result : forall deck n op pos board pos' board' c,
  MeowStep deck n op pos board pos' board' ->
  exists q : Z,
  Zlength (filter (Z.eqb c) (sublist 0 pos' deck)) -
    Zlength (filter (Z.eqb c) (concat board')) =
  Zlength (filter (Z.eqb c) (sublist 0 pos deck)) -
    Zlength (filter (Z.eqb c) (concat board)) + 2*q.
Proof.
  intros deck n op pos board pos' board' c [Hop [Hb [Hpush|Hbottom]]].
  - destruct Hpush as [Htag [Hp [Hs [Hpos Hboard]]]].
    subst pos' board'.
    rewrite meow_concat_replace__final_result by lia.
    rewrite meow_prefix_snoc__final_result by lia.
    rewrite meow_filter_app__final_result, meow_filter_cons__final_result,
      Zlength_nil.
    destruct (meow_push_count__final_result
      (Znth (Znth 1 op 0) board []) (Znth pos deck 0) c) as [q Hq].
    exists q. lia.
  - destruct Hbottom as [Htag [Hs [Ht [Hneq [Hpos Hboard]]]]].
    subst pos' board'.
    set (s := Znth 1 op 0) in *.
    set (t := Znth 2 op 0) in *.
    set (xs := Znth s board []) in *.
    set (ys := Znth t board []) in *.
    destruct (((0 <? Zlength xs) && (0 <? Zlength ys) &&
      Z.eqb (Znth 0 xs 0) (Znth 0 ys 0))%bool) eqn:Htest.
    + apply andb_true_iff in Htest as [Htest Heq].
      apply andb_true_iff in Htest as [Hx Hy].
      apply Z.ltb_lt in Hx. apply Z.ltb_lt in Hy.
      apply Z.eqb_eq in Heq.
      rewrite meow_concat_replace__final_result by
        (rewrite Zlength_replace_Znth; lia).
      rewrite (Znth_replace_Znth_Diff [] board t s
        (sublist 1 (Zlength ys) ys)) by lia.
      rewrite meow_concat_replace__final_result by lia.
      change (exists q : Z,
        Zlength (filter (Z.eqb c) (sublist 0 pos deck)) -
        (Zlength (filter (Z.eqb c) (concat board)) -
         Zlength (filter (Z.eqb c) ys) +
         Zlength (filter (Z.eqb c) (sublist 1 (Zlength ys) ys)) -
         Zlength (filter (Z.eqb c) xs) +
         Zlength (filter (Z.eqb c) (sublist 1 (Zlength xs) xs))) =
        Zlength (filter (Z.eqb c) (sublist 0 pos deck)) -
          Zlength (filter (Z.eqb c) (concat board)) + 2*q).
      exists (if Z.eqb c (Znth 0 xs 0) then 1 else 0).
      assert (Hcx : Zlength (filter (Z.eqb c) xs) =
        (if Z.eqb c (Znth 0 xs 0) then 1 else 0) +
        Zlength (filter (Z.eqb c) (sublist 1 (Zlength xs) xs))).
      { rewrite (meow_tail_decomposition__final_result xs Hx) at 1.
        apply meow_filter_cons__final_result. }
      assert (Hcy : Zlength (filter (Z.eqb c) ys) =
        (if Z.eqb c (Znth 0 xs 0) then 1 else 0) +
        Zlength (filter (Z.eqb c) (sublist 1 (Zlength ys) ys))).
      { rewrite Heq. rewrite (meow_tail_decomposition__final_result ys Hy) at 1.
        apply meow_filter_cons__final_result. }
      lia.
    + exists 0. lia.
Qed.
Lemma meow_concat_empty_map__final_result : forall (xs : list Z),
  concat (map (fun _ : Z => @nil Z) xs) = [].
Proof. induction xs; simpl; auto. Qed.
Lemma meow_trace_color_parity__final_result : forall deck n ops pos board,
  MeowTrace deck n ops pos board ->
  forall c, exists q : Z,
    Zlength (filter (Z.eqb c) (sublist 0 pos deck)) -
    Zlength (filter (Z.eqb c) (concat board)) = 2*q.
Proof.
  intros deck n ops pos board
    [positions [boards [Hpl [Hbl [Hp0 [Hb0 [Hpe [Hbe Hsteps]]]]]]]] c.
  assert (Hinv : forall t : nat, (t <= length ops)%nat -> exists q : Z,
    Zlength (filter (Z.eqb c) (sublist 0 (Znth (Z.of_nat t) positions 0) deck)) -
    Zlength (filter (Z.eqb c) (concat (Znth (Z.of_nat t) boards []))) = 2*q).
  { induction t as [|t IH]; intro Ht.
    - exists 0.
      change (Zlength (filter (Z.eqb c) (sublist 0 (Znth 0 positions 0) deck)) -
        Zlength (filter (Z.eqb c) (concat (Znth 0 boards []))) = 0).
      rewrite Hp0, Hb0, meow_concat_empty_map__final_result. reflexivity.
    - destruct (IH ltac:(lia)) as [q Hq].
      pose proof (Hsteps (Z.of_nat t) ltac:(rewrite Zlength_correct; lia)) as Hstep.
      destruct (meow_step_count__final_result deck n (Znth (Z.of_nat t) ops [])
        (Znth (Z.of_nat t) positions 0) (Znth (Z.of_nat t) boards [])
        (Znth (Z.of_nat t+1) positions 0) (Znth (Z.of_nat t+1) boards [])
        c Hstep) as [r Hr].
      replace (Z.of_nat (S t)) with (Z.of_nat t+1) by lia.
      exists (q+r). lia. }
  destruct (Hinv (length ops) ltac:(lia)) as [q Hq].
  rewrite <- Zlength_correct, Hpe, Hbe in Hq.
  exists q. exact Hq.
Qed.
Lemma meow_live_unique__final_result : forall n k table sizes locations,
  MeowLocations n k table sizes locations ->
  forall s j t h,
    1 <= s <= n -> 0 <= j < Znth s sizes 0 ->
    1 <= t <= n -> 0 <= h < Znth t sizes 0 ->
    Znth j (Znth s table []) 0 = Znth h (Znth t table []) 0 ->
    s = t /\ j = h.
Proof.
  intros n k table sizes locations [Hz [Hsz [Hlive Hcolor]]]
    s j t h Hs Hj Ht Hh Heq.
  destruct (Hlive s j Hs Hj) as [Hc Hlc].
  destruct (Hcolor (Znth j (Znth s table []) 0) Hc)
    as [[Habs Hnone]|[u [v [Hu [Hv [Hval [Hlu Hone]]]]]]].
  - exfalso. apply (Hnone s j Hs Hj). reflexivity.
  - destruct (Hone s j Hs Hj eq_refl) as [Hs0 Hj0].
    destruct (Hone t h Ht Hh (eq_sym Heq)) as [Ht0 Hh0].
    split; congruence.
Qed.
Lemma meow_prefix_member__final_result : forall (row : list Z) size c,
  0 <= size <= Zlength row ->
  In c (sublist 0 size row) ->
  exists j : Z, 0 <= j < size /\ Znth j row 0 = c.
Proof.
  intros row size c Hsize Hin.
  destruct (In_nth _ _ 0 Hin) as [j [Hj Heq]].
  assert (Hlen : Zlength (sublist 0 size row) = size).
  { apply Zlength_sublist0. lia. }
  assert (Hzj : 0 <= Z.of_nat j < size).
  { rewrite Zlength_correct in Hlen. lia. }
  exists (Z.of_nat j). split; [exact Hzj|].
  rewrite <- (Znth_sublist0 0 (Z.of_nat j) size row Hzj).
  unfold Znth. rewrite Nat2Z.id. exact Heq.
Qed.
Lemma meow_concat_index_nodup__final_result : forall (indices : list Z)
    (row : Z -> list Z),
  NoDup indices ->
  (forall s, In s indices -> NoDup (row s)) ->
  (forall s t, In s indices -> In t indices -> s <> t ->
     forall c, In c (row s) -> ~ In c (row t)) ->
  NoDup (concat (map row indices)).
Proof.
  induction indices as [|s indices IH]; intros row Hnd Hrows Hcross;
    simpl; [constructor|].
  inversion Hnd as [|s0 indices0 Hnot Htail]; subst.
  apply NoDup_app.
  - apply Hrows. left. reflexivity.
  - apply IH; [exact Htail| |].
    + intros t Ht. apply Hrows. right. exact Ht.
    + intros t u Ht Hu Hneq c Hc.
      apply (Hcross t u); try (right; assumption); assumption.
  - intros c Hc Hin.
    apply in_concat in Hin as [pile [Hp Hcp]].
    apply in_map_iff in Hp as [t [Heq Ht]]. subst pile.
    eapply (Hcross s t); [left; reflexivity|right; exact Ht| |exact Hc|exact Hcp].
    intro Heq. subst t. contradiction.
Qed.
Lemma meow_board_nodup__final_result : forall n k table sizes locations,
  1 <= n <= 300 -> MeowRows table 301 3 ->
  Zlength sizes = 301 -> MeowLocations n k table sizes locations ->
  NoDup (concat (MeowBoard table sizes n)).
Proof.
  intros n k table sizes locations Hn [Htab Hwidth] Hsizes Hloc.
  pose proof Hloc as [Hz [Hsz Hrest]].
  unfold MeowBoard. apply meow_concat_index_nodup__final_result.
  - apply NoDup_Zrange.
  - intros s Hs. apply <- In_Zrange in Hs.
    destruct (Z.eq_dec s 0) as [->|Hs0].
    + rewrite Hz. change (NoDup (@nil Z)). constructor.
    + assert (Hsr : 1 <= s <= n) by lia.
      specialize (Hsz s Hsr).
      pose proof (Hwidth s ltac:(lia)) as Hw.
      apply (proj2 (NoDup_nth _ 0)). intros i j Hi Hj Heq.
      assert (Hlen : Zlength (sublist 0 (Znth s sizes 0) (Znth s table [])) =
        Znth s sizes 0) by (apply Zlength_sublist0; lia).
      assert (HiZ : 0 <= Z.of_nat i < Znth s sizes 0) by
        (rewrite Zlength_correct in Hlen; lia).
      assert (HjZ : 0 <= Z.of_nat j < Znth s sizes 0) by
        (rewrite Zlength_correct in Hlen; lia).
      assert (HeqZ : Znth (Z.of_nat i) (Znth s table []) 0 =
        Znth (Z.of_nat j) (Znth s table []) 0).
      { rewrite <- (Znth_sublist0 0 (Z.of_nat i) (Znth s sizes 0)
          (Znth s table []) HiZ).
        rewrite <- (Znth_sublist0 0 (Z.of_nat j) (Znth s sizes 0)
          (Znth s table []) HjZ).
        unfold Znth. rewrite !Nat2Z.id. exact Heq. }
      destruct (meow_live_unique__final_result n k table sizes locations Hloc
        s (Z.of_nat i) s (Z.of_nat j) Hsr HiZ Hsr HjZ HeqZ) as [_ Hij].
      lia.
  - intros s t Hs Ht Hneq c Hc Hct.
    apply <- In_Zrange in Hs. apply <- In_Zrange in Ht.
    destruct (Z.eq_dec s 0) as [->|Hs0].
    { rewrite Hz in Hc. change (In c []) in Hc. contradiction. }
    destruct (Z.eq_dec t 0) as [->|Ht0].
    { rewrite Hz in Hct. change (In c []) in Hct. contradiction. }
    assert (Hsr : 1 <= s <= n) by lia.
    assert (Htr : 1 <= t <= n) by lia.
    destruct (meow_prefix_member__final_result (Znth s table [])
      (Znth s sizes 0) c ltac:(pose proof (Hsz s Hsr);
        pose proof (Hwidth s ltac:(lia)); lia) Hc) as [j [Hj Hcj]].
    destruct (meow_prefix_member__final_result (Znth t table [])
      (Znth t sizes 0) c ltac:(pose proof (Hsz t Htr);
        pose proof (Hwidth t ltac:(lia)); lia) Hct) as [h [Hh Hch]].
    destruct (meow_live_unique__final_result n k table sizes locations Hloc
      s j t h Hsr Hj Htr Hh ltac:(congruence)) as [Hst _].
    contradiction.
Qed.
Lemma meow_filter_absent__final_result : forall c xs,
  ~ In c xs -> filter (Z.eqb c) xs = [].
Proof.
  intros c xs. induction xs as [|x xs IH]; intro Hnot; simpl; auto.
  destruct (Z.eqb c x) eqn:Heq.
  - apply Z.eqb_eq in Heq. exfalso. apply Hnot. left. congruence.
  - apply IH. intro Hin. apply Hnot. right. exact Hin.
Qed.
Lemma meow_nodup_even_empty__final_result : forall xs,
  NoDup xs ->
  (forall c, exists q : Z, Zlength (filter (Z.eqb c) xs) = 2*q) -> xs = [].
Proof.
  intros [|x xs] Hnd Heven; auto.
  inversion Hnd as [|a l Hnot Htail]; subst.
  destruct (Heven x) as [q Hq].
  rewrite meow_filter_cons__final_result, Z.eqb_refl,
    (meow_filter_absent__final_result x xs Hnot), Zlength_nil in Hq.
  lia.
Qed.
Lemma meow_empty_concat_rows__final_result : forall (indices : list Z)
  (row : Z -> list Z),
  concat (map row indices) = [] ->
  map row indices = map (fun _ : Z => []) indices.
Proof.
  induction indices as [|s indices IH]; intros row Hempty; simpl in *; auto.
  apply app_eq_nil in Hempty as [Hrow Htail].
  rewrite Hrow, (IH row Htail). reflexivity.
Qed.
Lemma meow_unique_even_board_empty__final_result : forall n k table sizes locations,
  1 <= n <= 300 -> MeowRows table 301 3 ->
  Zlength sizes = 301 -> MeowLocations n k table sizes locations ->
  (forall c, exists q : Z,
    Zlength (filter (Z.eqb c) (concat (MeowBoard table sizes n))) = 2*q) ->
  MeowBoard table sizes n = map (fun _ : Z => []) (Zrange 0 (n+1)).
Proof.
  intros n k table sizes locations Hn Hrows Hsizes Hloc Heven.
  pose proof (meow_board_nodup__final_result n k table sizes locations
    Hn Hrows Hsizes Hloc) as Hnd.
  pose proof (meow_nodup_even_empty__final_result _ Hnd Heven) as Hempty.
  unfold MeowBoard in *. apply meow_empty_concat_rows__final_result.
  exact Hempty.
Qed.
Lemma meow_final_spec__final_result : forall deck n k table sizes locations count log,
  1 <= n <= 300 -> MeowRows table 301 3 -> Zlength sizes = 301 ->
  MeowLocations n k table sizes locations -> MeowEvenCards deck ->
  Zlength deck <= count <= 2*Zlength deck -> count <= Zlength log ->
  MeowTrace deck n (sublist 0 count log) (Zlength deck) (MeowBoard table sizes n) ->
  MeowSpec deck n count log.
Proof.
  intros deck n k table sizes locations count log Hn Hrows Hsizes Hloc
    Heven Hcount Hcapacity Htrace.
  assert (Hboard : MeowBoard table sizes n =
    map (fun _ : Z => []) (Zrange 0 (n+1))).
  { apply (meow_unique_even_board_empty__final_result n k table sizes locations
      Hn Hrows Hsizes Hloc). intros c.
    destruct (meow_trace_color_parity__final_result deck n (sublist 0 count log)
      (Zlength deck) (MeowBoard table sizes n) Htrace c) as [q Hq].
    unfold MeowEvenCards in Heven. destruct (Heven c) as [r Hr].
    rewrite (sublist_self deck (Zlength deck) eq_refl) in Hq.
    exists (r-q). lia. }
  unfold MeowSpec. split; [exact Hcount|]. split; [exact Hcapacity|].
  rewrite <- Hboard. exact Htrace.
Qed.
Lemma meow_in_index__event_search {A : Type} (d : A) (x : A) l :
  In x l -> exists j, 0 <= j < Zlength l /\ Znth j l d = x.
Proof.
  intros H. apply In_nth with (d := d) in H as [j [Hj Heq]].
  exists (Z.of_nat j). rewrite Zlength_correct. split; [lia|].
  unfold Znth. now rewrite Nat2Z.id.
Qed.
Lemma meow_count_app__event_search c a b :
  Zlength (filter (Z.eqb c) (a ++ b)) =
  Zlength (filter (Z.eqb c) a) + Zlength (filter (Z.eqb c) b).
Proof. rewrite filter_app, Zlength_app. reflexivity. Qed.
Lemma meow_count_single__event_search c a :
  Zlength (filter (Z.eqb c) [a]) = if Z.eqb c a then 1 else 0.
Proof. simpl. destruct (Z.eqb c a); reflexivity. Qed.
Lemma meow_concat_empty_rows__event_search (xs : list Z) :
  concat (map (fun _ : Z => (@nil Z)) xs) = (@nil Z).
Proof. induction xs; simpl; auto. Qed.
Lemma meow_count_replace__event_search c board s row :
  0 <= s < Zlength board ->
  Zlength (filter (Z.eqb c) (concat (replace_Znth s row board))) =
  Zlength (filter (Z.eqb c) (concat board)) -
  Zlength (filter (Z.eqb c) (Znth s board [])) +
  Zlength (filter (Z.eqb c) row).
Proof.
  revert s. induction board as [|a rest IH]; intros s Hs.
  - rewrite Zlength_nil in Hs. lia.
  - rewrite Zlength_cons in Hs. destruct (Z.eq_dec s 0) as [->|Hne].
    + change (Zlength (filter (Z.eqb c) (row ++ concat rest)) =
        Zlength (filter (Z.eqb c) (a ++ concat rest)) -
        Zlength (filter (Z.eqb c) a) + Zlength (filter (Z.eqb c) row)).
      rewrite !meow_count_app__event_search. lia.
    + rewrite replace_Znth_cons by lia. rewrite Znth_cons by lia.
      simpl concat. rewrite !meow_count_app__event_search.
      rewrite IH by lia. lia.
Qed.
Lemma meow_range_length__event_search lo hi : lo <= hi ->
  Zlength (Zrange lo hi) = hi-lo.
Proof.
  intros H. unfold Zrange.
  assert (Haux : forall count start, Zlength (Zrange_aux start count) = Z.of_nat count).
  { induction count; intros; simpl; [reflexivity|].
    rewrite Zlength_cons, IHcount. lia. }
  rewrite Haux, Z2Nat.id by lia. reflexivity.
Qed.
Lemma meow_flat_nodup__event_search (xs : list Z) (f : Z -> list Z) :
  NoDup xs ->
  (forall s, In s xs -> NoDup (f s)) ->
  (forall s t c, In s xs -> In t xs -> s <> t ->
    In c (f s) -> ~ In c (f t)) ->
  NoDup (concat (map f xs)).
Proof.
  intros Hnd. induction Hnd as [|a xs Hnot Hnd IH]; intros Hrows Hcross.
  - constructor.
  - simpl. apply NoDup_app.
    + apply Hrows. now left.
    + apply IH.
      * intros s Hs. apply Hrows. now right.
      * intros s t c Hs Ht Hst Hc. eapply Hcross; eauto; now right.
    + intros c Hc Hin. apply in_concat in Hin as [row [Hrow Hcr]].
      apply in_map_iff in Hrow as [t [<- Ht]].
      eapply (Hcross a t c); eauto; [now left|now right|].
      intros ->. contradiction.
Qed.
Lemma meow_live_unique__event_search n k tb sz lc s j t h :
  MeowLocations n k tb sz lc ->
  1 <= s <= n -> 0 <= j < Znth s sz 0 ->
  1 <= t <= n -> 0 <= h < Znth t sz 0 ->
  Znth j (Znth s tb []) 0 = Znth h (Znth t tb []) 0 -> s=t /\ j=h.
Proof.
  intros [_ [_ [Hcolor Hloc]]] Hs Hj Ht Hh Heq.
  destruct (Hcolor s j Hs Hj) as [Hc Hcs].
  destruct (Hloc _ Hc) as [[Hz Habs]|[r [u [Hr [Hu [Hru [Hlr Hone]]]]]]].
  - rewrite Hz in Hcs. lia.
  - destruct (Hone s j Hs Hj eq_refl) as [Hsr Hju].
    destruct (Hone t h Ht Hh (eq_sym Heq)) as [Htr Hhu]. split; congruence.
Qed.
Lemma meow_row_member__event_search row len c :
  0 <= len <= Zlength row -> In c (sublist 0 len row) ->
  exists j, 0 <= j < len /\ Znth j row 0 = c.
Proof.
  intros Hl Hin. destruct (meow_in_index__event_search 0 c _ Hin) as [j [Hj Heq]].
  rewrite Zlength_sublist0 in Hj by lia.
  rewrite Znth_sublist0 in Heq by lia. exists j. auto.
Qed.
Lemma meow_live_nodup__event_search n k tb sz lc :
  1 <= n <= 300 -> MeowRows tb 301 3 -> MeowLocations n k tb sz lc ->
  NoDup (concat (map (fun s => sublist 0 (Znth s sz 0) (Znth s tb []))
    (Zrange 1 (n+1)))).
Proof.
  intros Hn [Htb Hrows] Hloc.
  pose proof Hloc as [_ [Hsize [Hcolor Hlocations]]].
  apply meow_flat_nodup__event_search.
  - apply NoDup_Zrange.
  - intros s Hs. apply <- In_Zrange in Hs.
    pose proof (Hsize s ltac:(lia)) as Hsz.
    pose proof (Hrows s ltac:(lia)) as Hlen.
    apply (proj2 (NoDup_nth _ 0)). intros j h Hj Hh Heq.
    assert (Hjz : 0 <= Z.of_nat j < Znth s sz 0).
    { rewrite <- (Zlength_sublist0 (Znth s sz 0) (Znth s tb [])) by lia.
      rewrite Zlength_correct. lia. }
    assert (Hhz : 0 <= Z.of_nat h < Znth s sz 0).
    { rewrite <- (Zlength_sublist0 (Znth s sz 0) (Znth s tb [])) by lia.
      rewrite Zlength_correct. lia. }
    assert (Heqz : Znth (Z.of_nat j) (sublist 0 (Znth s sz 0) (Znth s tb [])) 0 =
      Znth (Z.of_nat h) (sublist 0 (Znth s sz 0) (Znth s tb [])) 0).
    { unfold Znth. rewrite !Nat2Z.id. exact Heq. }
    rewrite !Znth_sublist0 in Heqz by lia.
    pose proof (meow_live_unique__event_search n k tb sz lc s (Z.of_nat j)
      s (Z.of_nat h) Hloc ltac:(lia) Hjz ltac:(lia) Hhz Heqz). lia.
  - intros s t c Hs Ht Hst Hcs Hct.
    apply <- In_Zrange in Hs. apply <- In_Zrange in Ht.
    pose proof (Hsize s ltac:(lia)) as Hsz.
    pose proof (Hsize t ltac:(lia)) as Htz.
    pose proof (Hrows s ltac:(lia)) as Hsl.
    pose proof (Hrows t ltac:(lia)) as Htl.
    destruct (meow_row_member__event_search (Znth s tb []) (Znth s sz 0) c ltac:(lia) Hcs) as [j [Hj Heqj]].
    destruct (meow_row_member__event_search (Znth t tb []) (Znth t sz 0) c ltac:(lia) Hct) as [h [Hh Heqh]].
    pose proof (meow_live_unique__event_search n k tb sz lc s j t h Hloc
      ltac:(lia) Hj ltac:(lia) Hh ltac:(congruence)). tauto.
Qed.
Lemma meow_live_fresh_bound__event_search n k tb sz lc fresh :
  1 <= n <= 300 -> 1 <= fresh <= k -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> Znth fresh lc 0 = 0 ->
  Zlength (concat (map (fun s => sublist 0 (Znth s sz 0) (Znth s tb []))
    (Zrange 1 (n+1)))) <= k-1.
Proof.
  intros Hn Hfresh Hrows Hloc Hz.
  set (live := concat (map (fun s => sublist 0 (Znth s sz 0) (Znth s tb []))
    (Zrange 1 (n+1)))).
  assert (Hlive : forall c, In c live -> 1 <= c <= k /\ Znth c lc 0 <> 0).
  { intros c Hin. unfold live in Hin.
    apply in_concat in Hin as [row [Hin Hc]].
    apply in_map_iff in Hin as [s [<- Hs]]. apply <- In_Zrange in Hs.
    destruct Hrows as [Ht Hr]. destruct Hloc as [_ [Hsize [Hcolor Hlocation]]].
    pose proof (Hsize s ltac:(lia)) as Hsz.
    pose proof (Hr s ltac:(lia)) as Hlen.
    destruct (meow_row_member__event_search (Znth s tb []) (Znth s sz 0) c ltac:(lia) Hc) as [j [Hj Heq]].
    specialize (Hcolor s j ltac:(lia) Hj). rewrite Heq in Hcolor. split; [tauto|lia]. }
  assert (Hnd : NoDup (fresh::live)).
  { constructor.
    - intros Hin. destruct (Hlive fresh Hin). contradiction.
    - unfold live. eapply meow_live_nodup__event_search; eauto. }
  assert (Hincl : incl (fresh::live) (Zrange 1 (k+1))).
  { intros c [->|Hin]; apply In_Zrange; [lia|]. destruct (Hlive c Hin). lia. }
  pose proof (@NoDup_incl_length Z (fresh::live) (Zrange 1 (k+1)) Hnd Hincl) as Hlength.
  assert (Hrange : Zlength (Zrange 1 (k+1)) = k) by
    (rewrite meow_range_length__event_search by lia; lia).
  rewrite Zlength_correct in Hrange. simpl in Hlength.
  rewrite Zlength_correct. lia.
Qed.
Lemma meow_flat_uniform_lower__event_search (xs : list Z) (f : Z -> list Z) b :
  (forall s, In s xs -> b <= Zlength (f s)) ->
  b*Zlength xs <= Zlength (concat (map f xs)).
Proof.
  induction xs as [|s xs IH]; intros H.
  - simpl. rewrite !Zlength_nil. lia.
  - simpl concat. rewrite Zlength_app, Zlength_cons.
    pose proof (H s (or_introl eq_refl)).
    pose proof (IH ltac:(intros t Ht; apply H; now right)). nia.
Qed.
Lemma meow_flat_uniform_extra__event_search (xs : list Z) (f : Z -> list Z) b t :
  (forall s, In s xs -> b <= Zlength (f s)) ->
  In t xs -> b+1 <= Zlength (f t) ->
  b*Zlength xs+1 <= Zlength (concat (map f xs)).
Proof.
  induction xs as [|s xs IH]; intros H Ht Hextra; [contradiction|].
  simpl concat. rewrite Zlength_app, Zlength_cons.
  destruct Ht as [->|Ht].
  - pose proof (meow_flat_uniform_lower__event_search xs f b
      ltac:(intros q Hq; apply H; now right)). nia.
  - pose proof (H s (or_introl eq_refl)).
    pose proof (IH ltac:(intros q Hq; apply H; now right) Ht Hextra). nia.
Qed.
Lemma meow_flat_except_lower__event_search (xs : list Z) (f : Z -> list Z) spare :
  NoDup xs -> In spare xs ->
  (forall s, In s xs -> s <> spare -> 2 <= Zlength (f s)) ->
  2*(Zlength xs-1)+Zlength (f spare) <= Zlength (concat (map f xs)).
Proof.
  intros Hnd. induction Hnd as [|s xs Hnot Hnd IH]; intros Hin Hrow; [contradiction|].
  simpl concat. rewrite Zlength_app, Zlength_cons.
  destruct Hin as [->|Hin].
  - pose proof (meow_flat_uniform_lower__event_search xs f 2
      ltac:(intros t Ht; apply Hrow; [now right|intro Heq; subst; contradiction])). lia.
  - destruct (Z.eq_dec s spare) as [->|Hne]; [contradiction|].
    pose proof (Hrow s (or_introl eq_refl) Hne).
    pose proof (IH Hin ltac:(intros t Ht Hne'; apply Hrow; [now right|exact Hne'])). lia.
Qed.
Lemma meow_flat_except_extra__event_search (xs : list Z) (f : Z -> list Z) spare t :
  NoDup xs -> In spare xs -> In t xs -> t <> spare ->
  (forall s, In s xs -> s <> spare -> 2 <= Zlength (f s)) ->
  3 <= Zlength (f t) ->
  2*Zlength xs-1 <= Zlength (concat (map f xs)).
Proof.
  intros Hnd Hsp Ht Hts Hrow Hextra.
  apply in_split in Hsp as [before [after Heq]]. subst xs.
  pose proof (NoDup_remove_2 before after spare Hnd) as Hnot.
  assert (Ht' : In t (before++after)).
  { apply in_app_iff in Ht as [Ht|[Heq|Ht]]; [apply in_or_app; now left|congruence|].
    apply in_or_app. now right. }
  assert (Hrow' : forall s, In s (before++after) -> 2 <= Zlength (f s)).
  { intros s Hs. apply Hrow.
    - apply in_app_iff in Hs as [Hs|Hs]; apply in_or_app; [now left|right; now right].
    - intros ->. contradiction. }
  pose proof (meow_flat_uniform_extra__event_search (before++after) f 2 t Hrow' Ht' Hextra).
  rewrite map_app, concat_app in *. simpl concat in *.
  rewrite !Zlength_app, !Zlength_cons in *.
  pose proof (Zlength_nonneg (f spare)). lia.
Qed.
Lemma meow_zero_available__event_search pv nx av :
  MeowAvailable 300 pv nx av 0 -> forall s, 1 <= s <= 300 -> Znth s av 0 = 0.
Proof.
  intros [chain [Hnd [Hrange [Hhead [Hflags Hlinks]]]]] s Hs.
  assert (Hnil : chain = []).
  { destruct chain as [|a chain]; [reflexivity|]. rewrite Znth0_cons in Hhead.
    inversion Hrange. lia. }
  subst chain. destruct (Hflags s Hs) as [[Hz|Ho] Hiff]; [exact Hz|].
  exfalso. apply Hiff in Ho. contradiction.
Qed.
Lemma meow_full_fresh_normal__event_search n k tb sz lc spare next pv nx av fresh :
  1 <= n <= 300 -> k <= 2*n-1 -> 1 <= spare <= n -> 1 <= fresh <= k ->
  MeowRows tb 301 3 -> MeowLocations n k tb sz lc -> Znth fresh lc 0 = 0 ->
  MeowPackages n tb sz spare next -> MeowAvailable 300 pv nx av 0 ->
  (forall s, 1 <= s <= n -> Znth s av 0 = MeowWanted s spare sz) ->
  Znth spare sz 0 = 0 /\ forall s, 1 <= s <= n -> s <> spare -> Znth s sz 0 = 2.
Proof.
  intros Hn Hk Hsp Hfresh Hrows Hloc Habs Hpack Hav Hwanted.
  pose proof Hrows as [Htb Hrow].
  pose proof Hloc as [_ [Hsize [Hcolor Hlocation]]].
  assert (Hfull : forall s, 1 <= s <= n -> s <> spare -> 2 <= Znth s sz 0).
  { intros s Hs Hne. pose proof (meow_zero_available__event_search pv nx av Hav s ltac:(lia)) as Hz.
    rewrite Hwanted in Hz by exact Hs. unfold MeowWanted in Hz.
    assert (Hneqb : Z.eqb s spare = false) by (apply Z.eqb_neq; exact Hne).
    rewrite Hneqb in Hz.
    simpl in Hz. destruct (Z.ltb (Znth s sz 0) 2) eqn:Ht; [discriminate|].
    apply Z.ltb_ge in Ht. exact Ht. }
  set (xs := Zrange 1 (n+1)).
  set (f := fun s => sublist 0 (Znth s sz 0) (Znth s tb [])).
  assert (Hflen : forall s, In s xs -> Zlength (f s) = Znth s sz 0).
  { intros s Hs. unfold xs in Hs. apply <- In_Zrange in Hs.
    pose proof (Hsize s ltac:(lia)) as Hsz. pose proof (Hrow s ltac:(lia)) as Hr.
    unfold f. rewrite Zlength_sublist0 by lia. reflexivity. }
  assert (Hxlen : Zlength xs = n) by
    (unfold xs; rewrite meow_range_length__event_search by lia; lia).
  assert (Hxnd : NoDup xs) by (unfold xs; apply NoDup_Zrange).
  assert (Hspx : In spare xs) by (unfold xs; apply In_Zrange; lia).
  assert (Hflo : forall s, In s xs -> s <> spare -> 2 <= Zlength (f s)).
  { intros s Hs Hne. rewrite Hflen by exact Hs. apply Hfull; [|exact Hne].
    unfold xs in Hs. apply <- In_Zrange in Hs. lia. }
  pose proof (meow_live_fresh_bound__event_search n k tb sz lc fresh Hn Hfresh Hrows Hloc Habs) as Hbound.
  change (Zlength (concat (map f xs)) <= k-1) in Hbound.
  destruct Hpack as [[Hz Hnormal]|[[Hz [triple [Htr [Hts [Hthree Hrest]]]]]|[Hnonempty Hrest]]].
  - split; [exact Hz|]. intros s Hs Hne. pose proof (Hnormal s Hs Hne).
    pose proof (Hfull s Hs Hne). lia.
  - assert (Htx : In triple xs) by (unfold xs; apply In_Zrange; lia).
    pose proof (meow_flat_except_extra__event_search xs f spare triple Hxnd Hspx Htx
      Hts Hflo ltac:(rewrite Hflen by exact Htx; lia)). lia.
  - pose proof (meow_flat_except_lower__event_search xs f spare Hxnd Hspx Hflo).
    rewrite Hflen in H by exact Hspx. lia.
Qed.
Lemma meow_count_prefix_step__event_search c l p :
  0 <= p < Zlength l ->
  Zlength (filter (Z.eqb c) (sublist 0 (p+1) l)) =
  Zlength (filter (Z.eqb c) (sublist 0 p l)) +
    (if Z.eqb c (Znth p l 0) then 1 else 0).
Proof.
  intros Hp. rewrite (sublist_split 0 (p+1) p l) by lia.
  rewrite (sublist_single 0 p l) by lia.
  rewrite meow_count_app__event_search, meow_count_single__event_search.
  reflexivity.
Qed.
Lemma meow_count_drop_last__event_search c l :
  0 < Zlength l ->
  Zlength (filter (Z.eqb c) l) =
  Zlength (filter (Z.eqb c) (sublist 0 (Zlength l-1) l)) +
    (if Z.eqb c (Znth (Zlength l-1) l 0) then 1 else 0).
Proof.
  intros Hl. rewrite <- (sublist_self l (Zlength l)) at 1 by reflexivity.
  rewrite (sublist_split 0 (Zlength l) (Zlength l-1) l) by lia.
  pose proof (sublist_single 0 (Zlength l-1) l ltac:(lia)) as Hlast.
  replace (Zlength l-1+1) with (Zlength l) in Hlast by lia.
  rewrite Hlast.
  rewrite meow_count_app__event_search, meow_count_single__event_search.
  reflexivity.
Qed.
Lemma meow_count_drop_first__event_search c l :
  0 < Zlength l ->
  Zlength (filter (Z.eqb c) l) =
    (if Z.eqb c (Znth 0 l 0) then 1 else 0) +
  Zlength (filter (Z.eqb c) (sublist 1 (Zlength l) l)).
Proof.
  intros Hl. destruct l as [|a l]; [rewrite Zlength_nil in Hl; lia|].
  assert (Htail : sublist 1 (Zlength (a::l)) (a::l) = l).
  { unfold sublist. rewrite Zlength_correct, Nat2Z.id, firstn_all. reflexivity. }
  rewrite Htail, Znth0_cons. simpl filter. destruct (Z.eqb c a).
  - rewrite Zlength_cons. lia.
  - lia.
Qed.
Lemma meow_push_count__event_search c pile color :
  exists q : Z,
  Zlength (filter (Z.eqb c) (MeowPush pile color)) =
  Zlength (filter (Z.eqb c) pile) +
    (if Z.eqb c color then 1 else 0) - 2*q.
Proof.
  unfold MeowPush. destruct (Z.eqb (Zlength pile) 0) eqn:Hz.
  - apply Z.eqb_eq in Hz. assert (pile = []) by
      (destruct pile; [reflexivity|rewrite Zlength_cons in Hz;
       pose proof (Zlength_nonneg pile); lia]).
    subst pile. exists 0. rewrite meow_count_single__event_search. simpl. lia.
  - apply Z.eqb_neq in Hz. pose proof (Zlength_nonneg pile) as Hnon.
    destruct (Z.eqb (Znth (Zlength pile-1) pile 0) color) eqn:Ht.
    + apply Z.eqb_eq in Ht.
      pose proof (meow_count_drop_last__event_search c pile ltac:(lia)) as H.
      rewrite Ht in H. exists (if Z.eqb c color then 1 else 0). lia.
    + exists 0. rewrite meow_count_app__event_search,
        meow_count_single__event_search. lia.
Qed.
Lemma meow_step_count__event_search deck n op p b p' b' c :
  0 <= p <= Zlength deck -> MeowStep deck n op p b p' b' ->
  0 <= p' <= Zlength deck /\ exists q : Z,
    Zlength (filter (Z.eqb c) (sublist 0 p' deck)) -
      Zlength (filter (Z.eqb c) (concat b')) =
    Zlength (filter (Z.eqb c) (sublist 0 p deck)) -
      Zlength (filter (Z.eqb c) (concat b)) + 2*q.
Proof.
  intros Hp [_ [Hb [Hpush|Hbottom]]].
  - destruct Hpush as [_ [Hi [Hs [-> ->]]]]. split; [lia|].
    rewrite meow_count_prefix_step__event_search by lia.
    rewrite meow_count_replace__event_search by lia.
    destruct (meow_push_count__event_search c (Znth (Znth 1 op 0) b [])
      (Znth p deck 0)) as [q Hq]. rewrite Hq. exists q. lia.
  - destruct Hbottom as [_ [Hs [Ht [Hst [-> ->]]]]]. split; [exact Hp|].
    destruct (((0 <? Zlength (Znth (Znth 1 op 0) b [])) &&
       (0 <? Zlength (Znth (Znth 2 op 0) b [])) &&
       Z.eqb (Znth 0 (Znth (Znth 1 op 0) b []) 0)
       (Znth 0 (Znth (Znth 2 op 0) b []) 0))%bool) eqn:He.
    + apply andb_true_iff in He as [He Heq].
      apply andb_true_iff in He as [Hfirst Hsecond].
      apply Z.ltb_lt in Hfirst. apply Z.ltb_lt in Hsecond.
      apply Z.eqb_eq in Heq.
      rewrite meow_count_replace__event_search by
        (rewrite Zlength_replace_Znth; lia).
      rewrite (Znth_replace_Znth_Diff [] b (Znth 2 op 0)
        (Znth 1 op 0)) by lia.
      rewrite meow_count_replace__event_search by lia.
      pose proof (meow_count_drop_first__event_search c
        (Znth (Znth 1 op 0) b []) Hfirst) as Hc1.
      pose proof (meow_count_drop_first__event_search c
        (Znth (Znth 2 op 0) b []) Hsecond) as Hc2.
      rewrite Heq in Hc1.
      exists (if Z.eqb c (Znth 0 (Znth (Znth 2 op 0) b []) 0) then 1 else 0).
      lia.
    + exists 0. lia.
Qed.
Lemma meow_trace_count__event_search deck n ops pos board c :
  MeowTrace deck n ops pos board ->
  0 <= pos <= Zlength deck /\ exists q : Z,
    Zlength (filter (Z.eqb c) (sublist 0 pos deck)) -
    Zlength (filter (Z.eqb c) (concat board)) = 2*q.
Proof.
  intros [ps [bs [Hps [Hbs [Hp0 [Hb0 [Hpend [Hbend Hstep]]]]]]]].
  assert (Hinv : forall t : nat, Z.of_nat t <= Zlength ops ->
    0 <= Znth (Z.of_nat t) ps 0 <= Zlength deck /\ exists q : Z,
      Zlength (filter (Z.eqb c) (sublist 0 (Znth (Z.of_nat t) ps 0) deck)) -
      Zlength (filter (Z.eqb c) (concat (Znth (Z.of_nat t) bs []))) = 2*q).
  { induction t as [|t IH]; intros Ht.
    - change (Z.of_nat 0) with 0 in *.
      rewrite Hp0, Hb0, meow_concat_empty_rows__event_search.
      split; [pose proof (Zlength_nonneg deck); lia|]. exists 0. reflexivity.
    - destruct (IH ltac:(lia)) as [Hp [q Hq]].
      pose proof (Hstep (Z.of_nat t) ltac:(lia)) as Hs.
      destruct (meow_step_count__event_search deck n (Znth (Z.of_nat t) ops [])
        (Znth (Z.of_nat t) ps 0) (Znth (Z.of_nat t) bs [])
        (Znth (Z.of_nat t+1) ps 0) (Znth (Z.of_nat t+1) bs []) c Hp Hs)
        as [Hp' [r Hr]].
      replace (Z.of_nat (S t)) with (Z.of_nat t+1) by lia.
      split; [exact Hp'|]. exists (q+r). lia. }
  pose proof (Hinv (Z.to_nat (Zlength ops))) as H.
  rewrite Z2Nat.id in H by apply Zlength_nonneg.
  specialize (H ltac:(lia)). now rewrite Hpend, Hbend in H.
Qed.
Lemma meow_filter_absent__event_search c l :
  ~ In c l -> filter (Z.eqb c) l = [].
Proof.
  induction l as [|a l IH]; simpl; [reflexivity|]. intros H.
  destruct (Z.eqb c a) eqn:Ha.
  - apply Z.eqb_eq in Ha. subst a. exfalso. apply H. now left.
  - apply IH. intros Hc. apply H. now right.
Qed.
Lemma meow_live_member__event_search n k tb sz lc c :
  1 <= n <= 300 -> MeowRows tb 301 3 -> MeowLocations n k tb sz lc ->
  In c (concat (MeowBoard tb sz n)) ->
  exists s j, 1 <= s <= n /\ 0 <= j < Znth s sz 0 /\
    Znth j (Znth s tb []) 0 = c.
Proof.
  intros Hn [Ht Hrow] [Hz [Hsize [Hcolor Hlocation]]] Hin.
  apply in_concat in Hin as [row [Hrowin Hcin]].
  unfold MeowBoard in Hrowin. apply in_map_iff in Hrowin as [s [<- Hs]].
  apply <- In_Zrange in Hs.
  destruct (Z.eq_dec s 0) as [->|Hne].
  - rewrite Hz in Hcin. simpl in Hcin. contradiction.
  - assert (Hs' : 1 <= s <= n) by lia.
    pose proof (Hsize s Hs') as Hsz.
    pose proof (Hrow s ltac:(lia)) as Hlen.
    destruct (meow_in_index__event_search 0 c
      (sublist 0 (Znth s sz 0) (Znth s tb [])) Hcin) as [j [Hj Heq]].
    rewrite Zlength_sublist0 in Hj by lia.
    rewrite Znth_sublist0 in Heq by lia.
    exists s,j. auto.
Qed.
Lemma meow_trace_absent_color_future__event_search deck n k tb sz lc ops i c :
  1 <= n <= 300 -> 0 <= i < Zlength deck -> 1 <= c <= k ->
  Znth i deck 0 = c -> MeowRows tb 301 3 -> MeowLocations n k tb sz lc ->
  MeowEvenCards deck -> MeowTrace deck n ops i (MeowBoard tb sz n) ->
  Znth c lc 0 = 0 ->
  exists j, i+1 <= j < Zlength deck /\ Znth j deck 0 = c.
Proof.
  intros Hn Hi Hc Hic Hrows Hloc Heven Htrace Hzero.
  assert (Habs : ~ In c (concat (MeowBoard tb sz n))).
  { intros Hin. destruct (meow_live_member__event_search n k tb sz lc c
      Hn Hrows Hloc Hin) as [s [j [Hs [Hj Hsj]]]].
    destruct Hloc as [_ [_ [Hcolors _]]].
    specialize (Hcolors s j Hs Hj). rewrite Hsj, Hzero in Hcolors. lia. }
  destruct (meow_trace_count__event_search deck n ops i (MeowBoard tb sz n) c Htrace)
    as [_ [q Hq]].
  rewrite (meow_filter_absent__event_search c _ Habs), Zlength_nil in Hq.
  destruct (Heven c) as [r Hr].
  apply NNPP. intros Hnone.
  assert (Hsuffix : ~ In c (sublist (i+1) (Zlength deck) deck)).
  { intros Hin. destruct (meow_in_index__event_search 0 c _ Hin) as [j [Hj Heq]].
    rewrite Zlength_sublist in Hj by lia.
    rewrite Znth_sublist in Heq by lia.
    apply Hnone. exists (i+1+j). split; [lia|].
    replace (i+1+j) with (j+(i+1)) by lia. exact Heq. }
  assert (Hdecomp : deck = sublist 0 i deck ++ [c] ++ sublist (i+1) (Zlength deck) deck).
  { rewrite <- (sublist_self deck (Zlength deck)) at 1 by reflexivity.
    rewrite (sublist_split 0 (Zlength deck) i deck) by lia.
    rewrite (sublist_split i (Zlength deck) (i+1) deck) by lia.
    rewrite (sublist_single 0 i deck) by lia. now rewrite Hic. }
  rewrite Hdecomp in Hr. rewrite !meow_count_app__event_search in Hr.
  rewrite meow_count_single__event_search, Z.eqb_refl,
    (meow_filter_absent__event_search c _ Hsuffix), Zlength_nil in Hr. lia.
Qed.
Lemma meow_next_table_advance__event_search deck i k next no :
  0 <= i < Zlength deck -> 1 <= Znth i deck 0 <= k -> k < Zlength next ->
  MeowNextTable deck i k next ->
  MeowNextAt deck (i+1) (Znth i deck 0) (Znth i no 0) ->
  MeowNextTable deck (i+1) k (replace_Znth (Znth i deck 0) (Znth i no 0) next).
Proof.
  intros Hi Hc Hlen Hnext Hno color Hcolor.
  destruct (Z.eq_dec color (Znth i deck 0)) as [->|Hne].
  - rewrite Znth_replace_Znth_Same by lia. exact Hno.
  - rewrite Znth_replace_Znth_Diff by lia.
    destruct (Hnext color Hcolor) as [[Hlo Hhi] [Hhit Hbefore]].
    assert (Hstrict : i+1 <= Znth color next 0).
    { destruct (Z.eq_dec i (Znth color next 0)) as [Heq|Hneq]; [|lia].
      destruct Hhit as [Hend|Hhit]; [lia|]. rewrite <- Heq in Hhit. congruence. }
    split; [lia|]. split; [exact Hhit|]. intros j Hj. apply Hbefore. lia.
Qed.
Lemma meow_location_bounds__event_search n k tb sz lc c :
  0 <= n -> 1 <= c <= k -> MeowLocations n k tb sz lc ->
  0 <= Znth c lc 0 <= n.
Proof.
  intros Hn Hc [_ [_ [_ Hl]]]. destruct (Hl c Hc) as [[Hz _]|[s [j [Hs [_ [_ [Hcs _]]]]]]]; lia.
Qed.
Lemma meow_second_full__event_search n k tb sz lc spare c (d : list Z) :
  1 <= n <= 300 -> 1 <= c <= k -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> Znth spare sz 0 = 0 ->
  (forall s, 1 <= s <= n -> s <> spare -> Znth s sz 0 = 2) ->
  Znth c lc 0 <> 0 ->
  1 <= Znth 1 (Znth (Znth c lc 0) tb d) 0 <= k.
Proof.
  intros Hn Hc [Htb Hrows] Hloc Hsp Hfull Hnz.
  pose proof Hloc as [_ [_ [Hcolor Hlocations]]].
  destruct (Hlocations c Hc) as [[Hz _]|[s [j [Hs [Hj [Heq [Hcs Hone]]]]]]]; [contradiction|].
  assert (Hsne : s <> spare) by (intros ->; rewrite Hsp in Hj; lia).
  pose proof (Hfull s Hs Hsne) as Htwo.
  pose proof (Hcolor s 1 Hs ltac:(lia)) as Hanswer.
  rewrite Hcs. rewrite (Znth_indep tb s d []) by lia. tauto.
Qed.
Lemma meow_fresh_next_index__event_search deck n k tb sz lc ops i :
  1 <= n <= 300 -> 0 <= i < Zlength deck -> 1 <= Znth i deck 0 <= k ->
  MeowRows tb 301 3 -> MeowLocations n k tb sz lc ->
  MeowEvenCards deck -> MeowTrace deck n ops i (MeowBoard tb sz n) ->
  Znth (Znth i deck 0) lc 0 = 0 -> i+1 < Zlength deck.
Proof.
  intros Hn Hi Hc Hrows Hloc He Htrace Hz.
  destruct (meow_trace_absent_color_future__event_search deck n k tb sz lc ops i
    (Znth i deck 0) Hn Hi Hc eq_refl Hrows Hloc He Htrace Hz) as [j [Hj _]]. lia.
Qed.
Lemma meow_next_before_hit__event_search deck start c pos j :
  MeowNextAt deck start c pos -> start <= j < Zlength deck -> Znth j deck 0 = c -> pos <= j.
Proof.
  intros [[Hlo Hhi] [Hhit Hbefore]] Hj Heq.
  destruct (Z_le_gt_dec pos j); [assumption|]. exfalso.
  apply (Hbefore j ltac:(lia)). exact Heq.
Qed.
Lemma meow_event_advance_bound__event_search deck n k tb sz lc ops i c next event :
  1 <= n <= 300 -> 0 <= i < Zlength deck -> 1 <= c <= k -> Znth i deck 0 = c ->
  MeowRows tb 301 3 -> MeowLocations n k tb sz lc ->
  MeowEvenCards deck -> MeowTrace deck n ops i (MeowBoard tb sz n) ->
  Znth c lc 0 = 0 -> MeowNextTable deck (i+1) k next ->
  i+1 <= event <= Znth c next 0 -> Znth event deck 0 <> c ->
  event+1 <= Znth c next 0 /\ event+1 < Zlength deck.
Proof.
  intros Hn Hi Hc Hic Hrows Hloc He Htrace Hz Hnext Hevent Hne.
  destruct (meow_trace_absent_color_future__event_search deck n k tb sz lc ops i c
    Hn Hi Hc Hic Hrows Hloc He Htrace Hz) as [j [Hj Hjc]].
  pose proof (Hnext c Hc) as Hat.
  pose proof (meow_next_before_hit__event_search deck (i+1) c (Znth c next 0) j Hat Hj Hjc) as Hbound.
  destruct Hat as [[Hlo Hhi] [[Hend|Hhit] Hbefore]]; [lia|].
  assert (event <> Znth c next 0) by (intros Heq; rewrite Heq in Hne; contradiction).
  lia.
Qed.
Lemma meow_chain_member_index__refresh_observe (chain : list Z) (s : Z) :
  In s chain -> exists j : Z, 0 <= j < Zlength chain /\ Znth j chain 0 = s.
Proof.
  induction chain as [|x tail IH]; intros H.
  - contradiction.
  - destruct H as [H|H].
    + subst x. exists 0. rewrite Zlength_cons. split.
      * pose proof (Zlength_nonneg tail). lia.
      * apply Znth0_cons.
    + destruct (IH H) as [j [Hj Hread]]. exists (j+1).
      rewrite Zlength_cons. split; [lia|].
      rewrite Znth_cons by lia.
      replace (j+1-1) with j by lia. exact Hread.
Qed.
Lemma meow_chain_index_member__refresh_observe (chain : list Z) (j : Z) :
  0 <= j < Zlength chain -> In (Znth j chain 0) chain.
Proof.
  intros Hj. unfold Znth. apply nth_In.
  rewrite Zlength_correct in Hj. lia.
Qed.
Lemma meow_chain_index_unique__refresh_observe (chain : list Z) :
  NoDup chain -> forall i j : Z,
  0 <= i < Zlength chain -> 0 <= j < Zlength chain ->
  Znth i chain 0 = Znth j chain 0 -> i = j.
Proof.
  intros Hnd. induction Hnd as [|x tail Hnot Hnd IH]; intros i j Hi Hj Heq.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi,Hj.
    destruct (Z.eq_dec i 0) as [->|Hi0];
      destruct (Z.eq_dec j 0) as [->|Hj0]; try lia.
    + rewrite Znth0_cons, Znth_cons in Heq by lia.
      exfalso. apply Hnot. rewrite Heq.
      apply meow_chain_index_member__refresh_observe. lia.
    + rewrite Znth_cons, Znth0_cons in Heq by lia.
      exfalso. apply Hnot. rewrite <- Heq.
      apply meow_chain_index_member__refresh_observe. lia.
    + rewrite !Znth_cons in Heq by lia.
      specialize (IH (i-1) (j-1) ltac:(lia) ltac:(lia) Heq). lia.
Qed.
Lemma meow_available_observations__refresh_observe
    (n : Z) (pv nx av : list Z) (h s : Z) :
  0 <= n -> Zlength nx = n+1 -> 1 <= s <= n ->
  MeowAvailable n pv nx av h ->
  0 <= h <= n /\
  (Znth s av 0 = 0 \/ Znth s av 0 = 1) /\
  (Znth s av 0 = 1 ->
    0 <= Znth s pv 0 <= n /\ 0 <= Znth s nx 0 <= n /\
    Znth s pv 0 <> s) /\
  (Znth s av 0 = 1 ->
    Znth s (replace_Znth (Znth s pv 0) (Znth s nx 0) nx) 0 =
      Znth s nx 0).
Proof.
  intros Hn Hnx Hs Hav.
  destruct Hav as [chain [Hnd [Hrange [Hhead [Hflags Hlinks]]]]].
  assert (Hvalue : forall j, 0 <= j < Zlength chain ->
      1 <= Znth j chain 0 <= n).
  { intros j Hj. apply (proj1 (Forall_forall _ _) Hrange).
    apply meow_chain_index_member__refresh_observe. exact Hj. }
  assert (Hhb : 0 <= h <= n).
  { destruct chain as [|x tail].
    - change (h=0) in Hhead. lia.
    - rewrite Znth0_cons in Hhead. inversion Hrange. lia. }
  assert (Hb : Znth s av 0 = 0 \/ Znth s av 0 = 1).
  { exact (proj1 (Hflags s Hs)). }
  assert (Hactive : Znth s av 0 = 1 ->
      0 <= Znth s pv 0 <= n /\ 0 <= Znth s nx 0 <= n /\
      Znth s pv 0 <> s).
  { intros Hflag.
    pose proof (proj1 (proj2 (Hflags s Hs)) Hflag) as Hin.
    destruct (meow_chain_member_index__refresh_observe chain s Hin)
      as [j [Hj Hread]].
    destruct (Hlinks j Hj) as [Hp Hnext]. rewrite Hread in Hp,Hnext.
    assert (Hpb : 0 <= Znth s pv 0 <= n /\ Znth s pv 0 <> s).
    { destruct (Z.eq_dec j 0) as [Hj0|Hj0].
      - subst j. rewrite Z.eqb_refl in Hp. rewrite Hp. split; lia.
      - assert (Hjfalse : Z.eqb j 0 = false) by
          (apply Z.eqb_neq; exact Hj0).
        rewrite Hjfalse in Hp.
        pose proof (Hvalue (j-1) ltac:(lia)) as Hprev.
        rewrite Hp. split; [lia|]. intros Heq.
        assert (Heqj : Znth (j-1) chain 0 = Znth j chain 0)
          by (rewrite Hread; exact Heq).
        pose proof (meow_chain_index_unique__refresh_observe chain Hnd
          (j-1) j ltac:(lia) Hj Heqj). lia. }
    assert (Hnb : 0 <= Znth s nx 0 <= n).
    { rewrite Hnext. destruct (Z_lt_dec (j+1) (Zlength chain)) as [Hlt|Hlt].
      - pose proof (Hvalue (j+1) ltac:(lia)). lia.
      - unfold Znth. rewrite nth_overflow.
        + lia.
        + rewrite Zlength_correct in Hj,Hlt. lia. }
    tauto. }
  split; [exact Hhb|]. split; [exact Hb|]. split; [exact Hactive|].
  intros Hflag. destruct (Hactive Hflag) as [Hp [Hnext Hneq]].
  apply Znth_replace_Znth_Diff; rewrite ?Hnx; lia.
Qed.
Lemma meow_zforall2__refresh_links (R : Z -> Z -> Prop) xs ys :
  Forall2 R xs ys <->
  Zlength xs = Zlength ys /\
  forall j, 0 <= j < Zlength xs -> R (Znth j xs 0) (Znth j ys 0).
Proof.
  rewrite (Forall2_nth_iff Z Z R xs ys 0 0).
  rewrite !Zlength_correct. split.
  - intros [Hlen H]. split; [lia|]. intros j Hj.
    unfold Znth. apply H. lia.
  - intros [Hlen H]. split; [lia|]. intros j Hj.
    specialize (H (Z.of_nat j) ltac:(lia)).
    unfold Znth in H. rewrite !Nat2Z.id in H. exact H.
Qed.
Lemma meow_zend__refresh_links (l : list Z) : Znth (Zlength l) l 0 = 0.
Proof.
  unfold Znth. apply nth_overflow. rewrite Zlength_correct. lia.
Qed.
Lemma meow_zin__refresh_links (l : list Z) j :
  0 <= j < Zlength l -> In (Znth j l 0) l.
Proof.
  intros H. unfold Znth. apply nth_In. rewrite Zlength_correct in H. lia.
Qed.
Lemma meow_zappzero__refresh_links (l : list Z) j :
  0 <= j <= Zlength l -> Znth j (l ++ [0]) 0 = Znth j l 0.
Proof.
  intros Hj. destruct (Z_lt_dec j (Zlength l)).
  - rewrite app_Znth1 by lia. reflexivity.
  - assert (j = Zlength l) by lia. subst j.
    rewrite app_Znth2 by lia. rewrite Z.sub_diag, Znth0_cons.
    symmetry. apply meow_zend__refresh_links.
Qed.
Lemma meow_path_of_links__refresh_links (chain pv nx : list Z) :
  (forall j, 0 <= j < Zlength chain ->
    Znth (Znth j chain 0) pv 0 =
      (if Z.eqb j 0 then 0 else Znth (j-1) chain 0) /\
    Znth (Znth j chain 0) nx 0 = Znth (j+1) chain 0) ->
  Forall2 (fun a b => (a <> 0 -> Znth a nx 0 = b) /\
                       (b <> 0 -> Znth b pv 0 = a))
    (0::chain) (chain ++ [0]).
Proof.
  intros H. apply meow_zforall2__refresh_links. split.
  - rewrite Zlength_cons, Zlength_app, Zlength_cons, Zlength_nil. lia.
  - intros j Hj. rewrite Zlength_cons in Hj.
    rewrite meow_zappzero__refresh_links by lia.
    destruct (Z.eq_dec j 0) as [->|Hj0].
    + rewrite Znth0_cons. split; [congruence|]. intros Hb.
      assert (0 < Zlength chain).
      { pose proof (Zlength_nonneg chain). destruct chain; [contradiction|].
        rewrite Zlength_cons. pose proof (Zlength_nonneg chain). lia. }
      specialize (H 0 ltac:(lia)). simpl in H. exact (proj1 H).
    + rewrite Znth_cons by lia. split.
      * intros Ha. specialize (H (j-1) ltac:(lia)).
        replace (j-1+1) with j in H by lia. exact (proj2 H).
      * intros Hb. destruct (Z_lt_dec j (Zlength chain)).
        -- specialize (H j ltac:(lia)). rewrite (proj2 (Z.eqb_neq j 0) Hj0) in H.
           exact (proj1 H).
        -- assert (j = Zlength chain) by lia. subst.
           rewrite meow_zend__refresh_links in Hb. contradiction.
Qed.
Lemma meow_links_of_path__refresh_links (chain pv nx : list Z) :
  Forall2 (fun a b => (a <> 0 -> Znth a nx 0 = b) /\
                       (b <> 0 -> Znth b pv 0 = a))
    (0::chain) (chain ++ [0]) ->
  Forall (fun s => 1 <= s) chain ->
  forall j, 0 <= j < Zlength chain ->
    Znth (Znth j chain 0) pv 0 =
      (if Z.eqb j 0 then 0 else Znth (j-1) chain 0) /\
    Znth (Znth j chain 0) nx 0 = Znth (j+1) chain 0.
Proof.
  intros Hp Hpos j Hj.
  apply meow_zforall2__refresh_links in Hp. destruct Hp as [_ Hp].
  assert (Hnode : 1 <= Znth j chain 0).
  { rewrite Forall_forall in Hpos. apply Hpos, meow_zin__refresh_links; exact Hj. }
  split.
  - pose proof (Hp j ltac:(rewrite Zlength_cons; lia)) as H.
    rewrite meow_zappzero__refresh_links in H by lia.
    destruct (Z.eq_dec j 0) as [->|Hj0].
    + rewrite Znth0_cons in H. simpl. apply (proj2 H). lia.
    + rewrite Znth_cons in H by lia. rewrite (proj2 (Z.eqb_neq j 0) Hj0).
      apply (proj2 H). lia.
  - pose proof (Hp (j+1) ltac:(rewrite Zlength_cons; lia)) as H.
    rewrite Znth_cons in H by lia. replace (j+1-1) with j in H by lia.
    rewrite meow_zappzero__refresh_links in H by lia.
    apply (proj1 H). lia.
Qed.
Lemma meow_path_neighbors__refresh_links n chain p pv nx s :
  Forall (fun q => 1 <= q <= n) chain ->
  Forall2 (fun a b => (a <> 0 -> Znth a nx 0 = b) /\
                       (b <> 0 -> Znth b pv 0 = a))
    (p::chain) (chain ++ [0]) ->
  In s chain ->
  (Znth s pv 0 = p \/ In (Znth s pv 0) chain) /\
  (Znth s nx 0 = 0 \/ In (Znth s nx 0) chain).
Proof.
  revert p. induction chain as [|x xs IH]; intros p Hpos Hp Hin.
  - contradiction.
  - inversion_clear Hpos as [|? ? Hx Hxs].
    inversion_clear Hp as [|? ? ? ? Hpx Htail].
    destruct Hin as [Heq|Hin].
    + subst s. split.
      * left. apply (proj2 Hpx). lia.
      * destruct xs as [|y ys].
        -- inversion_clear Htail as [|? ? ? ? Hx0 Hnil].
           left. apply (proj1 Hx0). lia.
        -- inversion_clear Htail as [|? ? ? ? Hxy Hrest].
           right. rewrite (proj1 Hxy ltac:(lia)). simpl. auto.
    + specialize (IH x Hxs Htail Hin). destruct IH as [[Hprev|Hprev] [Hnext|Hnext]];
        split; auto; right; simpl; auto.
Qed.
Lemma meow_path_stable__refresh_links n chain p pv nx pv' nx' :
  (p = 0 \/ 1 <= p <= n) ->
  Forall (fun q => 1 <= q <= n) chain ->
  Forall2 (fun a b => (a <> 0 -> Znth a nx 0 = b) /\
                       (b <> 0 -> Znth b pv 0 = a))
    (p::chain) (chain ++ [0]) ->
  (forall q, In q (p::chain) -> q <> 0 -> Znth q nx' 0 = Znth q nx 0) ->
  (forall q, In q chain -> Znth q pv' 0 = Znth q pv 0) ->
  Forall2 (fun a b => (a <> 0 -> Znth a nx' 0 = b) /\
                       (b <> 0 -> Znth b pv' 0 = a))
    (p::chain) (chain ++ [0]).
Proof.
  revert p. induction chain as [|x xs IH]; intros p Hp Hpos Hpath Hnx Hpv.
  - inversion_clear Hpath as [|? ? ? ? H0 Hnil]. constructor; [|constructor].
    split; [intros Hnz; rewrite Hnx by (simpl; auto); apply (proj1 H0); exact Hnz|congruence].
  - inversion_clear Hpos as [|? ? Hx Hxs].
    inversion_clear Hpath as [|? ? ? ? Hpx Htail]. constructor.
    + split.
      * intros Hnz. rewrite Hnx by (simpl; auto). apply (proj1 Hpx); exact Hnz.
      * intros Hnz. rewrite Hpv by (simpl; auto). apply (proj2 Hpx); exact Hnz.
    + apply (IH x).
      * right; exact Hx.
      * exact Hxs.
      * exact Htail.
      * intros q Hq Hnz. apply Hnx; [simpl in *; tauto|exact Hnz].
      * intros q Hq. apply Hpv. simpl; auto.
Qed.
Lemma meow_remove_in__refresh_links s q chain :
  In q (remove Z.eq_dec s chain) <-> In q chain /\ q <> s.
Proof.
  induction chain as [|x xs IH]; simpl.
  - tauto.
  - destruct (Z.eq_dec s x); subst; simpl; rewrite ?IH; intuition congruence.
Qed.
Lemma meow_remove_nodup__refresh_links s chain :
  NoDup chain -> NoDup (remove Z.eq_dec s chain).
Proof.
  intros H. induction H as [|x xs Hnot Hnd IH]; simpl.
  - constructor.
  - destruct (Z.eq_dec s x); auto. constructor; auto.
    intros Hin. apply meow_remove_in__refresh_links in Hin. tauto.
Qed.
Lemma meow_remove_forall__refresh_links (P : Z -> Prop) s chain :
  Forall P chain -> Forall P (remove Z.eq_dec s chain).
Proof.
  rewrite !Forall_forall. intros H q Hq.
  apply meow_remove_in__refresh_links in Hq. apply H, Hq.
Qed.
Lemma meow_remove_absent__refresh_links s chain :
  ~ In s chain -> remove Z.eq_dec s chain = chain.
Proof.
  induction chain as [|x xs IH]; simpl; intros H; [reflexivity|].
  destruct (Z.eq_dec s x); [subst; exfalso; apply H; auto|].
  f_equal. apply IH. tauto.
Qed.
Lemma meow_path_delete__refresh_links n chain p s pv nx pv' nx' :
  (p = 0 \/ 1 <= p <= n) ->
  NoDup (p::chain) -> Forall (fun q => 1 <= q <= n) chain ->
  Forall2 (fun a b => (a <> 0 -> Znth a nx 0 = b) /\
                       (b <> 0 -> Znth b pv 0 = a))
    (p::chain) (chain ++ [0]) ->
  In s chain ->
  (forall q, 1 <= q <= n -> Znth q pv' 0 =
    if Z.eqb q (Znth s nx 0) then Znth s pv 0 else Znth q pv 0) ->
  (forall q, 1 <= q <= n -> Znth q nx' 0 =
    if Z.eqb q (Znth s pv 0) then Znth s nx 0 else Znth q nx 0) ->
  Forall2 (fun a b => (a <> 0 -> Znth a nx' 0 = b) /\
                       (b <> 0 -> Znth b pv' 0 = a))
    (p::remove Z.eq_dec s chain) (remove Z.eq_dec s chain ++ [0]).
Proof.
  revert p. induction chain as [|x xs IH]; intros p Hp Hnd Hpos Hpath Hin Hpv Hnx.
  - contradiction.
  - inversion_clear Hnd as [|? ? Hpnot Hndx].
    pose proof Hndx as Hndxall. inversion_clear Hndx as [|? ? Hxnot Hndxs].
    inversion_clear Hpos as [|? ? Hx Hxs].
    inversion_clear Hpath as [|? ? ? ? Hpx Htail].
    simpl. destruct (Z.eq_dec s x) as [Heq|Hne].
    + subst s. rewrite meow_remove_absent__refresh_links by exact Hxnot.
      assert (Hps : Znth x pv 0 = p) by (apply (proj2 Hpx); lia).
      destruct xs as [|y ys].
      * inversion_clear Htail as [|? ? ? ? Hx0 Hnil].
        assert (Hns : Znth x nx 0 = 0) by (apply (proj1 Hx0); lia).
        constructor; [|constructor]. split; [|congruence].
        intros Hp0. rewrite Hnx by (destruct Hp; lia).
        rewrite Hps, Z.eqb_refl. exact Hns.
      * pose proof Hxs as Hxsall. inversion_clear Hxs as [|? ? Hy Hys].
        inversion_clear Htail as [|? ? ? ? Hxy Hytail].
        assert (Hns : Znth x nx 0 = y) by (apply (proj1 Hxy); lia).
        constructor.
        -- split.
           ++ intros Hp0. rewrite Hnx by (destruct Hp; lia).
              rewrite Hps, Z.eqb_refl. exact Hns.
           ++ intros Hy0. rewrite Hpv by exact Hy.
              rewrite Hns, Z.eqb_refl. exact Hps.
        -- eapply meow_path_stable__refresh_links with (n:=n) (pv:=pv) (nx:=nx).
           ++ right; exact Hy.
           ++ exact Hys.
           ++ exact Hytail.
           ++ intros q Hq Hq0. rewrite Hnx.
              ** rewrite Hps. assert (q <> p) by (intros ->; apply Hpnot; simpl; tauto).
                 rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity.
              ** rewrite Forall_forall in Hxsall. apply Hxsall; exact Hq.
           ++ intros q Hq. rewrite Hpv.
              ** rewrite Hns. assert (q <> y).
                 { inversion_clear Hndxs as [|? ? Hynot Hndys].
                   intros ->. contradiction. }
                 rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity.
              ** rewrite Forall_forall in Hys. apply Hys; exact Hq.
    + assert (Hs : In s xs) by (simpl in Hin; intuition congruence).
      pose proof (meow_path_neighbors__refresh_links n xs x pv nx s Hxs Htail Hs) as Hnb.
      destruct Hnb as [Hprev Hnext].
      assert (Hpn : p <> Znth s pv 0).
      { intros Heq. apply Hpnot. simpl. destruct Hprev as [Hps|Hps].
        - left; congruence.
        - right; rewrite Heq; exact Hps. }
      assert (Hxn : x <> Znth s nx 0).
      { intros Heq. destruct Hnext as [Hns|Hns].
        - lia.
        - apply Hxnot; rewrite Heq; exact Hns. }
      constructor.
      * split.
        -- intros Hp0. rewrite Hnx by (destruct Hp; lia).
           rewrite (proj2 (Z.eqb_neq _ _) Hpn). apply (proj1 Hpx); exact Hp0.
        -- intros Hx0. rewrite Hpv by exact Hx.
           rewrite (proj2 (Z.eqb_neq _ _) Hxn). apply (proj2 Hpx); exact Hx0.
      * apply (IH x).
        -- right; exact Hx.
        -- exact Hndxall.
        -- exact Hxs.
        -- exact Htail.
        -- exact Hs.
        -- exact Hpv.
        -- exact Hnx.
Qed.
Lemma meow_path_insert__refresh_links n chain h s pv nx pv' nx' :
  NoDup chain -> Forall (fun q => 1 <= q <= n) chain ->
  h = Znth 0 chain 0 ->
  Forall2 (fun a b => (a <> 0 -> Znth a nx 0 = b) /\
                       (b <> 0 -> Znth b pv 0 = a))
    (0::chain) (chain ++ [0]) ->
  Znth s pv' 0 = 0 -> Znth s nx' 0 = h ->
  (forall q, In q chain -> Znth q nx' 0 = Znth q nx 0) ->
  (forall q, In q chain -> Znth q pv' 0 =
    if Z.eqb q h then s else Znth q pv 0) ->
  Forall2 (fun a b => (a <> 0 -> Znth a nx' 0 = b) /\
                       (b <> 0 -> Znth b pv' 0 = a))
    (0::s::chain) ((s::chain) ++ [0]).
Proof.
  intros Hnd Hpos Hh Hpath Hsp Hsn Hnx Hpv.
  constructor; [split; [congruence|intros _; exact Hsp]|].
  destruct chain as [|x xs].
  - change (h = 0) in Hh. constructor; [split; [intros _; congruence|congruence]|constructor].
  - rewrite Znth0_cons in Hh. subst h.
    inversion_clear Hnd as [|? ? Hxnot Hndxs].
    inversion_clear Hpos as [|? ? Hx Hxs].
    inversion_clear Hpath as [|? ? ? ? H0x Htail].
    constructor.
    + split; [intros _; exact Hsn|]. intros _.
      rewrite Hpv by (simpl; auto). rewrite Z.eqb_refl. reflexivity.
    + eapply meow_path_stable__refresh_links with (n:=n) (pv:=pv) (nx:=nx).
      * right; exact Hx.
      * exact Hxs.
      * exact Htail.
      * intros q Hq Hq0. apply Hnx; exact Hq.
      * intros q Hq. rewrite Hpv by (simpl; auto).
        assert (q <> x) by (intros ->; contradiction).
        rewrite (proj2 (Z.eqb_neq _ _) H). reflexivity.
Qed.
Lemma meow_available_insert_head__refresh_links n pv nx flags h s :
  Zlength pv = n+1 -> Zlength nx = n+1 -> Zlength flags = n+1 ->
  1 <= s <= n -> MeowAvailable n pv nx flags h -> Znth s flags 0 = 0 ->
  MeowAvailable n
    (if Z.eqb h 0 then replace_Znth s 0 pv
     else replace_Znth h s (replace_Znth s 0 pv))
    (replace_Znth s h nx) (replace_Znth s 1 flags) s.
Proof.
  intros Hlp Hln Hlf Hs [chain [Hnd [Hpos [Hh [Hflags Hlinks]]]]] Hzero.
  assert (Hnot : ~ In s chain).
  { intros Hin. apply (proj2 (proj2 (Hflags s Hs))) in Hin. lia. }
  assert (Hhead : h = 0 \/ (1 <= h <= n /\ In h chain)).
  { destruct chain as [|x xs].
    - left. exact Hh.
    - rewrite Znth0_cons in Hh. right. inversion Hpos; subst. split; auto. simpl; auto. }
  assert (Hhb : 0 <= h <= n) by (destruct Hhead as [->|[? ?]]; lia).
  assert (Hsh : s <> h).
  { intros ->. destruct Hhead as [Hz|[_ Hin]]; [lia|contradiction]. }
  assert (Hempty : h = 0 -> chain = []).
  { intros Hz. destruct chain as [|x xs]; [reflexivity|].
    rewrite Znth0_cons in Hh. inversion Hpos; subst. lia. }
  assert (Hpath := meow_path_of_links__refresh_links chain pv nx Hlinks).
  unfold MeowAvailable. exists (s::chain). split; [constructor; assumption|].
  split; [constructor; assumption|]. split; [rewrite Znth0_cons; reflexivity|].
  split.
  - intros q Hq. destruct (Z.eq_dec q s) as [->|Hqs].
    + rewrite Znth_replace_Znth_Same by lia. split; [auto|]. simpl; tauto.
    + rewrite Znth_replace_Znth_Diff by lia.
      specialize (Hflags q Hq). split; [tauto|]. simpl. intuition congruence.
  - apply meow_links_of_path__refresh_links.
    + eapply meow_path_insert__refresh_links with (n:=n) (pv:=pv) (nx:=nx).
      * exact Hnd.
      * exact Hpos.
      * exact Hh.
      * exact Hpath.
      * destruct (Z.eqb h 0) eqn:E.
        -- rewrite Znth_replace_Znth_Same by lia. reflexivity.
        -- rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
           rewrite Znth_replace_Znth_Same by lia. reflexivity.
      * rewrite Znth_replace_Znth_Same by lia. reflexivity.
      * intros q Hin. rewrite Forall_forall in Hpos.
        pose proof (Hpos q Hin). assert (q <> s) by (intros ->; contradiction).
        rewrite Znth_replace_Znth_Diff by lia. reflexivity.
      * intros q Hin. rewrite Forall_forall in Hpos.
        pose proof (Hpos q Hin) as Hq. assert (Hqs : q <> s) by (intros ->; contradiction).
        destruct (Z.eqb h 0) eqn:E.
        -- apply Z.eqb_eq in E. rewrite (Hempty E) in Hin. contradiction.
        -- destruct (Z.eq_dec q h) as [->|Hqh].
           ++ rewrite Z.eqb_refl. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia). reflexivity.
           ++ rewrite (proj2 (Z.eqb_neq q h) Hqh).
              rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia). reflexivity.
    + constructor; [lia|]. rewrite Forall_forall in *. intros q Hq. specialize (Hpos q Hq). lia.
Qed.
Lemma meow_path_delete_head__refresh_links n chain s pv nx h :
  NoDup chain -> Forall (fun q => 1 <= q <= n) chain ->
  h = Znth 0 chain 0 ->
  Forall2 (fun a b => (a <> 0 -> Znth a nx 0 = b) /\
                       (b <> 0 -> Znth b pv 0 = a))
    (0::chain) (chain ++ [0]) ->
  In s chain ->
  (if Z.eqb (Znth s pv 0) 0 then Znth s nx 0 else h) =
    Znth 0 (remove Z.eq_dec s chain) 0.
Proof.
  intros Hnd Hpos Hh Hpath Hin.
  destruct chain as [|x xs]; [contradiction|].
  inversion_clear Hnd as [|? ? Hnot Hndxs].
  inversion_clear Hpos as [|? ? Hx Hxs].
  inversion_clear Hpath as [|? ? ? ? H0x Htail].
  rewrite Znth0_cons in Hh. subst h.
  simpl. destruct (Z.eq_dec s x) as [Heq|Hne].
  - subst s. rewrite meow_remove_absent__refresh_links by exact Hnot.
    rewrite (proj2 H0x ltac:(lia)), Z.eqb_refl.
    destruct xs as [|y ys]; inversion Htail; subst; simpl.
    + apply H2. lia.
    + apply H2. lia.
  - assert (Hs : In s xs) by (simpl in Hin; intuition congruence).
    pose proof (meow_path_neighbors__refresh_links n xs x pv nx s Hxs Htail Hs) as [Hp _].
    assert (Hpn : Znth s pv 0 <> 0).
    { destruct Hp as [Hp|Hp]; [lia|]. rewrite Forall_forall in Hxs.
      specialize (Hxs _ Hp). lia. }
    rewrite (proj2 (Z.eqb_neq _ _) Hpn), Znth0_cons. reflexivity.
Qed.
Lemma meow_optional_write__refresh_links n (l : list Z) t v q :
  Zlength l = n+1 -> 0 <= t <= n -> 1 <= q <= n ->
  Znth q (if Z.eqb t 0 then l else replace_Znth t v l) 0 =
    if Z.eqb q t then v else Znth q l 0.
Proof.
  intros Hl Ht Hq. destruct (Z.eqb t 0) eqn:E0.
  - apply Z.eqb_eq in E0. subst t.
    rewrite (proj2 (Z.eqb_neq q 0) ltac:(lia)). reflexivity.
  - destruct (Z.eq_dec q t) as [->|Hqt].
    + rewrite Z.eqb_refl, Znth_replace_Znth_Same by lia. reflexivity.
    + rewrite (proj2 (Z.eqb_neq q t) Hqt).
      rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma meow_available_delete_node__refresh_links n pv nx flags h s :
  Zlength pv = n+1 -> Zlength nx = n+1 -> Zlength flags = n+1 ->
  1 <= s <= n -> MeowAvailable n pv nx flags h -> Znth s flags 0 = 1 ->
  MeowAvailable n
    (if Z.eqb (Znth s nx 0) 0 then pv else replace_Znth (Znth s nx 0) (Znth s pv 0) pv)
    (if Z.eqb (Znth s pv 0) 0 then nx else replace_Znth (Znth s pv 0) (Znth s nx 0) nx)
    (replace_Znth s 0 flags)
    (if Z.eqb (Znth s pv 0) 0 then Znth s nx 0 else h).
Proof.
  intros Hlp Hln Hlf Hs [chain [Hnd [Hpos [Hh [Hflags Hlinks]]]]] Hone.
  assert (Hin : In s chain) by (apply (proj1 (proj2 (Hflags s Hs))); exact Hone).
  assert (Hpath := meow_path_of_links__refresh_links chain pv nx Hlinks).
  pose proof (meow_path_neighbors__refresh_links n chain 0 pv nx s Hpos Hpath Hin) as [Hp Hn].
  assert (Hpb : 0 <= Znth s pv 0 <= n).
  { destruct Hp as [Hp|Hp]; [lia|]. rewrite Forall_forall in Hpos.
    specialize (Hpos _ Hp). lia. }
  assert (Hnb : 0 <= Znth s nx 0 <= n).
  { destruct Hn as [Hn|Hn]; [lia|]. rewrite Forall_forall in Hpos.
    specialize (Hpos _ Hn). lia. }
  set (pv' := if Z.eqb (Znth s nx 0) 0 then pv else replace_Znth (Znth s nx 0) (Znth s pv 0) pv).
  set (nx' := if Z.eqb (Znth s pv 0) 0 then nx else replace_Znth (Znth s pv 0) (Znth s nx 0) nx).
  assert (Hnd0 : NoDup (0::chain)).
  { constructor; [|exact Hnd]. intros H0. rewrite Forall_forall in Hpos.
    specialize (Hpos 0 H0). lia. }
  assert (Hpath' : Forall2 (fun a b => (a <> 0 -> Znth a nx' 0 = b) /\
                       (b <> 0 -> Znth b pv' 0 = a))
    (0::remove Z.eq_dec s chain) (remove Z.eq_dec s chain ++ [0])).
  { eapply meow_path_delete__refresh_links with (n:=n) (pv:=pv) (nx:=nx).
    - left; reflexivity.
    - exact Hnd0.
    - exact Hpos.
    - exact Hpath.
    - exact Hin.
    - intros q Hq. unfold pv'. apply meow_optional_write__refresh_links with (n:=n); assumption.
    - intros q Hq. unfold nx'. apply meow_optional_write__refresh_links with (n:=n); assumption. }
  unfold MeowAvailable. exists (remove Z.eq_dec s chain).
  split; [apply meow_remove_nodup__refresh_links; exact Hnd|].
  split; [apply meow_remove_forall__refresh_links; exact Hpos|].
  split.
  - exact (meow_path_delete_head__refresh_links n chain s pv nx h Hnd Hpos Hh Hpath Hin).
  - split.
    + intros q Hq. destruct (Z.eq_dec q s) as [->|Hqs].
      * rewrite Znth_replace_Znth_Same by lia. split; [auto|].
        rewrite meow_remove_in__refresh_links. intuition congruence.
      * rewrite Znth_replace_Znth_Diff by lia. specialize (Hflags q Hq).
        split; [tauto|]. rewrite meow_remove_in__refresh_links. tauto.
    + apply meow_links_of_path__refresh_links; [exact Hpath'|].
      rewrite Forall_forall. intros q Hq. apply meow_remove_in__refresh_links in Hq.
      rewrite Forall_forall in Hpos. specialize (Hpos q (proj1 Hq)). lia.
Qed.
Lemma meow_nth_default__record_push : forall {A : Type} (xs : list A)
    i (d e : A), 0 <= i < Zlength xs -> Znth i xs d = Znth i xs e.
Proof.
  intros A xs i d e H. unfold Znth.
  apply nth_indep. rewrite Zlength_correct in H. lia.
Qed.
Lemma meow_replace_twice__record_push : forall {A : Type} (xs : list A)
    i (a b : A),
    replace_Znth i b (replace_Znth i a xs) = replace_Znth i b xs.
Proof.
  intros A xs i a b. unfold replace_Znth.
  generalize (Z.to_nat i). clear i.
  induction xs as [|x xs IH]; intros j; destruct j; simpl; auto.
  rewrite IH. reflexivity.
Qed.
Lemma meow_rows_replace__record_push : forall rows count width i row,
    MeowRows rows count width -> 0 <= i < count -> Zlength row = width ->
    MeowRows (replace_Znth i row rows) count width.
Proof.
  intros rows count width i row [Hlen Hwidth] Hi Hr.
  split.
  - rewrite Zlength_replace_Znth. exact Hlen.
  - intros j Hj. destruct (Z.eq_dec i j) as [->|Hneq].
    + rewrite Znth_replace_Znth_Same by lia. exact Hr.
    + rewrite Znth_replace_Znth_Diff by lia. apply Hwidth. exact Hj.
Qed.
Lemma meow_three_field_write__record_push : forall (row : list Z) (a b c : Z),
    Zlength row = 3 ->
    replace_Znth 2 c (replace_Znth 1 b (replace_Znth 0 a row)) = [a;b;c].
Proof.
  intros row a b c Hlen.
  destruct row as [|x row]; [rewrite Zlength_nil in Hlen; lia|].
  destruct row as [|y row]; [rewrite Zlength_cons, Zlength_nil in Hlen; lia|].
  destruct row as [|z row]; [rewrite !Zlength_cons, Zlength_nil in Hlen; lia|].
  assert (Hnil : row = []).
  { destruct row; [reflexivity|]. rewrite !Zlength_cons in Hlen.
    pose proof (Zlength_nonneg row). lia. }
  subst row. reflexivity.
Qed.
Lemma meow_rows_replace__remove_bottom rows count width i row :
  MeowRows rows count width -> 0 <= i < count -> Zlength row = width ->
  MeowRows (replace_Znth i row rows) count width.
Proof.
  intros [Hlen Hrows] Hi Hr. split.
  - rewrite Zlength_replace_Znth. exact Hlen.
  - intros j Hj. destruct (Z.eq_dec i j) as [->|Hneq].
    + rewrite Znth_replace_Znth_Same by lia. exact Hr.
    + rewrite Znth_replace_Znth_Diff by lia. apply Hrows; exact Hj.
Qed.
Lemma meow_rows_cell_replace__remove_bottom rows count width i j v d :
  MeowRows rows count width -> 0 <= i < count ->
  MeowRows (replace_Znth i (replace_Znth j v (Znth i rows d)) rows) count width.
Proof.
  intros Hr Hi. apply meow_rows_replace__remove_bottom; auto.
  rewrite Zlength_replace_Znth.
  rewrite (Znth_indep rows i d []) by (destruct Hr as [Hl _]; lia).
  apply (proj2 Hr); exact Hi.
Qed.
Lemma meow_replace_twice__remove_bottom {A} (xs : list A) i a b :
  replace_Znth i a (replace_Znth i b xs) = replace_Znth i a xs.
Proof.
  unfold replace_Znth. generalize (Z.to_nat i). intros n.
  revert xs. induction n; intros [|x xs]; simpl; auto.
  f_equal. apply IHn.
Qed.
Lemma meow_replace_comm__remove_bottom {A} (xs : list A) i j (a b d : A) :
  0 <= i < Zlength xs -> 0 <= j < Zlength xs -> i <> j ->
  replace_Znth i a (replace_Znth j b xs) =
  replace_Znth j b (replace_Znth i a xs).
Proof.
  intros Hi Hj Hneq. apply (proj2 (list_eq_ext _ _ d)). split.
  - repeat rewrite Zlength_replace_Znth. reflexivity.
  - intros k Hk. repeat rewrite Zlength_replace_Znth in Hk.
    destruct (Z.eq_dec k i) as [Hki|Hki].
    + subst k. rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
      rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
      rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + destruct (Z.eq_dec k j) as [Hkj|Hkj].
      * subst k. rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
        rewrite !Znth_replace_Znth_Same by (try rewrite Zlength_replace_Znth; lia). reflexivity.
      * repeat rewrite Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia). reflexivity.
Qed.
Lemma meow_row3_write__remove_bottom (row : list Z) (a b c : Z) :
  Zlength row = 3 ->
  replace_Znth 2 c (replace_Znth 1 b (replace_Znth 0 a row)) = [a;b;c].
Proof.
  intros H. assert (length row = 3%nat) as Hl by (rewrite Zlength_correct in H; lia).
  destruct row as [|x [|y [|z [|w xs]]]]; simpl in Hl; try discriminate.
  reflexivity.
Qed.
Lemma meow_wanted_spare__remove_bottom sp sz : MeowWanted sp sp sz = 0.
Proof. unfold MeowWanted. rewrite Z.eqb_refl. reflexivity. Qed.
Lemma meow_empty_push__remove_bottom s c sz tb lc sz1 tb1 lc1 :
  Znth s sz 0 = 0 -> MeowPushUpdate s c sz tb lc sz1 tb1 lc1 ->
  sz1 = replace_Znth s 1 sz /\
  tb1 = replace_Znth s (replace_Znth 0 c (Znth s tb [])) tb /\
  lc1 = replace_Znth c s lc.
Proof.
  intros Hz [Hbad|Hpush].
  - destruct Hbad as [Hbad _]. lia.
  - destruct Hpush as [_ [-> [-> ->]]]. rewrite Hz. repeat split; reflexivity.
Qed.
Lemma meow_bottom_size_flags__remove_bottom sz s sp v :
  0 <= s < Zlength sz -> 0 <= sp < Zlength sz -> s <> sp ->
  Znth sp sz 0 = 0 ->
  replace_Znth sp 0 (replace_Znth s v (replace_Znth sp 1 sz)) = replace_Znth s v sz.
Proof.
  intros Hs Hsp Hneq Hz.
  rewrite (meow_replace_comm__remove_bottom (replace_Znth sp 1 sz) sp s 0 v 0)
    by (repeat rewrite Zlength_replace_Znth; lia).
  rewrite meow_replace_twice__remove_bottom.
  replace (replace_Znth sp 0 sz) with sz.
  - reflexivity.
  - rewrite <- Hz. symmetry. apply replace_Znth_Znth.
Qed.
Lemma meow_bottom_shift_exit__remove_bottom tb tc sz s sp c j :
  s <> sp -> j = Znth s sz 0 ->
  (forall t q, 0 <= t < 301 -> 0 <= q < 3 ->
    ((t = sp /\ q = 0 -> Znth q (Znth t tc []) 0 = c) /\
     (t = s /\ q < j - 1 -> Znth q (Znth t tc []) 0 = Znth (q+1) (Znth t tb []) 0)) /\
    ((t <> sp \/ q <> 0) /\ (t <> s \/ j-1 <= q) ->
      Znth q (Znth t tc []) 0 = Znth q (Znth t tb []) 0)) ->
  forall t q, 0 <= t < 301 -> 0 <= q < 3 ->
    Znth q (Znth t tc []) 0 =
      if (Z.eqb t sp && Z.eqb q 0)%bool then c
      else if (Z.eqb t s && Z.ltb q (Znth s sz 0-1))%bool
           then Znth (q+1) (Znth t tb []) 0 else Znth q (Znth t tb []) 0.
Proof.
  intros Hneq Hj Hshift t q Ht Hq.
  destruct (Hshift t q Ht Hq) as [[Ha Hs] Hu].
  destruct (Z.eqb t sp && Z.eqb q 0)%bool eqn:Ha0.
  - apply andb_true_iff in Ha0. destruct Ha0 as [Htsp Hq0].
    apply Ha. apply Z.eqb_eq in Htsp. apply Z.eqb_eq in Hq0. auto.
  - destruct (Z.eqb t s && Z.ltb q (Znth s sz 0-1))%bool eqn:Hs0.
    + apply andb_true_iff in Hs0. destruct Hs0 as [Hts Hqlt].
      apply Hs. apply Z.eqb_eq in Hts. apply Z.ltb_lt in Hqlt. split; auto; lia.
    + apply Hu. split.
      * apply andb_false_iff in Ha0. destruct Ha0 as [Htsp|Hq0].
        -- left. apply Z.eqb_neq; exact Htsp.
        -- right. apply Z.eqb_neq; exact Hq0.
      * apply andb_false_iff in Hs0. destruct Hs0 as [Hts|Hqlt].
        -- left. apply Z.eqb_neq; exact Hts.
        -- right. apply Z.ltb_ge in Hqlt. lia.
Qed.
Lemma meow_flag_collapse__remove_bottom av s sp v :
  0 <= s < Zlength av -> 0 <= sp < Zlength av -> s <> sp ->
  replace_Znth sp 0 (replace_Znth s v (replace_Znth sp 0 av)) =
  replace_Znth sp 0 (replace_Znth s v av).
Proof.
  intros Hs Hsp Hneq.
  rewrite (meow_replace_comm__remove_bottom av s sp v 0 0) by lia.
  rewrite meow_replace_twice__remove_bottom. reflexivity.
Qed.
Lemma meow_zero_push_cell__remove_bottom tb sp c t q :
  MeowRows tb 301 3 -> 0 <= sp < 301 -> 0 <= t < 301 -> 0 <= q < 3 ->
  Znth q (Znth t (replace_Znth sp (replace_Znth 0 c (Znth sp tb [])) tb) []) 0 =
    if (Z.eqb t sp && Z.eqb q 0)%bool then c else Znth q (Znth t tb []) 0.
Proof.
  intros [Hl Hr] Hsp Ht Hq.
  destruct (Z.eq_dec t sp) as [->|Hneq].
  - rewrite Z.eqb_refl. simpl.
    rewrite Znth_replace_Znth_Same by lia.
    destruct (Z.eq_dec q 0) as [->|Hq0].
    + rewrite Z.eqb_refl. rewrite Znth_replace_Znth_Same by (rewrite Hr by lia; lia). reflexivity.
    + assert (Z.eqb q 0 = false) as E by (apply Z.eqb_neq; exact Hq0). rewrite E.
      rewrite Znth_replace_Znth_Diff by (try rewrite Hr by lia; lia). reflexivity.
  - assert (Z.eqb t sp = false) as E by (apply Z.eqb_neq; exact Hneq). rewrite E. simpl.
    rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma meow_bottom_log_write__remove_bottom log count i a b c d :
  MeowRows log count 3 -> 0 <= i < count ->
  let log0 := replace_Znth i (replace_Znth 0 a (Znth i log d)) log in
  let log1 := replace_Znth i (replace_Znth 1 b (Znth i log0 d)) log0 in
  replace_Znth i (replace_Znth 2 c (Znth i log1 d)) log1 = replace_Znth i [a;b;c] log.
Proof.
  intros [Hl Hr] Hi. cbn zeta.
  repeat rewrite Znth_replace_Znth_Same by (repeat rewrite Zlength_replace_Znth; lia).
  repeat rewrite meow_replace_twice__remove_bottom.
  rewrite meow_row3_write__remove_bottom.
  - reflexivity.
  - rewrite (Znth_indep log i d []) by lia. apply Hr; exact Hi.
Qed.
Lemma meow_bottom_initial_cells__remove_bottom tb sp s c t q :
  MeowRows tb 301 3 -> 0 <= sp < 301 -> 0 <= t < 301 -> 0 <= q < 3 ->
  ((t = sp /\ q = 0 ->
      Znth q (Znth t (replace_Znth sp (replace_Znth 0 c (Znth sp tb [])) tb) []) 0 = c) /\
   (t = s /\ q < 1-1 ->
      Znth q (Znth t (replace_Znth sp (replace_Znth 0 c (Znth sp tb [])) tb) []) 0 =
      Znth (q+1) (Znth t tb []) 0)) /\
  ((t <> sp \/ q <> 0) /\ (t <> s \/ 1-1 <= q) ->
      Znth q (Znth t (replace_Znth sp (replace_Znth 0 c (Znth sp tb [])) tb) []) 0 =
      Znth q (Znth t tb []) 0).
Proof.
  intros Hr Hsp Ht Hq.
  pose proof (meow_zero_push_cell__remove_bottom tb sp c t q Hr Hsp Ht Hq) as Hcell.
  split.
  - split.
    + intros [-> ->]. rewrite !Z.eqb_refl in Hcell. exact Hcell.
    + intros [_ Hbad]. lia.
  - intros [Hneq _].
    assert ((Z.eqb t sp && Z.eqb q 0)%bool = false) as Hfalse.
    { apply andb_false_iff. destruct Hneq as [Hts|Hq0].
      - left. apply Z.eqb_neq; exact Hts.
      - right. apply Z.eqb_neq; exact Hq0. }
    rewrite Hfalse in Hcell. exact Hcell.
Qed.
Lemma meow_reverse_next_table__next_occurrences
    (deck next : list Z) (i k : Z) :
  0 <= i < Zlength deck ->
  1 <= Znth i deck 0 <= k ->
  k < Zlength next ->
  MeowNextTable deck (i + 1) k next ->
  MeowNextTable deck i k (replace_Znth (Znth i deck 0) i next).
Proof.
  intros Hi Hcolor Hlen Hnext color Hrange.
  destruct (Z.eq_dec color (Znth i deck 0)) as [Heq | Hneq].
  - subst color.
    rewrite Znth_replace_Znth_Same by lia.
    unfold MeowNextAt.
    split; [lia |].
    split; [right; reflexivity |].
    intros j Hj. lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    specialize (Hnext color Hrange).
    destruct Hnext as [Hbounds [Hfound Hbefore]].
    unfold MeowNextAt.
    split; [lia |].
    split; [exact Hfound |].
    intros j Hj.
    destruct (Z.eq_dec j i) as [Heq | Hne].
    + subst j. congruence.
    + apply Hbefore. lia.
Qed.
Lemma meow_empty_available__main_initialization :
  forall prev next flags,
    (forall s, 1 <= s <= 300 -> Znth s flags 0 = 0) ->
    MeowAvailable 300 prev next flags 0.
Proof.
  intros prev next flags Hz.
  exists (@nil Z).
  split; [constructor|].
  split; [constructor|].
  split; [reflexivity|].
  split.
  - intros s Hs. rewrite Hz by exact Hs.
    split; [left; reflexivity|]. simpl. split; [lia|tauto].
  - intros j Hj. rewrite Zlength_nil in Hj. lia.
Qed.
Lemma meow_available_bounded_head__main_initialization :
  forall n prev next flags head,
    0 <= n -> MeowAvailable 300 prev next flags head ->
    (forall s, n < s <= 300 -> Znth s flags 0 = 0) ->
    0 <= head <= n.
Proof.
  intros n prev next flags head Hn
    (chain & Hnd & Hr & Hhead & Hflags & Hlinks) Htail.
  destruct chain as [|a chain].
  - change (head = 0) in Hhead. subst head. lia.
  - rewrite Znth0_cons in Hhead. subst head.
    inversion Hr as [|? ? Ha Hrest]; subst.
    assert (Hmem : In a (a :: chain)) by (left; reflexivity).
    pose proof (proj2 (proj2 (Hflags a Ha)) Hmem) as Hflag.
    destruct (Z_le_gt_dec a n); [lia|].
    rewrite Htail in Hflag by lia. lia.
Qed.
Lemma meow_initial_empty_board__main_initialization :
  forall table sizes n,
    0 <= n <= 300 ->
    (forall s, 0 <= s < 301 -> Znth s sizes 0 = 0) ->
    MeowBoard table sizes n = map (fun _ : Z => (@nil Z)) (Zrange 0 (n + 1)).
Proof.
  intros table sizes n Hn Hz. unfold MeowBoard.
  apply map_ext_in. intros s Hs.
  apply (proj2 (In_Zrange 0 (n + 1) s)) in Hs.
  rewrite Hz by lia. reflexivity.
Qed.
Lemma meow_empty_trace__main_initialization :
  forall deck n,
    MeowTrace deck n (@nil (list Z)) 0
      (map (fun _ : Z => (@nil Z)) (Zrange 0 (n + 1))).
Proof.
  intros deck n. unfold MeowTrace.
  exists [0], [map (fun _ : Z => (@nil Z)) (Zrange 0 (n + 1))].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  intros t Ht. rewrite Zlength_nil in Ht. lia.
Qed.
Lemma meow_initial_locations__main_initialization :
  forall n k table sizes locations,
    1 <= n <= 300 -> 1 <= k <= 2 * n - 1 ->
    (forall s, 0 <= s < 301 -> Znth s sizes 0 = 0) ->
    (forall c, 0 <= c < 602 -> Znth c locations 0 = 0) ->
    MeowLocations n k table sizes locations.
Proof.
  intros n k table sizes locations Hn Hk Hz Hl.
  unfold MeowLocations.
  split; [apply Hz; lia|].
  split.
  - intros s Hs. rewrite Hz by lia. lia.
  - split.
    + intros s j Hs Hj. rewrite Hz in Hj by lia. lia.
    + intros c Hc. left. split; [apply Hl; lia|].
      intros s j Hs Hj. rewrite Hz in Hj by lia. lia.
Qed.
Lemma meow_sum_zero__main_initialization :
  forall l : list Z,
    (forall i, 0 <= i < Zlength l -> Znth i l 0 = 0) -> sum l = 0.
Proof.
  induction l as [|a l IH]; intros Hz; [reflexivity|].
  assert (Ha : a = 0).
  { change (Znth 0 (a :: l) 0 = 0). apply Hz.
    rewrite Zlength_cons. pose proof (Zlength_nonneg l). lia. }
  change (a + sum l = 0). rewrite Ha.
  assert (Ht : sum l = 0).
  { apply IH. intros i Hi.
    pose proof (Hz (i + 1)) as Hnext.
    rewrite Zlength_cons in Hnext.
    specialize (Hnext ltac:(lia)).
    rewrite Znth_cons in Hnext by lia.
    replace (i + 1 - 1) with i in Hnext by lia. exact Hnext. }
  lia.
Qed.
Lemma meow_initial_sum__main_initialization :
  forall n sizes,
    1 <= n <= 300 -> Zlength sizes = 301 ->
    (forall s, 0 <= s < 301 -> Znth s sizes 0 = 0) ->
    sum (sublist 1 (n + 1) sizes) = 0.
Proof.
  intros n sizes Hn Hlen Hz.
  apply meow_sum_zero__main_initialization. intros i Hi.
  rewrite Zlength_sublist in Hi by lia.
  rewrite Znth_sublist by lia. apply Hz. lia.
Qed.
Lemma meow_next_advance__ordinary_transitions :
  forall deck i k nc no,
  0 <= i < Zlength deck -> 1 <= Znth i deck 0 <= k ->
  k < Zlength nc -> MeowNextTable deck i k nc ->
  MeowNextAt deck (i+1) (Znth i deck 0) (Znth i no 0) ->
  MeowNextTable deck (i+1) k
    (replace_Znth (Znth i deck 0) (Znth i no 0) nc).
Proof.
  intros deck i k nc no Hi Hc Hlen Hnext Hno d Hd.
  destruct (Z.eq_dec d (Znth i deck 0)) as [Heq|Hneq].
  - subst d. rewrite Znth_replace_Znth_Same by lia. exact Hno.
  - rewrite Znth_replace_Znth_Diff by lia.
    destruct (Hnext d Hd) as [[Hlo Hhi] [Hfound Hbefore]].
    unfold MeowNextAt. split.
    + split; [|exact Hhi].
      assert (Znth d nc 0 <> i).
      { intros E. destruct Hfound as [Hend|Hfound]; [lia|].
        rewrite E in Hfound. congruence. }
      lia.
    + split; [exact Hfound|]. intros j Hj. apply Hbefore. lia.
Qed.
Lemma meow_fresh_cells__ordinary_transitions :
  forall n k tb sz lc s c,
  0 <= n <= 300 -> 1 <= s <= n ->
  Zlength sz = 301 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> 1 <= c <= k -> Znth c lc 0 = 0 ->
  Znth s sz 0 < 3 ->
  forall t j, 1 <= t <= n ->
    0 <= j < Znth t (replace_Znth s (Znth s sz 0+1) sz) 0 ->
    (t=s /\ j=Znth s sz 0 /\
      Znth j (Znth t (replace_Znth s
        (replace_Znth (Znth s sz 0) c (Znth s tb [])) tb) []) 0 = c) \/
    (0 <= j < Znth t sz 0 /\
      Znth j (Znth t (replace_Znth s
        (replace_Znth (Znth s sz 0) c (Znth s tb [])) tb) []) 0 =
      Znth j (Znth t tb []) 0 /\ Znth j (Znth t tb []) 0 <> c).
Proof.
  intros n k tb sz lc s c Hn Hs Hlen [Htb Hrows]
    [Hz [Hsz [Hlive Hloc]]] Hc Habs Hcap t j Ht Hj.
  assert (Habsent: forall u v, 1 <= u <= n -> 0 <= v < Znth u sz 0 ->
    Znth v (Znth u tb []) 0 <> c).
  { destruct (Hloc c Hc) as [[_ Ha]|[u [v [Hu [Hv [_ [Hlc _]]]]]]];
      [exact Ha|lia]. }
  destruct (Z.eq_dec t s) as [->|Hts].
  - rewrite Znth_replace_Znth_Same in Hj by lia.
    rewrite Znth_replace_Znth_Same by lia.
    pose proof (Hsz s Hs) as Hsize. pose proof (Hrows s ltac:(lia)) as Hwidth.
    destruct (Z.eq_dec j (Znth s sz 0)) as [->|Hjneq].
    + left. repeat split; try reflexivity. rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + right. split; [lia|]. split.
      * rewrite Znth_replace_Znth_Diff by lia. reflexivity.
      * apply Habsent; lia.
  - rewrite Znth_replace_Znth_Diff in Hj by lia.
    rewrite Znth_replace_Znth_Diff by lia.
    right. split; [exact Hj|]. split; [reflexivity|]. apply Habsent; assumption.
Qed.
Lemma meow_location_bounds__ordinary_transitions :
  forall n k tb sz lc c,
  0 <= n -> MeowLocations n k tb sz lc -> 1 <= c <= k ->
  0 <= Znth c lc 0 <= n /\
  (Znth c lc 0 <> 0 ->
    1 <= Znth (Znth c lc 0) sz 0 <= 3).
Proof.
  intros n k tb sz lc c Hn [Hz [Hs [Hlive Hloc]]] Hc.
  destruct (Hloc c Hc) as [[Habs _]|[s [j [Hsr [Hjr [Hcol [Hlc Hu]]]]]]].
  - rewrite Habs. split; [lia|congruence].
  - rewrite Hlc. pose proof (Hs s Hsr). split; [lia|]. intros _. lia.
Qed.
Lemma meow_available_head__ordinary_transitions :
  forall n pv nx av h,
  0 <= n <= 300 -> MeowAvailable 300 pv nx av h ->
  (forall q, n < q <= 300 -> Znth q av 0 = 0) ->
  0 <= h <= n.
Proof.
  intros n pv nx av h Hn [chain [Hnd [Hrange [Hhead [Hflags Hlinks]]]]] Hout.
  destruct chain as [|x xs].
  - change (h=0) in Hhead. subst h. lia.
  - change (h=x) in Hhead. subst h.
    inversion Hrange as [|? ? Hx Hxs]; subst.
    assert (Znth x av 0 = 1).
    { apply (proj2 (proj2 (Hflags x Hx))). simpl. auto. }
    split; [lia|]. destruct (Z_le_gt_dec x n); [lia|].
    specialize (Hout x ltac:(lia)). lia.
Qed.
Lemma meow_sum_active_nonnegative__ordinary_transitions :
  forall n k tb sz lc,
  0 <= n -> n+1 <= Zlength sz ->
  MeowLocations n k tb sz lc ->
  0 <= ListLib.sum (sublist 1 (n+1) sz).
Proof.
  intros n k tb sz lc Hn Hlen [_ [Hs _]].
  rewrite list_sum_sublist_as_Z_range_sum by lia.
  pose proof (sum_Z_range_lower_bound 1 (n+1) (fun s => Znth s sz 0) 0
    ltac:(lia) ltac:(intros s Hs'; specialize (Hs s ltac:(lia)); lia)).
  lia.
Qed.
Lemma meow_flags_outside__ordinary_transitions :
  forall n av s v,
  0 <= s <= n -> n <= 300 -> Zlength av = 301 ->
  (forall q, n < q <= 300 -> Znth q av 0 = 0) ->
  forall q, n < q <= 300 ->
    Znth q (replace_Znth s v av) 0 = 0.
Proof.
  intros n av s v Hs Hn Hlen Hout q Hq.
  rewrite Znth_replace_Znth_Diff by lia. apply Hout. exact Hq.
Qed.
Lemma meow_updated_flags_head__ordinary_transitions :
  forall n av s v pv nx h,
  0 <= n <= 300 -> 0 <= s <= n -> Zlength av=301 ->
  (forall q, n < q <= 300 -> Znth q av 0=0) ->
  MeowAvailable 300 pv nx (replace_Znth s v av) h ->
  0 <= h <= n.
Proof.
  intros n av s v pv nx h Hn Hs Hlen Hout Hav.
  eapply meow_available_head__ordinary_transitions; [exact Hn|exact Hav|].
  eapply meow_flags_outside__ordinary_transitions; eauto; lia.
Qed.
Lemma meow_sum_active_replace__ordinary_transitions :
  forall n sz s v,
  1 <= s <= n -> n+1 <= Zlength sz ->
  ListLib.sum (sublist 1 (n+1) (replace_Znth s v sz)) =
    ListLib.sum (sublist 1 (n+1) sz) - Znth s sz 0 + v.
Proof.
  intros n sz s v Hs Hlen.
  rewrite !list_sum_sublist_as_Z_range_sum by
    (try rewrite Zlength_replace_Znth; lia).
  rewrite (sum_Z_range_split 1 s (n+1)) by lia.
  rewrite (sum_Z_range_split 1 s (n+1)) by lia.
  rewrite (sum_Z_range_split s (s+1) (n+1)) by lia.
  rewrite (sum_Z_range_split s (s+1) (n+1)) by lia.
  rewrite !sum_Z_range_single.
  rewrite Znth_replace_Znth_Same by lia.
  assert (HL:
    Sum.sum (fun q => 1 <= q < s)
      (fun q => Znth q (replace_Znth s v sz) 0) =
    Sum.sum (fun q => 1 <= q < s) (fun q => Znth q sz 0)).
  { apply sum_Z_range_ext. intros q Hq.
    rewrite Znth_replace_Znth_Diff by lia. reflexivity. }
  assert (HR:
    Sum.sum (fun q => s+1 <= q < n+1)
      (fun q => Znth q (replace_Znth s v sz) 0) =
    Sum.sum (fun q => s+1 <= q < n+1) (fun q => Znth q sz 0)).
  { apply sum_Z_range_ext. intros q Hq.
    rewrite Znth_replace_Znth_Diff by lia. reflexivity. }
  rewrite HL, HR. lia.
Qed.
Lemma meow_map_range_length__ordinary_transitions :
  forall (A:Type) (f:Z->A) count low,
  Zlength (map f (Zrange_aux low count)) = Z.of_nat count.
Proof.
  intros A f count. induction count; intros low; simpl.
  - reflexivity.
  - rewrite Zlength_cons, IHcount. lia.
Qed.
Lemma meow_map_range_read__ordinary_transitions :
  forall (A:Type) (f:Z->A) count low j (d:A),
  0 <= j < Z.of_nat count ->
  Znth j (map f (Zrange_aux low count)) d = f (low+j).
Proof.
  intros A f count. induction count; intros low j d Hj; [lia|].
  simpl. destruct (Z.eq_dec j 0) as [->|Hj0].
  - rewrite Znth0_cons. f_equal. lia.
  - rewrite Znth_cons by lia. rewrite IHcount by lia. f_equal. lia.
Qed.
Lemma meow_board_length__ordinary_transitions :
  forall n tb sz, 0 <= n -> Zlength (MeowBoard tb sz n) = n+1.
Proof.
  intros n tb sz Hn. unfold MeowBoard, Zrange.
  rewrite meow_map_range_length__ordinary_transitions. lia.
Qed.
Lemma meow_board_read__ordinary_transitions :
  forall n tb sz s,
  0 <= s <= n ->
  Znth s (MeowBoard tb sz n) [] = sublist 0 (Znth s sz 0) (Znth s tb []).
Proof.
  intros n tb sz s Hs. unfold MeowBoard, Zrange.
  rewrite meow_map_range_read__ordinary_transitions by lia. simpl. reflexivity.
Qed.
Lemma meow_locations_delete__ordinary_transitions :
  forall n k tb sz lc s c shift tb',
  0 <= n <= 300 -> 1 <= s <= n -> 1 <= c <= k ->
  k < Zlength lc -> Zlength sz = 301 ->
  MeowLocations n k tb sz lc ->
  1 <= Znth s sz 0 ->
  ((shift=0 /\ Znth (Znth s sz 0-1) (Znth s tb []) 0 = c) \/
   (shift=1 /\ Znth 0 (Znth s tb []) 0 = c)) ->
  (forall t j, 1 <= t <= n ->
    0 <= j < Znth t (replace_Znth s (Znth s sz 0-1) sz) 0 ->
    Znth j (Znth t tb' []) 0 =
      Znth (j + if Z.eqb t s then shift else 0) (Znth t tb []) 0) ->
  MeowLocations n k tb'
    (replace_Znth s (Znth s sz 0-1) sz) (replace_Znth c 0 lc).
Proof.
  intros n k tb sz lc s c shift tb' Hn Hs Hc Hlc Hlen
    [Hz [Hsz [Hlive Hloc]]] Hpos Hremoved Hmap.
  assert (Hshift: shift=0 \/ shift=1) by tauto.
  assert (HremovedIndex:
    exists r, 0 <= r < Znth s sz 0 /\ Znth r (Znth s tb []) 0 = c /\
      (shift=0 -> r=Znth s sz 0-1) /\ (shift=1 -> r=0)).
  { destruct Hremoved as [[-> Htop]|[-> Hbottom]].
    - exists (Znth s sz 0-1). repeat split; auto; lia.
    - exists 0. repeat split; auto; lia. }
  destruct HremovedIndex as [r [Hr [Hrc [Hr0 Hr1]]]].
  assert (HuniqueC: forall t j, 1 <= t <= n -> 0 <= j < Znth t sz 0 ->
    Znth j (Znth t tb []) 0 = c -> t=s /\ j=r).
  { destruct (Hloc c Hc) as [[_ Ha]|[u [v [Hu [Hv [Hvc [Hlcc Huniq]]]]]]].
    - exfalso. apply (Ha s r Hs Hr). exact Hrc.
    - destruct (Huniq s r Hs Hr Hrc) as [-> ->]. exact Huniq. }
  assert (Hmapped: forall t j,
    1 <= t <= n ->
    0 <= j < Znth t (replace_Znth s (Znth s sz 0-1) sz) 0 ->
    0 <= j + (if Z.eqb t s then shift else 0) < Znth t sz 0 /\
    (t<>s \/ j+(if Z.eqb t s then shift else 0)<>r)).
  { intros t j Ht Hj. destruct (Z.eq_dec t s) as [->|Hts].
    - rewrite Znth_replace_Znth_Same in Hj by lia. rewrite Z.eqb_refl.
      destruct Hshift as [-> | ->]; split; [lia|right; specialize (Hr0 eq_refl); lia
        |lia|right; specialize (Hr1 eq_refl); lia].
    - rewrite Znth_replace_Znth_Diff in Hj by lia.
      rewrite (proj2 (Z.eqb_neq _ _) Hts). simpl. split; [lia|auto]. }
  assert (HnewNotC: forall t j, 1 <= t <= n ->
    0 <= j < Znth t (replace_Znth s (Znth s sz 0-1) sz) 0 ->
    Znth j (Znth t tb' []) 0 <> c).
  { intros t j Ht Hj E. rewrite Hmap in E by assumption.
    destruct (Hmapped t j Ht Hj) as [Hrange Hnot].
    destruct (HuniqueC t _ Ht Hrange E). tauto. }
  unfold MeowLocations. split.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hz.
  - split.
    + intros t Ht. destruct (Z.eq_dec t s) as [->|Hts].
      * rewrite Znth_replace_Znth_Same by lia. specialize (Hsz s Hs). lia.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hsz. exact Ht.
    + split.
      * intros t j Ht Hj. rewrite Hmap by assumption.
        destruct (Hmapped t j Ht Hj) as [Hrange _].
        destruct (Hlive t _ Ht Hrange) as [Hcolor Hwhere].
        split; [exact Hcolor|].
        assert (Hneqc: c <> Znth (j+(if Z.eqb t s then shift else 0)) (Znth t tb []) 0).
        { intro E. apply (HnewNotC t j Ht Hj). rewrite Hmap by assumption. congruence. }
        rewrite Znth_replace_Znth_Diff by lia. exact Hwhere.
      * intros color Hcolor. destruct (Z.eq_dec color c) as [->|Hneq].
        -- left. split; [rewrite Znth_replace_Znth_Same by lia; reflexivity|].
           exact HnewNotC.
        -- rewrite Znth_replace_Znth_Diff by lia.
           destruct (Hloc color Hcolor) as [[Ha Habs]|[u [v [Hu [Hv [Hcol [Hwhere Huniq]]]]]]].
           ++ left. split; [exact Ha|]. intros t j Ht Hj.
              rewrite Hmap by assumption.
              destruct (Hmapped t j Ht Hj) as [Hrange _]. apply Habs; assumption.
           ++ right. exists u, (v - if Z.eqb u s then shift else 0).
              assert (Hv': 0 <= v - (if Z.eqb u s then shift else 0) <
                Znth u (replace_Znth s (Znth s sz 0-1) sz) 0).
              { destruct (Z.eq_dec u s) as [->|Hus].
                - rewrite Z.eqb_refl, Znth_replace_Znth_Same by lia.
                  assert (v<>r).
                  { intro E. subst v. rewrite Hrc in Hcol. congruence. }
                  destruct Hshift as [-> | ->]; [specialize (Hr0 eq_refl)|specialize (Hr1 eq_refl)]; lia.
                - rewrite (proj2 (Z.eqb_neq _ _) Hus).
                  rewrite Znth_replace_Znth_Diff by lia. simpl. lia. }
              split; [exact Hu|]. split; [exact Hv'|]. split.
              ** rewrite Hmap by assumption.
                 replace (v - (if Z.eqb u s then shift else 0) +
                   (if Z.eqb u s then shift else 0)) with v by lia. exact Hcol.
              ** split; [exact Hwhere|]. intros t h Ht Hh Hch. rewrite Hmap in Hch by assumption.
                 destruct (Hmapped t h Ht Hh) as [Hrange _].
                 destruct (Huniq t _ Ht Hrange Hch) as [Htu Hhv].
                 subst t. split; [reflexivity|lia].
Qed.
Lemma meow_locations_fresh__ordinary_transitions :
  forall n k tb sz lc s c,
  0 <= n <= 300 -> 1 <= s <= n -> 1 <= c <= k ->
  k < Zlength lc -> Zlength sz = 301 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> Znth c lc 0 = 0 -> Znth s sz 0 < 3 ->
  MeowLocations n k
    (replace_Znth s (replace_Znth (Znth s sz 0) c (Znth s tb [])) tb)
    (replace_Znth s (Znth s sz 0+1) sz) (replace_Znth c s lc).
Proof.
  intros n k tb sz lc s c Hn Hs Hc Hlc Hlen Hrows Hloc Habs Hcap.
  pose proof (meow_fresh_cells__ordinary_transitions n k tb sz lc s c
    Hn Hs Hlen Hrows Hloc Hc Habs Hcap) as Hcells.
  destruct Hloc as [Hz [Hsz [Hlive Hloc]]].
  assert (Hsize: 0 <= Znth s sz 0 <= 3) by (apply Hsz; exact Hs).
  assert (HoldNew: forall t j, 1 <= t <= n -> 0 <= j < Znth t sz 0 ->
    0 <= j < Znth t (replace_Znth s (Znth s sz 0+1) sz) 0 /\
    Znth j (Znth t (replace_Znth s
      (replace_Znth (Znth s sz 0) c (Znth s tb [])) tb) []) 0 = Znth j (Znth t tb []) 0).
  { intros t j Ht Hj.
    assert (Hj':0 <= j < Znth t (replace_Znth s (Znth s sz 0+1) sz) 0).
    { destruct (Z.eq_dec t s) as [->|Hts].
      - rewrite Znth_replace_Znth_Same by lia. lia.
      - rewrite Znth_replace_Znth_Diff by lia. exact Hj. }
    split; [exact Hj'|]. destruct (Hcells t j Ht Hj') as [[E [Ej _]]|[_ [E _]]];
      [subst t; lia|exact E]. }
  unfold MeowLocations. split.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hz.
  - split.
    + intros t Ht. destruct (Z.eq_dec t s) as [->|Hts].
      * rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hsz. exact Ht.
    + split.
      * intros t j Ht Hj. destruct (Hcells t j Ht Hj) as [[-> [-> E]]|[Hjold [E Hneq]]].
        -- rewrite E. split; [exact Hc|]. rewrite Znth_replace_Znth_Same by lia. reflexivity.
        -- rewrite E. destruct (Hlive t j Ht Hjold) as [Hcol Hwhere].
           split; [exact Hcol|]. rewrite Znth_replace_Znth_Diff by lia. exact Hwhere.
      * intros color Hcolor. destruct (Z.eq_dec color c) as [->|Hneq].
        -- right. exists s, (Znth s sz 0). split; [exact Hs|]. split.
           ++ rewrite Znth_replace_Znth_Same by lia. lia.
           ++ split.
              ** destruct Hrows as [Htb Hwidth].
                 pose proof (Hwidth s ltac:(lia)) as Hrow.
                 rewrite !Znth_replace_Znth_Same by lia. reflexivity.
              ** split; [rewrite Znth_replace_Znth_Same by lia; reflexivity|].
                 intros t h Ht Hh E. destruct (Hcells t h Ht Hh) as [[Et [Eh _]]|[_ [Ev Hnot]]];
                   [auto|rewrite Ev in E; contradiction].
        -- rewrite Znth_replace_Znth_Diff by lia.
           destruct (Hloc color Hcolor) as [[Ha Hnone]|[u [v [Hu [Hv [Hcol [Hwhere Huniq]]]]]]].
           ++ left. split; [exact Ha|]. intros t j Ht Hj E.
              destruct (Hcells t j Ht Hj) as [[_ [_ Ev]]|[Hjold [Ev _]]].
              ** rewrite Ev in E. congruence.
              ** rewrite Ev in E. exact (Hnone t j Ht Hjold E).
           ++ right. exists u,v. destruct (HoldNew u v Hu Hv) as [Hv' Hvread].
              split; [exact Hu|]. split; [exact Hv'|]. split.
              ** rewrite Hvread. exact Hcol.
              ** split; [exact Hwhere|]. intros t h Ht Hh E.
                 destruct (Hcells t h Ht Hh) as [[_ [_ Ev]]|[Hhold [Ev _]]].
                 --- rewrite Ev in E. congruence.
                 --- apply Huniq; try assumption. rewrite <- Ev. exact E.
Qed.
Lemma meow_log_append__ordinary_transitions :
  forall (A:Type) (d:A) (log:list A) cnt (op:A),
  0 <= cnt < Zlength log ->
  sublist 0 (cnt+1) (replace_Znth cnt op log) = sublist 0 cnt log ++ [op].
Proof.
  intros A d log cnt op Hcnt.
  assert (Holdlen:Zlength (sublist 0 cnt log)=cnt).
  { apply Zlength_sublist0. lia. }
  assert (Hnewlen:Zlength (sublist 0 (cnt+1) (replace_Znth cnt op log))=cnt+1).
  { apply Zlength_sublist0. rewrite Zlength_replace_Znth. lia. }
  apply (proj2 (list_eq_ext _ _ d)); split.
  - rewrite Hnewlen, Zlength_app, Holdlen, Zlength_cons, Zlength_nil. lia.
  - intros j Hj. rewrite Hnewlen in Hj.
    rewrite Znth_sublist by lia. replace (j+0) with j by lia.
    destruct (Z_lt_ge_dec j cnt).
    + rewrite app_Znth1 by (rewrite Holdlen; lia).
      rewrite Znth_sublist by lia. replace (j+0) with j by lia.
      rewrite Znth_replace_Znth_Diff by lia. reflexivity.
    + assert (j=cnt) by lia. subst j.
      rewrite app_Znth2 by (rewrite Holdlen; lia).
      rewrite Holdlen. replace (cnt-cnt) with 0 by lia.
      rewrite Znth0_cons, Znth_replace_Znth_Same by lia. reflexivity.
Qed.
Lemma meow_trace_extend__ordinary_transitions :
  forall deck n ops pos board op pos' board',
  MeowTrace deck n ops pos board ->
  MeowStep deck n op pos board pos' board' ->
  MeowTrace deck n (ops++[op]) pos' board'.
Proof.
  intros deck n ops pos board op pos' board'
    [positions [boards [Hplen [Hblen [Hp0 [Hb0 [HpEnd [HbEnd Hsteps]]]]]]]] Hstep.
  assert (Hnonneg: 0 <= Zlength ops) by apply Zlength_nonneg.
  assert (HpOld: forall t, 0 <= t <= Zlength ops ->
    Znth t (positions++[pos']) 0 = Znth t positions 0).
  { intros t Ht. apply app_Znth1. lia. }
  assert (HbOld: forall t, 0 <= t <= Zlength ops ->
    Znth t (boards++[board']) [] = Znth t boards []).
  { intros t Ht. apply app_Znth1. lia. }
  assert (HpLast: Znth (Zlength ops+1) (positions++[pos']) 0 = pos').
  { rewrite app_Znth2 by lia. rewrite Hplen.
    replace (Zlength ops+1-(Zlength ops+1)) with 0 by lia. apply Znth0_cons. }
  assert (HbLast: Znth (Zlength ops+1) (boards++[board']) [] = board').
  { rewrite app_Znth2 by lia. rewrite Hblen.
    replace (Zlength ops+1-(Zlength ops+1)) with 0 by lia. apply Znth0_cons. }
  exists (positions++[pos']), (boards++[board']).
  rewrite !Zlength_app, !Zlength_cons, !Zlength_nil.
  split; [lia|]. split; [lia|].
  split; [rewrite HpOld by lia; exact Hp0|].
  split; [rewrite HbOld by lia; exact Hb0|].
  split; [exact HpLast|]. split; [exact HbLast|].
  intros t Ht. destruct (Z_lt_ge_dec t (Zlength ops)).
  - rewrite app_Znth1 by lia.
    rewrite !HpOld, !HbOld by lia. apply Hsteps. lia.
  - assert (t=Zlength ops) by lia. subst t.
    rewrite app_Znth2 by lia.
    replace (Zlength ops-Zlength ops) with 0 by lia. rewrite Znth0_cons.
    rewrite HpOld, HbOld by lia. rewrite HpEnd, HbEnd, HpLast, HbLast.
    exact Hstep.
Qed.
Lemma meow_pop_locations__ordinary_transitions :
  forall n k tb sz lc s c sz' tb' lc',
  0 <= n <= 300 -> 1 <= s <= n -> 1 <= c <= k ->
  k < Zlength lc -> Zlength sz = 301 ->
  MeowLocations n k tb sz lc ->
  0 < Znth s sz 0 -> Znth (Znth s sz 0-1) (Znth s tb []) 0 = c ->
  MeowPushUpdate s c sz tb lc sz' tb' lc' ->
  sz'=replace_Znth s (Znth s sz 0-1) sz /\ tb'=tb /\
  lc'=replace_Znth c 0 lc /\ MeowLocations n k tb' sz' lc'.
Proof.
  intros n k tb sz lc s c sz' tb' lc' Hn Hs Hc Hl Hlen Hloc Hpos Htop Hup.
  destruct Hup as [[_ [_ [-> [-> ->]]]]|[[Hz|Hne] _]]; try lia; try contradiction.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  eapply meow_locations_delete__ordinary_transitions with (shift:=0); try eassumption.
  - lia.
  - left. auto.
  - intros t j Ht Hj. destruct (Z.eqb t s); simpl; replace (j+0) with j by lia; reflexivity.
Qed.
Lemma meow_append_locations__ordinary_transitions :
  forall n k tb sz lc s c sz' tb' lc',
  0 <= n <= 300 -> 1 <= s <= n -> 1 <= c <= k ->
  k < Zlength lc -> Zlength sz = 301 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> Znth c lc 0 = 0 -> Znth s sz 0 < 3 ->
  MeowPushUpdate s c sz tb lc sz' tb' lc' ->
  sz'=replace_Znth s (Znth s sz 0+1) sz /\
  tb'=replace_Znth s (replace_Znth (Znth s sz 0) c (Znth s tb [])) tb /\
  lc'=replace_Znth c s lc /\ MeowLocations n k tb' sz' lc'.
Proof.
  intros n k tb sz lc s c sz' tb' lc' Hn Hs Hc Hl Hlen Hrows Hloc Habs Hcap Hup.
  destruct Hup as [[Hpos [Htop _]]|[_ [-> [-> ->]]]].
  - destruct Hloc as [_ [_ [Hlive _]]].
    destruct (Hlive s (Znth s sz 0-1) Hs ltac:(lia)) as [_ Hwhere].
    rewrite Htop, Habs in Hwhere. lia.
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    apply meow_locations_fresh__ordinary_transitions; assumption.
Qed.
Lemma meow_bottom_locations__ordinary_transitions :
  forall n k tb sz lc s sp c sz' tb' lc',
  0 <= n <= 300 -> 1 <= s <= n -> 1 <= sp <= n -> s<>sp -> 1 <= c <= k ->
  k < Zlength lc -> Zlength sz = 301 ->
  MeowLocations n k tb sz lc ->
  Znth sp sz 0 = 0 -> 1 <= Znth s sz 0 -> Znth 0 (Znth s tb []) 0 = c ->
  MeowBottomUpdate s sp c sz tb lc sz' tb' lc' ->
  MeowLocations n k tb' sz' lc'.
Proof.
  intros n k tb sz lc s sp c sz' tb' lc' Hn Hs Hsp Hsps Hc Hl Hlen
    Hloc Hempty Hpos Hbottom [-> [-> Hcells]].
  eapply meow_locations_delete__ordinary_transitions with (shift:=1); try eassumption.
  - right. auto.
  - intros t j Ht Hj.
    pose proof Hloc as [_ [Hsz _]].
    destruct (Z.eq_dec t sp) as [->|Htsp].
    + rewrite Znth_replace_Znth_Diff in Hj by lia. lia.
    + assert (Hj3:0 <= j < 3).
      { destruct (Z.eq_dec t s) as [->|Hts].
        - rewrite Znth_replace_Znth_Same in Hj by lia. specialize (Hsz s Hs). lia.
        - rewrite Znth_replace_Znth_Diff in Hj by lia. specialize (Hsz t Ht). lia. }
      rewrite Hcells by lia. rewrite (proj2 (Z.eqb_neq _ _) Htsp). simpl.
      destruct (Z.eq_dec t s) as [->|Hts].
      * rewrite Z.eqb_refl. rewrite Znth_replace_Znth_Same in Hj by lia.
        rewrite (proj2 (Z.ltb_lt _ _) (proj2 Hj)). simpl. reflexivity.
      * rewrite (proj2 (Z.eqb_neq _ _) Hts). simpl.
        replace (j+0) with j by lia. reflexivity.
Qed.
Lemma meow_buffer_capacity__ordinary_transitions :
  forall n k tb sz lc cnt i m,
  0 <= n -> n+1 <= Zlength sz -> MeowLocations n k tb sz lc ->
  i < m -> m <= 2000000 ->
  2*cnt+ListLib.sum (sublist 1 (n+1) sz) <= 3*i ->
  cnt+2 <= 3000000.
Proof.
  intros n k tb sz lc cnt i m Hn Hlen Hloc Hi Hm Hpotential.
  pose proof (meow_sum_active_nonnegative__ordinary_transitions n k tb sz lc Hn Hlen Hloc).
  lia.
Qed.
Lemma meow_board_pointwise__ordinary_transitions :
  forall n tb sz tb' sz' s pile,
  0 <= n -> 1 <= s <= n ->
  (forall t, 0 <= t <= n ->
    sublist 0 (Znth t sz' 0) (Znth t tb' []) =
      if Z.eqb t s then pile else sublist 0 (Znth t sz 0) (Znth t tb [])) ->
  MeowBoard tb' sz' n = replace_Znth s pile (MeowBoard tb sz n).
Proof.
  intros n tb sz tb' sz' s pile Hn Hs Hrows.
  apply (proj2 (list_eq_ext _ _ [])); split.
  - rewrite Zlength_replace_Znth, !meow_board_length__ordinary_transitions by lia.
    reflexivity.
  - intros t Ht. rewrite meow_board_length__ordinary_transitions in Ht by lia.
    rewrite meow_board_read__ordinary_transitions, Hrows by lia.
    destruct (Z.eq_dec t s) as [->|Hts].
    + rewrite Z.eqb_refl, Znth_replace_Znth_Same by
        (rewrite meow_board_length__ordinary_transitions by lia; lia). reflexivity.
    + rewrite (proj2 (Z.eqb_neq _ _) Hts), Znth_replace_Znth_Diff by
        (try rewrite meow_board_length__ordinary_transitions by lia; lia).
      rewrite meow_board_read__ordinary_transitions by lia. reflexivity.
Qed.
Lemma meow_push_prefix_pop__ordinary_transitions :
  forall row len c,
  0 < len <= Zlength row -> Znth (len-1) row 0 = c ->
  MeowPush (sublist 0 len row) c = sublist 0 (len-1) row.
Proof.
  intros row len c Hlen Htop. unfold MeowPush.
  rewrite Zlength_sublist by lia. replace (len-0) with len by lia.
  rewrite (proj2 (Z.eqb_neq len 0) ltac:(lia)).
  rewrite Znth_sublist by lia. replace (len-1+0) with (len-1) by lia.
  rewrite Htop, Z.eqb_refl. apply Zsublist_Zsublist00. lia.
Qed.
Lemma meow_push_prefix_fresh__ordinary_transitions :
  forall row len c,
  0 <= len < Zlength row ->
  (len=0 \/ Znth (len-1) row 0 <> c) ->
  MeowPush (sublist 0 len row) c = sublist 0 (len+1) (replace_Znth len c row).
Proof.
  intros row len c Hlen Htop.
  rewrite (meow_log_append__ordinary_transitions Z 0 row len c Hlen).
  unfold MeowPush. rewrite Zlength_sublist by lia. replace (len-0) with len by lia.
  destruct (Z.eq_dec len 0) as [->|Hnz].
  - simpl. reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) Hnz), Znth_sublist by lia.
    replace (len-1+0) with (len-1) by lia.
    assert (Hneq:Znth (len-1) row 0<>c) by tauto.
    rewrite (proj2 (Z.eqb_neq _ _) Hneq). reflexivity.
Qed.
Lemma meow_pop_board__ordinary_transitions :
  forall n tb sz s c,
  0 <= n <= 300 -> 1 <= s <= n -> Zlength sz=301 -> MeowRows tb 301 3 ->
  0 < Znth s sz 0 <= 3 -> Znth (Znth s sz 0-1) (Znth s tb []) 0 = c ->
  MeowBoard tb (replace_Znth s (Znth s sz 0-1) sz) n =
    replace_Znth s (MeowPush (Znth s (MeowBoard tb sz n) []) c) (MeowBoard tb sz n).
Proof.
  intros n tb sz s c Hn Hs Hlen [Htb Hrows] Hsize Htop.
  rewrite meow_board_read__ordinary_transitions by lia.
  apply meow_board_pointwise__ordinary_transitions; try lia.
  intros t Ht. destruct (Z.eq_dec t s) as [->|Hts].
  - rewrite Znth_replace_Znth_Same by lia. rewrite Z.eqb_refl.
    symmetry. apply meow_push_prefix_pop__ordinary_transitions; [rewrite Hrows by lia; lia|exact Htop].
  - rewrite Znth_replace_Znth_Diff by lia.
    rewrite (proj2 (Z.eqb_neq _ _) Hts). reflexivity.
Qed.
Lemma meow_append_board__ordinary_transitions :
  forall n k tb sz lc s c,
  0 <= n <= 300 -> 1 <= s <= n -> Zlength sz=301 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> 1 <= c <= k -> Znth c lc 0=0 -> Znth s sz 0<3 ->
  MeowBoard (replace_Znth s (replace_Znth (Znth s sz 0) c (Znth s tb [])) tb)
    (replace_Znth s (Znth s sz 0+1) sz) n =
    replace_Znth s (MeowPush (Znth s (MeowBoard tb sz n) []) c) (MeowBoard tb sz n).
Proof.
  intros n k tb sz lc s c Hn Hs Hlen [Htb Hrows] Hloc Hc Habs Hcap.
  destruct Hloc as [_ [Hsz [Hlive _]]]. pose proof (Hsz s Hs) as Hsize.
  rewrite meow_board_read__ordinary_transitions by lia.
  apply meow_board_pointwise__ordinary_transitions; try lia.
  intros t Ht. destruct (Z.eq_dec t s) as [->|Hts].
  - rewrite !Znth_replace_Znth_Same by lia. rewrite Z.eqb_refl.
    symmetry. apply meow_push_prefix_fresh__ordinary_transitions.
    + rewrite Hrows by lia. lia.
    + destruct (Z.eq_dec (Znth s sz 0) 0) as [Hz|Hnz]; [auto|right].
      intros E. destruct (Hlive s (Znth s sz 0-1) Hs ltac:(lia)) as [_ Hwhere].
      rewrite E, Habs in Hwhere. lia.
  - rewrite !Znth_replace_Znth_Diff by lia.
    rewrite (proj2 (Z.eqb_neq _ _) Hts). reflexivity.
Qed.
Lemma meow_head_flag__ordinary_transitions :
  forall pv nx av h,
  MeowAvailable 300 pv nx av h -> h<>0 -> Znth h av 0=1.
Proof.
  intros pv nx av h [chain [_ [Hrange [Hhead [Hflags _]]]]] Hnz.
  destruct chain as [|x xs].
  - change (h=0) in Hhead. contradiction.
  - change (h=x) in Hhead. subst h. inversion Hrange as [|? ? Hx _]; subst.
    apply (proj2 (proj2 (Hflags x Hx))). simpl. auto.
Qed.
Lemma meow_next_current__ordinary_transitions :
  forall deck i k nc c,
  0 <= i < Zlength deck -> 1 <= c <= k -> Znth i deck 0=c ->
  MeowNextTable deck i k nc -> Znth c nc 0=i.
Proof.
  intros deck i k nc c Hi Hc Hcard Hnext.
  destruct (Hnext c Hc) as [[Hlo Hhi] [Hfound Hbefore]].
  destruct (Z.eq_dec (Znth c nc 0) i); [assumption|].
  specialize (Hbefore i ltac:(lia)). contradiction.
Qed.
Lemma meow_bottom_event__ordinary_transitions :
  forall deck i n k tb sz lc sp nc c s,
  0 <= i < Zlength deck -> 1 <= c <= k -> Znth i deck 0=c ->
  1 <= s <= n -> 1 <= sp <= n -> Znth c lc 0=s ->
  MeowLocations n k tb sz lc -> MeowPackages n tb sz sp nc ->
  MeowNextTable deck i k nc ->
  Znth (Znth s sz 0-1) (Znth s tb []) 0<>c ->
  Znth sp sz 0=0 /\ s<>sp /\ 2 <= Znth s sz 0 <= 3 /\ Znth 0 (Znth s tb []) 0=c.
Proof.
  intros deck i n k tb sz lc sp nc c s Hi Hc Hcard Hs Hsp Hwhere
    Hlocations Hpackages Hnext Htop.
  pose proof (meow_next_current__ordinary_transitions deck i k nc c Hi Hc Hcard Hnext) as Hnow.
  destruct Hlocations as [Hz [Hsz [Hlive Hloc]]].
  assert (Hlower:forall t j, 1 <= t <= n -> 0 <= j < Znth t sz 0 ->
    i <= Znth (Znth j (Znth t tb []) 0) nc 0).
  { intros t j Ht Hj. destruct (Hlive t j Ht Hj) as [Hcol _].
    exact (proj1 (proj1 (Hnext _ Hcol))). }
  destruct (Hloc c Hc) as [[Ha _]|[u [j [Hu [Hj [Hcol [Hlc Huniq]]]]]]]; [lia|].
  replace u with s in * by lia.
  assert (Hjtop:j<>Znth s sz 0-1) by (intro E; apply Htop; rewrite <- E; exact Hcol).
  pose proof (Hsz s Hs) as Hsize.
  destruct Hpackages as [[Hempty Hordinary]|[[Hempty [tr [Htr [Htrsp [Htrsize
    [Hordinary [Hdl1 [Hdl2 Hother]]]]]]]]|[HspSize [Hordinary [Hother Hsptop]]]]].
  - assert (Hsne:s<>sp) by (intro E; rewrite E in Hj; lia).
    pose proof (Hordinary s Hs Hsne).
    assert (j=0) by lia. subst j. repeat split; try assumption; lia.
  - assert (Hsne:s<>sp) by (intro E; rewrite E in Hj; lia).
    destruct (Z.eq_dec s tr) as [->|Hstr].
    + assert (j=0 \/ j=1) by lia.
      destruct H as [-> | ->].
      * repeat split; try assumption; lia.
      * rewrite Hcol, Hnow in Hdl1. pose proof (Hlower tr 0 Htr ltac:(lia)). lia.
    + pose proof (Hordinary s Hs Hsne Hstr).
      assert (j=0) by lia. subst j. repeat split; try assumption; lia.
  - exfalso. destruct (Z.eq_dec s sp) as [->|Hsne].
    + assert (Znth sp sz 0=2 /\ j=0) by lia.
      destruct H as [Htwo ->]. specialize (Hsptop Htwo).
      rewrite Hcol, Hnow in Hsptop. pose proof (Hlower sp 1 Hsp ltac:(lia)). lia.
    + pose proof (Hordinary s Hs Hsne).
      assert (j=0) by lia. subst j.
      specialize (Hother s Hs Hsne ltac:(lia)). rewrite Hcol, Hnow in Hother.
      pose proof (Hlower sp 0 Hsp ltac:(lia)). lia.
Qed.
Lemma meow_live_next_unchanged__ordinary_transitions :
  forall n k tb sz lc nc c value,
  MeowLocations n k tb sz lc -> 1 <= c <= k -> Znth c lc 0=0 -> k<Zlength nc ->
  forall t j, 1 <= t <= n -> 0 <= j < Znth t sz 0 ->
  Znth (Znth j (Znth t tb []) 0) (replace_Znth c value nc) 0 =
  Znth (Znth j (Znth t tb []) 0) nc 0.
Proof.
  intros n k tb sz lc nc c value [_ [_ [Hlive _]]] Hc Habs Hlen t j Ht Hj.
  destruct (Hlive t j Ht Hj) as [Hcolor Hwhere].
  assert (Hneq:c<>Znth j (Znth t tb []) 0).
  { intro E. rewrite <- E, Habs in Hwhere. lia. }
  rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma meow_packages_pop__ordinary_transitions :
  forall deck i n k tb sz lc sp nc c s value sz' tb' lc',
  0 <= n <= 300 -> 1 <= s <= n -> 1 <= sp <= n -> 1 <= c <= k ->
  k < Zlength lc -> k < Zlength nc -> Zlength sz=301 ->
  0 <= i < Zlength deck -> Znth i deck 0=c ->
  MeowLocations n k tb sz lc -> MeowPackages n tb sz sp nc ->
  MeowNextTable deck i k nc ->
  0 < Znth s sz 0 -> Znth (Znth s sz 0-1) (Znth s tb []) 0=c ->
  MeowPushUpdate s c sz tb lc sz' tb' lc' ->
  MeowPackages n tb' sz' sp (replace_Znth c value nc).
Proof.
  intros deck i n k tb sz lc sp nc c s value sz' tb' lc'
    Hn Hs Hsp Hc Hlc Hnc Hlen Hi Hcard Hloc Hpack Hnext Hpos Htop Hup.
  destruct (meow_pop_locations__ordinary_transitions n k tb sz lc s c sz' tb' lc'
    Hn Hs Hc Hlc Hlen Hloc Hpos Htop Hup) as [Hsz' [Htb' [Hlc' Hloc']]].
  subst sz' tb' lc'.
  assert (Hnext':forall t j, 1 <= t <= n ->
    0 <= j < Znth t (replace_Znth s (Znth s sz 0-1) sz) 0 ->
    Znth (Znth j (Znth t tb []) 0) (replace_Znth c value nc) 0 =
    Znth (Znth j (Znth t tb []) 0) nc 0).
  { eapply meow_live_next_unchanged__ordinary_transitions; eauto.
    rewrite Znth_replace_Znth_Same by lia. reflexivity. }
  pose proof (meow_next_current__ordinary_transitions deck i k nc c Hi Hc Hcard Hnext) as Hnow.
  destruct Hloc as [_ [Hsizes [Hlive _]]]. pose proof (Hsizes s Hs) as Hsize.
  assert (Hlower:forall t j, 1 <= t <= n -> 0 <= j < Znth t sz 0 ->
    i <= Znth (Znth j (Znth t tb []) 0) nc 0).
  { intros t j Ht Hj. destruct (Hlive t j Ht Hj) as [Hcol _].
    exact (proj1 (proj1 (Hnext _ Hcol))). }
  assert (Hle:forall t, 1 <= t <= n ->
    Znth t (replace_Znth s (Znth s sz 0-1) sz) 0 <= Znth t sz 0).
  { intros t Ht. destruct (Z.eq_dec t s) as [->|Hts].
    - rewrite Znth_replace_Znth_Same by lia. lia.
    - rewrite Znth_replace_Znth_Diff by lia. lia. }
  assert (Hsame:forall t, 1 <= t <= n -> t<>s ->
    Znth t (replace_Znth s (Znth s sz 0-1) sz) 0=Znth t sz 0).
  { intros t Ht Hts. apply Znth_replace_Znth_Diff; lia. }
  assert (Htarget:Znth s (replace_Znth s (Znth s sz 0-1) sz) 0=Znth s sz 0-1).
  { apply Znth_replace_Znth_Same. lia. }
  destruct Hpack as [[Hempty Hordinary]|[[Hempty [tr [Htr [Htrsp [Htrsize
    [Hordinary [Hdl1 [Hdl2 Hother]]]]]]]]|[HspSize [Hordinary [Hother Hsptop]]]]].
  - left. assert (Hsne:s<>sp) by (intro E; subst s; lia).
    split; [rewrite Hsame by lia; exact Hempty|].
    intros t Ht Htsp. specialize (Hordinary t Ht Htsp). specialize (Hle t Ht). lia.
  - assert (Hsne:s<>sp) by (intro E; subst s; lia).
    assert (Hstr:s<>tr).
    { intro E. subst s. rewrite Htrsize in Htop. change (Znth 2 (Znth tr tb []) 0=c) in Htop.
      rewrite Htop, Hnow in Hdl2. pose proof (Hlower tr 0 Htr ltac:(lia)). lia. }
    assert (Htwo:Znth s sz 0=2).
    { pose proof (Hordinary s Hs Hsne Hstr) as Hbound.
      destruct (Z.eq_dec (Znth s sz 0) 1) as [Hone|Hnot]; [|lia].
      rewrite Hone in Htop. change (Znth 0 (Znth s tb []) 0=c) in Htop.
      specialize (Hother s Hs Hstr ltac:(lia)). rewrite Htop, Hnow in Hother.
      pose proof (Hlower tr 0 Htr ltac:(lia)). lia. }
    assert (Htrnew:Znth tr (replace_Znth s (Znth s sz 0-1) sz) 0=3)
      by (rewrite Hsame by lia; exact Htrsize).
    right. left. split; [rewrite Hsame by lia; exact Hempty|].
    exists tr. split; [exact Htr|]. split; [exact Htrsp|]. split; [exact Htrnew|]. split.
    + intros t Ht Htsp Httr. destruct (Z.eq_dec t s) as [->|Hts].
      * rewrite Htarget, Htwo. lia.
      * rewrite Hsame by lia. apply Hordinary; assumption.
    + split.
      * rewrite (Hnext' tr 0 Htr ltac:(lia)), (Hnext' tr 1 Htr ltac:(lia)). exact Hdl1.
      * split.
        -- rewrite (Hnext' tr 0 Htr ltac:(lia)), (Hnext' tr 2 Htr ltac:(lia)). exact Hdl2.
        -- intros t Ht Httr Hnonempty.
           rewrite (Hnext' tr 0 Htr ltac:(lia)), (Hnext' t 0 Ht ltac:(lia)).
           apply Hother; try assumption. specialize (Hle t Ht). lia.
  - destruct (Z.eq_dec s sp) as [->|Hsne].
    + destruct (Z.eq_dec (Znth sp sz 0) 1) as [Hone|Hnot].
      * left. split; [rewrite Htarget, Hone; lia|].
        intros t Ht Htsp. rewrite Hsame by lia. specialize (Hordinary t Ht Htsp). lia.
      * assert (Htwo:Znth sp sz 0=2) by lia.
        assert (Hspnew:Znth sp (replace_Znth sp (Znth sp sz 0-1) sz) 0=1)
          by (rewrite Htarget, Htwo; lia).
        right. right. split; [lia|]. split.
        -- intros t Ht Htsp. rewrite Hsame by lia. apply Hordinary; assumption.
        -- split.
           ++ intros t Ht Htsp Hnonempty.
              rewrite (Hnext' sp 0 Hsp ltac:(lia)), (Hnext' t 0 Ht ltac:(lia)).
              apply Hother; try assumption. rewrite <- Hsame by lia. exact Hnonempty.
           ++ intros E. lia.
    + assert (Htwo:Znth s sz 0=2).
      { pose proof (Hordinary s Hs Hsne) as Hbound.
        destruct (Z.eq_dec (Znth s sz 0) 1) as [Hone|Hnot]; [|lia].
        rewrite Hone in Htop. change (Znth 0 (Znth s tb []) 0=c) in Htop.
        specialize (Hother s Hs Hsne ltac:(lia)). rewrite Htop, Hnow in Hother.
        pose proof (Hlower sp 0 Hsp ltac:(lia)). lia. }
      assert (Hspnew:Znth sp (replace_Znth s (Znth s sz 0-1) sz) 0=Znth sp sz 0)
        by (apply Hsame; lia).
      right. right. split; [lia|]. split.
      * intros t Ht Htsp. destruct (Z.eq_dec t s) as [->|Hts].
        -- rewrite Htarget, Htwo. lia.
        -- rewrite Hsame by lia. apply Hordinary; assumption.
      * split.
        -- intros t Ht Htsp Hnonempty.
           rewrite (Hnext' sp 0 Hsp ltac:(lia)), (Hnext' t 0 Ht ltac:(lia)).
           apply Hother; try assumption. specialize (Hle t Ht). lia.
        -- intro HtwoSp.
           rewrite (Hnext' sp 1 Hsp ltac:(lia)), (Hnext' sp 0 Hsp ltac:(lia)).
           apply Hsptop. lia.
Qed.
Lemma meow_fresh_old_read__ordinary_transitions :
  forall n k tb sz lc s c,
  0 <= n <= 300 -> 1 <= s <= n -> Zlength sz=301 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> 1 <= c <= k -> Znth c lc 0=0 -> Znth s sz 0<3 ->
  forall t j, 1 <= t <= n -> 0 <= j < Znth t sz 0 ->
  Znth j (Znth t (replace_Znth s (replace_Znth (Znth s sz 0) c (Znth s tb [])) tb) []) 0 =
    Znth j (Znth t tb []) 0.
Proof.
  intros n k tb sz lc s c Hn Hs Hlen Hrows Hloc Hc Habs Hcap t j Ht Hj.
  assert (Hj':0 <= j < Znth t (replace_Znth s (Znth s sz 0+1) sz) 0).
  { destruct (Z.eq_dec t s) as [->|Hts].
    - rewrite Znth_replace_Znth_Same by lia. lia.
    - rewrite Znth_replace_Znth_Diff by lia. exact Hj. }
  destruct (meow_fresh_cells__ordinary_transitions n k tb sz lc s c Hn Hs Hlen
    Hrows Hloc Hc Habs Hcap t j Ht Hj') as [[-> [E _]]|[_ [E _]]]; [lia|exact E].
Qed.
Lemma meow_packages_append__ordinary_transitions :
  forall n k tb sz lc sp nc c s value sz' tb' lc',
  0 <= n <= 300 -> 1 <= s <= n -> 1 <= sp <= n -> s<>sp ->
  1 <= c <= k -> k < Zlength lc -> k < Zlength nc -> Zlength sz=301 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> MeowPackages n tb sz sp nc ->
  Znth c lc 0=0 -> Znth s sz 0<2 -> MeowPushUpdate s c sz tb lc sz' tb' lc' ->
  MeowPackages n tb' sz' sp (replace_Znth c value nc).
Proof.
  intros n k tb sz lc sp nc c s value sz' tb' lc'
    Hn Hs Hsp Hsps Hc Hlc Hnc Hlen Hrows Hloc Hpack Habs Hcap Hup.
  destruct (meow_append_locations__ordinary_transitions n k tb sz lc s c sz' tb' lc'
    Hn Hs Hc Hlc Hlen Hrows Hloc Habs ltac:(lia) Hup)
    as [Hsz' [Htb' [Hlc' Hloc']]]. subst sz' tb' lc'.
  set (newtb:=replace_Znth s (replace_Znth (Znth s sz 0) c (Znth s tb [])) tb).
  set (newsz:=replace_Znth s (Znth s sz 0+1) sz).
  assert (Hdead:forall t j, 1 <= t <= n -> 0 <= j < Znth t sz 0 ->
    Znth (Znth j (Znth t newtb []) 0) (replace_Znth c value nc) 0 =
    Znth (Znth j (Znth t tb []) 0) nc 0).
  { intros t j Ht Hj. unfold newtb.
    rewrite (meow_fresh_old_read__ordinary_transitions n k tb sz lc s c Hn Hs Hlen
      Hrows Hloc Hc Habs ltac:(lia) t j Ht Hj).
    eapply meow_live_next_unchanged__ordinary_transitions; eauto. }
  assert (Hsame:forall t, 1 <= t <= n -> t<>s -> Znth t newsz 0=Znth t sz 0).
  { intros t Ht Hts. unfold newsz. apply Znth_replace_Znth_Diff; lia. }
  assert (Htarget:Znth s newsz 0=Znth s sz 0+1).
  { unfold newsz. apply Znth_replace_Znth_Same. lia. }
  destruct Hpack as [[Hempty Hordinary]|[[Hempty [tr [Htr [Htrsp [Htrsize
    [Hordinary [Hdl1 [Hdl2 Hother]]]]]]]]|[HspSize [Hordinary [Hother Hsptop]]]]].
  - left. split; [rewrite Hsame by lia; exact Hempty|].
    intros t Ht Htsp. destruct (Z.eq_dec t s) as [->|Hts].
    + rewrite Htarget. lia.
    + rewrite Hsame by lia. apply Hordinary; assumption.
  - assert (Hstr:s<>tr) by (intro E; subst s; lia).
    assert (Hone:Znth s sz 0=1) by (pose proof (Hordinary s Hs Hsps Hstr); lia).
    right. left. split; [rewrite Hsame by lia; exact Hempty|].
    exists tr. split; [exact Htr|]. split; [exact Htrsp|]. split.
    + rewrite Hsame by lia. exact Htrsize.
    + split.
      * intros t Ht Htsp Httr. destruct (Z.eq_dec t s) as [->|Hts].
        -- rewrite Htarget, Hone. lia.
        -- rewrite Hsame by lia. apply Hordinary; assumption.
      * split.
        -- rewrite (Hdead tr 0 Htr ltac:(lia)), (Hdead tr 1 Htr ltac:(lia)). exact Hdl1.
        -- split.
           ++ rewrite (Hdead tr 0 Htr ltac:(lia)), (Hdead tr 2 Htr ltac:(lia)). exact Hdl2.
           ++ intros t Ht Httr Hnonempty.
              assert (Holdnonempty:1<=Znth t sz 0).
              { destruct (Z.eq_dec t s) as [->|Hts]; [lia|rewrite <- Hsame by lia; exact Hnonempty]. }
              rewrite (Hdead tr 0 Htr ltac:(lia)), (Hdead t 0 Ht ltac:(lia)).
              apply Hother; assumption.
  - assert (Hone:Znth s sz 0=1) by (pose proof (Hordinary s Hs Hsps); lia).
    assert (Hspnew:Znth sp newsz 0=Znth sp sz 0) by (apply Hsame; lia).
    right. right. split; [lia|]. split.
    + intros t Ht Htsp. destruct (Z.eq_dec t s) as [->|Hts].
      * rewrite Htarget, Hone. lia.
      * rewrite Hsame by lia. apply Hordinary; assumption.
    + split.
      * intros t Ht Htsp Hnonempty.
        assert (Holdnonempty:1<=Znth t sz 0).
        { destruct (Z.eq_dec t s) as [->|Hts]; [lia|rewrite <- Hsame by lia; exact Hnonempty]. }
        rewrite (Hdead sp 0 Hsp ltac:(lia)), (Hdead t 0 Ht ltac:(lia)).
        apply Hother; assumption.
      * intro Htwo. rewrite (Hdead sp 1 Hsp ltac:(lia)), (Hdead sp 0 Hsp ltac:(lia)).
        apply Hsptop. lia.
Qed.
Lemma meow_packages_bottom__ordinary_transitions :
  forall deck i n k tb sz lc sp nc c s sz' tb' lc' next',
  0 <= n <= 300 -> 1 <= s <= n -> 1 <= sp <= n -> 1 <= c <= k -> Zlength sz=301 ->
  0 <= i < Zlength deck -> Znth i deck 0=c -> Znth c lc 0=s ->
  MeowLocations n k tb sz lc -> MeowPackages n tb sz sp nc ->
  MeowNextTable deck i k nc -> Znth (Znth s sz 0-1) (Znth s tb []) 0<>c ->
  MeowBottomUpdate s sp c sz tb lc sz' tb' lc' -> MeowPackages n tb' sz' sp next'.
Proof.
  intros deck i n k tb sz lc sp nc c s sz' tb' lc' next'
    Hn Hs Hsp Hc Hlen Hi Hcard Hwhere Hloc Hpack Hnext HnotTop Hup.
  destruct (meow_bottom_event__ordinary_transitions deck i n k tb sz lc sp nc c s
    Hi Hc Hcard Hs Hsp Hwhere Hloc Hpack Hnext HnotTop)
    as [Hempty [Hsps [Hsize Hbottom]]].
  destruct Hup as [Hsz' _]. subst sz'. left. split.
  - rewrite Znth_replace_Znth_Diff by lia. exact Hempty.
  - pose proof (meow_next_current__ordinary_transitions deck i k nc c Hi Hc Hcard Hnext) as Hnow.
    destruct Hpack as [[_ Hordinary]|[[_ [tr [Htr [Htrsp [Htrsize
      [Hordinary [Hdl1 [Hdl2 Hother]]]]]]]]|[HspSize _]]]; [| |lia].
    + intros t Ht Htsp. destruct (Z.eq_dec t s) as [->|Hts].
      * rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hordinary; assumption.
    + assert (HsTr:s=tr).
      { destruct (Z.eq_dec s tr) as [Heq|Hneq]; [assumption|].
        specialize (Hother s Hs Hneq ltac:(lia)). rewrite Hbottom, Hnow in Hother.
        destruct Hloc as [_ [_ [Hlive _]]].
        destruct (Hlive tr 0 Htr ltac:(lia)) as [Hcolor _].
        pose proof (proj1 (proj1 (Hnext _ Hcolor))). lia. }
      subst tr. intros t Ht Htsp. destruct (Z.eq_dec t s) as [->|Hts].
      * rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia. specialize (Hordinary t Ht Htsp Hts). lia.
Qed.
Lemma meow_trace_push__ordinary_transitions :
  forall deck n log cnt i board s board',
  0 <= cnt < Zlength log -> 0 <= i < Zlength deck -> 1 <= s <= n ->
  Zlength board=n+1 ->
  MeowTrace deck n (sublist 0 cnt log) i board ->
  board'=replace_Znth s (MeowPush (Znth s board []) (Znth i deck 0)) board ->
  MeowTrace deck n
    (sublist 0 (cnt+1) (replace_Znth cnt [1;s;0] log)) (i+1) board'.
Proof.
  intros deck n log cnt i board s board' Hcnt Hi Hs Hlen Htrace ->.
  rewrite (meow_log_append__ordinary_transitions (list Z) [] log cnt [1;s;0] Hcnt).
  eapply meow_trace_extend__ordinary_transitions; [exact Htrace|].
  unfold MeowStep. split; [reflexivity|]. split; [exact Hlen|].
  left. split; [reflexivity|]. split; [exact Hi|]. split; [exact Hs|].
  split; reflexivity.
Qed.
Lemma meow_replace_overwrite__ordinary_transitions :
  forall (A:Type) (l:list A) i (a b:A),
  replace_Znth i a (replace_Znth i b l)=replace_Znth i a l.
Proof.
  intros A l i a b. unfold replace_Znth. generalize (Z.to_nat i).
  induction l; intros j; destruct j; simpl; try reflexivity. rewrite IHl. reflexivity.
Qed.
Lemma meow_bottom_board__ordinary_transitions :
  forall n k tb sz lc s sp c sz' tb' lc',
  0 <= n <= 300 -> 1 <= s <= n -> 1 <= sp <= n -> s<>sp -> Zlength sz=301 ->
  MeowRows tb 301 3 -> MeowRows tb' 301 3 -> MeowLocations n k tb sz lc ->
  Znth sp sz 0=0 -> 1 <= Znth s sz 0 ->
  MeowBottomUpdate s sp c sz tb lc sz' tb' lc' ->
  MeowBoard tb' sz' n =
    replace_Znth s (sublist 1 (Znth s sz 0) (Znth s tb [])) (MeowBoard tb sz n).
Proof.
  intros n k tb sz lc s sp c sz' tb' lc' Hn Hs Hsp Hsps Hlen
    [Htblen Hrows] [Htb'len Hrows'] [Hz [Hsizes _]] Hempty Hpos [-> [_ Hcells]].
  pose proof (Hsizes s Hs) as Hsize.
  apply meow_board_pointwise__ordinary_transitions; try lia.
  intros t Ht. destruct (Z.eq_dec t s) as [->|Hts].
  - rewrite Znth_replace_Znth_Same by lia. rewrite Z.eqb_refl.
    apply (proj2 (list_eq_ext _ _ 0)); split.
    + rewrite !Zlength_sublist by (rewrite ?Hrows, ?Hrows' by lia; lia). lia.
    + intros j Hj. rewrite Zlength_sublist in Hj by (rewrite Hrows' by lia; lia).
      rewrite !Znth_sublist by lia. replace (j+0) with j by lia.
      rewrite Hcells by lia. rewrite (proj2 (Z.eqb_neq _ _) Hsps), Z.eqb_refl. simpl.
      rewrite (proj2 (Z.ltb_lt j (Znth s sz 0-1)) ltac:(lia)). reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. rewrite (proj2 (Z.eqb_neq _ _) Hts).
    destruct (Z.eq_dec t sp) as [->|Htsp].
    + rewrite Hempty. reflexivity.
    + assert (Htsize:0 <= Znth t sz 0 <= 3).
      { destruct (Z.eq_dec t 0) as [->|Ht0]; [rewrite Hz; lia|apply Hsizes; lia]. }
      apply (proj2 (list_eq_ext _ _ 0)); split.
      * rewrite !Zlength_sublist by (rewrite ?Hrows, ?Hrows' by lia; lia). reflexivity.
      * intros j Hj. rewrite Zlength_sublist in Hj by (rewrite Hrows' by lia; lia).
        rewrite !Znth_sublist by lia. replace (j+0) with j by lia.
        rewrite Hcells by lia. rewrite (proj2 (Z.eqb_neq _ _) Htsp),
          (proj2 (Z.eqb_neq _ _) Hts). reflexivity.
Qed.
Lemma meow_trace_bottom__ordinary_transitions :
  forall deck i n k tb sz lc sp c s sz' tb' lc' log cnt,
  0 <= n <= 300 -> 1 <= s <= n -> 1 <= sp <= n -> s<>sp -> Zlength sz=301 ->
  MeowRows tb 301 3 -> MeowRows tb' 301 3 -> MeowLocations n k tb sz lc ->
  0 <= i < Zlength deck -> Znth i deck 0=c ->
  Znth sp sz 0=0 -> 1 <= Znth s sz 0 -> Znth 0 (Znth s tb []) 0=c ->
  MeowBottomUpdate s sp c sz tb lc sz' tb' lc' ->
  0 <= cnt -> cnt+2<=Zlength log ->
  MeowTrace deck n (sublist 0 cnt log) i (MeowBoard tb sz n) ->
  MeowTrace deck n (sublist 0 (cnt+2)
    (replace_Znth (cnt+1) [2;s;sp] (replace_Znth cnt [1;sp;0] log)))
    (i+1) (MeowBoard tb' sz' n).
Proof.
  intros deck i n k tb sz lc sp c s sz' tb' lc' log cnt
    Hn Hs Hsp Hsps Hlen Hrows Hrows' Hloc Hi Hcard Hempty Hpos Hbottom Hup Hcnt Hcap Htrace.
  set (board:=MeowBoard tb sz n).
  set (middle:=replace_Znth sp [c] board).
  assert (Hboardlen:Zlength board=n+1) by (apply meow_board_length__ordinary_transitions; lia).
  assert (Hmiddlelen:Zlength middle=n+1) by (unfold middle; rewrite Zlength_replace_Znth; exact Hboardlen).
  assert (Hspile:Znth sp board []=[]).
  { unfold board. rewrite meow_board_read__ordinary_transitions by lia. rewrite Hempty. reflexivity. }
  assert (HspIdentity:replace_Znth sp [] board=board).
  { rewrite <- Hspile at 1. apply replace_Znth_Znth. }
  assert (Hpush:MeowStep deck n [1;sp;0] i board (i+1) middle).
  { unfold MeowStep. split; [reflexivity|]. split; [exact Hboardlen|]. left.
    split; [reflexivity|]. split; [exact Hi|]. split; [exact Hsp|]. split; [reflexivity|].
    change (middle=replace_Znth sp (MeowPush (Znth sp board []) (Znth i deck 0)) board).
    unfold middle. rewrite Hspile, Hcard. reflexivity. }
  assert (HsRead:Znth s middle []=sublist 0 (Znth s sz 0) (Znth s tb [])).
  { unfold middle. rewrite Znth_replace_Znth_Diff by lia.
    unfold board. apply meow_board_read__ordinary_transitions. lia. }
  assert (HspRead:Znth sp middle []=[c]).
  { unfold middle. apply Znth_replace_Znth_Same. lia. }
  pose proof Hloc as [_ [Hsizes _]]. pose proof (Hsizes s Hs) as Hsize.
  pose proof (proj2 Hrows s ltac:(lia)) as Hwidth.
  assert (Hpop:MeowStep deck n [2;s;sp] (i+1) middle (i+1) (MeowBoard tb' sz' n)).
  { unfold MeowStep. split; [reflexivity|]. split; [exact Hmiddlelen|]. right.
    split; [reflexivity|]. split; [exact Hs|]. split; [exact Hsp|]. split; [exact Hsps|].
    split; [reflexivity|]. change (MeowBoard tb' sz' n =
      if ((0 <? Zlength (Znth s middle [])) && (0 <? Zlength (Znth sp middle [])) &&
        Z.eqb (Znth 0 (Znth s middle []) 0) (Znth 0 (Znth sp middle []) 0))%bool
      then replace_Znth s (sublist 1 (Zlength (Znth s middle [])) (Znth s middle []))
        (replace_Znth sp (sublist 1 (Zlength (Znth sp middle [])) (Znth sp middle [])) middle)
      else middle).
    rewrite HsRead, HspRead. rewrite Zlength_sublist by lia.
    replace (Znth s sz 0-0) with (Znth s sz 0) by lia.
    rewrite Znth_sublist by lia. change (Znth (0+0) (Znth s tb []) 0) with (Znth 0 (Znth s tb []) 0).
    rewrite Hbottom. change (Zlength [c]) with 1.
    change (Znth 0 [c] 0) with c. rewrite Z.eqb_refl.
    change (0 <? 1) with true. rewrite (proj2 (Z.ltb_lt 0 (Znth s sz 0)) ltac:(lia)).
    cbn [andb].
    change (sublist 1 1 [c]) with (@nil Z).
    rewrite Zsublist_Zsublist0 by lia.
    unfold middle. rewrite meow_replace_overwrite__ordinary_transitions.
    rewrite HspIdentity.
    eapply meow_bottom_board__ordinary_transitions; eauto. }
  replace (cnt+2) with ((cnt+1)+1) by lia.
  rewrite (meow_log_append__ordinary_transitions (list Z) [] _ (cnt+1) [2;s;sp]) by
    (rewrite Zlength_replace_Znth; lia).
  rewrite (meow_log_append__ordinary_transitions (list Z) [] log cnt [1;sp;0]) by lia.
  eapply meow_trace_extend__ordinary_transitions; [|exact Hpop].
  eapply meow_trace_extend__ordinary_transitions; [exact Htrace|exact Hpush].
Qed.
Lemma meow_read_replace__exceptional_transitions {A : Type}
    (l : list A) i j v d :
  0 <= i < Zlength l -> 0 <= j < Zlength l ->
  Znth j (replace_Znth i v l) d =
    if Z.eq_dec j i then v else Znth j l d.
Proof.
  intros Hi Hj. destruct (Z.eq_dec j i) as [->|Hne].
  - apply Znth_replace_Znth_Same; assumption.
  - apply Znth_replace_Znth_Diff; auto.
Qed.
Lemma meow_available_head__exceptional_transitions n p x a h :
  0 <= n <= 300 -> MeowAvailable 300 p x a h ->
  (forall q, n < q <= 300 -> Znth q a 0 = 0) -> 0 <= h <= n.
Proof.
  intros Hn (chain & Hnd & Hf & Hhead & Hflags & Hlinks) Hz.
  destruct chain as [|v vs].
  - change (h = 0) in Hhead. lia.
  - rewrite Znth0_cons in Hhead. subst h.
    inversion Hf as [|v' vs' Hv Hvs]; subst.
    destruct (Hflags v Hv) as [_ Hmem].
    assert (Hone : Znth v a 0 = 1) by (apply Hmem; left; reflexivity).
    destruct (Z_le_gt_dec v n); [lia|].
    rewrite Hz in Hone by lia. lia.
Qed.
Lemma meow_sum_nonnegative__exceptional_transitions l :
  (forall j, 0 <= j < Zlength l -> 0 <= Znth j l 0) ->
  0 <= ListLib.sum l.
Proof.
  induction l as [|a l IH]; intros H.
  - reflexivity.
  - assert (Ha : 0 <= a).
    { specialize (H 0). rewrite Znth0_cons in H.
      pose proof (Zlength_nonneg l). rewrite Zlength_cons in H. apply H. lia. }
    assert (Ht : 0 <= ListLib.sum l).
    { apply IH. intros j Hj. specialize (H (j+1)).
      rewrite Znth_cons in H by lia.
      replace (j+1-1) with j in H by lia.
      rewrite Zlength_cons in H. apply H. lia. }
    simpl. lia.
Qed.
Lemma meow_active_nonnegative__exceptional_transitions n sz :
  0 <= n < Zlength sz ->
  (forall q, 1 <= q <= n -> 0 <= Znth q sz 0) ->
  0 <= ListLib.sum (sublist 1 (n+1) sz).
Proof.
  intros Hn Hb. apply meow_sum_nonnegative__exceptional_transitions.
  intros j Hj. rewrite Zlength_sublist in Hj by lia.
  rewrite Znth_sublist by lia. apply Hb. lia.
Qed.
Lemma meow_fresh_update__exceptional_transitions n k tb sz lc s c sz' tb' lc' :
  MeowLocations n k tb sz lc -> 1 <= s <= n -> 1 <= c <= k ->
  Znth c lc 0 = 0 ->
  MeowPushUpdate s c sz tb lc sz' tb' lc' ->
  sz' = replace_Znth s (Znth s sz 0 + 1) sz /\
  tb' = replace_Znth s (replace_Znth (Znth s sz 0) c (Znth s tb [])) tb /\
  lc' = replace_Znth c s lc.
Proof.
  intros (_ & Hb & Hlive & Hloc) Hs Hc Habs Hupd.
  destruct Hupd as [(Hpos & Htop & Hsz & Htb & Hlc)|(_ & Hsz & Htb & Hlc)].
  - destruct (Hlive s (Znth s sz 0 - 1) Hs ltac:(lia)) as [_ Heq].
    rewrite Htop, Habs in Heq. lia.
  - auto.
Qed.
Lemma meow_fresh_old_absent__exceptional_transitions n k tb sz lc c :
  MeowLocations n k tb sz lc -> 1 <= c <= k -> Znth c lc 0 = 0 ->
  forall s j, 1 <= s <= n -> 0 <= j < Znth s sz 0 ->
    Znth j (Znth s tb []) 0 <> c.
Proof.
  intros (_ & _ & Hl & _) Hc Hz s j Hs Hj Heq.
  destruct (Hl s j Hs Hj) as [_ Hloc]. rewrite Heq, Hz in Hloc. lia.
Qed.
Lemma meow_location_bounds__exceptional_transitions n k tb sz lc c :
  0 <= n -> MeowLocations n k tb sz lc -> 1 <= c <= k ->
  0 <= Znth c lc 0 <= n /\
  (Znth c lc 0 <> 0 -> 1 <= Znth (Znth c lc 0) sz 0 <= 3).
Proof.
  intros Hn (_ & Hb & Hl & Hc) Hrange.
  destruct (Hc c Hrange) as [(Hz & _)|(s & j & Hs & Hj & Heq & Hbind & Huniq)].
  - rewrite Hz. split; [lia|congruence].
  - rewrite Hbind. pose proof (Hb s Hs). split; [lia|intros;lia].
Qed.
Lemma meow_append_cell__exceptional_transitions tb sz s c q j :
  MeowRows tb 301 3 -> 0 <= s < 301 -> 0 <= q < 301 ->
  0 <= Znth s sz 0 < 3 -> 0 <= j < 3 ->
  Znth j (Znth q
    (replace_Znth s (replace_Znth (Znth s sz 0) c (Znth s tb [])) tb) []) 0 =
  if Z.eq_dec q s then
    if Z.eq_dec j (Znth s sz 0) then c else Znth j (Znth q tb []) 0
  else Znth j (Znth q tb []) 0.
Proof.
  intros [Ht Hr] Hs Hq Hsz Hj.
  rewrite meow_read_replace__exceptional_transitions by lia.
  destruct (Z.eq_dec q s) as [->|Hne]; [|reflexivity].
  pose proof (Hr s Hs) as Hwidth.
  rewrite meow_read_replace__exceptional_transitions by lia.
  reflexivity.
Qed.
Lemma meow_exceptional_locations_flags__exceptional_transitions
    n k tb sz lc s c sz' tb' lc' :
  1 <= n <= 300 -> 1 <= k <= 601 ->
  Zlength sz = 301 -> Zlength lc = 602 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> 1 <= s <= n -> 1 <= c <= k ->
  Znth c lc 0 = 0 -> Znth s sz 0 < 3 ->
  MeowPushUpdate s c sz tb lc sz' tb' lc' ->
  MeowLocations n k tb' sz' lc'.
Proof.
  intros Hn Hk Ls Ll Hrows Hloc Hs Hc Hzero Hcap Hupd.
  pose proof (meow_fresh_update__exceptional_transitions
    n k tb sz lc s c sz' tb' lc' Hloc Hs Hc Hzero Hupd) as (-> & -> & ->).
  pose proof (meow_fresh_old_absent__exceptional_transitions
    n k tb sz lc c Hloc Hc Hzero) as Habs.
  destruct Hloc as (H0 & Hb & Hl & Hcolor).
  pose proof (Hb s Hs) as Hsb.
  unfold MeowLocations.
  split.
  { rewrite Znth_replace_Znth_Diff by lia. exact H0. }
  split.
  { intros q Hq. rewrite meow_read_replace__exceptional_transitions by lia.
    destruct (Z.eq_dec q s); subst; [lia|apply Hb; assumption]. }
  split.
  { intros q j Hq Hj.
    rewrite meow_read_replace__exceptional_transitions in Hj by lia.
    pose proof (Hb q Hq) as Hqb.
    assert (Hj3 : 0 <= j < 3).
    { destruct (Z.eq_dec q s) as [->|Hne]; lia. }
    rewrite meow_append_cell__exceptional_transitions by (try assumption; lia).
    destruct (Z.eq_dec q s) as [->|Hne].
    - destruct (Z.eq_dec j (Znth s sz 0)) as [->|Hjn].
      + split; [exact Hc|rewrite Znth_replace_Znth_Same by lia; reflexivity].
      + assert (Hjold : 0 <= j < Znth s sz 0) by lia.
        destruct (Hl s j Hs Hjold) as [Hr Heq]. split; [exact Hr|].
        rewrite Znth_replace_Znth_Diff by
          (try lia; intro E; apply (Habs s j Hs Hjold); congruence).
        exact Heq.
    - destruct (Hl q j Hq Hj) as [Hr Heq]. split; [exact Hr|].
      rewrite Znth_replace_Znth_Diff by
        (try lia; intro E; apply (Habs q j Hq Hj); congruence).
      exact Heq. }
  intros a Ha.
  destruct (Z.eq_dec a c) as [->|Hac].
  - right. exists s, (Znth s sz 0).
    split; [exact Hs|].
    split; [rewrite Znth_replace_Znth_Same by lia; lia|].
    split.
    { rewrite meow_append_cell__exceptional_transitions by (try assumption; lia).
      destruct (Z.eq_dec s s); [|contradiction].
      destruct (Z.eq_dec (Znth s sz 0) (Znth s sz 0)); congruence. }
    split; [rewrite Znth_replace_Znth_Same by lia; reflexivity|].
    intros t h Ht Hh Heq.
      rewrite meow_read_replace__exceptional_transitions in Hh by lia.
      pose proof (Hb t Ht) as Htb.
      assert (Hh3 : 0 <= h < 3).
      { destruct (Z.eq_dec t s) as [->|Hne]; lia. }
      rewrite meow_append_cell__exceptional_transitions in Heq by (try assumption; lia).
      destruct (Z.eq_dec t s) as [->|Hts].
      * destruct (Z.eq_dec h (Znth s sz 0)); [auto|].
        exfalso. exact (Habs s h Hs ltac:(lia) Heq).
      * exfalso. exact (Habs t h Ht Hh Heq).
  - rewrite Znth_replace_Znth_Diff by lia.
    destruct (Hcolor a Ha) as [(Hz & Hnone)|(q & j & Hq & Hj & Heq & Hbind & Huniq)].
    + left. split; [exact Hz|]. intros t h Ht Hh Hmatch.
      rewrite meow_read_replace__exceptional_transitions in Hh by lia.
      pose proof (Hb t Ht) as Htb.
      assert (Hh3 : 0 <= h < 3).
      { destruct (Z.eq_dec t s) as [->|Hne]; lia. }
      rewrite meow_append_cell__exceptional_transitions in Hmatch by (try assumption; lia).
      destruct (Z.eq_dec t s) as [->|Hts].
      * destruct (Z.eq_dec h (Znth s sz 0)); [congruence|].
        exact (Hnone s h Hs ltac:(lia) Hmatch).
      * exact (Hnone t h Ht Hh Hmatch).
    + right. exists q,j.
      assert (Hnewj : 0 <= j < Znth q (replace_Znth s (Znth s sz 0+1) sz) 0).
      { rewrite meow_read_replace__exceptional_transitions by lia.
        destruct (Z.eq_dec q s); subst; lia. }
      assert (Hnewcell : Znth j
        (Znth q (replace_Znth s (replace_Znth (Znth s sz 0) c (Znth s tb [])) tb) []) 0 = a).
      { rewrite meow_append_cell__exceptional_transitions by (try assumption; pose proof (Hb q Hq); lia).
        destruct (Z.eq_dec q s) as [->|Hqs]; [|assumption].
        destruct (Z.eq_dec j (Znth s sz 0)); [lia|assumption]. }
      split; [exact Hq|]. split; [exact Hnewj|].
      split; [exact Hnewcell|]. split; [exact Hbind|].
      intros t h Ht Hh Hmatch.
      rewrite meow_read_replace__exceptional_transitions in Hh by lia.
      pose proof (Hb t Ht) as Htb.
      assert (Hh3 : 0 <= h < 3).
      { destruct (Z.eq_dec t s) as [->|Hne]; lia. }
      rewrite meow_append_cell__exceptional_transitions in Hmatch by (try assumption; lia).
      destruct (Z.eq_dec t s) as [->|Hts].
      * destruct (Z.eq_dec h (Znth s sz 0)); [congruence|].
        exact (Huniq s h Hs ltac:(lia) Hmatch).
      * exact (Huniq t h Ht Hh Hmatch).
Qed.
Lemma meow_prefix_record__exceptional_transitions {A : Type}
    (log : list A) count op (d : A) :
  0 <= count < Zlength log ->
  sublist 0 (count+1) (replace_Znth count op log) =
    sublist 0 count log ++ [op].
Proof.
  intros Hcnt. apply (proj2 (list_eq_ext _ _ d)).
  split.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    rewrite !Zlength_sublist by (try rewrite Zlength_replace_Znth; lia). lia.
  - intros j Hj.
    rewrite Zlength_sublist in Hj by (rewrite Zlength_replace_Znth; lia).
    rewrite Znth_sublist0 by lia.
    destruct (Z_lt_ge_dec j count) as [Hlt|Hge].
    + rewrite app_Znth1 by (rewrite Zlength_sublist; lia).
      rewrite Znth_sublist0 by lia.
      apply Znth_replace_Znth_Diff; lia.
    + assert (j = count) as -> by lia.
      rewrite Znth_replace_Znth_Same by lia.
      rewrite app_Znth2 by (rewrite Zlength_sublist; lia).
      rewrite Zlength_sublist by lia.
      replace (count-(count-0)) with 0 by lia. rewrite Znth0_cons. reflexivity.
Qed.
Lemma meow_trace_append__exceptional_transitions deck n ops pos board op pos' board' :
  MeowTrace deck n ops pos board ->
  MeowStep deck n op pos board pos' board' ->
  MeowTrace deck n (ops++[op]) pos' board'.
Proof.
  intros (ps & bs & Lp & Lb & Hp0 & Hb0 & Hpe & Hbe & Hsteps) Hstep.
  exists (ps++[pos']), (bs++[board']).
  pose proof (Zlength_nonneg ops) as Lop.
  split.
  { rewrite !Zlength_app, !Zlength_cons, !Zlength_nil. lia. }
  split.
  { rewrite !Zlength_app, !Zlength_cons, !Zlength_nil. lia. }
  split.
  { rewrite app_Znth1 by lia. exact Hp0. }
  split.
  { rewrite app_Znth1 by lia. exact Hb0. }
  split.
  { rewrite Zlength_app, Zlength_cons, Zlength_nil.
    rewrite app_Znth2 by lia.
    match goal with |- Znth ?idx _ _ = _ => replace idx with 0 by lia end.
    reflexivity. }
  split.
  { rewrite Zlength_app, Zlength_cons, Zlength_nil.
    rewrite app_Znth2 by lia.
    match goal with |- Znth ?idx _ _ = _ => replace idx with 0 by lia end.
    reflexivity. }
  intros t Ht. rewrite Zlength_app, Zlength_cons, Zlength_nil in Ht.
    destruct (Z_lt_ge_dec t (Zlength ops)) as [Hlt|Hge].
    + rewrite (app_Znth1 [] ops [op] t) by lia.
      rewrite (app_Znth1 0 ps [pos'] t) by lia.
      rewrite (app_Znth1 [] bs [board'] t) by lia.
      rewrite (app_Znth1 0 ps [pos'] (t+1)) by lia.
      rewrite (app_Znth1 [] bs [board'] (t+1)) by lia.
      apply Hsteps. lia.
    + assert (t = Zlength ops) as -> by lia.
      rewrite (app_Znth2 [] ops [op]) by lia.
      replace (Zlength ops-Zlength ops) with 0 by lia.
      rewrite Znth0_cons.
      rewrite (app_Znth1 0 ps [pos']) by lia.
      rewrite (app_Znth1 [] bs [board']) by lia.
      rewrite (app_Znth2 0 ps [pos']) by lia.
      rewrite (app_Znth2 [] bs [board']) by lia.
      replace (Zlength ops+1-Zlength ps) with 0 by lia.
      replace (Zlength ops+1-Zlength bs) with 0 by lia.
      rewrite !Znth0_cons, Hpe, Hbe. exact Hstep.
Qed.
Lemma meow_range_length__exceptional_transitions low num :
  Zlength (Zrange_aux low num) = Z.of_nat num.
Proof.
  revert low. induction num; intros low; simpl.
  - reflexivity.
  - rewrite Zlength_cons, IHnum. lia.
Qed.
Lemma meow_range_nth__exceptional_transitions num low i :
  0 <= i < Z.of_nat num -> Znth i (Zrange_aux low num) 0 = low+i.
Proof.
  revert low i. induction num; intros low i Hi; [lia|].
  simpl. destruct (Z.eq_dec i 0) as [->|Hne].
  - rewrite Znth0_cons. lia.
  - rewrite Znth_cons by lia. rewrite IHnum by lia. lia.
Qed.
Lemma meow_map_nth__exceptional_transitions {A B : Type}
    (f : A -> B) l da db i :
  0 <= i < Zlength l -> Znth i (map f l) db = f (Znth i l da).
Proof.
  intros Hi. unfold Znth.
  transitivity (nth (Z.to_nat i) (map f l) (f da)).
  - apply nth_indep. rewrite length_map. rewrite Zlength_correct in Hi. lia.
  - apply map_nth.
Qed.
Lemma meow_board_length__exceptional_transitions tb sz n :
  0 <= n -> Zlength (MeowBoard tb sz n) = n+1.
Proof.
  intros Hn. unfold MeowBoard. rewrite Zlength_correct, length_map.
  rewrite <- Zlength_correct. unfold Zrange.
  rewrite meow_range_length__exceptional_transitions. lia.
Qed.
Lemma meow_board_nth__exceptional_transitions tb sz n s :
  0 <= n -> 0 <= s <= n ->
  Znth s (MeowBoard tb sz n) [] = sublist 0 (Znth s sz 0) (Znth s tb []).
Proof.
  intros Hn Hs. unfold MeowBoard.
  rewrite (meow_map_nth__exceptional_transitions _ _ 0 []) by
    (unfold Zrange; rewrite meow_range_length__exceptional_transitions; lia).
  unfold Zrange. rewrite meow_range_nth__exceptional_transitions by lia.
  replace (0+s) with s by lia. reflexivity.
Qed.
Lemma meow_append_prefix__exceptional_transitions (row : list Z) count c :
  0 <= count < Zlength row ->
  sublist 0 (count+1) (replace_Znth count c row) =
    sublist 0 count row ++ [c].
Proof. apply (meow_prefix_record__exceptional_transitions row count c 0). Qed.
Lemma meow_push_fresh_prefix__exceptional_transitions row count c :
  0 <= count < Zlength row ->
  (forall j, 0 <= j < count -> Znth j row 0 <> c) ->
  MeowPush (sublist 0 count row) c =
    sublist 0 (count+1) (replace_Znth count c row).
Proof.
  intros Hcnt Hfresh. rewrite meow_append_prefix__exceptional_transitions by assumption.
  unfold MeowPush. rewrite Zlength_sublist by lia.
  destruct (Z.eqb (count-0) 0) eqn:Hz.
  - apply Z.eqb_eq in Hz. assert (count = 0) as -> by lia.
    change ([c] = sublist 0 0 row ++ [c]).
    unfold sublist. simpl. reflexivity.
  - assert (Hpos : 0 < count) by (apply Z.eqb_neq in Hz; lia).
    rewrite Znth_sublist0 by lia.
    destruct (Z.eqb (Znth (count-0-1) row 0) c) eqn:Hsame.
    + apply Z.eqb_eq in Hsame. exfalso.
      exact (Hfresh (count-0-1) ltac:(lia) Hsame).
    + reflexivity.
Qed.
Lemma meow_board_fresh_update__exceptional_transitions
    n k tb sz lc s c sz' tb' lc' :
  1 <= n <= 300 -> Zlength sz = 301 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> 1 <= s <= n -> 1 <= c <= k ->
  Znth c lc 0 = 0 -> Znth s sz 0 < 3 ->
  MeowPushUpdate s c sz tb lc sz' tb' lc' ->
  MeowBoard tb' sz' n = replace_Znth s
    (MeowPush (Znth s (MeowBoard tb sz n) []) c) (MeowBoard tb sz n).
Proof.
  intros Hn Lsz Hrows Hloc Hs Hc Hz Hcap Hupd.
  pose proof (meow_fresh_update__exceptional_transitions
    n k tb sz lc s c sz' tb' lc' Hloc Hs Hc Hz Hupd) as (-> & -> & ->).
  pose proof (meow_fresh_old_absent__exceptional_transitions
    n k tb sz lc c Hloc Hc Hz) as Habs.
  pose proof (proj1 (proj2 Hloc) s Hs) as Hsz.
  destruct Hrows as [Ltb Hwidth].
  apply (proj2 (list_eq_ext _ _ ([] : list Z))). split.
  - rewrite Zlength_replace_Znth, !meow_board_length__exceptional_transitions by lia.
    reflexivity.
  - intros q Hq. rewrite meow_board_length__exceptional_transitions in Hq by lia.
    rewrite meow_board_nth__exceptional_transitions by lia.
    rewrite (meow_read_replace__exceptional_transitions (MeowBoard tb sz n) s q) by
      (rewrite meow_board_length__exceptional_transitions; lia).
    destruct (Z.eq_dec q s) as [->|Hqs].
    + rewrite !Znth_replace_Znth_Same by lia.
      rewrite meow_board_nth__exceptional_transitions by lia.
      symmetry. apply meow_push_fresh_prefix__exceptional_transitions.
      * rewrite Hwidth by lia. lia.
      * intros j Hj. exact (Habs s j Hs Hj).
    + rewrite !Znth_replace_Znth_Diff by lia.
      rewrite meow_board_nth__exceptional_transitions by lia. reflexivity.
Qed.
Lemma meow_exceptional_push_trace__exceptional_transitions
    deck n k tb sz lc s c sz' tb' lc' log cnt i :
  1 <= n <= 300 -> Zlength sz = 301 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> 1 <= s <= n -> 1 <= c <= k ->
  Znth c lc 0 = 0 -> Znth s sz 0 < 3 ->
  MeowPushUpdate s c sz tb lc sz' tb' lc' ->
  0 <= cnt < Zlength log -> 0 <= i < Zlength deck -> c = Znth i deck 0 ->
  MeowTrace deck n (sublist 0 cnt log) i (MeowBoard tb sz n) ->
  MeowTrace deck n (sublist 0 (cnt+1) (replace_Znth cnt [1;s;0] log))
    (i+1) (MeowBoard tb' sz' n).
Proof.
  intros Hn Lsz Hrows Hloc Hs Hc Hz Hcap Hupd Hcnt Hi Hcolor Htrace.
  rewrite (meow_prefix_record__exceptional_transitions log cnt [1;s;0] []) by assumption.
  eapply meow_trace_append__exceptional_transitions; [exact Htrace|].
  unfold MeowStep. split; [reflexivity|].
  split; [apply meow_board_length__exceptional_transitions; lia|].
  left. cbn [Znth]. split; [reflexivity|].
  split; [exact Hi|]. split; [exact Hs|]. split; [reflexivity|].
  rewrite <- Hcolor.
  apply (meow_board_fresh_update__exceptional_transitions
    n k tb sz lc s c sz' tb' lc'); assumption.
Qed.
Lemma meow_sum_replace__exceptional_transitions l i v :
  0 <= i < Zlength l ->
  ListLib.sum (replace_Znth i v l) = ListLib.sum l - Znth i l 0 + v.
Proof.
  revert i. induction l as [|a l IH]; intros i Hi.
  - change (0 <= i < 0) in Hi. lia.
  - rewrite Zlength_cons in Hi.
    destruct (Z.eq_dec i 0) as [->|Hne].
    + change (v+ListLib.sum l = a+ListLib.sum l-a+v). lia.
    + rewrite replace_Znth_cons, Znth_cons by lia.
      simpl ListLib.sum. rewrite IH by lia. lia.
Qed.
Lemma meow_sublist_replace__exceptional_transitions (l : list Z) lo hi i v :
  0 <= lo <= i -> i < hi <= Zlength l ->
  sublist lo hi (replace_Znth i v l) =
    replace_Znth (i-lo) v (sublist lo hi l).
Proof.
  intros Hl Hi. apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite Zlength_replace_Znth, !Zlength_sublist by
      (try rewrite Zlength_replace_Znth; lia). reflexivity.
  - intros j Hj. rewrite Zlength_sublist in Hj by
      (rewrite Zlength_replace_Znth; lia).
    rewrite Znth_sublist by lia.
    rewrite meow_read_replace__exceptional_transitions by lia.
    rewrite meow_read_replace__exceptional_transitions by
      (rewrite Zlength_sublist; lia).
    rewrite Znth_sublist by lia.
    destruct (Z.eq_dec (j+lo) i), (Z.eq_dec j (i-lo)); try reflexivity; lia.
Qed.
Lemma meow_exceptional_active_sum__exceptional_transitions n sz s :
  1 <= s <= n -> n < Zlength sz ->
  ListLib.sum (sublist 1 (n+1) (replace_Znth s (Znth s sz 0+1) sz)) =
    ListLib.sum (sublist 1 (n+1) sz) + 1.
Proof.
  intros Hs Hn. rewrite meow_sublist_replace__exceptional_transitions by lia.
  rewrite meow_sum_replace__exceptional_transitions by
    (rewrite Zlength_sublist; lia).
  rewrite Znth_sublist by lia.
  replace (s-1+1) with s by lia. lia.
Qed.
Lemma meow_live_unique__exceptional_transitions n k tb sz lc s j t h :
  MeowLocations n k tb sz lc ->
  1 <= s <= n -> 0 <= j < Znth s sz 0 ->
  1 <= t <= n -> 0 <= h < Znth t sz 0 ->
  Znth j (Znth s tb []) 0 = Znth h (Znth t tb []) 0 -> s=t /\ j=h.
Proof.
  intros (_ & Hb & Hl & Hcol) Hs Hj Ht Hh Heq.
  destruct (Hl s j Hs Hj) as [Hrange Hbind].
  destruct (Hcol _ Hrange) as [(Hz & Habs)|(q & u & Hq & Hu & Hqu & Hql & Huniq)].
  - rewrite Hz in Hbind. lia.
  - pose proof (Huniq s j Hs Hj eq_refl) as [Es Ej].
    pose proof (Huniq t h Ht Hh (eq_sym Heq)) as [Et Eh]. lia.
Qed.
Lemma meow_next_identify__exceptional_transitions deck start c p t :
  MeowNextAt deck start c p -> start <= t < Zlength deck ->
  Znth t deck 0 = c -> t <= p -> p=t.
Proof.
  intros (Hp & Hcard & Hbefore) Ht Heq Hle.
  destruct (Z.eq_dec p t); [assumption|].
  exfalso. exact (Hbefore t ltac:(lia) Heq).
Qed.
Lemma meow_event_first_deadlines__exceptional_transitions
    n k tb sz lc sp deck start event c nc :
  MeowLocations n k tb sz lc -> 1 <= sp <= n -> Znth sp sz 0 = 0 ->
  (forall s, 1 <= s <= n -> s<>sp -> Znth s sz 0 = 2) ->
  MeowNextTable deck start k nc -> start <= event < Zlength deck ->
  (forall q, start <= q < event ->
    Znth q deck 0 <> c /\
    (Znth (Znth q deck 0) lc 0 = 0 \/
      Znth 0 (Znth (Znth (Znth q deck 0) lc 0) tb []) 0 <> Znth q deck 0)) ->
  forall s, 1 <= s <= n -> s<>sp ->
    event <= Znth (Znth 0 (Znth s tb []) 0) nc 0.
Proof.
  intros Hloc Hsp Hz Hfull Hnext Hevent Hprefix s Hs Hne.
  pose proof (Hfull s Hs Hne) as Hsize.
  destruct (proj1 (proj2 (proj2 Hloc)) s 0 Hs ltac:(lia)) as [Hc Hbind].
  specialize (Hnext _ Hc). destruct Hnext as (Hp & Hcard & Hbefore).
  destruct (Z_le_gt_dec event (Znth (Znth 0 (Znth s tb []) 0) nc 0)); [assumption|].
  assert (Hpos : start <= Znth (Znth 0 (Znth s tb []) 0) nc 0 < event) by lia.
  specialize (Hprefix _ Hpos).
  destruct Hcard as [Hend|Hcard]; [lia|].
  destruct Hprefix as [_ [Habs|Hbad]]; rewrite Hcard in *.
  - rewrite Hbind in Habs. lia.
  - rewrite Hbind in Hbad. contradiction.
Qed.
Lemma meow_event_strict_deadlines__exceptional_transitions
    n k tb sz lc sp deck start event nc r :
  MeowLocations n k tb sz lc -> 1 <= sp <= n -> Znth sp sz 0 = 0 ->
  (forall s, 1 <= s <= n -> s<>sp -> Znth s sz 0 = 2) ->
  MeowNextTable deck start k nc -> start <= event < Zlength deck ->
  (forall s, 1 <= s <= n -> s<>sp ->
    event <= Znth (Znth 0 (Znth s tb []) 0) nc 0) ->
  1 <= r <= n -> r<>sp ->
  Znth (Znth 0 (Znth r tb []) 0) nc 0 = event ->
  forall s, 1 <= s <= n -> s<>sp -> s<>r ->
    event < Znth (Znth 0 (Znth s tb []) 0) nc 0.
Proof.
  intros Hloc Hsp Hz Hfull Hnext Hevent Hmin Hr Hrs Her s Hs Hss Hsr.
  pose proof (Hmin s Hs Hss) as Hge.
  destruct (Z_lt_ge_dec event (Znth (Znth 0 (Znth s tb []) 0) nc 0)); [assumption|].
  assert (Hes : Znth (Znth 0 (Znth s tb []) 0) nc 0 = event) by lia.
  pose proof (Hfull s Hs Hss) as Hszs. pose proof (Hfull r Hr Hrs) as Hszr.
  pose proof (proj1 (proj2 (proj2 Hloc))) as Hlive.
  destruct (Hlive s 0 Hs ltac:(lia)) as [Hcs _].
  destruct (Hlive r 0 Hr ltac:(lia)) as [Hcr _].
  pose proof (Hnext _ Hcs) as [_ [HCs _]].
  pose proof (Hnext _ Hcr) as [_ [HCr _]].
  rewrite Hes in HCs. rewrite Her in HCr.
  destruct HCs as [HCs|HCs], HCr as [HCr|HCr]; try lia.
  assert (Hsame : Znth 0 (Znth s tb []) 0 = Znth 0 (Znth r tb []) 0) by congruence.
  pose proof (meow_live_unique__exceptional_transitions
    n k tb sz lc s 0 r 0 Hloc Hs ltac:(lia) Hr ltac:(lia) Hsame) as [E _].
  contradiction.
Qed.
Lemma meow_next_distinct_event__exceptional_transitions deck start c p event :
  MeowNextAt deck start c p -> event < Zlength deck ->
  Znth event deck 0 <> c -> p<>event.
Proof.
  intros (Hp & [Hend|Hcard] & Hbefore) Hlt Hne Heq; subst p; [lia|contradiction].
Qed.
Lemma meow_fresh_bottom_deadline__exceptional_transitions
    n k tb sz lc sp deck start event c nc :
  MeowLocations n k tb sz lc -> 1 <= c <= k -> Znth c lc 0 = 0 ->
  (forall s, 1 <= s <= n -> s<>sp -> Znth s sz 0 = 2) ->
  MeowNextTable deck start k nc -> event < Zlength deck ->
  Znth event deck 0 = c ->
  (forall s, 1 <= s <= n -> s<>sp ->
    event <= Znth (Znth 0 (Znth s tb []) 0) nc 0) ->
  forall s, 1 <= s <= n -> s<>sp ->
    event < Znth (Znth 0 (Znth s tb []) 0) nc 0.
Proof.
  intros Hloc Hc Hz Hfull Hnext Hevent Heq Hmin s Hs Hne.
  pose proof (Hfull s Hs Hne) as Hsz.
  pose proof (Hmin s Hs Hne) as Hge.
  destruct (proj1 (proj2 (proj2 Hloc)) s 0 Hs ltac:(lia)) as [Hcolor _].
  destruct (Z_lt_ge_dec event (Znth (Znth 0 (Znth s tb []) 0) nc 0)); [assumption|].
  assert (E : Znth (Znth 0 (Znth s tb []) 0) nc 0 = event) by lia.
  pose proof (Hnext _ Hcolor) as [_ [Hcard _]]. rewrite E in Hcard.
  destruct Hcard as [Hend|Hcard]; [lia|].
  pose proof (meow_fresh_old_absent__exceptional_transitions
    n k tb sz lc c Hloc Hc Hz s 0 Hs ltac:(lia)) as Habs.
  congruence.
Qed.
Lemma meow_package_new_spare__exceptional_transitions
    n k tb sz lc sp c nc sz' tb' lc' :
  1 <= n <= 300 -> Zlength sz = 301 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> 1 <= sp <= n -> 1 <= c <= k ->
  Znth c lc 0 = 0 -> Znth sp sz 0 = 0 ->
  (forall s, 1 <= s <= n -> s<>sp -> Znth s sz 0 = 2) ->
  (forall s, 1 <= s <= n -> s<>sp ->
    Znth c nc 0 < Znth (Znth 0 (Znth s tb []) 0) nc 0) ->
  MeowPushUpdate sp c sz tb lc sz' tb' lc' ->
  MeowPackages n tb' sz' sp nc.
Proof.
  intros Hn Ls Hrows Hloc Hsp Hc Hz Hempty Hfull Hdead Hupd.
  pose proof (meow_fresh_update__exceptional_transitions
    n k tb sz lc sp c sz' tb' lc' Hloc Hsp Hc Hz Hupd) as (-> & -> & ->).
  destruct Hrows as [Lt Hwidth]. pose proof (Hwidth sp ltac:(lia)) as Lrow.
  unfold MeowPackages. right. right.
  split; [rewrite Znth_replace_Znth_Same by lia; rewrite Hempty; lia|].
  split.
  { intros s Hs Hne. rewrite Znth_replace_Znth_Diff by lia.
    rewrite Hfull by assumption. lia. }
  split.
  { intros s Hs Hne Hlive.
    rewrite (Znth_replace_Znth_Same [] tb sp) by lia.
    rewrite Hempty.
    rewrite (Znth_replace_Znth_Same 0 (Znth sp tb []) 0) by lia.
    rewrite (Znth_replace_Znth_Diff [] tb sp s) by lia.
    exact (Hdead s Hs Hne). }
  intros Htwo. rewrite Znth_replace_Znth_Same, Hempty in Htwo by lia. lia.
Qed.
Lemma meow_package_new_triple__exceptional_transitions
    n k tb sz lc sp r c nc sz' tb' lc' :
  1 <= n <= 300 -> Zlength sz = 301 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> 1 <= sp <= n -> 1 <= r <= n -> r<>sp ->
  1 <= c <= k -> Znth c lc 0 = 0 -> Znth sp sz 0 = 0 ->
  (forall s, 1 <= s <= n -> s<>sp -> Znth s sz 0 = 2) ->
  Znth (Znth 0 (Znth r tb []) 0) nc 0 < Znth (Znth 1 (Znth r tb []) 0) nc 0 ->
  Znth (Znth 0 (Znth r tb []) 0) nc 0 < Znth c nc 0 ->
  (forall s, 1 <= s <= n -> s<>sp -> s<>r ->
    Znth (Znth 0 (Znth r tb []) 0) nc 0 < Znth (Znth 0 (Znth s tb []) 0) nc 0) ->
  MeowPushUpdate r c sz tb lc sz' tb' lc' ->
  MeowPackages n tb' sz' sp nc.
Proof.
  intros Hn Ls Hrows Hloc Hsp Hr Hrs Hc Hz Hempty Hfull Htop Hfresh Hother Hupd.
  pose proof (meow_fresh_update__exceptional_transitions
    n k tb sz lc r c sz' tb' lc' Hloc Hr Hc Hz Hupd) as (-> & -> & ->).
  destruct Hrows as [Lt Hwidth]. pose proof (Hwidth r ltac:(lia)) as Lrow.
  pose proof (Hfull r Hr Hrs) as Htwo.
  unfold MeowPackages. right. left. split.
  { rewrite Znth_replace_Znth_Diff by lia. exact Hempty. }
  exists r. split; [exact Hr|]. split; [exact Hrs|].
  split; [rewrite Znth_replace_Znth_Same by lia; lia|].
  split.
  { intros s Hs Hne Hnotr. rewrite Znth_replace_Znth_Diff by lia.
    rewrite Hfull by assumption. lia. }
  split.
  { rewrite (Znth_replace_Znth_Same [] tb r) by lia.
    rewrite Htwo. rewrite !Znth_replace_Znth_Diff by lia. exact Htop. }
  split.
  { rewrite (Znth_replace_Znth_Same [] tb r) by lia.
    rewrite Htwo. rewrite (Znth_replace_Znth_Diff 0 (Znth r tb []) 2 0) by lia.
    rewrite Znth_replace_Znth_Same by lia. exact Hfresh. }
  intros s Hs Hnotr Hlive.
  assert (Hnesp : s<>sp).
  { intro E. subst s. rewrite Znth_replace_Znth_Diff, Hempty in Hlive by lia. lia. }
  rewrite (Znth_replace_Znth_Same [] tb r) by lia.
  rewrite Htwo. rewrite (Znth_replace_Znth_Diff 0 (Znth r tb []) 2 0) by lia.
  rewrite (Znth_replace_Znth_Diff [] tb r s) by lia.
  exact (Hother s Hs Hnesp Hnotr).
Qed.
Lemma meow_exceptional_package_transition__exceptional_transitions
    n k tb sz lc sp r c nc sz' tb' lc' :
  1 <= n <= 300 -> Zlength sz = 301 -> MeowRows tb 301 3 ->
  MeowLocations n k tb sz lc -> 1 <= sp <= n -> 1 <= r <= n -> r<>sp ->
  1 <= c <= k -> Znth c lc 0 = 0 -> Znth sp sz 0 = 0 ->
  (forall s, 1 <= s <= n -> s<>sp -> Znth s sz 0 = 2) ->
  Znth (Znth 1 (Znth r tb []) 0) nc 0 < Znth (Znth 0 (Znth r tb []) 0) nc 0 ->
  Znth (Znth 0 (Znth r tb []) 0) nc 0 < Znth c nc 0 ->
  (forall s, 1 <= s <= n -> s<>sp -> s<>r ->
    Znth (Znth 0 (Znth r tb []) 0) nc 0 < Znth (Znth 0 (Znth s tb []) 0) nc 0) ->
  MeowPushUpdate sp c sz tb lc sz' tb' lc' ->
  MeowPackages n tb' sz' r nc.
Proof.
  intros Hn Ls Hrows Hloc Hsp Hr Hrs Hc Hz Hempty Hfull Htop Hfresh Hother Hupd.
  pose proof (meow_fresh_update__exceptional_transitions
    n k tb sz lc sp c sz' tb' lc' Hloc Hsp Hc Hz Hupd) as (-> & -> & ->).
  destruct Hrows as [Lt Hwidth]. pose proof (Hwidth sp ltac:(lia)) as Lrow.
  pose proof (Hfull r Hr Hrs) as Htwo.
  unfold MeowPackages. right. right. split.
  { rewrite Znth_replace_Znth_Diff by lia. lia. }
  split.
  { intros s Hs Hnotr. rewrite meow_read_replace__exceptional_transitions by lia.
    destruct (Z.eq_dec s sp) as [->|Hne]; [rewrite Hempty;lia|].
    rewrite Hfull by assumption. lia. }
  split.
  { intros s Hs Hnotr Hlive.
    rewrite (Znth_replace_Znth_Diff [] tb sp r) by lia.
    rewrite meow_read_replace__exceptional_transitions by lia.
    destruct (Z.eq_dec s sp) as [->|Hne].
    - rewrite Hempty. rewrite Znth_replace_Znth_Same by lia. exact Hfresh.
    - exact (Hother s Hs Hne Hnotr). }
  intros Hnewtwo.
  rewrite (Znth_replace_Znth_Diff [] tb sp r) by lia. exact Htop.
Qed.
Lemma meow_sum_index__ordinary_call_safety : forall l : list Z,
  (forall j, 0 <= j < Zlength l -> 0 <= Znth j l 0) ->
  0 <= sum l /\ forall j, 0 <= j < Zlength l -> Znth j l 0 <= sum l.
Proof.
  induction l as [|a l IH]; intros Hall.
  - split; [change (0 <= 0); lia|].
    intros j Hj. rewrite Zlength_nil in Hj. lia.
  - assert (Ha : 0 <= a).
    { specialize (Hall 0). rewrite Znth0_cons in Hall.
      apply Hall. rewrite Zlength_cons. pose proof (Zlength_nonneg l). lia. }
    assert (Htail : forall j, 0 <= j < Zlength l -> 0 <= Znth j l 0).
    { intros j Hj. specialize (Hall (j + 1)).
      rewrite Znth_cons in Hall by lia.
      replace (j + 1 - 1) with j in Hall by lia.
      apply Hall. rewrite Zlength_cons. lia. }
    destruct (IH Htail) as [Hsum Hindex]. split.
    + change (0 <= a + sum l). lia.
    + intros j Hj. rewrite Zlength_cons in Hj.
      destruct (Z.eq_dec j 0) as [->|Hj0].
      * rewrite Znth0_cons. change (a <= a + sum l). lia.
      * rewrite Znth_cons by lia.
        specialize (Hindex (j - 1) ltac:(lia)).
        change (Znth (j - 1) l 0 <= a + sum l). lia.
Qed.
Lemma meow_active_sum__ordinary_call_safety : forall n k table sizes locations,
  1 <= n <= 300 -> Zlength sizes = 301 ->
  MeowLocations n k table sizes locations ->
  0 <= sum (sublist 1 (n + 1) sizes) /\
  forall s, 1 <= s <= n ->
    Znth s sizes 0 <= sum (sublist 1 (n + 1) sizes).
Proof.
  intros n k table sizes locations Hn Hlen [_ [Hs _]].
  assert (Hlen' : Zlength (sublist 1 (n + 1) sizes) = n).
  { rewrite Zlength_sublist by lia. lia. }
  pose proof (meow_sum_index__ordinary_call_safety
    (sublist 1 (n + 1) sizes)) as Hsum.
  assert (Hall : forall j, 0 <= j < Zlength (sublist 1 (n + 1) sizes) ->
    0 <= Znth j (sublist 1 (n + 1) sizes) 0).
  { intros j Hj. rewrite Hlen' in Hj.
    rewrite Znth_sublist by lia. specialize (Hs (j + 1) ltac:(lia)). lia. }
  destruct (Hsum Hall) as [Hnon Hidx]. split; [exact Hnon|].
  intros s Hr. specialize (Hidx (s - 1) ltac:(rewrite Hlen'; lia)).
  rewrite Znth_sublist in Hidx by lia.
  replace (s - 1 + 1) with s in Hidx by lia. exact Hidx.
Qed.
Lemma meow_potential_call_capacity__ordinary_call_safety :
  forall n k table sizes locations cnt i m,
  1 <= n <= 300 -> Zlength sizes = 301 ->
  MeowLocations n k table sizes locations ->
  i < m -> m <= 2000000 ->
  2 * cnt + sum (sublist 1 (n + 1) sizes) <= 3 * i ->
  cnt < 3000000 /\
  (forall s, 1 <= s <= n -> 2 <= Znth s sizes 0 -> cnt + 2 <= 3000000).
Proof.
  intros n k table sizes locations cnt i m Hn Hlen Hloc Him Hm Hpot.
  destruct (meow_active_sum__ordinary_call_safety n k table sizes locations
    Hn Hlen Hloc) as [Hnon Hidx].
  split; [lia|]. intros s Hs Hsz. specialize (Hidx s Hs). lia.
Qed.
Lemma meow_next_current__ordinary_call_safety : forall deck next i k color,
  MeowNextTable deck i k next -> 1 <= color <= k ->
  0 <= i < Zlength deck -> Znth i deck 0 = color ->
  Znth color next 0 = i.
Proof.
  intros deck next i k color Hnext Hcolor Hi Hcur.
  destruct (Hnext color Hcolor) as [Hrange [Hvalue Hfirst]].
  destruct (Z.eq_dec (Znth color next 0) i); [assumption|].
  specialize (Hfirst i ltac:(lia)). contradiction.
Qed.
Lemma meow_live_next_lower__ordinary_call_safety :
  forall deck n k table sizes locations next i s j,
  MeowLocations n k table sizes locations ->
  MeowNextTable deck i k next ->
  1 <= s <= n -> 0 <= j < Znth s sizes 0 ->
  i <= Znth (Znth j (Znth s table []) 0) next 0.
Proof.
  intros deck n k table sizes locations next i s j [_ [_ [Hlive _]]]
    Hnext Hs Hj.
  destruct (Hlive s j Hs Hj) as [Hcolor _].
  destruct (Hnext _ Hcolor) as [Hrange _]. lia.
Qed.
Lemma meow_located_not_top_is_bottom__ordinary_call_safety :
  forall deck n k table sizes locations spare next i color s (d : list Z),
  1 <= n <= 300 -> MeowRows table 301 3 ->
  MeowLocations n k table sizes locations ->
  MeowPackages n table sizes spare next ->
  MeowNextTable deck i k next -> 1 <= spare <= n ->
  0 <= i < Zlength deck -> 1 <= color <= k ->
  Znth i deck 0 = color -> Znth color locations 0 = s -> s <> 0 ->
  Znth (Znth s sizes 0 - 1) (Znth s table d) 0 <> color ->
  s <> spare /\ 2 <= Znth s sizes 0 /\ Znth spare sizes 0 = 0 /\
  Znth 0 (Znth s table []) 0 = color.
Proof.
  intros deck n k table sizes locations spare next i color s d
    Hn Hrows Hloc Hpackages Hnext Hsp Hi Hcolor Hcur Hsl Hnz Htop.
  pose proof Hloc as Hloc0.
  destruct Hloc as [Hz [Hs [Hlive Hcolors]]].
  destruct (Hcolors color Hcolor) as [[Habs _]|[t [j [Ht [Hj [Hjc [Hcl Hunique]]]]]]].
  { congruence. }
  assert (Heq : t = s) by congruence.
  rewrite Heq in Ht, Hj, Hjc, Hunique.
  pose proof (Hs s Ht) as Hsz.
  destruct Hrows as [Hrowlen Hrowwidth].
  rewrite (Znth_indep table s d [] ltac:(lia)) in Htop.
  assert (Hcurrent : Znth color next 0 = i).
  { eapply meow_next_current__ordinary_call_safety; eauto. }
  assert (Hlower : forall t h, 1 <= t <= n -> 0 <= h < Znth t sizes 0 ->
    i <= Znth (Znth h (Znth t table []) 0) next 0).
  { intros q r Hq Hr. eapply meow_live_next_lower__ordinary_call_safety; eauto. }
  assert (Hsmall : Znth s sizes 0 <= 2 -> j = 0).
  { intros Hle. destruct (Z.eq_dec j 0); [assumption|].
    assert (He : Znth s sizes 0 - 1 = j) by lia.
    rewrite He in Htop. contradiction. }
  assert (Hj0 : j = 0).
  { destruct Hpackages as [[Hempty Hnormal]|[[Hempty [triple [Htr [Htrsp [Htrsz [Hother [H01 [H02 Hdead]]]]]]]]|[Hspz [Hordinary [Hdead Hlast]]]]].
    - destruct (Z.eq_dec s spare) as [->|Hne].
      + rewrite Hempty in Hj. lia.
      + apply Hsmall. apply Hnormal; assumption.
    - destruct (Z.eq_dec s spare) as [->|Hne].
      + rewrite Hempty in Hj. lia.
      + destruct (Z.eq_dec s triple) as [He|Hnet].
        * subst triple. destruct (Z.eq_dec j 0); [assumption|].
          destruct (Z.eq_dec j 1) as [->|Hnj1].
          -- rewrite Hjc, Hcurrent in H01.
             pose proof (Hlower s 0 Ht ltac:(lia)). lia.
          -- assert (He : Znth s sizes 0 - 1 = j) by lia.
             rewrite He in Htop. contradiction.
        * apply Hsmall. specialize (Hother s Ht Hne Hnet). lia.
    - apply Hsmall. destruct (Z.eq_dec s spare) as [->|Hne]; [lia|].
      specialize (Hordinary s Ht Hne). lia. }
  subst j.
  assert (Hsize2 : 2 <= Znth s sizes 0).
  { destruct (Z.eq_dec (Znth s sizes 0) 1) as [He|Hne]; [|lia].
    rewrite He in Htop. replace (1 - 1) with 0 in Htop by lia. contradiction. }
  assert (Hnotsp : s <> spare).
  { intros He. rewrite He in Hsize2, Hjc.
    destruct Hpackages as [[Hempty _]|[[Hempty _]|[Hspz [_ [_ Hlast]]]]]; try lia.
    assert (Htwo : Znth spare sizes 0 = 2) by lia.
    specialize (Hlast Htwo). rewrite Hjc, Hcurrent in Hlast.
    pose proof (Hlower spare 1 Hsp ltac:(lia)). lia. }
  assert (Hempty : Znth spare sizes 0 = 0).
  { destruct Hpackages as [[He _]|[[He _]|[Hspz [_ [Hdead Hlast]]]]]; try assumption.
    specialize (Hdead s Ht Hnotsp ltac:(lia)). rewrite Hjc, Hcurrent in Hdead.
    pose proof (Hlower spare 0 Hsp ltac:(lia)). lia. }
  repeat split; assumption.
Qed.
Lemma meow_available_head_flag__ordinary_call_safety :
  forall prev next flags head,
  MeowAvailable 300 prev next flags head -> head <> 0 ->
  Znth head flags 0 = 1.
Proof.
  intros prev next flags head [chain [Hnd [Hall [Hhead [Hflags Hlinks]]]]] Hnz.
  destruct chain as [|a chain].
  - change (head = 0) in Hhead. contradiction.
  - rewrite Znth0_cons in Hhead. subst head.
    inversion Hall as [|x xs Ha Htail]; subst.
    apply (proj2 (proj2 (Hflags a Ha))). left. reflexivity.
Qed.
Lemma meow_wanted_head_small__ordinary_call_safety :
  forall n spare sizes prev next flags head,
  1 <= head <= n ->
  MeowAvailable 300 prev next flags head -> head <> 0 ->
  (forall s, 1 <= s <= n -> Znth s flags 0 = MeowWanted s spare sizes) ->
  Znth head sizes 0 < 2.
Proof.
  intros n spare sizes prev next flags head Hhead Hav Hnz Hwanted.
  pose proof (meow_available_head_flag__ordinary_call_safety
    prev next flags head Hav Hnz) as Hflag.
  rewrite Hwanted in Hflag by exact Hhead.
  unfold MeowWanted in Hflag.
  destruct ((negb (Z.eqb head spare) && Z.ltb (Znth head sizes 0) 2)%bool) eqn:Heq; [|lia].
  apply andb_true_iff in Heq. destruct Heq as [_ Hlt].
  apply Z.ltb_lt. exact Hlt.
Qed.
Lemma meow_sum_nonnegative__exceptional_call_safety : forall l : list Z,
  (forall j, 0 <= j < Zlength l -> 0 <= Znth j l 0) ->
  0 <= ListLib.sum l.
Proof.
  induction l as [|a l IH]; intros H.
  - unfold ListLib.sum; simpl; lia.
  - assert (Ha : 0 <= a).
    { specialize (H 0). rewrite Znth0_cons in H.
      rewrite Zlength_cons in H. pose proof (Zlength_nonneg l). lia. }
    assert (Ht : 0 <= ListLib.sum l).
    { apply IH. intros j Hj.
      specialize (H (j + 1)). rewrite Zlength_cons in H.
      rewrite Znth_cons in H by lia.
      replace (j + 1 - 1) with j in H by lia. apply H; lia. }
    change (0 <= a + ListLib.sum l). lia.
Qed.
Lemma meow_active_nonnegative__exceptional_call_safety :
  forall n k tb sz lc,
  0 <= n -> n + 1 <= Zlength sz ->
  MeowLocations n k tb sz lc ->
  0 <= ListLib.sum (sublist 1 (n + 1) sz).
Proof.
  intros n k tb sz lc Hn Hlen Hloc.
  destruct Hloc as [_ [Hsizes _]].
  apply meow_sum_nonnegative__exceptional_call_safety.
  intros j Hj. rewrite Zlength_sublist in Hj by lia.
  rewrite Znth_sublist by lia.
  specialize (Hsizes (j + 1)). lia.
Qed.
Lemma meow_event_call_capacity__exceptional_call_safety :
  forall n k tb sz lc cnt i m,
  0 <= n -> n + 1 <= Zlength sz ->
  MeowLocations n k tb sz lc ->
  i < m -> m <= 2000000 ->
  2 * cnt + ListLib.sum (sublist 1 (n + 1) sz) <= 3 * i ->
  cnt < 3000000.
Proof.
  intros n k tb sz lc cnt i m Hn Hlen Hloc Him Hm Hpot.
  pose proof (meow_active_nonnegative__exceptional_call_safety
    n k tb sz lc Hn Hlen Hloc). lia.
Qed.
Lemma meow_event_call_bounds__exceptional_call_safety :
  forall n k tb sz lc sp c,
  MeowLocations n k tb sz lc ->
  1 <= c <= k -> Znth c lc 0 <> 0 ->
  Znth sp sz 0 = 0 ->
  (forall q, 1 <= q <= n -> q <> sp -> Znth q sz 0 = 2) ->
  1 <= Znth c lc 0 <= n /\
  Znth c lc 0 <> sp /\ Znth (Znth c lc 0) sz 0 = 2.
Proof.
  intros n k tb sz lc sp c Hloc Hc Hpresent Hsp Hfull.
  destruct Hloc as [_ [Hsizes [Hcells Hcolors]]].
  destruct (Hcolors c Hc) as [[Hz _]|[s [j [Hs [Hj [Hcol [Hls Hunique]]]]]]].
  - contradiction.
  - rewrite Hls. assert (Hneq : s <> sp).
    { intro Heq. rewrite Heq, Hsp in Hj. lia. }
    split; [exact Hs|]. split; [exact Hneq|].
    apply Hfull; assumption.
Qed.
Lemma meow_empty_push_size__exceptional_call_safety :
  forall s c sz tb lc sz1 tb1 lc1,
  Znth s sz 0 = 0 ->
  MeowPushUpdate s c sz tb lc sz1 tb1 lc1 ->
  sz1 = replace_Znth s 1 sz.
Proof.
  intros s c sz tb lc sz1 tb1 lc1 Hempty Hpush.
  unfold MeowPushUpdate in Hpush.
  destruct Hpush as [[Hpositive _]|[_ [Hsize _]]].
  - lia.
  - rewrite Hempty in Hsize. exact Hsize.
Qed.

Lemma meow_push_wanted_flags__proof_refresh :
  forall n sp sz tb lc av s c sz1 tb1 lc1,
  Zlength sz = 301 -> Zlength av = 301 ->
  0 <= n <= 300 -> 0 <= s <= n ->
  MeowPushUpdate s c sz tb lc sz1 tb1 lc1 ->
  (forall q, 1 <= q <= n -> Znth q av 0 = MeowWanted q sp sz) ->
  forall q, 1 <= q <= n ->
    Znth q (replace_Znth s (MeowWanted s sp sz1) av) 0 =
    MeowWanted q sp sz1.
Proof.
  intros n sp sz tb lc av s c sz1 tb1 lc1 Hsz Hav Hn Hs Hpush Hflags q Hq.
  destruct (Z.eq_dec q s) as [Heq | Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia.
    rewrite Hflags by exact Hq.
    unfold MeowPushUpdate in Hpush.
    destruct Hpush as [(_ & _ & Hsz1 & _) | (_ & Hsz1 & _)];
      rewrite Hsz1; unfold MeowWanted;
      rewrite Znth_replace_Znth_Diff by lia; reflexivity.
Qed.
