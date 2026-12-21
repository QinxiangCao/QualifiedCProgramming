From Stdlib Require Export ZArith List Sorting.Permutation Relations.Relation_Operators.
Require Export AUXLib.ListLib AUXLib.MonotonicList.
From MaxMinLib Require Export MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* A binary string and its per-position movability flags share the source
   alphabet: character codes 48 and 49, without numerical re-encoding. *)
Definition edit_binary_pair (s t : list Z) (n : Z) : Prop :=
  forall j, 0 <= j < n ->
    48 <= Znth j s 0 /\ Znth j s 0 <= 49 /\
    48 <= Znth j t 0 /\ Znth j t 0 <= 49.

(* A step exchanges precisely two adjacent movable positions. *)
Definition edit_swap (t : list Z) (x y : list Z) : Prop :=
  exists k, 0 <= k /\ k + 1 < Zlength x /\ Zlength t = Zlength x /\
    Znth k t 0 = 49 /\ Znth (k + 1) t 0 = 49 /\
    y = replace_Znth k (Znth (k + 1) x 0)
          (replace_Znth (k + 1) (Znth k x 0) x).

Definition edit_matches (x y : list Z) : Z :=
  sum (map (fun p => if Z.eq_dec (fst p) (snd p) then 1 else 0)
           (combine x y)).

Definition edit_spec (s1 s2 t1 t2 : list Z) (answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun p : list Z * list Z =>
       clos_refl_trans (list Z) (edit_swap t1) s1 (fst p) /\
       clos_refl_trans (list Z) (edit_swap t2) s2 (snd p))
    (fun p => edit_matches (fst p) (snd p)) answer.

Definition edit_count (s : list Z) (ch : Z) : Z :=
  sum (map (fun x => if Z.eq_dec x ch then 1 else 0) s).

Definition edit_boundary (t : list Z) (i : Z) : Prop :=
  i = 0 \/ i = Zlength t \/ Znth (i - 1) t 0 = 48 \/ Znth i t 0 = 48.

(* A block is a frozen singleton or a maximal consecutive movable interval. *)
Definition edit_block (t : list Z) (lo hi : Z) : Prop :=
  0 <= lo < hi /\ hi <= Zlength t /\
  ((hi = lo + 1 /\ Znth lo t 0 = 48) \/
   ((lo = 0 \/ Znth (lo - 1) t 0 = 48) /\
    (hi = Zlength t \/ Znth hi t 0 = 48) /\
    Forall (fun x => x = 49) (sublist lo hi t))).

(* Independent permutation characterization, to be bridged to edit_swap closure. *)
Definition edit_blockwise (s t x : list Z) : Prop :=
  Zlength s = Zlength t /\ Zlength x = Zlength s /\
  forall lo hi, edit_block t lo hi ->
    Permutation (sublist lo hi s) (sublist lo hi x).

(* The available first piece has the supplied binary multiplicities; later blocks
   are unconstrained permutations of their original characters. *)
Definition edit_residual (s t : list Z) (i e : Z) (c x : list Z) : Prop :=
  exists head tail,
    x = head ++ tail /\ Zlength head = e - i /\
    Forall (fun z => z = 48 \/ z = 49) head /\
    edit_count head 48 = Znth 0 c 0 /\
    edit_count head 49 = Znth 1 c 0 /\
    edit_blockwise (sublist e (Zlength s) s)
                   (sublist e (Zlength t) t) tail.

(* Both the optimal witness and the universal upper bound survive the committed
   prefix: the same global optimum is attained by a residual completion. *)
Definition edit_frontier (s1 s2 t1 t2 : list Z)
    (i e1 e2 : Z) (c1 c2 : list Z) (answer : Z) : Prop :=
  exists optimum,
    edit_spec s1 s2 t1 t2 optimum /\
    max_value_of_subset Z.le
      (fun p : list Z * list Z =>
        edit_residual s1 t1 i e1 c1 (fst p) /\
        edit_residual s2 t2 i e2 c2 (snd p))
      (fun p => answer + edit_matches (fst p) (snd p)) optimum.

(* A current block inventory, including empty inventory at a block boundary. *)
Definition edit_stock (t : list Z) (i e : Z) (c : list Z) : Prop :=
  0 <= i <= e /\ e <= Zlength t /\ Zlength c = 2 /\
  0 <= Znth 0 c 0 /\ 0 <= Znth 1 c 0 /\
  Znth 0 c 0 + Znth 1 c 0 = e - i /\
  edit_boundary t e.

From Stdlib Require Import Lia Classical_Prop.
Lemma edit_swap_length__initialization : forall t x y,
  edit_swap t x y -> Zlength y = Zlength x.
Proof.
  intros t x y [k [_ [_ [_ [_ [_ ->]]]]]].
  rewrite !Zlength_replace_Znth. reflexivity.
Qed.
Lemma edit_adjacent_replace__initialization : forall (pre : list Z) a b post,
  replace_nth (length pre)
    (replace_nth (S (length pre)) (pre ++ a :: b :: post) a) b =
  pre ++ b :: a :: post.
Proof.
  induction pre; intros; simpl; [reflexivity|now rewrite IHpre].
Qed.
Lemma edit_adjacent_value__initialization : forall pre a b post,
  replace_Znth (Zlength pre) (Znth (Zlength pre + 1) (pre ++ a :: b :: post) 0)
    (replace_Znth (Zlength pre + 1) (Znth (Zlength pre) (pre ++ a :: b :: post) 0)
      (pre ++ a :: b :: post)) = pre ++ b :: a :: post.
Proof.
  intros. unfold Znth, replace_Znth. rewrite Zlength_correct, Nat2Z.id.
  replace (Z.to_nat (Z.of_nat (length pre) + 1)) with (length pre + 1)%nat by lia.
  rewrite !app_nth2 by lia.
  replace (length pre - length pre)%nat with 0%nat by lia.
  replace (length pre + 1 - length pre)%nat with 1%nat by lia.
  simpl nth. replace (length pre + 1)%nat with (S (length pre)) by lia.
  apply edit_adjacent_replace__initialization.
Qed.
Lemma edit_adjacent__initialization : forall t pre a b post,
  Zlength t = Zlength (pre ++ a :: b :: post) ->
  Znth (Zlength pre) t 0 = 49 ->
  Znth (Zlength pre + 1) t 0 = 49 ->
  edit_swap t (pre ++ a :: b :: post) (pre ++ b :: a :: post).
Proof.
  intros t pre a b post Hlen H1 H2.
  exists (Zlength pre). repeat split; try assumption.
  - apply Zlength_nonneg.
  - rewrite Zlength_app, !Zlength_cons. pose proof (Zlength_nonneg post). lia.
  - symmetry. apply edit_adjacent_value__initialization.
Qed.
Lemma edit_permutation_movable__initialization : forall a b,
  Permutation a b -> forall t pre post,
  Zlength t = Zlength (pre ++ a ++ post) ->
  (forall k, Zlength pre <= k < Zlength pre + Zlength a -> Znth k t 0 = 49) ->
  clos_refl_trans (list Z) (edit_swap t) (pre ++ a ++ post) (pre ++ b ++ post).
Proof.
  intros a b Hp. induction Hp; intros t pre post Hlen Hmask.
  - apply rt_refl.
  - assert (Hlen' : Zlength t = Zlength ((pre ++ [x]) ++ l ++ post)).
    { repeat rewrite <- app_assoc. exact Hlen. }
    assert (Hmask' : forall k, Zlength (pre ++ [x]) <= k <
      Zlength (pre ++ [x]) + Zlength l -> Znth k t 0 = 49).
    { intros k Hk. apply Hmask.
      rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      rewrite Zlength_cons. lia. }
    pose proof (IHHp t (pre ++ [x]) post Hlen' Hmask') as Hr.
    repeat rewrite <- app_assoc in Hr. exact Hr.
  - apply rt_step. apply edit_adjacent__initialization.
    + exact Hlen.
    + apply Hmask. rewrite !Zlength_cons. pose proof (Zlength_nonneg l).
      pose proof (Zlength_nonneg pre). lia.
    + apply Hmask. rewrite !Zlength_cons. pose proof (Zlength_nonneg l). lia.
  - eapply rt_trans.
    + apply IHHp1; eauto.
    + apply IHHp2.
      * rewrite !Zlength_app in *. assert (Zlength l = Zlength l').
        { rewrite !Zlength_correct. now rewrite (Permutation_length Hp1). }
        lia.
      * intros k Hk. apply Hmask.
        assert (Zlength l = Zlength l').
        { rewrite !Zlength_correct. now rewrite (Permutation_length Hp1). }
        lia.
Qed.
Lemma edit_reachable_length__initialization : forall t x y,
  clos_refl_trans (list Z) (edit_swap t) x y -> Zlength y = Zlength x.
Proof.
  intros t x y H. induction H.
  - now apply edit_swap_length__initialization in H.
  - reflexivity.
  - congruence.
Qed.
Lemma edit_matches_bounds__initialization : forall x y,
  0 <= edit_matches x y <= Zlength x.
Proof.
  induction x as [|a x IH]; intros [|b y].
  - unfold edit_matches, sum. simpl. rewrite ?Zlength_nil. lia.
  - unfold edit_matches, sum. simpl. rewrite ?Zlength_nil. lia.
  - unfold edit_matches, sum. simpl. rewrite Zlength_cons.
    pose proof (Zlength_nonneg x). lia.
  - specialize (IH y).
    change (0 <= (if Z.eq_dec a b then 1 else 0) + edit_matches x y <= Zlength (a::x)).
    rewrite Zlength_cons. destruct (Z.eq_dec a b); lia.
Qed.
Lemma edit_bounded_max__initialization : forall (A : Type) (P : A -> Prop)
  (f : A -> Z) (n : nat),
  (exists x, P x) ->
  (forall x, P x -> 0 <= f x <= Z.of_nat n) ->
  exists x, P x /\ forall y, P y -> f y <= f x.
Proof.
  intros A P f n. induction n as [|n IH]; intros Hne Hb.
  - destruct Hne as [x Hx]. exists x. split; [exact Hx|].
    intros y Hy. pose proof (Hb x Hx). pose proof (Hb y Hy). lia.
  - destruct (classic (exists x, P x /\ f x = Z.of_nat (S n))) as [He|He].
    + destruct He as [x [Hx Hfx]]. exists x. split; [exact Hx|].
      intros y Hy. specialize (Hb y Hy). lia.
    + apply IH; [exact Hne|]. intros x Hx.
      specialize (Hb x Hx). split; [lia|].
      assert (f x <> Z.of_nat (S n)).
      { intro Hfx. apply He. exists x. auto. }
      lia.
Qed.
Lemma edit_spec_exists__initialization : forall s1 s2 t1 t2,
  exists optimum, edit_spec s1 s2 t1 t2 optimum.
Proof.
  intros s1 s2 t1 t2.
  destruct (edit_bounded_max__initialization
    (list Z * list Z)
    (fun p => clos_refl_trans (list Z) (edit_swap t1) s1 (fst p) /\
              clos_refl_trans (list Z) (edit_swap t2) s2 (snd p))
    (fun p => edit_matches (fst p) (snd p)) (length s1))
    as [p [Hp Hmax]].
  - exists (s1,s2). split; apply rt_refl.
  - intros [x y] [Hx Hy]. simpl in *.
    pose proof (edit_matches_bounds__initialization x y).
    pose proof (edit_reachable_length__initialization t1 s1 x Hx).
    rewrite !Zlength_correct in *. lia.
  - exists (edit_matches (fst p) (snd p)).
    unfold edit_spec, max_value_of_subset, max_object_of_subset.
    exists p. split; [split; assumption|reflexivity].
Qed.
Lemma edit_next_block__initialization : forall t lo,
  (forall k, 0 <= k < Zlength t -> Znth k t 0 = 48 \/ Znth k t 0 = 49) ->
  0 <= lo < Zlength t -> edit_boundary t lo ->
  exists hi, edit_block t lo hi /\ edit_boundary t hi.
Proof.
  intros t lo Hbin Hlo Hboundary.
  destruct (Hbin lo Hlo) as [Hz|Ho].
  - exists (lo+1). split.
    + unfold edit_block. split; [lia|]. split; [lia|]. left. auto.
    + unfold edit_boundary. right. right. left.
      replace (lo+1-1) with lo by lia. exact Hz.
  - destruct (edit_bounded_max__initialization Z
      (fun hi => lo < hi /\ hi <= Zlength t /\
          Forall (fun z => z = 49) (sublist lo hi t))
      (fun hi => hi) (length t)) as [hi [Hhi Hmax]].
    + exists (lo+1). split; [lia|]. split; [lia|].
      rewrite (sublist_single 0) by lia. constructor; [exact Ho|constructor].
    + intros hi [Hgt [Hle Hf]]. rewrite Zlength_correct in Hlo, Hle. lia.
    + destruct Hhi as [Hgt [Hle Hf]].
      assert (Hend : hi = Zlength t \/ Znth hi t 0 = 48).
      { destruct (Z.eq_dec hi (Zlength t)) as [Heq|Hneq]; [auto|].
        right. destruct (Hbin hi ltac:(lia)) as [H48|H49]; [exact H48|].
        assert (Hext : Forall (fun z => z = 49) (sublist lo (hi+1) t)).
        { rewrite (sublist_split lo (hi+1) hi) by lia.
          apply Forall_app. split; [exact Hf|].
          rewrite (sublist_single 0) by lia. constructor; [exact H49|constructor]. }
        specialize (Hmax (hi+1) ltac:(repeat split; try lia; exact Hext)). lia. }
      exists hi. split.
      * unfold edit_block. split; [lia|]. split; [lia|]. right. split.
        -- unfold edit_boundary in Hboundary.
           destruct Hboundary as [H0|[Hend0|[H48|H48]]]; [auto|lia|auto|congruence].
        -- auto.
      * unfold edit_boundary. destruct Hend; auto.
Qed.
Lemma edit_blockwise_reachable__initialization : forall t s x,
  (forall k, 0 <= k < Zlength t -> Znth k t 0 = 48 \/ Znth k t 0 = 49) ->
  edit_blockwise s t x ->
  clos_refl_trans (list Z) (edit_swap t) s x.
Proof.
  intros t s x Hbin [Hst [Hxs Hp]].
  assert (Hmain : forall n lo,
    Zlength t - lo = Z.of_nat n -> 0 <= lo <= Zlength t ->
    edit_boundary t lo ->
    clos_refl_trans (list Z) (edit_swap t)
      (sublist 0 lo x ++ sublist lo (Zlength s) s) x).
  { intro n. induction n using lt_wf_ind. intros lo Hn Hlo Hboundary.
    destruct (Z.eq_dec lo (Zlength t)) as [Heq|Hneq].
    - subst lo.
      rewrite (sublist_self x) by lia.
      rewrite Zsublist_nil by lia. rewrite app_nil_r. apply rt_refl.
    - destruct (edit_next_block__initialization t lo Hbin ltac:(lia) Hboundary)
        as [hi [Hb Hbd]].
      pose proof Hb as Hparts. unfold edit_block in Hparts.
      destruct Hparts as [[Hlo0 Hlohi] [Hhit Hkind]].
      assert (Hreach : clos_refl_trans (list Z) (edit_swap t)
          (sublist 0 lo x ++ sublist lo (Zlength s) s)
          (sublist 0 hi x ++ sublist hi (Zlength s) s)).
      { rewrite (sublist_split lo (Zlength s) hi s) by lia.
        rewrite (sublist_split 0 hi lo x) by lia.
        rewrite <- app_assoc.
        destruct Hkind as [[Hone H48]|[Hleft [Hright H49]]].
        - pose proof (Hp lo hi Hb) as Hperm.
          rewrite Hone in Hperm.
          rewrite !(sublist_single 0) in Hperm by lia.
          apply Permutation_length_1 in Hperm.
          rewrite Hone.
          rewrite !(sublist_single 0) by lia. rewrite Hperm. apply rt_refl.
        - apply edit_permutation_movable__initialization.
          + exact (Hp lo hi Hb).
          + rewrite !Zlength_app, !Zlength_sublist by lia. lia.
          + intros k Hk. rewrite !Zlength_sublist in Hk by lia.
            pose proof (proj1 (Forall_Znth (fun z => z=49) 0 (sublist lo hi t))
              H49 (k-lo) ltac:(rewrite Zlength_sublist by lia; lia)) as H49k.
            rewrite Znth_sublist in H49k by lia.
            replace (k-lo+lo) with k in H49k by lia. exact H49k. }
      eapply rt_trans; [exact Hreach|].
      apply (H (Z.to_nat (Zlength t-hi))).
      + lia.
      + lia.
      + lia.
      + exact Hbd. }
  specialize (Hmain (length t) 0 ltac:(rewrite Zlength_correct; lia)
    ltac:(pose proof (Zlength_nonneg t); lia) (or_introl eq_refl)).
  rewrite Zsublist_nil, app_nil_l, (sublist_self s) in Hmain by (try reflexivity; lia).
  exact Hmain.
Qed.
Lemma edit_two_decomposition__initialization : forall (s : list Z) k,
  (S k < length s)%nat ->
  exists pre a b post, s = pre ++ a :: b :: post /\ length pre = k.
Proof.
  intros s k. revert s. induction k as [|k IH]; intros s Hk.
  - destruct s as [|a [|b post]]; simpl in Hk; try lia.
    exists (@nil Z), a, b, post. auto.
  - destruct s as [|c s]; simpl in Hk; [lia|].
    destruct (IH s ltac:(lia)) as [pre [a [b [post [Heq Hlen]]]]].
    exists (c::pre), a, b, post. simpl. split; [now rewrite Heq|lia].
Qed.
Lemma edit_sublist_adjacent_permutation__initialization : forall (pre : list Z) a b post lo hi,
  (hi <= length pre \/ length pre + 2 <= lo \/
   (lo <= length pre /\ length pre + 2 <= hi))%nat ->
  Permutation (skipn lo (firstn hi (pre ++ a :: b :: post)))
              (skipn lo (firstn hi (pre ++ b :: a :: post))).
Proof.
  induction pre as [|c pre IH]; intros a b post lo hi Hsep.
  - simpl length in Hsep. destruct Hsep as [Hend|[Hstart|[Hlo Hhi]]].
    + assert (hi=0)%nat by lia. subst hi. simpl. apply Permutation_refl.
    + destruct lo as [|[|lo]]; try lia.
      destruct hi as [|[|hi]]; simpl; apply Permutation_refl.
    + assert (lo=0)%nat by lia. subst lo.
      destruct hi as [|[|hi]]; try lia. simpl. apply perm_swap.
  - destruct hi as [|hi]; [simpl; apply Permutation_refl|].
    destruct lo as [|lo]; simpl.
    + apply perm_skip. apply (IH a b post 0%nat hi). simpl length in Hsep. lia.
    + apply (IH a b post lo hi). simpl length in Hsep. lia.
Qed.
Lemma edit_swap_preserves_block__initialization : forall t x y lo hi,
  edit_swap t x y -> edit_block t lo hi ->
  Permutation (sublist lo hi x) (sublist lo hi y).
Proof.
  intros t x y lo hi [k [Hk [Hke [Htx [H49k [H49k1 Hy]]]]]] Hb.
  destruct (edit_two_decomposition__initialization x (Z.to_nat k))
    as [pre [a [b [post [Hx Hplen]]]]].
  - rewrite Zlength_correct in Hke. lia.
  - assert (Hkp : k = Zlength pre) by (rewrite Zlength_correct; lia).
    subst x. rewrite Hkp, edit_adjacent_value__initialization in Hy. subst y.
    assert (Hsep : hi <= k \/ k+2 <= lo \/ (lo <= k /\ k+2 <= hi)).
    { destruct Hb as [[Hlo Hlt] [Hhi [[Hone H48]|[Hleft [Hright Hmov]]]]].
      - assert (lo <> k) by congruence.
        assert (lo <> k+1) by congruence. lia.
      - assert (lo <> k+1).
        { intro Heq. destruct Hleft as [H0|H48]; [lia|].
          replace (lo-1) with k in H48 by lia. congruence. }
        assert (hi <> k+1).
        { intro Heq. destruct Hright as [Hend|H48]; [lia|]. congruence. }
        lia. }
    unfold sublist. apply edit_sublist_adjacent_permutation__initialization.
    rewrite Zlength_correct in Hkp.
    destruct Hb as [[Hlo Hlt] [Hhi Hkind]]. lia.
Qed.
Lemma edit_swap_blockwise__initialization : forall t s x,
  Zlength s = Zlength t ->
  clos_refl_trans (list Z) (edit_swap t) s x -> edit_blockwise s t x.
Proof.
  intros t s x Hlen Hreach. split; [exact Hlen|]. split.
  - exact (edit_reachable_length__initialization t s x Hreach).
  - intros lo hi Hb. clear Hlen. induction Hreach.
    + apply edit_swap_preserves_block__initialization with (t:=t); assumption.
    + apply Permutation_refl.
    + eapply Permutation_trans; eauto.
Qed.
Lemma edit_initial_residual__initialization : forall s t x,
  edit_residual s t 0 0 [0;0] x <-> edit_blockwise s t x.
Proof.
  intros s t x. unfold edit_residual.
  split.
  - intros [head [tail [Hx [Hhead [Hbin [H48 [H49 Htail]]]]]]].
    assert (head = (@nil Z)).
    { destruct head as [|a head]; [reflexivity|].
      rewrite Zlength_cons in Hhead. pose proof (Zlength_nonneg head). lia. }
    subst head. simpl in Hx. subst x.
    rewrite !(sublist_self) in Htail by reflexivity. exact Htail.
  - intros Hb. exists (@nil Z), x.
    split; [reflexivity|]. split; [reflexivity|].
    split; [constructor|]. split; [reflexivity|]. split; [reflexivity|].
    rewrite !sublist_self by reflexivity. exact Hb.
Qed.
Lemma edit_initial_frontier__initialization : forall u v p q,
  Zlength u = Zlength p -> Zlength v = Zlength q ->
  (forall k, 0 <= k < Zlength p -> Znth k p 0 = 48 \/ Znth k p 0 = 49) ->
  (forall k, 0 <= k < Zlength q -> Znth k q 0 = 48 \/ Znth k q 0 = 49) ->
  edit_frontier u v p q 0 0 0 [0;0] [0;0] 0.
Proof.
  intros u v p q Hup Hvq Hbp Hbq.
  destruct (edit_spec_exists__initialization u v p q) as [opt Hopt].
  exists opt. split; [exact Hopt|].
  unfold edit_spec, max_value_of_subset, max_object_of_subset in Hopt.
  destruct Hopt as [pair [[Hpair Hupper] Hvalue]].
  unfold max_value_of_subset, max_object_of_subset.
  exists pair. split; [split|].
  - destruct Hpair as [Hr1 Hr2]. split;
      apply edit_initial_residual__initialization.
    + apply edit_swap_blockwise__initialization; assumption.
    + apply edit_swap_blockwise__initialization; assumption.
  - intros [x y] [Hx Hy]. simpl in *.
    apply edit_initial_residual__initialization in Hx, Hy.
    pose proof (edit_blockwise_reachable__initialization p u x Hbp Hx) as Hr1.
    pose proof (edit_blockwise_reachable__initialization q v y Hbq Hy) as Hr2.
    specialize (Hupper (x,y) (conj Hr1 Hr2)). simpl in Hupper. lia.
  - simpl. exact Hvalue.
Qed.
Lemma edit_initial_stock__initialization : forall t,
  edit_stock t 0 0 [0;0].
Proof.
  intros t. unfold edit_stock.
  split; [lia|]. split; [apply Zlength_nonneg|].
  split; [reflexivity|].
  split; [change (0 <= 0); lia|].
  split; [change (0 <= 0); lia|].
  split; [reflexivity|].
  unfold edit_boundary. left. reflexivity.
Qed.
Lemma edit_count_cons__greedy : forall z xs ch,
 edit_count (z::xs) ch = (if Z.eq_dec z ch then 1 else 0) + edit_count xs ch.
Proof. reflexivity. Qed.
Lemma edit_matches_cons__greedy : forall a b x y,
 edit_matches (a::x) (b::y) = (if Z.eq_dec a b then 1 else 0) + edit_matches x y.
Proof. reflexivity. Qed.
Lemma edit_count_nonnegative__greedy : forall xs ch, 0 <= edit_count xs ch.
Proof.
 intros xs ch; induction xs as [|a xs IH]; [cbv [edit_count ListLib.sum map fold_right]; lia|].
 rewrite edit_count_cons__greedy; destruct (Z.eq_dec a ch); lia.
Qed.
Lemma edit_count_positive_in__greedy : forall xs ch,
 0 < edit_count xs ch -> In ch xs.
Proof.
 intros xs ch; induction xs as [|a xs IH]; [cbv [edit_count ListLib.sum map fold_right]; lia|].
 rewrite edit_count_cons__greedy; destruct (Z.eq_dec a ch); subst; simpl; auto.
Qed.
Lemma edit_count_permutation__greedy : forall xs ys ch,
 Permutation xs ys -> edit_count xs ch = edit_count ys ch.
Proof.
 intros xs ys ch H; induction H.
 - reflexivity.
 - rewrite !edit_count_cons__greedy, IHPermutation; reflexivity.
 - rewrite !edit_count_cons__greedy; lia.
 - congruence.
Qed.
Lemma edit_matches_symmetric__greedy : forall x y,
 edit_matches x y = edit_matches y x.
Proof.
 induction x as [|a x IH]; intros [|b y]; try reflexivity.
 rewrite !edit_matches_cons__greedy, IH.
 destruct (Z.eq_dec a b), (Z.eq_dec b a); congruence.
Qed.
Lemma edit_matches_change_one__greedy : forall pref x a b suf,
 edit_matches x (pref ++ a::suf) <= edit_matches x (pref ++ b::suf) + 1.
Proof.
 induction pref as [|p pref IH]; intros [|z x] a b suf.
 - change (0<=0+1); lia.
 - cbn [app]; rewrite !edit_matches_cons__greedy.
   destruct (Z.eq_dec z a), (Z.eq_dec z b); lia.
 - change (0<=0+1); lia.
 - cbn [app]; rewrite !edit_matches_cons__greedy.
   specialize (IH x a b suf); lia.
Qed.
Lemma edit_swap_heads__greedy : forall (a b:Z) pref suf,
 Permutation (a :: pref ++ b :: suf) (b :: pref ++ a :: suf).
Proof.
 intros a b pref suf.
 eapply Permutation_trans.
 - apply perm_skip. apply Permutation_sym. apply Permutation_middle.
 - eapply Permutation_trans.
   + apply perm_swap.
   + apply perm_skip. apply Permutation_middle.
Qed.
Lemma edit_binary_equal_other__greedy : forall a b ch,
 (ch=48 \/ ch=49) -> (a=48 \/ a=49) -> (b=48 \/ b=49) ->
 a<>ch -> b<>ch -> a=b.
Proof. intros; lia. Qed.
Lemma edit_residual_exchange__greedy : forall h1 h2 t1 t2 ch,
 (ch=48 \/ ch=49) ->
 Forall (fun z => z=48 \/ z=49) h1 ->
 Forall (fun z => z=48 \/ z=49) h2 ->
 In ch h1 -> In ch h2 ->
 exists r1 r2,
 Permutation h1 (ch::r1) /\ Permutation h2 (ch::r2) /\
 edit_matches (h1++t1) (h2++t2) <=
 1 + edit_matches (r1++t1) (r2++t2).
Proof.
 induction h1 as [|a h1 IH]; intros h2 t1 t2 ch Hch Hb1 Hb2 Hin1 Hin2;
 [contradiction|].
 destruct h2 as [|b h2]; [contradiction|].
 inversion Hb1 as [|? ? Ha Hh1]; subst.
 inversion Hb2 as [|? ? Hb Hh2]; subst.
 destruct (Z.eq_dec a ch) as [Ea|Na]; destruct (Z.eq_dec b ch) as [Eb|Nb].
 - subst a b; exists h1,h2; repeat split; try apply Permutation_refl.
   cbn [app]; rewrite edit_matches_cons__greedy; destruct (Z.eq_dec ch ch); lia.
 - subst a. assert (Hin : In ch h2) by (destruct Hin2; congruence || assumption).
   apply in_split in Hin; destruct Hin as [pref [suf E]]; subst h2.
   exists h1, (pref++b::suf); repeat split; try apply Permutation_refl.
   + apply edit_swap_heads__greedy.
   + cbn [app]; rewrite edit_matches_cons__greedy.
     destruct (Z.eq_dec ch b); [congruence|].
     rewrite <- !app_assoc; cbn [app].
     pose proof (edit_matches_change_one__greedy pref (h1++t1) ch b (suf++t2)); lia.
 - subst b. assert (Hin : In ch h1) by (destruct Hin1; congruence || assumption).
   apply in_split in Hin; destruct Hin as [pref [suf E]]; subst h1.
   exists (pref++a::suf), h2; repeat split; try apply Permutation_refl.
   + apply edit_swap_heads__greedy.
   + cbn [app]; rewrite edit_matches_cons__greedy.
     destruct (Z.eq_dec a ch); [congruence|].
     rewrite (edit_matches_symmetric__greedy ((pref++ch::suf)++t1) (h2++t2)).
     rewrite (edit_matches_symmetric__greedy ((pref++a::suf)++t1) (h2++t2)).
     rewrite <- !app_assoc; cbn [app].
     pose proof (edit_matches_change_one__greedy pref (h2++t2) ch a (suf++t1)); lia.
 - assert (Eab:a=b) by (exact (edit_binary_equal_other__greedy a b ch Hch Ha Hb Na Nb)).
   assert (Hin1':In ch h1) by (destruct Hin1; congruence || assumption).
   assert (Hin2':In ch h2) by (destruct Hin2; congruence || assumption).
   destruct (IH h2 t1 t2 ch Hch Hh1 Hh2 Hin1' Hin2')
    as [r1 [r2 [Hp1 [Hp2 Hscore]]]].
   exists (a::r1), (b::r2); repeat split.
   + eapply Permutation_trans; [apply perm_skip; exact Hp1|apply perm_swap].
   + eapply Permutation_trans; [apply perm_skip; exact Hp2|apply perm_swap].
   + cbn [app]; rewrite !edit_matches_cons__greedy.
     subst b; destruct (Z.eq_dec a a); lia.
Qed.
Lemma edit_stock_decrement__greedy : forall t i e c k,
 (k=0 \/ k=1) -> 0 < Znth k c 0 ->
 edit_stock t i e c ->
 edit_stock t (i+1) e (replace_Znth k (Znth k c 0-1) c).
Proof.
 intros t i e c k Hk Hpos Hstock.
 unfold edit_stock in *.
 destruct Hstock as [Hi [He [Hlen [H0 [H1 [Hsum Hb]]]]]].
 destruct c as [|a [|b r]].
 - rewrite Zlength_nil in Hlen; lia.
 - rewrite Zlength_cons, Zlength_nil in Hlen; lia.
 - destruct Hk as [-> | ->]; cbv [Znth replace_Znth replace_nth nth Z.to_nat Pos.to_nat Pos.iter_op] in *;
   repeat split; auto; try lia;
   rewrite !Zlength_cons in *; lia.
Qed.
Lemma edit_residual_cons_iff__greedy : forall s t i e c x k,
 (k=0 \/ k=1) -> i<e -> Zlength c=2 ->
 (edit_residual s t i e c ((48+k)::x) <->
 edit_residual s t (i+1) e (replace_Znth k (Znth k c 0-1) c) x).
Proof.
 intros s t i e c x k Hk Hie Hlen.
 destruct c as [|a [|b r]].
 - rewrite Zlength_nil in Hlen; lia.
 - rewrite Zlength_cons, Zlength_nil in Hlen; lia.
 - destruct Hk as [-> | ->]; cbv [Znth replace_Znth replace_nth nth Z.to_nat Pos.to_nat Pos.iter_op];
   unfold edit_residual; cbv [Znth nth Z.to_nat Pos.to_nat Pos.iter_op]; split.
   + intros [h [tail [E [Hl [Hbin [Hc0 [Hc1 Htail]]]]]]].
     destruct h as [|z h]; [rewrite Zlength_nil in Hl; lia|].
     cbn [app] in E; inversion E; subst z x.
     exists h,tail; split; [reflexivity|].
     split; [rewrite Zlength_cons in Hl; lia|].
     split; [inversion Hbin; assumption|].
     split.
     * change (1+edit_count h 48=a) in Hc0; lia.
     * split.
       -- change (edit_count h 49=b) in Hc1; exact Hc1.
       -- exact Htail.
   + intros [h [tail [E [Hl [Hbin [Hc0 [Hc1 Htail]]]]]]].
     subst x; exists (48::h),tail; split; [reflexivity|].
     split; [rewrite Zlength_cons; lia|].
     split; [constructor; [auto|exact Hbin]|].
     split.
     * change (1+edit_count h 48=a); lia.
     * split.
       -- change (edit_count h 49=b); exact Hc1.
       -- exact Htail.
   + intros [h [tail [E [Hl [Hbin [Hc0 [Hc1 Htail]]]]]]].
     destruct h as [|z h]; [rewrite Zlength_nil in Hl; lia|].
     cbn [app] in E; inversion E; subst z x.
     exists h,tail; split; [reflexivity|].
     split; [rewrite Zlength_cons in Hl; lia|].
     split; [inversion Hbin; assumption|].
     split.
     * change (edit_count h 48=a) in Hc0; exact Hc0.
     * split.
       -- change (1+edit_count h 49=b) in Hc1; lia.
       -- exact Htail.
   + intros [h [tail [E [Hl [Hbin [Hc0 [Hc1 Htail]]]]]]].
     subst x; exists (49::h),tail; split; [reflexivity|].
     split; [rewrite Zlength_cons; lia|].
     split; [constructor; [auto|exact Hbin]|].
     split.
     * change (edit_count h 48=a); exact Hc0.
     * split.
       -- change (1+edit_count h 49=b); lia.
       -- exact Htail.
Qed.
Lemma edit_residual_rehead__greedy : forall s t i e c h h' tail,
 Zlength h=e-i -> Forall (fun z => z=48 \/ z=49) h ->
 edit_count h 48=Znth 0 c 0 -> edit_count h 49=Znth 1 c 0 ->
 edit_blockwise (sublist e (Zlength s) s) (sublist e (Zlength t) t) tail ->
 Permutation h h' -> edit_residual s t i e c (h'++tail).
Proof.
 intros s t i e c h h' tail Hl Hb H0 H1 Htail Hp.
 exists h',tail; split; [reflexivity|].
 split.
 - rewrite !Zlength_correct in *.
   rewrite <- (Permutation_length Hp); exact Hl.
 - split.
   + eapply Permutation_Forall; eauto.
   + split.
     * rewrite <- (edit_count_permutation__greedy h h' 48 Hp); exact H0.
     * split.
       -- rewrite <- (edit_count_permutation__greedy h h' 49 Hp); exact H1.
       -- exact Htail.
Qed.
Lemma edit_binary_no_other__greedy : forall h k,
 (k=0 \/ k=1) -> Forall (fun z => z=48 \/ z=49) h ->
 edit_count h (49-k)=0 -> Forall (fun z => z=48+k) h.
Proof.
 intros h k Hk; destruct Hk as [-> | ->];
 induction h as [|a h IH]; intros Hb Hc; [constructor| |constructor|].
 - inversion Hb as [|? ? Ha Htail]; subst.
   destruct Ha as [E|E]; subst a.
   + change (edit_count h 49=0) in Hc.
     constructor; [reflexivity|apply IH; assumption].
   + change (1+edit_count h 49=0) in Hc.
     pose proof (edit_count_nonnegative__greedy h 49); lia.
 - inversion Hb as [|? ? Ha Htail]; subst.
   destruct Ha as [E|E]; subst a.
   + change (1+edit_count h 48=0) in Hc.
     pose proof (edit_count_nonnegative__greedy h 48); lia.
   + change (edit_count h 48=0) in Hc.
     constructor; [reflexivity|apply IH; assumption].
Qed.
Lemma edit_residual_pair_exchange__greedy : forall s1 s2 t1 t2 i e1 e2 c1 c2 x y k1 k2,
 (k1=0 \/ k1=1) -> (k2=0 \/ k2=1) ->
 i<e1 -> i<e2 -> Zlength c1=2 -> Zlength c2=2 ->
 0<Znth k1 c1 0 -> 0<Znth k2 c2 0 ->
 (k1=k2 \/ (Znth (1-k1) c1 0=0 /\ Znth (1-k2) c2 0=0)) ->
 edit_residual s1 t1 i e1 c1 x -> edit_residual s2 t2 i e2 c2 y ->
 exists rx ry,
 edit_residual s1 t1 (i+1) e1 (replace_Znth k1 (Znth k1 c1 0-1) c1) rx /\
 edit_residual s2 t2 (i+1) e2 (replace_Znth k2 (Znth k2 c2 0-1) c2) ry /\
 edit_matches x y <= (if Z.eq_dec k1 k2 then 1 else 0)+edit_matches rx ry.
Proof.
 intros s1 s2 t1 t2 i e1 e2 c1 c2 x y k1 k2
 Hk1 Hk2 Hi1 Hi2 Hlen1 Hlen2 Hpos1 Hpos2 Hchoice
 [h1 [tail1 [Ex [Hl1 [Hb1 [H01 [H11 Ht1]]]]]]]
 [h2 [tail2 [Ey [Hl2 [Hb2 [H02 [H12 Ht2]]]]]]].
 subst x y.
 destruct Hchoice as [E|[Hz1 Hz2]].
 - subst k2.
   assert (Hch:48+k1=48 \/ 48+k1=49) by lia.
   assert (Hin1:In (48+k1) h1).
   { apply edit_count_positive_in__greedy.
     destruct Hk1 as [-> | ->].
     - change (0<edit_count h1 48); rewrite H01; exact Hpos1.
     - change (0<edit_count h1 49); rewrite H11; exact Hpos1. }
   assert (Hin2:In (48+k1) h2).
   { apply edit_count_positive_in__greedy.
     destruct Hk1 as [-> | ->].
     - change (0<edit_count h2 48); rewrite H02; exact Hpos2.
     - change (0<edit_count h2 49); rewrite H12; exact Hpos2. }
   destruct (edit_residual_exchange__greedy h1 h2 tail1 tail2 (48+k1)
     Hch Hb1 Hb2 Hin1 Hin2) as [r1 [r2 [Hp1 [Hp2 Hscore]]]].
   exists (r1++tail1),(r2++tail2); split.
   + apply (proj1 (edit_residual_cons_iff__greedy s1 t1 i e1 c1 (r1++tail1) k1 Hk1 Hi1 Hlen1)).
     change (edit_residual s1 t1 i e1 c1 (((48+k1)::r1)++tail1)).
     eapply edit_residual_rehead__greedy; eauto.
   + split.
     * apply (proj1 (edit_residual_cons_iff__greedy s2 t2 i e2 c2 (r2++tail2) k1 Hk1 Hi2 Hlen2)).
       change (edit_residual s2 t2 i e2 c2 (((48+k1)::r2)++tail2)).
       eapply edit_residual_rehead__greedy; eauto.
     * destruct (Z.eq_dec k1 k1); [exact Hscore|congruence].
 - assert (Hforce1:Forall (fun z=>z=48+k1) h1).
   { apply edit_binary_no_other__greedy; auto.
     destruct Hk1 as [-> | ->].
     - change (edit_count h1 49=0); rewrite H11; exact Hz1.
     - change (edit_count h1 48=0); rewrite H01; exact Hz1. }
   assert (Hforce2:Forall (fun z=>z=48+k2) h2).
   { apply edit_binary_no_other__greedy; auto.
     destruct Hk2 as [-> | ->].
     - change (edit_count h2 49=0); rewrite H12; exact Hz2.
     - change (edit_count h2 48=0); rewrite H02; exact Hz2. }
   destruct h1 as [|a r1]; [rewrite Zlength_nil in Hl1; lia|].
   destruct h2 as [|b r2]; [rewrite Zlength_nil in Hl2; lia|].
   inversion Hforce1; inversion Hforce2; subst a b.
   exists (r1++tail1),(r2++tail2); split.
   + apply (proj1 (edit_residual_cons_iff__greedy s1 t1 i e1 c1 (r1++tail1) k1 Hk1 Hi1 Hlen1)).
     change (edit_residual s1 t1 i e1 c1 (((48+k1)::r1)++tail1)).
     eapply edit_residual_rehead__greedy; eauto; apply Permutation_refl.
   + split.
     * apply (proj1 (edit_residual_cons_iff__greedy s2 t2 i e2 c2 (r2++tail2) k2 Hk2 Hi2 Hlen2)).
       change (edit_residual s2 t2 i e2 c2 (((48+k2)::r2)++tail2)).
     eapply edit_residual_rehead__greedy; eauto; apply Permutation_refl.
     * cbn [app]; rewrite edit_matches_cons__greedy.
       destruct (Z.eq_dec (48+k1) (48+k2)), (Z.eq_dec k1 k2); lia.
Qed.
Lemma edit_frontier_step__greedy : forall s1 s2 t1 t2 i e1 e2 c1 c2 answer k1 k2,
 (k1=0 \/ k1=1) -> (k2=0 \/ k2=1) -> i<e1 -> i<e2 ->
 Zlength c1=2 -> Zlength c2=2 ->
 0<Znth k1 c1 0 -> 0<Znth k2 c2 0 ->
 (k1=k2 \/ (Znth (1-k1) c1 0=0 /\ Znth (1-k2) c2 0=0)) ->
 edit_frontier s1 s2 t1 t2 i e1 e2 c1 c2 answer ->
 edit_frontier s1 s2 t1 t2 (i+1) e1 e2
 (replace_Znth k1 (Znth k1 c1 0-1) c1)
 (replace_Znth k2 (Znth k2 c2 0-1) c2)
 (answer+(if Z.eq_dec k1 k2 then 1 else 0)).
Proof.
 intros s1 s2 t1 t2 i e1 e2 c1 c2 answer k1 k2
 Hk1 Hk2 Hi1 Hi2 Hlen1 Hlen2 Hpos1 Hpos2 Hchoice
 [opt [Hspec Hmax]].
 unfold max_value_of_subset, max_object_of_subset in Hmax.
 destruct Hmax as [[x y] [[Hres Hupper] Eopt]].
 change (edit_residual s1 t1 i e1 c1 x /\ edit_residual s2 t2 i e2 c2 y) in Hres.
 change (answer+edit_matches x y=opt) in Eopt.
 destruct Hres as [Hx Hy].
 destruct (edit_residual_pair_exchange__greedy s1 s2 t1 t2 i e1 e2 c1 c2 x y k1 k2
 Hk1 Hk2 Hi1 Hi2 Hlen1 Hlen2 Hpos1 Hpos2 Hchoice Hx Hy)
 as [rx [ry [Hrx [Hry Hscore]]]].
 assert (Hlift:forall xx yy,
 edit_residual s1 t1 (i+1) e1 (replace_Znth k1 (Znth k1 c1 0-1) c1) xx ->
 edit_residual s2 t2 (i+1) e2 (replace_Znth k2 (Znth k2 c2 0-1) c2) yy ->
 answer+(if Z.eq_dec k1 k2 then 1 else 0)+edit_matches xx yy <= opt).
 { intros xx yy Hxx Hyy.
   pose proof (proj2 (edit_residual_cons_iff__greedy s1 t1 i e1 c1 xx k1 Hk1 Hi1 Hlen1) Hxx) as Hcx.
   pose proof (proj2 (edit_residual_cons_iff__greedy s2 t2 i e2 c2 yy k2 Hk2 Hi2 Hlen2) Hyy) as Hcy.
   specialize (Hupper (((48+k1)::xx),((48+k2)::yy)) (conj Hcx Hcy)).
   change (answer+edit_matches ((48+k1)::xx) ((48+k2)::yy) <= answer+edit_matches x y) in Hupper.
   rewrite edit_matches_cons__greedy in Hupper.
   destruct (Z.eq_dec k1 k2), (Z.eq_dec (48+k1) (48+k2)); lia. }
 exists opt; split; [exact Hspec|].
 unfold max_value_of_subset, max_object_of_subset.
 exists (rx,ry); split.
 - split; [split; assumption|].
   intros [xx yy] [Hxx Hyy].
   change (answer+(if Z.eq_dec k1 k2 then 1 else 0)+edit_matches xx yy <= answer+(if Z.eq_dec k1 k2 then 1 else 0)+edit_matches rx ry).
   pose proof (Hlift xx yy Hxx Hyy).
   pose proof (Hlift rx ry Hrx Hry); lia.
 - change (answer+(if Z.eq_dec k1 k2 then 1 else 0)+edit_matches rx ry=opt).
   pose proof (Hlift rx ry Hrx Hry); lia.
Qed.
Lemma edit_count_occ__refresh : forall s ch,
  edit_count s ch = Z.of_nat (count_occ Z.eq_dec s ch).
Proof.
  induction s as [|a s IH]; intros ch.
  - reflexivity.
  - change ((if Z.eq_dec a ch then 1 else 0) + edit_count s ch =
       Z.of_nat (if Z.eq_dec a ch then S (count_occ Z.eq_dec s ch)
                 else count_occ Z.eq_dec s ch)).
    destruct (Z.eq_dec a ch); rewrite ?Nat2Z.inj_succ, IH; lia.
Qed.
Lemma edit_binary_counts_permutation__refresh : forall s x,
  Forall (fun z => z = 48 \/ z = 49) s ->
  Forall (fun z => z = 48 \/ z = 49) x ->
  edit_count s 48 = edit_count x 48 ->
  edit_count s 49 = edit_count x 49 -> Permutation s x.
Proof.
  intros s x Hs Hx H0 H1. apply (proj2 (Permutation_count_occ Z.eq_dec s x)).
  intros ch. destruct (Z.eq_dec ch 48) as [->|H48].
  - rewrite !edit_count_occ__refresh in H0. lia.
  - destruct (Z.eq_dec ch 49) as [->|H49].
    + rewrite !edit_count_occ__refresh in H1. lia.
    + assert (Hs0 : count_occ Z.eq_dec s ch = O).
      { apply count_occ_not_In. intro Hin. rewrite Forall_forall in Hs.
        destruct (Hs ch Hin); contradiction. }
      assert (Hx0 : count_occ Z.eq_dec x ch = O).
      { apply count_occ_not_In. intro Hin. rewrite Forall_forall in Hx.
        destruct (Hx ch Hin); contradiction. }
      congruence.
Qed.
Lemma edit_slice_index__refresh : forall t a b j,
  0 <= a <= j -> j < b ->
  Znth (j-a) (sublist a b t) 0 = Znth j t 0.
Proof.
  intros. rewrite Znth_sublist by lia. f_equal. lia.
Qed.
Lemma edit_slice_slice__refresh : forall (s : list Z) a b l h,
  0 <= a -> 0 <= l <= h -> h <= b-a ->
  sublist l h (sublist a b s) = sublist (a+l) (a+h) s.
Proof.
  intros. rewrite Zsublist_Zsublist by lia. f_equal; lia.
Qed.
Lemma edit_movable_point__refresh : forall t a b j,
  0 <= a <= j -> j < b -> b <= Zlength t ->
  Forall (fun z => z = 49) (sublist a b t) -> Znth j t 0 = 49.
Proof.
  intros t a b j Ha Hj Hb HF. rewrite (Forall_Znth _ 0 _) in HF.
  specialize (HF (j-a)). rewrite Zlength_sublist in HF by lia.
  rewrite edit_slice_index__refresh in HF by lia. apply HF. lia.
Qed.
Lemma edit_block_shift_out__refresh : forall t a l h,
  0 <= a <= l -> edit_block t l h ->
  edit_block (sublist a (Zlength t) t) (l-a) (h-a).
Proof.
  intros t a l h Ha [Hl [Hh Hb]]. unfold edit_block.
  rewrite Zlength_sublist by lia. split; [lia|]. split; [lia|].
  destruct Hb as [[He Hz]|[[Hs|Hs] [Hr HF]]].
  - left. split; [lia|]. rewrite edit_slice_index__refresh by lia. exact Hz.
  - right. split; [left; lia|]. split.
    + destruct (Z.eq_dec h (Zlength t)) as [Heq|Hne]; [left; lia|right].
      rewrite edit_slice_index__refresh by lia. destruct Hr; congruence.
    + rewrite edit_slice_slice__refresh by lia.
      replace (a + (l-a)) with l by lia.
      replace (a + (h-a)) with h by lia. exact HF.
  - right. split.
    + destruct (Z.eq_dec l a) as [->|Hne]; [left; lia|right].
      replace (l-a-1) with ((l-1)-a) by lia.
      rewrite edit_slice_index__refresh by lia. exact Hs.
    + split.
      * destruct (Z.eq_dec h (Zlength t)) as [Heq|Hne]; [left; lia|right].
        rewrite edit_slice_index__refresh by lia. destruct Hr; congruence.
      * rewrite edit_slice_slice__refresh by lia.
        replace (a + (l-a)) with l by lia.
        replace (a + (h-a)) with h by lia. exact HF.
Qed.
Lemma edit_block_shift_in__refresh : forall t a l h,
  0 <= a <= Zlength t -> edit_boundary t a ->
  edit_block (sublist a (Zlength t) t) l h ->
  edit_block t (a+l) (a+h).
Proof.
  intros t a l h Ha Hboundary [Hl [Hh Hb]].
  rewrite Zlength_sublist in Hh by lia. unfold edit_block.
  split; [lia|]. split; [lia|].
  destruct Hb as [[He Hz]|[Hs [Hr HF]]].
  - left. split; [lia|]. rewrite Znth_sublist in Hz by lia.
    replace (l+a) with (a+l) in Hz by lia. exact Hz.
  - right. rewrite edit_slice_slice__refresh in HF by lia.
    split.
    + destruct (Z.eq_dec l 0) as [Hs0|Hs0].
      * subst l. simpl in HF. replace (a+0) with a in * by lia.
        unfold edit_boundary in Hboundary.
        destruct Hboundary as [H0|[Hend|[Hprev|Hcur]]].
        -- left. exact H0.
        -- lia.
        -- right. exact Hprev.
        -- pose proof (edit_movable_point__refresh t a (a+h) a ltac:(lia) ltac:(lia) ltac:(lia) HF). congruence.
      * right. destruct Hs as [Hs|Hs]; [contradiction|].
        rewrite Znth_sublist in Hs by lia.
        replace (l-1+a) with (a+l-1) in Hs by lia. exact Hs.
    + split.
      * destruct (Z.eq_dec h (Zlength t-a)) as [Heq|Hne]; [left; lia|right].
        destruct Hr as [Hr|Hr]; [rewrite Zlength_sublist in Hr by lia; lia|].
        rewrite Znth_sublist in Hr by lia.
        replace (h+a) with (a+h) in Hr by lia. exact Hr.
      * exact HF.
Qed.
Lemma edit_blocks_order__refresh : forall t a b l h,
  edit_block t a b -> edit_block t l h -> a <= l ->
  (l = a /\ h = b) \/ b <= l.
Proof.
  intros t a b l h B1 B2 Hal.
  destruct (Z_le_dec b l) as [Hsep|Hinter]; [right; exact Hsep|left].
  destruct B1 as [Hab [Hb D1]]. destruct B2 as [Hlh [Hh D2]].
  assert (Hla : l=a).
  { destruct D1 as [[He Hz]|[Hleft [Hright HF]]].
    - lia.
    - destruct (Z.eq_dec l a) as [Heq|Hne]; [exact Heq|].
      destruct D2 as [[He Hz]|[[He|Hz] [Hr HF2]]].
      + pose proof (edit_movable_point__refresh t a b l ltac:(lia) ltac:(lia) Hb HF). congruence.
      + lia.
      + pose proof (edit_movable_point__refresh t a b (l-1) ltac:(lia) ltac:(lia) Hb HF). congruence. }
  subst l. split; [reflexivity|].
  destruct D1 as [[He Hz]|[Hleft [Hright HF]]];
  destruct D2 as [[He2 Hz2]|[Hleft2 [Hright2 HF2]]].
  - lia.
  - pose proof (edit_movable_point__refresh t a h a ltac:(lia) ltac:(lia) Hh HF2). congruence.
  - pose proof (edit_movable_point__refresh t a b a ltac:(lia) ltac:(lia) Hb HF). congruence.
  - destruct (Z_lt_dec b h) as [Hlt|Hge].
    + destruct Hright as [He|Hz]; [lia|].
      pose proof (edit_movable_point__refresh t a h b ltac:(lia) ltac:(lia) Hh HF2). congruence.
    + destruct (Z_lt_dec h b) as [Hlt|Heq]; [|lia].
      destruct Hright2 as [He|Hz]; [lia|].
      pose proof (edit_movable_point__refresh t a b h ltac:(lia) ltac:(lia) Hb HF). congruence.
Qed.
Lemma edit_block_end__refresh : forall t a b,
  edit_block t a b -> edit_boundary t b.
Proof.
  intros t a b [Ha [Hb [[He Hz]|[Hl [[He|Hz] HF]]]]];
    unfold edit_boundary.
  - right; right; left. replace (b-1) with a by lia. exact Hz.
  - right; left. exact He.
  - right; right; right. exact Hz.
Qed.
Lemma edit_blockwise_suffix_split__refresh : forall s t x k,
  Zlength s = Zlength t -> edit_block t 0 k ->
  (edit_blockwise s t x <->
   exists h y, x = h ++ y /\ Zlength h = k /\
     Permutation (sublist 0 k s) h /\
     edit_blockwise (sublist k (Zlength s) s)
                    (sublist k (Zlength t) t) y).
Proof.
  intros s t x k Hst B. pose proof B as [Hk [Hkt D]].
  pose proof (edit_block_end__refresh t 0 k B) as Hboundary.
  split.
  - intros [Hs [Hx HP]].
    exists (sublist 0 k x), (sublist k (Zlength x) x).
    split.
    { rewrite <- sublist_split by lia. symmetry. apply sublist_self. reflexivity. }
    split; [rewrite Zlength_sublist by lia; lia|].
    split; [apply HP; exact B|]. unfold edit_blockwise.
    rewrite !Zlength_sublist by lia. split; [lia|]. split; [lia|].
    intros lo hi Bt. pose proof (edit_block_shift_in__refresh t k lo hi ltac:(lia) Hboundary Bt) as Bg.
    pose proof (HP (k+lo) (k+hi) Bg) as P.
    destruct Bt as [Hlo [Hhi Db]]. rewrite Zlength_sublist in Hhi by lia.
    rewrite !edit_slice_slice__refresh by lia.
    exact P.
  - intros [h [y [Ex [Hh [Ph [Htail1 [Htail2 Py]]]]]]].
    subst x. unfold edit_blockwise. split; [exact Hst|].
    assert (Hsl : Zlength (sublist k (Zlength s) s) = Zlength s-k)
      by (apply Zlength_sublist; lia).
    assert (Htl : Zlength (sublist k (Zlength t) t) = Zlength t-k)
      by (apply Zlength_sublist; lia).
    split; [rewrite Zlength_app; lia|].
    intros lo hi Bt. pose proof (edit_blocks_order__refresh t 0 k lo hi B Bt ltac:(destruct Bt; lia)) as Ord.
    destruct Bt as [Hlo [Hhi Db]].
    destruct Ord as [[-> ->]|Hafter].
    + rewrite <- Hh. rewrite sublist_app_exact1. rewrite Hh. exact Ph.
    + pose proof (edit_block_shift_out__refresh t k lo hi ltac:(lia) ltac:(unfold edit_block; tauto)) as Btail.
      pose proof (Py (lo-k) (hi-k) Btail) as P.
      rewrite edit_slice_slice__refresh in P by lia.
      replace (k+(lo-k)) with lo in P by lia.
      replace (k+(hi-k)) with hi in P by lia.
      rewrite (sublist_split_app_r lo hi k h y Hh) by lia. exact P.
Qed.
Lemma edit_forall_slice__refresh : forall (P : Z -> Prop) (s : list Z) a b,
  0 <= a <= b -> b <= Zlength s -> Forall P s -> Forall P (sublist a b s).
Proof.
  intros P s a b Ha Hb HF.
  rewrite (Forall_Znth P 0 s) in HF.
  rewrite (Forall_Znth P 0 (sublist a b s)).
  intros j Hj. rewrite Zlength_sublist in Hj by lia.
  rewrite Znth_sublist by lia. apply HF. lia.
Qed.
Lemma edit_residual_empty__refresh : forall s t i c x,
  edit_stock t i i c ->
  (edit_residual s t i i c x <->
   edit_blockwise (sublist i (Zlength s) s) (sublist i (Zlength t) t) x).
Proof.
  intros s t i c x [Hi [Hit [Hc [H0 [H1 [Hsum Hb]]]]]].
  assert (E0 : Znth 0 c 0 = 0) by lia.
  assert (E1 : Znth 1 c 0 = 0) by lia.
  split.
  - intros [h [y [Ex [Hh [HF [HC0 [HC1 Hy]]]]]]].
    assert (Hnil : h = (@nil Z)).
    { apply length_zero_iff_nil. rewrite Zlength_correct in Hh. lia. }
    subst h. simpl in Ex. subst x. exact Hy.
  - intros Hx. exists (@nil Z), x. simpl.
    split; [reflexivity|]. split; [rewrite Zlength_nil; lia|].
    split; [constructor|]. split; [exact (eq_sym E0)|].
    split; [exact (eq_sym E1)|exact Hx].
Qed.
Lemma edit_residual_refresh__refresh : forall s t i e oldc c x,
  Zlength s = Zlength t -> Forall (fun z => z=48 \/ z=49) s ->
  edit_stock t i i oldc -> edit_block t i e ->
  Znth 0 c 0 = edit_count (sublist i e s) 48 ->
  Znth 1 c 0 = edit_count (sublist i e s) 49 ->
  (edit_residual s t i i oldc x <-> edit_residual s t i e c x).
Proof.
  intros s t i e oldc c x Hst HF Stock B C0 C1.
  pose proof B as [Hie [Het Db]].
  assert (His : 0 <= i <= Zlength s) by lia.
  assert (Hsi : Zlength (sublist i (Zlength s) s) = Zlength s-i)
    by (apply Zlength_sublist; lia).
  assert (Hti : Zlength (sublist i (Zlength t) t) = Zlength t-i)
    by (apply Zlength_sublist; lia).
  pose proof (edit_block_shift_out__refresh t i i e ltac:(lia) B) as Bi.
  replace (i-i) with 0 in Bi by lia.
  pose proof (edit_blockwise_suffix_split__refresh
    (sublist i (Zlength s) s) (sublist i (Zlength t) t) x (e-i) ltac:(lia) Bi) as Split.
  rewrite edit_residual_empty__refresh by exact Stock.
  assert (Head : sublist 0 (e-i) (sublist i (Zlength s) s) = sublist i e s).
  { rewrite edit_slice_slice__refresh by lia. f_equal; lia. }
  assert (TailS : sublist (e-i) (Zlength (sublist i (Zlength s) s))
      (sublist i (Zlength s) s) = sublist e (Zlength s) s).
  { rewrite Hsi. rewrite edit_slice_slice__refresh by lia. f_equal; lia. }
  assert (TailT : sublist (e-i) (Zlength (sublist i (Zlength t) t))
      (sublist i (Zlength t) t) = sublist e (Zlength t) t).
  { rewrite Hti. rewrite edit_slice_slice__refresh by lia. f_equal; lia. }
  rewrite Head, TailS, TailT in Split. rewrite Split. clear Split.
  assert (HFhead : Forall (fun z => z=48 \/ z=49) (sublist i e s)).
  { apply edit_forall_slice__refresh; [lia|lia|exact HF]. }
  split.
  - intros [h [y [Ex [Hh [P Hy]]]]]. exists h, y.
    split; [exact Ex|]. split; [exact Hh|].
    split.
    { eapply Permutation_Forall; [exact P|exact HFhead]. }
    split.
    { rewrite <- (edit_count_permutation__greedy _ _ 48 P). symmetry. exact C0. }
    split.
    { rewrite <- (edit_count_permutation__greedy _ _ 49 P). symmetry. exact C1. }
    exact Hy.
  - intros [h [y [Ex [Hh [HFh [HC0 [HC1 Hy]]]]]]].
    exists h, y. split; [exact Ex|]. split; [exact Hh|].
    split; [|exact Hy]. apply edit_binary_counts_permutation__refresh;
      [exact HFhead|exact HFh|congruence|congruence].
Qed.
Lemma edit_frontier_refresh__refresh : forall u v p q i e1 e2 d1 d2 f1 f2 c1 c2 answer,
  (forall x, edit_residual u p i e1 d1 x <-> edit_residual u p i f1 c1 x) ->
  (forall x, edit_residual v q i e2 d2 x <-> edit_residual v q i f2 c2 x) ->
  edit_frontier u v p q i e1 e2 d1 d2 answer ->
  edit_frontier u v p q i f1 f2 c1 c2 answer.
Proof.
  intros u v p q i e1 e2 d1 d2 f1 f2 c1 c2 answer E1 E2 [opt [Spec Hmax]].
  exists opt. split; [exact Spec|].
  unfold max_value_of_subset, max_object_of_subset in *.
  destruct Hmax as [w [[Hw Hupper] Heq]].
  exists w. split; [split|exact Heq].
  - destruct Hw as [H1 H2]. split; [apply (proj1 (E1 _))|apply (proj1 (E2 _))]; assumption.
  - intros b [H1 H2]. apply Hupper. split;
      [apply (proj2 (E1 _))|apply (proj2 (E2 _))]; assumption.
Qed.
Lemma edit_forall_sublist__read_boundaries (t : list Z) (lo hi : Z) (P : Z -> Prop) :
  0 <= lo <= hi -> hi <= Zlength t ->
  (forall j, lo <= j < hi -> P (Znth j t 0)) ->
  Forall P (sublist lo hi t).
Proof.
  intros Hlo Hhi HP.
  apply Forall_forall. intros x Hx.
  apply In_nth with (d := 0) in Hx.
  destruct Hx as [k [Hk Hx]].
  assert (Hrange : 0 <= Z.of_nat k < hi - lo).
  { pose proof (Zlength_sublist lo hi t ltac:(lia)) as Hlen.
    rewrite Zlength_correct in Hlen. lia. }
  assert (Heq : Znth (Z.of_nat k) (sublist lo hi t) 0 = x).
  { unfold Znth. rewrite Nat2Z.id. exact Hx. }
  rewrite Znth_sublist in Heq by lia.
  rewrite <- Heq. apply HP. lia.
Qed.
Lemma edit_block_from_run__read_boundaries (t : list Z) (lo hi : Z) :
  0 <= lo < hi -> hi <= Zlength t -> edit_boundary t lo ->
  (forall j, lo <= j < hi -> Znth j t 0 = 49) ->
  (hi = Zlength t \/ Znth hi t 0 = 48) ->
  edit_block t lo hi /\ edit_boundary t hi.
Proof.
  intros Hlo Hhi Hb Hrun Hend.
  assert (Hfirst : Znth lo t 0 = 49) by (apply Hrun; lia).
  assert (Hleft : lo = 0 \/ Znth (lo - 1) t 0 = 48).
  { unfold edit_boundary in Hb. destruct Hb as [H | [H | [H | H]]]; auto; lia. }
  split.
  - unfold edit_block. split; [exact Hlo |]. split; [exact Hhi |].
    right. split; [exact Hleft |]. split; [exact Hend |].
    apply edit_forall_sublist__read_boundaries; auto; lia.
  - unfold edit_boundary. destruct Hend as [H | H]; auto.
Qed.
Lemma edit_clear_zero__read_boundaries (c : list Z) :
  Zlength c = 2 ->
  Znth 0 (replace_Znth 1 0 (replace_Znth 0 0 c)) 0 = 0 /\
  Znth 1 (replace_Znth 1 0 (replace_Znth 0 0 c)) 0 = 0.
Proof.
  intros Hc. split.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
    reflexivity.
Qed.
Lemma edit_count_app__read_counts : forall x y ch,
  edit_count (x ++ y) ch = edit_count x ch + edit_count y ch.
Proof.
  intros. unfold edit_count. rewrite map_app, sum_app. reflexivity.
Qed.
Lemma edit_count_prefix_succ__read_counts : forall s lo i ch,
  0 <= lo <= i -> i < Zlength s ->
  edit_count (sublist lo (i+1) s) ch =
  edit_count (sublist lo i s) ch +
    (if Z.eq_dec (Znth i s 0) ch then 1 else 0).
Proof.
  intros s lo i ch Hlo Hi.
  rewrite (sublist_split lo (i+1) i s) by lia.
  rewrite (sublist_single 0 i s) by lia.
  rewrite edit_count_app__read_counts.
  unfold edit_count at 2. simpl. lia.
Qed.
Lemma edit_zero_length__maximum_exit_and_calls :
  forall x : list Z, Zlength x = 0 -> x = (@nil Z).
Proof.
  intros x H. destruct x as [|a x].
  - reflexivity.
  - rewrite Zlength_correct in H. cbn [length] in H. lia.
Qed.
Lemma edit_residual_done__maximum_exit_and_calls :
  forall s t n c x,
    Zlength s = n -> edit_residual s t n n c x -> x = (@nil Z).
Proof.
  intros s t n c x Hlen Hres.
  destruct Hres as (head & tail & Hx & Hhead & Hbinary & Hc0 & Hc1 & Htail).
  destruct Htail as (Hmask & Htail & Hblocks).
  pose proof (Zlength_nonneg s) as Hnonneg.
  assert (Hhead0 : Zlength head = 0) by lia.
  assert (Htail0 : Zlength tail = 0).
  { rewrite Htail, Zlength_sublist by lia. lia. }
  apply edit_zero_length__maximum_exit_and_calls in Hhead0.
  apply edit_zero_length__maximum_exit_and_calls in Htail0.
  subst head tail. exact Hx.
Qed.
Lemma edit_frontier_done__maximum_exit_and_calls :
  forall u v p q n c1 c2 answer,
    Zlength u = n -> Zlength v = n ->
    edit_frontier u v p q n n n c1 c2 answer ->
    edit_spec u v p q answer.
Proof.
  intros u v p q n c1 c2 answer Hu Hv Hfront.
  destruct Hfront as (optimum & Hspec & Hmax).
  unfold max_value_of_subset, max_object_of_subset in Hmax.
  destruct Hmax as [[x y] [[[Hres1 Hres2] Hupper] Hvalue]].
  cbn [fst snd] in Hres1, Hres2, Hvalue.
  pose proof (edit_residual_done__maximum_exit_and_calls u p n c1 x Hu Hres1) as Hx.
  pose proof (edit_residual_done__maximum_exit_and_calls v q n c2 y Hv Hres2) as Hy.
  subst x y. change (answer + 0 = optimum) in Hvalue.
  replace answer with optimum by lia. exact Hspec.
Qed.
