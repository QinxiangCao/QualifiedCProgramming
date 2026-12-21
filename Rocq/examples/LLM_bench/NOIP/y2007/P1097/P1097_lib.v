From Stdlib Require Import ZArith List Sorting.Permutation Sorting.Sorted.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(* The number of distinct input values and the occurrence count of one value. *)
Definition DistinctValueCount (input : list Z) : Z :=
  Zlength (nodup Z.eq_dec input).

Definition ValueFrequency (input : list Z) (value : Z) : Z :=
  Zlength (filter (Z.eqb value) input).

(* One positive count for every distinct input value, in increasing value order. *)
Definition FrequencyTable (input keys counts : list Z) : Prop :=
  StronglySorted Z.lt keys /\
  (forall value, In value input -> In value keys) /\
  Forall2 (fun value count =>
    0 < count /\ count = ValueFrequency input value) keys counts.

(* Edges are expressed by the two children in a zero-indexed binary heap. *)
Definition HeapChild (parent child : Z) : Prop :=
  child = 2 * parent + 1 \/ child = 2 * parent + 2.

(* All edges whose parent is in [first,limit) are ordered downwards. *)
Definition HeapRange (values : list Z) (first limit : Z) : Prop :=
  forall p c, first <= p -> c < limit -> HeapChild p c ->
    Znth c values 0 <= Znth p values 0.

(* The current root may violate its outgoing edges. Its parent, when
   in range, dominates the values that could be sifted above the root. *)
Definition SiftReady (values : list Z) (first limit root : Z) : Prop :=
  (forall p c, first <= p -> p <> root -> c < limit -> HeapChild p c ->
      Znth c values 0 <= Znth p values 0) /\
  (forall p c, first <= p -> c < limit -> HeapChild p root -> HeapChild root c ->
      Znth c values 0 <= Znth p values 0).

(* The sorted suffix starts at cut and is no smaller than the prefix. *)
Definition OrderedSuffix (values : list Z) (cut : Z) : Prop :=
  forall i j, 0 <= i < j -> cut <= j < Zlength values ->
    Znth i values 0 <= Znth j values 0.



From Stdlib Require Import Lia.
From Stdlib Require Import Lia Arith.Wf_nat.
Lemma replace_with_saved__sift_swap (l : list Z) i v :
  0 <= i < Zlength l ->
  Permutation (Znth i l 0 :: replace_Znth i v l) (v :: l).
Proof.
  intros Hi. set (a := Znth i l 0).
  pose proof (replace_Znth_Znth i l 0) as Horig.
  change (replace_Znth i a l = l) in Horig.
  rewrite <- Horig at 2.
  rewrite !(replace_Znth_decomp i l) by lia.
  eapply Permutation_trans; [apply Permutation_middle|].
  eapply Permutation_trans.
  - apply Permutation_app_head, perm_swap.
  - apply Permutation_sym, Permutation_middle.
Qed.
Lemma swap_perm__sift_swap (l : list Z) i j :
  0 <= i < j -> j < Zlength l ->
  Permutation l
    (replace_Znth j (Znth i l 0) (replace_Znth i (Znth j l 0) l)).
Proof.
  intros Hi Hj.
  set (a := Znth i l 0). set (b := Znth j l 0).
  set (m := replace_Znth i b l).
  assert (Hb : Znth j m 0 = b).
  { subst m b. apply Znth_replace_Znth_Diff; lia. }
  pose proof (replace_with_saved__sift_swap l i b ltac:(lia)) as H1.
  change (Permutation (a :: m) (b :: l)) in H1.
  pose proof (replace_with_saved__sift_swap m j a
    ltac:(subst m; rewrite Zlength_replace_Znth; lia)) as H2.
  rewrite Hb in H2.
  change (Permutation l (replace_Znth j a m)).
  apply (Permutation_cons_inv (a := b)).
  exact (Permutation_trans (Permutation_sym H1) (Permutation_sym H2)).
Qed.
Lemma swap_cells__sift_swap (l : list Z) i j :
  0 <= i < j -> j < Zlength l ->
  let t := replace_Znth j (Znth i l 0) (replace_Znth i (Znth j l 0) l) in
  Znth i t 0 = Znth j l 0 /\
  Znth j t 0 = Znth i l 0 /\
  (forall k, 0 <= k < Zlength l -> k <> i -> k <> j -> Znth k t 0 = Znth k l 0).
Proof.
  intros Hi Hj. cbn zeta. repeat split.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    apply Znth_replace_Znth_Same; lia.
  - apply Znth_replace_Znth_Same; rewrite Zlength_replace_Znth; lia.
  - intros k Hk Hki Hkj.
    rewrite !Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    reflexivity.
Qed.
Lemma swap_suffix__sift_swap (l : list Z) i j cut :
  0 <= i < j -> j < cut -> cut <= Zlength l -> OrderedSuffix l cut ->
  OrderedSuffix (replace_Znth j (Znth i l 0) (replace_Znth i (Znth j l 0) l)) cut.
Proof.
  intros Hi Hj Hcut Hs.
  destruct (swap_cells__sift_swap l i j Hi ltac:(lia)) as (Hsi & Hsj & Hother).
  unfold OrderedSuffix. intros a b Hab Hb.
  rewrite !Zlength_replace_Znth in Hb.
  rewrite Hother with (k := b) by lia.
  destruct (Z.eq_dec a i) as [->|Hai].
  - rewrite Hsi. apply Hs; lia.
  - destruct (Z.eq_dec a j) as [->|Haj].
    + rewrite Hsj. apply Hs; lia.
    + rewrite Hother with (k := a) by lia. apply Hs; lia.
Qed.
Lemma ready_after_swap__sift_swap (l : list Z) first last r k :
  0 <= first -> first <= r -> k < last -> last <= Zlength l ->
  HeapChild r k -> SiftReady l first last r ->
  Znth r l 0 <= Znth k l 0 ->
  (forall c, c < last -> HeapChild r c -> Znth c l 0 <= Znth k l 0) ->
  SiftReady (replace_Znth k (Znth r l 0) (replace_Znth r (Znth k l 0) l))
    first last k.
Proof.
  intros Hfirst Hr Hk Hlast Hchild [Hheap Hgrand] Hbetter Hmax.
  assert (Hrk : r < k) by (destruct Hchild; lia).
  destruct (swap_cells__sift_swap l r k ltac:(lia) ltac:(lia)) as (Hsr & Hsk & Hother).
  split.
  - intros p c Hp Hpk Hc Hpc.
    assert (Hpc' : p < c) by (destruct Hpc; lia).
    destruct (Z.eq_dec p r) as [->|Hpr].
    + rewrite Hsr.
      destruct (Z.eq_dec c k) as [->|Hck].
      * now rewrite Hsk.
      * rewrite Hother with (k := c) by lia. now apply Hmax.
    + rewrite Hother with (k := p) by lia.
      destruct (Z.eq_dec c r) as [->|Hcr].
      * rewrite Hsr. eapply Hgrand; eauto.
      * assert (Hck : c <> k).
        { intros ->. destruct Hpc, Hchild; lia. }
        rewrite Hother with (k := c) by lia. eapply Hheap; eauto.
  - intros p c Hp Hc Hpk Hkc.
    assert (p = r) by (destruct Hpk, Hchild; lia). subst p.
    assert (k < c) by (destruct Hkc; lia).
    rewrite Hsr, Hother with (k := c) by lia.
    eapply Hheap; eauto; lia.
Qed.
Lemma update_length__heap_extract :
  forall (l : list Z) i v, Zlength (replace_Znth i v l) = Zlength l.
Proof.
  intros l i v.
  unfold replace_Znth. repeat rewrite Zlength_correct. f_equal.
  generalize (Z.to_nat i) as k; clear i.
  induction l as [|x l IH]; intros [|k]; simpl; try reflexivity.
  now rewrite IH.
Qed.
Lemma swap_head_nat__heap_extract :
  forall k (l : list Z) x, (k < length l)%nat ->
  Permutation (x :: l) (nth k l 0 :: replace_nth k l x).
Proof.
  induction k as [|k IH]; intros [|y l] x H; simpl in *; try lia.
  - apply perm_swap.
  - eapply Permutation_trans; [apply perm_swap|].
    eapply Permutation_trans.
    + apply perm_skip, IH. lia.
    + apply perm_swap.
Qed.
Lemma swap_head__heap_extract :
  forall (l : list Z) e, 0 < e < Zlength l ->
    Permutation l (replace_Znth e (Znth 0 l 0) (replace_Znth 0 (Znth e l 0) l)).
Proof.
  intros [|x l] e H; [rewrite Zlength_correct in H; simpl in H; lia|].
  rewrite (Znth_cons 0 e x l) by lia.
  rewrite (Znth0_cons 0 x l).
  change (Permutation (x :: l)
    (replace_Znth e x (Znth (e - 1) l 0 :: l))).
  rewrite replace_Znth_cons by lia.
  unfold Znth, replace_Znth.
  apply swap_head_nat__heap_extract.
  rewrite Zlength_correct in H. simpl in H. lia.
Qed.
Lemma heap_root_maximum__heap_extract :
  forall l limit, HeapRange l 0 limit ->
    forall i, 0 <= i < limit -> Znth i l 0 <= Znth 0 l 0.
Proof.
  intros l limit Hheap.
  assert (Hind : forall n i, Z.to_nat i = n ->
      0 <= i < limit -> Znth i l 0 <= Znth 0 l 0).
  { intro n; induction n as [n IH] using lt_wf_ind.
    intros i Hnat Hi.
    destruct (Z.eq_dec i 0) as [->|Hne]; [lia|].
    set (p := (i-1)/2).
    assert (Hp : 0 <= p < i).
    { unfold p. split.
      - apply Z.div_pos; lia.
      - apply Z.div_lt_upper_bound; lia. }
    assert (Hedge : HeapChild p i).
    { unfold HeapChild.
      pose proof (Z.div_mod (i-1) 2 ltac:(lia)) as Hdecomp.
      pose proof (Z.mod_pos_bound (i-1) 2 ltac:(lia)) as Hrem.
      fold p in Hdecomp. lia. }
    specialize (Hheap p i ltac:(lia) ltac:(lia) Hedge).
    pose proof (IH (Z.to_nat p) ltac:(lia) p eq_refl ltac:(lia)).
    lia. }
  intros; eapply Hind; [reflexivity|eassumption].
Qed.
Lemma extraction_orders__heap_extract :
  forall current e, 0 < e < Zlength current ->
    HeapRange current 0 (e+1) -> OrderedSuffix current (e+1) ->
    let inner := replace_Znth 0 (Znth e current 0) current in
    let swapped := replace_Znth e (Znth 0 current 0) inner in
      Znth e swapped 0 = Znth 0 current 0 /\
      SiftReady swapped 0 e 0 /\ OrderedSuffix swapped e.
Proof.
  intros current e He Hheap Hsuffix inner swapped.
  assert (Hlen : Zlength inner = Zlength current).
  { unfold inner; apply update_length__heap_extract. }
  assert (Hlen' : Zlength swapped = Zlength current).
  { unfold swapped; rewrite update_length__heap_extract; exact Hlen. }
  assert (Hlast : Znth e swapped 0 = Znth 0 current 0).
  { unfold swapped; apply Znth_replace_Znth_Same; lia. }
  unfold inner in Hlen.
  assert (Hfirst : Znth 0 swapped 0 = Znth e current 0).
  { unfold swapped, inner. rewrite Znth_replace_Znth_Diff by lia.
    rewrite Znth_replace_Znth_Same by lia. reflexivity. }
  assert (Hmiddle : forall i, 0 < i < Zlength current -> i <> e ->
    Znth i swapped 0 = Znth i current 0).
  { intros. unfold swapped, inner. repeat rewrite Znth_replace_Znth_Diff by lia.
    reflexivity. }
  split; [exact Hlast|]. split.
  - split.
    + intros p c Hp Hroot Hc Hpc.
      assert (Hpc' : 0 < p < c) by (unfold HeapChild in Hpc; lia).
      rewrite (Hmiddle p), (Hmiddle c) by lia.
      apply Hheap; [lia|lia|exact Hpc].
    + intros p c Hp Hc Hpr Hrc. unfold HeapChild in Hpr; lia.
  - intros i j Hij Hj.
    destruct (Z.eq_dec j e) as [->|Hjne].
    + rewrite Hlast.
      destruct (Z.eq_dec i 0) as [->|Hine].
      * rewrite Hfirst. eapply heap_root_maximum__heap_extract; [exact Hheap|lia].
      * rewrite (Hmiddle i) by lia. eapply heap_root_maximum__heap_extract; [exact Hheap|lia].
    + rewrite (Hmiddle j) by lia.
      destruct (Z.eq_dec i 0) as [->|Hine].
      * rewrite Hfirst. apply Hsuffix; lia.
      * destruct (Z.eq_dec i e) as [->|Hie].
        -- rewrite Hlast. apply Hsuffix; lia.
        -- rewrite (Hmiddle i) by lia. apply Hsuffix; lia.
Qed.
Lemma increasing_Znth_le__frequency_runs :
  forall l i j, increasing l -> 0 <= i <= j -> j < Zlength l ->
    Znth i l 0 <= Znth j l 0.
Proof.
  assert (Hnth : forall l i j, increasing l -> (i <= j < length l)%nat ->
    nth i l 0 <= nth j l 0).
  {
    induction l as [|a rest IH]; intros i j Hinc Hij.
    - simpl in Hij. lia.
    - destruct i as [|i], j as [|j]; simpl in *; try lia.
      + apply increasing_aux_head_le_all_In with (l := rest); [exact Hinc|].
        apply nth_In. lia.
      + apply IH.
        * exact (increasing_aux_tail_increasing rest a Hinc).
        * lia.
  }
  intros l i j Hinc Hij Hj.
  unfold Znth. apply Hnth; [exact Hinc|].
  rewrite Zlength_correct in Hj. lia.
Qed.
Lemma updated_prefix_append__frequency_runs :
  forall (l : list Z) i v, 0 <= i < Zlength l ->
    sublist 0 (i + 1) (replace_Znth i v l) = sublist 0 i l ++ [v].
Proof.
  intros l i v H.
  assert (Hl : Zlength (replace_Znth i v l) = Zlength l)
    by apply Zlength_replace_Znth.
  rewrite (sublist_split 0 (i + 1) i) by lia.
  rewrite (sublist_single 0) by lia.
  rewrite Znth_replace_Znth_Same by lia.
  f_equal.
  apply (nth_ext _ _ 0 0).
  - rewrite !sublist_length by lia. reflexivity.
  - intros j Hj. rewrite sublist_length in Hj by lia.
    rewrite <- (Nat2Z.id j) at 1 2.
    change (Znth (Z.of_nat j) (sublist 0 i (replace_Znth i v l)) 0 =
      Znth (Z.of_nat j) (sublist 0 i l) 0).
    rewrite !Znth_sublist0 by lia.
    apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma frequency_absent__frequency_runs :
  forall l key, ~ In key l -> filter (Z.eqb key) l = [].
Proof.
  intros l key H.
  destruct (filter (Z.eqb key) l) as [|x tl] eqn:Hf; [reflexivity|].
  exfalso. apply H.
  assert (Hin : In x (filter (Z.eqb key) l)) by (rewrite Hf; simpl; auto).
  apply filter_In in Hin as [Hin Heq].
  apply Z.eqb_eq in Heq; subst; exact Hin.
Qed.
Lemma frequency_append_run__frequency_runs :
  forall prefix keys counts value k,
    FrequencyTable prefix keys counts ->
    Forall (fun x => x < value) prefix ->
    (0 < k)%nat ->
    FrequencyTable (prefix ++ repeat value k) (keys ++ [value])
      (counts ++ [Z.of_nat k]).
Proof.
  intros prefix keys counts value k (Hsorted & Hcover & Hcounts) Hsmaller Hk.
  assert (Hkey : forall key, In key keys -> key < value).
  {
    intros key Hin.
    assert (Hpositive : forall key, In key keys -> 0 < ValueFrequency prefix key).
    {
      clear Hin key Hsorted Hcover.
      induction Hcounts; intros key Hkey; [contradiction|].
      simpl in Hkey. destruct Hkey as [<-|Hin].
      - destruct H as [Hpos ->]; exact Hpos.
      - exact (IHHcounts key Hin).
    }
    assert (HinPrefix : In key prefix).
    {
      destruct (in_dec Z.eq_dec key prefix) as [HinPrefix | Habsent]; auto.
      specialize (Hpositive key Hin).
      unfold ValueFrequency in Hpositive.
      rewrite (frequency_absent__frequency_runs _ _ Habsent), Zlength_nil in Hpositive.
      lia.
    }
    rewrite Forall_forall in Hsmaller. auto.
  }
  unfold FrequencyTable. split.
  - clear Hcounts Hcover.
    induction Hsorted as [|x xs Htail IH Hall]; simpl.
    + constructor; constructor.
    + constructor.
      * apply IH. intros key Hmem; apply Hkey; simpl; auto.
      * apply Forall_app; split; [exact Hall|].
        constructor; [apply Hkey; simpl; auto|constructor].
  - split.
    + intros key Hin.
      apply in_app_iff in Hin as [Hprefix|Hrun].
      * apply in_app_iff; left; auto.
      * apply repeat_spec in Hrun. subst. apply in_or_app. right. simpl. auto.
    + apply Forall2_app.
      * assert (Hkeep : forall key, key < value ->
            ValueFrequency (prefix ++ repeat value k) key = ValueFrequency prefix key).
        {
          intros key Hlt.
          unfold ValueFrequency. rewrite filter_app.
          rewrite (frequency_absent__frequency_runs (repeat value k) key).
          - now rewrite app_nil_r.
          - intros Hin. apply repeat_spec in Hin. lia.
        }
        clear Hsorted Hcover.
        induction Hcounts as [|x c xs cs Hcount Htail IH]; constructor.
        -- destruct Hcount as [Hpos Hvalue].
           split; [exact Hpos|]. rewrite Hkeep; [exact Hvalue|].
           apply Hkey; simpl; auto.
        -- apply IH. intros key Hin; apply Hkey; simpl; auto.
      * constructor; [|constructor].
        split; [lia|].
        unfold ValueFrequency. rewrite filter_app.
        rewrite (frequency_absent__frequency_runs prefix value).
        -- simpl.
           assert (Hfilter : forall i, filter (Z.eqb value) (repeat value i) = repeat value i).
           { induction i; simpl; auto. now rewrite Z.eqb_refl, IHi. }
           rewrite Hfilter, Zlength_correct, repeat_length. reflexivity.
        -- intros Hin. rewrite Forall_forall in Hsmaller.
           specialize (Hsmaller value Hin). lia.
Qed.
Lemma frequency_update__frequency_runs :
  forall l keys counts start finish groups value,
    0 <= groups <= start -> start < finish <= Zlength l ->
    groups < Zlength keys -> groups < Zlength counts ->
    increasing l -> value = Znth start l 0 ->
    (0 < start -> Znth (start - 1) l 0 < Znth start l 0) ->
    (forall i, start <= i < finish -> Znth i l 0 = value) ->
    FrequencyTable (sublist 0 start l) (sublist 0 groups keys) (sublist 0 groups counts) ->
    FrequencyTable (sublist 0 finish l)
      (sublist 0 (groups + 1) (replace_Znth groups value keys))
      (sublist 0 (groups + 1) (replace_Znth groups (finish - start) counts)).
Proof.
  intros l keys counts start finish groups value Hgroups Hfinish Hkeys Hcounts
    Hsorted Hvalue Hstrict Hrun Htable.
  rewrite !updated_prefix_append__frequency_runs by lia.
  rewrite (sublist_split 0 finish start l) by lia.
  assert (Hslice : sublist start finish l = repeat value (Z.to_nat (finish - start))).
  {
    apply (nth_ext _ _ 0 0).
    - rewrite sublist_length by lia. now rewrite repeat_length.
    - intros j Hj. rewrite sublist_length in Hj by lia.
      rewrite <- (Nat2Z.id j) at 1 2.
    change (Znth (Z.of_nat j) (sublist start finish l) 0 =
        Znth (Z.of_nat j) (repeat value (Z.to_nat (finish - start))) 0).
      rewrite Znth_sublist, Znth_repeat_lt by lia.
      apply Hrun. lia.
  }
  rewrite Hslice.
  replace (finish - start) with (Z.of_nat (Z.to_nat (finish - start))) at 2 by lia.
  apply frequency_append_run__frequency_runs; [exact Htable | |lia].
  rewrite Forall_forall.
  intros key Hin.
  destruct (In_nth _ _ 0 Hin) as (i & Hi & Hnth).
  rewrite sublist_length in Hi by lia.
  rewrite <- (Nat2Z.id i) in Hnth.
  change (Znth (Z.of_nat i) (sublist 0 start l) 0 = key) in Hnth.
  rewrite Znth_sublist0 in Hnth by lia.
  pose proof (increasing_Znth_le__frequency_runs l (Z.of_nat i) (start - 1)
    Hsorted ltac:(lia) ltac:(lia)).
  specialize (Hstrict ltac:(lia)). lia.
Qed.
Lemma value_frequency_perm__frequency_finish :
  forall xs ys value, Permutation xs ys ->
    ValueFrequency xs value = ValueFrequency ys value.
Proof.
  intros xs ys value Hperm.
  unfold ValueFrequency.
  induction Hperm as [| x xs ys Hperm IH | x y xs | xs ys zs Hxy IHxy Hyz IHyz].
  - reflexivity.
  - cbn. destruct (Z.eqb value x); [now rewrite !Zlength_cons, IH | exact IH].
  - cbn. destruct (Z.eqb value x), (Z.eqb value y); now rewrite ?Zlength_cons.
  - now transitivity (Zlength (filter (Z.eqb value) ys)).
Qed.
Lemma frequency_table_perm_input__frequency_finish :
  forall input sorted keys counts,
    Permutation input sorted ->
    FrequencyTable sorted keys counts ->
    FrequencyTable input keys counts.
Proof.
  intros input sorted keys counts Hperm [Horder [Hcovers Hcounts]].
  split; [exact Horder | split].
  - intros value Hin. apply Hcovers.
    exact (Permutation_in value Hperm Hin).
  - clear Horder Hcovers. induction Hcounts as [| value count ks cs [Hpositive Hcount] Htail IH].
    + constructor.
    + constructor; [split; [exact Hpositive |] | exact IH].
      rewrite (value_frequency_perm__frequency_finish input sorted value Hperm).
      exact Hcount.
Qed.
Lemma ordered_suffix_increasing__heap_finish : forall values,
  OrderedSuffix values 1 -> increasing values.
Proof.
  induction values as [|first rest IH]; intros Horder.
  - exact I.
  - destruct rest as [|second rest].
    + exact I.
    + change (first <= second /\ increasing (second :: rest)).
      split.
      * pose proof (Horder 0 1 ltac:(lia)
          ltac:(repeat rewrite Zlength_cons; pose proof (Zlength_nonneg rest); lia))
          as Hfirst.
        rewrite Znth0_cons in Hfirst.
        rewrite Znth_cons in Hfirst by lia.
        replace (1 - 1) with 0 in Hfirst by lia.
        now rewrite Znth0_cons in Hfirst.
      * apply IH. intros i j Hij Hj.
        specialize (Horder (i + 1) (j + 1) ltac:(lia)
          ltac:(rewrite Zlength_cons; lia)).
        rewrite !(@Znth_cons Z 0 _ first (second :: rest)) in Horder by lia.
        replace (i + 1 - 1) with i in Horder by lia.
        replace (j + 1 - 1) with j in Horder by lia.
        exact Horder.
Qed.
