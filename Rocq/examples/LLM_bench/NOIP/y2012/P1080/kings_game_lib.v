From Stdlib Require Import ZArith List Sorting.Permutation.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(** A nonnegative big integer is a finite sequence of ordinary decimal
    digits, stored least significant digit first.  The empty sequence and
    high-order zeroes are permitted; validity imposes no machine-value bound. *)
Definition BigInteger (xs : list Z) : Prop :=
  Forall (fun digit => 0 <= digit <= 9) xs.

(** Unbounded mathematical decoding, independent of physical array width. *)
Definition decimal_value (xs : list Z) : Z :=
  fold_right (fun digit rest => digit + 10 * rest) 0 xs.

(** Connect a valid big integer to its physical width and decoded value.
    Unfolding [BigInteger] gives exactly the original three representation
    fields; no arithmetic correctness or capacity claim is assumed here. *)
Definition DecimalRep (width : Z) (xs : list Z) (value : Z) : Prop :=
  Zlength xs = width /\ BigInteger xs /\
  decimal_value xs = value.

(** Pairing is part of the representation: both hands of a minister move
    together, even when two different ministers have equal sorting keys. *)
Definition MinisterPermutation (left0 right0 left right : list Z) : Prop :=
  Zlength left0 = Zlength right0 /\ Zlength left = Zlength right /\
  Permutation (combine left0 right0) (combine left right).

(** The same hand-value domain is shared by the input, sorting result,
    and game loops. Length and ownership remain separate obligations. *)
Definition MinisterHandsBounded (n : Z) (left right : list Z) : Prop :=
  forall k, 0 <= k < n ->
    ((1 <= Znth k left 0 /\ Znth k left 0 <= 9999) /\
      1 <= Znth k right 0) /\ Znth k right 0 <= 9999.

Definition hand_products (left right : list Z) : list Z :=
  map (fun hands => fst hands * snd hands) (combine left right).

Definition left_product (left : list Z) (upto : Z) : Z :=
  fold_right Z.mul 1 (sublist 0 upto left).

Definition MinisterReward (king : Z) (left right : list Z) (index : Z) : Z :=
  king * left_product left index / Znth index right 1.

(** Zero is included only to make the empty processed prefix meaningful.
    All legal rewards are nonnegative, so this is also the usual maximum
    whenever the order is nonempty. *)
Definition RewardMaximum (king : Z) (left right : list Z)
    (upto answer : Z) : Prop :=
  max_value_of_subset_with_default Z.le
    (fun index : Z => 0 <= index < upto)
    (MinisterReward king left right) 0 answer.

Definition KingsGameSpec (king : Z) (left right : list Z) (answer : Z) : Prop :=
  min_value_of_subset Z.le
    (fun candidate : (list Z * list Z * Z)%type =>
      MinisterPermutation left right (fst (fst candidate)) (snd (fst candidate)) /\
      RewardMaximum king (fst (fst candidate)) (snd (fst candidate))
        (Zlength left) (snd candidate))
    (fun candidate => snd candidate) answer.

From Stdlib Require Import Lia Psatz.
From Stdlib Require Import micromega.Psatz.
Lemma adjacent_exchange_bound__final_result : forall P a b c d,
  0 <= P -> 1 <= a -> 1 <= b -> 1 <= c -> 1 <= d ->
  a*b <= c*d ->
  Z.max (P/b) (P*a/d) <= Z.max (P/d) (P*c/b).
Proof.
  intros P a b c d HP Ha Hb Hc Hd Hkey.
  assert (Hfirst : P/b <= P*c/b).
  { apply Z.div_le_mono; nia. }
  assert (Hfloor : d * (P*a/d) <= P*a).
  { pose proof (Z.mod_pos_bound (P*a) d ltac:(lia)).
    pose proof (Z.div_mod (P*a) d ltac:(lia)). nia. }
  assert (Hsecond : P*a/d <= P*c/b).
  { apply Z.div_le_lower_bound; nia. }
  apply Z.max_lub.
  - eapply Z.le_trans; [exact Hfirst|apply Z.le_max_r].
  - eapply Z.le_trans; [exact Hsecond|apply Z.le_max_r].
Qed.
Lemma bubble_minimum__final_result : forall pre post h P,
  0 <= P -> 1 <= fst h -> 1 <= snd h ->
  Forall (fun x : Z*Z => 1 <= fst x /\ 1 <= snd x /\
    fst h * snd h <= fst x * snd x) pre ->
  fold_right (fun (x : Z*Z) (f : Z -> Z) p =>
    Z.max (p / snd x) (f (p * fst x))) (fun _ => 0) (h :: pre ++ post) P <=
  fold_right (fun (x : Z*Z) (f : Z -> Z) p =>
    Z.max (p / snd x) (f (p * fst x))) (fun _ => 0) (pre ++ h :: post) P.
Proof.
  induction pre as [|x pre IH]; intros post [a b] P HP Ha Hb Hall; simpl in *.
  - lia.
  - inversion Hall as [|? ? [Hx [Hy Hkey]] Htail]; subst.
    destruct x as [c d]; simpl in *.
    specialize (IH post (a,b) (P*c) ltac:(nia) Ha Hb Htail).
    simpl in IH.
    pose proof (adjacent_exchange_bound__final_result P a b c d HP Ha Hb Hx Hy Hkey) as Hex.
    replace (P*a*c) with (P*c*a) by ring.
    rewrite !Z.max_assoc.
    eapply Z.le_trans.
    + apply Z.max_le_compat_r. exact Hex.
    + rewrite <- Z.max_assoc. apply Z.max_le_compat_l. exact IH.
Qed.
Lemma sorted_cost_minimal__final_result : forall xs ys P,
  Permutation xs ys ->
  increasing (map (fun h : Z*Z => fst h * snd h) xs) ->
  Forall (fun h : Z*Z => 1 <= fst h /\ 1 <= snd h) xs ->
  0 <= P ->
  fold_right (fun (h : Z*Z) (f : Z -> Z) p =>
    Z.max (p / snd h) (f (p * fst h))) (fun _ => 0) xs P <=
  fold_right (fun (h : Z*Z) (f : Z -> Z) p =>
    Z.max (p / snd h) (f (p * fst h))) (fun _ => 0) ys P.
Proof.
  induction xs as [|h xs IH]; intros ys P Hperm Hsort Hpos HP.
  - apply Permutation_nil in Hperm. subst ys. simpl. lia.
  - assert (Hin : In h ys).
    { eapply Permutation_in; [exact Hperm|simpl; auto]. }
    apply in_split in Hin as [pre [post Heq]]. subst ys.
    assert (Hrest : Permutation xs (pre ++ post)).
    { apply Permutation_cons_inv with h.
      eapply Permutation_trans; [exact Hperm|].
      apply Permutation_sym. apply Permutation_middle. }
    inversion Hpos as [|? ? [Ha Hb] Htail]; subst.
    simpl in Hsort.
    assert (Hsorttail : increasing (map (fun x : Z*Z => fst x*snd x) xs)).
    { eapply increasing_aux_tail_increasing. exact Hsort. }
    specialize (IH (pre ++ post) (P*fst h) Hrest Hsorttail Htail ltac:(nia)).
    eapply Z.le_trans.
    + simpl. apply Z.max_le_compat_l. exact IH.
    + apply bubble_minimum__final_result; auto.
      apply Forall_forall. intros x Hx.
      assert (Hxrest : In x (pre ++ post)) by (apply in_or_app; auto).
      assert (Hxxs : In x xs).
      { eapply Permutation_in; [apply Permutation_sym; exact Hrest|exact Hxrest]. }
      rewrite Forall_forall in Htail.
      destruct (Htail x Hxxs) as [Hxl Hxr]. repeat split; auto.
      eapply increasing_aux_head_le_all_In; [exact Hsort|].
      apply in_map_iff. exists x. split; [reflexivity|exact Hxxs].
Qed.
Lemma reward_cons_zero__final_result : forall P a b ls rs,
  MinisterReward P (a::ls) (b::rs) 0 = P/b.
Proof. intros. unfold MinisterReward, left_product, sublist, Znth. simpl. now rewrite Z.mul_1_r. Qed.
Lemma reward_cons_successor__final_result : forall P a b ls rs i,
  0 < i ->
  MinisterReward P (a::ls) (b::rs) i = MinisterReward (P*a) ls rs (i-1).
Proof.
  intros. unfold MinisterReward, left_product.
  rewrite sublist_cons1 by lia. rewrite Znth_cons by lia. simpl.
  f_equal. ring.
Qed.
Lemma cost_bounds__final_result : forall ls rs P m,
  Zlength ls = Zlength rs ->
  (fold_right (fun (h : Z*Z) (f : Z -> Z) p =>
     Z.max (p/snd h) (f (p*fst h))) (fun _ => 0) (combine ls rs) P <= m <->
   0 <= m /\ forall i, 0 <= i < Zlength ls -> MinisterReward P ls rs i <= m).
Proof.
  induction ls as [|a ls IH]; intros rs P m Hlen; destruct rs as [|b rs];
    rewrite ?Zlength_cons, ?Zlength_nil in Hlen;
    try solve [pose proof (Zlength_nonneg ls); lia | pose proof (Zlength_nonneg rs); lia].
  - simpl. split; intro H; [split; [exact H|intros; rewrite Zlength_nil in *; lia]|tauto].
  - assert (Hlen' : Zlength ls = Zlength rs) by lia.
    simpl. rewrite Z.max_lub_iff, (IH rs (P*a) m Hlen').
    split.
    + intros [Hhead [Hm Htail]]. split; auto. intros i Hi.
      destruct (Z.eq_dec i 0) as [->|Hnz].
      * rewrite reward_cons_zero__final_result. exact Hhead.
      * rewrite reward_cons_successor__final_result by lia.
        apply Htail. rewrite Zlength_cons in Hi. lia.
    + intros [Hm Hall]. split.
      * rewrite <- (reward_cons_zero__final_result P a b ls rs). apply Hall.
        rewrite Zlength_cons. pose proof (Zlength_nonneg ls). lia.
      * split; auto. intros i Hi.
        specialize (Hall (i+1) ltac:(rewrite Zlength_cons; lia)).
        rewrite reward_cons_successor__final_result in Hall by lia.
        replace (i+1-1) with i in Hall by lia. exact Hall.
Qed.
Lemma reward_maximum_facts__final_result : forall P ls rs answer,
  Zlength ls = Zlength rs ->
  RewardMaximum P ls rs (Zlength ls) answer ->
  answer = fold_right (fun (h : Z*Z) (f : Z -> Z) p =>
    Z.max (p/snd h) (f (p*fst h))) (fun _ => 0) (combine ls rs) P.
Proof.
  intros P ls rs answer Hlen Hmax.
  pose proof (proj1 (cost_bounds__final_result ls rs P
    (fold_right (fun (h : Z*Z) (f : Z -> Z) p => Z.max (p/snd h) (f (p*fst h)))
     (fun _ => 0) (combine ls rs) P) Hlen) (Z.le_refl _)) as [Hnonneg Hupper].
  unfold RewardMaximum, max_value_of_subset_with_default,
    max_value_of_subset, max_object_of_subset in Hmax.
  destruct Hmax as [[[idx [[Hidx Hall] Heq]] Hzero]|[Hall Heq]].
  - change (0 <= idx < Zlength ls) in Hidx.
    apply Z.le_antisymm.
    + rewrite <- Heq. apply Hupper. exact Hidx.
    + apply (proj2 (cost_bounds__final_result ls rs P answer Hlen)).
      split; auto. intros i Hi. rewrite <- Heq. apply Hall. exact Hi.
  - subst answer. apply Z.le_antisymm; auto.
    apply (proj2 (cost_bounds__final_result ls rs P 0 Hlen)).
    split; [lia|]. intros i Hi. apply Hall. exact Hi.
Qed.
Lemma paired_permutation_facts__final_result : forall l0 r0 l r,
  MinisterPermutation l0 r0 l r ->
  Zlength l = Zlength r /\ Zlength l = Zlength l0.
Proof.
  intros l0 r0 l r [H0 [H1 Hperm]]. split; auto.
  rewrite !Zlength_correct in *.
  apply Nat2Z.inj in H0. apply Nat2Z.inj in H1.
  pose proof (Permutation_length Hperm) as Hlength.
  rewrite !combine_length, H0, H1, !Nat.min_id in Hlength.
  f_equal. lia.
Qed.
Lemma positive_combine__final_result : forall ls rs,
  Zlength ls = Zlength rs ->
  (forall i, 0 <= i < Zlength ls -> 1 <= Znth i ls 0 /\ 1 <= Znth i rs 0) ->
  Forall (fun h : Z*Z => 1 <= fst h /\ 1 <= snd h) (combine ls rs).
Proof.
  induction ls as [|a ls IH]; intros rs Hlen Hall; destruct rs as [|b rs];
    rewrite ?Zlength_cons, ?Zlength_nil in Hlen;
    try solve [pose proof (Zlength_nonneg ls); lia | pose proof (Zlength_nonneg rs); lia].
  - constructor.
  - simpl. constructor.
    + specialize (Hall 0). rewrite !Znth0_cons in Hall.
      apply Hall. rewrite Zlength_cons. pose proof (Zlength_nonneg ls). lia.
    + apply IH; [lia|]. intros i Hi.
      specialize (Hall (i+1)). rewrite !Znth_cons in Hall by lia.
      replace (i+1-1) with i in Hall by lia. apply Hall.
      rewrite Zlength_cons. lia.
Qed.
Lemma sorted_paired_minimax__final_result : forall king l0 r0 ls rs answer,
  0 <= king ->
  MinisterPermutation l0 r0 ls rs ->
  increasing (hand_products ls rs) ->
  (forall i, 0 <= i < Zlength ls -> 1 <= Znth i ls 0 /\ 1 <= Znth i rs 0) ->
  RewardMaximum king ls rs (Zlength l0) answer ->
  KingsGameSpec king l0 r0 answer.
Proof.
  intros king l0 r0 ls rs answer Hking Hperm Hsort Hpositive Hanswer.
  pose proof (paired_permutation_facts__final_result l0 r0 ls rs Hperm) as [Hlen Horig].
  assert (Hvalue : answer = fold_right (fun (h : Z*Z) (f : Z -> Z) p =>
    Z.max (p/snd h) (f (p*fst h))) (fun _ => 0) (combine ls rs) king).
  { apply reward_maximum_facts__final_result; auto. now rewrite Horig. }
  unfold KingsGameSpec, min_value_of_subset, min_object_of_subset.
  exists ((ls,rs),answer). split; [split|reflexivity].
  - split; assumption.
  - intros [[lc rc] ac] [Hcandidate Hmax]. simpl in *.
    pose proof (paired_permutation_facts__final_result l0 r0 lc rc Hcandidate) as [Hclen Hcorig].
    assert (Hcvalue : ac = fold_right (fun (h : Z*Z) (f : Z -> Z) p =>
      Z.max (p/snd h) (f (p*fst h))) (fun _ => 0) (combine lc rc) king).
    { apply reward_maximum_facts__final_result; auto. now rewrite Hcorig. }
    rewrite Hvalue, Hcvalue. apply sorted_cost_minimal__final_result; auto.
    + destruct Hperm as [_ [_ Hp]], Hcandidate as [_ [_ Hc]].
      eapply Permutation_trans; [apply Permutation_sym; exact Hp|exact Hc].
    + apply positive_combine__final_result; assumption.
Qed.
Lemma minister_lengths__sort_swap : forall l0 r0 l r n,
  MinisterPermutation l0 r0 l r -> Zlength l0 = n ->
  Zlength l = n /\ Zlength r = n.
Proof.
  intros l0 r0 l r n [H0 [H1 HP]] Hn.
  pose proof (Permutation_length HP) as HE.
  rewrite !length_combine in HE.
  rewrite !Zlength_correct in *.
  assert (length l0 = length r0) by lia.
  assert (length l = length r) by lia.
  rewrite H, H2, !Nat.min_id in HE. lia.
Qed.
Lemma swap_lookup__sort_swap : forall (l : list Z) i p k,
  0 <= i < Zlength l -> 0 <= p < Zlength l ->
  0 <= k < Zlength l ->
  Znth k (replace_Znth p (Znth i l 0)
    (replace_Znth i (Znth p l 0) l)) 0 =
  if Z.eq_dec k p then Znth i l 0
  else if Z.eq_dec k i then Znth p l 0 else Znth k l 0.
Proof.
  intros l i p k Hi Hp Hk.
  destruct (Z.eq_dec k p); subst.
  - rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia). reflexivity.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    destruct (Z.eq_dec k i); subst.
    + rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma hand_products_lookup__sort_swap : forall l r k,
  Zlength l = Zlength r -> 0 <= k < Zlength l ->
  Znth k (hand_products l r) 0 = Znth k l 0 * Znth k r 0.
Proof.
  intros l r k HE HK. unfold hand_products, Znth.
  pose proof (map_nth (fun hands : Z * Z => fst hands * snd hands) (combine l r) (0,0) (Z.to_nat k)) as HM. cbn in HM. rewrite HM.
  rewrite combine_nth; [reflexivity |].
  rewrite !Zlength_correct in HE. lia.
Qed.
Lemma hand_products_length__sort_swap : forall l r,
  Zlength l = Zlength r -> Zlength (hand_products l r) = Zlength l.
Proof.
  intros l r HE. unfold hand_products. rewrite !Zlength_correct, length_map, length_combine.
  rewrite !Zlength_correct in HE.
  assert (length l = length r) by lia. rewrite H, Nat.min_id. reflexivity.
Qed.
Lemma combine_replace__sort_swap : forall (l r : list Z) k x y,
  length l = length r ->
  combine (replace_nth k l x) (replace_nth k r y) =
  replace_nth k (combine l r) (x,y).
Proof.
  induction l as [|a l IH]; intros r k x y HE; destruct r; simpl in *; try discriminate; auto.
  destruct k; simpl; auto. f_equal. apply IH. lia.
Qed.
Lemma nat_head_swap__sort_swap : forall (A : Type) (l : list A) x d k,
  (k < length l)%nat ->
  Permutation (x :: l) (nth k l d :: replace_nth k l x).
Proof.
  intros A l. induction l as [|a l IH]; intros x d k HK; simpl in HK; try lia.
  destruct k; simpl.
  - apply perm_swap.
  - eapply Permutation_trans; [apply perm_swap |].
    eapply Permutation_trans; [apply perm_skip; exact (IH x d k ltac:(lia)) |].
    apply perm_swap.
Qed.
Lemma nat_swap__sort_swap : forall (A : Type) (l : list A) d i p,
  (i <= p < length l)%nat ->
  Permutation l (replace_nth p (replace_nth i l (nth p l d)) (nth i l d)).
Proof.
  intros A l. induction l as [|a l IH]; intros d i p HK; simpl in HK; try lia.
  destruct i, p; simpl; try lia.
  - apply Permutation_refl.
  - apply nat_head_swap__sort_swap. lia.
  - apply perm_skip. apply IH. lia.
Qed.
Lemma paired_swap_permutation__sort_swap : forall l0 r0 l r i p,
  MinisterPermutation l0 r0 l r -> 0 <= i <= p -> p < Zlength l ->
  MinisterPermutation l0 r0
    (replace_Znth p (Znth i l 0) (replace_Znth i (Znth p l 0) l))
    (replace_Znth p (Znth i r 0) (replace_Znth i (Znth p r 0) r)).
Proof.
  intros l0 r0 l r i p [H0 [HE HP]] Hi Hp.
  split; [exact H0 |]. split; [rewrite !Zlength_replace_Znth; exact HE |].
  eapply Permutation_trans; [exact HP |].
  unfold replace_Znth, Znth.
  assert (HL : length l = length r) by (rewrite !Zlength_correct in HE; lia).
  rewrite combine_replace__sort_swap by
    (apply Nat2Z.inj; rewrite <- !Zlength_correct; change (Zlength (replace_Znth i (Znth p l 0) l) = Zlength (replace_Znth i (Znth p r 0) r)); rewrite !Zlength_replace_Znth; exact HE).
  rewrite combine_replace__sort_swap by exact HL.
  rewrite <- (combine_nth l r (Z.to_nat i) 0 0 HL).
  rewrite <- (combine_nth l r (Z.to_nat p) 0 0 HL).
  apply nat_swap__sort_swap. rewrite length_combine, <- HL, Nat.min_id.
  rewrite Zlength_correct in Hp. lia.
Qed.
Lemma increasing_aux_append__sort_swap : forall l x y,
  increasing_aux l x -> x <= y ->
  (forall z, In z l -> z <= y) -> increasing_aux (l ++ [y]) x.
Proof.
  induction l as [|a l IH]; intros x y HI HX HZ; simpl in *.
  - auto.
  - destruct HI as [HA HI]. split; [exact HA |].
    apply IH.
    + exact HI.
    + apply HZ. left. reflexivity.
    + intros z HZ0. apply HZ. right. exact HZ0.
Qed.
Lemma increasing_append__sort_swap : forall l y,
  increasing l -> (forall z, In z l -> z <= y) -> increasing (l ++ [y]).
Proof.
  intros [|a l] y HI HZ; simpl in *; auto.
  apply increasing_aux_append__sort_swap.
  - exact HI.
  - apply HZ. left. reflexivity.
  - intros z HH. apply HZ. right. exact HH.
Qed.
Lemma increasing_prefix_extend__sort_swap : forall l i,
  0 <= i < Zlength l -> increasing (sublist 0 i l) ->
  (forall k, 0 <= k < i -> Znth k l 0 <= Znth i l 0) ->
  increasing (sublist 0 (i+1) l).
Proof.
  intros l i HI HS HK.
  rewrite (sublist_split 0 (i+1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  apply increasing_append__sort_swap; [exact HS |].
  intros z HZ. apply In_nth with (d:=0) in HZ.
  destruct HZ as [k [Hk HZ]]. subst z.
  assert (HL : Zlength (sublist 0 i l) = i) by (apply Zlength_sublist0; lia).
  rewrite Zlength_correct in HL. replace k with (Z.to_nat (Z.of_nat k)) by lia.
  change (Znth (Z.of_nat k) (sublist 0 i l) 0 <= Znth i l 0).
  rewrite Znth_sublist0 by lia.
  apply HK. lia.
Qed.
Lemma prefix_equal__sort_swap : forall (l r : list Z) i,
  0 <= i -> i <= Zlength l -> i <= Zlength r ->
  (forall k, 0 <= k < i -> Znth k l 0 = Znth k r 0) ->
  sublist 0 i l = sublist 0 i r.
Proof.
  intros l r i HI HL HR HK.
  apply nth_ext with (d:=0) (d':=0).
  - apply Nat2Z.inj. rewrite <- !Zlength_correct, !Zlength_sublist0 by lia. reflexivity.
  - intros k Hk. replace k with (Z.to_nat (Z.of_nat k)) by lia. change (Znth (Z.of_nat k) (sublist 0 i l) 0 = Znth (Z.of_nat k) (sublist 0 i r) 0).
    assert (HZ : 0 <= Z.of_nat k < i).
    { rewrite <- (Zlength_sublist0 i l) by lia. rewrite Zlength_correct. lia. }
    rewrite !Znth_sublist0 by lia. apply HK. lia.
Qed.
Lemma paired_lengths__sort_control : forall left0 right0 l r n,
  Zlength left0 = n -> Zlength right0 = n ->
  MinisterPermutation left0 right0 l r ->
  Zlength l = n /\ Zlength r = n /\ Zlength (hand_products l r) = n.
Proof.
  intros left0 right0 l r n HL HR [H0 [Hlr HP]].
  pose proof (Permutation_length HP) as Hlen.
  rewrite !combine_length in Hlen.
  assert (Hnat0 : length left0 = length right0).
  { apply Nat2Z.inj. rewrite <- !Zlength_correct. lia. }
  assert (Hnat : length l = length r).
  { apply Nat2Z.inj. rewrite <- !Zlength_correct. exact Hlr. }
  rewrite <- Hnat0, <- Hnat, !Nat.min_id in Hlen.
  assert (HL' : Zlength l = n).
  { rewrite !Zlength_correct in *. rewrite <- Hlen. exact HL. }
  split; [exact HL'|]. split; [lia|].
  unfold hand_products. rewrite !Zlength_correct, map_length, combine_length.
  rewrite <- Hnat, Nat.min_id. rewrite <- Zlength_correct. exact HL'.
Qed.
Lemma decimal_digit_bounds__decimal_safety : forall width xs value i,
  DecimalRep width xs value -> 0 <= i < width ->
  0 <= Znth i xs 0 <= 9.
Proof.
  intros width xs value i [Hlen [Hdigits Hvalue]] Hi.
  unfold BigInteger in Hdigits.
  rewrite Forall_forall in Hdigits.
  apply Hdigits.
  unfold Znth. apply nth_In.
  rewrite Zlength_correct in Hlen. lia.
Qed.
Lemma decimal_value_nonnegative__multiply_transition : forall xs,
  Forall (fun d => 0 <= d <= 9) xs -> 0 <= decimal_value xs.
Proof.
  intros xs H; induction H as [|d xs Hd Hxs IH].
  - change (0 <= 0); lia.
  - change (0 <= d + 10 * decimal_value xs); lia.
Qed.
Lemma decimal_value_app__multiply_transition : forall xs ys,
  decimal_value (xs ++ ys) = decimal_value xs + 10 ^ Zlength xs * decimal_value ys.
Proof.
  induction xs as [|x xs IH]; intros ys.
  - rewrite Zlength_nil. change (decimal_value ys = 0 + 1 * decimal_value ys); ring.
  - rewrite Zlength_cons, Z.pow_succ_r by apply Zlength_nonneg.
    change (x + 10 * decimal_value (xs ++ ys) =
      x + 10 * decimal_value xs + 10 * 10 ^ Zlength xs * decimal_value ys).
    rewrite IH; ring.
Qed.
Lemma digit_lookup__multiply_transition : forall xs i,
  Forall (fun d => 0 <= d <= 9) xs -> 0 <= i < Zlength xs ->
  0 <= Znth i xs 0 <= 9.
Proof.
  intros xs i H Hi. rewrite Forall_forall in H. apply H.
  unfold Znth. apply nth_In. rewrite Zlength_correct in Hi; lia.
Qed.
Lemma digit_replace__multiply_transition : forall xs n v,
  Forall (fun d => 0 <= d <= 9) xs -> 0 <= v <= 9 ->
  Forall (fun d => 0 <= d <= 9) (replace_Znth n v xs).
Proof.
  intros xs n v H Hv. unfold replace_Znth. generalize (Z.to_nat n).
  induction H; intros k; destruct k; simpl; constructor; auto.
Qed.
Lemma sublist_ext__multiply_transition : forall xs ys lo hi,
  0 <= lo <= hi -> hi <= Zlength xs -> hi <= Zlength ys ->
  (forall j, lo <= j < hi -> Znth j xs 0 = Znth j ys 0) ->
  sublist lo hi xs = sublist lo hi ys.
Proof.
  intros xs ys lo hi Hlo Hx Hy Hnth. apply (proj2 (list_eq_ext _ _ 0)).
  split.
  - rewrite !Zlength_sublist by lia; reflexivity.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia.
    rewrite !Znth_sublist by lia. apply Hnth; lia.
Qed.
Lemma prefix_digit__multiply_transition : forall xs i,
  0 <= i < Zlength xs ->
  decimal_value (sublist 0 (i+1) xs) =
  decimal_value (sublist 0 i xs) + 10 ^ i * Znth i xs 0.
Proof.
  intros xs i Hi.
  rewrite (sublist_split 0 (i+1) i xs) by lia.
  rewrite (sublist_single 0 i xs) by lia.
  rewrite decimal_value_app__multiply_transition.
  rewrite Zlength_sublist by lia.
  replace (i-0) with i by lia.
  assert (Hs : decimal_value [Znth i xs 0] = Znth i xs 0).
  { unfold decimal_value; cbn [fold_right]; ring. }
  rewrite Hs; reflexivity.
Qed.
Lemma decimal_multiply_step__multiply_transition : forall width input output v factor carry i,
  0 <= i < width -> 1 <= factor -> 0 <= carry < factor ->
  DecimalRep width input (decimal_value input) -> DecimalRep width output v ->
  sublist i width output = sublist i width input ->
  decimal_value (sublist 0 i output) + 10^i * carry =
    factor * decimal_value (sublist 0 i input) ->
  let current := Znth i output 0 * factor + carry in
  let updated := replace_Znth i (current mod 10) output in
  0 <= current / 10 < factor /\
  DecimalRep width updated (decimal_value updated) /\
  sublist (i+1) width updated = sublist (i+1) width input /\
  decimal_value (sublist 0 (i+1) updated) + 10^(i+1) * (current / 10) =
    factor * decimal_value (sublist 0 (i+1) input).
Proof.
  intros width input output v factor carry i Hi Hfactor Hcarry
    [Hilen [Hidig Hiv]] [Holen [Hodig Hov]] Hsuffix Hprefix.
  cbv zeta.
  assert (Hdigit := digit_lookup__multiply_transition output i Hodig ltac:(lia)).
  assert (Hsame : forall j, i <= j < width -> Znth j output 0 = Znth j input 0).
  { intros j Hj. apply (f_equal (fun xs => Znth (j-i) xs 0)) in Hsuffix.
    rewrite !Znth_sublist in Hsuffix by lia.
    replace (j-i+i) with j in Hsuffix by lia; exact Hsuffix. }
  assert (Hmod : 0 <= (Znth i output 0 * factor + carry) mod 10 <= 9).
  { pose proof (Z.mod_pos_bound (Znth i output 0 * factor + carry) 10 ltac:(lia)); lia. }
  assert (Hquot : 0 <= (Znth i output 0 * factor + carry) / 10 < factor).
  { split.
    - apply Z.div_pos; nia.
    - apply Z.div_lt_upper_bound; nia. }
  split; [exact Hquot|]. split.
  { unfold DecimalRep. rewrite Zlength_replace_Znth. repeat split; auto.
    apply digit_replace__multiply_transition; auto. }
  split.
  { apply sublist_ext__multiply_transition; rewrite ?Zlength_replace_Znth; try lia.
    intros j Hj. rewrite Znth_replace_Znth_Diff by lia. apply Hsame; lia. }
  assert (Hp : sublist 0 i (replace_Znth i ((Znth i output 0 * factor + carry) mod 10) output)
      = sublist 0 i output).
  { apply sublist_ext__multiply_transition; rewrite ?Zlength_replace_Znth; try lia.
    intros j Hj; rewrite Znth_replace_Znth_Diff by lia; reflexivity. }
  rewrite !prefix_digit__multiply_transition by (rewrite ?Zlength_replace_Znth; lia).
  rewrite Hp, Znth_replace_Znth_Same by lia.
  rewrite <- (Hsame i ltac:(lia)).
  rewrite Z.add_1_r, Z.pow_succ_r by lia.
  pose proof (Z.div_mod (Znth i output 0 * factor + carry) 10 ltac:(lia)).
  nia.
Qed.
Lemma decimal_divide_step__divide_transition : forall width input i divisor rem high q,
  DecimalRep width input (decimal_value input) ->
  0 <= i < width -> 0 < divisor -> 0 <= rem < divisor ->
  DecimalRep (width-i-1) high q ->
  decimal_value (sublist (i+1) width input) = divisor*q+rem ->
  DecimalRep (width-i) (((10*rem+Znth i input 0)/divisor)::high)
    ((10*rem+Znth i input 0)/divisor+10*q) /\
  decimal_value (sublist i width input) =
    divisor*((10*rem+Znth i input 0)/divisor+10*q)+
      (10*rem+Znth i input 0) mod divisor.
Proof.
  intros width input i divisor rem high q [Hlen [Hall Hval]] Hi Hd Hr
    [Hhighlen [Hhighall Hhighval]] Heq.
  assert (Hdigit: 0 <= Znth i input 0 <= 9).
  { unfold BigInteger in Hall. rewrite Forall_forall in Hall. apply Hall.
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hlen. lia. }
  assert (Hcurrent: 0 <= 10*rem+Znth i input 0 < 10*divisor) by nia.
  assert (Hquot: 0 <= (10*rem+Znth i input 0)/divisor <= 9).
  { split.
    - apply Z.div_pos; lia.
    - assert ((10*rem+Znth i input 0)/divisor < 10).
      { apply Z.div_lt_upper_bound; lia. } lia. }
  assert (Hsplit: sublist i width input = Znth i input 0 :: sublist (i+1) width input).
  { rewrite (sublist_split i width (i+1)) by lia.
    rewrite (sublist_single 0 i input) by lia. reflexivity. }
  split.
  - unfold DecimalRep. split.
    + rewrite Zlength_cons. lia.
    + split.
      * constructor; assumption.
      * change ((10*rem+Znth i input 0)/divisor + 10*decimal_value high =
          (10*rem+Znth i input 0)/divisor + 10*q). rewrite Hhighval. reflexivity.
  - rewrite Hsplit.
    change (Znth i input 0 + 10*decimal_value (sublist (i+1) width input) =
      divisor*((10*rem+Znth i input 0)/divisor+10*q)+
      (10*rem+Znth i input 0) mod divisor).
    rewrite Heq.
    pose proof (Z.div_mod (10*rem+Znth i input 0) divisor ltac:(lia)). nia.
Qed.
Lemma updated_prefix_split__divide_transition : forall (oldq : list Z) (i digit : Z),
  0 <= i -> i+1 <= Zlength oldq ->
  replace_Znth i digit (sublist 0 (i+1) oldq) = sublist 0 i oldq ++ [digit].
Proof.
  intros oldq i digit Hi Hlen.
  rewrite (sublist_split 0 (i+1) i) by lia.
  rewrite (sublist_single 0 i oldq) by lia.
  rewrite replace_Znth_app_r by (rewrite Zlength_sublist by lia; lia).
  rewrite replace_Znth_nothing by (rewrite Zlength_sublist by lia; lia).
  rewrite Zlength_sublist by lia.
  replace (i-(i-0)) with 0 by lia. reflexivity.
Qed.
Lemma copy_prefix_step__maximum_control : forall (c b : list Z) digits j,
  Zlength c = digits -> Zlength b = digits -> 0 <= j < digits ->
  replace_Znth j (Znth j c 0) (sublist 0 j c ++ sublist j digits b) =
  sublist 0 (j + 1) c ++ sublist (j + 1) digits b.
Proof.
  intros c b digits j Hc Hb Hj.
  rewrite (sublist_split j digits (j + 1) b) by lia.
  rewrite (sublist_single 0 j b) by lia.
  rewrite replace_Znth_app_r by (rewrite Zlength_sublist by lia; lia).
  rewrite replace_Znth_nothing by (rewrite Zlength_sublist by lia; lia).
  rewrite Zlength_sublist by lia.
  replace (j - (j - 0)) with 0 by lia.
  change (sublist 0 j c ++ Znth j c 0 :: sublist (j + 1) digits b =
    sublist 0 (j + 1) c ++ sublist (j + 1) digits b).
  rewrite (sublist_split 0 (j + 1) j c) by lia.
  rewrite (sublist_single 0 j c) by lia.
  rewrite <- app_assoc. reflexivity.
Qed.
Lemma decimal_digits_compare__maximum_result : forall c b i,
  Forall (fun d => 0 <= d <= 9) c ->
  Forall (fun d => 0 <= d <= 9) b ->
  Zlength c = Zlength b -> 0 <= i < Zlength c ->
  sublist (i + 1) (Zlength c) c = sublist (i + 1) (Zlength c) b ->
  Znth i c 0 < Znth i b 0 -> decimal_value c < decimal_value b.
Proof.
  induction c as [|x c IH]; intros b i Hc Hb Hlen Hi Hsuffix Hd.
  - rewrite Zlength_nil in Hi. lia.
  - destruct b as [|y b].
    + rewrite Zlength_cons, Zlength_nil in Hlen.
      pose proof (Zlength_nonneg c). lia.
    + inversion Hc as [|? ? Hx Hct]; subst.
      inversion Hb as [|? ? Hy Hbt]; subst.
      repeat rewrite Zlength_cons in Hlen.
      rewrite Zlength_cons in Hi.
      destruct (Z.eq_dec i 0) as [->|Hnz].
      * repeat rewrite Znth0_cons in Hd.
        rewrite (sublist_cons2 (0 + 1) (Zlength (x :: c)) x c) in Hsuffix by
          (repeat rewrite Zlength_cons; lia).
        rewrite (sublist_cons2 (0 + 1) (Zlength (x :: c)) y b) in Hsuffix by
          (repeat rewrite Zlength_cons; lia).
        change (sublist 0 (Zlength (x :: c) - 1) c =
          sublist 0 (Zlength (x :: c) - 1) b) in Hsuffix.
        rewrite (sublist_self c) in Hsuffix by (rewrite Zlength_cons; lia).
        rewrite (sublist_self b) in Hsuffix by (rewrite Zlength_cons; lia).
        subst b.
        change (x + 10 * decimal_value c < y + 10 * decimal_value c). lia.
      * repeat rewrite Znth_cons in Hd by lia.
        rewrite (sublist_cons2 (i + 1) (Zlength (x :: c)) x c) in Hsuffix by
          (repeat rewrite Zlength_cons; lia).
        rewrite (sublist_cons2 (i + 1) (Zlength (x :: c)) y b) in Hsuffix by
          (repeat rewrite Zlength_cons; lia).
        rewrite Zlength_cons in Hsuffix.
        replace (i + 1 - 1) with (i - 1 + 1) in Hsuffix by lia.
        replace (Z.succ (Zlength c) - 1) with (Zlength c) in Hsuffix by lia.
        pose proof (IH b (i - 1) Hct Hbt ltac:(lia)
          ltac:(lia) Hsuffix Hd) as Htail.
        change (x + 10 * decimal_value c < y + 10 * decimal_value b). lia.
Qed.
Lemma decimal_high_digit_compare__maximum_result : forall width c b i,
  DecimalRep width c (decimal_value c) ->
  DecimalRep width b (decimal_value b) ->
  0 <= i < width ->
  sublist (i + 1) width c = sublist (i + 1) width b ->
  Znth i c 0 < Znth i b 0 -> decimal_value c < decimal_value b.
Proof.
  intros width c b i [Hc [Hdc _]] [Hb [Hdb _]] Hi Hsuffix Hd.
  eapply (decimal_digits_compare__maximum_result c b i);
    [exact Hdc | exact Hdb | lia | lia | | exact Hd].
  rewrite Hc. exact Hsuffix.
Qed.
Lemma decimal_value_app_zero__game_initialization : forall xs,
  decimal_value (xs ++ [0]) = decimal_value xs.
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (x + 10 * decimal_value (xs ++ [0]) = x + 10 * decimal_value xs).
  now rewrite IH.
Qed.
Lemma decimal_append_zero__game_initialization : forall width xs,
  DecimalRep width xs 0 -> DecimalRep (width+1) (xs++[0]) 0.
Proof.
  intros width xs [Hlen [Hdigits Hvalue]].
  unfold DecimalRep. split.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
  - split.
    + apply Forall_app. split; [exact Hdigits|]. repeat constructor; lia.
    + rewrite decimal_value_app_zero__game_initialization. exact Hvalue.
Qed.
Lemma king_encoding__game_initialization : forall width xs king,
  4 <= width -> 1 <= king <= 9999 -> DecimalRep width xs 0 ->
  DecimalRep width
    (replace_Znth 3 (king / 1000)
      (replace_Znth 2 ((king / 100) mod 10)
        (replace_Znth 1 ((king / 10) mod 10)
          (replace_Znth 0 (king mod 10) xs)))) king.
Proof.
  intros width xs king Hw Hking Hrep.
  destruct Hrep as [Hlen [Hd Hv]].
  destruct xs as [|a xs]; [rewrite Zlength_nil in Hlen; lia|].
  destruct xs as [|b xs]; [rewrite Zlength_cons, Zlength_nil in Hlen; lia|].
  destruct xs as [|c xs]; [rewrite !Zlength_cons, Zlength_nil in Hlen; lia|].
  destruct xs as [|d xs]; [rewrite !Zlength_cons, Zlength_nil in Hlen; lia|].
  inversion Hd as [|? ? Ha Hrest].
  inversion Hrest as [|? ? Hb Hrest2].
  inversion Hrest2 as [|? ? Hc Hrest3].
  inversion Hrest3 as [|? ? Hdd Htail].
  pose proof (decimal_value_nonnegative__multiply_transition xs Htail) as Hnonneg.
  change (a + 10 * (b + 10 * (c + 10 * (d + 10 * decimal_value xs))) = 0) in Hv.
  assert (Htailzero : decimal_value xs = 0) by lia.
  change (DecimalRep width
    (king mod 10 :: (king/10) mod 10 :: (king/100) mod 10 :: king/1000 :: xs) king).
  unfold DecimalRep. split.
  - rewrite !Zlength_cons in *. exact Hlen.
  - split.
    + assert (Hdigit0 : 0 <= king mod 10 <= 9) by (pose proof (Z.mod_pos_bound king 10 ltac:(lia)); lia).
      assert (Hdigit1 : 0 <= (king/10) mod 10 <= 9) by (pose proof (Z.mod_pos_bound (king/10) 10 ltac:(lia)); lia).
      assert (Hdigit2 : 0 <= (king/100) mod 10 <= 9) by (pose proof (Z.mod_pos_bound (king/100) 10 ltac:(lia)); lia).
      assert (Hdigit3 : 0 <= king/1000 <= 9).
      { split; [apply Z.div_pos; lia|].
        assert (king/1000 < 10) by (apply Z.div_lt_upper_bound; lia). lia. }
      repeat constructor; (lia || assumption).
    + change (king mod 10 + 10 * ((king/10) mod 10 +
        10 * ((king/100) mod 10 + 10 * (king/1000 + 10 * decimal_value xs))) = king).
      rewrite Htailzero.
      pose proof (Z.div_mod king 10 ltac:(lia)) as E0.
      pose proof (Z.div_mod (king/10) 10 ltac:(lia)) as E1.
      pose proof (Z.div_mod (king/100) 10 ltac:(lia)) as E2.
      rewrite Z.div_div in E1, E2 by lia.
      change (king/10 = 10 * (king/100) + (king/10) mod 10) in E1.
      change (king/100 = 10 * (king/1000) + (king/100) mod 10) in E2.
      lia.
Qed.
Lemma fold_mul_app__game_transition : forall (xs ys : list Z),
 fold_right Z.mul 1 (xs ++ ys) = fold_right Z.mul 1 xs * fold_right Z.mul 1 ys.
Proof. induction xs as [|x xs IH]; intros ys; cbn [List.app List.fold_right]; rewrite ?IH; ring. Qed.
Lemma left_product_step__game_transition : forall l i,
 0 <= i < Zlength l -> left_product l (i+1) = left_product l i * Znth i l 0.
Proof.
 intros l i Hi. unfold left_product.
 rewrite (sublist_split 0 (i+1) i l) by lia.
 rewrite (sublist_single 0 i l) by lia.
 rewrite fold_mul_app__game_transition. cbn [List.fold_right]. ring.
Qed.
Lemma positive_Znth_range__game_transition : forall l i,
 0 <= i -> 1 <= Znth i l 0 -> i < Zlength l.
Proof.
 intros l i Hi Hp. destruct (Z_lt_ge_dec i (Zlength l)); auto.
 unfold Znth in Hp. rewrite nth_overflow in Hp; [lia|].
 rewrite Zlength_correct in g. lia.
Qed.
Lemma prefix_growth__game_transition : forall i n p factor,
 0 <= i < n -> p < 10^(4*(i+1)) -> 1 <= factor <= 9999 ->
 p*factor < 10^(4*(i+2)) /\ p*factor < 10^(4*(n+1)).
Proof.
 intros i n p factor Hi Hp Hf.
 assert (Hpow : 0 < 10^(4*(i+1))) by (apply Z.pow_pos_nonneg; lia).
 assert (Hg : p*factor < 10^(4*(i+2))).
 { replace (4*(i+2)) with (4*(i+1)+4) by ring.
   rewrite Z.pow_add_r by lia. change (p * factor < 10 ^ (4 * (i + 1)) * 10000).
   destruct (Z_lt_ge_dec p 0); nia. }
 split; auto. eapply Z.lt_le_trans; [exact Hg|].
 apply Z.pow_le_mono_r; lia.
Qed.
Lemma reward_maximum_step__game_transition : forall king l r i answer,
 RewardMaximum king l r i answer -> 0 <= i ->
 RewardMaximum king l r (i+1) (Z.max (MinisterReward king l r i) answer).
Proof.
 intros king l r i answer H Hi.
 unfold RewardMaximum, max_value_of_subset_with_default,
 max_value_of_subset, max_object_of_subset in *.
 change (((exists a, ((0 <= a < i) /\ (forall b, 0 <= b < i -> MinisterReward king l r b <= MinisterReward king l r a)) /\ MinisterReward king l r a = answer) /\ 0 <= answer) \/ ((forall a, 0 <= a < i -> MinisterReward king l r a <= 0) /\ 0 = answer)) in H.
 change (((exists a, ((0 <= a < i+1) /\ (forall b, 0 <= b < i+1 -> MinisterReward king l r b <= MinisterReward king l r a)) /\ MinisterReward king l r a = Z.max (MinisterReward king l r i) answer) /\ 0 <= Z.max (MinisterReward king l r i) answer) \/ ((forall a, 0 <= a < i+1 -> MinisterReward king l r a <= 0) /\ 0 = Z.max (MinisterReward king l r i) answer)).
 destruct (Z_le_gt_dec (MinisterReward king l r i) answer) as [Hle|Hgt].
 - rewrite Z.max_r by lia.
   destruct H as [[[a [[Ha Hall] Heq]] Hzero]|[Hall Heq]].
   + left. split; [exists a; split; [split; [lia|]|exact Heq]|exact Hzero].
     intros b Hb. destruct (Z_lt_ge_dec b i); [apply Hall; lia|].
     assert (b=i) by lia. subst b. lia.
   + right. split; [|exact Heq]. intros b Hb.
     destruct (Z_lt_ge_dec b i); [apply Hall; lia|].
     assert (b=i) by lia. subst b. lia.
 - rewrite Z.max_l by lia. left. split.
   + exists i. split; [split; [lia|]|reflexivity].
     intros b Hb. destruct (Z_lt_ge_dec b i).
     * destruct H as [[[a [[Ha Hall] Heq]] Hzero]|[Hall Heq]].
       -- specialize (Hall b ltac:(lia)). lia.
       -- specialize (Hall b ltac:(lia)). lia.
     * assert (b=i) by lia. subst b. lia.
   + destruct H as [[[a [[Ha Hall] Heq]] Hzero]|[Hall Heq]]; lia.
Qed.
