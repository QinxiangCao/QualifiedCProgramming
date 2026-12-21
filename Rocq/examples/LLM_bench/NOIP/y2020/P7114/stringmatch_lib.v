From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import SumLib.
Import ListNotations.
Local Open Scope Z_scope.

(* Characters retain their source codes, 97 through 122. *)
Definition CharacterParity (s : list Z) (c : Z) : Z :=
  if Z.odd (Zlength (filter (Z.eqb c) s)) then 1 else 0.

Definition OddCharacters (s : list Z) : Z :=
  Sum.sum (fun c : Z => 97 <= c < 123) (CharacterParity s).

Definition Substrings (s : list Z) : list (list Z) :=
  flat_map (fun lo => map (fun hi => sublist lo hi s)
                          (Zrange lo (Zlength s + 1)))
           (Zrange 0 (Zlength s + 1)).

(* The finite universe contains strings, rather than length encodings.  The
   finite-list-member instance removes duplicates before counting. *)
Definition DecompositionUniverse (s : list Z) :=
  list_prod (Substrings s) (list_prod (Substrings s) (Substrings s)).

Definition ValidDecomposition
    (s : list Z) (abc : list Z * (list Z * list Z)) : Prop :=
  let '(a, (b, c)) := abc in
  0 < Zlength a /\ 0 < Zlength b /\ 0 < Zlength c /\
  OddCharacters a <= OddCharacters c /\
  exists copies : Z, 1 <= copies /\
    s = flat_map (fun _ => a ++ b) (Zrange 0 copies) ++ c.

Definition StringMatchingSpec (s : list Z) (answer : Z) : Prop :=
  answer = @Sum.sum _
    (fun abc => In abc (DecompositionUniverse s) /\ ValidDecomposition s abc)
    (finite_list_member' (fun x y => Sum.prop_dec (x = y))
       (DecompositionUniverse s) (ValidDecomposition s))
    (fun _ => 1).

(* Count precisely the valid triples in the completed block-length rows,
   together with the part of the current row before the specified end. *)
Definition CompletedDecompositions (s : list Z) (block end_before : Z) : Z :=
  @Sum.sum _
    (fun abc => In abc (DecompositionUniverse s) /\
       (ValidDecomposition s abc /\
        (Zlength (fst abc) + Zlength (fst (snd abc)) < block \/
         (Zlength (fst abc) + Zlength (fst (snd abc)) = block /\
          Zlength s - Zlength (snd (snd abc)) < end_before))))
    (finite_list_member' (fun x y => Sum.prop_dec (x = y))
       (DecompositionUniverse s)
       (fun abc => ValidDecomposition s abc /\
        (Zlength (fst abc) + Zlength (fst (snd abc)) < block \/
         (Zlength (fst abc) + Zlength (fst (snd abc)) = block /\
          Zlength s - Zlength (snd (snd abc)) < end_before))))
    (fun _ => 1).

Definition PrefixChoices (s : list Z) (before threshold : Z) : Z :=
  Sum.sum (fun cut : Z => 1 <= cut < before /\
    OddCharacters (sublist 0 cut s) <= threshold) (fun _ => 1).

Definition PrefixMatch (s : list Z) (offset count : Z) : Prop :=
  0 <= offset /\ 0 <= count /\ offset + count <= Zlength s /\
  sublist 0 count s = sublist offset (offset + count) s.

Definition LongestPrefix (s : list Z) (offset count : Z) : Prop :=
  PrefixMatch s offset count /\
  (offset + count = Zlength s \/
   Znth count s 0 <> Znth (offset + count) s 0).

(* Shared mathematical meanings of the work tables.  Ownership and lengths are
   deliberately separate, so mandatory pure split goals retain those facts. *)
Definition ZPrefixTable (s table : list Z) (before : Z) : Prop :=
  forall offset, 0 <= offset < before ->
    LongestPrefix s offset (Znth offset table 0).

Definition SuffixOddTable (s table : list Z) (from : Z) : Prop :=
  forall offset, from <= offset <= Zlength s ->
    Znth (offset - from) table 0 =
      OddCharacters (sublist offset (Zlength s) s).

Definition CharacterParities (s table : list Z) : Prop :=
  forall letter, 0 <= letter < 26 ->
    Znth letter table 0 = CharacterParity s (letter + 97).

(* Thresholds below updated_before already include prefixes of the new length;
   the other thresholds retain the previous prefix bound.  Setting 27 means the
   complete 27-entry table is described at the new bound. *)
Definition PrefixChoiceCounts
    (s table : list Z) (before updated_before : Z) : Prop :=
  forall threshold, 0 <= threshold <= 26 ->
    Znth threshold table 0 =
      PrefixChoices s (if threshold <? updated_before then before else before-1)
        threshold.

Definition RepeatedPrefix (s : list Z) (block upto : Z) : Prop :=
  exists copies : Z, 1 <= copies /\ upto = copies * block /\
    sublist 0 upto s =
      flat_map (fun _ => sublist 0 block s) (Zrange 0 copies).

From Stdlib Require Import Lia Psatz Ring Sorting.Permutation.
Lemma odd_characters_range__count_steps s : 0 <= OddCharacters s <= 26.
Proof.
  unfold OddCharacters.
  pose proof (sum_Z_range_bounds 97 123 (CharacterParity s) 0 1).
  assert (forall c, 97 <= c < 123 -> 0 <= CharacterParity s c <= 1).
  { intros; unfold CharacterParity; destruct (Z.odd _); lia. }
  specialize (H ltac:(lia) H0). exact H.
Qed.
Lemma count_enum__count_steps {A} (P : A -> Prop) (F : Sum.Finite P) :
  @Sum.sum A P F (fun _ => 1) = Z.of_nat (List.length (@Sum.enum A P F)).
Proof.
  unfold Sum.sum. induction (@Sum.enum A P F) as [|x xs IH]; [reflexivity|].
  change (1 + fold_right (fun _ acc => 1 + acc) 0 xs = Z.of_nat (S (List.length xs))).
  rewrite Nat2Z.inj_succ. lia.
Qed.
Lemma count_equiv__count_steps {A} (P Q : A -> Prop)
    (F : Sum.Finite P) (G : Sum.Finite Q) :
  (forall x, P x <-> Q x) ->
  @Sum.sum A P F (fun _ => 1) = @Sum.sum A Q G (fun _ => 1).
Proof.
  intros H. rewrite !count_enum__count_steps.
  f_equal. apply Permutation_length. apply NoDup_Permutation;
    try apply Sum.enum_nodup.
  intros x. rewrite <- !Sum.enum_ok. apply H.
Qed.
Lemma count_bijection__count_steps {A B} (P : A -> Prop) (Q : B -> Prop)
    (F : Sum.Finite P) (G : Sum.Finite Q) (f : A -> B) :
  (forall x, P x -> Q (f x)) ->
  (forall y, Q y -> exists x, P x /\ f x = y) ->
  (forall x y, P x -> P y -> f x = f y -> x = y) ->
  @Sum.sum A P F (fun _ => 1) = @Sum.sum B Q G (fun _ => 1).
Proof.
  intros Hf Hs Hi. rewrite !count_enum__count_steps.
  rewrite <- (length_map f (@Sum.enum A P F)).
  f_equal. apply Permutation_length. apply NoDup_Permutation.
  - apply Injective_map_NoDup_in; [|apply Sum.enum_nodup].
    intros x y Hx Hy He. apply Hi; [apply (proj2 (Sum.enum_ok _)); exact Hx|apply (proj2 (Sum.enum_ok _)); exact Hy|exact He].
  - apply Sum.enum_nodup.
  - intros y. rewrite in_map_iff, <- Sum.enum_ok.
    split.
    + intros [x [<- Hx]]. apply Hf. apply (proj2 (Sum.enum_ok _)); auto.
    + intros Hy. destruct (Hs y Hy) as [x [Hx He]].
      exists x. split; auto. apply (proj1 (Sum.enum_ok _)); auto.
Qed.
Lemma count_partition__count_steps {A} (P Q R : A -> Prop)
    (F : Sum.Finite P) (G : Sum.Finite Q) (H : Sum.Finite R) :
  (forall x, P x <-> Q x \/ R x) ->
  (forall x, Q x -> R x -> False) ->
  @Sum.sum A P F (fun _ => 1) =
    @Sum.sum A Q G (fun _ => 1) + @Sum.sum A R H (fun _ => 1).
Proof.
  intros He Hd. rewrite !count_enum__count_steps.
  rewrite <- Nat2Z.inj_add, <- length_app.
  f_equal. apply Permutation_length. apply NoDup_Permutation.
  - apply Sum.enum_nodup.
  - apply NoDup_app_intro; try apply Sum.enum_nodup.
    intros x Hx Hy. apply (Hd x); apply (proj2 (Sum.enum_ok _)); assumption.
  - intros x. rewrite in_app_iff, <- !Sum.enum_ok. apply He.
Qed.
Lemma count_injection_bound__count_steps {A B} (P : A -> Prop)
    (F : Sum.Finite P) (u : list B) (f : A -> B) :
  (forall x, P x -> In (f x) u) ->
  (forall x y, P x -> P y -> f x = f y -> x = y) ->
  @Sum.sum A P F (fun _ => 1) <= Z.of_nat (List.length u).
Proof.
  intros Hf Hi. rewrite count_enum__count_steps.
  rewrite <- (length_map f (@Sum.enum A P F)).
  apply Nat2Z.inj_le. apply NoDup_incl_length.
  - apply Injective_map_NoDup_in; [|apply Sum.enum_nodup].
    intros x y Hx Hy He. apply Hi; [apply (proj2 (Sum.enum_ok _)); exact Hx|apply (proj2 (Sum.enum_ok _)); exact Hy|exact He].
  - intros y Hy. apply in_map_iff in Hy as [x [<- Hx]].
    apply Hf. apply (proj2 (Sum.enum_ok _)); auto.
Qed.
Lemma zrange_length__count_steps lo hi :
  Zlength (Zrange lo hi) = Z.max 0 (hi-lo).
Proof.
  unfold Zrange. rewrite Zlength_correct.
  assert (forall n lo, List.length (Zrange_aux lo n) = n).
  { induction n; intros; simpl; auto. }
  rewrite H. lia.
Qed.
Lemma flat_const_length__count_steps {A B} (t : list A) (u : list B) :
  Zlength (flat_map (fun _ => t) u) = Zlength t * Zlength u.
Proof.
  induction u; simpl; rewrite ?Zlength_nil, ?Zlength_app, ?Zlength_cons in *; nia.
Qed.
Lemma valid_decomposition_coordinates__count_steps s a b c :
  ValidDecomposition s (a,(b,c)) ->
  let cut := Zlength a in let block := Zlength a + Zlength b in
  let ep := Zlength s - Zlength c in
  1 <= cut < block /\ block <= ep < Zlength s /\
  (exists q, 1 <= q /\ ep = q * block) /\
  a = sublist 0 cut s /\ b = sublist cut block s /\
  c = sublist ep (Zlength s) s /\ RepeatedPrefix s block ep.
Proof.
  intros (Ha & Hb & Hc & Ho & q & Hq & Hs). cbn zeta.
  pose proof (flat_const_length__count_steps (a++b) (Zrange 0 q)) as Hr.
  rewrite zrange_length__count_steps, Zlength_app in Hr.
  rewrite Z.max_r in Hr by lia.
  pose proof (f_equal (@Zlength Z) Hs) as Hlen.
  rewrite Zlength_app, Hr in Hlen.
  assert (Hfirst : sublist 0 (Zlength a + Zlength b) s = a++b).
  { rewrite Hs. rewrite sublist_split_app_l by (rewrite ?Hr; nia).
    rewrite <- Zlength_app. unfold Zrange.
    destruct (Z.to_nat (q-0)) eqn:Eq; [lia|].
    simpl. apply sublist_app_exact1. }
  assert (Haa : a = sublist 0 (Zlength a) s).
  { rewrite <- (Zsublist_Zsublist00 (Zlength a) (Zlength a + Zlength b) s) by lia.
    rewrite Hfirst, sublist_app_exact1. reflexivity. }
  assert (Hbb : b = sublist (Zlength a) (Zlength a + Zlength b) s).
  { rewrite <- (Zsublist_Zsublist0 (Zlength a + Zlength b)
      (Zlength a + Zlength b) (Zlength a) s) by lia.
    rewrite Hfirst. rewrite sublist_split_app_r with (len:=Zlength a) by lia.
    replace (Zlength a - Zlength a) with 0 by lia.
    replace (Zlength a + Zlength b - Zlength a) with (Zlength b) by lia.
    symmetry. apply sublist_self. reflexivity. }
  assert (Hcc : c = sublist (Zlength s - Zlength c) (Zlength s) s).
  { rewrite Hs, Zlength_app.
    rewrite sublist_split_app_r with
      (len:=Zlength (flat_map (fun _ => a++b) (Zrange 0 q))) by lia.
    replace (Zlength (flat_map (fun _ => a++b) (Zrange 0 q)) + Zlength c -
      Zlength c - Zlength (flat_map (fun _ => a++b) (Zrange 0 q))) with 0 by lia.
    replace (Zlength (flat_map (fun _ => a++b) (Zrange 0 q)) + Zlength c -
      Zlength (flat_map (fun _ => a++b) (Zrange 0 q))) with (Zlength c) by lia.
    symmetry. apply sublist_self. reflexivity. }
  repeat split; try lia; try nia; try assumption.
  - exists q. split; [assumption|nia].
  - exists q. repeat split; try assumption; try nia.
    rewrite Hfirst.
    replace (Zlength s - Zlength c) with
      (Zlength (flat_map (fun _ => a++b) (Zrange 0 q))) by nia.
    rewrite Hs. apply sublist_app_exact1.
Qed.
Lemma product_length__count_steps {A B} (u : list A) (v : list B) :
  Zlength (list_prod u v) = Zlength u * Zlength v.
Proof.
  induction u as [|x xs IH].
  - change (0 = 0 * Zlength v). lia.
  - change (Zlength (map (fun y => (x,y)) v ++ list_prod xs v) =
      Zlength (x::xs) * Zlength v).
    rewrite Zlength_app, Zlength_cons, IH.
    rewrite !Zlength_correct, length_map. nia.
Qed.
Lemma completed_count_cube__count_steps s block ep :
  0 <= Zlength s ->
  0 <= CompletedDecompositions s block ep <= Zlength s * Zlength s * Zlength s.
Proof.
  intros Hn. split.
  - unfold CompletedDecompositions. apply Sum.sum_nonneg. intros; lia.
  - unfold CompletedDecompositions.
    eapply Z.le_trans with (m:=Zlength
      (list_prod (Zrange 1 (Zlength s+1))
        (list_prod (Zrange 1 (Zlength s+1)) (Zrange 1 (Zlength s+1))))).
    + rewrite (Zlength_correct (list_prod (Zrange 1 (Zlength s+1))
        (list_prod (Zrange 1 (Zlength s+1)) (Zrange 1 (Zlength s+1))))).
      apply count_injection_bound__count_steps with
        (f:=fun abc => (Zlength (fst abc),(Zlength (fst (snd abc)),Zlength (snd (snd abc))))).
      * intros [a [b c]] [Hu [Hv Hdone]]. cbn.
        pose proof (valid_decomposition_coordinates__count_steps s a b c Hv)
          as ((Hcut & Hcutb) & (Hbep & Hepn) & Hq & Haa & Hbb & Hcc & Hr).
        unfold ValidDecomposition in Hv. cbn in Hv. destruct Hv as (Ha & Hb & Hc & _).
        rewrite !in_prod_iff, <- !In_Zrange. repeat split; lia.
      * intros [a [b c]] [a' [b' c']] [_ [Hv _]] [_ [Hv' _]] He.
        cbn in He. inversion He.
        pose proof (valid_decomposition_coordinates__count_steps s a b c Hv)
          as (_ & _ & _ & Haa & Hbb & Hcc & _).
        pose proof (valid_decomposition_coordinates__count_steps s a' b' c' Hv')
          as (_ & _ & _ & Haa' & Hbb' & Hcc' & _).
        rewrite Haa, Hbb, Hcc, Haa', Hbb', Hcc'. congruence.
    + rewrite !product_length__count_steps, !zrange_length__count_steps.
      replace (Zlength s + 1 - 1) with (Zlength s) by lia.
      rewrite Z.max_r by lia. nia.
Qed.
Lemma completed_row_start__count_steps s block :
  2 <= block <= Zlength s ->
  CompletedDecompositions s block 0 = CompletedDecompositions s block block.
Proof.
  intros Hb. unfold CompletedDecompositions. apply count_equiv__count_steps.
  intros [a [b c]]. cbn.
  split; intros [Hu [Hv Hd]];
    (split; [exact Hu|]; split; [exact Hv|]).
  - destruct Hd as [Hd|[Hd He]]; [left; exact Hd|].
    right. split; [exact Hd|lia].
  - pose proof (valid_decomposition_coordinates__count_steps s a b c Hv)
      as (_ & [Hbe Hen] & _).
    destruct Hd as [Hd|[Hd He]]; [left; exact Hd|lia].
Qed.
Lemma repeated_prefix_start__count_steps s block :
  RepeatedPrefix s block block.
Proof.
  exists 1. split; [lia|]. split; [lia|].
  change (sublist 0 block s = sublist 0 block s ++ []).
  symmetry. apply app_nil_r.
Qed.
Lemma flat_const_append__count_steps {A} (t : list A) q :
  0 <= q ->
  flat_map (fun _ => t) (Zrange 0 (q+1)) =
    flat_map (fun _ => t) (Zrange 0 q) ++ t.
Proof.
  intros Hq. unfold Zrange.
  replace (Z.to_nat (q+1-0)) with (S (Z.to_nat (q-0))) by lia.
  generalize (Z.to_nat (q-0)). intros n.
  assert (forall n lo, flat_map (fun _ : Z => t) (Zrange_aux lo (S n)) =
    flat_map (fun _ : Z => t) (Zrange_aux lo n) ++ t).
  { induction n0 as [|n0 IH]; intros lo.
    - simpl. rewrite app_nil_r. reflexivity.
    - change (t ++ flat_map (fun _ : Z => t) (Zrange_aux (lo+1) (S n0)) =
        (t ++ flat_map (fun _ : Z => t) (Zrange_aux (lo+1) n0)) ++ t).
      rewrite IH, app_assoc. reflexivity. }
  apply H.
Qed.
Lemma prefix_match_shrink__count_steps s off m b :
  PrefixMatch s off m -> 0 <= b <= m -> PrefixMatch s off b.
Proof.
  intros (Ho & Hm & Hn & He) Hb. repeat split; try lia.
  apply (f_equal (sublist 0 b)) in He.
  rewrite Zsublist_Zsublist00 in He by lia.
  rewrite Zsublist_Zsublist in He by lia.
  replace (0+off) with off in He by lia.
  replace (b+off) with (off+b) in He by lia. exact He.
Qed.
Lemma repeated_prefix_extend__count_steps s block ep m :
  0 < block <= ep -> ep+block <= Zlength s ->
  RepeatedPrefix s block ep -> PrefixMatch s ep m -> block <= m ->
  RepeatedPrefix s block (ep+block).
Proof.
  intros Hb Hn [q [Hq [He Hr]]] Hm Hbm.
  pose proof (prefix_match_shrink__count_steps s ep m block Hm ltac:(lia))
    as (_ & _ & _ & Hblock).
  exists (q+1). repeat split; try lia; try nia.
  rewrite (sublist_split 0 (ep+block) ep s) by lia.
  rewrite Hr, <- Hblock. symmetry. apply flat_const_append__count_steps. lia.
Qed.
Lemma substring_member__count_steps s lo hi :
  0 <= lo <= hi -> hi <= Zlength s -> In (sublist lo hi s) (Substrings s).
Proof.
  intros Hb Hn. unfold Substrings. apply in_flat_map.
  exists lo. split; [apply In_Zrange; lia|].
  apply in_map_iff. exists hi. split; [reflexivity|apply In_Zrange; lia].
Qed.
Lemma cell_reconstruct__count_steps s cut block ep :
  1 <= cut < block -> block <= ep < Zlength s ->
  RepeatedPrefix s block ep ->
  OddCharacters (sublist 0 cut s) <= OddCharacters (sublist ep (Zlength s) s) ->
  In (sublist 0 cut s,(sublist cut block s,sublist ep (Zlength s) s))
    (DecompositionUniverse s) /\
  (ValidDecomposition s
    (sublist 0 cut s,(sublist cut block s,sublist ep (Zlength s) s)) /\
   Zlength (sublist 0 cut s) + Zlength (sublist cut block s) = block /\
   Zlength s - Zlength (sublist ep (Zlength s) s) = ep).
Proof.
  intros Hcut Hep [q [Hq [He Hr]]] Ho.
  assert (Ha : Zlength (sublist 0 cut s) = cut) by (apply Zlength_sublist0; lia).
  assert (Hb : Zlength (sublist cut block s) = block-cut) by (apply Zlength_sublist; lia).
  assert (Hc : Zlength (sublist ep (Zlength s) s) = Zlength s-ep)
    by (apply Zlength_sublist; lia).
  split.
  - unfold DecompositionUniverse. rewrite !in_prod_iff.
    repeat split; apply substring_member__count_steps; lia.
  - split.
    + unfold ValidDecomposition. cbv beta iota zeta. split; [lia|]. split; [lia|].
      split; [lia|]. split; [exact Ho|]. exists q. split; [exact Hq|].
      rewrite <- (sublist_split 0 block cut s) by lia.
      rewrite <- Hr. rewrite <- (sublist_split 0 (Zlength s) ep s) by lia.
      symmetry. apply sublist_self. reflexivity.
    + split; lia.
Qed.
Lemma cell_count__count_steps s block ep :
  2 <= block <= ep -> ep < Zlength s -> RepeatedPrefix s block ep ->
  @Sum.sum _
    (fun abc => In abc (DecompositionUniverse s) /\
      (ValidDecomposition s abc /\
       Zlength (fst abc) + Zlength (fst (snd abc)) = block /\
       Zlength s - Zlength (snd (snd abc)) = ep))
    (finite_list_member' (fun x y => Sum.prop_dec (x=y)) (DecompositionUniverse s)
      (fun abc => ValidDecomposition s abc /\
       Zlength (fst abc) + Zlength (fst (snd abc)) = block /\
       Zlength s - Zlength (snd (snd abc)) = ep)) (fun _ => 1) =
  PrefixChoices s block (OddCharacters (sublist ep (Zlength s) s)).
Proof.
  intros Hb Hn Hr. symmetry. unfold PrefixChoices.
  apply count_bijection__count_steps with
    (f:=fun cut => (sublist 0 cut s,(sublist cut block s,sublist ep (Zlength s) s))).
  - intros cut [Hcut Ho]. apply cell_reconstruct__count_steps; auto; lia.
  - intros [a [b c]] [Hu [Hv [Hblock Hep]]]. cbn in Hblock, Hep.
    pose proof (valid_decomposition_coordinates__count_steps s a b c Hv)
      as (Hcut & Hend & Hq & Haa & Hbb & Hcc & _).
    exists (Zlength a). split.
    + split; [lia|]. unfold ValidDecomposition in Hv. cbn in Hv.
      destruct Hv as (_ & _ & _ & Ho & _). rewrite <- Haa, <- Hep, <- Hcc. exact Ho.
    + rewrite <- Hblock, <- Hep, <- Haa, <- Hbb, <- Hcc. reflexivity.
  - intros x y [Hx _] [Hy _] He.
    assert (Hp : sublist 0 x s = sublist 0 y s) by (inversion He; reflexivity).
    apply (f_equal (@Zlength Z)) in Hp.
    rewrite !Zlength_sublist0 in Hp by lia. exact Hp.
Qed.
Lemma completed_cell_step__count_steps s block ep :
  2 <= block <= ep -> ep < Zlength s -> RepeatedPrefix s block ep ->
  CompletedDecompositions s block (ep+block) = CompletedDecompositions s block ep +
    PrefixChoices s block (OddCharacters (sublist ep (Zlength s) s)).
Proof.
  intros Hb Hn Hr. rewrite <- (cell_count__count_steps s block ep Hb Hn Hr).
  unfold CompletedDecompositions. apply count_partition__count_steps.
  - intros [a [b c]]. cbn.
    split.
    + intros [Hu [Hv Hd]].
      destruct Hd as [Hsmall|[Hblock Hbefore]].
      * left. split; [exact Hu|]. split; [exact Hv|]. left. exact Hsmall.
      * pose proof (valid_decomposition_coordinates__count_steps s a b c Hv)
          as (_ & _ & [q [Hq He]] & _).
        destruct (Z_lt_ge_dec (Zlength s - Zlength c) ep) as [Hlt|Hge].
        -- left. split; [exact Hu|]. split; [exact Hv|]. right; auto.
        -- right. split; [exact Hu|]. split; [exact Hv|]. split; [exact Hblock|].
           destruct Hr as [r [Hrp [Hre _]]].
           destruct (Z_lt_ge_dec q r); [nia|].
           destruct (Z_lt_ge_dec r q); [nia|].
           assert (q=r) by lia. nia.
    + intros [[Hu [Hv Hd]]|[Hu [Hv [Hblock Hep]]]];
        (split; [exact Hu|]; split; [exact Hv|]).
      * destruct Hd as [Hd|[Hd Hend]]; [left; exact Hd|right; split; [exact Hd|lia]].
      * right. split; [exact Hblock|lia].
  - intros [a [b c]] [_ [_ Hd]] [_ [_ [Hb' He']]]. cbn in *.
    destruct Hd as [Hd|[Hd Hend]]; lia.
Qed.
Lemma flat_const_shift__count_steps {A} (t : list A) n lo hi :
  flat_map (fun _ : Z => t) (Zrange_aux lo n) =
    flat_map (fun _ : Z => t) (Zrange_aux hi n).
Proof.
  revert lo hi. induction n; intros; simpl; [reflexivity|].
  rewrite (IHn (lo+1) (hi+1)). reflexivity.
Qed.
Lemma flat_const_split__count_steps {A} (t : list A) q r :
  0 <= q -> 0 <= r ->
  flat_map (fun _ => t) (Zrange 0 (q+r)) =
    flat_map (fun _ => t) (Zrange 0 q) ++ flat_map (fun _ => t) (Zrange 0 r).
Proof.
  intros Hq Hr. unfold Zrange.
  replace (Z.to_nat (q+r-0)) with (Z.to_nat (q-0)+Z.to_nat (r-0))%nat by lia.
  rewrite Zrange_aux_app, flat_map_app.
  rewrite (flat_const_shift__count_steps t (Z.to_nat (r-0)) (0+Z.of_nat (Z.to_nat (q-0))) 0).
  reflexivity.
Qed.
Lemma valid_later_match__count_steps s a b c ep :
  ValidDecomposition s (a,(b,c)) ->
  let block := Zlength a+Zlength b in
  RepeatedPrefix s block ep -> block <= ep -> ep < Zlength s - Zlength c ->
  PrefixMatch s ep block.
Proof.
  intros Hv. cbn zeta. intros [r [Hr [Hep Hrep]]] Hbe Hlater.
  pose proof (valid_decomposition_coordinates__count_steps s a b c Hv)
    as (Hcut & [Hben Henn] & [q [Hq Hqep]] & Haa & Hbb & Hcc & _).
  assert (Hqr : r < q) by nia.
  assert (Hblock : sublist 0 (Zlength a+Zlength b) s = a++b).
  { rewrite (sublist_split 0 (Zlength a+Zlength b) (Zlength a) s) by lia.
    rewrite <- Haa, <- Hbb. reflexivity. }
  destruct Hv as (Ha & Hb & Hc & Ho & q' & Hq' & Hs).
  pose proof (f_equal (@Zlength Z) Hs) as Hlen.
  rewrite Zlength_app, flat_const_length__count_steps, zrange_length__count_steps,
    Zlength_app, Z.max_r in Hlen by lia.
  assert (Eq : q'=q) by nia. subst q'.
  assert (Hprelen : Zlength (flat_map (fun _ : Z => a++b) (Zrange 0 r)) = ep).
  { rewrite flat_const_length__count_steps, zrange_length__count_steps, Zlength_app.
    rewrite Z.max_r by lia. nia. }
  assert (Htaillen : Zlength a + Zlength b <=
    Zlength (flat_map (fun _ : Z => a++b) (Zrange 0 (q-r)))).
  { rewrite flat_const_length__count_steps, zrange_length__count_steps, Zlength_app.
    rewrite Z.max_r by lia. nia. }
  repeat split; try lia; try nia.
  rewrite Hblock, Hs.
  replace q with (r+(q-r)) at 1 by lia.
  rewrite flat_const_split__count_steps by lia.
  rewrite <- app_assoc.
  rewrite sublist_split_app_r with (len:=ep) by lia.
  replace (ep-ep) with 0 by lia.
  replace (ep+(Zlength a+Zlength b)-ep) with (Zlength a+Zlength b) by lia.
  rewrite sublist_split_app_l by lia. rewrite <- Zlength_app.
  unfold Zrange. destruct (Z.to_nat (q-r-0)) eqn:En; [lia|].
  simpl. symmetry. apply sublist_app_exact1.
Qed.
Lemma longest_blocks_match__count_steps s ep z block :
  LongestPrefix s ep z -> PrefixMatch s ep block -> z < block -> False.
Proof.
  intros [[Hep [Hz [Hzn Hez]]] Hstop] [Hep' [Hb [Hbn Heb]]] Hzb.
  destruct Hstop as [Hstop|Hstop]; [lia|].
  apply (f_equal (fun t => Znth z t 0)) in Heb.
  rewrite Znth_sublist in Heb by lia.
  rewrite Znth_sublist in Heb by lia.
  replace (z+0) with z in Heb by lia.
  replace (z+ep) with (ep+z) in Heb by lia. contradiction.
Qed.
Lemma completed_row_finish__count_steps s block ep :
  2 <= block <= ep -> ep < Zlength s -> RepeatedPrefix s block ep ->
  (Zlength s <= ep+block \/ exists z, LongestPrefix s ep z /\ z < block) ->
  CompletedDecompositions s (block+1) 0 = CompletedDecompositions s block ep +
    PrefixChoices s block (OddCharacters (sublist ep (Zlength s) s)).
Proof.
  intros Hb Hn Hr Hstop.
  rewrite <- (cell_count__count_steps s block ep Hb Hn Hr).
  unfold CompletedDecompositions. apply count_partition__count_steps.
  - intros [a [b c]]. cbn.
    split.
    + intros [Hu [Hv Hd]].
      pose proof (valid_decomposition_coordinates__count_steps s a b c Hv)
        as (Hcuts & [Hben Henn] & [q [Hq He]] & _).
      assert (Hle : Zlength a+Zlength b <= block) by lia.
      destruct (Z_lt_ge_dec (Zlength a+Zlength b) block) as [Hlt|Hge].
      * left. split; [exact Hu|]. split; [exact Hv|]. left; exact Hlt.
      * assert (Hblock : Zlength a+Zlength b = block) by lia.
        assert (Hend : Zlength s-Zlength c <= ep).
        { destruct (Z_le_gt_dec (Zlength s-Zlength c) ep); [assumption|].
          destruct Hstop as [Hstop|[z [Hz Hzb]]].
          - destruct Hr as [r [Hrp [Hre _]]].
            assert (r<q) by nia. nia.
          - exfalso. apply (longest_blocks_match__count_steps s ep z block Hz); [|exact Hzb].
            rewrite <- Hblock. apply (valid_later_match__count_steps s a b c ep Hv);
              rewrite ?Hblock; auto; lia. }
        destruct (Z_lt_ge_dec (Zlength s-Zlength c) ep) as [Hlt|Hge'].
        -- left. split; [exact Hu|]. split; [exact Hv|]. right; auto.
        -- right. split; [exact Hu|]. split; [exact Hv|]. split; lia.
    + intros [[Hu [Hv Hd]]|[Hu [Hv [Hblock Hend]]]];
        (split; [exact Hu|]; split; [exact Hv|]).
      * left. destruct Hd as [Hd|[Hd He]]; lia.
      * left. lia.
  - intros [a [b c]] [_ [_ Hd]] [_ [_ [Hb' He']]]. cbn in *.
    destruct Hd as [Hd|[Hd Hend]]; lia.
Qed.
Lemma table_choice__count_steps s a ss block ep :
  0 <= ep <= Zlength s ->
  SuffixOddTable s ss 0 -> PrefixChoiceCounts s a block 27 ->
  Znth (Znth ep ss 0) a 0 =
    PrefixChoices s block (OddCharacters (sublist ep (Zlength s) s)).
Proof.
  intros Hep Hs Ha.
  specialize (Hs ep Hep). replace (ep-0) with ep in Hs by lia.
  rewrite Hs.
  pose proof (odd_characters_range__count_steps (sublist ep (Zlength s) s)) as Ho.
  specialize (Ha (OddCharacters (sublist ep (Zlength s) s)) Ho).
  assert (He : (OddCharacters (sublist ep (Zlength s) s) <? 27) = true)
    by (apply Z.ltb_lt; lia).
  rewrite He in Ha. exact Ha.
Qed.
Lemma prefix_point__z_copy : forall s off len t,
  PrefixMatch s off len -> 0 <= t < len ->
  Znth t s 0 = Znth (off+t) s 0.
Proof.
  intros s off len t [Ho [Hl [Hb He]]] Ht.
  pose proof (f_equal (fun xs => Znth t xs 0) He) as H.
  change (Znth t (sublist 0 len s) 0 = Znth t (sublist off (off+len) s) 0) in H.
  rewrite !Znth_sublist in H by lia.
  replace (t+0) with t in H by lia.
  replace (t+off) with (off+t) in H by lia. exact H.
Qed.
Lemma prefix_intro__z_copy : forall s off len,
  0 <= off -> 0 <= len -> off+len <= Zlength s ->
  (forall t, 0 <= t < len -> Znth t s 0 = Znth (off+t) s 0) ->
  PrefixMatch s off len.
Proof.
  intros s off len Ho Hl Hb Hp. unfold PrefixMatch.
  repeat split; try lia.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite !Zlength_sublist by lia. lia.
  - intros t Ht. rewrite Zlength_sublist in Ht by lia.
    rewrite !Znth_sublist by lia.
    replace (t+0) with t by lia.
    replace (t+off) with (off+t) by lia. apply Hp. lia.
Qed.
Lemma z_window_seed__z_copy : forall s left i right zleft q m,
  0 < left < i -> right = left+zleft ->
  PrefixMatch s left zleft -> PrefixMatch s (i-left) q ->
  0 <= m <= q -> m <= right-i -> PrefixMatch s i m.
Proof.
  intros s left i right zleft q m Hli Hr Hp Hq Hm Hw.
  destruct Hp as [Hlo [Hz [Hb He]]].
  apply prefix_intro__z_copy; try lia.
  intros t Ht.
  pose proof (prefix_point__z_copy s (i-left) q t Hq ltac:(lia)) as H1.
  pose proof (prefix_point__z_copy s left zleft (i-left+t)
    ltac:(unfold PrefixMatch; repeat split; assumption) ltac:(lia)) as H2.
  replace (left+(i-left+t)) with (i+t) in H2 by lia.
  rewrite H1. exact H2.
Qed.
Lemma append_zero_at__z_copy : forall (xs : list Z) i,
  Zlength xs = i -> Znth i (xs++[0]) 0 = 0.
Proof.
  intros xs i Hi. rewrite app_Znth2 by lia.
  rewrite Hi. replace (i-i) with 0 by lia. reflexivity.
Qed.
Lemma character_parity_toggle__parity_steps : forall s ch c,
  CharacterParity (ch :: s) c =
    if Z.eqb c ch then 1 - CharacterParity s c else CharacterParity s c.
Proof.
  intros s ch c. unfold CharacterParity. simpl.
  destruct (Z.eqb c ch); [rewrite Zlength_cons|];
    try rewrite Z.odd_succ, <- Z.negb_odd; simpl;
    destruct (Z.odd (Zlength (filter (Z.eqb c) s))); reflexivity.
Qed.
Lemma sublist_suffix_step__parity_steps : forall l i,
  0 <= i < Zlength l ->
  sublist i (Zlength l) l = Znth i l 0 :: sublist (i+1) (Zlength l) l.
Proof.
  intros. rewrite (sublist_split i (Zlength l) (i+1)) by lia.
  rewrite (sublist_single 0 i l) by lia. reflexivity.
Qed.
Lemma sublist_prefix_step__parity_steps : forall l i,
  0 <= i < Zlength l ->
  sublist 0 (i+1) l = sublist 0 i l ++ [Znth i l 0].
Proof.
  intros. rewrite (sublist_split 0 (i+1) i) by lia.
  rewrite (sublist_single 0 i l) by lia. reflexivity.
Qed.
Lemma character_parity_app__parity_steps : forall s ch c,
  CharacterParity (s ++ [ch]) c = CharacterParity (ch :: s) c.
Proof.
  intros. unfold CharacterParity.
  assert (E : Zlength (filter (Z.eqb c) (s ++ [ch])) =
    Zlength (filter (Z.eqb c) (ch :: s))).
  { rewrite filter_app, Zlength_app. simpl.
    destruct (Z.eqb c ch); rewrite ?Zlength_cons, ?Zlength_nil; lia. }
  rewrite E. reflexivity.
Qed.
Lemma character_parity_bounds__parity_steps : forall s c,
  0 <= CharacterParity s c <= 1.
Proof. intros. unfold CharacterParity. destruct (Z.odd _); lia. Qed.
Lemma odd_characters_bounds__parity_steps : forall s,
  0 <= OddCharacters s <= 26.
Proof.
  intros. unfold OddCharacters.
  pose proof (sum_Z_range_bounds 97 123 (CharacterParity s) 0 1 ltac:(lia)
    ltac:(intros; apply character_parity_bounds__parity_steps)). lia.
Qed.
Lemma odd_characters_toggle__parity_steps : forall s ch,
  97 <= ch <= 122 ->
  OddCharacters (ch :: s) = OddCharacters s + 1 - 2 * CharacterParity s ch.
Proof.
  intros s ch Hch. unfold OddCharacters.
  rewrite (sum_Z_range_split 97 ch 123) by lia.
  rewrite (sum_Z_range_split 97 ch 123 (CharacterParity s)) by lia.
  rewrite (sum_Z_range_cons ch 123) by lia.
  rewrite (sum_Z_range_cons ch 123 (CharacterParity s)) by lia.
  assert (Hl : Sum.sum (fun c => 97 <= c < ch) (CharacterParity (ch :: s)) =
    Sum.sum (fun c => 97 <= c < ch) (CharacterParity s)).
  { apply sum_Z_range_ext. intros c Hc.
    rewrite character_parity_toggle__parity_steps. destruct (Z.eqb c ch) eqn:E; [apply Z.eqb_eq in E; lia|reflexivity]. }
  assert (Hr : Sum.sum (fun c => ch + 1 <= c < 123) (CharacterParity (ch :: s)) =
    Sum.sum (fun c => ch + 1 <= c < 123) (CharacterParity s)).
  { apply sum_Z_range_ext. intros c Hc.
    rewrite character_parity_toggle__parity_steps. destruct (Z.eqb c ch) eqn:E; [apply Z.eqb_eq in E; lia|reflexivity]. }
  rewrite Hl, Hr, character_parity_toggle__parity_steps, Z.eqb_refl. lia.
Qed.
Lemma parity_table_toggle__parity_steps : forall s p ch,
  97 <= ch <= 122 -> Zlength p = 26 -> CharacterParities s p ->
  CharacterParities (ch :: s)
    (replace_Znth (ch-97) (Z.lxor (Znth (ch-97) p 0) 1) p).
Proof.
  intros s p ch Hch Hlen Hp letter Hletter.
  destruct (Z.eq_dec letter (ch-97)) as [Heq|Hne].
  - subst letter. rewrite Znth_replace_Znth_Same by lia.
    rewrite (Hp (ch-97)) by lia.
    replace (ch-97+97) with ch by lia.
    rewrite character_parity_toggle__parity_steps, Z.eqb_refl.
    unfold CharacterParity. destruct (Z.odd _); reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. rewrite Hp by lia.
    rewrite character_parity_toggle__parity_steps. destruct (Z.eqb (letter+97) ch) eqn:E; [apply Z.eqb_eq in E; lia|reflexivity].
Qed.
Lemma parity_toggle_model__parity_steps : forall s p ch q,
  97 <= ch <= 122 -> Zlength p = 26 -> CharacterParities s p ->
  q = replace_Znth (ch-97) (Z.lxor (Znth (ch-97) p 0) 1) p ->
  CharacterParities (ch :: s) q /\
  (Znth (ch-97) q 0 <> 0 -> OddCharacters (ch :: s) = OddCharacters s + 1) /\
  (Znth (ch-97) q 0 = 0 -> OddCharacters (ch :: s) = OddCharacters s - 1) /\
  0 <= OddCharacters (ch :: s) <= 26.
Proof.
  intros s p ch q Hch Hlen Hp ->.
  split; [apply parity_table_toggle__parity_steps; auto|].
  rewrite Znth_replace_Znth_Same by lia.
  rewrite (Hp (ch-97)) by lia. replace (ch-97+97) with ch by lia.
  pose proof (odd_characters_toggle__parity_steps s ch Hch) as Hsum.
  split.
  - unfold CharacterParity in *. destruct (Z.odd _); simpl; intros; lia.
  - split.
    + unfold CharacterParity in *. destruct (Z.odd _); simpl; intros; lia.
    + apply odd_characters_bounds__parity_steps.
Qed.
Lemma odd_characters_app__parity_steps : forall s ch,
  OddCharacters (s ++ [ch]) = OddCharacters (ch :: s).
Proof.
  intros. unfold OddCharacters. apply sum_Z_range_ext.
  intros. apply character_parity_app__parity_steps.
Qed.
Lemma parity_toggle_prefix__parity_steps : forall l cut p q,
  0 <= cut < Zlength l -> 97 <= Znth cut l 0 <= 122 ->
  Zlength p = 26 -> CharacterParities (sublist 0 cut l) p ->
  q = replace_Znth (Znth cut l 0-97) (Z.lxor (Znth (Znth cut l 0-97) p 0) 1) p ->
  CharacterParities (sublist 0 (cut+1) l) q /\
  (Znth (Znth cut l 0-97) q 0 <> 0 ->
    OddCharacters (sublist 0 (cut+1) l) = OddCharacters (sublist 0 cut l) + 1) /\
  (Znth (Znth cut l 0-97) q 0 = 0 ->
    OddCharacters (sublist 0 (cut+1) l) = OddCharacters (sublist 0 cut l) - 1) /\
  0 <= OddCharacters (sublist 0 (cut+1) l) <= 26.
Proof.
  intros l cut p q Hi Hch Hp Hpar Hq.
  pose proof (parity_toggle_model__parity_steps (sublist 0 cut l) p
    (Znth cut l 0) q Hch Hp Hpar Hq) as [Htable Hrest].
  rewrite sublist_prefix_step__parity_steps by auto.
  split.
  - intros letter Hl. rewrite character_parity_app__parity_steps. apply Htable; auto.
  - rewrite odd_characters_app__parity_steps. exact Hrest.
Qed.
Lemma parity_toggle_suffix__parity_steps : forall l i p q,
  0 <= i < Zlength l -> 97 <= Znth i l 0 <= 122 ->
  Zlength p = 26 -> CharacterParities (sublist (i+1) (Zlength l) l) p ->
  q = replace_Znth (Znth i l 0-97) (Z.lxor (Znth (Znth i l 0-97) p 0) 1) p ->
  CharacterParities (sublist i (Zlength l) l) q /\
  (Znth (Znth i l 0-97) q 0 <> 0 ->
    OddCharacters (sublist i (Zlength l) l) = OddCharacters (sublist (i+1) (Zlength l) l) + 1) /\
  (Znth (Znth i l 0-97) q 0 = 0 ->
    OddCharacters (sublist i (Zlength l) l) = OddCharacters (sublist (i+1) (Zlength l) l) - 1) /\
  0 <= OddCharacters (sublist i (Zlength l) l) <= 26.
Proof.
  intros. rewrite sublist_suffix_step__parity_steps by auto.
  eapply parity_toggle_model__parity_steps; eauto.
Qed.
Lemma suffix_odd_cons__parity_steps : forall l ss i,
  SuffixOddTable l ss (i+1) ->
  SuffixOddTable l (OddCharacters (sublist i (Zlength l) l) :: ss) i.
Proof.
  intros l ss i Htable offset Hoff.
  destruct (Z.eq_dec offset i) as [->|Hne].
  - replace (i-i) with 0 by lia. reflexivity.
  - rewrite Znth_cons by lia. replace (offset-i-1) with (offset-(i+1)) by lia.
    apply Htable. lia.
Qed.
Lemma prefixchoices_range__parity_steps : forall s before threshold,
  PrefixChoices s before threshold =
    Sum.sum (fun cut => 1 <= cut < before)
      (fun cut => if Sum.prop_dec (OddCharacters (sublist 0 cut s) <= threshold) then 1 else 0).
Proof.
  intros. unfold PrefixChoices, Sum.sum.
  cbn [Sum.enum finite_Z_range finite_Z_range'].
  induction (Zrange 1 before) as [|x xs IH]; cbn [filter fold_right]; auto.
  destruct (Sum.prop_dec (OddCharacters (sublist 0 x s) <= threshold));
    cbn [filter fold_right]; lia.
Qed.
Lemma prefixchoices_below_new_odd__parity_steps : forall s before threshold,
  2 <= before -> threshold < OddCharacters (sublist 0 (before-1) s) ->
  PrefixChoices s before threshold = PrefixChoices s (before-1) threshold.
Proof.
  intros. rewrite !prefixchoices_range__parity_steps.
  pose proof (sum_Z_range_extend_right 1 (before-1)
    (fun cut => if Sum.prop_dec (OddCharacters (sublist 0 cut s) <= threshold) then 1 else 0)
    ltac:(lia)) as E.
  replace (before-1+1) with before in E by lia. rewrite E.
  destruct (Sum.prop_dec (OddCharacters (sublist 0 (before-1) s) <= threshold)); lia.
Qed.
Lemma prefixchoice_counts_below__parity_steps : forall s a before odd,
  2 <= before -> odd = OddCharacters (sublist 0 (before-1) s) ->
  PrefixChoiceCounts s a (before-1) 27 -> PrefixChoiceCounts s a before odd.
Proof.
  intros s a before odd Hb Ho Ha threshold Ht.
  specialize (Ha threshold Ht). unfold PrefixChoiceCounts in *.
  assert (E : (threshold <? 27) = true) by (apply Z.ltb_lt; lia).
  rewrite E in Ha. rewrite Ha.
  destruct (threshold <? odd) eqn:Et; [|reflexivity].
  symmetry. apply prefixchoices_below_new_odd__parity_steps; auto.
  apply Z.ltb_lt in Et. lia.
Qed.
Lemma flat_map_constant_length__count_result (xs a : list Z) :
  Zlength (flat_map (fun _ => a) xs) = Zlength xs * Zlength a.
Proof.
  induction xs as [|x xs IH].
  - simpl. rewrite Zlength_nil. ring.
  - simpl. rewrite Zlength_app, IH, Zlength_cons. ring.
Qed.
Lemma range_length__count_result low high :
  low <= high -> Zlength (Zrange low high) = high - low.
Proof.
  intros Hle. unfold Zrange.
  assert (Haux : forall n lo, Zlength (Zrange_aux lo n) = Z.of_nat n).
  { induction n; intros lo; simpl.
    - reflexivity.
    - rewrite Zlength_cons, IHn. lia. }
  rewrite Haux. lia.
Qed.
Lemma valid_block_bound__count_result s a b c :
  ValidDecomposition s (a, (b, c)) ->
  Zlength a + Zlength b < Zlength s.
Proof.
  unfold ValidDecomposition. simpl.
  intros [Ha [Hb [Hc [Hodd [copies [Hcopies Hs]]]]]].
  rewrite Hs, Zlength_app, flat_map_constant_length__count_result,
    range_length__count_result, Zlength_app by lia.
  nia.
Qed.
Lemma finite_filtered_ext__count_result {A : Type}
    (eq_dec : forall x y : A, {x = y} + {x <> y})
    (xs : list A) (P Q : A -> Prop) (f : A -> Z) :
  (forall x, In x xs -> (P x <-> Q x)) ->
  @Sum.sum A (fun x => In x xs /\ P x)
    (finite_list_member' eq_dec xs P) f =
  @Sum.sum A (fun x => In x xs /\ Q x)
    (finite_list_member' eq_dec xs Q) f.
Proof.
  intros Hext. unfold Sum.sum, finite_list_member'. simpl.
  f_equal. apply filter_ext_in.
  intros x Hin. apply nodup_In in Hin.
  specialize (Hext x Hin).
  destruct (Sum.prop_dec (P x)), (Sum.prop_dec (Q x));
    try reflexivity; tauto.
Qed.
Lemma completed_to_spec__count_result s block :
  Zlength s <= block ->
  StringMatchingSpec s (CompletedDecompositions s block 0).
Proof.
  intros Hblock. unfold StringMatchingSpec, CompletedDecompositions.
  apply finite_filtered_ext__count_result.
  intros [a [b c]] Hin. simpl.
  split.
  - tauto.
  - intros Hvalid. split; [exact Hvalid |]. left.
    pose proof (valid_block_bound__count_result s a b c Hvalid). lia.
Qed.
Lemma prefix_match_extend__z_progress : forall s offset count,
  PrefixMatch s offset count ->
  offset + count < Zlength s ->
  Znth count s 0 = Znth (offset + count) s 0 ->
  PrefixMatch s offset (count + 1).
Proof.
  intros s offset count [Ho [Hc [Hb Heq]]] Hlt Hchar.
  unfold PrefixMatch. repeat split; try lia.
  rewrite (sublist_split 0 (count + 1) count s) by lia.
  rewrite (sublist_split offset (offset + (count + 1))
             (offset + count) s) by lia.
  replace (offset + (count + 1)) with (offset + count + 1) by lia.
  rewrite (sublist_single 0 count s) by lia.
  rewrite (sublist_single 0 (offset + count) s) by lia.
  rewrite Heq, Hchar. reflexivity.
Qed.
Lemma character_parity_empty__empty_string_states :
  forall c, CharacterParity [] c = 0.
Proof. intros; reflexivity. Qed.
Lemma odd_characters_empty__empty_string_states : OddCharacters [] = 0.
Proof.
  unfold OddCharacters.
  transitivity (Sum.sum (fun c : Z => 97 <= c < 123) (fun _ => 0)).
  - apply Sum.sum_ext. intros; apply character_parity_empty__empty_string_states.
  - apply Sum.sum_zero.
Qed.
Lemma completed_initial_empty__empty_string_states :
  forall s, CompletedDecompositions s 2 0 = 0.
Proof.
  intros s. unfold CompletedDecompositions.
  etransitivity; [apply Sum.sum_ext with (g := fun _ => 0)|apply Sum.sum_zero].
  intros [a [b c]] [_ [Hvalid Hselect]].
  unfold ValidDecomposition in Hvalid; simpl in Hvalid, Hselect.
  destruct Hvalid as [Ha [Hb [Hc [Hodd [copies [Hcopies Hs]]]]]].
  subst s. rewrite Zlength_app in Hselect.
  pose proof (Zlength_nonneg (flat_map (fun _ : Z => a ++ b) (Zrange 0 copies))).
  destruct Hselect as [Hlt|[Heq Hend]]; lia.
Qed.
Lemma prefix_choices_initial__empty_string_states :
  forall s threshold, PrefixChoices s 1 threshold = 0.
Proof.
  intros s threshold. unfold PrefixChoices.
  etransitivity; [apply Sum.sum_ext with (g := fun _ => 0)|apply Sum.sum_zero].
  intros cut [[Hlo Hhi] Hodd]; lia.
Qed.
Lemma fold_ones__threshold_updates {A : Type} (xs : list A) :
  fold_right (fun _ acc => 1 + acc) 0 xs = Z.of_nat (List.length xs).
Proof.
  induction xs as [|x xs IH].
  - reflexivity.
  - change (1 + fold_right (fun _ acc => 1 + acc) 0 xs =
      Z.of_nat (S (List.length xs))).
    rewrite IH, Nat2Z.inj_succ. lia.
Qed.
Lemma zrange_length__threshold_updates lo hi :
  Z.of_nat (List.length (Zrange lo hi)) = Z.max 0 (hi-lo).
Proof.
  unfold Zrange.
  assert (H : forall n z, List.length (Zrange_aux z n) = n).
  { induction n; intros; simpl; auto. }
  rewrite H. lia.
Qed.
Lemma prefixchoices_count__threshold_updates s before threshold :
  PrefixChoices s before threshold =
  Z.of_nat (List.length
    (filter (fun cut => if Sum.prop_dec
      (OddCharacters (sublist 0 cut s) <= threshold) then true else false)
      (Zrange 1 before))).
Proof.
  unfold PrefixChoices, Sum.sum.
  change (fold_right (fun _ acc => 1 + acc) 0
    (filter (fun cut => if Sum.prop_dec
      (OddCharacters (sublist 0 cut s) <= threshold) then true else false)
      (Zrange 1 before)) = Z.of_nat (List.length
    (filter (fun cut => if Sum.prop_dec
      (OddCharacters (sublist 0 cut s) <= threshold) then true else false)
      (Zrange 1 before)))).
  apply fold_ones__threshold_updates.
Qed.
Lemma prefixchoices_bounds__threshold_updates s before threshold :
  1 <= before -> 0 <= PrefixChoices s before threshold <= before-1.
Proof.
  intros Hb. rewrite prefixchoices_count__threshold_updates.
  pose proof (filter_length
    (fun cut => if Sum.prop_dec
      (OddCharacters (sublist 0 cut s) <= threshold) then true else false)
      (Zrange 1 before)) as Hfilter.
  apply (f_equal Z.of_nat) in Hfilter.
  rewrite Nat2Z.inj_add in Hfilter.
  rewrite zrange_length__threshold_updates in Hfilter.
  rewrite Z.max_r in Hfilter by lia. lia.
Qed.
Lemma prefixchoices_step__threshold_updates s before threshold :
  2 <= before -> OddCharacters (sublist 0 (before-1) s) <= threshold ->
  PrefixChoices s before threshold =
    PrefixChoices s (before-1) threshold + 1.
Proof.
  intros Hb Ho. rewrite !prefixchoices_count__threshold_updates.
  assert (Hr : Zrange 1 before = Zrange 1 (before-1) ++ [before-1]).
  { unfold Zrange.
    replace (Z.to_nat (before-1)) with
      ((Z.to_nat (before-1-1)) + 1)%nat by lia.
    rewrite Zrange_aux_app.
    change (Zrange_aux 1 (Z.to_nat (before-1-1)) ++
      [1 + Z.of_nat (Z.to_nat (before-1-1))] =
      Zrange_aux 1 (Z.to_nat (before-1-1)) ++ [before-1]).
    replace (1 + Z.of_nat (Z.to_nat (before-1-1))) with (before-1) by lia.
    reflexivity. }
  rewrite Hr, filter_app, length_app. simpl.
  destruct (Sum.prop_dec (OddCharacters (sublist 0 (before-1) s) <= threshold));
    simpl; lia.
Qed.
