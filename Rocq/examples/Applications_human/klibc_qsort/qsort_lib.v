From SimpleC.Verification Require Import VCPrelude.
From SimpleC.SL Require Import ArrayLibCore.
From Stdlib Require Export Sorted.
Import naive_C_Rules.
Import ListNotations.
Local Open Scope sac.
Local Open Scope Z_scope.

Definition qsort_element_at {A} (repr : list Z -> A -> Assertion)
    (p size : Z) (a : A) : Assertion :=
  EX bytes : list Z, UCharArray.full p size bytes ** repr bytes a.

Definition qsort_total_preorder {A} (le : A -> A -> Prop) : Prop :=
  (forall a b, le a b \/ le b a) /\
  (forall a b c, le a b -> le b c -> le a c).

Definition qsort_comparison {A} (le : A -> A -> Prop) (a b : A)
    (result : Z) : Prop :=
  (result < 0 /\ le a b /\ ~ le b a) \/
  (result = 0 /\ le a b /\ le b a) \/
  (0 < result /\ le b a /\ ~ le a b).

Definition qsort_slot_address (base count size p : Z) : Prop :=
  exists i, 0 <= i < count /\ p = base + i * size.

Definition qsort_cmp_spec {A} (repr : list Z -> A -> Assertion) (le : A -> A -> Prop)
    (base count size cmp : Z) : Assertion :=
  func_ptr_spec cmp (fun F =>
    ALL a : A, ALL b : A,
    HoareFun ([ *void; *void ], i32)%ctype
      (fun '(p, q) =>
        “ qsort_slot_address base count size p ” &&
        “ qsort_slot_address base count size q ” &&
        qsort_element_at repr p size a ** qsort_element_at repr q size b)
      (fun '(p, q) result =>
        “ qsort_comparison le a b result ” &&
        qsort_element_at repr p size a ** qsort_element_at repr q size b)
      F).

Definition qsort_reprs {A} (repr : list Z -> A -> Assertion)
    (values : list A) (rows : list (list Z)) : Assertion :=
  “ List.length rows = List.length values ” &&
  iter_sepcon (map (fun '(bytes, a) => repr bytes a) (combine rows values)).

Definition qsort_pure_repr {A} (repr : list Z -> A -> Prop)
    (bytes : list Z) (a : A) : Assertion :=
  “ repr bytes a ” && emp.

Lemma qsort_reprs_pure {A} (repr : list Z -> A -> Prop) values rows :
  qsort_reprs (qsort_pure_repr repr) values rows --||--
  “ Forall2 repr rows values ” && emp.
Proof.
  unfold qsort_reprs, qsort_pure_repr.
  revert rows. induction values as [|a values IH]; intros [|bytes rows];
    cbn [length combine map].
  - rewrite logic_equiv_iter_sepcon_nil. split; entailer!.
  - split; Intros; [discriminate | inversion H].
  - split; Intros; [discriminate | inversion H].
  - rewrite logic_equiv_iter_sepcon_cons.
    split.
    + Intros. elim_emp.
      transitivity ((“ repr bytes a ” && emp) **
        (“ length rows = length values ” &&
        iter_sepcon (map (fun '(row, v) => “ repr row v ” && emp) (combine rows values)))).
      { entailer!. }
      rewrite IH. Intros. entailer!.
    + Intros. inversion H as [|? ? ? ? Hhead Htail]; subst.
      pose proof (@Forall2_length _ _ _ _ _ Htail).
      transitivity ((“ repr bytes a ” && emp) ** (“ Forall2 repr rows values ” && emp)).
      { entailer!. }
      rewrite <- IH. Intros. entailer!.
Qed.

Lemma qsort_reprs_count {A} (repr : list Z -> A -> Assertion)
    base count size values rows :
  UCharArray2.full base count size rows ** qsort_reprs repr values rows |--
  “ count = Zlength values ”.
Proof.
  prop_apply (UCharArray2.full_Zlength base count size rows).
  unfold qsort_reprs. Intros.
  rewrite !Zlength_correct in *. entailer!.
Qed.

Local Lemma qsort_reprs_array_from {A} (repr : list Z -> A -> Assertion)
    base size values lo :
  (EX rows : list (list Z),
    store_array_rec (UCharArray2.row_store size) base lo
      (lo + Zlength values) rows **
    (“ List.length rows = List.length values ” &&
     iter_sepcon (map (fun '(bytes, a) => repr bytes a) (combine rows values)))) --||--
  store_array_rec
    (fun p i => qsort_element_at repr (p + i * size) size)
    base lo (lo + Zlength values) values.
Proof.
  revert lo.
  induction values as [|a values IH]; intro lo.
  - rewrite Zlength_nil, Z.add_0_r. cbn [store_array_rec].
    split.
    + Intros rows. destruct rows; cbn [length combine map store_array_rec] in *;
        rewrite ?logic_equiv_iter_sepcon_nil; entailer!.
    + Exists (@nil (list Z)). cbn [length combine map store_array_rec].
      rewrite logic_equiv_iter_sepcon_nil. entailer!.
  - cbn [store_array_rec].
    replace (lo + Zlength (a :: values)) with
      (lo + 1 + Zlength values) by (rewrite Zlength_cons; lia).
    split.
    + Intros rows. destruct rows as [|bytes rows].
      { cbn [length] in *. discriminate. }
      cbn [length] in *.
      cbn [store_array_rec combine map]. rewrite logic_equiv_iter_sepcon_cons.
      rewrite <- IH. unfold UCharArray2.row_store, UCharArray2.row_addr.
      change StoreUCharAsElement.sizeA with 1. rewrite Z.mul_1_r.
      unfold qsort_element_at. Exists bytes rows. entailer!.
    + unfold qsort_element_at at 1. Intros bytes.
      rewrite <- IH. Intros rows.
      Exists (bytes :: rows).
      cbn [length store_array_rec combine map]. rewrite logic_equiv_iter_sepcon_cons.
      unfold UCharArray2.row_store, UCharArray2.row_addr.
      change StoreUCharAsElement.sizeA with 1. rewrite Z.mul_1_r.
      entailer!.
Qed.

Lemma qsort_reprs_array {A} (repr : list Z -> A -> Assertion)
    base size values :
  (EX rows : list (list Z),
    UCharArray2.full base (Zlength values) size rows **
    qsort_reprs repr values rows) --||--
  store_array (fun p i => qsort_element_at repr (p + i * size) size)
    base (Zlength values) values.
Proof. apply (qsort_reprs_array_from repr base size values 0). Qed.

Definition qsort_at {A} (values : list A) (index : Z) (value : A) : Prop :=
  0 <= index /\ nth_error values (Z.to_nat index) = Some value.

Definition qsort_replace_pair {A} (values : list A) (i j : Z) (a b : A) : list A :=
  replace_Znth j b (replace_Znth i a values).

Definition qsort_prefix_ordered {A} (le : A -> A -> Prop)
    (values : list A) (checked : Z) : Prop :=
  forall index a b,
    index < checked ->
    qsort_at values index a ->
    qsort_at values (index + 1) b ->
    le a b.

Definition qsort_swap_progress (from to : list Z) (i n : Z) : list Z :=
  sublist 0 i to ++ sublist i n from.

Lemma qsort_at_exists {A} (xs : list A) i :
  0 <= i < Zlength xs -> exists x, qsort_at xs i x.
Proof.
  rewrite Zlength_correct. intros [Hlo Hhi].
  assert (Hbound : (Z.to_nat i < length xs)%nat) by lia.
  apply nth_error_Some in Hbound.
  destruct (nth_error xs (Z.to_nat i)) as [x|] eqn:Hx; [|congruence].
  exists x. split; assumption.
Qed.

Lemma qsort_at_range {A} (xs : list A) i x :
  qsort_at xs i x -> 0 <= i < Zlength xs.
Proof.
  intros [Hlo Hx]. rewrite Zlength_correct.
  assert (nth_error xs (Z.to_nat i) <> None) as Hsome by congruence.
  apply nth_error_Some in Hsome. lia.
Qed.

Lemma qsort_prefix_start {A} (le : A -> A -> Prop) xs :
  qsort_prefix_ordered le xs 0.
Proof. intros index a b Hchecked [Hlo _] _. lia. Qed.

Lemma qsort_prefix_step {A} (le : A -> A -> Prop) xs i a b result :
  qsort_at xs i a ->
  qsort_at xs (i + 1) b ->
  qsort_prefix_ordered le xs i ->
  qsort_comparison le a b result ->
  result <= 0 ->
  qsort_prefix_ordered le xs (i + 1).
Proof.
  intros [_ Ha] [_ Hb] Hprefix Hcomp Hr k x y Hk Hx Hy.
  destruct (Z_lt_ge_dec k i) as [Hlt|Hge].
  - eapply Hprefix; eauto.
  - assert (k = i) by lia. subst k.
    destruct Hx as [_ Hx], Hy as [_ Hy].
    rewrite Ha in Hx. rewrite Hb in Hy.
    injection Hx as <-. injection Hy as <-.
    unfold qsort_comparison in Hcomp. tauto || (destruct Hcomp as [[_ [H _]]|[[_ [H _]]|[H _]]]; auto; lia).
Qed.

Lemma qsort_prefix_finished {A} (le : A -> A -> Prop) xs :
  qsort_prefix_ordered le xs (Zlength xs - 1) -> Sorted le xs.
Proof.
  rewrite Sorted_LocallySorted_iff.
  induction xs as [|a tail IH]; intro H; [constructor|].
  destruct tail as [|b tail]; [constructor|].
  constructor.
  - apply IH.
    intros i x y Hi [Hi0 Hx] [_ Hy].
    rewrite !Zlength_correct in *. simpl length in *.
    apply (H (i + 1) x y); [lia| |].
    + split; [lia|].
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      exact Hx.
    + split; [lia|].
      replace (Z.to_nat (i + 1 + 1)) with (S (Z.to_nat (i + 1))) by lia.
      exact Hy.
  - apply (H 0 a b).
    + rewrite Zlength_correct. simpl length. lia.
    + split; [lia|reflexivity].
    + split; [lia|reflexivity].
Qed.

Lemma qsort_replace_nth_same {A} (xs : list A) k x :
  nth_error xs k = Some x -> replace_nth k xs x = xs.
Proof.
  revert k. induction xs; intros [|k] H; cbn in *; try discriminate.
  - congruence.
  - now rewrite IHxs by exact H.
Qed.

Lemma qsort_replace_nth_get {A} (xs : list A) k x :
  (k < length xs)%nat -> nth_error (replace_nth k xs x) k = Some x.
Proof.
  revert k. induction xs; intros [|k] H; cbn in *; try lia.
  - reflexivity.
  - apply IHxs. lia.
Qed.

Lemma qsort_replace_nth_other {A} (xs : list A) i j x :
  i <> j -> nth_error (replace_nth i xs x) j = nth_error xs j.
Proof.
  revert i j. induction xs; intros [|i] [|j] H; cbn in *;
    try reflexivity; try congruence.
  apply IHxs. congruence.
Qed.

Lemma qsort_replace_pair_same {A} (xs : list A) i j a b :
  qsort_at xs i a -> qsort_at xs j b -> qsort_replace_pair xs i j a b = xs.
Proof.
  intros [_ Hi] [_ Hj]. unfold qsort_replace_pair, replace_Znth.
  rewrite (@qsort_replace_nth_same A xs (Z.to_nat i) a Hi).
  exact (@qsort_replace_nth_same A xs (Z.to_nat j) b Hj).
Qed.

Lemma qsort_swap_permutation {A} (xs : list A) i j a b :
  i < j -> qsort_at xs i a -> qsort_at xs j b ->
  Permutation xs (qsort_replace_pair xs i j b a).
Proof.
  intros Hij [Hi Ha] [_ Hb].
  assert (Hj : 0 <= j) by lia.
  assert (D : Z.to_nat i <> Z.to_nat j) by lia.
  apply Permutation_nth_error. split.
  { apply Nat2Z.inj. rewrite <- !Zlength_correct.
    unfold qsort_replace_pair. now rewrite !Zlength_replace_Znth. }
  exists (fun k => if Nat.eq_dec k (Z.to_nat i) then Z.to_nat j
                   else if Nat.eq_dec k (Z.to_nat j) then Z.to_nat i else k).
  split.
  - intros x y. repeat destruct Nat.eq_dec; congruence.
  - intro k. unfold qsort_replace_pair, replace_Znth.
    destruct (Nat.eq_dec k (Z.to_nat i)) as [->|Hki].
    + rewrite qsort_replace_nth_other by congruence.
      rewrite qsort_replace_nth_get; [exact (eq_sym Hb)|].
      apply nth_error_Some. congruence.
    + destruct (Nat.eq_dec k (Z.to_nat j)) as [->|Hkj].
      * rewrite qsort_replace_nth_get; [exact (eq_sym Ha)|].
        apply nth_error_Some. rewrite qsort_replace_nth_other by congruence. congruence.
      * rewrite !qsort_replace_nth_other by congruence. reflexivity.
Qed.

Lemma qsort_gap_div_bounds gap :
  1 <= gap ->
  let step := (gap * 10) ÷ 13 in
  0 <= step < gap /\ ((step = 9 \/ step = 10) -> 11 < gap).
Proof.
  intros Hgap.
  rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_mod (gap * 10) 13 ltac:(lia)).
  pose proof (Z.mod_pos_bound (gap * 10) 13 ltac:(lia)).
  lia.
Qed.

Lemma qsort_swap_progress_start (xs ys : list Z) n :
  Zlength xs = n -> qsort_swap_progress xs ys 0 n = xs.
Proof.
  intros Hxs. unfold qsort_swap_progress.
  rewrite Zsublist_nil by lia. simpl. now apply sublist_self.
Qed.

Lemma qsort_swap_progress_done (xs ys : list Z) n :
  Zlength ys = n -> qsort_swap_progress xs ys n n = ys.
Proof.
  intros Hys. unfold qsort_swap_progress.
  rewrite (Zsublist_nil xs n n) by lia.
  rewrite app_nil_r. now apply sublist_self.
Qed.

Lemma qsort_swap_progress_read (xs ys : list Z) i n :
  0 <= i < n -> Zlength xs = n -> Zlength ys = n ->
  Znth i (qsort_swap_progress xs ys i n) 0 = Znth i xs 0.
Proof.
  intros Hi Hxs Hys.
  unfold qsort_swap_progress.
  assert (Hlen : Zlength (sublist 0 i ys) = i).
  { rewrite Zlength_sublist by lia. lia. }
  transitivity (Znth 0 (sublist i n xs) 0).
  - unfold Znth.
    rewrite app_nth2.
    + rewrite Zlength_correct in Hlen.
      replace (Z.to_nat i - length (sublist 0 i ys))%nat with 0%nat by lia.
      reflexivity.
    + rewrite Zlength_correct in Hlen. lia.
  - rewrite Znth_sublist by lia.
    now rewrite Z.add_0_l.
Qed.

Lemma qsort_swap_progress_step (xs ys : list Z) i n :
  0 <= i < n -> Zlength xs = n -> Zlength ys = n ->
  replace_Znth i (Znth i (qsort_swap_progress ys xs i n) 0)
    (qsort_swap_progress xs ys i n) = qsort_swap_progress xs ys (i + 1) n.
Proof.
  intros Hi Hxs Hys.
  rewrite qsort_swap_progress_read by assumption.
  unfold qsort_swap_progress.
  assert (Hlen : Zlength (sublist 0 i ys) = i).
  { rewrite Zlength_sublist by lia. lia. }
  rewrite replace_Znth_app_r by lia.
  rewrite replace_Znth_nothing by lia.
  rewrite Hlen. replace (i - i) with 0 by lia.
  rewrite (sublist_split i n (i + 1) xs) by lia.
  rewrite (sublist_single 0 i xs) by lia.
  rewrite (sublist_split 0 (i + 1) i ys) by lia.
  rewrite (sublist_single 0 i ys) by lia.
  rewrite <- app_assoc.
  reflexivity.
Qed.

Definition qsort_reprs_missing {A} (repr : list Z -> A -> Assertion)
    (holes : list Z) (xs : list A) (rows : list (list Z)) : Assertion :=
  store_array_missing_rec (list Z * A)%type (fun _ _ '(bytes, a) => repr bytes a)
    holes 0 0 (Zlength xs) (combine rows xs).

Local Lemma qsort_repr_array_iter {A} (repr : list Z -> A -> Assertion)
    (pairs : list (list Z * A)) lo :
  store_array_rec (fun _ _ '(bytes, a) => repr bytes a)
    0 lo (lo + Zlength pairs) pairs --||--
  iter_sepcon (map (fun '(bytes, a) => repr bytes a) pairs).
Proof.
  revert lo. induction pairs as [|[bytes a] rest IH]; intro lo.
  - rewrite Zlength_nil, Z.add_0_r, logic_equiv_iter_sepcon_nil.
    cbn [map store_array_rec]. split; entailer!.
  - cbn [map store_array_rec]. rewrite logic_equiv_iter_sepcon_cons.
    replace (lo + Zlength ((bytes, a) :: rest)) with
      (lo + 1 + Zlength rest) by (rewrite Zlength_cons; lia).
    now rewrite IH.
Qed.

Local Lemma qsort_reprs_missing_empty {A} (repr : list Z -> A -> Assertion) xs rows :
  Zlength rows = Zlength xs ->
  qsort_reprs_missing repr [] xs rows --||-- qsort_reprs repr xs rows.
Proof.
  intro Hlen. unfold qsort_reprs_missing, qsort_reprs.
  assert (Hcombine : Zlength (combine rows xs) = Zlength xs).
  { rewrite Zlength_combine, Hlen, Z.min_id. reflexivity. }
  rewrite store_array_missing_rec_empty, <- Hcombine.
  rewrite (qsort_repr_array_iter repr (combine rows xs) 0).
  rewrite !Zlength_correct in Hlen. split; entailer!; lia.
Qed.

Local Lemma qsort_reprs_missing_split {A} (repr : list Z -> A -> Assertion)
    holes xs rows i a :
  Zlength rows = Zlength xs -> qsort_at xs i a -> ~ In i holes ->
  qsort_reprs_missing repr holes xs rows |--
  repr (Znth i rows []) a ** qsort_reprs_missing repr (i :: holes) xs rows.
Proof.
  intros Hlen Hat Hfresh. pose proof (qsort_at_range _ _ _ Hat) as Hi.
  assert (Hval : Znth i xs a = a).
  { unfold Znth. apply nth_error_nth. exact (proj2 Hat). }
  unfold qsort_reprs_missing.
  pose proof (store_array_missing_rec_split (list Z * A)%type
    (fun _ _ '(bytes, v) => repr bytes v) 0 holes 0 (Zlength xs) i
    (combine rows xs) ([], a) Hi Hfresh) as H.
  rewrite Z.sub_0_r, Znth_combine, Hval in H by lia.
  exact H.
Qed.

Local Lemma qsort_reprs_missing_merge {A} (repr : list Z -> A -> Assertion)
    holes xs rows i a bytes :
  0 <= i < Zlength xs -> ~ In i holes ->
  repr bytes a ** qsort_reprs_missing repr (i :: holes) xs rows |--
  qsort_reprs_missing repr holes (replace_Znth i a xs) (replace_Znth i bytes rows).
Proof.
  intros Hi Hfresh. unfold qsort_reprs_missing.
  rewrite Zlength_replace_Znth, <- replace_Znth_combine.
  pose proof (store_array_missing_rec_merge (list Z * A)%type
    (fun _ _ '(row, v) => repr row v) 0 holes 0 (Zlength xs) i
    (bytes, a) (combine rows xs) Hi Hfresh) as H.
  now rewrite Z.sub_0_r in H.
Qed.

Local Lemma qsort_row_addr base size i :
  UCharArray2.row_addr base size i = base + i * size.
Proof.
  unfold UCharArray2.row_addr.
  change StoreUCharAsElement.sizeA with 1. now rewrite Z.mul_1_r.
Qed.

Lemma qsort_open_slots {A} (repr : list Z -> A -> Assertion)
    base size xs rows i j a b :
  i < j -> qsort_at xs i a -> qsort_at xs j b ->
  UCharArray2.full base (Zlength xs) size rows ** qsort_reprs repr xs rows |--
    UCharArray2.missing base [i; j] 0 (Zlength xs) size rows **
    qsort_reprs_missing repr [i; j] xs rows **
    qsort_element_at repr (base + i * size) size a **
    qsort_element_at repr (base + j * size) size b.
Proof.
  intros Hij Ha Hb.
  pose proof (qsort_at_range _ _ _ Ha) as Hi.
  pose proof (qsort_at_range _ _ _ Hb) as Hj.
  prop_apply (UCharArray2.full_Zlength base (Zlength xs) size rows). Intros.
  assert (Hrows : Zlength rows = Zlength xs) by assumption.
  rewrite <- UCharArray2.missing_empty, <- qsort_reprs_missing_empty by exact Hrows.
  sep_apply (UCharArray2.missing_split base [] 0 (Zlength xs) size j rows Hj ltac:(simpl; tauto)).
  sep_apply (UCharArray2.missing_split base [j] 0 (Zlength xs) size i rows Hi ltac:(simpl; lia)).
  sep_apply (qsort_reprs_missing_split repr [] xs rows j b Hrows Hb ltac:(simpl; tauto)).
  sep_apply (qsort_reprs_missing_split repr [j] xs rows i a Hrows Ha ltac:(simpl; lia)).
  rewrite !Z.sub_0_r, !qsort_row_addr.
  unfold qsort_element_at. Exists (Znth i rows []) (Znth j rows []). entailer!.
  rewrite logic_equiv_sepcon_comm at 1. reflexivity.
Qed.

Lemma qsort_close_slots {A} (repr : list Z -> A -> Assertion)
    base size xs rows i j a b :
  0 <= i -> i < j -> j < Zlength xs -> Zlength rows = Zlength xs ->
  UCharArray2.missing base [i; j] 0 (Zlength xs) size rows **
  qsort_reprs_missing repr [i; j] xs rows **
  qsort_element_at repr (base + i * size) size a **
  qsort_element_at repr (base + j * size) size b |--
  EX sorted_rows : list (list Z),
    UCharArray2.full base (Zlength xs) size sorted_rows **
    qsort_reprs repr (qsort_replace_pair xs i j a b) sorted_rows.
Proof.
  intros Hi Hij Hj Hrows.
  unfold qsort_element_at. Intros ri rj.
  pose proof (UCharArray2.missing_merge base [j] 0 (Zlength xs) size i ri rows
    ltac:(lia) ltac:(simpl; lia)) as Hmerge_i.
  pose proof (UCharArray2.missing_merge base [] 0 (Zlength xs) size j rj (replace_Znth i ri rows)
    ltac:(lia) ltac:(simpl; tauto)) as Hmerge_j.
  rewrite Z.sub_0_r, qsort_row_addr in Hmerge_i, Hmerge_j.
  change (UCharArray.full (base + i * size) size ri)
    with (UCharArray2.ElemArray.full (base + i * size) size ri).
  change (UCharArray.full (base + j * size) size rj)
    with (UCharArray2.ElemArray.full (base + j * size) size rj).
  sep_apply Hmerge_i. sep_apply Hmerge_j.
  sep_apply (qsort_reprs_missing_merge repr [j] xs rows i a ri ltac:(lia) ltac:(simpl; lia)).
  sep_apply (qsort_reprs_missing_merge repr [] (replace_Znth i a xs) (replace_Znth i ri rows)
    j b rj ltac:(rewrite Zlength_replace_Znth; lia) ltac:(simpl; tauto)).
  rewrite UCharArray2.missing_empty, qsort_reprs_missing_empty by (rewrite !Zlength_replace_Znth; exact Hrows).
  Exists (replace_Znth j rj (replace_Znth i ri rows)). entailer!.
Qed.

From Stdlib Require Import Vector.
Import VectorNotations.

Lemma uchar_four p b0 b1 b2 b3 :
  UCharArray.full p 4 [b0; b1; b2; b3]%list --||--
  store_bytes_as store_uchar p [b0; b1; b2; b3]%vector.
Proof.
  unfold UCharArray.full, store_array.
  cbn [store_array_rec StoreUCharAsElement.storeA store_bytes_as].
  cbv [Vector.hd Vector.tl Vector.caseS].
  simpl_nonptr_sizeof.
  cbn [Z.add Z.mul Pos.add Pos.mul Pos.add_carry].
  rewrite ?Z.add_0_r.
  replace (p + 1 + 1) with (p + 2) by lia.
  replace (p + 2 + 1) with (p + 3) by lia.
  split; entailer!.
Qed.
