From Stdlib Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin.
From SumLib Require Import ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(* Item IDs are zero-based. The parent column uses the task's one-based IDs. *)
Definition shopping_price (items : list (list Z)) (i : Z) :=
  Znth 0 (Znth i items []) 0.
Definition shopping_value (items : list (list Z)) (i : Z) :=
  shopping_price items i * Znth 1 (Znth i items []) 0.
Definition shopping_parent (items : list (list Z)) (i : Z) :=
  Znth 2 (Znth i items []) 0.
Definition shopping_root (items : list (list Z)) (i : Z) :=
  if shopping_parent items i =? 0 then i else shopping_parent items i - 1.

(* Take only groups rooted before [groups]. At [groups = count] this allows
   every legal shopping list. The candidate set is independent of the DP. *)
Definition ShoppingMaximum
    (items : list (list Z)) (count groups budget best : Z) : Prop :=
  max_value_of_subset Z.le
    (fun chosen : list Z =>
      NoDup chosen /\
      Forall (fun i => 0 <= i < count /\ shopping_root items i < groups /\
                       In (shopping_root items i) chosen) chosen /\
      sum (map (shopping_price items) chosen) <= budget)
    (fun chosen => sum (map (shopping_value items) chosen)) best.

Definition shopping_attachments
    (items : list (list Z)) (main prefix : Z) : list Z :=
  filter (fun j => shopping_parent items j =? main + 1) (Zrange 0 prefix).

(* A missing attachment has an infeasible budget cost. *)
Definition shopping_attachment_cost (items : list (list Z)) (slot : option Z) :=
  match slot with Some j => shopping_price items j / 10 | None => 3201 end.
Definition shopping_attachment_value (items : list (list Z)) (slot : option Z) :=
  match slot with Some j => shopping_value items j | None => 0 end.

Definition ShoppingAttachments
    (items : list (list Z)) (main prefix first_cost first_value second_cost second_value : Z) : Prop :=
  let found := shopping_attachments items main prefix in
  first_cost = shopping_attachment_cost items (nth_error found 0) /\
  first_value = shopping_attachment_value items (nth_error found 0) /\
  second_cost = shopping_attachment_cost items (nth_error found 1) /\
  second_value = shopping_attachment_value items (nth_error found 1).

Definition shopping_option_cost (code base first second : Z) :=
  base + (if (code =? 1) || (code =? 3) then first else 0)
       + (if (code =? 2) || (code =? 3) then second else 0).
Definition shopping_option_value := shopping_option_cost.

(* Maximum among the skip choice and feasible explored bundles in the group. *)
Definition ShoppingGroupMaximum
    (previous : list Z)
    (money next main_cost main_value first_cost first_value second_cost second_value best : Z) : Prop :=
  max_value_of_subset_with_default Z.le
    (fun code : Z => 0 <= code < next /\
      shopping_option_cost code main_cost first_cost second_cost <= money)
    (fun code => shopping_option_value code main_value first_value second_value
             + Znth (money - shopping_option_cost code main_cost first_cost second_cost) previous 0)
    (Znth money previous 0) best.

(* Each initialized cell represents the optimum for its row and budget. *)
Definition ShoppingTable
    (items : list (list Z)) (table : list (list Z))
    (count capacity row next : Z) : Prop :=
  forall r money, 0 <= r <= row -> 0 <= money <= capacity ->
    r < row \/ money < next ->
    ShoppingMaximum items count r (money * 10) (Znth money (Znth r table []) 0).


From Stdlib Require Import Sorting.Permutation Sorting.Sorted.
From Stdlib Require Import Sorting.Sorted.
Lemma shopping_prefix_shape__row_main data count :
  (forall a b c, 0 <= a < b -> b < c < count ->
      shopping_parent data a = shopping_parent data b ->
      shopping_parent data b = shopping_parent data c ->
      shopping_parent data a = 0) ->
  forall main prefix, 0 <= main -> 0 <= prefix <= count ->
    (length (shopping_attachments data main prefix) <= 2)%nat.
Proof.
  intros Hcount main prefix Hmain Hp.
  assert (Hsorted : forall lo n, StronglySorted Z.lt (Zrange_aux lo n)).
  { intros lo n; revert lo; induction n as [|n IH]; intro lo; simpl.
    - constructor.
    - constructor; [apply IH|]. apply Forall_forall; intros x Hx.
      apply In_Zrange_aux in Hx. lia. }
  assert (Hfilter : forall (f : Z -> bool) l, StronglySorted Z.lt l ->
                   StronglySorted Z.lt (filter f l)).
  { intros f l Hs; induction Hs as [|x l Hs IH Hlt]; simpl; [constructor|].
    destruct (f x); [constructor; [exact IH|]|exact IH].
    apply Forall_forall; intros y Hy. apply filter_In in Hy.
    eapply Forall_forall; [exact Hlt|tauto]. }
  assert (Hs : StronglySorted Z.lt (shopping_attachments data main prefix)).
  { unfold shopping_attachments, Zrange. apply Hfilter, Hsorted. }
  assert (Hin : forall j, In j (shopping_attachments data main prefix) ->
                    0 <= j < prefix /\ shopping_parent data j = main + 1).
  { unfold shopping_attachments. intros j Hj. apply filter_In in Hj as [Hr He].
    apply Z.eqb_eq in He. rewrite <- In_Zrange in Hr. auto. }
  destruct (shopping_attachments data main prefix) as [|a [|b [|c tail]]] eqn:Ha;
    simpl; try lia.
  inversion Hs as [|? ? Hbc HaLt]; subst.
  inversion Hbc as [|? ? Hc HbLt]; subst.
  rewrite !Forall_forall in HaLt, HbLt.
  specialize (HaLt b ltac:(simpl; auto)).
  specialize (HbLt c ltac:(simpl; auto)).
  pose proof (Hin a ltac:(simpl; auto)) as [Har Hapar].
  pose proof (Hin b ltac:(simpl; auto)) as [Hbr Hbpar].
  pose proof (Hin c ltac:(simpl; auto)) as [Hcr Hcpar].
  specialize (Hcount a b c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  lia.
Qed.
Lemma shopping_max_view__row_main items count cutoff budget best :
  ShoppingMaximum items count cutoff budget best <->
  (exists chosen, (fun items count cutoff (chosen : list Z) =>
      NoDup chosen /\
      Forall (fun i => 0 <= i < count /\ shopping_root items i < cutoff /\
                       In (shopping_root items i) chosen) chosen) items count cutoff chosen /\
    (fun items chosen => sum (map (shopping_price items) chosen)) items chosen <= budget /\ (fun items chosen => sum (map (shopping_value items) chosen)) items chosen = best) /\
  (forall chosen, (fun items count cutoff (chosen : list Z) =>
      NoDup chosen /\
      Forall (fun i => 0 <= i < count /\ shopping_root items i < cutoff /\
                       In (shopping_root items i) chosen) chosen) items count cutoff chosen ->
    (fun items chosen => sum (map (shopping_price items) chosen)) items chosen <= budget -> (fun items chosen => sum (map (shopping_value items) chosen)) items chosen <= best).
Proof.
  unfold ShoppingMaximum, max_value_of_subset, max_object_of_subset.
  unfold SetElement.SetsEle.In. cbn.
  split.
  - intros [a [[Ha Hmax] Heq]]. split.
    + exists a; tauto.
    + intros chosen [HN HF] HC. rewrite <- Heq. apply Hmax. auto.
  - intros [[a [[HN HF] [HC Heq]]] Hmax].
    exists a. split; [|exact Heq].
    split; [auto|]. intros b [Hb1 [Hb2 Hb3]].
    rewrite Heq. apply Hmax; auto.
Qed.
Lemma shopping_sum_app__row_main (f : Z -> Z) l r :
  sum (map f (l ++ r)) = sum (map f l) + sum (map f r).
Proof. rewrite map_app, sum_app. reflexivity. Qed.
Lemma shopping_sum_permutation__row_main (f : Z -> Z) l r :
  Permutation l r -> sum (map f l) = sum (map f r).
Proof.
  intro H. unfold sum. induction H; simpl; lia.
Qed.
Lemma shopping_split_permutation__row_main (p : Z -> bool) chosen :
  Permutation chosen (filter p chosen ++ filter (fun j => negb (p j)) chosen).
Proof.
  induction chosen as [|j chosen IH]; [constructor|].
  simpl. destruct (p j); simpl.
  - now apply perm_skip.
  - etransitivity; [apply perm_skip; exact IH|].
    apply Permutation_middle.
Qed.
Lemma shopping_root_main__row_main items count :
  (forall j, 0 <= j < count -> 0 <= shopping_parent items j <= count /\
    (shopping_parent items j = 0 \/ shopping_parent items (shopping_parent items j - 1) = 0)) ->
  forall j, 0 <= j < count ->
    0 <= shopping_root items j < count /\ shopping_parent items (shopping_root items j) = 0.
Proof.
  intros H j Hj. specialize (H j Hj) as [Hran H].
  unfold shopping_root. destruct (shopping_parent items j =? 0) eqn:E.
  - apply Z.eqb_eq in E. auto.
  - apply Z.eqb_neq in E. destruct H; [contradiction|]. split; [lia|auto].
Qed.
Lemma shopping_group_max_view__row_main previous money next ac av bc bv cc cv best :
  ShoppingGroupMaximum previous money next ac av bc bv cc cv best <->
  let cost code := shopping_option_cost code ac bc cc in
  let gain code := shopping_option_value code av bv cv + Znth (money - cost code) previous 0 in
  (best = Znth money previous 0 \/
    exists code, 0 <= code < next /\ cost code <= money /\ best = gain code) /\
  Znth money previous 0 <= best /\
  (forall code, 0 <= code < next -> cost code <= money -> gain code <= best).
Proof.
  unfold ShoppingGroupMaximum, max_value_of_subset_with_default, max_value_of_subset, max_object_of_subset, SetElement.SetsEle.In. cbn.
  split.
  - intros [[[code [[[Hr Hcost] Hmax] Heq]] Hprev] | [Hmax Heq]].
    + split; [right; exists code; auto|].
      split; [exact Hprev|]. intros j Hj Hcost'.
      rewrite <- Heq. apply Hmax. auto.
    + split; [left; congruence|]. split; [lia|].
      intros code Hr Hc. rewrite <- Heq. apply Hmax. auto.
  - intros [[H | [code [Hr [Hc Hv]]]] [Hprev Hmax]].
    + right. split; [|congruence]. intros j [Hjr Hjc]. rewrite <- H. auto.
    + left. split; [|exact Hprev]. exists code.
      split; [|congruence]. split; [auto|].
      intros j [Hjr Hjc]. rewrite <- Hv. auto.
Qed.
Lemma shopping_partition__row_main items count item chosen :
  (forall j, 0 <= j < count -> shopping_parent items (shopping_root items j) = 0) ->
  (fun items count cutoff (chosen : list Z) =>
      NoDup chosen /\
      Forall (fun i => 0 <= i < count /\ shopping_root items i < cutoff /\
                       In (shopping_root items i) chosen) chosen) items count (item + 1) chosen ->
  exists old bundle,
    Permutation chosen (old ++ bundle) /\
    (fun items count cutoff (chosen : list Z) =>
      NoDup chosen /\
      Forall (fun i => 0 <= i < count /\ shopping_root items i < cutoff /\
                       In (shopping_root items i) chosen) chosen) items count item old /\
    (bundle = [] \/ (fun items count item (bundle : list Z) =>
      NoDup bundle /\ In item bundle /\
      Forall (fun j => 0 <= j < count /\ shopping_root items j = item) bundle) items count item bundle).
Proof.
  intros Hroot [Hnd Hfor].
  set (earlier := fun j => shopping_root items j <? item).
  exists (filter earlier chosen), (filter (fun j => negb (earlier j)) chosen).
  split; [apply shopping_split_permutation__row_main|].
  rewrite Forall_forall in Hfor.
  split.
  - split; [apply NoDup_filter, Hnd|].
    apply Forall_forall. intros j Hj.
    apply filter_In in Hj as [Hj Hlt]. unfold earlier in Hlt; apply Z.ltb_lt in Hlt.
    specialize (Hfor j Hj) as [Hr [_ Hmain]].
    assert (Hid : shopping_root items (shopping_root items j) < item).
    { unfold shopping_root at 1. rewrite Hroot by exact Hr. exact Hlt. }
    repeat split; try lia.
    apply filter_In. split; [exact Hmain|].
    apply Z.ltb_lt. exact Hid.
  - destruct (filter (fun j => negb (earlier j)) chosen) as [|j rest] eqn:E; [auto|].
    right. assert (Hj : In j (filter (fun j => negb (earlier j)) chosen)) by (rewrite E; simpl; auto).
    apply filter_In in Hj as [Hj Hge].
    apply negb_true_iff, Z.ltb_ge in Hge.
    pose proof (Hfor j Hj) as [Hjr [Hjlt Hjin]].
    assert (Hjroot : shopping_root items j = item) by lia.
    rewrite Hjroot in Hjin.
    split.
    + rewrite <- E. apply NoDup_filter. exact Hnd.
    + split.
      * rewrite <- E. apply filter_In. split; [exact Hjin|].
        apply negb_true_iff, Z.ltb_ge.
        unfold earlier. assert (Hp : shopping_parent items item = 0) by (rewrite <- Hjroot; apply Hroot; exact Hjr). unfold shopping_root. rewrite Hp. cbn. lia.
      * rewrite <- E. apply Forall_forall. intros x Hx.
        apply filter_In in Hx as [Hx Hge']. apply negb_true_iff, Z.ltb_ge in Hge'.
        specialize (Hfor x Hx) as [Hxr [Hxlt _]].
        unfold earlier in Hge'. split; [exact Hxr|lia].
Qed.
Lemma shopping_nodup_append__row_main (l r : list Z) :
  NoDup l -> NoDup r -> (forall j, In j l -> ~ In j r) -> NoDup (l ++ r).
Proof.
  intros Hl Hr Hd. induction Hl as [|j l Hnot Hdup IH]; simpl; [exact Hr|].
  constructor.
  - rewrite in_app_iff. intros [H|H]; [contradiction|]. eapply Hd; [left; auto|exact H].
  - apply IH. intros i Hi. apply Hd; right; exact Hi.
Qed.
Lemma shopping_join__row_main items count item old bundle :
  (fun items count cutoff (chosen : list Z) =>
      NoDup chosen /\
      Forall (fun i => 0 <= i < count /\ shopping_root items i < cutoff /\
                       In (shopping_root items i) chosen) chosen) items count item old ->
  (bundle = [] \/ (fun items count item (bundle : list Z) =>
      NoDup bundle /\ In item bundle /\
      Forall (fun j => 0 <= j < count /\ shopping_root items j = item) bundle) items count item bundle) ->
  (fun items count cutoff (chosen : list Z) =>
      NoDup chosen /\
      Forall (fun i => 0 <= i < count /\ shopping_root items i < cutoff /\
                       In (shopping_root items i) chosen) chosen) items count (item + 1) (old ++ bundle).
Proof.
  intros [Hnd Hfor] Hb.
  cbn beta.
  rewrite Forall_forall in Hfor |- *.
  destruct Hb as [-> | [Hbd [Hbin Hbfor]]].
  - rewrite app_nil_r; split; [exact Hnd|]. intros j Hj.
    specialize (Hfor j Hj) as [Hr [Hroot Hmem]]. repeat split; auto; lia.
  - rewrite Forall_forall in Hbfor.
    split.
    + apply shopping_nodup_append__row_main; auto. intros j Hjo Hjb.
      pose proof (Hfor j Hjo) as [_ [Hlt _]].
      pose proof (Hbfor j Hjb) as [_ Heq]. lia.
    + intros j Hj. apply in_app_iff in Hj as [Hjo|Hjb].
      * specialize (Hfor j Hjo) as [Hr [Hlt Hin]].
        repeat split; try lia. apply in_app_iff; auto.
      * specialize (Hbfor j Hjb) as [Hr ->].
        repeat split; try lia. apply in_app_iff; auto.
Qed.
Lemma shopping_attachment_membership__row_main items main count j :
  In j (shopping_attachments items main count) <->
  0 <= j < count /\ shopping_parent items j = main + 1.
Proof.
  unfold shopping_attachments. rewrite filter_In, <- In_Zrange, Z.eqb_eq.
  reflexivity.
Qed.
Lemma shopping_attachment_distinct__row_main items main count :
  NoDup (shopping_attachments items main count).
Proof. unfold shopping_attachments. apply NoDup_filter, NoDup_Zrange. Qed.
Lemma shopping_main_not_attachment__row_main items count main :
  0 <= main -> shopping_parent items main = 0 ->
  ~ In main (shopping_attachments items main count).
Proof.
  intros Hmain Hpar Hin. apply shopping_attachment_membership__row_main in Hin as [_ H].
  lia.
Qed.
Lemma shopping_item_price_units__row_main items i :
  shopping_price items i mod 10 = 0 ->
  shopping_price items i = shopping_price items i / 10 * 10.
Proof.
  intro H. pose proof (Z.div_mod (shopping_price items i) 10 ltac:(lia)). lia.
Qed.

(* A nonempty valid bundle is the main item with a subset of its attachments. *)
Lemma shopping_bundle_subsets__row_main items count main chosen :
  0 <= main < count -> shopping_parent items main = 0 ->
  (fun items count item (bundle : list Z) =>
      NoDup bundle /\ In item bundle /\
      Forall (fun j => 0 <= j < count /\ shopping_root items j = item) bundle) items count main chosen ->
  exists selected,
    Permutation chosen (main :: selected) /\ NoDup selected /\
    (forall j, In j selected -> In j (shopping_attachments items main count)).
Proof.
  intros Hmain Hpar [Hnd [Hmem Hfor]].
  set (selected := filter (fun j => negb (j =? main)) chosen).
  assert (Hsel : forall j, In j selected <-> In j chosen /\ j <> main).
  { intro j. unfold selected. rewrite filter_In, negb_true_iff, Z.eqb_neq. tauto. }
  exists selected. split.
  - apply NoDup_Permutation; [exact Hnd| |].
    + constructor; [intro H; apply Hsel in H; tauto|apply NoDup_filter, Hnd].
    + intro j. simpl. rewrite Hsel. destruct (Z.eq_dec j main) as [->|Hne]; [tauto|assert (main <> j) by congruence; tauto].
  - split; [apply NoDup_filter, Hnd|].
    intros j Hj. apply Hsel in Hj as [Hchosen Hne].
    rewrite Forall_forall in Hfor. specialize (Hfor j Hchosen) as [Hr Hroot].
    apply shopping_attachment_membership__row_main. split; [exact Hr|].
    unfold shopping_root in Hroot. destruct (shopping_parent items j =? 0); lia.
Qed.
Lemma shopping_bundle_from_subset__row_main items count main selected :
  0 <= main < count -> shopping_parent items main = 0 ->
  NoDup selected ->
  (forall j, In j selected -> In j (shopping_attachments items main count)) ->
  (fun items count item (bundle : list Z) =>
      NoDup bundle /\ In item bundle /\
      Forall (fun j => 0 <= j < count /\ shopping_root items j = item) bundle) items count main (main :: selected).
Proof.
  intros Hmain Hpar Hnd Hall. cbn beta.
  split.
  - constructor; [|exact Hnd].
    intro Hin. apply Hall in Hin.
    eapply shopping_main_not_attachment__row_main; eauto; lia.
  - split; [simpl; auto|]. constructor.
    + split; [exact Hmain|]. unfold shopping_root. rewrite Hpar. reflexivity.
    + apply Forall_forall. intros j Hj. apply Hall, shopping_attachment_membership__row_main in Hj.
      destruct Hj as [Hr Hp]. split; [exact Hr|].
      unfold shopping_root. rewrite Hp. assert ((main + 1 =? 0) = false) by (apply Z.eqb_neq; lia). rewrite H. lia.
Qed.
Lemma shopping_slots_coverage__row_main available selected :
  (length available <= 2)%nat -> NoDup available -> NoDup selected ->
  (forall j, In j selected -> In j available) ->
  exists code candidate, 0 <= code < 4 /\
    (fun (code : Z) (available : list Z) =>
      match code with
      | 0 => Some []
      | 1 => option_map (fun a => [a]) (nth_error available 0)
      | 2 => option_map (fun b => [b]) (nth_error available 1)
      | 3 => match nth_error available 0, nth_error available 1 with
             | Some a, Some b => Some [a; b]
             | _, _ => None
             end
      | _ => None end) code available = Some candidate /\
    Permutation selected candidate.
Proof.
  intros Hlen Hand Hsnd Hsub.
  destruct selected as [|j selected].
  { exists 0, []. repeat split; auto; try lia; constructor. }
  assert (Hj := Hsub j ltac:(simpl; auto)).
  destruct available as [|a [|b [|c rest]]]; simpl in Hlen, Hj; [contradiction| | |lia].
  - destruct Hj as [->|[]]. exists 1, [j]. repeat split; try lia.
    apply NoDup_Permutation; [exact Hsnd|repeat constructor; simpl; tauto|].
    intro x. split; [apply Hsub|simpl; tauto].
  - assert (Habr : a <> b).
    { inversion Hand as [|? ? Hnot ?]; subst. intro E; subst; apply Hnot; simpl; auto. }
    destruct (in_dec Z.eq_dec a (j :: selected)) as [Ha|Ha];
      destruct (in_dec Z.eq_dec b (j :: selected)) as [Hb|Hb].
    + exists 3, [a; b]. repeat split; try lia. apply NoDup_Permutation; auto.
      intro x. split; [apply Hsub|simpl; intros [->|[->|[]]]; auto].
    + exists 1, [a]. repeat split; try lia. apply NoDup_Permutation; auto.
      * repeat constructor; simpl; tauto.
      * intro x. split; [|simpl; intros [->|[]]; auto].
        intro Hx. specialize (Hsub x Hx). simpl in Hsub |- *.
        destruct Hsub as [->|[->|[]]]; tauto.
    + exists 2, [b]. repeat split; try lia. apply NoDup_Permutation; auto.
      * repeat constructor; simpl; tauto.
      * intro x. split; [|simpl; intros [->|[]]; auto].
        intro Hx. specialize (Hsub x Hx). simpl in Hsub |- *.
        destruct Hsub as [->|[->|[]]]; tauto.
    + destruct Hj as [->|[->|[]]]; exfalso; [apply Ha|apply Hb]; simpl; auto.
Qed.
Lemma shopping_slots_exact__row_main items main available code selected :
  0 <= code < 4 ->
  (fun (code : Z) (available : list Z) =>
      match code with
      | 0 => Some []
      | 1 => option_map (fun a => [a]) (nth_error available 0)
      | 2 => option_map (fun b => [b]) (nth_error available 1)
      | 3 => match nth_error available 0, nth_error available 1 with
             | Some a, Some b => Some [a; b]
             | _, _ => None
             end
      | _ => None end) code available = Some selected ->
  (forall j, In j (main :: available) -> shopping_price items j mod 10 = 0) ->
  (fun items chosen => sum (map (shopping_price items) chosen)) items (main :: selected) =
    10 * shopping_option_cost code (shopping_price items main / 10)
          (shopping_attachment_cost items (nth_error available 0))
          (shopping_attachment_cost items (nth_error available 1)) /\
  (fun items chosen => sum (map (shopping_value items) chosen)) items (main :: selected) =
    shopping_option_value code (shopping_value items main)
          (shopping_attachment_value items (nth_error available 0))
          (shopping_attachment_value items (nth_error available 1)).
Proof.
  intros Hcode Hselected Hprice.
  assert (code = 0 \/ code = 1 \/ code = 2 \/ code = 3) as Hr by lia.
  assert (Hm := shopping_item_price_units__row_main items main (Hprice main ltac:(simpl;auto))).
  destruct Hr as [->|[->|[->| ->]]];
    destruct available as [|a [|b rest]];
    simpl in Hselected; try discriminate;
    inversion Hselected; subst selected;
    try assert (Ha := shopping_item_price_units__row_main items a (Hprice a ltac:(simpl;auto)));
    try assert (Hb := shopping_item_price_units__row_main items b (Hprice b ltac:(simpl;auto)));
    unfold sum, shopping_option_value, shopping_option_cost;
    cbn [map fold_right nth_error shopping_attachment_cost shopping_attachment_value Z.eqb Pos.eqb orb];
    split; lia.
Qed.
Lemma shopping_slots_feasible__row_main items main available code money :
  0 <= code < 4 -> money <= 3200 ->
  (forall j, In j (main :: available) -> 0 <= shopping_price items j) ->
  shopping_option_cost code (shopping_price items main / 10)
       (shopping_attachment_cost items (nth_error available 0))
       (shopping_attachment_cost items (nth_error available 1)) <= money ->
  exists selected, (fun (code : Z) (available : list Z) =>
      match code with
      | 0 => Some []
      | 1 => option_map (fun a => [a]) (nth_error available 0)
      | 2 => option_map (fun b => [b]) (nth_error available 1)
      | 3 => match nth_error available 0, nth_error available 1 with
             | Some a, Some b => Some [a; b]
             | _, _ => None
             end
      | _ => None end) code available = Some selected.
Proof.
  intros Hcode Hmoney Hprice Haff.
  assert (Hp : forall j, In j (main :: available) -> 0 <= shopping_price items j / 10).
  { intros j Hj. apply Z.div_pos; [apply Hprice; exact Hj|lia]. }
  pose proof (Hp main ltac:(simpl;auto)) as Hm.
  assert (code = 0 \/ code = 1 \/ code = 2 \/ code = 3) as Hr by lia.
  destruct Hr as [->|[->|[->| ->]]]; destruct available as [|a [|b rest]];
    try (eexists; reflexivity);
    unfold shopping_option_cost in Haff;
    cbn [nth_error shopping_attachment_cost Z.eqb Pos.eqb orb] in Haff;
    try pose proof (Hp a ltac:(simpl;auto)) as Ha; lia.
Qed.
Lemma shopping_slots_subset__row_main available code selected :
  0 <= code < 4 -> NoDup available ->
  (fun (code : Z) (available : list Z) =>
      match code with
      | 0 => Some []
      | 1 => option_map (fun a => [a]) (nth_error available 0)
      | 2 => option_map (fun b => [b]) (nth_error available 1)
      | 3 => match nth_error available 0, nth_error available 1 with
             | Some a, Some b => Some [a; b]
             | _, _ => None
             end
      | _ => None end) code available = Some selected ->
  NoDup selected /\ (forall j, In j selected -> In j available).
Proof.
  intros Hcode Hnd Hsel.
  assert (code = 0 \/ code = 1 \/ code = 2 \/ code = 3) as Hr by lia.
  destruct Hr as [->|[->|[->| ->]]]; destruct available as [|a [|b rest]];
    simpl in Hsel; try discriminate; inversion Hsel; subst;
    split; simpl; try solve [repeat constructor; simpl; tauto]; try solve [intros j Hj; tauto]. inversion Hnd as [|? ? Hnot Htail]; subst.
  assert (a <> b) by (intro E; subst; apply Hnot; simpl; auto).
  repeat constructor; simpl; intuition congruence.
Qed.
Lemma shopping_group_is_optimal__row_main
  items count main previous money ac av bc bv cc cv best :
  0 <= main < count -> 0 <= money <= 3200 ->
  (forall j, 0 <= j < count -> 0 <= shopping_price items j /\ shopping_price items j mod 10 = 0) ->
  (forall j, 0 <= j < count -> shopping_parent items (shopping_root items j) = 0) ->
  (length (shopping_attachments items main count) <= 2)%nat ->
  shopping_parent items main = 0 ->
  ac = shopping_price items main / 10 -> av = shopping_value items main ->
  ShoppingAttachments items main count bc bv cc cv ->
  (forall m, 0 <= m <= money ->
    ShoppingMaximum items count main (m * 10) (Znth m previous 0)) ->
  ShoppingGroupMaximum previous money 4 ac av bc bv cc cv best ->
  ShoppingMaximum items count (main + 1) (money * 10) best.
Proof.
  intros Hmain Hmoney Hprice Hroot Hlen Hpar -> -> Hslots Hprev Hg.
  unfold ShoppingAttachments in Hslots.
  destruct Hslots as [-> [-> [-> ->]]].
  set (avail := shopping_attachments items main count) in *.
  set (cost := fun code => shopping_option_cost code (shopping_price items main / 10)
      (shopping_attachment_cost items (nth_error avail 0))
      (shopping_attachment_cost items (nth_error avail 1))) in *.
  set (value := fun code => shopping_option_value code (shopping_value items main)
      (shopping_attachment_value items (nth_error avail 0))
      (shopping_attachment_value items (nth_error avail 1))) in *.
  assert (Hslotprice : forall j, In j (main :: avail) ->
    0 <= shopping_price items j /\ shopping_price items j mod 10 = 0).
  { intros j Hj. apply Hprice. simpl in Hj. destruct Hj as [<- | Hj]; [exact Hmain|].
    apply shopping_attachment_membership__row_main in Hj. tauto. }
  assert (Hnonneg : forall chosen,
    Forall (fun j => 0 <= j < count) chosen -> 0 <= (fun items chosen => sum (map (shopping_price items) chosen)) items chosen).
  { intros chosen Hall. induction Hall as [|j l Hj Hall IH]; [reflexivity|].
    specialize (Hprice j Hj) as [H0 _].
    unfold sum in *; cbn [map fold_right] in *. lia. }
  assert (Hnonneg_valid : forall chosen cut,
    (fun items count cutoff (chosen : list Z) =>
      NoDup chosen /\
      Forall (fun i => 0 <= i < count /\ shopping_root items i < cutoff /\
                       In (shopping_root items i) chosen) chosen) items count cut chosen -> 0 <= (fun items chosen => sum (map (shopping_price items) chosen)) items chosen).
  { intros chosen cut [_ H]. apply Hnonneg. eapply Forall_impl; [|exact H]. tauto. }
  assert (Hnonneg_bundle : forall chosen,
    (fun items count item (bundle : list Z) =>
      NoDup bundle /\ In item bundle /\
      Forall (fun j => 0 <= j < count /\ shopping_root items j = item) bundle) items count main chosen -> 0 <= (fun items chosen => sum (map (shopping_price items) chosen)) items chosen).
  { intros chosen [_ [_ H]]. apply Hnonneg. eapply Forall_impl; [|exact H]. tauto. }
  apply shopping_group_max_view__row_main in Hg as [Hw [Hskip Hupper]].
  change ((best = Znth money previous 0 \/
    exists code, 0 <= code < 4 /\ cost code <= money /\
      best = value code + Znth (money - cost code) previous 0)) in Hw.
  change (forall code, 0 <= code < 4 -> cost code <= money ->
      value code + Znth (money - cost code) previous 0 <= best) in Hupper.
  apply shopping_max_view__row_main. split.
  - destruct Hw as [Hw|[code [Hcode [Haff Hw]]]].
    + specialize (Hprev money ltac:(lia)).
      apply shopping_max_view__row_main in Hprev as [[old [Hsel [Hc Hv]]] _].
      exists old. split; [|lia].
      replace old with (old ++ []) by apply app_nil_r.
      apply shopping_join__row_main; auto.
    + pose proof (shopping_slots_feasible__row_main items main avail code money
        Hcode ltac:(lia) ltac:(intros j Hj; exact (proj1 (Hslotprice j Hj))) Haff) as [selected Hselected].
      pose proof (shopping_slots_exact__row_main items main avail code selected
        Hcode Hselected ltac:(intros j Hj; exact (proj2 (Hslotprice j Hj)))) as [Hc Hv].
      change ((fun items chosen => sum (map (shopping_price items) chosen)) items (main :: selected) = 10 * cost code) in Hc. change ((fun items chosen => sum (map (shopping_value items) chosen)) items (main :: selected) = value code) in Hv.
      pose proof (shopping_slots_subset__row_main avail code selected Hcode
        (shopping_attachment_distinct__row_main items main count) Hselected) as [Hnd Hsub].
      assert (Hbundle : (fun items count item (bundle : list Z) =>
      NoDup bundle /\ In item bundle /\
      Forall (fun j => 0 <= j < count /\ shopping_root items j = item) bundle) items count main (main :: selected)).
      { apply shopping_bundle_from_subset__row_main; auto. }
      pose proof (Hnonneg_bundle _ Hbundle).
      cbn beta in *.
      specialize (Hprev (money - cost code) ltac:(lia)).
      apply shopping_max_view__row_main in Hprev as [[old [Hsel [Holdc Holdv]]] _].
      exists (old ++ main :: selected). split.
      * apply shopping_join__row_main; auto.
      * cbn beta in *.
        rewrite !shopping_sum_app__row_main. lia.
  - intros chosen Hchosen Haff.
    pose proof (shopping_partition__row_main items count main chosen Hroot Hchosen)
      as [old [bundle [Hperm [Hold Hbundle]]]].
    assert (Hc : (fun items chosen => sum (map (shopping_price items) chosen)) items chosen =
      (fun items chosen => sum (map (shopping_price items) chosen)) items old + (fun items chosen => sum (map (shopping_price items) chosen)) items bundle).
    { cbn beta. erewrite shopping_sum_permutation__row_main by exact Hperm.
      apply shopping_sum_app__row_main. }
    assert (Hv : (fun items chosen => sum (map (shopping_value items) chosen)) items chosen =
      (fun items chosen => sum (map (shopping_value items) chosen)) items old + (fun items chosen => sum (map (shopping_value items) chosen)) items bundle).
    { cbn beta. erewrite shopping_sum_permutation__row_main by exact Hperm.
      apply shopping_sum_app__row_main. }
    destruct Hbundle as [->|Hbundle].
    + change ((fun items chosen => sum (map (shopping_price items) chosen)) items chosen = (fun items chosen => sum (map (shopping_price items) chosen)) items old + 0) in Hc.
      change ((fun items chosen => sum (map (shopping_value items) chosen)) items chosen = (fun items chosen => sum (map (shopping_value items) chosen)) items old + 0) in Hv.
      specialize (Hprev money ltac:(lia)).
      apply shopping_max_view__row_main in Hprev as [_ Hprev].
      specialize (Hprev old Hold ltac:(cbn beta in *; lia)).
      cbn beta in *. lia.
    + pose proof (shopping_bundle_subsets__row_main items count main bundle Hmain Hpar Hbundle)
        as [selected [Hselperm [Hselnd Hselsub]]].
      pose proof (shopping_slots_coverage__row_main avail selected Hlen
        (shopping_attachment_distinct__row_main items main count) Hselnd Hselsub)
        as [code [candidate [Hcode [Hsel Hcandidate]]]].
      assert (Hbperm : Permutation bundle (main :: candidate)).
      { etransitivity; [exact Hselperm|now apply perm_skip]. }
      pose proof (shopping_slots_exact__row_main items main avail code candidate Hcode Hsel ltac:(intros j Hj; exact (proj2 (Hslotprice j Hj))))
        as [Hbc Hbv].
      change ((fun items chosen => sum (map (shopping_price items) chosen)) items (main :: candidate) = 10 * cost code) in Hbc. change ((fun items chosen => sum (map (shopping_value items) chosen)) items (main :: candidate) = value code) in Hbv.
      cbn beta in *.
      erewrite <- shopping_sum_permutation__row_main in Hbc by exact Hbperm.
      erewrite <- shopping_sum_permutation__row_main in Hbv by exact Hbperm.
      pose proof (Hnonneg_valid old main Hold).
      pose proof (Hnonneg_bundle bundle Hbundle).
      cbn beta in *.
      specialize (Hupper code Hcode ltac:(lia)).
      cbn beta in *.
      specialize (Hprev (money - cost code) ltac:(lia)).
      apply shopping_max_view__row_main in Hprev as [_ Hprev].
      specialize (Hprev old Hold ltac:(cbn beta in *; lia)).
      cbn beta in *. lia.
Qed.
Lemma shopping_updated_cell__row_main
    (table : list (list Z)) (default : list Z) row money best r m :
  0 <= row < Zlength table ->
  0 <= r < Zlength table ->
  0 <= money < Zlength (Znth row table default) ->
  0 <= m < Zlength (Znth row table default) ->
  Znth m (Znth r (replace_Znth row
    (replace_Znth money best (Znth row table default)) table) default) 0 =
  if (r =? row) && (m =? money) then best
  else Znth m (Znth r table default) 0.
Proof.
  intros Hr Hr' Hm Hm'.
  destruct (r =? row) eqn:E; [apply Z.eqb_eq in E; subst r|apply Z.eqb_neq in E].
  - rewrite Znth_replace_Znth_Same by exact Hr.
    destruct (m =? money) eqn:E; [apply Z.eqb_eq in E; subst m|apply Z.eqb_neq in E].
    + apply Znth_replace_Znth_Same. exact Hm.
    + apply Znth_replace_Znth_Diff; lia.
  - rewrite Znth_replace_Znth_Diff; try lia. reflexivity.
Qed.
Lemma shopping_skip_attachment__write_and_return :
  forall data count item budget best,
    shopping_parent data item <> 0 ->
    (forall j, 0 <= j < count ->
      shopping_parent data j = 0 \/
      shopping_parent data (shopping_parent data j - 1) = 0) ->
    ShoppingMaximum data count item budget best ->
    ShoppingMaximum data count (item + 1) budget best.
Proof.
  intros data count item budget best Hitem Hmain.
  assert (Hroot : forall j, 0 <= j < count -> shopping_root data j <> item).
  {
    intros j Hj.
    unfold shopping_root.
    destruct (Z.eqb_spec (shopping_parent data j) 0) as [Hz | Hnz].
    - intros ->. contradiction.
    - intros Heq. destruct (Hmain j Hj) as [Hz | Hp]; [contradiction|].
      rewrite Heq in Hp. contradiction.
  }
  unfold ShoppingMaximum, max_value_of_subset, max_object_of_subset.
  intros (chosen & (Hchosen & Hoptimal) & Hvalue).
  exists chosen. repeat split.
  - exact (proj1 Hchosen).
  - apply Forall_forall. intros j Hj.
    pose proof ((proj1 (Forall_forall _ _)) (proj1 (proj2 Hchosen)) j Hj) as (Hj1 & Hj2 & Hj3).
    repeat split; try lia; exact Hj3.
  - exact (proj2 (proj2 Hchosen)).
  - intros other (Hunique & Hall & Hcost). apply Hoptimal.
    repeat split; try assumption.
    apply Forall_forall. intros j Hj.
    pose proof ((proj1 (Forall_forall _ _)) Hall j Hj) as (Hj1 & Hj2 & Hj3).
    specialize (Hroot j Hj1). repeat split; try lia; exact Hj3.
  - exact Hvalue.
Qed.
Lemma shopping_price_multiple__write_and_return :
  forall (price : Z -> Z) chosen,
    Forall (fun j => price j mod 10 = 0) chosen ->
    exists multiple, sum (map price chosen) = 10 * multiple.
Proof.
  intros price chosen H. induction H as [|j rest Hj Hrest IH].
  - exists 0. reflexivity.
  - destruct IH as [multiple Hmultiple].
    pose proof (Z.div_mod (price j) 10 ltac:(lia)) as Hdiv.
    exists (price j / 10 + multiple).
    change (price j + sum (map price rest) = 10 * (price j / 10 + multiple)).
    lia.
Qed.
Lemma shopping_raw_budget__write_and_return :
  forall data count group budget best,
    0 <= budget ->
    (forall j, 0 <= j < count -> shopping_price data j mod 10 = 0) ->
    ShoppingMaximum data count group (10 * (Z.quot budget 10)) best ->
    ShoppingMaximum data count group budget best.
Proof.
  intros data count group budget best Hbudget Hprice.
  pose proof (Z.quot_rem budget 10 ltac:(lia)) as Hdiv.
  pose proof (Z.rem_bound_pos budget 10 Hbudget ltac:(lia)) as Hrem.
  assert (Hfeasible : forall chosen,
    Forall (fun j => 0 <= j < count /\ shopping_root data j < group /\
      In (shopping_root data j) chosen) chosen ->
    sum (map (shopping_price data) chosen) <= budget ->
    sum (map (shopping_price data) chosen) <= 10 * (Z.quot budget 10)).
  {
    intros chosen Hchosen Hcost.
    assert (Hprices : Forall (fun j => shopping_price data j mod 10 = 0) chosen).
    {
      apply Forall_forall. intros j Hj. apply Hprice.
      exact (proj1 ((proj1 (Forall_forall _ _)) Hchosen j Hj)).
    }
    destruct (shopping_price_multiple__write_and_return _ _ Hprices) as [multiple Hmultiple].
    lia.
  }
  unfold ShoppingMaximum, max_value_of_subset, max_object_of_subset.
  intros (chosen & ((Hunique & Hall & Hcost) & Hoptimal) & Hvalue).
  exists chosen. repeat split; try assumption; try lia.
  intros other (Huniq & Hothers & Hother_cost). apply Hoptimal.
  repeat split; try assumption. eapply Hfeasible; eassumption.
Qed.
Lemma shopping_prefix_shape__attachment_scan data count :
  (forall a b c, 0 <= a < b -> b < c < count ->
      shopping_parent data a = shopping_parent data b ->
      shopping_parent data b = shopping_parent data c ->
      shopping_parent data a = 0) ->
  forall main prefix, 0 <= main -> 0 <= prefix <= count ->
    (length (shopping_attachments data main prefix) <= 2)%nat.
Proof.
  intros Hcount main prefix Hmain Hp.
  assert (Hsorted : forall lo n, StronglySorted Z.lt (Zrange_aux lo n)).
  { intros lo n; revert lo; induction n as [|n IH]; intro lo; simpl.
    - constructor.
    - constructor; [apply IH|]. apply Forall_forall; intros x Hx.
      apply In_Zrange_aux in Hx. lia. }
  assert (Hfilter : forall (f : Z -> bool) l, StronglySorted Z.lt l ->
                   StronglySorted Z.lt (filter f l)).
  { intros f l Hs; induction Hs as [|x l Hs IH Hlt]; simpl; [constructor|].
    destruct (f x); [constructor; [exact IH|]|exact IH].
    apply Forall_forall; intros y Hy. apply filter_In in Hy.
    eapply Forall_forall; [exact Hlt|tauto]. }
  assert (Hs : StronglySorted Z.lt (shopping_attachments data main prefix)).
  { unfold shopping_attachments, Zrange. apply Hfilter, Hsorted. }
  assert (Hin : forall j, In j (shopping_attachments data main prefix) ->
                    0 <= j < prefix /\ shopping_parent data j = main + 1).
  { unfold shopping_attachments. intros j Hj. apply filter_In in Hj as [Hr He].
    apply Z.eqb_eq in He. rewrite <- In_Zrange in Hr. auto. }
  destruct (shopping_attachments data main prefix) as [|a [|b [|c tail]]] eqn:Ha;
    simpl; try lia.
  inversion Hs as [|? ? Hbc HaLt]; subst.
  inversion Hbc as [|? ? Hc HbLt]; subst.
  rewrite !Forall_forall in HaLt, HbLt.
  specialize (HaLt b ltac:(simpl; auto)).
  specialize (HbLt c ltac:(simpl; auto)).
  pose proof (Hin a ltac:(simpl; auto)) as [Har Hapar].
  pose proof (Hin b ltac:(simpl; auto)) as [Hbr Hbpar].
  pose proof (Hin c ltac:(simpl; auto)) as [Hcr Hcpar].
  specialize (Hcount a b c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  lia.
Qed.
Lemma shopping_attachments_snoc__attachment_scan data main prefix : 0 <= prefix ->
  shopping_attachments data main (prefix + 1) =
  shopping_attachments data main prefix ++
  (if shopping_parent data prefix =? main + 1 then [prefix] else []).
Proof.
  intro Hp. unfold shopping_attachments, Zrange.
  replace (Z.to_nat (prefix + 1 - 0)) with
    (Z.to_nat (prefix - 0) + 1)%nat by lia.
  rewrite Zrange_aux_app, Z2Nat.id by lia.
  replace (0 + (prefix - 0)) with prefix by lia.
  rewrite filter_app. simpl. destruct (shopping_parent data prefix =? main + 1); reflexivity.
Qed.
Lemma shopping_attachment_update__attachment_scan data count main prefix ac av bc bv :
  (forall a b c, 0 <= a < b -> b < c < count ->
      shopping_parent data a = shopping_parent data b ->
      shopping_parent data b = shopping_parent data c ->
      shopping_parent data a = 0) ->
  (forall j, 0 <= j < count -> 0 <= shopping_price data j <= 10000) ->
  0 <= main -> 0 <= prefix < count ->
  ShoppingAttachments data main prefix ac av bc bv ->
  ShoppingAttachments data main (prefix + 1)
    (if shopping_parent data prefix =? main + 1
     then if ac =? 3201 then shopping_price data prefix / 10 else ac else ac)
    (if shopping_parent data prefix =? main + 1
     then if ac =? 3201 then shopping_value data prefix else av else av)
    (if shopping_parent data prefix =? main + 1
     then if ac =? 3201 then bc else shopping_price data prefix / 10 else bc)
    (if shopping_parent data prefix =? main + 1
     then if ac =? 3201 then bv else shopping_value data prefix else bv).
Proof.
  intros Hcap Hprice Hmain Hp H.
  unfold ShoppingAttachments in *.
  rewrite shopping_attachments_snoc__attachment_scan by lia.
  destruct (shopping_parent data prefix =? main + 1) eqn:Hpar.
  2:{ rewrite app_nil_r. exact H. }
  pose proof (shopping_prefix_shape__attachment_scan data count Hcap main (prefix+1)
                Hmain ltac:(lia)) as Hlength.
  rewrite shopping_attachments_snoc__attachment_scan, Hpar in Hlength by lia.
  destruct (shopping_attachments data main prefix) as [|a [|b tail]] eqn:Ha.
  - simpl in *. destruct H as [-> [-> [-> ->]]]. repeat split.
  - assert (Har: 0 <= a < count).
    { assert (Hin : In a (shopping_attachments data main prefix)) by (rewrite Ha; simpl; auto).
      unfold shopping_attachments in Hin. apply filter_In in Hin as [Hin _].
      rewrite <- In_Zrange in Hin. lia. }
    specialize (Hprice a Har).
    assert (Hnot : (shopping_price data a / 10 =? 3201) = false).
    { apply Z.eqb_neq. pose proof (Z.div_mod (shopping_price data a) 10 ltac:(lia)) as Hdiv.
      pose proof (Z.mod_pos_bound (shopping_price data a) 10 ltac:(lia)) as Hmod. lia. }
    simpl in H. destruct H as [-> [-> [-> ->]]]. rewrite Hnot. repeat split.
  - rewrite length_app in Hlength; cbn in Hlength. lia.
Qed.
Lemma attachment_row_default__attachment_scan (data : list (list Z)) d j :
  0 <= j < Zlength data -> Znth j data d = Znth j data nil.
Proof.
  intro Hj. unfold Znth. apply nth_indep.
  rewrite Zlength_correct in Hj. lia.
Qed.
Lemma attachment_cost_bound__attachment_scan x :
  0 <= x <= 10000 -> 0 <= Z.quot x 10 <= 1000.
Proof.
  intro H. rewrite Z.quot_div_nonneg by lia.
  pose proof (Z.div_mod x 10 ltac:(lia)).
  pose proof (Z.mod_pos_bound x 10 ltac:(lia)).
  lia.
Qed.
Lemma shopping_nth_zero_update__base_row :
  forall (row : list Z) w m, 0 <= w -> 0 <= m ->
    Znth m (replace_Znth w 0 row) 0 =
      if Z.eq_dec m w then 0 else Znth m row 0.
Proof.
  intros row w m Hw Hm.
  unfold Znth, replace_Znth.
  destruct (Z.eq_dec m w) as [->|Hneq].
  - generalize (Z.to_nat w) as k. intros k. revert row.
    induction k as [|k IH]; intros [|a row]; simpl; auto.
  - assert (Hnat : Z.to_nat m <> Z.to_nat w) by lia.
    revert Hnat. generalize (Z.to_nat m) as j, (Z.to_nat w) as k.
    intros j k. revert row j.
    induction k as [|k IH]; intros [|a row] [|j] Hnat; simpl;
      try reflexivity; try contradiction.
    apply IH. congruence.
Qed.
Lemma shopping_root_zero__base_row :
  forall items count budget (d : list Z), 0 <= budget ->
    (forall i, 0 <= i < count -> 0 <= Znth 2 (Znth i items d) 0) ->
    ShoppingMaximum items count 0 budget 0.
Proof.
  intros items count budget d Hbudget Hparents.
  assert (Hroot : forall i, 0 <= i < count -> 0 <= shopping_root items i).
  { intros i Hi. unfold shopping_root, shopping_parent.
    destruct (Z_lt_ge_dec i (Zlength items)) as [Hin|Hout].
    - assert (Heq : Znth i items [] = Znth i items d).
      { unfold Znth. apply nth_indep. rewrite Zlength_correct in Hin. lia. }
      rewrite Heq. specialize (Hparents i Hi).
      destruct (Znth 2 (Znth i items d) 0 =? 0) eqn:E.
      + lia.
      + apply Z.eqb_neq in E. lia.
    - assert (Hnil : Znth i items [] = []).
      { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Hout. lia. }
      rewrite Hnil. simpl. lia. }
  unfold ShoppingMaximum, max_value_of_subset, max_object_of_subset.
  exists ([] : list Z). split; [split|reflexivity].
  - split; [constructor|]. split; [constructor|exact Hbudget].
  - intros [|i tail] Hvalid; [reflexivity|].
    destruct Hvalid as [_ [Hmembers _]].
    inversion Hmembers as [|? ? Hmember ?]; subst.
    destruct Hmember as [Hr [Hnegative _]].
    specialize (Hroot i Hr). lia.
Qed.
Lemma shopping_take_improving__take_candidate previous money option
    main_cost main_value first_cost first_value second_cost second_value best :
  0 <= option ->
  shopping_option_cost option main_cost first_cost second_cost <= money ->
  best < shopping_option_value option main_value first_value second_value +
    Znth (money - shopping_option_cost option main_cost first_cost second_cost) previous 0 ->
  ShoppingGroupMaximum previous money option main_cost main_value
    first_cost first_value second_cost second_value best ->
  ShoppingGroupMaximum previous money (option + 1) main_cost main_value
    first_cost first_value second_cost second_value
    (shopping_option_value option main_value first_value second_value +
      Znth (money - shopping_option_cost option main_cost first_cost second_cost) previous 0).
Proof.
  intros Hoption Hcost Himprove Hold.
  unfold ShoppingGroupMaximum, max_value_of_subset_with_default,
    max_value_of_subset, max_object_of_subset in Hold |- *.
  assert (Hdefault : Znth money previous 0 <= best).
  { destruct Hold as [[_ H] | [_ H]]; lia. }
  left. split; [|lia].
  exists option. split; [|reflexivity].
  split.
  - split; [lia|exact Hcost].
  - intros code [Hcode Haffordable].
    destruct (Z.eq_dec code option) as [-> | Hdifferent]; [lia|].
    assert (Hold_code :
      0 <= code < option /\
      shopping_option_cost code main_cost first_cost second_cost <= money)
      by (split; [lia|exact Haffordable]).
    destruct Hold as [[[old [[_ Hupper] Heq]] _] | [Hupper Heq]].
    + specialize (Hupper code Hold_code). lia.
    + specialize (Hupper code Hold_code). lia.
Qed.
Lemma retain_shopping_maximum__keep_candidate
    previous money next main_cost main_value first_cost first_value
    second_cost second_value best :
  ShoppingGroupMaximum previous money next main_cost main_value
    first_cost first_value second_cost second_value best ->
  shopping_option_value next main_value first_value second_value
    + Znth (money - shopping_option_cost next main_cost first_cost second_cost)
        previous 0 <= best ->
  ShoppingGroupMaximum previous money (next + 1) main_cost main_value
    first_cost first_value second_cost second_value best.
Proof.
  unfold ShoppingGroupMaximum, max_value_of_subset_with_default,
    max_value_of_subset, max_object_of_subset, SetElement.SetsEle.In.
  intros [[[code [[[Hrange Hcost] Hmax] Hvalue]] Hskip] |
          [Hmax Hvalue]] Hcandidate.
  - left. split; [|exact Hskip].
    exists code. split; [|exact Hvalue].
    split.
    + split; [lia | exact Hcost].
    + intros new_code [Hnew_range Hnew_cost].
      destruct (Z.eq_dec new_code next) as [-> | Hneq].
      * now rewrite Hvalue.
      * apply Hmax. split; [lia | exact Hnew_cost].
  - right. split; [|exact Hvalue].
    intros new_code [Hnew_range Hnew_cost].
    destruct (Z.eq_dec new_code next) as [-> | Hneq].
    + now rewrite Hvalue.
    + apply Hmax. split; [lia | exact Hnew_cost].
Qed.
Lemma shopping_skip_unaffordable__skip_candidate :
  forall previous money next mc mv fc fv sc sv best,
    ShoppingGroupMaximum previous money next mc mv fc fv sc sv best ->
    money < shopping_option_cost next mc fc sc ->
    ShoppingGroupMaximum previous money (next + 1) mc mv fc fv sc sv best.
Proof.
  intros previous money next mc mv fc fv sc sv best Hbest Hcost.
  unfold ShoppingGroupMaximum in *.
  assert (Hprevious : forall code,
      (0 <= code < next + 1 /\ shopping_option_cost code mc fc sc <= money) ->
      (0 <= code < next /\ shopping_option_cost code mc fc sc <= money)).
  { intros code [[Hnonneg Hprefix] Hafford].
    destruct (Z.eq_dec code next); [subst; lia | split; lia]. }
  unfold max_value_of_subset_with_default, max_value_of_subset,
    max_object_of_subset in *.
  destruct Hbest as [([code [Hattain Hvalue]] & Hdefault) | (Hupper & Hvalue)].
  - destruct Hattain as [Hin Hupper].
    left. split; [| exact Hdefault].
    exists code. split; [| exact Hvalue].
    split.
    + destruct Hin as [[Hnonneg Hprefix] Hafford].
      split; [lia | exact Hafford].
    + intros other Hother.
      apply Hupper. apply Hprevious. exact Hother.
  - right. split; [| exact Hvalue].
    intros other Hother.
    apply Hupper. apply Hprevious. exact Hother.
Qed.
