From Stdlib Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin.
Import ListNotations.
Local Open Scope Z_scope.

(* A position in the periodic sequence of bead marks identifies the head of
   one bead and the tail of its predecessor. *)
Definition necklace_head (labels : list Z) (n i : Z) : Z :=
  Znth (i mod n) labels 0.

Definition necklace_gain (labels : list Z) (n i k j : Z) : Z :=
  necklace_head labels n i * necklace_head labels n (k + 1) *
    necklace_head labels n (j + 1).

(* A merge plan is the tree of legitimate adjacent merges for the beads
   at positions i through j, inclusive. k is the last merge boundary. *)
Inductive NecklacePlan (labels : list Z) (n : Z) : Z -> Z -> Z -> Prop :=
| necklace_leaf : forall i, NecklacePlan labels n i i 0
| necklace_merge : forall i k j x y,
    i <= k < j ->
    NecklacePlan labels n i k x ->
    NecklacePlan labels n (k + 1) j y ->
    NecklacePlan labels n i j (x + y + necklace_gain labels n i k j).

(* A full plan chooses the surviving cut between two original beads. *)
Definition NecklaceAnswer (labels : list Z) (n answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun value => exists i, 0 <= i < n /\ NecklacePlan labels n i (i + n - 1) value)
    (fun value => value) answer.

(* Completed spans have optimal energies. Among spans of the current
   length, the completed spans start strictly before prefix. *)
Definition NecklaceSolved
    (labels : list Z) (n : Z) (table : list (list Z)) (len prefix : Z) : Prop :=
  forall i j, 0 <= i <= j -> j < 2 * n ->
    j - i + 1 < len \/ (j - i + 1 = len /\ i < prefix) ->
    max_value_of_subset Z.le (NecklacePlan labels n i j)
      (fun value => value) (Znth j (Znth i table []) 0).

(* Best energy among plans whose last merge boundary has been considered.
   The empty prefix has value zero. *)
Definition NecklaceSplitPrefix (labels : list Z) (n i j next best : Z) : Prop :=
  max_value_of_subset Z.le
    (fun value => value = 0 \/
      exists k x y, i <= k < next /\ k < j /\
        NecklacePlan labels n i k x /\ NecklacePlan labels n (k + 1) j y /\
        value = x + y + necklace_gain labels n i k j)
    (fun value => value) best.

(* Best energy among full plans for the cuts visited so far. The interval
   traversal also visits the first cut once more at position n. *)
Definition NecklaceRingPrefix (labels : list Z) (n prefix best : Z) : Prop :=
  max_value_of_subset Z.le
    (fun value => value = 0 \/ exists i,
      0 <= i < prefix /\ NecklacePlan labels n i (i + n - 1) value)
    (fun value => value) best.



Lemma necklace_head_nonnegative__candidate_bounds :
  forall ls n i, 0 < n -> Zlength ls = n -> Forall (Z.le 1) ls ->
    0 <= necklace_head ls n i.
Proof.
  intros ls n i Hn Hlen Hall.
  assert (lowerbound 1 ls) as Hlb.
  { clear Hlen Hn i n. induction Hall as [|x xs Hx Hxs IH]; simpl; auto. }
  unfold necklace_head.
  pose proof (Z.mod_pos_bound i n Hn) as Hmod.
  pose proof (lowerbound_Znth 1 ls (i mod n) Hlb ltac:(lia)).
  lia.
Qed.
Lemma necklace_gain_nonnegative__candidate_bounds :
  forall ls n i k j, 0 < n -> Zlength ls = n -> Forall (Z.le 1) ls ->
    0 <= necklace_gain ls n i k j.
Proof.
  intros ls n i k j Hn Hlen Hall.
  unfold necklace_gain.
  repeat apply Z.mul_nonneg_nonneg;
    eapply necklace_head_nonnegative__candidate_bounds; eauto.
Qed.
Lemma necklace_plan_nonnegative__candidate_bounds :
  forall ls n i j v, 0 < n -> Zlength ls = n -> Forall (Z.le 1) ls ->
    NecklacePlan ls n i j v -> 0 <= v.
Proof.
  intros ls n i j v Hn Hlen Hall Hplan.
  induction Hplan as [i|i k j x y Hik Hx IHx Hy IHy].
  - lia.
  - pose proof (necklace_gain_nonnegative__candidate_bounds ls n i k j Hn Hlen Hall).
    lia.
Qed.
Lemma necklace_head_period_back__candidate_bounds :
  forall ls n i, n <> 0 -> necklace_head ls n (i - n) = necklace_head ls n i.
Proof.
  intros ls n i Hn.
  unfold necklace_head.
  replace (i - n) with (i + (-1) * n) by lia.
  rewrite Z.mod_add by exact Hn.
  reflexivity.
Qed.
Lemma necklace_plan_period__candidate_bounds :
  forall ls n i j v, n <> 0 -> NecklacePlan ls n i j v ->
    NecklacePlan ls n (i - n) (j - n) v.
Proof.
  intros ls n i j v Hn Hplan.
  induction Hplan as [i|i k j x y Hik Hx IHx Hy IHy].
  - constructor.
  - assert (Hgain : necklace_gain ls n (i - n) (k - n) (j - n)
                      = necklace_gain ls n i k j).
    { unfold necklace_gain.
      replace (k - n + 1) with (k + 1 - n) by lia.
      replace (j - n + 1) with (j + 1 - n) by lia.
      repeat rewrite necklace_head_period_back__candidate_bounds by exact Hn.
      reflexivity. }
    rewrite <- Hgain.
    apply necklace_merge; [lia | exact IHx |].
    replace (k - n + 1) with (k + 1 - n) by lia.
    exact IHy.
Qed.
Lemma necklace_plan_extend_nat__candidate_bounds :
  forall ls n i j v, 0 < n -> Zlength ls = n -> Forall (Z.le 1) ls ->
    i <= j -> NecklacePlan ls n i j v ->
    forall steps : nat, exists w,
      NecklacePlan ls n i (j + Z.of_nat steps) w /\ v <= w.
Proof.
  intros ls n i j v Hn Hlen Hall Hij Hplan steps.
  induction steps as [|steps [w [Hw Hv]]].
  - exists v. replace (j + Z.of_nat 0) with j by lia. split; [exact Hplan | lia].
  - rewrite Nat2Z.inj_succ.
    set (k := j + Z.of_nat steps) in *.
    replace (j + Z.succ (Z.of_nat steps)) with (k + 1) by (unfold k; lia).
    exists (w + 0 + necklace_gain ls n i k (k + 1)).
    split.
    + apply necklace_merge; [unfold k; lia | exact Hw | constructor].
    + pose proof (necklace_gain_nonnegative__candidate_bounds ls n i k (k + 1) Hn Hlen Hall).
      lia.
Qed.
Lemma necklace_plan_extend__candidate_bounds :
  forall ls n i j v, 0 < n -> Zlength ls = n -> Forall (Z.le 1) ls ->
    i <= j < i + n -> NecklacePlan ls n i j v ->
    exists w, NecklacePlan ls n i (i + n - 1) w /\ v <= w.
Proof.
  intros ls n i j v Hn Hlen Hall Hij Hplan.
  pose proof (necklace_plan_extend_nat__candidate_bounds ls n i j v Hn Hlen Hall
      ltac:(lia) Hplan (Z.to_nat (i + n - 1 - j))) as Hext.
  rewrite Z2Nat.id in Hext by lia.
  replace (j + (i + n - 1 - j)) with (i + n - 1) in Hext by lia.
  exact Hext.
Qed.
Lemma necklace_solved_plan__candidate_bounds :
  forall ls n tbl len prefix i j,
    NecklaceSolved ls n tbl len prefix -> 0 <= i <= j -> j < 2 * n ->
    j - i + 1 < len ->
    NecklacePlan ls n i j (Znth j (Znth i tbl []) 0).
Proof.
  intros ls n tbl len prefix i j Hsolve Hord Hb Hshort.
  destruct (Hsolve i j Hord Hb (or_introl Hshort)) as [v [[Hv _] Heq]].
  simpl in Heq. now rewrite <- Heq.
Qed.
Lemma necklace_candidate_bounds__candidate_bounds :
  forall ls n tbl len i k j,
    0 < n -> Zlength ls = n -> Forall (Z.le 1) ls ->
    (forall p w, (0 <= p < n) /\ NecklacePlan ls n p (p + n - 1) w -> w <= 2100000000) ->
    NecklaceSolved ls n tbl len i -> 0 <= i -> i <= k < j ->
    j < 2 * n -> j = i + len - 1 -> len <= n ->
    let x := Znth k (Znth i tbl []) 0 in
    let y := Znth j (Znth (k + 1) tbl []) 0 in
    let v := x + y + necklace_gain ls n i k j in
    0 <= x + y /\ x + y <= v /\ v <= 2100000000.
Proof.
  intros ls n tbl len i k j Hn Hlen Hall Hbound Hsolve Hi Hik Hj Hlenj Hsmall.
  cbn.
  pose proof (necklace_solved_plan__candidate_bounds ls n tbl len i i k Hsolve
    ltac:(lia) ltac:(lia) ltac:(lia)) as Hx.
  pose proof (necklace_solved_plan__candidate_bounds ls n tbl len i (k+1) j Hsolve
    ltac:(lia) ltac:(lia) ltac:(lia)) as Hy.
  pose proof (necklace_plan_nonnegative__candidate_bounds _ _ _ _ _ Hn Hlen Hall Hx).
  pose proof (necklace_plan_nonnegative__candidate_bounds _ _ _ _ _ Hn Hlen Hall Hy).
  pose proof (necklace_gain_nonnegative__candidate_bounds ls n i k j Hn Hlen Hall).
  pose proof (necklace_merge ls n i k j _ _ Hik Hx Hy) as Hplan.
  split; [lia | split; [lia |]].
  destruct (Z_lt_ge_dec i n) as [Hleft | Hright].
  - destruct (necklace_plan_extend__candidate_bounds ls n i j _ Hn Hlen Hall
      ltac:(lia) Hplan) as [w [Hw Hle]].
    assert (0 <= i < n) as Hcut by lia.
    specialize (Hbound i w (conj Hcut Hw)). lia.
  - pose proof (necklace_plan_period__candidate_bounds ls n i j _ ltac:(lia) Hplan)
      as Hshift.
    destruct (necklace_plan_extend__candidate_bounds ls n (i - n) (j - n) _ Hn Hlen Hall
      ltac:(lia) Hshift) as [w [Hw Hle]].
    assert (0 <= i - n < n) as Hcut by lia.
    specialize (Hbound (i - n) w (conj Hcut Hw)). lia.
Qed.
Lemma necklace_nth_nonnegative__interval_update :
  forall labels index, Forall (Z.le 1) labels -> 0 <= Znth index labels 0.
Proof.
  intros labels index Hlabels.
  unfold Znth.
  generalize (Z.to_nat index) as k.
  induction Hlabels; intros [|k]; simpl; try lia; auto.
Qed.
Lemma necklace_plan_nonnegative__interval_update :
  forall labels n i j value, Forall (Z.le 1) labels ->
  NecklacePlan labels n i j value -> 0 <= value.
Proof.
  intros labels n i j value Hlabels Hplan.
  induction Hplan; [lia|].
  unfold necklace_gain, necklace_head.
  assert (Hnonneg : forall index, 0 <= Znth index labels 0).
  { intros. now apply necklace_nth_nonnegative__interval_update. }
  pose proof (Hnonneg (i mod n)).
  pose proof (Hnonneg ((k + 1) mod n)).
  pose proof (Hnonneg ((j + 1) mod n)).
  nia.
Qed.
Lemma necklace_split_to_interval__interval_update :
  forall labels n i j best,
    i < j -> Forall (Z.le 1) labels ->
    (exists value, NecklacePlan labels n i j value) ->
    NecklaceSplitPrefix labels n i j j best ->
    max_value_of_subset Z.le (NecklacePlan labels n i j) (fun value => value) best.
Proof.
  intros labels n i j best Hij Hlabels [value Hplan] Hbest.
  unfold NecklaceSplitPrefix, max_value_of_subset, max_object_of_subset in *.

  destruct Hbest as [w [[Hin Hmax] Hw]].
  cbn in *. subst w.
  assert (Hbound : forall v, NecklacePlan labels n i j v -> v <= best).
  {
    intros v Hv. inversion Hv; subst; [lia|].
    apply Hmax. right. do 3 eexists. repeat split; eauto; lia.
  }
  destruct Hin as [Hsentinel | Hcandidate].
  - subst best.
    assert (value = 0).
    { pose proof (necklace_plan_nonnegative__interval_update _ _ _ _ _ Hlabels Hplan).
      specialize (Hbound _ Hplan). lia. }
    subst value.
    exists 0. auto.
  - destruct Hcandidate as (k & x & y & Hk & Hkj & Hx & Hy & Heq).
    subst best.
    eexists. split; [split|reflexivity].
    + econstructor; eauto; lia.
    + exact Hbound.
Qed.
Lemma necklace_fill_cell__interval_update :
  forall labels n table len start last best default,
    2 <= len -> 0 <= start -> last = start + len - 1 -> last < 2 * n ->
    2 * n <= Zlength table -> 2 * n <= Zlength (Znth start table default) ->
    NecklaceSolved labels n table len start ->
    NecklaceSplitPrefix labels n start last last best ->
    Forall (Z.le 1) labels ->
    NecklaceSolved labels n
      (replace_Znth start (replace_Znth last best (Znth start table default)) table)
      len (start + 1).
Proof.
  intros labels n table len start last best default Hlen Hstart Hend Hlast
         Hrows Hcols Hsolved Hsplit Hlabels.
  assert (Hdefault : Znth start table default = Znth start table []).
  { unfold Znth. apply nth_indep. rewrite Zlength_correct in Hrows. lia. }
  unfold NecklaceSolved in *.
  intros i j Hi Hj Hprogress.
  destruct (Z.eq_dec i start) as [-> | Hrow].
  - rewrite Znth_replace_Znth_Same by lia.
    rewrite Hdefault in Hcols.
    rewrite Hdefault.
    destruct (Z.eq_dec j last) as [-> | Hcol].
    + rewrite Znth_replace_Znth_Same by lia.
      eapply necklace_split_to_interval__interval_update; [lia|exact Hlabels| |exact Hsplit].
      destruct (Hsolved (start + 1) last ltac:(lia) Hlast ltac:(left; lia))
        as [value [[Hplan _] _]].
      exists (0 + value + necklace_gain labels n start start last).
      eapply necklace_merge; [lia|constructor|exact Hplan].
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hsolved; lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply Hsolved; lia.
Qed.
Lemma necklace_extend_ring__interval_update :
  forall labels n start old best,
    0 <= start ->
    NecklaceRingPrefix labels n start old ->
    max_value_of_subset Z.le (NecklacePlan labels n start (start + n - 1))
      (fun value => value) best ->
    NecklaceRingPrefix labels n (start + 1) (Z.max old best).
Proof.
  intros labels n start old best Hstart Hold Hnew.
  unfold NecklaceRingPrefix, max_value_of_subset, max_object_of_subset in *.
  destruct Hold as [old_value [[Hin Hle] Hold]], Hnew as [new_value [[Hplan Hle'] Hnew]].
  cbn in *. subst old_value new_value.
  exists (Z.max old best). split; [split|reflexivity].
  - destruct (Z_le_gt_dec best old).
    + rewrite Z.max_l by lia. destruct Hin as [-> | [i [Hi Hp]]]; [now left|].
      right. exists i. split; [lia|exact Hp].
    + rewrite Z.max_r by lia. right. exists start. split; [lia|exact Hplan].
  - intros v [-> | [i [Hi Hp]]].
    + specialize (Hle 0 (or_introl eq_refl)). lia.
    + destruct (Z.eq_dec i start) as [->|Hother].
      * specialize (Hle' _ Hp). lia.
      * assert (v <= old) by (apply Hle; right; exists i; split; [lia|exact Hp]).
        lia.
Qed.
Lemma necklace_split_advance__split_progress :
  forall labels n table len i k j best,
    0 <= i -> i <= k < j -> j < 2 * n -> j - i + 1 = len ->
    NecklaceSolved labels n table len i ->
    NecklaceSplitPrefix labels n i j k best ->
    NecklaceSplitPrefix labels n i j (k + 1)
      (Z.max best
         (Znth k (Znth i table []) 0 + Znth j (Znth (k + 1) table []) 0 +
          necklace_gain labels n i k j)).
Proof.
  intros labels n table len i k j best Hi Hik Hj Hlen Hsolved Hprefix.
  pose proof (Hsolved i k ltac:(lia) ltac:(lia) ltac:(left; lia)) as Hleft.
  pose proof (Hsolved (k + 1) j ltac:(lia) Hj ltac:(left; lia)) as Hright.
  unfold NecklaceSplitPrefix in Hprefix |- *.
  unfold max_value_of_subset, max_object_of_subset in *.
  destruct Hleft as [a [[Ha Hle_a] Eleft]].
  destruct Hright as [b [[Hb Hle_b] Eright]].
  destruct Hprefix as [old [[Hold Hle_old] Eold]].
  cbn in Eleft, Eright, Eold, Hle_a, Hle_b, Hle_old.
  subst best.
  set (gain := necklace_gain labels n i k j).
  assert (Hcandidate :
      a + b + gain = 0 \/
      exists k' x y, i <= k' < k + 1 /\ k' < j /\
        NecklacePlan labels n i k' x /\ NecklacePlan labels n (k' + 1) j y /\
        a + b + gain = x + y + necklace_gain labels n i k' j).
  { right. exists k, a, b. repeat split; try lia; assumption. }
  assert (Hbound : forall score,
      (score = 0 \/
       exists k' x y, i <= k' < k + 1 /\ k' < j /\
         NecklacePlan labels n i k' x /\ NecklacePlan labels n (k' + 1) j y /\
         score = x + y + necklace_gain labels n i k' j) ->
      score <= Z.max old (a + b + gain)).
  { intros score [Hz | (k' & x & y & Hk' & Hkj' & Hx & Hy & ->)].
    - eapply Z.le_trans; [apply Hle_old; left; exact Hz | apply Z.le_max_l].
    - destruct (Z.eq_dec k' k) as [-> | Hneq].
      + pose proof (Hle_a _ Hx).
        pose proof (Hle_b _ Hy).
        apply Z.le_trans with (m := a + b + gain); [fold gain; lia | apply Z.le_max_r].
      + eapply Z.le_trans; [apply Hle_old | apply Z.le_max_l].
        right. exists k', x, y. repeat split; try lia; assumption. }
  rewrite <- Eleft, <- Eright. fold gain.
  destruct (Z_le_gt_dec old (a + b + gain)) as [Hgrow | Hkeep].
  - rewrite Z.max_r by lia.
    exists (a + b + gain). split; [split | reflexivity].
    + exact Hcandidate.
    + intros score Hscore. specialize (Hbound score Hscore).
      rewrite Z.max_r in Hbound by lia. exact Hbound.
  - rewrite Z.max_l by lia.
    exists old. split; [split | reflexivity].
    + destruct Hold as [Hz | (k' & x & y & Hk' & Hkj' & Hx & Hy & Heq)].
      * left; exact Hz.
      * right. exists k', x, y. repeat split; try lia; assumption.
    + intros score Hscore. specialize (Hbound score Hscore).
      rewrite Z.max_l in Hbound by lia. exact Hbound.
Qed.
Lemma necklace_head_nonnegative__ring_exit : forall labels n i,
  Forall (Z.le 1) labels -> 0 <= necklace_head labels n i.
Proof.
  intros labels n i Hlabels.
  unfold necklace_head, Znth.
  generalize (Z.to_nat (i mod n)).
  induction Hlabels; intros [|index]; simpl; auto; lia.
Qed.
Lemma necklace_gain_nonnegative__ring_exit : forall labels n i k j,
  Forall (Z.le 1) labels -> 0 <= necklace_gain labels n i k j.
Proof.
  intros labels n i k j Hlabels.
  unfold necklace_gain.
  apply Z.mul_nonneg_nonneg; [apply Z.mul_nonneg_nonneg|];
    apply necklace_head_nonnegative__ring_exit; assumption.
Qed.
Lemma necklace_comb__ring_exit : forall labels n m,
  Forall (Z.le 1) labels ->
  exists value, 0 <= value /\ NecklacePlan labels n 0 (Z.of_nat m) value.
Proof.
  intros labels n m Hlabels; induction m as [|m IH].
  - exists 0; split; [lia|constructor].
  - destruct IH as [value [Hvalue Hplan]].
    exists (value + 0 + necklace_gain labels n 0 (Z.of_nat m) (Z.of_nat (S m))).
    split.
    + pose proof (necklace_gain_nonnegative__ring_exit labels n 0
                    (Z.of_nat m) (Z.of_nat (S m)) Hlabels).
      lia.
    + eapply necklace_merge with (k := Z.of_nat m).
      * rewrite Nat2Z.inj_succ; lia.
      * exact Hplan.
      * replace (Z.of_nat m + 1) with (Z.of_nat (S m))
          by (rewrite Nat2Z.inj_succ; lia).
        constructor.
Qed.
Lemma necklace_head_period__ring_exit : forall labels n i,
  n <> 0 -> necklace_head labels n (i - n) = necklace_head labels n i.
Proof.
  intros labels n i Hn; unfold necklace_head.
  replace (i - n) with (i + (-1) * n) by ring.
  rewrite Z.mod_add by assumption; reflexivity.
Qed.
Lemma necklace_plan_period__ring_exit : forall labels n i j value,
  n <> 0 -> NecklacePlan labels n i j value ->
  NecklacePlan labels n (i - n) (j - n) value.
Proof.
  intros labels n i j value Hn Hplan.
  induction Hplan as [i|i k j x y Hcut Hleft IHleft Hright IHright].
  - constructor.
  - assert (Hgain : necklace_gain labels n (i - n) (k - n) (j - n) =
                    necklace_gain labels n i k j).
    { unfold necklace_gain.
      replace (k - n + 1) with ((k + 1) - n) by ring.
      replace (j - n + 1) with ((j + 1) - n) by ring.
      repeat rewrite necklace_head_period__ring_exit by assumption.
      reflexivity. }
    rewrite <- Hgain.
    eapply necklace_merge with (k := k - n).
    + lia.
    + exact IHleft.
    + replace (k - n + 1) with ((k + 1) - n) by ring.
      exact IHright.
Qed.
Lemma necklace_ring_answer__ring_exit : forall labels n answer,
  4 <= n -> Forall (Z.le 1) labels ->
  NecklaceRingPrefix labels n (n + 1) answer ->
  NecklaceAnswer labels n answer.
Proof.
  intros labels n answer Hn Hlabels Hprefix.
  unfold NecklaceRingPrefix, max_value_of_subset, max_object_of_subset in Hprefix.
  destruct Hprefix as [value [[Hvalue Hmax] E]].
  cbn in E; subst value.
  unfold NecklaceAnswer, max_value_of_subset, max_object_of_subset.
  exists answer; split; [split|reflexivity].
  - change (answer = 0 \/ exists i, 0 <= i < n + 1 /\
                  NecklacePlan labels n i (i + n - 1) answer) in Hvalue.
    destruct Hvalue as [E|[i [Hi Hplan]]].
    + subst answer.
      destruct (necklace_comb__ring_exit labels n (Z.to_nat (n - 1)) Hlabels)
        as [value [Hvalue Hplan]].
      rewrite Z2Nat.id in Hplan by lia.
      assert (Hc : value = 0 \/ exists i, 0 <= i < n + 1 /\
                    NecklacePlan labels n i (i + n - 1) value).
      { right; exists 0; split; [lia|exact Hplan]. }
      specialize (Hmax value Hc).
      assert (value = 0) by (change (value <= 0) in Hmax; lia).
      subst value; exists 0; split; [lia|exact Hplan].
    + destruct (Z.eq_dec i n) as [E|Hne].
      * subst i.
        pose proof (necklace_plan_period__ring_exit labels n n (n + n - 1)
                      answer ltac:(lia) Hplan) as Hshift.
        replace (n - n) with 0 in Hshift by lia.
        replace (n + n - 1 - n) with (0 + n - 1) in Hshift by lia.
        exists 0; split; [lia|exact Hshift].
      * exists i; split; [lia|exact Hplan].
  - intros value Hlegal.
    apply Hmax; right.
    destruct Hlegal as [i [Hi Hplan]].
    exists i; split; [lia|exact Hplan].
Qed.
Lemma necklace_outside_row__initialization {A : Type} (l : list A) i (d : A) :
  Zlength l <= i -> Znth i l d = d.
Proof.
  intro H.
  unfold Znth.
  apply nth_overflow.
  rewrite Zlength_correct in H; lia.
Qed.
Lemma necklace_diagonal_zero__initialization (l : list Z) i :
  0 <= i -> Znth i (replace_Znth i 0 l) 0 = 0.
Proof.
  intro Hi.
  destruct (Z_lt_ge_dec i (Zlength l)).
  - apply Znth_replace_Znth_Same; lia.
  - rewrite replace_Znth_nothing by lia.
    apply necklace_outside_row__initialization; lia.
Qed.
Lemma necklace_init_step__initialization
    (labels : list Z) n (table : list (list Z)) start (default : list Z) :
  0 <= start ->
  NecklaceSolved labels n table 1 start ->
  NecklaceSolved labels n
    (replace_Znth start (replace_Znth start 0 (Znth start table default)) table)
    1 (start + 1).
Proof.
  intros Hstart Hsol i j Hij Hend Hdone.
  assert (j = i) by lia.
  subst j.
  destruct (Z.eq_dec i start) as [-> | Hdiff].
  - assert (Hdiag :
      Znth start
        (Znth start (replace_Znth start (replace_Znth start 0 (Znth start table default)) table) []) 0 = 0).
    {
      destruct (Z_lt_ge_dec start (Zlength table)).
      - rewrite Znth_replace_Znth_Same by lia.
        apply necklace_diagonal_zero__initialization; lia.
      - rewrite replace_Znth_nothing by lia.
        rewrite (necklace_outside_row__initialization table start []) by lia.
        apply necklace_outside_row__initialization.
        rewrite Zlength_nil; lia.
    }
    rewrite Hdiag.
    unfold max_value_of_subset, max_object_of_subset.
    exists 0; split; [|reflexivity].
    split.
    + apply necklace_leaf.
    + intros v Hplan.
      inversion Hplan; lia.
  - assert (Hrow : Znth i
      (replace_Znth start (replace_Znth start 0 (Znth start table default)) table) []
        = Znth i table []).
    {
      destruct (Z_lt_ge_dec start (Zlength table)).
      - destruct (Z_lt_ge_dec i (Zlength table)).
        + apply Znth_replace_Znth_Diff; lia.
        + repeat rewrite necklace_outside_row__initialization
            by (try rewrite Zlength_replace_Znth; lia).
          reflexivity.
      - rewrite replace_Znth_nothing by lia; reflexivity.
    }
    rewrite Hrow.
    apply Hsol; [exact Hij|exact Hend|right; lia].
Qed.
Lemma necklace_label_bounds__gain_bounds (labels : list Z) (i : Z) :
  Forall (Z.le 1) labels -> Forall (Z.ge 1000) labels ->
  0 <= i < Zlength labels -> 1 <= Znth i labels 0 <= 1000.
Proof.
  intros lower upper index_range.
  assert (member : In (Znth i labels 0) labels).
  { unfold Znth. apply nth_In. rewrite Zlength_correct in index_range. lia. }
  rewrite Forall_forall in lower, upper.
  split.
  - exact (lower _ member).
  - pose proof (upper _ member). lia.
Qed.
Lemma necklace_double_product_range__gain_bounds (x y : Z) :
  1 <= x <= 1000 -> 1 <= y <= 1000 ->
  0 <= x * y <= 1000000.
Proof. intros; nia. Qed.
Lemma necklace_triple_product_range__gain_bounds (x y z : Z) :
  1 <= x <= 1000 -> 1 <= y <= 1000 -> 1 <= z <= 1000 ->
  0 <= x * y * z <= 1000000000.
Proof.
  intros x_range y_range z_range.
  pose proof (necklace_double_product_range__gain_bounds x y x_range y_range).
  nia.
Qed.
