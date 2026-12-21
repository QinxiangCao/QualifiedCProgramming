(* Reuses the repository choir_singing case model and proved mathematical lemmas. *)
Require Import Stdlib.Lists.List.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.micromega.Lia.
From AUXLib Require Import ListLib MonotonicList.
From MaxMinLib Require Import MaxMin Interface.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition ChoirStrictlyIncreasingValues
    (heights indices : list Z) : Prop :=
  forall p q,
    0 <= p /\ p < q /\ q < Zlength indices ->
    Znth (Znth p indices 0) heights 0 <
    Znth (Znth q indices 0) heights 0.

Definition ChoirStrictlyDecreasingValues
    (heights indices : list Z) : Prop :=
  forall p q,
    0 <= p /\ p < q /\ q < Zlength indices ->
    Znth (Znth q indices 0) heights 0 <
    Znth (Znth p indices 0) heights 0.

Definition ChoirValidIncreasingEndingAt
    (heights : list Z) (peak : Z) (indices : list Z) : Prop :=
  0 <= peak < Zlength heights /\
  Forall (fun idx => 0 <= idx <= peak) indices /\
  mono_inc indices /\
  ChoirStrictlyIncreasingValues heights indices /\
  exists prefix, indices = prefix ++ peak :: nil.

Definition ChoirValidDecreasingStartingAt
    (heights : list Z) (peak : Z) (indices : list Z) : Prop :=
  0 <= peak < Zlength heights /\
  Forall (fun idx => peak <= idx < Zlength heights) indices /\
  mono_inc indices /\
  ChoirStrictlyDecreasingValues heights indices /\
  exists suffix, indices = peak :: suffix.

Definition ChoirLeftLength
    (heights : list Z) (peak answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun indices => ChoirValidIncreasingEndingAt heights peak indices)
    (fun indices => Zlength indices)
    answer.

Definition ChoirRightLength
    (heights : list Z) (peak answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun indices => ChoirValidDecreasingStartingAt heights peak indices)
    (fun indices => Zlength indices)
    answer.

(* Progress predicates contain only the mathematical table contents.
   Cursor bounds and array ownership belong to the C annotations. *)
Definition ChoirDPLeftPrefix
    (heights dp_left : list Z) (hi : Z) : Prop :=
  (forall k, 0 <= k < hi ->
    ChoirLeftLength heights k (Znth k dp_left 0)) /\
  Forall (eq 1) (sublist hi (Zlength heights) dp_left).

Definition ChoirLeftCandidate
    (heights dp_left : list Z)
    (peak scanned candidate : Z) : Prop :=
  candidate = 1 \/
  exists k,
    scanned <= k < peak /\
    Znth k heights 0 < Znth peak heights 0 /\
    candidate = Znth k dp_left 0 + 1.

Definition ChoirLeftInnerProgress
    (heights dp_left : list Z) (peak scanned : Z) : Prop :=
  (forall k, 0 <= k < peak ->
    ChoirLeftLength heights k (Znth k dp_left 0)) /\
  Forall (eq 1) (sublist (peak + 1) (Zlength heights) dp_left) /\
  max_value_of_subset Z.le
    (ChoirLeftCandidate heights dp_left peak scanned)
    (fun candidate => candidate) (Znth peak dp_left 0).

Definition ChoirDPRightSuffix
    (heights dp_right : list Z) (lo : Z) : Prop :=
  (forall k, lo <= k < Zlength heights ->
    ChoirRightLength heights k (Znth k dp_right 0)) /\
  Forall (eq 1) (sublist 0 lo dp_right).

Definition ChoirRightCandidate
    (heights dp_right : list Z)
    (peak scanned candidate : Z) : Prop :=
  candidate = 1 \/
  exists k,
    peak < k < scanned /\
    Znth k heights 0 < Znth peak heights 0 /\
    candidate = Znth k dp_right 0 + 1.

Definition ChoirRightInnerProgress
    (heights dp_right : list Z) (peak scanned : Z) : Prop :=
  (forall k, peak < k < Zlength heights ->
    ChoirRightLength heights k (Znth k dp_right 0)) /\
  Forall (eq 1) (sublist 0 peak dp_right) /\
  max_value_of_subset Z.le
    (ChoirRightCandidate heights dp_right peak scanned)
    (fun candidate => candidate) (Znth peak dp_right 0).

Definition ChoirPeakLength
    (heights : list Z) (peak answer : Z) : Prop :=
  exists left right,
    ChoirLeftLength heights peak left /\
    ChoirRightLength heights peak right /\
    answer = left + right - 1.

Definition ChoirBestPrefix
    (heights : list Z) (limit answer : Z) : Prop :=
  ((limit = 0 /\ answer = 0) \/
   (0 < limit /\
    max_value_of_subset Z.le
      (fun candidate =>
         exists peak,
           0 <= peak < limit /\
           ChoirPeakLength heights peak candidate)
      (fun candidate => candidate)
      answer)).

(* A formation is represented by its increasing and decreasing arms.
   Both contain the same peak, which is counted only once in the cost. *)
Definition ChoirMinimumRemovals (heights : list Z) (removed : Z) : Prop :=
  min_value_of_subset Z.le
    (fun arms : list Z * list Z =>
      exists peak,
        ChoirValidIncreasingEndingAt heights peak (fst arms) /\
        ChoirValidDecreasingStartingAt heights peak (snd arms))
    (fun arms => Zlength heights -
      (Zlength (fst arms) + Zlength (snd arms) - 1)) removed.

Lemma choir_indices_length_bound : forall indices lo hi,
  lo <= hi -> mono_inc indices ->
  Forall (fun x => lo <= x < hi) indices ->
  Zlength indices <= hi - lo.
Proof.
  induction indices as [|x xs IH]; intros lo hi Hrange Hmono Hall.
  - rewrite Zlength_nil. lia.
  - apply mono_inc_cons in Hmono as [Hhead Htail].
    inversion Hall as [|? ? Hx Hxs]; subst.
    assert (Hxs' : Forall (fun y => x + 1 <= y < hi) xs).
    { rewrite Forall_forall in *. intros y Hy.
      specialize (Hhead y Hy). specialize (Hxs y Hy). lia. }
    pose proof (IH (x + 1) hi ltac:(lia) Htail Hxs').
    rewrite Zlength_cons. lia.
Qed.

Lemma choir_left_length_bounds : forall heights peak answer,
  ChoirLeftLength heights peak answer -> 1 <= answer <= peak + 1.
Proof.
  intros heights peak answer [indices [[Hvalid Hmax] Heq]].
  destruct Hvalid as [Hpeak [Hall [Hmono [Hvalues [prefix Hindices]]]]].
  pose proof (choir_indices_length_bound indices 0 (peak + 1)
    ltac:(lia) Hmono
    ltac:(eapply Forall_impl with (P := fun x => 0 <= x <= peak); [intros; lia | exact Hall])).
  rewrite Hindices, Zlength_app_cons in *.
  pose proof (Zlength_nonneg prefix). lia.
Qed.

Lemma choir_right_length_bounds : forall heights peak answer,
  ChoirRightLength heights peak answer ->
  1 <= answer <= Zlength heights - peak.
Proof.
  intros heights peak answer [indices [[Hvalid Hmax] Heq]].
  destruct Hvalid as [Hpeak [Hall [Hmono [Hvalues [suffix Hindices]]]]].
  pose proof (choir_indices_length_bound indices peak (Zlength heights)
    ltac:(lia) Hmono Hall).
  rewrite Hindices, Zlength_cons in *.
  pose proof (Zlength_nonneg suffix). lia.
Qed.

Lemma choir_ones_sublist : forall values lo hi,
  0 <= lo <= hi -> hi <= Zlength values ->
  Forall (eq 1) (sublist lo hi values) <->
  (forall k, lo <= k < hi -> Znth k values 0 = 1).
Proof.
  intros values lo hi Hrange Hlen.
  rewrite (Forall_Znth (eq 1) 0), Zlength_sublist by lia.
  split; intros H k Hk.
  - specialize (H (k - lo) ltac:(lia)).
    rewrite Znth_sublist in H by lia.
    replace (k - lo + lo) with k in H by lia. symmetry. exact H.
  - rewrite Znth_sublist by lia. symmetry. apply H. lia.
Qed.

(* These equivalences recover the facts used by the existing proofs.
   Lengths and cursor domains are explicit hypotheses, and numeric bounds
   are derived from the subsequence maxima rather than stored in predicates. *)
Lemma ChoirDPLeftPrefix_view : forall heights dp_left hi,
  0 <= hi <= Zlength heights -> Zlength dp_left = Zlength heights ->
  ChoirDPLeftPrefix heights dp_left hi <->
  0 <= hi <= Zlength heights /\
  Zlength dp_left = Zlength heights /\
  (forall k,
      0 <= k < hi ->
      ChoirLeftLength heights k (Znth k dp_left 0) /\
      1 <= Znth k dp_left 0 <= k + 1) /\
  (forall k,
      hi <= k < Zlength heights ->
      Znth k dp_left 0 = 1).
Proof.
  intros heights dp_left hi Hrange Hlen.
  unfold ChoirDPLeftPrefix.
  rewrite choir_ones_sublist by lia.
  split.
  - intros [Hcomputed Hones].
    split; [exact Hrange|]. split; [exact Hlen|]. split; [|exact Hones].
    intros k Hk. split; [apply Hcomputed; exact Hk |].
    eapply choir_left_length_bounds, Hcomputed. exact Hk.
  - intros [_ [_ [Hcomputed Hones]]]. split; [|exact Hones].
    intros k Hk. exact (proj1 (Hcomputed k Hk)).
Qed.

Lemma ChoirLeftInnerProgress_view : forall heights dp_left peak scanned,
  0 <= peak < Zlength heights /\ 0 <= scanned <= peak -> Zlength dp_left = Zlength heights ->
  ChoirLeftInnerProgress heights dp_left peak scanned <->
  0 <= peak < Zlength heights /\
  0 <= scanned <= peak /\
  Zlength dp_left = Zlength heights /\
  (forall k,
      0 <= k < peak ->
      ChoirLeftLength heights k (Znth k dp_left 0) /\
      1 <= Znth k dp_left 0 <= k + 1) /\
  (forall k,
      peak < k < Zlength heights ->
      Znth k dp_left 0 = 1) /\
  max_value_of_subset Z.le
    (fun candidate =>
       ChoirLeftCandidate heights dp_left peak scanned candidate)
    (fun candidate => candidate)
    (Znth peak dp_left 0) /\
  1 <= Znth peak dp_left 0 <= peak + 1.
Proof.
  intros heights dp_left peak scanned [Hpeak Hscan] Hlen.
  unfold ChoirLeftInnerProgress.
  rewrite choir_ones_sublist by lia.
  split.
  - intros [Hcomputed [Hones Hmax]].
    assert (Hbounds : 1 <= Znth peak dp_left 0 <= peak + 1).
    { destruct Hmax as [best [[[Hone | [k [Hk [Hheight Heq]]]] Hupper] Hbest]].
      - simpl in Hbest. lia.
      - pose proof (choir_left_length_bounds _ _ _ (Hcomputed k ltac:(lia))).
        simpl in Hbest. lia. }
    split; [exact Hpeak|]. split; [exact Hscan|].
    split; [exact Hlen|]. split; [|split; [|split; assumption]].
    + intros k Hk. split; [apply Hcomputed; exact Hk |].
      eapply choir_left_length_bounds, Hcomputed. exact Hk.
    + intros k Hk. apply Hones. lia.
  - intros [_ [_ [_ [Hcomputed [Hones [Hmax Hbounds]]]]]].
    split; [|split; [|exact Hmax]].
    + intros k Hk. exact (proj1 (Hcomputed k Hk)).
    + intros k Hk. apply Hones. lia.
Qed.

Lemma ChoirDPRightSuffix_view : forall heights dp_right lo,
  0 <= lo <= Zlength heights -> Zlength dp_right = Zlength heights ->
  ChoirDPRightSuffix heights dp_right lo <->
  0 <= lo <= Zlength heights /\
  Zlength dp_right = Zlength heights /\
  (forall k,
      lo <= k < Zlength heights ->
      ChoirRightLength heights k (Znth k dp_right 0) /\
      1 <= Znth k dp_right 0 <= Zlength heights - k) /\
  (forall k,
      0 <= k < lo ->
      Znth k dp_right 0 = 1).
Proof.
  intros heights dp_right lo Hrange Hlen.
  unfold ChoirDPRightSuffix.
  rewrite choir_ones_sublist by lia.
  split.
  - intros [Hcomputed Hones].
    split; [exact Hrange|]. split; [exact Hlen|]. split; [|exact Hones].
    intros k Hk. split; [apply Hcomputed; exact Hk |].
    eapply choir_right_length_bounds, Hcomputed. exact Hk.
  - intros [_ [_ [Hcomputed Hones]]]. split; [|exact Hones].
    intros k Hk. exact (proj1 (Hcomputed k Hk)).
Qed.

Lemma ChoirRightInnerProgress_view : forall heights dp_right peak scanned,
  0 <= peak < Zlength heights /\ peak + 1 <= scanned <= Zlength heights -> Zlength dp_right = Zlength heights ->
  ChoirRightInnerProgress heights dp_right peak scanned <->
  0 <= peak < Zlength heights /\
  peak + 1 <= scanned <= Zlength heights /\
  Zlength dp_right = Zlength heights /\
  (forall k,
      peak < k < Zlength heights ->
      ChoirRightLength heights k (Znth k dp_right 0) /\
      1 <= Znth k dp_right 0 <= Zlength heights - k) /\
  (forall k,
      0 <= k < peak ->
      Znth k dp_right 0 = 1) /\
  max_value_of_subset Z.le
    (fun candidate =>
       ChoirRightCandidate heights dp_right peak scanned candidate)
    (fun candidate => candidate)
    (Znth peak dp_right 0) /\
  1 <= Znth peak dp_right 0 <= Zlength heights - peak.
Proof.
  intros heights dp_right peak scanned [Hpeak Hscan] Hlen.
  unfold ChoirRightInnerProgress.
  rewrite choir_ones_sublist by lia.
  split.
  - intros [Hcomputed [Hones Hmax]].
    assert (Hbounds : 1 <= Znth peak dp_right 0 <= Zlength heights - peak).
    { destruct Hmax as [best [[[Hone | [k [Hk [Hheight Heq]]]] Hupper] Hbest]].
      - simpl in Hbest. lia.
      - pose proof (choir_right_length_bounds _ _ _ (Hcomputed k ltac:(lia))).
        simpl in Hbest. lia. }
    split; [exact Hpeak|]. split; [exact Hscan|].
    split; [exact Hlen|]. split; [|split; [|split; assumption]].
    + intros k Hk. split; [apply Hcomputed; exact Hk |].
      eapply choir_right_length_bounds, Hcomputed. exact Hk.
    + intros k Hk. apply Hones. lia.
  - intros [_ [_ [_ [Hcomputed [Hones [Hmax Hbounds]]]]]].
    split; [|split; [|exact Hmax]].
    + intros k Hk. exact (proj1 (Hcomputed k Hk)).
    + intros k Hk. apply Hones. lia.
Qed.


Lemma choir_left_inner_progress_base__ones_initialization :
  forall heights dp peak,
    Zlength dp = Zlength heights ->
    ChoirDPLeftPrefix heights dp peak ->
    0 <= peak < Zlength heights ->
    ChoirLeftInnerProgress heights dp peak peak.
Proof.
  intros heights dp peak Hsize Hprefix Hpeak.
  rewrite ChoirDPLeftPrefix_view in Hprefix by (try rewrite Zlength_replace_Znth; lia).
  destruct Hprefix as
      [Hhi [Hlength [Hcomputed Huncomputed]]].
  assert (Hpeak_value : Znth peak dp 0 = 1).
  {
    apply Huncomputed.
    lia.
  }
  rewrite ChoirLeftInnerProgress_view by (try rewrite Zlength_replace_Znth; lia).
  split; [exact Hpeak |].
  split; [lia |].
  split; [exact Hlength |].
  split; [exact Hcomputed |].
  split.
  - intros k Hk.
    apply Huncomputed.
    lia.
  - split.
    + unfold max_value_of_subset, max_object_of_subset.
      exists 1.
      rewrite Hpeak_value.
      split.
      * split.
        -- unfold ChoirLeftCandidate.
           left.
           reflexivity.
        -- intros candidate Hcandidate.
           unfold ChoirLeftCandidate in Hcandidate.
           destruct Hcandidate as [-> | [k [[Hscan Hbefore] [_ ->]]]].
           ++ lia.
           ++ lia.
      * reflexivity.
    + rewrite Hpeak_value.
      lia.
Qed.

Lemma choir_left_progress_step_update__left_dp_transitions :
  forall heights dp peak j,
    0 <= peak < Zlength heights ->
    Zlength dp = Zlength heights ->
    0 <= j + 1 <= peak ->
    ChoirLeftInnerProgress heights dp peak (j + 1) ->
    0 <= j < peak ->
    Znth j heights 0 < Znth peak heights 0 ->
    Znth peak dp 0 < Znth j dp 0 + 1 ->
    ChoirLeftInnerProgress heights
      (replace_Znth peak (Znth j dp 0 + 1) dp) peak j.
Proof.
  intros heights dp peak j Hdomain Hsize Hscandomain Hprogress Hj Hheight Himproved.
  rewrite ChoirLeftInnerProgress_view in * by (try rewrite Zlength_replace_Znth; lia).
  destruct Hprogress as
    [Hpeak [Hscan [Hlen [Hprefix [Hsuffix [Hmaximum Hbounds]]]]]].
  assert (Hpeak_dp : 0 <= peak < Zlength dp) by (rewrite Hlen; lia).
  split; [exact Hpeak |].
  split; [lia |].
  split.
  - rewrite Zlength_replace_Znth. exact Hlen.
  - split.
    + intros k Hk.
      rewrite Znth_replace_Znth_Diff by lia.
      apply Hprefix. exact Hk.
    + split.
      * intros k Hk.
        rewrite Znth_replace_Znth_Diff by lia.
        apply Hsuffix. exact Hk.
      * split.
        -- unfold MaxMin.max_value_of_subset, MaxMin.max_object_of_subset in *.
           destruct Hmaximum as
             [old_best [[Hold_candidate Hold_upper] Hold_eq]].
           exists (Znth j dp 0 + 1).
           split.
           ++ split.
              ** right. exists j. repeat split; try lia; auto.
                 rewrite Znth_replace_Znth_Diff by lia. reflexivity.
              ** intros candidate Hcandidate.
                 unfold ChoirLeftCandidate in Hcandidate.
                 destruct Hcandidate as
                   [Hone | [k [Hk [Hheight_k Hcandidate]]]].
                 --- subst candidate. lia.
                 --- rewrite Znth_replace_Znth_Diff in Hcandidate by lia.
                     destruct (Z.eq_dec k j) as [-> | Hkj].
                     +++ lia.
                     +++ assert (Hk_old : j + 1 <= k < peak) by lia.
                         specialize (Hold_upper (Znth k dp 0 + 1)).
                         assert (Hold_k :
                           ChoirLeftCandidate heights dp peak (j + 1)
                             (Znth k dp 0 + 1)).
                         {
                           right. exists k. split; [exact Hk_old |].
                           split; [exact Hheight_k | reflexivity].
                         }
                         specialize (Hold_upper Hold_k).
                         simpl in Hold_upper. lia.
           ++ rewrite Znth_replace_Znth_Same by exact Hpeak_dp.
              reflexivity.
        -- rewrite Znth_replace_Znth_Same by exact Hpeak_dp.
           specialize (Hprefix j Hj) as [_ Hj_bounds].
           lia.
Qed.

Lemma choir_left_progress_step_ineligible__left_dp_transitions :
  forall heights dp peak j,
    0 <= peak < Zlength heights ->
    Zlength dp = Zlength heights ->
    0 <= j + 1 <= peak ->
    ChoirLeftInnerProgress heights dp peak (j + 1) ->
    0 <= j < peak ->
    Znth peak heights 0 <= Znth j heights 0 ->
    ChoirLeftInnerProgress heights dp peak j.
Proof.
  intros heights dp peak j Hdomain Hsize Hscandomain Hprogress Hj Hineligible.
  rewrite ChoirLeftInnerProgress_view in * by (try rewrite Zlength_replace_Znth; lia).
  destruct Hprogress as
    [Hpeak [Hscan [Hlen [Hprefix [Hsuffix [Hmaximum Hbounds]]]]]].
  split; [exact Hpeak |].
  split; [lia |].
  split; [exact Hlen |].
  split; [exact Hprefix |].
  split; [exact Hsuffix |].
  split.
  - unfold MaxMin.max_value_of_subset, MaxMin.max_object_of_subset in *.
    destruct Hmaximum as
      [best [[Hbest_candidate Hbest_upper] Hbest_eq]].
    exists best. split.
    + split.
      * unfold ChoirLeftCandidate in *.
        destruct Hbest_candidate as
          [Hone | [k [Hk [Hheight_k Hcandidate]]]].
        -- left. exact Hone.
        -- right. exists k. split; [lia |].
           split; [exact Hheight_k | exact Hcandidate].
      * intros candidate Hcandidate.
        apply Hbest_upper.
        unfold ChoirLeftCandidate in *.
        destruct Hcandidate as
          [Hone | [k [Hk [Hheight_k Hcandidate]]]].
        -- left. exact Hone.
        -- destruct (Z.eq_dec k j) as [-> | Hkj].
           ++ lia.
           ++ right. exists k. split; [lia |].
              split; [exact Hheight_k | exact Hcandidate].
    + exact Hbest_eq.
  - exact Hbounds.
Qed.

Lemma choir_left_progress_step_dominated__left_dp_transitions :
  forall heights dp peak j,
    0 <= peak < Zlength heights ->
    Zlength dp = Zlength heights ->
    0 <= j + 1 <= peak ->
    ChoirLeftInnerProgress heights dp peak (j + 1) ->
    0 <= j < peak ->
    Znth j heights 0 < Znth peak heights 0 ->
    Znth j dp 0 + 1 <= Znth peak dp 0 ->
    ChoirLeftInnerProgress heights dp peak j.
Proof.
  intros heights dp peak j Hdomain Hsize Hscandomain Hprogress Hj Hheight Hdominated.
  rewrite ChoirLeftInnerProgress_view in * by (try rewrite Zlength_replace_Znth; lia).
  destruct Hprogress as
    [Hpeak [Hscan [Hlen [Hprefix [Hsuffix [Hmaximum Hbounds]]]]]].
  split; [exact Hpeak |].
  split; [lia |].
  split; [exact Hlen |].
  split; [exact Hprefix |].
  split; [exact Hsuffix |].
  split.
  - unfold MaxMin.max_value_of_subset, MaxMin.max_object_of_subset in *.
    destruct Hmaximum as
      [best [[Hbest_candidate Hbest_upper] Hbest_eq]].
    exists best. split.
    + split.
      * unfold ChoirLeftCandidate in *.
        destruct Hbest_candidate as
          [Hone | [k [Hk [Hheight_k Hcandidate]]]].
        -- left. exact Hone.
        -- right. exists k. split; [lia |].
           split; [exact Hheight_k | exact Hcandidate].
      * intros candidate Hcandidate.
        unfold ChoirLeftCandidate in Hcandidate.
        destruct Hcandidate as
          [Hone | [k [Hk [Hheight_k Hcandidate]]]].
        -- apply Hbest_upper. left. exact Hone.
        -- destruct (Z.eq_dec k j) as [-> | Hkj].
           ++ subst candidate. rewrite Hbest_eq. exact Hdominated.
           ++ apply Hbest_upper. right. exists k. split; [lia |].
              split; [exact Hheight_k | exact Hcandidate].
    + exact Hbest_eq.
  - exact Hbounds.
Qed.

Lemma choir_left_progress_complete__left_dp_transitions :
  forall heights dp peak,
    0 <= peak < Zlength heights ->
    Zlength dp = Zlength heights ->
    ChoirLeftInnerProgress heights dp peak 0 ->
    ChoirDPLeftPrefix heights dp (peak + 1).
Proof.
  intros heights dp peak Hdomain Hsize Hprogress.
  rewrite ChoirLeftInnerProgress_view in Hprogress by (try rewrite Zlength_replace_Znth; lia).
  destruct Hprogress as
    [Hpeak [Hscan [Hlen [Hprefix [Hsuffix
      [Hcandidate_max Hcurrent_bounds]]]]]].
  assert (Hvalid_singleton :
    forall i,
      0 <= i < Zlength heights ->
      ChoirValidIncreasingEndingAt heights i (i :: nil)).
  {
    intros i Hi.
    unfold ChoirValidIncreasingEndingAt.
    split; [exact Hi |].
    split.
    - constructor; [lia | constructor].
    - split.
      + apply mono_inc_single.
      + split.
        * unfold ChoirStrictlyIncreasingValues.
          intros p q [Hp [Hpq Hq]].
          rewrite Zlength_cons, Zlength_nil in Hq. lia.
        * exists nil. reflexivity.
  }
  assert (Hvalid_extend :
    forall k i idxs,
      ChoirValidIncreasingEndingAt heights k idxs ->
      0 <= i < Zlength heights ->
      k < i ->
      Znth k heights 0 < Znth i heights 0 ->
      ChoirValidIncreasingEndingAt heights i (idxs ++ i :: nil) /\
      Zlength (idxs ++ i :: nil) = Zlength idxs + 1).
  {
    intros k i idxs Hending Hi Hki Hvalues_ki.
    unfold ChoirValidIncreasingEndingAt in Hending.
    destruct Hending as
      [Hk [Hall [Hmono [Hvalues [prefix Hidxs]]]]].
    assert (Hlen_pos : 0 < Zlength idxs).
    {
      rewrite Hidxs, Zlength_app_cons.
      pose proof (Zlength_nonneg prefix). lia.
    }
    assert (Hlast : Znth (Zlength idxs - 1) idxs 0 = k).
    {
      rewrite Hidxs, Zlength_app_cons.
      replace (Zlength prefix + 1 - 1) with (Zlength prefix) by lia.
      rewrite app_Znth2 by lia.
      replace (Zlength prefix - Zlength prefix) with 0 by lia.
      reflexivity.
    }
    split.
    - unfold ChoirValidIncreasingEndingAt.
      split; [exact Hi |].
      split.
      + apply Forall_app. split.
        * eapply Forall_impl with
            (P := fun x => 0 <= x <= k).
          -- intros x Hx. lia.
          -- exact Hall.
        * constructor; [lia | constructor].
      + split.
        * unfold mono_inc in *.
          intros p q Hp Hpq Hq.
          rewrite Zlength_app_cons in Hq.
          destruct (Z_lt_ge_dec q (Zlength idxs))
            as [Hq_old | Hq_last].
          -- rewrite !app_Znth1 by lia.
             apply Hmono; lia.
          -- assert (q = Zlength idxs) by lia. subst q.
             rewrite
               (app_Znth2 0 idxs (i :: nil) (Zlength idxs))
               by lia.
             replace (Zlength idxs - Zlength idxs) with 0 by lia.
             rewrite Znth0_cons.
             rewrite app_Znth1 by lia.
             pose proof
               ((proj1 (Forall_Znth
                 (fun x => 0 <= x <= k) 0 idxs))
                 Hall p ltac:(lia)) as Hp_bound.
             destruct Hp_bound as [_ Hp_k].
             lia.
        * split.
          -- unfold ChoirStrictlyIncreasingValues in *.
             intros p q [Hp [Hpq Hq]].
             rewrite Zlength_app_cons in Hq.
             destruct (Z_lt_ge_dec q (Zlength idxs))
               as [Hq_old | Hq_last].
             ++ rewrite !app_Znth1 by lia.
                apply Hvalues. lia.
             ++ assert (q = Zlength idxs) by lia. subst q.
                rewrite
                  (app_Znth2 0 idxs (i :: nil) (Zlength idxs))
                  by lia.
                replace (Zlength idxs - Zlength idxs) with 0 by lia.
                rewrite Znth0_cons.
                rewrite app_Znth1 by lia.
                destruct (Z.eq_dec p (Zlength idxs - 1))
                  as [Hp_last | Hp_old].
                ** subst p. rewrite Hlast. exact Hvalues_ki.
                ** pose proof
                     (Hvalues p (Zlength idxs - 1)
                       ltac:(lia)) as Hp_to_last.
                   rewrite Hlast in Hp_to_last. lia.
          -- exists idxs. reflexivity.
    - rewrite Zlength_app_cons. reflexivity.
  }
  assert (Hvalid_split :
    forall i idxs,
      ChoirValidIncreasingEndingAt heights i idxs ->
      idxs = i :: nil \/
      exists prefix k,
        idxs = prefix ++ i :: nil /\
        ChoirValidIncreasingEndingAt heights k prefix /\
        k < i /\
        Znth k heights 0 < Znth i heights 0 /\
        Zlength idxs = Zlength prefix + 1).
  {
    intros i idxs Hending.
    unfold ChoirValidIncreasingEndingAt in Hending.
    destruct Hending as
      [Hi [Hall [Hmono [Hvalues [before Hidxs]]]]].
    destruct before as [| a rest].
    - left. simpl in Hidxs. exact Hidxs.
    - assert (Hnonempty : a :: rest <> nil) by discriminate.
      destruct (exists_last Hnonempty) as [before0 [k Hbefore]].
      assert (Hlen_pos : 0 < Zlength (a :: rest)).
      {
        rewrite Hbefore, Zlength_app_cons.
        pose proof (Zlength_nonneg before0). lia.
      }
      assert (Hlast :
        Znth (Zlength (a :: rest) - 1) (a :: rest) 0 = k).
      {
        rewrite Hbefore, Zlength_app_cons.
        replace (Zlength before0 + 1 - 1) with
          (Zlength before0) by lia.
        rewrite app_Znth2 by lia.
        replace (Zlength before0 - Zlength before0) with 0 by lia.
        reflexivity.
      }
      rewrite Hidxs in Hall, Hmono, Hvalues.
      apply Forall_app in Hall as [Hall_before Hall_i].
      assert (Hk_bound : 0 <= k <= i).
      {
        pose proof
          ((proj1 (Forall_Znth
            (fun x => 0 <= x <= i) 0 (a :: rest)))
            Hall_before (Zlength (a :: rest) - 1)
            ltac:(lia)) as Hbound.
        rewrite Hlast in Hbound. exact Hbound.
      }
      assert (Hki : k < i).
      {
        unfold mono_inc in Hmono.
        pose proof
          (Hmono (Zlength (a :: rest) - 1)
            (Zlength (a :: rest))
            ltac:(lia) ltac:(lia)
            ltac:(rewrite Zlength_app_cons; lia)) as Hord.
        rewrite app_Znth1 in Hord by lia.
        rewrite app_Znth2 in Hord by lia.
        replace (Zlength (a :: rest) - Zlength (a :: rest))
          with 0 in Hord by lia.
        rewrite Znth0_cons in Hord.
        rewrite Hlast in Hord. exact Hord.
      }
      assert (Hvalues_ki :
        Znth k heights 0 < Znth i heights 0).
      {
        unfold ChoirStrictlyIncreasingValues in Hvalues.
        pose proof
          (Hvalues (Zlength (a :: rest) - 1)
            (Zlength (a :: rest))
            ltac:(rewrite Zlength_app_cons; lia)) as Hord.
        rewrite app_Znth1 in Hord by lia.
        rewrite app_Znth2 in Hord by lia.
        replace (Zlength (a :: rest) - Zlength (a :: rest))
          with 0 in Hord by lia.
        rewrite Znth0_cons in Hord.
        rewrite Hlast in Hord. exact Hord.
      }
      right. exists (a :: rest), k.
      split; [exact Hidxs |].
      split.
      + unfold ChoirValidIncreasingEndingAt.
        split; [lia |].
        split.
        * apply (proj2
            (Forall_Znth
              (fun x => 0 <= x <= k) 0 (a :: rest))).
          intros p Hp.
          pose proof
            ((proj1 (Forall_Znth
              (fun x => 0 <= x <= i) 0 (a :: rest)))
              Hall_before p Hp) as Hp_bound.
          destruct Hp_bound as [Hp_nonneg Hp_before_i].
          destruct (Z.eq_dec p (Zlength (a :: rest) - 1))
            as [Hp_last | Hp_old].
          -- subst p. rewrite Hlast. lia.
          -- assert (p < Zlength (a :: rest) - 1) by lia.
             unfold mono_inc in Hmono.
             pose proof
               (Hmono p (Zlength (a :: rest) - 1)
                 ltac:(lia) ltac:(lia)
                 ltac:(rewrite Zlength_app_cons; lia)) as Hp_to_last.
             rewrite !app_Znth1 in Hp_to_last by lia.
             rewrite Hlast in Hp_to_last.
             split; [exact Hp_nonneg | lia].
        * split.
          -- unfold mono_inc in *.
             intros p q Hp Hpq Hq.
             specialize (Hmono p q Hp Hpq
               ltac:(rewrite Zlength_app_cons; lia)).
             rewrite !app_Znth1 in Hmono by lia.
             exact Hmono.
          -- split.
             ++ unfold ChoirStrictlyIncreasingValues in *.
                intros p q Hpq.
                specialize (Hvalues p q
                  ltac:(rewrite Zlength_app_cons; lia)).
                rewrite !app_Znth1 in Hvalues by lia.
                exact Hvalues.
             ++ exists before0. exact Hbefore.
      + split; [exact Hki |].
        split; [exact Hvalues_ki |].
        rewrite Hidxs, Zlength_app_cons. reflexivity.
  }
  assert (Hcandidate_to_valid :
    forall candidate,
      ChoirLeftCandidate heights dp peak 0 candidate ->
      exists idxs,
        ChoirValidIncreasingEndingAt heights peak idxs /\
        Zlength idxs = candidate).
  {
    intros candidate Hcandidate.
    unfold ChoirLeftCandidate in Hcandidate.
    destruct Hcandidate as
      [Hone | [k [Hk [Hvalues Hcandidate]]]].
    - subst candidate. exists (peak :: nil). split.
      + apply Hvalid_singleton. exact Hpeak.
      + rewrite Zlength_cons, Zlength_nil. lia.
    - specialize (Hprefix k Hk) as [Hending_k Hbounds_k].
      unfold ChoirLeftLength,
        MaxMin.max_value_of_subset, MaxMin.max_object_of_subset
        in Hending_k.
      destruct Hending_k as
        [idxs [[Hvalid_k Hupper_k] Hidxs_len]].
      destruct
        (Hvalid_extend k peak idxs Hvalid_k Hpeak
          ltac:(lia) Hvalues)
        as [Hvalid_peak Hlen_snoc].
      exists (idxs ++ peak :: nil). split; [exact Hvalid_peak |].
      lia.
  }
  assert (Hvalid_to_candidate_bound :
    forall idxs,
      ChoirValidIncreasingEndingAt heights peak idxs ->
      exists candidate,
        ChoirLeftCandidate heights dp peak 0 candidate /\
        Zlength idxs <= candidate).
  {
    intros idxs Hvalid.
    destruct (Hvalid_split peak idxs Hvalid)
      as [Hsingle |
          [prefix [k
            [Hidxs [Hvalid_k [Hki [Hvalues Hidxs_len]]]]]]].
    - exists 1. split.
      + left. reflexivity.
      + rewrite Hsingle, Zlength_cons, Zlength_nil. lia.
    - pose proof Hvalid_k as Hvalid_k_bounds.
      unfold ChoirValidIncreasingEndingAt in Hvalid_k_bounds.
      destruct Hvalid_k_bounds as [Hk_in_heights _].
      assert (Hk_nonneg : 0 <= k) by lia.
      specialize (Hprefix k (conj Hk_nonneg Hki))
        as [Hending_k Hbounds_k].
      unfold ChoirLeftLength,
        MaxMin.max_value_of_subset, MaxMin.max_object_of_subset
        in Hending_k.
      destruct Hending_k as
        [best_idxs [[Hbest_valid Hbest_upper] Hbest_len]].
      specialize (Hbest_upper prefix Hvalid_k).
      exists (Znth k dp 0 + 1). split.
      + right. exists k. split; [lia |].
        split; [exact Hvalues | reflexivity].
      + lia.
  }
  assert (Hending_peak :
    ChoirLeftLength heights peak (Znth peak dp 0)).
  {
    unfold ChoirLeftLength,
      MaxMin.max_value_of_subset, MaxMin.max_object_of_subset in *.
    destruct Hcandidate_max as
      [best_candidate [[Hbest_candidate Hbest_upper] Hbest_eq]].
    destruct (Hcandidate_to_valid best_candidate Hbest_candidate)
      as [best_idxs [Hbest_valid Hbest_len]].
    exists best_idxs. split.
    - split; [exact Hbest_valid |].
      intros idxs Hvalid.
      destruct (Hvalid_to_candidate_bound idxs Hvalid)
        as [candidate [Hcandidate Hlen_bound]].
      specialize (Hbest_upper candidate Hcandidate).
      lia.
    - lia.
  }
  rewrite ChoirDPLeftPrefix_view by (try rewrite Zlength_replace_Znth; lia).
  split; [lia |].
  split; [exact Hlen |].
  split.
  - intros k Hk.
    destruct (Z_lt_ge_dec k peak) as [Hk_old | Hk_last].
    + apply Hprefix. lia.
    + assert (k = peak) by lia. subst k.
      split; [exact Hending_peak | exact Hcurrent_bounds].
  - intros k Hk.
    apply Hsuffix. lia.
Qed.

Lemma choir_right_suffix_from_ones__phase_bridges :
  forall heights dp,
    Zlength dp = Zlength heights ->
    Forall (eq 1) dp ->
    ChoirDPRightSuffix heights dp (Zlength heights).
Proof.
  intros heights dp Hsize Hones. split.
  - intros k Hk. lia.
  - rewrite <- Hsize, sublist_self by reflexivity. exact Hones.
Qed.

Lemma choir_right_inner_progress_base__phase_bridges :
  forall heights dp peak,
    0 <= peak < Zlength heights ->
    Zlength dp = Zlength heights ->
    0 <= peak ->
    ChoirDPRightSuffix heights dp (peak + 1) ->
    ChoirRightInnerProgress heights dp peak (peak + 1).
Proof.
  intros heights dp peak Hdomain Hsize Hpeak Hsuffix.
  rewrite ChoirDPRightSuffix_view in Hsuffix by lia.
  destruct Hsuffix as [Hrange [Hdp_len [Hcomputed Hones]]].
  assert (Hpeak_one : Znth peak dp 0 = 1).
  {
    apply Hones.
    lia.
  }
  rewrite ChoirRightInnerProgress_view by (try rewrite Zlength_replace_Znth; lia).
  split.
  - split; lia.
  - split.
    + split; lia.
    + split.
      * exact Hdp_len.
      * split.
        -- intros k Hk.
           apply Hcomputed.
           lia.
        -- split.
           ++ intros k Hk.
              apply Hones.
              lia.
           ++ split.
              ** rewrite Hpeak_one.
                 apply
                   (@max_1 Z Z.le Zle_TotalOrder Z 1
                      (fun candidate =>
                         ChoirRightCandidate
                           heights dp peak (peak + 1) candidate)
                      (fun candidate => candidate)).
                 intros candidate.
                 unfold ChoirRightCandidate.
                 split.
                 --- intros [Hcandidate | [k [Hk _]]].
                     ++++ lia.
                     ++++ exfalso.
                          lia.
                 --- intros Hcandidate.
                     left.
                     lia.
              ** split.
                 --- lia.
                 --- rewrite Hpeak_one.
                     lia.
Qed.

Lemma choir_right_progress_step_update__right_dp_transitions :
  forall heights dp_right peak scanned,
    0 <= peak < Zlength heights ->
    Zlength dp_right = Zlength heights ->
    peak + 1 <= scanned <= Zlength heights ->
    ChoirRightInnerProgress heights dp_right peak scanned ->
    scanned < Zlength heights ->
    Znth scanned heights 0 < Znth peak heights 0 ->
    Znth peak dp_right 0 < Znth scanned dp_right 0 + 1 ->
    ChoirRightInnerProgress heights
      (replace_Znth peak (Znth scanned dp_right 0 + 1) dp_right)
      peak (scanned + 1).
Proof.
  intros heights dp_right peak scanned
    Hdomain Hsize Hscandomain Hprogress Hscanned Hheight Himproves.
  rewrite ChoirRightInnerProgress_view in * by (try rewrite Zlength_replace_Znth; lia).
  destruct Hprogress as
    [Hpeak [Hscan [Hlen [Hsuffix [Hones [Hmaximum Hcurrent_bounds]]]]]].
  assert (Hpeak_dp : 0 <= peak < Zlength dp_right)
    by (rewrite Hlen; lia).
  assert (Hscanned_dp : 0 <= scanned < Zlength dp_right)
    by (rewrite Hlen; lia).
  pose proof (Hsuffix scanned ltac:(lia))
    as [Hright_scanned Hscanned_bounds].
  split; [exact Hpeak |].
  split; [lia |].
  split.
  - rewrite Zlength_replace_Znth. exact Hlen.
  - split.
    + intros k Hk.
      rewrite Znth_replace_Znth_Diff by lia.
      apply Hsuffix. exact Hk.
    + split.
      * intros k Hk.
        rewrite Znth_replace_Znth_Diff by lia.
        apply Hones. exact Hk.
      * split.
        -- unfold MaxMin.max_value_of_subset,
             MaxMin.max_object_of_subset in *.
           destruct Hmaximum as
             [old_best [[Hold_candidate Hold_upper] Hold_eq]].
           exists (Znth scanned dp_right 0 + 1).
           split.
           ++ split.
              ** right. exists scanned. repeat split; try lia.
                 rewrite Znth_replace_Znth_Diff by lia.
                 reflexivity.
              ** intros candidate Hcandidate.
                 unfold ChoirRightCandidate in Hcandidate.
                 destruct Hcandidate as
                   [Hone | [k [Hk [Hheight_k Hcandidate]]]].
                 --- subst candidate. lia.
                 --- rewrite Znth_replace_Znth_Diff in Hcandidate by lia.
                     destruct (Z.eq_dec k scanned) as [-> | Hneq].
                     +++ lia.
                     +++ assert (Hk_old : peak < k < scanned) by lia.
                         specialize (Hold_upper (Znth k dp_right 0 + 1)).
                         assert (Hold_k :
                           ChoirRightCandidate heights dp_right
                             peak scanned (Znth k dp_right 0 + 1)).
                         { right. exists k. split; [exact Hk_old |].
                           split; [exact Hheight_k | reflexivity]. }
                         specialize (Hold_upper Hold_k).
                         simpl in Hold_upper. lia.
           ++ rewrite Znth_replace_Znth_Same by exact Hpeak_dp.
              reflexivity.
        -- rewrite Znth_replace_Znth_Same by exact Hpeak_dp.
           lia.
Qed.

Lemma choir_right_progress_step_ineligible__right_dp_transitions :
  forall heights dp_right peak scanned,
    0 <= peak < Zlength heights ->
    Zlength dp_right = Zlength heights ->
    peak + 1 <= scanned <= Zlength heights ->
    ChoirRightInnerProgress heights dp_right peak scanned ->
    scanned < Zlength heights ->
    Znth peak heights 0 <= Znth scanned heights 0 ->
    ChoirRightInnerProgress heights dp_right peak (scanned + 1).
Proof.
  intros heights dp_right peak scanned
    Hdomain Hsize Hscandomain Hprogress Hscanned Hheight.
  rewrite ChoirRightInnerProgress_view in * by (try rewrite Zlength_replace_Znth; lia).
  destruct Hprogress as
    [Hpeak [Hscan [Hlen [Hsuffix [Hones [Hmaximum Hcurrent_bounds]]]]]].
  split; [exact Hpeak |].
  split; [lia |].
  split; [exact Hlen |].
  split; [exact Hsuffix |].
  split; [exact Hones |].
  split.
  - unfold MaxMin.max_value_of_subset,
      MaxMin.max_object_of_subset in *.
    destruct Hmaximum as
      [best [[Hbest_candidate Hbest_upper] Hbest_eq]].
    exists best. split.
    + split.
      * unfold ChoirRightCandidate in *.
        destruct Hbest_candidate as
          [Hone | [k [Hk [Hheight_k Hcandidate]]]].
        -- left. exact Hone.
        -- right. exists k. split; [lia |].
           split; [exact Hheight_k | exact Hcandidate].
      * intros candidate Hcandidate.
        apply Hbest_upper.
        unfold ChoirRightCandidate in *.
        destruct Hcandidate as
          [Hone | [k [Hk [Hheight_k Hcandidate]]]].
        -- left. exact Hone.
        -- destruct (Z.eq_dec k scanned) as [-> | Hneq].
           ++ lia.
           ++ right. exists k. split; [lia |].
              split; [exact Hheight_k | exact Hcandidate].
    + exact Hbest_eq.
  - exact Hcurrent_bounds.
Qed.

Lemma choir_right_progress_step_dominated__right_dp_transitions :
  forall heights dp_right peak scanned,
    0 <= peak < Zlength heights ->
    Zlength dp_right = Zlength heights ->
    peak + 1 <= scanned <= Zlength heights ->
    ChoirRightInnerProgress heights dp_right peak scanned ->
    scanned < Zlength heights ->
    Znth scanned heights 0 < Znth peak heights 0 ->
    Znth scanned dp_right 0 + 1 <= Znth peak dp_right 0 ->
    ChoirRightInnerProgress heights dp_right peak (scanned + 1).
Proof.
  intros heights dp_right peak scanned
    Hdomain Hsize Hscandomain Hprogress Hscanned Hheight Hdominated.
  rewrite ChoirRightInnerProgress_view in * by (try rewrite Zlength_replace_Znth; lia).
  destruct Hprogress as
    [Hpeak [Hscan [Hlen [Hsuffix [Hones [Hmaximum Hcurrent_bounds]]]]]].
  split; [exact Hpeak |].
  split; [lia |].
  split; [exact Hlen |].
  split; [exact Hsuffix |].
  split; [exact Hones |].
  split.
  - unfold MaxMin.max_value_of_subset,
      MaxMin.max_object_of_subset in *.
    destruct Hmaximum as
      [best [[Hbest_candidate Hbest_upper] Hbest_eq]].
    exists best. split.
    + split.
      * unfold ChoirRightCandidate in *.
        destruct Hbest_candidate as
          [Hone | [k [Hk [Hheight_k Hcandidate]]]].
        -- left. exact Hone.
        -- right. exists k. split; [lia |].
           split; [exact Hheight_k | exact Hcandidate].
      * intros candidate Hcandidate.
        unfold ChoirRightCandidate in Hcandidate.
        destruct Hcandidate as
          [Hone | [k [Hk [Hheight_k Hcandidate]]]].
        -- apply Hbest_upper. left. exact Hone.
        -- destruct (Z.eq_dec k scanned) as [-> | Hneq].
           ++ subst candidate. lia.
           ++ apply Hbest_upper. right. exists k.
              split; [lia |].
              split; [exact Hheight_k | exact Hcandidate].
    + exact Hbest_eq.
  - exact Hcurrent_bounds.
Qed.

Lemma choir_valid_decreasing_starting_singleton__right_dp_transitions :
  forall heights peak,
    0 <= peak < Zlength heights ->
    ChoirValidDecreasingStartingAt heights peak (peak :: nil).
Proof.
  intros heights peak Hpeak.
  unfold ChoirValidDecreasingStartingAt.
  split; [exact Hpeak |].
  split.
  - constructor; [lia | constructor].
  - split.
    + apply mono_inc_single.
    + split.
      * unfold ChoirStrictlyDecreasingValues.
        intros p q [Hp [Hpq Hq]].
        rewrite Zlength_cons, Zlength_nil in Hq. lia.
      * exists nil. reflexivity.
Qed.

Lemma choir_valid_decreasing_starting_prepend__right_dp_transitions :
  forall heights peak k indices,
    ChoirValidDecreasingStartingAt heights k indices ->
    0 <= peak < Zlength heights ->
    peak < k ->
    Znth k heights 0 < Znth peak heights 0 ->
    ChoirValidDecreasingStartingAt heights peak (peak :: indices) /\
    Zlength (peak :: indices) = Zlength indices + 1.
Proof.
  intros heights peak k indices Hvalid Hpeak Hpeak_k Hheight.
  unfold ChoirValidDecreasingStartingAt in Hvalid.
  destruct Hvalid as [Hk [Hall [Hmono [Hvalues [suffix Hindices]]]]].
  assert (Hhead : Znth 0 indices 0 = k).
  { rewrite Hindices. reflexivity. }
  split.
  - unfold ChoirValidDecreasingStartingAt.
    split; [exact Hpeak |].
    split.
    + constructor.
      * lia.
      * eapply Forall_impl
          with (P := fun idx => k <= idx < Zlength heights);
          [| exact Hall].
        intros x Hx. lia.
    + split.
      * apply (proj2 (mono_inc_cons peak indices)).
        split; [| exact Hmono].
        eapply Forall_impl
          with (P := fun idx => k <= idx < Zlength heights);
          [| exact Hall].
        intros x Hx. lia.
      * split.
        -- unfold ChoirStrictlyDecreasingValues in *.
           intros p q [Hp [Hpq Hq]].
           rewrite Zlength_cons in Hq.
           destruct (Z.eq_dec p 0) as [-> | Hp0].
           ++ rewrite Znth0_cons.
              rewrite Znth_cons by lia.
              destruct (Z.eq_dec q 1) as [-> | Hq1].
              ** replace (1 - 1) with 0 by lia.
                 rewrite Hhead. exact Hheight.
              ** pose proof
                   (Hvalues 0 (q - 1) ltac:(lia)) as Htail.
                 rewrite Hhead in Htail. lia.
           ++ rewrite !Znth_cons by lia.
              apply Hvalues. lia.
        -- exists indices. reflexivity.
  - rewrite Zlength_cons. lia.
Qed.

Lemma choir_valid_decreasing_starting_split__right_dp_transitions :
  forall heights peak indices,
    ChoirValidDecreasingStartingAt heights peak indices ->
    indices = peak :: nil \/
    exists tail k,
      indices = peak :: tail /\
      ChoirValidDecreasingStartingAt heights k tail /\
      peak < k /\
      Znth k heights 0 < Znth peak heights 0 /\
      Zlength indices = Zlength tail + 1.
Proof.
  intros heights peak indices Hvalid.
  unfold ChoirValidDecreasingStartingAt in Hvalid.
  destruct Hvalid as
    [Hpeak [Hall [Hmono [Hvalues [suffix Hindices]]]]].
  subst indices.
  destruct suffix as [| k rest].
  - left. reflexivity.
  - right. exists (k :: rest), k.
    assert (Hall_tail :
      Forall (fun idx => peak <= idx < Zlength heights) (k :: rest)).
    { inversion Hall; assumption. }
    assert (Hmono_parts :
      Forall (fun y => peak < y) (k :: rest) /\ mono_inc (k :: rest)).
    { apply (proj1 (mono_inc_cons peak (k :: rest))).
      exact Hmono. }
    destruct Hmono_parts as [Hpeak_less Hmono_tail].
    assert (Hmono_tail_parts :
      Forall (fun y => k < y) rest /\ mono_inc rest).
    { apply (proj1 (mono_inc_cons k rest)).
      exact Hmono_tail. }
    destruct Hmono_tail_parts as [Hk_less Hmono_rest].
    assert (Hpeak_k : peak < k).
    { inversion Hpeak_less; assumption. }
    assert (Hk_bounds : 0 <= k < Zlength heights).
    { inversion Hall_tail. lia. }
    assert (Hheight : Znth k heights 0 < Znth peak heights 0).
    { specialize (Hvalues 0 1).
      rewrite !Znth0_cons in Hvalues.
      rewrite Znth_cons in Hvalues by lia.
      replace (1 - 1) with 0 in Hvalues by lia.
      rewrite Znth0_cons in Hvalues.
      apply Hvalues.
      rewrite !Zlength_cons. pose proof (Zlength_nonneg rest). lia. }
    split; [reflexivity |].
    split.
    + unfold ChoirValidDecreasingStartingAt.
      split; [exact Hk_bounds |].
      split.
      * constructor.
        -- lia.
        -- apply Forall_forall.
           intros x Hin.
           rewrite Forall_forall in Hk_less.
           specialize (Hk_less x Hin).
           inversion Hall_tail as [| ? ? Hk_old Hall_rest]; subst.
           rewrite Forall_forall in Hall_rest.
           specialize (Hall_rest x Hin).
           lia.
      * split; [exact Hmono_tail |].
        split.
        -- unfold ChoirStrictlyDecreasingValues in *.
           intros p q Hpq.
           destruct Hpq as [Hp [Hpq Hqlen]].
           pose proof
             (Hvalues (p + 1) (q + 1)
               ltac:(rewrite Zlength_cons; lia)) as Hshift.
           replace (Znth (p + 1) (peak :: k :: rest) 0)
             with (Znth p (k :: rest) 0) in Hshift.
           2: { rewrite (Znth_cons 0 (p + 1) peak (k :: rest)) by lia.
                replace (p + 1 - 1) with p by lia.
                reflexivity. }
           replace (Znth (q + 1) (peak :: k :: rest) 0)
             with (Znth q (k :: rest) 0) in Hshift.
           2: { rewrite (Znth_cons 0 (q + 1) peak (k :: rest)) by lia.
                replace (q + 1 - 1) with q by lia.
                reflexivity. }
           exact Hshift.
        -- exists rest. reflexivity.
    + split; [exact Hpeak_k |].
      split; [exact Hheight |].
      rewrite Zlength_cons. lia.
Qed.

Lemma choir_right_progress_complete__right_dp_transitions :
  forall heights dp_right peak,
    0 <= peak < Zlength heights ->
    Zlength dp_right = Zlength heights ->
    ChoirRightInnerProgress heights dp_right peak (Zlength heights) ->
    ChoirDPRightSuffix heights dp_right peak.
Proof.
  intros heights dp_right peak Hdomain Hsize Hprogress.
  rewrite ChoirRightInnerProgress_view in Hprogress by (try rewrite Zlength_replace_Znth; lia).
  destruct Hprogress as
    [Hpeak [Hscan [Hlen [Hsuffix [Hones
      [Hcandidate_max Hcurrent_bounds]]]]]].
  assert (Hcandidate_to_valid :
    forall candidate,
      ChoirRightCandidate heights dp_right peak (Zlength heights) candidate ->
      exists indices,
        ChoirValidDecreasingStartingAt heights peak indices /\
        Zlength indices = candidate).
  {
    intros candidate Hcandidate.
    unfold ChoirRightCandidate in Hcandidate.
    destruct Hcandidate as
      [Hone | [k [Hk [Hheight Hcandidate]]]].
    - subst candidate. exists (peak :: nil). split.
      + apply choir_valid_decreasing_starting_singleton__right_dp_transitions.
        exact Hpeak.
      + rewrite Zlength_cons, Zlength_nil. lia.
    - specialize (Hsuffix k Hk) as [Hright_k Hbounds_k].
      unfold ChoirRightLength,
        MaxMin.max_value_of_subset,
        MaxMin.max_object_of_subset in Hright_k.
      destruct Hright_k as
        [indices [[Hvalid_k Hupper_k] Hindices_len]].
      destruct
        (choir_valid_decreasing_starting_prepend__right_dp_transitions
          heights peak k indices Hvalid_k Hpeak ltac:(lia) Hheight)
        as [Hvalid_peak Hlen_cons].
      exists (peak :: indices). split; [exact Hvalid_peak |].
      lia.
  }
  assert (Hvalid_to_candidate_bound :
    forall indices,
      ChoirValidDecreasingStartingAt heights peak indices ->
      exists candidate,
        ChoirRightCandidate heights dp_right
          peak (Zlength heights) candidate /\
        Zlength indices <= candidate).
  {
    intros indices Hvalid.
    destruct
      (choir_valid_decreasing_starting_split__right_dp_transitions
        heights peak indices Hvalid)
      as [Hsingle |
          [tail [k [Hindices [Hvalid_k
            [Hpeak_k [Hheight Hindices_len]]]]]]].
    - exists 1. split.
      + left. reflexivity.
      + rewrite Hsingle, Zlength_cons, Zlength_nil. lia.
    - pose proof Hvalid_k as Hvalid_k_bounds.
      unfold ChoirValidDecreasingStartingAt in Hvalid_k_bounds.
      destruct Hvalid_k_bounds as [Hk_in_heights Hvalid_k_rest].
      specialize (Hsuffix k (conj Hpeak_k (proj2 Hk_in_heights)))
        as [Hright_k Hbounds_k].
      unfold ChoirRightLength,
        MaxMin.max_value_of_subset,
        MaxMin.max_object_of_subset in Hright_k.
      destruct Hright_k as
        [best_indices [[Hbest_valid Hbest_upper] Hbest_len]].
      specialize (Hbest_upper tail Hvalid_k).
      exists (Znth k dp_right 0 + 1). split.
      + right. exists k. split.
        * exact (conj Hpeak_k (proj2 Hk_in_heights)).
        * split; [exact Hheight | reflexivity].
      + lia.
  }
  assert (Hright_peak :
    ChoirRightLength heights peak (Znth peak dp_right 0)).
  {
    unfold ChoirRightLength,
      MaxMin.max_value_of_subset,
      MaxMin.max_object_of_subset in *.
    destruct Hcandidate_max as
      [best_candidate [[Hbest_candidate Hbest_upper] Hbest_eq]].
    destruct (Hcandidate_to_valid best_candidate Hbest_candidate)
      as [best_indices [Hbest_valid Hbest_len]].
    exists best_indices. split.
    - split; [exact Hbest_valid |].
      intros indices Hvalid.
      destruct (Hvalid_to_candidate_bound indices Hvalid)
        as [candidate [Hcandidate Hlen_bound]].
      specialize (Hbest_upper candidate Hcandidate).
      lia.
    - lia.
  }
  rewrite ChoirDPRightSuffix_view by (try rewrite Zlength_replace_Znth; lia).
  split; [lia |].
  split; [exact Hlen |].
  split.
  - intros k Hk.
    destruct (Z_lt_ge_dec peak k) as [Hk_later | Hk_peak].
    + apply Hsuffix. lia.
    + assert (k = peak) by lia. subst k.
      split; [exact Hright_peak | exact Hcurrent_bounds].
  - exact Hones.
Qed.

Lemma choir_peak_length_unique__best_prefix_fold :
  forall heights peak first second,
    ChoirPeakLength heights peak first ->
    ChoirPeakLength heights peak second ->
    first = second.
Proof.
  intros heights peak first second Hfirst Hsecond.
  unfold ChoirPeakLength in *.
  destruct Hfirst as
      [left_first [right_first [Hleft_first [Hright_first Hfirst]]]].
  destruct Hsecond as
      [left_second [right_second [Hleft_second [Hright_second Hsecond]]]].
  unfold ChoirLeftLength in Hleft_first, Hleft_second.
  unfold ChoirRightLength in Hright_first, Hright_second.
  unfold max_value_of_subset, max_object_of_subset
    in Hleft_first, Hleft_second, Hright_first, Hright_second.
  destruct Hleft_first as
      [left_indices_first
        [[Hleft_indices_first Hleft_upper_first] Hleft_value_first]].
  destruct Hleft_second as
      [left_indices_second
        [[Hleft_indices_second Hleft_upper_second] Hleft_value_second]].
  assert (left_first = left_second).
  { specialize
      (Hleft_upper_first left_indices_second Hleft_indices_second).
    specialize
      (Hleft_upper_second left_indices_first Hleft_indices_first).
    lia. }
  destruct Hright_first as
      [right_indices_first
        [[Hright_indices_first Hright_upper_first] Hright_value_first]].
  destruct Hright_second as
      [right_indices_second
        [[Hright_indices_second Hright_upper_second] Hright_value_second]].
  assert (right_first = right_second).
  { specialize
      (Hright_upper_first right_indices_second Hright_indices_second).
    specialize
      (Hright_upper_second right_indices_first Hright_indices_first).
    lia. }
  lia.
Qed.

Lemma choir_peak_length_from_dp__best_prefix_fold :
  forall heights dp_left dp_right peak,
    ChoirDPLeftPrefix heights dp_left (Zlength heights) ->
    ChoirDPRightSuffix heights dp_right 0 ->
    0 <= peak < Zlength heights ->
    ChoirPeakLength heights peak
      (Znth peak dp_left 0 + Znth peak dp_right 0 - 1) /\
    1 <= Znth peak dp_left 0 + Znth peak dp_right 0 - 1
      <= Zlength heights.
Proof.
  intros heights dp_left dp_right peak [Hleft _] [Hright _] Hpeak.
  specialize (Hleft peak Hpeak).
  specialize (Hright peak Hpeak).
  pose proof (choir_left_length_bounds _ _ _ Hleft).
  pose proof (choir_right_length_bounds _ _ _ Hright).
  split.
  - exists (Znth peak dp_left 0), (Znth peak dp_right 0).
    repeat split; assumption || reflexivity.
  - lia.
Qed.

Lemma choir_best_prefix_step_take__best_prefix_fold :
  forall heights k old new,
    ChoirBestPrefix heights k old ->
    0 <= k < Zlength heights ->
    ChoirPeakLength heights k new ->
    old <= new ->
    ChoirBestPrefix heights (k + 1) new.
Proof.
  intros heights k old new Hbest Hk Hpeak Hold_new.
  unfold ChoirBestPrefix in *.
  right.
  split; [lia |].
  unfold max_value_of_subset, max_object_of_subset in *.
  destruct Hbest as [[Hk_zero Hold_zero] | [Hk_positive Hmaximum]].
  - subst k old.
    exists new.
    split.
    + split.
      * exists 0.
        split; [lia | exact Hpeak].
      * intros candidate
          [candidate_peak [[Hcandidate_lower Hcandidate_upper]
            Hcandidate_peak]].
        assert (candidate_peak = 0) by lia.
        subst candidate_peak.
        pose proof
          (choir_peak_length_unique__best_prefix_fold
             heights 0 candidate new Hcandidate_peak Hpeak).
        lia.
    + reflexivity.
  - destruct Hmaximum as
        [old_candidate [[Hold_member Hold_upper] Hold_candidate]].
    simpl in Hold_candidate.
    subst old_candidate.
    exists new.
    split.
    + split.
      * exists k.
        split; [lia | exact Hpeak].
      * intros candidate
          [candidate_peak [[Hcandidate_lower Hcandidate_upper]
            Hcandidate_peak]].
        destruct (Z_lt_ge_dec candidate_peak k) as
            [Hcandidate_old | Hcandidate_endpoint].
        -- specialize (Hold_upper candidate).
           assert (candidate <= old).
           { apply Hold_upper.
             exists candidate_peak.
             split; [lia | exact Hcandidate_peak]. }
           lia.
        -- assert (candidate_peak = k) by lia.
           subst candidate_peak.
           pose proof
             (choir_peak_length_unique__best_prefix_fold
                heights k candidate new Hcandidate_peak Hpeak).
           lia.
    + reflexivity.
Qed.

Lemma choir_best_prefix_step_keep__best_prefix_fold :
  forall heights k old new,
    ChoirBestPrefix heights k old ->
    0 <= k < Zlength heights ->
    ChoirPeakLength heights k new ->
    1 <= new ->
    new <= old ->
    ChoirBestPrefix heights (k + 1) old.
Proof.
  intros heights k old new Hbest Hk Hpeak Hnew_positive Hnew_old.
  unfold ChoirBestPrefix in *.
  right.
  split; [lia |].
  unfold max_value_of_subset, max_object_of_subset in *.
  destruct Hbest as [[Hk_zero Hold_zero] | [Hk_positive Hmaximum]].
  - lia.
  - destruct Hmaximum as
        [old_candidate [[Hold_member Hold_upper] Hold_candidate]].
    simpl in Hold_candidate.
    subst old_candidate.
    exists old.
    split.
    + split.
      * destruct Hold_member as
            [old_peak [[Hold_peak_lower Hold_peak_upper] Hold_peak]].
        exists old_peak.
        split; [lia | exact Hold_peak].
      * intros candidate
          [candidate_peak [[Hcandidate_lower Hcandidate_upper]
            Hcandidate_peak]].
        destruct (Z_lt_ge_dec candidate_peak k) as
            [Hcandidate_old | Hcandidate_endpoint].
        -- apply Hold_upper.
           exists candidate_peak.
           split; [lia | exact Hcandidate_peak].
        -- assert (candidate_peak = k) by lia.
           subst candidate_peak.
           pose proof
             (choir_peak_length_unique__best_prefix_fold
                heights k candidate new Hcandidate_peak Hpeak).
           lia.
    + reflexivity.
Qed.

Lemma choir_best_prefix_positive__best_prefix_fold :
  forall heights dp_left dp_right limit best,
    0 < limit ->
    limit <= Zlength heights ->
    ChoirDPLeftPrefix heights dp_left (Zlength heights) ->
    ChoirDPRightSuffix heights dp_right 0 ->
    ChoirBestPrefix heights limit best ->
    1 <= best.
Proof.
  intros heights dp_left dp_right limit best
    Hlimit_positive Hlimit_bound Hleft Hright Hbest.
  pose proof
    (choir_peak_length_from_dp__best_prefix_fold
       heights dp_left dp_right 0 Hleft Hright ltac:(lia))
    as [Hpeak [Hpeak_positive Hpeak_bound]].
  unfold ChoirBestPrefix in Hbest.
  destruct Hbest as [[Hlimit_zero Hbest_zero] |
      [Hlimit_positive' Hmaximum]]; [lia |].
  unfold max_value_of_subset, max_object_of_subset in Hmaximum.
  destruct Hmaximum as
      [maximum [[Hmaximum_member Hmaximum_upper] Hmaximum_value]].
  simpl in Hmaximum_value.
  subst maximum.
  specialize
    (Hmaximum_upper
       (Znth 0 dp_left 0 + Znth 0 dp_right 0 - 1)).
  assert (Znth 0 dp_left 0 + Znth 0 dp_right 0 - 1 <= best).
  { apply Hmaximum_upper.
    exists 0.
    split; [lia | exact Hpeak]. }
  lia.
Qed.

Lemma choir_best_prefix_minimum_removals : forall heights dp_left dp_right best,
  0 < Zlength heights ->
  ChoirDPLeftPrefix heights dp_left (Zlength heights) ->
  ChoirDPRightSuffix heights dp_right 0 ->
  ChoirBestPrefix heights (Zlength heights) best ->
  ChoirMinimumRemovals heights (Zlength heights - best).
Proof.
  intros heights dp_left dp_right best Hnonempty Hleft Hright Hbest.
  destruct Hbest as [[Hzero _] | [_ Hmax]]; [lia|].
  destruct Hmax as [candidate [[[peak [Hpeak Hpeaklen]] Hupper] Hbest]].
  destruct Hpeaklen as [left [right [Hleftmax [Hrightmax Hsum]]]].
  destruct Hleftmax as [li [[Hli Hli_upper] Hli_len]].
  destruct Hrightmax as [ri [[Hri Hri_upper] Hri_len]].
  unfold ChoirMinimumRemovals, min_value_of_subset, min_object_of_subset.
  exists (li, ri). split.
  - split.
    + exists peak. split; assumption.
    + intros [other_left other_right] [other_peak [Hother_left Hother_right]].
      simpl.
      assert (Hother_peak : 0 <= other_peak < Zlength heights)
        by exact (proj1 Hother_left).
      pose proof (proj1 Hleft other_peak Hother_peak) as Hleft_other.
      pose proof (proj1 Hright other_peak Hother_peak) as Hright_other.
      destruct Hleft_other as [best_left [[Hbest_left Hbound_left] Hlen_left]].
      destruct Hright_other as [best_right [[Hbest_right Hbound_right] Hlen_right]].
      specialize (Hbound_left other_left Hother_left).
      specialize (Hbound_right other_right Hother_right).
      pose proof (choir_peak_length_from_dp__best_prefix_fold
        heights dp_left dp_right other_peak Hleft Hright Hother_peak)
        as [Hother_length _].
      specialize (Hupper (Znth other_peak dp_left 0 + Znth other_peak dp_right 0 - 1)
        (ex_intro _ other_peak (conj Hother_peak Hother_length))).
      simpl in *. lia.
  - simpl in *. lia.
Qed.


Lemma choir_skip_updated__left_dp : forall k upper (dp : list Z) value,
  skipn (S k) (firstn upper (replace_nth k dp value)) =
  skipn (S k) (firstn upper dp).
Proof.
  induction k as [|k IH]; intros [|upper] [|x dp] value;
    cbn [replace_nth firstn skipn]; try reflexivity.
  apply IH.
Qed.
Lemma choir_left_step_update_without_lengths__left_dp :
  forall heights dp peak j,
    0 <= j < peak ->
    ChoirLeftInnerProgress heights dp peak (j + 1) ->
    Znth j heights 0 < Znth peak heights 0 ->
    Znth peak dp 0 < Znth j dp 0 + 1 ->
    ChoirLeftInnerProgress heights
      (replace_Znth peak (Znth j dp 0 + 1) dp) peak j.
Proof.
  intros heights dp peak j Hj [Hprefix [Hsuffix Hmaximum]] Hheight Himproved.
  unfold max_value_of_subset, max_object_of_subset in Hmaximum.
  destruct Hmaximum as [old [[Hold Hupper] Heq]].
  simpl in Heq, Hupper.
  subst old.
  assert (Hone : ChoirLeftCandidate heights dp peak (j + 1) 1)
    by (left; reflexivity).
  pose proof (Hupper _ Hone) as Hpositive.
  assert (Hpeak : 0 <= peak < Zlength dp).
  { assert (0 <= peak) by lia.
    split; [lia|].
    destruct (Z_lt_ge_dec peak (Zlength dp)); [assumption|].
    assert (Znth peak dp 0 = 0).
    { unfold Znth. apply nth_overflow. rewrite Zlength_correct in *. lia. }
    lia. }
  unfold ChoirLeftInnerProgress.
  split.
  - intros k Hk. rewrite Znth_replace_Znth_Diff by lia. apply Hprefix; lia.
  - split.
    + unfold sublist, replace_Znth in *.
      replace (Z.to_nat (peak + 1)) with (S (Z.to_nat peak)) by lia.
      rewrite choir_skip_updated__left_dp.
      replace (S (Z.to_nat peak)) with (Z.to_nat (peak + 1)) by lia.
      exact Hsuffix.
    + unfold max_value_of_subset, max_object_of_subset.
      exists (Znth j dp 0 + 1).
      split.
      * split.
        -- right. exists j. split; [lia|]. split; [assumption|].
           rewrite Znth_replace_Znth_Diff by lia. reflexivity.
        -- intros candidate [-> | (k & Hk & Hkh & ->)]; simpl.
           ++ lia.
           ++ rewrite Znth_replace_Znth_Diff by lia.
              destruct (Z.eq_dec k j) as [->|Hneq]; [lia|].
              assert (Hprior :
                ChoirLeftCandidate heights dp peak (j + 1) (Znth k dp 0 + 1)).
              { right. exists k. repeat split; auto; lia. }
              specialize (Hupper _ Hprior). lia.
      * simpl. rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.
Lemma choir_left_step_keep_without_lengths__left_dp :
  forall heights dp peak j,
    0 <= j < peak ->
    ChoirLeftInnerProgress heights dp peak (j + 1) ->
    (Znth j heights 0 < Znth peak heights 0 ->
      Znth j dp 0 + 1 <= Znth peak dp 0) ->
    ChoirLeftInnerProgress heights dp peak j.
Proof.
  intros heights dp peak j Hj [Hprefix [Hsuffix Hmaximum]] Hnew.
  split; [exact Hprefix|].
  split; [exact Hsuffix|].
  unfold max_value_of_subset, max_object_of_subset in *.
  destruct Hmaximum as [old [[Hold Hupper] Heq]].
  exists old. split; [|exact Heq].
  split.
  - destruct Hold as [Hold | (k & Hk & Hkh & Hscore)].
    + left; exact Hold.
    + right. exists k. repeat split; auto; lia.
  - intros candidate [Hone | (k & Hk & Hheight & Hscore)].
    + apply Hupper. left. exact Hone.
    + destruct (Z.eq_dec k j) as [-> | Hneq].
      * specialize (Hnew Hheight). simpl in *. lia.
      * apply Hupper. right. exists k. repeat split; auto; lia.
Qed.
Lemma choir_right_positive_slot__right_dp : forall dp k,
  0 <= k -> 1 <= Znth k dp 0 -> k < Zlength dp.
Proof.
  intros dp k Hk Hvalue.
  destruct (Z_lt_ge_dec k (Zlength dp)) as [Hlt | Hge]; [exact Hlt |].
  unfold Znth in Hvalue.
  rewrite nth_overflow in Hvalue.
  - lia.
  - rewrite Zlength_correct in Hge. lia.
Qed.
Lemma choir_right_prefix_unchanged__right_dp : forall (dp : list Z) peak value,
  0 <= peak < Zlength dp ->
  sublist 0 peak (replace_Znth peak value dp) = sublist 0 peak dp.
Proof.
  intros dp peak value Hpeak.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite !Zlength_sublist0; try rewrite Zlength_replace_Znth; lia.
  - intros k Hk.
    rewrite Zlength_sublist0 in Hk by (rewrite Zlength_replace_Znth; lia).
    rewrite !Znth_sublist0 by (try rewrite Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Diff by lia. reflexivity.
Qed.
Lemma choir_right_update__right_dp : forall heights dp i j,
  0 <= i -> i < j -> j < Zlength heights ->
  Znth j heights 0 < Znth i heights 0 ->
  Znth i dp 0 < Znth j dp 0 + 1 ->
  ChoirRightInnerProgress heights dp i j ->
  ChoirRightInnerProgress heights
    (replace_Znth i (Znth j dp 0 + 1) dp) i (j + 1).
Proof.
  intros heights dp i j Hi Hij Hj Hheight Himproves
    [Hsuffix [Hones [best [[Hbest Hupper] Heq]]]].
  simpl in Heq. subst best.
  assert (Hpeak : 0 <= i < Zlength dp).
  {
    split; [exact Hi |].
    apply choir_right_positive_slot__right_dp; [exact Hi |].
    apply Hupper. left. reflexivity.
  }
  assert (Hslot : forall k, i < k < Zlength heights -> 0 <= k < Zlength dp).
  {
    intros k Hk. split; [lia |].
    apply choir_right_positive_slot__right_dp; [lia |].
    pose proof (choir_right_length_bounds _ _ _ (Hsuffix k Hk)).
    lia.
  }
  split.
  - intros k Hk.
    rewrite Znth_replace_Znth_Diff by (first [exact Hpeak | apply Hslot; lia | lia]).
    apply Hsuffix. exact Hk.
  - split.
    + rewrite choir_right_prefix_unchanged__right_dp by exact Hpeak.
      exact Hones.
    + exists (Znth j dp 0 + 1). split.
      * split.
        -- right. exists j. repeat split; try lia.
           rewrite Znth_replace_Znth_Diff by (first [exact Hpeak | apply Hslot; lia | lia]).
           reflexivity.
        -- intros candidate [Hone | [k [Hk [Hkh Heq]]]].
           ++ assert (Hone_bound : 1 <= Znth i dp 0).
              { apply Hupper. left. reflexivity. }
              lia.
           ++ rewrite Znth_replace_Znth_Diff in Heq by (first [exact Hpeak | apply Hslot; lia | lia]).
              destruct (Z.eq_dec k j) as [-> | Hneq]; [lia |].
              assert (Hcandidate : ChoirRightCandidate heights dp i j candidate).
              { right. exists k. repeat split; try lia; assumption. }
              specialize (Hupper candidate Hcandidate). simpl in Hupper. lia.
      * simpl. rewrite Znth_replace_Znth_Same by exact Hpeak. reflexivity.
Qed.
Lemma choir_right_keep__right_dp : forall heights dp i j,
  (Znth j heights 0 < Znth i heights 0 -> Znth j dp 0 + 1 <= Znth i dp 0) ->
  ChoirRightInnerProgress heights dp i j ->
  ChoirRightInnerProgress heights dp i (j + 1).
Proof.
  intros heights dp i j Hdominated [Hsuffix [Hones [best [[Hbest Hupper] Heq]]]].
  split; [exact Hsuffix |]. split; [exact Hones |].
  exists best. split; [|exact Heq].
  split.
  - destruct Hbest as [Hone | [k [Hk [Hheight Hvalue]]]].
    + left. exact Hone.
    + right. exists k. repeat split; try lia; assumption.
  - intros candidate [Hone | [k [Hk [Hheight Hvalue]]]].
    + apply Hupper. left. exact Hone.
    + destruct (Z.eq_dec k j) as [-> | Hneq].
      * specialize (Hdominated Hheight). simpl in *. lia.
      * apply Hupper. right. exists k. repeat split; try lia; assumption.
Qed.
