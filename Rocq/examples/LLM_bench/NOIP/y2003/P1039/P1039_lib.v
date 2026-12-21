From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange.
Import ListNotations.
Local Open Scope Z_scope.

Definition P1039Pre (rows : list (list Z)) (n liars : Z) : Prop :=
  0 <= Zlength rows <= 100 /\ 1 <= n <= 20 /\ 0 <= liars <= n /\
  Forall (fun row =>
    Zlength row = 3 /\
    0 <= Znth 0 row 0 < n /\ 0 <= Znth 1 row 0 <= 2 /\
    (if Znth 1 row 0 =? 2 then 0 <= Znth 2 row 0 < 7
     else 0 <= Znth 2 row 0 < n)) rows.

(* The normalized row contains the speaker, assertion kind, and subject. *)
Definition TestimonyTrue (guilty day : Z) (row : list Z) : bool :=
  let kind := Znth 1 row 0 in
  let subject := Znth 2 row 0 in
  if kind =? 2 then subject =? day
  else if kind =? 1 then negb (subject =? guilty)
  else subject =? guilty.

(* [chosen] is the characteristic function of the liar set on [0,n). *)
Definition FeasibleWorld (rows : list (list Z)) (n liars guilty day : Z) : Prop :=
  exists chosen : Z -> bool,
    Sum.sum (fun person => 0 <= person < n) (fun person => Z.b2z (chosen person)) = liars /\
    Forall (fun row =>
      chosen (Znth 0 row 0) = negb (TestimonyTrue guilty day row)) rows.

Definition PossibleCulprit (rows : list (list Z)) (n liars guilty : Z) : Prop :=
  exists day, 0 <= day < 7 /\ FeasibleWorld rows n liars guilty day.

(* [limit] restricts the candidates considered while leaving the world unchanged. *)
Definition DetectiveResult (rows : list (list Z)) (n liars limit result : Z) : Prop :=
  (result = -1 /\
   (forall g, 0 <= g < limit -> ~ PossibleCulprit rows n liars g)) \/
  (result = -2 /\ exists a b,
   0 <= a < limit /\ 0 <= b < limit /\ a <> b /\
   PossibleCulprit rows n liars a /\ PossibleCulprit rows n liars b) \/
  (0 <= result < limit /\ PossibleCulprit rows n liars result /\
   (forall g, 0 <= g < limit -> PossibleCulprit rows n liars g -> g = result)).

(* Evidence for a given person's truthfulness or lying under a fixed world. *)
Definition Said (rows : list (list Z)) (guilty day person flag : Z) : bool :=
  existsb (fun row =>
    andb (Znth 0 row 0 =? person) (Bool.eqb (TestimonyTrue guilty day row) (flag =? 1)))
    rows.

Definition ForcedCount (rows : list (list Z)) (guilty day limit flag : Z) : Z :=
  Sum.sum (fun person => 0 <= person < limit)
      (fun person => Z.b2z (Said rows guilty day person flag)).

Definition NoConflict (rows : list (list Z)) (guilty day limit : Z) : Prop :=
  forall person, 0 <= person < limit ->
    Said rows guilty day person 1 = false \/ Said rows guilty day person 0 = false.

Definition DaysExcluded (rows : list (list Z)) (n liars guilty limit : Z) : Prop :=
  forall day, 0 <= day < limit -> ~ FeasibleWorld rows n liars guilty day.


From Stdlib Require Import Bool Lia.
From Stdlib Require Import Lia.
Lemma forced_flags_of_world__feasibility :
  forall rows guilty day chosen person flag,
  Forall (fun row => chosen (Znth 0 row 0) = negb (TestimonyTrue guilty day row)) rows ->
  Said rows guilty day person flag = true ->
  chosen person = negb (flag =? 1).
Proof.
  intros rows guilty day chosen person flag Hrows Hsaid.
  unfold Said in Hsaid. apply existsb_exists in Hsaid.
  destruct Hsaid as [row [Hin Hmatch]].
  apply andb_true_iff in Hmatch as [Hwho Htruth].
  apply Z.eqb_eq in Hwho. apply (proj1 (Bool.eqb_true_iff _ _)) in Htruth.
  apply Forall_forall with (x := row) in Hrows; [|exact Hin].
  now rewrite Hwho, Htruth in Hrows.
Qed.
Lemma liar_number_bounds__feasibility : forall rows n k guilty day,
  0 <= n ->
  FeasibleWorld rows n k guilty day ->
  ForcedCount rows guilty day n 0 <= k <= n - ForcedCount rows guilty day n 1.
Proof.
  intros rows n k guilty day Hn [chosen [Hcount Hrows]].
  unfold ForcedCount. rewrite <- Hcount. split.
  - apply sum_Z_range_le. intros person _.
    destruct (Said rows guilty day person 0) eqn:Hsaid.
    + rewrite (forced_flags_of_world__feasibility _ _ _ _ _ _ Hrows Hsaid).
      reflexivity.
    + destruct (chosen person); cbn; lia.
  - assert (Hle :
      Sum.sum (fun x => 0 <= x < n) (fun x => Z.b2z (chosen x)) <=
      Sum.sum (fun x => 0 <= x < n) (fun x => 1 - Z.b2z (Said rows guilty day x 1))).
    {
      apply sum_Z_range_le. intros person _.
      destruct (Said rows guilty day person 1) eqn:Hsaid.
      - rewrite (forced_flags_of_world__feasibility _ _ _ _ _ _ Hrows Hsaid).
        reflexivity.
      - destruct (chosen person); cbn; lia.
    }
    rewrite sum_Z_range_sub, sum_Z_range_const in Hle by lia. lia.
Qed.
Lemma complete_liar_assignment__feasibility : forall n lo hi k,
  0 <= n ->
  (forall x, 0 <= x < n -> Z.b2z (lo x) <= Z.b2z (hi x)) ->
  Sum.sum (fun x => 0 <= x < n) (fun x => Z.b2z (lo x)) <= k ->
  k <= Sum.sum (fun x => 0 <= x < n) (fun x => Z.b2z (hi x)) ->
  exists chosen : Z -> bool,
    Sum.sum (fun x => 0 <= x < n) (fun x => Z.b2z (chosen x)) = k /\
    (forall x, 0 <= x < n -> Z.b2z (lo x) <= Z.b2z (chosen x) <= Z.b2z (hi x)).
Proof.
  intros n lo hi k Hn. revert k.
  replace n with (Z.of_nat (Z.to_nat n)) by lia.
  induction (Z.to_nat n) as [|m IH]; intros k Hpoint Hlo Hhi.
  - rewrite !sum_Z_range_empty in Hlo, Hhi by lia.
    exists (fun _ => false). split.
    + rewrite sum_Z_range_empty by lia. lia.
    + intros x Hx. lia.
  - rewrite Nat2Z.inj_succ in *. unfold Z.succ in *.
    set (p := Z.of_nat m) in *.
    rewrite sum_Z_range_extend_right in Hlo, Hhi by lia.
    set (upper := Sum.sum (fun x => 0 <= x < p) (fun x => Z.b2z (hi x))) in *.
    set (lower := Sum.sum (fun x => 0 <= x < p) (fun x => Z.b2z (lo x))) in *.
    assert (Hprev : forall x, 0 <= x < p -> Z.b2z (lo x) <= Z.b2z (hi x))
      by (intros x Hx; apply Hpoint; lia).
    assert (Hrange : lower <= upper) by (apply sum_Z_range_le; exact Hprev).
    assert (Hp : Z.b2z (lo p) <= Z.b2z (hi p)) by (apply Hpoint; lia).
    set (bit := orb (lo p) (upper <? k)).
    assert (Hchoose : Z.b2z (lo p) <= Z.b2z bit <= Z.b2z (hi p) /\
                      lower <= k - Z.b2z bit <= upper).
    {
      unfold bit.
      destruct (lo p), (hi p), (upper <? k) eqn:Hcmp;
        try apply Z.ltb_lt in Hcmp; try apply Z.ltb_ge in Hcmp;
        cbn in *; lia.
    }
    destruct Hchoose as [Hbit [Hbelow Habove]].
    destruct (IH (k - Z.b2z bit) Hprev Hbelow Habove) as [chosen [Hsum Hchosen]].
    exists (fun x => if Z.eq_dec x p then bit else chosen x). split.
    + rewrite sum_Z_range_extend_right by lia.
      destruct (Z.eq_dec p p) as [_|Hneq]; [|contradiction].
      rewrite (sum_Z_range_ext 0 p _ (fun x => Z.b2z (chosen x))).
      * lia.
      * intros x Hx. destruct (Z.eq_dec x p); [lia|reflexivity].
    + intros x Hx. destruct (Z.eq_dec x p) as [->|Hneq].
      * exact Hbit.
      * apply Hchosen. lia.
Qed.
Lemma feasible_from_counts__feasibility : forall rows n k guilty day,
  0 <= n ->
  Forall (fun row => 0 <= Znth 0 row 0 < n) rows ->
  NoConflict rows guilty day n ->
  ForcedCount rows guilty day n 0 <= k <= n - ForcedCount rows guilty day n 1 ->
  FeasibleWorld rows n k guilty day.
Proof.
  intros rows n k guilty day Hn Hrows Hconf [Hlo Hhi].
  set (lo := fun x => Said rows guilty day x 0).
  set (hi := fun x => negb (Said rows guilty day x 1)).
  assert (Hpoint : forall x, 0 <= x < n -> Z.b2z (lo x) <= Z.b2z (hi x)).
  {
    intros x Hx. unfold lo, hi.
    destruct (Hconf x Hx) as [Htrue|Hfalse]; rewrite ?Htrue, ?Hfalse;
      destruct (Said rows guilty day x 0), (Said rows guilty day x 1); cbn; lia.
  }
  assert (Hub : k <= Sum.sum (fun x => 0 <= x < n) (fun x => Z.b2z (hi x))).
  {
    rewrite (sum_Z_range_ext 0 n _ (fun x => 1 - Z.b2z (Said rows guilty day x 1))).
    - rewrite sum_Z_range_sub, sum_Z_range_const by lia.
      unfold ForcedCount in Hhi. lia.
    - unfold hi. intros x _. now destruct (Said rows guilty day x 1).
  }
  destruct (complete_liar_assignment__feasibility n lo hi k Hn Hpoint Hlo Hub)
    as [chosen [Hsum Hchosen]].
  exists chosen. split; [exact Hsum|].
  apply Forall_forall. intros row Hin.
  apply Forall_forall with (x := row) in Hrows; [|exact Hin].
  specialize (Hchosen _ Hrows).
  unfold lo, hi in Hchosen.
  destruct (TestimonyTrue guilty day row) eqn:Htruth.
  - assert (Hsaid : Said rows guilty day (Znth 0 row 0) 1 = true).
    { unfold Said. apply existsb_exists. exists row. rewrite Z.eqb_refl, Htruth. auto. }
    rewrite Hsaid in Hchosen. destruct (chosen (Znth 0 row 0)); cbn in *; [lia|reflexivity].
  - assert (Hsaid : Said rows guilty day (Znth 0 row 0) 0 = true).
    { unfold Said. apply existsb_exists. exists row. rewrite Z.eqb_refl, Htruth. auto. }
    rewrite Hsaid in Hchosen. destruct (chosen (Znth 0 row 0)); cbn in *; [reflexivity|lia].
Qed.
Lemma said_extend__scan_step : forall rows i d guilty day person flag,
  0 <= i < Zlength rows ->
  Said (sublist 0 (i + 1) rows) guilty day person flag =
    (Said (sublist 0 i rows) guilty day person flag ||
     ((Znth 0 (Znth i rows d) 0 =? person) &&
      Bool.eqb (TestimonyTrue guilty day (Znth i rows d)) (flag =? 1)))%bool.
Proof.
  intros rows i d guilty day person flag Hi.
  rewrite (sublist_split 0 (i + 1) i rows) by lia.
  rewrite (sublist_single [] i rows) by lia.
  rewrite (Znth_indep rows i [] d) by lia.
  unfold Said.
  rewrite existsb_app.
  simpl. now rewrite Bool.orb_false_r.
Qed.
Lemma said_extend_other__scan_step : forall rows i d guilty day person flag,
  0 <= i -> Znth 0 (Znth i rows d) 0 <> person ->
  Said (sublist 0 (i + 1) rows) guilty day person flag =
    Said (sublist 0 i rows) guilty day person flag.
Proof.
  intros rows i d guilty day person flag Hi Hspeaker.
  destruct (Z_lt_ge_dec i (Zlength rows)) as [Hwithin | Hsaturated].
  - rewrite (said_extend__scan_step rows i d) by lia.
    apply Z.eqb_neq in Hspeaker. rewrite Hspeaker.
    apply Bool.orb_false_r.
  - unfold sublist. rewrite !skipn_O.
    rewrite !firstn_all2 by (rewrite Zlength_correct in Hsaturated; lia).
    reflexivity.
Qed.
Lemma completed_prefix__count_step : forall {A : Type} (rows : list A) stop,
  stop = Zlength rows -> sublist 0 stop rows = rows.
Proof.
  intros A rows stop ->.
  pose proof (sublist_app_exact1 rows (@nil A)) as Hprefix.
  now rewrite app_nil_r in Hprefix.
Qed.
Lemma extend_forced_count__count_step : forall rows guilty day person flag,
  0 <= person ->
  ForcedCount rows guilty day (person + 1) flag =
  ForcedCount rows guilty day person flag + Z.b2z (Said rows guilty day person flag).
Proof.
  intros. unfold ForcedCount.
  apply sum_Z_range_extend_right. assumption.
Qed.
Lemma extend_no_conflict__count_step : forall rows guilty day person,
  NoConflict rows guilty day person ->
  Said rows guilty day person 1 = false \/ Said rows guilty day person 0 = false ->
  NoConflict rows guilty day (person + 1).
Proof.
  intros rows guilty day person Hprevious Hcurrent speaker Hspeaker.
  destruct (Z.eq_dec speaker person) as [-> | Hdistinct].
  - exact Hcurrent.
  - apply Hprevious. lia.
Qed.
