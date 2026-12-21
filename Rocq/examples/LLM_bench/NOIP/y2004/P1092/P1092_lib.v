From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(* The board stores letter indices, with the most significant column first. *)
Definition alphametic_letter (board : list (list Z)) (row col : Z) : Z :=
  Znth col (Znth row board []) 0.

Definition alphametic_digit (board : list (list Z)) (digits : list Z)
    (row col : Z) : Z :=
  Znth (alphametic_letter board row col) digits (-1).

Definition alphametic_value (n l u : Z) (word digits : list Z) : Z :=
  fold_left (fun acc letter => n * acc + Znth letter digits (-1))
    (sublist l u word) 0.

(* An assignment lists the n distinct digits in A-to-Z letter order. *)
Definition AlphameticSolution (n : Z) (board : list (list Z)) (digits : list Z) : Prop :=
  Zlength digits = n /\
  Forall (fun d => 0 <= d < n) digits /\
  NoDup digits /\
  alphametic_value n 0 n (Znth 0 board []) digits +
    alphametic_value n 0 n (Znth 1 board []) digits =
    alphametic_value n 0 n (Znth 2 board []) digits.

(* Every letter occurs in the n significant columns. *)
Definition AlphameticAllLetters (n : Z) (board : list (list Z)) : Prop :=
  forall x, 0 <= x < n ->
    exists row col, 0 <= row < 3 /\ 0 <= col < n /\
      alphametic_letter board row col = x.

Definition AlphameticPre (n : Z) (board : list (list Z)) : Prop :=
  1 <= n <= 26 /\
  Zlength board = 3 /\
  Forall (fun word => Zlength word = 26 /\
    Forall (fun letter => 0 <= letter < n) (sublist 0 n word)) board /\
  AlphameticAllLetters n board /\
  exists ! digits, AlphameticSolution n board digits.

(* Both directions relate the used flags to the injective partial assignment. *)
Definition AlphameticUsed (n : Z) (digits flags : list Z) : Prop :=
  (forall x y, 0 <= x < n -> 0 <= y < n ->
    0 <= Znth x digits (-1) -> Znth x digits (-1) = Znth y digits (-1) ->
    x = y) /\
  (forall v, 0 <= v < n ->
    (Znth v flags 0 = 0 /\
      (forall x, 0 <= x < n -> Znth x digits (-1) <> v)) \/
    (Znth v flags 0 = 1 /\
      (exists x, 0 <= x < n /\ Znth x digits (-1) = v))).

Definition AlphameticExtends (n : Z) (partial final : list Z) : Prop :=
  forall x, 0 <= x < n -> 0 <= Znth x partial (-1) ->
    Znth x final (-1) = Znth x partial (-1).

Definition AlphameticCandidate (n : Z) (board : list (list Z))
    (partial final : list Z) : Prop :=
  AlphameticSolution n board final /\ AlphameticExtends n partial final.

(* The assigned suffix sends carry into column col, and the first row
   addends in column col are already fixed. For col=-1, row is zero. *)
Definition AlphameticProgress (n : Z) (board : list (list Z))
    (col row carry : Z) (digits : list Z) : Prop :=
  (forall r k, 0 <= r < 3 -> col < k < n ->
    0 <= alphametic_digit board digits r k) /\
  (forall r, 0 <= r < row -> 0 <= alphametic_digit board digits r col) /\
  alphametic_value n (col+1) n (Znth 0 board []) digits +
    alphametic_value n (col+1) n (Znth 1 board []) digits =
    alphametic_value n (col+1) n (Znth 2 board []) digits +
      carry * n ^ (n - col - 1).

(* The C return channel confirms that the output holds a solution. *)
Definition AlphameticAnswer (n : Z) (board : list (list Z))
    (result : Z) (digits : list Z) : Prop :=
  result = 1 /\ AlphameticSolution n board digits.

From Stdlib Require Import Lia.
From Stdlib Require Import Lia Ring.
Lemma alphametic_fold_affine__carry_transition : forall n digits word acc,
  fold_left (fun a x => n * a + Znth x digits (-1)) word acc =
  fold_left (fun a x => n * a + Znth x digits (-1)) word 0 +
    acc * n ^ Zlength word.
Proof.
  intros n digits word; induction word as [|x word IH]; intro acc.
  - simpl. rewrite Z.mul_1_r. reflexivity.
  - cbn [fold_left].
    rewrite (IH (n * acc + Znth x digits (-1))), (IH (n*0 + Znth x digits (-1))).
    rewrite Zlength_cons.
    replace (1 + Zlength word) with (Z.succ (Zlength word)) by lia.
    rewrite Z.pow_succ_r by apply Zlength_nonneg.
    ring.
Qed.
Lemma alphametic_value_prepend__carry_transition : forall n c w digits,
  0 <= c < n -> n <= Zlength w ->
  alphametic_value n c n w digits =
  alphametic_value n (c+1) n w digits +
    Znth (Znth c w 0) digits (-1) * n ^ (n - c - 1).
Proof.
  intros n c w digits Hc Hw. unfold alphametic_value.
  rewrite (sublist_split c n (c+1) w) by lia.
  rewrite (sublist_single 0 c w) by lia.
  simpl fold_left. rewrite ?Z.mul_0_r, ?Z.add_0_l.
  rewrite alphametic_fold_affine__carry_transition, Zlength_sublist by lia.
  replace (n - (c+1)) with (n-c-1) by lia.
  reflexivity.
Qed.
Lemma alphametic_fold_congr__carry_transition : forall n w d e a,
  (forall x, In x w -> Znth x d (-1) = Znth x e (-1)) ->
  fold_left (fun a x => n*a+Znth x d (-1)) w a =
  fold_left (fun a x => n*a+Znth x e (-1)) w a.
Proof.
  intros n w; induction w as [|x w IH]; intros d e a H; simpl.
  - reflexivity.
  - rewrite (H x (or_introl eq_refl)). apply IH.
    intros y Hy; apply H; right; exact Hy.
Qed.
Lemma alphametic_keep_suffix__carry_transition : forall n c board d e r,
  0 <= c+1 <= n -> n <= Zlength (Znth r board []) ->
  (forall k, c < k < n ->
    alphametic_digit board e r k = alphametic_digit board d r k) ->
  alphametic_value n (c+1) n (Znth r board []) e =
  alphametic_value n (c+1) n (Znth r board []) d.
Proof.
  intros n c board d e r Hc Hr Hsame.
  unfold alphametic_value. apply alphametic_fold_congr__carry_transition.
  intros x Hx. apply In_nth with (d := 0) in Hx.
  destruct Hx as [k [Hk <-]].
  set (w := Znth r board []) in *.
  assert (Hindex : 0 <= Z.of_nat k < n-(c+1)).
  { pose proof (Zlength_sublist (c+1) n w ltac:(lia)) as Hlen.
    rewrite Zlength_correct in Hlen. lia. }
  pose proof (Znth_sublist 0 (c+1) (Z.of_nat k) n w ltac:(lia) ltac:(lia)) as Heq.
  unfold Znth at 1 in Heq. rewrite Nat2Z.id in Heq.
  rewrite Heq.
  apply Hsame. lia.
Qed.
Lemma alphametic_advance__carry_transition : forall n c board old new carry next rem,
  0 <= c < n ->
  (forall r, 0 <= r < 3 -> n <= Zlength (Znth r board [])) ->
  AlphameticProgress n board c 2 carry old ->
  (forall r k, 0 <= r < 3 -> c < k < n ->
    alphametic_digit board new r k = alphametic_digit board old r k) ->
  (forall r, 0 <= r < 2 ->
    alphametic_digit board new r c = alphametic_digit board old r c) ->
  alphametic_digit board new 2 c = rem -> 0 <= rem ->
  alphametic_digit board old 0 c + alphametic_digit board old 1 c + carry =
    n * next + rem ->
  AlphameticProgress n board (c-1) 0 next new.
Proof.
  intros n c board old new carry next rem Hc Hrows [Hsuffix [Hadd Hvalue]]
    Hsame HsameAdd Hrem Hnonneg Hsum.
  unfold AlphameticProgress. split.
  - intros r k Hr Hk. destruct (Z.eq_dec k c) as [-> | Hneq].
    + destruct (Z.eq_dec r 2) as [-> | Hneq].
      * lia.
      * rewrite HsameAdd by lia. apply Hadd; lia.
    + rewrite Hsame by lia. apply Hsuffix; lia.
  - split.
    + intros; lia.
    + replace (c - 1 + 1) with c by lia.
      rewrite (alphametic_value_prepend__carry_transition n c (Znth 0 board []) new),
        (alphametic_value_prepend__carry_transition n c (Znth 1 board []) new),
        (alphametic_value_prepend__carry_transition n c (Znth 2 board []) new)
        by (try lia; apply Hrows; lia).
      rewrite (alphametic_keep_suffix__carry_transition n c board old new 0),
        (alphametic_keep_suffix__carry_transition n c board old new 1),
        (alphametic_keep_suffix__carry_transition n c board old new 2)
        by (try lia; first [apply Hrows; lia | intros k Hk; apply Hsame; lia]).
      change (Znth c (Znth 0 board []) 0) with (alphametic_letter board 0 c).
      change (Znth c (Znth 1 board []) 0) with (alphametic_letter board 1 c).
      change (Znth c (Znth 2 board []) 0) with (alphametic_letter board 2 c).
      fold (alphametic_digit board new 0 c) (alphametic_digit board new 1 c)
        (alphametic_digit board new 2 c).
      rewrite (HsameAdd 0), (HsameAdd 1), Hrem by lia.
      replace (n - (c-1) - 1) with (1 + (n-c-1)) by lia.
      rewrite Z.pow_add_r by lia. replace (n^1) with n by ring.
      pose proof (f_equal (fun x => x * n ^ (n-c-1)) Hsum) as Hweighted.
      nia.
Qed.
Lemma replace_length__carry_transition : forall l i v,
  Zlength (@replace_Znth Z i v l) = Zlength l.
Proof.
  intros l i v. unfold replace_Znth.
  rewrite !Zlength_correct.
  assert (Hlen : forall k xs, length (replace_nth k xs v) = length xs).
  { intros k xs. revert k. induction xs as [|x xs IH]; intros [|k]; simpl; auto. }
  rewrite Hlen. reflexivity.
Qed.
Lemma forall_replace__carry_transition : forall (P : Z -> Prop) l i v,
  Forall P l -> P v -> Forall P (replace_Znth i v l).
Proof.
  intros P l i v H Hv. unfold replace_Znth.
  generalize (Z.to_nat i) as k.
  induction H; intros [|k]; simpl; constructor; auto.
Qed.
Lemma write_used__carry_transition : forall n partial flags letter digit,
  Zlength partial = n -> Zlength flags = n ->
  0 <= letter < n -> 0 <= digit < n ->
  Znth letter partial (-1) = -1 -> Znth digit flags 0 = 0 -> AlphameticUsed n partial flags ->
  AlphameticUsed n (replace_Znth letter digit partial) (replace_Znth digit 1 flags).
Proof.
  intros n partial flags letter digit Hl Hf Hletter Hdigit HfreeLetter Hzero [Hinject Hused].
  assert (Hfresh : forall x, 0 <= x < n -> Znth x partial (-1) <> digit).
  { destruct (Hused digit Hdigit) as [[_ H] | [H _]]; [exact H | lia]. }
  split.
  - intros x y Hx Hy Hsign Heq.
    destruct (Z.eq_dec x letter) as [-> | Hxl];
      destruct (Z.eq_dec y letter) as [-> | Hyl]; try reflexivity.
    + rewrite Znth_replace_Znth_Same, Znth_replace_Znth_Diff in Heq by lia.
      exfalso. apply (Hfresh y Hy). lia.
    + rewrite Znth_replace_Znth_Diff, Znth_replace_Znth_Same in Heq by lia.
      exfalso. apply (Hfresh x Hx). lia.
    + rewrite !Znth_replace_Znth_Diff in Heq by lia.
      rewrite Znth_replace_Znth_Diff in Hsign by lia.
      eapply Hinject; eassumption.
  - intros v Hv. destruct (Z.eq_dec v digit) as [-> | Hneq].
    + right. rewrite Znth_replace_Znth_Same by lia.
      split; [reflexivity|]. exists letter. split; auto.
      rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia.
      destruct (Hused v Hv) as [[Hz Habs] | [Hone [x [Hx Heq]]]].
      * left. split; auto. intros x Hx.
        destruct (Z.eq_dec x letter) as [-> | Hxl].
        -- rewrite Znth_replace_Znth_Same by lia. lia.
        -- rewrite Znth_replace_Znth_Diff by lia. auto.
      * destruct (Z.eq_dec x letter) as [-> | Hxl].
        -- lia.
        -- right. split; auto. exists x. split; auto.
           rewrite Znth_replace_Znth_Diff by lia. exact Heq.
Qed.
Lemma assigned_lookup_preserved__carry_transition : forall n board old letter digit r k,
  Zlength old = n -> 0 <= letter < n ->
  Znth letter old (-1) = -1 ->
  0 <= alphametic_letter board r k < n ->
  0 <= alphametic_digit board old r k ->
  alphametic_digit board (replace_Znth letter digit old) r k =
    alphametic_digit board old r k.
Proof.
  intros n board old l d r k Hlength Hl Hfree Hidx Hsign.
  unfold alphametic_digit in *. rewrite Znth_replace_Znth_Diff by
    (try lia; intro H; rewrite <- H in Hsign; lia).
  reflexivity.
Qed.
Lemma alphametic_horner_affine__forced_remainder : forall n digits w acc,
  fold_left (fun a x => n * a + Znth x digits (-1)) w acc =
  n ^ Zlength w * acc +
  fold_left (fun a x => n * a + Znth x digits (-1)) w 0.
Proof.
  intros n digits w. induction w as [|x w IH]; intros acc.
  - change (acc = 1 * acc + 0). ring.
  - cbn [fold_left].
    rewrite Zlength_cons.
    replace (Zlength w + 1) with (Z.succ (Zlength w)) by lia.
    rewrite Z.pow_succ_r by (pose proof (Zlength_nonneg w); lia).
    rewrite (IH (n * acc + Znth x digits (-1))).
    replace (n * 0 + Znth x digits (-1)) with (Znth x digits (-1)) by ring.
    rewrite (IH (Znth x digits (-1))). ring.
Qed.
Lemma alphametic_horner_ext__forced_remainder : forall n old final w acc,
  (forall i, In i w -> Znth i old (-1) = Znth i final (-1)) ->
  fold_left (fun a x => n * a + Znth x old (-1)) w acc =
  fold_left (fun a x => n * a + Znth x final (-1)) w acc.
Proof.
  intros n old final w. induction w as [|x w IH]; intros acc Heq.
  - reflexivity.
  - simpl. rewrite (Heq x (or_introl eq_refl)).
    apply IH. intros i Hi. apply Heq. right. exact Hi.
Qed.
Lemma alphametic_value_parts__forced_remainder : forall n col word digits,
  0 <= col < n -> n <= Zlength word ->
  alphametic_value n 0 n word digits =
    n ^ (n-col-1) *
      (n * alphametic_value n 0 col word digits +
       Znth (Znth col word 0) digits (-1)) +
    alphametic_value n (col+1) n word digits.
Proof.
  intros n col word digits Hcol Hlen.
  unfold alphametic_value.
  rewrite (sublist_split 0 n col word) by lia.
  rewrite (sublist_split col n (col+1) word) by lia.
  rewrite (sublist_single 0 col word) by lia.
  rewrite !fold_left_app. cbn [fold_left].
  rewrite alphametic_horner_affine__forced_remainder.
  rewrite Zlength_sublist by lia.
  replace (n - (col + 1)) with (n-col-1) by lia. reflexivity.
Qed.
Lemma alphametic_suffix_ext__forced_remainder : forall n col board old final r,
  0 <= col < n -> 0 <= r < 3 ->
  n <= Zlength (Znth r board nil) ->
  (forall k, col < k < n -> 0 <= alphametic_letter board r k < n) ->
  (forall k, col < k < n -> 0 <= alphametic_digit board old r k) ->
  AlphameticExtends n old final ->
  alphametic_value n (col+1) n (Znth r board nil) old =
  alphametic_value n (col+1) n (Znth r board nil) final.
Proof.
  intros n col board old final r Hcol Hr Hlen Hrange Hassigned Hext.
  unfold alphametic_value.
  apply alphametic_horner_ext__forced_remainder.
  intros a Ha.
  apply (In_nth _ _ 0) in Ha.
  destruct Ha as [i [Hi Heq]].
  set (j := Z.of_nat i).
  assert (Hj : 0 <= j < n-(col+1)).
  { rewrite <- (Zlength_sublist (col+1) n (Znth r board nil)) by lia.
    rewrite Zlength_correct. lia. }
  assert (Hnat : Z.to_nat j = i) by (unfold j; lia).
  rewrite <- Hnat in Heq.
  change (Znth j (sublist (col+1) n (Znth r board nil)) 0 = a) in Heq.
  rewrite Znth_sublist in Heq by lia.
  replace (col + 1 + j) with (j + (col+1)) in Heq by lia.
  change (alphametic_letter board r (j+(col+1)) = a) in Heq.
  subst a. symmetry. apply Hext.
  - apply Hrange. lia.
  - apply Hassigned. lia.
Qed.
Lemma alphametic_candidate_forced_digit__forced_remainder :
  forall n col board old final carry,
  0 < n -> 0 <= col < n -> 0 <= carry ->
  (forall r, 0 <= r < 3 -> n <= Zlength (Znth r board nil)) ->
  (forall r k, 0 <= r < 3 -> 0 <= k < n -> 0 <= alphametic_letter board r k < n) ->
  AlphameticProgress n board col 2 carry old ->
  AlphameticCandidate n board old final ->
  alphametic_digit board final 2 col =
    Z.rem (alphametic_digit board old 0 col + alphametic_digit board old 1 col + carry) n.
Proof.
  intros n col board old final carry Hn Hcol Hcarry Hrows Hrange
    [Hsuffix [Hassigned Hsum]] [[Hlength [Hvalues [_ Hwhole]]] Hext].
  assert (Hsuffix_eq : forall r, 0 <= r < 3 ->
      alphametic_value n (col+1) n (Znth r board nil) old =
      alphametic_value n (col+1) n (Znth r board nil) final).
  { intros r Hr. apply alphametic_suffix_ext__forced_remainder; try assumption.
    - apply Hrows. lia.
    - intros k Hk. apply Hrange; lia.
    - intros k Hk. apply Hsuffix; lia. }
  assert (Haddend : forall r, 0 <= r < 2 ->
      alphametic_digit board final r col = alphametic_digit board old r col).
  { intros r Hr. apply Hext; [apply Hrange; lia | apply Hassigned; lia]. }
  assert (Hdigit : 0 <= alphametic_digit board final 2 col < n).
  { apply Forall_forall with (x := alphametic_digit board final 2 col) in Hvalues.
    - exact Hvalues.
    - unfold alphametic_digit, Znth.
      apply nth_In. rewrite Zlength_correct in Hlength.
      pose proof (Hrange 2 col ltac:(lia) Hcol). lia. }
  rewrite (alphametic_value_parts__forced_remainder n col (Znth 0 board nil) final),
          (alphametic_value_parts__forced_remainder n col (Znth 1 board nil) final),
          (alphametic_value_parts__forced_remainder n col (Znth 2 board nil) final) in Hwhole
    by (try lia; apply Hrows; lia).
  change (n ^ (n-col-1) *
      (n * alphametic_value n 0 col (Znth 0 board nil) final + alphametic_digit board final 0 col) +
      alphametic_value n (col+1) n (Znth 0 board nil) final +
    (n ^ (n-col-1) *
      (n * alphametic_value n 0 col (Znth 1 board nil) final + alphametic_digit board final 1 col) +
      alphametic_value n (col+1) n (Znth 1 board nil) final) =
    n ^ (n-col-1) *
      (n * alphametic_value n 0 col (Znth 2 board nil) final + alphametic_digit board final 2 col) +
      alphametic_value n (col+1) n (Znth 2 board nil) final) in Hwhole.
  rewrite <- (Hsuffix_eq 0 ltac:(lia)), <- (Hsuffix_eq 1 ltac:(lia)),
    <- (Hsuffix_eq 2 ltac:(lia)), (Haddend 0 ltac:(lia)), (Haddend 1 ltac:(lia)) in Hwhole.
  set (p := n ^ (n-col-1)) in *.
  assert (Hp : 0 < p) by (unfold p; apply Z.pow_pos_nonneg; lia).
  set (a := alphametic_value n 0 col (Znth 0 board nil) final) in *.
  set (b := alphametic_value n 0 col (Znth 1 board nil) final) in *.
  set (c := alphametic_value n 0 col (Znth 2 board nil) final) in *.
  set (x := alphametic_digit board old 0 col) in *.
  set (y := alphametic_digit board old 1 col) in *.
  set (z := alphametic_digit board final 2 col) in *.
  assert (Heq : p * (n * (a + b - c) + x + y + carry - z) = 0).
  { replace (p * (n * (a + b - c) + x + y + carry - z))
      with (p * (n*a+x) + p * (n*b+y) + carry*p - p * (n*c+z)) by ring.
    lia. }
  apply Z.mul_eq_0 in Heq. destruct Heq as [Hp0 | Heq]; [lia|].
  assert (Hxy : 0 <= x + y + carry).
  { unfold x, y. pose proof (Hassigned 0 ltac:(lia)).
    pose proof (Hassigned 1 ltac:(lia)). lia. }
  rewrite Z.rem_mod_nonneg by lia.
  apply (Z.mod_unique (x+y+carry) n (c-a-b) z); [left; exact Hdigit|].
  replace (n * (c - a - b) + z) with (z - n * (a+b-c)) by ring. lia.
Qed.
Lemma alphametic_restore__forced_remainder : forall (l : list Z) i old new,
  0 <= i < Zlength l ->
  Znth i l old = old ->
  replace_Znth i old (replace_Znth i new l) = l.
Proof.
  intros l i old new Hi Hold.
  apply (proj2 (list_eq_ext _ _ old)). split.
  - rewrite !Zlength_replace_Znth. reflexivity.
  - rewrite !Zlength_replace_Znth.
    intros j Hj. destruct (Z.eq_dec i j) as [-> | Hneq].
    + rewrite Znth_replace_Znth_Same by (rewrite Zlength_replace_Znth; lia).
      symmetry. exact Hold.
    + rewrite !Znth_replace_Znth_Diff by (try rewrite Zlength_replace_Znth; lia).
      reflexivity.
Qed.
Lemma alphametic_nodup_indices__forced_remainder : forall (l : list Z) n i j,
  Zlength l = n -> NoDup l -> 0 <= i < n -> 0 <= j < n ->
  Znth i l (-1) = Znth j l (-1) -> i = j.
Proof.
  intros l n i j Hlen Hnd Hi Hj Heq.
  rewrite Zlength_correct in Hlen.
  unfold Znth in Heq.
  pose proof (proj1 (NoDup_nth l (-1)) Hnd (Z.to_nat i) (Z.to_nat j)
    ltac:(lia) ltac:(lia) Heq).
  lia.
Qed.
Lemma alphametic_lookup_default__row_guards : forall (values : list Z) i,
  0 <= i -> Zlength values <= i -> forall d, Znth i values d = d.
Proof.
  intros values i Hi Houtside d.
  unfold Znth. apply nth_overflow.
  rewrite Zlength_correct in Houtside. lia.
Qed.
Lemma alphametic_lookup_forall__row_guards : forall (P : Z -> Prop) values i d,
  0 <= i -> Forall P values -> P d -> P (Znth i values d).
Proof.
  intros P values i d Hi Hall Hd.
  destruct (Z_lt_ge_dec i (Zlength values)) as [Hin | Houtside].
  - apply Forall_forall with (x := Znth i values d) in Hall; [exact Hall|].
    unfold Znth. apply nth_In. rewrite Zlength_correct in Hin. lia.
  - rewrite alphametic_lookup_default__row_guards by lia. exact Hd.
Qed.
Lemma alphametic_lookup_assigned__row_guards : forall (values : list Z) i,
  0 <= i -> 0 <= Znth i values (-1) -> Znth i values 0 = Znth i values (-1).
Proof.
  intros values i Hi Hvalue.
  apply Znth_indep. split; [exact Hi|].
  destruct (Z_lt_ge_dec i (Zlength values)) as [Hin | Houtside]; [exact Hin|].
  rewrite alphametic_lookup_default__row_guards in Hvalue by lia. lia.
Qed.
Lemma alphametic_column_bounds__row_guards : forall n values i j carry,
  1 <= n -> 0 <= i -> 0 <= j ->
  0 <= Znth i values (-1) < n -> 0 <= Znth j values (-1) < n ->
  0 <= carry <= 1 ->
  let total := Znth i values 0 + Znth j values 0 + carry in
  0 <= Z.quot total n <= 1 /\ 0 <= Z.rem total n < n.
Proof.
  intros n values i j carry Hn Hi Hj Hiv Hjv Hcarry total.
  assert (Htotal : 0 <= total < n * 2).
  { unfold total. rewrite (alphametic_lookup_assigned__row_guards values i),
      (alphametic_lookup_assigned__row_guards values j) by lia. lia. }
  rewrite Z.quot_div_nonneg, Z.rem_mod_nonneg by lia.
  split; [|apply Z.mod_pos_bound; lia].
  split; [apply Z.div_pos; lia|].
  apply Z.lt_succ_r, Z.div_lt_upper_bound; lia.
Qed.
Lemma alphametic_lookup_unassigned__row_guards : forall (values : list Z) i,
  0 <= i -> Forall (Z.le (-1)) values -> Znth i values 0 < 0 ->
  Znth i values (-1) = -1.
Proof.
  intros values i Hi Hall Hvalue.
  assert (Hin : i < Zlength values).
  { destruct (Z_lt_ge_dec i (Zlength values)) as [Hin|Houtside]; [exact Hin|].
    rewrite alphametic_lookup_default__row_guards in Hvalue by lia. lia. }
  pose proof (alphametic_lookup_forall__row_guards _ values i (-1) Hi Hall
    (Z.le_refl (-1))) as Hlo.
  rewrite <- (Znth_indep values i 0 (-1)) in * by lia.
  lia.
Qed.
Lemma trial_lookup_bound__trial_loop : forall (P : Z -> Prop) values index default,
  Forall P values -> P default -> P (Znth index values default).
Proof.
  intros P values index default Hvalues Hdefault.
  unfold Znth. generalize (Z.to_nat index).
  induction Hvalues; intros [|i]; simpl; auto.
Qed.
Lemma trial_candidate_range__trial_loop : forall n board partial candidate index,
  AlphameticCandidate n board partial candidate ->
  0 <= index < n ->
  0 <= Znth index candidate (-1) < n.
Proof.
  intros n board partial candidate index [[Hlength [Hvalues _]] _] Hindex.
  apply Forall_forall with (x := Znth index candidate (-1)) in Hvalues; [exact Hvalues |].
  unfold Znth. apply nth_In. rewrite Zlength_correct in Hlength. lia.
Qed.
Lemma trial_restore__trial_loop : forall (values : list Z) index temporary default,
  replace_Znth index (Znth index values default) (replace_Znth index temporary values) = values.
Proof.
  intros values index temporary default.
  assert (Hoverwrite : forall k (xs : list Z) a b,
    replace_nth k (replace_nth k xs a) b = replace_nth k xs b).
  { intros k xs. revert k. induction xs as [|x xs IH]; intros [|k] a b; simpl; auto.
    rewrite IH. reflexivity. }
  unfold replace_Znth.
  rewrite Hoverwrite.
  apply replace_Znth_Znth.
Qed.
Lemma znth_other__addend_calls : forall (l : list Z) i j v d,
  0 <= i -> 0 <= j -> i <> j ->
  Znth i (replace_Znth j v l) d = Znth i l d.
Proof.
  intros l i j v d Hi Hj Hdiff.
  assert (Hnat : forall (xs : list Z) p q,
    p <> q -> nth p (replace_nth q xs v) d = nth p xs d).
  { induction xs as [|a xs IH]; intros [|p] [|q] Hneq; simpl in *;
      try reflexivity; try congruence.
    apply IH. congruence. }
  unfold Znth, replace_Znth. apply Hnat. lia.
Qed.
Lemma forall_replace__addend_calls : forall (P : Z -> Prop) l i v,
  Forall P l -> P v -> Forall P (replace_Znth i v l).
Proof.
  intros P l i v H Hv. unfold replace_Znth.
  generalize (Z.to_nat i) as k.
  induction H; intros [|k]; simpl; constructor; auto.
Qed.
Lemma alphametic_write_used__addend_calls : forall n partial flags letter digit,
  Zlength partial = n -> Zlength flags = n ->
  0 <= letter < n -> 0 <= digit < n ->
  Znth letter partial (-1) = -1 -> Znth digit flags 0 = 0 ->
  AlphameticUsed n partial flags ->
  AlphameticUsed n (replace_Znth letter digit partial) (replace_Znth digit 1 flags).
Proof.
  intros n partial flags letter digit Hlen Hflags Hl Hd Hmissing Hz [Hinj Hused].
  assert (Hfresh : forall x, 0 <= x < n -> Znth x partial (-1) <> digit).
  { destruct (Hused digit Hd) as [[_ H] | [H _]]; [exact H | lia]. }
  split.
  - intros x y Hx Hy Hsign Heq.
    destruct (Z.eq_dec x letter) as [-> | Hxl];
      destruct (Z.eq_dec y letter) as [-> | Hyl]; try reflexivity.
    + rewrite Znth_replace_Znth_Same, Znth_replace_Znth_Diff in Heq by lia.
      exfalso. apply (Hfresh y Hy). lia.
    + rewrite Znth_replace_Znth_Diff, Znth_replace_Znth_Same in Heq by lia.
      exfalso. apply (Hfresh x Hx). lia.
    + rewrite !Znth_replace_Znth_Diff in Heq by lia.
      rewrite Znth_replace_Znth_Diff in Hsign by lia.
      eapply Hinj; eassumption.
  - intros v Hv. destruct (Z.eq_dec v digit) as [-> | Hneq].
    + right. rewrite Znth_replace_Znth_Same by lia.
      split; [reflexivity |]. exists letter. split; [exact Hl |].
      rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia.
      destruct (Hused v Hv) as [[Hflag Hnone] | [Hflag [x [Hx Hval]]]].
      * left. split; [exact Hflag |]. intros x Hx.
        destruct (Z.eq_dec x letter) as [-> | Hxl].
        -- rewrite Znth_replace_Znth_Same by lia. lia.
        -- rewrite Znth_replace_Znth_Diff by lia. auto.
      * destruct (Z.eq_dec x letter) as [-> | Hxl]; [lia |].
        right. split; [exact Hflag |]. exists x. split; [exact Hx |].
        rewrite Znth_replace_Znth_Diff by lia. exact Hval.
Qed.
Lemma fold_digit_congr__addend_calls : forall n word old new acc,
  (forall a, In a word -> Znth a old (-1) = Znth a new (-1)) ->
  fold_left (fun s a => n * s + Znth a old (-1)) word acc =
  fold_left (fun s a => n * s + Znth a new (-1)) word acc.
Proof.
  intros n word. induction word as [|a t IH]; intros old new acc H; simpl.
  - reflexivity.
  - rewrite (H a) by (left; reflexivity).
    apply IH. intros v Hv. apply H. right. exact Hv.
Qed.
Lemma assigned_update_progress__addend_calls :
  forall n board col row carry partial letter digit,
  0 <= col < n -> 0 <= row < 2 ->
  (forall r, 0 <= r < 3 -> n <= Zlength (Znth r board [])) ->
  (forall r k, 0 <= r < 3 -> 0 <= k < n -> 0 <= alphametic_letter board r k) ->
  letter = alphametic_letter board row col -> 0 <= letter < Zlength partial ->
  Znth letter partial (-1) = -1 -> 0 <= digit ->
  AlphameticProgress n board col row carry partial ->
  AlphameticProgress n board col (row+1) carry (replace_Znth letter digit partial).
Proof.
  intros n board col row carry partial letter digit Hcol Hrow Hrows Hletters
    Hletter Hindex Hmissing Hd [Hsuffix [Hprior Hbalance]].
  assert (Hkeep : forall r k, 0 <= r < 3 -> 0 <= k < n ->
    0 <= alphametic_digit board partial r k ->
    alphametic_digit board (replace_Znth letter digit partial) r k =
    alphametic_digit board partial r k).
  { intros r k Hr Hk Ha. unfold alphametic_digit in *.
    apply znth_other__addend_calls; [apply Hletters; assumption | lia |].
    intro Heq. rewrite Heq in Ha. lia. }
  split.
  - intros r k Hr Hk. rewrite Hkeep by (try lia; apply Hsuffix; lia).
    apply Hsuffix; lia.
  - split.
    + intros r Hr. destruct (Z.eq_dec r row) as [-> | Hneq].
      * unfold alphametic_digit. rewrite <- Hletter, Znth_replace_Znth_Same by lia. lia.
      * rewrite Hkeep by (try lia; apply Hprior; lia). apply Hprior; lia.
    + assert (Hvalue : forall r, 0 <= r < 3 ->
        alphametic_value n (col+1) n (Znth r board []) (replace_Znth letter digit partial) =
        alphametic_value n (col+1) n (Znth r board []) partial).
      { intros r Hr. unfold alphametic_value.
        apply fold_digit_congr__addend_calls.
        intros a Ha. apply In_nth with (d := 0) in Ha.
        destruct Ha as [k [Hk <-]].
        assert (Hlength : Zlength (sublist (col+1) n (Znth r board [])) = n - (col+1)).
        { apply Zlength_sublist. specialize (Hrows r Hr). lia. }
        rewrite Zlength_correct in Hlength.
        assert (Hindex_k : 0 <= Z.of_nat k < n - (col+1)) by lia.
        pose proof (Znth_sublist 0 (col+1) (Z.of_nat k) n (Znth r board [])
          ltac:(specialize (Hrows r Hr); lia) Hindex_k) as Hnth.
        unfold Znth at 1 in Hnth. rewrite Nat2Z.id in Hnth. rewrite Hnth.
        apply Hkeep; try lia. apply Hsuffix; lia. }
      rewrite (Hvalue 0), (Hvalue 1), (Hvalue 2) by lia. exact Hbalance.
Qed.
Lemma fold_agrees__column_exit : forall n letters partial final acc,
  (forall x, In x letters -> Znth x final (-1) = Znth x partial (-1)) ->
  fold_left (fun a x => n*a + Znth x final (-1)) letters acc =
  fold_left (fun a x => n*a + Znth x partial (-1)) letters acc.
Proof.
  intros n letters. induction letters as [|x xs IH]; intros partial final acc H; simpl.
  - reflexivity.
  - rewrite (H x) by (left; reflexivity).
    apply IH. intros y Hy. apply H. right. exact Hy.
Qed.
Lemma row_value_agrees__column_exit : forall n board partial final r,
  0 <= r < 3 ->
  (forall k, 0 <= k < n -> 0 <= alphametic_letter board r k < n) ->
  (forall k, 0 <= k < n -> 0 <= alphametic_digit board partial r k) ->
  AlphameticExtends n partial final ->
  alphametic_value n 0 n (Znth r board nil) final =
  alphametic_value n 0 n (Znth r board nil) partial.
Proof.
  intros n board partial final r Hr Hrange Hassigned Hext.
  unfold alphametic_value. apply fold_agrees__column_exit.
  intros x Hin.
  apply In_nth with (d := 0) in Hin.
  destruct Hin as [i [Hi Hx]].
  assert (Hindex : 0 <= Z.of_nat i < n).
  { unfold sublist in Hi. simpl in Hi.
    rewrite length_firstn in Hi. lia. }
  assert (Hnth : Znth (Z.of_nat i) (sublist 0 n (Znth r board nil)) 0 = x).
  { unfold Znth. rewrite Nat2Z.id. exact Hx. }
  clear Hx. rename Hnth into Hx.
  rewrite Znth_sublist0 in Hx by exact Hindex.
  subst x. apply Hext.
  - apply Hrange; exact Hindex.
  - apply Hassigned; exact Hindex.
Qed.
Lemma no_candidate_carry__column_exit : forall n board partial carry,
  1 <= n ->
  carry <> 0 ->
  (forall r c, 0 <= r < 3 -> 0 <= c < n -> 0 <= alphametic_letter board r c < n) ->
  AlphameticProgress n board (-1) 0 carry partial ->
  forall final, ~ AlphameticCandidate n board partial final.
Proof.
  intros n board partial carry Hn Hcarry Hrange [Hassigned [_ Heq]] final
    [[_ [_ [_ Hfinal]]] Hext].
  assert (Hrow : forall r, 0 <= r < 3 ->
    alphametic_value n 0 n (Znth r board nil) final =
    alphametic_value n 0 n (Znth r board nil) partial).
  { intros r Hr. apply row_value_agrees__column_exit; try assumption.
    - intros k Hk. apply Hrange; assumption.
    - intros k Hk. apply Hassigned; lia. }
  rewrite (Hrow 0 ltac:(lia)), (Hrow 1 ltac:(lia)), (Hrow 2 ltac:(lia)) in Hfinal.
  replace (-1 + 1) with 0 in Heq by lia.
  replace (n - (-1) - 1) with n in Heq by lia.
  assert (Hpositive : 0 < n ^ n) by (apply Z.pow_pos_nonneg; lia).
  assert (Hzero : carry * n ^ n = 0) by lia.
  apply Z.mul_eq_0 in Hzero. lia.
Qed.
Lemma complete_assignment__column_exit : forall n board partial flags,
  Zlength partial = n ->
  Forall (Z.ge (n-1)) partial ->
  AlphameticAllLetters n board ->
  AlphameticUsed n partial flags ->
  AlphameticProgress n board (-1) 0 0 partial ->
  AlphameticCandidate n board partial partial.
Proof.
  intros n board partial flags Hlen Hupper Hall [Hinj _] [Hassigned [_ Heq]].
  assert (Hdigits : forall x, 0 <= x < n -> 0 <= Znth x partial (-1)).
  { intros x Hx. destruct (Hall x Hx) as [r [c [Hr [Hc Hletter]]]].
    pose proof (Hassigned r c Hr ltac:(lia)) as Hvalue.
    unfold alphametic_digit in Hvalue. rewrite Hletter in Hvalue. exact Hvalue. }
  assert (Hnat : forall i, (i < length partial)%nat -> 0 <= Z.of_nat i < n).
  { intros i Hi. rewrite Zlength_correct in Hlen. lia. }
  split; [|unfold AlphameticExtends; auto].
  unfold AlphameticSolution. split; [exact Hlen|]. split.
  - apply Forall_forall. intros d Hd.
    apply In_nth with (d := -1) in Hd. destruct Hd as [i [Hi <-]].
    assert (Hnth : Znth (Z.of_nat i) partial (-1) = nth i partial (-1)).
    { unfold Znth. rewrite Nat2Z.id. reflexivity. }
    split.
    + rewrite <- Hnth. apply Hdigits, Hnat; exact Hi.
    + apply Forall_forall with (x := nth i partial (-1)) in Hupper.
      * lia.
      * apply nth_In. exact Hi.
  - split.
    + apply (proj2 (NoDup_nth partial (-1))).
      intros i j Hi Hj Hsame.
      assert (HeqZ : Z.of_nat i = Z.of_nat j).
      { apply Hinj; try (apply Hnat; assumption).
        - apply Hdigits, Hnat; exact Hi.
        - unfold Znth. now rewrite !Nat2Z.id. }
      lia.
    + replace (-1 + 1) with 0 in Heq by lia. simpl in Heq. lia.
Qed.
