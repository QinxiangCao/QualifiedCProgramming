From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(** Ordinary seven-segment digit costs, in the order 0,...,9. *)
Definition DigitCost (d : Z) : Z := Znth d [6;2;5;5;4;5;6;3;7;6] 0.

(** A representation is most-significant digit first. The only representation
    beginning with zero is the singleton representation of zero. *)
Definition DecimalCost (x c : Z) : Prop :=
  exists ds : list Z,
    Forall (fun d => 0 <= d <= 9) ds /\
    (ds = [0] \/ exists d tail, ds = d :: tail /\ 1 <= d <= 9) /\
    fold_left (fun value digit => 10 * value + digit) ds 0 = x /\
    c = sum (map DigitCost ds).

Definition MatchEquation (n a b : Z) : Prop :=
  0 <= a /\ 0 <= b /\
  exists ca cb cc,
    DecimalCost a ca /\ DecimalCost b cb /\ DecimalCost (a+b) cc /\
    ca + cb + cc + 4 = n.

(** Exact finite cardinality through an exhaustive enumeration. Quantification
    covers ALL integer pairs, independently of any implementation bound. *)
Definition MatchSpec (n answer : Z) : Prop :=
  exists solutions : list (Z * Z),
    NoDup solutions /\
    (forall a b, In (a,b) solutions <-> MatchEquation n a b) /\
    answer = Zlength solutions.

(** Cardinality of the lexicographic prefix of the finite square. Both
    rectangles start at zero; the main postcondition removes this square by
    the decimal lower-bound completeness theorem. *)
Definition MatchPrefixCount (n rows col answer : Z) : Prop :=
  exists solutions : list (Z * Z),
    NoDup solutions /\
    (forall a b, In (a,b) solutions <->
      MatchEquation n a b /\
      ((0 <= a < rows /\ 0 <= b < 10000) \/
       (a = rows /\ 0 <= b < col))) /\
    answer = Zlength solutions.

From Stdlib Require Import Lia.
Lemma digit_cost_bounds__final_completeness :
  forall d, 0 <= d <= 9 -> 2 <= DigitCost d <= 7.
Proof.
  intros d Hd.
  assert (d = 0 \/ d = 1 \/ d = 2 \/ d = 3 \/ d = 4 \/
          d = 5 \/ d = 6 \/ d = 7 \/ d = 8 \/ d = 9) as Cases by lia.
  repeat destruct Cases as [Cases | Cases]; subst d; vm_compute; intuition discriminate.
Qed.
Lemma decimal_sum_bound__final_completeness : forall ds,
  Forall (fun d => 0 <= d <= 9) ds ->
  2 * Zlength ds <= sum (map DigitCost ds).
Proof.
  intros ds H. induction H as [|d ds Hd Hds IH].
  - rewrite Zlength_nil. reflexivity.
  - change (2 * Zlength (d :: ds) <= DigitCost d + sum (map DigitCost ds)).
    rewrite Zlength_cons.
    pose proof (digit_cost_bounds__final_completeness d Hd). lia.
Qed.
Lemma decimal_short_value__final_completeness : forall ds,
  Forall (fun d => 0 <= d <= 9) ds -> Zlength ds <= 4 ->
  fold_left (fun value digit => 10 * value + digit) ds 0 < 10000.
Proof.
  intros ds Hdigits Hlen.
  destruct ds as [|d0 [|d1 [|d2 [|d3 [|d4 tail]]]]];
    repeat match goal with
    | H : Forall _ (_ :: _) |- _ => inversion H; clear H
    end;
    rewrite ?Zlength_cons, ?Zlength_nil in Hlen;
    cbn [fold_left]; try lia.
  pose proof (Zlength_nonneg tail). lia.
Qed.
Lemma decimal_cost_lower_bounds__final_completeness :
  forall x c, DecimalCost x c -> 2 <= c /\ (10000 <= x -> 10 <= c).
Proof.
  intros x c [ds [Hdigits [Hcanonical [Hvalue Hcost]]]].
  pose proof (decimal_sum_bound__final_completeness ds Hdigits) as Hsum.
  assert (1 <= Zlength ds) as Hnonempty.
  { destruct Hcanonical as [-> | [d [tail [-> Hd]]]].
    - rewrite Zlength_cons, Zlength_nil. lia.
    - rewrite Zlength_cons. pose proof (Zlength_nonneg tail). lia. }
  split; [lia |]. intros Hlarge.
  assert (5 <= Zlength ds) as Hfive.
  { destruct (Z_le_gt_dec 5 (Zlength ds)); [assumption |].
    pose proof (decimal_short_value__final_completeness ds Hdigits ltac:(lia)). lia. }
  lia.
Qed.
Lemma match_equation_square__final_completeness :
  forall n a b, n <= 24 -> MatchEquation n a b ->
  0 <= a < 10000 /\ 0 <= b < 10000.
Proof.
  intros n a b Hn [Ha [Hb [ca [cb [cc [Hca [Hcb [Hcc Htotal]]]]]]]].
  pose proof (decimal_cost_lower_bounds__final_completeness a ca Hca) as [Hca2 Hca10].
  pose proof (decimal_cost_lower_bounds__final_completeness b cb Hcb) as [Hcb2 Hcb10].
  pose proof (decimal_cost_lower_bounds__final_completeness (a+b) cc Hcc) as [Hcc2 Hcc10].
  assert (a < 10000).
  { destruct (Z_lt_ge_dec a 10000); [assumption |].
    specialize (Hca10 ltac:(lia)). specialize (Hcc10 ltac:(lia)). lia. }
  assert (b < 10000).
  { destruct (Z_lt_ge_dec b 10000); [assumption |].
    specialize (Hcb10 ltac:(lia)). specialize (Hcc10 ltac:(lia)). lia. }
  lia.
Qed.
Lemma fold_lower__counting_transitions : forall ds v,
  Forall (fun d : Z => 0 <= d <= 9) ds -> 0 <= v ->
  v <= fold_left (fun value digit => 10 * value + digit) ds v.
Proof.
  induction ds as [|d ds IH]; intros v Hd Hv; [cbn [fold_left]; lia|].
  change (v <= fold_left (fun value digit => 10 * value + digit) ds (10*v+d)).
  inversion Hd as [|d0 ds0 Hdigit Htail]; subst. specialize (IH (10*v+d) Htail ltac:(lia)). lia.
Qed.
Lemma fold_positive__counting_transitions : forall ds,
  Forall (fun d : Z => 0 <= d <= 9) ds ->
  (exists d tail, ds = d :: tail /\ 1 <= d <= 9) ->
  1 <= fold_left (fun value digit => 10 * value + digit) ds 0.
Proof.
  intros ds Hd [d [tail [-> Hnz]]]. inversion Hd as [|d0 tail0 Hdigit Htail]; subst.
  change (1 <= fold_left (fun value digit => 10 * value + digit) tail d).
  pose proof (fold_lower__counting_transitions tail d Htail ltac:(lia)). lia.
Qed.
Lemma canonical_prefix__counting_transitions : forall ds d,
  (ds ++ [d] = [] \/ exists e tail, ds ++ [d] = e :: tail /\ 1 <= e <= 9) ->
  ds = [] \/ exists e tail, ds = e :: tail /\ 1 <= e <= 9.
Proof.
  intros [|e tail] d H; [left; reflexivity|].
  right. destruct H as [H|[f [rest [H Hf]]]]; simpl in H; inversion H; subst.
  exists f, tail. auto.
Qed.
Lemma positive_decimal_unique__counting_transitions : forall ds1 ds2,
  Forall (fun d : Z => 0 <= d <= 9) ds1 ->
  Forall (fun d : Z => 0 <= d <= 9) ds2 ->
  (ds1 = [] \/ exists d tail, ds1 = d :: tail /\ 1 <= d <= 9) ->
  (ds2 = [] \/ exists d tail, ds2 = d :: tail /\ 1 <= d <= 9) ->
  fold_left (fun value digit => 10 * value + digit) ds1 0 =
  fold_left (fun value digit => 10 * value + digit) ds2 0 -> ds1 = ds2.
Proof.
  induction ds1 using rev_ind; intros ds2 H1 H2 C1 C2 Heq.
  - destruct C2 as [->|C2]; [reflexivity|].
    pose proof (fold_positive__counting_transitions ds2 H2 C2).
    change (0 = fold_left (fun value digit => 10 * value + digit) ds2 0) in Heq. lia.
  - destruct ds2 using rev_ind.
    + destruct C1 as [C1|C1].
      * apply app_eq_nil in C1. destruct C1 as [_ Hbad]. discriminate.
      * pose proof (fold_positive__counting_transitions (ds1 ++ [x]) H1 C1).
        change (fold_left (fun value digit => 10 * value + digit) (ds1 ++ [x]) 0 = 0) in Heq. lia.
    + apply Forall_app in H1. apply Forall_app in H2.
      destruct H1 as [H1 Hx]. destruct H2 as [H2 Hx0].
      inversion Hx; subst. inversion Hx0; subst.
      rewrite !fold_left_app in Heq.
      change (10 * fold_left (fun value digit => 10 * value + digit) ds1 0 + x =
        10 * fold_left (fun value digit => 10 * value + digit) ds2 0 + x0) in Heq.
      assert (Hv : fold_left (fun value digit => 10 * value + digit) ds1 0 =
        fold_left (fun value digit => 10 * value + digit) ds2 0) by lia.
      assert (HxEq : x = x0) by lia.
      f_equal; [|now rewrite HxEq].
      apply IHds1; try assumption.
      * eapply canonical_prefix__counting_transitions; exact C1.
      * eapply canonical_prefix__counting_transitions; exact C2.
Qed.
Lemma canonical_decimal_unique__counting_transitions : forall ds1 ds2,
  Forall (fun d : Z => 0 <= d <= 9) ds1 ->
  Forall (fun d : Z => 0 <= d <= 9) ds2 ->
  (ds1 = [0] \/ exists d tail, ds1 = d :: tail /\ 1 <= d <= 9) ->
  (ds2 = [0] \/ exists d tail, ds2 = d :: tail /\ 1 <= d <= 9) ->
  fold_left (fun value digit => 10 * value + digit) ds1 0 =
  fold_left (fun value digit => 10 * value + digit) ds2 0 -> ds1 = ds2.
Proof.
  intros ds1 ds2 H1 H2 C1 C2 Heq.
  destruct C1 as [->|C1]; destruct C2 as [->|C2]; try reflexivity.
  - pose proof (fold_positive__counting_transitions ds2 H2 C2).
    change (0 = fold_left (fun value digit => 10 * value + digit) ds2 0) in Heq. lia.
  - pose proof (fold_positive__counting_transitions ds1 H1 C1).
    change (fold_left (fun value digit => 10 * value + digit) ds1 0 = 0) in Heq. lia.
  - apply positive_decimal_unique__counting_transitions; auto.
Qed.
Lemma decimal_cost_functional__counting_transitions : forall x c1 c2,
  DecimalCost x c1 -> DecimalCost x c2 -> c1 = c2.
Proof.
  intros x c1 c2 [ds1 [H1 [C1 [V1 S1]]]] [ds2 [H2 [C2 [V2 S2]]]].
  assert (ds1 = ds2) by (eapply canonical_decimal_unique__counting_transitions; eauto; lia).
  subst. congruence.
Qed.
Lemma equation_from_table__counting_transitions : forall n a b ca cb cc,
  0 <= a < 10000 -> 0 <= b < 10000 ->
  DecimalCost a ca -> DecimalCost b cb -> DecimalCost (a+b) cc ->
  (MatchEquation n a b <-> ca+cb+cc+4=n).
Proof.
  intros n a b ca cb cc Ha Hb Hca Hcb Hcc. split.
  - intros [_ [_ [ca' [cb' [cc' [Ha' [Hb' [Hc' Heq]]]]]]]].
    pose proof (decimal_cost_functional__counting_transitions a ca' ca Ha' Hca).
    pose proof (decimal_cost_functional__counting_transitions b cb' cb Hb' Hcb).
    pose proof (decimal_cost_functional__counting_transitions (a+b) cc' cc Hc' Hcc). lia.
  - intros Heq. unfold MatchEquation. split; [lia|]. split; [lia|].
    exists ca, cb, cc. auto.
Qed.
Lemma prefix_hit__counting_transitions : forall n a b answer,
  0 <= a < 10000 -> 0 <= b < 10000 ->
  MatchPrefixCount n a b answer -> MatchEquation n a b ->
  MatchPrefixCount n a (b+1) (answer+1).
Proof.
  intros n a b answer Ha Hb [solutions [Hnd [Hmem Hlen]]] Hhit.
  exists ((a,b)::solutions). split.
  - constructor; [|exact Hnd]. intro Hin.
    apply (proj1 (Hmem a b)) in Hin. destruct Hin as [_ Hdom]. lia.
  - split.
    + intros x y. simpl. rewrite Hmem. split.
      * intros [Heq|[Heq Hdom]].
        -- inversion Heq; subst. split; [exact Hhit|]. right. lia.
        -- split; [exact Heq|]. destruct Hdom as [Hdom|Hdom]; [left|right]; lia.
      * intros [Heq Hdom]. destruct (Z.eq_dec x a) as [Hxa|Hxa];
          destruct (Z.eq_dec y b) as [Hyb|Hyb].
        -- left. subst. reflexivity.
        -- right. split; [exact Heq|]. destruct Hdom as [Hdom|Hdom]; [left|right]; lia.
        -- right. split; [exact Heq|]. destruct Hdom as [Hdom|Hdom]; [left|right]; lia.
        -- right. split; [exact Heq|]. destruct Hdom as [Hdom|Hdom]; [left|right]; lia.
    + rewrite Zlength_cons. lia.
Qed.
Lemma prefix_miss__counting_transitions : forall n a b answer,
  0 <= a < 10000 -> 0 <= b < 10000 ->
  MatchPrefixCount n a b answer -> ~MatchEquation n a b ->
  MatchPrefixCount n a (b+1) answer.
Proof.
  intros n a b answer Ha Hb [solutions [Hnd [Hmem Hlen]]] Hmiss.
  exists solutions. split; [exact Hnd|]. split; [|exact Hlen].
  intros x y. rewrite Hmem. split.
  - intros [Heq Hdom]. split; [exact Heq|]. destruct Hdom as [Hdom|Hdom]; [left|right]; lia.
  - intros [Heq Hdom]. split; [exact Heq|].
    destruct Hdom as [Hdom|[Hxa Hy]]; [left; exact Hdom|].
    right. split; [exact Hxa|].
    assert (y <> b) by (intro Hyb; subst; contradiction). lia.
Qed.
Lemma prefix_empty__invariant_boundaries : forall n,
  MatchPrefixCount n 0 0 0.
Proof.
  intros n. exists nil. split; [constructor|]. split.
  - intros a b. simpl. split; [contradiction|]. intros [_ H]. lia.
  - reflexivity.
Qed.
Lemma prefix_row__invariant_boundaries : forall n a answer,
  0 <= a < 10000 -> MatchPrefixCount n a 10000 answer ->
  MatchPrefixCount n (a+1) 0 answer.
Proof.
  intros n a answer Ha [solutions [Hnd [Hin Hlen]]].
  exists solutions. split; [exact Hnd|]. split; [|exact Hlen].
  intros x y. rewrite Hin. split.
  - intros [He Hdom]. split; [exact He|]. left. lia.
  - intros [He Hdom]. split; [exact He|].
    destruct Hdom as [Hdom|Hdom]; [|lia].
    destruct (Z_lt_ge_dec x a); [left|right]; lia.
Qed.
Lemma decimal_singleton__decimal_table_steps : forall d,
  0 <= d <= 9 -> DecimalCost d (DigitCost d).
Proof.
  intros d Hd. exists [d]. split.
  - constructor; [exact Hd | constructor].
  - split.
    + destruct (Z.eq_dec d 0) as [-> | Hnz].
      * left; reflexivity.
      * right; exists d, []; split; [reflexivity | lia].
    + simpl. split; [lia | unfold sum; simpl; lia].
Qed.
Lemma div_bounds__decimal_table_steps : forall k, 1 <= k ->
  ((0 <= Z.quot k 10 /\ Z.quot k 10 < k) /\ 0 <= Z.rem k 10) /\ Z.rem k 10 <= 9.
Proof.
  intros k Hk.
  rewrite Z.quot_div_nonneg by lia.
  rewrite Z.rem_mod_nonneg by lia.
  pose proof (Z.mod_pos_bound k 10 ltac:(lia)) as Hmod.
  assert (Hlo : 0 <= k/10) by (apply Z.div_pos; lia).
  assert (Hhi : k/10 < k) by (apply Z.div_lt_upper_bound; lia).
  lia.
Qed.
Lemma decimal_append_digit__decimal_table_steps : forall x c d,
  1 <= x -> DecimalCost x c -> 0 <= d <= 9 ->
  DecimalCost (10*x+d) (c+DigitCost d).
Proof.
  intros x c d Hx [ds [Hdigits [Hhead [Hvalue Hcost]]]] Hd.
  exists (ds ++ [d]). split.
  - apply Forall_app; split; [exact Hdigits | constructor; [exact Hd | constructor]].
  - split.
    + destruct Hhead as [Hzero | [h [tail [Hds Hh]]]].
      * subst ds. simpl in Hvalue. lia.
      * right; exists h, (tail ++ [d]); subst ds; auto.
    + split.
      * rewrite fold_left_app, Hvalue. reflexivity.
      * rewrite map_app, sum_app. change (c + DigitCost d = sum (map DigitCost ds) + (DigitCost d + 0)). lia.
Qed.
Lemma table_extend_small__decimal_table_steps : forall i q retval,
  0 <= i < 10 -> Zlength q = i -> retval = DigitCost i ->
  2 <= retval <= 7 ->
  (forall j, 0 <= j < i -> (DecimalCost j (Znth j q 0) /\ 2 <= Znth j q 0) /\ Znth j q 0 <= 7*(j+1)) ->
  forall j, 0 <= j < i+1 ->
  (DecimalCost j (Znth j (q++[retval]) 0) /\ 2 <= Znth j (q++[retval]) 0) /\
  Znth j (q++[retval]) 0 <= 7*(j+1).
Proof.
  intros i q retval Hi Hlen Hret Hbound Hold j Hj.
  destruct (Z_lt_dec j i) as [Hji | Hji].
  - rewrite app_Znth1 by lia. apply Hold; lia.
  - assert (j=i) by lia. subst j.
    rewrite app_Znth2 by lia. rewrite Hlen, Z.sub_diag, Znth0_cons.
    split; [split | lia]; [rewrite Hret; apply decimal_singleton__decimal_table_steps; lia | lia].
Qed.
Lemma table_extend_large__decimal_table_steps : forall i q retval,
  10 <= i -> Zlength q = i ->
  0 <= i/10 < i -> 0 <= i mod 10 <= 9 ->
  retval = DigitCost (i mod 10) -> 2 <= retval <= 7 ->
  (forall j, 0 <= j < i -> (DecimalCost j (Znth j q 0) /\ 2 <= Znth j q 0) /\ Znth j q 0 <= 7*(j+1)) ->
  forall j, 0 <= j < i+1 ->
  (DecimalCost j (Znth j (q++[Znth (i/10) q 0+retval]) 0) /\ 2 <= Znth j (q++[Znth (i/10) q 0+retval]) 0) /\
  Znth j (q++[Znth (i/10) q 0+retval]) 0 <= 7*(j+1).
Proof.
  intros i q retval Hi Hlen Hdiv Hmod Hret Hbound Hold j Hj.
  destruct (Z_lt_dec j i) as [Hji | Hji].
  - rewrite app_Znth1 by lia. apply Hold; lia.
  - assert (j=i) by lia. subst j.
    rewrite app_Znth2 by lia. rewrite Hlen, Z.sub_diag, Znth0_cons.
    pose proof (Hold (i/10) Hdiv) as [[Hcost Hlo] Hhi].
    assert (Hpos : 1 <= i/10) by (apply Z.div_le_lower_bound; lia).
    pose proof (Z.div_mod i 10 ltac:(lia)) as Hid.
    split; [split | lia]; [|lia].
    replace i with (10*(i/10)+i mod 10) at 1 by lia.
    rewrite Hret. apply decimal_append_digit__decimal_table_steps; assumption.
Qed.
