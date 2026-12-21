From Stdlib Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SumLib Require Import Sum ZRange FiniteExtra.
From SimpleC.EE.LLM_bench.Algorithms.lucas_theorem Require Export lucas_theorem_lib.
Import ListNotations.
Local Open Scope Z_scope.

(** Interpret the least-significant-first limbs written by the C implementation. *)
Definition P1066LimbValue (limbs : list Z) : Z :=
  fold_right (fun digit rest => digit + 1000000 * rest) 0 limbs.

(** Count exactly the qualifying digit sequences. Each sublist of the ordered
    positive digit range is a different strictly increasing numeral. Its
    leading digit and length determine whether it fits the binary width. *)
Definition P1066Count (k w : Z) : Z :=
  Zlength (filter (fun ds =>
    (2 <=? Zlength ds) &&
    (hd 0 ds * (2 ^ (k * (Zlength ds - 1))) <? 2 ^ w))%bool
    (sublists (Zrange 1 (2 ^ k)))).

(** A binomial table whose entries up to [limit] have been calculated. *)
Definition P1066BinomialPrefix (upper limit : Z) (rows : list (list Z)) : Prop :=
  forall j, 0 <= j <= limit ->
    let limbs := Znth j rows [] in
    Forall (fun limb => 0 <= limb < 1000000) limbs /\
    P1066LimbValue limbs = LucasBinomialCoefficient upper j.

(** Sum the binomial coefficients for completed full-digit lengths. *)
Definition P1066FullLengths (upper next : Z) : Z :=
  SumLib.Sum.sum (fun j => 2 <= j < next) (LucasBinomialCoefficient upper).


Lemma binomial_prefix_after_division__division_exit :
  forall available col rows quotient product remainder,
    quotient = Znth col rows [] ->
    Zlength quotient = 27 ->
    Zlength product = 27 ->
    P1066BinomialPrefix available (col - 1) rows ->
    Forall (Z.le 0) quotient ->
    Forall (Z.ge 999999) quotient ->
    1 <= col ->
    0 <= remainder < col ->
    P1066LimbValue (sublist 0 27 quotient) * col + remainder =
      P1066LimbValue (sublist 0 27 product) ->
    P1066LimbValue product = col * LucasBinomialCoefficient available col ->
    P1066BinomialPrefix available col rows.
Proof.
  intros available col rows quotient product remainder Hquotient Hql Hpl
    Hprefix Hnonneg Hupper Hcol Hremainder Hdivision Hproduct.
  rewrite (sublist_self quotient 27 ltac:(lia)),
    (sublist_self product 27 ltac:(lia)), Hproduct in Hdivision.
  assert (Hvalue :
    P1066LimbValue quotient = LucasBinomialCoefficient available col).
  {
    destruct (Z.lt_trichotomy (P1066LimbValue quotient)
      (LucasBinomialCoefficient available col)) as [Hlt | [Heq | Hgt]].
    - assert (col * (P1066LimbValue quotient + 1) <=
          col * LucasBinomialCoefficient available col).
      { apply Z.mul_le_mono_nonneg_l; lia. }
      nia.
    - exact Heq.
    - assert (col * (LucasBinomialCoefficient available col + 1) <=
          col * P1066LimbValue quotient).
      { apply Z.mul_le_mono_nonneg_l; lia. }
      nia.
  }
  unfold P1066BinomialPrefix in *.
  intros j Hj.
  destruct (Z.eq_dec j col) as [-> | Hneq].
  - rewrite <- Hquotient.
    split; [| exact Hvalue].
    apply Forall_forall.
    intros x Hin.
    apply Forall_forall with (x := x) in Hnonneg; [| exact Hin].
    apply Forall_forall with (x := x) in Hupper; [| exact Hin].
    apply Z.ge_le in Hupper. lia.
  - apply Hprefix. lia.
Qed.
Lemma radix_filter_ext__final_count {A} (f g : A -> bool) (xs : list A) :
  (forall x, In x xs -> f x = g x) -> filter f xs = filter g xs.
Proof.
  intros H. induction xs as [|x xs IH]; simpl in *; [reflexivity|].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity|].
  intros y Hy. apply H. auto.
Qed.
Lemma radix_filter_false__final_count {A} (xs : list A) : filter (fun _ => false) xs = [].
Proof. induction xs; simpl; auto. Qed.
Lemma radix_filter_map__final_count {A B} (f : B -> bool) (g : A -> B) xs :
  filter f (map g xs) = map g (filter (fun x => f (g x)) xs).
Proof.
  induction xs as [|x xs IH]; simpl; auto.
  destruct (f (g x)); simpl; now rewrite IH.
Qed.
Lemma radix_filter_partition__final_count {A} (f g : A -> bool) (xs : list A) :
  (forall x, In x xs -> (f x && g x)%bool = false) ->
  length (filter (fun x => (f x || g x)%bool) xs) =
  (length (filter f xs) + length (filter g xs))%nat.
Proof.
  intros H. induction xs as [|x xs IH]; simpl in *; [reflexivity|].
  specialize (IH (fun y Hy => H y (or_intror Hy))).
  specialize (H x (or_introl eq_refl)).
  destruct (f x), (g x); simpl in *; try discriminate; lia.
Qed.
Lemma radix_filter_difference__final_count {A} (f g : A -> bool) (xs : list A) :
  length (filter f xs) =
  (length (filter (fun x => (f x && g x)%bool) xs) +
   length (filter (fun x => (f x && negb (g x))%bool) xs))%nat.
Proof.
  induction xs as [|x xs IH]; simpl; [reflexivity|].
  destruct (f x), (g x); simpl in *; lia.
Qed.
Lemma radix_sublists_length_nat__final_count {A} (xs : list A) (j : nat) :
  length (filter (fun ys => Nat.eqb (length ys) j) (sublists xs)) =
  LucasNatBinomial (length xs) j.
Proof.
  revert j. induction xs as [|x xs IH]; intro j.
  - destruct j; reflexivity.
  - cbn [sublists length LucasNatBinomial].
    rewrite filter_app, length_app, radix_filter_map__final_count, length_map.
    destruct j as [|j].
    + rewrite (radix_filter_ext__final_count (fun ys : list A => Nat.eqb (length (x::ys)) 0) (fun _ => false)).
      2: intros; reflexivity.
      rewrite radix_filter_false__final_count, IH, lucas_nat_binomial_zero__digit_final_residue. reflexivity.
    + cbn [length Nat.eqb]. rewrite !IH. lia.
Qed.
Lemma radix_sublists_length__final_count {A} (xs : list A) j :
  0 <= j ->
  Zlength (filter (fun ys => Zlength ys =? j) (sublists xs)) =
  LucasBinomialCoefficient (Zlength xs) j.
Proof.
  intros Hj. unfold LucasBinomialCoefficient.
  rewrite !Zlength_correct, Nat2Z.id.
  rewrite (radix_filter_ext__final_count _ (fun ys => Nat.eqb (length ys) (Z.to_nat j))).
  - now rewrite radix_sublists_length_nat__final_count.
  - intros ys _. rewrite Zlength_correct.
    rewrite <- (Z2Nat.id j) at 1 by lia.
    destruct (Z.eqb_spec (Z.of_nat (length ys)) (Z.of_nat (Z.to_nat j))), (Nat.eqb_spec (length ys) (Z.to_nat j)); try reflexivity; lia.
Qed.
Lemma radix_zrange_length__final_count low high :
  low <= high -> Zlength (Zrange low high) = high-low.
Proof.
  assert (H : forall n low, length (Zrange_aux low n) = n).
  { induction n; intros; simpl; auto. }
  intros. unfold Zrange. rewrite Zlength_correct, H, Z2Nat.id; lia.
Qed.
Lemma radix_sublists_len_bound__final_count {A} (xs ys : list A) :
  In ys (sublists xs) -> Zlength ys <= Zlength xs.
Proof.
  revert ys. induction xs as [|x xs IH]; intros ys Hin.
  - simpl in Hin. destruct Hin as [<-|[]]. lia.
  - cbn [sublists] in Hin. apply in_app_or in Hin as [Hin | Hin].
    + apply IH in Hin. rewrite !Zlength_correct in *. simpl. lia.
    + apply in_map_iff in Hin as [zs [<- Hin]].
      apply IH in Hin. rewrite !Zlength_correct in *. simpl. lia.
Qed.
Lemma radix_sublists_full_lengths__final_count {A} (xs : list A) next :
  2 <= next ->
  Zlength (filter (fun ys => ((2 <=? Zlength ys) && (Zlength ys <? next))%bool)
    (sublists xs)) = P1066FullLengths (Zlength xs) next.
Proof.
  intros Hnext. replace next with (2 + Z.of_nat (Z.to_nat (next - 2))) by lia.
  generalize (Z.to_nat (next - 2)) as n. intros n.
  induction n as [|n IH].
  - change (2 + Z.of_nat 0%nat) with 2.
    rewrite (radix_filter_ext__final_count _ (fun _ => false)).
    2: { intros ys _. destruct (Z.leb_spec0 2 (Zlength ys)); simpl; auto.
         destruct (Z.ltb_spec0 (Zlength ys) 2); simpl; [lia|reflexivity]. }
    rewrite radix_filter_false__final_count. unfold P1066FullLengths.
    rewrite sum_Z_range_empty by lia. reflexivity.
  - rewrite Nat2Z.inj_succ.
    replace (2 + Z.succ (Z.of_nat n)) with ((2 + Z.of_nat n)+1) by lia.
    set (i := 2 + Z.of_nat n) in *.
    rewrite (radix_filter_ext__final_count _ (fun ys =>
      (((2 <=? Zlength ys) && (Zlength ys <? i)) || (Zlength ys =? i))%bool)).
    2: { intros ys _. assert (2 <= i) by (unfold i; lia).
         destruct (Z.leb_spec0 2 (Zlength ys)),
                  (Z.ltb_spec0 (Zlength ys) (i+1)),
                  (Z.ltb_spec0 (Zlength ys) i),
                  (Z.eqb_spec (Zlength ys) i); simpl; try reflexivity; lia. }
    rewrite Zlength_correct, radix_filter_partition__final_count.
    2: { intros ys _. destruct (Z.leb_spec0 2 (Zlength ys)),
                  (Z.ltb_spec0 (Zlength ys) i),
                  (Z.eqb_spec (Zlength ys) i); simpl; try reflexivity; lia. }
    rewrite Nat2Z.inj_add, <- !Zlength_correct, IH, radix_sublists_length__final_count by (unfold i; lia).
    unfold P1066FullLengths. rewrite sum_Z_range_extend_right by (unfold i; lia).
    reflexivity.
Qed.
Lemma radix_cutoff_aux__final_count (prefix : nat) low (suffix : list Z) cut j :
  low + Z.of_nat prefix <= cut -> 1 <= j ->
  filter (fun ys => ((Zlength ys =? j) && (cut <=? hd 0 ys))%bool)
    (sublists (Zrange_aux low prefix ++ suffix)) =
  filter (fun ys => ((Zlength ys =? j) && (cut <=? hd 0 ys))%bool)
    (sublists suffix).
Proof.
  revert low. induction prefix as [|n IH]; intros low Hcut Hj; [reflexivity|].
  cbn [Zrange_aux app sublists].
  rewrite filter_app, radix_filter_map__final_count, IH by (rewrite Nat2Z.inj_succ in Hcut; lia || exact Hj).
  rewrite (radix_filter_ext__final_count (fun ys : list Z =>
    ((Zlength (low::ys) =? j) && (cut <=? hd 0 (low::ys)))%bool) (fun _ => false)).
  - now rewrite radix_filter_false__final_count, app_nil_r.
  - intros ys _. simpl hd. destruct (Z.leb_spec0 cut low); simpl.
    + rewrite Nat2Z.inj_succ in Hcut. lia.
    + now destruct (Zlength (low :: ys) =? j).
Qed.
Lemma radix_cutoff__final_count low high cut j :
  1 <= j -> low <= cut <= high ->
  Zlength (filter (fun ys => ((Zlength ys =? j) && (cut <=? hd 0 ys))%bool)
    (sublists (Zrange low high))) =
  LucasBinomialCoefficient (high-cut) j.
Proof.
  intros Hj Hcut.
  assert (Happ : Zrange low high = Zrange low cut ++ Zrange cut high).
  { unfold Zrange.
    replace (high-low) with ((cut-low) + (high-cut)) by lia.
    rewrite Z2Nat.inj_add by lia.
    rewrite Zrange_aux_app.
    replace (low + Z.of_nat (Z.to_nat (cut - low))) with cut by lia.
    reflexivity. }
  rewrite Happ. unfold Zrange at 1.
  rewrite radix_cutoff_aux__final_count by lia.
  rewrite (radix_filter_ext__final_count _ (fun ys => Zlength ys =? j)).
  - rewrite radix_sublists_length__final_count, radix_zrange_length__final_count by lia. reflexivity.
  - intros [|x xs] Hin.
    + simpl Zlength. destruct (Z.eqb_spec (Zlength ([] : list Z)) j).
      * rewrite Zlength_nil in e. lia.
      * reflexivity.
    + pose proof (sublists_incl _ _ Hin x (or_introl eq_refl)) as Hx.
      apply In_Zrange in Hx.
      change (((Zlength (x::xs) =? j) && (cut <=? x))%bool = (Zlength (x::xs) =? j)).
      destruct (Z.leb_spec0 cut x), (Zlength (x::xs) =? j); simpl; try reflexivity; lia.
Qed.
Lemma radix_partial__final_count low high cut j :
  1 <= j -> low <= cut <= high ->
  Zlength (filter (fun ys => ((Zlength ys =? j) && (hd 0 ys <? cut))%bool)
    (sublists (Zrange low high))) =
  LucasBinomialCoefficient (high-low) j - LucasBinomialCoefficient (high-cut) j.
Proof.
  intros Hj Hcut.
  pose proof (radix_filter_difference__final_count (fun ys => Zlength ys =? j)
    (fun ys => cut <=? hd 0 ys) (sublists (Zrange low high))) as Hpart.
  apply (f_equal Z.of_nat) in Hpart.
  rewrite Nat2Z.inj_add, <- !Zlength_correct in Hpart.
  rewrite radix_sublists_length__final_count, radix_zrange_length__final_count, radix_cutoff__final_count in Hpart by lia.
  rewrite (radix_filter_ext__final_count (fun ys =>
    ((Zlength ys =? j) && negb (cut <=? hd 0 ys))%bool)
    (fun ys => ((Zlength ys =? j) && (hd 0 ys <? cut))%bool)) in Hpart.
  - lia.
  - intros ys _. destruct (Z.leb_spec0 cut (hd 0 ys)), (Z.ltb_spec0 (hd 0 ys) cut);
      simpl; try reflexivity; lia.
Qed.
Lemma radix_width_classification__final_count k w full spare j lead :
  1 <= k -> 0 <= full -> 0 <= spare < k -> w = k * full + spare ->
  2 <= j -> 1 <= lead < 2^k ->
  lead * 2^(k*(j-1)) < 2^w <-> j <= full \/ (j = full+1 /\ lead < 2^spare).
Proof.
  intros Hk Hfull Hsp Hw Hj Hlead.
  assert (Hexp : 0 <= k*(j-1)) by nia.
  assert (Hpos : 0 < 2^(k*(j-1))) by (apply Z.pow_pos_nonneg; lia).
  destruct (Z_lt_le_dec full j) as [Ha|Ha].
  - destruct (Z.eq_dec j (full+1)) as [He|He].
    + replace w with (k*(j-1) + spare) by nia.
      rewrite Z.pow_add_r by lia. nia.
    + assert (Hbelow : w <= k*(j-1)) by nia.
      assert (0 <= w) by nia.
      pose proof (Z.pow_le_mono_r 2 w (k*(j-1)) ltac:(lia) ltac:(lia)).
      nia.
  - assert (HB : k*(j-1)+k <= w) by nia.
    assert (0 <= k*(j-1)+k) by lia.
    pose proof (Z.pow_le_mono_r 2 (k*(j-1)+k) w ltac:(lia) ltac:(lia)) as HP.
    rewrite Z.pow_add_r in HP by lia. nia.
Qed.
Lemma radix_head_bounds__final_count low high ys :
  In ys (sublists (Zrange low high)) -> 1 <= Zlength ys ->
  low <= hd 0 ys < high.
Proof.
  intros Hin Hlen. destruct ys as [|x xs].
  - rewrite Zlength_nil in Hlen. lia.
  - apply In_Zrange. eapply sublists_incl; [exact Hin|]. now left.
Qed.
Lemma radix_formula__final_count k w full spare :
  1 <= k -> 0 <= full -> 0 <= spare < k -> w = k * full + spare ->
  let available := 2^k-1 in
  let next := Z.max 2 (Z.min full available+1) in
  P1066Count k w =
  P1066FullLengths available next +
  (if ((0 <? spare) && (1 <=? full) && (full <? available))%bool
   then LucasBinomialCoefficient available (full+1) -
        LucasBinomialCoefficient (2^k-2^spare) (full+1)
   else 0).
Proof.
  intros Hk Hfull Hsp Hw available next.
  set (guard := ((0 <? spare) && (1 <=? full) && (full <? available))%bool).
  set (xs := Zrange 1 (2^k)).
  set (f := fun ys : list Z => ((2 <=? Zlength ys) && (Zlength ys <? next))%bool).
  set (part := fun ys : list Z => ((Zlength ys =? full+1) && (hd 0 ys <? 2^spare))%bool).
  set (g := fun ys : list Z => (guard && part ys)%bool).
  assert (HA : 1 <= 2^k) by (pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)); lia).
  assert (HL : Zlength xs = available) by (unfold xs, available; apply radix_zrange_length__final_count; lia).
  assert (Hg : guard = true <-> 0 < spare /\ 1 <= full /\ full < available).
  { unfold guard. rewrite !Bool.andb_true_iff, !Z.ltb_lt, Z.leb_le. tauto. }
  assert (Hf : forall j, 2 <= j -> j <= available -> (j < next <-> j <= full)).
  { unfold next. intros; lia. }
  unfold P1066Count. fold xs.
  rewrite (radix_filter_ext__final_count _ (fun ys => (f ys || g ys)%bool)).
  2: {
    intros ys Hin.
    apply Bool.eq_true_iff_eq.
    pose proof (radix_sublists_len_bound__final_count xs ys Hin) as HB.
    rewrite HL in HB.
    unfold f, g, part.
    rewrite Bool.orb_true_iff, !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq, Hg.
    destruct (Z_lt_le_dec (Zlength ys) 2) as [Hs|Hs].
    - split; intros HH; [lia|]. destruct HH as [[? ?]|[[? [? ?]] [? ?]]]; lia.
    - pose proof (radix_head_bounds__final_count 1 (2^k) ys Hin ltac:(lia)) as Hlead.
      rewrite (radix_width_classification__final_count k w full spare _ _ Hk Hfull Hsp Hw Hs Hlead).
      rewrite (Hf (Zlength ys)) by lia.
      split.
      + intros [_ [HH|[HE HT]]].
        * left. tauto.
        * right.
          assert (0 < spare).
          { destruct (Z.eq_dec spare 0) as [->|]; simpl in HT; lia. }
          lia.
      + intros [[? ?]|[[? [? ?]] [? ?]]]; tauto.
  }
  rewrite Zlength_correct, radix_filter_partition__final_count.
  2: {
    intros ys Hin.
    apply Bool.not_true_is_false. unfold f, g, part.
    rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt, Z.eqb_eq, Hg.
    pose proof (radix_sublists_len_bound__final_count xs ys Hin) as HB.
    rewrite HL in HB. intros [[H2 HH] [[? [? ?]] [HE ?]]].
    apply (Hf (Zlength ys) H2 HB) in HH. lia.
  }
  rewrite Nat2Z.inj_add, <- !Zlength_correct.
  unfold f. rewrite radix_sublists_full_lengths__final_count, HL by (unfold next; lia).
  destruct guard eqn:HE; simpl.
  - pose proof (proj1 Hg eq_refl) as [Hs [Hfull' Hav]].
    assert (HC : 1 <= 2^spare <= 2^k).
    { pose proof (Z.pow_pos_nonneg 2 spare ltac:(lia) ltac:(lia)).
      pose proof (Z.pow_le_mono_r 2 spare k ltac:(lia) ltac:(lia)).
      lia. }
    unfold g. simpl. unfold part, xs.
    rewrite radix_partial__final_count by lia. reflexivity.
  - unfold g. simpl.
    rewrite radix_filter_false__final_count, Zlength_nil. reflexivity.
Qed.
Lemma radix_formula_divmod__final_count k w :
  1 <= k -> 0 <= w ->
  let full := w/k in let spare := w mod k in
  let available := 2^k-1 in
  let next := Z.max 2 (Z.min full available+1) in
  P1066Count k w =
  P1066FullLengths available next +
  (if ((0 <? spare) && (1 <=? full) && (full <? available))%bool
   then LucasBinomialCoefficient available (full+1) -
        LucasBinomialCoefficient (2^k-2^spare) (full+1)
   else 0).
Proof.
  intros Hk Hw. apply radix_formula__final_count.
  - exact Hk.
  - apply Z.div_pos; lia.
  - apply Z.mod_pos_bound; lia.
  - apply Z.div_mod; lia.
Qed.
Lemma multiply_binomial_power__multiply_exit n :
  forall j, Z.of_nat (LucasNatBinomial n j) <= 2 ^ Z.of_nat n.
Proof.
  induction n as [|n IH]; intros [|j].
  - reflexivity.
  - discriminate.
  - rewrite lucas_nat_binomial_zero__digit_final_residue.
    pose proof (Z.pow_pos_nonneg 2 (Z.of_nat (S n)) ltac:(lia) ltac:(lia)).
    lia.
  - cbn [LucasNatBinomial].
    rewrite Nat2Z.inj_add, Nat2Z.inj_succ, Z.pow_succ_r by lia.
    pose proof (IH j).
    pose proof (IH (S j)).
    lia.
Qed.
Lemma multiply_product_bound__multiply_exit n j factor :
  0 <= n <= 511 -> 0 <= factor <= 511 ->
  LucasBinomialCoefficient n j * factor < 1000000^27.
Proof.
  intros Hn Hfactor.
  unfold LucasBinomialCoefficient.
  pose proof (multiply_binomial_power__multiply_exit (Z.to_nat n) (Z.to_nat j)) as Hb.
  rewrite Z2Nat.id in Hb by lia.
  pose proof (Z.pow_le_mono_r 2 n 511 ltac:(lia) ltac:(lia)).
  assert (2^511 * 511 < 1000000^27) by (vm_compute; reflexivity).
  nia.
Qed.
Lemma multiply_nonnegative_limbs__multiply_exit limbs :
  Forall (Z.le 0) limbs -> 0 <= P1066LimbValue limbs.
Proof.
  induction 1 as [|digit limbs Hdigit Hlimbs IH].
  - reflexivity.
  - change (0 <= digit + 1000000 * P1066LimbValue limbs). lia.
Qed.
Lemma radix_binomial_step_clamped__multiply_exit n j :
  0 <= n -> 1 <= j ->
  LucasBinomialCoefficient n j * j =
  LucasBinomialCoefficient n (j-1) * Z.max 0 (n-j+1).
Proof.
  intros Hn Hj. unfold LucasBinomialCoefficient.
  destruct (Z_le_gt_dec j n) as [Hjn|Hjn].
  - pose proof (lucas_nat_binomial_step__digit_final_residue
      (Z.to_nat n) (Z.to_nat (j-1)) ltac:(lia)) as Hstep.
    apply (f_equal Z.of_nat) in Hstep.
    rewrite !Nat2Z.inj_mul in Hstep.
    replace (S (Z.to_nat (j-1))) with (Z.to_nat j) in Hstep by lia.
    rewrite Nat2Z.inj_sub in Hstep by lia.
    rewrite !Z2Nat.id in Hstep by lia.
    rewrite Z.max_r by lia.
    replace (n - j + 1) with (n - (j - 1)) by lia.
    exact Hstep.
  - rewrite Z.max_l by lia.
    rewrite lucas_nat_binomial_above__digit_final_residue by lia.
    lia.
Qed.
Lemma unchanged_slice__divide_step (row : list Z) i value lo hi :
  0 <= i < Zlength row -> 0 <= lo <= hi -> hi <= Zlength row ->
  (i < lo \/ hi <= i) ->
  sublist lo hi (replace_Znth i value row) = sublist lo hi row.
Proof.
  intros Hi Hbounds Hhi Houtside.
  assert (Hleft : Zlength (sublist lo hi (replace_Znth i value row)) = hi - lo).
  { apply Zlength_sublist; rewrite ?Zlength_replace_Znth; lia. }
  assert (Hright : Zlength (sublist lo hi row) = hi - lo).
  { apply Zlength_sublist; lia. }
  apply (nth_ext _ _ 0 0).
  - rewrite Zlength_correct in Hleft, Hright. lia.
  - intros n Hn.
    assert (Hindex : 0 <= Z.of_nat n < hi - lo).
    { rewrite Zlength_correct in Hleft. lia. }
    change (nth n (sublist lo hi (replace_Znth i value row)) 0 =
            nth n (sublist lo hi row) 0).
    replace n with (Z.to_nat (Z.of_nat n)) by lia.
    change (Znth (Z.of_nat n) (sublist lo hi (replace_Znth i value row)) 0 =
            Znth (Z.of_nat n) (sublist lo hi row) 0).
    rewrite !Znth_sublist by lia.
    apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma preserve_digits__divide_step (P : Z -> Prop) (row : list Z) i value :
  0 <= i < Zlength row -> Forall P row -> P value ->
  Forall P (replace_Znth i value row).
Proof.
  intros Hi HP Hv. apply Forall_nth.
  intros n d Hn.
  assert (Hindex : 0 <= Z.of_nat n < Zlength row).
  { rewrite <- (Zlength_replace_Znth row i value).
    rewrite Zlength_correct. lia. }
  replace n with (Z.to_nat (Z.of_nat n)) by lia.
  change (P (Znth (Z.of_nat n) (replace_Znth i value row) d)).
  destruct (Z.eq_dec i (Z.of_nat n)) as [-> | Hne].
  - rewrite Znth_replace_Znth_Same by lia. exact Hv.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply (proj1 (Forall_nth P row)); [exact HP |].
    rewrite Zlength_correct in Hindex. lia.
Qed.
Lemma limb_suffix_step__divide_step (row : list Z) i :
  0 <= i < 27 -> Zlength row = 27 ->
  P1066LimbValue (sublist i 27 row) =
  Znth i row 0 + 1000000 * P1066LimbValue (sublist (i+1) 27 row).
Proof.
  intros Hi Hlen.
  rewrite (sublist_split i 27 (i+1) row) by lia.
  rewrite (sublist_single 0 i row) by lia.
  reflexivity.
Qed.
Lemma division_transition__divide_step (row product : list Z) i divisor rem :
  0 <= i < 27 -> Zlength row = 27 -> Zlength product = 27 ->
  0 < divisor -> 0 <= rem < divisor ->
  Forall (Z.le 0) row -> Forall (Z.ge 999999) row ->
  sublist 0 (i+1) row = sublist 0 (i+1) product ->
  P1066LimbValue (sublist (i+1) 27 row) * divisor + rem =
    P1066LimbValue (sublist (i+1) 27 product) ->
  let dividend := rem * 1000000 + Znth i row 0 in
  let digit := Z.quot dividend divisor in
  let after := replace_Znth i digit row in
  (0 <= Z.rem dividend divisor < divisor) /\
  Forall (Z.le 0) after /\ Forall (Z.ge 999999) after /\
  sublist 0 i after = sublist 0 i product /\
  P1066LimbValue (sublist i 27 after) * divisor + Z.rem dividend divisor =
    P1066LimbValue (sublist i 27 product).
Proof.
  intros Hi Hrow Hproduct Hdiv Hrem Hlo Hhi Hsame Hsuffix dividend digit after.
  assert (Hdigit : 0 <= Znth i row 0 <= 999999).
  { unfold Znth. split.
    - apply (proj1 (Forall_nth _ _) Hlo); rewrite Zlength_correct in Hrow; lia.
    - rewrite Zlength_correct in Hrow.
      pose proof (proj1 (Forall_nth _ _) Hhi (Z.to_nat i) 0 ltac:(lia)).
      lia. }
  assert (Hquot : 0 <= digit < 1000000).
  { unfold digit, dividend. split.
    - apply Z.quot_pos; lia.
    - apply Z.quot_lt_upper_bound; lia. }
  assert (Hsame_digit : Znth i row 0 = Znth i product 0).
  { apply (f_equal (fun l => Znth i l 0)) in Hsame.
    rewrite !Znth_sublist0 in Hsame by lia. exact Hsame. }
  split.
  { apply Z.rem_bound_pos; unfold dividend; lia. }
  split.
  { apply preserve_digits__divide_step; [lia | exact Hlo | change (0 <= digit); lia]. }
  split.
  { apply preserve_digits__divide_step; [lia | exact Hhi | lia]. }
  split.
  { unfold after. rewrite unchanged_slice__divide_step by lia.
    rewrite (sublist_split 0 (i+1) i row), (sublist_split 0 (i+1) i product)
      in Hsame by lia.
    rewrite !(sublist_single 0 i) in Hsame by lia.
    rewrite Hsame_digit in Hsame.
    now apply app_inv_tail in Hsame. }
  rewrite (limb_suffix_step__divide_step after i)
    by (unfold after; rewrite ?Zlength_replace_Znth; lia).
  rewrite (limb_suffix_step__divide_step product i) by lia.
  unfold after.
  rewrite Znth_replace_Znth_Same by lia.
  rewrite unchanged_slice__divide_step by lia.
  rewrite <- Hsuffix, <- Hsame_digit.
  pose proof (Z.quot_rem dividend divisor ltac:(lia)) as Hqr.
  change (dividend = divisor * digit + Z.rem dividend divisor) in Hqr.
  replace ((digit + 1000000 * P1066LimbValue (sublist (i+1) 27 row)) *
           divisor + Z.rem dividend divisor)
    with ((divisor * digit + Z.rem dividend divisor) +
          1000000 * (P1066LimbValue (sublist (i+1) 27 row) * divisor))
    by ring.
  rewrite <- Hqr. unfold dividend. ring.
Qed.
Lemma preserve_earlier_rows__divide_step available index rows new_row :
  0 <= index < Zlength rows ->
  P1066BinomialPrefix available (index - 1) rows ->
  P1066BinomialPrefix available (index - 1) (replace_Znth index new_row rows).
Proof.
  intros Hindex Hprefix j Hj.
  rewrite Znth_replace_Znth_Diff by lia.
  now apply Hprefix.
Qed.
Lemma keep_limb_prefix__multiply_step {A} (xs : list A) (i : Z) (v : A) :
  0 <= i < Zlength xs ->
  sublist 0 i (replace_Znth i v xs) = sublist 0 i xs.
Proof.
  intros Hi.
  unfold replace_Znth; rewrite replace_nth_decomp.
  2: rewrite Zlength_correct in Hi; lia.
  assert (Hlen : Zlength (firstn (Z.to_nat i) xs) = i).
  { rewrite Zlength_correct, length_firstn. rewrite Zlength_correct in Hi. lia. }
  rewrite <- Hlen at 1.
  rewrite sublist_app_exact1.
  unfold sublist; simpl. reflexivity.
Qed.
Lemma extend_limb_prefix__multiply_step (xs : list Z) (i v : Z) :
  0 <= i < Zlength xs ->
  sublist 0 (i+1) (replace_Znth i v xs) = sublist 0 i xs ++ [v].
Proof.
  intros Hi.
  rewrite (sublist_split 0 (i+1) i) by (rewrite ?Zlength_replace_Znth; lia).
  rewrite (sublist_single 0) by (rewrite Zlength_replace_Znth; lia).
  rewrite Znth_replace_Znth_Same, keep_limb_prefix__multiply_step by lia.
  reflexivity.
Qed.
Lemma append_limb_value__multiply_step (xs : list Z) (d : Z) :
  P1066LimbValue (xs ++ [d]) = P1066LimbValue xs + 1000000 ^ Zlength xs * d.
Proof.
  induction xs as [| a xs IH]; intros.
  - change (d + 1000000 * 0 = 0 + 1 * d). lia.
  - change (a + 1000000 * P1066LimbValue (xs ++ [d]) =
      a + 1000000 * P1066LimbValue xs + 1000000 ^ Zlength (a :: xs) * d).
    rewrite IH.
    replace (Zlength (a :: xs)) with (1 + Zlength xs) by (rewrite Zlength_cons; lia).
    rewrite Z.pow_add_r by (pose proof (Zlength_nonneg xs); lia).
    change (a + 1000000 * (P1066LimbValue xs + 1000000 ^ Zlength xs * d) =
      a + 1000000 * P1066LimbValue xs + 1000000 * 1000000 ^ Zlength xs * d).
    ring.
Qed.
Lemma multiplication_digit_bounds__multiply_step (row : list Z) i factor carry :
  0 <= i < Zlength row -> 0 <= factor <= 511 -> 0 <= carry <= 511 ->
  Forall (Z.le 0) row -> Forall (Z.ge 999999) row ->
  let p := Znth i row 0 * factor + carry in
  0 <= Z.quot p 1000000 <= 511 /\ 0 <= Z.rem p 1000000 < 1000000.
Proof.
  intros Hi Hf Hc Hlo Hhi. cbn zeta.
  assert (Hin : In (Znth i row 0) row).
  { unfold Znth. apply nth_In. rewrite Zlength_correct in Hi. lia. }
  rewrite Forall_forall in Hlo, Hhi.
  specialize (Hlo _ Hin). specialize (Hhi _ Hin).
  apply Z.ge_le in Hhi.
  set (d := Znth i row 0) in *.
  set (p := d * factor + carry).
  assert (Hp : 0 <= p <= 511000000) by (unfold p; nia).
  pose proof (Z.rem_bound_pos p 1000000 ltac:(lia) ltac:(lia)) as Hr.
  pose proof (Z.quot_rem p 1000000 ltac:(lia)) as Hqr.
  lia.
Qed.
Lemma multiplication_prefix_value__multiply_step (previous current : list Z) i factor carry :
  0 <= i < Zlength previous -> 0 <= i < Zlength current ->
  P1066LimbValue (sublist 0 i current) + 1000000 ^ i * carry =
    P1066LimbValue (sublist 0 i previous) * factor ->
  let p := Znth i previous 0 * factor + carry in
  P1066LimbValue (sublist 0 (i+1) (replace_Znth i (Z.rem p 1000000) current)) +
    1000000 ^ (i+1) * Z.quot p 1000000 =
    P1066LimbValue (sublist 0 (i+1) previous) * factor.
Proof.
  intros Hprevious Hcurrent Hvalue. cbn zeta.
  rewrite extend_limb_prefix__multiply_step by lia.
  rewrite (sublist_split 0 (i+1) i previous) by lia.
  rewrite (sublist_single 0) by lia.
  rewrite !append_limb_value__multiply_step.
  rewrite !Zlength_sublist by lia.
  rewrite !Z.sub_0_r.
  rewrite (Z.pow_add_r 1000000 i 1) by lia.
  set (B := 1000000 ^ i) in *.
  set (d := Znth i previous 0) in *.
  set (p := d * factor + carry).
  set (q := Z.quot p 1000000).
  set (r := Z.rem p 1000000).
  change (P1066LimbValue (sublist 0 i current) + B * r + B * 1000000 * q =
    (P1066LimbValue (sublist 0 i previous) + B * d) * factor).
  replace (P1066LimbValue (sublist 0 i current) + B * r + B * 1000000 * q)
    with (P1066LimbValue (sublist 0 i current) + B * (1000000 * q + r)) by ring.
  replace (1000000 * q + r) with p by (unfold q, r; apply Z.quot_rem; lia).
  unfold p.
  replace (P1066LimbValue (sublist 0 i current) + B * (d * factor + carry))
    with ((P1066LimbValue (sublist 0 i current) + B * carry) + (B * d) * factor) by ring.
  rewrite Hvalue. ring.
Qed.
Lemma limb_value_append__add_limb (xs ys : list Z) :
  P1066LimbValue (xs ++ ys) =
  P1066LimbValue xs + 1000000 ^ Zlength xs * P1066LimbValue ys.
Proof.
  induction xs as [|x xs IH].
  - rewrite Zlength_nil.
    change (P1066LimbValue ys = 0 + 1 * P1066LimbValue ys). ring.
  - rewrite Zlength_cons, Z.pow_succ_r by apply Zlength_nonneg.
    change (x + 1000000 * P1066LimbValue (xs ++ ys) =
            x + 1000000 * P1066LimbValue xs +
            1000000 * 1000000 ^ Zlength xs * P1066LimbValue ys).
    rewrite IH. ring.
Qed.
Lemma limb_value_bound__add_limb (xs : list Z) :
  Forall (Z.le 0) xs ->
  Forall (Z.ge 999999) xs ->
  0 <= P1066LimbValue xs < 1000000 ^ Zlength xs.
Proof.
  induction xs as [|x xs IH].
  - intros _ _. rewrite Zlength_nil. simpl. lia.
  - intros Hl Hu. inversion Hl; inversion Hu; subst.
    rewrite Zlength_cons, Z.pow_succ_r by apply Zlength_nonneg.
    change (0 <= x + 1000000 * P1066LimbValue xs <
                 1000000 * 1000000 ^ Zlength xs).
    specialize (IH ltac:(assumption) ltac:(assumption)).
    lia.
Qed.
Lemma limb_prefix_next__add_limb (xs : list Z) i :
  0 <= i < Zlength xs ->
  sublist 0 (i + 1) xs = sublist 0 i xs ++ [Znth i xs 0].
Proof.
  intro Hi.
  rewrite (sublist_split 0 (i+1) i xs) by lia.
  rewrite (sublist_single 0 i xs) by lia. reflexivity.
Qed.
Lemma limb_prefix_value__add_limb (xs : list Z) i :
  0 <= i < Zlength xs ->
  P1066LimbValue (sublist 0 (i + 1) xs) =
  P1066LimbValue (sublist 0 i xs) + 1000000 ^ i * Znth i xs 0.
Proof.
  intro Hi. rewrite limb_prefix_next__add_limb, limb_value_append__add_limb by lia.
  rewrite Zlength_sublist by lia.
  replace (i - 0) with i by lia.
  replace (P1066LimbValue [Znth i xs 0]) with (Znth i xs 0);
    [reflexivity | change (Znth i xs 0 = Znth i xs 0 + 0); lia].
Qed.
Lemma limb_sublist_replace_away__add_limb (xs : list Z) i d lo hi :
  0 <= i < Zlength xs ->
  0 <= lo <= hi -> hi <= Zlength xs ->
  (i < lo \/ hi <= i) ->
  sublist lo hi (replace_Znth i d xs) = sublist lo hi xs.
Proof.
  intros Hi Hlh Hhi Haway.
  apply (list_eq_ext _ _ 0).
  split.
  - rewrite !Zlength_sublist by (rewrite ?Zlength_replace_Znth; lia).
    reflexivity.
  - intros j Hj. rewrite Zlength_sublist in Hj by (rewrite ?Zlength_replace_Znth; lia).
    rewrite !Znth_sublist by lia.
    apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma limb_prefix_replace__add_limb (xs : list Z) i d :
  0 <= i < Zlength xs ->
  sublist 0 (i + 1) (replace_Znth i d xs) = sublist 0 i xs ++ [d].
Proof.
  intro Hi. rewrite limb_prefix_next__add_limb by (rewrite Zlength_replace_Znth; lia).
  rewrite Znth_replace_Znth_Same by lia.
  rewrite limb_sublist_replace_away__add_limb by lia. reflexivity.
Qed.
Lemma limb_prefix_replace_value__add_limb (xs : list Z) i d :
  0 <= i < Zlength xs ->
  P1066LimbValue (sublist 0 (i + 1) (replace_Znth i d xs)) =
  P1066LimbValue (sublist 0 i xs) + 1000000 ^ i * d.
Proof.
  intro Hi. rewrite limb_prefix_replace__add_limb, limb_value_append__add_limb by lia.
  rewrite Zlength_sublist by lia.
  replace (i - 0) with i by lia.
  replace (P1066LimbValue [d]) with d;
    [reflexivity | change (d = d + 0); lia].
Qed.
Lemma limb_prefix_replace_forall__add_limb (P : Z -> Prop) (xs : list Z) i d :
  0 <= i < Zlength xs ->
  Forall P (sublist 0 i xs) -> P d ->
  Forall P (sublist 0 (i + 1) (replace_Znth i d xs)).
Proof.
  intros Hi Hprefix Hd. rewrite limb_prefix_replace__add_limb by lia.
  apply Forall_app. split; [exact Hprefix | constructor; [exact Hd | constructor]].
Qed.
Lemma limb_add_digits__add_limb a b carry :
  0 <= a < 1000000 -> 0 <= b < 1000000 -> 0 <= carry <= 1 ->
  let total := a + b + carry in
  0 <= Z.rem total 1000000 < 1000000 /\
  0 <= Z.quot total 1000000 <= 1 /\
  Z.rem total 1000000 + 1000000 * Z.quot total 1000000 = total.
Proof.
  intros Ha Hb Hcarry total.
  assert (Htotal : 0 <= total < 2000000) by (unfold total; lia).
  rewrite Z.rem_mod_nonneg, Z.quot_div_nonneg by lia.
  pose proof (Z.mod_pos_bound total 1000000 ltac:(lia)) as Hmod.
  pose proof (Z.div_mod total 1000000 ltac:(lia)) as Hdiv.
  lia.
Qed.
Lemma limb_value_add_progress__add_limb (xs left right : list Z) i carry d next :
  0 <= i < Zlength xs ->
  0 <= i < Zlength left ->
  0 <= i < Zlength right ->
  P1066LimbValue (sublist 0 i xs) + 1000000 ^ i * carry =
    P1066LimbValue (sublist 0 i left) + P1066LimbValue (sublist 0 i right) ->
  d + 1000000 * next = Znth i left 0 + Znth i right 0 + carry ->
  P1066LimbValue (sublist 0 (i+1) (replace_Znth i d xs)) + 1000000 ^ (i+1) * next =
    P1066LimbValue (sublist 0 (i+1) left) + P1066LimbValue (sublist 0 (i+1) right).
Proof.
  intros Hxs Hl Hr Hprev Hstep.
  rewrite limb_prefix_replace_value__add_limb, !limb_prefix_value__add_limb by lia.
  rewrite Z.pow_add_r by lia.
  change (1000000 ^ 1) with 1000000.
  nia.
Qed.
Lemma limb_index_value__add_limb (P : Z -> Prop) (xs : list Z) i :
  Forall P xs -> 0 <= i < Zlength xs -> P (Znth i xs 0).
Proof.
  intros Hall Hi. unfold Znth.
  rewrite Zlength_correct in Hi.
  apply (proj1 (Forall_forall _ _) Hall).
  apply nth_In. lia.
Qed.
Lemma limb_default_row__add_limb (rows : list (list Z)) idx fallback :
  0 <= idx < Zlength rows -> Znth idx rows fallback = Znth idx rows [].
Proof.
  intros Hi. unfold Znth.
  rewrite Zlength_correct in Hi.
  apply nth_indep. lia.
Qed.
Lemma limb_suffix_input__add_limb (xs input : list Z) i n :
  0 <= i < n -> Zlength xs = n ->
  sublist i n xs = sublist i n input ->
  n <= Zlength input /\
  Znth i xs 0 = Znth i input 0 /\
  sublist (i+1) n xs = sublist (i+1) n input.
Proof.
  intros Hi Hxs Hsuffix.
  assert (Hin : n <= Zlength input).
  { pose proof (f_equal (@Zlength Z) Hsuffix) as E.
    rewrite Zlength_sublist in E by lia.
    rewrite Zlength_sublist' in E.
    assert (Hnat : (Z.to_nat i < Z.to_nat n)%nat) by lia.
    assert (Enat : (Z.to_nat n - Z.to_nat i =
                     Nat.min (Z.to_nat n) (length input) - Z.to_nat i)%nat) by lia.
    rewrite Zlength_correct. lia. }
  split; [exact Hin|].
  rewrite (sublist_split i n (i+1) xs), (sublist_split i n (i+1) input) in Hsuffix by lia.
  rewrite !(sublist_single 0) in Hsuffix by lia.
  simpl in Hsuffix. inversion Hsuffix. auto.
Qed.
Lemma limb_unique_residue__add_limb a b base carry :
  0 <= a < base -> 0 <= b < base -> a + carry * base = b -> a = b.
Proof.
  intros Ha Hb E.
  destruct (Z.eq_dec carry 0) as [-> | Hnz]; [lia|].
  destruct (Z_le_gt_dec 1 carry) as [Hpos | Hneg].
  - pose proof (Z.mul_le_mono_nonneg_r 1 carry base ltac:(lia) Hpos). lia.
  - pose proof (Z.mul_le_mono_nonneg_r carry (-1) base ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma limb_modular_finish__add_limb (xs input row : list Z) n carry :
  0 <= n -> Zlength xs = n -> Zlength row = n ->
  Forall (Z.le 0) xs -> Forall (Z.ge 999999) xs ->
  0 <= P1066LimbValue input + P1066LimbValue row < 1000000 ^ n ->
  P1066LimbValue xs + 1000000 ^ n * carry =
    P1066LimbValue (sublist 0 n input) + P1066LimbValue row ->
  P1066LimbValue xs = P1066LimbValue input + P1066LimbValue row.
Proof.
  intros Hn Hxs Hrow Hlow Hhigh Hexpected Heq.
  pose proof (limb_value_bound__add_limb xs Hlow Hhigh) as Hval.
  rewrite Hxs in Hval.
  destruct (Z_le_gt_dec (Zlength input) n) as [Hshort | Hlong].
  - assert (E : sublist 0 n input = input).
    { unfold sublist. rewrite skipn_O. apply firstn_all2.
      rewrite Zlength_correct in Hshort. lia. }
    rewrite E in Heq.
    set (base := 1000000 ^ n) in *.
    eapply limb_unique_residue__add_limb with (base := base) (carry := carry); try assumption.
    nia.
  - pose proof (sublist_split 0 (Zlength input) n input ltac:(lia) ltac:(lia)) as E.
    rewrite sublist_self in E by reflexivity.
    apply (f_equal P1066LimbValue) in E.
    rewrite limb_value_append__add_limb, Zlength_sublist0 in E by lia.
    set (base := 1000000 ^ n) in *.
    eapply limb_unique_residue__add_limb with (base := base)
      (carry := carry + P1066LimbValue (sublist n (Zlength input) input)); try assumption.
    nia.
Qed.
Lemma limb_value_append__sub_limb (xs ys : list Z) :
  P1066LimbValue (xs ++ ys) =
  P1066LimbValue xs + 1000000 ^ Zlength xs * P1066LimbValue ys.
Proof.
  induction xs as [|x xs IH].
  - rewrite Zlength_nil.
    change (P1066LimbValue ys = 0 + 1 * P1066LimbValue ys). ring.
  - rewrite Zlength_cons, Z.pow_succ_r by apply Zlength_nonneg.
    change (x + 1000000 * P1066LimbValue (xs ++ ys) =
            x + 1000000 * P1066LimbValue xs +
            1000000 * 1000000 ^ Zlength xs * P1066LimbValue ys).
    rewrite IH. ring.
Qed.
Lemma limb_value_bound__sub_limb (xs : list Z) :
  Forall (Z.le 0) xs ->
  Forall (Z.ge 999999) xs ->
  0 <= P1066LimbValue xs < 1000000 ^ Zlength xs.
Proof.
  induction xs as [|x xs IH].
  - intros _ _. rewrite Zlength_nil. simpl. lia.
  - intros Hl Hu. inversion Hl; inversion Hu; subst.
    rewrite Zlength_cons, Z.pow_succ_r by apply Zlength_nonneg.
    change (0 <= x + 1000000 * P1066LimbValue xs <
                 1000000 * 1000000 ^ Zlength xs).
    specialize (IH ltac:(assumption) ltac:(assumption)).
    lia.
Qed.
Lemma limb_prefix_next__sub_limb (xs : list Z) i :
  0 <= i < Zlength xs ->
  sublist 0 (i + 1) xs = sublist 0 i xs ++ [Znth i xs 0].
Proof.
  intro Hi.
  rewrite (sublist_split 0 (i+1) i xs) by lia.
  rewrite (sublist_single 0 i xs) by lia. reflexivity.
Qed.
Lemma limb_prefix_value__sub_limb (xs : list Z) i :
  0 <= i < Zlength xs ->
  P1066LimbValue (sublist 0 (i + 1) xs) =
  P1066LimbValue (sublist 0 i xs) + 1000000 ^ i * Znth i xs 0.
Proof.
  intro Hi. rewrite limb_prefix_next__sub_limb, limb_value_append__sub_limb by lia.
  rewrite Zlength_sublist by lia.
  replace (i - 0) with i by lia.
  replace (P1066LimbValue [Znth i xs 0]) with (Znth i xs 0);
    [reflexivity | change (Znth i xs 0 = Znth i xs 0 + 0); lia].
Qed.
Lemma limb_sublist_replace_away__sub_limb (xs : list Z) i d lo hi :
  0 <= i < Zlength xs ->
  0 <= lo <= hi -> hi <= Zlength xs ->
  (i < lo \/ hi <= i) ->
  sublist lo hi (replace_Znth i d xs) = sublist lo hi xs.
Proof.
  intros Hi Hlh Hhi Haway.
  apply (list_eq_ext _ _ 0).
  split.
  - rewrite !Zlength_sublist by (rewrite ?Zlength_replace_Znth; lia).
    reflexivity.
  - intros j Hj. rewrite Zlength_sublist in Hj by (rewrite ?Zlength_replace_Znth; lia).
    rewrite !Znth_sublist by lia.
    apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma limb_prefix_replace__sub_limb (xs : list Z) i d :
  0 <= i < Zlength xs ->
  sublist 0 (i + 1) (replace_Znth i d xs) = sublist 0 i xs ++ [d].
Proof.
  intro Hi. rewrite limb_prefix_next__sub_limb by (rewrite Zlength_replace_Znth; lia).
  rewrite Znth_replace_Znth_Same by lia.
  rewrite limb_sublist_replace_away__sub_limb by lia. reflexivity.
Qed.
Lemma limb_prefix_replace_value__sub_limb (xs : list Z) i d :
  0 <= i < Zlength xs ->
  P1066LimbValue (sublist 0 (i + 1) (replace_Znth i d xs)) =
  P1066LimbValue (sublist 0 i xs) + 1000000 ^ i * d.
Proof.
  intro Hi. rewrite limb_prefix_replace__sub_limb, limb_value_append__sub_limb by lia.
  rewrite Zlength_sublist by lia.
  replace (i - 0) with i by lia.
  replace (P1066LimbValue [d]) with d;
    [reflexivity | change (d = d + 0); lia].
Qed.
Lemma limb_prefix_replace_forall__sub_limb (P : Z -> Prop) (xs : list Z) i d :
  0 <= i < Zlength xs ->
  Forall P (sublist 0 i xs) -> P d ->
  Forall P (sublist 0 (i + 1) (replace_Znth i d xs)).
Proof.
  intros Hi Hprefix Hd. rewrite limb_prefix_replace__sub_limb by lia.
  apply Forall_app. split; [exact Hprefix | constructor; [exact Hd | constructor]].
Qed.
Lemma sub_digit_out__sub_limb (xs : list Z) i :
  Zlength xs <= i -> Znth i xs 0 = 0.
Proof.
  intro Hi. unfold Znth. apply nth_overflow.
  rewrite Zlength_correct in Hi. lia.
Qed.
Lemma sub_prefix_full__sub_limb (xs : list Z) i :
  Zlength xs <= i -> sublist 0 i xs = xs.
Proof.
  intro Hi. unfold sublist. simpl. apply firstn_all2.
  rewrite Zlength_correct in Hi. lia.
Qed.
Lemma sub_prefix_value_any__sub_limb (xs : list Z) i :
  0 <= i ->
  P1066LimbValue (sublist 0 (i+1) xs) =
  P1066LimbValue (sublist 0 i xs) + 1000000 ^ i * Znth i xs 0.
Proof.
  intro Hi. destruct (Z_lt_ge_dec i (Zlength xs)).
  - apply limb_prefix_value__sub_limb; lia.
  - rewrite !sub_prefix_full__sub_limb, sub_digit_out__sub_limb by lia. ring.
Qed.
Lemma sub_suffix_head__sub_limb (xs : list Z) i hi :
  0 <= i < hi -> Znth 0 (sublist i hi xs) 0 = Znth i xs 0.
Proof.
  intros Hi. unfold sublist, Znth. simpl.
  rewrite nth_skipn. simpl. rewrite Nat.add_0_r. apply nth_firstn. lia.
Qed.
Lemma sub_suffix_tail__sub_limb (xs : list Z) i hi :
  0 <= i -> sublist (i+1) hi xs = skipn 1 (sublist i hi xs).
Proof.
  intro Hi. unfold sublist. rewrite skipn_skipn.
  f_equal. lia.
Qed.
Lemma sub_suffix_write__sub_limb (xs : list Z) i d :
  0 <= i < 27 ->
  sublist (i+1) 27 (replace_Znth i d xs) = sublist (i+1) 27 xs.
Proof.
  intro Hi.
  destruct (Z_lt_ge_dec i (Zlength xs)).
  - destruct (Z_le_gt_dec 27 (Zlength xs)) as [Hwide|Hshort].
    + apply limb_sublist_replace_away__sub_limb; lia.
    + assert (Hclip : forall (ys : list Z), Zlength ys = Zlength xs ->
          sublist (i+1) 27 ys = sublist (i+1) (Zlength xs) ys).
      { intros ys Hlen. unfold sublist.
        rewrite (Zlength_correct ys), (Zlength_correct xs) in Hlen.
        rewrite (Zlength_correct xs) in Hshort.
        rewrite !firstn_all2 by (rewrite ?Zlength_correct; lia). reflexivity. }
      rewrite !Hclip by (rewrite ?Zlength_replace_Znth; reflexivity).
      apply limb_sublist_replace_away__sub_limb; lia.
  - rewrite replace_Znth_nothing by lia. reflexivity.
Qed.
Lemma sub_prefix_write_forall__sub_limb (P : Z -> Prop) (xs : list Z) i d :
  0 <= i ->
  Forall P (sublist 0 i xs) -> P d ->
  Forall P (sublist 0 (i + 1) (replace_Znth i d xs)).
Proof.
  intros Hi Hxs Hd. destruct (Z_lt_ge_dec i (Zlength xs)).
  - apply limb_prefix_replace_forall__sub_limb; auto; lia.
  - rewrite replace_Znth_nothing, sub_prefix_full__sub_limb by lia.
    rewrite sub_prefix_full__sub_limb in Hxs by lia. exact Hxs.
Qed.
Lemma sub_value_nonnegative__sub_limb (xs : list Z) :
  Forall (Z.le 0) xs -> 0 <= P1066LimbValue xs.
Proof.
  induction 1 as [|x xs Hx Hxs IH].
  - reflexivity.
  - change (0 <= x + 1000000 * P1066LimbValue xs). lia.
Qed.
Lemma sub_value_prefix_le__sub_limb (xs : list Z) i :
  0 <= i -> Forall (Z.le 0) xs ->
  P1066LimbValue (sublist 0 i xs) <= P1066LimbValue xs.
Proof.
  intros Hi Hxs. rewrite <- (firstn_skipn (Z.to_nat i) xs) at 2.
  rewrite limb_value_append__sub_limb.
  unfold sublist. rewrite skipn_O.
  assert (Htail : Forall (Z.le 0) (skipn (Z.to_nat i) xs)).
  { rewrite <- (firstn_skipn (Z.to_nat i) xs) in Hxs at 1.
    apply Forall_app in Hxs. tauto. }
  pose proof (sub_value_nonnegative__sub_limb _ Htail).
  pose proof (Z.pow_nonneg 1000000 (Zlength (firstn (Z.to_nat i) xs)) ltac:(lia)).
  nia.
Qed.
Lemma sub_prefix_bound__sub_limb (xs : list Z) i :
  0 <= i ->
  Forall (Z.le 0) (sublist 0 i xs) ->
  Forall (Z.ge 999999) (sublist 0 i xs) ->
  P1066LimbValue (sublist 0 i xs) < 1000000 ^ i.
Proof.
  intros Hi Hl Hu.
  pose proof (limb_value_bound__sub_limb _ Hl Hu) as Hval.
  assert (Hlen : Zlength (sublist 0 i xs) <= i).
  { rewrite Zlength_sublist'. simpl. lia. }
  pose proof (Z.pow_le_mono_r 1000000 (Zlength (sublist 0 i xs)) i ltac:(lia) Hlen).
  lia.
Qed.
Lemma sub_digit_bound__sub_limb (xs : list Z) i :
  0 <= i -> Forall (Z.le 0) xs -> Forall (Z.ge 999999) xs ->
  0 <= Znth i xs 0 <= 999999.
Proof.
  intros Hi Hl Hu. destruct (Z_lt_ge_dec i (Zlength xs)).
  - rewrite Forall_forall in Hl, Hu.
    pose proof (Znth_In_Zlength xs 0 i ltac:(lia)) as Hmem.
    specialize (Hl _ Hmem). specialize (Hu _ Hmem). lia.
  - rewrite sub_digit_out__sub_limb by lia. lia.
Qed.
Lemma sub_step_value__sub_limb (xs input row : list Z) i borrow d next :
  0 <= i < 27 -> 0 <= borrow <= 1 ->
  Forall (Z.le 0) row -> Forall (Z.ge 999999) row ->
  Forall (Z.le 0) (sublist 0 i xs) ->
  Forall (Z.ge 999999) (sublist 0 i xs) ->
  sublist i 27 xs = sublist i 27 input ->
  0 <= P1066LimbValue input - P1066LimbValue row ->
  P1066LimbValue (sublist 0 i xs) - 1000000 ^ i * borrow =
    P1066LimbValue (sublist 0 i input) - P1066LimbValue (sublist 0 i row) ->
  0 <= next <= 1 ->
  0 <= d <= 999999 ->
  d - 1000000 * next = Znth i xs 0 - Znth i row 0 - borrow ->
  P1066LimbValue (sublist 0 (i+1) (replace_Znth i d xs)) - 1000000 ^ (i+1) * next =
    P1066LimbValue (sublist 0 (i+1) input) - P1066LimbValue (sublist 0 (i+1) row).
Proof.
  intros Hi Hb Hrl Hru Hxl Hxu Hsuffix Hnonneg Hprev Hnext Hd Hstep.
  assert (Hdigit : Znth i xs 0 = Znth i input 0).
  { rewrite <- !(sub_suffix_head__sub_limb _ i 27) by lia. now rewrite Hsuffix. }
  rewrite (sub_prefix_value_any__sub_limb input i), (sub_prefix_value_any__sub_limb row i) by lia.
  rewrite Z.pow_add_r by lia. change (1000000 ^ 1) with 1000000.
  destruct (Z_lt_ge_dec i (Zlength xs)) as [Hin|Hout].
  - rewrite limb_prefix_replace_value__sub_limb by lia. nia.
  - assert (Hinput : Zlength input <= i).
    { apply (f_equal (@Zlength Z)) in Hsuffix. rewrite !Zlength_sublist' in Hsuffix.
      rewrite (Zlength_correct xs) in Hout. rewrite (Zlength_correct input). lia. }
    rewrite sub_digit_out__sub_limb in Hstep, Hdigit by lia.
    rewrite <- Hdigit.
    assert (Hz : Znth i row 0 + borrow = 0).
    { pose proof (sub_digit_bound__sub_limb _ i ltac:(lia) Hrl Hru).
      pose proof (sub_value_prefix_le__sub_limb _ (i+1) ltac:(lia) Hrl) as Hrow.
      rewrite sub_prefix_value_any__sub_limb in Hrow by lia.
      rewrite (sub_prefix_full__sub_limb input i) in Hprev by lia.
      pose proof (sub_prefix_bound__sub_limb _ i ltac:(lia) Hxl Hxu).
      pose proof (Z.pow_pos_nonneg 1000000 i ltac:(lia) ltac:(lia)).
      destruct (Z.eq_dec (Znth i row 0 + borrow) 0) as [Heq|Hne]; [exact Heq|].
      assert (1 <= Znth i row 0 + borrow) by lia.
      assert (1000000 ^ i <= 1000000 ^ i * (Znth i row 0 + borrow)) by nia.
      nia. }
    assert (next = 0) by lia.
    rewrite replace_Znth_nothing by lia.
    rewrite (sub_prefix_full__sub_limb xs (i+1)), <- (sub_prefix_full__sub_limb xs i) by lia.
    nia.
Qed.
Lemma sub_return_value__sub_limb (result input row : list Z) borrow :
  Zlength result = 27 -> Zlength row = 27 ->
  Forall (Z.le 0) result -> Forall (Z.ge 999999) result ->
  0 <= P1066LimbValue input - P1066LimbValue row < 1000000 ^ 27 ->
  P1066LimbValue result - 1000000 ^ 27 * borrow =
    P1066LimbValue (sublist 0 27 input) - P1066LimbValue row ->
  P1066LimbValue result = P1066LimbValue input - P1066LimbValue row.
Proof.
  intros Hlen Hrow Hl Hu Hrange Heq.
  pose proof (limb_value_bound__sub_limb _ Hl Hu) as Hresult. rewrite Hlen in Hresult.
  assert (Hprefix : sublist 0 27 input = firstn 27 input) by reflexivity.
  rewrite Hprefix in Heq.
  assert (Hdecomp : P1066LimbValue input =
     P1066LimbValue (firstn 27 input) + 1000000 ^ 27 * P1066LimbValue (skipn 27 input)).
  { rewrite <- (firstn_skipn 27 input) at 1.
    rewrite limb_value_append__sub_limb.
    destruct (le_lt_dec 27 (length input)).
    - rewrite Zlength_correct, firstn_length_le by lia. reflexivity.
    - rewrite skipn_all2 by lia. change (P1066LimbValue []) with 0. ring. }
  pose proof (Z.pow_pos_nonneg 1000000 27 ltac:(lia) ltac:(lia)) as Hbase.
  assert (Hdiff : P1066LimbValue input - P1066LimbValue row =
       P1066LimbValue result + 1000000 ^ 27 * (P1066LimbValue (skipn 27 input) - borrow)) by nia.
  destruct (Z.eq_dec (P1066LimbValue (skipn 27 input) - borrow) 0); [nia|].
  destruct (Z_lt_ge_dec 0 (P1066LimbValue (skipn 27 input) - borrow)); nia.
Qed.
Lemma zero_prefix_written__build_initialize (P : Z -> Prop) (row : list Z) i :
  0 <= i < Zlength row ->
  Forall P (sublist 0 i row) ->
  P 0 ->
  Forall P (sublist 0 (i + 1) (replace_Znth i 0 row)).
Proof.
  intros Hi Hprefix Hzero.
  apply Forall_forall. intros v Hin.
  destruct (In_nth _ _ 0 Hin) as [n [Hn Hnth]].
  set (j := Z.of_nat n).
  assert (Hv : Znth j (sublist 0 (i + 1) (replace_Znth i 0 row)) 0 = v).
  { unfold Znth, j. now rewrite Nat2Z.id. }
  assert (Hj : 0 <= j < Zlength (sublist 0 (i + 1) (replace_Znth i 0 row))).
  { unfold j. rewrite Zlength_correct. lia. }
  rewrite <- Hv.
  rewrite Zlength_sublist in Hj by (rewrite ?Zlength_replace_Znth; lia).
  rewrite Znth_sublist0 by lia.
  replace (j + 0) with j by lia.
  destruct (Z.eq_dec i j) as [-> | Hneq].
  - rewrite Znth_replace_Znth_Same by lia. exact Hzero.
  - rewrite Znth_replace_Znth_Diff by lia.
    assert (Hjprefix : 0 <= j < Zlength (sublist 0 i row)).
    { rewrite Zlength_sublist by lia. lia. }
    pose proof (Forall_Znth_Zlength P (sublist 0 i row) 0 j Hprefix Hjprefix) as H.
    rewrite Znth_sublist0 in H by lia.
    exact H.
Qed.
Lemma zero_limb_value__build_initialize (row : list Z) :
  Forall (Z.ge 0) row -> Forall (Z.le 0) row -> P1066LimbValue row = 0.
Proof.
  induction row as [|x xs IH]; intros Hl Hu; [reflexivity|].
  inversion Hl; inversion Hu; subst.
  change (x + 1000000 * P1066LimbValue xs = 0).
  rewrite IH by assumption. lia.
Qed.
Lemma binomial_first_row__build_initialize available (row : list Z) :
  0 < Zlength row ->
  Forall (Z.ge 0) row -> Forall (Z.le 0) row ->
  Forall (fun limb => 0 <= limb < 1000000) (replace_Znth 0 1 row) /\
  P1066LimbValue (replace_Znth 0 1 row) = LucasBinomialCoefficient available 0.
Proof.
  destruct row as [|x xs]; intros Hlen Hl Hu.
  { rewrite Zlength_nil in Hlen. lia. }
  change (Forall (fun limb => 0 <= limb < 1000000) (1 :: xs) /\
    1 + 1000000 * P1066LimbValue xs = LucasBinomialCoefficient available 0).
  inversion Hl as [|? ? Hxl Hxsl]; inversion Hu as [|? ? Hxu Hxsu]; subst.
  split.
  - constructor; [lia|].
    apply Forall_forall. intros y Hy.
    apply Forall_forall with (x := y) in Hxsl, Hxsu; first [assumption | lia].
  - rewrite (zero_limb_value__build_initialize xs Hxsl Hxsu).
    unfold LucasBinomialCoefficient. rewrite lucas_nat_binomial_zero__digit_final_residue.
    reflexivity.
Qed.
Lemma binomial_previous_bounds__build_initialize available length rows default :
  1 <= length -> length - 1 < Zlength rows ->
  P1066BinomialPrefix available (length - 1) rows ->
  Forall (Z.le 0) (Znth (length - 1) rows default) /\
  Forall (Z.ge 999999) (Znth (length - 1) rows default).
Proof.
  intros Hlen Hrows Hprefix.
  rewrite (Znth_indep rows (length - 1) default nil) by lia.
  specialize (Hprefix (length - 1) ltac:(lia)).
  destruct Hprefix as [Hdigits _].
  split; eapply Forall_impl; [|exact Hdigits| |exact Hdigits]; simpl; lia.
Qed.
Lemma Znth_Forall_default__build_safety {A : Type} (P : A -> Prop)
    (d : A) (xs : list A) (index : Z) :
    P d -> Forall P xs -> P (Znth index xs d).
Proof.
  intros Hd Hxs. unfold Znth.
  generalize (Z.to_nat index) as i.
  induction Hxs as [|x xs Hx Hxs IH]; intros [|i]; simpl; auto.
Qed.
Lemma bounded_z_nth__limb_safety :
  forall (digits : list Z) i,
    Forall (Z.le 0) digits ->
    Forall (Z.ge 999999) digits ->
    0 <= Znth i digits 0 <= 999999.
Proof.
  intros digits i Hlower Hupper.
  unfold Znth.
  destruct (lt_dec (Z.to_nat i) (length digits)) as [Hin | Hout].
  - pose proof (nth_In digits 0 Hin) as Hmember.
    rewrite Forall_forall in Hlower, Hupper.
    specialize (Hlower _ Hmember).
    specialize (Hupper _ Hmember).
    lia.
  - rewrite nth_overflow by lia.
    lia.
Qed.
Lemma zero_prefix_index__count_initialize (digits : list Z) end_index j :
  0 <= end_index ->
  0 <= j < Zlength (sublist 0 end_index digits) ->
  0 <= j < end_index /\ 0 <= j < Zlength digits.
Proof.
  intros Hend Hj.
  rewrite Zlength_sublist' in Hj.
  rewrite Zlength_correct.
  pose proof (Nat.le_min_l (Z.to_nat end_index) (length digits)).
  pose proof (Nat.le_min_r (Z.to_nat end_index) (length digits)).
  cbn in Hj.
  lia.
Qed.
Lemma zero_prefix_step__count_initialize (P : Z -> Prop) digits limb :
  0 <= limb ->
  P 0 ->
  Forall P (sublist 0 limb digits) ->
  Forall P (sublist 0 (limb + 1) (replace_Znth limb 0 digits)).
Proof.
  intros Hlimb Hzero Hpre.
  rewrite Forall_forall in Hpre.
  apply Forall_forall.
  intros v Hv.
  apply In_nth with (d := 0) in Hv.
  destruct Hv as [j [Hj Hval]].
  set (index := Z.of_nat j).
  assert (Hi : 0 <= index <
    Zlength (sublist 0 (limb + 1) (replace_Znth limb 0 digits))).
  { unfold index. rewrite Zlength_correct. lia. }
  destruct (zero_prefix_index__count_initialize (replace_Znth limb 0 digits) (limb + 1) index ltac:(lia) Hi)
    as [Hib Hlen].
  rewrite Zlength_replace_Znth in Hlen.
  assert (Hread : Znth index
    (sublist 0 (limb + 1) (replace_Znth limb 0 digits)) 0 = v).
  { unfold index, Znth. rewrite Nat2Z.id. exact Hval. }
  rewrite Znth_sublist0 in Hread by lia.
  destruct (Z.eq_dec index limb) as [Heq | Hneq].
  - subst limb. rewrite Znth_replace_Znth_Same in Hread by lia.
    now rewrite <- Hread.
  - assert (Hread' : Znth index digits 0 = v).
    { destruct (Z_lt_ge_dec limb (Zlength digits)).
      - rewrite Znth_replace_Znth_Diff in Hread by lia. exact Hread.
      - rewrite replace_Znth_nothing in Hread by lia. exact Hread. }
    rewrite <- Hread', <- (Znth_sublist0 0 index limb digits) by lia.
    apply Hpre. unfold Znth, index. rewrite Nat2Z.id.
    apply nth_In.
    unfold sublist. rewrite length_skipn, length_firstn. cbn.
    rewrite Nat.sub_0_r. apply Nat.min_glb_lt.
    + unfold index in Hib. lia.
    + rewrite Zlength_correct in Hlen. unfold index in Hlen. lia.
Qed.
Lemma zero_prefix_value__count_initialize (digits : list Z) :
  Forall (Z.le 0) digits ->
  Forall (Z.ge 0) digits ->
  P1066LimbValue digits = 0.
Proof.
  induction digits as [|d digits IH]; intros Hlow Hhigh; [reflexivity|].
  inversion Hlow as [| ? ? Hd1 Htail1]; subst.
  inversion Hhigh as [| ? ? Hd2 Htail2]; subst.
  apply Z.ge_le in Hd2.
  assert (d = 0) by lia. subst d.
  change (1000000 * P1066LimbValue digits = 0). rewrite (IH Htail1 Htail2). reflexivity.
Qed.
Lemma zero_full_lengths__count_initialize upper :
  P1066FullLengths upper 2 = 0.
Proof.
  unfold P1066FullLengths. apply sum_Z_range_empty. lia.
Qed.
Lemma binomial_positive_nat__count_sum n j :
  (j <= n)%nat -> (0 < LucasNatBinomial n j)%nat.
Proof.
  revert j.
  induction n as [|n IH]; intros [|j] H; cbn; try lia.
  specialize (IH j ltac:(lia)).
  lia.
Qed.
Lemma binomial_row_value__count_sum available limit rows j fallback :
  P1066BinomialPrefix available limit rows ->
  0 <= j <= limit -> j <= available ->
  P1066LimbValue (Znth j rows fallback) = LucasBinomialCoefficient available j.
Proof.
  intros Hprefix Hrange Havailable.
  destruct (Hprefix j Hrange) as [_ Hvalue].
  assert (Hpos : 0 < LucasBinomialCoefficient available j).
  {
    unfold LucasBinomialCoefficient.
    pose proof (binomial_positive_nat__count_sum (Z.to_nat available) (Z.to_nat j) ltac:(lia)).
    lia.
  }
  assert (Hindex : 0 <= j < Zlength rows).
  {
    assert (Hnonneg : 0 <= j) by lia.
    destruct (Z_lt_ge_dec j (Zlength rows)); [lia|].
    unfold Znth in Hvalue.
    rewrite nth_overflow in Hvalue by (rewrite Zlength_correct in *; lia).
    cbn [P1066LimbValue fold_right] in Hvalue.
    lia.
  }
  rewrite (Znth_indep rows j fallback []) by exact Hindex.
  exact Hvalue.
Qed.
Lemma full_lengths_step__count_sum n next :
  2 <= next ->
  P1066FullLengths n (next + 1) =
  P1066FullLengths n next + LucasBinomialCoefficient n next.
Proof.
  intros H. unfold P1066FullLengths. now apply sum_Z_range_extend_right.
Qed.
Lemma radix_filter_ext__count_add_calls {A} (f g : A -> bool) (xs : list A) :
  (forall x, In x xs -> f x = g x) -> filter f xs = filter g xs.
Proof.
  intros H. induction xs as [|x xs IH]; simpl in *; [reflexivity|].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity|].
  intros y Hy. apply H. auto.
Qed.
Lemma radix_filter_false__count_add_calls {A} (xs : list A) : filter (fun _ => false) xs = [].
Proof. induction xs; simpl; auto. Qed.
Lemma radix_filter_map__count_add_calls {A B} (f : B -> bool) (g : A -> B) xs :
  filter f (map g xs) = map g (filter (fun x => f (g x)) xs).
Proof.
  induction xs as [|x xs IH]; simpl; auto.
  destruct (f (g x)); simpl; now rewrite IH.
Qed.
Lemma radix_filter_partition__count_add_calls {A} (f g : A -> bool) (xs : list A) :
  (forall x, In x xs -> (f x && g x)%bool = false) ->
  length (filter (fun x => (f x || g x)%bool) xs) =
  (length (filter f xs) + length (filter g xs))%nat.
Proof.
  intros H. induction xs as [|x xs IH]; simpl in *; [reflexivity|].
  specialize (IH (fun y Hy => H y (or_intror Hy))).
  specialize (H x (or_introl eq_refl)).
  destruct (f x), (g x); simpl in *; try discriminate; lia.
Qed.
Lemma radix_sublists_length_nat__count_add_calls {A} (xs : list A) (j : nat) :
  length (filter (fun ys => Nat.eqb (length ys) j) (sublists xs)) =
  LucasNatBinomial (length xs) j.
Proof.
  revert j. induction xs as [|x xs IH]; intro j.
  - destruct j; reflexivity.
  - cbn [sublists length LucasNatBinomial].
    rewrite filter_app, length_app, radix_filter_map__count_add_calls, length_map.
    destruct j as [|j].
    + rewrite (radix_filter_ext__count_add_calls (fun ys : list A => Nat.eqb (length (x::ys)) 0) (fun _ => false)).
      2: intros; reflexivity.
      rewrite radix_filter_false__count_add_calls, IH, lucas_nat_binomial_zero__digit_final_residue. reflexivity.
    + cbn [length Nat.eqb]. rewrite !IH. lia.
Qed.
Lemma radix_sublists_length__count_add_calls {A} (xs : list A) j :
  0 <= j ->
  Zlength (filter (fun ys => Zlength ys =? j) (sublists xs)) =
  LucasBinomialCoefficient (Zlength xs) j.
Proof.
  intros Hj. unfold LucasBinomialCoefficient.
  rewrite !Zlength_correct, Nat2Z.id.
  rewrite (radix_filter_ext__count_add_calls _ (fun ys => Nat.eqb (length ys) (Z.to_nat j))).
  - now rewrite radix_sublists_length_nat__count_add_calls.
  - intros ys _. rewrite Zlength_correct.
    rewrite <- (Z2Nat.id j) at 1 by lia.
    destruct (Z.eqb_spec (Z.of_nat (length ys)) (Z.of_nat (Z.to_nat j))), (Nat.eqb_spec (length ys) (Z.to_nat j)); try reflexivity; lia.
Qed.
Lemma radix_zrange_length__count_add_calls low high :
  low <= high -> Zlength (Zrange low high) = high-low.
Proof.
  assert (H : forall n low, length (Zrange_aux low n) = n).
  { induction n; intros; simpl; auto. }
  intros. unfold Zrange. rewrite Zlength_correct, H, Z2Nat.id; lia.
Qed.
Lemma radix_sublists_full_lengths__count_add_calls {A} (xs : list A) next :
  2 <= next ->
  Zlength (filter (fun ys => ((2 <=? Zlength ys) && (Zlength ys <? next))%bool)
    (sublists xs)) = P1066FullLengths (Zlength xs) next.
Proof.
  intros Hnext. replace next with (2 + Z.of_nat (Z.to_nat (next - 2))) by lia.
  generalize (Z.to_nat (next - 2)) as n. intros n.
  induction n as [|n IH].
  - change (2 + Z.of_nat 0%nat) with 2.
    rewrite (radix_filter_ext__count_add_calls _ (fun _ => false)).
    2: { intros ys _. destruct (Z.leb_spec0 2 (Zlength ys)); simpl; auto.
         destruct (Z.ltb_spec0 (Zlength ys) 2); simpl; [lia|reflexivity]. }
    rewrite radix_filter_false__count_add_calls. unfold P1066FullLengths.
    rewrite sum_Z_range_empty by lia. reflexivity.
  - rewrite Nat2Z.inj_succ.
    replace (2 + Z.succ (Z.of_nat n)) with ((2 + Z.of_nat n)+1) by lia.
    set (i := 2 + Z.of_nat n) in *.
    rewrite (radix_filter_ext__count_add_calls _ (fun ys =>
      (((2 <=? Zlength ys) && (Zlength ys <? i)) || (Zlength ys =? i))%bool)).
    2: { intros ys _. assert (2 <= i) by (unfold i; lia).
         destruct (Z.leb_spec0 2 (Zlength ys)),
                  (Z.ltb_spec0 (Zlength ys) (i+1)),
                  (Z.ltb_spec0 (Zlength ys) i),
                  (Z.eqb_spec (Zlength ys) i); simpl; try reflexivity; lia. }
    rewrite Zlength_correct, radix_filter_partition__count_add_calls.
    2: { intros ys _. destruct (Z.leb_spec0 2 (Zlength ys)),
                  (Z.ltb_spec0 (Zlength ys) i),
                  (Z.eqb_spec (Zlength ys) i); simpl; try reflexivity; lia. }
    rewrite Nat2Z.inj_add, <- !Zlength_correct, IH, radix_sublists_length__count_add_calls by (unfold i; lia).
    unfold P1066FullLengths. rewrite sum_Z_range_extend_right by (unfold i; lia).
    reflexivity.
Qed.
Lemma radix_sublists_cardinality__count_add_calls {A} (xs : list A) :
  Zlength (sublists xs) = 2^(Zlength xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (Zlength (sublists xs ++ map (cons x) (sublists xs)) = 2^(Zlength (x::xs))).
  rewrite Zlength_app, Zlength_map, Zlength_cons, IH. replace (Z.succ (Zlength xs)) with (Zlength xs + 1) by lia.
  rewrite Z.pow_add_r by (pose proof (Zlength_nonneg xs); lia).
  lia.
Qed.
Lemma radix_filter_length_bounds__count_add_calls {A} (f : A -> bool) (xs : list A) :
  0 <= Zlength (filter f xs) <= Zlength xs.
Proof.
  induction xs as [|x xs IH]; [change (0 <= 0 <= 0); lia|]. simpl filter. destruct (f x); rewrite !Zlength_cons; lia.
Qed.
Lemma radix_full_bound__count_add_calls n next :
  0 <= n -> 2 <= next -> 0 <= P1066FullLengths n next <= 2^n.
Proof.
  intros Hn Hnext.
  pose (xs := Zrange 0 n).
  assert (HL : Zlength xs = n) by (unfold xs; rewrite radix_zrange_length__count_add_calls by lia; lia).
  pose proof (radix_filter_length_bounds__count_add_calls
    (fun ys => ((2 <=? Zlength ys) && (Zlength ys <? next))%bool)
    (sublists xs)) as Hb.
  now rewrite radix_sublists_full_lengths__count_add_calls, radix_sublists_cardinality__count_add_calls, HL in Hb by lia.
Qed.
Lemma radix_full_step__count_add_calls n next : 2 <= next ->
  P1066FullLengths n (next+1) =
  P1066FullLengths n next + LucasBinomialCoefficient n next.
Proof.
  intros H. unfold P1066FullLengths. now apply sum_Z_range_extend_right.
Qed.
Lemma radix_small_bound__count_add_calls n : 0 <= n <= 511 ->
  2^n < 1000000^27 / 512.
Proof.
  intros Hn.
  pose proof (Z.pow_le_mono_r 2 n 511 ltac:(lia) ltac:(lia)).
  assert (2^511 < 1000000^27 / 512) by (vm_compute; reflexivity).
  lia.
Qed.
Lemma radix_sum_plus_bound__count_add_calls n next :
  0 <= n <= 511 -> 2 <= next ->
  0 <= P1066FullLengths n next + LucasBinomialCoefficient n next < 1000000^27.
Proof.
  intros Hn Hnext. rewrite <- radix_full_step__count_add_calls by lia.
  pose proof (radix_full_bound__count_add_calls n (next+1) ltac:(lia) ltac:(lia)).
  pose proof (radix_small_bound__count_add_calls n Hn).
  assert (1000000^27 / 512 <= 1000000^27) by (vm_compute; discriminate).
  lia.
Qed.
Lemma radix_filter_ext__count_sub_call {A} (f g : A -> bool) (xs : list A) :
  (forall x, In x xs -> f x = g x) -> filter f xs = filter g xs.
Proof.
  intros H. induction xs as [|x xs IH]; simpl in *; [reflexivity|].
  rewrite (H x (or_introl eq_refl)), IH; [reflexivity|].
  intros y Hy. apply H. auto.
Qed.
Lemma radix_filter_false__count_sub_call {A} (xs : list A) : filter (fun _ => false) xs = [].
Proof. induction xs; simpl; auto. Qed.
Lemma radix_filter_map__count_sub_call {A B} (f : B -> bool) (g : A -> B) xs :
  filter f (map g xs) = map g (filter (fun x => f (g x)) xs).
Proof.
  induction xs as [|x xs IH]; simpl; auto.
  destruct (f (g x)); simpl; now rewrite IH.
Qed.
Lemma radix_filter_partition__count_sub_call {A} (f g : A -> bool) (xs : list A) :
  (forall x, In x xs -> (f x && g x)%bool = false) ->
  length (filter (fun x => (f x || g x)%bool) xs) =
  (length (filter f xs) + length (filter g xs))%nat.
Proof.
  intros H. induction xs as [|x xs IH]; simpl in *; [reflexivity|].
  specialize (IH (fun y Hy => H y (or_intror Hy))).
  specialize (H x (or_introl eq_refl)).
  destruct (f x), (g x); simpl in *; try discriminate; lia.
Qed.
Lemma radix_sublists_length_nat__count_sub_call {A} (xs : list A) (j : nat) :
  length (filter (fun ys => Nat.eqb (length ys) j) (sublists xs)) =
  LucasNatBinomial (length xs) j.
Proof.
  revert j. induction xs as [|x xs IH]; intro j.
  - destruct j; reflexivity.
  - cbn [sublists length LucasNatBinomial].
    rewrite filter_app, length_app, radix_filter_map__count_sub_call, length_map.
    destruct j as [|j].
    + rewrite (radix_filter_ext__count_sub_call (fun ys : list A => Nat.eqb (length (x::ys)) 0) (fun _ => false)).
      2: intros; reflexivity.
      rewrite radix_filter_false__count_sub_call, IH, lucas_nat_binomial_zero__digit_final_residue. reflexivity.
    + cbn [length Nat.eqb]. rewrite !IH. lia.
Qed.
Lemma radix_sublists_length__count_sub_call {A} (xs : list A) j :
  0 <= j ->
  Zlength (filter (fun ys => Zlength ys =? j) (sublists xs)) =
  LucasBinomialCoefficient (Zlength xs) j.
Proof.
  intros Hj. unfold LucasBinomialCoefficient.
  rewrite !Zlength_correct, Nat2Z.id.
  rewrite (radix_filter_ext__count_sub_call _ (fun ys => Nat.eqb (length ys) (Z.to_nat j))).
  - now rewrite radix_sublists_length_nat__count_sub_call.
  - intros ys _. rewrite Zlength_correct.
    rewrite <- (Z2Nat.id j) at 1 by lia.
    destruct (Z.eqb_spec (Z.of_nat (length ys)) (Z.of_nat (Z.to_nat j))), (Nat.eqb_spec (length ys) (Z.to_nat j)); try reflexivity; lia.
Qed.
Lemma radix_zrange_length__count_sub_call low high :
  low <= high -> Zlength (Zrange low high) = high-low.
Proof.
  assert (H : forall n low, length (Zrange_aux low n) = n).
  { induction n; intros; simpl; auto. }
  intros. unfold Zrange. rewrite Zlength_correct, H, Z2Nat.id; lia.
Qed.
Lemma radix_sublists_full_lengths__count_sub_call {A} (xs : list A) next :
  2 <= next ->
  Zlength (filter (fun ys => ((2 <=? Zlength ys) && (Zlength ys <? next))%bool)
    (sublists xs)) = P1066FullLengths (Zlength xs) next.
Proof.
  intros Hnext. replace next with (2 + Z.of_nat (Z.to_nat (next - 2))) by lia.
  generalize (Z.to_nat (next - 2)) as n. intros n.
  induction n as [|n IH].
  - change (2 + Z.of_nat 0%nat) with 2.
    rewrite (radix_filter_ext__count_sub_call _ (fun _ => false)).
    2: { intros ys _. destruct (Z.leb_spec0 2 (Zlength ys)); simpl; auto.
         destruct (Z.ltb_spec0 (Zlength ys) 2); simpl; [lia|reflexivity]. }
    rewrite radix_filter_false__count_sub_call. unfold P1066FullLengths.
    rewrite sum_Z_range_empty by lia. reflexivity.
  - rewrite Nat2Z.inj_succ.
    replace (2 + Z.succ (Z.of_nat n)) with ((2 + Z.of_nat n)+1) by lia.
    set (i := 2 + Z.of_nat n) in *.
    rewrite (radix_filter_ext__count_sub_call _ (fun ys =>
      (((2 <=? Zlength ys) && (Zlength ys <? i)) || (Zlength ys =? i))%bool)).
    2: { intros ys _. assert (2 <= i) by (unfold i; lia).
         destruct (Z.leb_spec0 2 (Zlength ys)),
                  (Z.ltb_spec0 (Zlength ys) (i+1)),
                  (Z.ltb_spec0 (Zlength ys) i),
                  (Z.eqb_spec (Zlength ys) i); simpl; try reflexivity; lia. }
    rewrite Zlength_correct, radix_filter_partition__count_sub_call.
    2: { intros ys _. destruct (Z.leb_spec0 2 (Zlength ys)),
                  (Z.ltb_spec0 (Zlength ys) i),
                  (Z.eqb_spec (Zlength ys) i); simpl; try reflexivity; lia. }
    rewrite Nat2Z.inj_add, <- !Zlength_correct, IH, radix_sublists_length__count_sub_call by (unfold i; lia).
    unfold P1066FullLengths. rewrite sum_Z_range_extend_right by (unfold i; lia).
    reflexivity.
Qed.
Lemma radix_sublists_cardinality__count_sub_call {A} (xs : list A) :
  Zlength (sublists xs) = 2^(Zlength xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  change (Zlength (sublists xs ++ map (cons x) (sublists xs)) = 2^(Zlength (x::xs))).
  rewrite Zlength_app, Zlength_map, Zlength_cons, IH. replace (Z.succ (Zlength xs)) with (Zlength xs + 1) by lia.
  rewrite Z.pow_add_r by (pose proof (Zlength_nonneg xs); lia).
  lia.
Qed.
Lemma radix_filter_length_bounds__count_sub_call {A} (f : A -> bool) (xs : list A) :
  0 <= Zlength (filter f xs) <= Zlength xs.
Proof.
  induction xs as [|x xs IH]; [change (0 <= 0 <= 0); lia|]. simpl filter. destruct (f x); rewrite !Zlength_cons; lia.
Qed.
Lemma radix_binomial_bound__count_sub_call n j :
  0 <= n -> 0 <= j -> 0 <= LucasBinomialCoefficient n j <= 2^n.
Proof.
  intros Hn Hj.
  pose (xs := Zrange 0 n).
  assert (HL : Zlength xs = n) by (unfold xs; rewrite radix_zrange_length__count_sub_call by lia; lia).
  pose proof (radix_filter_length_bounds__count_sub_call (fun ys => Zlength ys =? j) (sublists xs)) as Hb.
  now rewrite radix_sublists_length__count_sub_call, radix_sublists_cardinality__count_sub_call, HL in Hb by lia.
Qed.
Lemma radix_full_bound__count_sub_call n next :
  0 <= n -> 2 <= next -> 0 <= P1066FullLengths n next <= 2^n.
Proof.
  intros Hn Hnext.
  pose (xs := Zrange 0 n).
  assert (HL : Zlength xs = n) by (unfold xs; rewrite radix_zrange_length__count_sub_call by lia; lia).
  pose proof (radix_filter_length_bounds__count_sub_call
    (fun ys => ((2 <=? Zlength ys) && (Zlength ys <? next))%bool)
    (sublists xs)) as Hb.
  now rewrite radix_sublists_full_lengths__count_sub_call, radix_sublists_cardinality__count_sub_call, HL in Hb by lia.
Qed.
Lemma radix_full_step__count_sub_call n next : 2 <= next ->
  P1066FullLengths n (next+1) =
  P1066FullLengths n next + LucasBinomialCoefficient n next.
Proof.
  intros H. unfold P1066FullLengths. now apply sum_Z_range_extend_right.
Qed.
Lemma radix_small_bound__count_sub_call n : 0 <= n <= 511 ->
  2^n < 1000000^27 / 512.
Proof.
  intros Hn.
  pose proof (Z.pow_le_mono_r 2 n 511 ltac:(lia) ltac:(lia)).
  assert (2^511 < 1000000^27 / 512) by (vm_compute; reflexivity).
  lia.
Qed.
Lemma radix_binomial_mono__count_sub_call n m j :
  0 <= n <= m -> 0 <= j ->
  LucasBinomialCoefficient n j <= LucasBinomialCoefficient m j.
Proof.
  intros Hnm Hj.
  unfold LucasBinomialCoefficient.
  assert (H : (Z.to_nat n <= Z.to_nat m)%nat) by lia.
  apply Nat2Z.inj_le.
  generalize (Z.to_nat j) as k. intros k.
  induction H as [|m' Hle IH]; [lia|].
  destruct k; [rewrite !lucas_nat_binomial_zero__digit_final_residue; lia|].
  cbn [LucasNatBinomial]. lia.
Qed.
Lemma radix_sum_plus_bound__count_sub_call n next :
  0 <= n <= 511 -> 2 <= next ->
  0 <= P1066FullLengths n next + LucasBinomialCoefficient n next < 1000000^27.
Proof.
  intros Hn Hnext. rewrite <- radix_full_step__count_sub_call by lia.
  pose proof (radix_full_bound__count_sub_call n (next+1) ltac:(lia) ltac:(lia)).
  pose proof (radix_small_bound__count_sub_call n Hn).
  assert (1000000^27 / 512 <= 1000000^27) by (vm_compute; discriminate).
  lia.
Qed.
Lemma radix_difference_bound__count_sub_call n restricted next :
  0 <= restricted <= n -> n <= 511 -> 2 <= next ->
  0 <= P1066FullLengths n next + LucasBinomialCoefficient n next -
      LucasBinomialCoefficient restricted next < 1000000^27.
Proof.
  intros Hnr Hn Hnext.
  pose proof (radix_sum_plus_bound__count_sub_call n next ltac:(lia) Hnext).
  pose proof (radix_full_bound__count_sub_call n next ltac:(lia) Hnext).
  pose proof (radix_binomial_bound__count_sub_call restricted next ltac:(lia) ltac:(lia)).
  pose proof (radix_binomial_mono__count_sub_call restricted n next Hnr ltac:(lia)).
  lia.
Qed.
Lemma radix_row_data__count_sub_call upper limit index rows default :
  0 <= index < Zlength rows -> index <= limit ->
  P1066BinomialPrefix upper limit rows ->
  Forall (Z.le 0) (Znth index rows default) /\
  Forall (Z.ge 999999) (Znth index rows default) /\
  P1066LimbValue (Znth index rows default) = LucasBinomialCoefficient upper index.
Proof.
  intros Hidx Hlim Hprefix.
  rewrite (Znth_indep rows index default nil) by lia.
  destruct (Hprefix index ltac:(lia)) as [Hdigits Hval].
  split; [|split; [|exact Hval]].
  - apply Forall_forall. intros limb Hin.
    rewrite Forall_forall in Hdigits. exact (proj1 (Hdigits limb Hin)).
  - apply Forall_forall. intros limb Hin.
    rewrite Forall_forall in Hdigits. specialize (Hdigits limb Hin).
    change (0 <= limb < 1000000) in Hdigits.
    apply Z.le_ge. lia.
Qed.
