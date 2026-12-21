Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import p1311_goal.

Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2011.P1311.p1311_lib.
Local Open Scope sac.


(* Fast path for generated conjunctions. Leaf solver is supplied by the proof.
   No normalization or unbounded search; use ordinary tactics for other shapes. *)
Ltac qcp_fast_parts leaf :=
  lazymatch goal with
  | |- _ |-- ?A && ?B => apply _derivable1_andp_intros; qcp_fast_parts leaf
  | |- _ |-- “ _ ” => apply dump_spatial_left; leaf
  | |- ?A && ?B |-- ?A => apply derivable1_andp_elim1
  | |- ?A && ?B |-- ?B => apply derivable1_andp_elim2
  | _ => cancel
  end.

(* Bound exploratory solvers locally; timeout leaves the obligation unproved. *)
Ltac qcp_try_arith := first [assumption | reflexivity | timeout 2 lia | timeout 3 nia].

Ltac qcp_intro_safety :=
  lazymatch goal with
  | |- _ \/ _ => right; intros
  | _ => intros
  end.

Ltac qcp_safety_pure :=
  qcp_intro_safety;
  unfold derivable1, andp, coq_prop;
  intros _ _;
  repeat match goal with |- _ /\ _ => split end;
  qcp_try_arith.

Lemma p1311_get_eq_Znth : forall (index : Z) (items : list Z),
  p1311_get index items = Znth index items 0.
Proof.
  intros index items. unfold p1311_get, Znth. reflexivity.
Qed.

Lemma p1311_pre_color_bounds : forall (colors prices : list Z) (n k p index : Z),
  p1311_pre colors prices n k p -> 0 <= index < n ->
  0 <= p1311_get index colors < k.
Proof.
  intros colors prices n k p index Hpre Hrange.
  unfold p1311_pre in Hpre.
  destruct Hpre as (Hn_range & Hk_range & Hp_range & Hlen_colors & Hlen_prices & Hvalid).
  exact (proj1 (Hvalid index Hrange)).
Qed.

Lemma p1311_get_replace_zero_same : forall (items : list Z) (index : Z),
  p1311_get index (replace_Znth index 0 items) = 0.
Proof.
  intros items index.
  unfold p1311_get, Znth, replace_Znth.
  generalize (Z.to_nat index).
  induction items as [| head tail IH]; intros nat_index; destruct nat_index; simpl; auto.
Qed.

Lemma p1311_get_replace_zero_diff : forall (items : list Z) (updated read_idx : Z),
  0 <= updated -> 0 <= read_idx -> updated <> read_idx ->
  p1311_get read_idx (replace_Znth updated 0 items) = p1311_get read_idx items.
Proof.
  intros items updated read_idx Hupdated Hread Hneq.
  assert (Hto : Z.to_nat updated <> Z.to_nat read_idx).
  { intro Heq; apply Hneq.
    rewrite <- (Z2Nat.id updated Hupdated).
    rewrite Heq.
    rewrite Z2Nat.id by exact Hread.
    reflexivity. }
  unfold p1311_get, Znth, replace_Znth.
  assert (Hnat : forall (items0 : list Z) (nat_updated nat_read : nat),
      nat_updated <> nat_read ->
      nth nat_read (replace_nth nat_updated items0 0) 0 = nth nat_read items0 0).
  { induction items0 as [| head tail IH]; intros nat_updated nat_read Hnatneq;
      destruct nat_updated; destruct nat_read; simpl; auto;
      try contradiction;
      try (apply IH; intro Heq; apply Hnatneq; f_equal; exact Heq). }
  apply Hnat; exact Hto.
Qed.

Lemma p1311_count_empty_succ : forall (items : list Z) (start color_index : Z),
  0 <= start -> p1311_count items (start + 1) start color_index = 0.
Proof.
  intros items start color_index Hstart.
  unfold p1311_count, p1311_indices.
  replace (start - (start + 1)) with (-1) by lia.
  cbn; reflexivity.
Qed.

Lemma p1311_count_empty : forall (items : list Z) (start color_index : Z),
  p1311_count items start start color_index = 0.
Proof.
  intros items start color_index.
  unfold p1311_count, p1311_indices.
  replace (start - start) with 0 by lia.
  cbn; reflexivity.
Qed.

Lemma p1311_reset_done_tables : forall (colors totals suffix : list Z)
  (k done cut : Z),
  0 <= k -> cut >= k ->
  p1311_reset colors totals suffix k done cut ->
  p1311_tables colors totals suffix k done done.
Proof.
  intros colors totals suffix k done cut Hk Hcut Hreset.
  unfold p1311_reset in Hreset.
  unfold p1311_tables. intros c Hrange.
  destruct (Hreset c Hrange) as (Htotal_count & Htotal_bounds & Hbelow & Habove).
  assert (Hbad_zero : p1311_get c suffix = 0) by (apply Hbelow; lia).
  assert (Htotal_nonneg : 0 <= p1311_get c totals) by lia.
  split; [ exact Htotal_count | split; [ rewrite Hbad_zero; symmetry; apply p1311_count_empty_succ; lia
    | split; [ lia | lia ] ] ].
Qed.

Lemma p1311_get_replace_same_value : forall (items : list Z) (index value : Z),
  0 <= index -> index < Zlength items ->
  p1311_get index (replace_Znth index value items) = value.
Proof.
  intros items index value Hindex_nonneg Hindex_bound.
  revert index Hindex_nonneg Hindex_bound.
  induction items as [| head tail IH]; intros index Hindex_nonneg Hindex_bound.
  - exfalso. unfold Zlength in Hindex_bound; cbn in Hindex_bound; lia.
  - destruct (Z.eq_dec index 0) as [Hindex_zero | Hindex_nonzero].
    + subst index. unfold p1311_get, Znth, replace_Znth. reflexivity.
    + assert (Hindex_positive : 0 < index) by lia.
      assert (Hpred_bound : index - 1 < Zlength tail).
      { rewrite Zlength_cons in Hindex_bound; lia. }
      assert (Hto_nat : Z.to_nat index = S (Z.to_nat (index - 1))).
      { remember (Z.to_nat (index - 1)) as predecessor_nat.
        assert (Hpred_eq : index - 1 = Z.of_nat predecessor_nat).
        { rewrite Heqpredecessor_nat. symmetry. apply Z2Nat.id; lia. }
        assert (Hindex_eq : index = Z.of_nat (S predecessor_nat)).
        { rewrite Nat2Z.inj_succ. lia. }
        rewrite Hindex_eq. apply Nat2Z.id. }
      assert (IHpred : p1311_get (index - 1) (replace_Znth (index - 1) value tail) = value).
      { apply IH; [lia | exact Hpred_bound]. }
      unfold p1311_get, Znth, replace_Znth in IHpred.
      unfold p1311_get, Znth, replace_Znth.
      rewrite Hto_nat. cbn.
      exact IHpred.
Qed.

Lemma p1311_get_replace_value_diff : forall (items : list Z) (updated read_idx value : Z),
  0 <= updated -> 0 <= read_idx -> updated <> read_idx ->
  p1311_get read_idx (replace_Znth updated value items) = p1311_get read_idx items.
Proof.
  intros items updated read_idx value Hupdated Hread Hneq.
  assert (Hto : Z.to_nat updated <> Z.to_nat read_idx).
  { intro Heq; apply Hneq.
    rewrite <- (Z2Nat.id updated Hupdated).
    rewrite Heq.
    rewrite Z2Nat.id by exact Hread.
    reflexivity. }
  unfold p1311_get, Znth, replace_Znth.
  assert (Hnat : forall (items0 : list Z) (nat_updated nat_read : nat),
      nat_updated <> nat_read ->
      nth nat_read (replace_nth nat_updated items0 value) 0 = nth nat_read items0 0).
  { induction items0 as [| head tail IH]; intros nat_updated nat_read Hnatneq;
      destruct nat_updated; destruct nat_read; simpl; auto;
      try contradiction;
      try (apply IH; intro Heq; apply Hnatneq; f_equal; exact Heq). }
  apply Hnat; exact Hto.
Qed.

Lemma p1311_seq_succ : forall (start m : nat),
  seq start (S m) = seq start m ++ @cons nat (Nat.add start m) (@nil nat).
Proof.
  intros start m; revert start.
  induction m as [| m IH]; intros start.
  - simpl. f_equal; lia.
  - change ((@cons nat start (seq (S start) (S m))) =
      ((@cons nat start (seq (S start) m)) ++ @cons nat (Nat.add start (S m)) (@nil nat))).
    rewrite (IH (S start)).
    assert (Heq : Nat.add (S start) m = Nat.add start (S m)) by lia.
    rewrite Heq; reflexivity.
Qed.

Lemma p1311_seq_app : forall (start n m : nat),
  seq start (Nat.add n m) = seq start n ++ seq (Nat.add start n) m.
Proof.
  intros start n; revert start.
  induction n as [| n IH]; intros start m.
  - simpl. f_equal; lia.
  - change ((@cons nat start (seq (S start) (Nat.add n m))) =
      ((@cons nat start (seq (S start) n)) ++ seq (Nat.add start (S n)) m)).
    rewrite (IH (S start) m).
    assert (Heq : Nat.add (S start) n = Nat.add start (S n)) by lia.
    rewrite Heq; reflexivity.
Qed.

Lemma p1311_seq_length : forall (start n : nat), length (seq start n) = n.
Proof.
  intros start n; revert start.
  induction n as [| n IH]; intros start; simpl; auto.
Qed.

Lemma p1311_seq_mem : forall (start length position : nat),
  In position (seq start length) <->
  Nat.le start position /\ Nat.lt position (Nat.add start length).
Proof.
  intros start length; revert start.
  induction length as [| length IH]; intros start position; split; intro H.
  - simpl in H; contradiction.
  - destruct H as [Hlower Hupper]; simpl in Hupper; lia.
  - simpl in H. destruct H as [Hsame | Htail].
    + subst position; split; lia.
    + apply (IH (S start) position) in Htail. destruct Htail as [Hlower Hupper]; split; lia.
  - destruct H as [Hlower Hupper].
    simpl. destruct (Nat.eq_dec position start) as [Hsame | Hdiff].
    + left; lia.
    + right. apply (IH (S start) position); split; lia.
Qed.

Lemma p1311_Z_to_nat_succ : forall z : Z,
  0 <= z -> Z.to_nat (z + 1) = S (Z.to_nat z).
Proof.
  intros z Hz.
  remember (Z.to_nat z) as nat_z.
  assert (Hznat : z = Z.of_nat nat_z).
  { rewrite Heqnat_z. symmetry. apply Z2Nat.id; exact Hz. }
  assert (Hzsucc : z + 1 = Z.of_nat (S nat_z)).
  { rewrite Hznat, Nat2Z.inj_succ. reflexivity. }
  rewrite Hzsucc. apply Nat2Z.id.
Qed.

Lemma p1311_indices_succ : forall lo hi : Z,
  0 <= lo -> lo <= hi ->
  p1311_indices lo (hi + 1) = p1311_indices lo hi ++ @cons Z hi (@nil Z).
Proof.
  intros lo hi Hlo Hle.
  unfold p1311_indices.
  replace (hi + 1 - lo) with ((hi - lo) + 1) by lia.
  assert (Hlen : Z.to_nat ((hi - lo) + 1) = S (Z.to_nat (hi - lo))).
  { apply p1311_Z_to_nat_succ; lia. }
  rewrite Hlen.
  rewrite p1311_seq_succ.
  rewrite map_app. cbn.
  assert (Hindex : Z.of_nat (Nat.add (Z.to_nat lo) (Z.to_nat (hi - lo))) = hi).
  { rewrite <- Z2Nat.inj_add by lia.
    rewrite Z2Nat.id by lia.
    lia. }
  rewrite Hindex. reflexivity.
Qed.

Lemma p1311_indices_app : forall lo mid hi : Z,
  0 <= lo -> lo <= mid -> mid <= hi ->
  p1311_indices lo hi = p1311_indices lo mid ++ p1311_indices mid hi.
Proof.
  intros lo mid hi Hlo Hmidlo Hmidhi.
  unfold p1311_indices.
  assert (Hlen : Z.to_nat (hi - lo) = Nat.add (Z.to_nat (mid - lo)) (Z.to_nat (hi - mid))).
  { replace (hi - lo) with ((mid - lo) + (hi - mid)) by lia.
    apply Z2Nat.inj_add; lia. }
  assert (Hstart : Nat.add (Z.to_nat lo) (Z.to_nat (mid - lo)) = Z.to_nat mid).
  { symmetry. assert (Hmid_eq : mid = lo + (mid - lo)) by lia.
    rewrite Hmid_eq at 1.
    apply Z2Nat.inj_add; lia. }
  rewrite Hlen.
  rewrite p1311_seq_app.
  rewrite map_app.
  rewrite Hstart. reflexivity.
Qed.

Lemma p1311_indices_mem : forall lo hi x : Z,
  0 <= lo -> lo <= hi ->
  In x (p1311_indices lo hi) <-> lo <= x < hi.
Proof.
  intros lo hi x Hlo Hle.
  unfold p1311_indices.
  split; intro H.
  - apply in_map_iff in H.
    destruct H as (position & Hposition & Hinseq).
    subst x.
    apply p1311_seq_mem in Hinseq.
    destruct Hinseq as (Hlower & Hupper).
    assert (HloZ : Z.of_nat (Z.to_nat lo) = lo) by (apply Z2Nat.id; exact Hlo).
    assert (Hlen_nonneg : 0 <= hi - lo) by lia.
    assert (HlenZ : Z.of_nat (Z.to_nat (hi - lo)) = hi - lo) by (apply Z2Nat.id; exact Hlen_nonneg).
    lia.
  - apply in_map_iff.
    exists (Z.to_nat x).
    split.
    + apply Z2Nat.id; lia.
    + apply p1311_seq_mem.
      assert (HloZ : Z.of_nat (Z.to_nat lo) = lo) by (apply Z2Nat.id; exact Hlo).
      assert (Hlen_nonneg : 0 <= hi - lo) by lia.
      assert (HlenZ : Z.of_nat (Z.to_nat (hi - lo)) = hi - lo) by (apply Z2Nat.id; exact Hlen_nonneg).
      assert (Hx_nonneg : 0 <= x) by lia.
      assert (HxZ : Z.of_nat (Z.to_nat x) = x) by (apply Z2Nat.id; exact Hx_nonneg).
      lia.
Qed.

Lemma p1311_filter_length_le : forall {A : Type} (f : A -> bool) (items : list A),
  Nat.le (length (filter f items)) (length items).
Proof.
  intros A f items.
  induction items as [| head tail IH]; simpl; auto.
  destruct (f head); simpl; lia.
Qed.

Lemma p1311_filter_ext_in : forall {A : Type} (f g : A -> bool) (items : list A),
  (forall x, In x items -> f x = g x) ->
  filter f items = filter g items.
Proof.
  intros A f g items Hext.
  induction items as [| head tail IH]; simpl; auto.
  destruct (f head) eqn:Hf; destruct (g head) eqn:Hg.
  - f_equal. apply IH. intros x Hx; apply Hext; right; exact Hx.
  - assert (Hbad := Hext head (or_introl eq_refl)). congruence.
  - assert (Hbad := Hext head (or_introl eq_refl)). congruence.
  - apply IH. intros x Hx; apply Hext; right; exact Hx.
Qed.

Lemma p1311_filter_false : forall {A : Type} (f : A -> bool) (items : list A),
  (forall x, In x items -> f x = false) -> filter f items = @nil A.
Proof.
  intros A f items Hfalse.
  induction items as [| head tail IH]; simpl; auto.
  destruct (f head) eqn:Hf.
  - assert (Hbad := Hfalse head (or_introl eq_refl)); congruence.
  - apply IH. intros x Hx; apply Hfalse; right; exact Hx.
Qed.

Lemma p1311_existsb_true_mem : forall {A : Type} (f : A -> bool) (items : list A) x,
  In x items -> f x = true -> existsb f items = true.
Proof.
  intros A f items.
  induction items as [| head tail IH]; intros x Hin Htrue; simpl in *.
  - contradiction.
  - destruct Hin as [Hsame | Htail].
    + subst x. rewrite Htrue. reflexivity.
    + rewrite (IH x Htail Htrue). destruct (f head); reflexivity.
Qed.

Lemma p1311_existsb_false : forall {A : Type} (f : A -> bool) (items : list A),
  (forall x, In x items -> f x = false) -> existsb f items = false.
Proof.
  intros A f items Hfalse.
  induction items as [| head tail IH]; simpl; auto.
  destruct (f head) eqn:Hf.
  - assert (Hbad := Hfalse head (or_introl eq_refl)); congruence.
  - apply IH. intros x Hx; apply Hfalse; right; exact Hx.
Qed.

Lemma p1311_count_succ_same : forall (items : list Z) (lo hi color : Z),
  0 <= lo -> lo <= hi -> p1311_get hi items = color ->
  p1311_count items lo (hi + 1) color = p1311_count items lo hi color + 1.
Proof.
  intros items lo hi color Hlo Hle Hget.
  unfold p1311_count.
  rewrite (p1311_indices_succ lo hi) by assumption.
  rewrite filter_app.
  set (tail := filter (fun j => Z.eqb (p1311_get j items) color) (@cons Z hi (@nil Z))).
  assert (Hbeq : Z.eqb (p1311_get hi items) color = true).
  { apply Z.eqb_eq; exact Hget. }
  assert (Htail : tail = @cons Z hi (@nil Z)).
  { subst tail. simpl. rewrite Hbeq. reflexivity. }
  rewrite Htail.
  rewrite app_length. cbn.
  rewrite Nat2Z.inj_add. lia.
Qed.

Lemma p1311_count_succ_diff : forall (items : list Z) (lo hi color : Z),
  0 <= lo -> lo <= hi -> p1311_get hi items <> color ->
  p1311_count items lo (hi + 1) color = p1311_count items lo hi color.
Proof.
  intros items lo hi color Hlo Hle Hget.
  unfold p1311_count.
  rewrite (p1311_indices_succ lo hi) by assumption.
  rewrite filter_app.
  assert (Hbeq : Z.eqb (p1311_get hi items) color = false).
  { destruct (Z.eqb (p1311_get hi items) color) eqn:Hcase.
    - apply Z.eqb_eq in Hcase; contradiction.
    - reflexivity. }
  set (tail := filter (fun j => Z.eqb (p1311_get j items) color) (@cons Z hi (@nil Z))).
  assert (Htail : tail = @nil Z).
  { subst tail. simpl. rewrite Hbeq. reflexivity. }
  rewrite Htail.
  rewrite app_length. cbn.
  lia.
Qed.

Lemma p1311_count_split : forall (items : list Z) (lo mid hi color : Z),
  0 <= lo -> lo <= mid -> mid <= hi ->
  p1311_count items lo hi color =
  p1311_count items lo mid color + p1311_count items mid hi color.
Proof.
  intros items lo mid hi color Hlo Hmidlo Hmidhi.
  unfold p1311_count.
  rewrite (p1311_indices_app lo mid hi) by assumption.
  rewrite filter_app.
  rewrite app_length.
  rewrite Nat2Z.inj_add. reflexivity.
Qed.

Definition p1311_pair_term (colors prices : list Z) (p right : Z) : Z :=
  Z.of_nat (length (filter
    (fun left => andb (Z.eqb (p1311_get left colors) (p1311_get right colors))
                      (p1311_cheap prices p left (right + 1)))
    (p1311_indices 0 right))).

Lemma p1311_pair_term_le : forall (colors prices : list Z) (p right : Z),
  0 <= right -> p1311_pair_term colors prices p right <= right.
Proof.
  intros colors prices p right Hright.
  unfold p1311_pair_term.
  set (items := p1311_indices 0 right).
  set (predicate := fun left : Z =>
    andb (Z.eqb (p1311_get left colors) (p1311_get right colors))
         (p1311_cheap prices p left (right + 1))).
  change (Z.of_nat (length (filter predicate items)) <= right).
  assert (Hfilter : Nat.le (length (filter predicate items)) (length items)).
  { apply p1311_filter_length_le. }
  assert (Hlen : length items = Z.to_nat right).
  { unfold items, p1311_indices. rewrite map_length, p1311_seq_length.
    f_equal. f_equal. lia. }
  assert (HZlen : Z.of_nat (Z.to_nat right) = right).
  { apply Z2Nat.id; exact Hright. }
  assert (HZfilter : Z.of_nat (length (filter predicate items)) <=
                     Z.of_nat (length items)).
  { lia. }
  lia.
Qed.

Lemma p1311_fold_right_add_app : forall xs ys : list Z,
  fold_right Z.add 0 (xs ++ ys) = fold_right Z.add 0 xs + fold_right Z.add 0 ys.
Proof.
  induction xs as [| head tail IH]; intros ys; simpl.
  - lia.
  - rewrite IH. lia.
Qed.

Lemma p1311_pairs_succ : forall (colors prices : list Z) (p right : Z),
  0 <= right ->
  p1311_pairs colors prices p (right + 1) =
  p1311_pairs colors prices p right + p1311_pair_term colors prices p right.
Proof.
  intros colors prices p right Hright.
  unfold p1311_pairs at 1 2.
  rewrite (p1311_indices_succ 0 right) by lia.
  rewrite map_app.
  rewrite p1311_fold_right_add_app.
  cbn.
  unfold p1311_pair_term.
  lia.
Qed.

Lemma p1311_pair_term_cheap : forall (colors prices : list Z) (p right : Z),
  0 <= right -> p1311_get right prices <= p ->
  p1311_pair_term colors prices p right =
  p1311_count colors 0 right (p1311_get right colors).
Proof.
  intros colors prices p right Hright Hcheap.
  unfold p1311_pair_term, p1311_count.
  apply f_equal.
  apply f_equal.
  apply p1311_filter_ext_in.
  intros position Hposition.
  assert (Hrange := proj1 (p1311_indices_mem 0 right position ltac:(lia) Hright) Hposition).
  assert (HcheapPosition : p1311_cheap prices p position (right + 1) = true).
  { unfold p1311_cheap.
    apply p1311_existsb_true_mem with (x := right).
    - apply p1311_indices_mem; try lia.
    - apply Z.leb_le; exact Hcheap. }
  rewrite HcheapPosition.
  destruct (Z.eqb (p1311_get position colors) (p1311_get right colors)); reflexivity.
Qed.

Lemma p1311_pair_term_expensive : forall (colors prices : list Z) (p right last : Z),
  0 <= right -> p < p1311_get right prices ->
  p1311_last prices p right last ->
  p1311_pair_term colors prices p right =
  p1311_count colors 0 (last + 1) (p1311_get right colors).
Proof.
  intros colors prices p right last Hright Hexpensive Hlast.
  unfold p1311_last in Hlast.
  destruct Hlast as (Hlast_range & Hlast_value & Hlast_gap).
  assert (Hlow : 0 <= last + 1) by lia.
  assert (Hmid : last + 1 <= right) by lia.
  unfold p1311_pair_term, p1311_count.
  rewrite (p1311_indices_app 0 (last + 1) right) by lia.
  set (prefix := p1311_indices 0 (last + 1)).
  set (suffix := p1311_indices (last + 1) right).
  assert (Hprefix : filter
    (fun left => andb (Z.eqb (p1311_get left colors) (p1311_get right colors))
                      (p1311_cheap prices p left (right + 1))) prefix =
    filter (fun left => Z.eqb (p1311_get left colors) (p1311_get right colors)) prefix).
  { subst prefix. apply p1311_filter_ext_in. intros position Hposition.
    assert (Hrange := proj1 (p1311_indices_mem 0 (last + 1) position ltac:(lia) Hlow) Hposition).
    assert (Hlast_nonneg : 0 <= last).
    { destruct Hlast_value as [Hminus | Hcheap_last]; lia. }
    assert (Hlast_cheap : p1311_get last prices <= p).
    { destruct Hlast_value as [Hminus | Hcheap_last]; [lia | exact (proj2 Hcheap_last)]. }
    assert (HcheapPosition : p1311_cheap prices p position (right + 1) = true).
    { unfold p1311_cheap.
      apply p1311_existsb_true_mem with (x := last).
      - apply p1311_indices_mem; try lia.
      - apply Z.leb_le; exact Hlast_cheap. }
    rewrite HcheapPosition.
    destruct (Z.eqb (p1311_get position colors) (p1311_get right colors)); reflexivity. }
  assert (Hsuffix : filter
    (fun left => andb (Z.eqb (p1311_get left colors) (p1311_get right colors))
                      (p1311_cheap prices p left (right + 1))) suffix = @nil Z).
  { subst suffix. apply p1311_filter_false. intros position Hposition.
    assert (Hrange := proj1 (p1311_indices_mem (last + 1) right position Hlow Hmid) Hposition).
    assert (HcheapPosition : p1311_cheap prices p position (right + 1) = false).
    { unfold p1311_cheap.
      apply p1311_existsb_false.
      intros candidate Hcandidate.
      assert (Hcandidate_range := proj1 (p1311_indices_mem position (right + 1) candidate ltac:(lia) ltac:(lia)) Hcandidate).
      assert (Hcandidate_gt : p < p1311_get candidate prices).
      { destruct (Z.eq_dec candidate right) as [Hsame | Hdiff].
        - subst candidate; exact Hexpensive.
        - apply Hlast_gap; lia. }
      apply Z.leb_gt; exact Hcandidate_gt. }
    rewrite HcheapPosition.
    destruct (Z.eqb (p1311_get position colors) (p1311_get right colors)); reflexivity. }
  subst prefix; subst suffix.
  rewrite filter_app.
  rewrite Hprefix, Hsuffix.
  rewrite app_length. cbn.
  lia.
Qed.

Lemma p1311_pairs_bound2 : forall (colors prices : list Z) (p right : Z),
  0 <= right -> 2 * p1311_pairs colors prices p right <= right * (right - 1).
Proof.
  intros colors prices p right Hright.
  remember (Z.to_nat right) as length_nat.
  revert colors prices p right Hright Heqlength_nat.
  induction length_nat as [| length_nat IH]; intros colors prices p right Hright Heqlength.
  - assert (Hzero : right = 0).
    { assert (Hz : Z.of_nat (Z.to_nat right) = right) by (apply Z2Nat.id; exact Hright).
      rewrite <- Heqlength in Hz. simpl in Hz. lia. }
    subst right.
    unfold p1311_pairs, p1311_indices; cbn.
    lia.
  - assert (Hright_nat : right = Z.of_nat (S length_nat)).
    { assert (Hz : Z.of_nat (Z.to_nat right) = right) by (apply Z2Nat.id; exact Hright).
      rewrite <- Heqlength in Hz. symmetry; exact Hz. }
    assert (Hprev_nonneg : 0 <= right - 1) by lia.
    assert (Hprev_nat : Z.to_nat (right - 1) = length_nat).
    { assert (Hprev_eq : right - 1 = Z.of_nat length_nat).
      { rewrite Hright_nat, Nat2Z.inj_succ. lia. }
      rewrite Hprev_eq. apply Nat2Z.id. }
    assert (Hih := IH colors prices p (right - 1) Hprev_nonneg (eq_sym Hprev_nat)).
    assert (Hsucc := p1311_pairs_succ colors prices p (right - 1) Hprev_nonneg).
    assert (Hterm := p1311_pair_term_le colors prices p (right - 1) Hprev_nonneg).
    replace (p1311_pairs colors prices p right) with
      (p1311_pairs colors prices p ((right - 1) + 1)) by (f_equal; lia).
    rewrite Hsucc.
  assert (Hright_pos : 1 <= right) by lia.
    nia.
Qed.

Lemma p1311_pairs_global_bound : forall (colors prices : list Z) (p right : Z),
  0 <= right -> right <= 200000 -> p1311_pairs colors prices p right <= 19999900000.
Proof.
  intros colors prices p right Hright Hrightmax.
  assert (Hbound := p1311_pairs_bound2 colors prices p right Hright).
  assert (Hproduct : 0 <= (200000 - right) * (199999 + right)) by nia.
  nia.
Qed.

Lemma p1311_last_step_expensive : forall (prices : list Z) (p right last : Z),
  p1311_last prices p right last -> p < p1311_get right prices ->
  p1311_last prices p (right + 1) last.
Proof.
  intros prices p right last Hlast Hright.
  unfold p1311_last in *.
  destruct Hlast as (Hrange & Hvalue & Hgap).
  split; [ lia | split; [ exact Hvalue | ]].
  intros position Hposition.
  destruct (Z.eq_dec position right) as [Hsame | Hdiff].
  - subst position; exact Hright.
  - apply Hgap; lia.
Qed.

Lemma p1311_last_step_reset : forall (prices : list Z) (p right last : Z),
  0 <= right -> last = right -> p1311_get right prices <= p ->
  p1311_last prices p (right + 1) last.
Proof.
  intros prices p right last Hright Hlast Hcheap.
  subst last.
  unfold p1311_last.
  split; [ lia | split; [ right; split; [lia | exact Hcheap] | intros position Hposition; lia ] ].
Qed.

Lemma p1311_tables_step_expensive : forall (colors prices totals suffix : list Z)
  (p k right last current : Z),
  0 <= k -> 0 <= right -> 0 <= current -> current < k ->
  Zlength totals = k -> Zlength suffix = k ->
  current = p1311_get right colors ->
  p1311_last prices p right last ->
  p1311_tables colors totals suffix k right last ->
  p1311_tables colors
    (replace_Znth current (Znth current totals 0 + 1) totals)
    (replace_Znth current (Znth current suffix 0 + 1) suffix)
    k (right + 1) last.
Proof.
  intros colors prices totals suffix p k right last current Hk Hright Hcurrent_nonneg Hcurrent_lt Hlen_totals Hlen_suffix Hcolor Hlast Htables.
  unfold p1311_last in Hlast.
  destruct Hlast as (Hlast_range & Hlast_value & Hlast_gap).
  assert (Hlow : 0 <= last + 1) by lia.
  assert (Hmid : last + 1 <= right) by lia.
  unfold p1311_tables in *.
  intros color Hcolor_range.
  destruct (Htables color Hcolor_range) as (Htotal_old & Hbad_old & Hbounds & Htotal_bound).
  destruct Hbounds as (Hbad_nonneg & Hbad_le_total).
  destruct (Z.eq_dec color current) as [Hsame | Hdiff].
  - subst color.
    assert (Hsame_color : p1311_get right colors = current) by (symmetry; exact Hcolor).
    assert (Htotal_new_value :
      p1311_get current (replace_Znth current (Znth current totals 0 + 1) totals) =
      p1311_get current totals + 1).
    { rewrite (p1311_get_replace_same_value totals current (Znth current totals 0 + 1) Hcurrent_nonneg ltac:(lia)).
      replace (Znth current totals 0) with (p1311_get current totals) by
        (unfold p1311_get, Znth; reflexivity).
      reflexivity. }
    assert (Hbad_new_value :
      p1311_get current (replace_Znth current (Znth current suffix 0 + 1) suffix) =
      p1311_get current suffix + 1).
    { rewrite (p1311_get_replace_same_value suffix current (Znth current suffix 0 + 1) Hcurrent_nonneg ltac:(lia)).
      replace (Znth current suffix 0) with (p1311_get current suffix) by
        (unfold p1311_get, Znth; reflexivity).
      reflexivity. }
    assert (Htotal_count_new := p1311_count_succ_same colors 0 right current ltac:(lia) Hright Hsame_color).
    assert (Hbad_count_new := p1311_count_succ_same colors (last + 1) right current Hlow Hmid Hsame_color).
    repeat split.
    + rewrite Htotal_new_value, Htotal_old, Htotal_count_new; lia.
    + rewrite Hbad_new_value, Hbad_old, Hbad_count_new; lia.
    + rewrite Hbad_new_value; lia.
    + rewrite Hbad_new_value, Htotal_new_value; lia.
    + rewrite Htotal_new_value; lia.
  - assert (Hcurrent_diff : current <> color) by (intro Heq; apply Hdiff; symmetry; exact Heq).
    assert (Htotal_new_value :
      p1311_get color (replace_Znth current (Znth current totals 0 + 1) totals) =
      p1311_get color totals).
    { apply p1311_get_replace_value_diff; try assumption; try lia. }
    assert (Hbad_new_value :
      p1311_get color (replace_Znth current (Znth current suffix 0 + 1) suffix) =
      p1311_get color suffix).
    { apply p1311_get_replace_value_diff; try assumption; try lia. }
    assert (Hright_color_diff : p1311_get right colors <> color).
    { intro Hget. apply Hdiff. rewrite Hcolor. symmetry; exact Hget. }
    assert (Htotal_count_new := p1311_count_succ_diff colors 0 right color ltac:(lia) Hright Hright_color_diff).
    assert (Hbad_count_new := p1311_count_succ_diff colors (last + 1) right color Hlow Hmid Hright_color_diff).
    repeat split.
    + rewrite Htotal_new_value, Htotal_old, Htotal_count_new; lia.
    + rewrite Hbad_new_value, Hbad_old, Hbad_count_new; lia.
    + rewrite Hbad_new_value; lia.
    + rewrite Hbad_new_value, Htotal_new_value; lia.
    + rewrite Htotal_new_value; lia.
Qed.

Lemma p1311_tables_step_reset : forall (colors totals suffix : list Z)
  (k right last current : Z),
  0 <= k -> 0 <= right -> 0 <= current -> current < k ->
  Zlength totals = k ->
  current = p1311_get right colors -> last = right ->
  p1311_reset colors totals suffix k right k ->
  p1311_tables colors
    (replace_Znth current (Znth current totals 0 + 1) totals) suffix
    k (right + 1) last.
Proof.
  intros colors totals suffix k right last current Hk Hright Hcurrent_nonneg Hcurrent_lt Hlen_totals Hcolor Hlast Hreset.
  subst last.
  assert (Hbefore := p1311_reset_done_tables colors totals suffix k right k Hk ltac:(lia) Hreset).
  unfold p1311_tables in *.
  intros color Hcolor_range.
  destruct (Hbefore color Hcolor_range) as (Htotal_old & Hbad_old & Hbounds & Htotal_bound).
  destruct Hbounds as (Hbad_nonneg & Hbad_le_total).
  destruct (Z.eq_dec color current) as [Hsame | Hdiff].
  - subst color.
    assert (Hsame_color : p1311_get right colors = current) by (symmetry; exact Hcolor).
    assert (Htotal_new_value :
      p1311_get current (replace_Znth current (Znth current totals 0 + 1) totals) =
      p1311_get current totals + 1).
    { rewrite (p1311_get_replace_same_value totals current (Znth current totals 0 + 1) Hcurrent_nonneg ltac:(lia)).
      replace (Znth current totals 0) with (p1311_get current totals) by
        (unfold p1311_get, Znth; reflexivity).
      reflexivity. }
    assert (Htotal_count_new := p1311_count_succ_same colors 0 right current ltac:(lia) Hright Hsame_color).
    assert (Hsuffix_new_count : p1311_count colors (right + 1) (right + 1) current = 0).
    { apply p1311_count_empty. }
    assert (Hbad_zero : p1311_get current suffix = 0).
    { rewrite Hbad_old. apply p1311_count_empty_succ; exact Hright. }
    repeat split.
    + rewrite Htotal_new_value, Htotal_old, Htotal_count_new; lia.
    + rewrite Hbad_zero, Hsuffix_new_count; lia.
    + rewrite Hbad_zero; lia.
    + rewrite Hbad_zero, Htotal_new_value; lia.
    + rewrite Htotal_new_value; lia.
  - assert (Hcurrent_diff : current <> color) by (intro Heq; apply Hdiff; symmetry; exact Heq).
    assert (Htotal_new_value :
      p1311_get color (replace_Znth current (Znth current totals 0 + 1) totals) =
      p1311_get color totals).
    { apply p1311_get_replace_value_diff; try assumption; try lia. }
    assert (Hright_color_diff : p1311_get right colors <> color).
    { intro Hget. apply Hdiff. rewrite Hcolor. symmetry; exact Hget. }
    assert (Htotal_count_new := p1311_count_succ_diff colors 0 right color ltac:(lia) Hright Hright_color_diff).
    assert (Hsuffix_new_count : p1311_count colors (right + 1) (right + 1) color = 0).
    { apply p1311_count_empty. }
    assert (Hbad_zero : p1311_get color suffix = 0).
    { rewrite Hbad_old. apply p1311_count_empty_succ; exact Hright. }
    repeat split.
    + rewrite Htotal_new_value, Htotal_old, Htotal_count_new; lia.
    + rewrite Hbad_zero, Hsuffix_new_count; lia.
    + rewrite Hbad_zero; lia.
    + rewrite Hbad_zero, Htotal_new_value; lia.
    + rewrite Htotal_new_value; lia.
Qed.

Lemma p1311_answer_step_expensive_eq : forall (colors prices totals suffix : list Z)
  (p k right last current answer : Z),
  0 <= right -> p < p1311_get right prices ->
  p1311_last prices p right last ->
  p1311_tables colors totals suffix k right last ->
  0 <= current -> current < k -> current = p1311_get right colors ->
  answer = p1311_pairs colors prices p right ->
  answer + (Znth current totals 0 - Znth current suffix 0) =
  p1311_pairs colors prices p (right + 1).
Proof.
  intros colors prices totals suffix p k right last current answer
    Hright Hexpensive Hlast Htables Hcurrent_nonneg Hcurrent_lt Hcolor Hanswer.
  subst current.
  assert (Hstate := Htables (p1311_get right colors) (conj Hcurrent_nonneg Hcurrent_lt)).
  destruct Hstate as (Htotal & Hbad & Hbounds & Htotal_bound).
  unfold p1311_last in Hlast.
  destruct Hlast as (Hlast_range & Hlast_value & Hlast_gap).
  assert (Hlow : 0 <= last + 1) by lia.
  assert (Hmid : last + 1 <= right) by lia.
  assert (Hpair_succ := p1311_pairs_succ colors prices p right Hright).
  assert (Hterm := p1311_pair_term_expensive colors prices p right last
    Hright Hexpensive (conj Hlast_range (conj Hlast_value Hlast_gap))).
  assert (Hsplit := p1311_count_split colors 0 (last + 1) right
    (p1311_get right colors) ltac:(lia) Hlow Hmid).
  rewrite Hpair_succ, Hterm, Hanswer.
  rewrite <- (p1311_get_eq_Znth (p1311_get right colors) totals).
  rewrite <- (p1311_get_eq_Znth (p1311_get right colors) suffix).
  rewrite Htotal, Hbad, Hsplit.
  lia.
Qed.

Lemma p1311_answer_step_reset_eq : forall (colors prices totals suffix : list Z)
  (p k right current answer : Z),
  0 <= right -> p1311_get right prices <= p ->
  p1311_reset colors totals suffix k right k ->
  0 <= current -> current < k -> current = p1311_get right colors ->
  answer = p1311_pairs colors prices p right ->
  answer + (Znth current totals 0 - Znth current suffix 0) =
  p1311_pairs colors prices p (right + 1).
Proof.
  intros colors prices totals suffix p k right current answer
    Hright Hcheap Hreset Hcurrent_nonneg Hcurrent_lt Hcolor Hanswer.
  subst current.
  unfold p1311_reset in Hreset.
  assert (Hstate := Hreset (p1311_get right colors) (conj Hcurrent_nonneg Hcurrent_lt)).
  destruct Hstate as (Htotal & Htotal_bounds & Hbelow & Habove).
  assert (Hbad_zero : p1311_get (p1311_get right colors) suffix = 0) by
    (apply Hbelow; exact Hcurrent_lt).
  assert (Hpair_succ := p1311_pairs_succ colors prices p right Hright).
  assert (Hterm := p1311_pair_term_cheap colors prices p right Hright Hcheap).
  rewrite Hpair_succ, Hterm, Hanswer.
  rewrite <- (p1311_get_eq_Znth (p1311_get right colors) totals).
  rewrite <- (p1311_get_eq_Znth (p1311_get right colors) suffix).
  rewrite Htotal, Hbad_zero.
  lia.
Qed.

Lemma p1311_answer_step_table_nonneg : forall (colors totals suffix : list Z)
  (k right last current answer : Z),
  0 <= answer -> p1311_tables colors totals suffix k right last ->
  0 <= current -> current < k ->
  0 <= answer + (Znth current totals 0 - Znth current suffix 0).
Proof.
  intros colors totals suffix k right last current answer Hanswer Htables
    Hcurrent_nonneg Hcurrent_lt.
  assert (Hstate := Htables current (conj Hcurrent_nonneg Hcurrent_lt)).
  destruct Hstate as (Htotal & Hbad & Hbounds & Htotal_bound).
  destruct Hbounds as (Hbad_nonneg & Hbad_le_total).
  rewrite <- (p1311_get_eq_Znth current totals).
  rewrite <- (p1311_get_eq_Znth current suffix).
  lia.
Qed.

Lemma p1311_answer_step_reset_nonneg : forall (colors totals suffix : list Z)
  (k right current answer : Z),
  0 <= answer -> p1311_reset colors totals suffix k right k ->
  0 <= current -> current < k ->
  0 <= answer + (Znth current totals 0 - Znth current suffix 0).
Proof.
  intros colors totals suffix k right current answer Hanswer Hreset
    Hcurrent_nonneg Hcurrent_lt.
  unfold p1311_reset in Hreset.
  assert (Hstate := Hreset current (conj Hcurrent_nonneg Hcurrent_lt)).
  destruct Hstate as (Htotal & Htotal_bounds & Hbelow & Habove).
  assert (Hbad_zero : p1311_get current suffix = 0) by
    (apply Hbelow; exact Hcurrent_lt).
  destruct Htotal_bounds as (Htotal_nonneg & Htotal_bound).
  rewrite <- (p1311_get_eq_Znth current totals).
  rewrite <- (p1311_get_eq_Znth current suffix).
  lia.
Qed.

Lemma p1311_answer_step_upper : forall (colors prices : list Z)
  (n k p right answer : Z),
  p1311_pre colors prices n k p -> 0 <= right -> right < n ->
  answer = p1311_pairs colors prices p (right + 1) ->
  answer <= 19999900000.
Proof.
  intros colors prices n k p right answer Hpre Hright Hright_lt Hanswer.
  unfold p1311_pre in Hpre.
  destruct Hpre as (Hn_range & Hk_range & Hp_range & Hlen_colors & Hlen_prices & Hvalid).
  destruct Hn_range as (Hn_min & Hn_max).
  rewrite Hanswer.
  apply p1311_pairs_global_bound; lia.
Qed.

Ltac qcp_pre_upper_once :=
  try match goal with
  | Hpre : p1311_pre ?colors ?prices ?n ?k ?p |- _ =>
      unfold p1311_pre in Hpre;
      destruct Hpre as (Hn_range & Hk_range & Hp_range & Hlen_colors & Hlen_prices & Hvalid);
      destruct Hn_range as (Hn_min & Hn_max)
  end.

Ltac qcp_table_bounds_once :=
  match goal with
  | Hlo : 0 <= ?c, Hhi : ?c < ?k, Htab : p1311_tables ?colors ?totals ?suffix ?k ?done ?last |- _ =>
      destruct (Htab c (conj Hlo Hhi)) as (Hq_total & Hq_bad & Hq_bounds & Hq_total_bound);
      destruct Hq_bounds as (Hq_bad_nonneg & Hq_bad_le)
  end.

Ltac qcp_reset_bounds_once :=
  match goal with
  | Hlo : 0 <= ?c, Hhi : ?c < ?k, Hreset : p1311_reset ?colors ?totals ?suffix ?k ?done ?cut |- _ =>
      destruct (Hreset c (conj Hlo Hhi)) as (Hq_total & Hq_total_bounds & Hq_below & Hq_above);
      destruct Hq_total_bounds as (Hq_total_nonneg & Hq_total_bound);
      destruct (Z_lt_ge_dec c cut) as [Hq_lt_cut | Hq_ge_cut];
      [ specialize (Hq_below Hq_lt_cut)
      | specialize (Hq_above Hq_ge_cut); destruct Hq_above as (Hq_bad_nonneg & Hq_bad_le) ]
  end.

Ltac qcp_reset_done_bounds_once :=
  match goal with
  | Hlo : 0 <= ?c, Hhi : ?c < ?k,
    Hreset : p1311_reset ?colors ?totals ?suffix ?k ?done ?k |- _ =>
      assert (Hq_tables : p1311_tables colors totals suffix k done done) by
        (exact (p1311_reset_done_tables colors totals suffix k done k ltac:(lia) ltac:(lia) Hreset));
      destruct (Hq_tables c (conj Hlo Hhi)) as (Hq_total & Hq_bad & Hq_bounds & Hq_total_bound);
      destruct Hq_bounds as (Hq_bad_nonneg & Hq_bad_le)
  end.

Ltac qcp_state_arith :=
  qcp_pre_upper_once;
  first [qcp_table_bounds_once | qcp_reset_done_bounds_once | qcp_reset_bounds_once | idtac];
  unfold p1311_get, Znth in *;
  lia.

Ltac qcp_safety_leaf :=
  unfold coq_prop;
  qcp_state_arith.

Ltac qcp_safety_intros :=
  intros;
  repeat split;
  [ qcp_safety_leaf | qcp_safety_leaf ].

Ltac qcp_safety_state :=
  first [ right; qcp_safety_intros | qcp_safety_intros ].

Ltac qcp_auto_obligation :=
  first [
    solve [qcp_safety_state]
  | solve [aggressive_pre_process; try qcp_try_arith; try qcp_fast_parts qcp_try_arith]
  ].

Ltac qcp_pure_leaf :=
  first [
    qcp_try_arith
  | match goal with
    | |- Znth ?i ?items 0 = p1311_get ?i ?items =>
        symmetry; apply p1311_get_eq_Znth
    | Hpre : p1311_pre ?colors ?prices ?n ?k ?p, Hlo : 0 <= ?i, Hhi : ?i < ?n |-
        0 <= Znth ?i ?colors 0 =>
        assert (Hbounds := p1311_pre_color_bounds colors prices n k p i Hpre (conj Hlo Hhi));
        rewrite <- (p1311_get_eq_Znth i colors); exact (proj1 Hbounds)
    | Hpre : p1311_pre ?colors ?prices ?n ?k ?p, Hlo : 0 <= ?i, Hhi : ?i < ?n |-
        Znth ?i ?colors 0 < ?k =>
        assert (Hbounds := p1311_pre_color_bounds colors prices n k p i Hpre (conj Hlo Hhi));
        rewrite <- (p1311_get_eq_Znth i colors); exact (proj2 Hbounds)
    | Hreset : p1311_reset ?colors ?totals ?suffix ?k ?done ?cut |-
        p1311_reset ?colors ?totals ?suffix ?k ?done ?k =>
        assert (Heq_cut : cut = k) by lia;
        rewrite Heq_cut in Hreset; exact Hreset
    end
  ].

Ltac qcp_cancel_common_arrays :=
  repeat (
    match goal with
    | |- ?LHS |-- ?RHS =>
        match LHS with
        | context [IntArray.full ?base ?len ?items] =>
            cancel (IntArray.full base len items)
        end
    end).

Ltac qcp_partial_solve :=
  aggressive_pre_process; try solve [apply dump_spatial_left; qcp_pure_leaf];
  match goal with
  | |- _ |-- ?RHS =>
      match RHS with
      | context [IntArray.missing_i ?base ?idx 0 ?len ?items] =>
          sep_apply_l_atomic (IntArray.full_split_to_missing_i base idx len items 0);
          [ dump_pre_spatial; lia
          | lazymatch goal with
            | |- _ |-- ?final_rhs =>
                match final_rhs with
                | context [((base + idx * sizeof (INT)) # Int |-> (Znth idx items 0))] =>
                    cancel ((base + idx * sizeof (INT)) # Int |-> (Znth idx items 0));
                    cancel (IntArray.missing_i base idx 0 len items);
                    qcp_cancel_common_arrays
                | context [((base + idx * sizeof (INT)) # Int |->_)] =>
                    sep_apply_l_atomic
                      (store_int_undef_store_int (base + idx * sizeof (INT)) (Znth idx items 0));
                    cancel ((base + idx * sizeof (INT)) # Int |->_);
                    cancel (IntArray.missing_i base idx 0 len items);
                    qcp_cancel_common_arrays
                end
            end ]
      end
  end.

Lemma proof_of_hotel_pairs_safety_wit_14 : hotel_pairs_safety_wit_14.
Proof.
  qcp_safety_state.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_15 : hotel_pairs_safety_wit_15.
Proof.
  qcp_safety_state.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_16 : hotel_pairs_safety_wit_16.
Proof.
  qcp_safety_state.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_17 : hotel_pairs_safety_wit_17.
Proof.
  qcp_safety_state.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_18 : hotel_pairs_safety_wit_18.
Proof.
  qcp_safety_state.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_20 : hotel_pairs_safety_wit_20.
Proof.
  qcp_safety_state.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_22 : hotel_pairs_safety_wit_22.
Proof.
  qcp_safety_state.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_24 : hotel_pairs_safety_wit_24.
Proof.
  qcp_safety_state.
Qed.

Lemma proof_of_hotel_pairs_entail_wit_1 : hotel_pairs_entail_wit_1.
Proof.
  aggressive_pre_process.
  - unfold p1311_zero; intros color_index Hrange; lia.
  - unfold p1311_pre in PreH1.
    destruct PreH1 as (Hn_range & Hk_range & Hp_range & Hlen_colors & Hlen_prices & Hvalid).
    destruct Hk_range as (Hk_min & Hk_max); lia.
Qed.

Lemma proof_of_hotel_pairs_entail_wit_2 : hotel_pairs_entail_wit_2.
Proof.
  aggressive_pre_process.
  unfold p1311_zero in *.
  intros color_index Hrange.
  destruct (Z.eq_dec color_index init_idx) as [Hsame | Hdiff].
  - subst color_index.
    rewrite p1311_get_replace_zero_same.
    rewrite p1311_get_replace_zero_same.
    split; reflexivity.
  - rewrite (p1311_get_replace_zero_diff totals init_idx color_index) by
      (try assumption; try lia; intro Heq; apply Hdiff; lia).
    rewrite (p1311_get_replace_zero_diff suffix init_idx color_index) by
      (try assumption; try lia; intro Heq; apply Hdiff; lia).
    apply PreH5; lia.
Qed.

Lemma proof_of_hotel_pairs_entail_wit_3 : hotel_pairs_entail_wit_3.
Proof.
  aggressive_pre_process.
  - unfold p1311_pairs, p1311_indices; cbn; reflexivity.
  - unfold p1311_zero in PreH5.
    unfold p1311_tables; intros color_index Hrange.
    assert (Hinit : init_idx = k) by lia.
    assert (Hrange_init : 0 <= color_index < init_idx) by lia.
    destruct (PreH5 color_index Hrange_init) as (Htotal_zero & Hbad_zero).
    unfold p1311_count, p1311_indices; cbn.
    repeat split; try assumption; try lia.
  - unfold p1311_last; repeat split; try lia;
      try (left; reflexivity); try (intros position Hrange; lia).
  - unfold p1311_pre in PreH2.
    destruct PreH2 as (Hn_range & Hk_range & Hp_range & Hlen_colors & Hlen_prices & Hvalid).
    destruct Hn_range as (Hn_min & Hn_max); lia.
Qed.

Lemma proof_of_hotel_pairs_entail_wit_4 : hotel_pairs_entail_wit_4.
Proof.
  aggressive_pre_process.
  - unfold p1311_reset; intros color_index Hrange.
    unfold p1311_tables in PreH7.
    destruct (PreH7 color_index Hrange) as (Htotal & Hbad & Hbad_bound & Htotal_bound).
    destruct Hbad_bound as (Hbad_nonneg & Hbad_le_total).
    split; [ exact Htotal |
      split; [ lia |
        split; [ intros Hlt; lia | intros Hle; lia ] ] ].
  - unfold p1311_get, Znth.
    unfold Znth in PreH1.
    exact PreH1.
Qed.

Lemma proof_of_hotel_pairs_entail_wit_5 : hotel_pairs_entail_wit_5.
Proof.
  aggressive_pre_process.
  unfold p1311_reset in *; intros color_index Hrange.
  destruct (PreH9 color_index Hrange) as
    (Htotal_count & Htotal_bounds & Hbelow & Habove).
  destruct Htotal_bounds as (Htotal_nonneg & Htotal_bound).
  split; [ exact Htotal_count |
    split; [ lia |
      split; [
        intros Hlt;
        destruct (Z.eq_dec color_index reset_idx) as [Hsame | Hdiff'];
        [ subst color_index; apply p1311_get_replace_zero_same
        | rewrite (p1311_get_replace_zero_diff suffix_3 reset_idx color_index) by
            (try assumption; try lia; intro Heq; apply Hdiff'; lia);
          apply Hbelow; lia ]
      |
        intros Hge;
        rewrite (p1311_get_replace_zero_diff suffix_3 reset_idx color_index) by
          (try assumption; try lia; intro Heq; subst color_index; lia);
        apply Habove; lia ] ] ].
Qed.

Lemma proof_of_hotel_pairs_entail_wit_6_1 : hotel_pairs_entail_wit_6_1.
Proof.
  unfold hotel_pairs_entail_wit_6_1.
  left.
  intros.
  prop_apply (IntArray.full_Zlength total k totals_3); Intros_p HlenTotals.
  prop_apply (IntArray.full_Zlength bad k suffix_3); Intros_p HlenSuffix.
  Exists totals_3. Exists suffix_3. Exists totals. Exists suffix.
  qcp_fast_parts qcp_pure_leaf.
Qed.

Lemma proof_of_hotel_pairs_entail_wit_6_2 : hotel_pairs_entail_wit_6_2.
Proof.
  unfold hotel_pairs_entail_wit_6_2.
  intros.
  prop_apply (IntArray.full_Zlength total k totals_2); Intros_p HlenTotals.
  prop_apply (IntArray.full_Zlength bad k suffix_2); Intros_p HlenSuffix.
  Left.
  Exists totals_2. Exists suffix_2. Exists totals. Exists suffix.
  qcp_fast_parts qcp_pure_leaf.
Qed.

Lemma proof_of_hotel_pairs_entail_wit_7_1 : hotel_pairs_entail_wit_7_1.
Proof.
  unfold hotel_pairs_entail_wit_7_1.
  right.
  intros.
  assert (Hlast_step : p1311_last prices p (i + 1) last) by
    exact (p1311_last_step_expensive prices p i last PreH9 ltac:(lia)).
  assert (Htables_step : p1311_tables colors
      (replace_Znth c (Znth c totals 0 + 1) totals)
      (replace_Znth c (Znth c suffix 0 + 1) suffix)
      k (i + 1) last) by
    exact (p1311_tables_step_expensive colors prices totals suffix
      p k i last c ltac:(lia) PreH3 PreH6 PreH7 PreH18 PreH19 PreH5
      PreH9 PreH10).
  assert (Hanswer_eq : answer + (Znth c totals 0 - Znth c suffix 0) =
      p1311_pairs colors prices p (i + 1)) by
    exact (p1311_answer_step_expensive_eq colors prices totals suffix
      p k i last c answer PreH3 ltac:(lia) PreH9 PreH10 PreH6 PreH7
      PreH5 PreH11).
  assert (Hanswer_nonneg : 0 <= answer + (Znth c totals 0 - Znth c suffix 0)) by
    exact (p1311_answer_step_table_nonneg colors totals suffix k i last c
      answer PreH12 PreH10 PreH6 PreH7).
  assert (Hanswer_upper : answer + (Znth c totals 0 - Znth c suffix 0) <= 19999900000) by
    exact (p1311_answer_step_upper colors prices n k p i
      (answer + (Znth c totals 0 - Znth c suffix 0)) PreH2 PreH3 PreH4
      Hanswer_eq).
  subst c answer. rewrite PreH18.
  qcp_fast_parts qcp_pure_leaf.
Qed.

Lemma proof_of_hotel_pairs_entail_wit_7_2 : hotel_pairs_entail_wit_7_2.
Proof.
  unfold hotel_pairs_entail_wit_7_2.
  right.
  intros.
  rewrite <- (p1311_get_eq_Znth i prices) in PreH1.
  subst c answer.
  qcp_fast_parts qcp_pure_leaf.
Qed.

Lemma proof_of_hotel_pairs_entail_wit_7_3 : hotel_pairs_entail_wit_7_3.
Proof.
  unfold hotel_pairs_entail_wit_7_3.
  right.
  intros.
  rewrite <- (p1311_get_eq_Znth i prices) in PreH1.
  qcp_fast_parts qcp_pure_leaf.
Qed.

Lemma proof_of_hotel_pairs_entail_wit_7_4 : hotel_pairs_entail_wit_7_4.
Proof.
  unfold hotel_pairs_entail_wit_7_4.
  right.
  intros.
  subst last.
  assert (Hlast_step : p1311_last prices p (i + 1) i) by
    exact (p1311_last_step_reset prices p i i PreH3 eq_refl PreH8).
  assert (Htables_step : p1311_tables colors
      (replace_Znth c (Znth c totals 0 + 1) totals) suffix
      k (i + 1) i) by
    exact (p1311_tables_step_reset colors totals suffix k i i c
      ltac:(lia) PreH3 PreH6 PreH7 PreH18 PreH5 eq_refl PreH10).
  assert (Hanswer_eq : answer + (Znth c totals 0 - Znth c suffix 0) =
      p1311_pairs colors prices p (i + 1)) by
    exact (p1311_answer_step_reset_eq colors prices totals suffix
      p k i c answer PreH3 PreH8 PreH10 PreH6 PreH7 PreH5 PreH11).
  assert (Hanswer_nonneg : 0 <= answer + (Znth c totals 0 - Znth c suffix 0)) by
    exact (p1311_answer_step_reset_nonneg colors totals suffix k i c
      answer PreH12 PreH10 PreH6 PreH7).
  assert (Hanswer_upper : answer + (Znth c totals 0 - Znth c suffix 0) <= 19999900000) by
    exact (p1311_answer_step_upper colors prices n k p i
      (answer + (Znth c totals 0 - Znth c suffix 0)) PreH2 PreH3 PreH4
      Hanswer_eq).
  subst c answer. rewrite PreH18.
  qcp_fast_parts qcp_pure_leaf.
Qed.

Lemma proof_of_hotel_pairs_return_wit_1 : hotel_pairs_return_wit_1.
Proof.
  unfold hotel_pairs_return_wit_1.
  right.
  intros.
  assert (Hi : i = n) by lia.
  subst i.
  qcp_fast_parts qcp_pure_leaf.
Qed.

Module CheckedAutomaticObligations.

Lemma proof_of_hotel_pairs_safety_wit_1 : hotel_pairs_safety_wit_1.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_2 : hotel_pairs_safety_wit_2.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_3 : hotel_pairs_safety_wit_3.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_4 : hotel_pairs_safety_wit_4.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_5 : hotel_pairs_safety_wit_5.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_6 : hotel_pairs_safety_wit_6.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_7 : hotel_pairs_safety_wit_7.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_8 : hotel_pairs_safety_wit_8.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_9 : hotel_pairs_safety_wit_9.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_10 : hotel_pairs_safety_wit_10.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_11 : hotel_pairs_safety_wit_11.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_12 : hotel_pairs_safety_wit_12.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_13 : hotel_pairs_safety_wit_13.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_19 : hotel_pairs_safety_wit_19.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_21 : hotel_pairs_safety_wit_21.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_23 : hotel_pairs_safety_wit_23.
Proof.
  qcp_auto_obligation.
Qed.

Lemma proof_of_hotel_pairs_safety_wit_25 : hotel_pairs_safety_wit_25.
Proof. qcp_auto_obligation. Qed.

Lemma proof_of_hotel_pairs_safety_wit_26 : hotel_pairs_safety_wit_26.
Proof. qcp_auto_obligation. Qed.

Lemma proof_of_hotel_pairs_safety_wit_27 : hotel_pairs_safety_wit_27.
Proof. qcp_auto_obligation. Qed.

Lemma proof_of_hotel_pairs_safety_wit_28 : hotel_pairs_safety_wit_28.
Proof. qcp_auto_obligation. Qed.

Lemma proof_of_hotel_pairs_safety_wit_29 : hotel_pairs_safety_wit_29.
Proof. qcp_auto_obligation. Qed.

Lemma proof_of_hotel_pairs_safety_wit_30 : hotel_pairs_safety_wit_30.
Proof. qcp_auto_obligation. Qed.

Lemma proof_of_hotel_pairs_safety_wit_31 : hotel_pairs_safety_wit_31.
Proof. qcp_auto_obligation. Qed.

Lemma proof_of_hotel_pairs_safety_wit_32 : hotel_pairs_safety_wit_32.
Proof. qcp_auto_obligation. Qed.

Lemma proof_of_hotel_pairs_safety_wit_33 : hotel_pairs_safety_wit_33.
Proof. qcp_auto_obligation. Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_1 : hotel_pairs_partial_solve_wit_1.
Proof.
  aggressive_pre_process; try solve [apply dump_spatial_left; qcp_pure_leaf].
  sep_apply_l_atomic (IntArray.full_split_to_missing_i total init_idx k totals 0).
  - dump_pre_spatial; lia.
  - sep_apply_l_atomic (store_int_undef_store_int
      (total + init_idx * sizeof (INT)) (Znth init_idx totals 0)).
    cancel ((total + init_idx * sizeof (INT)) # Int |->_).
    cancel (IntArray.missing_i total init_idx 0 k totals).
    cancel (IntArray.full color n colors).
    cancel (IntArray.full price n prices).
    cancel (IntArray.full bad k suffix).
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_2 : hotel_pairs_partial_solve_wit_2.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_3 : hotel_pairs_partial_solve_wit_3.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_4 : hotel_pairs_partial_solve_wit_4.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_5 : hotel_pairs_partial_solve_wit_5.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_6 : hotel_pairs_partial_solve_wit_6.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_7 : hotel_pairs_partial_solve_wit_7.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_8 : hotel_pairs_partial_solve_wit_8.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_9 : hotel_pairs_partial_solve_wit_9.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_10 : hotel_pairs_partial_solve_wit_10.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_11 : hotel_pairs_partial_solve_wit_11.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_12 : hotel_pairs_partial_solve_wit_12.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_13 : hotel_pairs_partial_solve_wit_13.
Proof.
  qcp_partial_solve.
Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_14 : hotel_pairs_partial_solve_wit_14.
Proof. qcp_partial_solve. Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_15 : hotel_pairs_partial_solve_wit_15.
Proof. qcp_partial_solve. Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_16 : hotel_pairs_partial_solve_wit_16.
Proof. qcp_partial_solve. Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_17 : hotel_pairs_partial_solve_wit_17.
Proof. qcp_partial_solve. Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_18 : hotel_pairs_partial_solve_wit_18.
Proof. qcp_partial_solve. Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_19 : hotel_pairs_partial_solve_wit_19.
Proof. qcp_partial_solve. Qed.

Lemma proof_of_hotel_pairs_partial_solve_wit_20 : hotel_pairs_partial_solve_wit_20.
Proof. qcp_partial_solve. Qed.

End CheckedAutomaticObligations.
