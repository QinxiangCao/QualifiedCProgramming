From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib MonotonicList.
From SumLib Require Import SumLib.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* A submatrix keeps the increasing order of its selected row/column indices. *)
Definition SubmatrixPre (g : list (list Z)) (n m r c : Z) : Prop :=
  1 <= n <= 16 /\ 1 <= m <= 16 /\ 1 <= r <= n /\ 1 <= c <= m /\
  Zlength g = n /\
  Forall (fun row => Zlength row = m /\ Forall (fun v => 1 <= v <= 1000) row) g.

Definition VerticalScore (g : list (list Z)) (rs : list Z)
    (upto col : Z) : Z :=
  Sum.sum (fun k => 1 <= k < upto) (fun k =>
    Z.abs (Znth col (Znth (Znth k rs 0) g []) 0 -
           Znth col (Znth (Znth (k - 1) rs 0) g []) 0)).

Definition HorizontalScore (g : list (list Z)) (rs : list Z)
    (upto left right : Z) : Z :=
  Sum.sum (fun k => 0 <= k < upto) (fun k =>
    Z.abs (Znth left (Znth (Znth k rs 0) g []) 0 -
           Znth right (Znth (Znth k rs 0) g []) 0)).

Definition SubmatrixScore (g : list (list Z)) (rs cs : list Z) : Z :=
  Sum.sum (fun j => 0 <= j < Zlength cs)
    (fun j => VerticalScore g rs (Zlength rs) (Znth j cs 0)) +
  Sum.sum (fun j => 1 <= j < Zlength cs)
    (fun j => HorizontalScore g rs (Zlength rs)
      (Znth (j - 1) cs 0) (Znth j cs 0)).

Definition SubmatrixSpec (g : list (list Z)) (n m r c out : Z) : Prop :=
  min_value_of_subset Z.le
    (fun pair : list Z * list Z =>
      Zlength (fst pair) = r /\ Zlength (snd pair) = c /\
      mono_inc (fst pair) /\ mono_inc (snd pair) /\
      Forall (fun i => 0 <= i < n) (fst pair) /\
      Forall (fun j => 0 <= j < m) (snd pair))
    (fun pair => SubmatrixScore g (fst pair) (snd pair)) out.

Definition ColumnsMinimum (g : list (list Z)) (rs : list Z)
    (m c out : Z) : Prop :=
  min_value_of_subset Z.le
    (fun cs => Zlength cs = c /\ mono_inc cs /\ Forall (fun j => 0 <= j < m) cs)
    (SubmatrixScore g rs) out.

(* A table cell is the optimum over actual ordered column selections ending
   at y. The default is used exactly when no such selection exists. *)
Definition ColumnEndingMinimum (g : list (list Z)) (rs : list Z)
    (m k y out : Z) : Prop :=
  min_value_of_subset_with_default Z.le
    (fun cs => Zlength cs = k /\ mono_inc cs /\
       Forall (fun j => 0 <= j < m) cs /\ Znth (k - 1) cs 0 = y)
    (SubmatrixScore g rs) 1000000 out.

(* Complete earlier cardinalities and the current cardinality's prefix. *)
Definition ColumnTable (g : list (list Z)) (rs : list Z)
    (table : list Z) (m level prefix : Z) : Prop :=
  forall k y,
    (1 <= k < level /\ 0 <= y < m \/ k = level /\ 0 <= y < prefix) ->
    0 <= Znth (k * m + y) table 0 <= 1000000 /\
    ColumnEndingMinimum g rs m k y (Znth (k * m + y) table 0).

Definition ColumnPredecessorMinimum (g : list (list Z)) (rs : list Z)
    (table : list Z) (m k y upto out : Z) : Prop :=
  min_value_of_subset_with_default Z.le
    (fun x => 0 <= x < upto)
    (fun x => Znth ((k - 1) * m + x) table 0 +
      HorizontalScore g rs (Zlength rs) x y +
      VerticalScore g rs (Zlength rs) y) 1000000 out.

Definition ColumnAnswerMinimum (table : list Z) (m c upto out : Z) : Prop :=
  min_value_of_subset_with_default Z.le (fun y => 0 <= y < upto)
    (fun y => Znth (c * m + y) table 0) 1000000 out.

(* Static lexicographic order, independent of the enumeration algorithm. *)
Definition RowLexBefore (rs qs : list Z) : Prop :=
  exists k, 0 <= k < Zlength rs /\
    sublist 0 k rs = sublist 0 k qs /\ Znth k rs 0 < Znth k qs 0.

Definition RowPrefixMinimum (g : list (list Z)) (frontier : list Z)
    (n m r c closed out : Z) : Prop :=
  min_value_of_subset_with_default Z.le
    (fun pair : list Z * list Z =>
      Zlength (fst pair) = r /\ Zlength (snd pair) = c /\
      mono_inc (fst pair) /\ mono_inc (snd pair) /\
      Forall (fun i => 0 <= i < n) (fst pair) /\
      Forall (fun j => 0 <= j < m) (snd pair) /\
      (RowLexBefore (fst pair) frontier \/ closed = 1 /\ fst pair = frontier))
    (fun pair => SubmatrixScore g (fst pair) (snd pair)) 1000000 out.

(* The old suffix is maximal; the new prefix through pivot was incremented,
   and the portion already filled after pivot is the least possible suffix. *)
Definition RowSuccessorPrefix (old current : list Z) (n r pivot upto : Z) : Prop :=
  0 <= pivot < r /\ pivot + 1 <= upto <= r /\
  mono_inc old /\ Forall (fun i => 0 <= i < n) old /\
  Zlength old = r /\ Zlength current = r /\
  Znth pivot old 0 < n - r + pivot /\
  (forall i, pivot < i < r -> Znth i old 0 = n - r + i) /\
  sublist 0 pivot current = sublist 0 pivot old /\
  Znth pivot current 0 = Znth pivot old 0 + 1 /\
  (forall i, pivot < i < upto ->
    Znth i current 0 = Znth pivot current 0 + i - pivot) /\
  sublist upto r current = sublist upto r old.

From Stdlib Require Import Lia Psatz.
From Stdlib Require Import Lia Classical_Prop Arith.Wf_nat.
Require Import Stdlib.micromega.Lia.
From Stdlib Require Import Lia.
Lemma min_default_characterization__g01 {A : Type} (P : A -> Prop) (f : A -> Z) D v :
  min_value_of_subset_with_default Z.le P f D v <->
  v <= D /\ (forall a, P a -> v <= f a) /\
  (v < D -> exists a, P a /\ f a = v).
Proof.
  unfold min_value_of_subset_with_default, min_value_of_subset, min_object_of_subset.
  split.
  - intros [[[a [[Ha Hmin] Heq]] Hv]|[Hmin ->]].
    + subst. repeat split; auto. intros _. exists a. auto.
    + repeat split; auto; lia.
  - intros [Hv [Hlower Hatt]]. destruct (Z.eq_dec v D) as [->|Hne].
    + right. auto.
    + left. destruct (Hatt ltac:(lia)) as [a [Ha Heq]].
      split; [exists a; split; [split; [exact Ha|intros b Hb; rewrite Heq; auto]|exact Heq]|exact Hv].
Qed.
Lemma snoc_last__g01 (l : list Z) y : Znth (Zlength l) (l ++ [y]) 0 = y.
Proof.
  rewrite app_Znth2 by lia. replace (Zlength l - Zlength l) with 0 by lia.
  apply Znth0_cons.
Qed.
Lemma snoc_prefix__g01 (l : list Z) y i :
  0 <= i < Zlength l -> Znth i (l ++ [y]) 0 = Znth i l 0.
Proof. intros. apply app_Znth1. lia. Qed.
Lemma submatrix_score_snoc__g01 g rs cs y :
  1 <= Zlength cs ->
  SubmatrixScore g rs (cs ++ [y]) = SubmatrixScore g rs cs +
  HorizontalScore g rs (Zlength rs) (Znth (Zlength cs - 1) cs 0) y +
  VerticalScore g rs (Zlength rs) y.
Proof.
  intros Hlen. unfold SubmatrixScore.
  rewrite sum_Z_range_Znth_app_single.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  replace (Zlength cs + (1 + 0)) with (Zlength cs + 1) by lia.
  rewrite sum_Z_range_extend_right by lia.
  rewrite snoc_last__g01, snoc_prefix__g01 by lia.
  assert (Sum.sum (fun j => 1 <= j < Zlength cs)
    (fun j => HorizontalScore g rs (Zlength rs)
       (Znth (j-1) (cs++[y]) 0) (Znth j (cs++[y]) 0)) =
    Sum.sum (fun j => 1 <= j < Zlength cs)
    (fun j => HorizontalScore g rs (Zlength rs)
       (Znth (j-1) cs 0) (Znth j cs 0))) as Hext.
  { apply sum_Z_range_ext. intros j Hj. rewrite !snoc_prefix__g01 by lia. reflexivity. }
  rewrite Hext. lia.
Qed.
Lemma snoc_mono__g01 cs y :
  mono_inc (cs ++ [y]) <-> mono_inc cs /\ Forall (fun x => x < y) cs.
Proof.
  rewrite !mono_inc_iff_ind, mono_inc_ind_app.
  split.
  - intros [Hcs [_ Hcross]]. split; auto. apply Forall_forall.
    intros x Hx. apply Hcross; [exact Hx|simpl; auto].
  - intros [Hcs Hless]. split; [exact Hcs|]. split.
    + apply mono_inc_ind_cons; constructor.
    + intros a b Ha Hb. simpl in Hb. destruct Hb as [<-|[]].
      apply (proj1 (Forall_forall _ _) Hless a Ha).
Qed.
Lemma all_before_last__g01 cs x :
  1 <= Zlength cs -> mono_inc cs -> Znth (Zlength cs-1) cs 0 = x ->
  Forall (fun z => z <= x) cs.
Proof.
  intros Hlen Hmono Hlast. apply (proj2 (Forall_Znth _ 0 cs)). intros i Hi.
  destruct (Z.eq_dec i (Zlength cs-1)) as [->|Hne].
  - rewrite Hlast. lia.
  - unfold mono_inc in Hmono. specialize (Hmono i (Zlength cs-1) ltac:(lia) ltac:(lia) ltac:(lia)).
    rewrite Hlast in Hmono. lia.
Qed.
Lemma list_snoc_decomposition__g01 (l : list Z) :
  l <> [] -> exists ps z, l = ps ++ [z].
Proof.
  induction l as [|z ps IH] using rev_ind.
  - contradiction.
  - intros _. exists ps, z. reflexivity.
Qed.
Lemma ending_decomposition__g01 cs m k y :
  2 <= k -> Zlength cs = k -> mono_inc cs ->
  Forall (fun z => 0 <= z < m) cs -> Znth (k-1) cs 0 = y ->
  exists ps x, cs = ps ++ [y] /\ Zlength ps = k-1 /\
    mono_inc ps /\ Forall (fun z => 0 <= z < m) ps /\
    0 <= x < y /\ Znth (k-2) ps 0 = x.
Proof.
  intros Hk Hlen Hmono Hall Hlast.
  assert (cs <> []) as Hne by (intro E; rewrite E, Zlength_nil in Hlen; lia).
  destruct (list_snoc_decomposition__g01 cs Hne) as [ps [z ->]].
  rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
  assert (Zlength ps = k-1) as Hps by lia.
  replace (k-1) with (Zlength ps) in Hlast by lia.
  rewrite snoc_last__g01 in Hlast. subst z.
  pose proof (proj1 (snoc_mono__g01 ps y) Hmono) as [Hpm Hpy].
  apply Forall_app in Hall. destruct Hall as [Hpa Hya].
  exists ps, (Znth (k-2) ps 0).
  split; [reflexivity|]. split; [exact Hps|].
  split; [exact Hpm|]. split; [exact Hpa|]. split; [|reflexivity].
  split.
  - assert (0 <= k-2 < Zlength ps) as Hr by lia.
    exact (proj1 (proj1 (Forall_Znth (fun z => 0 <= z < m) 0 ps) Hpa (k-2) Hr)).
  - assert (0 <= k-2 < Zlength ps) as Hr by lia.
    exact (proj1 (Forall_Znth (fun z => z < y) 0 ps) Hpy (k-2) Hr).
Qed.
Lemma ending_append__g01 ps x y m k :
  2 <= k -> Zlength ps = k-1 -> mono_inc ps ->
  Forall (fun z => 0 <= z < m) ps ->
  Znth (k-2) ps 0 = x -> x < y -> 0 <= y < m ->
  Zlength (ps++[y]) = k /\ mono_inc (ps++[y]) /\
  Forall (fun z => 0 <= z < m) (ps++[y]) /\ Znth (k-1) (ps++[y]) 0 = y.
Proof.
  intros Hk Hlen Hmono Hall Hlast Hxy Hy.
  assert (Forall (fun z => z < y) ps) as Hless.
  { pose proof (all_before_last__g01 ps x ltac:(lia) Hmono ltac:(replace (Zlength ps-1) with (k-2) by lia; exact Hlast)) as Hle.
    apply Forall_forall. intros a Ha.
    pose proof (proj1 (Forall_forall _ _) Hle a Ha) as Hax.
    change (a <= x) in Hax. lia. }
  split; [rewrite Zlength_app, Zlength_cons, Zlength_nil; lia|].
  split; [apply snoc_mono__g01; auto|].
  split; [apply Forall_app; split; [exact Hall|constructor; auto; constructor]|].
  replace (k-1) with (Zlength ps) by lia. apply snoc_last__g01.
Qed.
Lemma submatrix_ending_recurrence__g01 g rs dd m k y best :
  2 <= k -> 0 <= y < m ->
  (forall x, 0 <= x < y -> 0 <= HorizontalScore g rs (Zlength rs) x y) ->
  0 <= VerticalScore g rs (Zlength rs) y ->
  ColumnTable g rs dd m k y ->
  ColumnPredecessorMinimum g rs dd m k y y best ->
  ColumnEndingMinimum g rs m k y best.
Proof.
  intros Hk Hy Hhor Hvert Htable Hpred.
  unfold ColumnPredecessorMinimum in Hpred.
  apply min_default_characterization__g01 in Hpred.
  destruct Hpred as [Hb [Hlower Hatt]].
  unfold ColumnEndingMinimum. apply min_default_characterization__g01.
  split; [exact Hb|]. split.
  - intros cs [Hlen [Hmono [Hall Hlast]]].
    destruct (ending_decomposition__g01 cs m k y Hk Hlen Hmono Hall Hlast)
      as [ps [x [E [Hps [Hpm [Hpa [Hx Hpx]]]]]]].
    assert (0 <= x < m) as Hxm by lia.
    pose proof (Htable (k-1) x ltac:(left; lia)) as [_ Hmin].
    unfold ColumnEndingMinimum in Hmin.
    apply min_default_characterization__g01 in Hmin.
    destruct Hmin as [_ [Hplower _]].
    replace (k-1-1) with (k-2) in Hplower by lia.
    specialize (Hplower ps (conj Hps (conj Hpm (conj Hpa Hpx)))).
    specialize (Hlower x Hx).
    rewrite E, submatrix_score_snoc__g01 by lia.
    replace (Zlength ps-1) with (k-2) by lia. rewrite Hpx. lia.
  - intros Hlt. destruct (Hatt Hlt) as [x [Hx Heq]].
    pose proof (Htable (k-1) x ltac:(left; lia)) as [_ Hmin].
    unfold ColumnEndingMinimum in Hmin.
    apply min_default_characterization__g01 in Hmin.
    destruct Hmin as [_ [_ Hpa]].
    assert (Znth ((k-1)*m+x) dd 0 < 1000000) as Hd by (pose proof (Hhor x Hx); lia).
    destruct (Hpa Hd) as [ps [[Hps [Hpm [Hbounds Hpx]]] Hval]].
    replace (k-1-1) with (k-2) in Hpx by lia.
    exists (ps++[y]). split.
    + apply (ending_append__g01 ps x y m k Hk Hps Hpm Hbounds Hpx ltac:(lia) Hy).
    + rewrite submatrix_score_snoc__g01 by lia.
      replace (Zlength ps-1) with (k-2) by lia. rewrite Hpx, Hval. exact Heq.
Qed.
Lemma submatrix_table_write__g01 g rs dd m k y best :
  Zlength dd = 272 -> 1 <= m <= 16 -> 2 <= k <= m -> 0 <= y < m ->
  0 <= best <= 1000000 -> ColumnTable g rs dd m k y ->
  ColumnEndingMinimum g rs m k y best ->
  ColumnTable g rs (replace_Znth (k*m+y) best dd) m k (y+1).
Proof.
  intros Hlen Hm Hk Hy Hb Htable Hmin j z Hjz.
  assert (0 <= k*m+y < Zlength dd) as Hidx by (rewrite Hlen; nia).
  destruct (Z.eq_dec (j*m+z) (k*m+y)) as [E|Hne].
  - assert (j=k /\ z=y) as [-> ->] by (destruct Hjz as [[Hj Hz]|[Hj Hz]]; nia).
    rewrite Znth_replace_Znth_Same by exact Hidx. auto.
  - assert (1 <= j < k /\ 0 <= z < m \/ j=k /\ 0 <= z < y) as Hold.
    { destruct Hjz as [[Hj Hz]|[-> Hz]]; [left; auto|right; split; [reflexivity|]].
      assert (z <> y) by (intro E; subst; contradiction). lia. }
    assert (0 <= j*m+z < Zlength dd) as Hji by (rewrite Hlen; destruct Hold as [[Hj Hz]|[Hj Hz]]; nia).
    rewrite Znth_replace_Znth_Diff by (try assumption; lia).
    exact (Htable j z Hold).
Qed.
Lemma prefix_eq__g02 : forall a b k,
  0 <= k <= Zlength a -> k <= Zlength b ->
  (sublist 0 k a = sublist 0 k b <->
   forall i, 0 <= i < k -> Znth i a 0 = Znth i b 0).
Proof.
  intros a b k Ha Hb; split.
  - intros H i Hi. pose proof (f_equal (fun l => Znth i l 0) H) as E.
    change (Znth i (sublist 0 k a) 0 = Znth i (sublist 0 k b) 0) in E.
    rewrite !Znth_sublist0 in E by lia. exact E.
  - intros H. apply (proj2 (list_eq_ext _ _ 0)); split.
    + rewrite !Zlength_sublist by lia. lia.
    + intros i Hi. rewrite Zlength_sublist in Hi by lia.
      rewrite !Znth_sublist0 by lia. apply H; lia.
Qed.
Lemma first_difference__g02 : forall (a b : list Z),
  Zlength a = Zlength b ->
  a = b \/ exists k, 0 <= k < Zlength a /\
    sublist 0 k a = sublist 0 k b /\ Znth k a 0 <> Znth k b 0.
Proof.
  intros a b Hlen. destruct (classic (a=b)) as [E|N]; [auto|right].
  assert (Hex: exists i, 0 <= i < Zlength a /\ Znth i a 0 <> Znth i b 0).
  { apply NNPP. intro Hnone. apply N. apply (proj2 (list_eq_ext _ _ 0)).
    split; [exact Hlen|]. intros i Hi. apply NNPP. intro Hneq.
    apply Hnone; exists i; auto. }
  set (P := fun k:nat => Z.of_nat k < Zlength a /\
    Znth (Z.of_nat k) a 0 <> Znth (Z.of_nat k) b 0).
  assert (Hinh: exists k, P k).
  { destruct Hex as [i [Hi Hneq]]. exists (Z.to_nat i). unfold P.
    rewrite Z2Nat.id by lia. split; [lia|exact Hneq]. }
  destruct (dec_inh_nat_subset_has_unique_least_element P
    (fun k => classic (P k)) Hinh) as [k [[Hpk Hmin] _]].
  unfold P in Hpk. exists (Z.of_nat k). split; [lia|]. split; [|tauto].
  apply (proj2 (prefix_eq__g02 a b (Z.of_nat k) ltac:(lia) ltac:(lia))).
  intros i Hi. apply NNPP; intro Hneq.
  assert (Hpi: P (Z.to_nat i)).
  { unfold P. rewrite Z2Nat.id by lia. split; [lia|exact Hneq]. }
  specialize (Hmin _ Hpi). lia.
Qed.
Lemma mono_gap__g02 : forall l i j,
  mono_inc l -> 0 <= i <= j -> j < Zlength l ->
  Znth i l 0 + (j-i) <= Znth j l 0.
Proof.
  intros l i j Hmono Hij Hlen.
  assert (H: forall d:nat, i+Z.of_nat d < Zlength l ->
    Znth i l 0 + Z.of_nat d <= Znth (i+Z.of_nat d) l 0).
  { induction d as [|d IH]; intros Hd.
    - rewrite Nat2Z.inj_0. rewrite !Z.add_0_r. lia.
    - rewrite Nat2Z.inj_succ in *. specialize (IH ltac:(lia)).
      pose proof (Hmono (i+Z.of_nat d) (i+Z.succ (Z.of_nat d))
        ltac:(lia) ltac:(lia) Hd). lia. }
  specialize (H (Z.to_nat (j-i))). rewrite Z2Nat.id in H by lia.
  replace (i+(j-i)) with j in H by lia. specialize (H Hlen). lia.
Qed.
Lemma coordinate_upper__g02 : forall l n r i,
  Zlength l=r -> mono_inc l -> Forall (fun x=>0<=x<n) l ->
  0<=i<r -> Znth i l 0 <= n-r+i.
Proof.
  intros l n r i Hl Hm Hb Hi.
  assert (Hlast: 0 <= Znth (r-1) l 0 < n).
  { apply Forall_Znth; auto; lia. }
  pose proof (mono_gap__g02 l i (r-1) Hm ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma submatrix_successor_domain__g02 : forall old cur n r p qs,
  RowSuccessorPrefix old cur n r p r ->
  Zlength qs=r -> mono_inc qs -> Forall (fun i=>0<=i<n) qs ->
  (RowLexBefore qs cur <-> RowLexBefore qs old \/ qs=old).
Proof.
  intros old cur n r p qs HS Hql Hqm Hqb.
  unfold RowSuccessorPrefix in HS.
  destruct HS as [Hp [Hu [Hom [Hob [Hol [Hcl [Hpv [Hmax [Hpref [Hinc [Hfill Htail]]]]]]]]]]].
  assert (Hpo: forall i, 0<=i<p -> Znth i cur 0 = Znth i old 0).
  { apply (proj1 (prefix_eq__g02 cur old p ltac:(lia) ltac:(lia))); exact Hpref. }
  split.
  - intros [h [Hh [Hqh Hlt]]].
    assert (Hqcur: forall i, 0<=i<h -> Znth i qs 0=Znth i cur 0).
    { apply (proj1 (prefix_eq__g02 qs cur h ltac:(lia) ltac:(lia))); exact Hqh. }
    destruct (Z_lt_ge_dec h p) as [Hhp|Hhp].
    + left. exists h; split; [lia|]. split.
      * apply (proj2 (prefix_eq__g02 qs old h ltac:(lia) ltac:(lia))).
        intros i Hi. rewrite Hqcur by lia. apply Hpo; lia.
      * rewrite <- Hpo by lia. exact Hlt.
    + destruct (Z.eq_dec h p) as [E|E].
      * subst h. rewrite Hinc in Hlt.
        destruct (Z_lt_ge_dec (Znth p qs 0) (Znth p old 0)) as [Hless|Hge].
        -- left. exists p; split; [lia|]. split; [|exact Hless].
           apply (proj2 (prefix_eq__g02 qs old p ltac:(lia) ltac:(lia))).
           intros i Hi. rewrite Hqcur by lia. apply Hpo; lia.
        -- assert (Heqp: Znth p qs 0=Znth p old 0) by lia.
           destruct (first_difference__g02 qs old ltac:(lia)) as [Heq|[k [Hk [Hpk Hneq]]]].
           ++ right; exact Heq.
           ++ left. exists k; split; [exact Hk|]. split; [exact Hpk|].
              assert (Hkp: p<k).
              { destruct (Z_lt_ge_dec k p) as [K|K].
                - exfalso. apply Hneq. rewrite Hqcur by lia. apply Hpo; lia.
                - destruct (Z.eq_dec k p); [subst; contradiction|lia]. }
              pose proof (coordinate_upper__g02 qs n r k Hql Hqm Hqb ltac:(lia)).
              specialize (Hmax k ltac:(lia)). rewrite Hmax in Hneq |- *. lia.
      * assert (Hph: p<h) by lia.
        pose proof (mono_gap__g02 qs p h Hqm ltac:(lia) ltac:(lia)) as Hgap.
        rewrite Hqcur in Hgap by lia. rewrite Hfill in Hlt by lia. lia.
  - intros [[h [Hh [Hqh Hlt]]]|Heq].
    + assert (Hqold: forall i, 0<=i<h -> Znth i qs 0=Znth i old 0).
      { apply (proj1 (prefix_eq__g02 qs old h ltac:(lia) ltac:(lia))); exact Hqh. }
      destruct (Z_le_gt_dec h p) as [Hhp|Hhp].
      * exists h; split; [exact Hh|]. split.
        -- apply (proj2 (prefix_eq__g02 qs cur h ltac:(lia) ltac:(lia))).
           intros i Hi. rewrite Hqold by lia. symmetry; apply Hpo; lia.
        -- destruct (Z.eq_dec h p) as [E|E].
           ++ subst h. rewrite Hinc. lia.
           ++ rewrite Hpo by lia. exact Hlt.
      * exists p; split; [lia|]. split.
        -- apply (proj2 (prefix_eq__g02 qs cur p ltac:(lia) ltac:(lia))).
           intros i Hi. rewrite Hqold by lia. symmetry; apply Hpo; lia.
        -- rewrite Hqold by lia. rewrite Hinc. lia.
    + subst qs. exists p; split; [lia|]. split.
      * symmetry; exact Hpref.
      * rewrite Hinc. lia.
Qed.
Lemma successor_minimum__g02 : forall g old cur n m r c p ans,
  RowSuccessorPrefix old cur n r p r ->
  RowPrefixMinimum g old n m r c 1 ans ->
  RowPrefixMinimum g cur n m r c 0 ans.
Proof.
  intros g old cur n m r c p ans HS HM.
  unfold RowPrefixMinimum in *.
  assert (HD: forall pair:list Z*list Z,
    (Zlength (fst pair)=r /\ Zlength (snd pair)=c /\
    mono_inc (fst pair) /\ mono_inc (snd pair) /\
    Forall (fun i=>0<=i<n) (fst pair) /\
    Forall (fun j=>0<=j<m) (snd pair) /\
    (RowLexBefore (fst pair) cur \/ 0=1 /\ fst pair=cur)) <->
    (Zlength (fst pair)=r /\ Zlength (snd pair)=c /\
    mono_inc (fst pair) /\ mono_inc (snd pair) /\
    Forall (fun i=>0<=i<n) (fst pair) /\
    Forall (fun j=>0<=j<m) (snd pair) /\
    (RowLexBefore (fst pair) old \/ 1=1 /\ fst pair=old))).
  { intros pair; split; intros [A [B [C [D [E [F G]]]]]];
      repeat split; try assumption.
    - destruct G as [G|[G _]]; [|lia].
      apply (proj1 (submatrix_successor_domain__g02 old cur n r p (fst pair) HS A C E)) in G.
      tauto.
    - left. apply (proj2 (submatrix_successor_domain__g02 old cur n r p (fst pair) HS A C E)). tauto. }
  unfold min_value_of_subset_with_default, min_value_of_subset,
    min_object_of_subset in *.
  destruct HM as [[[pair [[Hpair Hlower] Heq]] Hcap]|[Hlower Heq]].
  - left; split; [|exact Hcap]. exists pair; split; [|exact Heq]. split.
    + apply (proj2 (HD pair)); exact Hpair.
    + intros pair' Hpair'. apply Hlower. apply (proj1 (HD pair')); exact Hpair'.
  - right; split; [|exact Heq]. intros pair Hpair.
    apply Hlower. apply (proj1 (HD pair)); exact Hpair.
Qed.
Lemma submatrix_score_bounds__g03 : forall g rs cs n m r c,
  1 <= r <= n -> n <= 16 -> 1 <= c <= m -> m <= 16 ->
  Zlength rs = r -> Zlength cs = c ->
  (forall i, 0 <= i < r -> 0 <= Znth i rs 0 < n) ->
  (forall j, 0 <= j < c -> 0 <= Znth j cs 0 < m) ->
  (forall i j, 0 <= i < n -> 0 <= j < m ->
    1 <= Znth j (Znth i g []) 0 <= 1000) ->
  0 <= SubmatrixScore g rs cs <=
    999 * (c * (r-1) + (c-1) * r) /\
  999 * (c * (r-1) + (c-1) * r) <= 480000.
Proof.
  intros g rs cs n m r c Hr Hn Hc Hm Hrl Hcl Hrs Hcs Hg.
  assert (HV: forall col, 0 <= col < m ->
    0 <= VerticalScore g rs r col <= 999*(r-1)).
  { intros col Hcol. unfold VerticalScore.
    pose proof (sum_Z_range_bounds 1 r
      (fun k => Z.abs (Znth col (Znth (Znth k rs 0) g []) 0 -
        Znth col (Znth (Znth (k-1) rs 0) g []) 0))
      0 999 ltac:(lia)) as H.
    assert (B: forall k, 1 <= k < r ->
      0 <= Z.abs (Znth col (Znth (Znth k rs 0) g []) 0 -
        Znth col (Znth (Znth (k-1) rs 0) g []) 0) <= 999).
    { intros k Hk.
      pose proof (Hg (Znth k rs 0) col (Hrs k ltac:(lia)) Hcol).
      pose proof (Hg (Znth (k-1) rs 0) col (Hrs (k-1) ltac:(lia)) Hcol).
      split; [apply Z.abs_nonneg|]. apply Z.abs_le; lia. }
    specialize (H B). nia. }
  assert (HH: forall l h, 0 <= l < m -> 0 <= h < m ->
    0 <= HorizontalScore g rs r l h <= 999*r).
  { intros l h Hl Hh. unfold HorizontalScore.
    pose proof (sum_Z_range_bounds 0 r
      (fun k => Z.abs (Znth l (Znth (Znth k rs 0) g []) 0 -
        Znth h (Znth (Znth k rs 0) g []) 0))
      0 999 ltac:(lia)) as H.
    assert (B: forall k, 0 <= k < r ->
      0 <= Z.abs (Znth l (Znth (Znth k rs 0) g []) 0 -
        Znth h (Znth (Znth k rs 0) g []) 0) <= 999).
    { intros k Hk.
      pose proof (Hg (Znth k rs 0) l (Hrs k Hk) Hl).
      pose proof (Hg (Znth k rs 0) h (Hrs k Hk) Hh).
      split; [apply Z.abs_nonneg|]. apply Z.abs_le; lia. }
    specialize (H B). nia. }
  unfold SubmatrixScore. rewrite Hrl, Hcl.
  pose proof (sum_Z_range_bounds 0 c
    (fun j => VerticalScore g rs r (Znth j cs 0))
    0 (999*(r-1)) ltac:(lia)
    ltac:(intros j Hj; apply HV; apply Hcs; exact Hj)) as V.
  pose proof (sum_Z_range_bounds 1 c
    (fun j => HorizontalScore g rs r (Znth (j-1) cs 0) (Znth j cs 0))
    0 (999*r) ltac:(lia)
    ltac:(intros j Hj; apply HH; apply Hcs; lia)) as H.
  split; [nia|].
  assert (c*(r-1) <= 16*15) by nia.
  assert ((c-1)*r <= 15*16) by nia. nia.
Qed.
Lemma zseq_nth__g03 : forall c i,
  0 <= c -> 0 <= i < c -> Znth i (Zseq 0 (Z.to_nat c)) 0 = i.
Proof.
  intros c i Hc Hi. unfold Znth.
  rewrite Zseq_nth by lia. rewrite Z2Nat.id by lia. lia.
Qed.
Lemma canonical_columns__g03 : forall c m,
  1 <= c <= m ->
  Zlength (Zseq 0 (Z.to_nat c)) = c /\
  mono_inc (Zseq 0 (Z.to_nat c)) /\
  Forall (fun j => 0 <= j < m) (Zseq 0 (Z.to_nat c)).
Proof.
  intros c m Hc.
  assert (HL: Zlength (Zseq 0 (Z.to_nat c)) = c).
  { rewrite Zlength_correct, Zseq_length, Z2Nat.id by lia. reflexivity. }
  split; [exact HL|]. split.
  - unfold mono_inc. intros i j Hi Hij Hj. rewrite HL in Hj.
    rewrite !zseq_nth__g03 by lia. lia.
  - apply (proj2 (Forall_Znth (fun j => 0 <= j < m) 0 _)).
    intros i Hi. rewrite HL in Hi. rewrite zseq_nth__g03 by lia. lia.
Qed.
Lemma min_default_lower__g03 : forall (A:Type) (P:A->Prop) f d v,
  min_value_of_subset_with_default Z.le P f d v ->
  forall a, P a -> v <= f a.
Proof.
  intros A P f d v H a Ha.
  destruct H as [[[b [[Hb Hmin] Heq]] Hd]|[Hmin Heq]];
    subst; apply Hmin; exact Ha.
Qed.
Lemma min_default_attain__g03 : forall (A:Type) (P:A->Prop) f d v,
  min_value_of_subset_with_default Z.le P f d v -> v < d ->
  exists a, P a /\ f a = v.
Proof.
  intros A P f d v H Hv.
  destruct H as [[[a [[Ha Hmin] Heq]] Hd]|[Hmin Heq]].
  - exists a. auto.
  - lia.
Qed.
Lemma submatrix_column_min_flatten__g03 : forall g rs dd n m r c answer,
  1 <= r <= n -> n <= 16 -> 1 <= c <= m -> m <= 16 ->
  Zlength rs = r ->
  (forall i, 0 <= i < r -> 0 <= Znth i rs 0 < n) ->
  (forall i j, 0 <= i < n -> 0 <= j < m ->
    1 <= Znth j (Znth i g []) 0 <= 1000) ->
  ColumnTable g rs dd m (c+1) 0 ->
  ColumnAnswerMinimum dd m c m answer ->
  ColumnsMinimum g rs m c answer /\ answer <= 480000.
Proof.
  intros g rs dd n m r c answer Hr Hn Hc Hm Hrl Hrs Hg HT HA.
  assert (Low: forall cs, Zlength cs = c /\ mono_inc cs /\
      Forall (fun j => 0 <= j < m) cs -> answer <= SubmatrixScore g rs cs).
  { intros cs [HL [Hinc Hrange]].
    assert (HY: 0 <= Znth (c-1) cs 0 < m).
    { apply (proj1 (Forall_Znth (fun j => 0 <= j < m) 0 cs) Hrange).
      rewrite HL. lia. }
    pose proof (HT c (Znth (c-1) cs 0) ltac:(left; lia)) as [_ HE].
    pose proof (min_default_lower__g03 _ _ _ _ _ HA _ HY) as H1.
    pose proof (min_default_lower__g03 _ _ _ _ _ HE cs
      ltac:(repeat split; auto)) as H2.
    exact (Z.le_trans _ _ _ H1 H2). }
  destruct (canonical_columns__g03 c m Hc) as [HCL [HCI HCF]].
  pose proof (Low (Zseq 0 (Z.to_nat c)) ltac:(auto)) as HC.
  pose proof (submatrix_score_bounds__g03 g rs (Zseq 0 (Z.to_nat c))
    n m r c Hr Hn Hc Hm Hrl HCL Hrs
    ltac:(intros j Hj; apply (proj1 (Forall_Znth (fun j => 0 <= j < m) 0 _) HCF); lia)
    Hg) as [HB HM].
  assert (Hab: answer <= 480000) by lia.
  destruct (min_default_attain__g03 _ _ _ _ _ HA ltac:(lia))
    as [y [HY Heq]].
  cbv beta in Heq.
  pose proof (HT c y ltac:(left; lia)) as [_ HE].
  destruct (min_default_attain__g03 _ _ _ _ _ HE ltac:(lia))
    as [cs [Hcs HS]].
  split; [|exact Hab]. unfold ColumnsMinimum, min_value_of_subset,
    min_object_of_subset.
  exists cs. split.
  - split.
    + change (Zlength cs = c /\ mono_inc cs /\ Forall (fun j => 0 <= j < m) cs).
      destruct Hcs as [L [I [F E]]]. auto.
    + intros cs' Hcs'. pose proof (Low cs' Hcs'). lia.
  - lia.
Qed.
Lemma submatrix_vertical_step__g07 : forall g rs k x,
  1 <= k ->
  VerticalScore g rs (k+1) x = VerticalScore g rs k x +
  Z.abs (Znth x (Znth (Znth k rs 0) g (@nil Z)) 0 -
         Znth x (Znth (Znth (k-1) rs 0) g (@nil Z)) 0).
Proof. intros. unfold VerticalScore. exact (sum_Z_range_extend_right 1 k (fun t => Z.abs (Znth x (Znth (Znth t rs 0) g (@nil Z)) 0 - Znth x (Znth (Znth (t-1) rs 0) g (@nil Z)) 0)) H). Qed.
Lemma horizontal_zero__g08 : forall g rs x y,
  HorizontalScore g rs 0 x y = 0.
Proof.
  intros. unfold HorizontalScore.
  apply sum_Z_range_empty. lia.
Qed.
Lemma submatrix_horizontal_step__g09 : forall g rs k x y,
  0 <= k ->
  HorizontalScore g rs (k+1) x y = HorizontalScore g rs k x y +
  Z.abs (Znth x (Znth (Znth k rs 0) g []) 0 -
         Znth y (Znth (Znth k rs 0) g []) 0).
Proof. intros. unfold HorizontalScore. exact (sum_Z_range_extend_right 0 k (fun j => Z.abs (Znth x (Znth (Znth j rs 0) g []) 0 - Znth y (Znth (Znth j rs 0) g []) 0)) H). Qed.
Lemma submatrix_horizontal_store__g09 : forall g rs hh d m stride r x y s,
 m <= stride ->
 Zlength hh=m ->
 (forall p, 0<=p<m -> Zlength (Znth p hh d)=stride) ->
 0<=x<y -> y<m ->
 s=HorizontalScore g rs r x y -> 0<=s<=16000 ->
 (forall p q, 0<=p<q /\ q<m /\ (p<x \/ p=x /\ q<y) ->
   Znth q (Znth p hh d) 0=HorizontalScore g rs r p q /\
   0<=Znth q (Znth p hh d) 0<=16000) ->
 let hh' := replace_Znth x (replace_Znth y s (Znth x hh d)) hh in
 Zlength hh'=m /\
 (forall p,0<=p<m -> Zlength (Znth p hh' d)=stride) /\
 (forall p q,0<=p<q /\ q<m /\ (p<x \/ p=x /\ q<y+1) ->
   Znth q (Znth p hh' d) 0=HorizontalScore g rs r p q /\
   0<=Znth q (Znth p hh' d) 0<=16000).
Proof.
 intros g rs hh d m stride r x y s Hstride Hlen Hrows Hxy Hym Hs Hsb Hprefix hh'.
 unfold hh'. split; [rewrite Zlength_replace_Znth; exact Hlen|]. split.
 - intros p Hp. destruct (Z.eq_dec p x) as [->|Hne].
   + rewrite Znth_replace_Znth_Same by lia. rewrite Zlength_replace_Znth. apply Hrows. lia.
   + rewrite Znth_replace_Znth_Diff by lia. apply Hrows. exact Hp.
 - intros p q (Hpq & Hqm & Hbefore). destruct (Z.eq_dec p x) as [->|Hne].
   + rewrite Znth_replace_Znth_Same by lia.
     destruct (Z.eq_dec q y) as [->|Hqy].
     * rewrite Znth_replace_Znth_Same by (rewrite Hrows by lia; lia). auto.
     * rewrite Znth_replace_Znth_Diff by (try rewrite Hrows by lia; lia).
       apply Hprefix. repeat split; lia.
   + rewrite Znth_replace_Znth_Diff by lia.
     apply Hprefix. repeat split; lia.
Qed.
Lemma submatrix_single_selection__g10 : forall cs x,
  Zlength cs = 1 -> Znth (1-1) cs 0 = x -> cs = [x].
Proof.
  intros cs x Hl He.
  rewrite Zlength_correct in Hl.
  assert (List.length cs = 1%nat) as Hn by lia.
  destruct cs as [|a tl]; simpl in Hn; try discriminate.
  destruct tl as [|b tl]; simpl in Hn; try discriminate.
  change (a = x) in He. subst a. reflexivity.
Qed.
Lemma submatrix_single_score__g10 : forall g rs x,
  SubmatrixScore g rs [x] = VerticalScore g rs (Zlength rs) x.
Proof.
  intros. unfold SubmatrixScore.
  rewrite Zlength_cons, Zlength_nil.
  rewrite sum_Z_range_cons by lia.
  rewrite !sum_Z_range_empty by lia.
  rewrite Znth0_cons. lia.
Qed.
Lemma submatrix_single_column__g10 : forall g rs m x,
  0 <= x < m ->
  0 <= VerticalScore g rs (Zlength rs) x <= 16000 ->
  ColumnEndingMinimum g rs m 1 x (VerticalScore g rs (Zlength rs) x).
Proof.
  intros g rs m x Hx Hv.
  unfold ColumnEndingMinimum, min_value_of_subset_with_default.
  left. split; [|lia].
  unfold min_value_of_subset. exists [x]. split.
  - unfold min_object_of_subset. split.
    + change (Zlength [x] = 1 /\ mono_inc [x] /\
        Forall (fun j => 0 <= j < m) [x] /\ Znth (1-1) [x] 0 = x).
      split; [rewrite Zlength_cons, Zlength_nil; lia|].
      split; [apply mono_inc_single|].
      split; [constructor; [exact Hx|constructor]|reflexivity].
    + intros cs Hcs.
      destruct Hcs as [Hl [Hm [Hb He]]].
      apply submatrix_single_selection__g10 in He; [subst cs; lia|exact Hl].
  - apply submatrix_single_score__g10.
Qed.
Lemma submatrix_le_min_eq__g11 : forall a b : Z, le_min Z.le a b = Z.min a b.
Proof.
  intros a b. unfold le_min. destruct (le_total a b).
  - symmetry. apply Z.min_l. assumption.
  - symmetry. apply Z.min_r. assumption.
Qed.
Lemma submatrix_predecessor_extend__g11 : forall g rs dd m k y x best,
  0 <= x -> ColumnPredecessorMinimum g rs dd m k y x best ->
  ColumnPredecessorMinimum g rs dd m k y (x+1)
    (Z.min best (Znth ((k-1)*m+x) dd 0 +
      HorizontalScore g rs (Zlength rs) x y + VerticalScore g rs (Zlength rs) y)).
Proof.
  intros g rs dd m k y x best Hx Hmin.
  unfold ColumnPredecessorMinimum in *.
  rewrite <- submatrix_le_min_eq__g11.
  eapply min_default_union_1_right with (a:=x).
  - exact Hmin.
  - reflexivity.
  - intros b. split; intros Hb.
    + destruct (Z.eq_dec b x); [right; lia|left; lia].
    + destruct Hb; lia.
Qed.
Lemma submatrix_answer_extend__g12 : forall table m c x answer,
  0 <= x ->
  ColumnAnswerMinimum table m c x answer ->
  ColumnAnswerMinimum table m c (x + 1)
    (Z.min answer (Znth (c * m + x) table 0)).
Proof.
  intros table m c x answer Hx Hmin.
  unfold ColumnAnswerMinimum, min_value_of_subset_with_default,
    min_value_of_subset, min_object_of_subset in *.
  unfold SetElement.SetsEle.In in *. cbn in *.
  destruct (Z_le_dec answer (Znth (c*m+x) table 0)) as [Hle|Hgt].
  - rewrite Z.min_l by exact Hle.
    destruct Hmin as [[[a [[Ha Hlower] Heq]] Hcap]|[Hlower Heq]].
    + left. split; [|exact Hcap].
      exists a. split; [|exact Heq]. split; [lia|].
      intros b Hb. destruct (Z_lt_ge_dec b x).
      * apply Hlower. lia.
      * assert (b = x) by lia. subst b. lia.
    + right. split; [|exact Heq]. intros b Hb.
      destruct (Z_lt_ge_dec b x).
      * apply Hlower. lia.
      * assert (b = x) by lia. subst b. lia.
  - rewrite Z.min_r by lia.
    left. split.
    + exists x. split; [|reflexivity]. split; [lia|].
      intros b Hb. destruct (Z_lt_ge_dec b x).
      * destruct Hmin as [[[a [[Ha Hlower] Heq]] Hcap]|[Hlower Heq]].
        -- specialize (Hlower b ltac:(lia)). lia.
        -- specialize (Hlower b ltac:(lia)). lia.
      * assert (b = x) by lia. subst b. lia.
    + destruct Hmin as [[[a [[Ha Hlower] Heq]] Hcap]|[Hlower Heq]]; lia.
Qed.
Lemma submatrix_row_index_lower__g13 : forall qs n,
  mono_inc qs -> Forall (fun x => 0 <= x < n) qs ->
  forall i, 0 <= i < Zlength qs -> i <= Znth i qs 0.
Proof.
  intros qs n Hinc Hbounds.
  assert (Hnat : forall k : nat, Z.of_nat k < Zlength qs ->
    Z.of_nat k <= Znth (Z.of_nat k) qs 0).
  { induction k as [|k IH]; intros Hk.
    - change (0 <= Znth 0 qs 0). pose proof (proj1 (Forall_Znth (fun x => 0 <= x < n) 0 qs)
        Hbounds 0 ltac:(change (0 < Zlength qs) in Hk; lia)) as Hzero. exact (proj1 Hzero).
    - rewrite Nat2Z.inj_succ in *.
      pose proof (IH ltac:(lia)) as Hprev.
      pose proof (Hinc (Z.of_nat k) (Z.succ (Z.of_nat k))
        ltac:(lia) ltac:(lia) Hk). lia. }
  intros i Hi. specialize (Hnat (Z.to_nat i)).
  rewrite Z2Nat.id in Hnat by lia. apply Hnat. lia.
Qed.
Lemma submatrix_initial_frontier__g13 : forall g rs n m r c,
  Zlength rs = r -> r <= n ->
  (forall i, 0 <= i < r -> Znth i rs 0 = i) ->
  mono_inc rs /\
  (forall i, 0 <= i < r -> 0 <= Znth i rs 0 < n) /\
  RowPrefixMinimum g rs n m r c 0 1000000.
Proof.
  intros g rs n m r c Hlen Hrn Hinit.
  split.
  - unfold mono_inc. intros i j Hi Hij Hj.
    rewrite Hinit, Hinit by lia. lia.
  - split.
    + intros i Hi. rewrite Hinit by lia. lia.
    + unfold RowPrefixMinimum, min_value_of_subset_with_default.
      right. split; [|reflexivity].
      intros [qs cs] Hpair. simpl in Hpair.
      destruct Hpair as [Hqlen [Hclen [Hqinc [Hcinc [Hqb [Hcb Hlex]]]]]].
      destruct Hlex as [Hlex|[Hbad _]]; [|lia].
      destruct Hlex as [k [Hk [Hpref Hlt]]].
      pose proof (submatrix_row_index_lower__g13 qs n Hqinc Hqb k Hk) as Hlower.
      change (Zlength qs = r) in Hqlen.
      change (0 <= k < Zlength qs) in Hk.
      change (Znth k qs 0 < Znth k rs 0) in Hlt.
      rewrite Hinit in Hlt by lia. lia.
Qed.
Lemma submatrix_close_frontier__g14 : forall g rs n m r c old cur,
  Zlength rs = r -> mono_inc rs -> Forall (fun i => 0 <= i < n) rs ->
  RowPrefixMinimum g rs n m r c 0 old ->
  ColumnsMinimum g rs m c cur -> cur <= 1000000 ->
  RowPrefixMinimum g rs n m r c 1 (Z.min old cur).
Proof.
  intros g rs n m r c old cur Hlen Hmono Hbounds Hold Hcur Hinf.
  unfold ColumnsMinimum, min_value_of_subset, min_object_of_subset in Hcur.
  destruct Hcur as [cs [[Hcs Hclow] Hceq]].
  unfold RowPrefixMinimum in Hold |- *.
  assert (Holdlow : forall xs ys,
    Zlength xs = r /\ Zlength ys = c /\ mono_inc xs /\ mono_inc ys /\
    Forall (fun i => 0 <= i < n) xs /\ Forall (fun j => 0 <= j < m) ys /\
    RowLexBefore xs rs -> old <= SubmatrixScore g xs ys).
  { intros xs ys Hv.
    destruct Hold as [[[pair [[Hp Hlow] Heq]] Hle] | [Hlow Heq]].
    - specialize (Hlow (xs, ys)). simpl in Hlow.
      assert (HH : Zlength xs = r /\ Zlength ys = c /\ mono_inc xs /\ mono_inc ys /\
        Forall (fun i => 0 <= i < n) xs /\ Forall (fun j => 0 <= j < m) ys /\
        (RowLexBefore xs rs \/ 0 = 1 /\ xs = rs)) by tauto.
      specialize (Hlow HH). rewrite Heq in Hlow. exact Hlow.
    - specialize (Hlow (xs, ys)). simpl in Hlow.
      assert (HH : Zlength xs = r /\ Zlength ys = c /\ mono_inc xs /\ mono_inc ys /\
        Forall (fun i => 0 <= i < n) xs /\ Forall (fun j => 0 <= j < m) ys /\
        (RowLexBefore xs rs \/ 0 = 1 /\ xs = rs)) by tauto.
      specialize (Hlow HH). lia. }
  assert (Hclosedlow : forall pair,
    Zlength (fst pair) = r /\ Zlength (snd pair) = c /\
    mono_inc (fst pair) /\ mono_inc (snd pair) /\
    Forall (fun i => 0 <= i < n) (fst pair) /\
    Forall (fun j => 0 <= j < m) (snd pair) /\
    (RowLexBefore (fst pair) rs \/ 1 = 1 /\ fst pair = rs) ->
    Z.min old cur <= SubmatrixScore g (fst pair) (snd pair)).
  { intros [xs ys] Hv. simpl in Hv |- *.
    destruct Hv as [Hxl [Hyl [Hxm [Hym [Hxb [Hyb [Hb | [_ He]]]]]]]].
    - pose proof (Holdlow xs ys ltac:(repeat split; assumption)).
      pose proof (Z.le_min_l old cur). lia.
    - subst xs. specialize (Hclow ys ltac:(repeat split; assumption)).
      rewrite Hceq in Hclow. pose proof (Z.le_min_r old cur). lia. }
  destruct (Z_le_dec old cur) as [Hle | Hgt].
  - rewrite Z.min_l by exact Hle.
    destruct Hold as [[[pair [[Hp Hlow] Heq]] Hbound] | [Hlow Heq]].
    + left. split; [|exact Hbound]. exists pair. split; [split|exact Heq].
      * destruct pair as [xs ys].
        change (Zlength xs = r /\ Zlength ys = c /\ mono_inc xs /\ mono_inc ys /\
          Forall (fun i => 0 <= i < n) xs /\ Forall (fun j => 0 <= j < m) ys /\
          (RowLexBefore xs rs \/ 0 = 1 /\ xs = rs)) in Hp.
        change (Zlength xs = r /\ Zlength ys = c /\ mono_inc xs /\ mono_inc ys /\
          Forall (fun i => 0 <= i < n) xs /\ Forall (fun j => 0 <= j < m) ys /\
          (RowLexBefore xs rs \/ 1 = 1 /\ xs = rs)).
        intuition lia.
      * intros q Hq. specialize (Hclosedlow q Hq). rewrite Z.min_l in Hclosedlow by exact Hle.
        rewrite Heq. exact Hclosedlow.
    + right. split; [|exact Heq]. intros q Hq.
      specialize (Hclosedlow q Hq). rewrite Z.min_l in Hclosedlow by exact Hle.
      rewrite Heq in Hclosedlow. exact Hclosedlow.
  - rewrite Z.min_r by lia.
    left. split; [|exact Hinf]. exists (rs, cs). split; [split|exact Hceq].
    + simpl. destruct Hcs as [Hcsl [Hcsm Hcsb]]. repeat split; try assumption.
      right. auto.
    + intros q Hq. specialize (Hclosedlow q Hq). rewrite Z.min_r in Hclosedlow by lia.
      simpl. rewrite Hceq. exact Hclosedlow.
Qed.
Lemma submatrix_mono_distance__g15 (l : list Z) :
  mono_inc l -> forall i j, 0 <= i <= j -> j < Zlength l ->
  Znth i l 0 + (j-i) <= Znth j l 0.
Proof.
  intros Hm.
  assert (Hstep : forall d i, 0 <= i -> i + Z.of_nat d < Zlength l ->
      Znth i l 0 + Z.of_nat d <= Znth (i + Z.of_nat d) l 0).
  { induction d as [|d IH]; intros i Hi Hj.
    - simpl. replace (i+0) with i by lia. lia.
    - rewrite Nat2Z.inj_succ in *.
      specialize (IH i Hi ltac:(lia)).
      pose proof (Hm (i+Z.of_nat d) (i+Z.succ (Z.of_nat d)) ltac:(lia) ltac:(lia) Hj).
      lia. }
  intros i j Hij Hj.
  specialize (Hstep (Z.to_nat (j-i)) i ltac:(lia)).
  rewrite Z2Nat.id in Hstep by lia.
  replace (i+(j-i)) with j in Hstep by lia.
  specialize (Hstep Hj). lia.
Qed.
Lemma submatrix_row_coordinate_bounds__g15 (l : list Z) n r :
  mono_inc l -> Zlength l = r ->
  (forall i, 0 <= i < r -> 0 <= Znth i l 0 < n) ->
  forall i, 0 <= i < r -> i <= Znth i l 0 <= n-r+i.
Proof.
  intros Hm Hl Hb i Hi.
  pose proof (submatrix_mono_distance__g15 l Hm 0 i ltac:(lia) ltac:(lia)).
  pose proof (submatrix_mono_distance__g15 l Hm i (r-1) ltac:(lia) ltac:(lia)).
  pose proof (Hb 0 ltac:(lia)). pose proof (Hb (r-1) ltac:(lia)). lia.
Qed.
Lemma submatrix_sublist_ext__g15 (l q : list Z) a b :
  Zlength l = Zlength q -> 0 <= a <= b -> b <= Zlength l ->
  (forall i, a <= i < b -> Znth i l 0 = Znth i q 0) ->
  sublist a b l = sublist a b q.
Proof.
  intros Hl Ha Hb He. apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite !Zlength_sublist by lia. reflexivity.
  - intros i Hi. rewrite Zlength_sublist in Hi by lia.
    rewrite !Znth_sublist by lia. apply He. lia.
Qed.
Lemma submatrix_sublist_at__g15 (l q : list Z) a b :
  0 <= a -> sublist a b l = sublist a b q ->
  forall i, a <= i < b -> Znth i l 0 = Znth i q 0.
Proof.
  intros Ha He i Hi.
  pose proof (f_equal (fun xs => Znth (i-a) xs 0) He) as H. cbn beta in H.
  rewrite !Znth_sublist in H by lia.
  replace (i-a+a) with i in H by lia. exact H.
Qed.
Lemma submatrix_successor_start__g15 (old : list Z) n r p :
  mono_inc old -> Zlength old = r ->
  (forall i, 0 <= i < r -> 0 <= Znth i old 0 < n) ->
  0 <= p < r -> Znth p old 0 <> n-r+p ->
  (forall i, p < i < r -> Znth i old 0 = n-r+i) ->
  let cur := replace_Znth p (Znth p old 0+1) old in
  mono_inc cur /\
  (forall i, 0 <= i < r -> 0 <= Znth i cur 0 < n) /\
  RowSuccessorPrefix old cur n r p (p+1).
Proof.
  intros Hm Hl Hb Hp Hne Hmax cur.
  assert (Hlt : Znth p old 0 < n-r+p).
  { pose proof (submatrix_row_coordinate_bounds__g15 old n r Hm Hl Hb p Hp). lia. }
  assert (Hsame : Znth p cur 0 = Znth p old 0+1).
  { unfold cur. apply Znth_replace_Znth_Same. lia. }
  assert (Hdiff : forall i, 0 <= i < r -> i <> p -> Znth i cur 0 = Znth i old 0).
  { intros. unfold cur. apply Znth_replace_Znth_Diff; lia. }
  assert (Hcl : Zlength cur = r) by (unfold cur; rewrite Zlength_replace_Znth; exact Hl).
  split.
  - intros i j Hi Hij Hj. rewrite Hcl in Hj.
    destruct (Z.eq_dec i p) as [->|Hip]; destruct (Z.eq_dec j p) as [->|Hjp]; try lia.
    + rewrite Hsame, Hdiff by lia. rewrite (Hmax j ltac:(lia)). lia.
    + rewrite Hdiff, Hsame by lia. pose proof (Hm i p Hi Hij ltac:(lia)). lia.
    + rewrite !Hdiff by lia. apply Hm; lia.
  - split.
    + intros i Hi. destruct (Z.eq_dec i p) as [->|Hip].
      * rewrite Hsame. pose proof (Hb p Hp). lia.
      * rewrite Hdiff by lia. apply Hb. exact Hi.
    + unfold RowSuccessorPrefix.
      assert (HF : Forall (fun i => 0 <= i < n) old).
      { apply (proj2 (Forall_Znth _ 0 old)). intros i Hi. apply Hb. lia. }
      repeat split; try assumption; try lia.
      * apply submatrix_sublist_ext__g15; try lia. intros i Hi. apply Hdiff; lia.
      * apply submatrix_sublist_ext__g15; try lia. intros i Hi. apply Hdiff; lia.
Qed.
Lemma submatrix_successor_fill__g15 (old cur : list Z) n r p u :
  mono_inc cur ->
  (forall i, 0 <= i < r -> 0 <= Znth i cur 0 < n) ->
  RowSuccessorPrefix old cur n r p u -> u < r ->
  let nxt := replace_Znth u (Znth (u-1) cur 0+1) cur in
  mono_inc nxt /\
  (forall i, 0 <= i < r -> 0 <= Znth i nxt 0 < n) /\
  RowSuccessorPrefix old nxt n r p (u+1).
Proof.
  intros Hm Hb HP Hu nxt.
  destruct HP as [Hp [Hu0 [Hom [Hob [Hol [Hcl [Hlt [Hmax [Hprefix [Hpv [Hfill Hsuffix]]]]]]]]]]].
  assert (Hprev : Znth (u-1) cur 0 = Znth p cur 0 + (u-1)-p).
  { destruct (Z.eq_dec (u-1) p) as [He|He].
    - rewrite He. lia.
    - apply Hfill. lia. }
  assert (Hsame : Znth u nxt 0 = Znth (u-1) cur 0+1).
  { unfold nxt. apply Znth_replace_Znth_Same. lia. }
  assert (Hdiff : forall i, 0 <= i < r -> i <> u -> Znth i nxt 0 = Znth i cur 0).
  { intros. unfold nxt. apply Znth_replace_Znth_Diff; lia. }
  assert (Hnl : Zlength nxt = r) by (unfold nxt; rewrite Zlength_replace_Znth; exact Hcl).
  assert (Htail : forall i, u <= i < r -> Znth i cur 0 = n-r+i).
  { intros i Hi. rewrite (submatrix_sublist_at__g15 cur old u r ltac:(lia) Hsuffix i Hi).
    apply Hmax. lia. }
  split.
  - intros i j Hi Hij Hj. rewrite Hnl in Hj.
    destruct (Z.eq_dec i u) as [->|Hiu]; destruct (Z.eq_dec j u) as [->|Hju]; try lia.
    + rewrite Hsame, Hdiff by lia. rewrite (Htail j ltac:(lia)). lia.
    + rewrite Hdiff, Hsame by lia.
      destruct (Z.eq_dec i (u-1)) as [->|Hine]; [lia|].
      pose proof (Hm i (u-1) Hi ltac:(lia) ltac:(lia)). lia.
    + rewrite !Hdiff by lia. apply Hm; lia.
  - split.
    + intros i Hi. destruct (Z.eq_dec i u) as [->|Hiu].
      * rewrite Hsame. pose proof (Hb (u-1) ltac:(lia)). lia.
      * rewrite Hdiff by lia. apply Hb. exact Hi.
    + unfold RowSuccessorPrefix.
      repeat split; try assumption; try lia.
      * rewrite <- Hprefix. apply submatrix_sublist_ext__g15; try lia.
        intros i Hi. apply Hdiff; lia.
      * rewrite Hdiff by lia. exact Hpv.
      * intros i Hi. rewrite (Hdiff p ltac:(lia) ltac:(lia)).
        destruct (Z.eq_dec i u) as [->|Hiu].
        -- rewrite Hsame. lia.
        -- rewrite Hdiff by lia. apply Hfill. lia.
      * apply submatrix_sublist_ext__g15; try lia.
        intros i Hi. rewrite Hdiff by lia.
        apply (submatrix_sublist_at__g15 cur old u r ltac:(lia) Hsuffix i). lia.
Qed.
Lemma submatrix_global_score_bound__g16 : forall g rs cs n m r c,
  1 <= n <= 16 -> 1 <= m <= 16 -> 1 <= r <= n -> 1 <= c <= m ->
  (forall p q, 0 <= p < n -> 0 <= q < m ->
     1 <= Znth q (Znth p g []) 0 <= 1000) ->
  Zlength rs = r -> Zlength cs = c ->
  Forall (fun p => 0 <= p < n) rs -> Forall (fun q => 0 <= q < m) cs ->
  SubmatrixScore g rs cs <= 480000.
Proof.
  intros g rs cs n m r c Hn Hm Hr Hc Hcell Hrs Hcs Hrows Hcols.
  pose proof (proj1 (Forall_Znth _ 0 rs) Hrows) as Hrowsidx.
  pose proof (proj1 (Forall_Znth _ 0 cs) Hcols) as Hcolsidx.
  clear Hrows Hcols. rename Hrowsidx into Hrows. rename Hcolsidx into Hcols.
  assert (HV : forall col, 0 <= col < m ->
    VerticalScore g rs r col <= (r-1)*999).
  { intros col Hcol. unfold VerticalScore.
    apply sum_Z_range_upper_bound; [lia|]. intros k Hk.
    pose proof (Hrows k ltac:(lia)) as Hrk.
    pose proof (Hrows (k-1) ltac:(lia)) as Hrp.
    pose proof (Hcell _ _ Hrk Hcol) as Ha.
    pose proof (Hcell _ _ Hrp Hcol) as Hb.
    apply Z.abs_le; lia. }
  assert (HH : forall a b, 0 <= a < m -> 0 <= b < m ->
    HorizontalScore g rs r a b <= r*999).
  { intros a b Ha Hb. unfold HorizontalScore.
    replace r with (r-0) at 2 by lia.
    apply sum_Z_range_upper_bound; [lia|]. intros k Hk.
    pose proof (Hrows k ltac:(lia)) as Hrk.
    pose proof (Hcell _ _ Hrk Ha) as H1.
    pose proof (Hcell _ _ Hrk Hb) as H2.
    apply Z.abs_le; lia. }
  unfold SubmatrixScore. rewrite Hrs,Hcs.
  pose proof (sum_Z_range_upper_bound 0 c
    (fun j => VerticalScore g rs r (Znth j cs 0)) ((r-1)*999)
    ltac:(lia) ltac:(intros j Hj; apply HV; apply Hcols; lia)) as H1.
  pose proof (sum_Z_range_upper_bound 1 c
    (fun j => HorizontalScore g rs r (Znth (j-1) cs 0) (Znth j cs 0)) (r*999)
    ltac:(lia) ltac:(intros j Hj; apply HH; apply Hcols; lia)) as H2.
  assert (r <= 16 /\ c <= 16) by lia.
  nia.
Qed.
Lemma rows_coordinate_upper__g16 : forall l n,
  mono_inc l -> Forall (fun x => x < n) l ->
  forall i, 0 <= i < Zlength l -> Znth i l 0 <= n - Zlength l + i.
Proof.
  induction l as [|a l IH]; intros n Hinc Hall i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - apply mono_inc_cons in Hinc. destruct Hinc as [Hhead Hinc].
    inversion Hall as [|? ? Ha Htail]; subst.
    rewrite Zlength_cons in Hi |- *.
    destruct (Z.eq_dec i 0) as [->|Hne].
    + rewrite Znth0_cons. destruct l as [|b tl].
      * rewrite Zlength_nil. lia.
      * pose proof (IH n Hinc Htail 0 ltac:(rewrite Zlength_cons; pose proof (Zlength_nonneg tl); lia)) as Hupper.
        rewrite Znth0_cons in Hupper. inversion Hhead; subst. lia.
    + rewrite Znth_cons by lia. pose proof (IH n Hinc Htail (i-1) ltac:(lia)). lia.
Qed.
Lemma rows_lex_or_equal__g16 : forall l q,
  Zlength l = Zlength q ->
  (forall i, 0 <= i < Zlength l -> Znth i l 0 <= Znth i q 0) ->
  RowLexBefore l q \/ l=q.
Proof.
  induction l as [|a l IH]; intros q Hlen Hcoord; destruct q as [|b q].
  - right. reflexivity.
  - rewrite Zlength_nil,Zlength_cons in Hlen. pose proof (Zlength_nonneg q). lia.
  - rewrite Zlength_nil,Zlength_cons in Hlen. pose proof (Zlength_nonneg l). lia.
  - assert (Hab : a <= b).
    { specialize (Hcoord 0 ltac:(rewrite Zlength_cons; pose proof (Zlength_nonneg l); lia)).
      rewrite !Znth0_cons in Hcoord. exact Hcoord. }
    destruct (Z.eq_dec a b) as [->|Hne].
    + assert (Ht : Zlength l = Zlength q) by (rewrite !Zlength_cons in Hlen; lia).
      assert (Htail : forall i, 0 <= i < Zlength l -> Znth i l 0 <= Znth i q 0).
      { intros i Hi. specialize (Hcoord (i+1) ltac:(rewrite Zlength_cons; lia)).
        rewrite !Znth_cons in Hcoord by lia. replace (i+1-1) with i in Hcoord by lia. exact Hcoord. }
      destruct (IH q Ht Htail) as [[k [Hk [Hp Hlt]]]|Heq].
      * left. exists (k+1). rewrite Zlength_cons. split; [lia|]. split.
        -- rewrite !sublist_cons1 by lia. replace (k+1-1) with k by lia. now rewrite Hp.
        -- rewrite !Znth_cons by lia. replace (k+1-1) with k by lia. exact Hlt.
      * right. now subst.
    + left. exists 0. rewrite Zlength_cons. split; [pose proof (Zlength_nonneg l); lia|].
      split; [reflexivity|]. rewrite !Znth0_cons. lia.
Qed.
Lemma canonical_range_properties__g16 : forall k low,
  Zlength (Zrange_aux low k) = Z.of_nat k /\ mono_inc (Zrange_aux low k) /\
  Forall (fun x => low <= x < low + Z.of_nat k) (Zrange_aux low k).
Proof.
  induction k as [|k IH]; intros low; simpl.
  - rewrite Zlength_nil. split; [reflexivity|]. split; [apply mono_inc_nil|constructor].
  - destruct (IH (low+1)) as [Hl [Hmono HF]].
    rewrite Zlength_cons,Hl. split; [lia|]. split.
    + apply mono_inc_cons. split; [|exact Hmono].
      apply Forall_forall. intros x Hx. apply Forall_forall with (x:=x) in HF; [lia|exact Hx].
    + constructor; [lia|]. apply Forall_forall. intros x Hx. apply Forall_forall with (x:=x) in HF; [lia|exact Hx].
Qed.
Lemma submatrix_maximal_frontier__g16 : forall g frontier n m r c out,
  1 <= n <=16 -> 1 <= m <=16 -> 1 <= r <=n -> 1 <=c <=m ->
  (forall p q, 0 <= p < n -> 0 <= q < m ->
    1 <= Znth q (Znth p g []) 0 <=1000) ->
  Zlength frontier = r -> mono_inc frontier ->
  Forall (fun i => 0 <= i < n) frontier ->
  (forall i, 0 <= i < r -> Znth i frontier 0 = n-r+i) ->
  RowPrefixMinimum g frontier n m r c 1 out -> SubmatrixSpec g n m r c out.
Proof.
  intros g frontier n m r c out Hn Hm Hr Hc Hcell Hlen Hmono Hvalid Hmax Hmin.
  assert (Hcover : forall rows, Zlength rows=r -> mono_inc rows ->
    Forall (fun i => 0<=i<n) rows -> RowLexBefore rows frontier \/ rows=frontier).
  { intros rows Hrl Hri Hrv. apply rows_lex_or_equal__g16; [lia|].
    intros i Hi. rewrite Hmax by lia. rewrite <-Hrl.
    apply rows_coordinate_upper__g16; [exact Hri| |exact Hi].
    apply Forall_forall. intros x Hx. apply Forall_forall with (x:=x) in Hrv; [lia|exact Hx]. }
  unfold RowPrefixMinimum,min_value_of_subset_with_default in Hmin.
  unfold SubmatrixSpec.
  destruct Hmin as [[[pair [[Hlegal Hleast] Heq]] Hcap]|[Hdefault Heq]].
  - exists pair. split; [split|exact Heq].
    + destruct Hlegal as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]. repeat split; assumption.
    + intros [rows cols] Hother. apply Hleast.
      cbn in *. destruct Hother as [H1 [H2 [H3 [H4 [H5 H6]]]]].
      repeat split; try assumption. destruct (Hcover rows H1 H3 H5); tauto.
  - set (cols := Zrange_aux 0 (Z.to_nat c)).
    destruct (canonical_range_properties__g16 (Z.to_nat c) 0) as [Hcl [Hci Hcv]].
    assert (Hcz : Z.of_nat (Z.to_nat c)=c) by lia.
    fold cols in Hcl,Hci,Hcv. rewrite Hcz in Hcl,Hcv.
    assert (Hcv' : Forall (fun x => 0<=x<m) cols).
    { apply Forall_forall. intros x Hx. apply Forall_forall with (x:=x) in Hcv; [lia|exact Hx]. }
    specialize (Hdefault (frontier,cols)). cbn in Hdefault.
    assert (Hleg : Zlength frontier=r /\ Zlength cols=c /\ mono_inc frontier /\ mono_inc cols /\
      Forall (fun i => 0<=i<n) frontier /\ Forall (fun j => 0<=j<m) cols /\
      (RowLexBefore frontier frontier \/ 1=1 /\ frontier=frontier)).
    { repeat split; auto. }
    specialize (Hdefault Hleg).
    pose proof (submatrix_global_score_bound__g16 g frontier cols n m r c Hn Hm Hr Hc Hcell Hlen Hcl Hvalid Hcv').
    lia.
Qed.

Lemma vertical_initial__vertical_boundaries : forall g rs col,
  VerticalScore g rs 1 col = 0.
Proof.
  intros. unfold VerticalScore. apply sum_Z_range_empty. lia.
Qed.
