From Stdlib Require Export ZArith List Sorting.Permutation.
From AUXLib Require Export ListLib.
From SumLib Require Export Sum ZRange FiniteExtra.
Require Export SimpleC.EE.LLM_bench.Algorithms.modular_power.modular_power_lib.
Import ListNotations.
Local Open Scope Z_scope.

(** 两个平行数组完整表示 size 个位置/值配对，排除 combine 截断。
    这是可脱离空间资源使用的布局事实，供纯 split VC 使用。 *)
Definition ParallelConstraintArrays (size : Z) (positions values : list Z) : Prop :=
  Zlength positions = size /\ Zlength values = size.

(** 原始题意：一组边标签允许某个变量赋值同时满足全部一元限制与蕴含。 *)
Definition FeasibleLabels (n v : Z) (positions values : list Z)
    (edges : list (Z * Z)) : Prop :=
  exists x : list Z,
    Zlength x = n /\
    Forall (fun a => 1 <= a < v + 1) x /\
    (forall c d, In (c,d) (combine positions values) ->
       Znth (c-1) x 0 = d) /\
    (forall i, 0 <= i < n-1 ->
       Znth i x 0 = fst (Znth i edges (0,0)) ->
       Znth (i+1) x 0 = snd (Znth i edges (0,0))).

(** 直接对有限边标签集合计数；不是区间乘积公式。 *)
Definition LostAssignmentCount (n v : Z) (positions values : list Z) : Z :=
  let alphabet := fun a : Z => 1 <= a < v+1 in
  let edge_alphabet := fun edge : Z*Z =>
    alphabet (fst edge) /\ alphabet (snd edge) in
  let universe := fun edges : list (Z*Z) =>
    Zlength edges = n-1 /\ Forall edge_alphabet edges in
  let alphabet_finite := finite_Z_range 1 (v+1) in
  let edges_finite := @Finite_prod Z Z alphabet alphabet
    alphabet_finite alphabet_finite in
  let universe_finite := @Finite_bounded_lists (Z*Z) (n-1)
    edge_alphabet edges_finite in
  @Sum.sum (list (Z*Z))
    (fun edges => universe edges /\ FeasibleLabels n v positions values edges)
    (@Finite_subset (list (Z*Z)) universe
      (FeasibleLabels n v positions values) universe_finite)
    (fun _ => 1).

(** 相同位置的一元约束没有两个不同的值。 *)
Definition UnaryConsistent (positions values : list Z) : Prop :=
  forall c d e,
    In (c,d) (combine positions values) ->
    In (c,e) (combine positions values) -> d = e.

(** 每个宽为 width、起点小于 upto 的整块或末尾短块已经有序。 *)
Definition SortedBlocks (positions : list Z) (width upto : Z) : Prop :=
  forall block, 0 <= block -> block * width < upto ->
    increasing (sublist (block * width) ((block+1)*width) positions).

(** 归并的已写前缀恰为两个已消费前缀的配对重排，并有序；
    其元素不大于任一尚未消费的首项。 *)
Definition MergedPrefix (positions values work_positions work_values : list Z)
    (lo middle hi i j k : Z) : Prop :=
  Permutation
    (combine (sublist lo i positions) (sublist lo i values) ++
     combine (sublist middle j positions) (sublist middle j values))
    (combine (sublist lo k work_positions) (sublist lo k work_values)) /\
  increasing (sublist lo k work_positions) /\
  (i < middle -> upperbound (Znth i positions 0)
                  (sublist lo k work_positions)) /\
  (j < hi -> upperbound (Znth j positions 0)
              (sublist lo k work_positions)).

From Stdlib Require Import Lia Bool.
From Stdlib Require Import Lia.
From Stdlib Require Import micromega.Psatz.
Require Import Stdlib.micromega.Lia.
Lemma nth_combine_equal__count_gap : forall (p d : list Z) k,
  length p = length d ->
  nth k (combine p d) (0,0) = (nth k p 0, nth k d 0).
Proof.
  induction p as [|a p IH]; intros [|b d] [|k] H; simpl in *;
    try discriminate; try reflexivity.
  apply IH. lia.
Qed.
Lemma pair_bounds_permutation__count_gap : forall m n v p0 d0 p d,
  ParallelConstraintArrays m p0 d0 ->
  ParallelConstraintArrays m p d ->
  Permutation (combine p0 d0) (combine p d) ->
  (forall t, 0 <= t < m ->
    ((1 <= Znth t p0 0 <= n) /\ 1 <= Znth t d0 0) /\ Znth t d0 0 <= v) ->
  forall t, 0 <= t < m ->
    ((1 <= Znth t p 0 <= n) /\ 1 <= Znth t d 0) /\ Znth t d 0 <= v.
Proof.
  intros m n v p0 d0 p d [Hp0 Hd0] [Hp Hd] Hperm Hbound t Ht.
  assert (Hlen0 : length p0 = length d0) by
    (rewrite Zlength_correct in Hp0, Hd0; lia).
  assert (Hlen : length p = length d) by
    (rewrite Zlength_correct in Hp, Hd; lia).
  assert (Hmem : In (Znth t p 0, Znth t d 0) (combine p d)).
  { unfold Znth. rewrite <- nth_combine_equal__count_gap by exact Hlen.
    apply nth_In. rewrite length_combine, <- Hlen, Nat.min_id.
    rewrite Zlength_correct in Hp. lia. }
  apply (Permutation_in _ (Permutation_sym Hperm)) in Hmem.
  apply In_nth with (d := (0,0)) in Hmem.
  destruct Hmem as [k [Hk Heq]].
  rewrite nth_combine_equal__count_gap in Heq by exact Hlen0.
  assert (Hkrange : 0 <= Z.of_nat k < m).
  { rewrite length_combine, <- Hlen0, Nat.min_id in Hk.
    rewrite Zlength_correct in Hp0. lia. }
  specialize (Hbound (Z.of_nat k) Hkrange).
  unfold Znth in Hbound. rewrite Nat2Z.id in Hbound.
  inversion Heq; subst. exact Hbound.
Qed.
Lemma assignment_end__count_gap : forall (es : list (Z * Z)) v a,
  2 <= v -> 1 <= a <= v ->
  exists x : list Z,
    length x = S (length es) /\
    Forall (fun z => 1 <= z < v + 1) x /\
    nth (length es) x 0 = a /\
    (forall k, (k < length es)%nat ->
      nth k x 0 = fst (nth k es (0,0)) ->
      nth (S k) x 0 = snd (nth k es (0,0))).
Proof.
  induction es as [|[u w] es IH]; intros v a Hv Ha.
  - exists [a]. split; [reflexivity |].
    split; [constructor; [lia | constructor] |].
    split; [reflexivity |]. intros k Hk. simpl in Hk. lia.
  - destruct (IH v a Hv Ha) as [x [Hx [Hvalid [Hlast Hstep]]]].
    destruct (Z.eq_dec u 1) as [Hu | Hu].
    + exists (2 :: x). split; [simpl; congruence |].
      split; [constructor; [lia | exact Hvalid] |].
      split; [simpl; exact Hlast |].
      intros [|k] Hk Heq; simpl in *; [lia |].
      apply Hstep; [lia | exact Heq].
    + exists (1 :: x). split; [simpl; congruence |].
      split; [constructor; [lia | exact Hvalid] |].
      split; [simpl; exact Hlast |].
      intros [|k] Hk Heq; simpl in *; [lia |].
      apply Hstep; [lia | exact Heq].
Qed.
Lemma singleton_feasible__count_gap : forall c v a es,
  1 <= c -> 2 <= v -> 1 <= a <= v ->
  Zlength es = c - 1 -> FeasibleLabels c v [c] [a] es.
Proof.
  intros c v a es Hc Hv Ha Hes.
  destruct (assignment_end__count_gap es v a Hv Ha)
    as [x [Hx [Hvalid [Hlast Hstep]]]].
  exists x. split.
  - rewrite Zlength_correct in *. lia.
  - split; [exact Hvalid |]. split.
    + intros q b Hmem. simpl in Hmem.
      destruct Hmem as [Heq | []]. inversion Heq; subst q b.
      unfold Znth. rewrite Zlength_correct in Hes.
      replace (Z.to_nat (c - 1)) with (length es) by lia.
      exact Hlast.
    + intros i Hi Heq. unfold Znth in *.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      apply Hstep; [rewrite Zlength_correct in Hes; lia | exact Heq].
Qed.
Lemma all_lists_length__count_gap : forall (A : Type) (alph : list A) k,
  Z.of_nat (length (all_lists k alph)) = Z.of_nat (length alph) ^ Z.of_nat k.
Proof.
  intros A alph k. induction k as [|k IH]; [reflexivity |].
  simpl all_lists. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  assert (Hlen : forall l : list A,
    length (flat_map (fun x => map (cons x) (all_lists k alph)) l) =
      (length l * length (all_lists k alph))%nat).
  { induction l; simpl; [reflexivity |]. rewrite length_app, length_map, IHl.
    lia. }
  rewrite Hlen, Nat2Z.inj_mul, IH. reflexivity.
Qed.
Lemma fold_one_length__count_gap : forall (A : Type) (l : list A),
  fold_right (fun _ acc => 1 + acc) 0 l = Z.of_nat (length l).
Proof.
  intros A l. induction l; [reflexivity |].
  change (1 + fold_right (fun _ acc => 1+acc) 0 l = Z.of_nat (S (length l))).
  rewrite IHl, Nat2Z.inj_succ. lia.
Qed.
Lemma sum_count_equiv__count_gap : forall (A : Type)
  (P Q : A -> Prop) (FP : Finite P) (FQ : Finite Q),
  (forall x, P x <-> Q x) ->
  @Sum.sum A P FP (fun _ => 1) = @Sum.sum A Q FQ (fun _ => 1).
Proof.
  intros A P Q FP FQ Heq. unfold Sum.sum.
  rewrite !fold_one_length__count_gap.
  f_equal. apply Permutation_length. apply NoDup_Permutation.
  - exact (@enum_nodup A P FP).
  - exact (@enum_nodup A Q FQ).
  - intro x. rewrite <- !enum_ok. apply Heq.
Qed.
Lemma Zrange_length__count_gap : forall lo hi,
  lo <= hi -> Z.of_nat (length (Zrange lo hi)) = hi - lo.
Proof.
  intros lo hi H. unfold Zrange.
  assert (Hlen : forall k a, length (Zrange_aux a k) = k).
  { induction k; intros; simpl; congruence. }
  rewrite Hlen, Z2Nat.id by lia. reflexivity.
Qed.
Lemma lost_count_singleton__count_gap : forall c v a,
  1 <= c -> 2 <= v -> 1 <= a <= v ->
  LostAssignmentCount c v [c] [a] = (v*v)^(c-1).
Proof.
  intros c v a Hc Hv Ha. unfold LostAssignmentCount.
  transitivity (@Sum.sum (list (Z*Z))
    (fun es => Zlength es = c-1 /\
      Forall (fun e : Z*Z =>
        (1 <= fst e < v+1) /\ (1 <= snd e < v+1)) es)
    (@Finite_bounded_lists (Z*Z) (c-1)
      (fun e : Z*Z => (1 <= fst e < v+1) /\ (1 <= snd e < v+1))
      (@Finite_prod Z Z (fun z => 1<=z<v+1) (fun z => 1<=z<v+1)
        (finite_Z_range 1 (v+1)) (finite_Z_range 1 (v+1))))
    (fun _ => 1)).
  - apply sum_count_equiv__count_gap. intro es. split; [tauto |].
    intros H. split; [exact H |].
    apply singleton_feasible__count_gap; try assumption. tauto.
  - change (fold_right (fun _ acc => 1 + acc) 0
      (if (c-1 <? 0) then [] else
        all_lists (Z.to_nat (c-1))
          (list_prod (Zrange 1 (v+1)) (Zrange 1 (v+1)))) = (v*v)^(c-1)).
    assert (Htest : (c-1 <? 0) = false) by (apply Z.ltb_ge; lia).
    rewrite Htest, fold_one_length__count_gap, all_lists_length__count_gap.
    rewrite length_prod, Nat2Z.inj_mul.
    rewrite !Zrange_length__count_gap by lia.
    rewrite Z2Nat.id by lia. replace (v+1-1) with v by lia.
    reflexivity.
Qed.
Lemma last_shift__count_gap : forall (ys : list Z) a w,
  last (w::ys) a = last ys w.
Proof.
  induction ys as [|y ys IH]; intros a w; [reflexivity |].
  change (last (y::ys) a = last (y::ys) w).
  rewrite (IH a y), (IH w y). reflexivity.
Qed.
Lemma feasible_endpoint_chain__count_gap : forall (es : list (Z*Z)) v a b,
  2 <= v -> 1 <= a <= v -> 1 <= b <= v ->
  Forall (fun e : Z*Z => 1 <= fst e <= v /\ 1 <= snd e <= v) es ->
  ((exists x : list Z,
    length x = S (length es) /\
    Forall (fun z => 1 <= z < v+1) x /\
    nth 0 x 0 = a /\ nth (length es) x 0 = b /\
    (forall k, (k < length es)%nat ->
      nth k x 0 = fst (nth k es (0,0)) ->
      nth (S k) x 0 = snd (nth k es (0,0)))) <->
   (es = combine (a :: map snd es) (map snd es) ->
    last (map snd es) a = b)).
Proof.
  induction es as [|[u w] es IH]; intros v a b Hv Ha Hb Hvalid.
  - simpl. split.
    + intros [x [Hlen [Hvals [Hfirst [Hlast Hstep]]]]].
      rewrite <- Hfirst. exact (fun _ => Hlast).
    + intros Hab. exists [a]. split; [reflexivity |].
      split; [constructor; [lia | constructor] |].
      split; [reflexivity |]. split; [apply Hab; reflexivity |].
      intros k Hk. simpl in Hk. lia.
  - inversion Hvalid as [|? ? Huw Hes]; subst.
    simpl in Huw.
    split.
    + intros [x [Hlen [Hvals [Hfirst [Hlast Hstep]]]]] Hchain.
      simpl in Hchain. injection Hchain as Hau Hchain.
      subst u.
      destruct x as [|x xs]; [simpl in Hlen; lia |].
      simpl in Hfirst. subst x.
      inversion_clear Hvals as [|? ? Hax Hxs].
      assert (Htail : exists ys : list Z,
        length ys = S (length es) /\
        Forall (fun z => 1 <= z < v+1) ys /\
        nth 0 ys 0 = w /\ nth (length es) ys 0 = b /\
        (forall k, (k < length es)%nat ->
          nth k ys 0 = fst (nth k es (0,0)) ->
          nth (S k) ys 0 = snd (nth k es (0,0)))).
      { exists xs. split; [simpl in Hlen; lia |].
        split; [exact Hxs |]. split.
        - specialize (Hstep 0%nat ltac:(simpl; lia) ltac:(reflexivity)).
          exact Hstep.
        - split; [exact Hlast |]. intros k Hk Heq.
          apply (Hstep (S k)); [simpl; lia | exact Heq]. }
      apply (proj1 (IH v w b Hv (proj2 Huw) Hb Hes)) in Htail.
      simpl map. rewrite last_shift__count_gap. apply Htail. exact Hchain.
    + intro Hchain. destruct (Z.eq_dec u a) as [Hua | Hua].
      * subst u.
        assert (Htailchain : es = combine (w :: map snd es) (map snd es) ->
          last (map snd es) w = b).
        { intro Heq. specialize (Hchain ltac:(simpl; f_equal; exact Heq)).
          simpl map in Hchain. rewrite last_shift__count_gap in Hchain.
          exact Hchain. }
        destruct (proj2 (IH v w b Hv (proj2 Huw) Hb Hes) Htailchain)
          as [xs [Hlen [Hvals [Hfirst [Hlast Hstep]]]]].
        exists (a::xs). split; [simpl; lia |].
        split; [constructor; [lia | exact Hvals] |].
        split; [reflexivity |]. split; [exact Hlast |].
        intros [|k] Hk Heq; simpl in *; [exact Hfirst |].
        apply Hstep; [lia | exact Heq].
      * destruct (assignment_end__count_gap es v b Hv Hb)
          as [xs [Hlen [Hvals [Hlast Hstep]]]].
        exists (a::xs). split; [simpl; lia |].
        split; [constructor; [lia | exact Hvals] |].
        split; [reflexivity |]. split; [exact Hlast |].
        intros [|k] Hk Heq; simpl in *; [congruence |].
        apply Hstep; [lia | exact Heq].
Qed.
Lemma sum_count_image__count_gap : forall (A B : Type)
  (P : A -> Prop) (Q : B -> Prop) (FP : Finite P) (FQ : Finite Q) (f : A -> B),
  (forall x, P x -> Q (f x)) ->
  (forall y, Q y -> exists x, P x /\ y = f x) ->
  (forall x y, P x -> P y -> f x = f y -> x = y) ->
  @Sum.sum A P FP (fun _ => 1) = @Sum.sum B Q FQ (fun _ => 1).
Proof.
  intros A B P Q FP FQ f Hmap Hsurj Hinj.
  unfold Sum.sum. rewrite !fold_one_length__count_gap.
  assert (Hperm : Permutation (map f (@enum A P FP)) (@enum B Q FQ)).
  { apply NoDup_Permutation.
    - apply Injective_map_NoDup_in.
      + intros x y Hx Hy Heq. apply Hinj; try assumption;
          apply (proj2 (enum_ok _)); assumption.
      + apply enum_nodup.
    - apply enum_nodup.
    - intro y. rewrite in_map_iff, <- enum_ok. split.
      + intros [x [Heq Hx]]. subst y. apply Hmap.
        apply (proj2 (enum_ok x)); exact Hx.
      + intro Hy. destruct (Hsurj y Hy) as [x [Hx Heq]].
        exists x. split; [symmetry; exact Heq |].
        apply (proj1 (enum_ok x)); exact Hx. }
  apply Permutation_length in Hperm. rewrite length_map in Hperm.
  congruence.
Qed.
Lemma map_snd_chain__count_gap : forall (ys : list Z) a,
  map snd (combine (a::ys) ys) = ys.
Proof.
  induction ys as [|y ys IH]; intro a; simpl; [reflexivity |].
  f_equal. apply IH.
Qed.
Lemma chain_length__count_gap : forall (ys : list Z) a,
  Zlength (combine (a::ys) ys) = Zlength ys.
Proof.
  intros ys a. rewrite !Zlength_correct, length_combine.
  change (Z.of_nat (Nat.min (S (length ys)) (length ys)) = Z.of_nat (length ys)).
  rewrite Nat.min_r by lia. reflexivity.
Qed.
Lemma chain_valid__count_gap : forall (ys : list Z) a v,
  1 <= a < v+1 -> Forall (fun z => 1 <= z < v+1) ys ->
  Forall (fun e : Z*Z => 1 <= fst e < v+1 /\ 1 <= snd e < v+1)
    (combine (a::ys) ys).
Proof.
  induction ys as [|y ys IH]; intros a v Ha Hys; simpl; [constructor |].
  inversion Hys; subst. constructor; [simpl; auto |].
  apply IH; assumption.
Qed.
Lemma sum_count_partition__count_gap : forall (A : Type)
  (P Q R : A -> Prop) (FP : Finite P) (FQ : Finite Q) (FR : Finite R),
  (forall x, P x <-> Q x \/ R x) ->
  (forall x, Q x -> R x -> False) ->
  @Sum.sum A P FP (fun _ => 1) =
    @Sum.sum A Q FQ (fun _ => 1) + @Sum.sum A R FR (fun _ => 1).
Proof.
  intros A P Q R FP FQ FR Hcover Hdis.
  unfold Sum.sum. rewrite !fold_one_length__count_gap.
  rewrite <- Nat2Z.inj_add. f_equal.
  rewrite <- length_app. apply Permutation_length. apply NoDup_Permutation.
  - apply enum_nodup.
  - apply NoDup_app; try apply enum_nodup.
    intros x Hx Hy. apply (Hdis x);
      apply (proj2 (enum_ok x)); assumption.
  - intro x. rewrite in_app_iff, <- !enum_ok. apply Hcover.
Qed.
Lemma filter_neq_notin__count_gap : forall (l : list Z) b,
  ~ In b l -> filter (fun z => if prop_dec (z<>b) then true else false) l = l.
Proof.
  induction l as [|z l IH]; intros b H; simpl; [reflexivity |].
  destruct (prop_dec (z<>b)) as [Hne | Hne]; [|exfalso; apply H; left; lia].
  f_equal. apply IH. intro Hin. apply H. right; exact Hin.
Qed.
Lemma filter_neq_length__count_gap : forall (l : list Z) b,
  NoDup l -> In b l ->
  Z.of_nat (length (filter (fun z => if prop_dec (z<>b) then true else false) l))
    = Z.of_nat (length l) - 1.
Proof.
  induction l as [|z l IH]; intros b Hnd Hin; [contradiction |].
  inversion Hnd as [|? ? Hnot Hnd']; subst.
  cbn [filter].
  destruct (prop_dec (z<>b)) as [Hne | Hne].
  - destruct Hin as [Heq | Hin]; [congruence |].
    change (Z.of_nat (S (length (filter (fun t => if prop_dec (t<>b) then true else false) l)))
      = Z.of_nat (S (length l))-1).
    rewrite !Nat2Z.inj_succ, (IH b Hnd' Hin). lia.
  - change (Z.of_nat (length (filter (fun t => if prop_dec (t<>b) then true else false) l)) =
      Z.of_nat (S (length l))-1).
    assert (z=b) by lia. subst z.
    rewrite filter_neq_notin__count_gap by exact Hnot.
    rewrite Nat2Z.inj_succ. lia.
Qed.
Lemma ending_word_cardinality__count_gap : forall L v a b
  (F : Finite (fun ys : list Z =>
    (Zlength ys = L /\ Forall (fun z => 1<=z<v+1) ys) /\ last ys a <> b)),
  1 <= L -> 2 <= v -> 1 <= b <= v ->
  @Sum.sum (list Z)
    (fun ys => (Zlength ys=L /\ Forall (fun z => 1<=z<v+1) ys) /\ last ys a<>b)
    F (fun _ => 1) = (v-1)*v^(L-1).
Proof.
  intros L v a b F HL Hv Hb.
  transitivity (@Sum.sum ((list Z)*Z)
    (fun yz =>
      (Zlength (fst yz)=L-1 /\ Forall (fun z => 1<=z<v+1) (fst yz)) /\
      (1<=snd yz<v+1 /\ snd yz<>b))
    (@Finite_prod (list Z) Z
      (fun ys => Zlength ys=L-1 /\ Forall (fun z => 1<=z<v+1) ys)
      (fun z => 1<=z<v+1 /\ z<>b)
      (@Finite_bounded_lists Z (L-1) (fun z => 1<=z<v+1)
        (finite_Z_range 1 (v+1)))
      (finite_Z_range' 1 (v+1) (fun z => z<>b)))
    (fun _ => 1)).
  - symmetry. apply sum_count_image__count_gap with
      (f := fun yz : (list Z)*Z => fst yz ++ [snd yz]).
    + intros [ys z] [[Hlen Hvals] [Hz Hne]]. simpl in *.
      split; [split; [rewrite Zlength_app, Zlength_cons, Zlength_nil; lia |
        apply Forall_app; split; [exact Hvals | constructor; [exact Hz | constructor]]] |].
      rewrite last_last. exact Hne.
    + intros ys [[Hlen Hvals] Hne].
      assert (Hnon : ys<>[]) by (intro Heq; subst ys; rewrite Zlength_nil in Hlen; lia).
      destruct (exists_last Hnon) as [zs [z Heq]]. subst ys.
      exists (zs,z). simpl. split; [|reflexivity].
      apply Forall_app in Hvals as [Hzs Hz]. inversion_clear Hz as [|? ? Hzin Hnil].
      rewrite last_last in Hne.
      split; [split; [rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen; lia | exact Hzs] |].
      split; assumption.
    + intros [xs x] [ys y] Hx Hy Heq. simpl in Heq.
      apply app_inj_tail in Heq as [Heq1 Heq2]. subst. reflexivity.
  - change (fold_right (fun _ acc => 1+acc) 0
      (list_prod
        (if (L-1 <? 0) then [] else all_lists (Z.to_nat (L-1)) (Zrange 1 (v+1)))
        (filter (fun z => if prop_dec (z<>b) then true else false) (Zrange 1 (v+1)))) = (v-1)*v^(L-1)).
    assert (Htest : (L-1 <? 0)=false) by (apply Z.ltb_ge; lia).
    rewrite Htest, fold_one_length__count_gap, length_prod, Nat2Z.inj_mul.
    rewrite all_lists_length__count_gap, Zrange_length__count_gap by lia.
    rewrite filter_neq_length__count_gap; [| apply NoDup_Zrange | apply In_Zrange; lia].
    rewrite Zrange_length__count_gap by lia.
    rewrite Z2Nat.id by lia. replace (v+1-1) with v by lia. ring.
Qed.
Lemma bad_chain_cardinality__count_gap : forall L v a b
  (F : Finite (fun es : list (Z*Z) =>
    (Zlength es=L /\
      Forall (fun e => 1<=fst e<v+1 /\ 1<=snd e<v+1) es) /\
    (es = combine (a::map snd es) (map snd es) /\ last (map snd es) a<>b))),
  1 <= L -> 2 <= v -> 1 <= a <= v -> 1 <= b <= v ->
  @Sum.sum (list (Z*Z))
    (fun es =>
      (Zlength es=L /\ Forall (fun e => 1<=fst e<v+1 /\ 1<=snd e<v+1) es) /\
      (es = combine (a::map snd es) (map snd es) /\ last (map snd es) a<>b))
    F (fun _ => 1) = (v-1)*v^(L-1).
Proof.
  intros L v a b F HL Hv Ha Hb.
  transitivity (@Sum.sum (list Z)
    (fun ys => (Zlength ys=L /\ Forall (fun z => 1<=z<v+1) ys) /\ last ys a<>b)
    (@Finite_subset (list Z)
      (fun ys => Zlength ys=L /\ Forall (fun z => 1<=z<v+1) ys)
      (fun ys => last ys a<>b)
      (@Finite_bounded_lists Z L (fun z => 1<=z<v+1) (finite_Z_range 1 (v+1))))
    (fun _ => 1)).
  - symmetry. apply sum_count_image__count_gap with
      (f := fun ys : list Z => combine (a::ys) ys).
    + intros ys [[Hlen Hvals] Hne]. split.
      * split; [rewrite chain_length__count_gap; exact Hlen |].
        apply chain_valid__count_gap; [lia | exact Hvals].
      * rewrite map_snd_chain__count_gap. split; [reflexivity | exact Hne].
    + intros es [[Hlen Hvals] [Hchain Hne]].
      exists (map snd es). split; [|exact Hchain].
      split; [split | exact Hne].
      * rewrite Zlength_correct, length_map, <- Zlength_correct. exact Hlen.
      * rewrite Forall_map. eapply Forall_impl; [|exact Hvals].
        intros [u w] H. simpl in *. tauto.
    + intros ys zs Hy Hz Heq.
      apply (f_equal (map snd)) in Heq.
      rewrite !map_snd_chain__count_gap in Heq. exact Heq.
  - apply ending_word_cardinality__count_gap; assumption.
Qed.
Lemma endpoints_feasible_iff__count_gap : forall L v a b es,
  0 <= L -> 2 <= v -> 1 <= a <= v -> 1 <= b <= v ->
  Zlength es=L ->
  Forall (fun e : Z*Z => 1<=fst e<v+1 /\ 1<=snd e<v+1) es ->
  (FeasibleLabels (L+1) v [1;L+1] [a;b] es <->
    (es=combine (a::map snd es) (map snd es) -> last (map snd es) a=b)).
Proof.
  intros L v a b es HL Hv Ha Hb Hlen Hes.
  assert (Hes' : Forall (fun e : Z*Z => 1<=fst e<=v /\ 1<=snd e<=v) es).
  { eapply Forall_impl; [|exact Hes]. intros [u w] H. simpl in *. lia. }
  rewrite <- (feasible_endpoint_chain__count_gap es v a b Hv Ha Hb Hes').
  unfold FeasibleLabels. split.
  - intros [x [Hx [Hvalid [Hpin Hstep]]]]. exists x.
    split; [rewrite Zlength_correct in Hx, Hlen; lia |].
    split; [exact Hvalid |]. split.
    + specialize (Hpin 1 a ltac:(simpl; auto)). exact Hpin.
    + split.
      * specialize (Hpin (L+1) b ltac:(simpl; auto)).
        unfold Znth in Hpin. rewrite Zlength_correct in Hlen.
        replace (Z.to_nat (L+1-1)) with (length es) in Hpin by lia.
        exact Hpin.
      * intros k Hk Heq.
        specialize (Hstep (Z.of_nat k)). unfold Znth in Hstep.
        rewrite Nat2Z.id in Hstep.
        replace (Z.to_nat (Z.of_nat k+1)) with (S k) in Hstep by lia.
        apply Hstep; [rewrite Zlength_correct in Hlen; lia | exact Heq].
  - intros [x [Hx [Hvalid [Hfirst [Hlast Hstep]]]]]. exists x.
    split; [rewrite Zlength_correct in Hlen |- *; lia |].
    split; [exact Hvalid |]. split.
    + intros c d Hmem. simpl in Hmem.
      destruct Hmem as [Heq | [Heq | []]]; inversion Heq; subst c d.
      * exact Hfirst.
      * unfold Znth. replace (Z.to_nat (L+1-1)) with (length es)
          by (rewrite Zlength_correct in Hlen; lia). exact Hlast.
    + intros i Hi Heq. unfold Znth in *.
      replace (Z.to_nat (i+1)) with (S (Z.to_nat i)) by lia.
      apply Hstep; [rewrite Zlength_correct in Hlen; lia | exact Heq].
Qed.
Lemma full_edge_cardinality__count_gap : forall L v
  (F : Finite (fun es : list (Z*Z) =>
    Zlength es=L /\ Forall (fun e => 1<=fst e<v+1 /\ 1<=snd e<v+1) es)),
  0 <= L -> 2 <= v ->
  @Sum.sum (list (Z*Z))
    (fun es => Zlength es=L /\ Forall (fun e => 1<=fst e<v+1 /\ 1<=snd e<v+1) es)
    F (fun _ => 1) = (v*v)^L.
Proof.
  intros L v F HL Hv.
  transitivity (LostAssignmentCount (L+1) v [L+1] [1]).
  - unfold LostAssignmentCount. replace (L+1-1) with L by lia.
    apply sum_count_equiv__count_gap. intros es. split; [|tauto].
    intro H. split; [exact H |].
    apply singleton_feasible__count_gap; lia.
  - rewrite lost_count_singleton__count_gap by lia.
    replace (L+1-1) with L by lia. reflexivity.
Qed.
Lemma endpoint_cardinality__count_gap : forall L v a b,
  1 <= L -> 2 <= v -> 1 <= a <= v -> 1 <= b <= v ->
  LostAssignmentCount (L+1) v [1;L+1] [a;b] =
    (v*v)^L - (v-1)*v^(L-1).
Proof.
  intros L v a b HL Hv Ha Hb.
  unfold LostAssignmentCount. replace (L+1-1) with L by lia.
  pose (U := fun es : list (Z*Z) =>
    Zlength es=L /\ Forall (fun e => 1<=fst e<v+1 /\ 1<=snd e<v+1) es).
  pose (B := fun es : list (Z*Z) =>
    es=combine (a::map snd es) (map snd es) /\ last (map snd es) a<>b).
  pose (FU := @Finite_bounded_lists (Z*Z) L
    (fun e : Z*Z => 1<=fst e<v+1 /\ 1<=snd e<v+1)
    (@Finite_prod Z Z (fun z => 1<=z<v+1) (fun z => 1<=z<v+1)
      (finite_Z_range 1 (v+1)) (finite_Z_range 1 (v+1)))).
  pose (FB := @Finite_subset (list (Z*Z)) U B FU).
  assert (Hpartition : @Sum.sum _ U FU (fun _ => 1) =
      @Sum.sum _ (fun es => U es /\ FeasibleLabels (L+1) v [1;L+1] [a;b] es)
        (@Finite_subset _ U (FeasibleLabels (L+1) v [1;L+1] [a;b]) FU) (fun _ => 1) +
      @Sum.sum _ (fun es => U es /\ B es) FB (fun _ => 1)).
  { apply sum_count_partition__count_gap.
    - intro es. unfold U, B. split.
      + intros [Hlen Hvalid].
        destruct (prop_dec (es=combine (a::map snd es) (map snd es))) as [Hchain | Hchain].
        * destruct (Z.eq_dec (last (map snd es) a) b) as [Heq | Hne].
          -- left. split; [auto |].
             apply (proj2 (endpoints_feasible_iff__count_gap L v a b es ltac:(lia)
               Hv Ha Hb Hlen Hvalid)). auto.
          -- right. auto.
        * left. split; [auto |].
          apply (proj2 (endpoints_feasible_iff__count_gap L v a b es ltac:(lia)
            Hv Ha Hb Hlen Hvalid)). intro Heq. contradiction.
      + tauto.
    - intros es [[Hlen Hvalid] Hfeas] [_ [Hchain Hne]].
      apply Hne. apply (proj1 (endpoints_feasible_iff__count_gap L v a b es ltac:(lia)
        Hv Ha Hb Hlen Hvalid) Hfeas Hchain). }
  pose proof (full_edge_cardinality__count_gap L v FU ltac:(lia) Hv) as Hfull.
  pose proof (bad_chain_cardinality__count_gap L v a b FB HL Hv Ha Hb) as Hbad.
  unfold U, B, FU, FB in *. lia.
Qed.
Lemma Forall_sublist__count_gap : forall (A : Type) (P : A -> Prop) l lo hi,
  Forall P l -> Forall P (sublist lo hi l).
Proof.
  intros A P l lo hi H. unfold sublist.
  rewrite <- (firstn_skipn (Z.to_nat hi) l) in H.
  apply Forall_app in H as [H _].
  rewrite <- (firstn_skipn (Z.to_nat lo) (firstn (Z.to_nat hi) l)) in H.
  apply Forall_app in H. tauto.
Qed.
Lemma glue_left_Znth__count_gap : forall lx rx c j,
  1 <= c -> Zlength lx=c -> Znth (c-1) lx 0=Znth 0 rx 0 ->
  0 <= j < c ->
  Znth j (sublist 0 (c-1) lx ++ rx) 0 = Znth j lx 0.
Proof.
  intros lx rx c j Hc Hlen Hcommon Hj.
  assert (Hpre : Zlength (sublist 0 (c-1) lx)=c-1)
    by (rewrite Zlength_sublist0; lia).
  destruct (Z_lt_ge_dec j (c-1)).
  - rewrite app_Znth1 by lia. rewrite Znth_sublist0 by lia. reflexivity.
  - assert (j=c-1) by lia. subst j.
    rewrite app_Znth2 by lia. rewrite Hpre.
    replace (c-1-(c-1)) with 0 by lia. symmetry; exact Hcommon.
Qed.
Lemma glue_right_Znth__count_gap : forall lx rx c j,
  1 <= c -> Zlength lx=c -> 0 <= j ->
  Znth (j+c-1) (sublist 0 (c-1) lx ++ rx) 0 = Znth j rx 0.
Proof.
  intros lx rx c j Hc Hlen Hj.
  assert (Hpre : Zlength (sublist 0 (c-1) lx)=c-1)
    by (rewrite Zlength_sublist0; lia).
  rewrite app_Znth2 by lia. rewrite Hpre.
  replace (j+c-1-(c-1)) with j by lia. reflexivity.
Qed.
Lemma feasible_labels_glue__count_gap : forall c q v p d a b el er,
  1<=c -> c<q -> Zlength p=Zlength d ->
  (forall s z, In (s,z) (combine p d) -> 1<=s<=c) ->
  In (c,a) (combine p d) ->
  Zlength el=c-1 -> Zlength er=q-c ->
  (FeasibleLabels q v (p++[q]) (d++[b]) (el++er) <->
    FeasibleLabels c v p d el /\
    FeasibleLabels (q-c+1) v [1;q-c+1] [a;b] er).
Proof.
  intros c q v p d a b el er Hc Hcq Hpd Hbounds Hpin Hel Her.
  assert (Hnatpd : length p=length d) by (rewrite !Zlength_correct in Hpd; lia).
  split.
  - intros [x [Hx [Hvals [Hconstraints Hsteps]]]]. split.
    + exists (sublist 0 c x). split; [rewrite Zlength_sublist0; lia |].
      split; [apply Forall_sublist__count_gap; exact Hvals |]. split.
      * intros s z Hsz. rewrite Znth_sublist0 by (specialize (Hbounds s z Hsz); lia).
        apply Hconstraints. rewrite combine_app by exact Hnatpd.
        apply in_or_app; left; exact Hsz.
      * intros i Hi Heq. rewrite Znth_sublist0 in Heq by lia.
        rewrite Znth_sublist0 by lia.
        specialize (Hsteps i ltac:(lia)).
        rewrite app_Znth1 in Hsteps by lia. apply Hsteps. exact Heq.
    + exists (sublist (c-1) q x). split; [rewrite Zlength_sublist; lia |].
      split; [apply Forall_sublist__count_gap; exact Hvals |]. split.
      * intros s z Hsz. simpl in Hsz.
        destruct Hsz as [Heq | [Heq | []]]; inversion Heq; subst s z.
        -- rewrite Znth_sublist by lia. replace (1-1+(c-1)) with (c-1) by lia.
           apply Hconstraints. rewrite combine_app by exact Hnatpd.
           apply in_or_app; left; exact Hpin.
        -- rewrite Znth_sublist by lia.
           replace (q-c+1-1+(c-1)) with (q-1) by lia.
           apply Hconstraints. rewrite combine_app by exact Hnatpd.
           apply in_or_app; right. simpl; auto.
      * intros i Hi Heq. rewrite Znth_sublist in Heq by lia.
        rewrite Znth_sublist by lia.
        pose proof (Hsteps (i+c-1) ltac:(lia)) as H.
        rewrite app_Znth2 in H by lia. rewrite Hel in H.
        replace (i+c-1-(c-1)) with i in H by lia.
        replace (i+(c-1)) with (i+c-1) in Heq by lia.
        replace (i+1+(c-1)) with (i+c-1+1) by lia.
        apply H. exact Heq.
  - intros [[lx [Hlx [Hlv [Hlp Hls]]]] [rx [Hrx [Hrv [Hrp Hrs]]]]].
    assert (Hcommon : Znth (c-1) lx 0=Znth 0 rx 0).
    { transitivity a.
      - apply Hlp; exact Hpin.
      - symmetry. apply (Hrp 1 a). simpl; auto. }
    exists (sublist 0 (c-1) lx ++ rx). split.
    + rewrite Zlength_app, Zlength_sublist0 by lia. lia.
    + split.
      * apply Forall_app. split; [apply Forall_sublist__count_gap; exact Hlv |exact Hrv].
      * split.
        -- intros s z Hsz. rewrite combine_app in Hsz by exact Hnatpd.
           apply in_app_or in Hsz as [Hsz | Hsz].
           ++ rewrite glue_left_Znth__count_gap by (try assumption; specialize (Hbounds s z Hsz); lia).
              apply Hlp. exact Hsz.
           ++ simpl in Hsz. destruct Hsz as [Heq | []]. inversion Heq; subst s z.
              replace (q-1) with ((q-c+1-1)+c-1) by lia.
              rewrite glue_right_Znth__count_gap by lia.
              apply Hrp. simpl; auto.
        -- intros i Hi Heq. destruct (Z_lt_ge_dec i (c-1)).
           ++ rewrite glue_left_Znth__count_gap in Heq by lia.
              rewrite glue_left_Znth__count_gap by lia.
              specialize (Hls i ltac:(lia)).
              rewrite app_Znth1 in Heq |- * by lia. apply Hls. exact Heq.
           ++ assert (Hread : Znth i (sublist 0 (c-1) lx ++ rx) 0 = Znth (i-c+1) rx 0).
              { replace i with ((i-c+1)+c-1) at 1 by lia.
                rewrite glue_right_Znth__count_gap by lia. reflexivity. }
              rewrite Hread in Heq.
              replace (i+1) with ((i-c+2)+c-1) by lia.
              rewrite glue_right_Znth__count_gap by lia.
              rewrite app_Znth2 in Heq |- * by lia. rewrite Hel in Heq |- *.
              replace (i-(c-1)) with (i-c+1) in Heq |- * by lia.
              replace (i-c+2) with ((i-c+1)+1) by lia.
              apply Hrs; [lia |exact Heq].
Qed.
Lemma app_equal_length_injective__count_gap : forall (A : Type) (x y z w : list A),
  length x=length z -> x++y=z++w -> x=z /\ y=w.
Proof.
  intros A x. induction x as [|a x IH]; intros y [|b z] w Hlen Heq;
    simpl in *; try discriminate.
  - auto.
  - injection Heq as Hab Htail. subst b.
    destruct (IH y z w ltac:(lia) Htail) as [Heq1 Heq2]. subst. auto.
Qed.
Lemma sum_count_product__count_gap : forall (A B : Type)
  (P : A -> Prop) (Q : B -> Prop) (FP : Finite P) (FQ : Finite Q),
  @Sum.sum (A*B) (fun xy => P (fst xy) /\ Q (snd xy))
    (@Finite_prod A B P Q FP FQ) (fun _ => 1) =
  @Sum.sum A P FP (fun _ => 1) * @Sum.sum B Q FQ (fun _ => 1).
Proof.
  intros A B P Q FP FQ. unfold Sum.sum.
  rewrite !fold_one_length__count_gap.
  change (Z.of_nat (length (list_prod (@enum A P FP) (@enum B Q FQ))) =
    Z.of_nat (length (@enum A P FP)) * Z.of_nat (length (@enum B Q FQ))).
  rewrite length_prod, Nat2Z.inj_mul. reflexivity.
Qed.
Lemma lost_count_extend_strict__count_gap : forall c q v p d a b,
  1<=c -> c<q -> 2<=v -> 1<=a<=v -> 1<=b<=v ->
  Zlength p=Zlength d ->
  (forall s z, In (s,z) (combine p d) -> 1<=s<=c) ->
  In (c,a) (combine p d) ->
  LostAssignmentCount q v (p++[q]) (d++[b]) =
    LostAssignmentCount c v p d * ((v*v)^(q-c)-(v-1)*v^(q-c-1)).
Proof.
  intros c q v p d a b Hc Hcq Hv Ha Hb Hpd Hbounds Hpin.
  rewrite <- (endpoint_cardinality__count_gap (q-c) v a b ltac:(lia) Hv Ha Hb).
  unfold LostAssignmentCount.
  replace (q-c+1-1) with (q-c) by lia.
  set (Alpha := fun e : Z*Z => 1<=fst e<v+1 /\ 1<=snd e<v+1).
  set (FA := @Finite_prod Z Z (fun z => 1<=z<v+1) (fun z => 1<=z<v+1)
    (finite_Z_range 1 (v+1)) (finite_Z_range 1 (v+1))).
  set (PL := fun es : list (Z*Z) =>
    (Zlength es=c-1 /\ Forall Alpha es) /\ FeasibleLabels c v p d es).
  set (PR := fun es : list (Z*Z) =>
    (Zlength es=q-c /\ Forall Alpha es) /\
      FeasibleLabels (q-c+1) v [1;q-c+1] [a;b] es).
  set (FP := @Finite_subset _ (fun es => Zlength es=c-1 /\ Forall Alpha es)
    (FeasibleLabels c v p d) (@Finite_bounded_lists _ (c-1) Alpha FA)).
  set (FR := @Finite_subset _ (fun es => Zlength es=q-c /\ Forall Alpha es)
    (FeasibleLabels (q-c+1) v [1;q-c+1] [a;b])
    (@Finite_bounded_lists _ (q-c) Alpha FA)).
  change (@Sum.sum _
    (fun es => (Zlength es=q-1 /\ Forall Alpha es) /\
      FeasibleLabels q v (p++[q]) (d++[b]) es)
    (@Finite_subset _ (fun es => Zlength es=q-1 /\ Forall Alpha es)
      (FeasibleLabels q v (p++[q]) (d++[b]))
      (@Finite_bounded_lists _ (q-1) Alpha FA))
    (fun _ => 1) = @Sum.sum _ PL FP (fun _ => 1) * @Sum.sum _ PR FR (fun _ => 1)).
  rewrite <- sum_count_product__count_gap.
  symmetry. apply sum_count_image__count_gap with
    (f := fun xy : list (Z*Z) * list (Z*Z) => fst xy ++ snd xy).
  - intros [el er] [[[Hel Hal] Hfl] [[Her Har] Hfr]].
    split; [split; [rewrite Zlength_app; lia |apply Forall_app; auto] |].
    apply (proj2 (feasible_labels_glue__count_gap c q v p d a b el er
      Hc Hcq Hpd Hbounds Hpin Hel Her)). auto.
  - intros es [[Hlen Hvals] Hfeas].
    set (el := sublist 0 (c-1) es).
    set (er := sublist (c-1) (q-1) es).
    assert (Hel : Zlength el=c-1) by
      (unfold el; rewrite Zlength_sublist0; lia).
    assert (Her : Zlength er=q-c) by
      (unfold er; rewrite Zlength_sublist; lia).
    assert (Heq : es=el++er).
    { unfold el, er. rewrite <- sublist_split by lia.
      symmetry. apply sublist_self. lia. }
    exists (el,er). split; [|exact Heq].
    rewrite Heq in Hfeas.
    apply (proj1 (feasible_labels_glue__count_gap c q v p d a b el er
      Hc Hcq Hpd Hbounds Hpin Hel Her)) in Hfeas as [Hfl Hfr].
    split.
    + split; [split; [exact Hel | unfold el; apply Forall_sublist__count_gap; exact Hvals] | exact Hfl].
    + split; [split; [exact Her | unfold er; apply Forall_sublist__count_gap; exact Hvals] | exact Hfr].
  - intros [el er] [el' er'] [[[Hel _] _] _] [[[Hel' _] _] _] Heq.
    change (Zlength el=c-1) in Hel.
    change (Zlength el'=c-1) in Hel'.
    assert (Hlength : length el=length el').
    { rewrite Zlength_correct in Hel, Hel'. lia. }
    simpl in Heq.
    destruct (@app_equal_length_injective__count_gap (Z*Z) el er el' er' Hlength Heq)
      as [Heq1 Heq2]. subst el' er'. reflexivity.
Qed.
Lemma increasing_Znth__count_gap : forall p i j,
  increasing p -> 0<=i<=j -> j<Zlength p -> Znth i p 0 <= Znth j p 0.
Proof.
  intros p i j Hinc Hij Hj. unfold Znth.
  assert (Hnat : forall (l : list Z) x y,
    increasing l -> (x<=y<length l)%nat -> nth x l 0<=nth y l 0).
  { induction l as [|a l IH]; intros [|x] [|y] H Hxy; simpl in *; try lia.
    - unfold increasing in H.
      eapply increasing_aux_head_le_all_In; [exact H |].
      apply nth_In. lia.
    - apply IH; [apply (increasing_aux_tail_increasing l a); exact H |lia]. }
  apply Hnat; [exact Hinc |rewrite Zlength_correct in Hj; lia].
Qed.
Lemma prefix_pair_index__count_gap : forall p d i s z,
  Zlength p=Zlength d -> 0<=i<=Zlength p ->
  In (s,z) (combine (sublist 0 i p) (sublist 0 i d)) ->
  exists t, 0<=t<i /\ s=Znth t p 0 /\ z=Znth t d 0.
Proof.
  intros p d i s z Hpd Hi Hmem.
  assert (Hp : Zlength (sublist 0 i p)=i) by (rewrite Zlength_sublist0; lia).
  assert (Hd : Zlength (sublist 0 i d)=i) by (rewrite Zlength_sublist0; lia).
  apply In_nth with (d:=(0,0)) in Hmem as [k [Hk Heq]].
  assert (Hnat : length (sublist 0 i p)=length (sublist 0 i d))
    by (rewrite Zlength_correct in Hp, Hd; lia).
  rewrite length_combine, <- Hnat, Nat.min_id in Hk.
  rewrite nth_combine_equal__count_gap in Heq by exact Hnat.
  exists (Z.of_nat k). split; [rewrite Zlength_correct in Hp; lia |].
  pose proof (Znth_sublist0 0 (Z.of_nat k) i p ltac:(rewrite Zlength_correct in Hp; lia)) as Hreadp.
  pose proof (Znth_sublist0 0 (Z.of_nat k) i d ltac:(rewrite Zlength_correct in Hp; lia)) as Hreadd.
  unfold Znth in Hreadp, Hreadd |- *.
  rewrite Nat2Z.id in Hreadp, Hreadd |- *.
  rewrite Hreadp, Hreadd in Heq.
  inversion Heq; subst. auto.
Qed.
Lemma prefix_last_pair__count_gap : forall p d i,
  Zlength p=Zlength d -> 1<=i<=Zlength p ->
  In (Znth (i-1) p 0, Znth (i-1) d 0)
    (combine (sublist 0 i p) (sublist 0 i d)).
Proof.
  intros p d i Hpd Hi.
  assert (Hp : Zlength (sublist 0 i p)=i) by (rewrite Zlength_sublist0; lia).
  assert (Hd : Zlength (sublist 0 i d)=i) by (rewrite Zlength_sublist0; lia).
  assert (Hnat : length (sublist 0 i p)=length (sublist 0 i d))
    by (rewrite Zlength_correct in Hp, Hd; lia).
  rewrite <- (Znth_sublist0 0 (i-1) i p) by lia.
  rewrite <- (Znth_sublist0 0 (i-1) i d) by lia.
  unfold Znth. rewrite <- nth_combine_equal__count_gap by exact Hnat.
  apply nth_In. rewrite length_combine, <- Hnat, Nat.min_id.
  rewrite Zlength_correct in Hp. lia.
Qed.
Lemma prefix_extend__count_gap : forall (p : list Z) i,
  0<=i<Zlength p -> sublist 0 (i+1) p=sublist 0 i p++[Znth i p 0].
Proof.
  intros p i Hi. rewrite (sublist_split 0 (i+1) i p) by lia.
  rewrite (sublist_single 0 i p) by lia. reflexivity.
Qed.
Lemma UnaryConsistent_fresh__count_gap : forall p d q b c,
  Zlength p=Zlength d -> UnaryConsistent p d -> c<q ->
  (forall s z, In (s,z) (combine p d) -> s<=c) ->
  UnaryConsistent (p++[q]) (d++[b]).
Proof.
  intros p d q b c Hpd Hcons Hcq Hbounds.
  unfold UnaryConsistent. rewrite combine_app by (rewrite !Zlength_correct in Hpd; lia).
  intros s z w Hz Hw. apply in_app_or in Hz as [Hz|Hz]; apply in_app_or in Hw as [Hw|Hw].
  - apply (Hcons s z w Hz Hw).
  - simpl in Hw. destruct Hw as [Heq|[]]. inversion Heq; subst s w.
    specialize (Hbounds q z Hz). lia.
  - simpl in Hz. destruct Hz as [Heq|[]]. inversion Heq; subst s z.
    specialize (Hbounds q w Hw). lia.
  - simpl in *. destruct Hz as [Hz|[]]; destruct Hw as [Hw|[]]. congruence.
Qed.
Lemma modular_count_step__count_gap : forall P A B v M,
  M<>0 ->
  ((P mod M) * (((A mod M - ((v-1)*(B mod M)) mod M)+M) mod M)) mod M =
    (P*(A-(v-1)*B)) mod M.
Proof.
  intros P A B v M HM.
  assert (Hinner : ((A mod M - ((v-1)*(B mod M)) mod M)+M) mod M =
      (A-(v-1)*B) mod M).
  { rewrite Z.mul_mod_idemp_r by exact HM.
    rewrite Z.add_mod by exact HM.
    rewrite Z.mod_same by exact HM.
    rewrite Z.add_0_r, Z.mod_mod by exact HM.
    rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r. reflexivity. }
  rewrite Hinner, Z.mul_mod_idemp_l, Z.mul_mod_idemp_r by exact HM.
  reflexivity.
Qed.
Lemma prefix_data__count_gap : forall m n v p d i previous a,
  ParallelConstraintArrays m p d -> increasing p -> 1<=i<m ->
  previous=Znth (i-1) p 0 -> a=Znth (i-1) d 0 ->
  Znth i p 0-previous<>0 ->
  (forall t, 0<=t<m -> ((1<=Znth t p 0<=n) /\ 1<=Znth t d 0) /\ Znth t d 0<=v) ->
  previous<Znth i p 0 /\
  Zlength (sublist 0 i p)=Zlength (sublist 0 i d) /\
  (forall s z, In (s,z) (combine (sublist 0 i p) (sublist 0 i d)) -> 1<=s<=previous) /\
  In (previous,a) (combine (sublist 0 i p) (sublist 0 i d)).
Proof.
  intros m n v p d i previous a [Hp Hd] Hinc Hi Hprev Ha Hnz Hbounds.
  assert (Hpd : Zlength p=Zlength d) by lia.
  split.
  - pose proof (increasing_Znth__count_gap p (i-1) i Hinc ltac:(lia) ltac:(lia)). lia.
  - split.
    + rewrite !Zlength_sublist0; lia.
    + split.
      * intros s z Hsz.
        destruct (prefix_pair_index__count_gap p d i s z Hpd ltac:(lia) Hsz)
          as [t [Ht [Hs Hz]]].
        pose proof (Hbounds t ltac:(lia)) as Hb.
        pose proof (increasing_Znth__count_gap p t (i-1) Hinc ltac:(lia) ltac:(lia)) as Hle.
        subst s. lia.
      * rewrite Hprev, Ha. apply prefix_last_pair__count_gap; assumption || lia.
Qed.
Lemma lost_count_nonneg__count_gap : forall n v p d,
  0 <= LostAssignmentCount n v p d.
Proof.
  intros n v p d. unfold LostAssignmentCount.
  apply Sum.sum_nonneg. intros es H. lia.
Qed.
Lemma rem_count_step_bounds__count_gap : forall ans r s v M,
  0<M -> 1<=v -> 0<=ans -> 0<=r<M -> 0<=s ->
  0 <= Z.rem (ans * Z.rem (r-Z.rem ((v-1)*s) M+M) M) M < M.
Proof.
  intros ans r s v M HM Hv Hans Hr Hs.
  pose proof (Z.rem_bound_pos ((v-1)*s) M ltac:(nia) HM) as Hprod.
  pose proof (Z.rem_bound_pos (r-Z.rem ((v-1)*s) M+M) M ltac:(lia) HM) as Hinner.
  apply Z.rem_bound_pos; nia.
Qed.
Lemma feasible_permutation__count_finish : forall n v p d p' d' edges,
  Permutation (combine p d) (combine p' d') ->
  (FeasibleLabels n v p d edges <-> FeasibleLabels n v p' d' edges).
Proof.
  intros n v p d p' d' edges Hperm.
  unfold FeasibleLabels. split;
    intros [x [Hx [Ha [Hu He]]]]; exists x; repeat split; try assumption.
  - intros c a Hin. apply Hu. eapply Permutation_in; [apply Permutation_sym; exact Hperm|exact Hin].
  - intros c a Hin. apply Hu. eapply Permutation_in; [exact Hperm|exact Hin].
Qed.
Lemma sum_one_length__count_finish : forall A (P : A -> Prop) (F : Finite P),
  @Sum.sum A P F (fun _ => 1) = Z.of_nat (length (@enum A P F)).
Proof.
  intros A P F. unfold Sum.sum.
  generalize (@enum A P F). intro xs. induction xs as [|a xs IH].
  - reflexivity.
  - change (1 + fold_right (fun (_ : A) acc => 1 + acc) 0 xs = Z.of_nat (S (length xs))).
    rewrite Nat2Z.inj_succ. lia.
Qed.
Lemma count_enum__count_finish : forall A (P : A -> Prop) (F : Finite P) (l : list A),
  NoDup l -> (forall x, P x <-> In x l) ->
  @Sum.sum A P F (fun _ => 1) = Z.of_nat (length l).
Proof.
  intros A P F l Hnd Hmem. rewrite sum_one_length__count_finish.
  f_equal. apply Permutation_length. apply NoDup_Permutation.
  - apply enum_nodup.
  - exact Hnd.
  - intro x. rewrite <- enum_ok. apply Hmem.
Qed.
Lemma lost_count_permutation__count_finish : forall n v p d p' d',
  Permutation (combine p d) (combine p' d') ->
  LostAssignmentCount n v p d = LostAssignmentCount n v p' d'.
Proof.
  intros n v p d p' d' Hp. unfold LostAssignmentCount.
  rewrite !sum_one_length__count_finish. f_equal. apply Permutation_length.
  apply NoDup_Permutation; try apply enum_nodup.
  intro e. rewrite <- !enum_ok.
  rewrite (feasible_permutation__count_finish n v p d p' d' e Hp).
  reflexivity.
Qed.
Lemma feasible_snoc__count_finish : forall n v p d es a b,
  1 <= n -> 1 <= v -> Zlength es = n-1 ->
  1 <= a <= v -> 1 <= b <= v ->
  (forall c z, In (c,z) (combine p d) -> 1 <= c <= n) ->
  (FeasibleLabels (n+1) v p d (es ++ [(a,b)]) <->
   FeasibleLabels n v p d es).
Proof.
  intros n v p d es a b Hn Hv Hes Ha Hb Hp. split.
  - intros [x [Hx [Halpha [Hun Himp]]]].
    exists (sublist 0 n x). repeat split.
    + rewrite Zlength_sublist by lia. lia.
    + unfold sublist. simpl.
      clear Hx Hun Himp.
      generalize (Z.to_nat n). intros k.
      revert k. induction Halpha; intros k; destruct k; simpl; constructor; auto.
    + intros c z Hin. rewrite Znth_sublist by (specialize (Hp c z Hin); lia).
      replace (c-1+0) with (c-1) by lia. apply Hun. exact Hin.
    + intros j Hj Heq. rewrite !Znth_sublist in * by lia.
      replace (j+0) with j in * by lia.
      replace (j+1+0) with (j+1) by lia.
      pose proof (Himp j ltac:(lia)) as Hstep.
      rewrite app_Znth1 in Hstep by lia. apply Hstep. exact Heq.
  - intros [x [Hx [Halpha [Hun Himp]]]].
    set (z := if Z.eq_dec (Znth (n-1) x 0) a then b else 1).
    assert (Hz : 1 <= z < v+1).
    { unfold z. destruct (Z.eq_dec (Znth (n-1) x 0) a); lia. }
    exists (x ++ [z]). repeat split.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + apply Forall_app. split; [exact Halpha|]. constructor; [exact Hz|constructor].
    + intros c u Hin. rewrite app_Znth1 by (specialize (Hp c u Hin); lia).
      apply Hun. exact Hin.
    + intros j Hj Heq. destruct (Z_lt_dec j (n-1)).
      * rewrite !app_Znth1 in * by lia. apply (Himp j ltac:(lia)). exact Heq.
      * assert (j=n-1) by lia. subst j.
        rewrite app_Znth1 in Heq by lia.
        rewrite app_Znth2 in Heq by lia.
        replace (n-1-Zlength es) with 0 in Heq by lia.
        rewrite Znth0_cons in Heq. simpl in Heq.
        rewrite !app_Znth2 by lia.
        replace (n-1+1-Zlength x) with 0 by lia.
        replace (n-1-Zlength es) with 0 by lia.
        rewrite !Znth0_cons. simpl. unfold z.
        destruct (Z.eq_dec (Znth (n-1) x 0) a); [reflexivity|contradiction].
Qed.
Lemma snoc_enumeration__count_finish : forall A (alpha : list A) k,
  NoDup alpha ->
  Permutation (all_lists (S k) alpha)
    (map (fun q => fst q ++ [snd q]) (list_prod (all_lists k alpha) alpha)).
Proof.
  intros A alpha k Hnd.
  apply NoDup_Permutation.
  - apply NoDup_all_lists. exact Hnd.
  - apply FinFun.Injective_map_NoDup.
    + intros [x a] [y b] Heq. simpl in Heq.
      apply app_inj_tail in Heq. destruct Heq; subst. reflexivity.
    + apply NoDup_list_prod; [apply NoDup_all_lists|]; exact Hnd.
  - intros es. rewrite in_all_lists, in_map_iff. split.
    + intros [Hlen Hall].
      destruct (rev es) as [|a r] eqn:E.
      { apply (f_equal (@length A)) in E. rewrite length_rev in E. simpl in E. lia. }
      assert (He : es = rev r ++ [a]).
      { apply (f_equal (@rev A)) in E. rewrite rev_involutive in E. exact E. }
      exists (rev r,a). simpl. split; [symmetry; exact He|].
      apply in_prod_iff. split.
      * apply in_all_lists. rewrite He in Hlen, Hall.
        rewrite length_app in Hlen. simpl in Hlen.
        apply Forall_app in Hall. split; [lia|tauto].
      * rewrite He in Hall. apply Forall_app in Hall.
        destruct Hall as [_ Ha]. inversion Ha; assumption.
    + intros [[xs a] [He Hin]]. simpl in He. subst es.
      apply in_prod_iff in Hin. destruct Hin as [Hxs Ha].
      apply in_all_lists in Hxs. destruct Hxs as [Hlen Hall].
      rewrite length_app. simpl. split; [lia|].
      apply Forall_app. split; [exact Hall|constructor; [exact Ha|constructor]].
Qed.
Lemma lost_count_enumeration__count_finish : forall n v p d,
  1 <= n ->
  LostAssignmentCount n v p d =
  Z.of_nat (length (filter (fun es => if prop_dec (FeasibleLabels n v p d es) then true else false)
    (all_lists (Z.to_nat (n-1)) (list_prod (Zrange 1 (v+1)) (Zrange 1 (v+1)))))).
Proof.
  intros n v p d Hn. unfold LostAssignmentCount.
  apply count_enum__count_finish.
  - apply NoDup_filter_bool. apply NoDup_all_lists.
    apply NoDup_list_prod; apply NoDup_Zrange.
  - intro es. rewrite filter_In, in_all_lists.
    assert (Halpha :
      Forall (fun edge : Z*Z => 1 <= fst edge < v+1 /\ 1 <= snd edge < v+1) es <->
      Forall (fun edge => In edge (list_prod (Zrange 1 (v+1)) (Zrange 1 (v+1)))) es).
    { rewrite !Forall_forall. split; intros H e Hin; specialize (H e Hin);
        destruct e as [a b]; simpl in *.
      - apply in_prod_iff. rewrite <- !In_Zrange. exact H.
      - apply in_prod_iff in H. rewrite <- !In_Zrange in H. exact H. }
    destruct (prop_dec (FeasibleLabels n v p d es)); simpl;
      rewrite Zlength_correct; rewrite Halpha; split; intros H; intuition lia.
Qed.
Lemma filter_snoc_block__count_finish : forall n v p d es alpha,
  1 <= n -> 1 <= v -> Zlength es = n-1 ->
  (forall c z, In (c,z) (combine p d) -> 1 <= c <= n) ->
  Forall (fun e : Z*Z => 1 <= fst e <= v /\ 1 <= snd e <= v) alpha ->
  length (filter (fun q => if prop_dec (FeasibleLabels (n+1) v p d (fst q ++ [snd q])) then true else false)
    (map (pair es) alpha)) =
  if prop_dec (FeasibleLabels n v p d es) then length alpha else 0%nat.
Proof.
  intros n v p d es alpha Hn Hv Hes Hp Hall.
  induction Hall as [|[a b] alpha Hab Hall IH]; simpl.
  - destruct (prop_dec (FeasibleLabels n v p d es)); reflexivity.
  - destruct Hab as [Ha Hb].
    pose proof (feasible_snoc__count_finish n v p d es a b Hn Hv Hes Ha Hb Hp) as Heq.
    destruct (prop_dec (FeasibleLabels (n+1) v p d (es ++ [(a,b)]))) as [Hyes|Hno];
      destruct (prop_dec (FeasibleLabels n v p d es)) as [Hyes'|Hno']; simpl in *;
      try tauto; rewrite IH; reflexivity.
Qed.
Lemma filter_product__count_finish : forall n v p d xs alpha,
  1 <= n -> 1 <= v ->
  (forall es, In es xs -> Zlength es = n-1) ->
  (forall c z, In (c,z) (combine p d) -> 1 <= c <= n) ->
  Forall (fun e : Z*Z => 1 <= fst e <= v /\ 1 <= snd e <= v) alpha ->
  length (filter (fun q => if prop_dec (FeasibleLabels (n+1) v p d (fst q ++ [snd q])) then true else false)
    (list_prod xs alpha)) =
  (length (filter (fun es => if prop_dec (FeasibleLabels n v p d es) then true else false) xs) * length alpha)%nat.
Proof.
  intros n v p d xs alpha Hn Hv Hxs Hp Ha.
  revert Hxs. induction xs as [|es xs IH]; intros Hxs; [reflexivity|].
  cbn [list_prod].
  rewrite filter_app, length_app.
  replace (map (fun y : Z*Z => (es,y)) alpha) with (map (pair es) alpha)
    by (apply map_ext; intro y; reflexivity).
  rewrite (filter_snoc_block__count_finish n v p d es alpha Hn Hv (Hxs es (or_introl eq_refl)) Hp Ha).
  rewrite IH by (intros e He; apply Hxs; right; exact He).
  cbn [filter].
  destruct (prop_dec (FeasibleLabels n v p d es)); cbn [length Nat.mul]; reflexivity.
Qed.
Lemma length_Zrange__count_finish : forall lo hi,
  lo <= hi -> Z.of_nat (length (Zrange lo hi)) = hi-lo.
Proof.
  intros lo hi H. unfold Zrange.
  assert (E : forall k l, length (Zrange_aux l k) = k).
  { induction k; intros; simpl; auto. }
  rewrite E. lia.
Qed.
Lemma filter_length_perm__count_finish : forall A (f : A -> bool) xs ys,
  Permutation xs ys -> length (filter f xs) = length (filter f ys).
Proof.
  intros A f xs ys H.
  induction H as [|x xs ys H IH|x y xs|xs ys zs H1 IH1 H2 IH2].
  - reflexivity.
  - simpl. destruct (f x); simpl; congruence.
  - simpl. destruct (f x), (f y); simpl; reflexivity.
  - transitivity (length (filter f ys)); assumption.
Qed.
Lemma filter_map_length__count_finish : forall A B (f : B -> bool) (g : A -> B) xs,
  length (filter f (map g xs)) = length (filter (fun x => f (g x)) xs).
Proof.
  intros A B f g xs. induction xs as [|a xs IH]; simpl; [reflexivity|].
  destruct (f (g a)); simpl; congruence.
Qed.
Lemma lost_count_step__count_finish : forall n v p d,
  1 <= n -> 1 <= v ->
  (forall c z, In (c,z) (combine p d) -> 1 <= c <= n) ->
  LostAssignmentCount (n+1) v p d = LostAssignmentCount n v p d * (v*v).
Proof.
  intros n v p d Hn Hv Hp.
  rewrite !lost_count_enumeration__count_finish by lia.
  replace (Z.to_nat (n+1-1)) with (S (Z.to_nat (n-1))) by lia.
  set (alpha := list_prod (Zrange 1 (v+1)) (Zrange 1 (v+1))).
  assert (Hnd : NoDup alpha) by (unfold alpha; apply NoDup_list_prod; apply NoDup_Zrange).
  pose proof (snoc_enumeration__count_finish (Z*Z) alpha (Z.to_nat (n-1)) Hnd) as E.
  rewrite (filter_length_perm__count_finish _
    (fun es => if prop_dec (FeasibleLabels (n+1) v p d es) then true else false) _ _ E).
  rewrite filter_map_length__count_finish.
  assert (Hxs : forall es, In es (all_lists (Z.to_nat (n-1)) alpha) -> Zlength es = n-1).
  { intros es Hin. apply in_all_lists in Hin. rewrite Zlength_correct. lia. }
  assert (Haa : Forall (fun e : Z*Z => 1 <= fst e <= v /\ 1 <= snd e <= v) alpha).
  { unfold alpha. apply Forall_forall. intros [a b] Hin. apply in_prod_iff in Hin.
    rewrite <- !In_Zrange in Hin. simpl. lia. }
  rewrite (filter_product__count_finish n v p d
    (all_lists (Z.to_nat (n-1)) alpha) alpha Hn Hv Hxs Hp Haa).
  rewrite Nat2Z.inj_mul. f_equal.
  unfold alpha. rewrite length_prod, Nat2Z.inj_mul.
  rewrite !length_Zrange__count_finish by lia.
  ring.
Qed.
Lemma lost_count_tail__count_finish : forall n c v p d,
  1 <= c <= n -> 1 <= v ->
  (forall a b, In (a,b) (combine p d) -> 1 <= a <= c) ->
  LostAssignmentCount n v p d = LostAssignmentCount c v p d * (v*v)^(n-c).
Proof.
  intros n c v p d Hc Hv Hp.
  replace n with (c + Z.of_nat (Z.to_nat (n-c))) by lia.
  generalize (Z.to_nat (n-c)). intros k. induction k as [|k IH].
  - rewrite Nat2Z.inj_0. replace (c+0) with c by lia.
    replace (c-c) with 0 by lia. rewrite Z.pow_0_r. ring.
  - rewrite Nat2Z.inj_succ.
    replace (c+Z.succ (Z.of_nat k)) with (c+Z.of_nat k+1) by lia.
    rewrite lost_count_step__count_finish by
      (try lia; intros a b Hin; specialize (Hp a b Hin); lia).
    rewrite IH.
    replace (c+Z.of_nat k+1-c) with (Z.succ (c+Z.of_nat k-c)) by lia.
    rewrite Z.pow_succ_r by lia. ring.
Qed.
Lemma increasing_last_bound__count_finish : forall l,
  increasing l -> forall a, In a l -> a <= Znth (Zlength l-1) l 0.
Proof.
  induction l as [|x l IH]; intros Hinc a Hin; [contradiction|].
  destruct l as [|y l].
  - destruct Hin as [<-|[]]. rewrite Zlength_cons, Zlength_nil.
    replace (Z.succ 0-1) with 0 by lia. rewrite Znth0_cons. lia.
  - assert (Hlen : 1 <= Zlength (y::l)) by
      (rewrite Zlength_cons; pose proof (Zlength_nonneg l); lia).
    rewrite Zlength_cons, Znth_cons by lia.
    replace (Z.succ (Zlength (y::l))-1-1) with (Zlength (y::l)-1) by lia.
    destruct Hin as [<-|Hin].
    + apply (increasing_aux_head_le_all_In (y::l) x (Znth (Zlength (y::l)-1) (y::l) 0)).
      * exact Hinc.
      * apply Znth_In_Zlength. lia.
    + apply IH; [apply (increasing_aux_tail_increasing (y::l) x Hinc)|exact Hin].
Qed.
Lemma lost_count_nonneg__count_finish : forall n v p d,
  0 <= LostAssignmentCount n v p d.
Proof.
  intros n v p d. unfold LostAssignmentCount.
  apply Sum.sum_nonneg. intros es H. lia.
Qed.
Lemma subset_sum_equiv__count_duplicates {A : Type} (P : A -> Prop)
    (fp : Finite P) (Q R : A -> Prop) (f : A -> Z) :
  (forall x, Q x <-> R x) ->
  @Sum.sum A (fun x => P x /\ Q x) (@Finite_subset A P Q fp) f =
  @Sum.sum A (fun x => P x /\ R x) (@Finite_subset A P R fp) f.
Proof.
  intros Heq. unfold Sum.sum. cbn [Finite_subset].
  f_equal. apply filter_ext. intros x.
  destruct (prop_dec (Q x)), (prop_dec (R x)); try reflexivity;
    exfalso; specialize (Heq x); tauto.
Qed.
Lemma feasible_duplicate__count_duplicates : forall n v p d c a edges,
  In (c,a) (combine p d) -> Zlength p = Zlength d ->
  (FeasibleLabels n v (p++[c]) (d++[a]) edges <->
   FeasibleLabels n v p d edges).
Proof.
  intros n v p d c a edges Hin Hlen.
  assert (Hnat : length p = length d) by
    (rewrite !Zlength_correct in Hlen; lia).
  unfold FeasibleLabels. rewrite combine_app by exact Hnat. simpl.
  split.
  - intros [x [Hx [Hrange [Hu He]]]]. exists x.
    split; [exact Hx|]. split; [exact Hrange|]. split; [|exact He].
    intros c' a' H. apply Hu. apply in_or_app. auto.
  - intros [x [Hx [Hrange [Hu He]]]]. exists x.
    split; [exact Hx|]. split; [exact Hrange|]. split; [|exact He].
    intros c' a' H. apply in_app_or in H. destruct H as [H|[H|[]]].
    + apply Hu. exact H.
    + inversion H; subst. apply Hu. exact Hin.
Qed.
Lemma lost_count_duplicate__count_duplicates : forall n v p d c a,
  In (c,a) (combine p d) -> Zlength p = Zlength d ->
  LostAssignmentCount n v (p++[c]) (d++[a]) = LostAssignmentCount n v p d.
Proof.
  intros n v p d c a Hin Hlen. unfold LostAssignmentCount.
  apply subset_sum_equiv__count_duplicates. intros edges.
  apply feasible_duplicate__count_duplicates; assumption.
Qed.
Lemma lost_count_conflict__count_duplicates : forall n v p d c a b,
  In (c,a) (combine p d) -> In (c,b) (combine p d) -> a <> b ->
  LostAssignmentCount n v p d = 0.
Proof.
  intros n v p d c a b Ha Hb Hneq. unfold LostAssignmentCount.
  etransitivity.
  - apply sum_ext with (g := fun _ => 0).
    intros edges [_ [x [Hx [Hr [Hu He]]]]].
    specialize (Hu c). pose proof (Hu a Ha). pose proof (Hu b Hb). congruence.
  - apply sum_zero.
Qed.
Lemma pair_nth_in__count_duplicates : forall (p d : list Z) (j : nat),
  (j < length p)%nat -> (j < length d)%nat ->
  In (nth j p 0, nth j d 0) (combine p d).
Proof.
  intros p d j. revert p d. induction j; intros p d Hp Hd;
    destruct p; destruct d; simpl in *; try lia.
  - left. reflexivity.
  - right. apply IHj; lia.
Qed.
Lemma pair_Znth_in__count_duplicates : forall (p d : list Z) j,
  0 <= j < Zlength p -> 0 <= j < Zlength d ->
  In (Znth j p 0, Znth j d 0) (combine p d).
Proof.
  intros p d j Hp Hd. unfold Znth. apply pair_nth_in__count_duplicates;
    rewrite Zlength_correct in *; lia.
Qed.
Lemma prefix_extend__count_duplicates : forall (p : list Z) i,
  0 <= i < Zlength p ->
  sublist 0 (i+1) p = sublist 0 i p ++ [Znth i p 0].
Proof.
  intros p i Hi. rewrite (sublist_split 0 (i+1) i p) by lia.
  rewrite (sublist_single 0 i p) by lia. reflexivity.
Qed.
Lemma consistent_duplicate__count_duplicates : forall p d c a,
  In (c,a) (combine p d) -> Zlength p = Zlength d ->
  UnaryConsistent p d -> UnaryConsistent (p++[c]) (d++[a]).
Proof.
  intros p d c a Hin Hlen Hcons.
  assert (Hnat : length p = length d) by
    (rewrite !Zlength_correct in Hlen; lia).
  unfold UnaryConsistent in *. rewrite combine_app by exact Hnat. simpl.
  intros c' b e Hb He. apply in_app_or in Hb. apply in_app_or in He.
  destruct Hb as [Hb|[Hb|[]]]; destruct He as [He|[He|[]]].
  - eapply Hcons; eauto.
  - inversion He; subst. eapply Hcons; eauto.
  - inversion Hb; subst. eapply Hcons; eauto.
  - congruence.
Qed.
Lemma outside_update__merge_steps : forall (l:list Z) a b k v,
  0<=a<=b -> b<=Zlength l -> 0<=k<Zlength l -> (k<a \/ b<=k) ->
  sublist a b (replace_Znth k v l)=sublist a b l.
Proof.
 intros. apply (proj2 (list_eq_ext _ _ 0)); split.
 - rewrite !Zlength_sublist by (rewrite ?Zlength_replace_Znth; lia). reflexivity.
 - intros t Ht. rewrite Zlength_sublist in Ht by (rewrite ?Zlength_replace_Znth; lia).
   rewrite !Znth_sublist by lia. apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma suffix_restrict__merge_steps : forall (l r:list Z) k s,
  0<=k<=s -> s<=Zlength l -> s<=Zlength r ->
  sublist k s l=sublist k s r -> sublist (k+1) s l=sublist (k+1) s r.
Proof.
 intros l r k s B L R E. destruct (Z_lt_ge_dec k s).
 - pose proof (f_equal (fun x => sublist 1 (s-k) x) E) as F.
   rewrite !Zsublist_Zsublist in F by lia.
   replace (1+k) with (k+1) in F by lia.
   replace (s-k+k) with s in F by lia. exact F.
 - rewrite !Zsublist_nil by lia. reflexivity.
Qed.
Lemma extend_sublist__merge_steps : forall (l:list Z) a k,
  0<=a<=k -> k<Zlength l ->
  sublist a (k+1) l=sublist a k l++[Znth k l 0].
Proof.
 intros. rewrite (sublist_split a (k+1) k) by lia.
 rewrite (sublist_single 0) by lia. reflexivity.
Qed.
Lemma extend_update__merge_steps : forall (l:list Z) a k v,
  0<=a<=k -> k<Zlength l ->
  sublist a (k+1) (replace_Znth k v l)=sublist a k l++[v].
Proof.
 intros. rewrite extend_sublist__merge_steps by (rewrite ?Zlength_replace_Znth; lia).
 rewrite outside_update__merge_steps by lia.
 rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.
Lemma upper_app__merge_steps : forall l x y z,
 upperbound x l -> x<=z -> y<=z -> upperbound z (l++[y]).
Proof.
 induction l as [|a l IH]; intros x y z H X Y; simpl in *.
 - auto.
 - destruct H as [A H]. split; [lia|]. eapply IH; eauto.
Qed.
Lemma inc_app_aux__merge_steps : forall l a x,
 increasing_aux l a -> upperbound x (a::l) -> increasing_aux (l++[x]) a.
Proof.
 induction l as [|b l IH]; intros a x H U; simpl in *.
 - tauto.
 - destruct H as [A H]. destruct U as [AX U]. split; [exact A|].
   apply IH; auto.
Qed.
Lemma inc_app__merge_steps : forall l x,
 increasing l -> upperbound x l -> increasing (l++[x]).
Proof.
 intros [|a l] x H B; simpl in *; auto.
 apply inc_app_aux__merge_steps; auto.
Qed.
Lemma inc_nth__merge_steps : forall l i j,
 increasing l -> 0<=i<=j -> j<Zlength l -> Znth i l 0<=Znth j l 0.
Proof.
 induction l as [|a l IH]; intros i j H B E; rewrite ?Zlength_nil, ?Zlength_cons in E; try lia.
 destruct (Z.eq_dec i 0) as [->|N].
 - rewrite Znth0_cons. destruct (Z.eq_dec j 0) as [->|N]; [rewrite Znth0_cons; lia|].
   rewrite Znth_cons by lia. apply increasing_aux_head_le_all_In with (l:=l); auto.
   unfold Znth. apply nth_In. rewrite Zlength_correct in E. lia.
 - rewrite !Znth_cons by lia. apply IH; try lia.
   eapply increasing_aux_tail_increasing; exact H.
Qed.
Lemma source_next__merge_steps : forall p a b i,
 0<=a<=i -> i+1<b -> b<=Zlength p -> increasing (sublist a b p) ->
 Znth i p 0<=Znth (i+1) p 0.
Proof.
 intros. pose proof (inc_nth__merge_steps (sublist a b p) (i-a) (i+1-a) H2 ltac:(lia) ltac:(rewrite Zlength_sublist; lia)) as E.
 rewrite !Znth_sublist in E by lia.
 replace (i-a+a) with i in E by lia. replace (i+1-a+a) with (i+1) in E by lia. exact E.
Qed.
Lemma merged_prefix_take_left__merge_steps : forall p d wp wd lo m hi i j k s,
 0<=lo<=i -> i<m -> m<=j<=hi -> hi<=s -> k=i+j-m ->
 ParallelConstraintArrays s p d -> ParallelConstraintArrays s wp wd ->
 increasing (sublist lo m p) -> increasing (sublist m hi p) ->
 MergedPrefix p d wp wd lo m hi i j k ->
 (j=hi \/ Znth i p 0<=Znth j p 0) ->
 MergedPrefix p d (replace_Znth k (Znth i p 0) wp) (replace_Znth k (Znth i d 0) wd) lo m hi (i+1) j (k+1).
Proof.
 intros p d wp wd lo m hi i j k s B I J S K [LP LD] [LW LV] IL IR [P [Inc [BL BR]]] C.
 assert (0<=lo<=k /\ k<s) as BK by lia. destruct BK as [BK KS].
 unfold MergedPrefix.
 rewrite !extend_update__merge_steps by lia.
 rewrite !extend_sublist__merge_steps by lia.
 rewrite !combine_app by (apply Nat2Z.inj; rewrite <-!Zlength_correct; rewrite !Zlength_sublist; lia).
 simpl.
 assert (upperbound (Znth i p 0) (sublist lo k wp)) as U by (apply BL; lia).
 repeat split.
 - eapply Permutation_trans.
   + rewrite <-app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
   + rewrite app_assoc. apply Permutation_app_tail. exact P.
 - apply inc_app__merge_steps; auto.
 - intro N. eapply upper_app__merge_steps; [exact U| |]; apply source_next__merge_steps with (a:=lo) (b:=m); auto; lia.
 - intro N. eapply upper_app__merge_steps; [apply BR; lia|lia|]. destruct C; [lia|assumption].
Qed.
Lemma merged_prefix_take_right__merge_steps : forall p d wp wd lo m hi i j k s,
 0<=lo<=i -> i<=m -> m<=j<hi -> hi<=s -> k=i+j-m ->
 ParallelConstraintArrays s p d -> ParallelConstraintArrays s wp wd ->
 increasing (sublist lo m p) -> increasing (sublist m hi p) ->
 MergedPrefix p d wp wd lo m hi i j k ->
 (i=m \/ Znth j p 0<=Znth i p 0) ->
 MergedPrefix p d (replace_Znth k (Znth j p 0) wp) (replace_Znth k (Znth j d 0) wd) lo m hi i (j+1) (k+1).
Proof.
 intros p d wp wd lo m hi i j k s B I J S K [LP LD] [LW LV] IL IR [P [Inc [BL BR]]] C.
 assert (0<=lo<=k /\ k<s) as BK by lia. destruct BK as [BK KS].
 unfold MergedPrefix.
 rewrite !extend_update__merge_steps by lia.
 rewrite !extend_sublist__merge_steps by lia.
 rewrite !combine_app by (apply Nat2Z.inj; rewrite <-!Zlength_correct; rewrite !Zlength_sublist; lia).
 simpl.
 assert (upperbound (Znth j p 0) (sublist lo k wp)) as U by (apply BR; lia).
 repeat split.
 - rewrite app_assoc. apply Permutation_app_tail. exact P.
 - apply inc_app__merge_steps; auto.
 - intro N. eapply upper_app__merge_steps; [apply BL; lia|lia|]. destruct C; [lia|assumption].
 - intro N. eapply upper_app__merge_steps; [exact U| |]; apply source_next__merge_steps with (a:=m) (b:=hi); auto; lia.
Qed.
Lemma paired_sublist_join__merge_boundary : forall (p d : list Z) lo mid hi,
  Zlength p = Zlength d -> 0 <= lo <= mid -> mid <= hi <= Zlength p ->
  combine (sublist lo hi p) (sublist lo hi d) =
  combine (sublist lo mid p) (sublist lo mid d) ++
  combine (sublist mid hi p) (sublist mid hi d).
Proof.
  intros p d lo mid hi Hlen Hlo Hhi.
  rewrite (sublist_split lo hi mid p) by lia.
  rewrite (sublist_split lo hi mid d) by lia.
  apply combine_app.
  rewrite !sublist_length by lia. reflexivity.
Qed.
Lemma sublist_write_outside__merge_boundary : forall (l : list Z) a b k v,
  0 <= a <= b -> b <= Zlength l -> 0 <= k < Zlength l ->
  (k < a \/ b <= k) -> sublist a b (replace_Znth k v l) = sublist a b l.
Proof.
  intros l a b k v Hab Hb Hk Hout.
  apply (proj2 (list_eq_ext _ _ 0)); split.
  - rewrite !Zlength_sublist by (rewrite ?Zlength_replace_Znth; lia). reflexivity.
  - intros q Hq.
    rewrite Zlength_sublist in Hq by (rewrite ?Zlength_replace_Znth; lia).
    rewrite !Znth_sublist by lia.
    apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma sublist_restrict_eq__merge_boundary : forall (l r : list Z) a b c,
  0 <= a <= b -> b <= c -> c <= Zlength l -> c <= Zlength r ->
  sublist a c l = sublist a c r -> sublist b c l = sublist b c r.
Proof.
  intros l r a b c Hab Hbc Hl Hr Heq.
  apply (proj2 (list_eq_ext _ _ 0)); split.
  - rewrite !Zlength_sublist by lia. reflexivity.
  - intros q Hq. rewrite Zlength_sublist in Hq by lia.
    rewrite !Znth_sublist by lia.
    pose proof (f_equal (fun xs => Znth (q+b-a) xs 0) Heq) as H.
    change (Znth (q+b-a) (sublist a c l) 0 = Znth (q+b-a) (sublist a c r) 0) in H.
    rewrite !Znth_sublist in H by lia.
    replace (q+b-a+a) with (q+b) in H by lia. exact H.
Qed.
Lemma sublist_write_snoc__merge_boundary : forall (l : list Z) a k v,
  0 <= a <= k -> k < Zlength l ->
  sublist a (k+1) (replace_Znth k v l) = sublist a k l ++ [v].
Proof.
  intros l a k v Hak Hk.
  rewrite (sublist_split a (k+1) k) by (rewrite ?Zlength_replace_Znth; lia).
  rewrite sublist_write_outside__merge_boundary by lia.
  rewrite (sublist_single 0) by (rewrite Zlength_replace_Znth; lia).
  rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.
Lemma increasing_nth_le__merge_boundary : forall (l : list Z) a b,
  increasing l -> 0 <= a <= b -> b < Zlength l -> Znth a l 0 <= Znth b l 0.
Proof.
  induction l as [|x xs IH]; intros a b Hinc Hab Hb.
  - rewrite Zlength_nil in Hb. lia.
  - rewrite Zlength_cons in Hb.
    destruct (Z.eq_dec a 0) as [->|Ha].
    + rewrite Znth0_cons.
      destruct (Z.eq_dec b 0) as [->|Hb0].
      * rewrite Znth0_cons. lia.
      * rewrite Znth_cons by lia.
        apply increasing_aux_head_le_all_In with (l:=xs); auto.
        unfold Znth. apply nth_In. rewrite Zlength_correct in Hb. lia.
    + rewrite !Znth_cons by lia.
      apply IH; try lia.
      eapply increasing_aux_tail_increasing; exact Hinc.
Qed.
Lemma increasing_snoc__merge_boundary : forall (l : list Z) v,
  increasing l -> upperbound v l -> increasing (l ++ [v]).
Proof.
  induction l as [|x xs IH]; intros v Hi Hu.
  - simpl. exact I.
  - destruct xs as [|y ys].
    + simpl in *. exact Hu.
    + change (x <= y /\ increasing_aux (ys ++ [v]) y).
      change (x <= y /\ increasing_aux ys y) in Hi.
      simpl in Hu. split.
      * exact (proj1 Hi).
      * exact (IH v (proj2 Hi) (proj2 Hu)).
Qed.
Lemma upperbound_snoc_trans__merge_boundary : forall (l : list Z) v w,
  upperbound v l -> v <= w -> upperbound w (l ++ [v]).
Proof.
  induction l as [|x xs IH]; intros v w Hu Hvw; simpl in *.
  - auto.
  - destruct Hu as [Hx Hu]. split; [lia|]. eapply IH; eauto.
Qed.
Lemma merged_prefix_take_right__merge_boundary : forall p d wp wd size lo middle hi k,
  ParallelConstraintArrays size p d -> ParallelConstraintArrays size wp wd ->
  0 <= lo <= middle -> middle <= k < hi -> hi <= size ->
  increasing (sublist middle hi p) ->
  MergedPrefix p d wp wd lo middle hi middle k k ->
  MergedPrefix p d (replace_Znth k (Znth k p 0) wp)
    (replace_Znth k (Znth k d 0) wd) lo middle hi middle (k+1) (k+1).
Proof.
  intros p d wp wd size lo middle hi k [Hp Hd] [Hwp Hwd]
    Hlo Hk Hhi Hsort [Hperm [Hinc [Hleft Hright]]].
  unfold MergedPrefix.
  rewrite !sublist_write_snoc__merge_boundary by lia.
  assert (Hpr : sublist middle (k+1) p = sublist middle k p ++ [Znth k p 0]).
  { rewrite (sublist_split middle (k+1) k p) by lia.
    rewrite (sublist_single 0) by lia. reflexivity. }
  assert (Hdr : sublist middle (k+1) d = sublist middle k d ++ [Znth k d 0]).
  { rewrite (sublist_split middle (k+1) k d) by lia.
    rewrite (sublist_single 0) by lia. reflexivity. }
  split.
  - rewrite Hpr, Hdr.
    rewrite !combine_app; try (rewrite !sublist_length by lia; reflexivity).
    rewrite app_assoc. apply Permutation_app_tail. exact Hperm.
  - split.
    + apply increasing_snoc__merge_boundary; auto. apply Hright; lia.
    + split; [intros; lia|]. intros Hnext.
      apply upperbound_snoc_trans__merge_boundary with (v:=Znth k p 0).
      * apply Hright; lia.
      * pose proof (increasing_nth_le__merge_boundary (sublist middle hi p)
          (k-middle) (k+1-middle) Hsort) as Hle.
        rewrite !Znth_sublist in Hle by lia.
        replace (k-middle+middle) with k in Hle by lia.
        replace (k+1-middle+middle) with (k+1) in Hle by lia.
        apply Hle; [lia|]. rewrite Zlength_sublist by lia. lia.
Qed.
Lemma sublist_cap__sort_merges : forall (l : list Z) lo hi m,
  Zlength l = m -> m <= hi -> sublist lo hi l = sublist lo m l.
Proof.
  intros l lo hi m Hlen Hhi.
  unfold sublist.
  rewrite !firstn_all2; try reflexivity;
    rewrite Zlength_correct in Hlen; lia.
Qed.
Lemma sorted_blocks_extend__sort_merges : forall old new m width left right block,
  0 < width -> 0 <= left < right -> right <= m ->
  0 <= block -> left = block * (2 * width) ->
  right = Z.min m (left + 2 * width) ->
  Zlength old = m -> Zlength new = m ->
  sublist 0 left new = sublist 0 left old ->
  SortedBlocks old (2 * width) left ->
  increasing (sublist left right new) ->
  SortedBlocks new (2 * width) right.
Proof.
  intros old new m width left right block Hw Hlr Hrm Hb Halign Hr Hlo Hln Heq Hsort Hinc.
  unfold SortedBlocks in *.
  intros b Hb0 Hbr.
  destruct (Z_lt_ge_dec b block) as [Hbefore|Hafter].
  - assert (Hend : (b+1)*(2*width) <= left) by nia.
    rewrite <- (Zsublist_Zsublist0 ((b+1)*(2*width)) left (b*(2*width)) new) by nia.
    rewrite Heq.
    rewrite Zsublist_Zsublist0 by nia.
    apply Hsort; nia.
  - assert (Hbeq : b = block).
    { rewrite Hr in Hbr. pose proof (Z.le_min_r m (left+2*width)). nia. }
    subst b.
    replace (block*(2*width)) with left by lia.
    replace ((block+1)*(2*width)) with (left+2*width) by nia.
    destruct (Z_le_gt_dec m (left+2*width)) as [Hend|Hend].
    + rewrite (sublist_cap__sort_merges new left (left+2*width) m Hln Hend).
      rewrite Z.min_l in Hr by lia. subst right. exact Hinc.
    + rewrite Z.min_r in Hr by lia. subst right. exact Hinc.
Qed.
Lemma paired_prefix_extend__sort_merges : forall p d oldp oldd newp newd m left right,
  ParallelConstraintArrays m p d ->
  ParallelConstraintArrays m oldp oldd ->
  ParallelConstraintArrays m newp newd ->
  0 <= left <= right -> right <= m ->
  sublist 0 left newp = sublist 0 left oldp ->
  sublist 0 left newd = sublist 0 left oldd ->
  Permutation (combine (sublist 0 left p) (sublist 0 left d))
              (combine (sublist 0 left oldp) (sublist 0 left oldd)) ->
  Permutation (combine (sublist left right p) (sublist left right d))
              (combine (sublist left right newp) (sublist left right newd)) ->
  Permutation (combine (sublist 0 right p) (sublist 0 right d))
              (combine (sublist 0 right newp) (sublist 0 right newd)).
Proof.
  intros p d oldp oldd newp newd m left right Hp Ho Hn Hbounds Hr Heqp Heqd Hprefix Hpiece.
  destruct Hp as [Hpl Hdl]. destruct Ho as [Hopl Hodl]. destruct Hn as [Hnpl Hndl].
  rewrite (sublist_split 0 right left p), (sublist_split 0 right left d),
          (sublist_split 0 right left newp), (sublist_split 0 right left newd) by lia.
  rewrite !combine_app by (rewrite !sublist_length by lia; reflexivity).
  apply Permutation_app; [rewrite Heqp, Heqd; exact Hprefix|exact Hpiece].
Qed.
Lemma sublist_cap__sort_blocks : forall (p : list Z) m lo hi,
  Zlength p = m -> m <= hi ->
  sublist lo hi p = sublist lo m p.
Proof.
  intros p m lo hi Hlen Hhi.
  unfold sublist.
  assert (Hhi' : firstn (Z.to_nat hi) p = p).
  { apply firstn_all2. rewrite Zlength_correct in Hlen. lia. }
  assert (Hm : firstn (Z.to_nat m) p = p).
  { apply firstn_all2. rewrite Zlength_correct in Hlen. lia. }
  rewrite Hhi', Hm. reflexivity.
Qed.
Lemma sorted_block_aligned_halves__sort_blocks : forall p m w b left,
  Zlength p = m -> 0 < w -> 0 <= b -> left = b*(2*w) ->
  0 <= left < m -> SortedBlocks p w m ->
  increasing (sublist left (Z.min m (left+w)) p) /\
  increasing (sublist (Z.min m (left+w)) (Z.min m (left+2*w)) p).
Proof.
  intros p m w b left Hlen Hw Hb Halign Hleft Hsorted.
  unfold SortedBlocks in Hsorted.
  assert (Hfirst : increasing (sublist left (left+w) p)).
  { pose proof (Hsorted (2*b) ltac:(lia) ltac:(nia)) as H.
    replace (2*b*w) with left in H by nia.
    replace ((2*b+1)*w) with (left+w) in H by nia.
    exact H. }
  split.
  - destruct (Z_le_dec m (left+w)).
    + rewrite Z.min_l by lia.
      rewrite <- (sublist_cap__sort_blocks p m left (left+w) Hlen ltac:(lia)).
      exact Hfirst.
    + rewrite Z.min_r by lia. exact Hfirst.
  - destruct (Z_lt_ge_dec (left+w) m).
    + rewrite (Z.min_r m (left+w)) by lia.
      pose proof (Hsorted (2*b+1) ltac:(lia) ltac:(nia)) as H.
      replace ((2*b+1)*w) with (left+w) in H by nia.
      replace ((2*b+1+1)*w) with (left+2*w) in H by nia.
      destruct (Z_le_dec m (left+2*w)).
      * rewrite Z.min_l by lia.
        rewrite <- (sublist_cap__sort_blocks p m (left+w) (left+2*w) Hlen ltac:(lia)).
        exact H.
      * rewrite Z.min_r by lia. exact H.
    + rewrite !Z.min_l by lia.
      rewrite Zsublist_nil by lia. exact I.
Qed.
Lemma full_prefix__sort_copy : forall (p : list Z) hi,
  Zlength p <= hi -> sublist 0 hi p = p.
Proof.
  intros p hi H. unfold sublist. simpl.
  apply firstn_all2. rewrite Zlength_correct in H. lia.
Qed.
Lemma prefix_copy_update__sort_copy : forall (p q : list Z) k m,
  Zlength p = m -> Zlength q = m -> 0 <= k < m ->
  sublist 0 k p = sublist 0 k q ->
  sublist 0 (k+1) (replace_Znth k (Znth k q 0) p) = sublist 0 (k+1) q.
Proof.
  intros p q k m Hp Hq Hk Hprefix.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite !Zlength_sublist by (rewrite ?Zlength_replace_Znth; lia). lia.
  - intros i Hi.
    rewrite Zlength_sublist in Hi by (rewrite Zlength_replace_Znth; lia).
    rewrite !Znth_sublist0 by lia.
    destruct (Z.eq_dec i k) as [Heq|Hne].
    + subst i. rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia.
      pose proof (f_equal (fun l : list Z => Znth i l 0) Hprefix) as Hnth.
      change (Znth i (sublist 0 k p) 0 = Znth i (sublist 0 k q) 0) in Hnth.
      rewrite !Znth_sublist0 in Hnth by lia. exact Hnth.
Qed.
Lemma paired_full_prefix__sort_copy : forall m p d wp wd,
  ParallelConstraintArrays m p d -> ParallelConstraintArrays m wp wd ->
  sublist 0 m p = sublist 0 m wp -> sublist 0 m d = sublist 0 m wd ->
  p = wp /\ d = wd.
Proof.
  intros m p d wp wd [Hp Hd] [Hwp Hwd] Hpeq Hdeq.
  rewrite (full_prefix__sort_copy p m), (full_prefix__sort_copy wp m) in Hpeq by lia.
  rewrite (full_prefix__sort_copy d m), (full_prefix__sort_copy wd m) in Hdeq by lia.
  split; assumption.
Qed.
Lemma full_pair_permutation__sort_copy : forall m p d wp wd,
  ParallelConstraintArrays m p d -> ParallelConstraintArrays m wp wd ->
  Permutation (combine (sublist 0 m p) (sublist 0 m d))
              (combine (sublist 0 m wp) (sublist 0 m wd)) ->
  Permutation (combine p d) (combine wp wd).
Proof.
  intros m p d wp wd [Hp Hd] [Hwp Hwd] Hperm.
  rewrite (full_prefix__sort_copy p m), (full_prefix__sort_copy d m),
          (full_prefix__sort_copy wp m), (full_prefix__sort_copy wd m) in Hperm by lia.
  exact Hperm.
Qed.
Lemma pair_nth_in__count_indices : forall (p d : list Z) (k : nat),
  (k < length p)%nat -> length p = length d ->
  In (nth k p 0, nth k d 0) (combine p d).
Proof.
  induction p as [|x p IH]; intros d k Hk Hlen.
  - simpl in Hk. lia.
  - destruct d as [|y d]; simpl in Hlen; try discriminate.
    destruct k as [|k]; simpl.
    + left. reflexivity.
    + right. apply IH; simpl in Hk; lia.
Qed.
Lemma pair_member_index__count_indices : forall (p d : list Z) x y,
  In (x,y) (combine p d) ->
  exists k : nat, (k < length p)%nat /\ (k < length d)%nat /\
    nth k p 0 = x /\ nth k d 0 = y.
Proof.
  induction p as [|a p IH]; intros d x y Hin.
  - simpl in Hin. contradiction.
  - destruct d as [|b d]; simpl in Hin; try contradiction.
    destruct Hin as [Heq | Hin].
    + inversion Heq; subst. exists O. simpl. repeat split; lia.
    + destruct (IH d x y Hin) as [k [Hkp [Hkd [Hpx Hdy]]]].
      exists (S k). simpl. repeat split; auto; lia.
Qed.
Lemma pair_bounds_permutation__count_indices : forall m n v p0 d0 p d,
  ParallelConstraintArrays m p0 d0 -> ParallelConstraintArrays m p d ->
  Permutation (combine p0 d0) (combine p d) ->
  (forall t, 0 <= t < m -> 1 <= Znth t p0 0 <= n /\ 1 <= Znth t d0 0 <= v) ->
  forall t, 0 <= t < m -> 1 <= Znth t p 0 <= n /\ 1 <= Znth t d 0 <= v.
Proof.
  intros m n v p0 d0 p d [Hp0 Hd0] [Hp Hd] Hperm Hbounds t Ht.
  assert (length p = length d) as Hlen by
    (rewrite Zlength_correct in Hp, Hd; lia).
  assert (Z.to_nat t < length p)%nat as Hindex by
    (rewrite Zlength_correct in Hp; lia).
  pose proof (pair_nth_in__count_indices p d (Z.to_nat t) Hindex Hlen) as Hin.
  assert (In (Znth t p 0, Znth t d 0) (combine p0 d0)) as Hold.
  { eapply Permutation_in.
    - apply Permutation_sym. exact Hperm.
    - exact Hin. }
  destruct (pair_member_index__count_indices p0 d0 (Znth t p 0) (Znth t d 0) Hold)
    as [k [Hkp [Hkd [Hpx Hdy]]]].
  assert (0 <= Z.of_nat k < m) as Hk by
    (rewrite Zlength_correct in Hp0, Hd0; lia).
  specialize (Hbounds (Z.of_nat k) Hk).
  unfold Znth in Hbounds. rewrite Nat2Z.id in Hbounds.
  rewrite Hpx, Hdy in Hbounds. exact Hbounds.
Qed.
Lemma increasing_nth_monotone__count_indices : forall p i j,
  increasing p -> 0 <= i <= j -> j < Zlength p ->
  Znth i p 0 <= Znth j p 0.
Proof.
  induction p as [|a p IH]; intros i j Hinc Hij Hj.
  - rewrite Zlength_nil in Hj. lia.
  - destruct (Z.eq_dec i 0) as [Hi|Hi].
    + subst i. rewrite Znth0_cons.
      destruct (Z.eq_dec j 0) as [Hj0|Hj0].
      * subst j. rewrite Znth0_cons. lia.
      * rewrite Znth_cons by lia.
        apply (increasing_aux_head_le_all_In p a (Znth (j-1) p 0) Hinc).
        unfold Znth. apply nth_In.
        rewrite Zlength_cons, Zlength_correct in Hj. lia.
    + rewrite !Znth_cons by lia.
      apply IH.
      * apply (increasing_aux_tail_increasing p a Hinc).
      * lia.
      * rewrite Zlength_cons in Hj. lia.
Qed.
