Require Export SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.
From Coq Require Import ZArith List.
Local Open Scope Z_scope.

(* Comparison results encode the natural order by their sign. *)
Definition int_comparison (x y result : Z) : Prop :=
  (x < y /\ result < 0) \/
  (x = y /\ result = 0) \/
  (x > y /\ result > 0).

From SimpleC.SL Require Import Mem SeparationLogic FunAssertion.
Require Import Logic.LogicGenerator.demo932.Interface.
Import ListNotations.
Import naive_C_Rules.
Local Open Scope sac.

(* A corable function-environment resource, separate from the array heap. *)
Definition int_compare_spec (cmp : Z) : Assertion :=
  func_ptr_spec cmp (fun F =>
    HoareFun ([i32; i32], i32)%ctype
      (fun xy => emp)
      (fun '(x, y) result => “ int_comparison x y result ” && emp)
      F).


From Coq Require Import Lia.
From Coq Require Import Lia Sorting.Permutation.
Lemma forall_extend__partition_transition (P : Z -> Prop) (l : list Z) lo j :
  0 <= lo <= j -> Forall P (sublist lo j l) -> P (Znth j l 0) ->
  Forall P (sublist lo (j + 1) l).
Proof.
  intros Hbounds Hall Hnew.
  destruct (Z_lt_dec j (Zlength l)) as [Hin | Hout].
  - rewrite (sublist_split lo (j+1) j l) by lia.
    rewrite (@sublist_single Z 0 j l) by lia.
    apply Forall_app. split; [exact Hall | constructor; [exact Hnew | constructor]].
  - assert (Heq : sublist lo (j+1) l = sublist lo j l).
    { unfold sublist. rewrite Zlength_correct in Hout.
      rewrite !firstn_all2 by lia. reflexivity. }
    rewrite Heq. exact Hall.
Qed.
Lemma swap_prefix__partition_transition (l : list Z) lo a j pivot :
  0 <= lo <= a -> a <= j < Zlength l ->
  Forall (Z.ge pivot) (sublist lo a l) -> Znth j l 0 <= pivot ->
  Forall (Z.ge pivot)
    (sublist lo (a+1) (replace_Znth j (Znth a l 0) (replace_Znth a (Znth j l 0) l))).
Proof.
  intros Hlo Hj Hall Hnew.
  apply (proj2 (quicksort_Forall_sublist (Z.ge pivot)
    (replace_Znth j (Znth a l 0) (replace_Znth a (Znth j l 0) l)) lo (a+1) ltac:(lia)
    ltac:(rewrite !Zlength_replace_Znth; lia))).
  intros k Hk.
  destruct (Z.eq_dec k j) as [Hkj | Hkj].
  - subst k. assert (a = j) by lia. subst a.
    rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
    lia.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    destruct (Z.eq_dec k a) as [Hka | Hka].
    + subst k. rewrite Znth_replace_Znth_Same by lia. lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply (proj1 (quicksort_Forall_sublist (Z.ge pivot) l lo a ltac:(lia) ltac:(lia)) Hall k).
      lia.
Qed.
Lemma swap_middle__partition_transition (l : list Z) a j pivot :
  0 <= a <= j -> j < Zlength l ->
  Forall (Z.lt pivot) (sublist a j l) ->
  Forall (Z.lt pivot)
    (sublist (a+1) (j+1) (replace_Znth j (Znth a l 0) (replace_Znth a (Znth j l 0) l))).
Proof.
  intros Ha Hj Hall.
  apply (proj2 (quicksort_Forall_sublist (Z.lt pivot)
    (replace_Znth j (Znth a l 0) (replace_Znth a (Znth j l 0) l)) (a+1) (j+1) ltac:(lia)
    ltac:(rewrite !Zlength_replace_Znth; lia))).
  intros k Hk.
  destruct (Z.eq_dec k j) as [Hkj | Hkj].
  - subst k. rewrite Znth_replace_Znth_Same by (rewrite ?Zlength_replace_Znth; lia).
    apply (proj1 (quicksort_Forall_sublist (Z.lt pivot) l a j ltac:(lia) ltac:(lia)) Hall a).
    lia.
  - rewrite Znth_replace_Znth_Diff by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_replace_Znth_Diff by lia.
    apply (proj1 (quicksort_Forall_sublist (Z.lt pivot) l a j ltac:(lia) ltac:(lia)) Hall k).
    lia.
Qed.
Lemma combine_both__recursive_combine : forall a b c lo hi p,
  0 <= lo -> hi < Zlength c -> lo <= p <= hi ->
  Permutation a b -> Permutation b c ->
  same_outside_range a b lo (p-1) ->
  same_outside_range b c (p+1) hi ->
  partitioned_at a lo hi p ->
  range_nondecreasing b lo (p-1) ->
  range_nondecreasing c (p+1) hi -> range_nondecreasing c lo hi.
Proof.
  intros a b c lo hi p Hlo Hhi Hp Hab Hbc Hsameab Hsamebc Hpart Hleft Hright.
  pose proof (proj1 Hsameab) as Hlenab.
  pose proof (proj1 Hsamebc) as Hlenbc.
  assert (Hpartb : partitioned_at b lo hi p).
  { eapply partitioned_at_preserved_by_left_local; eauto; lia. }
  assert (Hpartc : partitioned_at c lo hi p).
  { eapply partitioned_at_preserved_by_right_local; eauto; lia. }
  assert (Hleftc : range_nondecreasing c lo (p-1)).
  { eapply range_nondecreasing_ext_local; [exact Hlenbc | | exact Hleft].
    intros k Hk. apply same_outside_range_unfold in Hsamebc.
    apply (proj2 Hsamebc); [lia | left; lia]. }
  eapply quicksort_partition_combine_both_sides_local; eauto.
Qed.
Lemma combine_right__recursive_combine : forall a b lo hi p,
  0 <= lo -> hi < Zlength b -> p = lo ->
  Permutation a b -> same_outside_range a b (p+1) hi ->
  partitioned_at a lo hi p ->
  range_nondecreasing b (p+1) hi -> range_nondecreasing b lo hi.
Proof.
  intros a b lo hi p Hlo Hhi Hp Hperm Hsame Hpart Hright.
  pose proof (proj1 Hsame) as Hlen.
  eapply quicksort_partition_combine_right_only_local; eauto.
  eapply partitioned_at_preserved_by_right_local; eauto; lia.
Qed.
Lemma int_compare_spec_unfold__callback_contract : forall cmp,
  int_compare_spec cmp |--
  func_ptr_spec cmp (fun F =>
    HoareFun ([i32; i32], i32)%ctype
      (fun '(x, y) => TT && emp)
      (fun '(x, y) result => “ int_comparison x y result ” && emp)
      F).
Proof.
  intros cmp. unfold int_compare_spec.
  apply func_ptr_spec_mono. intros F.
  apply HoareFun_conseq.
  - intros [x y] st [HT Hemp]. exact Hemp.
  - intros [x y] result st Hpost. exact Hpost.
Qed.
