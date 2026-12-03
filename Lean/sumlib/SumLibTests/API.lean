import SumLib.SumLib

#check SumLib.prop_dec
#check SumLib.Finite
#check SumLib.Build_Finite
#check SumLib.enum
#check SumLib.enum_ok
#check SumLib.enum_nodup
#check SumLib.sum
#check SumLib.NoDup_filter_bool
#check SumLib.sum_ext
#check SumLib.sum_zero
#check SumLib.sum_factor_l
#check SumLib.sum_factor_r
#check SumLib.sum_add
#check SumLib.sum_opp
#check SumLib.sum_sub
#check SumLib.sum_nonneg
#check SumLib.sum_le
#check SumLib.sum_nonneg_eq_zero_elim

#check SumLib.Zrange_aux
#check SumLib.Zrange
#check SumLib.In_Zrange_aux
#check SumLib.In_Zrange
#check SumLib.NoDup_Zrange_aux
#check SumLib.NoDup_Zrange
#check SumLib.finite_Z_range
#check SumLib.finite_Z_range'
#check SumLib.sum_range_unfold
#check SumLib.fold_Zrange_aux_shift
#check SumLib.Zrange_aux_app
#check SumLib.fold_Zsum_app
#check SumLib.fold_Zrange_aux_shift_by
#check SumLib.fold_Zsum_ext_in
#check SumLib.In_Zrange_aux_lb
#check SumLib.sum_Z_range_empty
#check SumLib.sum_Z_range_cons
#check SumLib.sum_Z_range_shift_1
#check SumLib.sum_Z_range_shift
#check SumLib.sum_Z_range_factor_l
#check SumLib.sum_Z_range_factor_r
#check SumLib.sum_Z_range_ext
#check SumLib.sum_Z_range_zero
#check SumLib.sum_Z_range_eq_zero
#check SumLib.sum_Z_range_single
#check SumLib.sum_Z_range_add
#check SumLib.sum_Z_range_sub
#check SumLib.sum_Z_range_le
#check SumLib.sum_Z_range_const
#check SumLib.sum_Z_range_upper_bound
#check SumLib.sum_Z_range_lower_bound
#check SumLib.sum_Z_range_bounds
#check SumLib.sum_Z_range_split
#check SumLib.sum_Z_range_extend_right
#check SumLib.sum_Z_range_extend_left
#check SumLib.Znth_In_Zlength
#check SumLib.Forall_Znth_Zlength
#check SumLib.sum_Z_range_Znth_cons_indexed
#check SumLib.sum_Z_range_Znth_cons
#check SumLib.sum_Z_range_Znth_app_indexed
#check SumLib.sum_Z_range_Znth_app
#check SumLib.sum_Z_range_Znth_app_single_indexed
#check SumLib.sum_Z_range_Znth_app_single
#check SumLib.sum_Z_range_Znth_repeat_indexed
#check SumLib.sum_Z_range_Znth_repeat
#check SumLib.list_sum_as_Z_range_sum
#check SumLib.list_sum_sublist_as_Z_range_sum
#check SumLib.list_sum_map_as_Z_range_sum
#check SumLib.list_sum_map_combine_as_Z_range_sum

#check SumLib.NoDup_app_intro
#check SumLib.NoDup_map_pair_r
#check SumLib.NoDup_flat_map_rect
#check SumLib.Zrect
#check SumLib.finite_Z_rect
#check SumLib.finite_Z_rect'
#check SumLib.fold_sum_app
#check SumLib.fold_Zsum_map_pair
#check SumLib.fold_Zsum_flat_map_rect
#check SumLib.fold_sum_zero
#check SumLib.fold_sum_add
#check SumLib.fold_Zsum_nested_swap
#check SumLib.sum_Z_rect_nested
#check SumLib.sum_Z_rect_swap
#check SumLib.sum_Z_rect_pair_swap

#check SumLib.finite_list_member
#check SumLib.finite_list_member'
#check SumLib.sum_list_member_remove
#check SumLib.list_sum_map_as_list_member_sum

namespace SumLibTests

universe u

-- No expected type: Coq's non-maximal implicit insertion preserves polymorphic aliases.
private def bareNodup := AUXLib.CoqList.nodup
private def bareNodupIn := AUXLib.CoqList.nodup_In
private def bareNoDupNodup := AUXLib.CoqList.NoDup_nodup
private def bareNodupFixedPoint := AUXLib.CoqList.nodup_fixed_point
private def bareRemove := AUXLib.CoqList.remove
private def bareInRemove := AUXLib.CoqList.in_remove
private def bareNotinRemove := AUXLib.CoqList.notin_remove

private def partialFixedPoint {A : Type u} (eq_dec : DecidableEq A) :=
  AUXLib.CoqList.nodup_fixed_point eq_dec

example {A : Type u} (eq_dec : DecidableEq A) {l : List A} (h : l.Nodup) :
    AUXLib.CoqList.nodup eq_dec l = l := partialFixedPoint eq_dec h

private def namedConstructorPattern {A : Type u} {P : A -> Prop}
    (h : SumLib.Finite P) : List A :=
  match h with
  | SumLib.Build_Finite _ _ xs _ _ => xs

example {A : Type u} {P : A -> Prop} (h : SumLib.Finite P) :
    namedConstructorPattern h = h.enum := by
  cases h
  rfl

example {A : Type u} (P : A -> Prop) (xs : List A) (hm : ∀ x, P x ↔ x ∈ xs)
    (hn : xs.Nodup) : namedConstructorPattern (SumLib.Build_Finite A P xs hm hn) = xs := rfl

example {A : Type} {P : A -> Prop} [h : SumLib.Finite P] :
    SumLib.enum (P := P) = h.enum := rfl

example {A : Type} {P : A -> Prop} [SumLib.Finite P] : List A := by
  fail_if_success exact SumLib.enum
  exact SumLib.enum (P := P)

example {A : Type} (P : A -> Prop) (xs : List A) (hm : ∀ x, P x ↔ x ∈ xs)
    (hn : xs.Nodup) : (SumLib.Build_Finite A P xs hm hn).enum = xs := rfl

example {A : Type} (eq_dec : DecidableEq A) {l : List A} (h : l.Nodup) :
    AUXLib.CoqList.nodup eq_dec l = l := AUXLib.CoqList.nodup_fixed_point eq_dec h

example {A : Type} (eq_dec : DecidableEq A) (l : List A) (x y : A)
    (h : x ∈ AUXLib.CoqList.remove eq_dec y l) : x ∈ l ∧ x ≠ y :=
  AUXLib.CoqList.in_remove eq_dec l x y h

example {A : Type} (eq_dec : DecidableEq A) (l : List A) (x : A) (h : x ∉ l) :
    AUXLib.CoqList.remove eq_dec x l = l := AUXLib.CoqList.notin_remove eq_dec l x h

-- These uses freeze explicit/implicit arguments, premise order, and theorem direction.
example {A : Type} (P : A -> Prop) [h : SumLib.Finite P] (f : A -> Int) :
    SumLib.sum P f = h.enum.foldr (fun x acc => f x + acc) 0 := rfl

example {A : Type} (P : A -> Prop) [SumLib.Finite P] (f g : A -> Int)
    (he : ∀ x, P x -> f x = g x) : SumLib.sum P f = SumLib.sum P g :=
  SumLib.sum_ext P f g he

example {A : Type} (P : A -> Prop) [SumLib.Finite P] (f : A -> Int)
    (hn : ∀ x, P x -> 0 ≤ f x) (hs : SumLib.sum P f = 0) (x : A) (hx : P x) : f x = 0 :=
  SumLib.sum_nonneg_eq_zero_elim P f hn hs x hx

example (n : Nat) (low x : Int) :
    x ∈ SumLib.Zrange_aux low n ↔ low ≤ x ∧ x < low + Int.ofNat n :=
  SumLib.In_Zrange_aux n low x

example (low high x : Int) : (low ≤ x ∧ x < high) ↔ x ∈ SumLib.Zrange low high :=
  SumLib.In_Zrange low high x

example {A : Type} (eq_dec : DecidableEq A) (l : List A) (x : A) (f : A -> Int)
    (hn : l.Nodup) (hx : x ∈ l) :
    @SumLib.sum A (fun y => y ∈ l) (SumLib.finite_list_member eq_dec l) f =
    f x + @SumLib.sum A (fun y => y ∈ AUXLib.CoqList.remove eq_dec x l)
      (SumLib.finite_list_member eq_dec (AUXLib.CoqList.remove eq_dec x l)) f :=
  SumLib.sum_list_member_remove eq_dec l x f hn hx

example (l : List Int) (lo hi : Int) (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ AUXLib.Zlength l) :
    AUXLib.sum (AUXLib.sublist lo hi l) =
      SumLib.sum (fun i => lo ≤ i ∧ i < hi) (fun i => AUXLib.Znth i l 0) :=
  SumLib.list_sum_sublist_as_Z_range_sum l lo hi hl hh

example {A : Type} {B : Type} (da : A) (db : B) (f : A -> B -> Int)
    (l1 : List A) (l2 : List B) :
    AUXLib.sum ((l1.zip l2).map (fun p => f p.1 p.2)) =
      SumLib.sum (fun i : Int => 0 ≤ i ∧ i < min (AUXLib.Zlength l1) (AUXLib.Zlength l2))
        (fun i => f (AUXLib.Znth i l1 da) (AUXLib.Znth i l2 db)) :=
  SumLib.list_sum_map_combine_as_Z_range_sum da db f l1 l2

-- Range instances infer directly; list instances require the source's explicit decision argument.
example (lo hi : Int) : SumLib.Finite (fun x => lo ≤ x ∧ x < hi) := inferInstance
noncomputable example (lo hi : Int) (P : Int -> Prop) :
    SumLib.Finite (fun x => (lo ≤ x ∧ x < hi) ∧ P x) := inferInstance
example (xl xh yl yh : Int) :
    SumLib.Finite (fun p : Int × Int => (xl ≤ p.1 ∧ p.1 < xh) ∧ (yl ≤ p.2 ∧ p.2 < yh)) :=
  inferInstance
noncomputable example (xl xh yl yh : Int) (P : Int × Int -> Prop) :
    SumLib.Finite (fun p : Int × Int => (xl ≤ p.1 ∧ p.1 < xh) ∧ (yl ≤ p.2 ∧ p.2 < yh) ∧ P p) :=
  inferInstance
example {A : Type} [DecidableEq A] (l : List A) : SumLib.Finite (fun x => x ∈ l) := by
  fail_if_success exact inferInstance
  letI := SumLib.finite_list_member inferInstance l
  exact inferInstance
noncomputable example {A : Type} [DecidableEq A] (l : List A) (P : A -> Prop) :
    SumLib.Finite (fun x => x ∈ l ∧ P x) := by
  fail_if_success exact inferInstance
  letI := SumLib.finite_list_member' inferInstance l P
  exact inferInstance

#print axioms SumLib.sum_ext
#print axioms SumLib.sum_nonneg_eq_zero_elim
#print axioms SumLib.finite_Z_range'
#print axioms SumLib.sum_Z_range_split
#print axioms SumLib.list_sum_map_combine_as_Z_range_sum
#print axioms SumLib.sum_list_member_remove
#print axioms SumLib.sum_Z_rect_pair_swap

end SumLibTests
