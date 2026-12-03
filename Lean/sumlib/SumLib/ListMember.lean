import SumLib.Sum
import AUXLib.ListLib
import AUXLib.CoqList

namespace SumLib

open AUXLib.CoqList
universe u

instance finite_list_member {A : Type u} (eq_dec : DecidableEq A) (l : List A) :
    Finite (fun x => x ∈ l) where
  enum := nodup eq_dec l
  enum_ok := fun x => (nodup_In eq_dec l x).symm
  enum_nodup := NoDup_nodup eq_dec l

noncomputable instance finite_list_member' {A : Type u} (eq_dec : DecidableEq A)
    (l : List A) (P : A -> Prop) : Finite (fun x => x ∈ l ∧ P x) where
  enum := (nodup eq_dec l).filter (fun x => @decide (P x) (prop_dec (P x)))
  enum_ok := by
    intro x
    simp only [List.mem_filter, nodup_In, decide_eq_true_eq]
  enum_nodup := NoDup_filter_bool _ _ (NoDup_nodup eq_dec l)

private theorem nodup_remove {A : Type u} (eq_dec : DecidableEq A) (x : A) (l : List A)
    (h : l.Nodup) : (remove eq_dec x l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
      obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
      by_cases he : x = y
      · simpa [remove, AUXLib.remove_eqdec, he] using ih ht
      · simp only [remove, AUXLib.remove_eqdec, if_neg he, List.nodup_cons]
        exact ⟨fun hy => hn (in_remove eq_dec ys y x hy).1, ih ht⟩

theorem sum_list_member_remove {A : Type u} (eq_dec : DecidableEq A)
    (l : List A) (x : A) (f : A -> Int) (hn : l.Nodup) (hx : x ∈ l) :
    @sum A (fun y => y ∈ l) (finite_list_member eq_dec l) f =
    f x + @sum A (fun y => y ∈ remove eq_dec x l)
      (finite_list_member eq_dec (remove eq_dec x l)) f := by
  change (nodup eq_dec l).foldr (fun y acc => f y + acc) 0 =
    f x + (nodup eq_dec (remove eq_dec x l)).foldr (fun y acc => f y + acc) 0
  rw [nodup_fixed_point eq_dec hn,
    nodup_fixed_point eq_dec (nodup_remove eq_dec x l hn)]
  simp only [remove]
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
      obtain ⟨hny, hnt⟩ := List.nodup_cons.mp hn
      by_cases he : x = y
      · subst y
        simp only [AUXLib.remove_eqdec, ite_true, List.foldr_cons]
        rw [show @AUXLib.remove_eqdec A eq_dec x ys = ys from notin_remove eq_dec ys x hny]
      · have hxt : x ∈ ys := (List.mem_cons.mp hx).resolve_left he
        simp only [AUXLib.remove_eqdec, if_neg he, List.foldr_cons]
        rw [ih hnt hxt]
        omega

theorem list_sum_map_as_list_member_sum {A : Type u} (eq_dec : DecidableEq A)
    (l : List A) (f : A -> Int) (hn : l.Nodup) :
    AUXLib.sum (l.map f) = @sum A (fun x => x ∈ l) (finite_list_member eq_dec l) f := by
  change AUXLib.sum (l.map f) = (nodup eq_dec l).foldr (fun x acc => f x + acc) 0
  rw [nodup_fixed_point eq_dec hn]
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, AUXLib.sum, List.foldr_cons]
      congr 1
      exact ih (List.nodup_cons.mp hn).2

end SumLib
