import SumLib.Sum
import SumLib.ZRange

namespace SumLib

universe u

theorem NoDup_app_intro {A : Type u} (l1 l2 : List A) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hd : ∀ x, x ∈ l1 -> x ∈ l2 -> False) : (l1 ++ l2).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨h1, h2, ?_⟩
  intro x hx y hy he
  subst y
  exact hd x hx hy

theorem NoDup_map_pair_r (x : Int) (ys : List Int) (h : ys.Nodup) :
    (ys.map (fun y => (x, y))).Nodup := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih ht⟩
      intro hy
      obtain ⟨z, hz, he⟩ := List.mem_map.mp hy
      have he' : z = y := congrArg Prod.snd he
      exact hn (he' ▸ hz)

theorem NoDup_flat_map_rect (xs ys : List Int) (hx : xs.Nodup) (hy : ys.Nodup) :
    (xs.flatMap (fun x => ys.map (fun y => (x, y)))).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hn, ht⟩ := List.nodup_cons.mp hx
      rw [List.flatMap_cons]
      apply NoDup_app_intro _ _ (NoDup_map_pair_r x ys hy) (ih ht)
      intro p hp hq
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨z, hz, hmap⟩ := List.mem_flatMap.mp hq
      obtain ⟨w, _, he⟩ := List.mem_map.mp hmap
      have he' : z = x := congrArg Prod.fst he
      exact hn (he' ▸ hz)

def Zrect (x_low x_high y_low y_high : Int) : List (Int × Int) :=
  (Zrange x_low x_high).flatMap (fun x => (Zrange y_low y_high).map (fun y => (x, y)))

instance finite_Z_rect (x_low x_high y_low y_high : Int) :
    Finite (fun p : Int × Int => (x_low ≤ p.1 ∧ p.1 < x_high) ∧
      (y_low ≤ p.2 ∧ p.2 < y_high)) where
  enum := Zrect x_low x_high y_low y_high
  enum_ok := by
    intro ⟨x, y⟩
    simp only [Zrect, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · intro ⟨hx, hy⟩
      exact ⟨x, (In_Zrange _ _ _).mp hx, y, (In_Zrange _ _ _).mp hy, rfl, rfl⟩
    · rintro ⟨x', hx, y', hy, rfl, rfl⟩
      exact ⟨(In_Zrange _ _ _).mpr hx, (In_Zrange _ _ _).mpr hy⟩
  enum_nodup := NoDup_flat_map_rect _ _ (NoDup_Zrange _ _) (NoDup_Zrange _ _)

noncomputable instance finite_Z_rect' (x_low x_high y_low y_high : Int)
    (P : Int × Int -> Prop) :
    Finite (fun p : Int × Int => (x_low ≤ p.1 ∧ p.1 < x_high) ∧
      (y_low ≤ p.2 ∧ p.2 < y_high) ∧ P p) where
  enum := (Zrect x_low x_high y_low y_high).filter (fun p => @decide (P p) (prop_dec (P p)))
  enum_ok := by
    intro p
    have hm := (finite_Z_rect x_low x_high y_low y_high).enum_ok p
    change ((x_low ≤ p.1 ∧ p.1 < x_high) ∧ (y_low ≤ p.2 ∧ p.2 < y_high)) ↔
      p ∈ Zrect x_low x_high y_low y_high at hm
    simp only [List.mem_filter, decide_eq_true_eq, ← hm, and_assoc]
  enum_nodup := NoDup_filter_bool _ _
    (NoDup_flat_map_rect _ _ (NoDup_Zrange _ _) (NoDup_Zrange _ _))

theorem fold_sum_app {A : Type u} (l1 l2 : List A) (f : A -> Int) :
    (l1 ++ l2).foldr (fun x acc => f x + acc) 0 =
    l1.foldr (fun x acc => f x + acc) 0 + l2.foldr (fun x acc => f x + acc) 0 := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih]; omega

theorem fold_Zsum_map_pair (x : Int) (ys : List Int) (f : Int -> Int -> Int) :
    (ys.map (fun y => (x, y))).foldr (fun p acc => f p.1 p.2 + acc) 0 =
    ys.foldr (fun y acc => f x y + acc) 0 := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, List.foldr_cons, ih]

theorem fold_Zsum_flat_map_rect (xs ys : List Int) (f : Int -> Int -> Int) :
    (xs.flatMap (fun x => ys.map (fun y => (x, y)))).foldr (fun p acc => f p.1 p.2 + acc) 0 =
    xs.foldr (fun x acc => ys.foldr (fun y acc => f x y + acc) 0 + acc) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.flatMap_cons, fold_sum_app, fold_Zsum_map_pair, ih]
      rfl

theorem fold_sum_zero {A : Type u} (xs : List A) :
    xs.foldr (fun _ acc => (0 : Int) + acc) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa using ih

theorem fold_sum_add {A : Type u} (xs : List A) (f g : A -> Int) :
    xs.foldr (fun x acc => f x + g x + acc) 0 =
    xs.foldr (fun x acc => f x + acc) 0 + xs.foldr (fun x acc => g x + acc) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons, ih]; omega

theorem fold_Zsum_nested_swap (xs ys : List Int) (f : Int -> Int -> Int) :
    xs.foldr (fun x acc => ys.foldr (fun y acc => f x y + acc) 0 + acc) 0 =
    ys.foldr (fun y acc => xs.foldr (fun x acc => f x y + acc) 0 + acc) 0 := by
  induction xs with
  | nil => simp only [List.foldr_nil, fold_sum_zero]
  | cons x xs ih =>
      simp only [List.foldr_cons, ih]
      exact (fold_sum_add ys (f x) (fun y => xs.foldr (fun x acc => f x y + acc) 0)).symm

theorem sum_Z_rect_nested (x_low x_high y_low y_high : Int) (f : Int -> Int -> Int) :
    sum (fun p : Int × Int => (x_low ≤ p.1 ∧ p.1 < x_high) ∧ (y_low ≤ p.2 ∧ p.2 < y_high))
      (fun p => f p.1 p.2) =
    sum (fun x => x_low ≤ x ∧ x < x_high)
      (fun x => sum (fun y => y_low ≤ y ∧ y < y_high) (fun y => f x y)) :=
  fold_Zsum_flat_map_rect _ _ _

theorem sum_Z_rect_swap (x_low x_high y_low y_high : Int) (f : Int -> Int -> Int) :
    sum (fun x => x_low ≤ x ∧ x < x_high)
      (fun x => sum (fun y => y_low ≤ y ∧ y < y_high) (fun y => f x y)) =
    sum (fun y => y_low ≤ y ∧ y < y_high)
      (fun y => sum (fun x => x_low ≤ x ∧ x < x_high) (fun x => f x y)) :=
  fold_Zsum_nested_swap _ _ _

theorem sum_Z_rect_pair_swap (x_low x_high y_low y_high : Int) (f : Int -> Int -> Int) :
    sum (fun p : Int × Int => (x_low ≤ p.1 ∧ p.1 < x_high) ∧ (y_low ≤ p.2 ∧ p.2 < y_high))
      (fun p => f p.1 p.2) =
    sum (fun p : Int × Int => (y_low ≤ p.1 ∧ p.1 < y_high) ∧ (x_low ≤ p.2 ∧ p.2 < x_high))
      (fun p => f p.2 p.1) := by
  exact (sum_Z_rect_nested x_low x_high y_low y_high f).trans
    ((sum_Z_rect_swap x_low x_high y_low y_high f).trans
      (sum_Z_rect_nested y_low y_high x_low x_high (fun y x => f x y)).symm)

end SumLib
