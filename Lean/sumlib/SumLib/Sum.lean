import AUXLib.ListLib.Base

namespace SumLib

universe u

noncomputable def prop_dec (P : Prop) : Decidable P := Classical.propDecidable P

class Finite {A : Type u} (P : A -> Prop) where
  enum : List A
  enum_ok : ∀ x, P x ↔ x ∈ enum
  enum_nodup : enum.Nodup

export Finite (enum_ok enum_nodup)

abbrev enum {A : Type u} {P : A -> Prop} [h : Finite P] : List A := h.enum

@[match_pattern] abbrev Build_Finite (A : Type u) (P : A -> Prop) (enum : List A)
    (enum_ok : ∀ x, P x ↔ x ∈ enum) (enum_nodup : enum.Nodup) : Finite P :=
  ⟨enum, enum_ok, enum_nodup⟩

def sum {A : Type u} (P : A -> Prop) [_finite : Finite P] (f : A -> Int) : Int :=
  (enum (P := P)).foldr (fun x acc => f x + acc) 0

theorem NoDup_filter_bool {A : Type u} (p : A -> Bool) (xs : List A)
    (h : xs.Nodup) : (xs.filter p).Nodup :=
  h.filter p

theorem sum_ext {A : Type u} (P : A -> Prop) [_finite : Finite P] (f g : A -> Int)
    (h : ∀ x, P x -> f x = g x) : sum P f = sum P g := by
  unfold sum
  have hmem : ∀ x, x ∈ enum (P := P) -> P x := fun x hx => (enum_ok x).mpr hx
  generalize enum (P := P) = xs at *
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldr_cons]
      rw [h x (hmem x (by simp)), ih (fun y hy => hmem y (by simp [hy]))]

theorem sum_zero {A : Type u} (P : A -> Prop) [_finite : Finite P] :
    sum P (fun _ => 0) = 0 := by
  unfold sum
  induction enum (P := P) with
  | nil => rfl
  | cons x xs ih => simpa using ih

theorem sum_factor_l {A : Type u} (P : A -> Prop) [_finite : Finite P]
    (c : Int) (f : A -> Int) : sum P (fun x => c * f x) = c * sum P f := by
  unfold sum
  induction enum (P := P) with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, ih, Int.mul_add]

theorem sum_factor_r {A : Type u} (P : A -> Prop) [_finite : Finite P]
    (c : Int) (f : A -> Int) : sum P (fun x => f x * c) = sum P f * c := by
  unfold sum
  induction enum (P := P) with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, ih, Int.add_mul]

theorem sum_add {A : Type u} (P : A -> Prop) [_finite : Finite P] (f g : A -> Int) :
    sum P (fun x => f x + g x) = sum P f + sum P g := by
  unfold sum
  induction enum (P := P) with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons]; rw [ih]; omega

theorem sum_opp {A : Type u} (P : A -> Prop) [_finite : Finite P] (f : A -> Int) :
    sum P (fun x => -f x) = -sum P f := by
  unfold sum
  induction enum (P := P) with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons]; rw [ih]; omega

theorem sum_sub {A : Type u} (P : A -> Prop) [_finite : Finite P] (f g : A -> Int) :
    sum P (fun x => f x - g x) = sum P f - sum P g := by
  unfold sum
  induction enum (P := P) with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons]; rw [ih]; omega

theorem sum_nonneg {A : Type u} (P : A -> Prop) [_finite : Finite P] (f : A -> Int)
    (h : ∀ x, P x -> 0 ≤ f x) : 0 ≤ sum P f := by
  unfold sum
  have hm : ∀ x, x ∈ enum (P := P) -> 0 ≤ f x := fun x hx => h x ((enum_ok x).mpr hx)
  generalize enum (P := P) = xs at *
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := hm x (by simp)
      have ht := ih (fun y hy => hm y (by simp [hy]))
      simp only [List.foldr_cons]
      omega

theorem sum_le {A : Type u} (P : A -> Prop) [_finite : Finite P] (f g : A -> Int)
    (h : ∀ x, P x -> f x ≤ g x) : sum P f ≤ sum P g := by
  have hz := sum_nonneg P (fun x => g x - f x) (fun x hx => by
    dsimp
    have := h x hx
    omega)
  rw [sum_sub] at hz
  omega

theorem sum_nonneg_eq_zero_elim {A : Type u} (P : A -> Prop) [_finite : Finite P]
    (f : A -> Int) (h : ∀ x, P x -> 0 ≤ f x) (hs : sum P f = 0)
    (x : A) (hx : P x) : f x = 0 := by
  have hm : ∀ y, y ∈ enum (P := P) -> 0 ≤ f y := fun y hy => h y ((enum_ok y).mpr hy)
  have hin : x ∈ enum (P := P) := (enum_ok x).mp hx
  unfold sum at hs
  have nonneg : ∀ xs : List A, (∀ y, y ∈ xs -> 0 ≤ f y) ->
      0 ≤ xs.foldr (fun y acc => f y + acc) 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ih =>
        intro hy
        have hh := hy y (by simp)
        have ht := ih (fun z hz => hy z (by simp [hz]))
        simp only [List.foldr_cons]
        omega
  generalize enum (P := P) = xs at *
  induction xs with
  | nil => simp at hin
  | cons y ys ih =>
      have hy := hm y (by simp)
      have hmt : ∀ z, z ∈ ys -> 0 ≤ f z := fun z hz => hm z (by simp [hz])
      have ht := nonneg ys hmt
      simp only [List.foldr_cons] at hs
      rcases List.mem_cons.mp hin with rfl | hin
      · omega
      · exact ih (by omega) hmt hin

end SumLib
