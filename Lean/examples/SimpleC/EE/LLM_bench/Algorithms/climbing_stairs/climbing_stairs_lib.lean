import SimpleC.SL.LeanPrinterPrelude
import Mathlib.Data.Nat.Fib.Basic

set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_lib

def IsClimbingStep (x : Int) : Prop := x = 1 ∨ x = 2
def ValidClimbingWay (n : Int) (xs : List Int) : Prop :=
  (∀ x ∈ xs, IsClimbingStep x) ∧ xs.sum = n

def climbingWays : Nat → Finset (List Int)
  | 0 => {[]}
  | 1 => {[1]}
  | n + 2 => ((climbingWays (n + 1)).image (List.cons 1)) ∪
      ((climbingWays n).image (List.cons 2))

theorem steps_sum_nonnegative (xs : List Int)
    (h : ∀ x ∈ xs, IsClimbingStep x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    have hx := h x (by exact List.mem_cons_self)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    change 0 ≤ x + xs.sum
    rcases hx with rfl | rfl <;> omega

theorem valid_zero (xs : List Int) : ValidClimbingWay 0 xs ↔ xs = [] := by
  constructor
  · intro h
    cases xs with
    | nil => rfl
    | cons x xs =>
      have hx := h.1 x List.mem_cons_self
      have ht := steps_sum_nonnegative xs (fun y hy => h.1 y (List.mem_cons_of_mem x hy))
      have he : x + xs.sum = 0 := h.2
      rcases hx with rfl | rfl <;> omega
  · rintro rfl
    exact ⟨fun _ h => False.elim (List.not_mem_nil h), rfl⟩

theorem valid_one (xs : List Int) : ValidClimbingWay 1 xs ↔ xs = [1] := by
  constructor
  · intro h
    cases xs with
    | nil => have he : (0 : Int) = 1 := h.2; omega
    | cons x xs =>
      have hx := h.1 x List.mem_cons_self
      have hs : ∀ y ∈ xs, IsClimbingStep y := fun y hy => h.1 y (List.mem_cons_of_mem x hy)
      have ht := steps_sum_nonnegative xs hs
      have he : x + xs.sum = 1 := h.2
      rcases hx with rfl | rfl
      · have hz : ValidClimbingWay 0 xs := ⟨hs, by omega⟩
        rw [(valid_zero xs).mp hz]
      · omega
  · rintro rfl
    refine ⟨?_, rfl⟩
    intro x hx
    have : x = 1 := List.mem_singleton.mp hx
    exact Or.inl this

theorem valid_cons (n a : Int) (xs : List Int) :
    ValidClimbingWay (n + 2) (a :: xs) ↔
      (a = 1 ∧ ValidClimbingWay (n + 1) xs) ∨ (a = 2 ∧ ValidClimbingWay n xs) := by
  constructor
  · intro h
    have ha := h.1 a List.mem_cons_self
    have ht : ∀ x ∈ xs, IsClimbingStep x := fun x hx => h.1 x (List.mem_cons_of_mem a hx)
    have he : a + xs.sum = n + 2 := h.2
    rcases ha with rfl | rfl
    · exact Or.inl ⟨rfl, ht, by omega⟩
    · exact Or.inr ⟨rfl, ht, by omega⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    all_goals
      refine ⟨?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · first | exact Or.inl rfl | exact Or.inr rfl
        · exact h.1 x hx
      · change _ + xs.sum = _
        have := h.2
        omega

theorem mem_climbingWays (n : Nat) (xs : List Int) :
    xs ∈ climbingWays n ↔ ValidClimbingWay n xs := by
  induction n using Nat.twoStepInduction generalizing xs with
  | zero => simpa only [climbingWays, Finset.mem_singleton] using (valid_zero xs).symm
  | one => simpa only [climbingWays, Finset.mem_singleton] using (valid_one xs).symm
  | more n ih ih1 =>
    rw [climbingWays, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    cases xs with
    | nil =>
      constructor
      · rintro (⟨ys, _, he⟩ | ⟨ys, _, he⟩) <;> cases he
      · intro h
        have he : (0 : Int) = (n + 2 : Nat) := h.2
        omega
    | cons a xs =>
      rw [show ((n + 2 : Nat) : Int) = (n : Int) + 2 by omega, valid_cons]
      constructor
      · rintro (⟨ys, hy, he⟩ | ⟨ys, hy, he⟩)
        · obtain ⟨ha, rfl⟩ := List.cons.inj he
          exact Or.inl ⟨ha.symm, by simpa only [Nat.cast_add, Nat.cast_one] using (ih1 ys).mp hy⟩
        · obtain ⟨ha, rfl⟩ := List.cons.inj he
          exact Or.inr ⟨ha.symm, (ih ys).mp hy⟩
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
        · exact Or.inl ⟨xs, (ih1 xs).mpr (by simpa only [Nat.cast_add, Nat.cast_one] using h), rfl⟩
        · exact Or.inr ⟨xs, (ih xs).mpr h, rfl⟩

theorem climbingWays_card_next (n : Nat) :
    (climbingWays (n + 2)).card = (climbingWays (n + 1)).card + (climbingWays n).card := by
  have hd : Disjoint ((climbingWays (n + 1)).image (List.cons 1))
      ((climbingWays n).image (List.cons 2)) := by
    apply Finset.disjoint_left.mpr
    intro xs h1 h2
    obtain ⟨ys, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨zs, _, he⟩ := Finset.mem_image.mp h2
    have := (List.cons.inj he).1
    norm_num at this
  rw [climbingWays, Finset.card_union_of_disjoint hd]
  rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
      Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]

theorem climbingWays_card_fib (n : Nat) : (climbingWays n).card = Nat.fib (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih ih1 =>
    rw [climbingWays_card_next, ih, ih1]
    exact (Nat.add_comm _ _).trans (Nat.fib_add_two (n := n + 1)).symm

theorem no_valid_negative (n : Int) (hn : n < 0) (xs : List Int) :
    ¬ ValidClimbingWay n xs := by
  intro h
  have hs := steps_sum_nonnegative xs h.1
  rw [h.2] at hs
  omega

/-- Cardinality of the finite set of paths, characterized by `mem_climbingWays`.
This is the finite set counted by the Rocq `ClimbingWays` specification. -/
def ClimbingWays (n : Int) : Int := if n < 0 then 0 else (climbingWays n.toNat).card
def ClimbingStairsCount (n result : Int) : Prop := result = ClimbingWays n

theorem ClimbingStairsCount_zero : ClimbingStairsCount 0 1 := rfl
theorem ClimbingStairsCount_one : ClimbingStairsCount 1 1 := rfl

theorem ClimbingWays_next (n : Int) (hn : 0 ≤ n) :
    ClimbingWays (n + 2) = ClimbingWays (n + 1) + ClimbingWays n := by
  simp only [ClimbingWays, if_neg (by omega : ¬n < 0), if_neg (by omega : ¬n + 1 < 0),
    if_neg (by omega : ¬n + 2 < 0)]
  rw [show (n + 2).toNat = n.toNat + 2 by omega, show (n + 1).toNat = n.toNat + 1 by omega,
    climbingWays_card_next, Nat.cast_add]

theorem ClimbingStairsCount_next (n prev curr : Int) (hn : 0 ≤ n)
    (hp : ClimbingStairsCount n prev) (hc : ClimbingStairsCount (n + 1) curr) :
    ClimbingStairsCount (n + 2) (prev + curr) := by
  change prev + curr = ClimbingWays (n + 2)
  rw [ClimbingWays_next n hn, hp, hc, Int.add_comm]

theorem ClimbingStairsCount_int_range_upto_45 (n result : Int)
    (hn : 0 ≤ n) (hi : n ≤ 45) (hc : ClimbingStairsCount n result) : result ≤ 2147483647 := by
  change result = ClimbingWays n at hc
  rw [hc]
  simp only [ClimbingWays, if_neg (by omega : ¬n < 0), climbingWays_card_fib]
  have hb := Nat.fib_mono (show n.toNat + 1 ≤ 46 by omega)
  have h46 : Nat.fib 46 = 1836311903 := by decide
  rw [h46] at hb
  omega

end SimpleC.EE.LLM_bench.Algorithms.climbing_stairs.climbing_stairs_lib
