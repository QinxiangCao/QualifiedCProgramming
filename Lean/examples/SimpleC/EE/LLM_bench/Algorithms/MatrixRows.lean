import SimpleC.SL.LeanPrinterPrelude
import AUXLib.ListLib

namespace SimpleC.EE.LLM_bench.Algorithms
open AUXLib

/-- Split off exactly n rows, including n empty rows when the width is zero. -/
theorem matrix_rows (n m : Int) (xs : List Int) (hn : 0 ≤ n) (hm : 0 ≤ m)
    (hlen : Zlength xs = n*m) :
    ∃ rows : List (List Int), Zlength rows = n ∧
      Forall (fun row => Zlength row = m) rows ∧ rows.flatten = xs := by
  change (xs.length : Int) = n*m at hlen
  lift n to Nat using hn
  induction n generalizing xs with
  | zero =>
    have he : xs = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [Int.natCast_zero, Int.zero_mul] at hlen
      omega
    subst xs
    exact ⟨[], rfl, Forall.nil, rfl⟩
  | succ n ih =>
    have hmul : 0 ≤ (n : Int) * m := mul_nonneg (by omega) hm
    rw [Nat.cast_succ, add_mul, one_mul] at hlen
    have hhead : Zlength (xs.take m.toNat) = m := by
      change ((xs.take m.toNat).length : Int) = m
      rw [List.length_take]
      omega
    have htail : Zlength (xs.drop m.toNat) = (n : Int) * m := by
      change ((xs.drop m.toNat).length : Int) = (n : Int) * m
      rw [List.length_drop]
      omega
    obtain ⟨rows, hr, hw, he⟩ := ih _ htail
    refine ⟨xs.take m.toNat :: rows, ?_, Forall.cons hhead hw, ?_⟩
    · rw [Zlength_cons, hr, Nat.cast_succ]
    · rw [List.flatten_cons, he, List.take_append_drop]

end SimpleC.EE.LLM_bench.Algorithms
