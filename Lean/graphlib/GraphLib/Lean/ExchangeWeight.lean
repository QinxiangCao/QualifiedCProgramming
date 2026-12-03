import GraphLib.reachable.Zweight

namespace GraphLib.LeanSupport
open MaxMinLib
universe u

theorem option_sum_perm {A : Type u} (f : A -> Option Int) {xs ys : List A} (h : xs.Perm ys) :
    Zlist_sum (xs.map f) = Zlist_sum (ys.map f) := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons, Zlist_sum_cons, ih]
  | swap a b xs =>
      simp only [List.map_cons, Zlist_sum_cons, Z_op_plus_assoc]
      rw [Z_op_plus_comm (f b) (f a)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem option_sum_none_of_mem {A : Type u} (f : A -> Option Int) (a : A) (xs : List A)
    (ha : a ∈ xs) (hf : f a = none) : Zlist_sum (xs.map f) = none := by
  induction xs with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b xs ih =>
      rw [List.map_cons, Zlist_sum_cons]
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hf, Z_op_plus_comm, Z_op_plus_none_r]
      · rw [ih ha, Z_op_plus_none_r]

-- Membership of the removed edge is essential: one cannot cancel infinity.
theorem option_exchange_le {A : Type u} (f : A -> Option Int) (old new whole : List A) (added removed : A)
    (hadd : whole.Perm (added :: old)) (hremove : whole.Perm (removed :: new))
    (hin : removed ∈ old) (hle : Z_op_le (f added) (f removed)) :
    Z_op_le (Zlist_sum (new.map f)) (Zlist_sum (old.map f)) := by
  have he := (option_sum_perm f hadd).symm.trans (option_sum_perm f hremove)
  simp only [List.map_cons, Zlist_sum_cons] at he
  cases hr : f removed with
  | none =>
      rw [option_sum_none_of_mem f removed old hin hr]
      exact Z_op_le_none_r _
  | some wr =>
      cases ha : f added with
      | none => simp only [ha, hr, Z_op_le] at hle
      | some wa =>
          rw [ha, hr] at he hle
          cases hn : Zlist_sum (new.map f) with
          | none =>
              cases ho : Zlist_sum (old.map f) with
              | none => trivial
              | some wy => simp only [hn, ho, Z_op_plus] at he; cases he
          | some wi =>
              cases ho : Zlist_sum (old.map f) with
              | none => trivial
              | some wy =>
                  simp only [hn, ho, Z_op_plus] at he
                  have h := Option.some.inj he
                  change wa ≤ wr at hle
                  change wi ≤ wy
                  omega

end GraphLib.LeanSupport
