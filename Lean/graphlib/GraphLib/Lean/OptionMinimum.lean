import MaxMinLib.Interface

namespace GraphLib.LeanSupport
open MaxMinLib
universe u

-- Proof bookkeeping shared by the algorithm examples; none is positive infinity.
theorem option_minimum_bound {A : Type u} {S : A -> Prop} {f : A -> Option Int} {d : Option Int}
    (h : min_value_of_subset_with_default Z_op_le S f none d) (a : A) (ha : S a) :
    Z_op_le d (f a) := by
  rcases h with ⟨⟨b, ⟨_, hb⟩, rfl⟩, _⟩ | ⟨hb, rfl⟩
  · exact hb a ha
  · exact hb a ha

theorem option_minimum_witness {A : Type u} {S : A -> Prop} {f : A -> Option Int} {d : Option Int}
    (h : min_value_of_subset_with_default Z_op_le S f none d) (hd : d ≠ none) :
    ∃ a, S a ∧ f a = d := by
  rcases h with ⟨⟨a, ⟨ha, _⟩, he⟩, _⟩ | ⟨_, he⟩
  · exact ⟨a, ha, he⟩
  · exact (hd he).elim

theorem option_minimum_intro {A : Type u} {S : A -> Prop} {f : A -> Option Int} {d : Option Int}
    (bound : ∀ a, S a -> Z_op_le d (f a))
    (witness : d ≠ none -> ∃ a, S a ∧ f a = d) :
    min_value_of_subset_with_default Z_op_le S f none d := by
  classical
  by_cases hd : d = none
  · exact Or.inr ⟨hd ▸ bound, hd⟩
  · obtain ⟨a, ha, he⟩ := witness hd
    exact Or.inl ⟨⟨a, ⟨ha, he.symm ▸ bound⟩, he⟩, Z_op_le_none_r _⟩

end GraphLib.LeanSupport
