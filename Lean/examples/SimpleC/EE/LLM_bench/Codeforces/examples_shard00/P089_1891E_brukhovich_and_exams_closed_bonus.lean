import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_closed_blocks

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem full_block_start_finite (a : List Int) (chosen : Int → Prop) :
    {lo : Int | FullBlockStart a chosen lo}.Finite := by
  apply (Set.finite_Ico 1 (Zlength a)).subset
  intro lo hlo
  obtain ⟨hi,hb,hc⟩ := hlo
  have hh := hb.1
  have hn := hb.2.1
  change 1 ≤ lo ∧ lo < Zlength a
  omega

theorem closed_bonus_bound (a : List Int) (chosen : Int → Prop) :
    (Set.ncard {i : Int | ClosedRun a chosen i} : Int) ≤
      (Set.ncard {i : Int | Pairish a chosen i} : Int)+
      (Set.ncard {i : Int | FullBlockStart a chosen i} : Int) := by
  let closed : Set Int := {i | ClosedRun a chosen i}
  let pairs : Set Int := {i | Pairish a chosen i}
  let full : Set Int := {i | FullBlockStart a chosen i}
  have hclosed : closed.Finite := (Set.finite_Ico 1 (Zlength a-1)).subset (fun _ h => h.1)
  have hfull : full.Finite := full_block_start_finite a chosen
  have hsub : pairs ⊆ closed := fun _ h => h.1
  have hpart := Set.ncard_diff_add_ncard_of_subset hsub hclosed
  have hmap : ∀ i ∈ closed \ pairs, closedBlockStart a i ∈ full := by
    intro i hi
    exact closed_nonpair_full_block hi.1 hi.2
  have hinj : Set.InjOn (closedBlockStart a) (closed \ pairs) := by
    intro x hx y hy he
    exact closed_block_start_injective hx.1 hy.1 he
  have hbound := Set.ncard_le_ncard_of_injOn (closedBlockStart a) hmap hinj hfull
  change (closed.ncard : Int) ≤ (pairs.ncard : Int)+(full.ncard : Int)
  omega

end
end CF00P089
