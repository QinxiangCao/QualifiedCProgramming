import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_greedy_formula
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_sorted_selection

namespace CF00P089
open AUXLib
noncomputable section

theorem stopped_greedy_exchange {xs rs : List Int} {k use next remaining initial sadness p : Int}
    (hm : ListLib.increasing xs) (hpositive : Forall (fun len => 1 ≤ len) xs)
    (hu : 0 ≤ use ∧ use ≤ k) (hg : GreedyBlockState xs next (k-use) initial remaining sadness)
    (hstop : next=Zlength xs ∨ remaining < Znth next xs 0)
    (hp : 0 ≤ p ∧ p ≤ use) (hnd : rs.Nodup)
    (hb : ∀ r ∈ rs, 0 ≤ r ∧ r < Zlength xs)
    (hcost : p+ListLib.sum (rs.map (fun r => Znth r xs 0)) ≤ k) :
    p+Zlength rs ≤ use+next := by
  have hlen := nodup_indices_length (Zlength_nonneg xs) hnd hb
  have hnext := hg.1
  by_cases he : next=Zlength xs
  · omega
  have hnextlt : next < Zlength xs := by omega
  have hremaining := greedy_remaining_nonnegative (by omega) hg
  have hlast : remaining < Znth next xs 0 := hstop.resolve_left he
  by_contra hn
  have hnextlen : next < Zlength rs := by omega
  have hprefix := sorted_prefix_below_selected hm hnd hb
  have hgrowth := increasing_prefix_growth hm (by omega : 0 ≤ next ∧ next ≤ Zlength rs) hlen
  have hvalue : 1 ≤ Znth next xs 0 := (Forall_Znth (fun len => 1 ≤ len) 0 xs).mp hpositive next ⟨hnext.1,hnextlt⟩
  have heq := hg.2.1
  have hdiff : use-p+1 ≤ Zlength rs-next := by omega
  have hmul : (use-p+1)*Znth next xs 0 ≤ (Zlength rs-next)*Znth next xs 0 := mul_le_mul_of_nonneg_right hdiff (by omega)
  nlinarith

theorem zero_budget_next {xs : List Int} {next initial remaining sadness : Int}
    (hpositive : Forall (fun len => 1 ≤ len) xs)
    (hg : GreedyBlockState xs next 0 initial remaining sadness) : next=0 := by
  have hr := greedy_remaining_nonnegative (le_refl 0) hg
  have hpos : Forall (fun len => 1 ≤ len) (sublist 0 next xs) := by
    apply (Forall_Znth (fun len => 1 ≤ len) 0 (sublist 0 next xs)).mpr
    intro i hi
    have hl : Zlength (sublist 0 next xs)=next := ListLib.Zlength_sublist0 next xs hg.1
    rw [hl] at hi
    rw [Znth_sublist 0 0 i next xs (le_refl 0) (by omega),add_zero]
    exact (Forall_Znth (fun len => 1 ≤ len) 0 xs).mp hpositive i (by have := hg.1; omega)
  have hs := sum_lower_bound hpos
  have hl : Zlength (sublist 0 next xs)=next := ListLib.Zlength_sublist0 next xs hg.1
  rw [hl,mul_one] at hs
  have hb := hg.2.1
  have hn := hg.1.1
  omega

end
end CF00P089
