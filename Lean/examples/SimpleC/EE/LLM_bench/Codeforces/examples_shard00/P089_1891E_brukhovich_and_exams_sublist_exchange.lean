import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_greedy_exchange

namespace CF00P089
open AUXLib
noncomputable section

theorem sorted_take_sublist {ys xs : List Int} (hsub : ys.Sublist xs)
    (hm : mono_nondec xs) : ListLib.sum (xs.take ys.length) ≤ ListLib.sum ys := by
  induction hsub with
  | slnil => exact le_refl _
  | @cons ys xs a hsub ih =>
    have htail := ((mono_nondec_cons a xs).mp hm).2
    have hs := take_shift_sum ys.length a xs hm hsub.length_le
    exact hs.trans (ih htail)
  | @cons₂ ys xs a hsub ih =>
    have htail := ((mono_nondec_cons a xs).mp hm).2
    have hs := ih htail
    change a+ListLib.sum (xs.take ys.length) ≤ a+ListLib.sum ys
    omega

theorem sorted_prefix_sublist {ys xs : List Int} (hsub : ys.Sublist xs)
    (hm : ListLib.increasing xs) :
    ListLib.sum (sublist 0 (Zlength ys) xs) ≤ ListLib.sum ys := by
  have he : sublist 0 (Zlength ys) xs=xs.take ys.length := by
    simp only [sublist,Zlength,Int.toNat_zero,List.drop_zero]
    rfl
  rw [he]
  exact sorted_take_sublist hsub ((mono_nondec_iff_increasing xs).mpr hm)

theorem stopped_greedy_sublist_exchange {xs selected : List Int} {k use next remaining initial sadness p : Int}
    (hm : ListLib.increasing xs) (hpositive : Forall (fun len => 1 ≤ len) xs)
    (hu : 0 ≤ use ∧ use ≤ k) (hg : GreedyBlockState xs next (k-use) initial remaining sadness)
    (hstop : next=Zlength xs ∨ remaining < Znth next xs 0)
    (hp : 0 ≤ p ∧ p ≤ use) (hsub : selected.Sublist xs)
    (hcost : p+ListLib.sum selected ≤ k) : p+Zlength selected ≤ use+next := by
  have hlen : Zlength selected ≤ Zlength xs := by
    have hh := hsub.length_le
    change (selected.length : Int) ≤ (xs.length : Int)
    omega
  have hnext := hg.1
  by_cases he : next=Zlength xs
  · omega
  have hnextlt : next < Zlength xs := by omega
  have hremaining := greedy_remaining_nonnegative (by omega) hg
  have hlast : remaining < Znth next xs 0 := hstop.resolve_left he
  by_contra hn
  have hnextlen : next < Zlength selected := by omega
  have hprefix := sorted_prefix_sublist hsub hm
  have hgrowth := increasing_prefix_growth hm (by omega : 0 ≤ next ∧ next ≤ Zlength selected) hlen
  have hvalue : 1 ≤ Znth next xs 0 := (Forall_Znth (fun len => 1 ≤ len) 0 xs).mp hpositive next ⟨hnext.1,hnextlt⟩
  have heq := hg.2.1
  have hdiff : use-p+1 ≤ Zlength selected-next := by omega
  have hmul := mul_le_mul_of_nonneg_right hdiff (show 0 ≤ Znth next xs 0 by omega)
  nlinarith

end
end CF00P089
