import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_counts

namespace CF00P089
open AUXLib
noncomputable section
open Classical

theorem pair_prefix_positive {a : List Int} {old pending savings : Int}
    (hp : 0 < pending) (hr : PairRunSuffix a old pending)
    (hr' : PairRunSuffix a (old+1) (pending+1))
    (hs : PairSavingsPrefix a old savings) :
    PairSavingsPrefix a (old+1) (savings-pending/2+(pending+1)/2) := by
  let cut := old-pending
  let oldcanon := CanonicalSpaced cut (old-1)
  let newcanon := CanonicalSpaced cut old
  have hc : cut ≤ old-1 := by dsimp only [cut]; omega
  have hc' : cut ≤ old := by omega
  have hob : oldcanon ⊆ Set.Ico cut (old-1) := canonical_spaced_bounds hc
  have hnb : newcanon ⊆ Set.Ico cut old := canonical_spaced_bounds hc'
  have hov : ∀ j ∈ oldcanon, cut ≤ j ∧ NonOnePairCenter a old j := by
    intro j hj
    have hb := hob hj
    exact ⟨hb.1,run_inner hr hb⟩
  have hnv : ∀ j ∈ newcanon, cut ≤ j ∧ NonOnePairCenter a (old+1) j := by
    intro j hj
    have hb := hnb hj
    refine ⟨hb.1,run_inner hr' ?_⟩
    change cut ≤ j ∧ j < old at hb
    dsimp only [cut] at hb
    omega
  have hoc : (oldcanon.ncard : Int)=pending/2 := by
    dsimp only [oldcanon]
    rw [canonical_spaced_card hc]
    dsimp only [cut]
    congr 1
    omega
  have hnc : (newcanon.ncard : Int)=(pending+1)/2 := by
    dsimp only [newcanon]
    rw [canonical_spaced_card hc']
    dsimp only [cut]
    congr 1
    omega
  obtain ⟨best,hbest,hvalue⟩ := prefix_witness hs
  have hsplit := selection_split_count (cut:=cut) hbest
  have hupper := selection_suffix_bound hc hbest
  have hcombined := selection_suffix_replace hr hbest hov (canonical_spaced _ _)
  have hcombined_count := selection_suffix_count hbest (canonical_spaced_finite cut (old-1))
    (fun j hj => (hob hj).1)
  have hcombined_max := prefix_max_bound hs hcombined
  try dsimp only at hcombined_count hcombined_max
  rw [hcombined_count,hoc] at hcombined_max
  have hleft : (Set.ncard {j : Int | best j ∧ j < cut} : Int)+pending/2=savings := by
    have he : old-cut=pending := by dsimp only [cut]; omega
    rw [he] at hupper
    omega
  have hbest' := selection_extend (show old ≤ old+1 by omega) hbest
  have hnew := selection_suffix_replace hr hbest' hnv (canonical_spaced _ _)
  have hnew_count := selection_suffix_count hbest' (canonical_spaced_finite cut old)
    (fun j hj => (hnb hj).1)
  try dsimp only at hnew_count
  apply prefix_intro (fun j => (best j ∧ j < cut) ∨ j ∈ newcanon) hnew
  · rw [hnew_count,hnc]
    omega
  · intro other hother
    have hother_split := selection_split_count (cut:=cut) hother
    have hother_upper := selection_suffix_bound (show cut ≤ old+1-1 by omega) hother
    have hother_left := selection_restrict (old:=old) hc hother
    have hother_combined := selection_suffix_replace hr hother_left hov (canonical_spaced _ _)
    have hother_count := selection_suffix_count hother_left (canonical_spaced_finite cut (old-1))
      (fun j hj => (hob hj).1)
    have hother_max := prefix_max_bound hs hother_combined
    try dsimp only at hother_count hother_max
    rw [hother_count,hoc] at hother_max
    have hrepeat : {j : Int | (other j ∧ j < cut) ∧ j < cut}={j : Int | other j ∧ j < cut} := by
      ext j
      exact ⟨fun h => h.1,fun h => ⟨h,h.2⟩⟩
    rw [hrepeat] at hother_max
    have he : old+1-cut=pending+1 := by dsimp only [cut]; omega
    rw [he] at hother_upper
    omega

end
end CF00P089
