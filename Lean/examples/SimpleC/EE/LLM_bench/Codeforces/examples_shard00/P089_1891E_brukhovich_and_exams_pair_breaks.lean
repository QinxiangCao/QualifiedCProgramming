import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_bounds

namespace CF00P089
open AUXLib MaxMinLib
noncomputable section
open Classical

theorem pair_center_extend_iff {a : List Int} {hi : Int}
    (hn : ¬NonOnePairCenter a (hi+1) (hi-1)) (j : Int) :
    NonOnePairCenter a (hi+1) j ↔ NonOnePairCenter a hi j := by
  constructor
  · intro h
    have hj : j ≠ hi-1 := by intro he; subst j; exact hn h
    exact ⟨by have := h.1; omega,h.2⟩
  · intro h
    exact ⟨by have := h.1; omega,h.2⟩

theorem pair_selection_extend_iff {a : List Int} {hi : Int}
    (hn : ¬NonOnePairCenter a (hi+1) (hi-1)) (chosen : Int → Prop) :
    PairCenterSelection a (hi+1) chosen ↔ PairCenterSelection a hi chosen := by
  constructor
  · intro h
    exact ⟨fun j hj => (pair_center_extend_iff hn j).mp (h.1 j hj),h.2⟩
  · intro h
    exact ⟨fun j hj => (pair_center_extend_iff hn j).mpr (h.1 j hj),h.2⟩

theorem pair_count_all {a : List Int} {hi : Int} {chosen : Int → Prop}
    (h : PairCenterSelection a hi chosen) :
    Set.ncard {j : Int | (1 ≤ j ∧ j < hi-1) ∧ chosen j}=Set.ncard {j : Int | chosen j} := by
  congr 1
  ext j
  exact ⟨fun hj => hj.2,fun hj => ⟨(h.1 j hj).1,hj⟩⟩

theorem pair_prefix_no_new {a : List Int} {hi savings : Int}
    (hn : ¬NonOnePairCenter a (hi+1) (hi-1))
    (h : PairSavingsPrefix a hi savings) : PairSavingsPrefix a (hi+1) savings := by
  rcases h with ⟨chosen,⟨hs,hmax⟩,hv⟩
  have hs' := (pair_selection_extend_iff hn chosen).mpr hs
  refine ⟨chosen,⟨hs',?_⟩,?_⟩
  · intro other ho
    have ho' := (pair_selection_extend_iff hn other).mp ho
    have hm := hmax other ho'
    dsimp only at hm ⊢
    rw [pair_count_all ho',pair_count_all hs] at hm
    rw [pair_count_all ho,pair_count_all hs']
    exact hm
  · dsimp only at hv ⊢
    rw [pair_count_all hs] at hv
    rw [pair_count_all hs']
    exact hv

theorem pair_prefix_noncoprime {a : List Int} {hi savings : Int}
    (hn : ¬AdjacentCoprime a (hi-1)) (h : PairSavingsPrefix a hi savings) :
    PairSavingsPrefix a (hi+1) savings := by
  apply pair_prefix_no_new ?_ h
  intro hc
  exact hn hc.2.2.2.2.2

theorem pair_prefix_cross_one {a : List Int} {hi savings : Int}
    (hone : Znth hi a 0=1) (h : PairSavingsPrefix a hi savings) :
    PairSavingsPrefix a (hi+1) savings := by
  apply pair_prefix_no_new ?_ h
  intro hc
  have hh := hc.2.2.2.1
  have he : hi-1+1=hi := by omega
  exact hh (by simpa only [he] using hone)

theorem pair_prefix_after_one {a : List Int} {hi savings : Int}
    (hone : Znth (hi-1) a 0=1) (h : PairSavingsPrefix a hi savings) :
    PairSavingsPrefix a (hi+1) savings := by
  apply pair_prefix_no_new ?_ h
  intro hc
  exact hc.2.2.1 hone

theorem pair_suffix_restart {a : List Int} {hi : Int}
    (hi0 : 0 ≤ hi) (hv : Znth hi a 0 ≠ 1) (hb : hi=0 ∨ Znth (hi-1) a 0=1 ∨ ¬AdjacentCoprime a (hi-1)) :
    PairRunSuffix a (hi+1) 0 := by
  change (0 ≤ hi+1-0-1 ∧ hi+1-0-1 < hi+1) ∧ _
  have he : hi+1-0-1=hi := by omega
  rw [he]
  refine ⟨by omega,?_,?_,hb⟩
  · intro j hj
    have hj' : j=hi := by omega
    simpa only [hj'] using hv
  · intro j hj
    omega

end
end CF00P089
