import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_closed_runs
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_counts

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

def Pairish (a : List Int) (chosen : Int → Prop) (start : Int) : Prop :=
  ClosedRun a chosen start ∧ Znth start a 0 ≠ 1 ∧ Znth (start+1) a 0 ≠ 1

def FullBlockStart (a : List Int) (chosen : Int → Prop) (lo : Int) : Prop :=
  ∃ hi, InteriorOneBlock a lo hi ∧ ∀ j, lo ≤ j ∧ j < hi → chosen j

theorem removed_left_nonone {a : List Int} {chosen : Int → Prop} {i : Int}
    (h : RemovedEdge a chosen i) (hn : ¬chosen i) (hc : chosen (i+1)) : Znth i a 0 ≠ 1 := by
  intro hv
  apply h.2
  refine ⟨h.1.1,?_⟩
  rw [if_neg hn,if_pos hc,hv]
  decide

theorem removed_right_nonone {a : List Int} {chosen : Int → Prop} {i : Int}
    (h : RemovedEdge a chosen i) (hc : chosen i) (hn : ¬chosen (i+1)) : Znth (i+1) a 0 ≠ 1 := by
  intro hv
  apply h.2
  refine ⟨h.1.1,?_⟩
  rw [if_pos hc,if_neg hn,hv]
  decide

theorem pairish_selection (a : List Int) (chosen : Int → Prop) :
    PairCenterSelection a (Zlength a) (Pairish a chosen) := by
  constructor
  · intro start h
    obtain ⟨hclosed,hv,hnext⟩ := h
    have hchosen := closed_chosen hclosed
    have hprev : Znth (start-1) a 0 ≠ 1 := removed_left_nonone hclosed.2.2.1 hclosed.2.1
      (by simpa only [Int.sub_add_cancel] using hchosen)
    obtain ⟨endpoint,he,hall,hremoved,hn,hend⟩ := hclosed.2.2.2
    have hedge : AdjacentCoprime a start := by
      by_cases hh : start=endpoint
      · simpa only [←hh] using hend.1
      · exact (hremoved start (by omega)).1
    exact ⟨hclosed.1,hprev,hv,hnext,hclosed.2.2.1.1,hedge⟩
  · intro x y hx hy hn
    exact closed_spaced hx.1 hy.1 hn

theorem first_nonone {a : List Int} {lo last : Int}
    (hlo : Znth lo a 0=1) (hl : lo < last) (hlast : Znth last a 0 ≠ 1) :
    ∃ hi, (lo < hi ∧ hi ≤ last) ∧ Znth hi a 0 ≠ 1 ∧
      ∀ j, lo ≤ j ∧ j < hi → Znth j a 0=1 := by
  let s : Set Int := {j | lo < j ∧ j ≤ last ∧ Znth j a 0 ≠ 1}
  have hsf : s.Finite := (Set.finite_Icc (lo+1) last).subset (fun _ h => ⟨by have := h.1; omega,h.2.1⟩)
  have hne : s.Nonempty := ⟨last,hl,le_refl _,hlast⟩
  obtain ⟨hi,hhi,hmin⟩ := Set.exists_min_image s id hsf hne
  refine ⟨hi,⟨hhi.1,hhi.2.1⟩,hhi.2.2,?_⟩
  intro j hj
  by_cases he : j=lo
  · simpa only [he] using hlo
  by_contra hn
  have hm := hmin j (show j ∈ s from ⟨by omega,by have := hhi.2.1; omega,hn⟩)
  change hi ≤ j at hm
  omega

def closedBlockStart (a : List Int) (start : Int) : Int :=
  if Znth start a 0=1 then start else start+1

theorem closed_block_start_bounds (a : List Int) (start : Int) :
    start ≤ closedBlockStart a start ∧ closedBlockStart a start ≤ start+1 := by
  unfold closedBlockStart
  split_ifs <;> omega

theorem closed_nonpair_full_block {a : List Int} {chosen : Int → Prop} {start : Int}
    (h : ClosedRun a chosen start) (hn : ¬Pairish a chosen start) :
    FullBlockStart a chosen (closedBlockStart a start) := by
  obtain ⟨endpoint,he,hall,hremoved,hnext,hend⟩ := h.2.2.2
  have hc := closed_chosen h
  have hleft : Znth (start-1) a 0 ≠ 1 := removed_left_nonone h.2.2.1 h.2.1
    (by simpa only [Int.sub_add_cancel] using hc)
  have hendc := hall endpoint (by omega)
  have hendv := removed_right_nonone hend hendc hnext
  let lo := closedBlockStart a start
  have hlb := closed_block_start_bounds a start
  change start ≤ lo ∧ lo ≤ start+1 at hlb
  have hlone : Znth lo a 0=1 := by
    by_cases hv : Znth start a 0=1
    · simpa only [lo,closedBlockStart,if_pos hv] using hv
    · have hvnext : Znth (start+1) a 0=1 := by by_contra hn'; exact hn ⟨h,hv,hn'⟩
      simpa only [lo,closedBlockStart,if_neg hv] using hvnext
  have hlleft : Znth (lo-1) a 0 ≠ 1 := by
    by_cases hv : Znth start a 0=1
    · simpa only [lo,closedBlockStart,if_pos hv] using hleft
    · simpa only [lo,closedBlockStart,if_neg hv,Int.add_sub_cancel] using hv
  have hllast : lo < endpoint+1 := by
    by_contra hnot
    have heq : lo=endpoint+1 := by omega
    exact hendv (by simpa only [heq] using hlone)
  obtain ⟨hi,hhi,hv,ones⟩ := first_nonone hlone hllast hendv
  refine ⟨hi,⟨by have := h.1; omega,by omega,hlleft,hv,ones⟩,?_⟩
  intro j hj
  exact hall j (by omega)

theorem closed_block_start_injective {a : List Int} {chosen : Int → Prop} :
    Set.InjOn (closedBlockStart a) {i : Int | ClosedRun a chosen i} := by
  intro x hx y hy he
  by_contra hn
  have hspace := closed_spaced hx hy hn
  have hxb := closed_block_start_bounds a x
  have hyb := closed_block_start_bounds a y
  have habs : |x-y| ≤ 1 := abs_le.mpr (by omega)
  omega

end
end CF00P089
