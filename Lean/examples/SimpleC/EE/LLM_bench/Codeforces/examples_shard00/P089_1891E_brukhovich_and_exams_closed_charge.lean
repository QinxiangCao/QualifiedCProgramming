import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_closed_runs

namespace CF00P089
open AUXLib
noncomputable section
open Classical
set_option maxHeartbeats 500000

def RemovedCharge (a : List Int) (chosen : Int → Prop) (edge : Int) : Sum Int Int :=
  if chosen (edge+1) then Sum.inl (edge+1) else
    let start := chainStart (fun j => chosen j ∧ RemovedEdge a chosen j) edge
    if 1 ≤ start ∧ RemovedEdge a chosen (start-1) then Sum.inr start else Sum.inl start

theorem removed_charge_target {a : List Int} {chosen : Int → Prop} {edge : Int}
    (hr : RemovedEdge a chosen edge) :
    RemovedCharge a chosen edge ∈
      (Sum.inl '' {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i}) ∪
      (Sum.inr '' {i : Int | ClosedRun a chosen i}) := by
  have he := hr.1.1
  have hcover := removed_endpoint hr
  unfold RemovedCharge
  by_cases hright : chosen (edge+1)
  · rw [if_pos hright]
    exact Or.inl ⟨edge+1,⟨by omega,hright⟩,rfl⟩
  · rw [if_neg hright]
    let start := chainStart (fun j => chosen j ∧ RemovedEdge a chosen j) edge
    have hs : ChainStart (fun j => chosen j ∧ RemovedEdge a chosen j) edge start := chainStart_spec _ he.1
    have hleft : chosen edge := hcover.resolve_right hright
    have hstart : chosen start := by
      by_cases heq : start=edge
      · simpa only [heq] using hleft
      · exact (hs.2.2 start (by have := hs.1; omega)).1
    change (if 1 ≤ start ∧ RemovedEdge a chosen (start-1) then Sum.inr start else Sum.inl start) ∈ _
    by_cases hb : 1 ≤ start ∧ RemovedEdge a chosen (start-1)
    · rw [if_pos hb]
      right
      refine ⟨start,?_,rfl⟩
      refine ⟨by have := hs.1; omega,?_,hb.2,edge,⟨hs.1.2,he.2⟩,?_,?_,hright,hr⟩
      · rcases hs.2.1 with hz | hn
        · omega
        · exact fun hc => hn ⟨hc,hb.2⟩
      · intro j hj
        by_cases heq : j=edge
        · simpa only [heq] using hleft
        · exact (hs.2.2 j (by omega)).1
      · intro j hj
        exact (hs.2.2 j hj).2
    · rw [if_neg hb]
      exact Or.inl ⟨start,⟨by have := hs.1; omega,hstart⟩,rfl⟩

theorem removed_charge_injective {a : List Int} {chosen : Int → Prop} :
    Set.InjOn (RemovedCharge a chosen) {i : Int | RemovedEdge a chosen i} := by
  intro x hx y hy heq
  have hxb := hx.1.1
  have hyb := hy.1.1
  let sx := chainStart (fun j => chosen j ∧ RemovedEdge a chosen j) x
  let sy := chainStart (fun j => chosen j ∧ RemovedEdge a chosen j) y
  have hsx : ChainStart (fun j => chosen j ∧ RemovedEdge a chosen j) x sx := chainStart_spec _ hxb.1
  have hsy : ChainStart (fun j => chosen j ∧ RemovedEdge a chosen j) y sy := chainStart_spec _ hyb.1
  by_cases hxr : chosen (x+1)
  · by_cases hyr : chosen (y+1)
    · simp only [RemovedCharge,if_pos hxr,if_pos hyr] at heq
      have hh := Sum.inl.inj heq
      omega
    · simp only [RemovedCharge,if_pos hxr,if_neg hyr] at heq
      change Sum.inl (x+1)=(if 1 ≤ sy ∧ RemovedEdge a chosen (sy-1) then Sum.inr sy else Sum.inl sy) at heq
      by_cases hb : 1 ≤ sy ∧ RemovedEdge a chosen (sy-1)
      · rw [if_pos hb] at heq
        cases heq
      · rw [if_neg hb] at heq
        have hh := Sum.inl.inj heq
        exfalso
        apply hb
        refine ⟨by omega,?_⟩
        have hi : sy-1=x := by omega
        simpa only [hi] using hx
  · by_cases hyr : chosen (y+1)
    · simp only [RemovedCharge,if_neg hxr,if_pos hyr] at heq
      change (if 1 ≤ sx ∧ RemovedEdge a chosen (sx-1) then Sum.inr sx else Sum.inl sx)=Sum.inl (y+1) at heq
      by_cases hb : 1 ≤ sx ∧ RemovedEdge a chosen (sx-1)
      · rw [if_pos hb] at heq
        cases heq
      · rw [if_neg hb] at heq
        have hh := Sum.inl.inj heq
        exfalso
        apply hb
        refine ⟨by omega,?_⟩
        have hi : sx-1=y := by omega
        simpa only [hi] using hy
    · have hxl := (removed_endpoint hx).resolve_right hxr
      have hyl := (removed_endpoint hy).resolve_right hyr
      simp only [RemovedCharge,if_neg hxr,if_neg hyr] at heq
      have he : sx=sy := by
        have hh := congrArg (Sum.elim id id) heq
        simpa only [apply_ite,Sum.elim,id_eq,ite_self] using hh
      rw [←he] at hsy
      exact chain_chosen_endpoint_unique hsx hsy hxl hyl hxr hyr

theorem removed_choices_closed_bound (a : List Int) (chosen : Int → Prop) :
    (Set.ncard {i : Int | RemovedEdge a chosen i} : Int) ≤
      (Set.ncard {i : Int | (0 ≤ i ∧ i < Zlength a) ∧ chosen i} : Int)+
      (Set.ncard {i : Int | ClosedRun a chosen i} : Int) := by
  let choices : Set Int := {i | (0 ≤ i ∧ i < Zlength a) ∧ chosen i}
  let closed : Set Int := {i | ClosedRun a chosen i}
  let left : Set (Sum Int Int) := Sum.inl '' choices
  let right : Set (Sum Int Int) := Sum.inr '' closed
  have hcf : choices.Finite := bounded_finite _ _ _
  have hrf : closed.Finite := (Set.finite_Ico 1 (Zlength a-1)).subset (fun _ h => h.1)
  have hlf : left.Finite := hcf.image _
  have hrightf : right.Finite := hrf.image _
  have hd : Disjoint left right := by
    apply Set.disjoint_left.mpr
    intro i hi hr
    obtain ⟨x,hx,rfl⟩ := hi
    obtain ⟨y,hy,he⟩ := hr
    cases he
  have hle := Set.ncard_le_ncard_of_injOn (s:={i : Int | RemovedEdge a chosen i}) (t:=left ∪ right) (RemovedCharge a chosen) (fun _ h => removed_charge_target h)
    removed_charge_injective (hlf.union hrightf)
  have hlc : left.ncard=choices.ncard := Set.ncard_image_of_injective choices Sum.inl_injective
  have hrc : right.ncard=closed.ncard := Set.ncard_image_of_injective closed Sum.inr_injective
  have hu := Set.ncard_union_eq hd hlf hrightf
  change _ ≤ ((left ∪ right).ncard) at hle
  change _ ≤ (choices.ncard : Int)+(closed.ncard : Int)
  omega

end
end CF00P089
