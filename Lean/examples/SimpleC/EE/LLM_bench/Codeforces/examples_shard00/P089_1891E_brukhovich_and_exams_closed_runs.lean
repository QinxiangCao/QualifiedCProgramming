import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_choice_edges

namespace CF00P089
open AUXLib
noncomputable section
open Classical

def ChainStart (link : Int → Prop) (endpoint start : Int) : Prop :=
  (0 ≤ start ∧ start ≤ endpoint) ∧ (start=0 ∨ ¬link (start-1)) ∧
    ∀ j, start ≤ j ∧ j < endpoint → link j

theorem chain_start_exists (link : Int → Prop) {endpoint : Int} (he : 0 ≤ endpoint) :
    ∃ start, ChainStart link endpoint start := by
  have hex : ∀ n : Nat, ∃ start, ChainStart link (n : Int) start := by
    intro n
    induction n with
    | zero => exact ⟨0,⟨by omega,Or.inl rfl,fun _ h => by omega⟩⟩
    | succ n ih =>
      by_cases hn : link (n : Int)
      · obtain ⟨start,hbounds,hboundary,hall⟩ := ih
        refine ⟨start,⟨by omega,hboundary,?_⟩⟩
        intro j hj
        by_cases hjn : j=(n : Int)
        · simpa only [hjn] using hn
        · exact hall j (by omega)
      · refine ⟨(n.succ : Int),⟨by omega,Or.inr ?_,?_⟩⟩
        · simpa only [show (n.succ : Int)-1=(n : Int) by omega] using hn
        · intro j hj
          omega
  have hh := hex endpoint.toNat
  have hcast : (endpoint.toNat : Int)=endpoint := by omega
  simpa only [hcast] using hh

def chainStart (link : Int → Prop) (endpoint : Int) : Int :=
  if h : 0 ≤ endpoint then Classical.choose (chain_start_exists link h) else 0

theorem chainStart_spec (link : Int → Prop) {endpoint : Int} (he : 0 ≤ endpoint) :
    ChainStart link endpoint (chainStart link endpoint) := by
  unfold chainStart
  rw [dif_pos he]
  exact Classical.choose_spec (chain_start_exists link he)

def ClosedRun (a : List Int) (chosen : Int → Prop) (start : Int) : Prop :=
  (1 ≤ start ∧ start < Zlength a-1) ∧ ¬chosen (start-1) ∧ RemovedEdge a chosen (start-1) ∧
    ∃ endpoint, (start ≤ endpoint ∧ endpoint < Zlength a-1) ∧
      (∀ j, start ≤ j ∧ j ≤ endpoint → chosen j) ∧
      (∀ j, start ≤ j ∧ j < endpoint → RemovedEdge a chosen j) ∧
      ¬chosen (endpoint+1) ∧ RemovedEdge a chosen endpoint

theorem chain_chosen_endpoint_unique {chosen : Int → Prop} {removed : Int → Prop} {start x y : Int}
    (hx : ChainStart (fun j => chosen j ∧ removed j) x start)
    (hy : ChainStart (fun j => chosen j ∧ removed j) y start)
    (hxc : chosen x) (hyc : chosen y) (hxn : ¬chosen (x+1)) (hyn : ¬chosen (y+1)) : x=y := by
  by_contra hn
  by_cases hxy : x < y
  · apply hxn
    by_cases he : x+1=y
    · simpa only [he] using hyc
    · exact (hy.2.2 (x+1) (by have := hx.1; omega)).1
  · apply hyn
    by_cases he : y+1=x
    · simpa only [he] using hxc
    · exact (hx.2.2 (y+1) (by have := hy.1; omega)).1

theorem closed_chosen {a : List Int} {chosen : Int → Prop} {start : Int}
    (h : ClosedRun a chosen start) : chosen start := by
  obtain ⟨endpoint,he,hc,hr,hnext,hlast⟩ := h.2.2.2
  exact hc start (by omega)

theorem closed_spaced {a : List Int} {chosen : Int → Prop} {x y : Int}
    (hx : ClosedRun a chosen x) (hy : ClosedRun a chosen y) (hn : x ≠ y) : 2 ≤ |x-y| := by
  have hxc := closed_chosen hx
  have hyc := closed_chosen hy
  have hxprev := hx.2.1
  have hyprev := hy.2.1
  by_cases hxy : x < y
  · have hn1 : y ≠ x+1 := by intro he; apply hyprev; simpa only [he,Int.add_sub_cancel] using hxc
    rw [abs_of_nonpos (by omega)]
    omega
  · have hn1 : x ≠ y+1 := by intro he; apply hxprev; simpa only [he,Int.add_sub_cancel] using hyc
    rw [abs_of_nonneg (by omega)]
    omega

end
end CF00P089
