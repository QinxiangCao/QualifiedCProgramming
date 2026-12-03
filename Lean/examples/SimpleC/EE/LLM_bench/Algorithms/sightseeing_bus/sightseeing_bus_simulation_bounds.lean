import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_simulation
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem nth_past_end (l:List Int) (i:Int) (hi:Zlength l≤i) : Znth i l 0=0 := by
  have hn:l.length≤i.toNat := by simp only [Zlength,Int.ofNat_eq_coe] at hi; omega
  simp only [Znth,List.getD,List.getElem?_eq_none hn,Option.getD_none]

theorem simulation_pending_bound {n processed pending:Int} {dist latest arrivals:List Int}
    (hp:0≤processed ∧ processed≤n)
    (hd:∀e,0≤e ∧ e<n → 0≤Znth e dist 0 ∧ Znth e dist 0≤100)
    (hl:∀s,0≤s ∧ s<n → 0≤Znth s latest 0 ∧ Znth s latest 0≤100000)
    (h:ArrivalSimulationPrefix n dist latest arrivals processed pending) :
    0≤pending ∧ pending≤100000+processed*100 := by
  have hprev:∀k:Nat,(k:Int)<processed → 0≤Znth (k:Int) arrivals 0 ∧ Znth (k:Int) arrivals 0≤100000+(k:Int)*100 := by
    intro k
    induction k with
    | zero =>
      intro hk
      rcases h.1 0 ⟨by omega,by omega⟩ with ⟨_,hz⟩ | ⟨hc,_⟩
      · simpa only [Nat.cast_zero,hz] using (show 0≤(0:Int) ∧ (0:Int)≤100000+0*100 by omega)
      · omega
    | succ k ih =>
      intro hk
      have prev:=ih (by omega)
      rcases h.1 ((k:Int)+1) ⟨by omega,by omega⟩ with ⟨hz,_⟩ | ⟨_,d,hdep,he⟩
      · omega
      · have hd':=hd (k:Int) ⟨by omega,by omega⟩
        have hl':=hl (k:Int) ⟨by omega,by omega⟩
        have hmax:=departure_eq_max hdep
        rw [add_sub_cancel_right] at he hmax
        simp only [Nat.cast_add,Nat.cast_one]
        omega
  rcases h.2 with ⟨hz,he⟩ | ⟨hpos,d,hdep,he⟩
  · omega
  · have hn:((processed-1).toNat:Int)=processed-1:=by omega
    have hb:=hprev (processed-1).toNat (by omega)
    rw [hn] at hb
    have hd':=hd (processed-1) ⟨by omega,by omega⟩
    have hl':=hl (processed-1) ⟨by omega,by omega⟩
    have hmax:=departure_eq_max hdep
    omega
end
end SightseeingBus
