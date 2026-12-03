import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_exchange
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem gap_clamp_exists {n budget candidateBudget:Int} {initial current candidate:List Int} (hn:2≤n)
    (hc:FeasibleBoostedDistances n budget initial current)
    (hd:FeasibleBoostedDistances n candidateBudget initial candidate)
    (hused:ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance current 0 (n-1)=budget)
    (hcused:ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance candidate 0 (n-1)=candidateBudget)
    (hgap:budget<candidateBudget)
    (hbelow:∀s,0≤s ∧ s<n → ChainIntervalDistance candidate 0 s≤ChainIntervalDistance current 0 s) :
    ∃old next,FeasibleBoostedDistances n (candidateBudget-1) initial old ∧
      FeasibleBoostedDistances n (budget+1) initial next ∧ ChainPrefixClamp n current candidate old next ∧
      ChainUnitCutPath n current next ∧
      ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance old 0 (n-1)=candidateBudget-1 := by
  have ec:=interval_empty current 0 0 (by omega)
  have ed:=interval_empty candidate 0 0 (by omega)
  obtain ⟨od,hol,hop,ho⟩:=distances_from_prefix (n:=n) (by omega)
    (fun s => min (ChainIntervalDistance current 0 s) (ChainIntervalDistance candidate 0 s+1))
    (by dsimp only; rw [ec,ed]; decide)
  obtain ⟨nd,hnl,hnp,hnext⟩:=distances_from_prefix (n:=n) (by omega)
    (fun s => max (ChainIntervalDistance current 0 s) (ChainIntervalDistance candidate 0 s+1)-1)
    (by dsimp only; rw [ec,ed]; decide)
  have cb:=(feasible_indexed ..).mp hc
  have db:=(feasible_indexed ..).mp hd
  have hstep:∀e,0≤e ∧ e<n-1 →
      (0≤ChainIntervalDistance current 0 (e+1)-ChainIntervalDistance current 0 e ∧
        ChainIntervalDistance current 0 (e+1)-ChainIntervalDistance current 0 e≤Znth e initial 0) ∧
      (0≤(ChainIntervalDistance candidate 0 (e+1)+1)-(ChainIntervalDistance candidate 0 e+1) ∧
        (ChainIntervalDistance candidate 0 (e+1)+1)-(ChainIntervalDistance candidate 0 e+1)≤Znth e initial 0) := by
    intro e he
    rw [interval_snoc current 0 e he.1,interval_snoc candidate 0 e he.1]
    have h1:=cb.2.1 e he; have h2:=db.2.1 e he
    omega
  have end1:=cb.2.2
  rw [reduction_prefix] at end1
  refine ⟨od,nd,prefix_feasible hol ?_ ?_,prefix_feasible hnl ?_ ?_,?_,⟨?_,?_⟩,?_⟩
  · intro e he
    rw [hop e he]
    exact min_steps (hstep e he).1 (hstep e he).2
  · rw [ho (n-1) ⟨by omega,by omega⟩]
    omega
  · intro e he
    rw [hnp e he]
    have hh:=max_steps (hstep e he).1 (hstep e he).2
    omega
  · rw [hnext (n-1) ⟨by omega,by omega⟩]
    omega
  · intro s hs
    exact ⟨ho s hs,by have hh:=hnext s hs; omega⟩
  · intro s hs
    have hh:=hnext s hs
    have hb:=hbelow s hs
    omega
  · rw [hnext (n-1) ⟨by omega,by omega⟩]
    omega
  · rw [ho (n-1) ⟨by omega,by omega⟩]
    omega
end
end SightseeingBus
