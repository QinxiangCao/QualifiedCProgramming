import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_lattice
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

def ChainUnitCutPath (n:Int) (current next:List Int) : Prop :=
  (∀s,0≤s ∧ s<n → ChainIntervalDistance next 0 s=ChainIntervalDistance current 0 s ∨
    ChainIntervalDistance next 0 s=ChainIntervalDistance current 0 s-1) ∧
  ChainIntervalDistance next 0 (n-1)=ChainIntervalDistance current 0 (n-1)-1

def ChainPrefixClamp (n:Int) (current candidate old next:List Int) : Prop :=
  ∀s,0≤s ∧ s<n →
    ChainIntervalDistance old 0 s=min (ChainIntervalDistance current 0 s) (ChainIntervalDistance candidate 0 s+1) ∧
    ChainIntervalDistance next 0 s+1=max (ChainIntervalDistance current 0 s) (ChainIntervalDistance candidate 0 s+1)

theorem clamp_exists {n budget:Int} {initial current candidate:List Int} (hn:2≤n)
    (hc:FeasibleBoostedDistances n budget initial current)
    (hd:FeasibleBoostedDistances n (budget+1) initial candidate)
    (hend:ChainIntervalDistance current 0 (n-1)=ChainIntervalDistance candidate 0 (n-1)+1) :
    ∃old next,FeasibleBoostedDistances n budget initial old ∧
      FeasibleBoostedDistances n (budget+1) initial next ∧ ChainPrefixClamp n current candidate old next := by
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
  refine ⟨od,nd,prefix_feasible hol ?_ ?_,prefix_feasible hnl ?_ ?_,?_⟩
  · intro e he
    rw [hop e he]
    exact min_steps (hstep e he).1 (hstep e he).2
  · rw [ho (n-1) ⟨by omega,by omega⟩,←hend,min_self]
    exact end1
  · intro e he
    rw [hnp e he]
    have hh:=max_steps (hstep e he).1 (hstep e he).2
    omega
  · rw [hnext (n-1) ⟨by omega,by omega⟩,←hend,max_self]
    omega
  · intro s hs
    exact ⟨ho s hs,by have hh:=hnext s hs; omega⟩

theorem clamp_passenger_pair {n m tc td ot tn:Int}
    {times destinations counts latest current candidate old next ac ad ao an:List Int}
    (hp:∀p,0≤p ∧ p<m → 2≤Znth p destinations 0 ∧ Znth p destinations 0≤n)
    (hc:DestinationCounts n m destinations counts)
    (hsc:BusArrivalSchedule n current latest ac) (hsd:BusArrivalSchedule n candidate latest ad)
    (hso:BusArrivalSchedule n old latest ao) (hsn:BusArrivalSchedule n next latest an)
    (hclamp:ChainPrefixClamp n current candidate old next)
    (htc:PassengerTravelTotal m times destinations ac tc)
    (htd:PassengerTravelTotal m times destinations ad td)
    (hto:PassengerTravelTotal m times destinations ao ot)
    (htn:PassengerTravelTotal m times destinations an tn) : ot+tn≤tc+td := by
  have hpoint:∀s,1≤s ∧ s<n → Znth s ao 0+Znth s an 0≤Znth s ac 0+Znth s ad 0 := by
    intro s hs
    have hrs:0≤s ∧ s<n:=⟨by omega,hs.2⟩
    have po:=closed_profile (schedule_closed hso s hrs)
    have pn:=profile_translate (closed_profile (schedule_closed hsn s hrs)) 1
    have po':=profile_prefix_ext po (q:=fun t => min (ChainIntervalDistance current 0 t) (ChainIntervalDistance candidate 0 t+1))
      (fun t ht => (hclamp t ⟨ht.1,by omega⟩).1)
    have pn':=profile_prefix_ext pn (q:=fun t => max (ChainIntervalDistance current 0 t) (ChainIntervalDistance candidate 0 t+1))
      (fun t ht => (hclamp t ⟨ht.1,by omega⟩).2)
    exact profile_pair (by omega) (closed_profile (schedule_closed hsc s hrs))
      (profile_translate (closed_profile (schedule_closed hsd s hrs)) 1) po' pn'
  have hsum:=sum_Z_range_le 0 m
    (fun p => (Znth (Znth p destinations 0-1) ao 0-Znth p times 0)+(Znth (Znth p destinations 0-1) an 0-Znth p times 0))
    (fun p => (Znth (Znth p destinations 0-1) ac 0-Znth p times 0)+(Znth (Znth p destinations 0-1) ad 0-Znth p times 0))
    (by intro p hh
        have hb:=hp p hh
        have hx:=hpoint (Znth p destinations 0-1) ⟨by omega,by omega⟩
        dsimp only
        omega)
  rw [SumLib.sum_add,SumLib.sum_add] at hsum
  change tc=_ at htc
  change td=_ at htd
  change ot=_ at hto
  change tn=_ at htn
  omega
end
end SightseeingBus
