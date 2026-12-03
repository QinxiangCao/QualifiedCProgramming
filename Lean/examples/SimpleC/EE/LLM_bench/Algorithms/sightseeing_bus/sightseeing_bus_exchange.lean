import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_suffix
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_truncate
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_saturation
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem choice_bounds {n best pos e benefit:Int} {dist counts latest arr:List Int}
    (h:BestBoostChoice n dist counts latest arr best pos) (he:0≤e ∧ e<n-1)
    (hd:0<Znth e dist 0) (hb:EdgeMarginalBenefit n counts latest arr e benefit) : benefit≤best :=
  (max_default_bound h.1).2 (e,benefit) ⟨he,he.2,hd,hb⟩

theorem unit_cut_lower {n m budget tc tn best pos:Int} {initial times origins destinations latest counts current next ac an:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hl:LatestDepartures n m times origins latest) (hc:DestinationCounts n m destinations counts)
    (hfc:FeasibleBoostedDistances n budget initial current)
    (hfn:FeasibleBoostedDistances n (budget+1) initial next)
    (hsc:BusArrivalSchedule n current latest ac) (hsn:BusArrivalSchedule n next latest an)
    (htc:PassengerTravelTotal m times destinations ac tc) (htn:PassengerTravelTotal m times destinations an tn)
    (hm:SightseeingMinimumTotal n m budget initial times origins destinations tc)
    (hp:ChainUnitCutPath n current next) (hchoice:BestBoostChoice n current counts latest ac best pos) : tc-best≤tn := by
  let bit:=CutBit current next
  let hit:=CutHit current next ac an
  have hb:∀s,0≤s ∧ s≤n-1 → bit s=0 ∨ bit s=1 := fun s hs => bit_boolean hp s ⟨hs.1,by omega⟩
  have hh:∀s,0≤s ∧ s≤n-1 → hit s=0 ∨ hit s=1 := fun s hs => hit_boolean hp hsc hsn s ⟨hs.1,by omega⟩
  have hcarry:∀s,0≤s ∧ s<n-1 → bit s=0 → hit s=0 → hit (s+1)=0 :=
    fun s hs hb hh => hit_zero_carry (hit_step hsc hsn s hs) hb hh
  have hb0:bit 0=0:=bit_zero current next
  have hbl:bit (n-1)=1 := by dsimp only [bit,CutBit]; have he:=hp.2; omega
  have hh0:hit 0=0 := by dsimp only [hit,CutHit]; rw [hsn.2.1,hsc.2.1,bit_zero]; omega
  obtain ⟨start,hr,hrst,hmax⟩:=last_reset (last:=n-1) (bit:=bit) (hit:=hit) (by have := hi.1.1; omega) hb0 hbl hh0 hb hcarry
  have hprefix:=reset_prefix_nonnegative hi hl hc hfc hfn hsc hsn htc hm ⟨hr.1,by omega⟩ hrst
  have hweight:∀s,0≤s ∧ s≤n-1 → 0≤Znth s counts 0 := by
    intro s hs
    rw [hc.2 s ⟨hs.1,by omega⟩]
    exact SumLib.sum_nonneg _ _ (fun _ _ => by omega)
  have htail:=terminal_suffix_bound hr hb hweight hprefix
  obtain ⟨benefit,hbenefit,heffect⟩:=last_reset_benefit ⟨hr.1,by omega⟩ hp hsc hsn hrst hmax
  have hpositive:0<Znth (start-1) current 0 := by
    have hbefore:=hrst.2.1
    have hat:=hrst.2.2.1
    dsimp only [bit,CutBit] at hbefore hat
    have h1:=interval_snoc current 0 (start-1) (by omega)
    have h2:=interval_snoc next 0 (start-1) (by omega)
    rw [sub_add_cancel] at h1 h2
    have hn:=((feasible_indexed ..).mp hfn).2.1 (start-1) ⟨by omega,by omega⟩
    omega
  have hbest:=choice_bounds hchoice ⟨by omega,by omega⟩ hpositive hbenefit
  have hdest:∀p,0≤p ∧ p<m → 2≤Znth p destinations 0 ∧ Znth p destinations 0≤n := by
    intro p hh; have hb:=hi.2.2.2.2.2.2.2 p hh; omega
  have htc':=passenger_weighted hc hdest htc
  have htn':=passenger_weighted hc hdest htn
  have hdiff:tn-tc=SumLib.sum (fun s:Int => 1≤s ∧ s<n) (fun s => Znth s counts 0*(hit s-bit s)) := by
    rw [htn',htc']
    have he:SumLib.sum (fun s:Int => 1≤s ∧ s<n) (fun s => Znth s counts 0*(hit s-bit s))=
        SumLib.sum (fun s:Int => 1≤s ∧ s<n) (fun s => Znth s counts 0*Znth s an 0)-
        SumLib.sum (fun s:Int => 1≤s ∧ s<n) (fun s => Znth s counts 0*Znth s ac 0) := by
      rw [←SumLib.sum_sub]
      apply sum_Z_range_ext
      intro s hs
      dsimp only [hit,bit,CutHit]
      ring
    rw [he]
    omega
  rw [sub_add_cancel] at htail
  change SumLib.sum (fun s:Int => start≤s ∧ s<n) (fun s => Znth s counts 0*(hit s-1))= -benefit at heffect
  rw [heffect,←hdiff] at htail
  omega
end
end SightseeingBus
