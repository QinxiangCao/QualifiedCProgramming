import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_exchange
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem selected_certificate {n m budget remaining best pos:Int} {initial times origins destinations dist latest counts arrivals:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hp:BoosterProgress n m budget remaining initial times origins destinations dist latest counts arrivals)
    (hc:BestBoostChoice n dist counts latest arrivals best pos) (hb:0<best) :
    SelectedExchangeCertificate n m budget remaining initial times origins destinations dist latest counts arrivals best := by
  obtain ⟨total,ht,hmin⟩:=hp.2.2.2.2
  have hused:=budget_saturated hi hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 ht hmin hc hb
  refine ⟨by omega,total,ht,?_⟩
  intro candidate hcandidate
  obtain ⟨cd,cl,ca,hcl,hcf,hcs,hct⟩:=hcandidate
  have he:cl=latest:=latest_unique hcl hp.1
  subst cl
  have hcub:=hcf.2.2
  rw [reduction_prefix] at hcub
  by_cases hsmall:ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance cd 0 (n-1)≤budget-remaining
  · have hcf':FeasibleBoostedDistances n (budget-remaining) initial cd:=⟨hcf.1,hcf.2.1,by rw [reduction_prefix]; exact hsmall⟩
    have hlow:=minimum_lower hmin ⟨cd,latest,ca,hcl,hcf',hcs,hct⟩
    omega
  · have hcused:ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance cd 0 (n-1)=budget-remaining+1 := by omega
    obtain ⟨nd,na,nt,hfn,hsn,htn,hpath,hupper⟩:=candidate_uncross hi hp.1 hp.2.1 hp.2.2.1 hcf
      hp.2.2.2.1 hcs ht hct hmin hused hcused
    have hlow:=unit_cut_lower hi hp.1 hp.2.1 hp.2.2.1 hfn hp.2.2.2.1 hsn ht htn hmin hpath hc
    omega

theorem progress_after_repair {n m budget remaining best pos:Int}
    {initial times origins destinations dist latest counts arrivals nd na:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hp:BoosterProgress n m budget remaining initial times origins destinations dist latest counts arrivals)
    (hc:BestBoostChoice n dist counts latest arrivals best pos) (hb:0<best)
    (hdl:Zlength nd=n-1) (hal:Zlength na=n)
    (hout:ArrivalRepairOutcome n dist arrivals nd na latest pos) :
    BoosterProgress n m budget (remaining-1) initial times origins destinations nd latest counts na := by
  have hs:=choice_selected hc hb
  have hf:=feasible_repair hs.1 hs.2.2.1 hdl hp.2.2.1 hout
  have harr:=repair_schedule hs.1 hal hp.2.2.2.1 hout
  have hcert:=selected_certificate hi hp hc hb
  obtain ⟨total,ht,hbound⟩:=hcert.2
  have hdest:∀p,0≤p ∧ p<m → 2≤Znth p destinations 0 ∧ Znth p destinations 0≤n := by
    intro p hh; have hb:=hi.2.2.2.2.2.2.2 p hh; omega
  have htotal:=repair_total hs.1 hp.2.1 hdest hs.2.2.2 hout ht
  have hbudget:budget-(remaining-1)=budget-remaining+1:=by omega
  unfold BoosterProgress
  rw [hbudget]
  refine ⟨hp.1,hp.2.1,hf,harr,total-best,htotal,?_⟩
  exact ⟨total-best,⟨⟨nd,latest,na,hp.1,hf,harr,htotal⟩,fun c h => hbound c h⟩,rfl⟩
end
end SightseeingBus
