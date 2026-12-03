import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_sums
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

private theorem list_eq_by_Znth (a b:List Int) :
    a=b ↔ Zlength a=Zlength b ∧ ∀i,0≤i ∧ i<Zlength a → Znth i a 0=Znth i b 0 :=
  ListLib.list_eq_ext a b 0

theorem max_default_unique {A:Type} {P:A → Prop} {f:A → Int} {d a b:Int}
    (ha:max_value_of_subset_with_default (·≤·) P f d a)
    (hb:max_value_of_subset_with_default (·≤·) P f d b) : a=b := by
  exact le_antisymm (max_default_le ha (max_default_bound hb).1 (max_default_bound hb).2)
    (max_default_le hb (max_default_bound ha).1 (max_default_bound ha).2)

theorem latest_unique {n m:Int} {times origins a b:List Int}
    (ha:LatestDepartures n m times origins a) (hb:LatestDepartures n m times origins b) : a=b := by
  apply (list_eq_by_Znth a b).mpr
  refine ⟨ha.1.trans hb.1.symm,?_⟩
  intro i hi
  have hi':0≤i ∧ i<n := by rw [ha.1] at hi; exact hi
  exact max_default_unique (ha.2 i hi') (hb.2 i hi')

theorem schedule_unique {n:Int} {dist latest a b:List Int}
    (ha:BusArrivalSchedule n dist latest a) (hb:BusArrivalSchedule n dist latest b) : a=b := by
  have hpoint:∀k:Nat,(k:Int)<n → Znth (k:Int) a 0=Znth (k:Int) b 0 := by
    intro k
    induction k with
    | zero => intro hk; exact ha.2.1.trans hb.2.1.symm
    | succ k ih =>
      intro hk
      have hk':0≤(k:Int) ∧ (k:Int)<n-1 := by omega
      rcases ha.2.2 (k:Int) hk' with ⟨da,hda,hea⟩
      rcases hb.2.2 (k:Int) hk' with ⟨db,hdb,heb⟩
      have he:da=db := by rw [departure_eq_max hda,departure_eq_max hdb,ih (by omega)]
      simpa only [Nat.cast_add,Nat.cast_one] using hea.trans (by rw [he,heb])
  apply (list_eq_by_Znth a b).mpr
  refine ⟨ha.1.trans hb.1.symm,?_⟩
  intro i hi
  have he:(i.toNat:Int)=i := Int.toNat_of_nonneg hi.1
  have hh:=hpoint i.toNat (by rw [he]; rw [ha.1] at hi; exact hi.2)
  rwa [he] at hh

theorem zero_budget_identity {n:Int} {initial final:List Int} (hlen:Zlength initial=n-1)
    (hf:FeasibleBoostedDistances n 0 initial final) : final=initial := by
  rcases (feasible_indexed n 0 initial final).mp hf with ⟨hl,hbounds,hbudget⟩
  have hnonneg:∀e,0≤e ∧ e<n-1 → 0≤Znth e initial 0-Znth e final 0 := by
    intro e he; have := hbounds e he; omega
  have hs:=SumLib.sum_nonneg (fun e:Int => 0≤e ∧ e<n-1)
    (fun e => Znth e initial 0-Znth e final 0) hnonneg
  have hzero:SumLib.sum (fun e:Int => 0≤e ∧ e<n-1)
    (fun e => Znth e initial 0-Znth e final 0)=0 := by omega
  apply (list_eq_by_Znth final initial).mpr
  refine ⟨hl.trans hlen.symm,?_⟩
  intro e he
  have hb:0≤e ∧ e<n-1 := by rw [hl] at he; exact he
  have hz:=SumLib.sum_nonneg_eq_zero_elim (fun e:Int => 0≤e ∧ e<n-1)
    (fun e => Znth e initial 0-Znth e final 0) hnonneg hzero e hb
  change Znth e initial 0-Znth e final 0=0 at hz
  omega

theorem zero_budget_feasible {n:Int} {dist:List Int} (hl:Zlength dist=n-1)
    (hn:∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0) : FeasibleBoostedDistances n 0 dist dist := by
  apply (feasible_indexed n 0 dist dist).mpr
  refine ⟨hl,fun e he => ⟨hn e he,le_refl _⟩,?_⟩
  simp only [Int.sub_self,SumLib.sum_zero,le_refl]

theorem canonical_zero_optimal {n m:Int} {times origins destinations dist latest counts arrivals:List Int}
    (hc:CanonicalBusState n m times origins destinations dist latest counts arrivals)
    (hl:Zlength dist=n-1) (hn:∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0) :
    ∃total,PassengerTravelTotal m times destinations arrivals total ∧
      SightseeingMinimumTotal n m 0 dist times origins destinations total := by
  let total:=SumLib.sum (fun p:Int => 0≤p ∧ p<m)
    (fun p => Znth (Znth p destinations 0-1) arrivals 0-Znth p times 0)
  refine ⟨total,rfl,total,⟨?_,?_⟩,rfl⟩
  · exact ⟨dist,latest,arrivals,hc.1.1,zero_budget_feasible hl hn,hc.2,rfl⟩
  · intro other hother
    rcases hother with ⟨other_dist,other_latest,other_arrivals,hlatest,hfeasible,hschedule,htotal⟩
    have he1:=zero_budget_identity hl hfeasible
    have he2:=latest_unique hlatest hc.1.1
    subst other_dist
    subst other_latest
    have he3:=schedule_unique hschedule hc.2
    subst other_arrivals
    exact le_of_eq htotal.symm
end
end SightseeingBus
