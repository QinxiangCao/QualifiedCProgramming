import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_arrays
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem inputs_of_forall {n m:Int} {dist times origins destinations:List Int}
    (hn:2≤n ∧ n≤1000) (hm:1≤m ∧ m≤10000) (hd:Zlength dist=n-1)
    (ht:Zlength times=m) (ho:Zlength origins=m) (he:Zlength destinations=m)
    (hd0:Forall (fun x => 0≤x) dist) (hd1:Forall (fun x => x≤100) dist)
    (ht0:Forall (fun x => 0≤x) times) (ht1:Forall (fun x => x≤100000) times)
    (ho1:Forall (fun x => 1≤x) origins) (he1:Forall (fun x => x≤n) destinations)
    (hoe:Forall2 (·<·) origins destinations) :
    SightseeingInputsBounded n m dist times origins destinations := by
  refine ⟨hn,hm,hd,ht,ho,he,?_,?_⟩
  · intro e hx
    exact ⟨(Forall_Znth _ 0 dist).mp hd0 e (by omega),(Forall_Znth _ 0 dist).mp hd1 e (by omega)⟩
  · intro p hp
    exact ⟨⟨(Forall_Znth _ 0 times).mp ht0 p (by omega),(Forall_Znth _ 0 times).mp ht1 p (by omega)⟩,
      ⟨(Forall_Znth _ 0 origins).mp ho1 p (by omega),forall2_Znth (·<·) hoe p (by omega)⟩,
      (Forall_Znth _ 0 destinations).mp he1 p (by omega)⟩

theorem forall_weaken (P Q:Int → Prop) {l:List Int} (h:Forall P l) (hp:∀x,P x → Q x) : Forall Q l := by
  induction h with
  | nil => exact .nil
  | cons hx ht ih => exact .cons (hp _ hx) ih

theorem canonical_shapes {n m:Int} {times origins destinations dist latest counts arrivals:List Int}
    (h:CanonicalBusState n m times origins destinations dist latest counts arrivals) :
    Zlength latest=n ∧ Zlength counts=n ∧ Zlength arrivals=n := ⟨h.1.1.1,h.1.2.1,h.2.1⟩

theorem progress_shapes {n m budget remaining:Int} {initial times origins destinations dist latest counts arrivals:List Int}
    (h:BoosterProgress n m budget remaining initial times origins destinations dist latest counts arrivals) :
    Zlength dist=n-1 ∧ Zlength latest=n ∧ Zlength counts=n ∧ Zlength arrivals=n :=
  ⟨h.2.2.1.1,h.1.1,h.2.1.1,h.2.2.2.1.1⟩

theorem optimized_shapes {n m budget:Int} {initial times origins destinations dist latest counts arrivals:List Int}
    (h:OptimizedBusState n m budget initial times origins destinations dist latest counts arrivals) :
    Zlength dist=n-1 ∧ Zlength latest=n ∧ Zlength counts=n ∧ Zlength arrivals=n :=
  ⟨h.2.2.1.1,h.1.1,h.2.1.1,h.2.2.2.1.1⟩
end
end SightseeingBus
