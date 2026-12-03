import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_initial
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem latest_bounds {n m:Int} {times origins latest:List Int} (h:LatestDepartures n m times origins latest)
    (ht:∀p,0≤p ∧ p<m → Znth p times 0≤100000) (s:Int) (hs:0≤s ∧ s<n) :
    0≤Znth s latest 0 ∧ Znth s latest 0≤100000 := by
  have hl:=h.2 s hs
  exact ⟨(max_default_bound hl).1,max_default_le hl (by omega) (fun p hp => ht p hp.1)⟩

theorem destination_bounds {n m:Int} {destinations counts:List Int} (h:DestinationCounts n m destinations counts)
    (hm:0≤m) (s:Int) (hs:0≤s ∧ s<n) : 0≤Znth s counts 0 ∧ Znth s counts 0≤m := by
  rw [h.2 s hs]
  simpa only [Int.sub_zero] using filter_count_bounds 0 m (fun p => Znth p destinations 0=s+1) hm

theorem schedule_step {n:Int} {dist latest arrivals:List Int} (h:BusArrivalSchedule n dist latest arrivals)
    (s:Int) (hs:0≤s ∧ s<n-1) :
    Znth (s+1) arrivals 0=max (Znth s arrivals 0) (Znth s latest 0)+Znth s dist 0 := by
  rcases h.2.2 s hs with ⟨d,hd,he⟩
  rw [departure_eq_max hd] at he
  exact he

theorem schedule_step_nondec {n:Int} {dist latest arrivals:List Int} (h:BusArrivalSchedule n dist latest arrivals)
    (hd:∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0) (s:Int) (hs:0≤s ∧ s<n-1) :
    Znth s arrivals 0≤Znth (s+1) arrivals 0 := by
  rw [schedule_step h s hs]
  have hh:=le_max_left (Znth s arrivals 0) (Znth s latest 0)
  have := hd s hs
  omega

theorem schedule_monotone {n:Int} {dist latest arrivals:List Int} (h:BusArrivalSchedule n dist latest arrivals)
    (hd:∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0) (i j:Int) (hi:0≤i) (hij:i≤j) (hj:j<n) :
    Znth i arrivals 0≤Znth j arrivals 0 := by
  have hnat:∀k:Nat,i+(k:Int)<n → Znth i arrivals 0≤Znth (i+(k:Int)) arrivals 0 := by
    intro k
    induction k with
    | zero => intro hk; simp only [Nat.cast_zero,Int.add_zero,le_refl]
    | succ k ih =>
      intro hk
      have hb:=schedule_step_nondec h hd (i+(k:Int)) ⟨by omega,by omega⟩
      have hp:=ih (by omega)
      have he:i+((k+1:Nat):Int)=i+(k:Int)+1 := by omega
      rw [he]
      exact le_trans hp hb
  have he:i+((j-i).toNat:Int)=j := by omega
  have hh:=hnat (j-i).toNat (by rw [he]; exact hj)
  rwa [he] at hh

theorem schedule_bounds {n:Int} {dist latest arrivals:List Int} (h:BusArrivalSchedule n dist latest arrivals)
    (hd:∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0 ∧ Znth e dist 0≤100)
    (hl:∀s,0≤s ∧ s<n → Znth s latest 0≤100000)
    (s:Int) (hs:0≤s ∧ s<n) : 0≤Znth s arrivals 0 ∧ Znth s arrivals 0≤100000+s*100 := by
  have hnat:∀k:Nat,(k:Int)<n → 0≤Znth (k:Int) arrivals 0 ∧ Znth (k:Int) arrivals 0≤100000+(k:Int)*100 := by
    intro k
    induction k with
    | zero => intro hk; simp only [Nat.cast_zero,h.2.1]; omega
    | succ k ih =>
      intro hk
      have hb:0≤(k:Int) ∧ (k:Int)<n-1 := by omega
      have hp:=ih (by omega)
      have he:=schedule_step h (k:Int) hb
      have hdist:=hd (k:Int) hb
      have hlate:=hl (k:Int) ⟨by omega,by omega⟩
      have hm:=le_max_left (Znth (k:Int) arrivals 0) (Znth (k:Int) latest 0)
      have hu:max (Znth (k:Int) arrivals 0) (Znth (k:Int) latest 0)≤100000+(k:Int)*100 :=
        max_le hp.2 (by omega)
      have he':((k+1:Nat):Int)=(k:Int)+1 := by omega
      rw [he',he]
      constructor <;> omega
  have he:(s.toNat:Int)=s := Int.toNat_of_nonneg hs.1
  have hh:=hnat s.toNat (by rw [he]; exact hs.2)
  rwa [he] at hh
end
end SightseeingBus
