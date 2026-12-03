import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_aggregation
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

def ChainIntervalDistance (dist:List Int) (lo hi:Int) : Int :=
  SumLib.sum (fun e:Int => lo≤e ∧ e<hi) (fun e => Znth e dist 0)
def ChainArrivalClosedForm (dist latest:List Int) (station arrival:Int) : Prop :=
  (station=0 ∧ arrival=0) ∨ (0<station ∧ max_value_of_subset_with_default (·≤·)
    (fun cut:Int => 0≤cut ∧ cut<station)
    (fun cut => Znth cut latest 0+ChainIntervalDistance dist cut station)
    (ChainIntervalDistance dist 0 station) arrival)
def ChainCutEnvelope (latest:List Int) (station:Int) (pref:Int → Int) (envelope:Int) : Prop :=
  max_value_of_subset_with_default (·≤·) (fun cut:Int => 0≤cut ∧ cut<station)
    (fun cut => Znth cut latest 0-pref cut) (-pref 0) envelope
def ChainProfileArrival (latest:List Int) (station:Int) (pref:Int → Int) (arrival:Int) : Prop :=
  (station=0 ∧ arrival=0) ∨ (0<station ∧ ∃envelope,
    ChainCutEnvelope latest station pref envelope ∧ arrival=pref station+envelope)

theorem interval_empty (dist:List Int) (lo hi:Int) (h:hi≤lo) : ChainIntervalDistance dist lo hi=0 :=
  sum_Z_range_empty lo hi _ h
theorem interval_snoc (dist:List Int) (lo hi:Int) (h:lo≤hi) :
    ChainIntervalDistance dist lo (hi+1)=ChainIntervalDistance dist lo hi+Znth hi dist 0 :=
  sum_Z_range_extend_right lo hi _ h
theorem interval_split (dist:List Int) (cut station:Int) (h:0≤cut ∧ cut≤station) :
    ChainIntervalDistance dist 0 station=ChainIntervalDistance dist 0 cut+ChainIntervalDistance dist cut station :=
  sum_Z_range_split 0 cut station _ h

theorem closed_bounds {dist latest:List Int} {s a:Int} (h:ChainArrivalClosedForm dist latest s a) :
    ChainIntervalDistance dist 0 s≤a ∧ ∀c,0≤c ∧ c<s → Znth c latest 0+ChainIntervalDistance dist c s≤a := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hs,h⟩
  · rw [interval_empty dist 0 0 (by omega)]
    exact ⟨le_refl _,fun c hc => by omega⟩
  · exact max_default_bound h

theorem closed_source {dist latest:List Int} {s a:Int} (h:ChainArrivalClosedForm dist latest s a) :
    a=ChainIntervalDistance dist 0 s ∨ ∃c,(0≤c ∧ c<s) ∧ a=Znth c latest 0+ChainIntervalDistance dist c s := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hs,h⟩
  · exact Or.inl (interval_empty dist 0 0 (by omega)).symm
  · rcases (max_default_spec _ _ _ _).mp h with ⟨_,_,he | ⟨c,hc,he⟩⟩
    · exact Or.inl he
    · exact Or.inr ⟨c,hc,he.symm⟩

theorem closed_step {dist latest:List Int} {s a:Int} (hs:0≤s)
    (h:ChainArrivalClosedForm dist latest s a) :
    ChainArrivalClosedForm dist latest (s+1) (max a (Znth s latest 0)+Znth s dist 0) := by
  have hb:=closed_bounds h
  have hatt:=closed_source h
  right
  refine ⟨by omega,(max_default_spec _ _ _ _).mpr ⟨?_,?_,?_⟩⟩
  · rw [interval_snoc dist 0 s hs]
    have hh:=le_max_left a (Znth s latest 0)
    omega
  · intro c hc
    by_cases he:c=s
    · subst c
      rw [interval_snoc dist s s (by omega),interval_empty dist s s (by omega)]
      have hh:=le_max_right a (Znth s latest 0)
      omega
    · rw [interval_snoc dist c s (by omega)]
      have hh:=hb.2 c ⟨hc.1,by omega⟩
      have hm:=le_max_left a (Znth s latest 0)
      omega
  · by_cases hl:a≤Znth s latest 0
    · right
      refine ⟨s,⟨hs,by omega⟩,?_⟩
      rw [interval_snoc dist s s (by omega),interval_empty dist s s (by omega),max_eq_right hl]
      omega
    · rw [max_eq_left (by omega)]
      rcases hatt with he | ⟨c,hc,he⟩
      · left; rw [interval_snoc dist 0 s hs,he]
      · right
        refine ⟨c,⟨hc.1,by omega⟩,?_⟩
        rw [interval_snoc dist c s (by omega),he]
        omega

theorem schedule_closed {n:Int} {dist latest arrivals:List Int} (h:BusArrivalSchedule n dist latest arrivals)
    (s:Int) (hs:0≤s ∧ s<n) : ChainArrivalClosedForm dist latest s (Znth s arrivals 0) := by
  have hh:∀k:Nat,(k:Int)<n → ChainArrivalClosedForm dist latest (k:Int) (Znth (k:Int) arrivals 0) := by
    intro k
    induction k with
    | zero => intro hk; exact Or.inl ⟨rfl,h.2.1⟩
    | succ k ih =>
      intro hk
      have hp:=closed_step (s:=(k:Int)) (by omega) (ih (by omega))
      rw [←schedule_step h (k:Int) ⟨by omega,by omega⟩] at hp
      simpa only [Nat.cast_add,Nat.cast_one] using hp
  have he:(s.toNat:Int)=s := Int.toNat_of_nonneg hs.1
  have hp:=hh s.toNat (by rw [he]; exact hs.2)
  rwa [he] at hp

theorem max_default_shift {A:Type} {P:A → Prop} {f:A → Int} {d m:Int}
    (h:max_value_of_subset_with_default (·≤·) P f d m) (shift:Int) :
    max_value_of_subset_with_default (·≤·) P (fun x => f x+shift) (d+shift) (m+shift) := by
  rcases (max_default_spec _ _ _ _).mp h with ⟨hd,hb,hatt⟩
  apply (max_default_spec _ _ _ _).mpr
  refine ⟨by omega,?_,?_⟩
  · intro a ha
    change f a+shift≤m+shift
    have hh:=hb a ha
    omega
  · rcases hatt with he | ⟨a,ha,he⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨a,ha,by change f a+shift=m+shift; omega⟩
end
end SightseeingBus
