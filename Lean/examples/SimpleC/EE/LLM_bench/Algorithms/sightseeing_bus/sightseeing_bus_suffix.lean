import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_records
import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_scan
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem last_reset_benefit {n start:Int} {counts current next latest ac an:List Int}
    (hstart:1≤start ∧ start<n) (hp:ChainUnitCutPath n current next)
    (hsc:BusArrivalSchedule n current latest ac) (hsn:BusArrivalSchedule n next latest an)
    (hr:RecordResetStart (CutBit current next) (CutHit current next ac an) start)
    (hm:∀s,start<s ∧ s≤n-1 → ¬RecordResetStart (CutBit current next) (CutHit current next ac an) s) :
    ∃benefit,EdgeMarginalBenefit n counts latest ac (start-1) benefit ∧
      SumLib.sum (fun s:Int => start≤s ∧ s<n) (fun s => Znth s counts 0*(CutHit current next ac an s-1))= -benefit := by
  let bit:=CutBit current next
  let hit:=CutHit current next ac an
  have hb:∀s,0≤s ∧ s≤n-1 → bit s=0 ∨ bit s=1 := fun s hs => bit_boolean hp s ⟨hs.1,by omega⟩
  have hh:∀s,0≤s ∧ s≤n-1 → hit s=0 ∨ hit s=1 := fun s hs => hit_boolean hp hsc hsn s ⟨hs.1,by omega⟩
  have hsteps:∀s,0≤s ∧ s<n-1 → HitStep ac latest s (bit s) (hit s) (hit (s+1)) := hit_step hsc hsn
  have hcarry:∀s,0≤s ∧ s<n-1 → bit s=0 → hit s=0 → hit (s+1)=0 :=
    fun s hs hb hh => hit_zero_carry (hsteps s hs) hb hh
  have hend:bit (n-1)=1 := by dsimp only [bit,CutBit]; have he:=hp.2; omega
  have hz:∀s,start≤s ∧ s≤n-1 → bit s=0 → hit s=1 :=
    zero_after_last_reset_hit hb hh hcarry hend hstart.1 hm
  have hpersist:∀s,start≤s ∧ s<n-1 → hit s=1 → hit (s+1)=1 :=
    fun s hs hh => suffix_hit_persists hb (fun s hs => hit_boolean hp hsc hsn s ⟨hs.1,by omega⟩)
      hz hm hstart.1 s hs (hsteps s ⟨by omega,hs.2⟩) hh
  obtain ⟨finish,hfinish,hfr,hmin⟩:=min_n_in_range (fun s => start<s ∧ (s=n ∨ hit s=1)) n
    (by omega) ⟨n,⟨by omega,le_refl _⟩,hstart.2,Or.inl rfl⟩
  have hbefore:∀s,start≤s ∧ s<finish → hit s=0 := by
    intro s hs
    by_cases he:s=start
    · subst s; exact hr.2.2.2
    · have hbool:=hh s ⟨by omega,by omega⟩
      by_contra hn
      have hone:hit s=1:=by omega
      have hge:=hmin s ⟨by omega,by omega⟩ ⟨by omega,Or.inr hone⟩
      omega
  have hafter:∀s,finish≤s ∧ s<n → hit s=1 := by
    intro s hs
    have hfhit:hit finish=1 := by
      rcases hfinish.2 with he | hh
      · omega
      · exact hh
    exact interval_induction (P:=fun t => hit t=1) (lo:=finish) (hi:=s) hs.1 hfhit
      (fun t ht hh => hpersist t ⟨by omega,by omega⟩ hh)
  have hbusy:∀s,start≤s ∧ s<finish-1 → Znth s latest 0<Znth s ac 0 := by
    intro s hs
    have hzero:=hbefore s ⟨hs.1,by omega⟩
    have hzero':=hbefore (s+1) ⟨by omega,by omega⟩
    have hbit:bit s=1 := by
      have hh:=hb s ⟨by omega,by omega⟩
      by_contra hn
      have hzb:bit s=0:=by omega
      have hh':=hz s ⟨hs.1,by omega⟩ hzb
      omega
    have hstep:=hsteps s ⟨by omega,by omega⟩
    unfold HitStep at hstep
    omega
  have hstop:finish=n ∨ Znth (finish-1) ac 0≤Znth (finish-1) latest 0 := by
    by_cases he:finish=n
    · exact Or.inl he
    · right
      have hzero:=hbefore (finish-1) ⟨by omega,by omega⟩
      have hone:=hafter finish ⟨le_refl _,by omega⟩
      have hbit:bit (finish-1)=1 := by
        have hh:=hb (finish-1) ⟨by omega,by omega⟩
        by_contra hn
        have hzb:bit (finish-1)=0:=by omega
        have hh':=hz (finish-1) ⟨by omega,by omega⟩ hzb
        omega
      have hstep:=hsteps (finish-1) ⟨by omega,by omega⟩
      unfold HitStep at hstep
      rw [sub_add_cancel] at hstep
      omega
  let benefit:=SumLib.sum (fun s:Int => start≤s ∧ s<finish) (fun s => Znth s counts 0)
  refine ⟨benefit,?_,?_⟩
  · apply (benefit_indexed ..).mpr
    refine ⟨finish,⟨by omega,hfr.2⟩,?_,hstop,?_⟩
    · simpa only [sub_add_cancel] using hbusy
    · change benefit = SumLib.sum (fun s:Int => start-1+1≤s ∧ s<finish) (fun s => Znth s counts 0)
      rw [show start-1+1=start by omega]
  · change SumLib.sum (fun s:Int => start≤s ∧ s<n) (fun s => Znth s counts 0*(hit s-1))= -benefit
    rw [sum_Z_range_split start finish n _ ⟨by omega,hfr.2⟩]
    have hb0:SumLib.sum (fun s:Int => finish≤s ∧ s<n) (fun s => Znth s counts 0*(hit s-1))=0 := by
      apply sum_Z_range_eq_zero
      intro s hs; rw [hafter s hs]; ring
    rw [hb0,Int.add_zero]
    change _= -SumLib.sum (fun s:Int => start≤s ∧ s<finish) (fun s => Znth s counts 0)
    rw [←SumLib.sum_opp]
    apply sum_Z_range_ext
    intro s hs; rw [hbefore s hs]; ring
end
end SightseeingBus
