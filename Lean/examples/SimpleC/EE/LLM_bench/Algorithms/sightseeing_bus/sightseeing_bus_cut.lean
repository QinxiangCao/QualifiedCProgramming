import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_uncross
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

def CutBit (current next:List Int) (s:Int) : Int :=
  ChainIntervalDistance current 0 s-ChainIntervalDistance next 0 s

def CutHit (current next ac an:List Int) (s:Int) : Int :=
  Znth s an 0-Znth s ac 0+CutBit current next s

def HitStep (arr latest:List Int) (s bit hit nextHit:Int) : Prop :=
  nextHit=max (Znth s arr 0+hit-bit) (Znth s latest 0)-max (Znth s arr 0) (Znth s latest 0)+bit

theorem bit_boolean {n:Int} {current next:List Int} (h:ChainUnitCutPath n current next)
    (s:Int) (hs:0≤s ∧ s<n) : CutBit current next s=0 ∨ CutBit current next s=1 := by
  have hh:=h.1 s hs
  unfold CutBit
  omega

theorem bit_zero (current next:List Int) : CutBit current next 0=0 := by
  unfold CutBit
  rw [interval_empty current 0 0 (by omega),interval_empty next 0 0 (by omega)]
  omega

theorem hit_step {n:Int} {current next latest ac an:List Int}
    (hc:BusArrivalSchedule n current latest ac) (hn:BusArrivalSchedule n next latest an)
    (s:Int) (hs:0≤s ∧ s<n-1) :
    HitStep ac latest s (CutBit current next s) (CutHit current next ac an s) (CutHit current next ac an (s+1)) := by
  unfold HitStep CutHit CutBit
  rw [interval_snoc current 0 s hs.1,interval_snoc next 0 s hs.1,
    schedule_step hc s hs,schedule_step hn s hs]
  have he:Znth s ac 0+(Znth s an 0-Znth s ac 0+(ChainIntervalDistance current 0 s-ChainIntervalDistance next 0 s))-
      (ChainIntervalDistance current 0 s-ChainIntervalDistance next 0 s)=Znth s an 0 := by omega
  rw [he]
  omega

theorem hit_step_boolean {arr latest:List Int} {s bit hit nh:Int}
    (hb:bit=0 ∨ bit=1) (hh:hit=0 ∨ hit=1) (hs:HitStep arr latest s bit hit nh) : nh=0 ∨ nh=1 := by
  unfold HitStep at hs
  omega

theorem hit_boolean {n:Int} {current next latest ac an:List Int}
    (hp:ChainUnitCutPath n current next) (hc:BusArrivalSchedule n current latest ac)
    (hn:BusArrivalSchedule n next latest an) (s:Int) (hs:0≤s ∧ s<n) :
    CutHit current next ac an s=0 ∨ CutHit current next ac an s=1 := by
  have hall:∀k:Nat,(k:Int)<n → CutHit current next ac an (k:Int)=0 ∨ CutHit current next ac an (k:Int)=1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      left
      simp only [Nat.cast_zero,CutHit,hc.2.1,hn.2.1,bit_zero,Int.sub_self,Int.zero_add]
    | succ k ih =>
      intro hk
      have hh:=hit_step_boolean (bit_boolean hp (k:Int) ⟨by omega,by omega⟩) (ih (by omega))
        (hit_step hc hn (k:Int) ⟨by omega,by omega⟩)
      simpa only [Nat.cast_add,Nat.cast_one] using hh
  have hh:=hall s.toNat (by simpa only [Int.toNat_of_nonneg hs.1] using hs.2)
  simpa only [Int.toNat_of_nonneg hs.1] using hh

theorem hit_zero_carry {arr latest:List Int} {s b h nh:Int}
    (hs:HitStep arr latest s b h nh) (hb:b=0) (hh:h=0) : nh=0 := by
  unfold HitStep at hs
  simp only [hb,hh,Int.add_zero,Int.sub_zero,Int.sub_self] at hs
  exact hs

def RecordResetStart (bit hit:Int → Int) (start:Int) : Prop :=
  1≤start ∧ bit (start-1)=0 ∧ bit start=1 ∧ hit start=0
end
end SightseeingBus
