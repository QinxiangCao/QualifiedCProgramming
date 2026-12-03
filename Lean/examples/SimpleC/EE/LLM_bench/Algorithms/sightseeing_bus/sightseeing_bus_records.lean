import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_cut
import MaxMinLib.Interface
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem interval_induction {P:Int → Prop} {lo hi:Int} (hl:lo≤hi) (h:P lo)
    (step:∀s,lo≤s ∧ s<hi → P s → P (s+1)) : P hi := by
  have hall:∀k:Nat,lo+(k:Int)≤hi → P (lo+(k:Int)) := by
    intro k
    induction k with
    | zero => intro hk; simpa only [Nat.cast_zero,Int.add_zero] using h
    | succ k ih =>
      intro hk
      have hh:=step (lo+(k:Int)) ⟨by omega,by omega⟩ (ih (by omega))
      simpa only [Nat.cast_add,Nat.cast_one,Int.add_assoc] using hh
  have he:lo+((hi-lo).toNat:Int)=hi := by omega
  have hh:=hall (hi-lo).toNat (by omega)
  rwa [he] at hh

theorem first_one {last lo:Int} {bit:Int → Int} (hl:0≤lo ∧ lo<last) (hend:bit last=1)
    (hb:∀s,0≤s ∧ s≤last → bit s=0 ∨ bit s=1) :
    ∃start,(lo<start ∧ start≤last) ∧ bit start=1 ∧ ∀s,lo<s ∧ s<start → bit s=0 := by
  obtain ⟨start,hstart,hr,hmin⟩:=min_n_in_range (fun s => lo<s ∧ bit s=1) last (by omega)
    ⟨last,⟨by omega,le_refl _⟩,hl.2,hend⟩
  refine ⟨start,⟨hstart.1,hr.2⟩,hstart.2,?_⟩
  intro s hs
  rcases hb s ⟨by omega,by omega⟩ with hz | ho
  · exact hz
  · have hh:=hmin s ⟨by omega,by omega⟩ ⟨hs.1,ho⟩; omega

theorem reset_after_zero {last lo:Int} {bit hit:Int → Int} (hl:0≤lo ∧ lo<last)
    (hend:bit last=1) (hb:∀s,0≤s ∧ s≤last → bit s=0 ∨ bit s=1)
    (hb0:bit lo=0) (hh0:hit lo=0)
    (carry:∀s,0≤s ∧ s<last → bit s=0 → hit s=0 → hit (s+1)=0) :
    ∃start,(lo<start ∧ start≤last) ∧ RecordResetStart bit hit start := by
  obtain ⟨start,hr,hone,hbetween⟩:=first_one hl hend hb
  have hz:∀s,lo≤s ∧ s<start → bit s=0 := by
    intro s hs
    by_cases he:s=lo
    · rwa [he]
    · exact hbetween s ⟨by omega,hs.2⟩
  have hh:hit start=0 := interval_induction (P:=fun s => hit s=0) (lo:=lo) (hi:=start) (by omega) hh0
    (fun s hs hh => carry s ⟨by omega,by omega⟩ (hz s hs) hh)
  exact ⟨start,hr,by omega,hz (start-1) ⟨by omega,by omega⟩,hone,hh⟩

theorem last_reset {last:Int} {bit hit:Int → Int} (hl:1≤last)
    (hb0:bit 0=0) (hbl:bit last=1) (hh0:hit 0=0)
    (hb:∀s,0≤s ∧ s≤last → bit s=0 ∨ bit s=1)
    (carry:∀s,0≤s ∧ s<last → bit s=0 → hit s=0 → hit (s+1)=0) :
    ∃start,(1≤start ∧ start≤last) ∧ RecordResetStart bit hit start ∧
      ∀s,start<s ∧ s≤last → ¬RecordResetStart bit hit s := by
  obtain ⟨first,hr,hfirst⟩:=reset_after_zero ⟨by omega,by omega⟩ hbl hb hb0 hh0 carry
  obtain ⟨start,hs,hbound,hmax⟩:=max_n_in_range (RecordResetStart bit hit) last (by omega)
    ⟨first,⟨by omega,hr.2⟩,hfirst⟩
  refine ⟨start,⟨hs.1,hbound.2⟩,hs,?_⟩
  intro s hr hs
  have hh:=hmax s ⟨by omega,hr.2⟩ hs
  omega

theorem zero_after_last_reset_hit {last start:Int} {bit hit:Int → Int}
    (hb:∀s,0≤s ∧ s≤last → bit s=0 ∨ bit s=1)
    (hh:∀s,0≤s ∧ s≤last → hit s=0 ∨ hit s=1)
    (carry:∀s,0≤s ∧ s<last → bit s=0 → hit s=0 → hit (s+1)=0)
    (hend:bit last=1) (hstart:1≤start)
    (hmax:∀s,start<s ∧ s≤last → ¬RecordResetStart bit hit s)
    (s:Int) (hs:start≤s ∧ s≤last) (hz:bit s=0) : hit s=1 := by
  rcases hh s ⟨by omega,hs.2⟩ with hzero | hone
  · have hsl:s<last := by
      by_contra h
      have he:s=last:=by omega
      rw [he,hend] at hz
      omega
    obtain ⟨next,hr,hrst⟩:=reset_after_zero ⟨by omega,hsl⟩ hend hb hz hzero carry
    exact False.elim (hmax next ⟨by omega,hr.2⟩ hrst)
  · exact hone

theorem suffix_hit_persists {last start:Int} {bit hit:Int → Int} {arr latest:List Int}
    (hb:∀s,0≤s ∧ s≤last → bit s=0 ∨ bit s=1)
    (hh:∀s,0≤s ∧ s≤last → hit s=0 ∨ hit s=1)
    (hz:∀s,start≤s ∧ s≤last → bit s=0 → hit s=1)
    (hm:∀s,start<s ∧ s≤last → ¬RecordResetStart bit hit s)
    (hstart:1≤start) (s:Int) (hs:start≤s ∧ s<last)
    (hstep:HitStep arr latest s (bit s) (hit s) (hit (s+1))) (hone:hit s=1) : hit (s+1)=1 := by
  have hb1:=hb s ⟨by omega,by omega⟩
  have hb2:=hb (s+1) ⟨by omega,by omega⟩
  have hh2:=hh (s+1) ⟨by omega,by omega⟩
  by_contra hnot
  have hzero:hit (s+1)=0:=by omega
  have hbit:bit s=0 := by unfold HitStep at hstep; omega
  have hbitnext:bit (s+1)=1 := by
    by_contra hnot
    have hbzero:bit (s+1)=0:=by omega
    have hc:=hz (s+1) ⟨by omega,by omega⟩ hbzero
    omega
  apply hm (s+1) ⟨by omega,by omega⟩
  exact ⟨by omega,by simpa only [add_sub_cancel_right] using hbit,hbitnext,hzero⟩

theorem terminal_suffix_bound {last start:Int} {weight bit hit:Int → Int}
    (hs:1≤start ∧ start≤last) (hb:∀s,0≤s ∧ s≤last → bit s=0 ∨ bit s=1)
    (hw:∀s,0≤s ∧ s≤last → 0≤weight s)
    (hp:0≤SumLib.sum (fun s:Int => 1≤s ∧ s<start) (fun s => weight s*(hit s-bit s))) :
    SumLib.sum (fun s:Int => start≤s ∧ s<last+1) (fun s => weight s*(hit s-1))≤
      SumLib.sum (fun s:Int => 1≤s ∧ s<last+1) (fun s => weight s*(hit s-bit s)) := by
  rw [sum_Z_range_split 1 start (last+1) _ ⟨hs.1,by omega⟩]
  have hh:=sum_Z_range_le start (last+1) (fun s => weight s*(hit s-1)) (fun s => weight s*(hit s-bit s))
    (by intro s hr
        have hbit:=hb s ⟨by omega,by omega⟩
        exact mul_le_mul_of_nonneg_left (by omega) (hw s ⟨by omega,by omega⟩))
  omega
end
end SightseeingBus
