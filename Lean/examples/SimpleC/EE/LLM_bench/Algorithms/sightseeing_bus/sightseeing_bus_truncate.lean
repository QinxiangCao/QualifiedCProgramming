import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_cut
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem reset_truncate {n budget start:Int} {initial current next latest ac an:List Int}
    (hstart:1≤start ∧ start<n)
    (hfc:FeasibleBoostedDistances n budget initial current)
    (hfn:FeasibleBoostedDistances n (budget+1) initial next)
    (hsc:BusArrivalSchedule n current latest ac) (hsn:BusArrivalSchedule n next latest an)
    (hr:RecordResetStart (CutBit current next) (CutHit current next ac an) start) :
    ∃td ta,FeasibleBoostedDistances n budget initial td ∧ BusArrivalSchedule n td latest ta ∧
      ∀s,0≤s ∧ s<n → Znth s ta 0=if s<start then Znth s an 0 else Znth s ac 0 := by
  let p:=fun s => if s<start then ChainIntervalDistance next 0 s else ChainIntervalDistance current 0 s
  have hz:p 0=0 := by
    dsimp only [p]
    rw [if_pos (by omega)]
    exact interval_empty next 0 0 (by omega)
  obtain ⟨td,hlen,hpoint,hpref⟩:=distances_from_prefix (n:=n) (by omega) p hz
  obtain ⟨ta,halen,haval⟩:=indexed_list_exists n (by omega)
    (fun s => if s<start then Znth s an 0 else Znth s ac 0)
  have cb:=(feasible_indexed ..).mp hfc
  have nb:=(feasible_indexed ..).mp hfn
  have hbefore:=hr.2.1
  have hat:=hr.2.2.1
  have hhit:=hr.2.2.2
  unfold CutHit at hhit
  unfold CutBit at hbefore hat hhit
  have hdist:∀e,0≤e ∧ e<n-1 → Znth e td 0=if e+1<start then Znth e next 0 else Znth e current 0 := by
    intro e he
    rw [hpoint e he]
    dsimp only [p]
    by_cases hh:e+1<start
    · rw [if_pos hh,if_pos (by omega),interval_snoc next 0 e he.1,if_pos hh]
      omega
    · rw [if_neg hh,if_neg hh]
      by_cases hs:e<start
      · rw [if_pos hs]
        have heq:e=start-1:=by omega
        have hi:=interval_snoc current 0 e he.1
        have hbefore':ChainIntervalDistance current 0 e-ChainIntervalDistance next 0 e=0 := by rwa [heq]
        omega
      · rw [if_neg hs,interval_snoc current 0 e he.1]
        omega
  have hf:FeasibleBoostedDistances n budget initial td := by
    apply prefix_feasible hlen
    · intro e he
      rw [hdist e he]
      split_ifs
      · exact nb.2.1 e he
      · exact cb.2.1 e he
    · rw [hpref (n-1) ⟨by omega,by omega⟩]
      dsimp only [p]
      rw [if_neg (by omega)]
      have hh:=cb.2.2
      rwa [reduction_prefix] at hh
  have hs:BusArrivalSchedule n td latest ta := by
    refine ⟨halen,?_,?_⟩
    · rw [haval 0 ⟨by omega,by omega⟩,if_pos (by omega),hsn.2.1]
    · intro e he
      refine ⟨max (Znth e ta 0) (Znth e latest 0),departure_max _ _ _,?_⟩
      rw [haval (e+1) ⟨by omega,by omega⟩,haval e ⟨he.1,by omega⟩,hdist e he]
      by_cases hb:e+1<start
      · rw [if_pos hb,if_pos (by omega),if_pos hb]
        exact schedule_step hsn e he
      · rw [if_neg hb,if_neg hb]
        by_cases hepre:e<start
        · rw [if_pos hepre]
          have heq:e+1=start:=by omega
          have heprev:e=start-1:=by omega
          have hcn:=interval_snoc current 0 e he.1
          have hnn:=interval_snoc next 0 e he.1
          have hns:=schedule_step hsn e he
          rw [heq] at hcn hnn hns ⊢
          have hbp:ChainIntervalDistance current 0 e-ChainIntervalDistance next 0 e=0 := by rwa [heprev]
          omega
        · rw [if_neg hepre]
          exact schedule_step hsc e he
  exact ⟨td,ta,hf,hs,haval⟩

theorem reset_prefix_nonnegative {n m budget currentTotal start:Int}
    {initial times origins destinations counts latest current next ac an:List Int}
    (hi:SightseeingInputsBounded n m initial times origins destinations)
    (hl:LatestDepartures n m times origins latest) (hc:DestinationCounts n m destinations counts)
    (hfc:FeasibleBoostedDistances n budget initial current)
    (hfn:FeasibleBoostedDistances n (budget+1) initial next)
    (hsc:BusArrivalSchedule n current latest ac) (hsn:BusArrivalSchedule n next latest an)
    (ht:PassengerTravelTotal m times destinations ac currentTotal)
    (hm:SightseeingMinimumTotal n m budget initial times origins destinations currentTotal)
    (hstart:1≤start ∧ start<n)
    (hr:RecordResetStart (CutBit current next) (CutHit current next ac an) start) :
    0≤SumLib.sum (fun s:Int => 1≤s ∧ s<start)
      (fun s => Znth s counts 0*(CutHit current next ac an s-CutBit current next s)) := by
  obtain ⟨td,ta,hf,hs,haval⟩:=reset_truncate hstart hfc hfn hsc hsn hr
  let tt:=SumLib.sum (fun p:Int => 0≤p ∧ p<m) (fun p => Znth (Znth p destinations 0-1) ta 0-Znth p times 0)
  have htt:PassengerTravelTotal m times destinations ta tt:=rfl
  have hlo:=minimum_lower hm ⟨td,latest,ta,hl,hf,hs,htt⟩
  have hp:∀p,0≤p ∧ p<m → 2≤Znth p destinations 0 ∧ Znth p destinations 0≤n := by
    intro p hh; have hb:=hi.2.2.2.2.2.2.2 p hh; omega
  have htc:=passenger_weighted hc hp ht
  have htt':=passenger_weighted hc hp htt
  have hsum:SumLib.sum (fun s:Int => 1≤s ∧ s<n) (fun s => Znth s counts 0*Znth s ta 0)-
      SumLib.sum (fun s:Int => 1≤s ∧ s<n) (fun s => Znth s counts 0*Znth s ac 0)=
      SumLib.sum (fun s:Int => 1≤s ∧ s<start)
        (fun s => Znth s counts 0*(CutHit current next ac an s-CutBit current next s)) := by
    rw [←SumLib.sum_sub,sum_Z_range_split 1 start n _ ⟨hstart.1,by omega⟩]
    have hleft:SumLib.sum (fun s:Int => 1≤s ∧ s<start)
        (fun s => Znth s counts 0*Znth s ta 0-Znth s counts 0*Znth s ac 0)=
        SumLib.sum (fun s:Int => 1≤s ∧ s<start)
          (fun s => Znth s counts 0*(CutHit current next ac an s-CutBit current next s)) := by
      apply sum_Z_range_ext
      intro s hh
      rw [haval s ⟨by omega,by omega⟩,if_pos hh.2]
      unfold CutHit
      ring
    have hright:SumLib.sum (fun s:Int => start≤s ∧ s<n)
        (fun s => Znth s counts 0*Znth s ta 0-Znth s counts 0*Znth s ac 0)=0 := by
      apply sum_Z_range_eq_zero
      intro s hh
      rw [haval s ⟨by omega,hh.2⟩,if_neg (by omega),Int.sub_self]
    rw [hleft,hright,Int.add_zero]
  omega
end
end SightseeingBus
