import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_chain
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem indexed_list_exists (n:Int) (hn:0≤n) (f:Int → Int) :
    ∃l:List Int,Zlength l=n ∧ ∀i,0≤i ∧ i<n → Znth i l 0=f i := by
  refine ⟨(List.range n.toNat).map (fun k : Nat => f (Int.ofNat k)),?_,?_⟩
  · simp only [Zlength,List.length_map,List.length_range,Int.ofNat_eq_coe,Int.toNat_of_nonneg hn]
  · intro i hi
    have hni:i.toNat<n.toNat := by omega
    have hli:i.toNat<((List.range n.toNat).map (fun k : Nat => f (Int.ofNat k))).length := by
      simpa only [List.length_map,List.length_range] using hni
    simp only [Znth,List.getD]
    rw [List.getElem?_eq_getElem hli]
    simp only [Option.getD_some,List.getElem_map,List.getElem_range,Int.ofNat_eq_coe,Int.toNat_of_nonneg hi.1]

theorem distances_from_prefix {n:Int} (hn:1≤n) (p:Int → Int) (hz:p 0=0) :
    ∃dist:List Int,Zlength dist=n-1 ∧
      (∀e,0≤e ∧ e<n-1 → Znth e dist 0=p (e+1)-p e) ∧
      ∀s,0≤s ∧ s<n → ChainIntervalDistance dist 0 s=p s := by
  obtain ⟨d,hlen,hpoint⟩:=indexed_list_exists (n-1) (by omega) (fun e => p (e+1)-p e)
  refine ⟨d,hlen,hpoint,?_⟩
  have hall:∀k:Nat,(k:Int)<n → ChainIntervalDistance d 0 (k:Int)=p (k:Int) := by
    intro k
    induction k with
    | zero => intro hk; simpa only [Nat.cast_zero,hz] using interval_empty d 0 0 (by omega)
    | succ k ih =>
      intro hk
      rw [Nat.cast_add,Nat.cast_one,interval_snoc d 0 (k:Int) (by omega),
        ih (by omega),hpoint (k:Int) ⟨by omega,by omega⟩]
      omega
  intro s hs
  have hh:=hall s.toNat (by simpa only [Int.toNat_of_nonneg hs.1] using hs.2)
  simpa only [Int.toNat_of_nonneg hs.1] using hh

def arrivalFunction (dist latest:List Int) : Nat → Int
  | 0 => 0
  | k+1 => max (arrivalFunction dist latest k) (Znth (k:Int) latest 0)+Znth (k:Int) dist 0

theorem schedule_exists (n:Int) (hn:1≤n) (dist latest:List Int) :
    ∃arrivals,BusArrivalSchedule n dist latest arrivals := by
  obtain ⟨a,hlen,hpoint⟩:=indexed_list_exists n (by omega) (fun i => arrivalFunction dist latest i.toNat)
  refine ⟨a,hlen,?_,?_⟩
  · rw [hpoint 0 ⟨by omega,by omega⟩]; rfl
  · intro s hs
    refine ⟨max (Znth s a 0) (Znth s latest 0),departure_max _ _ _,?_⟩
    rw [hpoint (s+1) ⟨by omega,by omega⟩,hpoint s ⟨hs.1,by omega⟩]
    have he:(s+1).toNat=s.toNat+1 := by omega
    rw [he,arrivalFunction,Int.toNat_of_nonneg hs.1]

theorem reduction_prefix (initial dist:List Int) (n:Int) :
    SumLib.sum (fun e:Int => 0≤e ∧ e<n-1) (fun e => Znth e initial 0-Znth e dist 0)=
      ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance dist 0 (n-1) :=
  SumLib.sum_sub _ _ _

theorem prefix_feasible {n budget:Int} {initial dist:List Int} (hlen:Zlength dist=n-1)
    (hb:∀e,0≤e ∧ e<n-1 → 0≤Znth e dist 0 ∧ Znth e dist 0≤Znth e initial 0)
    (hend:ChainIntervalDistance initial 0 (n-1)-ChainIntervalDistance dist 0 (n-1)≤budget) :
    FeasibleBoostedDistances n budget initial dist := by
  apply (feasible_indexed n budget initial dist).mpr
  exact ⟨hlen,hb,by rw [reduction_prefix]; exact hend⟩

theorem min_steps {a b c d lim:Int} (ha:0≤b-a ∧ b-a≤lim) (hb:0≤d-c ∧ d-c≤lim) :
    0≤min b d-min a c ∧ min b d-min a c≤lim := by
  omega

theorem max_steps {a b c d lim:Int} (ha:0≤b-a ∧ b-a≤lim) (hb:0≤d-c ∧ d-c≤lim) :
    0≤max b d-max a c ∧ max b d-max a c≤lim := by
  omega

def ChainPrefixMeetJoin (n:Int) (a b meet join:List Int) : Prop :=
  ∀s,0≤s ∧ s<n →
    ChainIntervalDistance meet 0 s=min (ChainIntervalDistance a 0 s) (ChainIntervalDistance b 0 s) ∧
    ChainIntervalDistance join 0 s=max (ChainIntervalDistance a 0 s) (ChainIntervalDistance b 0 s)

theorem meet_join_exists {n ba bb:Int} {initial a b:List Int} (hn:2≤n)
    (ha:FeasibleBoostedDistances n ba initial a) (hb:FeasibleBoostedDistances n bb initial b) :
    ∃meet join,FeasibleBoostedDistances n (max ba bb) initial meet ∧
      FeasibleBoostedDistances n (min ba bb) initial join ∧ ChainPrefixMeetJoin n a b meet join := by
  have ea:=interval_empty a 0 0 (by omega)
  have eb:=interval_empty b 0 0 (by omega)
  obtain ⟨dm,hlm,hpm,hfm⟩:=distances_from_prefix (n:=n) (by omega)
    (fun s => min (ChainIntervalDistance a 0 s) (ChainIntervalDistance b 0 s)) (by dsimp only; rw [ea,eb]; rfl)
  obtain ⟨dj,hlj,hpj,hfj⟩:=distances_from_prefix (n:=n) (by omega)
    (fun s => max (ChainIntervalDistance a 0 s) (ChainIntervalDistance b 0 s)) (by dsimp only; rw [ea,eb]; rfl)
  have ba':= (feasible_indexed n ba initial a).mp ha
  have bb':= (feasible_indexed n bb initial b).mp hb
  have hstep:∀e,0≤e ∧ e<n-1 →
      (0≤ChainIntervalDistance a 0 (e+1)-ChainIntervalDistance a 0 e ∧
        ChainIntervalDistance a 0 (e+1)-ChainIntervalDistance a 0 e≤Znth e initial 0) ∧
      (0≤ChainIntervalDistance b 0 (e+1)-ChainIntervalDistance b 0 e ∧
        ChainIntervalDistance b 0 (e+1)-ChainIntervalDistance b 0 e≤Znth e initial 0) := by
    intro e he
    rw [interval_snoc a 0 e he.1,interval_snoc b 0 e he.1]
    have h1:=ba'.2.1 e he
    have h2:=bb'.2.1 e he
    omega
  have end1:=ba'.2.2
  have end2:=bb'.2.2
  rw [reduction_prefix] at end1 end2
  refine ⟨dm,dj,prefix_feasible hlm ?_ ?_,prefix_feasible hlj ?_ ?_,?_⟩
  · intro e he
    rw [hpm e he]
    exact min_steps (hstep e he).1 (hstep e he).2
  · rw [hfm (n-1) ⟨by omega,by omega⟩]
    have h1:=le_max_left ba bb
    have h2:=le_max_right ba bb
    omega
  · intro e he
    rw [hpj e he]
    exact max_steps (hstep e he).1 (hstep e he).2
  · rw [hfj (n-1) ⟨by omega,by omega⟩]
    omega
  · intro s hs
    exact ⟨hfm s hs,hfj s hs⟩
end
end SightseeingBus
