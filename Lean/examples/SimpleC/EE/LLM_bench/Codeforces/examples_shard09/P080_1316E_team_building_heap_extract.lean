import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_heap_state
namespace CF09P080
open AUXLib
noncomputable section

theorem increasing_slice {a:List Int} {lo hi:Int} (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength a) :
    ListLib.increasing (sublist lo hi a) ↔ ∀i j:Int,lo≤i ∧ i≤j ∧ j<hi → Znth i a 0≤Znth j a 0 := by
  rw [←mono_nondec_iff_increasing]
  have hlen:=slice_length a hl hh
  constructor
  · intro hs i j hij
    have h:=hs (i-lo) (j-lo) (by omega) (by omega) (by omega)
    rw [Znth_sublist 0 lo (i-lo) hi a hl.1 (by omega),Znth_sublist 0 lo (j-lo) hi a hl.1 (by omega)] at h
    simpa only [sub_add_cancel] using h
  · intro hs i j hi' hij hj
    rw [Znth_sublist 0 lo i hi a hl.1 (by omega),Znth_sublist 0 lo j hi a hl.1 (by omega)]
    exact hs (i+lo) (j+lo) ⟨by omega,by omega,by omega⟩

theorem heap_root_upper {a:List Int} {hi i:Int} (heap:PeopleHeapParentsFrom a 0 hi)
    (hi':0≤i ∧ i≤hi) : Znth i a 0≤Znth 0 a 0 := by
  have hall:∀k:Nat,(k:Int)≤hi → Znth (k:Int) a 0≤Znth 0 a 0:=by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hz:k=0
      · subst k; exact le_refl _
      · have hp:=parent_bounds (child:=(k:Int)) (by omega)
        have he:=heap (k:Int) ⟨by omega,hk⟩ hp.1
        have hh:=ih (((k:Int)-1)/2).toNat (by omega) (by omega)
        rw [Int.toNat_of_nonneg hp.1] at hh
        exact le_trans he hh
  have h:=hall i.toNat (by omega)
  simpa only [Int.toNat_of_nonneg hi'.1] using h

theorem heap_extract_except {a:List Int} {hi:Int} (hh:0<hi ∧ hi<Zlength a)
    (heap:PeopleHeapParentsFrom a 0 hi) : PeopleHeapOrderedExceptAt (Swap a 0 hi) 0 (hi-1) 0 := by
  intro c hc hp hne
  have hpb:=parent_bounds hc.1
  rw [swap_nth a (i:=0) (j:=hi) (q:=c) (by omega) (by omega) (by omega) (by omega),
    swap_nth a (i:=0) (j:=hi) (q:=(c-1)/2) (by omega) (by omega) (by omega) (by omega),
    if_neg (show c≠hi by omega),if_neg (show c≠0 by omega),if_neg (show (c-1)/2≠hi by omega),if_neg hne]
  exact heap c ⟨hc.1,by omega⟩ hp

theorem heap_extract_cross {a0 o0 a o:List Int} {hi:Int} (hh:0<hi ∧ hi<Zlength a)
    (hs:PeopleHeapSortState a0 o0 a o hi) :
    ∀p q:Int,0≤p ∧ p<hi → hi≤q ∧ q<Zlength a → Znth p (Swap a 0 hi) 0≤Znth q (Swap a 0 hi) 0 := by
  intro p q hp hq
  rw [swap_nth a (i:=0) (j:=hi) (q:=p) (by omega) (by omega) (by omega) (by omega),
    swap_nth a (i:=0) (j:=hi) (q:=q) (by omega) (by omega) (by omega) (by omega),if_neg (show p≠hi by omega)]
  by_cases hpz:p=0
  · rw [if_pos hpz]
    by_cases hqe:q=hi
    · rw [if_pos hqe]; exact heap_root_upper hs.2.1 ⟨by omega,le_refl _⟩
    · rw [if_neg hqe,if_neg (show q≠0 by omega)]
      exact hs.2.2.2 hi q ⟨by omega,le_refl _⟩ ⟨by omega,hq.2⟩
  · rw [if_neg hpz]
    by_cases hqe:q=hi
    · rw [if_pos hqe]; exact heap_root_upper hs.2.1 ⟨hp.1,by omega⟩
    · rw [if_neg hqe,if_neg (show q≠0 by omega)]
      exact hs.2.2.2 p q ⟨hp.1,by omega⟩ ⟨by omega,hq.2⟩

theorem heap_extract_suffix {a0 o0 a o:List Int} {hi:Int} (hh:0<hi ∧ hi<Zlength a)
    (hs:PeopleHeapSortState a0 o0 a o hi) : ListLib.increasing (sublist hi (Zlength a) (Swap a 0 hi)) := by
  have hlen:=swap_length a 0 hi
  apply (increasing_slice ⟨by omega,by omega⟩ (by omega)).mpr
  intro p q hpq
  rw [swap_nth a (i:=0) (j:=hi) (q:=p) (by omega) (by omega) (by omega) (by omega),
    swap_nth a (i:=0) (j:=hi) (q:=q) (by omega) (by omega) (by omega) (by omega)]
  by_cases hpe:p=hi
  · rw [if_pos hpe]
    by_cases hqe:q=hi
    · rw [if_pos hqe]
    · rw [if_neg hqe,if_neg (show q≠0 by omega)]
      exact hs.2.2.2 0 q ⟨le_refl _,by omega⟩ ⟨by omega,hpq.2.2⟩
  · rw [if_neg hpe,if_neg (show p≠0 by omega),if_neg (show q≠hi by omega),if_neg (show q≠0 by omega)]
    exact (increasing_slice ⟨by omega,by omega⟩ (le_refl _)).mp hs.2.2.1 p q ⟨by omega,hpq.2.1,hpq.2.2⟩

theorem heap_sort_final {a0 o0 a o:List Int} (hs:PeopleHeapSortState a0 o0 a o 0) : ListLib.increasing a := by
  apply (mono_nondec_iff_increasing a).mp
  intro i j hi hij hj
  by_cases he:i=j
  · rw [he]
  by_cases hz:i=0
  · subst i; exact hs.2.2.2 0 j ⟨le_refl _,le_refl _⟩ ⟨by omega,hj⟩
  · exact (increasing_slice (lo:=1) (hi:=Zlength a) ⟨by omega,by omega⟩ (le_refl _)).mp hs.2.2.1 i j ⟨by omega,hij,hj⟩
end
end CF09P080
