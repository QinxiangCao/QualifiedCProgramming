import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_heap_sift
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section

theorem zip_swap {g k:List Int} {i j:Int} (hlen:Zlength g=Zlength k)
    (hi:0≤i ∧ i<Zlength g) (hj:0≤j ∧ j<Zlength g) :
    (Swap g i j).zip (Swap k i j)=ItemSwap (g.zip k) i j := by
  unfold ItemSwap
  rw [zip_nth hlen hi,zip_nth hlen hj]
  unfold Swap
  rw [replace_zip,replace_zip]

theorem slice_length {A:Type} (l:List A) {lo hi:Int} (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength l) :
    Zlength (sublist lo hi l)=hi-lo := ListLib.Zlength_sublist lo hi l hl hh

theorem zip_slice_nth {g k:List Int} {lo hi i:Int} (hlen:Zlength g=Zlength k)
    (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength g) (hi':0≤i ∧ i<hi-lo) :
    Znth i ((sublist lo hi g).zip (sublist lo hi k)) (0,0)=Znth (i+lo) (g.zip k) (0,0) := by
  have hgl:=slice_length g hl hh
  have hkl:=slice_length k hl (by omega)
  rw [zip_nth (by omega) (by omega),Znth_sublist 0 lo i hi g hl.1 hi',
    Znth_sublist 0 lo i hi k hl.1 hi',zip_nth hlen (by omega)]

theorem items_slice_iff {g k:List Int} {lo hi:Int} (hlen:Zlength g=Zlength k)
    (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength g) :
    ItemsIncreasing (sublist lo hi g) (sublist lo hi k) ↔
      ∀i j,lo≤i ∧ i≤j ∧ j<hi → ItemLe (Znth i (g.zip k) (0,0)) (Znth j (g.zip k) (0,0)) := by
  have hgl:=slice_length g hl hh
  have hkl:=slice_length k hl (by omega)
  constructor
  · intro h i j hr
    have hm:=h.2 (i-lo) (j-lo) ⟨by omega,by omega,by omega⟩
    rw [zip_slice_nth hlen hl hh (by omega),zip_slice_nth hlen hl hh (by omega)] at hm
    simpa only [sub_add_cancel] using hm
  · intro h
    refine ⟨by omega,?_⟩
    intro i j hr
    rw [zip_slice_nth hlen hl hh (by omega),zip_slice_nth hlen hl hh (by omega)]
    exact h (i+lo) (j+lo) ⟨by omega,by omega,by omega⟩

theorem heap_root_upper {g k:List Int} {hi i:Int} (heap:HeapParentsFromItems g k 0 hi)
    (hi':0≤i ∧ i≤hi) : ItemLe (Znth i (g.zip k) (0,0)) (Znth 0 (g.zip k) (0,0)) := by
  have hall:∀a:Nat,(a:Int)≤hi → ItemLe (Znth (a:Int) (g.zip k) (0,0)) (Znth 0 (g.zip k) (0,0)) := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro ha
      by_cases haz:a=0
      · subst a; exact item_le_refl _
      · have hp:=parent_bounds (child:=(a:Int)) (by omega)
        have he:=heap (a:Int) ⟨by omega,ha⟩ hp.1
        have hh:=ih (((a:Int)-1)/2).toNat (by omega) (by omega)
        rw [Int.toNat_of_nonneg hp.1] at hh
        exact item_le_trans he hh
  have hh:=hall i.toNat (by omega)
  simpa only [Int.toNat_of_nonneg hi'.1] using hh

theorem heap_extract_except {g k:List Int} {hi:Int} (hlen:Zlength g=Zlength k)
    (hh:0<hi ∧ hi<Zlength g) (heap:HeapParentsFromItems g k 0 hi) :
    HeapOrderedExceptAtFromItems (Swap g 0 hi) (Swap k 0 hi) 0 (hi-1) 0 := by
  intro c hc hp hne
  have hpb:=parent_bounds hc.1
  have hz:=zip_length hlen
  rw [zip_swap hlen (by omega) ⟨by omega,hh.2⟩]
  unfold ItemSwap
  rw [swap_read (g.zip k) (0,0) (i:=0) (j:=hi) (q:=c) (by omega) (by omega) (by omega),
    swap_read (g.zip k) (0,0) (i:=0) (j:=hi) (q:=(c-1)/2) (by omega) (by omega) (by omega),
    if_neg (show c≠hi by omega),if_neg (show c≠0 by omega),
    if_neg (show (c-1)/2≠hi by omega),if_neg hne]
  exact heap c ⟨hc.1,by omega⟩ hp

theorem heap_extract_cross {g0 k0 g k:List Int} {hi:Int} (hlen:Zlength g=Zlength k)
    (hh:0<hi ∧ hi<Zlength g) (hs:HeapSortItemsState g0 k0 g k hi) :
    ∀p q,0≤p ∧ p<hi → hi≤q ∧ q<Zlength g →
      ItemLe (Znth p ((Swap g 0 hi).zip (Swap k 0 hi)) (0,0))
        (Znth q ((Swap g 0 hi).zip (Swap k 0 hi)) (0,0)) := by
  intro p q hp hq
  have hz:=zip_length hlen
  rw [zip_swap hlen (by omega) ⟨by omega,hh.2⟩]
  unfold ItemSwap
  rw [swap_read (g.zip k) (0,0) (i:=0) (j:=hi) (q:=p) (by omega) (by omega) (by omega),
    swap_read (g.zip k) (0,0) (i:=0) (j:=hi) (q:=q) (by omega) (by omega) (by omega),
    if_neg (show p≠hi by omega)]
  by_cases hpz:p=0
  · rw [if_pos hpz]
    by_cases hqe:q=hi
    · rw [if_pos hqe]; exact heap_root_upper hs.2.2.2.1 ⟨by omega,le_refl _⟩
    · rw [if_neg hqe,if_neg (show q≠0 by omega)]
      exact hs.2.2.2.2.2 hi q ⟨by omega,le_refl _⟩ ⟨by omega,hq.2⟩
  · rw [if_neg hpz]
    by_cases hqe:q=hi
    · rw [if_pos hqe]; exact heap_root_upper hs.2.2.2.1 ⟨hp.1,by omega⟩
    · rw [if_neg hqe,if_neg (show q≠0 by omega)]
      exact hs.2.2.2.2.2 p q ⟨hp.1,by omega⟩ ⟨by omega,hq.2⟩

theorem heap_extract_suffix {g0 k0 g k:List Int} {hi:Int} (hlen:Zlength g=Zlength k)
    (hh:0<hi ∧ hi<Zlength g) (hs:HeapSortItemsState g0 k0 g k hi) :
    ItemsIncreasing (sublist hi (Zlength g) (Swap g 0 hi)) (sublist hi (Zlength k) (Swap k 0 hi)) := by
  have hgl:=swap_length g 0 hi
  have hkl:=swap_length k 0 hi
  have hz:=zip_length hlen
  rw [←hlen]
  apply (items_slice_iff (by omega) ⟨by omega,by omega⟩ (by omega)).mpr
  intro p q hpq
  rw [zip_swap hlen (by omega) ⟨by omega,hh.2⟩]
  unfold ItemSwap
  rw [swap_read (g.zip k) (0,0) (i:=0) (j:=hi) (q:=p) (by omega) (by omega) (by omega),
    swap_read (g.zip k) (0,0) (i:=0) (j:=hi) (q:=q) (by omega) (by omega) (by omega)]
  by_cases hpe:p=hi
  · rw [if_pos hpe]
    by_cases hqe:q=hi
    · rw [if_pos hqe]; exact item_le_refl _
    · rw [if_neg hqe,if_neg (show q≠0 by omega)]
      exact hs.2.2.2.2.2 0 q ⟨le_refl _,by omega⟩ ⟨by omega,hpq.2.2⟩
  · rw [if_neg hpe,if_neg (show p≠0 by omega),if_neg (show q≠hi by omega),if_neg (show q≠0 by omega)]
    have hold:ItemsIncreasing (sublist (hi+1) (Zlength g) g) (sublist (hi+1) (Zlength g) k) := by
      simpa only [hlen] using hs.2.2.2.2.1
    exact (items_slice_iff hlen ⟨by omega,by omega⟩ (le_refl _)).mp hold p q ⟨by omega,hpq.2.1,hpq.2.2⟩
end
end CF09P063
