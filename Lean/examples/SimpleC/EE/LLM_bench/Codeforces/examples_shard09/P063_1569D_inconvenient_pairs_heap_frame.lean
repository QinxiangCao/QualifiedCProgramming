import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_heap_extract
namespace CF09P063
open AUXLib
noncomputable section

theorem extraction_frame_end {g k:List Int} (hlen:Zlength g=Zlength k) :
    ExtractionFrameItems g k (Zlength g) := by
  constructor
  · rw [←hlen]
    apply (items_slice_iff hlen ⟨Zlength_nonneg g,le_refl _⟩ (le_refl _)).mpr
    intro i j hr
    omega
  · intro p q hp hq
    omega

theorem heap_sort_initial {g0 k0 g k:List Int}
    (hg:Zlength g=Zlength g0) (hk:Zlength k=Zlength k0) (hlen:Zlength g=Zlength k)
    (hp:ParallelPermutation g0 k0 g k) (hh:HeapParentsFromItems g k 0 (Zlength g-1)) :
    HeapSortItemsState g0 k0 g k (Zlength g-1) := by
  refine ⟨hg,hk,hp,hh,?_,?_⟩
  · simpa only [sub_add_cancel] using (extraction_frame_end hlen).1
  · intro p q hp hq
    omega

theorem extraction_frame_swap {g k:List Int} {cut root child:Int}
    (hlen:Zlength g=Zlength k) (hr:0≤root ∧ root<child)
    (hc:child<cut) (hcut:cut≤Zlength g) (hf:ExtractionFrameItems g k cut) :
    ExtractionFrameItems (Swap g root child) (Swap k root child) cut := by
  have hgl:=swap_length g root child
  have hkl:=swap_length k root child
  have hz:=zip_length hlen
  have hread:∀q,0≤q ∧ q<Zlength g →
      Znth q ((Swap g root child).zip (Swap k root child)) (0,0)=
        if q=child then Znth root (g.zip k) (0,0)
        else if q=root then Znth child (g.zip k) (0,0) else Znth q (g.zip k) (0,0) := by
    intro q hq
    rw [zip_swap hlen (by omega) (by omega)]
    exact swap_read (g.zip k) (0,0) (by omega) (by omega) (by omega)
  constructor
  · rw [hgl,hkl,←hlen]
    apply (items_slice_iff (g:=Swap g root child) (k:=Swap k root child) (by omega) ⟨by omega,hcut⟩ (by omega)).mpr
    intro p q hpq
    rw [hread p (by omega),hread q (by omega),
      if_neg (show p≠child by omega),if_neg (show p≠root by omega),
      if_neg (show q≠child by omega),if_neg (show q≠root by omega)]
    have hs:ItemsIncreasing (sublist cut (Zlength g) g) (sublist cut (Zlength g) k) := by
      simpa only [hlen] using hf.1
    exact (items_slice_iff hlen ⟨by omega,hcut⟩ (le_refl _)).mp hs p q (by omega)
  · intro p q hp hq
    rw [hread p (by omega),hread q (by omega),
      if_neg (show q≠child by omega),if_neg (show q≠root by omega)]
    by_cases he:p=child
    · rw [if_pos he]; exact hf.2 root q ⟨hr.1,by omega⟩ (by omega)
    · rw [if_neg he]
      by_cases he':p=root
      · rw [if_pos he']; exact hf.2 child q ⟨by omega,hc⟩ (by omega)
      · rw [if_neg he']; exact hf.2 p q hp (by omega)

theorem heap_sort_exit {g0 k0 g k:List Int} {hi:Int} (hlen:Zlength g=Zlength k)
    (hh: -1≤hi ∧ hi≤0) (hn:hi<Zlength g) (hs:HeapSortItemsState g0 k0 g k hi) : ItemsIncreasing g k := by
  refine ⟨hlen,?_⟩
  intro i j hr
  by_cases hip:i≤hi
  · by_cases hjp:j≤hi
    · have he:i=j:=by omega
      rw [he]
      exact item_le_refl _
    · exact hs.2.2.2.2.2 i j ⟨hr.1,hip⟩ ⟨by omega,hr.2.2⟩
  · have hinc:ItemsIncreasing (sublist (hi+1) (Zlength g) g) (sublist (hi+1) (Zlength g) k) := by
      simpa only [hlen] using hs.2.2.2.2.1
    exact (items_slice_iff hlen ⟨by omega,by omega⟩ (le_refl _)).mp hinc i j ⟨by omega,hr.2⟩
end
end CF09P063
