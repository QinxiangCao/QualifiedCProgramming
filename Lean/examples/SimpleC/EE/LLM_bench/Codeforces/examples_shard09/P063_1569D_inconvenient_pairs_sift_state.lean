import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_heap_frame
namespace CF09P063
open AUXLib
noncomputable section

theorem item_le4_zip {g k:List Int} {i j:Int} (hlen:Zlength g=Zlength k)
    (hi:0≤i ∧ i<Zlength g) (hj:0≤j ∧ j<Zlength g)
    (h:ItemLe4 (Znth i g 0) (Znth i k 0) (Znth j g 0) (Znth j k 0)) :
    ItemLe (Znth i (g.zip k) (0,0)) (Znth j (g.zip k) (0,0)) := by
  rw [zip_nth hlen hi,zip_nth hlen hj]
  exact h

theorem list_nth_ext {A:Type} (l r:List A) (d:A) (hlen:Zlength l=Zlength r)
    (he:∀i,0≤i ∧ i<Zlength l → Znth i l d=Znth i r d) : l=r :=
  (ListLib.list_eq_ext l r d).mpr ⟨hlen,he⟩

theorem swap_suffix (l:List Int) {cut root child hi:Int}
    (hr:0≤root ∧ root<child) (hc:child<cut) (hh:cut≤hi ∧ hi≤Zlength l) :
    sublist cut hi (Swap l root child)=sublist cut hi l := by
  have hl:=swap_length l root child
  have hleft:=slice_length (Swap l root child) ⟨by omega,hh.1⟩ (by omega)
  have hright:=slice_length l ⟨by omega,hh.1⟩ hh.2
  apply list_nth_ext _ _ 0 (by omega)
  intro i hi
  rw [Znth_sublist 0 cut i _ _ (by omega) (by omega),Znth_sublist 0 cut i _ _ (by omega) (by omega),
    swap_nth l (i:=root) (j:=child) (q:=i+cut) (by omega) (by omega) (by omega) (by omega),
    if_neg (show i+cut≠child by omega),if_neg (show i+cut≠root by omega)]

theorem sift_swap_state {g k:List Int} {start root hi child:Int}
    (hlen:Zlength g=Zlength k) (hr:0≤start ∧ start≤root) (hroot:root≤hi) (hhi:hi<Zlength g)
    (hc:SelectedLargerChildItems g k root hi child)
    (hrise:ItemLe (Znth root (g.zip k) (0,0)) (Znth child (g.zip k) (0,0)))
    (heap:HeapOrderedExceptAtFromItems g k start hi root)
    (below:SiftChildrenBelowParentItems g k start hi root) :
    HeapOrderedExceptAtFromItems (Swap g root child) (Swap k root child) start hi child ∧
    SiftChildrenBelowParentItems (Swap g root child) (Swap k root child) start hi child := by
  have hshape:=hc.1
  have hchi:=hc.2.1
  have hz:=zip_length hlen
  have henter:1≤root → start≤(root-1)/2 →
      ItemLe (Znth child (g.zip k) (0,0)) (Znth ((root-1)/2) (g.zip k) (0,0)) := by
    intro hr' hp
    rcases below with he | hb
    · have hpb:=parent_bounds hr'
      omega
    · exact hb child hshape hchi
  constructor
  · intro c hc' hp hn
    rw [zip_swap hlen (by omega) (by omega)]
    exact heap_swap_except hr hroot (by omega) hshape hchi hc.2.2.1 hc.2.2.2 hrise heap henter c hc' hp hn
  · right
    intro c hc' hh
    rw [zip_swap hlen (by omega) (by omega)]
    exact heap_swap_descendant hr hroot (by omega) hshape hchi heap hc' hh
end
end CF09P063
