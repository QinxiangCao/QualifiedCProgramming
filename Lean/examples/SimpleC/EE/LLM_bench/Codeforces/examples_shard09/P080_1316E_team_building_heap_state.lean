import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_heap_sift
namespace CF09P080
open AUXLib SumLib
noncomputable section

theorem slice_length {A:Type} (l:List A) {lo hi:Int} (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength l) :
    Zlength (sublist lo hi l)=hi-lo := ListLib.Zlength_sublist lo hi l hl hh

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

theorem sift_swap_progress {a0 o0 a o:List Int} {start root hi n child:Int}
    (ha:Zlength a=n) (ho:Zlength o=n) (hr:0≤start ∧ start≤root) (hrhi:root≤hi) (hhi:hi<n)
    (hrise:Znth root a 0<Znth child a 0)
    (hs:PeopleSiftProgress a0 o0 a o start root hi n)
    (hc:PeopleSelectedLargerChild a root hi child) :
    PeopleSiftProgress a0 o0 (Swap a root child) (Swap o root child) start child hi n := by
  rcases hs with ⟨hperm,has,hos,heap,below⟩
  have hcp:=child_parent (by omega) hc.1
  have hchi:=hc.2.1
  have hrc:root<child:=by omega
  refine ⟨parallel_swap hperm (by omega) (by omega) (by omega),?_,?_,?_,?_⟩
  · rw [swap_suffix a (by omega) (by omega) ⟨by omega,by omega⟩]; exact has
  · rw [swap_suffix o (by omega) (by omega) ⟨by omega,by omega⟩]; exact hos
  · apply heap_swap_except hr hrhi (by omega) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 (le_of_lt hrise) heap
    intro hrp hp
    rcases below with he | hb
    · have hpb:=parent_bounds hrp; omega
    · rcases hc.1 with he | he
      · rw [he]; exact hb.1 (by omega)
      · rw [he]; exact hb.2 (by omega)
  · right
    constructor
    · intro hd
      exact heap_swap_descendant hr hrhi (by omega) hc.1 hc.2.1 heap (Or.inl rfl) hd
    · intro hd
      exact heap_swap_descendant hr hrhi (by omega) hc.1 hc.2.1 heap (Or.inr rfl) hd

theorem sift_exit {a0 o0 a o:List Int} {start root hi n:Int}
    (hr:0≤start ∧ start≤root) (hs:PeopleSiftProgress a0 o0 a o start root hi n)
    (stop:hi<2*root+1 ∨ ∃child,PeopleSelectedLargerChild a root hi child ∧ Znth child a 0≤Znth root a 0) :
    PeopleHeapParentsFrom a start hi := by
  rcases stop with hl | ⟨child,hc,hs'⟩
  · exact heap_leaf_stop hl hs.2.2.2.1
  · exact heap_selected_stop hr hc.1 hc.2.2.1 hc.2.2.2 hs' hs.2.2.2.1

theorem heap_build_step {a0 o0 a o a' o':List Int} {root n:Int}
    (hs:PeopleHeapBuildState a0 o0 a o root n) (hp:PeoplePermutation a o a' o')
    (hh:PeopleHeapParentsFrom a' root (n-1)) :
    PeopleHeapBuildState a0 o0 a' o' (root-1) n := by
  refine ⟨hs.1.trans hp,?_⟩
  simpa only [sub_add_cancel] using hh
end
end CF09P080
