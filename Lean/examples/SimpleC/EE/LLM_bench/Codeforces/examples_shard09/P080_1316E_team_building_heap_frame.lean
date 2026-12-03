import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_heap_extract
namespace CF09P080
open AUXLib
noncomputable section

theorem audience_permutation {a o a' o':List Int} (hl:Zlength a=Zlength o) (hl':Zlength a'=Zlength o')
    (hp:PeoplePermutation a o a' o') : a.Perm a' := by
  have h:=hp.map Prod.fst
  have ha:a.length≤o.length:=by simp only [Zlength,Int.ofNat_eq_coe] at hl; omega
  have ha':a'.length≤o'.length:=by simp only [Zlength,Int.ofNat_eq_coe] at hl'; omega
  simpa only [List.map_fst_zip ha,List.map_fst_zip ha'] using h

theorem prefix_permutation {a a':List Int} {n cut:Int} (ha:Zlength a=n) (ha':Zlength a'=n)
    (hc:0≤cut ∧ cut≤n) (hp:a.Perm a') (hs:sublist cut n a'=sublist cut n a) :
    (sublist 0 cut a).Perm (sublist 0 cut a') := by
  have h1:a=sublist 0 cut a++sublist cut n a:=by
    exact (sublist_self a n ha.symm).symm.trans (sublist_split 0 n cut a ⟨by omega,hc.1⟩ ⟨hc.2,by omega⟩)
  have h2:a'=sublist 0 cut a'++sublist cut n a':=by
    exact (sublist_self a' n ha'.symm).symm.trans (sublist_split 0 n cut a' ⟨by omega,hc.1⟩ ⟨hc.2,by omega⟩)
  have hp':(sublist 0 cut a++sublist cut n a).Perm (sublist 0 cut a'++sublist cut n a'):=by
    simpa only [←h1,←h2] using hp
  rw [hs] at hp'
  exact (List.perm_append_right_iff _).mp hp'

theorem nth_member {A:Type} (l:List A) (d:A) {i:Int} (hi:0≤i ∧ i<Zlength l) : Znth i l d∈l := by
  have hin:i.toNat<l.length:=by change 0≤i ∧ i<Int.ofNat l.length at hi; simp only [Int.ofNat_eq_coe] at hi; omega
  simp only [Znth,List.getD,List.getElem?_eq_getElem hin,Option.getD_some]
  exact List.getElem_mem hin

theorem member_index {A:Type} (l:List A) (d:A) {x:A} (hx:x∈l) : ∃i:Int,(0≤i ∧ i<Zlength l) ∧ Znth i l d=x := by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx
  refine ⟨i,⟨by omega,?_⟩,?_⟩
  · change (i:Int)<Int.ofNat l.length
    simp only [Int.ofNat_eq_coe]
    omega
  · simp only [Znth,Int.toNat_natCast,List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact he

theorem cross_preserved {a a':List Int} {n cut:Int} (ha:Zlength a=n) (ha':Zlength a'=n)
    (hc:0≤cut ∧ cut≤n) (hp:a.Perm a') (hs:sublist cut n a'=sublist cut n a)
    (cross:∀i j:Int,0≤i ∧ i<cut → cut≤j ∧ j<n → Znth i a 0≤Znth j a 0) :
    ∀i j:Int,0≤i ∧ i<cut → cut≤j ∧ j<n → Znth i a' 0≤Znth j a' 0 := by
  intro i j hi hj
  have pp:=prefix_permutation ha ha' hc hp hs
  have hl:=slice_length a' ⟨by omega,hc.1⟩ (by omega)
  have hm:=nth_member (sublist 0 cut a') 0 (i:=i) (by omega)
  rw [Znth_sublist 0 0 i cut a' (by omega) (by omega),add_zero] at hm
  have hm':Znth i a' 0∈sublist 0 cut a:=pp.mem_iff.mpr hm
  obtain ⟨q,hq,he⟩:=member_index (sublist 0 cut a) 0 hm'
  have hla:=slice_length a ⟨by omega,hc.1⟩ (by omega)
  rw [Znth_sublist 0 0 q cut a (by omega) (by omega),add_zero] at he
  have hright:=congrArg (fun l => Znth (j-cut) l 0) hs
  dsimp only at hright
  rw [Znth_sublist 0 cut (j-cut) n a' (by omega) (by omega),
    Znth_sublist 0 cut (j-cut) n a (by omega) (by omega),sub_add_cancel] at hright
  rw [hright,←he]
  exact cross q j ⟨hq.1,by omega⟩ hj

theorem heap_extract_step {a0 o0 a o a' o':List Int} {n hi:Int}
    (ha:Zlength a=n) (ho:Zlength o=n) (ha':Zlength a'=n) (ho':Zlength o'=n)
    (hh:1≤hi ∧ hi≤n) (hp:PeoplePermutation a0 o0 a o) (hp':PeoplePermutation a o a' o')
    (heap:PeopleHeapParentsFrom a' 0 (hi-1)) (hs:sublist hi n a'=sublist hi n a)
    (inc:ListLib.increasing (sublist hi n a))
    (cross:∀i j:Int,0≤i ∧ i<hi → hi≤j ∧ j<n → Znth i a 0≤Znth j a 0) :
    PeopleHeapSortState a0 o0 a' o' (hi-1) := by
  refine ⟨hp.trans hp',heap,?_,?_⟩
  · rw [sub_add_cancel,ha',hs]; exact inc
  · intro i j hi' hj
    exact cross_preserved ha ha' ⟨by omega,hh.2⟩ (audience_permutation (by omega) (by omega) hp') hs cross
      i j ⟨hi'.1,by omega⟩ ⟨by omega,by omega⟩

theorem heap_sort_initial {a0 o0 a o:List Int} (hp:PeoplePermutation a0 o0 a o)
    (heap:PeopleHeapParentsFrom a 0 (Zlength a-1)) : PeopleHeapSortState a0 o0 a o (Zlength a-1) := by
  refine ⟨hp,heap,?_,?_⟩
  · rw [sub_add_cancel]
    apply (increasing_slice ⟨Zlength_nonneg a,le_refl _⟩ (le_refl _)).mpr
    intro i j hij; omega
  · intro i j hi hj; omega
end
end CF09P080
