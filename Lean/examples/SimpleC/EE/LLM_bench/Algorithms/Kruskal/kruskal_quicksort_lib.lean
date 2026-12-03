import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_sort_lib

set_option maxHeartbeats 2000000
namespace KruskalUnionFind
open AUXLib SumLib
noncomputable section

theorem mem_Znth_index (l : List Int) (x d : Int) (hx : x∈l) :
    ∃ i, (0≤i ∧ i<Zlength l) ∧ Znth i l d=x := by
  obtain ⟨i,hi,hx⟩ := List.getElem_of_mem hx
  refine ⟨(i:Int),⟨by omega,by exact Int.ofNat_lt.mpr hi⟩,?_⟩
  simpa only [Znth,Int.toNat_natCast,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using hx

theorem nodup_Znth_inj (l : List Int) (d i j : Int) (hn : l.Nodup)
    (hi : 0≤i ∧ i<Zlength l) (hj : 0≤j ∧ j<Zlength l)
    (he : Znth i l d=Znth j l d) : i=j := by
  have hin : i.toNat<l.length := by have hh : i<(l.length:Int) := hi.2; omega
  have hjn : j.toNat<l.length := by have hh : j<(l.length:Int) := hj.2; omega
  have he' : l.get ⟨i.toNat,hin⟩=l.get ⟨j.toNat,hjn⟩ := by
    simpa only [Znth,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hin,List.getElem?_eq_getElem hjn,Option.getD_some,List.get_eq_getElem] using he
  have hh := List.nodup_iff_injective_get.mp hn he'
  have hh' := congrArg Fin.val hh
  change i.toNat=j.toNat at hh'
  omega

theorem range_values_preserved (n : Int) (ou ov ow bu bv bw bo cu cv cw co : List Int)
    (left right j : Int)
    (hb : edge_arrays_ordered_by n ou ov ow bu bv bw bo)
    (hc : edge_arrays_ordered_by n ou ov ow cu cv cw co)
    (hout : same_outside_edge_arrays_range bu bv bw bo cu cv cw co left right)
    (hl : 0≤left) (hr : right<n) (hj : left≤j ∧ j≤right) :
    ∃ k, (left≤k ∧ k≤right) ∧ Znth j cw 0=Znth k bw 0 := by
  rcases hb with ⟨_,_,_,_,_,_,hbo,hbp,hbm⟩
  rcases hc with ⟨_,_,_,_,_,_,hco,hcp,hcm⟩
  have hperm := hcp.trans hbp.symm
  have hm := hperm.mem_iff.mp (Znth_In_Zlength co (-1) j (by omega))
  obtain ⟨k,hk,he⟩ := mem_Znth_index bo (Znth j co (-1)) (-1) hm
  have hk' : 0≤k ∧ k<n := by omega
  have hkr : left≤k ∧ k≤right := by
    by_contra hh
    have ho := (hout k hk.1 (by omega)).2.2.2
    have hnd : co.Nodup := hcp.nodup_iff.mpr (NoDup_Zrange 0 n)
    have hkj := nodup_Znth_inj co (-1) k j hnd (by omega) (by omega) (ho.symm.trans he)
    omega
  refine ⟨k,hkr,?_⟩
  rw [(hcm j (by omega)).2.2.2,(hbm k hk').2.2.2,he]

theorem outside_trans (au av aw ao bu bv bw bo cu cv cw co du dv dw dor : List Int)
    (left right pivot : Int) (hp : left≤pivot ∧ pivot≤right)
    (hab : same_outside_edge_arrays_range au av aw ao bu bv bw bo left right)
    (hbc : same_outside_edge_arrays_range bu bv bw bo cu cv cw co left (pivot-1))
    (hcd : same_outside_edge_arrays_range cu cv cw co du dv dw dor (pivot+1) right) :
    same_outside_edge_arrays_range au av aw ao du dv dw dor left right := by
  intro i hi hout
  obtain ⟨hu,hv,hw,ho⟩ := hab i hi hout
  obtain ⟨hu',hv',hw',ho'⟩ := hbc i hi (by omega)
  obtain ⟨hu'',hv'',hw'',ho''⟩ := hcd i hi (by omega)
  exact ⟨hu.trans (hu'.trans hu''),hv.trans (hv'.trans hv''),
    hw.trans (hw'.trans hw''),ho.trans (ho'.trans ho'')⟩

theorem range_sorted_join (n : Int) (ou ov ow bu bv bw bo cu cv cw co du dv dw dor : List Int)
    (left right pivot : Int)
    (hb : edge_arrays_ordered_by n ou ov ow bu bv bw bo)
    (hc : edge_arrays_ordered_by n ou ov ow cu cv cw co)
    (hd : edge_arrays_ordered_by n ou ov ow du dv dw dor)
    (hbc : same_outside_edge_arrays_range bu bv bw bo cu cv cw co left (pivot-1))
    (hcd : same_outside_edge_arrays_range cu cv cw co du dv dw dor (pivot+1) right)
    (hleft : edge_arrays_range_sorted_by_weight cw left (pivot-1))
    (hright : edge_arrays_range_sorted_by_weight dw (pivot+1) right)
    (hpart : edge_arrays_partitioned_by_weight_at bw left right pivot)
    (hl : 0≤left) (hr : right<n) : edge_arrays_range_sorted_by_weight dw left right := by
  obtain ⟨hp,hlo,hhi⟩ := hpart
  have pivot_same : Znth pivot dw 0=Znth pivot bw 0 :=
    ((hcd pivot (by omega) (Or.inl (by omega))).2.2.1).symm.trans
      ((hbc pivot (by omega) (Or.inr (by omega))).2.2.1).symm
  have lower : ∀ i, left≤i ∧ i<pivot → Znth i dw 0<Znth pivot dw 0 := by
    intro i hi
    obtain ⟨k,hk,hv⟩ := range_values_preserved n ou ov ow bu bv bw bo cu cv cw co left (pivot-1) i hb hc hbc hl (by omega) (by omega)
    rw [← (hcd i (by omega) (Or.inl (by omega))).2.2.1,hv,pivot_same]
    exact hlo k (by omega)
  have upper : ∀ j, pivot<j ∧ j≤right → Znth pivot dw 0≤Znth j dw 0 := by
    intro j hj
    obtain ⟨k,hk,hv⟩ := range_values_preserved n ou ov ow cu cv cw co du dv dw dor (pivot+1) right j hc hd hcd (by omega) hr (by omega)
    rw [hv,← (hbc k (by omega) (Or.inr (by omega))).2.2.1,pivot_same]
    exact hhi k (by omega)
  intro i j hij hj
  by_cases hjl : j<pivot
  · rw [← (hcd i (by omega) (Or.inl (by omega))).2.2.1,
      ← (hcd j (by omega) (Or.inl (by omega))).2.2.1]
    exact hleft i j hij (by omega)
  · by_cases hip : pivot<i
    · exact hright i j (by omega) hj
    · by_cases hie : i=pivot
      · subst i; exact upper j ⟨hij.2,hj⟩
      · have hi := lower i (by omega)
        by_cases hje : j=pivot
        · subst j; omega
        · have hh := upper j (by omega); omega
end
end KruskalUnionFind
