import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_lib
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section

theorem member_index {A:Type} (l:List A) (d x:A) (hx:x∈l) : ∃i:Int,(0≤i ∧ i<Zlength l) ∧ Znth i l d=x := by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx
  refine ⟨(i:Int),⟨by omega,by simp only [Zlength,Int.ofNat_eq_coe]; omega⟩,?_⟩
  simpa only [Znth,Int.toNat_natCast,List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using he

theorem mono_weak {l:List Int} (h:mono_inc l) {i j:Int} (hi:0≤i) (hij:i≤j) (hj:j<Zlength l) :
    Znth i l 0≤Znth j l 0 := by
  by_cases he:i=j
  · rw [he]
  · exact le_of_lt (h i j hi (by omega) hj)

theorem member_outside_gap {l:List Int} {r v:Int} (h:mono_inc l) (hr:0≤r ∧ r<Zlength l-1) (hv:v∈l) :
    v≤Znth r l 0 ∨ Znth (r+1) l 0≤v := by
  obtain ⟨i,hi,he⟩:=member_index l 0 v hv
  by_cases hb:i≤r
  · left; rw [←he]; exact mono_weak h hi.1 hb (by omega)
  · right; rw [←he]; exact mono_weak h (by omega) (by omega) hi.2

theorem strip_nonnegative_not_member {streets:List Int} {v g:Int}
    (hm:mono_inc streets) (hs:StripIndex streets v g) (hg:0≤g) : v∉streets := by
  intro hin
  rcases hs with ⟨he,_⟩ | ⟨hr,hlo,hhi⟩
  · omega
  · have hh:=member_outside_gap hm hr hin; omega

theorem strip_unique {streets:List Int} {v a b:Int} (hm:mono_inc streets)
    (ha:StripIndex streets v a) (hb:StripIndex streets v b) : a=b := by
  rcases ha with ⟨rfl,hmem⟩ | ⟨hra,hla,hha⟩
  · rcases hb with ⟨he,_⟩ | ⟨hrb,hlb,hhb⟩
    · omega
    · have hc:=member_outside_gap hm hrb hmem; omega
  · rcases hb with ⟨he,hmem⟩ | ⟨hrb,hlb,hhb⟩
    · have hc:=member_outside_gap hm hra hmem; omega
    · by_contra hne
      by_cases hab:a<b
      · have hh:=mono_weak hm (i:=a+1) (j:=b) (by omega) (by omega) (by omega); omega
      · have hh:=mono_weak hm (i:=b+1) (j:=a) (by omega) (by omega) (by omega); omega

theorem different_strips_between {streets:List Int} {v1 v2 g1 g2:Int}
    (hm:mono_inc streets) (hs1:StripIndex streets v1 g1) (hg1:0≤g1)
    (hs2:StripIndex streets v2 g2) (hg2:0≤g2) (hne:g1≠g2) :
    ∃c,c∈streets ∧ ((v1≤c ∧ c≤v2) ∨ (v2≤c ∧ c≤v1)) := by
  rcases hs1 with ⟨he,_⟩ | ⟨hr1,hl1,hh1⟩
  · omega
  rcases hs2 with ⟨he,_⟩ | ⟨hr2,hl2,hh2⟩
  · omega
  by_cases hb:g1<g2
  · refine ⟨Znth (g1+1) streets 0,Znth_In_Zlength streets 0 (g1+1) ⟨by omega,by omega⟩,Or.inl ⟨by omega,?_⟩⟩
    have hh:=mono_weak hm (i:=g1+1) (j:=g2) (by omega) (by omega) (by omega)
    omega
  · refine ⟨Znth (g2+1) streets 0,Znth_In_Zlength streets 0 (g2+1) ⟨by omega,by omega⟩,Or.inr ⟨by omega,?_⟩⟩
    have hh:=mono_weak hm (i:=g2+1) (j:=g1) (by omega) (by omega) (by omega)
    omega
end
end CF09P063
