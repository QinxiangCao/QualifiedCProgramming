import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_entries
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section

theorem vertical_functional {xs ys:List Int} {p:Int×Int} {g1 k1 g2 k2:Int}
    (hm:mono_inc ys) (h1:VerticalEntry xs ys p g1 k1) (h2:VerticalEntry xs ys p g2 k2) : g1=g2 ∧ k1=k2 :=
  ⟨strip_unique hm h1.1 h2.1,by have := h1.2.2; have := h2.2.2; omega⟩

theorem horizontal_functional {xs ys:List Int} {p:Int×Int} {g1 k1 g2 k2:Int}
    (hm:mono_inc xs) (h1:HorizontalEntry xs ys p g1 k1) (h2:HorizontalEntry xs ys p g2 k2) : g1=g2 ∧ k1=k2 :=
  ⟨strip_unique hm h1.2.1 h2.2.1,by have := h1.2.2.2; have := h2.2.2.2; omega⟩

theorem inconvenient_vertical_iff {xs ys:List Int} {q cur:Int×Int} {g k:Int}
    (hm:mono_inc ys) (hq:OnStreet xs ys q) (hc:OnStreet xs ys cur)
    (he:VerticalEntry xs ys cur g k) :
    Inconvenient xs ys q cur ↔ ∃kq,VerticalEntry xs ys q g kq ∧ kq≠k := by
  have hxc:=vertical_entry_on_street hm hc he
  have hge:=he.2.1
  have hkey:=he.2.2
  rcases he.1 with ⟨hbad,_⟩ | ⟨hr,hl,hh⟩
  · omega
  have hlo:Znth g ys 0∈ys:=Znth_In_Zlength _ _ _ ⟨hr.1,by omega⟩
  have hhi:Znth (g+1) ys 0∈ys:=Znth_In_Zlength _ _ _ ⟨by omega,by omega⟩
  constructor
  · intro hinc
    rcases hq with hxq | hyq
    · have hins:Znth g ys 0<q.2 ∧ q.2<Znth (g+1) ys 0 := by
        by_cases hlow:q.2≤Znth g ys 0
        · exact False.elim (vertical_via_horizontal hxq hxc hlo (Or.inl ⟨hlow,by omega⟩) hinc)
        · by_cases hhigh:Znth (g+1) ys 0≤q.2
          · exact False.elim (vertical_via_horizontal hxq hxc hhi (Or.inr ⟨by omega,hhigh⟩) hinc)
          · omega
      refine ⟨q.1,⟨Or.inr ⟨hr,hins⟩,hge,rfl⟩,?_⟩
      intro heq
      exact segment_convenient (Or.inl ⟨by omega,hxq⟩) hinc
    · exact False.elim (horizontal_vertical hyq hxc hinc)
  · rintro ⟨kq,heq,hne⟩
    exact (vertical_entries_iff hm hq hc heq he).mpr ⟨rfl,hne⟩

theorem inconvenient_horizontal_iff {xs ys:List Int} {q cur:Int×Int} {g k:Int}
    (hm:mono_inc xs) (hq:OnStreet xs ys q) (he:HorizontalEntry xs ys cur g k) :
    Inconvenient xs ys q cur ↔ ∃kq,HorizontalEntry xs ys q g kq ∧ kq≠k := by
  have hyc:=horizontal_entry_on_street he
  have hge:=he.2.2.1
  have hkey:=he.2.2.2
  rcases he.2.1 with ⟨hbad,_⟩ | ⟨hr,hl,hh⟩
  · omega
  have hlo:Znth g xs 0∈xs:=Znth_In_Zlength _ _ _ ⟨hr.1,by omega⟩
  have hhi:Znth (g+1) xs 0∈xs:=Znth_In_Zlength _ _ _ ⟨by omega,by omega⟩
  constructor
  · intro hinc
    rcases hq with hxq | hyq
    · exact False.elim (vertical_horizontal hxq hyc hinc)
    · have hins:Znth g xs 0<q.1 ∧ q.1<Znth (g+1) xs 0 := by
        by_cases hlow:q.1≤Znth g xs 0
        · exact False.elim (horizontal_via_vertical hyq hyc hlo (Or.inl ⟨hlow,by omega⟩) hinc)
        · by_cases hhigh:Znth (g+1) xs 0≤q.1
          · exact False.elim (horizontal_via_vertical hyq hyc hhi (Or.inr ⟨by omega,hhigh⟩) hinc)
          · omega
      refine ⟨q.2,⟨Or.inl ⟨rfl,hyq⟩,Or.inr ⟨hr,hins⟩,hge,rfl⟩,?_⟩
      intro heq
      exact segment_convenient (Or.inr ⟨by omega,hyq⟩) hinc
  · rintro ⟨kq,heq,hne⟩
    exact (horizontal_entries_iff hm heq he).mpr ⟨rfl,hne⟩
end
end CF09P063
