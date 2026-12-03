import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_geometry
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section

theorem vertical_horizontal {xs ys:List Int} {a b:Int×Int} (hx:a.1∈xs) (hy:b.2∈ys) : ¬Inconvenient xs ys a b := by
  have hw:StreetWalk xs ys a b [a,(a.1,b.2),b]:=walk_three (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hy⟩)
  apply manhattan_walk_convenient hw
  rw [walk_length_list]
  simp only [WalkLengthList,Manhattan,sub_self,abs_zero,zero_add,add_zero]
  omega

theorem horizontal_vertical {xs ys:List Int} {a b:Int×Int} (hy:a.2∈ys) (hx:b.1∈xs) : ¬Inconvenient xs ys a b := by
  have hw:StreetWalk xs ys a b [a,(b.1,a.2),b]:=walk_three (Or.inr ⟨rfl,hy⟩) (Or.inl ⟨rfl,hx⟩)
  apply manhattan_walk_convenient hw
  rw [walk_length_list]
  simp only [WalkLengthList,Manhattan,sub_self,abs_zero,zero_add,add_zero]

theorem abs_via_between {a b c:Int} (h:(a≤c ∧ c≤b) ∨ (b≤c ∧ c≤a)) : |a-c|+|c-b|=|a-b| := by
  rcases h with h | h
  · rw [abs_of_nonpos (show a-c≤0 by omega),abs_of_nonpos (show c-b≤0 by omega),abs_of_nonpos (show a-b≤0 by omega)]; omega
  · rw [abs_of_nonneg (show 0≤a-c by omega),abs_of_nonneg (show 0≤c-b by omega),abs_of_nonneg (show 0≤a-b by omega)]; omega

theorem vertical_via_horizontal {xs ys:List Int} {a b:Int×Int} {y:Int}
    (hxa:a.1∈xs) (hxb:b.1∈xs) (hy:y∈ys) (h:(a.2≤y ∧ y≤b.2) ∨ (b.2≤y ∧ y≤a.2)) : ¬Inconvenient xs ys a b := by
  have hw:StreetWalk xs ys a b [a,(a.1,y),(b.1,y),b]:=walk_four (Or.inl ⟨rfl,hxa⟩) (Or.inr ⟨rfl,hy⟩) (Or.inl ⟨rfl,hxb⟩)
  apply manhattan_walk_convenient hw
  rw [walk_length_list]
  simp only [WalkLengthList,Manhattan,sub_self,abs_zero,zero_add,add_zero]
  have he:=abs_via_between h
  omega

theorem horizontal_via_vertical {xs ys:List Int} {a b:Int×Int} {x:Int}
    (hya:a.2∈ys) (hyb:b.2∈ys) (hx:x∈xs) (h:(a.1≤x ∧ x≤b.1) ∨ (b.1≤x ∧ x≤a.1)) : ¬Inconvenient xs ys a b := by
  have hw:StreetWalk xs ys a b [a,(x,a.2),(x,b.2),b]:=walk_four (Or.inr ⟨rfl,hya⟩) (Or.inl ⟨rfl,hx⟩) (Or.inr ⟨rfl,hyb⟩)
  apply manhattan_walk_convenient hw
  rw [walk_length_list]
  simp only [WalkLengthList,Manhattan,sub_self,abs_zero,zero_add,add_zero]
  have he:=abs_via_between h
  omega

theorem vertical_entry_on_street {xs ys:List Int} {a:Int×Int} {g k:Int}
    (hm:mono_inc ys) (hon:OnStreet xs ys a) (he:VerticalEntry xs ys a g k) : a.1∈xs := by
  rcases hon with hx | hy
  · exact hx
  · exact False.elim (strip_nonnegative_not_member hm he.1 he.2.1 hy)

theorem horizontal_entry_on_street {xs ys:List Int} {a:Int×Int} {g k:Int}
    (he:HorizontalEntry xs ys a g k) : a.2∈ys := by
  rcases he.1 with ⟨_,hy⟩ | ⟨hr,_⟩
  · exact hy
  · omega

theorem vertical_entries_iff {xs ys:List Int} {a b:Int×Int} {ga ka gb kb:Int}
    (hm:mono_inc ys) (ha:OnStreet xs ys a) (hb:OnStreet xs ys b)
    (hea:VerticalEntry xs ys a ga ka) (heb:VerticalEntry xs ys b gb kb) :
    Inconvenient xs ys a b ↔ ga=gb ∧ ka≠kb := by
  have hxa:=vertical_entry_on_street hm ha hea
  have hxb:=vertical_entry_on_street hm hb heb
  rcases hea with ⟨hsa,hga,rfl⟩
  rcases heb with ⟨hsb,hgb,rfl⟩
  constructor
  · intro hi
    constructor
    · by_contra hn
      obtain ⟨c,hc,hbetween⟩:=different_strips_between hm hsa hga hsb hgb hn
      exact vertical_via_horizontal hxa hxb hc hbetween hi
    · intro he
      exact segment_convenient (Or.inl ⟨he,hxa⟩) hi
  · rintro ⟨rfl,hne⟩
    exact vertical_same_strip hm hsa hsb hga hxa hxb hne

theorem horizontal_entries_iff {xs ys:List Int} {a b:Int×Int} {ga ka gb kb:Int}
    (hm:mono_inc xs) (hea:HorizontalEntry xs ys a ga ka) (heb:HorizontalEntry xs ys b gb kb) :
    Inconvenient xs ys a b ↔ ga=gb ∧ ka≠kb := by
  have hya:=horizontal_entry_on_street hea
  have hyb:=horizontal_entry_on_street heb
  rcases hea with ⟨_,hsa,hga,rfl⟩
  rcases heb with ⟨_,hsb,hgb,rfl⟩
  constructor
  · intro hi
    constructor
    · by_contra hn
      obtain ⟨c,hc,hbetween⟩:=different_strips_between hm hsa hga hsb hgb hn
      exact horizontal_via_vertical hya hyb hc hbetween hi
    · intro he
      exact segment_convenient (Or.inr ⟨he,hya⟩) hi
  · rintro ⟨rfl,hne⟩
    exact horizontal_same_strip hm hsa hsb hga hya hyb hne

theorem vertical_horizontal_entries {xs ys:List Int} {a b:Int×Int} {ga ka gb kb:Int}
    (hm:mono_inc ys) (ha:OnStreet xs ys a) (hea:VerticalEntry xs ys a ga ka)
    (heb:HorizontalEntry xs ys b gb kb) : ¬Inconvenient xs ys a b :=
  vertical_horizontal (vertical_entry_on_street hm ha hea) (horizontal_entry_on_street heb)

theorem horizontal_vertical_entries {xs ys:List Int} {a b:Int×Int} {ga ka gb kb:Int}
    (hm:mono_inc ys) (hb:OnStreet xs ys b) (hea:HorizontalEntry xs ys a ga ka)
    (heb:VerticalEntry xs ys b gb kb) : ¬Inconvenient xs ys a b :=
  horizontal_vertical (horizontal_entry_on_street hea) (vertical_entry_on_street hm hb heb)

theorem intersection_second {xs ys:List Int} {a b:Int×Int}
    (ha:OnStreet xs ys a) (hx:b.1∈xs) (hy:b.2∈ys) : ¬Inconvenient xs ys a b := by
  rcases ha with h | h
  · exact vertical_horizontal h hy
  · exact horizontal_vertical h hx
end
end CF09P063
