import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_walk
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section

def StreetSegments (xs ys:List Int) : List (Int×Int) → Prop
  | a::b::tl => StreetSegment xs ys a b ∧ StreetSegments xs ys (b::tl)
  | _ => True

theorem indexed_segments {xs ys:List Int} (path:List (Int×Int))
    (hs:∀i,0≤i ∧ i<Zlength path-1 → StreetSegment xs ys (Znth i path (0,0)) (Znth (i+1) path (0,0))) :
    StreetSegments xs ys path := by
  induction path with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b tl =>
      have hn:=Zlength_nonneg tl
      refine ⟨hs 0 (by simp only [Zlength_cons]; omega),ih ?_⟩
      intro i hi
      have hh:=hs (i+1) (by simp only [Zlength_cons] at *; omega)
      rw [Znth_cons _ (i+1) _ _ (by omega),Znth_cons _ (i+1+1) _ _ (by omega)] at hh
      simpa only [add_sub_cancel_right] using hh

theorem segments_constant {xs ys:List Int} (coord:(Int×Int) → Int) (P:(Int×Int) → Prop)
    (step:∀a b,StreetSegment xs ys a b → ¬P a → coord a=coord b)
    (a:Int×Int) (rest:List (Int×Int)) (hs:StreetSegments xs ys (a::rest))
    (hn:∀r,r∈a::rest → ¬P r) : ∀r,r∈a::rest → coord r=coord a := by
  induction rest generalizing a with
  | nil => intro r hr; have he:r=a:=List.mem_singleton.mp hr; rw [he]
  | cons b tl ih =>
    have hab:=step a b hs.1 (hn a (List.mem_cons_self ..))
    intro r hr
    rcases List.mem_cons.mp hr with he | hr
    · rw [he]
    · have hh:=ih b hs.2 (fun r hr => hn r (List.mem_cons_of_mem a hr)) r hr
      omega

theorem last_member {A:Type} (d a:A) (rest:List A) : Last d (a::rest)∈a::rest := by
  induction rest generalizing a with
  | nil => exact List.mem_cons_self ..
  | cons b tl ih => exact List.mem_cons_of_mem a (ih b)

theorem walk_hits {xs ys:List Int} {p q:Int×Int} {path:List (Int×Int)}
    (coord:(Int×Int) → Int) (P:(Int×Int) → Prop)
    (step:∀a b,StreetSegment xs ys a b → ¬P a → coord a=coord b)
    (hw:StreetWalk xs ys p q path) (hc:coord p≠coord q) : ∃r,r∈path ∧ P r := by
  classical
  by_contra hn
  have hnone:∀r,r∈path → ¬P r:=by intro r hr hp; exact hn ⟨r,hr,hp⟩
  rcases hw with ⟨hne,hfirst,hlast,hs⟩
  cases path with
  | nil => exact hne rfl
  | cons a rest =>
    have ha:a=p:=hfirst
    subst a
    rw [nth_last] at hlast
    have hh:=segments_constant coord P step p rest (indexed_segments _ hs) hnone _ (last_member (0,0) p rest)
    rw [hlast] at hh
    exact hc hh.symm

theorem walk_x_hits {xs ys:List Int} {p q:Int×Int} {path:List (Int×Int)}
    (hw:StreetWalk xs ys p q path) (hc:p.1≠q.1) : ∃r,r∈path ∧ r.2∈ys := by
  apply walk_hits Prod.fst (fun r => r.2∈ys) ?_ hw hc
  intro a b hs hn
  rcases hs with h | h
  · exact h.1
  · exact False.elim (hn h.2)

theorem walk_y_hits {xs ys:List Int} {p q:Int×Int} {path:List (Int×Int)}
    (hw:StreetWalk xs ys p q path) (hc:p.2≠q.2) : ∃r,r∈path ∧ r.1∈xs := by
  apply walk_hits Prod.snd (fun r => r.1∈xs) ?_ hw hc
  intro a b hs hn
  rcases hs with h | h
  · exact False.elim (hn h.2)
  · exact h.1

theorem abs_via_outside {lo hi a b r:Int} (ha:lo<a ∧ a<hi) (hb:lo<b ∧ b<hi)
    (hr:r≤lo ∨ hi≤r) : |a-b| < |a-r|+|r-b| := by
  rcases hr with hr | hr
  · rw [abs_of_nonneg (show 0≤a-r by omega),abs_of_nonpos (show r-b≤0 by omega)]
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (show a-b≤0 by omega)]; omega
    · rw [abs_of_nonneg (show 0≤a-b by omega)]; omega
  · rw [abs_of_nonpos (show a-r≤0 by omega),abs_of_nonneg (show 0≤r-b by omega)]
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (show a-b≤0 by omega)]; omega
    · rw [abs_of_nonneg (show 0≤a-b by omega)]; omega

theorem walk_coordinate_endpoint {xs ys:List Int} {p q:Int×Int} {path:List (Int×Int)}
    (coord:(Int×Int) → Int) (hw:StreetWalk xs ys p q path) : |coord p-coord q|≤CoordinateVariation coord path := by
  rcases hw with ⟨hne,hfirst,hlast,hs⟩
  cases path with
  | nil => exact False.elim (hne rfl)
  | cons a rest =>
    have ha:a=p:=hfirst
    subst a
    rw [nth_last,last_default p (0,0) p rest] at hlast
    have hh:=variation_endpoint coord p rest
    rwa [hlast] at hh

theorem walk_coordinate_via {xs ys:List Int} {p q r:Int×Int} {path:List (Int×Int)}
    (coord:(Int×Int) → Int) (hw:StreetWalk xs ys p q path) (hr:r∈path) :
    |coord p-coord r|+|coord r-coord q|≤CoordinateVariation coord path := by
  rcases hw with ⟨hne,hfirst,hlast,hs⟩
  cases path with
  | nil => exact False.elim (hne rfl)
  | cons a rest =>
    have ha:a=p:=hfirst
    subst a
    rw [nth_last,last_default p (0,0) p rest] at hlast
    have hh:=variation_via coord p r rest hr
    rwa [hlast] at hh

theorem walk_two {xs ys:List Int} {a b:Int×Int} (h:StreetSegment xs ys a b) : StreetWalk xs ys a b [a,b] := by
  refine ⟨(by intro h; cases h),rfl,rfl,?_⟩
  intro i hi
  have he:i=0:=by change 0≤i ∧ i<1 at hi; omega
  subst i
  exact h

theorem walk_three {xs ys:List Int} {a b c:Int×Int} (h1:StreetSegment xs ys a b)
    (h2:StreetSegment xs ys b c) : StreetWalk xs ys a c [a,b,c] := by
  refine ⟨(by intro h; cases h),rfl,rfl,?_⟩
  intro i hi
  have he:i=0 ∨ i=1:=by change 0≤i ∧ i<2 at hi; omega
  rcases he with rfl | rfl
  · exact h1
  · exact h2

theorem walk_four {xs ys:List Int} {a b c d:Int×Int} (h1:StreetSegment xs ys a b)
    (h2:StreetSegment xs ys b c) (h3:StreetSegment xs ys c d) : StreetWalk xs ys a d [a,b,c,d] := by
  refine ⟨(by intro h; cases h),rfl,rfl,?_⟩
  intro i hi
  have he:i=0 ∨ i=1 ∨ i=2:=by change 0≤i ∧ i<3 at hi; omega
  rcases he with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

theorem vertical_same_strip {xs ys:List Int} {a b:Int×Int} {g:Int}
    (hm:mono_inc ys) (ha:StripIndex ys a.2 g) (hb:StripIndex ys b.2 g) (hg:0≤g)
    (hxa:a.1∈xs) (hxb:b.1∈xs) (hne:a.1≠b.1) : Inconvenient xs ys a b := by
  rcases ha with ha | ⟨hgr,ha⟩
  · omega
  rcases hb with hb | ⟨hgr',hb⟩
  · omega
  have hlo:Znth g ys 0∈ys:=Znth_In_Zlength _ _ _ ⟨hg,by omega⟩
  have hw:StreetWalk xs ys a b [a,(a.1,Znth g ys 0),(b.1,Znth g ys 0),b]:=
    walk_four (Or.inl ⟨rfl,hxa⟩) (Or.inr ⟨rfl,hlo⟩) (Or.inl ⟨rfl,hxb⟩)
  apply strict_walks_inconvenient hw
  intro walk hw
  obtain ⟨r,hr,hry⟩:=walk_x_hits hw hne
  have hout:=member_outside_gap hm hgr hry
  have hstrict:=abs_via_outside ha hb hout
  have hv:=walk_coordinate_via Prod.snd hw hr
  have he:=walk_coordinate_endpoint Prod.fst hw
  rw [walk_length_list,walk_coordinate_split]
  unfold Manhattan
  change |a.2-r.2|+|r.2-b.2|≤_ at hv
  change |a.1-b.1|≤_ at he
  omega

theorem horizontal_same_strip {xs ys:List Int} {a b:Int×Int} {g:Int}
    (hm:mono_inc xs) (ha:StripIndex xs a.1 g) (hb:StripIndex xs b.1 g) (hg:0≤g)
    (hya:a.2∈ys) (hyb:b.2∈ys) (hne:a.2≠b.2) : Inconvenient xs ys a b := by
  rcases ha with ha | ⟨hgr,ha⟩
  · omega
  rcases hb with hb | ⟨hgr',hb⟩
  · omega
  have hlo:Znth g xs 0∈xs:=Znth_In_Zlength _ _ _ ⟨hg,by omega⟩
  have hw:StreetWalk xs ys a b [a,(Znth g xs 0,a.2),(Znth g xs 0,b.2),b]:=
    walk_four (Or.inr ⟨rfl,hya⟩) (Or.inl ⟨rfl,hlo⟩) (Or.inr ⟨rfl,hyb⟩)
  apply strict_walks_inconvenient hw
  intro walk hw
  obtain ⟨r,hr,hrx⟩:=walk_y_hits hw hne
  have hout:=member_outside_gap hm hgr hrx
  have hstrict:=abs_via_outside ha hb hout
  have hv:=walk_coordinate_via Prod.fst hw hr
  have he:=walk_coordinate_endpoint Prod.snd hw
  rw [walk_length_list,walk_coordinate_split]
  unfold Manhattan
  change |a.1-r.1|+|r.1-b.1|≤_ at hv
  change |a.2-b.2|≤_ at he
  omega

theorem segment_convenient {xs ys:List Int} {a b:Int×Int} (h:StreetSegment xs ys a b) : ¬Inconvenient xs ys a b := by
  apply manhattan_walk_convenient (walk_two h)
  rw [walk_length_list]
  change Manhattan a b+0=Manhattan a b
  omega
end
end CF09P063
