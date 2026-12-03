import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_strips
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section

def WalkLengthList : List (Int×Int) → Int
  | a::b::tl => Manhattan a b + WalkLengthList (b::tl)
  | _ => 0
def CoordinateVariation (coord:(Int×Int) → Int) : List (Int×Int) → Int
  | a::b::tl => |coord a-coord b| + CoordinateVariation coord (b::tl)
  | _ => 0
def Last {A:Type} (d:A) : List A → A
  | [] => d
  | [a] => a
  | _::b::tl => Last d (b::tl)

theorem walk_length_list (path:List (Int×Int)) : WalkLength path=WalkLengthList path := by
  induction path with
  | nil => exact sum_Z_range_empty _ _ _ (by decide)
  | cons a rest ih =>
    cases rest with
    | nil => exact sum_Z_range_empty _ _ _ (by change (1:Int)-1≤0; omega)
    | cons b tl =>
      have hn:=Zlength_nonneg tl
      change WalkLength (a::b::tl)=Manhattan a b+WalkLengthList (b::tl)
      rw [←ih]
      unfold WalkLength
      have he:Zlength (a::b::tl)-1=Zlength (b::tl):=by simp only [Zlength_cons]; omega
      rw [he,sum_Z_range_cons 0 _ _ (by simp only [Zlength_cons]; omega)]
      change Manhattan a b + _ = Manhattan a b + _
      congr 1
      have he2:Zlength (b::tl)=Zlength (b::tl)-1+1:=by omega
      conv_lhs => rw [he2]
      rw [sum_Z_range_shift_1]
      apply sum_Z_range_ext
      intro i hi
      rw [Znth_cons _ (i+1) _ _ (by omega),Znth_cons _ (i+1+1) _ _ (by omega)]
      simp only [add_sub_cancel_right]

theorem walk_coordinate_split (path:List (Int×Int)) :
    WalkLengthList path=CoordinateVariation Prod.fst path+CoordinateVariation Prod.snd path := by
  induction path with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      change Manhattan a b+WalkLengthList (b::tl)=
        (|a.1-b.1|+CoordinateVariation Prod.fst (b::tl))+(|a.2-b.2|+CoordinateVariation Prod.snd (b::tl))
      rw [ih]
      unfold Manhattan
      omega

theorem variation_nonnegative (coord:(Int×Int) → Int) (path:List (Int×Int)) :
    0≤CoordinateVariation coord path := by
  induction path with
  | nil => exact le_refl _
  | cons a rest ih =>
    cases rest with
    | nil => exact le_refl _
    | cons b tl =>
      change 0≤|coord a-coord b|+CoordinateVariation coord (b::tl)
      exact add_nonneg (abs_nonneg _) ih

theorem last_default {A:Type} (a d e:A) (rest:List A) : Last d (a::rest)=Last e (a::rest) := by
  induction rest generalizing a with
  | nil => rfl
  | cons b tl ih => exact ih b

theorem variation_endpoint (coord:(Int×Int) → Int) (a:Int×Int) (rest:List (Int×Int)) :
    |coord a-coord (Last a (a::rest))|≤CoordinateVariation coord (a::rest) := by
  induction rest generalizing a with
  | nil => simp only [Last,CoordinateVariation,sub_self,abs_zero,le_refl]
  | cons b tl ih =>
    change |coord a-coord (Last a (b::tl))|≤|coord a-coord b|+CoordinateVariation coord (b::tl)
    rw [last_default b a b tl]
    have ht:=abs_add_le (coord a-coord b) (coord b-coord (Last b (b::tl)))
    have hi:=ih b
    have he:coord a-coord b+(coord b-coord (Last b (b::tl)))=coord a-coord (Last b (b::tl)):=by omega
    rw [he] at ht
    omega

theorem variation_via (coord:(Int×Int) → Int) (a r:Int×Int) (rest:List (Int×Int))
    (hr:r∈a::rest) :
    |coord a-coord r|+|coord r-coord (Last a (a::rest))|≤CoordinateVariation coord (a::rest) := by
  induction rest generalizing a with
  | nil =>
    have he:r=a:=by simpa only [List.mem_singleton] using hr
    subst r
    simp only [Last,CoordinateVariation,sub_self,abs_zero,add_zero,le_refl]
  | cons b tl ih =>
    rcases List.mem_cons.mp hr with he | hr
    · subst r
      simpa only [sub_self,abs_zero,zero_add] using variation_endpoint coord a (b::tl)
    · change |coord a-coord r|+|coord r-coord (Last a (b::tl))|≤|coord a-coord b|+CoordinateVariation coord (b::tl)
      rw [last_default b a b tl]
      have hi:=ih b hr
      have ht:=abs_add_le (coord a-coord b) (coord b-coord r)
      have he:coord a-coord b+(coord b-coord r)=coord a-coord r:=by omega
      rw [he] at ht
      omega

theorem nth_last {A:Type} (d a:A) (rest:List A) :
    Znth (Zlength (a::rest)-1) (a::rest) d=Last d (a::rest) := by
  induction rest generalizing a with
  | nil => rfl
  | cons b tl ih =>
    have hn:=Zlength_nonneg tl
    rw [Znth_cons _ _ _ _ (by simp only [Zlength_cons]; omega)]
    have he:Zlength (a::b::tl)-1-1=Zlength (b::tl)-1:=by simp only [Zlength_cons]; omega
    rw [he]
    exact ih b

theorem walk_manhattan_lower {xs ys:List Int} {p q:Int×Int} {path:List (Int×Int)}
    (hw:StreetWalk xs ys p q path) : Manhattan p q≤WalkLength path := by
  rcases hw with ⟨hne,hfirst,hlast,hsteps⟩
  cases path with
  | nil => exact False.elim (hne rfl)
  | cons a rest =>
    have ha:a=p:=hfirst
    subst a
    rw [nth_last,last_default p (0,0) p rest] at hlast
    have hx:=variation_endpoint Prod.fst p rest
    have hy:=variation_endpoint Prod.snd p rest
    rw [hlast] at hx hy
    rw [walk_length_list,walk_coordinate_split]
    unfold Manhattan
    omega

theorem walk_nonnegative (path:List (Int×Int)) : 0≤WalkLength path := by
  rw [walk_length_list,walk_coordinate_split]
  exact add_nonneg (variation_nonnegative _ _) (variation_nonnegative _ _)

theorem distance_exists {xs ys:List Int} {p q:Int×Int} {path:List (Int×Int)}
    (hw:StreetWalk xs ys p q path) : ∃d,StreetDistance xs ys p q d := by
  let Q:=fun v => ∃walk,StreetWalk xs ys p q walk ∧ v=WalkLength walk
  obtain ⟨m,hm,hr,hmin⟩:=min_n_in_range Q (WalkLength path) (walk_nonnegative path)
    ⟨WalkLength path,⟨walk_nonnegative path,le_refl _⟩,path,hw,rfl⟩
  refine ⟨m,m,⟨hm,?_⟩,rfl⟩
  rintro k ⟨walk,hwalk,rfl⟩
  by_cases hk:WalkLength walk≤WalkLength path
  · exact hmin _ ⟨walk_nonnegative walk,hk⟩ ⟨walk,hwalk,rfl⟩
  · change m≤WalkLength walk
    omega

theorem strict_walks_inconvenient {xs ys:List Int} {p q:Int×Int} {path:List (Int×Int)}
    (hw:StreetWalk xs ys p q path)
    (hs:∀walk,StreetWalk xs ys p q walk → Manhattan p q<WalkLength walk) : Inconvenient xs ys p q := by
  obtain ⟨d,hd⟩:=distance_exists hw
  refine ⟨d,hd,?_⟩
  rcases hd with ⟨v,⟨⟨walk,hw,hv⟩,hmin⟩,he⟩
  have hh:=hs walk hw
  change v=d at he
  omega

theorem manhattan_walk_convenient {xs ys:List Int} {p q:Int×Int} {path:List (Int×Int)}
    (hw:StreetWalk xs ys p q path) (hl:WalkLength path=Manhattan p q) : ¬Inconvenient xs ys p q := by
  rintro ⟨d,⟨v,⟨hm,hmin⟩,he⟩,hg⟩
  have hh:=hmin (WalkLength path) ⟨path,hw,rfl⟩
  change v≤WalkLength path at hh
  change v=d at he
  omega
end
end CF09P063
