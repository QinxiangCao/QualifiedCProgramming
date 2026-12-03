import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_dp_cells
namespace CF09P080
open AUXLib MaxMinLib
noncomputable section

def RoleCandidates (aud order:List Int) (skill:List (List Int)) (p k processed:Int)
    (old:List Int) (source role query value:Int) : Prop :=
  TeamTransitionCandidate aud order skill p k processed old source query value ∨
  TeamCurrentSourceCandidate aud order skill p k processed old source role query value

theorem role_expand (aud order:List Int) (skill:List (List Int)) (p k processed:Int)
    (old:List Int) (source role query value:Int) (hr:0≤role) (hf:Znth source old TeamNegInf≠TeamNegInf) :
    RoleCandidates aud order skill p k processed old source (role+1) query value ↔
      (RoleCandidates aud order skill p k processed old source role query value ∨
       (Z.testbit source role=false ∧ query=Z.lor source (Z.pow 2 role) ∧
        value=Znth source old TeamNegInf+Znth role (Znth (Znth (Zlength order-1-processed) order 0) skill []) 0)) := by
  constructor
  · rintro (ht | ⟨hfinite,hcase⟩)
    · exact Or.inl (Or.inl ht)
    rcases hcase with hsame | haud | ⟨r,hrange,hbit,htarget,hscore⟩
    · exact Or.inl (Or.inr ⟨hfinite,Or.inl hsame⟩)
    · exact Or.inl (Or.inr ⟨hfinite,Or.inr (Or.inl haud)⟩)
    · by_cases hlt:r<role
      · exact Or.inl (Or.inr ⟨hfinite,Or.inr (Or.inr ⟨r,⟨hrange.1,hlt⟩,hbit,htarget,hscore⟩)⟩)
      · have he:r=role:=by omega
        subst r
        exact Or.inr ⟨hbit,htarget,hscore⟩
  · rintro ((ht | ⟨hfinite,hcase⟩) | ⟨hbit,htarget,hscore⟩)
    · exact Or.inl ht
    · right
      refine ⟨hfinite,?_⟩
      rcases hcase with hsame | haud | ⟨r,hrange,hbit,htarget,hscore⟩
      · exact Or.inl hsame
      · exact Or.inr (Or.inl haud)
      · exact Or.inr (Or.inr ⟨r,⟨hrange.1,by omega⟩,hbit,htarget,hscore⟩)
    · exact Or.inr ⟨hf,Or.inr (Or.inr ⟨role,⟨hr,by omega⟩,hbit,htarget,hscore⟩)⟩

theorem role_write {aud order:List Int} {skill:List (List Int)} {p k processed:Int}
    {old next:List Int} {source role target score:Int} (hr:0≤role ∧ role<p)
    (ht:target=Z.lor source (Z.pow 2 role)) (hb:Z.testbit source role=false)
    (hscore:score=Znth source old TeamNegInf+Znth role (Znth (Znth (Zlength order-1-processed) order 0) skill []) 0)
    (hf:Znth source old TeamNegInf≠TeamNegInf) (htr:0≤target ∧ target<Z.pow 2 p)
    (hlen:Z.pow 2 p≤Zlength next) (hbetter:Znth target next TeamNegInf<score)
    (hp:BoundedTeamRoleUpdateProgress aud order skill p k processed old next source role) :
    BoundedTeamRoleUpdateProgress aud order skill p k processed old (replace_Znth target score next) source (role+1) := by
  intro query hq
  have hx:=role_expand aud order skill p k processed old source role query
  have he:∀v,RoleCandidates aud order skill p k processed old source (role+1) query v ↔
      (RoleCandidates aud order skill p k processed old source role query v ∨ (query=target ∧ v=score)):=by
    intro v
    rw [hx v hr.1 hf]
    simp only [hb,true_and,←ht,←hscore]
  by_cases hqt:query=target
  · subst query
    rw [Znth_replace_Znth_Same _ _ _ _ ⟨htr.1,by omega⟩]
    apply maxcell_congr (hv:=maxcell_insert_write (hp target hq) (le_of_lt hbetter))
    intro v
    simpa only [RoleCandidates,true_and] using (he v).symm
  · rw [Znth_replace_Znth_Diff _ _ _ _ _ ⟨htr.1,by omega⟩ ⟨hq.1,by omega⟩ (Ne.symm hqt)]
    apply maxcell_congr (hv:=hp query hq)
    intro v
    simpa only [RoleCandidates,hqt,false_and,or_false] using (he v).symm

theorem role_skip_used {aud order:List Int} {skill:List (List Int)} {p k processed:Int}
    {old next:List Int} {source role:Int} (hr:0≤role) (hb:Z.testbit source role=true)
    (hf:Znth source old TeamNegInf≠TeamNegInf)
    (hp:BoundedTeamRoleUpdateProgress aud order skill p k processed old next source role) :
    BoundedTeamRoleUpdateProgress aud order skill p k processed old next source (role+1) := by
  intro query hq
  apply maxcell_congr (hv:=hp query hq)
  intro v
  simpa only [RoleCandidates,hb,Bool.true_eq_false,false_and,or_false] using
    (role_expand aud order skill p k processed old source role query v hr hf).symm

theorem role_skip_score {aud order:List Int} {skill:List (List Int)} {p k processed:Int}
    {old next:List Int} {source role target score:Int} (hr:0≤role)
    (ht:target=Z.lor source (Z.pow 2 role)) (hb:Z.testbit source role=false)
    (hscore:score=Znth source old TeamNegInf+Znth role (Znth (Znth (Zlength order-1-processed) order 0) skill []) 0)
    (hf:Znth source old TeamNegInf≠TeamNegInf) (hle:score≤Znth target next TeamNegInf) (hpos:TeamNegInf<score)
    (hp:BoundedTeamRoleUpdateProgress aud order skill p k processed old next source role) :
    BoundedTeamRoleUpdateProgress aud order skill p k processed old next source (role+1) := by
  intro query hq
  have he:∀v,RoleCandidates aud order skill p k processed old source (role+1) query v ↔
      (RoleCandidates aud order skill p k processed old source role query v ∨ (query=target ∧ v=score)):=by
    intro v
    rw [role_expand aud order skill p k processed old source role query v hr hf]
    simp only [hb,true_and,←ht,←hscore]
  by_cases hqt:query=target
  · subst query
    apply maxcell_congr (hv:=maxcell_insert_skip (hp target hq) hle hpos)
    intro v
    simpa only [RoleCandidates,true_and] using (he v).symm
  · apply maxcell_congr (hv:=hp query hq)
    intro v
    simpa only [RoleCandidates,hqt,false_and,or_false] using (he v).symm
end
end CF09P080
