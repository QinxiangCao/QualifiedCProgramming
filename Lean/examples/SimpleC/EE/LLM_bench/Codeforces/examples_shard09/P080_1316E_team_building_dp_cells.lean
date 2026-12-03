import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_lib
namespace CF09P080
open AUXLib MaxMinLib
noncomputable section

def MaxCell (P:Int→Prop) (value:Int) : Prop :=
  max_value_of_subset (·≤·) P id value ∨ (value=TeamNegInf ∧ ∀score:Int,¬P score)

theorem maxcell_congr {P Q:Int→Prop} {v:Int} (h:∀s,P s↔Q s) (hv:MaxCell P v) : MaxCell Q v := by
  rcases hv with ⟨best,⟨hb,hu⟩,he⟩ | ⟨he,hn⟩
  · left
    exact ⟨best,⟨(h best).mp hb,fun s hs => hu s ((h s).mpr hs)⟩,he⟩
  · right
    exact ⟨he,fun s hs => hn s ((h s).mpr hs)⟩

theorem maxcell_upper {P:Int→Prop} {v s:Int} (h:MaxCell P v) (hs:P s) : s≤v := by
  rcases h with ⟨best,⟨hb,hu⟩,he⟩ | ⟨he,hn⟩
  · have hh:=hu s hs; dsimp only [id] at he hh; omega
  · exact False.elim (hn s hs)

theorem maxcell_insert_write {P:Int→Prop} {v s:Int} (h:MaxCell P v) (hs:v≤s) :
    MaxCell (fun x => P x ∨ x=s) s := by
  left
  refine ⟨s,⟨Or.inr rfl,?_⟩,rfl⟩
  intro x hx
  rcases hx with hx | rfl
  · exact le_trans (maxcell_upper h hx) hs
  · exact le_refl _

theorem maxcell_insert_skip {P:Int→Prop} {v s:Int} (h:MaxCell P v) (hs:s≤v) (hpos:TeamNegInf<s) :
    MaxCell (fun x => P x ∨ x=s) v := by
  rcases h with ⟨best,⟨hb,hu⟩,he⟩ | ⟨he,hn⟩
  · left
    refine ⟨best,⟨Or.inl hb,?_⟩,he⟩
    intro x hx
    rcases hx with hx | rfl
    · exact hu x hx
    · dsimp only [id] at he ⊢; omega
  · omega

theorem source_expand (aud order:List Int) (skill:List (List Int))
    (p k processed:Int) (old:List Int) (source target score:Int) (hs:0≤source) :
    TeamTransitionCandidate aud order skill p k processed old (source+1) target score ↔
      (TeamTransitionCandidate aud order skill p k processed old source target score ∨
       TeamCurrentSourceCandidate aud order skill p k processed old source p target score) := by
  constructor
  · rintro ⟨origin,sv,ho,hsv,hfinite,hcase⟩
    by_cases hlt:origin<source
    · exact Or.inl ⟨origin,sv,⟨ho.1,hlt⟩,hsv,hfinite,hcase⟩
    · have he:origin=source:=by omega
      subst origin
      subst sv
      exact Or.inr ⟨hfinite,hcase⟩
  · rintro (⟨origin,sv,ho,hsv,hfinite,hcase⟩ | ⟨hfinite,hcase⟩)
    · exact ⟨origin,sv,⟨ho.1,by omega⟩,hsv,hfinite,hcase⟩
    · exact ⟨source,Znth source old TeamNegInf,⟨hs,by omega⟩,rfl,hfinite,hcase⟩

theorem source_close {aud order:List Int} {skill:List (List Int)} {p k processed:Int}
    {old next:List Int} {source:Int} (hs:0≤source)
    (hp:BoundedTeamRoleUpdateProgress aud order skill p k processed old next source p) :
    BoundedTeamNextRowProgress aud order skill p k processed old next (source+1) := by
  intro target ht
  exact maxcell_congr (fun s => (source_expand aud order skill p k processed old source target s hs).symm) (hp target ht)

theorem source_skip {aud order:List Int} {skill:List (List Int)} {p k processed:Int}
    {old next:List Int} {source:Int} (hz:Znth source old TeamNegInf=TeamNegInf)
    (hp:BoundedTeamNextRowProgress aud order skill p k processed old next source) :
    BoundedTeamNextRowProgress aud order skill p k processed old next (source+1) := by
  intro target ht
  apply maxcell_congr (hv:=hp target ht)
  intro score
  constructor
  · rintro ⟨origin,sv,ho,hsv,hfinite,hcase⟩
    exact ⟨origin,sv,⟨ho.1,by omega⟩,hsv,hfinite,hcase⟩
  · rintro ⟨origin,sv,ho,hsv,hfinite,hcase⟩
    have hlt:origin<source:=by
      by_contra hn
      have he:origin=source:=by omega
      subst origin
      exact hfinite (hsv.trans hz)
    exact ⟨origin,sv,⟨ho.1,hlt⟩,hsv,hfinite,hcase⟩
end
end CF09P080
