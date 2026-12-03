import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_role_step
namespace CF09P080
open AUXLib MaxMinLib
noncomputable section

theorem current_zero_target {aud order:List Int} {skill:List (List Int)} {p k i source target score:Int} {old:List Int}
    (h:TeamCurrentSourceCandidate aud order skill p k i old source 0 target score) : target=source := by
  rcases h with ⟨hf,hs | ⟨used,hc,he,ht,hv⟩ | ⟨role,hr,hb,ht,hv⟩⟩
  · exact hs.1
  · exact ht
  · omega

def AudienceChoice (aud:List Int) (i k source_value used chosen:Int) : Prop :=
  ((i-used<k ∧ source_value≤chosen ∧ source_value+Znth (Zlength aud-1-i) aud 0≤chosen ∧
    (chosen=source_value ∨ chosen=source_value+Znth (Zlength aud-1-i) aud 0)) ∨
   (k≤i-used ∧ chosen=source_value))

theorem current_chosen {aud order:List Int} {skill:List (List Int)} {p k i source used chosen:Int} {old:List Int}
    (hc:BitCount source used) (hf:Znth source old TeamNegInf≠TeamNegInf)
    (choice:AudienceChoice aud i k (Znth source old TeamNegInf) used chosen) :
    TeamCurrentSourceCandidate aud order skill p k i old source 0 source chosen := by
  refine ⟨hf,?_⟩
  rcases choice with ⟨helig,hv,ha,he | he⟩ | ⟨hinelig,he⟩
  · exact Or.inl ⟨rfl,he⟩
  · exact Or.inr (Or.inl ⟨used,hc,helig,rfl,he⟩)
  · exact Or.inl ⟨rfl,he⟩

theorem current_upper {aud order:List Int} {skill:List (List Int)} {p k i source used chosen score:Int} {old:List Int}
    (hc:BitCount source used) (choice:AudienceChoice aud i k (Znth source old TeamNegInf) used chosen)
    (h:TeamCurrentSourceCandidate aud order skill p k i old source 0 source score) : score≤chosen := by
  rcases h with ⟨hf,hs | ⟨used',hc',he,ht,hv⟩ | ⟨role,hr,hb,ht,hv⟩⟩
  · rcases choice with ⟨helig,hle,ha,hv⟩ | ⟨hinelig,hv⟩ <;> omega
  · have hu:used'=used:=hc'.trans hc.symm
    subst used'
    rcases choice with ⟨helig,hle,ha,hv'⟩ | ⟨hinelig,hv'⟩ <;> omega
  · omega

theorem role_init_write {aud order:List Int} {skill:List (List Int)} {p k i source used chosen:Int} {old next:List Int}
    (hs:0≤source ∧ source<Z.pow 2 p) (hlen:Z.pow 2 p≤Zlength next)
    (hc:BitCount source used) (hf:Znth source old TeamNegInf≠TeamNegInf)
    (hp:BoundedTeamNextRowProgress aud order skill p k i old next source)
    (hle:Znth source next TeamNegInf≤chosen)
    (choice:AudienceChoice aud i k (Znth source old TeamNegInf) used chosen) :
    BoundedTeamRoleUpdateProgress aud order skill p k i old (replace_Znth source chosen next) source 0 := by
  intro target ht
  by_cases he:target=source
  · subst target
    rw [Znth_replace_Znth_Same _ _ _ _ ⟨hs.1,by omega⟩]
    left
    refine ⟨chosen,⟨Or.inr (current_chosen hc hf choice),?_⟩,rfl⟩
    intro score hscore
    rcases hscore with hold | hcurrent
    · exact le_trans (maxcell_upper (hp source ht) hold) hle
    · exact current_upper hc choice hcurrent
  · rw [Znth_replace_Znth_Diff _ _ _ _ _ ⟨hs.1,by omega⟩ ⟨ht.1,by omega⟩ (Ne.symm he)]
    apply maxcell_congr (hv:=hp target ht)
    intro score
    exact ⟨Or.inl,fun h => h.elim id (fun hh => False.elim (he (current_zero_target hh)))⟩

theorem role_init_skip {aud order:List Int} {skill:List (List Int)} {p k i source used chosen:Int} {old next:List Int}
    (hc:BitCount source used) (choice:AudienceChoice aud i k (Znth source old TeamNegInf) used chosen)
    (hp:BoundedTeamNextRowProgress aud order skill p k i old next source)
    (hle:chosen≤Znth source next TeamNegInf) (hpos:TeamNegInf<chosen) :
    BoundedTeamRoleUpdateProgress aud order skill p k i old next source 0 := by
  intro target ht
  by_cases he:target=source
  · subst target
    have hs:=hp source ht
    rcases hs with ⟨best,⟨hb,hu⟩,he⟩ | ⟨hz,hn⟩
    · left
      refine ⟨best,⟨Or.inl hb,?_⟩,he⟩
      intro score hscore
      rcases hscore with hold | hcurrent
      · exact hu score hold
      · have hb':=current_upper hc choice hcurrent
        dsimp only [id] at he ⊢
        omega
    · omega
  · apply maxcell_congr (hv:=hp target ht)
    intro score
    exact ⟨Or.inl,fun h => h.elim id (fun hh => False.elim (he (current_zero_target hh)))⟩
end
end CF09P080
