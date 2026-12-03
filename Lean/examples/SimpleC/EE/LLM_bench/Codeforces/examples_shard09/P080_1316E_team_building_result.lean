import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_full_mask
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_dp_cells
namespace CF09P080
open AUXLib SumLib MaxMinLib
noncomputable section

theorem full_choice_iff {aud order:List Int} {skill:List (List Int)} {p k n score:Int}
    (hp:0≤p) (hk:0≤k) (hspace:p+k≤n) (ha:n=Zlength aud) (hs:p=Zlength (Znth 0 skill []))
    (hlen:Zlength order=n) (hperm:(Zrange 0 n).Perm order) :
    BoundedTeamPrefixChoice aud skill order p k n (Z.pow 2 p-1) score ↔ TeamChoice aud skill k score := by
  constructor
  · rintro ⟨hm,assignments,people,hmatch,hnd,hproc,hpeople,hscore⟩
    obtain ⟨canonical,hcan,hroles⟩:=canonical_assignments (full_roles hp hmatch)
    let players:=canonical.map Prod.snd
    have hclen:Zlength canonical=p:=by
      have hh:=congrArg Zlength hroles
      rw [range_length hp] at hh
      simpa only [Zlength,List.length_map] using hh
    have hplen:Zlength players=p:=by simpa only [players,Zlength,List.length_map] using hclen
    have halen:Zlength assignments=p:=by
      have hh:=hcan.length_eq
      simpa only [Zlength,hh] using hclen
    have hpeoplelen:Zlength people=k:=by rw [halen,min_eq_left (by omega)] at hpeople; exact hpeople
    have hpperm:(assignments.map Prod.snd++people).Perm (players++people):=(hcan.map Prod.snd).append_right people
    refine ⟨players,people,hplen.trans hs,hpeoplelen,hpperm.nodup hnd,?_,?_⟩
    · apply Forall.iff_forall_mem.mpr
      intro person hin
      have hh:=Forall.iff_forall_mem.mp hproc person (hpperm.mem_iff.mpr hin)
      have hb:=(processed_full hlen hperm).mp hh
      omega
    · change score=AssignmentScore skill ((Zrange 0 (Zlength players)).zip players)+AudienceScore aud people
      rw [hplen]
      have hcane:canonical=(Zrange 0 p).zip players:=by
        rw [←hroles]
        exact (zip_projections canonical).symm
      have hsum:AssignmentScore skill assignments=AssignmentScore skill canonical:=
        fold_perm _ _ (hcan.map _)
      rw [←hcane,←hsum]
      exact hscore
  · rintro ⟨players,people,hplen,hpeople,hnd,hbound,hscore⟩
    have hpl:Zlength players=p:=by omega
    have hrlen:Zlength (Zrange 0 p)=Zlength players:=by rw [range_length hp,hpl]
    have hnat:(Zrange 0 p).length=players.length:=by simp only [Zlength,Int.ofNat_eq_coe] at hrlen; omega
    let assignments:=(Zrange 0 p).zip players
    have hf:assignments.map Prod.fst=Zrange 0 p:=List.map_fst_zip (le_of_eq hnat)
    have hsn:assignments.map Prod.snd=players:=List.map_snd_zip (le_of_eq hnat.symm)
    have hal:Zlength assignments=p:=by rw [zip_length hrlen,range_length hp]
    have hpositive:=pow_positive p hp
    refine ⟨⟨by omega,by omega⟩,assignments,people,⟨⟨?_,?_⟩,?_⟩,?_,?_,?_,?_⟩
    · rw [hf]; exact NoDup_Zrange _ _
    · intro role hr
      constructor
      · intro hbit
        have hh:Znth role assignments (0,0)=(role,Znth role players 0):=by
          rw [zip_nth hrlen (by rw [range_length hp]; exact hr),range_nth (by omega),zero_add]
        refine ⟨Znth role players 0,?_⟩
        rw [←hh]
        exact nth_member assignments (0,0) (by omega)
      · intro h; exact full_mask_bit hr
    · apply Forall.iff_forall_mem.mpr
      intro pair hpair
      have hm:pair.1∈assignments.map Prod.fst:=List.mem_map.mpr ⟨pair,hpair,rfl⟩
      rw [hf] at hm
      exact (In_Zrange 0 p pair.1).mpr hm
    · rw [hsn]; exact hnd
    · rw [hsn]
      apply Forall.iff_forall_mem.mpr
      intro person hin
      have hb:=Forall.iff_forall_mem.mp hbound person hin
      exact (processed_full hlen hperm).mpr (by omega)
    · rw [hal,min_eq_left (by omega)]; exact hpeople
    · change score=AssignmentScore skill ((Zrange 0 p).zip players)+AudienceScore aud people
      change score=AssignmentScore skill ((Zrange 0 (Zlength players)).zip players)+AudienceScore aud people at hscore
      rw [hpl] at hscore
      exact hscore

theorem team_choice_exists (aud:List Int) (skill:List (List Int)) (p k n:Int)
    (hp:0≤p) (hk:0≤k) (hspace:p+k≤n) (ha:n=Zlength aud) (hs:p=Zlength (Znth 0 skill [])) :
    ∃score,TeamChoice aud skill k score := by
  let players:=Zrange 0 p
  let people:=Zrange p (p+k)
  have hplen:Zlength players=p:=range_length hp
  have hpeople:Zlength people=k:=by
    have split:=range_split (mid:=p) (high:=p+k) ⟨hp,by omega⟩
    have hh:=congrArg Zlength split
    rw [Zlength_app,range_length (by omega),range_length hp] at hh
    change Zlength (Zrange p (p+k))=k
    omega
  refine ⟨AssignmentScore skill ((Zrange 0 (Zlength players)).zip players)+AudienceScore aud people,
    players,people,hplen.trans hs,hpeople,?_,?_,rfl⟩
  · have he:players++people=Zrange 0 (p+k):=(range_split ⟨hp,by omega⟩).symm
    rw [he]
    exact NoDup_Zrange _ _
  · apply Forall.iff_forall_mem.mpr
    intro person hin
    rcases List.mem_append.mp hin with hin | hin
    · have hb:=(In_Zrange 0 p person).mpr hin; omega
    · have hb:=(In_Zrange p (p+k) person).mpr hin; omega

theorem dp_final_spec {aud order:List Int} {skill:List (List Int)} {p k n:Int} {values:List Int}
    (hp:0≤p) (hk:0≤k) (hspace:p+k≤n) (ha:n=Zlength aud) (hs:p=Zlength (Znth 0 skill []))
    (hlen:Zlength order=n) (hperm:(Zrange 0 n).Perm order)
    (htable:BoundedTeamDPTable aud skill order p k n values) :
    Spec k aud skill (Znth (Z.pow 2 p-1) values TeamNegInf) := by
  have hpos:=pow_positive p hp
  have hc:=htable (Z.pow 2 p-1) ⟨by omega,by omega⟩
  have he:=fun s => full_choice_iff (score:=s) hp hk hspace ha hs hlen hperm
  rcases hc with hmax | ⟨hv,hn⟩
  · rcases maxcell_congr he (Or.inl hmax) with hmax | hnone
    · exact hmax
    · obtain ⟨s,hc⟩:=team_choice_exists aud skill p k n hp hk hspace ha hs
      exact False.elim (hnone.2 s hc)
  · obtain ⟨s,hc⟩:=team_choice_exists aud skill p k n hp hk hspace ha hs
    exact False.elim (hn s ((he s).mpr hc))
end
end CF09P080
