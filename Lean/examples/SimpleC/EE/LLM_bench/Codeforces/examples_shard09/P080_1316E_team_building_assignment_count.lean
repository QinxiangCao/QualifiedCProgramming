import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_processed
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_masks
namespace CF09P080
open AUXLib SumLib
noncomputable section

theorem bitsum_filter (v:Int) (bits:List Int) : BitSum v bits=Zlength (bits.filter (Z.testbit v)) := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change (if Z.testbit v b then 1 else 0)+BitSum v bs=Zlength ((b::bs).filter (Z.testbit v))
    cases hb:Z.testbit v b <;> simp only [hb,List.filter_cons,if_false,if_true,Bool.false_eq_true,ite_false,ite_true,Zlength_cons,ih] <;> omega

theorem assignment_count {p mask used:Int} {assignments:List (Int×Int)}
    (hp:0≤p ∧ p≤7) (hm:0≤mask ∧ mask<Z.pow 2 p)
    (ha:BoundedAssignmentsMatchMask p mask assignments) (hc:BitCount mask used) : used=Zlength assignments := by
  have he:(assignments.map Prod.fst).Perm ((Zrange 0 32).filter (Z.testbit mask)):=by
    apply (List.perm_ext_iff_of_nodup ha.1.1 ((NoDup_Zrange 0 32).filter _)).mpr
    intro role
    rw [List.mem_filter]
    constructor
    · intro hr
      obtain ⟨pair,hpair,hr⟩:=List.mem_map.mp hr
      have hb:=Forall.iff_forall_mem.mp ha.2 pair hpair
      have hrole:0≤role ∧ role<p:=by rw [←hr]; exact hb
      refine ⟨(In_Zrange 0 32 role).mp ⟨hrole.1,by omega⟩,?_⟩
      apply (ha.1.2 role hrole).mpr
      refine ⟨pair.2,?_⟩
      simpa only [←hr] using hpair
    · rintro ⟨hr,hbit⟩
      have hb:=(In_Zrange 0 32 role).mpr hr
      have hlt:role<p:=by
        by_contra hn
        have hz:=bit_high_false hp.1 hm (show p≤role by omega)
        rw [hz] at hbit
        cases hbit
      obtain ⟨person,hpair⟩:=(ha.1.2 role ⟨hb.1,hlt⟩).mp hbit
      exact List.mem_map.mpr ⟨(role,person),hpair,rfl⟩
  change used=BitSum mask (Zrange 0 32) at hc
  rw [bitsum_filter] at hc
  have hl:=he.length_eq
  simp only [List.length_map] at hl
  simp only [Zlength,hl] at hc ⊢
  exact hc
end
end CF09P080
