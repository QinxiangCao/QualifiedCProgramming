import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_assignment_count
import Mathlib.Data.List.Perm.Basic
namespace CF09P080
open AUXLib SumLib
noncomputable section

theorem full_mask_bit {p role:Int} (hr:0≤role ∧ role<p) : Z.testbit (Z.pow 2 p-1) role=true := by
  cases p with
  | negSucc p => omega
  | ofNat p =>
    cases role with
    | negSucc r => omega
    | ofNat r =>
      have hp:1≤(2:Nat)^p:=Nat.one_le_pow p 2 (by decide)
      have he:(2:Int)^p-1=Int.ofNat ((2:Nat)^p-1):=by
        rw [show (2:Int)^p=Int.ofNat ((2:Nat)^p) from (Int.natCast_pow 2 p).symm]
        simp only [Int.ofNat_eq_coe]
        omega
      change Z.testbit ((2:Int)^p-1) (r:Int)=true
      rw [he]
      change Nat.testBit (2^p-1) r=true
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (by simp only [Int.ofNat_eq_coe] at hr; omega)

theorem full_roles {p:Int} {assignments:List (Int×Int)} (hp:0≤p)
    (ha:BoundedAssignmentsMatchMask p (Z.pow 2 p-1) assignments) :
    (assignments.map Prod.fst).Perm (Zrange 0 p) := by
  apply (List.perm_ext_iff_of_nodup ha.1.1 (NoDup_Zrange 0 p)).mpr
  intro role
  constructor
  · intro hrole
    obtain ⟨pair,hpair,he⟩:=List.mem_map.mp hrole
    have hb:=Forall.iff_forall_mem.mp ha.2 pair hpair
    apply (In_Zrange 0 p role).mp
    rw [←he]
    exact hb
  · intro hrole
    have hr:=(In_Zrange 0 p role).mpr hrole
    obtain ⟨person,hpair⟩:=(ha.1.2 role hr).mp (full_mask_bit hr)
    exact List.mem_map.mpr ⟨(role,person),hpair,rfl⟩

theorem canonical_assignments {p:Int} {assignments:List (Int×Int)}
    (h:(assignments.map Prod.fst).Perm (Zrange 0 p)) :
    ∃canonical,assignments.Perm canonical ∧ canonical.map Prod.fst=Zrange 0 p := by
  have he:=congrFun (congrFun (List.eq_map_comp_perm (Prod.fst : Int×Int→Int)) (Zrange 0 p)) assignments
  have hh:=Eq.mpr he h.symm
  obtain ⟨canonical,hmap,hperm⟩:=hh
  exact ⟨canonical,hperm.symm,hmap.symm⟩

theorem processed_full {order:List Int} {n person:Int} (hlen:Zlength order=n)
    (hp:(Zrange 0 n).Perm order) : ProcessedPerson order n person ↔ 0≤person ∧ person<n := by
  constructor
  · rintro ⟨step,hs,he⟩
    have hm:=nth_member order 0 (i:=Zlength order-1-step) (by omega)
    rw [←he] at hm
    exact (In_Zrange 0 n person).mpr (hp.mem_iff.mpr hm)
  · intro hr
    have hm:person∈order:=hp.mem_iff.mp ((In_Zrange 0 n person).mp hr)
    obtain ⟨j,hj,he⟩:=member_index order 0 hm
    refine ⟨n-1-j,⟨by omega,by omega⟩,?_⟩
    rw [show Zlength order-1-(n-1-j)=j by omega]
    exact he.symm

theorem zip_projections (l:List (Int×Int)) : (l.map Prod.fst).zip (l.map Prod.snd)=l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.zip_cons_cons,Prod.mk.eta,ih]

theorem range_nth {low high i:Int} (hi:0≤i ∧ i<high-low) : Znth i (Zrange low high) 0=low+i := by
  have nth_aux:∀n:Nat,∀lo:Int,∀j:Nat,j<n → (Zrange_aux lo n).getD j 0=lo+(j:Int):=by
    intro n
    induction n with
    | zero => intro lo j hj; omega
    | succ n ih =>
      intro lo j hj
      cases j with
      | zero => simp only [Zrange_aux,List.getD_cons_zero,Nat.cast_zero,add_zero]
      | succ j =>
        rw [Zrange_aux,List.getD_cons_succ,ih (lo+1) j (by omega)]
        omega
  unfold Zrange Znth
  rw [nth_aux _ low i.toNat (by omega),Int.toNat_of_nonneg hi.1]

theorem fold_perm (l r:List Int) (hp:l.Perm r) : l.foldr (·+·) 0=r.foldr (·+·) 0 := by
  induction hp with
  | nil => rfl
  | cons x hp ih => simp only [List.foldr_cons,ih]
  | swap x y l => simp only [List.foldr_cons]; omega
  | trans hp hq ih ih' => exact ih.trans ih'
end
end CF09P080
