import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_sorted
import Mathlib.Data.List.Nodup
import Batteries.Data.List.Perm
namespace CF09P080
open AUXLib SumLib
noncomputable section

theorem range_length {n:Int} (hn:0≤n) : Zlength (Zrange 0 n)=n := by
  have hl:∀k:Nat,∀lo:Int,(Zrange_aux lo k).length=k:=by
    intro k
    induction k with
    | zero => intro lo; rfl
    | succ k ih => intro lo; simp only [Zrange_aux,List.length_cons,ih]
  simp only [Zrange,Zlength,hl,Int.ofNat_eq_coe]
  omega

theorem nodup_nth_injective {l:List Int} {i j:Int} (hn:l.Nodup)
    (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l) (he:Znth i l 0=Znth j l 0) : i=j := by
  have hin:i.toNat<l.length:=by simp only [Zlength,Int.ofNat_eq_coe] at hi; omega
  have hjn:j.toNat<l.length:=by simp only [Zlength,Int.ofNat_eq_coe] at hj; omega
  simp only [Znth,List.getD,List.getElem?_eq_getElem hin,List.getElem?_eq_getElem hjn,Option.getD_some] at he
  have he':i.toNat=j.toNat:=hn.getElem_inj_iff.mp he
  omega

theorem identity_order {order:List Int} (hid:∀i:Int,0≤i ∧ i<Zlength order → Znth i order 0=i) :
    order=Zrange 0 (Zlength order) := by
  apply list_nth_ext _ _ 0 (by rw [range_length (Zlength_nonneg order)])
  intro i hi
  rw [hid i hi]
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
  rw [nth_aux _ 0 i.toNat (by omega)]
  omega

theorem sorted_order_nodup {aud order sorted so:List Int}
    (h1:Zlength aud=Zlength order) (h2:Zlength sorted=Zlength so)
    (hid:∀i:Int,0≤i ∧ i<Zlength order → Znth i order 0=i) (hp:PeoplePermutation aud order sorted so) : so.Nodup := by
  have hnd:order.Nodup:=by rw [identity_order hid]; exact NoDup_Zrange _ _
  have hp':order.Perm so:=by
    have hh:=hp.map Prod.snd
    have hl:order.length≤aud.length:=by simp only [Zlength,Int.ofNat_eq_coe] at h1; omega
    have hl':so.length≤sorted.length:=by simp only [Zlength,Int.ofNat_eq_coe] at h2; omega
    simpa only [List.map_snd_zip hl,List.map_snd_zip hl'] using hh
  exact hp'.nodup hnd

theorem processed_lift {order:List Int} {i person:Int} (h:ProcessedPerson order i person) : ProcessedPerson order (i+1) person := by
  rcases h with ⟨s,hs,he⟩
  exact ⟨s,⟨hs.1,by omega⟩,he⟩

theorem processed_not_new {order:List Int} {i person:Int} (hnd:order.Nodup)
    (hi:0≤i ∧ i<Zlength order) (h:ProcessedPerson order i person) : person≠Znth (Zlength order-1-i) order 0 := by
  rcases h with ⟨s,hs,he⟩
  intro hfalse
  rw [he] at hfalse
  have hh:=nodup_nth_injective hnd (by omega) (by omega) hfalse
  omega

theorem processed_succ {order:List Int} {i person:Int} (h:ProcessedPerson order (i+1) person) :
    person=Znth (Zlength order-1-i) order 0 ∨ ProcessedPerson order i person := by
  rcases h with ⟨s,hs,he⟩
  by_cases he':s=i
  · subst s; exact Or.inl he
  · exact Or.inr ⟨s,⟨hs.1,by omega⟩,he⟩

def ProcessedPeople (order:List Int) (i:Int) := (Zrange 0 i).map (fun s => Znth (Zlength order-1-s) order 0)

theorem processed_mem (order:List Int) (i person:Int) : ProcessedPerson order i person ↔ person∈ProcessedPeople order i := by
  unfold ProcessedPerson ProcessedPeople
  rw [List.mem_map]
  constructor
  · rintro ⟨s,hs,he⟩; exact ⟨s,(In_Zrange 0 i s).mp hs,he.symm⟩
  · rintro ⟨s,hs,he⟩; exact ⟨s,(In_Zrange 0 i s).mpr hs,he.symm⟩

theorem processed_length (order:List Int) {i:Int} (hi:0≤i) : Zlength (ProcessedPeople order i)=i := by
  simpa only [ProcessedPeople,Zlength,List.length_map] using range_length hi

theorem processed_nodup {order:List Int} {i:Int} (hnd:order.Nodup) (hi:0≤i ∧ i≤Zlength order) :
    (ProcessedPeople order i).Nodup := by
  apply List.Nodup.map_on (d:=NoDup_Zrange 0 i)
  intro x hx y hy he
  have hxb:=(In_Zrange 0 i x).mpr hx
  have hyb:=(In_Zrange 0 i y).mpr hy
  have hh:=nodup_nth_injective hnd (by omega) (by omega) he
  omega

theorem processed_selection_card {order selected:List Int} {i:Int} (hi:0≤i) (hnd:selected.Nodup)
    (hall:Forall (ProcessedPerson order i) selected) : Zlength selected≤i := by
  have hs:selected⊆ProcessedPeople order i:=by
    intro x hx
    exact (processed_mem order i x).mp (Forall.iff_forall_mem.mp hall x hx)
  have hh:=(List.subperm_of_subset hnd hs).length_le
  have hl:=processed_length order hi
  simp only [Zlength,Int.ofNat_eq_coe] at hl ⊢
  omega

theorem processed_missing {order selected:List Int} {i:Int} (hnd:order.Nodup) (hi:0≤i ∧ i≤Zlength order)
    (hlen:Zlength selected<i) : ∃person,ProcessedPerson order i person ∧ person∉selected := by
  classical
  by_contra hn
  have hs:ProcessedPeople order i⊆selected:=by
    intro x hx
    by_contra hnot
    exact hn ⟨x,(processed_mem order i x).mpr hx,hnot⟩
  have hh:=(List.subperm_of_subset (processed_nodup hnd hi) hs).length_le
  have hl:=processed_length order hi.1
  simp only [Zlength,Int.ofNat_eq_coe] at hl hlen
  omega
end
end CF09P080
