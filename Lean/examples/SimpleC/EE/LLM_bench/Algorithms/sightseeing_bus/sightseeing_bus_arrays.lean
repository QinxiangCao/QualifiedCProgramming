import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_indexed
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem forall2_Znth (R:Int → Int → Prop) {xs ys:List Int} (h:Forall2 R xs ys)
    (i:Int) (hi:0≤i ∧ i<Zlength xs) : R (Znth i xs 0) (Znth i ys 0) := by
  have hh:=(Forall2_nth_iff Int Int R xs ys 0 0).mp h
  exact hh.2 i.toNat (by simp only [Zlength,Int.ofNat_eq_coe] at hi; omega)

theorem forall_replace (P:Int → Prop) {l:List Int} {i v:Int} (h:Forall P l)
    (hi:0≤i ∧ i<Zlength l) (hv:P v) : Forall P (replace_Znth i v l) := by
  apply (Forall_Znth P 0 _).mpr
  intro j hj
  rw [Zlength_replace_Znth] at hj
  by_cases he:j=i
  · subst j
    rw [Znth_replace_Znth_Same 0 l i v hi]
    exact hv
  · rw [Znth_replace_Znth_Diff 0 l i j v hi hj (Ne.symm he)]
    exact (Forall_Znth P 0 l).mp h j hj

theorem forall_snoc (P:Int → Prop) {l:List Int} {v:Int} (h:Forall P l) (hv:P v) :
    Forall P (l++[v]) := by
  induction h with
  | nil => exact .cons hv .nil
  | cons ha ht ih => exact .cons ha ih

theorem zero_prefix_snoc {l:List Int} {i:Int} (hl:Zlength l=i) (hi:0≤i)
    (h:Forall (fun x => x=0) (sublist 0 i l)) :
    Forall (fun x => x=0) (sublist 0 (i+1) (l++[0])) := by
  have hz:∀j,0≤j ∧ j<i → Znth j l 0=0 := (forall_prefix _ l i ⟨hi,by omega⟩).mp h
  apply (forall_prefix _ (l++[0]) (i+1) ⟨by omega,by simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega⟩).mpr
  intro j hj
  by_cases he:j=i
  · subst j
    rw [app_Znth2 0 l [0] i (by omega),hl,Int.sub_self]
    rfl
  · have hj':0≤j ∧ j<Zlength l := by omega
    have heq:Znth j (l++[0]) 0=Znth j l 0 := ListLib.app_Znth1 0 l [0] j hj'
    rw [heq]
    exact hz j ⟨hj.1,by omega⟩

theorem workspaces_zero_snoc {latest counts:List Int} {i:Int} (hl:Zlength latest=i)
    (hc:Zlength counts=i) (hi:0≤i) (h:WorkspacesZeroPrefix latest counts i) :
    WorkspacesZeroPrefix (latest++[0]) (counts++[0]) (i+1) :=
  ⟨zero_prefix_snoc hl hi h.1,zero_prefix_snoc hc hi h.2⟩

theorem workspaces_zero_entries {latest counts:List Int} {n:Int} (hl:Zlength latest=n)
    (hc:Zlength counts=n) (hn:0≤n) (h:WorkspacesZeroPrefix latest counts n) :
    ∀s,0≤s ∧ s<n → Znth s latest 0=0 ∧ Znth s counts 0=0 := by
  intro s hs
  exact ⟨(forall_prefix _ latest n ⟨hn,by omega⟩).mp h.1 s hs,
    (forall_prefix _ counts n ⟨hn,by omega⟩).mp h.2 s hs⟩
end
end SightseeingBus
