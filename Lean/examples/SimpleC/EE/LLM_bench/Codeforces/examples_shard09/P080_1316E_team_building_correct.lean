import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_contract
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_result
namespace CF09P080
open AUXLib SumLib MaxMinLib
noncomputable section

theorem sorted_order_perm {aud original sorted order:List Int} {n:Int}
    (ha:Zlength aud=n) (ho:Zlength original=n) (hs:Zlength sorted=n) (hr:Zlength order=n)
    (hid:∀q:Int,0≤q ∧ q<n → Znth q original 0=q)
    (hp:PeoplePermutation aud original sorted order) : (Zrange 0 n).Perm order := by
  have he:=identity_order (order:=original) (fun q hq => hid q (by omega))
  rw [ho] at he
  have hm:=hp.map Prod.snd
  have hl:original.length≤aud.length:=by simp only [Zlength,Int.ofNat_eq_coe] at ha ho; omega
  have hl':order.length≤sorted.length:=by simp only [Zlength,Int.ofNat_eq_coe] at hs hr; omega
  simp only [List.map_snd_zip hl,List.map_snd_zip hl'] at hm
  rw [he] at hm
  exact hm

theorem complete_row {aud original sorted order:List Int} {skill:List (List Int)}
    {n p k i:Int} (d:List Int) {old next:List Int}
    (hn:0<n) (ha:n=Zlength aud) (hp:p=Zlength (Znth 0 skill d)) (pre:Pre k aud skill)
    (hplen:0≤p ∧ p≤7) (hk:1≤k) (hi:0≤i ∧ i<n)
    (hs:Zlength sorted=n) (hr:Zlength order=n) (ho:Zlength original=n)
    (hid:∀q:Int,0≤q ∧ q<n → Znth q original 0=q)
    (state:SortedPeopleState aud original sorted order)
    (hb:∀q:Int,0≤q ∧ q<n → 1≤Znth q sorted 0 ∧ Znth q sorted 0≤1000000000)
    (hflat:∀q:Int,0≤q ∧ q<n*p → 1≤Znth q skill.flatten 0 ∧ Znth q skill.flatten 0≤1000000000)
    (table:BoundedTeamDPTable aud skill order p k i old)
    (progress:BoundedTeamNextRowProgress sorted order skill p k i old next (Z.pow 2 p)) :
    BoundedTeamDPTable aud skill order p k (i+1) next := by
  have dims:=pre_dimensions d hn ha hp pre
  have op:=sorted_order_perm ha.symm ho hs hr hid state.2.2.1
  have ond:=op.nodup (NoDup_Zrange 0 n)
  have hlink:Znth (Zlength sorted-1-i) sorted 0=Znth (Znth (Zlength order-1-i) order 0) aud 0:=by
    rw [hs,hr]
    exact (state.2.2.2.2 (n-1-i) ⟨by omega,by omega⟩).2
  have hpos:1≤Znth (Zlength sorted-1-i) sorted 0:=by rw [hs]; exact (hb _ ⟨by omega,by omega⟩).1
  have ob:∀q:Int,0≤q ∧ q<n → 0≤Znth q order 0 ∧ Znth q order 0<n:=by
    intro q hq
    have hh:=(state.2.2.2.2 q ⟨hq.1,by omega⟩).1
    omega
  exact row_close hplen hk (by omega) ond hlink hpos
    (sorted_dominance state (by omega) (by omega))
    (fun person h => (sorted_processed_bounds hr state ⟨hi.1,by omega⟩ hb person h).1)
    (fun role person hrole hperson => (processed_skill_bounds hr dims.1 ⟨hi.1,by omega⟩ ob dims.2.2 hflat role person hrole hperson).1)
    table progress

theorem final_result {aud original sorted order:List Int} {skill:List (List Int)}
    {n p k:Int} (d:List Int) {values:List Int}
    (hn:0<n) (ha:n=Zlength aud) (hp:p=Zlength (Znth 0 skill d)) (pre:Pre k aud skill)
    (hpn:0≤p) (hk:0≤k) (hv:Z.pow 2 p≤Zlength values)
    (hs:Zlength sorted=n) (hr:Zlength order=n) (ho:Zlength original=n)
    (hid:∀q:Int,0≤q ∧ q<n → Znth q original 0=q)
    (state:SortedPeopleState aud original sorted order)
    (table:BoundedTeamDPTable aud skill order p k n values) :
    Spec k aud skill (Znth (Z.pow 2 p-1) values 0) := by
  have dims:=pre_dimensions d hn ha hp pre
  have hpf:p=Zlength (Znth 0 skill []):=by rw [Znth_indep skill 0 d [] (by omega)] at hp; exact hp
  have hpos:=pow_positive p hpn
  rw [Znth_indep values (Z.pow 2 p-1) 0 TeamNegInf (by omega)]
  exact dp_final_spec hpn hk dims.2.1 ha hpf hr (sorted_order_perm ha.symm ho hs hr hid state.2.2.1) table
end
end CF09P080
