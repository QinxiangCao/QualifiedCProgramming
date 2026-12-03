import SimpleC.EE.LLM_bench.Algorithms.sightseeing_bus.sightseeing_bus_chain
namespace SightseeingBus
open AUXLib SumLib MaxMinLib
noncomputable section

theorem max_default_ext {A:Type} {P:A → Prop} {f g:A → Int} {d d' m:Int}
    (h:max_value_of_subset_with_default (·≤·) P f d m) (hd:d=d') (hf:∀a,P a → f a=g a) :
    max_value_of_subset_with_default (·≤·) P g d' m := by
  rcases (max_default_spec _ _ _ _).mp h with ⟨hdb,hb,hatt⟩
  apply (max_default_spec _ _ _ _).mpr
  refine ⟨by omega,fun a ha => by rw [←hf a ha]; exact hb a ha,?_⟩
  rcases hatt with he | ⟨a,ha,he⟩
  · exact Or.inl (he.trans hd)
  · exact Or.inr ⟨a,ha,(hf a ha).symm.trans he⟩

theorem closed_profile {dist latest:List Int} {s a:Int}
    (h:ChainArrivalClosedForm dist latest s a) :
    ChainProfileArrival latest s (fun t => ChainIntervalDistance dist 0 t) a := by
  rcases h with hh | ⟨hs,hmax⟩
  · exact Or.inl hh
  · right
    refine ⟨hs,a-ChainIntervalDistance dist 0 s,?_,by change a=ChainIntervalDistance dist 0 s+(a-ChainIntervalDistance dist 0 s); omega⟩
    have hh:=max_default_shift hmax (-ChainIntervalDistance dist 0 s)
    have he:ChainIntervalDistance dist 0 s+-ChainIntervalDistance dist 0 s=
        -ChainIntervalDistance dist 0 0 := by rw [interval_empty dist 0 0 (by omega)]; omega
    have hn:=max_default_ext (g:=fun c => Znth c latest 0-ChainIntervalDistance dist 0 c) hh he
      (by intro c hc
          have hsplit:=interval_split dist c s ⟨hc.1,by omega⟩
          change Znth c latest 0+ChainIntervalDistance dist c s+-ChainIntervalDistance dist 0 s=
            Znth c latest 0-ChainIntervalDistance dist 0 c
          omega)
    exact hn

theorem profile_prefix_ext {latest:List Int} {s a:Int} {p q:Int → Int}
    (h:ChainProfileArrival latest s p a) (he:∀t,0≤t ∧ t≤s → p t=q t) :
    ChainProfileArrival latest s q a := by
  rcases h with hh | ⟨hs,e,henv,hvalue⟩
  · exact Or.inl hh
  · right
    refine ⟨hs,e,?_,?_⟩
    · apply max_default_ext henv
      · change -p 0= -q 0
        rw [he 0 ⟨by omega,by omega⟩]
      · intro t ht
        change Znth t latest 0-p t=Znth t latest 0-q t
        rw [he t ⟨ht.1,by omega⟩]
    · rw [←he s ⟨by omega,by omega⟩]
      exact hvalue

theorem sub_min (a b c:Int) : a-min b c=max (a-b) (a-c) := by
  by_cases h:b≤c
  · rw [min_eq_left h,max_eq_left (by omega)]
  · rw [min_eq_right (by omega),max_eq_right (by omega)]
theorem sub_max (a b c:Int) : a-max b c=min (a-b) (a-c) := by
  by_cases h:b≤c
  · rw [max_eq_right h,min_eq_right (by omega)]
  · rw [max_eq_left (by omega),min_eq_left (by omega)]

theorem profile_pair {latest:List Int} {s a b meet join:Int} {p q:Int → Int}
    (hs:0<s) (ha:ChainProfileArrival latest s p a) (hb:ChainProfileArrival latest s q b)
    (hm:ChainProfileArrival latest s (fun t => min (p t) (q t)) meet)
    (hj:ChainProfileArrival latest s (fun t => max (p t) (q t)) join) : meet+join≤a+b := by
  rcases ha with ⟨hc,_⟩ | ⟨_,ea,hea,hva⟩; · omega
  rcases hb with ⟨hc,_⟩ | ⟨_,eb,heb,hvb⟩; · omega
  rcases hm with ⟨hc,_⟩ | ⟨_,em,hem,hvm⟩; · omega
  rcases hj with ⟨hc,_⟩ | ⟨_,ej,hej,hvj⟩; · omega
  have ba:=max_default_bound hea
  have bb:=max_default_bound heb
  have hmeet:em≤max ea eb := by
    apply max_default_le hem
    · change -min (p 0) (q 0)≤max ea eb
      have ha := ba.1; have hb := bb.1
      change -p 0≤ea at ha
      change -q 0≤eb at hb
      have he: -min (p 0) (q 0)=max (-p 0) (-q 0) := by simpa only [Int.zero_sub] using sub_min 0 (p 0) (q 0)
      rw [he]
      exact max_le (le_trans ha (le_max_left _ _)) (le_trans hb (le_max_right _ _))
    · intro t ht
      change Znth t latest 0-min (p t) (q t)≤max ea eb
      rw [sub_min]
      exact max_le (le_trans (ba.2 t ht) (le_max_left _ _)) (le_trans (bb.2 t ht) (le_max_right _ _))
  have hjoin:ej≤min ea eb := by
    apply max_default_le hej
    · change -max (p 0) (q 0)≤min ea eb
      have he: -max (p 0) (q 0)=min (-p 0) (-q 0) := by simpa only [Int.zero_sub] using sub_max 0 (p 0) (q 0)
      rw [he]
      exact le_min (le_trans (min_le_left _ _) ba.1) (le_trans (min_le_right _ _) bb.1)
    · intro t ht
      change Znth t latest 0-max (p t) (q t)≤min ea eb
      rw [sub_max]
      exact le_min (le_trans (min_le_left _ _) (ba.2 t ht)) (le_trans (min_le_right _ _) (bb.2 t ht))
  change meet=min (p s) (q s)+em at hvm
  change join=max (p s) (q s)+ej at hvj
  have hp:min (p s) (q s)+max (p s) (q s)=p s+q s := min_add_max _ _
  have he:min ea eb+max ea eb=ea+eb := min_add_max _ _
  omega
end
end SightseeingBus
