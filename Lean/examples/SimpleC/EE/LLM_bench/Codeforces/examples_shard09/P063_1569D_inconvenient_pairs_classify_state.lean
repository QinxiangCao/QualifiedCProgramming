import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_classified
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section

theorem enumeration_nil (Entry:Int×Int → Int → Int → Prop) (people:List (Int×Int)) :
    EnumeratesEntries Entry people 0 [] [] := by
  refine ⟨[],rfl,rfl,?_,?_,?_⟩
  · intro i j hi hij hj; change j<0 at hj; omega
  · intro t ht; change 0≤t ∧ t<0 at ht; omega
  · intro q hq he; omega

theorem classified_nil (xs ys:List Int) (people:List (Int×Int)) :
    ClassifiedPrefix xs ys people 0 [] [] [] [] := ⟨enumeration_nil _ _,enumeration_nil _ _⟩

theorem classified_counts_nil (xs ys:List Int) (people:List (Int×Int)) :
    ClassifiedCountsCorrect xs ys people 0 [] [] [] [] := by
  intro v h hv hh
  unfold PairCountPrefix at hv hh
  rw [pair_card_empty _ _ _ (by change (0:Int)≤0; omega)] at hv hh
  rw [pair_card_empty _ _ _ (le_refl _)]
  omega

theorem enumeration_append {Entry:Int×Int → Int → Int → Prop} {people:List (Int×Int)}
    {p g k:Int} {groups keys:List Int} (hen:EnumeratesEntries Entry people p groups keys)
    (hp:0≤p) (he:Entry (Znth p people (0,0)) g k) :
    EnumeratesEntries Entry people (p+1) (groups++[g]) (keys++[k]) := by
  obtain ⟨indices,hil,hgl,hm,hindexed,hcomplete⟩:=hen
  have hil':Zlength (indices++[p])=Zlength indices+1:=by simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega
  have hgl':Zlength (groups++[g])=Zlength groups+1:=by simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega
  have hkl':Zlength (keys++[k])=Zlength keys+1:=by simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega
  refine ⟨indices++[p],by omega,by omega,?_,?_,?_⟩
  · intro i j hi hij hj
    by_cases hjold:j<Zlength indices
    · rw [nth_app_left indices [p] 0 i ⟨hi,by omega⟩,nth_app_left indices [p] 0 j ⟨by omega,hjold⟩]
      exact hm i j hi hij hjold
    · have hje:j=Zlength indices:=by omega
      rw [hje,nth_app_last,nth_app_left indices [p] 0 i ⟨hi,by omega⟩]
      exact (hindexed i ⟨hi,by omega⟩).1.2
  · intro t ht
    by_cases htold:t<Zlength indices
    · obtain ⟨hr,he'⟩:=hindexed t ⟨ht.1,htold⟩
      rw [nth_app_left indices [p] 0 t ⟨ht.1,htold⟩,
        nth_app_left groups [g] 0 t (by omega),nth_app_left keys [k] 0 t (by omega)]
      exact ⟨⟨hr.1,by omega⟩,he'⟩
    · have hte:t=Zlength indices:=by omega
      subst t
      rw [nth_app_last]
      have heg:Znth (Zlength indices) (groups++[g]) 0=g:=by rw [hil,nth_app_last]
      have hek:Znth (Zlength indices) (keys++[k]) 0=k:=by rw [hil,hgl,nth_app_last]
      rw [heg,hek]
      exact ⟨⟨hp,by omega⟩,he⟩
  · intro q hq heq
    by_cases hqp:q<p
    · exact List.mem_append_left _ (hcomplete q ⟨hq.1,hqp⟩ heq)
    · have hqe:q=p:=by omega
      subst q
      exact List.mem_append_right _ (List.mem_cons_self ..)

theorem enumeration_skip {Entry:Int×Int → Int → Int → Prop} {people:List (Int×Int)}
    {p:Int} {groups keys:List Int} (hen:EnumeratesEntries Entry people p groups keys)
    (hn:∀g k,¬Entry (Znth p people (0,0)) g k) :
    EnumeratesEntries Entry people (p+1) groups keys := by
  obtain ⟨indices,hil,hgl,hm,hindexed,hcomplete⟩:=hen
  refine ⟨indices,hil,hgl,hm,?_,?_⟩
  · intro t ht
    obtain ⟨hr,he⟩:=hindexed t ht
    exact ⟨⟨hr.1,by omega⟩,he⟩
  · rintro q hq ⟨g,k,he⟩
    by_cases hqp:q<p
    · exact hcomplete q ⟨hq.1,hqp⟩ ⟨g,k,he⟩
    · have hqe:q=p:=by omega
      subst q
      exact False.elim (hn g k he)

theorem strip_not_minus_one {l:List Int} {v g:Int} (hm:mono_inc l) (hg:0≤g)
    (hs:StripIndex l v g) : ¬StripIndex l v (-1) := by
  intro hn
  have he:=strip_unique hm hs hn
  omega
end
end CF09P063
