import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_realize1

namespace CF09P089
open AUXLib MaxMinLib

theorem deleted_to_keep1 {a b : List Int} {d : Int} (hlen : Zlength b=Zlength a)
    (hd : 0 ≤ d ∧ d < Zlength b) (h : mono_inc (RemoveAt b d)) :
    ∃ s, Keep1List a d s ∧ Zlength a ≤ Zlength s+1+DifferenceCount a b := by
  let s := (AgreeIndices a b).filter (fun x => decide (x ≠ d))
  have hmem : ∀ x, x ∈ s ↔ ((0 ≤ x ∧ x < Zlength a) ∧ Znth x a 0=Znth x b 0) ∧ x ≠ d := by
    intro x
    simp only [s,List.mem_filter,decide_eq_true_eq,agree_membership]
  have hinc : mono_inc s := inc_filter _ (inc_filter _ (range_increasing _ _))
  refine ⟨s, ⟨by omega,hinc,?_,?_⟩, ?_⟩
  · intro p hp
    have hh := (hmem _).mp (nth_member hp)
    exact ⟨hh.1.1,hh.2⟩
  · intro p q hp hpq hq
    have hpr := (hmem _).mp (nth_member (show 0 ≤ p ∧ p < Zlength s by omega))
    have hqr := (hmem _).mp (nth_member (show 0 ≤ q ∧ q < Zlength s by omega))
    have hlt := hinc p q hp hpq hq
    obtain ⟨hbp,hep⟩ := remove_read_at hd (show 0 ≤ Znth p s 0 ∧ Znth p s 0 < Zlength b by omega) hpr.2
    obtain ⟨hbq,heq⟩ := remove_read_at hd (show 0 ≤ Znth q s 0 ∧ Znth q s 0 < Zlength b by omega) hqr.2
    have hpos : (if d < Znth p s 0 then Znth p s 0-1 else Znth p s 0) ≤
        (if d < Znth q s 0 then Znth q s 0-1 else Znth q s 0) := by split_ifs <;> omega
    have hgap := inc_gap h hbp.1 hpos (by rw [remove_length hd]; exact hbq.2)
    rw [hep,heq] at hgap
    unfold KeyShift KeyAt
    split_ifs at * <;> omega
  · have hsub : (AgreeIndices a b).toFinset ⊆ insert d s.toFinset := by
      intro x hx
      by_cases he : x=d
      · subst x; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr ((hmem x).mpr ⟨agree_membership.mp (List.mem_toFinset.mp hx),he⟩))
    have hc := Finset.card_le_card hsub
    have hi := Finset.card_insert_le d s.toFinset
    have hnd : (AgreeIndices a b).Nodup := inc_nodup (inc_filter _ (range_increasing _ _))
    rw [List.toFinset_card_of_nodup hnd] at hc
    rw [List.toFinset_card_of_nodup (inc_nodup hinc)] at hi
    have ha := agree_count a b
    change ((AgreeIndices a b).length : Int)+DifferenceCount a b=Zlength a at ha
    change Zlength a ≤ (s.length : Int)+1+DifferenceCount a b
    omega

theorem almost_to_keep {a b : List Int} (hlen : Zlength b=Zlength a) (h : AlmostIncreasing b) :
    (∃ s, Keep0List a s ∧ Zlength a ≤ Zlength s+DifferenceCount a b) ∨
    (∃ d s, Keep1List a d s ∧ Zlength a ≤ Zlength s+1+DifferenceCount a b) := by
  rcases h with hm | ⟨d,hd,hm⟩
  · obtain ⟨s,hs,he⟩ := increasing_to_keep0 hlen hm
    exact Or.inl ⟨s,hs,by omega⟩
  · obtain ⟨s,hs,he⟩ := deleted_to_keep1 hlen hd hm
    exact Or.inr ⟨d,s,hs,he⟩

theorem spec_from_maxima {a : List Int} {best0 keptDel out : Int}
    (hub0 : ∀ s, Keep0List a s → Zlength s ≤ best0) (hat0 : ∃ s, Keep0List a s ∧ Zlength s=best0)
    (hub1 : ∀ d s, Keep1List a d s → Zlength s ≤ keptDel) (hat1 : ∃ d s, Keep1List a d s ∧ Zlength s=keptDel)
    (hout : out=min (Zlength a-best0) (Zlength a-1-keptDel)) : Spec a out := by
  have hlower : ∀ b, Zlength b=Zlength a → AlmostIncreasing b → out ≤ DifferenceCount a b := by
    intro b hlen hb
    rcases almost_to_keep hlen hb with ⟨s,hs,hc⟩ | ⟨d,s,hs,hc⟩
    · have hh := hub0 s hs
      omega
    · have hh := hub1 d s hs
      omega
  obtain ⟨s0,hs0,hlen0⟩ := hat0
  obtain ⟨d,s1,hs1,hlen1⟩ := hat1
  have hat : ∃ b, Zlength b=Zlength a ∧ AlmostIncreasing b ∧ DifferenceCount a b=out := by
    by_cases he : Zlength a-best0 ≤ Zlength a-1-keptDel
    · obtain ⟨b,hlen,hinc,hc⟩ := keep0_realize hs0
      have hai : AlmostIncreasing b := Or.inl hinc
      have hh := hlower b hlen hai
      exact ⟨b,hlen,hai,by omega⟩
    · obtain ⟨b,hlen,hai,hc⟩ := keep1_realize hs1
      have hh := hlower b hlen hai
      exact ⟨b,hlen,hai,by omega⟩
  obtain ⟨b,hlen,hai,hc⟩ := hat
  refine ⟨out,⟨⟨b,hlen,hai,hc.symm⟩,?_⟩,rfl⟩
  intro w hw
  obtain ⟨bb,hb,hbi,rfl⟩ := hw
  exact hlower bb hb hbi

end CF09P089
