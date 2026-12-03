import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib

namespace CF09P089
open AUXLib

theorem nth_member {xs : List Int} {i : Int} (hi : 0 ≤ i ∧ i < Zlength xs) : Znth i xs 0 ∈ xs := by
  have hn : i.toNat < xs.length := by change 0 ≤ i ∧ i < (xs.length : Int) at hi; omega
  simp only [Znth, List.getD, List.getElem?_eq_getElem hn, Option.getD_some]
  exact List.getElem_mem hn

theorem member_index {xs : List Int} {x : Int} (hx : x ∈ xs) : ∃ i : Int, (0 ≤ i ∧ i < Zlength xs) ∧ Znth i xs 0=x := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
  refine ⟨i, ?_, ?_⟩
  · change 0 ≤ (i : Int) ∧ (i : Int) < (xs.length : Int); omega
  · simp only [Znth, Int.toNat_natCast, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact he

theorem perm_length {a b : List Int} (h : Permutation a b) : Zlength a=Zlength b := by
  change (a.length : Int)=(b.length : Int)
  exact congrArg Int.ofNat h.length_eq

theorem perm_bounds {a b : List Int} {lo hi : Int} (h : Permutation a b)
    (hb : ∀ q, 0 ≤ q ∧ q < Zlength a → lo ≤ Znth q a 0 ∧ Znth q a 0 ≤ hi) :
    ∀ q, 0 ≤ q ∧ q < Zlength b → lo ≤ Znth q b 0 ∧ Znth q b 0 ≤ hi := by
  intro q hq
  have hx : Znth q b 0 ∈ a := h.mem_iff.mpr (nth_member hq)
  obtain ⟨i, hi, he⟩ := member_index hx
  simpa only [he] using hb i hi

theorem rank_pin {l : List Int} {len v lo : Int} (hinc : StrictIncPrefix l len)
    (hmem : MemberPrefix l len v) (hs : RankSearchState l v lo lo) (hl : 0 ≤ lo ∧ lo < len) :
    Znth lo l 0=v := by
  obtain ⟨q, hq, he⟩ := hmem
  rcases lt_trichotomy q lo with hlt | heq | hgt
  · have hh := hs.1 q ⟨hq.1, hlt⟩; omega
  · simpa only [heq] using he
  · have hh := hinc lo q hl.1 hgt hq.2; have hb := hs.2; omega

theorem keyprefix_step {a cur next : List Int} {k : Int} (hk : 0 ≤ k)
    (h : KeyPrefix a cur k) (he : Znth k next 0=KeyAt a k)
    (hs : ∀ j, 0 ≤ j ∧ j < k → Znth j next 0=Znth j cur 0) : KeyPrefix a next (k+1) := by
  intro j hj
  by_cases heq : j=k
  · simpa only [heq] using he
  · rw [hs j (by omega)]; exact h j (by omega)

theorem valsraw_step {a cur next : List Int} {k : Int} (hk : 0 ≤ k)
    (h : ValsRawPrefix a cur k) (he0 : Znth (2*k) next 0=KeyAt a k)
    (he1 : Znth (2*k+1) next 0=KeyAt a k+1)
    (hs : ∀ j, 0 ≤ j ∧ j < 2*k → Znth j next 0=Znth j cur 0) : ValsRawPrefix a next (k+1) := by
  intro j hj
  by_cases heq : j=k
  · subst j; exact ⟨he0, he1⟩
  · rw [hs (2*j) (by omega), hs (2*j+1) (by omega)]
    exact h j (by omega)

theorem dedup_keep {sorted cur : List Int} {uniq i : Int} (hu : 0 ≤ uniq ∧ uniq ≤ i)
    (hi : i < Zlength sorted) (hlen : Zlength cur=Zlength sorted) (hmono : mono_nondec sorted)
    (htail : ∀ q, uniq ≤ q ∧ q < Zlength sorted → Znth q cur 0=Znth q sorted 0)
    (h : DedupState sorted cur uniq i) (hguard : i=0 ∨ Znth i cur 0 ≠ Znth (i-1) cur 0) :
    DedupState sorted (replace_Znth uniq (Znth i cur 0) cur) (uniq+1) (i+1) := by
  have hcur := htail i ⟨hu.2, hi⟩
  have hsame := Znth_replace_Znth_Same 0 cur uniq (Znth i cur 0) (by omega)
  have hdiff (q : Int) (hq : 0 ≤ q ∧ q < Zlength cur) (hne : q ≠ uniq) :
      Znth q (replace_Znth uniq (Znth i cur 0) cur) 0=Znth q cur 0 :=
    Znth_replace_Znth_Diff 0 cur _ _ _ (by omega) hq (Ne.symm hne)
  have hgrow (q : Int) (hq : 0 ≤ q ∧ q < uniq) : Znth q cur 0 < Znth i cur 0 := by
    have hip : 0 < i := by omega
    have hh := h.2.2.2.1 hip
    have hprev : Znth (i-1) cur 0=Znth (i-1) sorted 0 := by
      by_cases he : uniq=i
      · simpa only [he] using hh.2
      · exact htail (i-1) (by omega)
    have hle : Znth q cur 0 ≤ Znth (uniq-1) cur 0 := by
      by_cases he : q=uniq-1
      · rw [he]
      · exact le_of_lt (h.1 q (uniq-1) hq.1 (by omega) (by omega))
    have hmn := hmono (i-1) i (by omega) (by omega) hi
    rcases hguard with hz | hz <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q hp hpq hq
    by_cases he : q=uniq
    · subst q
      rw [hsame, hdiff p (by omega) (by omega)]
      exact hgrow p (by omega)
    · rw [hdiff p (by omega) (by omega), hdiff q (by omega) he]
      exact h.1 p q hp hpq (by omega)
  · intro p hp
    by_cases he : p=i
    · subst p; exact ⟨uniq, ⟨hu.1, by omega⟩, hsame.trans hcur⟩
    · obtain ⟨q, hq, heq⟩ := h.2.1 p (by omega)
      refine ⟨q, ⟨hq.1, by omega⟩, ?_⟩
      rw [hdiff q (by omega) (by omega)]; exact heq
  · intro q hq
    by_cases he : q=uniq
    · subst q; exact ⟨i, ⟨by omega, by omega⟩, hsame.trans hcur⟩
    · obtain ⟨p, hp, heq⟩ := h.2.2.1 q (by omega)
      refine ⟨p, ⟨hp.1, by omega⟩, ?_⟩
      rw [hdiff q (by omega) he]; exact heq
  · intro _
    refine ⟨by omega, ?_⟩
    have he1 : uniq+1-1=uniq := by omega
    have he2 : i+1-1=i := by omega
    rw [he1, he2, hsame, hcur]
  · intro p hp
    rw [hdiff p (by omega) (by omega)]
    exact htail p (by omega)

theorem dedup_skip {sorted cur : List Int} {uniq i : Int} (hu : 0 ≤ uniq ∧ uniq ≤ i)
    (hi : 0 < i ∧ i < Zlength sorted) (hlen : Zlength cur=Zlength sorted)
    (htail : ∀ q, uniq ≤ q ∧ q < Zlength sorted → Znth q cur 0=Znth q sorted 0)
    (h : DedupState sorted cur uniq i) (hguard : Znth i cur 0=Znth (i-1) cur 0) :
    DedupState sorted cur uniq (i+1) := by
  have hh := h.2.2.2.1 hi.1
  have hcur := htail i ⟨hu.2, hi.2⟩
  have hprev : Znth (i-1) cur 0=Znth (i-1) sorted 0 := by
    by_cases he : uniq=i
    · simpa only [he] using hh.2
    · exact htail (i-1) (by omega)
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases he : p=i
    · subst p
      refine ⟨uniq-1, ⟨by omega, by omega⟩, ?_⟩
      rw [hh.2]; omega
    · exact h.2.1 p (by omega)
  · intro q hq
    obtain ⟨p, hp, he⟩ := h.2.2.1 q hq
    exact ⟨p, ⟨hp.1, by omega⟩, he⟩
  · intro _
    refine ⟨hh.1, ?_⟩
    have he : i+1-1=i := by omega
    rw [he, hh.2]; omega
  · intro p hp; exact h.2.2.2.2 p (by omega)

end CF09P089
