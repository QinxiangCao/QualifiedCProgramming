import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_dp1

namespace CF09P089
open AUXLib

theorem insert_length (m : List Int) (r v : Int) : Zlength (MaxBitInsert m r v)=Zlength m :=
  Zlength_replace_Znth m r _
theorem insert_same {m : List Int} {r v : Int} (hr : 0 ≤ r ∧ r < Zlength m) :
    Znth r (MaxBitInsert m r v) 0=max (Znth r m 0) v := Znth_replace_Znth_Same 0 m r _ hr
theorem insert_diff {m : List Int} {r v q : Int} (hr : 0 ≤ r ∧ r < Zlength m)
    (hq : 0 ≤ q ∧ q < Zlength m) (hne : q ≠ r) : Znth q (MaxBitInsert m r v) 0=Znth q m 0 :=
  Znth_replace_Znth_Diff 0 m r q _ hr hq hne.symm
theorem insert_ge {m : List Int} {r v q : Int} (hr : 0 ≤ r ∧ r < Zlength m)
    (hq : 0 ≤ q ∧ q < Zlength m) : Znth q m 0 ≤ Znth q (MaxBitInsert m r v) 0 := by
  by_cases he : q=r
  · subst q; rw [insert_same hr]; exact le_max_left _ _
  · rw [insert_diff hr hq he]

theorem bit0_insert {a vals dp dp' m : List Int} {k uniq r v : Int}
    (hb : Bit0Model a vals dp m k uniq) (hinc : StrictIncPrefix vals uniq) (hk : 0 ≤ k)
    (hread : ∀ j, 0 ≤ j ∧ j < k → Znth j dp' 0=Znth j dp 0) (hval : Znth k dp' 0=v)
    (hr : RankResult vals uniq (KeyAt a k) r) (hv : MaxBitNeg < v) :
    Bit0Model a vals dp' (MaxBitInsert m r v) (k+1) uniq := by
  have hrb : 0 ≤ r ∧ r < Zlength m := by have := hb.1; have := hr.1; omega
  refine ⟨by rw [insert_length]; exact hb.1,?_⟩
  intro q hq
  have hqb : 0 ≤ q ∧ q < Zlength m := by have := hb.1; omega
  obtain ⟨hub,hat⟩ := hb.2 q hq
  refine ⟨?_,?_⟩
  · intro j hj hjr
    by_cases he : j=k
    · subst j
      have heq := rank_unique hinc hjr hr
      subst q
      rw [hval,insert_same hrb]
      exact le_max_right _ _
    · rw [hread j (by omega)]
      exact le_trans (hub j (by omega) hjr) (insert_ge hrb hqb)
  · by_cases he : q=r
    · subst q
      rw [insert_same hrb]
      right
      by_cases hcmp : Znth r m 0 ≤ v
      · exact ⟨k,by omega,hr,by rw [hval,max_eq_right hcmp]⟩
      · rcases hat with hneg | ⟨j,hj,hjr,hje⟩
        · omega
        · exact ⟨j,by omega,hjr,by rw [hread j hj,max_eq_left (by omega)]; exact hje⟩
    · rw [insert_diff hrb hqb he]
      rcases hat with hneg | ⟨j,hj,hjr,hje⟩
      · exact Or.inl hneg
      · exact Or.inr ⟨j,by omega,hjr,by rw [hread j hj]; exact hje⟩

theorem bit1_insert {a vals m : List Int} {k uniq r v : Int}
    (hb : Bit1Model a vals m k uniq) (hinc : StrictIncPrefix vals uniq) (hk : 0 ≤ k)
    (hr : RankResult vals uniq (KeyAt a k+1) r) (hbest : Best1EndingAt a k v) (hv : MaxBitNeg < v) :
    Bit1Model a vals (MaxBitInsert m r v) (k+1) uniq := by
  have hrb : 0 ≤ r ∧ r < Zlength m := by have := hb.1; have := hr.1; omega
  refine ⟨by rw [insert_length]; exact hb.1,?_⟩
  intro q hq
  have hqb : 0 ≤ q ∧ q < Zlength m := by have := hb.1; omega
  obtain ⟨hub,hat⟩ := hb.2 q hq
  refine ⟨?_,?_⟩
  · intro j w hj hw hjr
    by_cases he : j=k
    · subst j
      have heq := rank_unique hinc hjr hr
      have hwv := max_unique hw hbest
      subst q
      rw [hwv,insert_same hrb]
      exact le_max_right _ _
    · exact le_trans (hub j w (by omega) hw hjr) (insert_ge hrb hqb)
  · by_cases he : q=r
    · subst q
      rw [insert_same hrb]
      right
      by_cases hcmp : Znth r m 0 ≤ v
      · exact ⟨k,v,by omega,hbest,hr,max_eq_right hcmp⟩
      · rcases hat with hneg | ⟨j,w,hj,hw,hjr,hje⟩
        · omega
        · exact ⟨j,w,by omega,hw,hjr,by rw [max_eq_left (by omega)]; exact hje⟩
    · rw [insert_diff hrb hqb he]
      rcases hat with hneg | ⟨j,w,hj,hw,hjr,hje⟩
      · exact Or.inl hneg
      · exact Or.inr ⟨j,w,by omega,hw,hjr,hje⟩

theorem clamped_step {l l' : List Int} {k v x : Int} (h : ClampedPrefixMax l k v) (hk : 0 ≤ k)
    (hread : ∀ j, 0 ≤ j ∧ j < k → Znth j l' 0=Znth j l 0) (hx : Znth k l' 0=x) :
    ClampedPrefixMax l' (k+1) (max v x) := by
  refine ⟨by have := h.1; omega,?_,?_⟩
  · intro j hj
    by_cases he : j=k
    · rw [he,hx]; exact le_max_right _ _
    · rw [hread j (by omega)]
      exact le_trans (h.2.1 j (by omega)) (le_max_left _ _)
  · by_cases he : v ≤ x
    · exact Or.inr ⟨k,by omega,by rw [hx,max_eq_right he]⟩
    · rw [max_eq_left (by omega)]
      rcases h.2.2 with hz | ⟨j,hj,hval⟩
      · exact Or.inl hz
      · exact Or.inr ⟨j,by omega,by rw [hread j hj]; exact hval⟩

theorem clamped_best1_step {a : List Int} {k v x : Int} (h : ClampedBest1Upto a k v) (hk : 0 ≤ k)
    (hx : Best1EndingAt a k x) : ClampedBest1Upto a (k+1) (max v x) := by
  refine ⟨by have := h.1; omega,?_,?_⟩
  · intro j w hj hw
    by_cases he : j=k
    · subst j
      have heq := max_unique hw hx
      rw [heq]; exact le_max_right _ _
    · exact le_trans (h.2.1 j w (by omega) hw) (le_max_left _ _)
  · by_cases he : v ≤ x
    · exact Or.inr ⟨k,x,by omega,hx,(max_eq_right he).symm⟩
    · rw [max_eq_left (by omega)]
      rcases h.2.2 with hz | ⟨j,w,hj,hw,hval⟩
      · exact Or.inl hz
      · exact Or.inr ⟨j,w,by omega,hw,hval⟩

end CF09P089
