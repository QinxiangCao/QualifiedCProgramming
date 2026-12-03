import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_update

namespace CF09P089
open AUXLib

theorem prefix_bounds_write {xs : List Int} {k v lo hi : Int} (hk : 0 ≤ k ∧ k < Zlength xs)
    (h : ∀ q, 0 ≤ q ∧ q < k → lo ≤ Znth q xs 0 ∧ Znth q xs 0 ≤ hi) (hv : lo ≤ v ∧ v ≤ hi) :
    ∀ q, 0 ≤ q ∧ q < k+1 → lo ≤ Znth q (replace_Znth k v xs) 0 ∧ Znth q (replace_Znth k v xs) 0 ≤ hi := by
  intro q hq
  by_cases he : q=k
  · subst q; rw [Znth_replace_Znth_Same 0 xs k v hk]; exact hv
  · rw [Znth_replace_Znth_Diff 0 xs k q v hk (by omega) (Ne.symm he)]
    exact h q (by omega)

theorem replace_prefix_read {xs : List Int} {k v : Int} (hk : 0 ≤ k ∧ k < Zlength xs) :
    ∀ q, 0 ≤ q ∧ q < k → Znth q (replace_Znth k v xs) 0=Znth q xs 0 := by
  intro q hq
  exact Znth_replace_Znth_Diff 0 xs k q v hk (by omega) (by omega)

theorem dp0_write {a dp : List Int} {k v : Int} (hk : 0 ≤ k ∧ k < Zlength dp)
    (h : DP0Prefix a dp k) (hv : Best0EndingAt a k v) : DP0Prefix a (replace_Znth k v dp) (k+1) := by
  intro j hj
  by_cases he : j=k
  · subst j; rw [Znth_replace_Znth_Same 0 dp k v hk]; exact hv
  · rw [replace_prefix_read hk j (by omega)]
    exact h j (by omega)

theorem bit0_congr {a vals dp dp' m : List Int} {k uniq : Int} (h : Bit0Model a vals dp m k uniq)
    (hr : ∀ j, 0 ≤ j ∧ j < k → Znth j dp' 0=Znth j dp 0) : Bit0Model a vals dp' m k uniq := by
  refine ⟨h.1,?_⟩
  intro r hrr
  obtain ⟨hub,hat⟩ := h.2 r hrr
  refine ⟨?_,?_⟩
  · intro j hj hkey
    rw [hr j hj]
    exact hub j hj hkey
  · rcases hat with hn | ⟨j,hj,hkey,hval⟩
    · exact Or.inl hn
    · exact Or.inr ⟨j,hj,hkey,by rw [hr j hj]; exact hval⟩

theorem clamped_congr {dp dp' : List Int} {k v : Int} (h : ClampedPrefixMax dp k v)
    (hr : ∀ j, 0 ≤ j ∧ j < k → Znth j dp' 0=Znth j dp 0) : ClampedPrefixMax dp' k v := by
  refine ⟨h.1,?_,?_⟩
  · intro j hj; rw [hr j hj]; exact h.2.1 j hj
  · rcases h.2.2 with hz | ⟨j,hj,he⟩
    · exact Or.inl hz
    · exact Or.inr ⟨j,hj,by rw [hr j hj]; exact he⟩

theorem insert_bounds {m : List Int} {r v n lo hi : Int} (hlen : Zlength m=n+1)
    (hr : 0 ≤ r ∧ r ≤ n) (hv : lo ≤ v ∧ v ≤ hi)
    (hb : ∀ q, 0 ≤ q ∧ q ≤ n → lo ≤ Znth q m 0 ∧ Znth q m 0 ≤ hi) :
    ∀ q, 0 ≤ q ∧ q ≤ n → lo ≤ Znth q (MaxBitInsert m r v) 0 ∧ Znth q (MaxBitInsert m r v) 0 ≤ hi := by
  intro q hq
  by_cases he : q=r
  · subst q
    rw [insert_same (by omega)]
    have hh := hb r hr
    omega
  · rw [insert_diff (by omega) (by omega) he]
    exact hb q hq

theorem best1_at_zero_false {a : List Int} {v : Int} (h : Best1EndingAt a 0 v) : False := by
  obtain ⟨_,⟨s,⟨⟨d,hk,hd⟩,_,_⟩,_⟩⟩ := max_sound h
  have hh := hk.1
  omega

theorem bit1_zero_step {a vals m : List Int} {uniq : Int} (h : Bit1Model a vals m 0 uniq) : Bit1Model a vals m 1 uniq := by
  refine ⟨h.1,?_⟩
  intro r hr
  refine ⟨?_,?_⟩
  · intro j w hj hw _
    have he : j=0 := by omega
    subst j
    exact False.elim (best1_at_zero_false hw)
  · rcases (h.2 r hr).2 with hn | ⟨j,w,hj,_⟩
    · exact Or.inl hn
    · omega

theorem clamped_best1_zero_step {a : List Int} {v : Int} (h : ClampedBest1Upto a 0 v) : ClampedBest1Upto a 1 v := by
  refine ⟨h.1,?_,?_⟩
  · intro j w hj hw
    have he : j=0 := by omega
    subst j
    exact False.elim (best1_at_zero_false hw)
  · rcases h.2.2 with hz | ⟨j,w,hj,_⟩
    · exact Or.inl hz
    · omega

theorem bit0_empty_step {a vals dp m : List Int} {uniq : Int} (h : Bit0Model a vals dp m (-1) uniq) : Bit0Model a vals dp m 0 uniq := by
  refine ⟨h.1,?_⟩
  intro r hr
  refine ⟨fun _ hj _ => by omega,?_⟩
  rcases (h.2 r hr).2 with hn | ⟨j,hj,_⟩
  · exact Or.inl hn
  · omega

theorem clamped_empty_step {dp : List Int} {v : Int} (h : ClampedPrefixMax dp (-1) v) : ClampedPrefixMax dp 0 v := by
  refine ⟨h.1,fun _ hj => by omega,?_⟩
  rcases h.2.2 with hz | ⟨j,hj,_⟩
  · exact Or.inl hz
  · omega

end CF09P089
