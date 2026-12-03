import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_best
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_compressed
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_range_max

namespace CF09P089
open AUXLib

theorem bit0_query_upper {a vals dp m : List Int} {k uniq r j : Int}
    (hc : CompressedKeys a vals uniq) (hb : Bit0Model a vals dp m k uniq)
    (hr : 1 ≤ r ∧ r ≤ uniq) (hj : 0 ≤ j ∧ j < k) (hja : j < Zlength a)
    (hkey : KeyAt a j ≤ Znth (r-1) vals 0) : Znth j dp 0 ≤ RangeMax m 1 (r+1) := by
  obtain ⟨q,hq⟩ := rank_exists hc.1 (hc.2.1 j ⟨hj.1,hja⟩).1
  have hqr : q ≤ r := by
    by_contra he
    have hh := hc.1 (r-1) (q-1) (by omega) (by omega) (by have := hq.1; omega)
    rw [hq.2.1] at hh
    omega
  exact le_trans ((hb.2 q hq.1).1 j hj hq) ((range_max_bounds m 1 (r+1)).2 q (by have := hq.1; omega))

theorem best0_step {a vals dp m : List Int} {i uniq r prev : Int}
    (hi : 0 ≤ i ∧ i < Zlength a) (hc : CompressedKeys a vals uniq) (hdp : DP0Prefix a dp i)
    (hb : Bit0Model a vals dp m i uniq) (hr : RankResult vals uniq (KeyAt a i) r)
    (he : prev=RangeMax m 1 (r+1)) : Best0EndingAt a i (max prev 0+1) := by
  have hub : ∀ s, Keep0List a s ∧ 0 < Zlength s ∧ Znth (Zlength s-1) s 0=i →
      Zlength s ≤ max prev 0+1 := by
    rintro s ⟨hk,hpos,hlast⟩
    by_cases hsmall : Zlength s ≤ 1
    · omega
    obtain ⟨pre,x,rfl⟩ := unsnoc hpos
    have hx : x=i := by simpa only [snoc_length,add_sub_cancel_right,snoc_last] using hlast
    subst x
    have hpre := keep0_prefix hk
    have hlen := snoc_length pre i
    have hprepos : 0 < Zlength pre := by omega
    let j := Znth (Zlength pre-1) pre 0
    have hj := hpre.2.1 (Zlength pre-1) (by omega)
    have hji : j < i := by
      have hh := hk.1 (Zlength pre-1) (Zlength pre) (by omega) (by omega) (by omega)
      rw [snoc_read (by omega),snoc_last] at hh
      exact hh
    have hkj : KeyAt a j ≤ KeyAt a i := by
      have hh := hk.2.2 (Zlength pre-1) (Zlength pre) (by omega) (by omega) (by omega)
      rw [snoc_read (by omega),snoc_last] at hh
      exact hh
    have hprior := (max_sound (hdp j ⟨hj.1,hji⟩)).1 pre ⟨hpre,hprepos,rfl⟩
    have hquery := bit0_query_upper hc hb hr.1 ⟨hj.1,hji⟩ hj.2 (by rw [hr.2.1]; exact hkj)
    dsimp only [j] at hprior hquery
    omega
  apply max_intro hub
  by_cases hp : prev ≤ 0
  · refine ⟨[i],⟨keep0_single hi,by change 0 < (1 : Int); omega,?_⟩,?_⟩
    · rfl
    · change (1 : Int)=max prev 0+1
      omega
  · rcases range_max_attained m 1 (r+1) with hneg | ⟨q,hq,hval⟩
    · unfold MaxBitNeg at hneg
      omega
    · rcases (hb.2 q (by have := hr.1; omega)).2 with hneg | ⟨j,hj,hjr,hjval⟩
      · unfold MaxBitNeg at hneg
        omega
      · have hkey := (rank_order hc.1 hjr hr).mpr (show q ≤ r by omega)
        obtain ⟨_,⟨s,⟨hs,hpos,hlast⟩,hlen⟩⟩ := max_sound (hdp j hj)
        refine ⟨s++[i], ⟨keep0_extend hs hlast hi hj.2 hkey,?_,?_⟩,?_⟩
        · rw [snoc_length]; omega
        · rw [snoc_length,add_sub_cancel_right,snoc_last]
        · rw [snoc_length]; omega

end CF09P089
