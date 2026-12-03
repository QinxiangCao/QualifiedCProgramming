import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_dp0

namespace CF09P089
open AUXLib

theorem bit1_query_upper {a vals m : List Int} {k uniq r j w : Int}
    (hc : CompressedKeys a vals uniq) (hb : Bit1Model a vals m k uniq)
    (hr : 1 ≤ r ∧ r ≤ uniq) (hj : 0 ≤ j ∧ j < k) (hja : j < Zlength a)
    (hw : Best1EndingAt a j w) (hkey : KeyAt a j+1 ≤ Znth (r-1) vals 0) : w ≤ RangeMax m 1 (r+1) := by
  obtain ⟨q,hq⟩ := rank_exists hc.1 (hc.2.1 j ⟨hj.1,hja⟩).2
  have hqr : q ≤ r := by
    by_contra he
    have hh := hc.1 (r-1) (q-1) (by omega) (by omega) (by have := hq.1; omega)
    rw [hq.2.1] at hh
    omega
  exact le_trans ((hb.2 q hq.1).1 j w hj hw hq) ((range_max_bounds m 1 (r+1)).2 q (by have := hq.1; omega))

theorem best1_step {a vals dp m1 mX : List Int} {i uniq r q1 qX : Int}
    (hi : 1 ≤ i ∧ i < Zlength a) (hc : CompressedKeys a vals uniq) (hdp : DP0Prefix a dp i)
    (hb1 : Bit1Model a vals m1 i uniq) (hbX : Bit0Model a vals dp mX (i-1) uniq)
    (hr : RankResult vals uniq (KeyAt a i+1) r)
    (he1 : q1=RangeMax m1 1 (r+1)) (heX : qX=RangeMax mX 1 (r+1)) :
    Best1EndingAt a i (max (max q1 qX) 0+1) := by
  have hub : ∀ s, (∃ d, Keep1List a d s ∧ d < i) ∧ 0 < Zlength s ∧ Znth (Zlength s-1) s 0=i →
      Zlength s ≤ max (max q1 qX) 0+1 := by
    rintro s ⟨⟨d,hk,hdi⟩,hpos,hlast⟩
    by_cases hsmall : Zlength s ≤ 1
    · omega
    obtain ⟨pre,x,rfl⟩ := unsnoc hpos
    have hx : x=i := by simpa only [snoc_length,add_sub_cancel_right,snoc_last] using hlast
    subst x
    have hpre := keep1_prefix hk
    have hlen := snoc_length pre i
    have hprepos : 0 < Zlength pre := by omega
    let j := Znth (Zlength pre-1) pre 0
    have hj := hpre.2.2.1 (Zlength pre-1) (by omega)
    have hji : j < i := by
      have hh := hk.2.1 (Zlength pre-1) (Zlength pre) (by omega) (by omega) (by omega)
      rw [snoc_read (by omega),snoc_last] at hh
      exact hh
    have hkj : KeyShift a d j ≤ KeyAt a i+1 := by
      have hh := hk.2.2.2 (Zlength pre-1) (Zlength pre) (by omega) (by omega) (by omega)
      rw [snoc_read (by omega),snoc_last] at hh
      simpa only [KeyShift,if_pos hdi] using hh
    by_cases hjd : j < d
    · have hk0 := keep1_to_keep0 hpre (fun p hp => by
        have hh := inc_last_bound hpre.2.1 hp (show Znth (Zlength pre-1) pre 0=j from rfl)
        omega)
      have hprior := (max_sound (hdp j (by omega))).1 pre ⟨hk0,hprepos,rfl⟩
      have hkkey : KeyAt a j ≤ Znth (r-1) vals 0 := by
        rw [hr.2.1]
        simpa only [KeyShift,if_neg (by omega : ¬d < j),add_zero] using hkj
      have hquery := bit0_query_upper hc hbX hr.1 (show 0 ≤ j ∧ j < i-1 by omega) hj.1.2 hkkey
      try dsimp only [j] at hprior hquery
      omega
    · have hdj : d < j := by omega
      have hmem : (∃ d, Keep1List a d pre ∧ d < j) ∧ 0 < Zlength pre ∧ Znth (Zlength pre-1) pre 0=j :=
        ⟨⟨d,hpre,hdj⟩,hprepos,rfl⟩
      obtain ⟨w,hw⟩ := best1_exists hmem
      have hprior := (max_sound hw).1 pre hmem
      have hkkey : KeyAt a j+1 ≤ Znth (r-1) vals 0 := by
        rw [hr.2.1]
        simpa only [KeyShift,if_pos hdj] using hkj
      have hquery := bit1_query_upper hc hb1 hr.1 (show 0 ≤ j ∧ j < i by omega) hj.1.2 hw hkkey
      try dsimp only [j] at hprior hquery
      omega
  apply max_intro hub
  by_cases hp : max q1 qX ≤ 0
  · refine ⟨[i],⟨⟨i-1,keep1_single (by omega) (by omega) (by omega),by omega⟩,
      by change 0 < (1 : Int); omega,?_⟩,?_⟩
    · rfl
    · change (1 : Int)=max (max q1 qX) 0+1
      omega
  · by_cases hcmp : q1 ≤ qX
    · rcases range_max_attained mX 1 (r+1) with hneg | ⟨q,hq,hval⟩
      · unfold MaxBitNeg at hneg; omega
      · rcases (hbX.2 q (by have := hr.1; omega)).2 with hneg | ⟨j,hj,hjr,hjval⟩
        · unfold MaxBitNeg at hneg; omega
        · have hkey := (rank_order hc.1 hjr hr).mpr (show q ≤ r by omega)
          obtain ⟨_,⟨s,⟨hs,hpos,hlast⟩,hlen⟩⟩ := max_sound (hdp j (by omega))
          have hk1 := keep0_to_keep1 hs (d:=j+1) (by omega) (fun p hp => by
            have hh := inc_last_bound hs.1 hp hlast
            omega)
          have hks : KeyShift a (j+1) j ≤ KeyAt a i+1 := by
            simpa only [KeyShift,if_neg (by omega : ¬j+1 < j),add_zero] using hkey
          refine ⟨s++[i],⟨⟨j+1,keep1_extend hk1 hlast (by omega) (by omega) (by omega) hks,by omega⟩,?_,?_⟩,?_⟩
          · rw [snoc_length]; omega
          · rw [snoc_length,add_sub_cancel_right,snoc_last]
          · rw [snoc_length]; omega
    · rcases range_max_attained m1 1 (r+1) with hneg | ⟨q,hq,hval⟩
      · unfold MaxBitNeg at hneg; omega
      · rcases (hb1.2 q (by have := hr.1; omega)).2 with hneg | ⟨j,w,hj,hw,hjr,hjval⟩
        · unfold MaxBitNeg at hneg; omega
        · have hkey := (rank_order hc.1 hjr hr).mpr (show q ≤ r by omega)
          obtain ⟨_,⟨s,⟨⟨d,hs,hdj⟩,hpos,hlast⟩,hlen⟩⟩ := max_sound hw
          have hks : KeyShift a d j ≤ KeyAt a i+1 := by simpa only [KeyShift,if_pos hdj] using hkey
          refine ⟨s++[i],⟨⟨d,keep1_extend hs hlast (by omega) hj.2 (by omega) hks,by omega⟩,?_,?_⟩,?_⟩
          · rw [snoc_length]; omega
          · rw [snoc_length,add_sub_cancel_right,snoc_last]
          · rw [snoc_length]; omega

end CF09P089
