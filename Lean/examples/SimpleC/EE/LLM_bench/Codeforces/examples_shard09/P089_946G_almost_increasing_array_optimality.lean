import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_best
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_correspondence

namespace CF09P089
open AUXLib

theorem best0_maximum {a dp : List Int} {best : Int} (hdp : DP0Prefix a dp (Zlength a))
    (hc : ClampedPrefixMax dp (Zlength a) best) :
    (∀ s, Keep0List a s → Zlength s ≤ best) ∧ ∃ s, Keep0List a s ∧ Zlength s=best := by
  refine ⟨?_,?_⟩
  · intro s hs
    by_cases hz : Zlength s=0
    · have := hc.1; omega
    · have hl := Zlength_nonneg s
      have hj := hs.2.1 (Zlength s-1) (by omega)
      have hbound := (max_sound (hdp _ hj)).1 s ⟨hs,by omega,rfl⟩
      have hmax := hc.2.1 _ hj
      omega
  · rcases hc.2.2 with hz | ⟨j,hj,hval⟩
    · exact ⟨[],keep0_nil a,by change (0 : Int)=best; omega⟩
    · obtain ⟨_,⟨s,⟨hs,_,_⟩,he⟩⟩ := max_sound (hdp j hj)
      exact ⟨s,hs,he.trans hval⟩

theorem best1_maximum {a dp : List Int} {best prev : Int} (hn : 2 ≤ Zlength a)
    (hdp : DP0Prefix a dp (Zlength a)) (hc : ClampedBest1Upto a (Zlength a) best)
    (hp : ClampedPrefixMax dp (Zlength a-1) prev) :
    (∀ d s, Keep1List a d s → Zlength s ≤ max best prev) ∧ ∃ d s, Keep1List a d s ∧ Zlength s=max best prev := by
  refine ⟨?_,?_⟩
  · intro d s hs
    by_cases hz : Zlength s=0
    · have := hc.1; omega
    · have hl := Zlength_nonneg s
      let j := Znth (Zlength s-1) s 0
      have hj := hs.2.2.1 (Zlength s-1) (by omega)
      by_cases hdj : d < j
      · have hmem : (∃ d, Keep1List a d s ∧ d < j) ∧ 0 < Zlength s ∧ Znth (Zlength s-1) s 0=j :=
          ⟨⟨d,hs,hdj⟩,by omega,rfl⟩
        obtain ⟨w,hw⟩ := best1_exists hmem
        have hh := (max_sound hw).1 s hmem
        have hm := hc.2.1 j w hj.1 hw
        omega
      · have hjd : j < d := by omega
        have hk0 := keep1_to_keep0 hs (fun q hq => by
          have hh := inc_last_bound hs.2.1 hq (show Znth (Zlength s-1) s 0=j from rfl)
          omega)
        have hh := (max_sound (hdp j hj.1)).1 s ⟨hk0,by omega,rfl⟩
        have hm := hp.2.1 j (by have := hs.1; omega)
        omega
  · by_cases hcmp : prev ≤ best
    · rcases hc.2.2 with hz | ⟨j,w,hj,hw,he⟩
      · exact ⟨0,[],keep1_nil (by omega),by change (0 : Int)=max best prev; have := hp.1; omega⟩
      · obtain ⟨_,⟨s,⟨⟨d,hs,_⟩,_,_⟩,hlen⟩⟩ := max_sound hw
        exact ⟨d,s,hs,by omega⟩
    · rcases hp.2.2 with hz | ⟨j,hj,hval⟩
      · have := hc.1; omega
      · obtain ⟨_,⟨s,⟨hs,hpos,hlast⟩,hlen⟩⟩ := max_sound (hdp j (by omega))
        refine ⟨j+1,s,keep0_to_keep1 hs (by omega) ?_,by omega⟩
        intro q hq
        have hh := inc_last_bound hs.1 hq hlast
        omega

theorem solver_spec {a dp : List Int} {n best0 best1 prev out : Int} (hn : n=Zlength a) (hn2 : 2 ≤ n)
    (hdp : DP0Prefix a dp n) (hc0 : ClampedPrefixMax dp n best0) (hc1 : ClampedBest1Upto a n best1)
    (hprev : ClampedPrefixMax dp (n-1) prev) (hout : out=min (n-best0) (n-1-max best1 prev)) : Spec a out := by
  subst n
  obtain ⟨hub0,hat0⟩ := best0_maximum hdp hc0
  obtain ⟨hub1,hat1⟩ := best1_maximum hn2 hdp hc1 hprev
  exact spec_from_maxima hub0 hat0 hub1 hat1 hout

end CF09P089
