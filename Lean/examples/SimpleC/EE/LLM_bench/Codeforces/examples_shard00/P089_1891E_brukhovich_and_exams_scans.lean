import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_certificates

namespace CF00P089
open AUXLib MaxMinLib
noncomputable section

theorem gcd_step {a b g : Int} (hb : b ≠ 0) (h : GcdResult a b g) :
    GcdResult b (Z.rem a b) g := by
  unfold GcdResult at *
  rw [Z.gcd_comm b (Z.rem a b),Z.gcd_rem a b hb,Z.gcd_comm b a]
  exact h

theorem gcd_exit {a g : Int} (ha : 0 ≤ a) (h : GcdResult a 0 g) : g=a := by
  unfold GcdResult at h
  simpa only [Z.gcd_0_r,(Z.abs_eq_iff a).2 ha] using h

theorem all_one_zero (a : List Int) : AllOnePrefix a 0 1 := by
  exact Or.inl ⟨rfl,fun _ h => by omega⟩

theorem all_one_step_hit {a : List Int} {i flag : Int}
    (h : AllOnePrefix a i flag) (hi : Znth i a 0=1) : AllOnePrefix a (i+1) flag := by
  rcases h with ⟨hf,hv⟩ | ⟨hf,j,hj,hv⟩
  · left
    refine ⟨hf,?_⟩
    intro j hj
    by_cases he : j=i
    · simpa only [he] using hi
    · exact hv j (by omega)
  · exact Or.inr ⟨hf,j,⟨hj.1,by omega⟩,hv⟩

theorem all_one_step_miss {a : List Int} {i : Int}
    (hi : 0 ≤ i) (hv : Znth i a 0 ≠ 1) : AllOnePrefix a (i+1) 0 := by
  exact Or.inr ⟨rfl,i,⟨hi,by omega⟩,hv⟩

theorem canonical_projects {a lengths : List Int} {limit : Int}
    (h : CanonicalInteriorOneRunPrefix a limit lengths) : InteriorOneRunPrefix a limit lengths := by
  rcases h with ⟨starts,hl,hs,hb,hc⟩
  exact ⟨starts,hl,(mono_nondec_iff_increasing starts).mp (mono_inc_nondec starts hs),hb,hc⟩

theorem canonical_scan_projects {a lengths : List Int} {lo next : Int}
    (h : CanonicalOneRunScanState a lo next lengths) : OneRunScanState a lo next lengths :=
  ⟨canonical_projects h.1,h.2⟩

theorem canonical_empty {a : List Int} {limit : Int} (hl : limit ≤ 1) :
    CanonicalInteriorOneRunPrefix a limit [] := by
  refine ⟨[],rfl,mono_inc_nil,?_,?_⟩
  · intro q hq
    have hz : Zlength ([] : List Int)=0 := rfl
    omega
  · intro lo hi hb hh
    have := hb.1
    omega

theorem canonical_run_extend {a lengths : List Int} {lo next : Int}
    (h : CanonicalOneRunScanState a lo next lengths) (hv : Znth next a 0=1) :
    CanonicalOneRunScanState a lo (next+1) lengths := by
  refine ⟨h.1,?_⟩
  intro j hj
  by_cases he : j=next
  · simpa only [he] using hv
  · exact h.2 j (by omega)

theorem sadness_nonnegative {a : List Int} {sad : Int} (h : ExamSadness a sad) : 0 ≤ sad := by
  unfold ExamSadness at h
  omega

theorem final_budget_nonnegative {remaining sadness out : Int}
    (h : FinalBudgetResult remaining sadness out) : 0 ≤ out := by
  unfold FinalBudgetResult at h
  omega

end
end CF00P089
