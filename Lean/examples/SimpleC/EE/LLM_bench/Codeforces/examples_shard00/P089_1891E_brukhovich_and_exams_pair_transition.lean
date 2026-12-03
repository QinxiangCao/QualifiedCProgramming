import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_pair_positive

namespace CF00P089
open AUXLib
noncomputable section

theorem pair_prefix_run_step {a : List Int} {old pending savings : Int}
    (hp : 0 ≤ pending) (hr : PairRunSuffix a old pending)
    (hr' : PairRunSuffix a (old+1) (pending+1))
    (hs : PairSavingsPrefix a old savings) :
    PairSavingsPrefix a (old+1) (savings-pending/2+(pending+1)/2) := by
  by_cases he : pending=0
  · subst pending
    have hn : ¬NonOnePairCenter a (old+1) (old-1) := by
      simpa only [sub_zero] using (run_start_excluded (height:=old+1) hr)
    have hh := pair_prefix_no_new hn hs
    simpa only [show (0 : Int)/2=0 from rfl,zero_add,show (1 : Int)/2=0 from rfl,sub_zero,add_zero] using hh
  · exact pair_prefix_positive (by omega) hr hr' hs

theorem pair_scan_coprime_step {a : List Int} {old committed pending savings : Int}
    (hr : PairRunSuffix a old pending) (hs : PairSavingsScan a old committed pending savings)
    (hv : Znth old a 0 ≠ 1) (he : AdjacentCoprime a (old-1)) :
    PairSavingsScan a (old+1) committed (pending+1) (committed+(pending+1)/2) ∧
    PairRunSuffix a (old+1) (pending+1) := by
  have hr' := run_extend hr hv he
  have hp := pair_prefix_run_step hs.2.1.1 hr hr' hs.2.2
  have heq : savings-pending/2+(pending+1)/2=committed+(pending+1)/2 := by
    have := hs.1
    omega
  rw [heq] at hp
  exact ⟨⟨rfl,by have := hs.2.1; omega,hp⟩,hr'⟩

end
end CF00P089
