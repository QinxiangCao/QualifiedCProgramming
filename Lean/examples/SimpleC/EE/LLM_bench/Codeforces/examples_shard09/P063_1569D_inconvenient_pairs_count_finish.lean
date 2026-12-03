import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_count_permutation
namespace CF09P063
open AUXLib
noncomputable section

theorem zip_nth_in_bounds {g k:List Int} {i:Int} (hi:0≤i ∧ i<Zlength (g.zip k)) :
    Znth i (g.zip k) (0,0)=(Znth i g 0,Znth i k 0) := by
  have hg:0≤i ∧ i<Zlength g := by
    simp only [Zlength,List.length_zip,Int.ofNat_eq_coe] at *
    omega
  have hk:0≤i ∧ i<Zlength k := by
    simp only [Zlength,List.length_zip,Int.ofNat_eq_coe] at *
    omega
  exact ListLib.Znth_combine i g k 0 0 hg hk

theorem pair_count_as_entries (g k:List Int) :
    PairCountPrefix g k (Zlength (g.zip k)) (EntryPairs (g.zip k)) := by
  unfold PairCountPrefix
  rw [←entry_pairs_card]
  apply pair_card_ext
  intro i j hi hj
  rw [zip_nth_in_bounds hi,zip_nth_in_bounds hj]
  rfl

theorem pair_count_parallel {g k g' k':List Int} {n out:Int}
    (hg:Zlength g'=n) (hk:Zlength k'=n)
    (hp:ParallelPermutation g k g' k') (hc:PairCountPrefix g' k' n out) :
    PairCountPrefix g k n out := by
  have hsorted:Zlength (g'.zip k')=n := (zip_length (hg.trans hk.symm)).trans hg
  have hlen:Zlength (g.zip k)=n := by
    unfold Zlength
    rw [hp.length_eq]
    exact hsorted
  have h1:=pair_count_as_entries g k
  have h2:=pair_count_as_entries g' k'
  rw [hlen] at h1
  rw [hsorted] at h2
  have he:=entry_pairs_perm hp
  unfold PairCountPrefix at *
  omega
end
end CF09P063
