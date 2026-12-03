import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_compression

namespace CF09P089
open AUXLib

theorem perm_index_transfer {a b : List Int} {i : Int} (h : Permutation a b)
    (hi : 0 ≤ i ∧ i < Zlength a) : ∃ j, (0 ≤ j ∧ j < Zlength b) ∧ Znth j b 0=Znth i a 0 :=
  member_index (h.mem_iff.mp (nth_member hi))

theorem dedup_compressed {a raw sorted cur : List Int} {n uniq scanned : Int}
    (hn : n=Zlength a) (hnpos : 0 < n) (hraw : Zlength raw=2*n) (hsorted : Zlength sorted=2*n)
    (hscan : scanned=2*n) (hperm : Permutation raw sorted)
    (hv : ValsRawPrefix a raw n) (hd : DedupState sorted cur uniq scanned) : CompressedKeys a cur uniq := by
  refine ⟨hd.1, ?_, ?_⟩
  · intro i hi
    have hkeys := hv i (by omega)
    have get_rank (q : Int) (hq : 0 ≤ q ∧ q < Zlength raw) : MemberPrefix cur uniq (Znth q raw 0) := by
      obtain ⟨p, hp, he⟩ := perm_index_transfer hperm hq
      obtain ⟨r, hr, hval⟩ := hd.2.1 p (by omega)
      exact ⟨r, hr, hval.trans he⟩
    have h0 := get_rank (2*i) (by omega)
    have h1 := get_rank (2*i+1) (by omega)
    rw [hkeys.1] at h0
    rw [hkeys.2] at h1
    exact ⟨h0,h1⟩
  · intro r hr
    obtain ⟨p, hp, he⟩ := hd.2.2.1 r hr
    obtain ⟨q, hq, hval⟩ := perm_index_transfer hperm.symm (show 0 ≤ p ∧ p < Zlength sorted by omega)
    have hi : 0 ≤ q/2 ∧ q/2 < Zlength a := by omega
    have hkeys := hv (q/2) (by omega)
    refine ⟨q/2, hi, ?_⟩
    have hqcases : q=2*(q/2) ∨ q=2*(q/2)+1 := by omega
    rw [he, ←hval]
    rcases hqcases with heq | heq
    · exact Or.inl ((congrArg (fun j => Znth j raw 0) heq).trans hkeys.1)
    · exact Or.inr ((congrArg (fun j => Znth j raw 0) heq).trans hkeys.2)

theorem rank_unique {vals : List Int} {uniq v r s : Int}
    (hinc : StrictIncPrefix vals uniq) (hr : RankResult vals uniq v r) (hs : RankResult vals uniq v s) : r=s := by
  by_contra he
  rcases lt_or_gt_of_ne he with hlt | hgt
  · have hh := hinc (r-1) (s-1) (by have := hr.1; omega) (by omega) (by have := hs.1; omega)
    rw [hr.2.1, hs.2.1] at hh
    omega
  · have hh := hinc (s-1) (r-1) (by have := hs.1; omega) (by omega) (by have := hr.1; omega)
    rw [hr.2.1, hs.2.1] at hh
    omega

theorem rank_order {vals : List Int} {uniq a b r s : Int}
    (hinc : StrictIncPrefix vals uniq) (hr : RankResult vals uniq a r) (hs : RankResult vals uniq b s) :
    a ≤ b ↔ r ≤ s := by
  have hrb := hr.1
  have hsb := hs.1
  constructor
  · intro hab
    by_contra h
    have hh := hinc (s-1) (r-1) (by omega) (by omega) (by omega)
    rw [hr.2.1, hs.2.1] at hh
    omega
  · intro hrs
    by_cases he : r=s
    · have hh := hr.2.1; rw [he, hs.2.1] at hh; omega
    · have hh := hinc (r-1) (s-1) (by omega) (by omega) (by omega)
      rw [hr.2.1, hs.2.1] at hh
      omega

theorem rank_exists {vals : List Int} {uniq v : Int} (hinc : StrictIncPrefix vals uniq)
    (hmem : MemberPrefix vals uniq v) : ∃ r, RankResult vals uniq v r := by
  obtain ⟨q, hq, he⟩ := hmem
  refine ⟨q+1, ⟨by omega, by omega⟩, ?_, ?_⟩
  · have hh : q+1-1=q := by omega
    simpa only [hh] using he
  · intro p hp
    rw [←he]
    exact hinc p q hp.1 (by omega) hq.2

end CF09P089
