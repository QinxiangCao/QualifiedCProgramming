import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_runs
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_normalize

namespace CF00P082
open AUXLib
open Classical

def RunLengths (runs : List (List Int)) : List Int := runs.map Zlength
def RunHeads (runs : List (List Int)) : List Int := runs.map (fun xs => xs.headD 0)

theorem run_lengths_sum (runs : List (List Int)) :
    (RunLengths runs).foldr (·+·) 0 = Zlength runs.flatten := by
  induction runs with
  | nil => rfl
  | cons xs runs ih =>
    change Zlength xs + (RunLengths runs).foldr (·+·) 0 = Zlength (xs++runs.flatten)
    rw [Zlength_app, ih]

theorem run_lengths_length (runs : List (List Int)) : Zlength (RunLengths runs) = Zlength runs := by
  simp only [RunLengths, Zlength, List.length_map]

theorem constant_run_head {xs : List Int} (h : ConstantRun xs) {x : Int} (hx : x ∈ xs) :
    xs.headD 0 = x := by
  obtain ⟨v, hne, hv⟩ := h
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons y ys =>
    change y=x
    exact (hv y List.mem_cons_self).trans (hv x hx).symm

theorem value_in_run_heads {a : List Int} {x : Int} (hx : x ∈ a) : x ∈ RunHeads (ComputeRuns a) := by
  rw [←compute_runs_flatten a] at hx
  obtain ⟨xs, hxs, hx⟩ := List.mem_flatten.mp hx
  exact List.mem_map.mpr ⟨xs, hxs, constant_run_head (compute_runs_constant a xs hxs) hx⟩

theorem uses_every_run_count {k : Int} {a : List Int} (hk : 1 ≤ k) (h : UsesEveryValue k a) :
    k ≤ Zlength (ComputeRuns a) := by
  have hs : Finset.Icc 1 k ⊆ (RunHeads (ComputeRuns a)).toFinset := by
    intro x hx
    apply List.mem_toFinset.mpr
    exact value_in_run_heads (h.2 x (Finset.mem_Icc.mp hx))
  have hcard := Finset.card_le_card hs
  have hlen := List.toFinset_card_le (RunHeads (ComputeRuns a))
  rw [Int.card_Icc] at hcard
  simp only [RunHeads, List.length_map] at hlen hcard
  change k ≤ ((ComputeRuns a).length : Int)
  omega

theorem computed_lengths_bounds {a : List Int} :
    Forall (fun x => 1 ≤ x ∧ x ≤ Zlength a) (RunLengths (ComputeRuns a)) := by
  apply Forall.iff_forall_mem.mpr
  intro x hx
  obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hx
  have hne := compute_runs_nonempty hxs
  have hlo : 1 ≤ Zlength xs := by
    cases xs with
    | nil => exact False.elim (hne rfl)
    | cons y ys => rw [Zlength_cons]; have := Zlength_nonneg ys; omega
  have all_lengths : ∀ runs : List (List Int), ∀ t ∈ runs, t.length ≤ runs.flatten.length := by
    intro runs
    induction runs with
    | nil => intro t ht; exact False.elim (List.not_mem_nil ht)
    | cons u us ih =>
      intro t ht
      simp only [List.flatten_cons, List.length_append]
      rcases List.mem_cons.mp ht with he | he
      · subst t; omega
      · have hh := ih t he; omega
  have hhi := all_lengths (ComputeRuns a) xs hxs
  rw [compute_runs_flatten] at hhi
  exact ⟨hlo, by change (xs.length : Int) ≤ (a.length : Int); omega⟩

theorem computed_canonical_profile {n k : Int} {a : List Int} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hlen : Zlength a = n) (huse : UsesEveryValue k a) :
    P082CanonicalProfile n k (NormalizeProfile (RunLengths (ComputeRuns a))) := by
  apply normalize_profile_canonical hn
  · rw [run_lengths_sum, compute_runs_flatten, hlen]
  · rw [run_lengths_length]; exact uses_every_run_count hk huse
  · simpa only [hlen] using (computed_lengths_bounds (a:=a))

end CF00P082
