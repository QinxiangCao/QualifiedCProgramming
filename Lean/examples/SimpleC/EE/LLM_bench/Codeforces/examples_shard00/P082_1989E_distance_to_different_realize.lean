import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_runs
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_run_lengths

namespace CF00P082
open AUXLib

def ProfileLabel (k i : Int) : Int := i%k+1
def ProfileRuns (k start : Int) : List Int → List (List Int)
  | [] => []
  | x::xs => List.replicate x.toNat (ProfileLabel k start) :: ProfileRuns k (start+1) xs
def RealizeProfile (k : Int) (parts : List Int) : List Int := (ProfileRuns k 0 parts).flatten

theorem label_bounds {k i : Int} (hk : 1 ≤ k) : 1 ≤ ProfileLabel k i ∧ ProfileLabel k i ≤ k := by
  have hl := Int.emod_nonneg i (show k ≠ 0 by omega)
  have hu := Int.emod_lt_of_pos i (show 0 < k by omega)
  unfold ProfileLabel
  omega

theorem label_next_ne {k i : Int} (hk : 2 ≤ k) : ProfileLabel k i ≠ ProfileLabel k (i+1) := by
  have hl := Int.emod_nonneg i (show k ≠ 0 by omega)
  have hu := Int.emod_lt_of_pos i (show 0 < k by omega)
  unfold ProfileLabel
  rw [Int.add_emod, Int.emod_eq_of_lt (show 0 ≤ (1 : Int) by omega) (show (1 : Int) < k by omega)]
  by_cases hh : i%k+1 < k
  · rw [Int.emod_eq_of_lt (by omega) hh]; omega
  · have he : i%k+1=k := by omega
    rw [he, Int.emod_self]
    omega

theorem positive_tail {x : Int} {xs : List Int} (h : Forall (fun z => 1 ≤ z) (x::xs)) :
    Forall (fun z => 1 ≤ z) xs := Forall.iff_forall_mem.mpr
      (fun z hz => Forall.iff_forall_mem.mp h z (List.mem_cons_of_mem _ hz))

theorem replicate_head {len v : Int} (hl : 1 ≤ len) : (List.replicate len.toNat v).headD 0 = v := by
  have hn : ∃ n : Nat, len.toNat=n+1 := ⟨len.toNat-1, by omega⟩
  obtain ⟨n, he⟩ := hn
  rw [he, List.replicate_succ]
  rfl

theorem replicate_constant {len v : Int} (hl : 1 ≤ len) : ConstantRun (List.replicate len.toNat v) := by
  refine ⟨v, ?_, ?_⟩
  · intro he
    have hh := congrArg List.length he
    simp only [List.length_replicate, List.length_nil] at hh
    omega
  · intro z hz
    exact (List.mem_replicate.mp hz).2

theorem profile_runs_constant {k start : Int} {parts : List Int} (hp : Forall (fun z => 1 ≤ z) parts) :
    ∀ run ∈ ProfileRuns k start parts, ConstantRun run := by
  induction parts generalizing start with
  | nil => intro run hr; exact False.elim (List.not_mem_nil hr)
  | cons x xs ih =>
    intro run hr
    rcases List.mem_cons.mp hr with he | he
    · subst run
      exact replicate_constant (Forall.iff_forall_mem.mp hp x List.mem_cons_self)
    · exact ih (positive_tail hp) run he

theorem profile_runs_lengths {k start : Int} {parts : List Int} (hp : Forall (fun z => 1 ≤ z) parts) :
    RunLengths (ProfileRuns k start parts) = parts := by
  induction parts generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have hx := Forall.iff_forall_mem.mp hp x List.mem_cons_self
    change Zlength (List.replicate x.toNat (ProfileLabel k start)) :: RunLengths (ProfileRuns k (start+1) xs) = x::xs
    rw [ih (positive_tail hp)]
    congr 1
    simp only [Zlength, Int.ofNat_eq_coe, List.length_replicate, Int.toNat_of_nonneg (by omega : 0 ≤ x)]

theorem profile_runs_count (k start : Int) (parts : List Int) : Zlength (ProfileRuns k start parts) = Zlength parts := by
  induction parts generalizing start with
  | nil => rfl
  | cons x xs ih =>
    change Zlength (List.replicate x.toNat (ProfileLabel k start)::ProfileRuns k (start+1) xs) = Zlength (x::xs)
    rw [Zlength_cons, Zlength_cons, ih]

theorem profile_runs_separated {k start : Int} {parts : List Int} (hk : 2 ≤ k)
    (hp : Forall (fun z => 1 ≤ z) parts) : SeparatedRuns (ProfileRuns k start parts) := by
  induction parts generalizing start with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      have hx := Forall.iff_forall_mem.mp hp x List.mem_cons_self
      have hy := Forall.iff_forall_mem.mp hp y (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨?_, ih (positive_tail hp)⟩
      rw [replicate_head hx, replicate_head hy]
      exact label_next_ne hk

theorem realize_bounds {k start : Int} {parts : List Int} (hk : 1 ≤ k) :
    Forall (fun x => 1 ≤ x ∧ x ≤ k) (ProfileRuns k start parts).flatten := by
  induction parts generalizing start with
  | nil => exact Forall.iff_forall_mem.mpr (fun x hx => False.elim (List.not_mem_nil hx))
  | cons x xs ih =>
    apply Forall.iff_forall_mem.mpr
    intro y hy
    change y ∈ List.replicate x.toNat (ProfileLabel k start) ++ (ProfileRuns k (start+1) xs).flatten at hy
    rcases List.mem_append.mp hy with hy | hy
    · have he := (List.mem_replicate.mp hy).2
      rw [he]; exact label_bounds hk
    · exact Forall.iff_forall_mem.mp (ih (start:=start+1)) y hy

theorem realize_contains_label {k start r : Int} {parts : List Int}
    (hp : Forall (fun z => 1 ≤ z) parts) (hr : 0 ≤ r ∧ r < Zlength parts) :
    ProfileLabel k (start+r) ∈ (ProfileRuns k start parts).flatten := by
  induction parts generalizing start r with
  | nil => change 0 ≤ r ∧ r < 0 at hr; omega
  | cons x xs ih =>
    have hx := Forall.iff_forall_mem.mp hp x List.mem_cons_self
    change ProfileLabel k (start+r) ∈ List.replicate x.toNat (ProfileLabel k start) ++ (ProfileRuns k (start+1) xs).flatten
    by_cases he : r=0
    · apply List.mem_append_left
      apply List.mem_replicate.mpr
      exact ⟨by omega, by rw [he, add_zero]⟩
    · apply List.mem_append_right
      have ht := ih (start:=start+1) (r:=r-1) (positive_tail hp) (by rw [Zlength_cons] at hr; omega)
      have hidx : start+1+(r-1)=start+r := by omega
      simpa only [hidx] using ht

theorem realize_uses_every_value {k : Int} {parts : List Int} (hk : 1 ≤ k)
    (hp : Forall (fun z => 1 ≤ z) parts) (hc : k ≤ Zlength parts) :
    UsesEveryValue k (RealizeProfile k parts) := by
  refine ⟨realize_bounds hk, ?_⟩
  intro x hx
  have hh := realize_contains_label (k:=k) (start:=0) (r:=x-1) hp (by omega)
  unfold ProfileLabel at hh
  rw [zero_add, Int.emod_eq_of_lt (by omega) (by omega)] at hh
  have he : x-1+1=x := by omega
  simpa only [he] using hh

theorem realize_length {k : Int} {parts : List Int} (hp : Forall (fun z => 1 ≤ z) parts) :
    Zlength (RealizeProfile k parts) = parts.foldr (·+·) 0 := by
  rw [RealizeProfile, ←run_lengths_sum, profile_runs_lengths hp]

end CF00P082
