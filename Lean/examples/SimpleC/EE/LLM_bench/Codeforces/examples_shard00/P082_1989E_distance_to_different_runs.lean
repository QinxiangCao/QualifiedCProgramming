import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_core

namespace CF00P082
open AUXLib

def ComputeRuns : List Int → List (List Int)
  | [] => []
  | x::xs => match ComputeRuns xs with
    | [] => [[x]]
    | []::rest => [x]::[]::rest
    | (y::ys)::rest => if x=y then (x::y::ys)::rest else [x]::(y::ys)::rest

def ConstantRun (xs : List Int) : Prop := ∃ x, xs ≠ [] ∧ ∀ y ∈ xs, y=x
def SeparatedRuns : List (List Int) → Prop
  | [] => True
  | xs::rest => match rest with
    | [] => True
    | ys::_ => xs.headD 0 ≠ ys.headD 0 ∧ SeparatedRuns rest

theorem singleton_constant (x : Int) : ConstantRun [x] := by
  exact ⟨x, by simp only [ne_eq, List.cons_ne_self, not_false_eq_true], fun y hy => List.mem_singleton.mp hy⟩

theorem compute_runs_constant (a : List Int) : ∀ run ∈ ComputeRuns a, ConstantRun run := by
  induction a with
  | nil => intro run hr; exact False.elim (List.not_mem_nil hr)
  | cons x xs ih =>
    intro run hr
    cases he : ComputeRuns xs with
    | nil =>
      simp only [ComputeRuns, he, List.mem_singleton] at hr
      subst run
      exact singleton_constant x
    | cons first rest =>
      have hf := ih first (by rw [he]; exact List.mem_cons_self)
      cases first with
      | nil => exact False.elim (hf.choose_spec.1 rfl)
      | cons y ys =>
        simp only [ComputeRuns, he] at hr
        by_cases hxy : x=y
        · rw [if_pos hxy] at hr
          rcases List.mem_cons.mp hr with hr | hr
          · subst run
            obtain ⟨v, _, hv⟩ := hf
            have hyv := hv y List.mem_cons_self
            refine ⟨v, by simp only [List.cons_ne_nil, ne_eq, not_false_eq_true], ?_⟩
            intro z hz
            rcases List.mem_cons.mp hz with hz | hz
            · omega
            · exact hv z hz
          · exact ih run (by rw [he]; exact List.mem_cons_of_mem _ hr)
        · rw [if_neg hxy] at hr
          rcases List.mem_cons.mp hr with hr | hr
          · subst run; exact singleton_constant x
          · exact ih run (by rw [he]; exact hr)

theorem compute_runs_nonempty {a run : List Int} (h : run ∈ ComputeRuns a) : run ≠ [] :=
  (compute_runs_constant a run h).choose_spec.1

theorem compute_runs_flatten (a : List Int) : (ComputeRuns a).flatten = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    cases he : ComputeRuns xs with
    | nil =>
      rw [he] at ih
      change [] = xs at ih
      subst xs
      rfl
    | cons first rest =>
      have hf := compute_runs_nonempty (a:=xs) (run:=first) (by rw [he]; exact List.mem_cons_self)
      cases first with
      | nil => exact False.elim (hf rfl)
      | cons y ys =>
        rw [he] at ih
        simp only [List.flatten_cons] at ih
        simp only [ComputeRuns, he]
        split <;> simp only [List.flatten_cons, List.cons_append, List.nil_append]
        · exact congrArg (x::·) ih
        · exact congrArg (x::·) ih

theorem compute_runs_separated (a : List Int) : SeparatedRuns (ComputeRuns a) := by
  induction a with
  | nil => trivial
  | cons x xs ih =>
    cases he : ComputeRuns xs with
    | nil => simp only [ComputeRuns, he, SeparatedRuns]
    | cons first rest =>
      have hf := compute_runs_nonempty (a:=xs) (run:=first) (by rw [he]; exact List.mem_cons_self)
      cases first with
      | nil => exact False.elim (hf rfl)
      | cons y ys =>
        rw [he] at ih
        simp only [ComputeRuns, he]
        by_cases hxy : x=y
        · rw [if_pos hxy]
          cases rest with
          | nil => trivial
          | cons next tail => simpa only [SeparatedRuns, List.headD_cons, hxy] using ih
        · rw [if_neg hxy]
          exact ⟨hxy, ih⟩

theorem compute_runs_nil_iff {a : List Int} : ComputeRuns a = [] ↔ a = [] := by
  constructor
  · intro he
    have hh := compute_runs_flatten a
    rw [he] at hh
    exact hh.symm
  · rintro rfl; rfl

end CF00P082
