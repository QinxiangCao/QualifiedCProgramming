import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_block_geometry
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_run_lengths

namespace CF00P082
open AUXLib

theorem bounded_read_member {xs : List Int} {q : Int} (hq : 0 ≤ q ∧ q < Zlength xs) : Znth q xs 0 ∈ xs := by
  have hi : q.toNat < xs.length := by change 0 ≤ q ∧ q < (xs.length : Int) at hq; omega
  simp only [Znth, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem constant_read {xs : List Int} {q : Int} (h : ConstantRun xs) (hq : 0 ≤ q ∧ q < Zlength xs) :
    Znth q xs 0 = xs.headD 0 := (constant_run_head h (bounded_read_member hq)).symm

theorem nonempty_length {xs : List Int} (h : xs ≠ []) : 1 ≤ Zlength xs := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons x xs => rw [Zlength_cons]; have := Zlength_nonneg xs; omega

theorem middle_read {pre run suf : List Int} {q : Int}
    (hq : Zlength pre ≤ q ∧ q < Zlength pre + Zlength run) :
    Znth q ((pre++run)++suf) 0 = Znth (q-Zlength pre) run 0 := by
  rw [List.append_assoc, app_Znth2 0 pre (run++suf) q hq.1]
  exact app_read_left (by omega)

theorem concat_first {xs ys : List Int} (h : xs ≠ []) : (xs++ys).headD 0 = xs.headD 0 := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons x xs => rfl

theorem zero_read (xs : List Int) : Znth 0 xs 0 = xs.headD 0 := by cases xs <;> rfl

theorem maximal_from_run {pre run suf : List Int} (h : ConstantRun run)
    (hl : pre=[] ∨ Znth (Zlength pre-1) pre 0 ≠ run.headD 0)
    (hr : suf=[] ∨ suf.headD 0 ≠ run.headD 0) :
    MaximalSameBlock ((pre++run)++suf) (Zlength pre) (Zlength pre+Zlength run) (Zlength pre) := by
  have hn := nonempty_length h.choose_spec.1
  have hp := Zlength_nonneg pre
  have hs := Zlength_nonneg suf
  have he : Znth (Zlength pre) ((pre++run)++suf) 0 = run.headD 0 := by
    rw [middle_read (by omega)]
    exact constant_read h (by omega)
  refine ⟨⟨hp, le_refl _⟩, ⟨by omega, ?_⟩, ?_, ?_, ?_⟩
  · rw [Zlength_app, Zlength_app]; omega
  · intro q hq
    rw [middle_read hq, he]
    exact constant_read h (by omega)
  · rcases hl with hl | hl
    · left; rw [hl, Zlength_nil]
    · by_cases hpre : pre=[]
      · left; rw [hpre, Zlength_nil]
      · right
        have hplen := nonempty_length hpre
        rw [he, List.append_assoc, app_read_left (by omega)]
        exact hl

  · rcases hr with hr | hr
    · left; rw [hr, Zlength_app, Zlength_app, Zlength_nil, add_zero]
    · right
      have hi : Zlength pre + Zlength run = Zlength (pre++run) := (Zlength_app pre run).symm
      rw [he, hi, app_Znth2 0 (pre++run) suf (Zlength (pre++run)) (le_refl _), sub_self, zero_read]
      exact hr

def BlocksValid (a : List Int) (offset : Int) : List (List Int) → Prop
  | [] => True
  | run::rest => MaximalSameBlock a offset (offset+Zlength run) offset ∧
      BlocksValid a (offset+Zlength run) rest
def LeftBoundary (pre : List Int) : List (List Int) → Prop
  | [] => True
  | run::_ => pre=[] ∨ Znth (Zlength pre-1) pre 0 ≠ run.headD 0

theorem runs_blocks_valid (pre : List Int) (runs : List (List Int))
    (hc : ∀ run ∈ runs, ConstantRun run) (hs : SeparatedRuns runs) (hl : LeftBoundary pre runs) :
    BlocksValid (pre++runs.flatten) (Zlength pre) runs := by
  induction runs generalizing pre with
  | nil => trivial
  | cons run rest ih =>
    have hrun := hc run List.mem_cons_self
    have hne := hrun.choose_spec.1
    have hn := nonempty_length hne
    have hrest : ∀ t ∈ rest, ConstantRun t := fun t ht => hc t (List.mem_cons_of_mem _ ht)
    have hright : rest.flatten=[] ∨ rest.flatten.headD 0 ≠ run.headD 0 := by
      cases rest with
      | nil => exact Or.inl rfl
      | cons next tail =>
        right
        have hnex := (hrest next List.mem_cons_self).choose_spec.1
        change (next++tail.flatten).headD 0 ≠ run.headD 0
        rw [concat_first hnex]
        exact Ne.symm hs.1
    have hb := maximal_from_run hrun hl hright
    have hsep : SeparatedRuns rest := by cases rest <;> first | trivial | exact hs.2
    have hleft : LeftBoundary (pre++run) rest := by
      cases rest with
      | nil => trivial
      | cons next tail =>
        right
        rw [Zlength_app, app_Znth2 0 pre run (Zlength pre+Zlength run-1) (by omega)]
        rw [constant_read hrun (by omega)]
        exact hs.1
    have ht := ih (pre++run) hrest hsep hleft
    change MaximalSameBlock (pre++(run++rest.flatten)) (Zlength pre) (Zlength pre+Zlength run) (Zlength pre) ∧
      BlocksValid (pre++(run++rest.flatten)) (Zlength pre+Zlength run) rest
    exact ⟨by simpa only [List.append_assoc] using hb,
      by simpa only [List.append_assoc, Zlength_app] using ht⟩

theorem computed_blocks_valid (a : List Int) : BlocksValid a 0 (ComputeRuns a) := by
  have h := runs_blocks_valid [] (ComputeRuns a) (compute_runs_constant a) (compute_runs_separated a)
    (by cases ComputeRuns a <;> first | trivial | exact Or.inl rfl)
  simpa only [List.nil_append, compute_runs_flatten, Zlength_nil] using h

end CF00P082
