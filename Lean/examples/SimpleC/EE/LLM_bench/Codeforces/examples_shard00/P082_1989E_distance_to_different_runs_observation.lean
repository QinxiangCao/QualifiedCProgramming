import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_run_blocks
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_observation

namespace CF00P082
open AUXLib MaxMinLib

def BlockObservation (n lo hi : Int) : List Int :=
  if lo=0 then DecreasingObservation (hi-lo)
  else if hi=n then IncreasingObservation (hi-lo) else InternalObservation (hi-lo)
def RunsObservation (n offset : Int) : List (List Int) → List Int
  | [] => []
  | run::rest => BlockObservation n offset (offset+Zlength run) ++
      RunsObservation n (offset+Zlength run) rest

theorem block_observation_length {n lo hi : Int} (h : lo ≤ hi) :
    Zlength (BlockObservation n lo hi) = hi-lo := by
  unfold BlockObservation
  split
  · exact decreasing_length (by omega)
  · split
    · exact increasing_length (by omega)
    · exact internal_length (by omega)

theorem block_observation_read {n lo hi q : Int} (hq : lo ≤ q ∧ q < hi) :
    Znth (q-lo) (BlockObservation n lo hi) 0 = BlockValue n lo hi q := by
  unfold BlockObservation BlockValue
  split
  · rename_i he
    rw [decreasing_read (by omega)]
    omega
  · split
    · rw [increasing_read (by omega)]
    · rw [internal_read (by omega)]
      congr 1 <;> omega

theorem runs_observation_length (n offset : Int) (runs : List (List Int)) :
    Zlength (RunsObservation n offset runs) = Zlength runs.flatten := by
  induction runs generalizing offset with
  | nil => rfl
  | cons run rest ih =>
    change Zlength (BlockObservation n offset (offset+Zlength run) ++ RunsObservation n (offset+Zlength run) rest) =
      Zlength (run++rest.flatten)
    have hn := Zlength_nonneg run
    rw [Zlength_app, block_observation_length (by omega), ih, Zlength_app]
    omega

theorem nonempty_flatten_length {runs : List (List Int)} (hne : runs ≠ [])
    (hc : ∀ r ∈ runs, ConstantRun r) : 1 ≤ Zlength runs.flatten := by
  cases runs with
  | nil => exact False.elim (hne rfl)
  | cons run rest =>
    have hn := nonempty_length (hc run List.mem_cons_self).choose_spec.1
    have ht := Zlength_nonneg rest.flatten
    change 1 ≤ Zlength (run++rest.flatten)
    rw [Zlength_app]; omega

theorem runs_observation_minimum {a : List Int} {runs : List (List Int)} {offset : Int}
    (hoff : 0 ≤ offset) (hlen : Zlength a = offset+Zlength runs.flatten)
    (hc : ∀ r ∈ runs, ConstantRun r) (hv : BlocksValid a offset runs)
    (houter : 0 < offset ∨ 2 ≤ Zlength runs) :
    ∀ q, 0 ≤ q ∧ q < Zlength runs.flatten →
      min_value_of_subset (· ≤ ·)
        (fun r : Int => (0 ≤ r ∧ r < Zlength a) ∧ Znth r a 0 ≠ Znth (q+offset) a 0)
        (fun r => |q+offset-r|) (Znth q (RunsObservation (Zlength a) offset runs) 0) := by
  induction runs generalizing offset with
  | nil => intro q hq; change 0 ≤ q ∧ q < 0 at hq; omega
  | cons run rest ih =>
    intro q hq
    have hn := nonempty_length (hc run List.mem_cons_self).choose_spec.1
    have hrest : ∀ r ∈ rest, ConstantRun r := fun r hr => hc r (List.mem_cons_of_mem _ hr)
    have hs := Zlength_nonneg rest.flatten
    have hlength : Zlength a = offset+Zlength run+Zlength rest.flatten := by
      simpa only [List.flatten_cons, Zlength_app, add_assoc] using hlen
    have hq' : 0 ≤ q ∧ q < Zlength run+Zlength rest.flatten := by
      simpa only [List.flatten_cons, Zlength_app] using hq
    by_cases hhead : q < Zlength run
    · change min_value_of_subset (· ≤ ·) _ _
        (Znth q (BlockObservation (Zlength a) offset (offset+Zlength run) ++ RunsObservation (Zlength a) (offset+Zlength run) rest) 0)
      rw [app_read_left (by rw [block_observation_length (by omega)]; omega)]
      have hread := block_observation_read (n:=Zlength a) (lo:=offset) (hi:=offset+Zlength run) (q:=q+offset) (by omega)
      have he : q+offset-offset=q := by omega
      rw [he] at hread
      rw [hread]
      apply block_value_minimum hv.1 (by omega)
      rcases houter with ho | ho
      · exact Or.inl ho
      · have hne : rest ≠ [] := by intro hh; rw [hh, Zlength_cons, Zlength_nil] at ho; omega
        have hh := nonempty_flatten_length hne hrest
        exact Or.inr (by omega)
    · have ht := ih (offset:=offset+Zlength run) (by omega) hlength hrest hv.2 (Or.inl (by omega))
        (q-Zlength run) (by omega)
      have he : q-Zlength run+(offset+Zlength run)=q+offset := by omega
      rw [he] at ht
      change min_value_of_subset (· ≤ ·) _ _
        (Znth q (BlockObservation (Zlength a) offset (offset+Zlength run) ++ RunsObservation (Zlength a) (offset+Zlength run) rest) 0)
      rw [app_Znth2 0 _ _ q (by rw [block_observation_length (by omega)]; omega), block_observation_length (by omega)]
      have hd : offset+Zlength run-offset=Zlength run := by omega
      rw [hd]
      exact ht

theorem runs_tail_observation {n offset : Int} {runs : List (List Int)}
    (hoff : 0 < offset) (hlen : n=offset+Zlength runs.flatten)
    (hc : ∀ r ∈ runs, ConstantRun r) :
    RunsObservation n offset runs = ObservationTail (RunLengths runs) := by
  induction runs generalizing offset with
  | nil => rfl
  | cons run rest ih =>
    have hn := nonempty_length (hc run List.mem_cons_self).choose_spec.1
    have hz : offset ≠ 0 := by omega
    have ht : ∀ r ∈ rest, ConstantRun r := fun r hr => hc r (List.mem_cons_of_mem _ hr)
    cases rest with
    | nil =>
      have he : offset+Zlength run=n := by simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using hlen.symm
      simp only [RunsObservation, BlockObservation, hz, he, ite_false, ite_true, List.append_nil, RunLengths, List.map_cons, List.map_nil, ObservationTail]
      congr 1; omega
    | cons next tail =>
      have hp := nonempty_flatten_length (runs:=next::tail) (by simp only [List.cons_ne_nil, ne_eq, not_false_eq_true]) ht
      have he : n=offset+Zlength run+Zlength (next::tail).flatten := by
        simpa only [List.flatten_cons, Zlength_app, add_assoc] using hlen
      have hne : offset+Zlength run ≠ n := by omega
      change BlockObservation n offset (offset+Zlength run) ++ RunsObservation n (offset+Zlength run) (next::tail) =
        InternalObservation (Zlength run) ++ ObservationTail (RunLengths (next::tail))
      rw [ih (by omega) he ht]
      unfold BlockObservation
      rw [if_neg hz, if_neg hne]
      have hd : offset+Zlength run-offset=Zlength run := by omega
      rw [hd]

theorem runs_profile_observation {a : List Int} {runs : List (List Int)}
    (hlen : runs.flatten=a) (hc : ∀ r ∈ runs, ConstantRun r) (hr : 2 ≤ Zlength runs) :
    RunsObservation (Zlength a) 0 runs = ProfileObservation (RunLengths runs) := by
  cases runs with
  | nil => change 2 ≤ (0 : Int) at hr; omega
  | cons run rest =>
    have hn := nonempty_length (hc run List.mem_cons_self).choose_spec.1
    have ht : ∀ r ∈ rest, ConstantRun r := fun r hx => hc r (List.mem_cons_of_mem _ hx)
    cases rest with
    | nil => change 2 ≤ (1 : Int) at hr; omega
    | cons next tail =>
      have he : Zlength a=Zlength run+Zlength (next::tail).flatten := by
        rw [←hlen, List.flatten_cons, Zlength_app]
      change BlockObservation (Zlength a) 0 (0+Zlength run) ++ RunsObservation (Zlength a) (0+Zlength run) (next::tail) =
        DecreasingObservation (Zlength run) ++ ObservationTail (RunLengths (next::tail))
      simp only [BlockObservation, ite_true, zero_add, sub_zero]
      rw [runs_tail_observation (by omega) he ht]

theorem computed_distance_array {a : List Int} (hr : 2 ≤ Zlength (ComputeRuns a)) :
    DistanceArray a (ProfileObservation (RunLengths (ComputeRuns a))) := by
  rw [←runs_profile_observation (compute_runs_flatten a) (compute_runs_constant a) hr]
  refine ⟨?_, ?_⟩
  · rw [runs_observation_length, compute_runs_flatten]
  · intro q hq
    have hh := runs_observation_minimum (offset:=0) (by omega)
      (by rw [zero_add, compute_runs_flatten]) (compute_runs_constant a) (computed_blocks_valid a) (Or.inr hr)
      q (by rw [compute_runs_flatten]; exact hq)
    simpa only [add_zero] using hh

end CF00P082
