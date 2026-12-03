import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_delimiters

namespace CF00P082
open AUXLib

theorem profile_tail_canonical {n k x : Int} {xs : List Int}
    (h : P082CanonicalProfile n k (x::xs)) :
    Forall (fun z => 1 ≤ z) xs ∧ CanonicalTail xs := by
  refine ⟨Forall.iff_forall_mem.mpr ?_, ?_⟩
  · intro z hz
    exact (Forall.iff_forall_mem.mp h.2.2.1 z (List.mem_cons_of_mem _ hz)).1
  · intro q hq
    have hh := h.2.2.2 (q+1) (by rw [Zlength_cons]; omega)
    rw [Znth_cons _ _ _ _ (by omega)] at hh
    have he : q+1-1=q := by omega
    simpa only [he] using hh

theorem length_two_decompose {xs : List Int} (h : 2 ≤ Zlength xs) :
    ∃ x y ys, xs=x::y::ys := by
  cases xs with
  | nil => change 2 ≤ (0 : Int) at h; omega
  | cons x xs =>
    cases xs with
    | nil => change 2 ≤ (1 : Int) at h; omega
    | cons y ys => exact ⟨x, y, ys, rfl⟩

theorem profile_first_entry {x y : Int} {xs : List Int} (hx : 1 ≤ x) :
    Znth 0 (ProfileObservation (x::y::xs)) 0 = x := by
  change Znth 0 (DecreasingObservation x ++ ObservationTail (y::xs)) 0 = x
  rw [app_read_left (by rw [decreasing_length (by omega)]; omega), decreasing_read (by omega), sub_zero]

theorem profile_observation_injective {n k : Int} {xs ys : List Int} (hk : 2 ≤ k)
    (hx : P082CanonicalProfile n k xs) (hy : P082CanonicalProfile n k ys)
    (he : ProfileObservation xs = ProfileObservation ys) : xs=ys := by
  obtain ⟨x, a, aa, rfl⟩ := length_two_decompose (le_trans hk hx.2.1)
  obtain ⟨y, b, bb, rfl⟩ := length_two_decompose (le_trans hk hy.2.1)
  have hxp := (Forall.iff_forall_mem.mp hx.2.2.1 x List.mem_cons_self).1
  have hyp := (Forall.iff_forall_mem.mp hy.2.2.1 y List.mem_cons_self).1
  have hfirst := congrArg (fun t => Znth 0 t 0) he
  dsimp only at hfirst
  rw [profile_first_entry hxp, profile_first_entry hyp] at hfirst
  subst y
  have htail : ObservationTail (a::aa) = ObservationTail (b::bb) := List.append_cancel_left he
  have hxc := profile_tail_canonical hx
  have hyc := profile_tail_canonical hy
  have heq := observation_tail_injective hxc.1 hyc.1 hxc.2 hyc.2 htail
  exact congrArg (x::·) heq

end CF00P082
