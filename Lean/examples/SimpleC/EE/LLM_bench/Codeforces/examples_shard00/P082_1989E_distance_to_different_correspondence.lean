import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_runs_observation
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_realize
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_injectivity
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_partition

namespace CF00P082
open AUXLib
noncomputable section
open Classical

theorem distance_unique {a b c : List Int} (hb : DistanceArray a b) (hc : DistanceArray a c) : b=c := by
  apply (ListLib.list_eq_ext b c 0).mpr
  refine ⟨hb.1.trans hc.1.symm, ?_⟩
  intro q hq
  have hi : 0 ≤ q ∧ q < Zlength a := by rw [←hb.1]; exact hq
  exact minimum_value_unique (hb.2 q hi) (hc.2 q hi)

theorem realize_distance {k : Int} {parts : List Int} (hk : 2 ≤ k)
    (hp : Forall (fun z => 1 ≤ z) parts) (hc : k ≤ Zlength parts) :
    DistanceArray (RealizeProfile k parts) (ProfileObservation parts) := by
  let runs := ProfileRuns k 0 parts
  have hconst : ∀ r ∈ runs, ConstantRun r := profile_runs_constant hp
  have hsep : SeparatedRuns runs := profile_runs_separated hk hp
  have hlen : 2 ≤ Zlength runs := by rw [profile_runs_count]; omega
  have hvalid : BlocksValid (RealizeProfile k parts) 0 runs := by
    have hh := runs_blocks_valid [] runs hconst hsep
      (by cases runs <;> first | trivial | exact Or.inl rfl)
    simpa only [List.nil_append, Zlength_nil] using hh
  have he : RunsObservation (Zlength (RealizeProfile k parts)) 0 runs = ProfileObservation parts := by
    rw [runs_profile_observation (a:=RealizeProfile k parts) rfl hconst hlen, profile_runs_lengths hp]
  rw [←he]
  refine ⟨runs_observation_length _ _ _, ?_⟩
  intro q hq
  have hh := runs_observation_minimum (offset:=0) (by omega) (by rw [zero_add]; rfl) hconst hvalid (Or.inr hlen) q hq
  simpa only [add_zero] using hh

theorem distance_output_bounds {n : Int} {a b : List Int} (hlen : Zlength a=n) (hd : DistanceArray a b) :
    Zlength b=n ∧ Forall (fun d => 0 ≤ d ∧ d < n) b := by
  refine ⟨hd.1.trans hlen, Forall.iff_forall_mem.mpr ?_⟩
  intro x hx
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hx
  have hq : 0 ≤ (i : Int) ∧ (i : Int) < Zlength a := by
    have hh := hd.1
    change (b.length : Int) = (a.length : Int) at hh
    change 0 ≤ (i : Int) ∧ (i : Int) < (a.length : Int)
    omega
  have hv := distance_entry_bounds hd hq
  have hread : Znth (i : Int) b 0 = x := by
    simp only [Znth, Int.toNat_natCast, List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact he
  rw [hread, hlen] at hv
  exact ⟨le_of_lt hv.1, hv.2⟩

def OutputCarrier (n k : Int) (b : List Int) : Prop :=
  (Zlength b=n ∧ Forall (fun d => 0 ≤ d ∧ d < n) b) ∧
    ∃ a, Zlength a=n ∧ UsesEveryValue k a ∧ DistanceArray a b

theorem output_iff_profile {n k : Int} {b : List Int} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    OutputCarrier n k b ↔ ∃ parts, P082CanonicalProfile n k parts ∧ ProfileObservation parts=b := by
  constructor
  · rintro ⟨_, a, hlen, huse, hd⟩
    let parts := RunLengths (ComputeRuns a)
    have hcount := uses_every_run_count (by omega) huse
    have hcomputed := computed_distance_array (le_trans hk hcount)
    have he := distance_unique hcomputed hd
    refine ⟨NormalizeProfile parts, computed_canonical_profile (by omega) (by omega) hlen huse, ?_⟩
    rw [profile_observation_normalize]
    exact he
  · rintro ⟨parts, hp, rfl⟩
    have hpos : Forall (fun z => 1 ≤ z) parts := Forall.iff_forall_mem.mpr
      (fun z hz => (Forall.iff_forall_mem.mp hp.2.2.1 z hz).1)
    have hlen : Zlength (RealizeProfile k parts)=n := (realize_length hpos).trans hp.1
    have hd := realize_distance hk hpos hp.2.1
    exact ⟨distance_output_bounds hlen hd, RealizeProfile k parts, hlen,
      realize_uses_every_value (by omega) hpos hp.2.1, hd⟩

theorem spec_canonical_answer {n k : Int} (hn : 2 ≤ n) (hk : 2 ≤ k) : Spec n k (P082CanonicalAnswer n k) := by
  have he : {b | OutputCarrier n k b} =
      ((CanonicalProfiles n k).image ProfileObservation : Set (List Int)) := by
    ext b
    rw [Set.mem_setOf_eq, output_iff_profile hn hk]
    simp only [Finset.mem_coe, Finset.mem_image, mem_profiles hn hk]
  have hinj : Set.InjOn ProfileObservation (↑(CanonicalProfiles n k) : Set (List Int)) := by
    intro xs hx ys hy heq
    exact profile_observation_injective hk ((mem_profiles hn hk).mp hx) ((mem_profiles hn hk).mp hy) heq
  have hcard := Finset.card_image_of_injOn hinj
  change P082CanonicalAnswer n k = (Set.ncard {b | OutputCarrier n k b} : Int) % 998244353
  rw [he, Set.ncard_coe_finset, hcard]
  exact (card_profiles_answer hk).symm

end
end CF00P082
