import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_saturated

namespace CF00P082
open AUXLib
open scoped BigOperators
noncomputable section
open Classical

theorem core_profile {n k runs : Int} {parts : List Int} (hk : k ≤ runs)
    (h : P082CoreComposition n runs parts) : P082CanonicalProfile n k parts := by
  refine ⟨h.2.1, by rw [h.1.1]; exact hk, Forall.iff_forall_mem.mpr ?_, ?_⟩
  · intro x hx
    have hb := Forall.iff_forall_mem.mp h.1.2 x hx
    omega
  · intro q hq
    exact h.2.2 q (by rw [h.1.1] at hq; omega)

theorem core_two_profile {n k runs : Int} {parts : List Int} (hn : 2 ≤ n) (hk : k-1 ≤ runs)
    (h : P082CoreComposition (n-2) runs parts) : P082CanonicalProfile n k (parts++[2]) := by
  have hl : Zlength (parts++[2]) = runs+1 := by rw [Zlength_app, h.1.1]; rfl
  refine ⟨?_, by rw [hl]; omega, Forall.iff_forall_mem.mpr ?_, ?_⟩
  · rw [fold_add_append, h.2.1]; simp only [List.foldr_cons, List.foldr_nil, add_zero]; omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have hb := Forall.iff_forall_mem.mp h.1.2 x hx; omega
    · have he := List.mem_singleton.mp hx; omega
  · intro q hq
    rw [hl] at hq
    rw [app_read_left (by rw [h.1.1]; omega)]
    exact h.2.2 q (by omega)

theorem profile_core {n k : Int} {parts : List Int} (h : P082CanonicalProfile n k parts)
    (hlast : Znth (Zlength parts-1) parts 0 ≠ 2) :
    P082CoreComposition n (Zlength parts) parts := by
  refine ⟨⟨rfl, Forall.iff_forall_mem.mpr ?_⟩, h.1, ?_⟩
  · intro x hx; have hb := Forall.iff_forall_mem.mp h.2.2.1 x hx; omega
  · intro q hq
    by_cases he : q = Zlength parts-1
    · simpa only [he] using hlast
    · exact h.2.2.2 q (by omega)

theorem profile_two_core {n k : Int} {pre : List Int} (h : P082CanonicalProfile n k (pre++[2])) :
    P082CoreComposition (n-2) (Zlength pre) pre := by
  have hp : Forall (fun x => 1 ≤ x) pre := Forall.iff_forall_mem.mpr
    (fun x hx => (Forall.iff_forall_mem.mp h.2.2.1 x (List.mem_append_left _ hx)).1)
  have hb := positive_fold_bounds hp
  have hs : pre.foldr (·+·) 0 = n-2 := by
    have hh := h.1
    rw [fold_add_append] at hh
    simp only [List.foldr_cons, List.foldr_nil, add_zero] at hh
    omega
  refine ⟨⟨rfl, Forall.iff_forall_mem.mpr ?_⟩, hs, ?_⟩
  · intro x hx
    have hl := Forall.iff_forall_mem.mp hp x hx
    have hu := hb.2 x hx
    omega
  · intro q hq
    have ht := h.2.2.2 q (by rw [Zlength_app, Zlength_cons, Zlength_nil]; omega)
    rw [app_read_left (by omega)] at ht
    exact ht

theorem profile_partition {n k : Int} {parts : List Int} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    P082CanonicalProfile n k parts ↔
      (∃ r, (k ≤ r ∧ r ≤ n) ∧ P082CoreComposition n r parts) ∨
      (∃ r pre, (k-1 ≤ r ∧ r ≤ n-2) ∧ parts = pre++[2] ∧ P082CoreComposition (n-2) r pre) := by
  constructor
  · intro h
    have hne : parts ≠ [] := by intro he; have hl := h.2.1; rw [he, Zlength_nil] at hl; omega
    obtain ⟨pre, x, he⟩ : ∃ pre : List Int, ∃ x : Int, parts = pre++[x] :=
      ⟨parts.dropLast, parts.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    by_cases hx : x = 2
    · subst x
      have hh : P082CanonicalProfile n k (pre++[2]) := by simpa only [he] using h
      have hc := profile_two_core hh
      right
      refine ⟨Zlength pre, pre, ⟨?_, core_size_ge_runs hc⟩, he, hc⟩
      have hl := hh.2.1
      rw [Zlength_app, Zlength_cons, Zlength_nil] at hl
      omega
    · have hl : Znth (Zlength parts-1) parts 0 ≠ 2 := by
        rw [he, Zlength_app, Zlength_cons, Zlength_nil]
        have hi : Zlength pre + (0+1)-1 = Zlength pre := by omega
        rw [hi, app_Znth2 0 pre [x] (Zlength pre) (le_refl _), sub_self, Znth0_cons]
        exact hx
      have hc := profile_core h hl
      exact Or.inl ⟨Zlength parts, ⟨h.2.1, core_size_ge_runs hc⟩, hc⟩
  · rintro (⟨r, hr, h⟩ | ⟨r, pre, hr, rfl, h⟩)
    · exact core_profile hr.1 h
    · exact core_two_profile hn hr.1 h

def OrdinaryProfiles (n k : Int) : Finset (List Int) :=
  (Finset.Icc k n).biUnion (CoreFinset n)
def TerminalProfiles (n k : Int) : Finset (List Int) :=
  (OrdinaryProfiles (n-2) (k-1)).image (fun pre => pre++[2])
def CanonicalProfiles (n k : Int) : Finset (List Int) := OrdinaryProfiles n k ∪ TerminalProfiles n k

theorem mem_ordinary {n k : Int} {parts : List Int} :
    parts ∈ OrdinaryProfiles n k ↔ ∃ r, (k ≤ r ∧ r ≤ n) ∧ P082CoreComposition n r parts := by
  simp only [OrdinaryProfiles, Finset.mem_biUnion, Finset.mem_Icc, mem_core_finset]

theorem mem_profiles {n k : Int} {parts : List Int} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    parts ∈ CanonicalProfiles n k ↔ P082CanonicalProfile n k parts := by
  rw [profile_partition hn hk]
  simp only [CanonicalProfiles, Finset.mem_union, TerminalProfiles, Finset.mem_image, mem_ordinary]
  constructor
  · rintro (h | ⟨pre, ⟨r, hr, hc⟩, he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, pre, hr, he.symm, hc⟩
  · rintro (h | ⟨r, pre, hr, he, hc⟩)
    · exact Or.inl h
    · exact Or.inr ⟨pre, ⟨r, hr, hc⟩, he.symm⟩

theorem ordinary_disjoint (n k : Int) : (Finset.Icc k n : Finset Int).toSet.PairwiseDisjoint (CoreFinset n) := by
  intro r _ s _ hne
  apply Finset.disjoint_left.mpr
  intro parts hr hs
  have h1 := (mem_core_finset.mp hr).1.1
  have h2 := (mem_core_finset.mp hs).1.1
  exact hne (h1.symm.trans h2)

theorem card_ordinary (n k : Int) : ((OrdinaryProfiles n k).card : Int) = P082SaturatedCoreCount n k := by
  rw [OrdinaryProfiles, Finset.card_biUnion (ordinary_disjoint n k), Nat.cast_sum]
  unfold P082SaturatedCoreCount
  rw [sum_range_finset]
  apply Finset.sum_congr rfl
  intro r _
  exact int_card_core n r

theorem ordinary_terminal_disjoint {n k : Int} (hk : 2 ≤ k) :
    Disjoint (OrdinaryProfiles n k) (TerminalProfiles n k) := by
  apply Finset.disjoint_left.mpr
  intro parts ho ht
  obtain ⟨r, hr, hc⟩ := mem_ordinary.mp ho
  obtain ⟨pre, _, rfl⟩ := Finset.mem_image.mp ht
  have hl := hc.1.1
  rw [Zlength_app, Zlength_cons, Zlength_nil] at hl
  have hlast := hc.2.2 (Zlength pre) (by omega)
  rw [app_Znth2 0 pre [2] (Zlength pre) (le_refl _), sub_self, Znth0_cons] at hlast
  exact hlast rfl

theorem card_profiles {n k : Int} (hk : 2 ≤ k) :
    ((CanonicalProfiles n k).card : Int) =
      P082SaturatedCoreCount n k + P082SaturatedCoreCount (n-2) (k-1) := by
  rw [CanonicalProfiles, Finset.card_union_of_disjoint (ordinary_terminal_disjoint hk), Nat.cast_add]
  rw [card_ordinary]
  congr 1
  unfold TerminalProfiles
  rw [Finset.card_image_of_injective _ (List.append_left_injective [2]), card_ordinary]

theorem card_profiles_answer {n k : Int} (hk : 2 ≤ k) :
    P082Norm ((CanonicalProfiles n k).card : Int) = P082CanonicalAnswer n k := by
  rw [card_profiles hk]
  have hs := rectangle_split (size:=n-2) (threshold:=k-1) (cap:=n-2) (le_refl _)
  rw [rectangle_tail (le_refl _)] at hs
  have he : k-1+1 = k := by omega
  rw [he] at hs
  rw [hs]
  unfold P082CanonicalAnswer
  rw [add_assoc]

end
end CF00P082
