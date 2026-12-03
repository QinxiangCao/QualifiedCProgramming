import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_core
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_count_base
import Mathlib.Data.Finset.Union

namespace CF00P082
open AUXLib
noncomputable section
open Classical

def CoreFinset (size runs : Int) : Finset (List Int) := (core_finite size runs).toFinset

theorem mem_core_finset {size runs : Int} {parts : List Int} :
    parts ∈ CoreFinset size runs ↔ P082CoreComposition size runs parts := by
  exact Set.Finite.mem_toFinset (core_finite size runs)

theorem card_core_finset (size runs : Int) : (CoreFinset size runs).card = (P082ExactCoreCount size runs).toNat := by
  unfold CoreFinset P082ExactCoreCount
  rw [Set.ncard_eq_toFinset_card _ (core_finite size runs)]
  rfl

def ExtensionFinset (size runs : Int) : Finset (List Int) :=
  (Finset.Icc 0 (size-1)).biUnion (fun total =>
    (CoreFinset total (runs-1)).image (fun pre => pre ++ [size-total]))

def ForbiddenFinset (size runs : Int) : Finset (List Int) :=
  (CoreFinset (size-2) (runs-1)).image (fun pre => pre ++ [2])

theorem core_size_ge_runs {size runs : Int} {parts : List Int}
    (h : P082CoreComposition size runs parts) : runs ≤ size := by
  have hp : Forall (fun x => 1 ≤ x) parts := Forall.iff_forall_mem.mpr
    (fun x hx => (Forall.iff_forall_mem.mp h.1.2 x hx).1)
  have hb := (positive_fold_bounds hp).1
  rw [h.1.1, h.2.1] at hb
  exact hb

theorem mem_extension {size runs : Int} {parts : List Int} :
    parts ∈ ExtensionFinset size runs ↔
      ∃ total : Int, (0 ≤ total ∧ total ≤ size-1) ∧
        ∃ pre : List Int, P082CoreComposition total (runs-1) pre ∧ parts = pre ++ [size-total] := by
  simp only [ExtensionFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, mem_core_finset]
  constructor
  · rintro ⟨total, ht, pre, hp, he⟩
    exact ⟨total, ht, pre, hp, he.symm⟩
  · rintro ⟨total, ht, pre, hp, he⟩
    exact ⟨total, ht, pre, hp, he.symm⟩

theorem extension_partition {size runs : Int} (hr : 2 ≤ runs) :
    ExtensionFinset size runs = CoreFinset size runs ∪ ForbiddenFinset size runs := by
  ext parts
  rw [mem_extension, Finset.mem_union, mem_core_finset]
  constructor
  · rintro ⟨total, ht, pre, hp, rfl⟩
    by_cases he : size-total = 2
    · right
      have ht' : total = size-2 := by omega
      apply Finset.mem_image.mpr
      refine ⟨pre, mem_core_finset.mpr ?_, ?_⟩
      · simpa only [ht'] using hp
      · rw [he]
    · left
      apply (core_snoc_iff hr).mpr
      refine ⟨pre, size-total, rfl, ?_, by omega, he⟩
      simpa only [sub_sub_cancel] using hp
  · rintro (h | h)
    · rcases (core_snoc_iff hr).mp h with ⟨pre, x, rfl, hp, hx, _⟩
      have hb := core_size_ge_runs hp
      refine ⟨size-x, ⟨by omega, by omega⟩, pre, hp, ?_⟩
      rw [sub_sub_cancel]
    · rcases Finset.mem_image.mp h with ⟨pre, hp, rfl⟩
      have hc := mem_core_finset.mp hp
      have hb := core_size_ge_runs hc
      refine ⟨size-2, ⟨by omega, by omega⟩, pre, hc, ?_⟩
      rw [sub_sub_cancel]

theorem extension_disjoint {size runs : Int} (hr : 2 ≤ runs) :
    Disjoint (CoreFinset size runs) (ForbiddenFinset size runs) := by
  apply Finset.disjoint_left.mpr
  intro parts hc hf
  have h := mem_core_finset.mp hc
  rcases Finset.mem_image.mp hf with ⟨pre, hp, rfl⟩
  have hl := (mem_core_finset.mp hp).1.1
  have hn := h.2.2 (runs-1) (by omega)
  rw [app_Znth2 0 pre [2] (runs-1) (by omega)] at hn
  have he : runs-1-Zlength pre = 0 := by omega
  rw [he, Znth0_cons] at hn
  exact hn rfl

end
end CF00P082
