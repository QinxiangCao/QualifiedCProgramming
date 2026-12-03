import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_scans

namespace CF00P089
open AUXLib
noncomputable section

theorem sum_list_sum (xs : List Int) : ListLib.sum xs=xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x+ListLib.sum xs=(x::xs).sum
    rw [List.sum_cons,ih]

theorem prefix_snoc {xs : List Int} {i : Int} (hi : 0 ≤ i ∧ i < Zlength xs) :
    sublist 0 (i+1) xs=sublist 0 i xs++[Znth i xs 0] := by
  have hs := sublist_split 0 (i+1) i xs (by omega) (by omega)
  have ht := sublist_single 0 i xs hi
  exact hs.trans (congrArg (fun tail => sublist 0 i xs++tail) ht)

theorem prefix_sum_step {xs : List Int} {i : Int} (hi : 0 ≤ i ∧ i < Zlength xs) :
    ListLib.sum (sublist 0 (i+1) xs)=ListLib.sum (sublist 0 i xs)+Znth i xs 0 := by
  rw [prefix_snoc hi]
  simpa only [sum,List.foldr_cons,List.foldr_nil,add_zero,List.map_cons,List.map_nil] using sum_app (sublist 0 i xs) [Znth i xs 0]

theorem prefix_benefit_step {xs : List Int} {i : Int} (hi : 0 ≤ i ∧ i < Zlength xs) :
    ListLib.sum ((sublist 0 (i+1) xs).map (fun x => x+1))=
      ListLib.sum ((sublist 0 i xs).map (fun x => x+1))+(Znth i xs 0+1) := by
  rw [prefix_snoc hi,List.map_append]
  simpa only [sum,List.foldr_cons,List.foldr_nil,add_zero,List.map_cons,List.map_nil] using sum_app ((sublist 0 i xs).map (fun x => x+1)) [Znth i xs 0+1]

theorem greedy_zero (xs : List Int) (budget initial : Int) :
    GreedyBlockState xs 0 budget initial budget initial := by
  have he : sublist 0 0 xs=[] := rfl
  refine ⟨⟨by omega,?_⟩,?_,?_,?_⟩
  · change 0 ≤ (xs.length : Int)
    omega
  · rw [he]
    simp only [ListLib.sum,sum,List.foldr_nil,sub_zero]
  · rw [he]
    simp only [List.map_nil,ListLib.sum,sum,List.foldr_nil,sub_zero]
  · intro j hj
    omega

theorem greedy_step {xs : List Int} {i budget initial remaining sadness : Int}
    (h : GreedyBlockState xs i budget initial remaining sadness)
    (hi : i < Zlength xs) (ha : Znth i xs 0 ≤ remaining) :
    GreedyBlockState xs (i+1) budget initial (remaining-Znth i xs 0) (sadness-(Znth i xs 0+1)) := by
  refine ⟨⟨by have := h.1; omega,by omega⟩,?_,?_,?_⟩
  · rw [prefix_sum_step ⟨h.1.1,hi⟩]
    have := h.2.1
    omega
  · rw [prefix_benefit_step ⟨h.1.1,hi⟩]
    have := h.2.2.1
    omega
  · intro j hj
    by_cases he : j=i
    · subst j
      rw [←h.2.1]
      exact ha
    · exact h.2.2.2 j (by omega)

theorem sum_nonnegative {xs : List Int} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ ListLib.sum xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    change 0 ≤ x+ListLib.sum xs
    have hx := h x (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

theorem prefix_benefit_bound {xs : List Int} {i : Int}
    (h : ∀ x ∈ xs, 0 ≤ x+1) :
    ListLib.sum ((sublist 0 i xs).map (fun x => x+1)) ≤ ListLib.sum (xs.map (fun x => x+1)) := by
  have hs : sublist 0 i xs=xs.take i.toNat := by
    simp only [sublist,Int.toNat_zero,List.drop_zero]
  rw [hs]
  have ht : xs=xs.take i.toNat++xs.drop i.toNat := (List.take_append_drop i.toNat xs).symm
  have he : ListLib.sum (xs.map (fun x => x+1))=
      ListLib.sum ((xs.take i.toNat).map (fun x => x+1))+
      ListLib.sum ((xs.drop i.toNat).map (fun x => x+1)) := by
    conv_lhs => rw [ht,List.map_append]
    exact sum_app _ _
  have hn : 0 ≤ ListLib.sum ((xs.drop i.toNat).map (fun x => x+1)) := by
    apply sum_nonnegative
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact h x (List.mem_of_mem_drop hx)
  omega

theorem safety_remaining {blocks sorted : List Int} {base pairs use i budget remaining sad : Int}
    (hs : OptimizationSafetyBounds base pairs blocks) (hp : Permutation blocks sorted)
    (hu : use ≤ pairs) (hg : GreedyBlockState sorted i budget (base-2*use) remaining sad) :
    0 ≤ sad := by
  have hpos : ∀ x ∈ sorted, 1 ≤ x := by
    intro x hx
    exact (Forall.iff_forall_mem.mp hs.2.1) x (hp.mem_iff.mpr hx)
  have hbound := prefix_benefit_bound (i:=i) (fun x hx => show 0 ≤ x+1 from by have := hpos x hx; omega)
  have he : ListLib.sum (blocks.map (fun x => x+1))=ListLib.sum (sorted.map (fun x => x+1)) := by
    rw [sum_list_sum,sum_list_sum]
    exact (hp.map (fun x => x+1)).sum_eq
  have hb := hs.2.2
  have hv := hg.2.2.1
  omega

end
end CF00P089
