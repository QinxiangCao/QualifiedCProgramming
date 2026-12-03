import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_finite

namespace CF00P082
open AUXLib

theorem fold_add_append (xs ys : List Int) :
    (xs ++ ys).foldr (·+·) 0 = xs.foldr (·+·) 0 + ys.foldr (·+·) 0 := by
  induction xs with
  | nil => simp only [List.nil_append, List.foldr_nil, zero_add]
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih, add_assoc]

theorem positive_fold_bounds {xs : List Int} (h : Forall (fun x => 1 ≤ x) xs) :
    Zlength xs ≤ xs.foldr (·+·) 0 ∧ ∀ x ∈ xs, x ≤ xs.foldr (·+·) 0 := by
  induction xs with
  | nil =>
    exact ⟨by rfl, fun x hx => False.elim (List.not_mem_nil hx)⟩
  | cons x xs ih =>
    have hx := Forall.iff_forall_mem.mp h x (List.mem_cons_self)
    have ht : Forall (fun x => 1 ≤ x) xs := Forall.iff_forall_mem.mpr
      (fun y hy => Forall.iff_forall_mem.mp h y (List.mem_cons_of_mem x hy))
    have hb := ih ht
    have hl := Zlength_nonneg xs
    refine ⟨?_, ?_⟩
    · rw [Zlength_cons, List.foldr_cons]; omega
    · intro y hy
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hy with he | he
      · subst y; omega
      · have := hb.2 y he; omega

theorem app_read_left {xs ys : List Int} {q : Int} (hq : 0 ≤ q ∧ q < Zlength xs) :
    Znth q (xs ++ ys) 0 = Znth q xs 0 :=
  ListLib.app_Znth1 0 xs ys q hq

theorem core_snoc_iff {size runs : Int} {parts : List Int} (hr : 2 ≤ runs) :
    P082CoreComposition size runs parts ↔
      ∃ pre : List Int, ∃ x : Int, parts = pre ++ [x] ∧
        P082CoreComposition (size-x) (runs-1) pre ∧ 1 ≤ x ∧ x ≠ 2 := by
  constructor
  · intro h
    have hne : parts ≠ [] := by
      intro he; have hl := h.1.1; rw [he, Zlength_nil] at hl; omega
    obtain ⟨pre, x, rfl⟩ : ∃ pre : List Int, ∃ x : Int, parts = pre ++ [x] :=
      ⟨parts.dropLast, parts.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hlen := h.1.1
    simp only [Zlength_app, Zlength_cons, Zlength_nil, zero_add] at hlen
    have hsum := h.2.1
    rw [fold_add_append] at hsum
    simp only [List.foldr_cons, List.foldr_nil, add_zero] at hsum
    have hpos : Forall (fun y => 1 ≤ y) pre := Forall.iff_forall_mem.mpr
      (fun y hy => (Forall.iff_forall_mem.mp h.1.2 y (List.mem_append_left _ hy)).1)
    have hb := positive_fold_bounds hpos
    have hx := Forall.iff_forall_mem.mp h.1.2 x (List.mem_append_right _ (List.mem_cons_self))
    refine ⟨pre, x, rfl, ⟨⟨by omega, ?_⟩, by omega, ?_⟩, hx.1, ?_⟩
    · apply Forall.iff_forall_mem.mpr
      intro y hy
      have hyl := Forall.iff_forall_mem.mp hpos y hy
      have hyu := hb.2 y hy
      omega
    · intro q hq
      have hn := h.2.2 q (show 1 ≤ q ∧ q < runs by omega)
      rw [app_read_left (by omega : 0 ≤ q ∧ q < Zlength pre)] at hn
      exact hn
    · have hn := h.2.2 (Zlength pre) (by omega)
      rw [app_Znth2 0 pre [x] (Zlength pre) (le_refl _), sub_self, Znth0_cons] at hn
      exact hn
  · rintro ⟨pre, x, rfl, hpre, hx, hx2⟩
    have hpos : Forall (fun y => 1 ≤ y) pre := Forall.iff_forall_mem.mpr
      (fun y hy => (Forall.iff_forall_mem.mp hpre.1.2 y hy).1)
    have hb := positive_fold_bounds hpos
    have hsum := hpre.2.1
    have hlen := hpre.1.1
    refine ⟨⟨?_, Forall.iff_forall_mem.mpr ?_⟩, ?_, ?_⟩
    · rw [Zlength_app, Zlength_cons, Zlength_nil]; omega
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · have hyl := Forall.iff_forall_mem.mp hpos y hy
        have hyu := hb.2 y hy
        omega
      · have he : y = x := List.mem_singleton.mp hy
        subst y; omega
    · rw [fold_add_append]
      simp only [List.foldr_cons, List.foldr_nil, add_zero]
      omega
    · intro q hq
      by_cases he : q < Zlength pre
      · rw [app_read_left (by omega : 0 ≤ q ∧ q < Zlength pre)]
        exact hpre.2.2 q (by omega)
      · have hq' : q = Zlength pre := by omega
        rw [hq', app_Znth2 0 pre [x] (Zlength pre) (le_refl _), sub_self, Znth0_cons]
        exact hx2

end CF00P082
