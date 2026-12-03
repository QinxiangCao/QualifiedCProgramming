import GraphLib.examples.dijkstra
import GraphLib.examples.kruskal
import GraphLibTests.PathGroupBehavior
import GraphLibTests.SubgraphBehavior

set_option warningAsError true

namespace GraphLibTests.AlgorithmsBehavior
open GraphLib AUXLib MaxMinLib GraphLib.LeanSupport GraphLib.examples.floyd GraphLib.examples.dijkstra
open GraphLibTests.PathGroupBehavior (Edge Trail)

inductive Mode | enabled | disabled
instance : Graph Mode Nat Edge := ⟨fun _ _ => True, fun m e => m = .enabled ∧ e.1 < e.2,
  fun m e x y => m = .enabled ∧ e = (x,y) ∧ x < y⟩
instance : GValid Mode := ⟨fun _ => True⟩
instance : StepUniqueDirected Mode Nat Edge where
  step_aux_unique _ _ _ _ _ _ _ h1 h2 := Prod.mk.inj (h1.2.1.symm.trans h2.2.1)
instance : SimpleGraph Mode Nat Edge where
  no_multiple_edge _ _ _ _ _ _ h1 h2 := h1.2.1.trans h2.2.1.symm
  no_self_loop _ _ _ _ h := Nat.lt_irrefl _ h.2.2
instance : EdgeWeight Mode Edge := ⟨fun _ _ => some 0⟩
local notation "MIN" => min_value_weight_epath_in_vset (P := Trail Mode)
private theorem nonneg (m : Mode) (e : Edge) : Z_op_le (some 0) (weight m e) := Int.le_refl 0
private theorem zeroCost (m : Mode) (es : List Edge) : epath_weight m es = some 0 := by
  induction es with
  | nil => rfl
  | cons e es ih => rw [epath_weight_cons, ih]; rfl
private theorem minEnabled (S : Nat -> Prop) (v : Nat) : MIN Mode.enabled 0 v S (some 0) := by
  apply option_minimum_intro
  · intro es _; rw [zeroCost]; exact Z_op_le_refl _
  · intro _
    by_cases hv : v = 0
    · subst v; exact ⟨[], is_epath_through_vset_nil _ _ _, rfl⟩
    · exact ⟨[(0,v)], is_epath_through_vset_single _ _ _ _ _ ⟨rfl, rfl, by omega⟩, rfl⟩
private theorem minDisabled (S : Nat -> Prop) (v : Nat) :
    MIN Mode.disabled 0 v S (if v = 0 then some 0 else none) := by
  by_cases hv : v = 0
  · subst v
    simpa only [if_pos rfl] using min_value_weight_epath_in_vset_refl Mode.disabled (P := Trail Mode)
      (weight_nonneg := nonneg .disabled) 0 S
  · rw [if_neg hv]
    refine Or.inr ⟨?_, rfl⟩
    intro es hp
    cases es with
    | nil => exact (hv (valid_epath_nil_inv _ _ _ hp.1).symm).elim
    | cons e es =>
        obtain ⟨w, hs, _⟩ := valid_epath_cons_inv Mode.disabled 0 e es v hp.1
        cases hs.1

example (v : Nat) : min_value_weight_epath (P := Trail Mode) Mode.enabled 0 v (some 0) := by
  apply dijkstra_greedy_choice_correct Mode.enabled (g_valid := trivial) (weight_nonneg := nonneg .enabled)
    v (fun _ => False) (fun _ => some 0)
  · intro w _; exact minEnabled _ w
  · exact ⟨fun h => h, fun _ _ => Z_op_le_refl _⟩
example : MIN Mode.enabled 0 2 (Sets.union (fun _ => False) (Sets.singleton 1)) (some 0) := by
  simpa only [Z_op_min, Z_op_plus] using
    dijkstra_relax_edge_correct Mode.enabled (g_valid := trivial) (weight_nonneg := nonneg .enabled)
      1 2 (1,2) (fun _ => False) (fun _ => some 0)
      (fun _ h => h.elim) (fun w _ => minEnabled _ w) (fun _ _ h => h.elim)
      (by trivial) (by trivial) ⟨rfl, rfl, by decide⟩
example : MIN Mode.disabled 0 1 (Sets.union (fun _ => False) (Sets.singleton 2)) none := by
  exact dijkstra_relax_edge_correct' Mode.disabled (g_valid := trivial) (weight_nonneg := nonneg .disabled)
    2 1 (fun _ => False) (fun v => if v = 0 then some 0 else none)
    (fun _ h => h.elim) (fun w _ => minDisabled _ w) (fun _ _ h => h.elim)
    (by trivial) (by trivial) (by rintro ⟨e, he⟩; cases he.1)
example : MIN Mode.disabled 0 1 (Sets.union (fun _ => False) (Sets.singleton 0)) none := by
  apply (floyd_warshall_update_start (g_valid := trivial)
    (non_neg_loop := non_neg_loop Mode.disabled (P := Trail Mode) (weight_nonneg := nonneg .disabled))
    (fun _ => False) 0 1 none).mp
  exact minDisabled _ 1
example (S : Nat -> Prop) : MIN Mode.enabled 0 0 (Sets.union S (Sets.singleton 0)) (some 0) :=
  (floyd_warshall_update_end (g_valid := trivial)
    (non_neg_loop := non_neg_loop Mode.enabled (P := Trail Mode) (weight_nonneg := nonneg .enabled))
    S 0 0 (some 0)).mp (minEnabled S 0)
example : ∃ d, min_value_weight_epath (P := Trail Mode) Mode.disabled 0 5 d :=
  min_value_weight_epath_exist Mode.disabled (weight_nonneg := nonneg .disabled) 0 5
example : ∃ n : Int, (3 ≤ n ∧ n < 10) ∧ ∀ x, (3 ≤ x ∧ x < 10) -> n ≤ x :=
  Z_min_strong 7 (fun n => 3 ≤ n ∧ n < 10) (by omega) (by omega)
example : (∃ m, m ≤ 3 ∧ m = 9 ∧ ∀ k, k < m -> k ≠ 9) ∨ (∀ m, m ≤ 3 -> m ≠ 9) :=
  nat_min_bounded 3 (fun n => n = 9)

-- Negative finite weights and infinite removed edges exercise the common exchange argument.
example : Z_op_le (Zlist_sum [some (-3), some 2]) (Zlist_sum [some 5, some 2]) := by
  exact option_exchange_le id [some 5, some 2] [some (-3), some 2] [some (-3), some 5, some 2]
    (some (-3)) (some 5) (.refl _) (List.Perm.swap _ _ _) (by simp) (by change (-3 : Int) ≤ 5; decide)
example : Z_op_le (Zlist_sum [some 1, some 2]) (Zlist_sum [none, some 2]) := by
  exact option_exchange_le id [none, some 2] [some 1, some 2] [some 1, none, some 2]
    (some 1) none (.refl _) (List.Perm.swap _ _ _) (by simp) trivial
example : Z_op_le (Zlist_sum [none, some 2]) (Zlist_sum [none, some 2]) := by
  exact option_exchange_le id [none, some 2] [none, some 2] [none, none, some 2]
    none none (.refl _) (.refl _) (by simp) trivial
example : ¬Z_op_le (some 1) (some 0) := by change ¬(1 : Int) ≤ 0; decide

-- A genuine three-edge circuit used by the MST exchange lemmas, with edge identity retained.
open GraphLibTests.SubgraphBehavior
example : ∃ x y a, vvalid leafOld x ∧ ¬vvalid leafOld y ∧ step_aux triangleNew a x y ∧
    a ∈ [(0,2),(1,2),(0,1)] ∧ a ≠ (0,2) := by
  apply GraphLib.examples.prim.circuit_have_pair_cross_edge (G := Network) (pg := GraphLibTests.SubgraphBehavior.graph) (P := Trail Network)
    leafOld triangleNew 0 2 (0,2) [(0,2),(1,2),(0,1)] trivial
    (by change 0 ∈ [0,1]; decide) (by change 2 ∉ [0,1]; decide)
    ⟨by change (0,2) ∈ [(0,2),(0,1),(1,2)]; decide, Or.inl rfl⟩ (by decide)
  refine ⟨?_, by decide⟩
  exact valid_epath_cons _ _ _ _ _ _ ⟨by change (0,2) ∈ [(0,2),(0,1),(1,2)]; decide, Or.inl rfl⟩
    (valid_epath_cons _ _ _ _ _ _ ⟨by change (1,2) ∈ [(0,2),(0,1),(1,2)]; decide, Or.inr rfl⟩
      (valid_epath_single _ _ _ _ ⟨by change (0,1) ∈ [(0,2),(0,1),(1,2)]; decide, Or.inr rfl⟩))
end GraphLibTests.AlgorithmsBehavior
