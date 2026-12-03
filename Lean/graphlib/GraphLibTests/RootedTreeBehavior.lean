import GraphLib.directed.rootedtree

namespace GraphLibTests.RootedTreeBehavior
open GraphLib GraphLib.directed.rootedtree

instance graph : Graph Unit Nat Nat where
  vvalid _ x := x ≤ 2
  evalid _ e := e < 2
  step_aux _ e x y := e = x ∧ y = x + 1 ∧ x < 2
instance valid : GValid Unit := ⟨fun _ => True⟩
instance steps : StepValid Unit Nat Nat where
  step_vvalid1 _ e x y h := by change e = x ∧ y = x + 1 ∧ x < 2 at h; change x ≤ 2; omega
  step_vvalid2 _ e x y h := by change e = x ∧ y = x + 1 ∧ x < 2 at h; change y ≤ 2; omega
  step_evalid _ e x y h := by change e = x ∧ y = x + 1 ∧ x < 2 at h; change e < 2; omega
instance unique : StepUniqueDirected Unit Nat Nat where
  step_aux_unique _ e x1 y1 x2 y2 _ h1 h2 := by
    change e = x1 ∧ y1 = x1 + 1 ∧ x1 < 2 at h1
    change e = x2 ∧ y2 = x2 + 1 ∧ x2 < 2 at h2
    constructor <;> omega

theorem step_shape {g : Unit} {x y : Nat} (h : step g x y) : y = x + 1 ∧ x < 2 := by
  obtain ⟨e, h⟩ := h
  exact h.2
theorem reach_le {g : Unit} {x y : Nat} (h : reachable g x y) : x ≤ y := by
  induction h using clos_refl_trans_induction_n1 with
  | hrefl x => exact Nat.le_refl x
  | hstep x a y _ hs ih => have := step_shape hs; omega

instance forest : Forest Unit Nat Nat where
  father_eunique _ x1 x2 e1 e2 y _ h1 h2 := by
    change e1 = x1 ∧ y = x1 + 1 ∧ x1 < 2 at h1
    change e2 = x2 ∧ y = x2 + 1 ∧ x2 < 2 at h2
    omega
  no_reachable_back_edge _ x y _ hr hs := by
    have := reach_le hr
    have := step_shape hs
    omega
instance finite : FiniteGraph Unit Nat Nat where
  listV _ := [0, 1, 2]
  finite_vertices _ _ v hv := by
    change v ≤ 2 at hv
    simp only [List.mem_cons, List.not_mem_nil]
    omega

theorem edge01 : step_aux () 0 0 1 := ⟨rfl, rfl, by decide⟩
theorem edge12 : step_aux () 1 1 2 := ⟨rfl, rfl, by decide⟩
theorem reach01 : reachable () 0 1 := step_rt () 0 1 ⟨0, edge01⟩
theorem reach12 : reachable () 1 2 := step_rt () 1 2 ⟨1, edge12⟩
theorem reach02 : reachable () 0 2 := reachable_trans 0 1 2 reach01 reach12

instance rooted : RootedTree Unit Nat Nat where
  root _ := 0
  root_is_valid _ _ := by change 0 ≤ 2; decide
  root_is_root g v _ hv := by
    cases g
    change v ≤ 2 at hv
    have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact reach01
    · exact reach02

example : root () = 0 := rfl
example : ¬reachable () 2 0 := fun h => by have := reach_le h; omega
example : offspring () 42 42 := ⟨0, rfl⟩
example : ¬vvalid () 42 := by change ¬42 ≤ 2; decide
example : isleaf () 2 := by intro y h; have := step_shape h; omega
example : isleaf () 42 := by intro y h; have := step_shape h; omega
example : nearest_common_ancester (g := ()) 1 1 2 := by
  refine ⟨⟨0, rfl⟩, reach12, ?_⟩
  intro w h hn hw
  exact hn (offspring_partial_order (gvalid := trivial) w 1 hw.1 h)
example : ∃ w, nearest_common_ancester (g := ()) w 1 2 :=
  nearest_coancester_exist' (gvalid := trivial) 0 1 2 reach01 reach02
example : reachable_without () 0 1 2 :=
  reachable_without_step_offspring1 (gvalid := trivial) 0 0 1 2 edge01 reach12
example : reachable_without () 1 0 1 :=
  reachable_without_step_offspring2 (gvalid := trivial) 1 1 2 0 edge12 reach01

example : num_of_offspring (g := ()) 0 [0, 1, 2, 0] 4 :=
  num_of_offspring_cons_reacheable 0 0 [1, 2, 0] 3 ⟨0, rfl⟩
    (num_of_offspring_cons_reacheable 0 1 [2, 0] 2 reach01
      (num_of_offspring_cons_reacheable 0 2 [0] 1 reach02
        (num_of_offspring_cons_reacheable 0 0 [] 0 ⟨0, rfl⟩ (num_of_offspring_nil 0))))
example : num_of_offspring (g := ()) 42 [42] 1 :=
  num_of_offspring_cons_reacheable 42 42 [] 0 ⟨0, rfl⟩ (num_of_offspring_nil 42)
example : num_of_offspring (g := ()) 2 [0, 2] 1 :=
  num_of_offspring_cons_no_reachable 2 0 [2] 1 (fun h => by have := reach_le h; omega)
    (num_of_offspring_cons_reacheable 2 2 [] 0 ⟨0, rfl⟩ (num_of_offspring_nil 2))
example : ¬num_of_offspring (g := ()) 0 [1] 0 := non_leaf_has_positive_offspring_num 0 1 [1] ⟨0, edge01⟩ (by simp)
example : Acc (fun x y : Nat => step () y x) 42 :=
  (parent_relation_is_well_founded (gvalid := trivial)).apply 42
example : ∀ v : Nat, ¬step () v v := by
  apply rooted_tree_induction_bottom_up (g := ()) (gvalid := trivial)
  intro v ih hs
  exact ih v hs hs
example : ∀ v : Nat, vvalid () v -> v ≤ 2 := by
  apply rooted_tree_induction_top_down (g := ()) (gvalid := trivial) (fun v => v ≤ 2)
  · change 0 ≤ 2; decide
  · intro x _ y hs
    exact (step_vvalid x y hs).2

end GraphLibTests.RootedTreeBehavior
