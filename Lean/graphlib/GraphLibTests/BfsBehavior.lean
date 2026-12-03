import GraphLib.reachable.bfs_dist

namespace GraphLibTests.BfsBehavior

open GraphLib

inductive Mode | on | off

instance graph : Graph Mode Nat (Nat × Nat) where
  vvalid _ x := x ≤ 3
  evalid _ _ := True
  step_aux g e x y := g = .on ∧ e = (x, y) ∧
    ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 2))

instance validity : GValid Mode where
  gvalid _ := True

instance validSteps : StepValid Mode Nat (Nat × Nat) where
  step_vvalid1 _ _ x _ h := by
    change x ≤ 3
    rcases h with ⟨_, _, h⟩
    rcases h with h | h | h | h <;> omega
  step_vvalid2 _ _ _ y h := by
    change y ≤ 3
    rcases h with ⟨_, _, h⟩
    rcases h with h | h | h | h <;> omega
  step_evalid _ _ _ _ _ := trivial

instance finite : FiniteGraph Mode Nat (Nat × Nat) where
  listV _ := [0, 1, 2, 3, 3]
  finite_vertices _ _ x hx := by
    change x ≤ 3 at hx
    simp only [List.mem_cons]
    omega

private theorem edge01 : step Mode.on 0 1 := ⟨(0, 1), rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
private theorem edge12 : step Mode.on 1 2 := ⟨(1, 2), rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
private theorem edge02 : step Mode.on 0 2 := ⟨(0, 2), rfl, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
private theorem edge22 : step Mode.on 2 2 := ⟨(2, 2), rfl, rfl, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private theorem distance1 (v : Nat) (hv : v ≠ 0) (hs : step Mode.on 0 v) : bfs_dist Mode.on 0 v 1 := by
  refine ⟨pol_S Mode.on 0 0 v 0 (pol_0 Mode.on 0) hs, ?_⟩
  intro d hp
  cases d with
  | zero => exact (hv (path_of_len_0_eq Mode.on 0 v hp)).elim
  | succ d => omega

private theorem dist01 : bfs_dist Mode.on 0 1 1 := distance1 1 (by decide) edge01
private theorem dist02 : bfs_dist Mode.on 0 2 1 := distance1 2 (by decide) edge02
private theorem long02 : path_of_len Mode.on 0 2 2 :=
  pol_S Mode.on 0 1 2 1 dist01.1 edge12

example : path_of_len Mode.on 0 2 3 := pol_S Mode.on 0 2 2 2 long02 edge22
example : ¬ bfs_dist Mode.on 0 2 2 := fun h => by
  have := bfs_dist_unique Mode.on 0 2 2 1 h dist02
  omega
example : ∃ d, bfs_dist Mode.on 0 2 d ∧ d ≤ 2 := path_of_len_min Mode.on 0 2 2 long02
example : reachable Mode.on 0 2 := path_of_len_reachable Mode.on 0 2 2 long02
example : ∃ d, path_of_len Mode.on 0 2 d :=
  reachable_path_of_len Mode.on 0 2 (path_of_len_reachable Mode.on 0 2 2 long02)
example : ∃ d, bfs_dist Mode.on 0 2 d :=
  (reachable_iff_bfs_dist Mode.on 0 2).mp (path_of_len_reachable Mode.on 0 2 2 long02)
example : ∃ u, bfs_dist Mode.on 0 u 0 ∧ step Mode.on u 2 := bfs_dist_S_pred Mode.on 0 2 0 dist02

private theorem step_target (g : Mode) (x y : Nat) (hs : step g x y) : y = 1 ∨ y = 2 := by
  rcases hs with ⟨_, _, _, hs⟩
  rcases hs with h | h | h | h
  · exact Or.inl h.2
  · exact Or.inr h.2
  · exact Or.inr h.2
  · exact Or.inr h.2

private theorem no_layer_two (v : Nat) : ¬ bfs_dist Mode.on 0 v 2 := by
  intro hd
  rcases path_of_len_S_inv Mode.on 0 v 1 hd.1 with ⟨u, _, hs⟩
  rcases step_target Mode.on u v hs with rfl | rfl
  · have := bfs_dist_unique Mode.on 0 1 2 1 hd dist01
    omega
  · have := bfs_dist_unique Mode.on 0 2 2 1 hd dist02
    omega

example (v : Nat) : ¬ bfs_dist Mode.on 0 v 3 := bfs_dist_no_layer_succ Mode.on 0 2 no_layer_two v
example (v k : Nat) (h : 2 ≤ k) : ¬ bfs_dist Mode.on 0 v k :=
  bfs_dist_no_layer_ge Mode.on 0 2 k h no_layer_two v
example : bfs_dist_le Mode.on 0 2 10 := bfs_dist_le_of_dist Mode.on 0 2 10 1 dist02 (by decide)
example : ¬ bfs_dist_le Mode.on 0 2 0 := bfs_dist_not_le_lt Mode.on 0 2 1 0 dist02 (by decide)

example : bfs_dist_le Mode.on 0 0 0 := by
  have h := bfs_dist_le_S_inv Mode.on 0 0 0
    (bfs_dist_le_of_dist Mode.on 0 0 1 0 (bfs_dist_src_0 Mode.on 0) (by decide))
  rcases h with h | h
  · exact h
  · have := bfs_dist_unique Mode.on 0 0 1 0 h (bfs_dist_src_0 Mode.on 0)
    omega

example : bfs_dist Mode.on 0 2 1 := by
  rcases bfs_dist_le_S_inv Mode.on 0 2 0
    (bfs_dist_le_of_dist Mode.on 0 2 1 1 dist02 (by decide)) with h | h
  · exact (bfs_dist_not_le_lt Mode.on 0 2 1 0 dist02 (by decide) h).elim
  · exact h

example (d : Nat) : ¬ bfs_dist Mode.on 0 3 d := by
  intro hd
  cases d with
  | zero => have := path_of_len_0_eq Mode.on 0 3 hd.1; omega
  | succ d =>
      rcases path_of_len_S_inv Mode.on 0 3 d hd.1 with ⟨u, _, hs⟩
      have := step_target Mode.on u 3 hs
      omega

example (d : Nat) : ¬ path_of_len Mode.on 2 0 (Nat.succ d) := by
  intro hp
  rcases path_of_len_S_inv Mode.on 2 0 d hp with ⟨u, _, hs⟩
  have := step_target Mode.on u 0 hs
  omega

example (x y d : Nat) (hp : path_of_len Mode.off x y d) : d = 0 ∧ y = x := by
  cases hp with
  | pol_0 => exact ⟨rfl, rfl⟩
  | pol_S _ _ _ _ hs =>
      rcases hs with ⟨_, hg, _⟩
      cases hg

example : bfs_dist Mode.on 99 99 0 := bfs_dist_src_0 Mode.on 99
example : ¬ vvalid Mode.on 99 := by change ¬ 99 ≤ 3; decide
example : vvalid Mode.on 2 := bfs_dist_vvalid Mode.on 0 (by change 0 ≤ 3; decide) 2 1 dist02
example : ∃ dmax, ∀ v d, bfs_dist Mode.on 0 v d -> d ≤ dmax :=
  finite_bfs_dist_bound Mode.on 0 trivial (by change 0 ≤ 3; decide)
example : ∃ dmax, ∀ v d, v ∈ [3, 2, 2, 1] -> bfs_dist Mode.on 0 v d -> d ≤ dmax :=
  finite_bfs_dist_bound_list Mode.on 0 [3, 2, 2, 1]

namespace InfiniteRay

inductive World | ray
instance : Graph World Nat Unit where
  vvalid _ _ := True
  evalid _ _ := True
  step_aux _ _ x y := y = x + 1

private theorem exact_length (x y n : Nat) (h : path_of_len World.ray x y n) : y = x + n := by
  induction h with
  | pol_0 => omega
  | pol_S _ _ _ _ hs ih =>
      rcases hs with ⟨_, hs⟩
      change _ = _ + 1 at hs
      omega

private theorem distance (n : Nat) : bfs_dist World.ray 0 n n := by
  have hp : path_of_len World.ray 0 n n := by
    induction n with
    | zero => exact pol_0 World.ray 0
    | succ n ih => exact pol_S World.ray 0 n (n + 1) n ih ⟨(), rfl⟩
  exact ⟨hp, fun d hd => by have := exact_length 0 n d hd; omega⟩

example : ¬ ∃ dmax, ∀ v d, bfs_dist World.ray 0 v d -> d ≤ dmax := by
  rintro ⟨k, hk⟩
  have := hk (k + 1) (k + 1) (distance (k + 1))
  omega

example : ∃ dmax, ∀ v d, v ∈ [0, 10, 20] -> bfs_dist World.ray 0 v d -> d ≤ dmax :=
  finite_bfs_dist_bound_list World.ray 0 [0, 10, 20]

end InfiniteRay

end GraphLibTests.BfsBehavior
