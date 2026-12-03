import GraphLib.reachable.reachable_basic

namespace GraphLib

universe u v w

variable {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E]

inductive path_of_len (g : G) : V -> V -> Nat -> Prop
  | pol_0 (u : V) : path_of_len g u u 0
  | pol_S (u w v : V) (d : Nat) :
      path_of_len g u w d -> step g w v -> path_of_len g u v (Nat.succ d)

@[match_pattern] abbrev pol_0 (g : G) := @path_of_len.pol_0 G V E graph g
@[match_pattern] abbrev pol_S (g : G) := @path_of_len.pol_S G V E graph g

def bfs_dist (g : G) (src v : V) (d : Nat) : Prop :=
  path_of_len g src v d ∧ ∀ d', path_of_len g src v d' -> d ≤ d'

def bfs_dist_le (g : G) (src v : V) (d : Nat) : Prop :=
  ∃ d', bfs_dist g src v d' ∧ d' ≤ d

theorem path_of_len_0_eq (g : G) (u v : V) (h : path_of_len g u v 0) : v = u := by
  cases h
  rfl

theorem bfs_dist_src_0 (g : G) (src : V) : bfs_dist g src src 0 :=
  ⟨pol_0 g src, fun _ _ => Nat.zero_le _⟩

theorem bfs_dist_0_iff_src (g : G) (src v : V) : bfs_dist g src v 0 ↔ v = src := by
  constructor
  · intro h
    exact path_of_len_0_eq g src v h.1
  · intro heq
    subst v
    exact bfs_dist_src_0 g src

theorem bfs_dist_le_0_iff_src (g : G) (src v : V) : bfs_dist_le g src v 0 ↔ v = src := by
  constructor
  · rintro ⟨d, hd, hle⟩
    have : d = 0 := Nat.eq_zero_of_le_zero hle
    exact (bfs_dist_0_iff_src g src v).mp (this ▸ hd)
  · intro heq
    subst v
    exact ⟨0, bfs_dist_src_0 g src, Nat.le_refl 0⟩

theorem path_of_len_S_inv (g : G) (u v : V) (d : Nat)
    (h : path_of_len g u v (Nat.succ d)) :
    ∃ w, path_of_len g u w d ∧ step g w v := by
  cases h with
  | pol_S w _ _ hp hs => exact ⟨w, hp, hs⟩

theorem path_of_len_min (g : G) (src v : V) (n : Nat) (h : path_of_len g src v n) :
    ∃ d, bfs_dist g src v d ∧ d ≤ n := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hs : ∃ d, d < n ∧ path_of_len g src v d
      · rcases hs with ⟨d, hlt, hp⟩
        rcases ih d hlt hp with ⟨k, hk, hle⟩
        exact ⟨k, hk, by omega⟩
      · refine ⟨n, ⟨h, ?_⟩, Nat.le_refl n⟩
        intro d hd
        by_cases hn : n ≤ d
        · exact hn
        · exact (hs ⟨d, by omega, hd⟩).elim

theorem path_of_len_reachable (g : G) (u v : V) (d : Nat)
    (h : path_of_len g u v d) : reachable g u v := by
  induction h with
  | pol_0 => exact ⟨0, rfl⟩
  | pol_S w v _ _ hs ih => exact reachable_step_reachable u w v ih hs

theorem reachable_path_of_len (g : G) (src v : V) (h : reachable g src v) :
    ∃ d, path_of_len g src v d := by
  change clos_refl_trans (step g) src v at h
  induction h using clos_refl_trans_induction_n1 with
  | hrefl x => exact ⟨0, pol_0 g x⟩
  | hstep x z y _ hs ih =>
      rcases ih with ⟨d, hp⟩
      exact ⟨Nat.succ d, pol_S g x z y d hp hs⟩

theorem reachable_iff_bfs_dist (g : G) (src v : V) :
    reachable g src v ↔ ∃ d, bfs_dist g src v d := by
  constructor
  · intro h
    rcases reachable_path_of_len g src v h with ⟨n, hp⟩
    rcases path_of_len_min g src v n hp with ⟨d, hd, _⟩
    exact ⟨d, hd⟩
  · rintro ⟨d, hp, _⟩
    exact path_of_len_reachable g src v d hp

theorem bfs_dist_unique (g : G) (src v : V) (d1 d2 : Nat)
    (h1 : bfs_dist g src v d1) (h2 : bfs_dist g src v d2) : d1 = d2 :=
  Nat.le_antisymm (h1.2 d2 h2.1) (h2.2 d1 h1.1)

theorem bfs_dist_le_of_dist (g : G) (src v : V) (d d' : Nat)
    (h : bfs_dist g src v d') (hle : d' ≤ d) : bfs_dist_le g src v d := ⟨d', h, hle⟩

theorem bfs_dist_not_le_lt (g : G) (src v : V) (d d' : Nat)
    (h : bfs_dist g src v d) (hlt : d' < d) : ¬ bfs_dist_le g src v d' := by
  rintro ⟨k, hk, hle⟩
  have := bfs_dist_unique g src v d k h hk
  omega

theorem bfs_dist_S_pred (g : G) (src v : V) (d : Nat) (h : bfs_dist g src v (Nat.succ d)) :
    ∃ u, bfs_dist g src u d ∧ step g u v := by
  rcases path_of_len_S_inv g src v d h.1 with ⟨u, hp, hs⟩
  refine ⟨u, ⟨hp, ?_⟩, hs⟩
  intro d' hp'
  exact Nat.le_of_succ_le_succ (h.2 (Nat.succ d') (pol_S g src u v d' hp' hs))

theorem bfs_dist_no_layer_succ (g : G) (src : V) (d : Nat)
    (h : ∀ v, ¬ bfs_dist g src v d) (v : V) : ¬ bfs_dist g src v (Nat.succ d) := by
  intro hd
  rcases bfs_dist_S_pred g src v d hd with ⟨u, hu, _⟩
  exact h u hu

theorem bfs_dist_no_layer_ge (g : G) (src : V) (d k : Nat) (hle : d ≤ k)
    (h : ∀ v, ¬ bfs_dist g src v d) (v : V) : ¬ bfs_dist g src v k := by
  induction k generalizing v with
  | zero =>
      have : d = 0 := Nat.eq_zero_of_le_zero hle
      subst d
      exact h v
  | succ k ih =>
      by_cases heq : d = Nat.succ k
      · subst d
        exact h v
      · exact bfs_dist_no_layer_succ g src k (fun u => ih (by omega) u) v

theorem bfs_dist_le_S_inv (g : G) (src v : V) (d : Nat) (h : bfs_dist_le g src v (Nat.succ d)) :
    bfs_dist_le g src v d ∨ bfs_dist g src v (Nat.succ d) := by
  rcases h with ⟨k, hk, hle⟩
  by_cases heq : k = Nat.succ d
  · exact Or.inr (heq ▸ hk)
  · exact Or.inl ⟨k, hk, by omega⟩

theorem bfs_dist_vvalid (g : G) (src : V) [gv : GValid G] [stepvalid : StepValid G V E]
    (src_valid : vvalid g src) (v : V) (d : Nat) (h : bfs_dist g src v d) : vvalid g v := by
  classical
  by_cases heq : src = v
  · exact heq ▸ src_valid
  · exact (reachable_vvalid src v heq (path_of_len_reachable g src v d h.1)).2

theorem finite_bfs_dist_bound_list (g : G) (src : V) (l : List V) :
    ∃ dmax, ∀ v d, v ∈ l -> bfs_dist g src v d -> d ≤ dmax := by
  classical
  induction l with
  | nil => exact ⟨0, fun _ _ h _ => (List.not_mem_nil h).elim⟩
  | cons a l ih =>
      rcases ih with ⟨dmax, ih⟩
      by_cases hs : ∃ da, bfs_dist g src a da
      · rcases hs with ⟨da, ha⟩
        refine ⟨Nat.max da dmax, ?_⟩
        intro v d hm hd
        rcases List.mem_cons.mp hm with rfl | hm
        · have heq := bfs_dist_unique g src v d da hd ha
          rw [heq]
          exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih v d hm hd) (Nat.le_max_right _ _)
      · refine ⟨dmax, ?_⟩
        intro v d hm hd
        rcases List.mem_cons.mp hm with rfl | hm
        · exact (hs ⟨d, hd⟩).elim
        · exact ih v d hm hd

theorem finite_bfs_dist_bound (g : G) (src : V) [gv : GValid G]
    [stepvalid : StepValid G V E] [finite_graph : FiniteGraph G V E]
    (g_valid : gvalid g) (src_valid : vvalid g src) :
    ∃ dmax, ∀ v d, bfs_dist g src v d -> d ≤ dmax := by
  rcases finite_bfs_dist_bound_list g src (listV g) with ⟨dmax, hb⟩
  exact ⟨dmax, fun v d hd => hb v d
    (finite_vertices g g_valid v (bfs_dist_vvalid g src src_valid v d hd)) hd⟩

end GraphLib
