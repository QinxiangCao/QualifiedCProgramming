import GraphLib.subgraph.subgraph
import GraphLibTests.PathGroupBehavior

namespace GraphLibTests.SubgraphBehavior
open GraphLib
open GraphLibTests.PathGroupBehavior (Edge Trail)

structure Network where
  nodes : List Nat
  links : List Edge
  ends : ∀ e, e ∈ links -> e.1 ∈ nodes ∧ e.2 ∈ nodes
  ordered : ∀ e, e ∈ links -> e.1 < e.2

instance graph : Graph Network Nat Edge where
  vvalid g x := x ∈ g.nodes
  evalid g e := e ∈ g.links
  step_aux g e x y := e ∈ g.links ∧ (e = (x, y) ∨ e = (y, x))
instance valid : GValid Network where
  gvalid _ := True
instance stepValid : StepValid Network Nat Edge where
  step_vvalid1 g e x y h := by
    rcases h with ⟨he, rfl | rfl⟩
    · exact (g.ends _ he).1
    · exact (g.ends _ he).2
  step_vvalid2 g e x y h := by
    rcases h with ⟨he, rfl | rfl⟩
    · exact (g.ends _ he).2
    · exact (g.ends _ he).1
  step_evalid _ _ _ _ h := h.1
instance undirected : UndirectedGraph Network Nat Edge where
  step_sym _ _ _ _ h := ⟨h.1, h.2.symm⟩
instance unique : StepUniqueUndirected Network Nat Edge where
  step_aux_unique_undirected g e a b c d _ h1 h2 := by
    rcases h1.2 with h1 | h1 <;> rcases h2.2 with h2 | h2
    · exact Or.inl (Prod.mk.inj (h1.symm.trans h2))
    · have hh := Prod.mk.inj (h1.symm.trans h2)
      exact Or.inr ⟨hh.1, hh.2.symm⟩
    · have hh := Prod.mk.inj (h1.symm.trans h2)
      exact Or.inr ⟨hh.2, hh.1.symm⟩
    · have hh := Prod.mk.inj (h1.symm.trans h2)
      exact Or.inl ⟨hh.2, hh.1⟩
instance noEmpty : NoEmptyEdge Network Nat Edge where
  no_empty_edge g e _ he := ⟨e.1, e.2, he, Or.inl (Prod.eta e).symm⟩
instance finite : FiniteGraph Network Nat Edge where
  listV := Network.nodes
  finite_vertices _ _ _ h := h
instance simple : SimpleGraph Network Nat Edge where
  no_multiple_edge g e1 e2 x y _ h1 h2 := by
    have hlt1 := g.ordered e1 h1.1
    have hlt2 := g.ordered e2 h2.1
    rcases h1.2 with rfl | rfl <;> rcases h2.2 with rfl | rfl
    · rfl
    · exact (Nat.lt_asymm hlt1 hlt2).elim
    · exact (Nat.lt_asymm hlt1 hlt2).elim
    · rfl
  no_self_loop g e x _ h := by
    have hlt := g.ordered e h.1
    rcases h.2 with rfl | rfl <;> exact (Nat.lt_irrefl x) hlt

def leafOld : Network := ⟨[0, 1], [(0, 1)], by simp, by simp⟩
def leafNew : Network := by
  refine ⟨[2, 1, 0], [(1, 2), (0, 1)], ?_, ?_⟩
  all_goals
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
def triangleOld : Network := by
  refine ⟨[0, 1, 2], [(0, 1), (1, 2)], ?_, ?_⟩
  all_goals
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> decide
def triangleNew : Network := by
  refine ⟨[2, 1, 0], [(0, 2), (0, 1), (1, 2)], ?_, ?_⟩
  all_goals
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide

private theorem added_links (links : List Edge) (u v x y : Nat) (a : Edge) :
    (a ∈ (u, v) :: links ∧ (a = (x, y) ∨ a = (y, x))) ↔
    (a ∈ links ∧ (a = (x, y) ∨ a = (y, x))) ∨
      (a = (u, v) ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := by
  simp only [List.mem_cons]
  constructor
  · rintro ⟨rfl | ha, hs⟩
    · right
      refine ⟨rfl, ?_⟩
      rcases hs with hs | hs
      · exact Or.inl ⟨(Prod.mk.inj hs).1.symm, (Prod.mk.inj hs).2.symm⟩
      · exact Or.inr ⟨(Prod.mk.inj hs).2.symm, (Prod.mk.inj hs).1.symm⟩
    · exact Or.inl ⟨ha, hs⟩
  · rintro (⟨ha, hs⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨Or.inr ha, hs⟩
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩

theorem leafAdded : addEdge leafOld leafNew 1 2 (1, 2) := by
  constructor
  · intro x
    change x ∈ [2, 1, 0] ↔ x ∈ [0, 1] ∨ x = 1 ∨ x = 2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · intro a
    change a ∈ [(1, 2), (0, 1)] ↔ a ∈ [(0, 1)] ∨ a = (1, 2)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact or_comm
  · exact added_links [(0, 1)] 1 2

theorem triangleAdded : addEdge triangleOld triangleNew 0 2 (0, 2) := by
  constructor
  · intro x
    change x ∈ [2, 1, 0] ↔ x ∈ [0, 1, 2] ∨ x = 0 ∨ x = 2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · intro a
    change a ∈ (0, 2) :: [(0, 1), (1, 2)] ↔ a ∈ [(0, 1), (1, 2)] ∨ a = (0, 2)
    rw [List.mem_cons, or_comm]
  · exact added_links [(0, 1), (1, 2)] 0 2

local notation "EP" => valid_epath (P := Trail Network)
local notation "SEP" => is_simple_epath (P := Trail Network)

private theorem oldStep : step_aux leafOld (0, 1) 0 1 := ⟨by simp [leafOld], Or.inl rfl⟩
private theorem newStep : step_aux leafNew (1, 2) 1 2 := addEdge_new_step_uv _ _ _ _ _ leafAdded
private theorem oldPath : EP leafOld 0 [(0, 1)] 1 := valid_epath_single _ _ _ _ oldStep
private theorem leafPath : EP leafNew 0 [(0, 1), (1, 2)] 2 :=
  valid_epath_cons _ _ _ _ _ _ (addEdge2_old_step _ _ _ _ _ leafAdded _ _ _ oldStep)
    (valid_epath_single _ _ _ _ newStep)

example : subgraph leafOld leafNew := addEdge_subgraph _ _ _ _ _ leafAdded
example : reachable leafNew 0 1 :=
  sub_reachable _ _ (g_valid1 := trivial) (addEdge_subgraph _ _ _ _ _ leafAdded) 0 1
    (valid_epath_reachable _ _ _ _ oldPath)
example : reachable_tl (fun x => x ≤ 1) leafNew 0 1 :=
  sub_reachable_tl _ _ (g_valid1 := trivial) (addEdge_subgraph _ _ _ _ _ leafAdded) _ 0 1
    (step_tl_rt _ _ _ ⟨⟨(0, 1), oldStep⟩, by decide⟩)
example : reachable_without leafNew (1, 2) 0 1 :=
  sub_reachable_without _ _ (g_valid1 := trivial) (addEdge_subgraph _ _ _ _ _ leafAdded) (1, 2) 0 1
    (step_without_rt _ _ _ ⟨(0, 1), oldStep, by decide⟩)
example : step_aux leafOld (0, 1) 1 0 ∨ step_aux leafOld (0, 1) 0 1 :=
  sub_reverse _ _ (g_valid1 := trivial) (g_valid2 := trivial) (addEdge_subgraph _ _ _ _ _ leafAdded) 1 0 (0, 1)
    (step_sym _ _ _ _ (addEdge2_old_step _ _ _ _ _ leafAdded _ _ _ oldStep)) (by simp [evalid, graph, leafOld])
example : vvalid leafOld 0 := evalid_sub_vvalid1 _ _ (g_valid1 := trivial) (g_valid2 := trivial)
  (addEdge_subgraph _ _ _ _ _ leafAdded) 1 0 (0, 1)
  (step_sym _ _ _ _ (addEdge2_old_step _ _ _ _ _ leafAdded _ _ _ oldStep)) (by simp [evalid, graph, leafOld])
example : vvalid leafOld 1 := evalid_sub_vvalid2 _ _ (g_valid1 := trivial) (g_valid2 := trivial)
  (addEdge_subgraph _ _ _ _ _ leafAdded) 1 0 (0, 1)
  (step_sym _ _ _ _ (addEdge2_old_step _ _ _ _ _ leafAdded _ _ _ oldStep)) (by simp [evalid, graph, leafOld])
example : evalid leafNew (0, 1) := sub_evalid _ _ (g_valid1 := trivial)
  (addEdge_subgraph _ _ _ _ _ leafAdded) (0, 1) (by simp [evalid, graph, leafOld])
example : EP leafNew 0 [(0, 1)] 1 := addEdge_valid_epath_old_to_new _ _ _ _ _ leafAdded _ _ _ oldPath
example : EP leafOld 0 [(0, 1)] 1 := addEdge_valid_epath_new_to_old _ _ _ _ _ leafAdded _ _ _
  (addEdge2_valid_epath _ _ _ _ _ leafAdded _ _ _ oldPath) (by decide)
example : ¬EP leafOld 0 [(0, 1), (1, 2)] 2 := by
  intro hp
  exact addEdge2_edge_not_in_old_path _ (1, 2) (by simp [evalid, graph, leafOld]) _ _ _ hp (by simp)
example : ∃ x, (∃ a, step_aux leafNew a x 2) ∧ ∀ y, (∃ a, step_aux leafNew a y 2) -> x = y :=
  addEdge_new_vertex_is_leaf _ _ _ _ _ (by simp [vvalid, graph, leafOld]) leafAdded
example (x : Nat) (p : List Edge) (hp : EP leafNew 2 p x) (hn : (1, 2) ∉ p) : x = 2 :=
  addEdge_no_epath_from_new_without_edge _ _ _ _ _ (by simp [vvalid, graph, leafOld]) leafAdded p x hp hn
example (x : Nat) (p : List Edge) (hp : EP leafNew x p 2) (hn : (1, 2) ∉ p) : x = 2 :=
  addEdge_no_epath_to_new_without_edge _ _ _ _ _ (by simp [vvalid, graph, leafOld]) leafAdded x p hp hn
example (p : List Edge) (hp : SEP leafNew 0 p 1) : (1, 2) ∉ p :=
  addEdge_simple_epath_old_endpoints_not_in_new_edge _ _ _ _ _
    (by simp [vvalid, graph, leafOld]) (by simp [evalid, graph, leafOld]) leafAdded 0 p 1 (by decide) (by decide) hp
example (x : Nat) (p : List Edge) (hp : SEP leafNew x p x) : (1, 2) ∉ p :=
  addEdge_simple_cycle_not_in_new_edge _ _ _ _ _ (by simp [vvalid, graph, leafOld])
    (by simp [vvalid, graph, leafOld]) (by simp [evalid, graph, leafOld]) leafAdded x p hp

private theorem backtrack : EP leafNew 1 [(1, 2), (1, 2)] 1 :=
  valid_epath_cons _ _ _ _ _ _ newStep (valid_epath_single _ _ _ _ (step_sym _ _ _ _ newStep))
example : ¬SEP leafNew 1 [(1, 2), (1, 2)] 1 := by intro h; have := h.2; simp at this
example : EP leafNew 1 [(1, 2), (1, 2)] 1 ∧ (1, 2) ∈ [(1, 2), (1, 2)] := ⟨backtrack, by simp⟩
example : EP leafNew 2 [] 2 := valid_epath_empty _ _
example : ¬EP leafNew 2 [] 1 := by intro h; have := valid_epath_nil_inv _ _ _ h; omega

example : [2, 1, 0].Perm [2, 0, 1] :=
  addEdge_vlist_permutation _ _ _ _ _ (by simp [vvalid, graph, leafOld]) (by simp [vvalid, graph, leafOld]) leafAdded
    [0, 1] [2, 1, 0] (by decide) (fun _ => Iff.rfl) (by decide) (fun _ => Iff.rfl)
example : [(0, 1), (1, 2)].Perm [(1, 2), (0, 1)] :=
  addEdge_elist_permutation _ _ _ _ _ (by simp [evalid, graph, leafOld]) leafAdded
    [(0, 1)] [(0, 1), (1, 2)] (by decide) (fun _ => Iff.rfl) (by decide)
    (fun a => by simp [evalid, graph, leafNew, or_comm])

private theorem triangle01 : step_aux triangleOld (0, 1) 0 1 := ⟨by simp [triangleOld], Or.inl rfl⟩
private theorem triangle12 : step_aux triangleOld (1, 2) 1 2 := ⟨by simp [triangleOld], Or.inl rfl⟩
private theorem cycle : SEP triangleNew 0 [(0, 1), (1, 2), (0, 2)] 0 := by
  refine ⟨?_, by decide⟩
  exact valid_epath_cons _ _ _ _ _ _ (addEdge2_old_step _ _ _ _ _ triangleAdded _ _ _ triangle01)
    (valid_epath_cons _ _ _ _ _ _ (addEdge2_old_step _ _ _ _ _ triangleAdded _ _ _ triangle12)
      (valid_epath_single _ _ _ _ (addEdge2_new_step_vu _ _ _ _ _ triangleAdded)))
example : ∃ q, SEP triangleOld 0 q 2 ∧ ∀ a, a ∈ q ↔ a ∈ [(0, 1), (1, 2), (0, 2)] ∧ a ≠ (0, 2) :=
  addEdge2_cycle_without_new_edge_simple _ _ (g_valid2 := trivial) _ _ _
    (by simp [evalid, graph, triangleOld]) triangleAdded _ _ cycle (by simp)
example : ∃ q, SEP triangleOld 0 q 2 ∧ ∀ a, a ∈ q ↔ a ∈ [(0, 2), (1, 2), (0, 1)] ∧ a ≠ (0, 2) := by
  have revcycle : SEP triangleNew 0 [(0, 2), (1, 2), (0, 1)] 0 :=
    ⟨valid_epath_rev _ _ _ _ cycle.1, by decide⟩
  exact addEdge2_cycle_without_new_edge_simple _ _ (g_valid2 := trivial) _ _ _
    (by simp [evalid, graph, triangleOld]) triangleAdded _ _ revcycle (by simp)
example : (bijective_listV triangleNew).Perm (bijective_listV triangleOld) :=
  addEdge2_vlist_permutation _ _ (g_valid1 := trivial) (g_valid2 := trivial) _ _ _
    (by simp [vvalid, graph, triangleOld]) (by simp [vvalid, graph, triangleOld]) triangleAdded
example : (bijective_listE triangleNew).Perm ((0, 2) :: bijective_listE triangleOld) :=
  addEdge2_elist_permutation _ _ (g_valid1 := trivial) (g_valid2 := trivial) _ _ _
    (by simp [evalid, graph, triangleOld]) triangleAdded

end GraphLibTests.SubgraphBehavior
