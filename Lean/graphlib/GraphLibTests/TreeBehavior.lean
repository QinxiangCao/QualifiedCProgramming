import GraphLib.undirected.tree
import GraphLibTests.SubgraphBehavior

namespace GraphLibTests.TreeBehavior
open GraphLib GraphLib.undirected.tree AUXLib MaxMinLib
open GraphLibTests.PathGroupBehavior (Edge Trail)
open GraphLibTests.SubgraphBehavior

private def canonicalTree {G V E P : Type} [Graph G V E] [GValid G] [Path G V E P] : Tree G V E P where
  tree g := connected g ∧ ¬∃ x es, es ≠ [] ∧ is_simple_epath (P := P) g x es x
  tree_connected _ := And.left
  tree_no_curcuit _ := And.right
  tree_decide _ hc hn := ⟨hc, hn⟩

section Network
local instance : Tree Network Nat Edge (Trail Network) := canonicalTree
local notation "EP" => valid_epath (P := Trail Network)
local notation "SEP" => is_simple_epath (P := Trail Network)
local notation "TR" => tree (P := Trail Network)

example : Prop := tree leafNew
example : Prop := parent_edge_rel leafNew 0 2 (1,2)
example : tree leafNew = TR leafNew := rfl

private def point : Network := ⟨[0], [], by simp, by simp⟩
private theorem pointTree : TR point := by
  constructor
  · intro x y hx hy
    have hx : x = 0 := List.mem_singleton.mp hx
    have hy : y = 0 := List.mem_singleton.mp hy
    subst x; subst y
    exact ⟨0, rfl⟩
  · rintro ⟨x, es, hn, hp⟩
    cases es with
    | nil => exact hn rfl
    | cons e es =>
      obtain ⟨y, hs, _⟩ := valid_epath_cons_inv point x e es x hp.1
      exact List.not_mem_nil hs.1

private theorem pointAdded : addEdge point leafOld 0 1 (0, 1) := by
  constructor
  · intro x
    change x ∈ [0,1] ↔ x ∈ [0] ∨ x = 0 ∨ x = 1
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · intro e
    change e ∈ [(0,1)] ↔ e ∈ [] ∨ e = (0,1)
    simp only [List.mem_singleton, List.not_mem_nil, false_or]
  · intro x y e
    change (e ∈ [(0,1)] ∧ (e = (x,y) ∨ e = (y,x))) ↔
      (e ∈ [] ∧ (e = (x,y) ∨ e = (y,x))) ∨
        (e = (0,1) ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
    simp only [List.mem_singleton, List.not_mem_nil, false_and, false_or]
    constructor
    · rintro ⟨rfl, h | h⟩
      · exact ⟨rfl, Or.inl ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩⟩
      · exact ⟨rfl, Or.inr ⟨(Prod.mk.inj h).2.symm, (Prod.mk.inj h).1.symm⟩⟩
    · rintro ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨rfl, Or.inr rfl⟩

private theorem oldTree : TR leafOld := addEdge_tree point leafOld (g_valid1 := trivial)
  (Hu := by change 0 ∈ [0]; decide) (Hv := by change 1 ∉ [0]; decide)
  (He := by change (0,1) ∉ ([] : List Edge); decide) pointAdded pointTree
private theorem newTree : TR leafNew := addEdge_tree leafOld leafNew (g_valid1 := trivial)
  (Hu := by change 1 ∈ [0,1]; decide) (Hv := by change 2 ∉ [0,1]; decide)
  (He := by change (1,2) ∉ [(0,1)]; decide) leafAdded oldTree

example : TR leafOld := deleteLeaf_tree leafOld leafNew (g_valid2 := trivial)
  (Hv := by change 2 ∉ [0,1]; decide) (He := by change (1,2) ∉ [(0,1)]; decide) leafAdded newTree
example : connected leafNew := tree_connected leafNew newTree
private theorem chain : SEP leafNew 0 [(0,1),(1,2)] 2 := by
  refine ⟨?_, by decide⟩
  exact valid_epath_cons _ _ _ _ _ _ ⟨by change (0,1) ∈ [(1,2),(0,1)]; decide, Or.inl rfl⟩
    (valid_epath_single _ _ _ _ ⟨by change (1,2) ∈ [(1,2),(0,1)]; decide, Or.inl rfl⟩)
example (es : List Edge) (hp : SEP leafNew 0 es 2) : es = [(0,1),(1,2)] :=
  tree_one_simple_epath leafNew (g_valid := trivial) (g_tree := newTree) 0 2 es _ hp chain
example : ∃ es, SEP leafNew 0 es 2 ∧ ∀ qs, SEP leafNew 0 qs 2 -> es = qs :=
  tree_unique_simple_epath leafNew (g_valid := trivial) (g_tree := newTree) 0 2
    (by change 0 ∈ [2,1,0]; decide) (by change 2 ∈ [2,1,0]; decide)
example : ¬reachable_without leafNew (1,2) 1 2 := tree_edge_is_bridge leafNew (g_valid := trivial)
  (g_tree := newTree) 1 2 (1,2) ⟨by change (1,2) ∈ [(1,2),(0,1)]; decide, Or.inl rfl⟩
example : parent_edge_rel (P := Trail Network) leafNew 0 2 (1,2) :=
  ⟨[(0,1)], 1, chain, ⟨by change (1,2) ∈ [(1,2),(0,1)]; decide, Or.inl rfl⟩⟩
example : ∃ x, is_leaf leafNew x := at_least_one_leaf leafNew (g_valid := trivial) (g_tree := newTree)
  ⟨(1,2), by change (1,2) ∈ [(1,2),(0,1)]; decide⟩
example : ∃ es, Forall2 (parent_edge_rel (P := Trail Network) leafNew 0) [1,2] es ∧
    es.Nodup ∧ Zlength es = Zlength [1,2] :=
  parent_edges_for_vertices leafNew (g_valid := trivial) (g_tree := newTree) 0 [1,2]
    (by change 0 ∈ [2,1,0]; decide) (by decide) (by
      intro x hx
      change x ∈ [2,1,0]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      omega)
example (hn : vertex_num leafNew > 0) : vertex_num leafNew - 1 = edge_num leafNew :=
  tree_size_formula0 leafNew (g_valid := trivial) (g_tree := newTree) hn
private theorem threeVertices : vertex_num leafNew = 3 := by
  classical
  have hp : (bijective_listV leafNew).Perm [2,1,0] := by
    apply List.perm_iff_count.mpr
    intro x
    have hn := bijective_listV_NoDup leafNew trivial
    have hlist : ([2,1,0] : List Nat).Nodup := by decide
    rw [hn.count, hlist.count]
    have hm : x ∈ bijective_listV leafNew ↔ x ∈ ([2,1,0] : List Nat) := bijective_vertices leafNew trivial x
    by_cases hx : x ∈ ([2,1,0] : List Nat)
    · simp only [if_pos hx, if_pos (hm.mpr hx)]
    · simp only [if_neg hx, if_neg (fun h => hx (hm.mp h))]
  have hl := hp.length_eq
  change ((bijective_listV leafNew).length : Int) = 3
  rw [hl]
  rfl
example : edge_num leafNew = 2 := by
  have hf := tree_size_formula0 leafNew (g_valid := trivial) (g_tree := newTree) (by rw [threeVertices]; decide)
  rw [threeVertices] at hf
  omega
example : ¬is_leaf point 0 := by
  rintro ⟨_, ⟨_, hs⟩, _⟩
  exact List.not_mem_nil hs.1
example : ¬is_leaf leafNew 1 := by
  rintro ⟨x, _, hu⟩
  have h0 := hu 0 ⟨(0,1), by change (0,1) ∈ [(1,2),(0,1)]; decide, Or.inl rfl⟩
  have h2 := hu 2 ⟨(1,2), by change (1,2) ∈ [(1,2),(0,1)]; decide, Or.inr rfl⟩
  omega
example : ¬TR triangleNew := by
  intro ht
  apply tree_no_curcuit triangleNew ht
  refine ⟨0, [(0,1),(1,2),(0,2)], by decide, ?_, by decide⟩
  exact valid_epath_cons _ _ _ _ _ _ ⟨by change (0,1) ∈ [(0,2),(0,1),(1,2)]; decide, Or.inl rfl⟩
    (valid_epath_cons _ _ _ _ _ _ ⟨by change (1,2) ∈ [(0,2),(0,1),(1,2)]; decide, Or.inl rfl⟩
      (valid_epath_single _ _ _ _ ⟨by change (0,2) ∈ [(0,2),(0,1),(1,2)]; decide, Or.inr rfl⟩))

local instance : EdgeWeight Network Edge := ⟨fun _ _ => some 0⟩
private theorem zeroWeight (r g : Network) : total_weight r g = some 0 := by
  change List.foldr Z_op_plus (some 0) ((bijective_listE g).map (fun _ => some 0)) = some 0
  induction bijective_listE g with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, List.foldr_cons, ih, Z_op_plus]; rfl
example : is_mst (P := Trail Network) leafNew leafNew := by
  refine ⟨⟨trivial, newTree, ⟨fun _ => Iff.rfl, fun _ _ _ h => h⟩⟩, ?_⟩
  intro h _
  change Z_op_le (total_weight leafNew leafNew) (total_weight leafNew h)
  rw [zeroWeight, zeroWeight]
  exact Z_op_le_refl _
end Network

section EmptyGraph
local instance : Graph Unit Nat Edge := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ _ => False⟩
local instance : GValid Unit := ⟨fun _ => True⟩
local instance : StepValid Unit Nat Edge := ⟨fun _ _ _ _ h => h.elim, fun _ _ _ _ h => h.elim,
  fun _ _ _ _ h => h.elim⟩
local instance : NoEmptyEdge Unit Nat Edge := ⟨fun _ _ _ h => h.elim⟩
local instance : StepUniqueUndirected Unit Nat Edge := ⟨fun _ _ _ _ _ _ _ h _ => h.elim⟩
local instance : UndirectedGraph Unit Nat Edge := ⟨fun _ _ _ _ h => h.elim⟩
local instance : EListBijective Unit Nat Edge := ⟨fun _ => [], fun _ _ => List.nodup_nil,
  fun _ _ _ => ⟨fun h => List.not_mem_nil h, fun h => h.elim⟩⟩
local instance : Tree Unit Nat Edge (Trail Unit) := canonicalTree
local instance : addEdgeExist Unit Nat Edge where
  addEdge_valid _ _ _ _ _ h _ _ := h.elim
  addEdge_valid_inv _ _ _ _ _ h _ _ _ := h.elim
local instance : EdgeWeight Unit Edge := ⟨fun _ _ => none⟩
private theorem emptyConnected : connected () := fun _ _ h _ => h.elim
example : ∃ h : Unit, gvalid h ∧ tree (P := Trail Unit) h ∧ subgraph_vertex_eq h () :=
  spanningtree_exist () (g_valid := trivial) (g_connected := emptyConnected)
example : ∃ h : Unit, is_mst (P := Trail Unit) () h :=
  connected_have_mst () (g_valid := trivial) (g_connected := emptyConnected)
example : total_weight () () = some 0 := rfl
end EmptyGraph

section ReferenceWeights
inductive WeightWorld | reference | candidate | missing | empty
private def edges : WeightWorld -> List Edge
  | .empty => []
  | _ => [(0,1), (1,2)]
local instance : Graph WeightWorld Nat Edge := ⟨fun _ _ => True, fun g e => e ∈ edges g, fun _ _ _ _ => False⟩
local instance : GValid WeightWorld := ⟨fun _ => True⟩
local instance : EListBijective WeightWorld Nat Edge := ⟨edges,
  fun g _ => by cases g <;> decide, fun _ _ _ => Iff.rfl⟩
local instance : EdgeWeight WeightWorld Edge where
  weight g e := match g with
    | .reference => if e = (0,1) then some (-7) else some 3
    | .candidate => some 99
    | .missing => none
    | .empty => some 42
example : total_weight WeightWorld.reference WeightWorld.candidate = some (-4) := rfl
example : total_weight WeightWorld.candidate WeightWorld.reference = some 198 := rfl
example : total_weight WeightWorld.missing WeightWorld.candidate = none := rfl
example : total_weight WeightWorld.missing WeightWorld.empty = some 0 := rfl
end ReferenceWeights

section CompetingTrees
inductive ChoiceGraph | whole | cheap | dear
private def choiceEdges : ChoiceGraph -> List Edge
  | .whole => [(0,1), (1,0)]
  | .cheap => [(0,1)]
  | .dear => [(1,0)]
local instance : Graph ChoiceGraph Nat Edge where
  vvalid _ x := x = 0 ∨ x = 1
  evalid g e := e ∈ choiceEdges g
  step_aux g e x y := e ∈ choiceEdges g ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))
local instance : GValid ChoiceGraph := ⟨fun _ => True⟩
local instance : StepValid ChoiceGraph Nat Edge where
  step_vvalid1 _ _ _ _ h := h.2.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  step_vvalid2 _ _ _ _ h := h.2.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  step_evalid _ _ _ _ h := h.1
local instance : EListBijective ChoiceGraph Nat Edge := ⟨choiceEdges,
  fun g _ => by cases g <;> decide, fun _ _ _ => Iff.rfl⟩
local instance : Tree ChoiceGraph Nat Edge (Trail ChoiceGraph) := canonicalTree
local notation "CTR" => tree (P := Trail ChoiceGraph)
local notation "CSEP" => is_simple_epath (P := Trail ChoiceGraph)

private theorem singleEdgeTree (g : ChoiceGraph) (e : Edge) (he : choiceEdges g = [e]) : CTR g := by
  constructor
  · intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact step_rt g 0 1 ⟨e, by change e ∈ choiceEdges g; rw [he]; simp, Or.inl ⟨rfl, rfl⟩⟩
    · exact step_rt g 1 0 ⟨e, by change e ∈ choiceEdges g; rw [he]; simp, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨x, es, hn, hp, hd⟩
    cases es with
    | nil => exact hn rfl
    | cons a rest =>
      obtain ⟨y, hs, ht⟩ := valid_epath_cons_inv g x a rest x hp
      have ha : a = e := List.mem_singleton.mp (he ▸ hs.1)
      cases rest with
      | nil =>
        have hy := valid_epath_nil_inv g y x ht
        subst y
        rcases hs.2 with h | h <;> omega
      | cons b rest =>
        obtain ⟨z, hs2, _⟩ := valid_epath_cons_inv g y b rest x ht
        have hb : b = e := List.mem_singleton.mp (he ▸ hs2.1)
        exact (List.nodup_cons.mp hd).1 (List.mem_cons.mpr (Or.inl (ha.trans hb.symm)))

private theorem wholeNotTree : ¬CTR ChoiceGraph.whole := by
  intro ht
  apply tree_no_curcuit ChoiceGraph.whole ht
  refine ⟨0, [(0,1),(1,0)], by decide, ?_, by decide⟩
  exact valid_epath_cons _ _ _ _ _ _ ⟨by decide, Or.inl ⟨rfl,rfl⟩⟩
    (valid_epath_single _ _ _ _ ⟨by decide, Or.inr ⟨rfl,rfl⟩⟩)

private theorem choiceSubgraph (g : ChoiceGraph) : subgraph_vertex_eq g ChoiceGraph.whole := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  intro x y e h
  refine ⟨?_, h.2⟩
  have hm := h.1
  cases g with
  | whole => exact hm
  | cheap => exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hm))
  | dear => exact List.mem_cons.mpr (Or.inr hm)

private theorem cheapSpanning : gvalid ChoiceGraph.cheap ∧ CTR ChoiceGraph.cheap ∧
    subgraph_vertex_eq ChoiceGraph.cheap ChoiceGraph.whole :=
  ⟨trivial, singleEdgeTree _ _ rfl, choiceSubgraph _⟩
private theorem dearSpanning : gvalid ChoiceGraph.dear ∧ CTR ChoiceGraph.dear ∧
    subgraph_vertex_eq ChoiceGraph.dear ChoiceGraph.whole :=
  ⟨trivial, singleEdgeTree _ _ rfl, choiceSubgraph _⟩

section SignedWeights
local instance : EdgeWeight ChoiceGraph Edge where
  weight g e := match g with
    | .whole => if e = (0,1) then some (-7) else some 3
    | _ => some 99
example : total_weight ChoiceGraph.whole ChoiceGraph.cheap = some (-7) := rfl
example : total_weight ChoiceGraph.whole ChoiceGraph.dear = some 3 := rfl
example : is_mst (P := Trail ChoiceGraph) ChoiceGraph.whole ChoiceGraph.cheap := by
  refine ⟨cheapSpanning, ?_⟩
  intro candidate hc
  cases candidate with
  | whole => exact (wholeNotTree hc.2.1).elim
  | cheap => change (-7 : Int) ≤ -7; omega
  | dear => change (-7 : Int) ≤ 3; omega
example : ¬is_mst (P := Trail ChoiceGraph) ChoiceGraph.whole ChoiceGraph.dear := by
  intro hm
  have bad := hm.2 ChoiceGraph.cheap cheapSpanning
  change (3 : Int) ≤ -7 at bad
  omega
end SignedWeights

section MissingWeight
local instance : EdgeWeight ChoiceGraph Edge where
  weight _ e := if e = (0,1) then none else some 3
example : is_mst (P := Trail ChoiceGraph) ChoiceGraph.whole ChoiceGraph.dear := by
  refine ⟨dearSpanning, ?_⟩
  intro candidate hc
  cases candidate with
  | whole => exact (wholeNotTree hc.2.1).elim
  | cheap => exact True.intro
  | dear => change (3 : Int) ≤ 3; omega
example : ¬is_mst (P := Trail ChoiceGraph) ChoiceGraph.whole ChoiceGraph.cheap := by
  intro hm
  exact hm.2 ChoiceGraph.dear dearSpanning
end MissingWeight
end CompetingTrees
end GraphLibTests.TreeBehavior
