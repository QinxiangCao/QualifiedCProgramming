import GraphLib
import GraphLibTests.SubgraphInstanceBefore
import Lean

namespace GraphLibTests.SubgraphContracts
open GraphLib Lean
universe u u1 u2 v w p

-- Reverse import order: the provider is imported after the GraphLib aggregate.
section ProviderAfterImport
open GraphLibTests.SubgraphInstanceBefore
example : (inferInstance : EListBijective Carrier Nat Nat) = directE := rfl
def afterAggregateEdges : List Nat := bijective_listE Carrier.point
example : afterAggregateEdges = [] := rfl
end ProviderAfterImport

private def looseLeft : Graph Unit Nat Nat := ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ _ => False⟩
private def looseRight : Graph Unit Nat Nat := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ _ => False⟩

example : @subgraph Unit Unit Nat Nat looseLeft looseRight () () := fun _ _ _ h => h.elim
example : ¬@subgraph2 Unit Unit Nat Nat looseLeft looseRight () () :=
  fun h => subgraph2_vertex (pg1 := looseLeft) (pg2 := looseRight) () () h 0 trivial
example : ¬@subgraph_vertex_eq Unit Unit Nat Nat looseLeft looseRight () () :=
  fun h => (subgraph_vertex (pg1 := looseLeft) (pg2 := looseRight) () () h 0).mp trivial
example : ¬(∀ e, @evalid Unit Nat Nat looseLeft () e -> @evalid Unit Nat Nat looseRight () e) :=
  fun h => h 0 trivial

private def sameCarrierOld : Graph Unit Nat Nat := ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ _ => False⟩
private def sameCarrierNew : Graph Unit Nat Nat :=
  ⟨fun _ x => x = 0 ∨ x = 1, fun _ a => a = 7,
    fun _ a x y => a = 7 ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))⟩

private theorem twoInterpretations : @addEdge Unit Unit Nat Nat sameCarrierOld sameCarrierNew () () 0 1 7 := by
  refine Build_addEdge Unit Unit Nat Nat sameCarrierOld sameCarrierNew () () 0 1 7 ?_ ?_ ?_
  all_goals intros; simp only [sameCarrierNew, sameCarrierOld, false_or]

example : @step_aux Unit Nat Nat sameCarrierNew () 7 0 1 :=
  (addEdge_step_aux (pg1 := sameCarrierOld) (pg2 := sameCarrierNew) () () 0 1 7 twoInterpretations 0 1 7).mpr
    (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
example : @step_aux Unit Nat Nat sameCarrierNew () 7 1 0 :=
  (addEdge_step_aux (pg1 := sameCarrierOld) (pg2 := sameCarrierNew) () () 0 1 7 twoInterpretations 1 0 7).mpr
    (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
example : ¬@step_aux Unit Nat Nat sameCarrierOld () 7 0 1 := id

section Classes
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]

example (f : ∀ (g : G) (u v : V) (e : E), gvalid g -> step_aux g e u v ->
    (∀ w, (∃ a, step_aux g a w v) -> u = w) ->
    ∃ h : G, gvalid h ∧ (vvalid h u ∧ ¬vvalid h v ∧ ¬evalid h e) ∧ addEdge h g u v e) :
    addLeafExist G V E := ⟨f⟩
example (f : addLeafExist G V E) (g : G) (u v : V) (e : E) (hg : gvalid g) (hs : step_aux g e u v)
    (hl : ∀ w, (∃ a, step_aux g a w v) -> u = w) :
    ∃ h : G, gvalid h ∧ (vvalid h u ∧ ¬vvalid h v ∧ ¬evalid h e) ∧ addEdge h g u v e := by
  letI := f
  exact addLeaf_valid g u v e hg hs hl
example (f : addEdgeExist G V E) (g : G) (u v : V) (e : E) (hg : gvalid g)
    (hu : vvalid g u) (hv : vvalid g v) (he : ¬evalid g e) : ∃ h : G, gvalid h ∧ addEdge g h u v e := by
  letI := f
  exact addEdge_valid g u v e hg hu hv he
example (f : addEdgeExist G V E) (g : G) (u v : V) (e : E) (hg : gvalid g)
    (hu : vvalid g u) (hv : vvalid g v) (he : evalid g e) (hs : step_aux g e u v) :
    ∃ h : G, gvalid h ∧ addEdge h g u v e ∧ (vvalid h u ∧ vvalid h v ∧ ¬evalid h e) := by
  letI := f
  exact addEdge_valid_inv g u v e hg hu hv he hs
example (f : addEdgeGValid G V E) (g h : G) (u v : V) (e : E)
    (hg : gvalid g) (ha : addEdge g h u v e) : gvalid h := by
  letI := f
  exact addEdge_gvalid g h u v e hg ha

variable [sv : StepValid G V E] [ne : NoEmptyEdge G V E] [fg : FiniteGraph G V E] [sg : SimpleGraph G V E]
example (client : VListBijective G V E) : (letI := client; (inferInstance : VListBijective G V E)) = client := rfl
example (client : EListBijective G V E) : (letI := client; (inferInstance : EListBijective G V E)) = client := rfl
example (client : VListBijective G V E) (g1 g2 : G) (hg1 : gvalid g1) (hg2 : gvalid g2)
    (u v : V) (e : E) (hu : vvalid g1 u) (hv : vvalid g1 v) (ha : addEdge g1 g2 u v e) :
    (bijective_listV (h := vlist_bijective) g2).Perm (bijective_listV (h := vlist_bijective) g1) := by
  letI := client
  exact addEdge2_vlist_permutation g1 g2 (g_valid1 := hg1) (g_valid2 := hg2) u v e hu hv ha
example (client : EListBijective G V E) (g1 g2 : G) (hg1 : gvalid g1) (hg2 : gvalid g2)
    (u v : V) (e : E) (he : ¬evalid g1 e) (ha : addEdge g1 g2 u v e) :
    (bijective_listE (h := elist_bijective) g2).Perm (e :: bijective_listE (h := elist_bijective) g1) := by
  letI := client
  exact addEdge2_elist_permutation g1 g2 (g_valid1 := hg1) (g_valid2 := hg2) u v e he ha
end Classes

private def directFunctionClass (A : Type u) : Prop := ∀ a : A, a = a
run_cmd do
  match addClass (← getEnv) ``directFunctionClass with
  | .ok _ => throwError "transparent function classes are now supported; revisit MIG-GRAPH-008"
  | .error _ => pure ()

section HigherCarriers
variable {G1 : Type u1} {G2 : Type u2} {V : Type v} {E : Type w}
  [pg1 : Graph G1 V E] [pg2 : Graph G2 V E]
example := @subgraph G1 G2 V E pg1 pg2
example := @Build_subgraph2 G1 G2 V E pg1 pg2
example := @Build_subgraph_vertex_eq G1 G2 V E pg1 pg2
example := @Build_addEdge G1 G2 V E pg1 pg2
example [ga : Graph Unit (Type v) (Type w)] [gb : Graph (Type u) (Type v) (Type w)]
    (g : Type u) (h : @subgraph Unit (Type u) (Type v) (Type w) ga gb () g) :
    ∀ x y, @step Unit (Type v) (Type w) ga () x y -> @step (Type u) (Type v) (Type w) gb g x y :=
  @sub_step' Unit (Type u) (Type v) (Type w) ga gb () g h
end HigherCarriers

end GraphLibTests.SubgraphContracts
