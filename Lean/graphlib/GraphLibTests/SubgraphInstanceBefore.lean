import GraphLib.graph_basic

namespace GraphLibTests.SubgraphInstanceBefore
open GraphLib

-- Simulate a downstream module compiled before importing the derived instances.
inductive Carrier | point

instance graph : Graph Carrier Nat Nat where
  vvalid _ _ := False
  evalid _ _ := False
  step_aux _ _ _ _ := False
instance valid : GValid Carrier where
  gvalid _ := True
instance steps : StepValid Carrier Nat Nat where
  step_vvalid1 _ _ _ _ := id
  step_vvalid2 _ _ _ _ := id
  step_evalid _ _ _ _ := id
instance noEmpty : NoEmptyEdge Carrier Nat Nat where
  no_empty_edge _ _ _ h := False.elim h
instance finite : FiniteGraph Carrier Nat Nat where
  listV _ := []
  finite_vertices _ _ _ h := False.elim h
instance simple : SimpleGraph Carrier Nat Nat where
  no_multiple_edge _ _ _ _ _ _ h := False.elim h
  no_self_loop _ _ _ _ := id

instance directV : VListBijective Carrier Nat Nat where
  bijective_listV _ := []
  bijective_listV_NoDup _ _ := List.nodup_nil
  bijective_vertices _ _ _ := by simp [vvalid]
def directE : EListBijective Carrier Nat Nat where
  bijective_listE _ := []
  bijective_listE_NoDup _ _ := List.nodup_nil
  bijective_edges _ _ _ := by simp [evalid]

class ProvidedEdges (G : Type u) (V : Type v) (E : Type w) [Graph G V E] [GValid G] where
  enumeration : EListBijective G V E

instance fromProvidedEdges {G : Type u} {V : Type v} {E : Type w} [Graph G V E] [GValid G]
    [provided : ProvidedEdges G V E] : EListBijective G V E := provided.enumeration
instance storedE : ProvidedEdges Carrier Nat Nat := { enumeration := directE }

example : (inferInstance : EListBijective Carrier Nat Nat) = directE := rfl
def beforeEdges : List Nat := bijective_listE Carrier.point
example : beforeEdges = [] := rfl

end GraphLibTests.SubgraphInstanceBefore
