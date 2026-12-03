import GraphLibTests.SubgraphInstanceBefore
import GraphLib.subgraph.subgraph

namespace GraphLibTests.SubgraphInstancePriority
open GraphLib GraphLibTests.SubgraphInstanceBefore

-- The generic global instance was registered before subgraph, without letI.
example : (inferInstance : VListBijective Carrier Nat Nat) = directV := rfl
example : (inferInstance : EListBijective Carrier Nat Nat) = directE := rfl
def afterEdges : List Nat := bijective_listE Carrier.point
example : afterEdges = [] := rfl
example : afterEdges = beforeEdges := rfl

section GenericProvider
variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E] [GValid G]
  [StepValid G V E] [NoEmptyEdge G V E] [FiniteGraph G V E] [SimpleGraph G V E]
  [provided : ProvidedEdges G V E]

example : (inferInstance : EListBijective G V E) = provided.enumeration := rfl
def providedEdges (g : G) : List E := bijective_listE g
example (g : G) : providedEdges g = provided.enumeration.bijective_listE g := rfl
end GenericProvider

section Fallback
variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E] [GValid G]
  [StepValid G V E] [NoEmptyEdge G V E] [FiniteGraph G V E] [SimpleGraph G V E]

example : (inferInstance : EListBijective G V E) = elist_bijective := rfl
example : (inferInstance : VListBijective G V E) = vlist_bijective := rfl

example (g1 g2 : G) (hg1 : gvalid g1) (hg2 : gvalid g2) (u v : V) (e : E)
    (he : ¬evalid g1 e) (ha : addEdge g1 g2 u v e) :
    (bijective_listE (h := elist_bijective) g2).Perm
      (e :: bijective_listE (h := elist_bijective) g1) :=
  addEdge2_elist_permutation g1 g2 (g_valid1 := hg1) (g_valid2 := hg2) u v e he ha
end Fallback

end GraphLibTests.SubgraphInstancePriority
