import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_semantics
namespace ZSimpleGraph
open AUXLib
structure G where
  vertex_count : Int
  adjacency : Int→Int→Prop
abbrev vertex_count := G.vertex_count
abbrev adjacency := G.adjacency
def vertex_valid (g:G) (v:Int) : Prop := 0≤v ∧ v<vertex_count g
def graph_step (g:G) (u v:Int) : Prop := vertex_valid g u ∧ vertex_valid g v ∧ adjacency g u v
def graph_wf (g:G) : Prop := 0≤vertex_count g ∧ ∀v,vertex_valid g v→¬adjacency g v v
def visited_values (g:G) (values:List Int) (s:Int→Prop) : Prop :=
  Zlength values=vertex_count g ∧ (∀v,s v→vertex_valid g v) ∧
  ∀v,vertex_valid g v→(Znth v values 0=0 ∨ Znth v values 0=1) ∧ (s v↔Znth v values 0=1)
theorem visited_after (g:G) (values:List Int) (s:Int→Prop) (u:Int)
    (hs:visited_values g values s) (hu:vertex_valid g u) :
    visited_values g (replace_Znth u 1 values) (fun v=>s v ∨ v=u) := by
  rcases hs with ⟨hlen,hvalid,hval⟩
  refine ⟨?_,?_,?_⟩
  · rw[Zlength_replace_Znth];exact hlen
  · intro v hv;rcases hv with hv|rfl
    · exact hvalid v hv
    · exact hu
  · intro v hv
    have hu':0≤u ∧ u<Zlength values := by rw[hlen];exact hu
    have hv':0≤v ∧ v<Zlength values := by rw[hlen];exact hv
    by_cases he:v=u
    · subst v;rw[Znth_replace_Znth_Same 0 values u 1 hu']
      exact ⟨Or.inr rfl,⟨fun _=>rfl,fun _=>Or.inr rfl⟩⟩
    · rw[Znth_replace_Znth_Diff 0 values u v 1 hu' hv' (Ne.symm he)]
      exact ⟨(hval v hv).1,⟨fun h=>(hval v hv).2.mp (h.resolve_right he),fun h=>Or.inl ((hval v hv).2.mpr h)⟩⟩
end ZSimpleGraph
