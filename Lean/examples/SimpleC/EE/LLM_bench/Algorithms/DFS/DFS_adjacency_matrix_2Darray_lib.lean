import SimpleC.EE.LLM_bench.Algorithms.DFS.concrete_graphs
import AUXLib.MonotonicList
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_lib
open AUXLib MonadLib.StateRelMonad
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
abbrev G := ZSimpleGraph.G
def applyf {A B:Type} (f:A→B) (a:A) : B := f a
namespace DFSAdjacencyMatrix2Darray
open ZSimpleGraph
def dfs_program (g:G) (u:Int) : program (Int→Prop) Unit := QCPDFS.dfs (graph_step g) u
def graph_reachable (g:G) (u v:Int) : Prop := QCPDFS.Reach (graph_step g) u v
def dfs_loop (g:G) (u:Int) : program (Int→Prop) Unit :=
  whileP (fun s=>∃v,graph_step g u v ∧ ¬s v)
    (MonadLib.StateRelMonad.bind (get (fun s v=>graph_step g u v ∧ ¬s v)) (dfs_program g))
def dfs_continue (g:G) (u:Int) (_:Unit) : program (Int→Prop) Unit := dfs_loop g u
def processed_neighbors (g:G) (u upto:Int) (s:Int→Prop) : Prop :=
  s u ∧ ∀v,0≤v ∧ v<upto→graph_step g u v→s v
def visited_extension (before after:Int→Prop) : Prop := ∀v,before v→after v
def empty_visited (s:Int→Prop) : Prop := ∀v,¬s v
def adjacency_matrix_model (g:G) (rows:List (List Int)) : Prop :=
  graph_wf g ∧ Zlength rows=vertex_count g ∧ Forall (fun row=>Zlength row=vertex_count g) rows ∧
  ∀u v,vertex_valid g u→vertex_valid g v→
    (Znth v (Znth u rows []) 0=0 ∨ Znth v (Znth u rows []) 0=1) ∧
    (Znth v (Znth u rows []) 0=1↔graph_step g u v)
noncomputable def store_graph (matrix:Int) (g:G) (rows:List (List Int)) :=
  “adjacency_matrix_model g rows” && naive_C_Rules.IntPtrArray2.full matrix (vertex_count g) rows
noncomputable def graph (matrix:Int) (g:G) := EX rows:List (List Int),store_graph matrix g rows
noncomputable def visited (ptr:Int) (g:G) (s:Int→Prop) :=
  EX values:List Int, “visited_values g values s” && naive_C_Rules.IntArray.full ptr (vertex_count g) values
end DFSAdjacencyMatrix2Darray
open DFSAdjacencyMatrix2Darray ZSimpleGraph

theorem row_length (g:G) (rows:List (List Int)) (u:Int)
    (hm:adjacency_matrix_model g rows) (hu:vertex_valid g u) :
    Zlength (Znth u rows [])=vertex_count g := by
  apply (Forall_Znth (fun row=>Zlength row=vertex_count g) [] rows).mp hm.2.2.1 u
  rw[hm.2.1];exact hu

theorem matrix_edge (g:G) (rows:List (List Int)) (u v:Int)
    (hm:adjacency_matrix_model g rows) (hu:vertex_valid g u) (hv:vertex_valid g v) :
    Znth v (Znth u rows []) 0≠0 ↔ graph_step g u v := by
  rcases hm.2.2.2 u v hu hv with ⟨h01,hi⟩
  constructor
  · intro h;exact hi.mp (h01.resolve_left h)
  · intro h;rw[hi.mpr h];decide

theorem visited_bit (g:G) (values:List Int) (s:Int→Prop) (v:Int)
    (hm:visited_values g values s) (hv:vertex_valid g v) :
    Znth v values 0≠0↔s v := by
  rcases hm.2.2 v hv with ⟨h01,hi⟩
  constructor
  · intro h;exact hi.mpr (h01.resolve_left h)
  · intro h;rw[hi.mp h];decide

theorem processed_step (g:G) (u n:Int) (s t:Int→Prop)
    (hp:processed_neighbors g u n s) (he:visited_extension s t)
    (hn:graph_step g u n→t n) : processed_neighbors g u (n+1) t := by
  refine ⟨he u hp.1,?_⟩
  intro v hv hev
  by_cases h:v=n
  · subst v;exact hn hev
  · exact he v (hp.2 v ⟨hv.1,by omega⟩ hev)

theorem safe_eq {S A:Type} (s:S) (p:program S A) (X:A→S→Prop) :
    safeExec (Eq s) p X ↔ safe s p X := by
  constructor
  · rintro ⟨t,rfl,h⟩;exact h
  · intro h;exact ⟨s,rfl,h⟩

theorem safe_enter (g:G) (u:Int) (s:Int→Prop) (X:Unit→(Int→Prop)→Prop)
    (hs:safeExec (Eq s) (dfs_program g u) X) :
    safeExec (Eq (fun v=>s v ∨ v=u)) (dfs_loop g u) X := by
  apply (safe_eq _ _ _).mpr
  have h: safe s (QCPDFS.dfs (graph_step g) u) X := (safe_eq _ _ _).mp hs
  rw[QCPDFS.dfs_unfold] at h
  intro a t ht
  exact h a t ⟨(),_,rfl,ht⟩

theorem safe_call (g:G) (u v:Int) (s:Int→Prop) (X:Unit→(Int→Prop)→Prop)
    (hs:safeExec (Eq s) (dfs_loop g u) X) (he:graph_step g u v) (hn:¬s v) :
    safeExec (Eq s) (MonadLib.StateRelMonad.bind (dfs_program g v) (dfs_continue g u)) X := by
  apply (safe_eq _ _ _).mpr
  have h: safe s (dfs_loop g u) X := (safe_eq _ _ _).mp hs
  intro a t ht
  rcases ht with ⟨b,mid,hdfs,hloop⟩
  apply h a t
  apply (while_unfold _ _ s a t).mpr
  exact Or.inl ⟨(),s,⟨⟨v,he,hn⟩,rfl⟩,b,mid,⟨v,s,⟨⟨he,hn⟩,rfl⟩,hdfs⟩,hloop⟩

theorem safe_exit (g:G) (u:Int) (s:Int→Prop) (X:Unit→(Int→Prop)→Prop)
    (hs:safeExec (Eq s) (dfs_loop g u) X) (hc:∀v,graph_step g u v→s v) :
    safeExec (Eq s) (ret ()) X := by
  apply (safe_eq _ _ _).mpr
  intro a t ht
  rcases ht with ⟨rfl,rfl⟩
  apply (safe_eq _ _ _).mp hs () s
  apply (while_unfold _ _ s () s).mpr
  refine Or.inr ⟨(),s,⟨?_,rfl⟩,rfl,rfl⟩
  rintro ⟨v,hv,hn⟩;exact hn (hc v hv)

theorem safe_result_reachable (g:G) (u:Int) (s t:Int→Prop)
    (he:empty_visited s)
    (hs:safeExec (Eq t) (ret ()) (result_state (Eq s) (dfs_program g u))) :
    ∀v,t v↔graph_reachable g u v := by
  have h:= (safe_eq _ _ _).mp hs () t ⟨rfl,rfl⟩
  rcases h with ⟨s0,rfl,hr⟩
  exact QCPDFS.dfs_reachable _ _ _ _ _ he hr
end SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_lib
