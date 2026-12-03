import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_lib
import SimpleC.SL.GraphLib
import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_lib
open AUXLib MonadLib.StateRelMonad
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.SL.GraphLibCore.GraphLibCoreSig SimpleC.SL.GraphLib.GraphLibSig
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
namespace GraphMatrixFlat
export SimpleC.EE.QCP_demos_LLM.GraphMatrixFlat (store_graph)
end GraphMatrixFlat
abbrev G := ZSimpleGraph.G
abbrev applyf := @DFS_adjacency_matrix_2Darray_lib.applyf
namespace DFSAdjacencyMatrix
open ZSimpleGraph
def BooleanGraph : BOOLEAN_MATRIX_GRAPH where
  G:=ZSimpleGraph.G
  vertex_count:=ZSimpleGraph.vertex_count
  graph_wf:=ZSimpleGraph.graph_wf
  vertex_valid:=ZSimpleGraph.vertex_valid
  graph_step:=ZSimpleGraph.graph_step
  vertex_valid_count:=fun _ _ _ h=>h
noncomputable abbrev MatrixGraph := BooleanIntMatrixGraphModelLib
  SimpleC.SL.CArch.Arch32 SimpleC.SL.CArch.BigEndian naive_C_Rules {} {} BooleanGraph
def matrix_layout (g:G) (rows:List (List Int)) : matrix_layout Int := mkMatrixLayout Int (vertex_count g) rows
abbrev dfs_program := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.dfs_program
abbrev graph_reachable := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.graph_reachable
abbrev dfs_loop := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.dfs_loop
abbrev dfs_continue := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.dfs_continue
abbrev processed_neighbors := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.processed_neighbors
abbrev visited_extension := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited_extension
abbrev empty_visited := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.empty_visited
noncomputable def adjacency_matrix_model (g:G) (rows:List (List Int)) : Prop := MatrixGraph.model g (matrix_layout g rows)
noncomputable abbrev visited := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited
end DFSAdjacencyMatrix
open DFSAdjacencyMatrix ZSimpleGraph

theorem model_equiv (g:G) (rows:List (List Int)) :
    adjacency_matrix_model g rows ↔ DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows := by
  change (graph_wf g ∧ vertex_count g=vertex_count g ∧
    (Zlength rows=vertex_count g ∧ ∀i,vertex_valid g i→Zlength (Znth i rows [])=vertex_count g) ∧
    (∀i j,vertex_valid g i→vertex_valid g j→Znth j (Znth i rows []) 0=0 ∨ Znth j (Znth i rows []) 0=1) ∧
    (∀i j,vertex_valid g i→vertex_valid g j→(Znth j (Znth i rows []) 0=1↔graph_step g i j))) ↔ _
  constructor
  · rintro ⟨hw,_,⟨hlen,hrows⟩,hbits,hedges⟩
    refine ⟨hw,hlen,?_,fun i j hi hj=>⟨hbits i j hi hj,hedges i j hi hj⟩⟩
    apply (Forall_Znth _ [] rows).mpr
    intro i hi
    apply hrows;change 0≤i ∧ i<vertex_count g;rw[←hlen];exact hi
  · rintro ⟨hw,hlen,hrows,hcells⟩
    refine ⟨hw,rfl,⟨hlen,?_⟩,(fun i j hi hj=>(hcells i j hi hj).1),(fun i j hi hj=>(hcells i j hi hj).2)⟩
    intro i hi
    apply (Forall_Znth _ [] rows).mp hrows i
    rw[hlen];exact hi

theorem row_length (g:G) (rows:List (List Int)) (u:Int)
    (hm:adjacency_matrix_model g rows) (hu:vertex_valid g u) :
    Zlength (Znth u rows [])=vertex_count g :=
  DFS_adjacency_matrix_2Darray_lib.row_length g rows u ((model_equiv g rows).mp hm) hu

theorem matrix_edge (g:G) (rows:List (List Int)) (u v:Int)
    (hm:adjacency_matrix_model g rows) (hu:vertex_valid g u) (hv:vertex_valid g v) :
    Znth v (Znth u rows []) 0≠0↔graph_step g u v :=
  DFS_adjacency_matrix_2Darray_lib.matrix_edge g rows u v ((model_equiv g rows).mp hm) hu hv
export DFS_adjacency_matrix_2Darray_lib (visited_bit processed_step safe_eq safe_enter safe_call safe_exit safe_result_reachable)

theorem merge_cell (addr n row col value : Int) (table : List (List Int)) (d : List Int)
    (hr : 0 ≤ row ∧ row < n) (hc : 0 ≤ col ∧ col < n) :
    (((addr+(row*n+col)*sizeof(INT)) # Int |-> value) **
      naive_C_Rules.IntArray.missing_i (addr+row*n*sizeof(INT)) col 0 n (Znth row table d) **
      naive_C_Rules.IntArray2.missing_i addr row 0 n n table) |--
    naive_C_Rules.IntArray2.full addr n n (replace_Znth row (replace_Znth col value (Znth row table d)) table) := by
  have he : addr+(row*n+col)*sizeof(INT) = addr+row*n*sizeof(INT)+col*sizeof(INT) := by ring
  rw [he]
  sep_apply (naive_C_Rules.IntArray.missing_i_merge_to_full (addr+row*n*sizeof(INT)) col n value (Znth row table d) hc)
  have ht : (naive_C_Rules.IntArray.full (addr+row*n*sizeof(INT)) n (replace_Znth col value (Znth row table d)) **
      naive_C_Rules.IntArray2.missing_i addr row 0 n n table |--
      naive_C_Rules.IntArray2.full addr n n (replace_Znth row (replace_Znth col value (Znth row table d)) table)) :=
    naive_C_Rules.IntArray2.missing_i_merge_to_full addr row n n table (replace_Znth col value (Znth row table d)) hr
  sep_apply ht
  cancel

theorem restore_cell (addr n row col : Int) (table : List (List Int)) (d : List Int)
    (hr : 0 ≤ row ∧ row < n) (hc : 0 ≤ col ∧ col < n) :
    (((addr+(row*n+col)*sizeof(INT)) # Int |-> Znth col (Znth row table d) 0) **
      naive_C_Rules.IntArray.missing_i (addr+row*n*sizeof(INT)) col 0 n (Znth row table d) **
      naive_C_Rules.IntArray2.missing_i addr row 0 n n table) |-- naive_C_Rules.IntArray2.full addr n n table := by
  simpa only [replace_Znth_Znth] using merge_cell addr n row col
    (Znth col (Znth row table d) 0) table d hr hc

theorem address_bounds (n row col:Int) (hn:0<n) (hr:0≤row ∧ row<n) (hc:0≤col ∧ col<n) :
    0≤row*n ∧ row*n≤row*n+col ∧ row*n+col<n*n := by
  have hn':0≤n := by omega
  have hmul:=mul_nonneg (show 0≤n-row-1 by omega) hn'
  refine ⟨mul_nonneg hr.1 hn',by omega,?_⟩
  nlinarith
end SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_lib
