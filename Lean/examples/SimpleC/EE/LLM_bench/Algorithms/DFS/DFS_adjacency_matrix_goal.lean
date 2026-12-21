import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program
import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_lib
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program
open SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_lib
open MonadLib MonadLib.StateRelMonad
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance DFS_adjacency_matrix_goalSacContext : SacContext := ⟨naive_C_Rules⟩

local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
private abbrev generatedRules : AggregateRules :=
  { toSeparationLogicSig := SacContext.rules,
    Arch := SacContext.arch, Endian := SacContext.endian }

private noncomputable abbrev generatedStoreString := generatedRules.store_string
private noncomputable abbrev generatedStoreStringLit := generatedRules.store_stringLit
private noncomputable abbrev charArray := naive_C_Rules.CharArray
private noncomputable abbrev charArray2 := naive_C_Rules.CharArray2
private noncomputable abbrev charArray3 := naive_C_Rules.CharArray3
private noncomputable abbrev charPtrArray2 := naive_C_Rules.CharPtrArray2
private noncomputable abbrev ucharArray := naive_C_Rules.UCharArray
private noncomputable abbrev ucharArray2 := naive_C_Rules.UCharArray2
private noncomputable abbrev ucharArray3 := naive_C_Rules.UCharArray3
private noncomputable abbrev ucharPtrArray2 := naive_C_Rules.UCharPtrArray2
private noncomputable abbrev shortArray := naive_C_Rules.ShortArray
private noncomputable abbrev shortArray2 := naive_C_Rules.ShortArray2
private noncomputable abbrev shortArray3 := naive_C_Rules.ShortArray3
private noncomputable abbrev shortPtrArray2 := naive_C_Rules.ShortPtrArray2
private noncomputable abbrev ushortArray := naive_C_Rules.UShortArray
private noncomputable abbrev ushortArray2 := naive_C_Rules.UShortArray2
private noncomputable abbrev ushortArray3 := naive_C_Rules.UShortArray3
private noncomputable abbrev ushortPtrArray2 := naive_C_Rules.UShortPtrArray2
private noncomputable abbrev intArray := naive_C_Rules.IntArray
private noncomputable abbrev intArray2 := naive_C_Rules.IntArray2
private noncomputable abbrev intArray3 := naive_C_Rules.IntArray3
private noncomputable abbrev intPtrArray2 := naive_C_Rules.IntPtrArray2
private noncomputable abbrev uintArray := naive_C_Rules.UIntArray
private noncomputable abbrev uintArray2 := naive_C_Rules.UIntArray2
private noncomputable abbrev uintArray3 := naive_C_Rules.UIntArray3
private noncomputable abbrev uintPtrArray2 := naive_C_Rules.UIntPtrArray2
private noncomputable abbrev int64Array := naive_C_Rules.Int64Array
private noncomputable abbrev int64Array2 := naive_C_Rules.Int64Array2
private noncomputable abbrev int64Array3 := naive_C_Rules.Int64Array3
private noncomputable abbrev int64PtrArray2 := naive_C_Rules.Int64PtrArray2
private noncomputable abbrev uint64Array := naive_C_Rules.UInt64Array
private noncomputable abbrev uint64Array2 := naive_C_Rules.UInt64Array2
private noncomputable abbrev uint64Array3 := naive_C_Rules.UInt64Array3
private noncomputable abbrev uint64PtrArray2 := naive_C_Rules.UInt64PtrArray2
private noncomputable abbrev boolArray := naive_C_Rules.BoolArray
private noncomputable abbrev boolArray2 := naive_C_Rules.BoolArray2
private noncomputable abbrev boolArray3 := naive_C_Rules.BoolArray3
private noncomputable abbrev int128Array := naive_C_Rules.Int128Array
private noncomputable abbrev int128Array2 := naive_C_Rules.Int128Array2
private noncomputable abbrev int128Array3 := naive_C_Rules.Int128Array3
private noncomputable abbrev uint128Array := naive_C_Rules.UInt128Array
private noncomputable abbrev uint128Array2 := naive_C_Rules.UInt128Array2
private noncomputable abbrev uint128Array3 := naive_C_Rules.UInt128Array3
private noncomputable abbrev floatArray := naive_C_Rules.FloatArray
private noncomputable abbrev floatArray2 := naive_C_Rules.FloatArray2
private noncomputable abbrev floatArray3 := naive_C_Rules.FloatArray3
private noncomputable abbrev doubleArray := naive_C_Rules.DoubleArray
private noncomputable abbrev doubleArray2 := naive_C_Rules.DoubleArray2
private noncomputable abbrev doubleArray3 := naive_C_Rules.DoubleArray3
private noncomputable abbrev longDoubleArray := naive_C_Rules.LongDoubleArray
private noncomputable abbrev longDoubleArray2 := naive_C_Rules.LongDoubleArray2
private noncomputable abbrev longDoubleArray3 := naive_C_Rules.LongDoubleArray3
private noncomputable abbrev ptrArray := naive_C_Rules.PtrArray
private noncomputable abbrev ptrArray2 := naive_C_Rules.PtrArray2
private noncomputable abbrev ptrArray3 := naive_C_Rules.PtrArray3
private noncomputable abbrev ptrPtrArray2 := naive_C_Rules.PtrPtrArray2
private noncomputable abbrev store_string := naive_C_Rules.store_string

private noncomputable abbrev store_stringLit := naive_C_Rules.store_stringLit

noncomputable def dfs_adjacency_matrix_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs_adjacency_matrix_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  ((( &( "neighbor" ) )) # Int |->_)
  ** (intArray.full visited_2 vertex_count_2 ((@replace_Znth Int) (vertex) (1) (values)))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dfs_adjacency_matrix_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  “ (((vertex * vertex_count_2) + neighbor) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((vertex * vertex_count_2) + neighbor)) ”
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  “ (((vertex * vertex_count_2) + neighbor) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((vertex * vertex_count_2) + neighbor)) ”
)

noncomputable def dfs_adjacency_matrix_safety_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  “ (((vertex * vertex_count_2) + neighbor) <= INT_MAX) ”

noncomputable def dfs_adjacency_matrix_safety_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  “ ((INT_MIN) <= ((vertex * vertex_count_2) + neighbor)) ”

noncomputable def dfs_adjacency_matrix_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  “ ((vertex * vertex_count_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (vertex * vertex_count_2)) ”
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  “ ((vertex * vertex_count_2) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (vertex * vertex_count_2)) ”
)

noncomputable def dfs_adjacency_matrix_safety_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  “ ((vertex * vertex_count_2) <= INT_MAX) ”

noncomputable def dfs_adjacency_matrix_safety_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  “ ((INT_MIN) <= (vertex * vertex_count_2)) ”

noncomputable def dfs_adjacency_matrix_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH2 : (neighbor < vertex_count_2)) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : ((0 : Int) < vertex_count_2)) (PreH5 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor <= vertex_count_2)) (PreH11 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH12 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH14 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (intArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dfs_adjacency_matrix_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH3 : (neighbor < vertex_count_2)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : ((0 : Int) <= neighbor)) (PreH11 : (neighbor <= vertex_count_2)) (PreH12 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH13 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (intArray.full visited_2 vertex_count_2 values1)
  ** (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (intArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dfs_adjacency_matrix_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH10 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set2)) (PreH11 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH12 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
|--
  “ ((neighbor + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (neighbor + 1)) ”

noncomputable def dfs_adjacency_matrix_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH10 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set2)) (PreH11 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH12 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs_adjacency_matrix_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values)
)

noncomputable def dfs_adjacency_matrix_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  (intArray.full visited_2 vertex_count_2 ((@replace_Znth Int) (vertex) (1) (values)))
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
|--
  EX visited_set1 : (Int -> Prop), EX values1 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (0 : Int) visited_set1) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set1) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
) ∨
(
forall (g : G) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  TT && emp 
|--
  EX visited_set1 : (Int -> Prop),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (ZSimpleGraph.vertex_count (g))) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (0 : Int) visited_set1) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g ((@replace_Znth Int) (vertex) (1) (values)) visited_set1) ”
  &&  emp
)

noncomputable def dfs_adjacency_matrix_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth neighbor values1 (0 : Int)) = (0 : Int))) (PreH2 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH3 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH4 : (neighbor < vertex_count_2)) (PreH5 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH6 : ((0 : Int) < vertex_count_2)) (PreH7 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH8 : ((0 : Int) <= vertex)) (PreH9 : (vertex < vertex_count_2)) (PreH10 : (ZSimpleGraph.vertex_valid g vertex)) (PreH11 : ((0 : Int) <= neighbor)) (PreH12 : (neighbor <= vertex_count_2)) (PreH13 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH14 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH15 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH16 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (intArray.full visited_2 vertex_count_2 values1)
  ** (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (intArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
|--
  EX call_visited_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ (ZSimpleGraph.graph_step g vertex neighbor) ” &&
  “ ¬((call_visited_set neighbor)) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g call_visited_set)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : ((Znth neighbor values1 (0 : Int)) = (0 : Int))) (PreH4 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH6 : (neighbor < vertex_count_2)) (PreH7 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH8 : ((0 : Int) < vertex_count_2)) (PreH9 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH10 : ((0 : Int) <= vertex)) (PreH11 : (vertex < vertex_count_2)) (PreH12 : (ZSimpleGraph.vertex_valid g vertex)) (PreH13 : ((0 : Int) <= neighbor)) (PreH14 : (neighbor <= vertex_count_2)) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (intArray.full visited_2 vertex_count_2 values1)
  ** (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (intArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
|--
  EX call_visited_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ (ZSimpleGraph.graph_step g vertex neighbor) ” &&
  “ ¬((call_visited_set neighbor)) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g call_visited_set)
)

noncomputable def dfs_adjacency_matrix_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (call_visited_set : (Int -> Prop)) (neighbor : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyMatrix.visited_extension call_visited_set bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH13 : (ZSimpleGraph.graph_step g vertex neighbor)) (PreH14 : ¬((call_visited_set neighbor))) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set)) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g bind_visited_set)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (call_visited_set : (Int -> Prop)) (neighbor : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyMatrix.visited_extension call_visited_set bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH13 : (ZSimpleGraph.graph_step g vertex neighbor)) (PreH14 : ¬((call_visited_set neighbor))) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set)) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g bind_visited_set)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
)

noncomputable def dfs_adjacency_matrix_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) = (0 : Int))) (PreH2 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH3 : (neighbor < vertex_count_2)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : ((0 : Int) <= neighbor)) (PreH11 : (neighbor <= vertex_count_2)) (PreH12 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH13 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (intArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) = (0 : Int))) (PreH4 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH5 : (neighbor < vertex_count_2)) (PreH6 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH7 : ((0 : Int) < vertex_count_2)) (PreH8 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH9 : ((0 : Int) <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : ((0 : Int) <= neighbor)) (PreH13 : (neighbor <= vertex_count_2)) (PreH14 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH15 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH17 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (intArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
|--
  EX visited_set2 : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
)

noncomputable def dfs_adjacency_matrix_entail_wit_4_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : ((Znth neighbor values1 (0 : Int)) ≠ (0 : Int))) (PreH2 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH3 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH4 : (neighbor < vertex_count_2)) (PreH5 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH6 : ((0 : Int) < vertex_count_2)) (PreH7 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH8 : ((0 : Int) <= vertex)) (PreH9 : (vertex < vertex_count_2)) (PreH10 : (ZSimpleGraph.vertex_valid g vertex)) (PreH11 : ((0 : Int) <= neighbor)) (PreH12 : (neighbor <= vertex_count_2)) (PreH13 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH14 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH15 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH16 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (intArray.full visited_2 vertex_count_2 values1)
  ** (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (intArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) >= INT_MIN)) (PreH3 : ((Znth neighbor values1 (0 : Int)) ≠ (0 : Int))) (PreH4 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH5 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH6 : (neighbor < vertex_count_2)) (PreH7 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH8 : ((0 : Int) < vertex_count_2)) (PreH9 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH10 : ((0 : Int) <= vertex)) (PreH11 : (vertex < vertex_count_2)) (PreH12 : (ZSimpleGraph.vertex_valid g vertex)) (PreH13 : ((0 : Int) <= neighbor)) (PreH14 : (neighbor <= vertex_count_2)) (PreH15 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH16 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (intArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
|--
  EX visited_set2 : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
)

noncomputable def dfs_adjacency_matrix_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH10 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set2)) (PreH11 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH12 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
|--
  EX visited_set1 : (Int -> Prop), EX values1 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= (neighbor + 1)) ” &&
  “ ((neighbor + 1) <= vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set1) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set1) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
) ∨
(
forall (g : G) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH10 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set2)) (PreH11 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH12 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  TT && emp 
|--
  EX visited_set1 : (Int -> Prop),
  “ ((0 : Int) <= (neighbor + 1)) ” &&
  “ ((neighbor + 1) <= (ZSimpleGraph.vertex_count (g))) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex (neighbor + 1) visited_set1) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set1) ”
  &&  emp
)

noncomputable def dfs_adjacency_matrix_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g low_visited_set)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g low_visited_set)
)

noncomputable def dfs_adjacency_matrix_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values)
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (((visited_2 + (vertex * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i visited_2 vertex (0 : Int) vertex_count_2 values)
  ** (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)

noncomputable def dfs_adjacency_matrix_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  “ (DFSAdjacencyMatrix.adjacency_matrix_model g rows) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor <= vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set1) ”
  &&  (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (intArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values1)

noncomputable def dfs_adjacency_matrix_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (DFSAdjacencyMatrix.adjacency_matrix_model g rows)) (PreH3 : (neighbor < vertex_count_2)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : ((0 : Int) <= neighbor)) (PreH11 : (neighbor <= vertex_count_2)) (PreH12 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1)) (PreH13 : (DFSAdjacencyMatrix.visited_extension visited_set visited_set1)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (intArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  “ (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int))) ≠ (0 : Int)) ” &&
  “ (DFSAdjacencyMatrix.adjacency_matrix_model g rows) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor <= vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor visited_set1) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set1) ”
  &&  (((visited_2 + (neighbor * sizeof(INT)))) # Int |-> ((Znth neighbor values1 (0 : Int))))
  ** (intArray.missing_i visited_2 neighbor (0 : Int) vertex_count_2 values1)
  ** (((matrix + (((vertex * vertex_count_2) + neighbor) * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) ((Znth vertex rows __default)) ((0 : Int)))))
  ** (intArray.missing_i (matrix + ((vertex * vertex_count_2) * sizeof(INT))) neighbor (0 : Int) vertex_count_2 (Znth vertex rows __default))
  ** (intArray2.missing_i matrix vertex (0 : Int) vertex_count_2 vertex_count_2 rows)

noncomputable def dfs_adjacency_matrix_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (call_visited_set : (Int -> Prop)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : ((vertex_count_2 * vertex_count_2) < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH10 : (ZSimpleGraph.graph_step g vertex neighbor)) (PreH11 : ¬((call_visited_set neighbor))) (PreH12 : (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set)) (PreH13 : (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X)) ,
  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g call_visited_set)
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ (ZSimpleGraph.graph_step g vertex neighbor) ” &&
  “ ¬((call_visited_set neighbor)) ” &&
  “ (DFSAdjacencyMatrix.processed_neighbors g vertex neighbor call_visited_set) ” &&
  “ (DFSAdjacencyMatrix.visited_extension visited_set call_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix.dfs_continue (g) (vertex)))) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g call_visited_set)

noncomputable def dfs_adjacency_matrix_low_level_spec_entail_bind_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (B : Type) (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (c : (Unit -> ( MonadLib.StateRelMonad.M  (Int -> Prop) (B)))) (X : ((B) -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit (B)) ((DFSAdjacencyMatrix.dfs_program (g) (vertex))) (c)) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g visited_set))
|--
  EX g_2 : G,
  EX rows_2 : (List (List Int)),
  EX visited_set_2 : (Int -> Prop),
  EX X_2 : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set_2)) (DFSAdjacencyMatrix.dfs_program (g_2) (vertex)) X_2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows_2)
  ** (DFSAdjacencyMatrix.visited visited_2 g_2 visited_set_2))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix.visited_extension visited_set_2 low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X_2) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows_2)
  ** (DFSAdjacencyMatrix.visited visited_2 g_2 low_visited_set))
  -*
  (EX bind_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix.visited_extension visited_set bind_visited_set) ” &&
  “ (bind_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) (B))) (c) ( Unit.unit )) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g bind_visited_set)))

noncomputable def dfs_adjacency_matrix_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (initial_visited_set : (Int -> Prop)) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (EX rows_2 : (List (List Int)),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix.empty_visited initial_visited_set) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows_2)
  ** (DFSAdjacencyMatrix.visited visited_2 g initial_visited_set))
|--
  EX g_2 : G,
  EX rows : (List (List Int)),
  EX visited_set : (Int -> Prop),
  EX X : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ ((vertex_count_2 * vertex_count_2) < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix.dfs_program (g_2) (vertex)) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g_2 visited_set))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g_2)) matrix rows)
  ** (DFSAdjacencyMatrix.visited visited_2 g_2 low_visited_set))
  -*
  (EX high_visited_set : (Int -> Prop), EX rows_3 : (List (List Int)),
  “ forall (v : Int), ((high_visited_set v) -> (DFSAdjacencyMatrix.graph_reachable g vertex v)) ” &&
  “ forall (v : Int), ((DFSAdjacencyMatrix.graph_reachable g vertex v) -> (high_visited_set v)) ”
  &&  (GraphMatrixFlat.store_graph vertex_count_2 (DFSAdjacencyMatrix.adjacency_matrix_model (g)) matrix rows_3)
  ** (DFSAdjacencyMatrix.visited visited_2 g high_visited_set)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_dfs_adjacency_matrix_safety_wit_1 : dfs_adjacency_matrix_safety_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_safety_wit_2 : dfs_adjacency_matrix_safety_wit_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_safety_wit_5 : dfs_adjacency_matrix_safety_wit_5 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_safety_wit_6 : dfs_adjacency_matrix_safety_wit_6 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_safety_wit_7 : dfs_adjacency_matrix_safety_wit_7 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_safety_wit_8 : dfs_adjacency_matrix_safety_wit_8 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_partial_solve_wit_1 : dfs_adjacency_matrix_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_partial_solve_wit_2 : dfs_adjacency_matrix_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_partial_solve_wit_3 : dfs_adjacency_matrix_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_partial_solve_wit_4 : dfs_adjacency_matrix_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_safety_wit_3 : dfs_adjacency_matrix_safety_wit_3 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_safety_wit_4 : dfs_adjacency_matrix_safety_wit_4 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_entail_wit_1 : dfs_adjacency_matrix_entail_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_entail_wit_2 : dfs_adjacency_matrix_entail_wit_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_entail_wit_3 : dfs_adjacency_matrix_entail_wit_3 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_entail_wit_4_1 : dfs_adjacency_matrix_entail_wit_4_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_entail_wit_4_2 : dfs_adjacency_matrix_entail_wit_4_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_entail_wit_4_3 : dfs_adjacency_matrix_entail_wit_4_3 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_entail_wit_5 : dfs_adjacency_matrix_entail_wit_5 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_return_wit_1 : dfs_adjacency_matrix_return_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_low_level_spec_entail_bind_spec : dfs_adjacency_matrix_low_level_spec_entail_bind_spec (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_low_level_spec_entail_high_level_spec : dfs_adjacency_matrix_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_goal
