import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program
import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_lib
import MonadLib.StateRelMonad.safeexec_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program
open SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_lib
open MonadLib MonadLib.StateRelMonad
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance DFS_adjacency_matrix_2Darray_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def dfs_adjacency_matrix_2Darray_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X)) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs_adjacency_matrix_2Darray_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X)) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set)) ,
  ((( &( "neighbor" ) )) # Int |->_)
  ** (intArray.full visited_2 vertex_count_2 ((@replace_Znth Int) (vertex) (1) (values)))
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** (intPtrArray2.full matrix vertex_count_2 rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dfs_adjacency_matrix_2Darray_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH15 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge_exists" ) )) # Int |-> (edge_exists))
  ** (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 scan_values2)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dfs_adjacency_matrix_2Darray_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (edge_exists ≠ (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((0 : Int) <= neighbor)) (PreH8 : (neighbor < vertex_count_2)) (PreH9 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH10 : (ZSimpleGraph.vertex_valid g vertex)) (PreH11 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH12 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH14 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH15 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH16 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (intArray.full visited_2 vertex_count_2 scan_values2)
  ** ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge_exists" ) )) # Int |-> (edge_exists))
  ** (intPtrArray2.full matrix vertex_count_2 rows)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dfs_adjacency_matrix_2Darray_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
|--
  “ ((neighbor + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (neighbor + 1)) ”

noncomputable def dfs_adjacency_matrix_2Darray_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  ((( &( "matrix" ) )) # Ptr |-> (matrix))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs_adjacency_matrix_2Darray_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X)) ,
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X)) ,
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values)
)

noncomputable def dfs_adjacency_matrix_2Darray_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X)) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set)) ,
  (intArray.full visited_2 vertex_count_2 ((@replace_Znth Int) (vertex) (1) (values)))
  ** (intPtrArray2.full matrix vertex_count_2 rows)
|--
  EX visited_set1 : (Int -> Prop), EX values1 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (0 : Int) visited_set1) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set1) ”
  &&  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X)) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set)) ,
  TT && emp 
|--
  EX visited_set1 : (Int -> Prop),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (ZSimpleGraph.vertex_count (g))) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (0 : Int) visited_set1) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g ((@replace_Znth Int) (vertex) (1) (values)) visited_set1) ”
  &&  emp
)

noncomputable def dfs_adjacency_matrix_2Darray_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  EX scan_visited_set : (Int -> Prop), EX scan_values : (List Int), EX row_ptr : Int,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (ZSimpleGraph.visited_values g scan_values scan_visited_set) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ”
  &&  (intPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
  ** (((matrix + (vertex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
  ** (intArray.full visited_2 vertex_count_2 scan_values)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) (row_ptr : Int) ,
forall (__default : (List Int)),
forall (PreH1 : (neighbor < vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (intArray.full row_ptr ((@Zlength Int) ((Znth vertex rows __default))) (Znth vertex rows __default))
  ** (intPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
|--
  EX scan_visited_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (ZSimpleGraph.visited_values g values1 scan_visited_set) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ”
  &&  (intPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
)

noncomputable def dfs_adjacency_matrix_2Darray_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set : (Int -> Prop)) (scan_values : (List Int)) (row_ptr : Int) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set)) (PreH10 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set)) (PreH11 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH12 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH13 : (ZSimpleGraph.visited_values g scan_values scan_visited_set)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
  ** (intPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
  ** (((matrix + (vertex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full visited_2 vertex_count_2 scan_values)
|--
  EX scan_visited_set2 : (Int -> Prop), EX scan_values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ ((Znth neighbor ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ”
  &&  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 scan_values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (vertex : Int) (scan_visited_set : (Int -> Prop)) (scan_values : (List Int)) (row_ptr : Int) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set)) (PreH10 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set)) (PreH11 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH12 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH13 : (ZSimpleGraph.visited_values g scan_values scan_visited_set)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
  ** (intPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
  ** (((matrix + (vertex * sizeof(PTR)))) # Ptr |-> (row_ptr))
|--
  EX scan_visited_set2 : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ ((Znth neighbor ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) (0 : Int)) = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (ZSimpleGraph.visited_values g scan_values scan_visited_set2) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ”
  &&  (intPtrArray2.full matrix vertex_count_2 rows)
)

noncomputable def dfs_adjacency_matrix_2Darray_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : ((Znth neighbor scan_values2 (0 : Int)) = (0 : Int))) (PreH2 : (edge_exists ≠ (0 : Int))) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : ((0 : Int) < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (intArray.full visited_2 vertex_count_2 scan_values2)
  ** (intPtrArray2.full matrix vertex_count_2 rows)
|--
  EX call_visited_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ (ZSimpleGraph.graph_step g vertex neighbor) ” &&
  “ ¬((call_visited_set neighbor)) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g call_visited_set)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : ((Znth neighbor scan_values2 (0 : Int)) = (0 : Int))) (PreH2 : (edge_exists ≠ (0 : Int))) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : ((0 : Int) < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (intArray.full visited_2 vertex_count_2 scan_values2)
  ** (intPtrArray2.full matrix vertex_count_2 rows)
|--
  EX call_visited_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ (ZSimpleGraph.graph_step g vertex neighbor) ” &&
  “ ¬((call_visited_set neighbor)) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g call_visited_set)
)

noncomputable def dfs_adjacency_matrix_2Darray_entail_wit_6_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (call_visited_set : (Int -> Prop)) (neighbor : Int) (edge_exists : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyMatrix2Darray.visited_extension call_visited_set bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH12 : (ZSimpleGraph.vertex_valid g vertex)) (PreH13 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH14 : (ZSimpleGraph.graph_step g vertex neighbor)) (PreH15 : ¬((call_visited_set neighbor))) (PreH16 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH18 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set)) (PreH19 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set)) ,
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g bind_visited_set)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (call_visited_set : (Int -> Prop)) (neighbor : Int) (edge_exists : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyMatrix2Darray.visited_extension call_visited_set bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH12 : (ZSimpleGraph.vertex_valid g vertex)) (PreH13 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH14 : (ZSimpleGraph.graph_step g vertex neighbor)) (PreH15 : ¬((call_visited_set neighbor))) (PreH16 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH18 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set)) (PreH19 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set)) ,
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g bind_visited_set)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
)

noncomputable def dfs_adjacency_matrix_2Darray_entail_wit_6_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (edge_exists = (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((0 : Int) <= neighbor)) (PreH8 : (neighbor < vertex_count_2)) (PreH9 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH10 : (ZSimpleGraph.vertex_valid g vertex)) (PreH11 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH12 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH14 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH15 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH16 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 scan_values2)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (edge_exists = (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((0 : Int) <= neighbor)) (PreH8 : (neighbor < vertex_count_2)) (PreH9 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH10 : (ZSimpleGraph.vertex_valid g vertex)) (PreH11 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH12 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH14 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH15 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH16 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  TT && emp 
|--
  EX visited_set2 : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g scan_values2 visited_set2) ”
  &&  emp
)

noncomputable def dfs_adjacency_matrix_2Darray_entail_wit_6_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : ((Znth neighbor scan_values2 (0 : Int)) ≠ (0 : Int))) (PreH2 : (edge_exists ≠ (0 : Int))) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : ((0 : Int) < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (intArray.full visited_2 vertex_count_2 scan_values2)
  ** (intPtrArray2.full matrix vertex_count_2 rows)
|--
  EX visited_set2 : (Int -> Prop), EX values2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set2) ”
  &&  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : ((Znth neighbor scan_values2 (0 : Int)) ≠ (0 : Int))) (PreH2 : (edge_exists ≠ (0 : Int))) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : ((0 : Int) < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH11 : (ZSimpleGraph.vertex_valid g vertex)) (PreH12 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH13 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH14 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH15 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH16 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH17 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  TT && emp 
|--
  EX visited_set2 : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g scan_values2 visited_set2) ”
  &&  emp
)

noncomputable def dfs_adjacency_matrix_2Darray_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values2)
|--
  EX visited_set1 : (Int -> Prop), EX values1 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= (neighbor + 1)) ” &&
  “ ((neighbor + 1) <= vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set1) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values1 visited_set1) ”
  &&  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (vertex_count_2 : Int) (vertex : Int) (visited_set2 : (Int -> Prop)) (values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set2)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set2)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values2 visited_set2)) ,
  TT && emp 
|--
  EX visited_set1 : (Int -> Prop),
  “ ((0 : Int) <= (neighbor + 1)) ” &&
  “ ((neighbor + 1) <= (ZSimpleGraph.vertex_count (g))) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex (neighbor + 1) visited_set1) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values2 visited_set1) ”
  &&  emp
)

noncomputable def dfs_adjacency_matrix_2Darray_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g low_visited_set)
) ∨
(
forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (visited_set1 : (Int -> Prop)) (values1 : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor >= vertex_count_2)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor <= vertex_count_2)) (PreH10 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor visited_set1)) (PreH11 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set visited_set1)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set1)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (ZSimpleGraph.visited_values g values1 visited_set1)) ,
  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values1)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g low_visited_set)
)

noncomputable def dfs_adjacency_matrix_2Darray_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X)) (PreH8 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH9 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH10 : (ZSimpleGraph.visited_values g values visited_set)) ,
  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 values)
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (((visited_2 + (vertex * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i visited_2 vertex (0 : Int) vertex_count_2 values)
  ** (intPtrArray2.full matrix vertex_count_2 rows)

noncomputable def dfs_adjacency_matrix_2Darray_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set : (Int -> Prop)) (scan_values : (List Int)) (row_ptr : Int) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (ZSimpleGraph.vertex_valid g vertex)) (PreH9 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set)) (PreH10 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set)) (PreH11 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH12 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH13 : (ZSimpleGraph.visited_values g scan_values scan_visited_set)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (intPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
  ** (((matrix + (vertex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full row_ptr ((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
  ** (intArray.full visited_2 vertex_count_2 scan_values)
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (ZSimpleGraph.visited_values g scan_values scan_visited_set) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ”
  &&  (((row_ptr + (neighbor * sizeof(INT)))) # Int |-> ((Znth neighbor ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) (0 : Int))))
  ** (intArray.missing_i row_ptr neighbor (0 : Int) ((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
  ** (intPtrArray2.missing_i matrix vertex_count_2 vertex row_ptr rows)
  ** (((matrix + (vertex * sizeof(PTR)))) # Ptr |-> (row_ptr))
  ** (intArray.full visited_2 vertex_count_2 scan_values)

noncomputable def dfs_adjacency_matrix_2Darray_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (scan_visited_set2 : (Int -> Prop)) (scan_values2 : (List Int)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (edge_exists ≠ (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((0 : Int) <= neighbor)) (PreH8 : (neighbor < vertex_count_2)) (PreH9 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH10 : (ZSimpleGraph.vertex_valid g vertex)) (PreH11 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2)) (PreH12 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2)) (PreH13 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X)) (PreH14 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH15 : (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2)) (PreH16 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) ,
  (intPtrArray2.full matrix vertex_count_2 rows)
  ** (intArray.full visited_2 vertex_count_2 scan_values2)
|--
  “ (edge_exists ≠ (0 : Int)) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor scan_visited_set2) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set scan_visited_set2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (scan_visited_set2)) (DFSAdjacencyMatrix2Darray.dfs_loop (g) (vertex)) X) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (ZSimpleGraph.visited_values g scan_values2 scan_visited_set2) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ”
  &&  (((visited_2 + (neighbor * sizeof(INT)))) # Int |-> ((Znth neighbor scan_values2 (0 : Int))))
  ** (intArray.missing_i visited_2 neighbor (0 : Int) vertex_count_2 scan_values2)
  ** (intPtrArray2.full matrix vertex_count_2 rows)

noncomputable def dfs_adjacency_matrix_2Darray_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (call_visited_set : (Int -> Prop)) (neighbor : Int) (edge_exists : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : ((0 : Int) <= vertex)) (PreH5 : (vertex < vertex_count_2)) (PreH6 : ((0 : Int) <= neighbor)) (PreH7 : (neighbor < vertex_count_2)) (PreH8 : (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int))))) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH11 : (ZSimpleGraph.graph_step g vertex neighbor)) (PreH12 : ¬((call_visited_set neighbor))) (PreH13 : (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows)) (PreH14 : (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2)) (PreH15 : (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set)) (PreH16 : (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X)) ,
  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g call_visited_set)
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_exists = ((@Znth Int) (neighbor) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ((0 : Int)))) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ (ZSimpleGraph.graph_step g vertex neighbor) ” &&
  “ ¬((call_visited_set neighbor)) ” &&
  “ (DFSAdjacencyMatrix2Darray.adjacency_matrix_model g rows) ” &&
  “ (((@Zlength Int) (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) = vertex_count_2) ” &&
  “ (DFSAdjacencyMatrix2Darray.processed_neighbors g vertex neighbor call_visited_set) ” &&
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set call_visited_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (neighbor))) ((DFSAdjacencyMatrix2Darray.dfs_continue (g) (vertex)))) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g call_visited_set)

noncomputable def dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (B : Type) (g : G) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (c : (Unit -> ( MonadLib.StateRelMonad.M  (Int -> Prop) (B)))) (X : ((B) -> ((Int -> Prop) -> Prop))) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit (B)) ((DFSAdjacencyMatrix2Darray.dfs_program (g) (vertex))) (c)) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g visited_set))
|--
  EX g_2 : G,
  EX rows_2 : (List (List Int)),
  EX visited_set_2 : (Int -> Prop),
  EX X_2 : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set_2)) (DFSAdjacencyMatrix2Darray.dfs_program (g_2) (vertex)) X_2) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows_2)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 visited_set_2))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set_2 low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X_2) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows_2)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 low_visited_set))
  -*
  (EX bind_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set bind_visited_set) ” &&
  “ (bind_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) (B))) (c) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g bind_visited_set)))

noncomputable def dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (initial_visited_set : (Int -> Prop)) (matrix : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyMatrix2Darray.empty_visited initial_visited_set) ”
  &&  (DFSAdjacencyMatrix2Darray.graph matrix g)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g initial_visited_set))
|--
  EX g_2 : G,
  EX rows : (List (List Int)),
  EX visited_set : (Int -> Prop),
  EX X : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyMatrix2Darray.dfs_program (g_2) (vertex)) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 visited_set))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyMatrix2Darray.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyMatrix2Darray.store_graph matrix g_2 rows)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g_2 low_visited_set))
  -*
  (EX high_visited_set : (Int -> Prop),
  “ forall (v : Int), ((high_visited_set v) -> (DFSAdjacencyMatrix2Darray.graph_reachable g vertex v)) ” &&
  “ forall (v : Int), ((DFSAdjacencyMatrix2Darray.graph_reachable g vertex v) -> (high_visited_set v)) ”
  &&  (DFSAdjacencyMatrix2Darray.graph matrix g)
  ** (DFSAdjacencyMatrix2Darray.visited visited_2 g high_visited_set)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_dfs_adjacency_matrix_2Darray_safety_wit_1 : dfs_adjacency_matrix_2Darray_safety_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_safety_wit_2 : dfs_adjacency_matrix_2Darray_safety_wit_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_safety_wit_3 : dfs_adjacency_matrix_2Darray_safety_wit_3 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_safety_wit_4 : dfs_adjacency_matrix_2Darray_safety_wit_4 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_safety_wit_5 : dfs_adjacency_matrix_2Darray_safety_wit_5 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_safety_wit_6 : dfs_adjacency_matrix_2Darray_safety_wit_6 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_partial_solve_wit_1 : dfs_adjacency_matrix_2Darray_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_partial_solve_wit_2 : dfs_adjacency_matrix_2Darray_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_partial_solve_wit_3 : dfs_adjacency_matrix_2Darray_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_partial_solve_wit_4 : dfs_adjacency_matrix_2Darray_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_entail_wit_1 : dfs_adjacency_matrix_2Darray_entail_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_entail_wit_2 : dfs_adjacency_matrix_2Darray_entail_wit_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_entail_wit_3 : dfs_adjacency_matrix_2Darray_entail_wit_3 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_entail_wit_4 : dfs_adjacency_matrix_2Darray_entail_wit_4 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_entail_wit_5 : dfs_adjacency_matrix_2Darray_entail_wit_5 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_1 : dfs_adjacency_matrix_2Darray_entail_wit_6_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_2 : dfs_adjacency_matrix_2Darray_entail_wit_6_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_entail_wit_6_3 : dfs_adjacency_matrix_2Darray_entail_wit_6_3 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_entail_wit_7 : dfs_adjacency_matrix_2Darray_entail_wit_7 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_return_wit_1 : dfs_adjacency_matrix_2Darray_return_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec : dfs_adjacency_matrix_2Darray_low_level_spec_entail_bind_spec (programVariables := programVariables)
  proof_of_dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec : dfs_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_goal
