import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program
import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.DFS.sll_def_h_program
import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_lib
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.QCP_demos_LLM.sll_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program
open SimpleC.EE.LLM_bench.Algorithms.DFS.sll_def_h_program
open SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_lib
open MonadLib MonadLib.StateRelMonad
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance DFS_adjacency_list_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def dfs_adjacency_list_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  ((( &( "adjacency" ) )) # Ptr |-> (adjacency))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (intArray.full visited_2 vertex_count_2 values)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dfs_adjacency_list_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (loop_set : (Int -> Prop)) (loop_values : (List Int)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (todo_addrs : (List Int)) (done : (List Int)) (todo : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH8 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH9 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH10 : (row_node_addrs = (done_addrs ++ todo_addrs))) (PreH11 : (row = (done ++ todo))) (PreH12 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH13 : (DFSAdjacencyList.visited_extension visited_set loop_set)) (PreH14 : (loop_set vertex)) (PreH15 : (DFSAdjacencyList.all_visited done loop_set)) (PreH16 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH17 : (ZSimpleGraph.visited_values g loop_values loop_set)) ,
  ((( &( "adjacency" ) )) # Ptr |-> (adjacency))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "edge" ) )) # Ptr |-> (edge_value))
  ** (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo)
  ** (intArray.full visited_2 vertex_count_2 loop_values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dfs_adjacency_list_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (read_set : (Int -> Prop)) (read_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (neighbor :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set read_set)) (PreH18 : (read_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited done read_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH21 : (ZSimpleGraph.visited_values g read_values read_set)) ,
  ((( &( "adjacency" ) )) # Ptr |-> (adjacency))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count_2))
  ** ((( &( "visited" ) )) # Ptr |-> (visited_2))
  ** ((( &( "vertex" ) )) # Int |-> (vertex))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge" ) )) # Ptr |-> (edge_value))
  ** (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (neighbor))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (((visited_2 + (neighbor * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) (read_values) ((0 : Int)))))
  ** (intArray.missing_i visited_2 neighbor (0 : Int) vertex_count_2 read_values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dfs_adjacency_list_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (intArray.full visited_2 vertex_count_2 values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g visited_set)
|--
  EX values : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (intArray.full visited_2 vertex_count_2 values)
)

noncomputable def dfs_adjacency_list_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  (intArray.full visited_2 vertex_count_2 ((@replace_Znth Int) (vertex) (1) (values)))
  ** (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
|--
  EX split_set : (Int -> Prop), EX split_values : (List Int), EX row_head : Int, EX row : (List Int), EX row_node_addrs : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set split_set) ” &&
  “ (split_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g split_values split_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sll row_head row_node_addrs row)
  ** (intArray.full visited_2 vertex_count_2 split_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
|--
  EX split_set : (Int -> Prop),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set split_set) ” &&
  “ (split_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g ((@replace_Znth Int) (vertex) (1) (values)) split_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sll ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))
)

noncomputable def dfs_adjacency_list_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (split_set : (Int -> Prop)) (split_values : (List Int)) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH8 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH9 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH10 : (DFSAdjacencyList.visited_extension visited_set split_set)) (PreH11 : (split_set vertex)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g split_values split_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sll row_head row_node_addrs row)
  ** (intArray.full visited_2 vertex_count_2 split_values)
|--
  EX loop_set : (Int -> Prop), EX loop_values : (List Int), EX row_head_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs : (List Int), EX todo_addrs : (List Int), EX done : (List Int), EX todo : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs ++ todo_addrs)) ” &&
  “ (row_2 = (done ++ todo)) ” &&
  “ (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set loop_set) ” &&
  “ (loop_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done loop_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g loop_values loop_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 row_head done_addrs done)
  ** (DFSAdjacencyList.addressed_sll row_head todo_addrs todo)
  ** (intArray.full visited_2 vertex_count_2 loop_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (vertex : Int) (split_set : (Int -> Prop)) (split_values : (List Int)) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH8 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH9 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH10 : (DFSAdjacencyList.visited_extension visited_set split_set)) (PreH11 : (split_set vertex)) (PreH12 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH13 : (ZSimpleGraph.visited_values g split_values split_set)) ,
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sll row_head row_node_addrs row)
|--
  EX loop_set : (Int -> Prop), EX done_addrs : (List Int), EX todo_addrs : (List Int), EX done : (List Int), EX todo : (List Int),
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs ++ todo_addrs)) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done ++ todo)) ” &&
  “ (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set loop_set) ” &&
  “ (loop_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done loop_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g split_values loop_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) row_head done_addrs done)
  ** (DFSAdjacencyList.addressed_sll row_head todo_addrs todo)
)

noncomputable def dfs_adjacency_list_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (loop_set : (Int -> Prop)) (loop_values : (List Int)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (todo_addrs : (List Int)) (done : (List Int)) (todo : (List Int)) ,
forall (PreH1 : (edge_value ≠ (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH9 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH10 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH11 : (row_node_addrs = (done_addrs ++ todo_addrs))) (PreH12 : (row = (done ++ todo))) (PreH13 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set)) (PreH15 : (loop_set vertex)) (PreH16 : (DFSAdjacencyList.all_visited done loop_set)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo)
  ** (intArray.full visited_2 vertex_count_2 loop_values)
|--
  EX cursor_set : (Int -> Prop), EX cursor_values : (List Int), EX row_head_2 : Int, EX next : Int, EX datum : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs : (List Int), EX done_2 : (List Int), EX rest : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g datum) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= datum) ” &&
  “ (datum < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs))) ” &&
  “ (row_2 = (done_2 ++ (datum :: rest))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set cursor_set) ” &&
  “ (cursor_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 cursor_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g cursor_values cursor_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (datum))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (intArray.full visited_2 vertex_count_2 cursor_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (vertex : Int) (loop_set : (Int -> Prop)) (loop_values : (List Int)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (todo_addrs : (List Int)) (done : (List Int)) (todo : (List Int)) ,
forall (PreH1 : (edge_value ≠ (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH9 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH10 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH11 : (row_node_addrs = (done_addrs ++ todo_addrs))) (PreH12 : (row = (done ++ todo))) (PreH13 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set)) (PreH15 : (loop_set vertex)) (PreH16 : (DFSAdjacencyList.all_visited done loop_set)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set)) ,
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo)
|--
  EX cursor_set : (Int -> Prop), EX next : Int, EX datum : Int, EX done_addrs_2 : (List Int), EX rest_addrs : (List Int), EX done_2 : (List Int), EX rest : (List Int),
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g datum) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= datum) ” &&
  “ (datum < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (datum :: rest))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set cursor_set) ” &&
  “ (cursor_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 cursor_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g loop_values cursor_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) edge_value done_addrs_2 done_2)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (datum))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
)

noncomputable def dfs_adjacency_list_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (cursor_set : (Int -> Prop)) (cursor_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (datum : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g datum)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= datum)) (PreH9 : (datum < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (datum :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set cursor_set)) (PreH18 : (cursor_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited done cursor_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH21 : (ZSimpleGraph.visited_values g cursor_values cursor_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (datum))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (intArray.full visited_2 vertex_count_2 cursor_values)
|--
  EX read_set : (Int -> Prop), EX read_values : (List Int), EX row_head_2 : Int, EX next_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g datum) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= datum) ” &&
  “ (datum < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (row_2 = (done_2 ++ (datum :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set read_set) ” &&
  “ (read_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 read_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g read_values read_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (datum))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next_2))
  ** (DFSAdjacencyList.addressed_sll next_2 rest_addrs_2 rest_2)
  ** (((visited_2 + (datum * sizeof(INT)))) # Int |-> (((@Znth Int) (datum) (read_values) ((0 : Int)))))
  ** (intArray.missing_i visited_2 datum (0 : Int) vertex_count_2 read_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (cursor_set : (Int -> Prop)) (cursor_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (datum : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g datum)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= datum)) (PreH9 : (datum < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (datum :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set cursor_set)) (PreH18 : (cursor_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited done cursor_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH21 : (ZSimpleGraph.visited_values g cursor_values cursor_set)) ,
  (intArray.missing_i visited_2 datum (0 : Int) vertex_count_2 cursor_values)
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
|--
  EX read_set : (Int -> Prop), EX read_values : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (((@Znth Int) (datum) (read_values) ((0 : Int))) = (Znth datum cursor_values (0 : Int))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g datum) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= datum) ” &&
  “ (datum < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (datum :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set read_set) ” &&
  “ (read_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 read_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g read_values read_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) edge_value done_addrs_2 done_2)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2)
  ** (intArray.missing_i visited_2 datum (0 : Int) vertex_count_2 read_values)
)

noncomputable def dfs_adjacency_list_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (read_set : (Int -> Prop)) (read_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) = (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_value ≠ (0 : Int))) (PreH12 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH13 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH14 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH15 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH16 : (row = (done ++ (neighbor :: rest)))) (PreH17 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH18 : (DFSAdjacencyList.visited_extension visited_set read_set)) (PreH19 : (read_set vertex)) (PreH20 : (DFSAdjacencyList.all_visited done read_set)) (PreH21 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH22 : (ZSimpleGraph.visited_values g read_values read_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (neighbor))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (((visited_2 + (neighbor * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) (read_values) ((0 : Int)))))
  ** (intArray.missing_i visited_2 neighbor (0 : Int) vertex_count_2 read_values)
|--
  EX call_set : (Int -> Prop), EX row_head_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (row_2 = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set call_set) ” &&
  “ (call_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 call_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g call_set)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (read_set : (Int -> Prop)) (read_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) <= INT_MAX)) (PreH2 : (neighbor <= INT_MAX)) (PreH3 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) >= INT_MIN)) (PreH4 : (neighbor >= INT_MIN)) (PreH5 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) = (0 : Int))) (PreH6 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH7 : ((0 : Int) < vertex_count_2)) (PreH8 : (vertex_count_2 < INT_MAX)) (PreH9 : (ZSimpleGraph.vertex_valid g vertex)) (PreH10 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH11 : ((0 : Int) <= vertex)) (PreH12 : (vertex < vertex_count_2)) (PreH13 : ((0 : Int) <= neighbor)) (PreH14 : (neighbor < vertex_count_2)) (PreH15 : (edge_value ≠ (0 : Int))) (PreH16 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH17 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH18 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH19 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH20 : (row = (done ++ (neighbor :: rest)))) (PreH21 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH22 : (DFSAdjacencyList.visited_extension visited_set read_set)) (PreH23 : (read_set vertex)) (PreH24 : (DFSAdjacencyList.all_visited done read_set)) (PreH25 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH26 : (ZSimpleGraph.visited_values g read_values read_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (neighbor))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (((visited_2 + (neighbor * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) (read_values) ((0 : Int)))))
  ** (intArray.missing_i visited_2 neighbor (0 : Int) vertex_count_2 read_values)
|--
  EX call_set : (Int -> Prop), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set call_set) ” &&
  “ (call_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 call_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g call_set)
)

noncomputable def dfs_adjacency_list_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (call_set : (Int -> Prop)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyList.visited_extension call_set bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyList.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH9 : ((0 : Int) <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : ((0 : Int) <= neighbor)) (PreH12 : (neighbor < vertex_count_2)) (PreH13 : (edge_value ≠ (0 : Int))) (PreH14 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH15 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH16 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH17 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH18 : (row = (done ++ (neighbor :: rest)))) (PreH19 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH20 : (DFSAdjacencyList.visited_extension visited_set call_set)) (PreH21 : (call_set vertex)) (PreH22 : (DFSAdjacencyList.all_visited done call_set)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g bind_visited_set)
|--
  EX after_set : (Int -> Prop), EX after_values : (List Int), EX row_head_2 : Int, EX next : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (row_2 = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set after_set) ” &&
  “ (after_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) after_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g after_values after_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (neighbor))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2)
  ** (intArray.full visited_2 vertex_count_2 after_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (call_set : (Int -> Prop)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) (bind_visited_set : (Int -> Prop)) ,
forall (PreH1 : (DFSAdjacencyList.visited_extension call_set bind_visited_set)) (PreH2 : (bind_visited_set neighbor)) (PreH3 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) Unit)) ((DFSAdjacencyList.dfs_continue (g) (vertex))) ( Unit.unit )) X)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH9 : ((0 : Int) <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : ((0 : Int) <= neighbor)) (PreH12 : (neighbor < vertex_count_2)) (PreH13 : (edge_value ≠ (0 : Int))) (PreH14 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH15 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH16 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH17 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH18 : (row = (done ++ (neighbor :: rest)))) (PreH19 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH20 : (DFSAdjacencyList.visited_extension visited_set call_set)) (PreH21 : (call_set vertex)) (PreH22 : (DFSAdjacencyList.all_visited done call_set)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g bind_visited_set)
|--
  EX after_set : (Int -> Prop), EX after_values : (List Int), EX next : Int, EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set after_set) ” &&
  “ (after_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) after_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g after_values after_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) edge_value done_addrs_2 done_2)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (neighbor))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2)
  ** (intArray.full visited_2 vertex_count_2 after_values)
)

noncomputable def dfs_adjacency_list_entail_wit_8_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (after_set : (Int -> Prop)) (after_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (neighbor :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set after_set)) (PreH18 : (after_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited (done ++ (neighbor :: (@List.nil Int))) after_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH21 : (ZSimpleGraph.visited_values g after_values after_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (neighbor))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (intArray.full visited_2 vertex_count_2 after_values)
|--
  EX next_set : (Int -> Prop), EX next_values : (List Int), EX row_head_2 : Int, EX next_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (row_2 = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set next_set) ” &&
  “ (next_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) next_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g next_values next_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (neighbor))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next_2))
  ** (DFSAdjacencyList.addressed_sll next_2 rest_addrs_2 rest_2)
  ** (intArray.full visited_2 vertex_count_2 next_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (vertex : Int) (after_set : (Int -> Prop)) (after_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (neighbor :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set after_set)) (PreH18 : (after_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited (done ++ (neighbor :: (@List.nil Int))) after_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH21 : (ZSimpleGraph.visited_values g after_values after_set)) ,
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
|--
  EX next_set : (Int -> Prop), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set next_set) ” &&
  “ (next_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) next_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g after_values next_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) edge_value done_addrs_2 done_2)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2)
)

noncomputable def dfs_adjacency_list_entail_wit_8_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (read_set : (Int -> Prop)) (read_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) ≠ (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH7 : ((0 : Int) <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : ((0 : Int) <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_value ≠ (0 : Int))) (PreH12 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH13 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH14 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH15 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH16 : (row = (done ++ (neighbor :: rest)))) (PreH17 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH18 : (DFSAdjacencyList.visited_extension visited_set read_set)) (PreH19 : (read_set vertex)) (PreH20 : (DFSAdjacencyList.all_visited done read_set)) (PreH21 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH22 : (ZSimpleGraph.visited_values g read_values read_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (neighbor))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (((visited_2 + (neighbor * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) (read_values) ((0 : Int)))))
  ** (intArray.missing_i visited_2 neighbor (0 : Int) vertex_count_2 read_values)
|--
  EX next_set : (Int -> Prop), EX next_values : (List Int), EX row_head_2 : Int, EX next_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (row_2 = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set next_set) ” &&
  “ (next_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) next_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g next_values next_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (neighbor))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next_2))
  ** (DFSAdjacencyList.addressed_sll next_2 rest_addrs_2 rest_2)
  ** (intArray.full visited_2 vertex_count_2 next_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (read_set : (Int -> Prop)) (read_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) <= INT_MAX)) (PreH2 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) >= INT_MIN)) (PreH3 : (((@Znth Int) (neighbor) (read_values) ((0 : Int))) ≠ (0 : Int))) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : ((0 : Int) < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex)) (PreH8 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH9 : ((0 : Int) <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : ((0 : Int) <= neighbor)) (PreH12 : (neighbor < vertex_count_2)) (PreH13 : (edge_value ≠ (0 : Int))) (PreH14 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH15 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH16 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH17 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH18 : (row = (done ++ (neighbor :: rest)))) (PreH19 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH20 : (DFSAdjacencyList.visited_extension visited_set read_set)) (PreH21 : (read_set vertex)) (PreH22 : (DFSAdjacencyList.all_visited done read_set)) (PreH23 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH24 : (ZSimpleGraph.visited_values g read_values read_set)) ,
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (((visited_2 + (neighbor * sizeof(INT)))) # Int |-> (((@Znth Int) (neighbor) (read_values) ((0 : Int)))))
  ** (intArray.missing_i visited_2 neighbor (0 : Int) vertex_count_2 read_values)
|--
  EX next_set : (Int -> Prop), EX next_values : (List Int), EX done_addrs_2 : (List Int), EX rest_addrs_2 : (List Int), EX done_2 : (List Int), EX rest_2 : (List Int),
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ (edge_value :: rest_addrs_2))) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ (neighbor :: rest_2))) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set next_set) ” &&
  “ (next_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited (done_2 ++ (neighbor :: (@List.nil Int))) next_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g next_values next_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) edge_value done_addrs_2 done_2)
  ** (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2)
  ** (intArray.full visited_2 vertex_count_2 next_values)
)

noncomputable def dfs_adjacency_list_entail_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (next_set : (Int -> Prop)) (next_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (neighbor :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set next_set)) (PreH18 : (next_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited (done ++ (neighbor :: (@List.nil Int))) next_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH21 : (ZSimpleGraph.visited_values g next_values next_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (neighbor))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
  ** (intArray.full visited_2 vertex_count_2 next_values)
|--
  EX loop_set : (Int -> Prop), EX loop_values : (List Int), EX row_head_2 : Int, EX row_2 : (List Int), EX row_node_addrs_2 : (List Int), EX done_addrs_2 : (List Int), EX todo_addrs : (List Int), EX done_2 : (List Int), EX todo : (List Int),
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (row_head_2 = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs_2 = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row_2 = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs_2 = (done_addrs_2 ++ todo_addrs)) ” &&
  “ (row_2 = (done_2 ++ todo)) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set loop_set) ” &&
  “ (loop_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 loop_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g loop_values loop_set) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head_2))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head_2 next done_addrs_2 done_2)
  ** (DFSAdjacencyList.addressed_sll next todo_addrs todo)
  ** (intArray.full visited_2 vertex_count_2 loop_values)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (vertex : Int) (next_set : (Int -> Prop)) (next_values : (List Int)) (edge_value : Int) (row_head : Int) (next : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (neighbor <= INT_MAX)) (PreH2 : (neighbor >= INT_MIN)) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : ((0 : Int) < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex)) (PreH7 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH8 : ((0 : Int) <= vertex)) (PreH9 : (vertex < vertex_count_2)) (PreH10 : ((0 : Int) <= neighbor)) (PreH11 : (neighbor < vertex_count_2)) (PreH12 : (edge_value ≠ (0 : Int))) (PreH13 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH14 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH15 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH16 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH17 : (row = (done ++ (neighbor :: rest)))) (PreH18 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH19 : (DFSAdjacencyList.visited_extension visited_set next_set)) (PreH20 : (next_set vertex)) (PreH21 : (DFSAdjacencyList.all_visited (done ++ (neighbor :: (@List.nil Int))) next_set)) (PreH22 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH23 : (ZSimpleGraph.visited_values g next_values next_set)) ,
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** ((&(((edge_value) # struct "list") ->ₛ "data")) # Int |-> (neighbor))
  ** ((&(((edge_value) # struct "list") ->ₛ "next")) # Ptr |-> (next))
  ** (DFSAdjacencyList.addressed_sll next rest_addrs rest)
|--
  EX loop_set : (Int -> Prop), EX done_addrs_2 : (List Int), EX todo_addrs : (List Int), EX done_2 : (List Int), EX todo : (List Int),
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ (((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))) = (done_addrs_2 ++ todo_addrs)) ” &&
  “ (((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))) = (done_2 ++ todo)) ” &&
  “ (((@Zlength Int) (done_addrs_2)) = ((@Zlength Int) (done_2))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set loop_set) ” &&
  “ (loop_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done_2 loop_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g next_values loop_set) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))) next done_addrs_2 done_2)
  ** (DFSAdjacencyList.addressed_sll next todo_addrs todo)
)

noncomputable def dfs_adjacency_list_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (loop_set : (Int -> Prop)) (loop_values : (List Int)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (todo_addrs : (List Int)) (done : (List Int)) (todo : (List Int)) ,
forall (PreH1 : (edge_value = (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH9 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH10 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH11 : (row_node_addrs = (done_addrs ++ todo_addrs))) (PreH12 : (row = (done ++ todo))) (PreH13 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set)) (PreH15 : (loop_set vertex)) (PreH16 : (DFSAdjacencyList.all_visited done loop_set)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo)
  ** (intArray.full visited_2 vertex_count_2 loop_values)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyList.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g low_visited_set)
) ∨
(
forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (loop_set : (Int -> Prop)) (loop_values : (List Int)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (todo_addrs : (List Int)) (done : (List Int)) (todo : (List Int)) ,
forall (PreH1 : (edge_value = (0 : Int))) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : ((0 : Int) < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH9 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH10 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH11 : (row_node_addrs = (done_addrs ++ todo_addrs))) (PreH12 : (row = (done ++ todo))) (PreH13 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set)) (PreH15 : (loop_set vertex)) (PreH16 : (DFSAdjacencyList.all_visited done loop_set)) (PreH17 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X)) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set)) ,
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr |-> (row_head))
  ** (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex)
  ** (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done)
  ** (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo)
  ** (intArray.full visited_2 vertex_count_2 loop_values)
|--
  EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyList.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g low_visited_set)
)

noncomputable def dfs_adjacency_list_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (values : (List Int)) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : ((0 : Int) <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X)) (PreH8 : (ZSimpleGraph.visited_values g values visited_set)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (intArray.full visited_2 vertex_count_2 values)
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X) ” &&
  “ (ZSimpleGraph.visited_values g values visited_set) ”
  &&  (((visited_2 + (vertex * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i visited_2 vertex (0 : Int) vertex_count_2 values)
  ** (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)

noncomputable def dfs_adjacency_list_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (X : (Unit -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) (call_set : (Int -> Prop)) (edge_value : Int) (row_head : Int) (row : (List Int)) (row_node_addrs : (List Int)) (done_addrs : (List Int)) (rest_addrs : (List Int)) (done : (List Int)) (rest : (List Int)) (neighbor : Int) ,
forall (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : ((0 : Int) < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex)) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor)) (PreH6 : ((0 : Int) <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : ((0 : Int) <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value ≠ (0 : Int))) (PreH11 : (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int))))) (PreH12 : (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int))))) (PreH13 : (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int))))) (PreH14 : (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs)))) (PreH15 : (row = (done ++ (neighbor :: rest)))) (PreH16 : (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set call_set)) (PreH18 : (call_set vertex)) (PreH19 : (DFSAdjacencyList.all_visited done call_set)) (PreH20 : ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X)) ,
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g call_set)
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X) ” &&
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (ZSimpleGraph.vertex_valid g neighbor) ” &&
  “ ((0 : Int) <= vertex) ” &&
  “ (vertex < vertex_count_2) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count_2) ” &&
  “ (edge_value ≠ (0 : Int)) ” &&
  “ (row_head = ((@Znth Int) (vertex) (row_ptrs) ((0 : Int)))) ” &&
  “ (row_node_addrs = ((@Znth (List Int)) (vertex) (node_addrs) ((@List.nil Int)))) ” &&
  “ (row = ((@Znth (List Int)) (vertex) (rows) ((@List.nil Int)))) ” &&
  “ (row_node_addrs = (done_addrs ++ (edge_value :: rest_addrs))) ” &&
  “ (row = (done ++ (neighbor :: rest))) ” &&
  “ (((@Zlength Int) (done_addrs)) = ((@Zlength Int) (done))) ” &&
  “ (DFSAdjacencyList.visited_extension visited_set call_set) ” &&
  “ (call_set vertex) ” &&
  “ (DFSAdjacencyList.all_visited done call_set) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (call_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit Unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g call_set)

noncomputable def dfs_adjacency_list_low_level_spec_entail_bind_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (B : Type) (g : G) (row_ptrs : (List Int)) (node_addrs : (List (List Int))) (rows : (List (List Int))) (visited_set : (Int -> Prop)) (c : (Unit -> ( MonadLib.StateRelMonad.M  (Int -> Prop) (B)))) (X : ((B) -> ((Int -> Prop) -> Prop))) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (visited_set)) ((@MonadLib.bind ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit (B)) ((DFSAdjacencyList.dfs_program (g) (vertex))) (c)) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g visited_set))
|--
  EX g_2 : G,
  EX row_ptrs_2 : (List Int),
  EX node_addrs_2 : (List (List Int)),
  EX rows_2 : (List (List Int)),
  EX visited_set_2 : (Int -> Prop),
  EX X_2 : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set_2)) (DFSAdjacencyList.dfs_program (g_2) (vertex)) X_2) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs_2 node_addrs_2 rows_2)
  ** (DFSAdjacencyList.visited visited_2 g_2 visited_set_2))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyList.visited_extension visited_set_2 low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X_2) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs_2 node_addrs_2 rows_2)
  ** (DFSAdjacencyList.visited visited_2 g_2 low_visited_set))
  -*
  (EX bind_visited_set : (Int -> Prop),
  “ (DFSAdjacencyList.visited_extension visited_set bind_visited_set) ” &&
  “ (bind_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) (B)) ((@Eq (Int -> Prop)) (bind_visited_set)) ((@applyf Unit ( MonadLib.StateRelMonad.M  (Int -> Prop) (B))) (c) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g bind_visited_set)))

noncomputable def dfs_adjacency_list_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (initial_visited_set : (Int -> Prop)) (adjacency : Int) (vertex_count_2 : Int) (visited_2 : Int) (vertex : Int) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g vertex) ” &&
  “ (DFSAdjacencyList.empty_visited initial_visited_set) ”
  &&  (DFSAdjacencyList.graph adjacency g)
  ** (DFSAdjacencyList.visited visited_2 g initial_visited_set))
|--
  EX g_2 : G,
  EX row_ptrs : (List Int),
  EX node_addrs : (List (List Int)),
  EX rows : (List (List Int)),
  EX visited_set : (Int -> Prop),
  EX X : (Unit -> ((Int -> Prop) -> Prop)),
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ” &&
  “ ((0 : Int) < vertex_count_2) ” &&
  “ (vertex_count_2 < INT_MAX) ” &&
  “ (ZSimpleGraph.vertex_valid g_2 vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g_2) (vertex)) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g_2 visited_set))
  **
  (  (EX low_visited_set : (Int -> Prop),
  “ (DFSAdjacencyList.visited_extension visited_set low_visited_set) ” &&
  “ (low_visited_set vertex) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec (Int -> Prop) Unit) ((@Eq (Int -> Prop)) (low_visited_set)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  (Int -> Prop)) _ Unit) ( Unit.unit )) X) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs node_addrs rows)
  ** (DFSAdjacencyList.visited visited_2 g_2 low_visited_set))
  -*
  (EX high_visited_set : (Int -> Prop),
  “ forall (v : Int), ((high_visited_set v) -> (DFSAdjacencyList.is_reachable g vertex v)) ” &&
  “ forall (v : Int), ((DFSAdjacencyList.is_reachable g vertex v) -> (high_visited_set v)) ”
  &&  (DFSAdjacencyList.graph adjacency g)
  ** (DFSAdjacencyList.visited visited_2 g high_visited_set)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_dfs_adjacency_list_safety_wit_1 : dfs_adjacency_list_safety_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_safety_wit_2 : dfs_adjacency_list_safety_wit_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_safety_wit_3 : dfs_adjacency_list_safety_wit_3 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_partial_solve_wit_1 : dfs_adjacency_list_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_partial_solve_wit_2 : dfs_adjacency_list_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_entail_wit_1 : dfs_adjacency_list_entail_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_entail_wit_2 : dfs_adjacency_list_entail_wit_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_entail_wit_3 : dfs_adjacency_list_entail_wit_3 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_entail_wit_4 : dfs_adjacency_list_entail_wit_4 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_entail_wit_5 : dfs_adjacency_list_entail_wit_5 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_entail_wit_6 : dfs_adjacency_list_entail_wit_6 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_entail_wit_7 : dfs_adjacency_list_entail_wit_7 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_entail_wit_8_1 : dfs_adjacency_list_entail_wit_8_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_entail_wit_8_2 : dfs_adjacency_list_entail_wit_8_2 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_entail_wit_9 : dfs_adjacency_list_entail_wit_9 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_return_wit_1 : dfs_adjacency_list_return_wit_1 (programVariables := programVariables)
  proof_of_dfs_adjacency_list_low_level_spec_entail_bind_spec : dfs_adjacency_list_low_level_spec_entail_bind_spec (programVariables := programVariables)
  proof_of_dfs_adjacency_list_low_level_spec_entail_high_level_spec : dfs_adjacency_list_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_goal
