import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_lib
import MonadLib.StateRelMonad.safeexec_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program
open SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_decrease_key_def_h_program
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
open DijkstraLinkedForwardStar
open DijkstraDecreaseKey
open MonadLib MonadLib.StateRelMonad
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance Dijkstra_linked_forward_star_decrease_key_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def dijkstra_linked_forward_star_init_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist0 : (List Int)) (vertex_count : Int) (source : Int) (dist : Int) ,
forall (PreH1 : ((0 : Int) < vertex_count)) (PreH2 : (vertex_count <= 10)) (PreH3 : ((0 : Int) <= source)) (PreH4 : (source < vertex_count)) (PreH5 : (vector_shape dist0)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.full dist 10 dist0)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_init_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vertex_count : Int) (source : Int) (dist : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) < vertex_count)) (PreH2 : (vertex_count <= 10)) (PreH3 : ((0 : Int) <= source)) (PreH4 : (source < vertex_count)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= 10)) (PreH7 : (dist_init_loop i dist_cur)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dist 10 dist_cur)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def dijkstra_linked_forward_star_init_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vertex_count : Int) (source : Int) (dist : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full dist 10 dist_cur)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def dijkstra_linked_forward_star_init_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vertex_count : Int) (source : Int) (dist : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  (intArray.full dist 10 ((@replace_Znth Int) (i) (1000000000) (dist_cur)))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def dijkstra_linked_forward_star_init_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vertex_count : Int) (source : Int) (dist : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  (intArray.full dist 10 ((@replace_Znth Int) (i) (1000000000) (dist_cur)))
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "i" ) )) # Int |-> (i))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dijkstra_linked_forward_star_init_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vertex_count : Int) (source : Int) (dist : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.full dist 10 dist_cur)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_init_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (dist0 : (List Int)) (vertex_count : Int) (source : Int) (dist : Int) ,
forall (PreH1 : ((0 : Int) < vertex_count)) (PreH2 : (vertex_count <= 10)) (PreH3 : ((0 : Int) <= source)) (PreH4 : (source < vertex_count)) (PreH5 : (vector_shape dist0)) ,
  (intArray.full dist 10 dist0)
|--
  EX dist_cur : (List Int),
  “ ((0 : Int) < vertex_count) ” &&
  “ (vertex_count <= 10) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source < vertex_count) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ (dist_init_loop (0 : Int) dist_cur) ”
  &&  (intArray.full dist 10 dist_cur)
) ∨
(
forall (dist0 : (List Int)) (vertex_count : Int) (source : Int) ,
forall (PreH1 : ((0 : Int) < vertex_count)) (PreH2 : (vertex_count <= 10)) (PreH3 : ((0 : Int) <= source)) (PreH4 : (source < vertex_count)) (PreH5 : (vector_shape dist0)) ,
  TT && emp 
|--
  “ (dist_init_loop (0 : Int) dist0) ”
  &&  emp
)

noncomputable def dijkstra_linked_forward_star_init_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (dist0 : (List Int)) (vertex_count : Int) (source : Int) ,
forall (PreH1 : ((0 : Int) < vertex_count)) (PreH2 : (vertex_count <= 10)) (PreH3 : ((0 : Int) <= source)) (PreH4 : (source < vertex_count)) (PreH5 : (vector_shape dist0)) ,
  (dist_init_loop (0 : Int) dist0)

noncomputable def dijkstra_linked_forward_star_init_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vertex_count : Int) (source : Int) (dist : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  (intArray.full dist 10 ((@replace_Znth Int) (i) (1000000000) (dist_cur)))
|--
  EX dist_cur_2 : (List Int),
  “ ((0 : Int) < vertex_count) ” &&
  “ (vertex_count <= 10) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source < vertex_count) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 10) ” &&
  “ (dist_init_loop (i + 1) dist_cur_2) ”
  &&  (intArray.full dist 10 dist_cur_2)
) ∨
(
forall (vertex_count : Int) (source : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  TT && emp 
|--
  “ (dist_init_loop (i + 1) ((@replace_Znth Int) (i) (1000000000) (dist_cur))) ”
  &&  emp
)

noncomputable def dijkstra_linked_forward_star_init_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vertex_count : Int) (source : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  (dist_init_loop (i + 1) ((@replace_Znth Int) (i) (1000000000) (dist_cur)))

noncomputable def dijkstra_linked_forward_star_init_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (vertex_count : Int) (source : Int) (dist : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  (intArray.full dist 10 ((@replace_Znth Int) (source) ((0 : Int)) (dist_cur)))
|--
  EX dist1 : (List Int),
  “ (dijkstra_init_dist vertex_count source dist1) ”
  &&  (intArray.full dist 10 dist1)
) ∨
(
forall (vertex_count : Int) (source : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  TT && emp 
|--
  “ (dijkstra_init_dist vertex_count source ((@replace_Znth Int) (source) ((0 : Int)) (dist_cur))) ”
  &&  emp
)

noncomputable def dijkstra_linked_forward_star_init_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vertex_count : Int) (source : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  (dijkstra_init_dist vertex_count source ((@replace_Znth Int) (source) ((0 : Int)) (dist_cur)))

noncomputable def dijkstra_linked_forward_star_init_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vertex_count : Int) (source : Int) (dist : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  (intArray.full dist 10 dist_cur)
|--
  “ (i < 10) ” &&
  “ ((0 : Int) < vertex_count) ” &&
  “ (vertex_count <= 10) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source < vertex_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= 10) ” &&
  “ (dist_init_loop i dist_cur) ”
  &&  (((dist + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dist i (0 : Int) 10 dist_cur)

noncomputable def dijkstra_linked_forward_star_init_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (vertex_count : Int) (source : Int) (dist : Int) (dist_cur : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 10)) (PreH2 : ((0 : Int) < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : ((0 : Int) <= source)) (PreH5 : (source < vertex_count)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur)) ,
  (intArray.full dist 10 dist_cur)
|--
  “ (i >= 10) ” &&
  “ ((0 : Int) < vertex_count) ” &&
  “ (vertex_count <= 10) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source < vertex_count) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= 10) ” &&
  “ (dist_init_loop i dist_cur) ”
  &&  (((dist + (source * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dist source (0 : Int) 10 dist_cur)

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (dist1 : (List Int)) ,
forall (PreH1 : (dijkstra_init_dist vertex_count source dist1)) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : ((0 : Int) <= edge_count)) (PreH9 : (edge_count <= 100000)) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH11 : (vector_shape dist0)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "queue_pos" ) ) 10)
  ** (intArray.undef_full ( &( "queue_data" ) ) 100000)
  ** (intArray.undef_full ( &( "queue_key" ) ) 100000)
  ** (intArray.full dist 10 dist1)
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i <= 10)) (PreH3 : (graph_has_size g vertex_count)) (PreH4 : (vertex_valid g source)) (PreH5 : (nonnegative_edges g)) (PreH6 : ((0 : Int) < heap_capacity)) (PreH7 : (100000 <= heap_capacity)) (PreH8 : ((edge_count + 1) <= heap_capacity)) (PreH9 : (dijkstra_init_dist vertex_count source dist_init)) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg ( &( "queue_pos" ) ) i 10)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count)) (PreH5 : (vertex_valid g source)) (PreH6 : (nonnegative_edges g)) (PreH7 : ((0 : Int) < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init)) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg ( &( "queue_pos" ) ) i 10)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count)) (PreH5 : (vertex_valid g source)) (PreH6 : (nonnegative_edges g)) (PreH7 : ((0 : Int) < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init)) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg ( &( "queue_pos" ) ) i 10)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count)) (PreH5 : (vertex_valid g source)) (PreH6 : (nonnegative_edges g)) (PreH7 : ((0 : Int) < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init)) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full ( &( "queue_pos" ) ) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_pos" ) ) (i + 1) 10)
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count)) (PreH5 : (vertex_valid g source)) (PreH6 : (nonnegative_edges g)) (PreH7 : ((0 : Int) < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init)) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full ( &( "queue_pos" ) ) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_pos" ) ) (i + 1) 10)
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count)) (PreH5 : (vertex_valid g source)) (PreH6 : (nonnegative_edges g)) (PreH7 : ((0 : Int) < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init)) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "queue_size" ) )) # Int |->_)
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg ( &( "queue_pos" ) ) i 10)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH10 : (visited_set_empty visited_init)) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source)) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH10 : (visited_set_empty visited_init)) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source)) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH10 : (visited_set_empty visited_init)) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source)) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH10 : (visited_set_empty visited_init)) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source)) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH10 : (visited_set_empty visited_init)) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source)) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_map : partial_map) (queue_size : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count)) (PreH6 : (vertex_valid g source)) (PreH7 : (nonnegative_edges g)) (PreH8 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map)) (PreH9 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X)) (PreH10 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map queue_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_size : Int) ,
forall (PreH1 : (queue_size ≠ (0 : Int))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map)) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X)) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "cur_distance" ) )) # Int |->_)
  ** ((( &( "cur_vertex" ) )) # Int |->_)
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map queue_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_size : Int) ,
forall (PreH1 : (queue_size ≠ (0 : Int))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map)) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X)) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "cur_distance" ) )) # Int |->_)
  ** ((( &( "cur_vertex" ) )) # Int |->_)
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map queue_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_size : Int) ,
forall (PreH1 : (queue_size ≠ (0 : Int))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map)) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X)) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "cur_distance" ) )) # Int |->_)
  ** ((( &( "cur_vertex" ) )) # Int |->_)
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map queue_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_size : Int) ,
forall (PreH1 : (queue_size ≠ (0 : Int))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map)) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X)) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "cur_distance" ) )) # Int |->_)
  ** ((( &( "cur_vertex" ) )) # Int |->_)
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map queue_size)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count)) (PreH6 : (vertex_valid g source)) (PreH7 : (nonnegative_edges g)) (PreH8 : ((0 : Int) <= cur_vertex)) (PreH9 : (cur_vertex < vertex_count)) (PreH10 : ((0 : Int) <= cur_distance)) (PreH11 : (cur_distance <= 1000000000)) (PreH12 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH13 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH14 : ((0 : Int) <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count)) (PreH6 : (vertex_valid g source)) (PreH7 : (nonnegative_edges g)) (PreH8 : ((0 : Int) <= cur_vertex)) (PreH9 : (cur_vertex < vertex_count)) (PreH10 : ((0 : Int) <= cur_distance)) (PreH11 : (cur_distance <= 1000000000)) (PreH12 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH13 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH14 : (edge = (-1))) (PreH15 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH16 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count)) (PreH6 : (vertex_valid g source)) (PreH7 : (nonnegative_edges g)) (PreH8 : ((0 : Int) <= cur_vertex)) (PreH9 : (cur_vertex < vertex_count)) (PreH10 : ((0 : Int) <= cur_distance)) (PreH11 : (cur_distance <= 1000000000)) (PreH12 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH13 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH14 : (edge = (-1))) (PreH15 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH16 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count)) (PreH6 : (vertex_valid g source)) (PreH7 : (nonnegative_edges g)) (PreH8 : ((0 : Int) <= cur_vertex)) (PreH9 : (cur_vertex < vertex_count)) (PreH10 : ((0 : Int) <= cur_distance)) (PreH11 : (cur_distance <= 1000000000)) (PreH12 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH13 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH14 : ((0 : Int) <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : (edge ≠ (-1))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH15 : (edge = (-1))) (PreH16 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ False ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : (edge = (-1))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH15 : ((0 : Int) <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH18 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ False ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count)) (PreH6 : (vertex_valid g source)) (PreH7 : (nonnegative_edges g)) (PreH8 : ((0 : Int) <= cur_vertex)) (PreH9 : (cur_vertex < vertex_count)) (PreH10 : ((0 : Int) <= cur_distance)) (PreH11 : (cur_distance <= 1000000000)) (PreH12 : ((0 : Int) <= edge)) (PreH13 : (edge < edge_count)) (PreH14 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH15 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH16 : ((0 : Int) <= neighbor)) (PreH17 : (neighbor < vertex_count)) (PreH18 : (neighbor < 10)) (PreH19 : ((0 : Int) <= edge_weight)) (PreH20 : (edge_weight <= 1000000000)) (PreH21 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH22 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH23 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH24 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge_weight" ) )) # Int |-> (edge_weight))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : (edge_weight < (0 : Int))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : ((0 : Int) <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH16 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH17 : ((0 : Int) <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : ((0 : Int) <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH23 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH24 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH25 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge_weight" ) )) # Int |-> (edge_weight))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ False ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : (edge_weight >= (0 : Int))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : ((0 : Int) <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH16 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH17 : ((0 : Int) <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : ((0 : Int) <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH23 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH24 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH25 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge_weight" ) )) # Int |-> (edge_weight))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ ((1000000000 - edge_weight) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (1000000000 - edge_weight)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : (edge_weight >= (0 : Int))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : ((0 : Int) <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH16 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH17 : ((0 : Int) <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : ((0 : Int) <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH23 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH24 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH25 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge_weight" ) )) # Int |-> (edge_weight))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ (1000000000 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1000000000) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : (cur_distance <= (1000000000 - edge_weight))) (PreH2 : (edge_weight >= (0 : Int))) (PreH3 : ((0 : Int) <= queue_size)) (PreH4 : (queue_size <= 100000)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count)) (PreH8 : (vertex_valid g source)) (PreH9 : (nonnegative_edges g)) (PreH10 : ((0 : Int) <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : ((0 : Int) <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : ((0 : Int) <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH17 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH18 : ((0 : Int) <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : ((0 : Int) <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH24 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH25 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH26 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge_weight" ) )) # Int |-> (edge_weight))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ ((cur_distance + edge_weight) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (cur_distance + edge_weight)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_before : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_after : (List Int)) (queue_map_after : partial_map) (queue_size_after : Int) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) (candidate : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (queue_size < heap_capacity)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : ((0 : Int) <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH16 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH17 : ((0 : Int) <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : ((0 : Int) <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (candidate = (cur_distance + edge_weight))) (PreH23 : ((0 : Int) <= candidate)) (PreH24 : (candidate <= 1000000000)) (PreH25 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH26 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before)) (PreH27 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X)) (PreH28 : (partial_map_update_or_add_pre queue_map_before neighbor candidate)) (PreH29 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate)) (PreH30 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge_weight" ) )) # Int |-> (edge_weight))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_after)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_before queue_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_before : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_after : (List Int)) (queue_map_after : partial_map) (queue_size_after : Int) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) (candidate : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (queue_size < heap_capacity)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : ((0 : Int) <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH16 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH17 : ((0 : Int) <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : ((0 : Int) <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (candidate = (cur_distance + edge_weight))) (PreH23 : ((0 : Int) <= candidate)) (PreH24 : (candidate <= 1000000000)) (PreH25 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH26 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before)) (PreH27 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X)) (PreH28 : (partial_map_update_or_add_pre queue_map_before neighbor candidate)) (PreH29 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate)) (PreH30 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge_weight" ) )) # Int |-> (edge_weight))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_after)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_before queue_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_before : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_after : (List Int)) (queue_map_after : partial_map) (queue_size_after : Int) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) (candidate : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (queue_size < heap_capacity)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : ((0 : Int) <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH16 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH17 : ((0 : Int) <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : ((0 : Int) <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (candidate = (cur_distance + edge_weight))) (PreH23 : ((0 : Int) <= candidate)) (PreH24 : (candidate <= 1000000000)) (PreH25 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH26 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before)) (PreH27 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X)) (PreH28 : (partial_map_update_or_add_pre queue_map_before neighbor candidate)) (PreH29 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate)) (PreH30 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge_weight" ) )) # Int |-> (edge_weight))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_after)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_before queue_size)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_before : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_after : (List Int)) (queue_map_after : partial_map) (queue_size_after : Int) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) (candidate : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (queue_size < heap_capacity)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : ((0 : Int) <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH16 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH17 : ((0 : Int) <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : ((0 : Int) <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (candidate = (cur_distance + edge_weight))) (PreH23 : ((0 : Int) <= candidate)) (PreH24 : (candidate <= 1000000000)) (PreH25 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH26 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before)) (PreH27 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X)) (PreH28 : (partial_map_update_or_add_pre queue_map_before neighbor candidate)) (PreH29 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate)) (PreH30 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** ((( &( "cur_vertex" ) )) # Int |-> (cur_vertex))
  ** ((( &( "cur_distance" ) )) # Int |-> (cur_distance))
  ** ((( &( "edge" ) )) # Int |-> (edge))
  ** ((( &( "neighbor" ) )) # Int |-> (neighbor))
  ** ((( &( "edge_weight" ) )) # Int |-> (edge_weight))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_after)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_before queue_size)
|--
  “ (10 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 10) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (dist1 : (List Int)) ,
forall (PreH1 : (dijkstra_init_dist vertex_count source dist1)) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : ((0 : Int) <= edge_count)) (PreH9 : (edge_count <= 100000)) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH11 : (vector_shape dist0)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.undef_full ( &( "queue_pos" ) ) 10)
  ** (intArray.undef_full ( &( "queue_data" ) ) 100000)
  ** (intArray.undef_full ( &( "queue_key" ) ) 100000)
  ** (intArray.full dist 10 dist1)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
|--
  EX dist_init : (List Int),
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= 10) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_init_dist vertex_count source dist_init) ” &&
  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.full ( &( "queue_pos" ) ) (0 : Int) ((@repeat_Z Int) ((-1)) ((0 : Int))))
  ** (intArray.undef_seg ( &( "queue_pos" ) ) (0 : Int) 10)
) ∨
(
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (dist1 : (List Int)) ,
forall (PreH1 : (dijkstra_init_dist vertex_count source dist1)) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : ((0 : Int) <= edge_count)) (PreH9 : (edge_count <= 100000)) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH11 : (vector_shape dist0)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.undef_full ( &( "queue_data" ) ) 100000)
  ** (intArray.undef_full ( &( "queue_key" ) ) 100000)
|--
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ”
  &&  (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
)

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (dist1 : (List Int)) ,
forall (PreH1 : (dijkstra_init_dist vertex_count source dist1)) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : ((0 : Int) <= edge_count)) (PreH9 : (edge_count <= 100000)) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH11 : (vector_shape dist0)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.undef_full ( &( "queue_data" ) ) 100000)
  ** (intArray.undef_full ( &( "queue_key" ) ) 100000)
|--
  “ (((@repeat_Z Int) ((-1)) ((0 : Int))) = (@List.nil Int)) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (dist1 : (List Int)) ,
forall (PreH1 : (dijkstra_init_dist vertex_count source dist1)) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : ((0 : Int) <= edge_count)) (PreH9 : (edge_count <= 100000)) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH11 : (vector_shape dist0)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.undef_full ( &( "queue_data" ) ) 100000)
  ** (intArray.undef_full ( &( "queue_key" ) ) 100000)
|--
  (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count)) (PreH5 : (vertex_valid g source)) (PreH6 : (nonnegative_edges g)) (PreH7 : ((0 : Int) < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init)) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full ( &( "queue_pos" ) ) (i + 1) (((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "queue_pos" ) ) (i + 1) 10)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
|--
  EX dist_init_2 : (List Int),
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= 10) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_init_dist vertex_count source dist_init_2) ” &&
  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init_2)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.full ( &( "queue_pos" ) ) (i + 1) ((@repeat_Z Int) ((-1)) ((i + 1))))
  ** (intArray.undef_seg ( &( "queue_pos" ) ) (i + 1) 10)
) ∨
(
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count)) (PreH5 : (vertex_valid g source)) (PreH6 : (nonnegative_edges g)) (PreH7 : ((0 : Int) < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init)) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  TT && emp 
|--
  “ ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1)))) ”
  &&  emp
)

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count)) (PreH5 : (vertex_valid g source)) (PreH6 : (nonnegative_edges g)) (PreH7 : ((0 : Int) < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init)) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((((@repeat_Z Int) ((-1)) (i)) ++ ((-1) :: (@List.nil Int))) = ((@repeat_Z Int) ((-1)) ((i + 1))))

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count)) (PreH5 : (vertex_valid g source)) (PreH6 : (nonnegative_edges g)) (PreH7 : ((0 : Int) < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init)) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg ( &( "queue_pos" ) ) i 10)
|--
  EX visited_init : (Int -> Prop), EX dist_init_2 : (List Int), EX queue_map_empty : partial_map, EX queue_map_initial_after : partial_map,
  “ ((0 : Int) = (0 : Int)) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_init_dist vertex_count source dist_init_2) ” &&
  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X) ” &&
  “ (visited_set_empty visited_init) ” &&
  “ (queue_map_empty = partial_map_empty) ” &&
  “ (partial_map_absent queue_map_empty source) ” &&
  “ (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int)) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
) ∨
(
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : (i >= 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count)) (PreH5 : (vertex_valid g source)) (PreH6 : (nonnegative_edges g)) (PreH7 : ((0 : Int) < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init)) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Int) ((-1)) (i)))
|--
  EX visited_init : (Int -> Prop), EX queue_map_initial_after : partial_map,
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_init_dist vertex_count source dist_init) ” &&
  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X) ” &&
  “ (visited_set_empty visited_init) ” &&
  “ (partial_map_absent partial_map_empty source) ” &&
  “ (dk_map_queue_push_result partial_map_empty queue_map_initial_after source (0 : Int)) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 partial_map_empty (0 : Int))
)

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH10 : (visited_set_empty visited_init)) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source)) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 (partial_map_add (queue_map_empty) (source) ((0 : Int))) (queue_size + 1))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
|--
  EX visited_cur : (Int -> Prop), EX dist_cur : (List Int), EX queue_map : partial_map,
  “ ((0 : Int) <= (queue_size + 1)) ” &&
  “ ((queue_size + 1) <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map) ” &&
  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map (queue_size + 1))
) ∨
(
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH10 : (visited_set_empty visited_init)) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source)) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  TT && emp 
|--
  EX visited_cur : (Int -> Prop), EX queue_map : partial_map,
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= 100000) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_cur dist_init (partial_map_add (partial_map_empty) (source) ((0 : Int)))) ” &&
  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_init (partial_map_add (partial_map_empty) (source) ((0 : Int))) X) ”
  &&  emp
)

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_size : Int) (popped : (Int × Int)) (key_out_v : Int) (data_out_v : Int) ,
forall (PreH1 : (key_out_v = (item_key (popped)))) (PreH2 : (data_out_v = (item_data (popped)))) (PreH3 : (partial_map_minimum queue_map popped)) (PreH4 : (queue_size ≠ (0 : Int))) (PreH5 : ((0 : Int) <= queue_size)) (PreH6 : (queue_size <= 100000)) (PreH7 : (100000 <= heap_capacity)) (PreH8 : ((edge_count + 1) <= heap_capacity)) (PreH9 : (graph_has_size g vertex_count)) (PreH10 : (vertex_valid g source)) (PreH11 : (nonnegative_edges g)) (PreH12 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map)) (PreH13 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X)) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 (partial_map_remove (queue_map) ((item_data (popped)))) (queue_size - 1))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
|--
  EX visited_cur_2 : (Int -> Prop), EX dist_cur_2 : (List Int), EX queue_map_before : partial_map, EX queue_map_2 : partial_map,
  “ ((0 : Int) <= (queue_size - 1)) ” &&
  “ ((queue_size - 1) < 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_cur_2 dist_cur_2 queue_map_before) ” &&
  “ (storage_index data_out_v) ” &&
  “ ((0 : Int) <= data_out_v) ” &&
  “ (data_out_v < vertex_count) ” &&
  “ (data_out_v < 10) ” &&
  “ ((0 : Int) <= key_out_v) ” &&
  “ (key_out_v <= 1000000000) ” &&
  “ (dk_map_queue_pop_result queue_map_before queue_map_2 data_out_v key_out_v) ” &&
  “ (dijkstra_dk_map_after_pop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_cur_2 queue_map_2 data_out_v key_out_v X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 (queue_size - 1))
) ∨
(
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_size : Int) (popped : (Int × Int)) (key_out_v : Int) (data_out_v : Int) ,
forall (PreH1 : (key_out_v = (item_key (popped)))) (PreH2 : (data_out_v = (item_data (popped)))) (PreH3 : (partial_map_minimum queue_map popped)) (PreH4 : (queue_size ≠ (0 : Int))) (PreH5 : ((0 : Int) <= queue_size)) (PreH6 : (queue_size <= 100000)) (PreH7 : (100000 <= heap_capacity)) (PreH8 : ((edge_count + 1) <= heap_capacity)) (PreH9 : (graph_has_size g vertex_count)) (PreH10 : (vertex_valid g source)) (PreH11 : (nonnegative_edges g)) (PreH12 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map)) (PreH13 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X)) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  TT && emp 
|--
  EX visited_cur_2 : (Int -> Prop), EX queue_map_before : partial_map, EX queue_map_2 : partial_map,
  “ ((0 : Int) <= (queue_size - 1)) ” &&
  “ ((queue_size - 1) < 100000) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_cur_2 dist_cur queue_map_before) ” &&
  “ (storage_index (item_data (popped))) ” &&
  “ ((0 : Int) <= (item_data (popped))) ” &&
  “ ((item_data (popped)) < vertex_count) ” &&
  “ ((item_data (popped)) < 10) ” &&
  “ ((0 : Int) <= (item_key (popped))) ” &&
  “ ((item_key (popped)) <= 1000000000) ” &&
  “ (dk_map_queue_pop_result queue_map_before (partial_map_remove (queue_map) ((item_data (popped)))) (item_data (popped)) (item_key (popped))) ” &&
  “ (dijkstra_dk_map_after_pop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_cur (partial_map_remove (queue_map) ((item_data (popped)))) (item_data (popped)) (item_key (popped)) X) ”
  &&  emp
)

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_map_before : partial_map) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count)) (PreH6 : (vertex_valid g source)) (PreH7 : (nonnegative_edges g)) (PreH8 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map_before)) (PreH9 : (storage_index cur_vertex)) (PreH10 : ((0 : Int) <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : (cur_vertex < 10)) (PreH13 : ((0 : Int) <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : (dk_map_queue_pop_result queue_map_before queue_map_2 cur_vertex cur_distance)) (PreH16 : (dijkstra_dk_map_after_pop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map_2 cur_vertex cur_distance X)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge : (Int -> Prop), EX dist_edge : (List Int), EX queue_map_3 : partial_map,
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) dist_edge queue_map_3) ” &&
  “ ((Znth cur_vertex head_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) head_values to_values weight_values next_values visited_edge dist_edge queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge : (Int -> Prop), EX dist_edge : (List Int), EX queue_map_3 : partial_map,
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) dist_edge queue_map_3) ” &&
  “ ((0 : Int) <= (Znth cur_vertex head_values (0 : Int))) ” &&
  “ ((Znth cur_vertex head_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth cur_vertex head_values (0 : Int)) head_values to_values weight_values next_values visited_edge dist_edge queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : (edge ≠ (-1))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH15 : ((0 : Int) <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH18 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full weight edge_count weight_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_map_3 : partial_map,
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ ((0 : Int) <= edge) ” &&
  “ (edge < edge_count) ” &&
  “ ((Znth edge to_values (0 : Int)) = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ ((Znth edge weight_values (0 : Int)) = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (Znth edge to_values (0 : Int))) ” &&
  “ ((Znth edge to_values (0 : Int)) < vertex_count) ” &&
  “ ((Znth edge to_values (0 : Int)) < 10) ” &&
  “ ((0 : Int) <= (Znth edge weight_values (0 : Int))) ” &&
  “ ((Znth edge weight_values (0 : Int)) <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge dist_edge_2 queue_map_3) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size)
) ∨
(
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : (edge ≠ (-1))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH15 : ((0 : Int) <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH18 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  TT && emp 
|--
  EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX queue_map_3 : partial_map,
  “ ((Znth edge to_values (0 : Int)) = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ ((Znth edge weight_values (0 : Int)) = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= (Znth edge to_values (0 : Int))) ” &&
  “ ((Znth edge to_values (0 : Int)) < vertex_count) ” &&
  “ ((Znth edge to_values (0 : Int)) < 10) ” &&
  “ ((0 : Int) <= (Znth edge weight_values (0 : Int))) ” &&
  “ ((Znth edge weight_values (0 : Int)) <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge dist_edge queue_map_2) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge_2 dist_edge queue_map_2 X) ”
  &&  emp
)

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : ((cur_distance + edge_weight) < (Znth neighbor dist_edge (0 : Int)))) (PreH2 : (cur_distance <= (1000000000 - edge_weight))) (PreH3 : (edge_weight >= (0 : Int))) (PreH4 : ((0 : Int) <= queue_size)) (PreH5 : (queue_size <= 100000)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (graph_has_size g vertex_count)) (PreH9 : (vertex_valid g source)) (PreH10 : (nonnegative_edges g)) (PreH11 : ((0 : Int) <= cur_vertex)) (PreH12 : (cur_vertex < vertex_count)) (PreH13 : ((0 : Int) <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : ((0 : Int) <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH18 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH19 : ((0 : Int) <= neighbor)) (PreH20 : (neighbor < vertex_count)) (PreH21 : (neighbor < 10)) (PreH22 : ((0 : Int) <= edge_weight)) (PreH23 : (edge_weight <= 1000000000)) (PreH24 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH25 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH26 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH27 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full dist 10 ((@replace_Znth Int) (neighbor) ((cur_distance + edge_weight)) (dist_edge)))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_after : (List Int), EX queue_map_before : partial_map, EX queue_map_after : partial_map, EX queue_size_after : Int,
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size < 100000) ” &&
  “ (queue_size < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ ((0 : Int) <= edge) ” &&
  “ (edge < edge_count) ” &&
  “ (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count) ” &&
  “ (neighbor < 10) ” &&
  “ ((0 : Int) <= edge_weight) ” &&
  “ (edge_weight <= 1000000000) ” &&
  “ ((cur_distance + edge_weight) = (cur_distance + edge_weight)) ” &&
  “ ((0 : Int) <= (cur_distance + edge_weight)) ” &&
  “ ((cur_distance + edge_weight) <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge dist_after queue_map_before) ” &&
  “ (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor (cur_distance + edge_weight) head_values to_values weight_values next_values visited_edge_2 dist_after queue_map_before X) ” &&
  “ (partial_map_update_or_add_pre queue_map_before neighbor (cur_distance + edge_weight)) ” &&
  “ (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor (cur_distance + edge_weight)) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_after)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_before queue_size)
) ∨
(
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : ((cur_distance + edge_weight) < (Znth neighbor dist_edge (0 : Int)))) (PreH2 : (cur_distance <= (1000000000 - edge_weight))) (PreH3 : (edge_weight >= (0 : Int))) (PreH4 : ((0 : Int) <= queue_size)) (PreH5 : (queue_size <= 100000)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (graph_has_size g vertex_count)) (PreH9 : (vertex_valid g source)) (PreH10 : (nonnegative_edges g)) (PreH11 : ((0 : Int) <= cur_vertex)) (PreH12 : (cur_vertex < vertex_count)) (PreH13 : ((0 : Int) <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : ((0 : Int) <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH18 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH19 : ((0 : Int) <= neighbor)) (PreH20 : (neighbor < vertex_count)) (PreH21 : (neighbor < 10)) (PreH22 : ((0 : Int) <= edge_weight)) (PreH23 : (edge_weight <= 1000000000)) (PreH24 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH25 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH26 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH27 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  TT && emp 
|--
  EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX queue_map_before : partial_map, EX queue_map_after : partial_map, EX queue_size_after : Int,
  “ (queue_size < 100000) ” &&
  “ (queue_size < heap_capacity) ” &&
  “ ((0 : Int) <= (cur_distance + ((@Znth Int) (edge) (weight_values) ((0 : Int))))) ” &&
  “ ((cur_distance + ((@Znth Int) (edge) (weight_values) ((0 : Int)))) <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge ((@replace_Znth Int) (((@Znth Int) (edge) (to_values) ((0 : Int)))) ((cur_distance + ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (dist_edge)) queue_map_2) ” &&
  “ (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge ((@Znth Int) (edge) (to_values) ((0 : Int))) (cur_distance + ((@Znth Int) (edge) (weight_values) ((0 : Int)))) head_values to_values weight_values next_values visited_edge_2 ((@replace_Znth Int) (((@Znth Int) (edge) (to_values) ((0 : Int)))) ((cur_distance + ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (dist_edge)) queue_map_2 X) ” &&
  “ (partial_map_update_or_add_pre queue_map_2 ((@Znth Int) (edge) (to_values) ((0 : Int))) (cur_distance + ((@Znth Int) (edge) (weight_values) ((0 : Int))))) ” &&
  “ (dk_map_queue_update_or_push_result queue_map_2 queue_map_after queue_size queue_size_after ((@Znth Int) (edge) (to_values) ((0 : Int))) (cur_distance + ((@Znth Int) (edge) (weight_values) ((0 : Int))))) ”
  &&  emp
)

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_before : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_after : (List Int)) (queue_map_after : partial_map) (queue_size_after : Int) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) (candidate : Int) (n_after : Int) ,
forall (PreH1 : (partial_map_update_or_add_size queue_map_before queue_size n_after neighbor candidate)) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size < 100000)) (PreH4 : (queue_size < heap_capacity)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count)) (PreH8 : (vertex_valid g source)) (PreH9 : (nonnegative_edges g)) (PreH10 : ((0 : Int) <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : ((0 : Int) <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : ((0 : Int) <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH17 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH18 : ((0 : Int) <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : ((0 : Int) <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (candidate = (cur_distance + edge_weight))) (PreH24 : ((0 : Int) <= candidate)) (PreH25 : (candidate <= 1000000000)) (PreH26 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH27 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before)) (PreH28 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X)) (PreH29 : (partial_map_update_or_add_pre queue_map_before neighbor candidate)) (PreH30 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate)) (PreH31 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full next edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 (partial_map_update_or_add (queue_map_before) (neighbor) (candidate)) n_after)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full dist 10 dist_after)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge : (List Int), EX queue_map_2 : partial_map,
  “ ((0 : Int) <= n_after) ” &&
  “ (n_after <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge queue_map_2) ” &&
  “ ((Znth edge next_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge queue_map_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 n_after))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge : (List Int), EX queue_map_2 : partial_map,
  “ ((0 : Int) <= n_after) ” &&
  “ (n_after <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge queue_map_2) ” &&
  “ ((0 : Int) <= (Znth edge next_values (0 : Int))) ” &&
  “ ((Znth edge next_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge queue_map_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 n_after))

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : ((cur_distance + edge_weight) >= (Znth neighbor dist_edge (0 : Int)))) (PreH2 : (cur_distance <= (1000000000 - edge_weight))) (PreH3 : (edge_weight >= (0 : Int))) (PreH4 : ((0 : Int) <= queue_size)) (PreH5 : (queue_size <= 100000)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (graph_has_size g vertex_count)) (PreH9 : (vertex_valid g source)) (PreH10 : (nonnegative_edges g)) (PreH11 : ((0 : Int) <= cur_vertex)) (PreH12 : (cur_vertex < vertex_count)) (PreH13 : ((0 : Int) <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : ((0 : Int) <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH18 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH19 : ((0 : Int) <= neighbor)) (PreH20 : (neighbor < vertex_count)) (PreH21 : (neighbor < 10)) (PreH22 : ((0 : Int) <= edge_weight)) (PreH23 : (edge_weight <= 1000000000)) (PreH24 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH25 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH26 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH27 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_map_3 : partial_map,
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_map_3) ” &&
  “ ((Znth edge next_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_map_3 : partial_map,
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_map_3) ” &&
  “ ((0 : Int) <= (Znth edge next_values (0 : Int))) ” &&
  “ ((Znth edge next_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_9_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : (cur_distance > (1000000000 - edge_weight))) (PreH2 : (edge_weight >= (0 : Int))) (PreH3 : ((0 : Int) <= queue_size)) (PreH4 : (queue_size <= 100000)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count)) (PreH8 : (vertex_valid g source)) (PreH9 : (nonnegative_edges g)) (PreH10 : ((0 : Int) <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : ((0 : Int) <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : ((0 : Int) <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH17 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH18 : ((0 : Int) <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : ((0 : Int) <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH24 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH25 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH26 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full next edge_count next_values)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_map_3 : partial_map,
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_map_3) ” &&
  “ ((Znth edge next_values (0 : Int)) = (-1)) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))
  ||
  (EX visited_cur_2 : (Int -> Prop), EX visited_edge_2 : (Int -> Prop), EX dist_edge_2 : (List Int), EX queue_map_3 : partial_map,
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values (0 : Int)) dist_edge_2 queue_map_3) ” &&
  “ ((0 : Int) <= (Znth edge next_values (0 : Int))) ” &&
  “ ((Znth edge next_values (0 : Int)) < edge_count) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values (0 : Int)) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge_2)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size))

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : (edge = (-1))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH15 : (edge = (-1))) (PreH16 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  EX visited_cur_2 : (Int -> Prop), EX dist_cur : (List Int), EX queue_map_3 : partial_map,
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_cur_2 dist_cur queue_map_3) ” &&
  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_cur queue_map_3 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_3 queue_size)
) ∨
(
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : (edge = (-1))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH15 : (edge = (-1))) (PreH16 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  TT && emp 
|--
  EX visited_cur_2 : (Int -> Prop), EX queue_map_3 : partial_map,
  “ (dijkstra_dk_map_loop_state g source visited_cur_2 dist_edge queue_map_2) ” &&
  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_edge queue_map_2 X) ”
  &&  emp
)

noncomputable def dijkstra_linked_forward_star_decrease_key_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_map : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map)) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X)) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map queue_size)
|--
  EX visited_out : (Int -> Prop), EX dist_out : (List Int), EX queue_map_out : partial_map,
  “ (queue_size = (0 : Int)) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_out dist_out queue_map_out) ” &&
  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_out dist_out queue_map_out X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (graph_state_model (g) (visited_out) (dist_out)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_out)
  ** (intArray.undef_full ( &( "queue_key" ) ) 100000)
  ** (intArray.undef_full ( &( "queue_data" ) ) 100000)
  ** (intArray.undef_full ( &( "queue_pos" ) ) 10)
) ∨
(
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (queue_map_empty : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_map : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map)) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X)) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map queue_size)
|--
  EX visited_out : (Int -> Prop), EX queue_map_out : partial_map,
  “ (queue_size = (0 : Int)) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_out dist_cur queue_map_out) ” &&
  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_out dist_cur queue_map_out X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (graph_state_model (g) (visited_out) (dist_cur)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.undef_full ( &( "queue_key" ) ) 100000)
  ** (intArray.undef_full ( &( "queue_data" ) ) 100000)
  ** (intArray.undef_full ( &( "queue_pos" ) ) 10)
)

noncomputable def dijkstra_linked_forward_star_decrease_key_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_out : (Int -> Prop)) (dist_out : (List Int)) (queue_map_out : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1) <= heap_capacity)) (PreH7 : (dijkstra_dk_map_loop_state g source visited_out dist_out queue_map_out)) (PreH8 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_out dist_out queue_map_out X)) (PreH9 : (forward_star_model g edge_count head_values to_values weight_values next_values)) (PreH10 : ((@MonadLib.StateRelMonad.safeExec state Unit) (graph_state_model (g) (visited_out) (dist_out)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_out)
|--
  EX visited_out_2 : (Int -> Prop), EX dist_out_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (graph_state_model (g) (visited_out_2) (dist_out_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_out_2)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) ,
forall (PreH1 : (graph_has_size g vertex_count)) (PreH2 : (vertex_valid g source)) (PreH3 : (nonnegative_edges g)) (PreH4 : ((0 : Int) < heap_capacity)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1) <= heap_capacity)) (PreH7 : ((0 : Int) <= edge_count)) (PreH8 : (edge_count <= 100000)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH10 : (vector_shape dist0)) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist0)
|--
  “ (source < vertex_count) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (vertex_count <= 10) ” &&
  “ ((0 : Int) < vertex_count) ”
) ∨
(
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) ,
forall (PreH1 : (edge_count <= INT_MAX)) (PreH2 : (source <= INT_MAX)) (PreH3 : (vertex_count <= INT_MAX)) (PreH4 : (edge_count >= INT_MIN)) (PreH5 : (source >= INT_MIN)) (PreH6 : (vertex_count >= INT_MIN)) (PreH7 : (graph_has_size g vertex_count)) (PreH8 : (vertex_valid g source)) (PreH9 : (nonnegative_edges g)) (PreH10 : ((0 : Int) < heap_capacity)) (PreH11 : (100000 <= heap_capacity)) (PreH12 : ((edge_count + 1) <= heap_capacity)) (PreH13 : ((0 : Int) <= edge_count)) (PreH14 : (edge_count <= 100000)) (PreH15 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH16 : (vector_shape dist0)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist0)
|--
  “ ((0 : Int) < vertex_count) ” &&
  “ (vertex_count <= 10) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source < vertex_count) ”
)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) ,
forall (PreH1 : (edge_count <= INT_MAX)) (PreH2 : (source <= INT_MAX)) (PreH3 : (vertex_count <= INT_MAX)) (PreH4 : (edge_count >= INT_MIN)) (PreH5 : (source >= INT_MIN)) (PreH6 : (vertex_count >= INT_MIN)) (PreH7 : (graph_has_size g vertex_count)) (PreH8 : (vertex_valid g source)) (PreH9 : (nonnegative_edges g)) (PreH10 : ((0 : Int) < heap_capacity)) (PreH11 : (100000 <= heap_capacity)) (PreH12 : ((edge_count + 1) <= heap_capacity)) (PreH13 : ((0 : Int) <= edge_count)) (PreH14 : (edge_count <= 100000)) (PreH15 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH16 : (vector_shape dist0)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist0)
|--
  “ ((0 : Int) < vertex_count) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) ,
forall (PreH1 : (edge_count <= INT_MAX)) (PreH2 : (source <= INT_MAX)) (PreH3 : (vertex_count <= INT_MAX)) (PreH4 : (edge_count >= INT_MIN)) (PreH5 : (source >= INT_MIN)) (PreH6 : (vertex_count >= INT_MIN)) (PreH7 : (graph_has_size g vertex_count)) (PreH8 : (vertex_valid g source)) (PreH9 : (nonnegative_edges g)) (PreH10 : ((0 : Int) < heap_capacity)) (PreH11 : (100000 <= heap_capacity)) (PreH12 : ((edge_count + 1) <= heap_capacity)) (PreH13 : ((0 : Int) <= edge_count)) (PreH14 : (edge_count <= 100000)) (PreH15 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH16 : (vector_shape dist0)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist0)
|--
  “ (vertex_count <= 10) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) ,
forall (PreH1 : (edge_count <= INT_MAX)) (PreH2 : (source <= INT_MAX)) (PreH3 : (vertex_count <= INT_MAX)) (PreH4 : (edge_count >= INT_MIN)) (PreH5 : (source >= INT_MIN)) (PreH6 : (vertex_count >= INT_MIN)) (PreH7 : (graph_has_size g vertex_count)) (PreH8 : (vertex_valid g source)) (PreH9 : (nonnegative_edges g)) (PreH10 : ((0 : Int) < heap_capacity)) (PreH11 : (100000 <= heap_capacity)) (PreH12 : ((edge_count + 1) <= heap_capacity)) (PreH13 : ((0 : Int) <= edge_count)) (PreH14 : (edge_count <= 100000)) (PreH15 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH16 : (vector_shape dist0)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist0)
|--
  “ ((0 : Int) <= source) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) ,
forall (PreH1 : (edge_count <= INT_MAX)) (PreH2 : (source <= INT_MAX)) (PreH3 : (vertex_count <= INT_MAX)) (PreH4 : (edge_count >= INT_MIN)) (PreH5 : (source >= INT_MIN)) (PreH6 : (vertex_count >= INT_MIN)) (PreH7 : (graph_has_size g vertex_count)) (PreH8 : (vertex_valid g source)) (PreH9 : (nonnegative_edges g)) (PreH10 : ((0 : Int) < heap_capacity)) (PreH11 : (100000 <= heap_capacity)) (PreH12 : ((edge_count + 1) <= heap_capacity)) (PreH13 : ((0 : Int) <= edge_count)) (PreH14 : (edge_count <= 100000)) (PreH15 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH16 : (vector_shape dist0)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist0)
|--
  “ (source < vertex_count) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (dist0 : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) ,
forall (PreH1 : (graph_has_size g vertex_count)) (PreH2 : (vertex_valid g source)) (PreH3 : (nonnegative_edges g)) (PreH4 : ((0 : Int) < heap_capacity)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1) <= heap_capacity)) (PreH7 : ((0 : Int) <= edge_count)) (PreH8 : (edge_count <= 100000)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH10 : (vector_shape dist0)) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist0)
|--
  “ ((0 : Int) < vertex_count) ” &&
  “ (vertex_count <= 10) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source < vertex_count) ” &&
  “ (vector_shape dist0) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ ((0 : Int) <= edge_count) ” &&
  “ (edge_count <= 100000) ” &&
  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X) ” &&
  “ (vector_shape dist0) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full dist 10 dist0)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure (programVariables := programVariables) -> dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_aux (programVariables := programVariables)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (dist_init : (List Int)) (i : Int) ,
forall (PreH1 : (i < 10)) (PreH2 : ((0 : Int) <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count)) (PreH5 : (vertex_valid g source)) (PreH6 : (nonnegative_edges g)) (PreH7 : ((0 : Int) < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init)) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Int) ((-1)) (i)))
  ** (intArray.undef_seg ( &( "queue_pos" ) ) i 10)
|--
  “ (i < 10) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= 10) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_init_dist vertex_count source dist_init) ” &&
  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (((( &( "queue_pos" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "queue_pos" ) ) (i + 1) 10)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (intArray.undef_seg (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.undef_seg (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (0 : Int) 100000)
  ** (intArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Int) ((-1)) (i)))

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH10 : (visited_set_empty visited_init)) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source)) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
|--
  “ (source < 10) ” &&
  “ ((0 : Int) <= source) ”
) ∨
(
forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size <= INT_MAX)) (PreH2 : (edge_count <= INT_MAX)) (PreH3 : (source <= INT_MAX)) (PreH4 : (vertex_count <= INT_MAX)) (PreH5 : (queue_size >= INT_MIN)) (PreH6 : (edge_count >= INT_MIN)) (PreH7 : (source >= INT_MIN)) (PreH8 : (vertex_count >= INT_MIN)) (PreH9 : (queue_size = (0 : Int))) (PreH10 : (graph_has_size g vertex_count)) (PreH11 : (vertex_valid g source)) (PreH12 : (nonnegative_edges g)) (PreH13 : ((0 : Int) < heap_capacity)) (PreH14 : (100000 <= heap_capacity)) (PreH15 : ((edge_count + 1) <= heap_capacity)) (PreH16 : (dijkstra_init_dist vertex_count source dist_init)) (PreH17 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH18 : (visited_set_empty visited_init)) (PreH19 : (queue_map_empty = partial_map_empty)) (PreH20 : (partial_map_absent queue_map_empty source)) (PreH21 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH22 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
|--
  “ ((0 : Int) <= source) ” &&
  “ (source < 10) ”
)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size <= INT_MAX)) (PreH2 : (edge_count <= INT_MAX)) (PreH3 : (source <= INT_MAX)) (PreH4 : (vertex_count <= INT_MAX)) (PreH5 : (queue_size >= INT_MIN)) (PreH6 : (edge_count >= INT_MIN)) (PreH7 : (source >= INT_MIN)) (PreH8 : (vertex_count >= INT_MIN)) (PreH9 : (queue_size = (0 : Int))) (PreH10 : (graph_has_size g vertex_count)) (PreH11 : (vertex_valid g source)) (PreH12 : (nonnegative_edges g)) (PreH13 : ((0 : Int) < heap_capacity)) (PreH14 : (100000 <= heap_capacity)) (PreH15 : ((edge_count + 1) <= heap_capacity)) (PreH16 : (dijkstra_init_dist vertex_count source dist_init)) (PreH17 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH18 : (visited_set_empty visited_init)) (PreH19 : (queue_map_empty = partial_map_empty)) (PreH20 : (partial_map_absent queue_map_empty source)) (PreH21 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH22 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
|--
  “ ((0 : Int) <= source) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size <= INT_MAX)) (PreH2 : (edge_count <= INT_MAX)) (PreH3 : (source <= INT_MAX)) (PreH4 : (vertex_count <= INT_MAX)) (PreH5 : (queue_size >= INT_MIN)) (PreH6 : (edge_count >= INT_MIN)) (PreH7 : (source >= INT_MIN)) (PreH8 : (vertex_count >= INT_MIN)) (PreH9 : (queue_size = (0 : Int))) (PreH10 : (graph_has_size g vertex_count)) (PreH11 : (vertex_valid g source)) (PreH12 : (nonnegative_edges g)) (PreH13 : ((0 : Int) < heap_capacity)) (PreH14 : (100000 <= heap_capacity)) (PreH15 : ((edge_count + 1) <= heap_capacity)) (PreH16 : (dijkstra_init_dist vertex_count source dist_init)) (PreH17 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH18 : (visited_set_empty visited_init)) (PreH19 : (queue_map_empty = partial_map_empty)) (PreH20 : (partial_map_absent queue_map_empty source)) (PreH21 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH22 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  ((( &( "vertex_count" ) )) # Int |-> (vertex_count))
  ** ((( &( "source" ) )) # Int |-> (source))
  ** ((( &( "edge_count" ) )) # Int |-> (edge_count))
  ** ((( &( "head" ) )) # Ptr |-> (head))
  ** ((( &( "to" ) )) # Ptr |-> («to»))
  ** ((( &( "weight" ) )) # Ptr |-> (weight))
  ** ((( &( "next" ) )) # Ptr |-> (next))
  ** ((( &( "dist" ) )) # Ptr |-> (dist))
  ** ((( &( "queue_size" ) )) # Int |-> (queue_size))
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
|--
  “ (source < 10) ”

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_aux [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (visited_init : (Int -> Prop)) (dist_init : (List Int)) (queue_map_initial_after : partial_map) (queue_size : Int) ,
forall (PreH1 : (queue_size = (0 : Int))) (PreH2 : (graph_has_size g vertex_count)) (PreH3 : (vertex_valid g source)) (PreH4 : (nonnegative_edges g)) (PreH5 : ((0 : Int) < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X)) (PreH10 : (visited_set_empty visited_init)) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source)) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int))) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty (0 : Int))
|--
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size < 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source < 10) ” &&
  “ (partial_map_absent queue_map_empty source) ” &&
  “ (queue_size = (0 : Int)) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (dijkstra_init_dist vertex_count source dist_init) ” &&
  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X) ” &&
  “ (visited_set_empty visited_init) ” &&
  “ (queue_map_empty = partial_map_empty) ” &&
  “ (partial_map_absent queue_map_empty source) ” &&
  “ (dk_map_queue_push_result queue_map_empty queue_map_initial_after source (0 : Int)) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_empty queue_size)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_init)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure (programVariables := programVariables) -> dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_aux (programVariables := programVariables)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_size : Int) ,
forall (PreH1 : (queue_size ≠ (0 : Int))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map)) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X)) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map queue_size)
|--
  “ (1 <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ (queue_size ≠ (0 : Int)) ” &&
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map) ” &&
  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map queue_size)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (dist_cur : (List Int)) (queue_map_before : partial_map) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count)) (PreH6 : (vertex_valid g source)) (PreH7 : (nonnegative_edges g)) (PreH8 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map_before)) (PreH9 : (storage_index cur_vertex)) (PreH10 : ((0 : Int) <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : (cur_vertex < 10)) (PreH13 : ((0 : Int) <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : (dk_map_queue_pop_result queue_map_before queue_map_2 cur_vertex cur_distance)) (PreH16 : (dijkstra_dk_map_after_pop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map_2 cur_vertex cur_distance X)) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size < 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map_before) ” &&
  “ (storage_index cur_vertex) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ (cur_vertex < 10) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (dk_map_queue_pop_result queue_map_before queue_map_2 cur_vertex cur_distance) ” &&
  “ (dijkstra_dk_map_after_pop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map_2 cur_vertex cur_distance X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (((head + (cur_vertex * sizeof(INT)))) # Int |-> ((Znth cur_vertex head_values (0 : Int))))
  ** (intArray.missing_i head cur_vertex (0 : Int) vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_cur)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : (edge ≠ (-1))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH15 : ((0 : Int) <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH18 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ (edge ≠ (-1)) ” &&
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur cur_vertex visited_edge) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2) ” &&
  “ ((0 : Int) <= edge) ” &&
  “ (edge < edge_count) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (((«to» + (edge * sizeof(INT)))) # Int |-> ((Znth edge to_values (0 : Int))))
  ** (intArray.missing_i «to» edge (0 : Int) edge_count to_values)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) ,
forall (PreH1 : (edge ≠ (-1))) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH15 : ((0 : Int) <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH18 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full «to» edge_count to_values)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ (edge ≠ (-1)) ” &&
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ (visited_set_add visited_cur cur_vertex visited_edge) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2) ” &&
  “ ((0 : Int) <= edge) ” &&
  “ (edge < edge_count) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (((weight + (edge * sizeof(INT)))) # Int |-> ((Znth edge weight_values (0 : Int))))
  ** (intArray.missing_i weight edge (0 : Int) edge_count weight_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : (cur_distance <= (1000000000 - edge_weight))) (PreH2 : (edge_weight >= (0 : Int))) (PreH3 : ((0 : Int) <= queue_size)) (PreH4 : (queue_size <= 100000)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count)) (PreH8 : (vertex_valid g source)) (PreH9 : (nonnegative_edges g)) (PreH10 : ((0 : Int) <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : ((0 : Int) <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : ((0 : Int) <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH17 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH18 : ((0 : Int) <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : ((0 : Int) <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH24 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH25 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH26 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ (cur_distance <= (1000000000 - edge_weight)) ” &&
  “ (edge_weight >= (0 : Int)) ” &&
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ ((0 : Int) <= edge) ” &&
  “ (edge < edge_count) ” &&
  “ (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count) ” &&
  “ (neighbor < 10) ” &&
  “ ((0 : Int) <= edge_weight) ” &&
  “ (edge_weight <= 1000000000) ” &&
  “ (visited_set_add visited_cur cur_vertex visited_edge) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (((dist + (neighbor * sizeof(INT)))) # Int |-> ((Znth neighbor dist_edge (0 : Int))))
  ** (intArray.missing_i dist neighbor (0 : Int) 10 dist_edge)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : ((cur_distance + edge_weight) < (Znth neighbor dist_edge (0 : Int)))) (PreH2 : (cur_distance <= (1000000000 - edge_weight))) (PreH3 : (edge_weight >= (0 : Int))) (PreH4 : ((0 : Int) <= queue_size)) (PreH5 : (queue_size <= 100000)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (graph_has_size g vertex_count)) (PreH9 : (vertex_valid g source)) (PreH10 : (nonnegative_edges g)) (PreH11 : ((0 : Int) <= cur_vertex)) (PreH12 : (cur_vertex < vertex_count)) (PreH13 : ((0 : Int) <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : ((0 : Int) <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH18 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH19 : ((0 : Int) <= neighbor)) (PreH20 : (neighbor < vertex_count)) (PreH21 : (neighbor < 10)) (PreH22 : ((0 : Int) <= edge_weight)) (PreH23 : (edge_weight <= 1000000000)) (PreH24 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH25 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH26 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH27 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full dist 10 dist_edge)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ ((cur_distance + edge_weight) < (Znth neighbor dist_edge (0 : Int))) ” &&
  “ (cur_distance <= (1000000000 - edge_weight)) ” &&
  “ (edge_weight >= (0 : Int)) ” &&
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ ((0 : Int) <= edge) ” &&
  “ (edge < edge_count) ” &&
  “ (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count) ” &&
  “ (neighbor < 10) ” &&
  “ ((0 : Int) <= edge_weight) ” &&
  “ (edge_weight <= 1000000000) ” &&
  “ (visited_set_add visited_cur cur_vertex visited_edge) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (((dist + (neighbor * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i dist neighbor (0 : Int) 10 dist_edge)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_before : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_after : (List Int)) (queue_map_after : partial_map) (queue_size_after : Int) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) (candidate : Int) ,
forall (PreH1 : ((0 : Int) <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (queue_size < heap_capacity)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count)) (PreH7 : (vertex_valid g source)) (PreH8 : (nonnegative_edges g)) (PreH9 : ((0 : Int) <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : ((0 : Int) <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : ((0 : Int) <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH16 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH17 : ((0 : Int) <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : ((0 : Int) <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (candidate = (cur_distance + edge_weight))) (PreH23 : ((0 : Int) <= candidate)) (PreH24 : (candidate <= 1000000000)) (PreH25 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH26 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before)) (PreH27 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X)) (PreH28 : (partial_map_update_or_add_pre queue_map_before neighbor candidate)) (PreH29 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate)) (PreH30 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_after)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_before queue_size)
|--
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size < 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < 10) ” &&
  “ (partial_map_update_or_add_pre queue_map_before neighbor candidate) ” &&
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size < 100000) ” &&
  “ (queue_size < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ ((0 : Int) <= edge) ” &&
  “ (edge < edge_count) ” &&
  “ (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count) ” &&
  “ (neighbor < 10) ” &&
  “ ((0 : Int) <= edge_weight) ” &&
  “ (edge_weight <= 1000000000) ” &&
  “ (candidate = (cur_distance + edge_weight)) ” &&
  “ ((0 : Int) <= candidate) ” &&
  “ (candidate <= 1000000000) ” &&
  “ (visited_set_add visited_cur cur_vertex visited_edge) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before) ” &&
  “ (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X) ” &&
  “ (partial_map_update_or_add_pre queue_map_before neighbor candidate) ” &&
  “ (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_before queue_size)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_after)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (queue_map_before : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_after : (List Int)) (queue_map_after : partial_map) (queue_size_after : Int) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) (candidate : Int) (n_after : Int) ,
forall (PreH1 : (partial_map_update_or_add_size queue_map_before queue_size n_after neighbor candidate)) (PreH2 : ((0 : Int) <= queue_size)) (PreH3 : (queue_size < 100000)) (PreH4 : (queue_size < heap_capacity)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count)) (PreH8 : (vertex_valid g source)) (PreH9 : (nonnegative_edges g)) (PreH10 : ((0 : Int) <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : ((0 : Int) <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : ((0 : Int) <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH17 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH18 : ((0 : Int) <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : ((0 : Int) <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (candidate = (cur_distance + edge_weight))) (PreH24 : ((0 : Int) <= candidate)) (PreH25 : (candidate <= 1000000000)) (PreH26 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH27 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before)) (PreH28 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X)) (PreH29 : (partial_map_update_or_add_pre queue_map_before neighbor candidate)) (PreH30 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate)) (PreH31 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 (partial_map_update_or_add (queue_map_before) (neighbor) (candidate)) n_after)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_after)
|--
  “ (partial_map_update_or_add_size queue_map_before queue_size n_after neighbor candidate) ” &&
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size < 100000) ” &&
  “ (queue_size < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ ((0 : Int) <= edge) ” &&
  “ (edge < edge_count) ” &&
  “ (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count) ” &&
  “ (neighbor < 10) ” &&
  “ ((0 : Int) <= edge_weight) ” &&
  “ (edge_weight <= 1000000000) ” &&
  “ (candidate = (cur_distance + edge_weight)) ” &&
  “ ((0 : Int) <= candidate) ” &&
  “ (candidate <= 1000000000) ” &&
  “ (visited_set_add visited_cur cur_vertex visited_edge) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before) ” &&
  “ (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X) ” &&
  “ (partial_map_update_or_add_pre queue_map_before neighbor candidate) ” &&
  “ (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (((next + (edge * sizeof(INT)))) # Int |-> ((Znth edge next_values (0 : Int))))
  ** (intArray.missing_i next edge (0 : Int) edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 (partial_map_update_or_add (queue_map_before) (neighbor) (candidate)) n_after)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full dist 10 dist_after)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : ((cur_distance + edge_weight) >= (Znth neighbor dist_edge (0 : Int)))) (PreH2 : (cur_distance <= (1000000000 - edge_weight))) (PreH3 : (edge_weight >= (0 : Int))) (PreH4 : ((0 : Int) <= queue_size)) (PreH5 : (queue_size <= 100000)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1) <= heap_capacity)) (PreH8 : (graph_has_size g vertex_count)) (PreH9 : (vertex_valid g source)) (PreH10 : (nonnegative_edges g)) (PreH11 : ((0 : Int) <= cur_vertex)) (PreH12 : (cur_vertex < vertex_count)) (PreH13 : ((0 : Int) <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : ((0 : Int) <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH18 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH19 : ((0 : Int) <= neighbor)) (PreH20 : (neighbor < vertex_count)) (PreH21 : (neighbor < 10)) (PreH22 : ((0 : Int) <= edge_weight)) (PreH23 : (edge_weight <= 1000000000)) (PreH24 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH25 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH26 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH27 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full dist 10 dist_edge)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ ((cur_distance + edge_weight) >= (Znth neighbor dist_edge (0 : Int))) ” &&
  “ (cur_distance <= (1000000000 - edge_weight)) ” &&
  “ (edge_weight >= (0 : Int)) ” &&
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ ((0 : Int) <= edge) ” &&
  “ (edge < edge_count) ” &&
  “ (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count) ” &&
  “ (neighbor < 10) ” &&
  “ ((0 : Int) <= edge_weight) ” &&
  “ (edge_weight <= 1000000000) ” &&
  “ (visited_set_add visited_cur cur_vertex visited_edge) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (((next + (edge * sizeof(INT)))) # Int |-> ((Znth edge next_values (0 : Int))))
  ** (intArray.missing_i next edge (0 : Int) edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)

noncomputable def dijkstra_linked_forward_star_decrease_key_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (head_values : (List Int)) (to_values : (List Int)) (weight_values : (List Int)) (next_values : (List Int)) (X : (Unit -> (state -> Prop))) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) (queue_map_empty : partial_map) (queue_map : partial_map) (visited_cur : (Int -> Prop)) (visited_edge : (Int -> Prop)) (dist_edge : (List Int)) (queue_map_2 : partial_map) (queue_size : Int) (cur_vertex : Int) (cur_distance : Int) (edge : Int) (neighbor : Int) (edge_weight : Int) ,
forall (PreH1 : (cur_distance > (1000000000 - edge_weight))) (PreH2 : (edge_weight >= (0 : Int))) (PreH3 : ((0 : Int) <= queue_size)) (PreH4 : (queue_size <= 100000)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count)) (PreH8 : (vertex_valid g source)) (PreH9 : (nonnegative_edges g)) (PreH10 : ((0 : Int) <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : ((0 : Int) <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : ((0 : Int) <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int))))) (PreH17 : (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int))))) (PreH18 : ((0 : Int) <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : ((0 : Int) <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (visited_set_add visited_cur cur_vertex visited_edge)) (PreH24 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2)) (PreH25 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X)) (PreH26 : (forward_star_model g edge_count head_values to_values weight_values next_values)) ,
  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)
|--
  “ (cur_distance > (1000000000 - edge_weight)) ” &&
  “ (edge_weight >= (0 : Int)) ” &&
  “ ((0 : Int) <= queue_size) ” &&
  “ (queue_size <= 100000) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) <= cur_vertex) ” &&
  “ (cur_vertex < vertex_count) ” &&
  “ ((0 : Int) <= cur_distance) ” &&
  “ (cur_distance <= 1000000000) ” &&
  “ ((0 : Int) <= edge) ” &&
  “ (edge < edge_count) ” &&
  “ (neighbor = ((@Znth Int) (edge) (to_values) ((0 : Int)))) ” &&
  “ (edge_weight = ((@Znth Int) (edge) (weight_values) ((0 : Int)))) ” &&
  “ ((0 : Int) <= neighbor) ” &&
  “ (neighbor < vertex_count) ” &&
  “ (neighbor < 10) ” &&
  “ ((0 : Int) <= edge_weight) ” &&
  “ (edge_weight <= 1000000000) ” &&
  “ (visited_set_add visited_cur cur_vertex visited_edge) ” &&
  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2) ” &&
  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (((next + (edge * sizeof(INT)))) # Int |-> ((Znth edge next_values (0 : Int))))
  ** (intArray.missing_i next edge (0 : Int) edge_count next_values)
  ** (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full dist 10 dist_edge)
  ** (store_heap (( &( "queue_key" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_data" ) ) + ((0 : Int) * sizeof(INT))) (( &( "queue_pos" ) ) + ((0 : Int) * sizeof(INT))) 10 100000 queue_map_2 queue_size)

noncomputable def dijkstra_linked_forward_star_decrease_key_low_level_spec_entail_high_level_spec [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (g : G) (dist0 : (List Int)) (vertex_count : Int) (source : Int) (edge_count : Int) (head : Int) («to» : Int) (weight : Int) (next : Int) (dist : Int) ,
  (“ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ (shortest_path_relaxation_bounded g source 1000000000) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ ((0 : Int) <= edge_count) ” &&
  “ (edge_count <= 100000) ” &&
  “ (vector_shape dist0) ”
  &&  (GraphForwardStar.store_graph g edge_count head «to» weight next)
  ** (intArray.full dist 10 dist0))
|--
  EX g_2 : G,
  EX head_values : (List Int),
  EX to_values : (List Int),
  EX weight_values : (List Int),
  EX next_values : (List Int),
  EX dist0_2 : (List Int),
  EX X : (Unit -> (state -> Prop)),
  (“ (graph_has_size g_2 vertex_count) ” &&
  “ (vertex_valid g_2 source) ” &&
  “ (nonnegative_edges g_2) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ ((0 : Int) <= edge_count) ” &&
  “ (edge_count <= 100000) ” &&
  “ (dijkstra_dk_lfs_initial_refines g_2 source head_values to_values weight_values next_values X) ” &&
  “ (vector_shape dist0_2) ” &&
  “ (forward_star_model g_2 edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist0_2))
  **
  (  (EX visited_out : (Int -> Prop), EX dist_out_2 : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (graph_state_model (g_2) (visited_out) (dist_out_2)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_out_2))
  -*
  (EX dist_out : (List Int),
  “ (dijkstra_shortest_dist g source dist_out) ”
  &&  (GraphForwardStar.store_graph g edge_count head «to» weight next)
  ** (intArray.full dist 10 dist_out)))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_dijkstra_linked_forward_star_init_safety_wit_1 : dijkstra_linked_forward_star_init_safety_wit_1 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_init_safety_wit_2 : dijkstra_linked_forward_star_init_safety_wit_2 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_init_safety_wit_3 : dijkstra_linked_forward_star_init_safety_wit_3 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_init_safety_wit_4 : dijkstra_linked_forward_star_init_safety_wit_4 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_init_safety_wit_5 : dijkstra_linked_forward_star_init_safety_wit_5 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_init_safety_wit_6 : dijkstra_linked_forward_star_init_safety_wit_6 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_init_partial_solve_wit_1 : dijkstra_linked_forward_star_init_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_init_partial_solve_wit_2 : dijkstra_linked_forward_star_init_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_1 : dijkstra_linked_forward_star_decrease_key_safety_wit_1 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_2 : dijkstra_linked_forward_star_decrease_key_safety_wit_2 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_3 : dijkstra_linked_forward_star_decrease_key_safety_wit_3 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_4 : dijkstra_linked_forward_star_decrease_key_safety_wit_4 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_5 : dijkstra_linked_forward_star_decrease_key_safety_wit_5 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_6 : dijkstra_linked_forward_star_decrease_key_safety_wit_6 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_7 : dijkstra_linked_forward_star_decrease_key_safety_wit_7 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_8 : dijkstra_linked_forward_star_decrease_key_safety_wit_8 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_9 : dijkstra_linked_forward_star_decrease_key_safety_wit_9 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_10 : dijkstra_linked_forward_star_decrease_key_safety_wit_10 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_11 : dijkstra_linked_forward_star_decrease_key_safety_wit_11 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_12 : dijkstra_linked_forward_star_decrease_key_safety_wit_12 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_13 : dijkstra_linked_forward_star_decrease_key_safety_wit_13 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_14 : dijkstra_linked_forward_star_decrease_key_safety_wit_14 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_15 : dijkstra_linked_forward_star_decrease_key_safety_wit_15 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_16 : dijkstra_linked_forward_star_decrease_key_safety_wit_16 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_17 : dijkstra_linked_forward_star_decrease_key_safety_wit_17 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_18 : dijkstra_linked_forward_star_decrease_key_safety_wit_18 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_19 : dijkstra_linked_forward_star_decrease_key_safety_wit_19 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_20 : dijkstra_linked_forward_star_decrease_key_safety_wit_20 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_21 : dijkstra_linked_forward_star_decrease_key_safety_wit_21 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_22 : dijkstra_linked_forward_star_decrease_key_safety_wit_22 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_23 : dijkstra_linked_forward_star_decrease_key_safety_wit_23 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_24 : dijkstra_linked_forward_star_decrease_key_safety_wit_24 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_25 : dijkstra_linked_forward_star_decrease_key_safety_wit_25 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_26 : dijkstra_linked_forward_star_decrease_key_safety_wit_26 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_27 : dijkstra_linked_forward_star_decrease_key_safety_wit_27 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_28 : dijkstra_linked_forward_star_decrease_key_safety_wit_28 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_29 : dijkstra_linked_forward_star_decrease_key_safety_wit_29 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_30 : dijkstra_linked_forward_star_decrease_key_safety_wit_30 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_31 : dijkstra_linked_forward_star_decrease_key_safety_wit_31 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_32 : dijkstra_linked_forward_star_decrease_key_safety_wit_32 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_return_wit_1 : dijkstra_linked_forward_star_decrease_key_return_wit_1 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_2 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_4 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_5 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_6 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_7 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_8 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_9 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_10 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_11 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_12 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_13 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_init_entail_wit_1 : dijkstra_linked_forward_star_init_entail_wit_1 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_init_entail_wit_2 : dijkstra_linked_forward_star_init_entail_wit_2 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_init_return_wit_1 : dijkstra_linked_forward_star_init_return_wit_1 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_1 : dijkstra_linked_forward_star_decrease_key_entail_wit_1 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_2 : dijkstra_linked_forward_star_decrease_key_entail_wit_2 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_3 : dijkstra_linked_forward_star_decrease_key_entail_wit_3 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_4 : dijkstra_linked_forward_star_decrease_key_entail_wit_4 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_5 : dijkstra_linked_forward_star_decrease_key_entail_wit_5 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_6 : dijkstra_linked_forward_star_decrease_key_entail_wit_6 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_7 : dijkstra_linked_forward_star_decrease_key_entail_wit_7 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_8 : dijkstra_linked_forward_star_decrease_key_entail_wit_8 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_1 : dijkstra_linked_forward_star_decrease_key_entail_wit_9_1 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_2 : dijkstra_linked_forward_star_decrease_key_entail_wit_9_2 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_3 : dijkstra_linked_forward_star_decrease_key_entail_wit_9_3 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_10 : dijkstra_linked_forward_star_decrease_key_entail_wit_10 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_11 : dijkstra_linked_forward_star_decrease_key_entail_wit_11 (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure (programVariables := programVariables)
  proof_of_dijkstra_linked_forward_star_decrease_key_low_level_spec_entail_high_level_spec : dijkstra_linked_forward_star_decrease_key_low_level_spec_entail_high_level_spec (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_goal
