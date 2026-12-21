import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_index_def_h_program_spec
import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_index_def_h_program
import MonadLib.StateRelMonad.safeexec_lib
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program
open SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_index_def_h_program
open MonadLib MonadLib.StateRelMonad
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib
open DijkstraLinkedForwardStar
open DijkstraIndexQueue
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance Dijkstra_linked_forward_star_index_queue_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.dijkstra_linked_forward_star_index_queue.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL g : G,
ALL head_values : (List Int),
ALL to_values : (List Int),
ALL weight_values : (List Int),
ALL next_values : (List Int),
ALL dist0 : (List Int),
ALL X : (Unit -> (state -> Prop)),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((vertex_count, (source, (edge_count, (head, («to», (weight, (next, dist))))))) : Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ (graph_has_size g vertex_count) ” &&
  “ (vertex_valid g source) ” &&
  “ (nonnegative_edges g) ” &&
  “ ((0 : Int) < heap_capacity) ” &&
  “ (100000 <= heap_capacity) ” &&
  “ ((edge_count + 1) <= heap_capacity) ” &&
  “ ((0 : Int) <= edge_count) ” &&
  “ (edge_count <= 100000) ” &&
  “ (dijkstra_heap_lfs_initial_refines g source head_values to_values weight_values next_values X) ” &&
  “ (vector_shape dist0) ” &&
  “ (forward_star_model g edge_count head_values to_values weight_values next_values) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist0)))
(fun ((vertex_count, (source, (edge_count, (head, («to», (weight, (next, dist))))))) : Int × Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX visited_out : (Int -> Prop), EX dist_out : (List Int),
  “ ((@MonadLib.StateRelMonad.safeExec state Unit) (graph_state_model (g) (visited_out) (dist_out)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  state) _ Unit) ( Unit.unit )) X) ”
  &&  (intArray.full head vertex_count head_values)
  ** (intArray.full «to» edge_count to_values)
  ** (intArray.full weight edge_count weight_values)
  ** (intArray.full next edge_count next_values)
  ** (intArray.full dist 10 dist_out))) F)

noncomputable def FnPtrSpec.dijkstra_linked_forward_star_index_queue.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dijkstra_linked_forward_star_index_queue" ) ) (Specs.dijkstra_linked_forward_star_index_queue.low_level_spec (programVariables := programVariables))

noncomputable def Specs.dijkstra_linked_forward_star_index_queue.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL g : G,
ALL dist0 : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((vertex_count, (source, (edge_count, (head, («to», (weight, (next, dist))))))) : Int × Int × Int × Int × Int × Int × Int × Int) =>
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
  ** (intArray.full dist 10 dist0)))
(fun ((vertex_count, (source, (edge_count, (head, («to», (weight, (next, dist))))))) : Int × Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX dist_out : (List Int),
  “ (dijkstra_shortest_dist g source dist_out) ”
  &&  (GraphForwardStar.store_graph g edge_count head «to» weight next)
  ** (intArray.full dist 10 dist_out))) F)

noncomputable def FnPtrSpec.dijkstra_linked_forward_star_index_queue.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dijkstra_linked_forward_star_index_queue" ) ) (Specs.dijkstra_linked_forward_star_index_queue.high_level_spec (programVariables := programVariables))

noncomputable def Specs.dijkstra_linked_forward_star_init.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL dist0 : (List Int),
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((vertex_count, (source, dist)) : Int × Int × Int) =>
  (“ ((0 : Int) < vertex_count) ” &&
  “ (vertex_count <= 10) ” &&
  “ ((0 : Int) <= source) ” &&
  “ (source < vertex_count) ” &&
  “ (vector_shape dist0) ”
  &&  (intArray.full dist 10 dist0)))
(fun ((vertex_count, (source, dist)) : Int × Int × Int) (_ : Unit) =>
  (EX dist1 : (List Int),
  “ (dijkstra_init_dist vertex_count source dist1) ”
  &&  (intArray.full dist 10 dist1))) F)

noncomputable def FnPtrSpec.dijkstra_linked_forward_star_init.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "dijkstra_linked_forward_star_init" ) ) (Specs.dijkstra_linked_forward_star_init.default (programVariables := programVariables))

noncomputable def Specs.pop.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_index_def_h_program_spec.Specs.pop.default (programVariables := programVariables)

noncomputable def FnPtrSpec.pop.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pop" ) ) (Specs.pop.default (programVariables := programVariables))

noncomputable def Specs.build.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_index_def_h_program_spec.Specs.build.default (programVariables := programVariables)

noncomputable def FnPtrSpec.build.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "build" ) ) (Specs.build.default (programVariables := programVariables))

noncomputable def Specs.push.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.Dijkstra.priority_queue_index_def_h_program_spec.Specs.push.default (programVariables := programVariables)

noncomputable def FnPtrSpec.push.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "push" ) ) (Specs.push.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_c_program_spec
