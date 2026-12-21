import SimpleC.EE.LLM_bench.Algorithms.Prim.priority_queue_decrease_key_def_h_program_spec
import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program
import SimpleC.EE.LLM_bench.Algorithms.Prim.priority_queue_decrease_key_def_h_program
import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib
import MonadLib.StateRelMonad.safeexec_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program
open SimpleC.EE.LLM_bench.Algorithms.Prim.priority_queue_decrease_key_def_h_program
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
open MonadLib MonadLib.StateRelMonad
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance prim_forward_star_heap_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.prim_forward_star_heap.low_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "mst_tree") 0))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL lf : (List Int),
ALL lt : (List Int),
ALL lw : (List Int),
ALL g : G,
ALL src : Int,
ALL X : (Unit -> (St -> Prop)),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "mst_tree") 0)))
(fun ((from_arr, (to_arr, (weight_arr, (n, m)))) : Int × Int × Int × Int × Int) =>
  (“ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ” &&
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (initStPred (g) (src)) (Prim2 (g)) X) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)))
(fun ((from_arr, (to_arr, (weight_arr, (n, m)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  (EX lru : (List Int), EX lrv : (List Int), EX lrwt : (List Int), EX rg : G, EX r_from_new : Int, EX r_to_new : Int, EX r_weight_new : Int, EX r_first : Int, EX r_link : Int, EX r_lowcost : Int, EX r_visited : Int, EX r_edge_parent : Int, EX r_heap_cost : Int, EX r_heap_vertex : Int, EX r_heap_pos : Int, EX r_heap_size : Int, EX r_queue_map : partial_map, EX l_from_new_ret : (List Int), EX l_to_new_ret : (List Int), EX l_weight_new_ret : (List Int), EX l_first_ret : (List Int), EX l_link_ret : (List Int), EX l_lowcost_ret : (List Int), EX l_visited_ret : (List Int), EX l_edge_parent_ret : (List Int), EX retval_u : Int, EX retval_v : Int, EX retval_wt : Int,
  “ ((@MonadLib.StateRelMonad.safeExec St Unit) (prim_state_graph_matches (rg)) ((@MonadLib.ret ( MonadLib.StateRelMonad.M  St) _ Unit) ( Unit.unit )) X) ” &&
  “ (prim_result_graph_matches_array n lru lrv lrwt g rg) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "mst_tree") ->ₛ "u")) # Ptr |-> (retval_u))
  ** (intArray.full retval_u (n - 1) lru)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "v")) # Ptr |-> (retval_v))
  ** (intArray.full retval_v (n - 1) lrv)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "wt")) # Ptr |-> (retval_wt))
  ** (intArray.full retval_wt (n - 1) lrwt)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.full r_from_new (2 * m) l_from_new_ret)
  ** (intArray.full r_to_new (2 * m) l_to_new_ret)
  ** (intArray.full r_weight_new (2 * m) l_weight_new_ret)
  ** (intArray.full r_first n l_first_ret)
  ** (intArray.full r_link (2 * m) l_link_ret)
  ** (intArray.full r_lowcost n l_lowcost_ret)
  ** (intArray.full r_visited n l_visited_ret)
  ** (intArray.full r_edge_parent n l_edge_parent_ret)
  ** (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m) + 2) r_queue_map r_heap_size))) F)

noncomputable def FnPtrSpec.prim_forward_star_heap.low_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "prim_forward_star_heap" ) ) (Specs.prim_forward_star_heap.low_level_spec (programVariables := programVariables))

noncomputable def Specs.prim_forward_star_heap.high_level_spec [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "mst_tree") 0))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL lf : (List Int),
ALL lt : (List Int),
ALL lw : (List Int),
ALL g : G,
ALL src : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_pointer (CT_struct (CTN_named "mst_tree") 0)))
(fun ((from_arr, (to_arr, (weight_arr, (n, m)))) : Int × Int × Int × Int × Int) =>
  (“ (src = (0 : Int)) ” &&
  “ (2 <= n) ” &&
  “ (n < INT_MAX) ” &&
  “ (1 <= m) ” &&
  “ (((2 * m) + 2) < INT_MAX) ” &&
  “ (((4 * m) + 6) < INT_MAX) ” &&
  “ (((2 * m) + 2) <= 100000) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lf) ((0 : Int)))) ∧ (((@Znth Int) (k) (lf) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lt) ((0 : Int)))) ∧ (((@Znth Int) (k) (lt) ((0 : Int))) < n))) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < m)) -> (((0 : Int) <= ((@Znth Int) (k) (lw) ((0 : Int)))) ∧ (((@Znth Int) (k) (lw) ((0 : Int))) < 1000000000))) ” &&
  “ (array_graph n m lf lt lw g) ” &&
  “ (PrimEnv g src) ”
  &&  (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)))
(fun ((from_arr, (to_arr, (weight_arr, (n, m)))) : Int × Int × Int × Int × Int) (retval : Int) =>
  (EX lru : (List Int), EX lrv : (List Int), EX lrwt : (List Int), EX rg : G, EX r_from_new : Int, EX r_to_new : Int, EX r_weight_new : Int, EX r_first : Int, EX r_link : Int, EX r_lowcost : Int, EX r_visited : Int, EX r_edge_parent : Int, EX r_heap_cost : Int, EX r_heap_vertex : Int, EX r_heap_pos : Int, EX r_heap_size : Int, EX r_queue_map : partial_map, EX l_from_new_ret : (List Int), EX l_to_new_ret : (List Int), EX l_weight_new_ret : (List Int), EX l_first_ret : (List Int), EX l_link_ret : (List Int), EX l_lowcost_ret : (List Int), EX l_visited_ret : (List Int), EX l_edge_parent_ret : (List Int), EX retval_u : Int, EX retval_v : Int, EX retval_wt : Int,
  “ (return_is_mst g rg) ” &&
  “ (prim_result_graph_matches_array n lru lrv lrwt g rg) ” &&
  “ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "mst_tree") ->ₛ "u")) # Ptr |-> (retval_u))
  ** (intArray.full retval_u (n - 1) lru)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "v")) # Ptr |-> (retval_v))
  ** (intArray.full retval_v (n - 1) lrv)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "wt")) # Ptr |-> (retval_wt))
  ** (intArray.full retval_wt (n - 1) lrwt)
  ** (intArray.full from_arr m lf)
  ** (intArray.full to_arr m lt)
  ** (intArray.full weight_arr m lw)
  ** (intArray.full r_from_new (2 * m) l_from_new_ret)
  ** (intArray.full r_to_new (2 * m) l_to_new_ret)
  ** (intArray.full r_weight_new (2 * m) l_weight_new_ret)
  ** (intArray.full r_first n l_first_ret)
  ** (intArray.full r_link (2 * m) l_link_ret)
  ** (intArray.full r_lowcost n l_lowcost_ret)
  ** (intArray.full r_visited n l_visited_ret)
  ** (intArray.full r_edge_parent n l_edge_parent_ret)
  ** (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m) + 2) r_queue_map r_heap_size))) F)

noncomputable def FnPtrSpec.prim_forward_star_heap.high_level_spec [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "prim_forward_star_heap" ) ) (Specs.prim_forward_star_heap.high_level_spec (programVariables := programVariables))

noncomputable def Specs.malloc_mst_tree.default [programVariables : CEnv] : naive_C_Rules.Spec ([], (CT_pointer (CT_struct (CTN_named "mst_tree") 0))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([], (CT_pointer (CT_struct (CTN_named "mst_tree") 0)))
(fun (_ : Unit) =>
  (TT && emp ))
(fun (_ : Unit) (retval : Int) =>
  (“ (retval ≠ (0 : Int)) ”
  &&  ((&(((retval) # struct "mst_tree") ->ₛ "u")) # Ptr |->_)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "v")) # Ptr |->_)
  ** ((&(((retval) # struct "mst_tree") ->ₛ "wt")) # Ptr |->_))) F)

noncomputable def FnPtrSpec.malloc_mst_tree.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_mst_tree" ) ) (Specs.malloc_mst_tree.default (programVariables := programVariables))

noncomputable def Specs.malloc_int_array.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I32)))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32))], (CT_pointer (CT_basic (CT_int Signed I32))))
(fun (n : Int) =>
  (“ (n > (0 : Int)) ”
  &&  emp))
(fun (n : Int) (retval : Int) =>
  ((intArray.undef_full retval n))) F)

noncomputable def FnPtrSpec.malloc_int_array.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "malloc_int_array" ) ) (Specs.malloc_int_array.default (programVariables := programVariables))

noncomputable def Specs.pqdk_pop.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.Prim.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_pop.default (programVariables := programVariables)

noncomputable def FnPtrSpec.pqdk_pop.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_pop" ) ) (Specs.pqdk_pop.default (programVariables := programVariables))

noncomputable def Specs.pqdk_update_or_push.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.Prim.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_update_or_push.default (programVariables := programVariables)

noncomputable def FnPtrSpec.pqdk_update_or_push.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_update_or_push" ) ) (Specs.pqdk_update_or_push.default (programVariables := programVariables))

noncomputable def Specs.pqdk_decrease_key.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.Prim.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_decrease_key.default (programVariables := programVariables)

noncomputable def FnPtrSpec.pqdk_decrease_key.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_decrease_key" ) ) (Specs.pqdk_decrease_key.default (programVariables := programVariables))

noncomputable def Specs.pqdk_push.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.Prim.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_push.default (programVariables := programVariables)

noncomputable def FnPtrSpec.pqdk_push.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_push" ) ) (Specs.pqdk_push.default (programVariables := programVariables))

noncomputable def Specs.pqdk_sift_down.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.Prim.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_sift_down.default (programVariables := programVariables)

noncomputable def FnPtrSpec.pqdk_sift_down.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_sift_down" ) ) (Specs.pqdk_sift_down.default (programVariables := programVariables))

noncomputable def Specs.pqdk_sift_up.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  SimpleC.EE.LLM_bench.Algorithms.Prim.priority_queue_decrease_key_def_h_program_spec.Specs.pqdk_sift_up.default (programVariables := programVariables)

noncomputable def FnPtrSpec.pqdk_sift_up.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_sift_up" ) ) (Specs.pqdk_sift_up.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_c_program_spec
