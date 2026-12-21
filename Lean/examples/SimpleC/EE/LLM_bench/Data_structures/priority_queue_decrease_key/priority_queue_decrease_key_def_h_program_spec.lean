import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance priority_queue_decrease_key_def_h_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.pqdk_pop.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M_before : partial_map,
ALL n : Int,
ALL capacity : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic CT_void))
(fun ((key, (data, (pos, (size, (data_bound, (data_out, key_out)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ”
  &&  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)
  ** ((data_out) # Int |->_)
  ** ((key_out) # Int |->_)))
(fun ((key, (data, (pos, (size, (data_bound, (data_out, key_out)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX popped : (Int × Int), EX key_out_v : Int, EX data_out_v : Int,
  “ (key_out_v = (item_key (popped))) ” &&
  “ (data_out_v = (item_data (popped))) ” &&
  “ (partial_map_minimum M_before popped) ”
  &&  ((key_out) # Int |-> (key_out_v))
  ** ((data_out) # Int |-> (data_out_v))
  ** ((size) # Int |-> ((n - 1)))
  ** (store_heap key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1)))) F)

noncomputable def FnPtrSpec.pqdk_pop.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_pop" ) ) (Specs.pqdk_pop.default (programVariables := programVariables))

noncomputable def Specs.pqdk_update_or_push.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M_before : partial_map,
ALL n : Int,
ALL capacity : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((key, (data, (pos, (size, (data_bound, (data_x, key_x)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_update_or_add_pre M_before data_x key_x) ”
  &&  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)))
(fun ((key, (data, (pos, (size, (data_bound, (data_x, key_x)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX n_after : Int,
  “ (partial_map_update_or_add_size M_before n n_after data_x key_x) ”
  &&  ((size) # Int |-> (n_after))
  ** (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n_after))) F)

noncomputable def FnPtrSpec.pqdk_update_or_push.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_update_or_push" ) ) (Specs.pqdk_update_or_push.default (programVariables := programVariables))

noncomputable def Specs.pqdk_decrease_key.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M_before : partial_map,
ALL n : Int,
ALL capacity : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((key, (data, (pos, (size, (data_bound, (data_x, key_x)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_decrease_key_pre M_before data_x key_x) ”
  &&  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)))
(fun ((key, (data, (pos, (size, (data_bound, (data_x, key_x)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n))) F)

noncomputable def FnPtrSpec.pqdk_decrease_key.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_decrease_key" ) ) (Specs.pqdk_decrease_key.default (programVariables := programVariables))

noncomputable def Specs.pqdk_push.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M_before : partial_map,
ALL n : Int,
ALL capacity : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((key, (data, (pos, (size, (data_bound, (data_x, key_x)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n < capacity) ” &&
  “ (capacity <= heap_capacity) ” &&
  “ ((0 : Int) <= data_x) ” &&
  “ (data_x < data_bound) ” &&
  “ (partial_map_absent M_before data_x) ”
  &&  ((size) # Int |-> (n))
  ** (store_heap key data pos data_bound capacity M_before n)))
(fun ((key, (data, (pos, (size, (data_bound, (data_x, key_x)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (((size) # Int |-> ((n + 1)))
  ** (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1)))) F)

noncomputable def FnPtrSpec.pqdk_push.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_push" ) ) (Specs.pqdk_push.default (programVariables := programVariables))

noncomputable def Specs.pqdk_sift_down.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M : partial_map,
ALL capacity : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((key, (data, (pos, (data_bound, (n, idx))))) : Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= idx) ” &&
  “ (idx < n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ”
  &&  (store_sift_down key data pos data_bound capacity M n idx)))
(fun ((key, (data, (pos, (data_bound, (n, idx))))) : Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  ((store_heap key data pos data_bound capacity M n))) F)

noncomputable def FnPtrSpec.pqdk_sift_down.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_sift_down" ) ) (Specs.pqdk_sift_down.default (programVariables := programVariables))

noncomputable def Specs.pqdk_sift_up.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL M : partial_map,
ALL capacity : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((key, (data, (pos, (data_bound, (n, idx))))) : Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= idx) ” &&
  “ (idx < n) ” &&
  “ (n <= capacity) ” &&
  “ (capacity <= heap_capacity) ”
  &&  (store_sift_up key data pos data_bound capacity M n idx)))
(fun ((key, (data, (pos, (data_bound, (n, idx))))) : Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  ((store_heap key data pos data_bound capacity M n))) F)

noncomputable def FnPtrSpec.pqdk_sift_up.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "pqdk_sift_up" ) ) (Specs.pqdk_sift_up.default (programVariables := programVariables))

namespace Specs
end Specs
end SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_def_h_program_spec
