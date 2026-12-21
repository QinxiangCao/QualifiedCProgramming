import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program
import SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance discretize_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.query_forward.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL map_l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((map, (map_size, target)) : Int × Int × Int) =>
  (“ (map_size <= 50000) ” &&
  “ (strict_increasing map_l) ”
  &&  (intArray.full map map_size map_l)))
(fun ((map, (map_size, target)) : Int × Int × Int) (retval : Int) =>
  (“ (query_forward_result map_l target retval) ”
  &&  (intArray.full map map_size map_l))) F)

noncomputable def FnPtrSpec.query_forward.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "query_forward" ) ) (Specs.query_forward.default (programVariables := programVariables))

noncomputable def Specs.discretize.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL src_l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_basic (CT_int Signed I32)))], (CT_basic (CT_int Signed I32)))
(fun ((src, (n, dest_map)) : Int × Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 50000) ”
  &&  (intArray.full src n src_l)
  ** (intArray.undef_full dest_map n)))
(fun ((src, (n, dest_map)) : Int × Int × Int) (retval : Int) =>
  (EX out_l : (List Int),
  “ (discretize_result src_l out_l retval) ”
  &&  (intArray.full src n src_l)
  ** (intArray.full dest_map n out_l))) F)

noncomputable def FnPtrSpec.discretize.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "discretize" ) ) (Specs.discretize.default (programVariables := programVariables))

noncomputable def Specs.int_array_quicksort.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((arr, n) : Int × Int) =>
  (“ (1 <= n) ” &&
  “ (n <= 50000) ”
  &&  (intArray.full arr n l)))
(fun ((arr, n) : Int × Int) (_ : Unit) =>
  (EX l1 : (List Int),
  “ (permutation l l1) ” &&
  “ (increasing l1) ”
  &&  (intArray.full arr n l1))) F)

noncomputable def FnPtrSpec.int_array_quicksort.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "int_array_quicksort" ) ) (Specs.int_array_quicksort.default (programVariables := programVariables))

noncomputable def Specs.quicksort_range.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((arr, (n, (left, right))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l)))
(fun ((arr, (n, (left, right))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX l1 : (List Int),
  “ (permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (sorted_range l1 left right) ”
  &&  (intArray.full arr n l1))) F)

noncomputable def FnPtrSpec.quicksort_range.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "quicksort_range" ) ) (Specs.quicksort_range.default (programVariables := programVariables))

noncomputable def Specs.partition.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((arr, (n, (low, high))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ”
  &&  (intArray.full arr n l)))
(fun ((arr, (n, (low, high))) : Int × Int × Int × Int) (retval : Int) =>
  (EX l1 : (List Int),
  “ (low <= retval) ” &&
  “ (retval <= high) ” &&
  “ (permutation l l1) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ (partitioned_at l1 low high retval) ”
  &&  (intArray.full arr n l1))) F)

noncomputable def FnPtrSpec.partition.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "partition" ) ) (Specs.partition.default (programVariables := programVariables))

noncomputable def Specs.swap.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL n : Int,
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((arr, (i, j)) : Int × Int × Int) =>
  (“ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ”
  &&  (intArray.full arr n l)))
(fun ((arr, (i, j)) : Int × Int × Int) (_ : Unit) =>
  ((intArray.full arr n ((@replace_Znth Int) (j) (((@Znth Int) (i) (l) ((0 : Int)))) (((@replace_Znth Int) (i) (((@Znth Int) (j) (l) ((0 : Int)))) (l))))))) F)

noncomputable def FnPtrSpec.swap.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "swap" ) ) (Specs.swap.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Algorithms.discretize.discretize_c_program_spec
