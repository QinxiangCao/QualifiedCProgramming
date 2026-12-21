import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_c_program
import SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_lib


set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_c_program
open SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance container_with_most_water_nlogn_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.maxAreaNLogN.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((height, heightSize) : Int × Int) =>
  (“ (2 <= heightSize) ” &&
  “ (heightSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = heightSize) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((0 : Int))) l) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) l) ”
  &&  (intArray.full height heightSize l)))
(fun ((height, heightSize) : Int × Int) (retval : Int) =>
  (“ (MaximumContainerArea l retval) ”
  &&  (intArray.full height heightSize l))) F)

noncomputable def FnPtrSpec.maxAreaNLogN.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "maxAreaNLogN" ) ) (Specs.maxAreaNLogN.default (programVariables := programVariables))

noncomputable def Specs.sortHeightIndexRangeNLogN.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL work0_h : (List Int),
ALL work0_i : (List Int),
ALL buffer0_h : (List Int),
ALL buffer0_i : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((workHeight, (workIndex, (bufferHeight, (bufferIndex, (count, (left, right)))))) : Int × Int × Int × Int × Int × Int × Int) =>
  (“ (((@Zlength Int) (work0_h)) = count) ” &&
  “ (((@Zlength Int) (work0_i)) = count) ” &&
  “ (((@Zlength Int) (buffer0_h)) = count) ” &&
  “ (((@Zlength Int) (buffer0_i)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right <= count) ” &&
  “ (count <= 100000) ”
  &&  (intArray.full workHeight count work0_h)
  ** (intArray.full workIndex count work0_i)
  ** (intArray.full bufferHeight count buffer0_h)
  ** (intArray.full bufferIndex count buffer0_i)))
(fun ((workHeight, (workIndex, (bufferHeight, (bufferIndex, (count, (left, right)))))) : Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX work_h : (List Int), EX work_i : (List Int), EX buffer_h : (List Int), EX buffer_i : (List Int),
  “ (HeightIndexRangeSortResultNLogN work0_h work0_i work_h work_i left right) ”
  &&  (intArray.full workHeight count work_h)
  ** (intArray.full workIndex count work_i)
  ** (intArray.full bufferHeight count buffer_h)
  ** (intArray.full bufferIndex count buffer_i))) F)

noncomputable def FnPtrSpec.sortHeightIndexRangeNLogN.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "sortHeightIndexRangeNLogN" ) ) (Specs.sortHeightIndexRangeNLogN.default (programVariables := programVariables))

noncomputable def Specs.mergeHeightIndexRunsNLogN.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL source_h : (List Int),
ALL source_i : (List Int),
ALL dest0_h : (List Int),
ALL dest0_i : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((sourceHeight, (sourceIndex, (destinationHeight, (destinationIndex, (count, (left, (middle, right))))))) : Int × Int × Int × Int × Int × Int × Int × Int) =>
  (“ (((@Zlength Int) (source_h)) = count) ” &&
  “ (((@Zlength Int) (source_i)) = count) ” &&
  “ (((@Zlength Int) (dest0_h)) = count) ” &&
  “ (((@Zlength Int) (dest0_i)) = count) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= middle) ” &&
  “ (middle <= right) ” &&
  “ (right <= count) ” &&
  “ (HeightIndexRangeDescendingNLogN source_h left middle) ” &&
  “ (HeightIndexRangeDescendingNLogN source_h middle right) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest0_h)
  ** (intArray.full destinationIndex count dest0_i)))
(fun ((sourceHeight, (sourceIndex, (destinationHeight, (destinationIndex, (count, (left, (middle, right))))))) : Int × Int × Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX dest_h : (List Int), EX dest_i : (List Int),
  “ (HeightIndexRangeMergeResultNLogN source_h source_i dest0_h dest0_i dest_h dest_i left middle right) ”
  &&  (intArray.full sourceHeight count source_h)
  ** (intArray.full sourceIndex count source_i)
  ** (intArray.full destinationHeight count dest_h)
  ** (intArray.full destinationIndex count dest_i))) F)

noncomputable def FnPtrSpec.mergeHeightIndexRunsNLogN.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "mergeHeightIndexRunsNLogN" ) ) (Specs.mergeHeightIndexRunsNLogN.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Algorithms.container_with_most_water_nlogn.container_with_most_water_nlogn_c_program_spec
