import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program
import SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance sort_point_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.sort.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "Point") 0)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL flat : (List Int),
ALL pts_l : (List point),
ALL gx : Int,
ALL gy : Int,
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "Point") 0)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((pts, n) : Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ”
  &&  ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat)))
(fun ((pts, n) : Int × Int) (_ : Unit) =>
  (EX flat_out : (List Int), EX pts_out : (List point),
  “ (FlatPoints flat_out pts_out) ” &&
  “ (PointPermutation pts_l pts_out) ” &&
  “ (PolarSorted (mk_point (gx) (gy)) pts_out) ”
  &&  ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "x")) # Int |-> (gx))
  ** ((&(((( &( "gp" ) )) # struct "Point") ->ₛ "y")) # Int |-> (gy))
  ** (intArray.full pts (2 * n) flat_out))) F)

noncomputable def FnPtrSpec.sort.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "sort" ) ) (Specs.sort.default (programVariables := programVariables))

noncomputable def Specs.quicksort_points_range.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL flat : (List Int),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((coords, (n, (left, (right, (gx, gy))))) : Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (PointFlatModel flat) ” &&
  “ (((@Zlength Int) (flat)) = (2 * n)) ” &&
  “ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) flat) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) flat) ”
  &&  (intArray.full coords (2 * n) flat)))
(fun ((coords, (n, (left, (right, (gx, gy))))) : Int × Int × Int × Int × Int × Int) (_ : Unit) =>
  (EX flat_out : (List Int), EX pts_out : (List point),
  “ (FlatPoints flat_out pts_out) ” &&
  “ (PointRangeSortResult (mk_point (gx) (gy)) flat pts_out left right) ”
  &&  (intArray.full coords (2 * n) flat_out))) F)

noncomputable def FnPtrSpec.quicksort_points_range.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "quicksort_points_range" ) ) (Specs.quicksort_points_range.default (programVariables := programVariables))

noncomputable def Specs.partition_points.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL flat : (List Int),
ALL pts_l : (List point),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((coords, (n, (low, (high, (gx, gy))))) : Int × Int × Int × Int × Int × Int) =>
  (“ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (((mk_point (gx) (gy)) :: pts_l)))) ”
  &&  (intArray.full coords (2 * n) flat)))
(fun ((coords, (n, (low, (high, (gx, gy))))) : Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (EX flat_out : (List Int), EX pts_out : (List point),
  “ (low <= retval) ” &&
  “ (retval <= high) ” &&
  “ (FlatPoints flat_out pts_out) ” &&
  “ (PointPermutation pts_l pts_out) ” &&
  “ (PointSameOutsideRange pts_l pts_out low high) ” &&
  “ (PointPartitionedAt (mk_point (gx) (gy)) pts_out low high retval) ”
  &&  (intArray.full coords (2 * n) flat_out))) F)

noncomputable def FnPtrSpec.partition_points.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "partition_points" ) ) (Specs.partition_points.default (programVariables := programVariables))

noncomputable def Specs.swap_points.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL flat : (List Int),
ALL pts_l : (List point),
naive_C_Rules.HoareFun ([(CT_pointer (CT_basic (CT_int Signed I32))), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((coords, (n, (i, j))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength point) (pts_l)) = n) ” &&
  “ (FlatPoints flat pts_l) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_x) (pts_l))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) ((-10000))) ((@List.map point Int) (point_y) (pts_l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (10000)) ((@List.map point Int) (point_y) (pts_l))) ”
  &&  (intArray.full coords (2 * n) flat)))
(fun ((coords, (n, (i, j))) : Int × Int × Int × Int) (_ : Unit) =>
  (“ (FlatPoints (point_swap_flat (flat) (i) (j)) (point_swap_points (pts_l) (i) (j))) ” &&
  “ (PointPermutation pts_l (point_swap_points (pts_l) (i) (j))) ”
  &&  (intArray.full coords (2 * n) (point_swap_flat (flat) (i) (j))))) F)

noncomputable def FnPtrSpec.swap_points.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "swap_points" ) ) (Specs.swap_points.default (programVariables := programVariables))

noncomputable def Specs.cmp_polar_values.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((gx, (gy, (a_x, (a_y, (b_x, b_y))))) : Int × Int × Int × Int × Int × Int) =>
  (“ ((-10000) <= gx) ” &&
  “ (gx <= 10000) ” &&
  “ ((-10000) <= gy) ” &&
  “ (gy <= 10000) ” &&
  “ ((-10000) <= a_x) ” &&
  “ (a_x <= 10000) ” &&
  “ ((-10000) <= a_y) ” &&
  “ (a_y <= 10000) ” &&
  “ ((-10000) <= b_x) ” &&
  “ (b_x <= 10000) ” &&
  “ ((-10000) <= b_y) ” &&
  “ (b_y <= 10000) ”
  &&  emp))
(fun ((gx, (gy, (a_x, (a_y, (b_x, b_y))))) : Int × Int × Int × Int × Int × Int) (retval : Int) =>
  (“ (PolarCmpResult (mk_point (gx) (gy)) (mk_point (a_x) (a_y)) (mk_point (b_x) (b_y)) retval) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.cmp_polar_values.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "cmp_polar_values" ) ) (Specs.cmp_polar_values.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Algorithms.sort_point.sort_point_c_program_spec
