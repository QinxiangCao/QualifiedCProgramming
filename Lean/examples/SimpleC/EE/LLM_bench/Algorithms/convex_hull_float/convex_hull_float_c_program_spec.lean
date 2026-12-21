import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program
import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_def_h_program
import SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program_spec

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program
open SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_def_h_program
open SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance convex_hull_float_c_program_specSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def Specs.convex_hull_float.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "PointF") 0)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "PointF") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL input : (List PointF),
ALL hull_init : (List PointF),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "PointF") 0)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "PointF") 0))], (CT_basic (CT_int Signed I32)))
(fun ((pts, (n, hull)) : Int × Int × Int) =>
  (“ (2 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength PointF) (input)) = n) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_x) (input))) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_y) (input))) ” &&
  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa input) ∧ ((@In PointF) pb input)) ∧ ((@In PointF) pc input)) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) ∧ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))))) ∧ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))))) ∧ (fp32_isFinite (pointf_cross (pa) (pb) (pc))))) ” &&
  “ (((@Zlength PointF) (hull_init)) = (2 * n)) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_x) (hull_init))) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_y) (hull_init))) ”
  &&  (PointFArray.full pts n input)
  ** (PointFArray.full hull (2 * n) hull_init)))
(fun ((pts, (n, hull)) : Int × Int × Int) (retval : Int) =>
  (EX sorted : (List PointF), EX hull_all : (List PointF), EX out : (List PointF),
  “ (out = ((@sublist PointF) ((0 : Int)) (retval) (hull_all))) ” &&
  “ (((@Zlength PointF) (out)) = retval) ” &&
  “ (is_andrew_hull_float input sorted out) ”
  &&  (PointFArray.full pts n sorted)
  ** (PointFArray.full hull (2 * n) hull_all))) F)

noncomputable def FnPtrSpec.convex_hull_float.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "convex_hull_float" ) ) (Specs.convex_hull_float.default (programVariables := programVariables))

noncomputable def Specs.andrew_build_from_sorted.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "PointF") 0)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "PointF") 0))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL sorted : (List PointF),
ALL hull_init : (List PointF),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "PointF") 0)), (CT_basic (CT_int Signed I32)), (CT_pointer (CT_struct (CTN_named "PointF") 0))], (CT_basic (CT_int Signed I32)))
(fun ((pts, (n, hull)) : Int × Int × Int) =>
  (“ (2 <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength PointF) (sorted)) = n) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_x) (sorted))) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_y) (sorted))) ” &&
  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa sorted) ∧ ((@In PointF) pb sorted)) ∧ ((@In PointF) pc sorted)) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) ∧ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))))) ∧ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))))) ∧ (fp32_isFinite (pointf_cross (pa) (pb) (pc))))) ” &&
  “ (pointf_xy_sorted sorted) ” &&
  “ (((@Zlength PointF) (hull_init)) = (2 * n)) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_x) (hull_init))) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_y) (hull_init))) ”
  &&  (PointFArray.full pts n sorted)
  ** (PointFArray.full hull (2 * n) hull_init)))
(fun ((pts, (n, hull)) : Int × Int × Int) (retval : Int) =>
  (EX pts_out : (List PointF), EX hull_all : (List PointF), EX out : (List PointF),
  “ (out = ((@sublist PointF) ((0 : Int)) (retval) (hull_all))) ” &&
  “ (((@Zlength PointF) (out)) = retval) ” &&
  “ (is_andrew_hull_float sorted pts_out out) ”
  &&  (PointFArray.full pts n pts_out)
  ** (PointFArray.full hull (2 * n) hull_all))) F)

noncomputable def FnPtrSpec.andrew_build_from_sorted.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "andrew_build_from_sorted" ) ) (Specs.andrew_build_from_sorted.default (programVariables := programVariables))

noncomputable def Specs.quicksort_xy_points.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "PointF") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List PointF),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "PointF") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((pts, (n, (left, right))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (((@Zlength PointF) (l)) = n) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_x) (l))) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_y) (l))) ” &&
  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l) ∧ ((@In PointF) pb l)) ∧ ((@In PointF) pc l)) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) ∧ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))))) ∧ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))))) ∧ (fp32_isFinite (pointf_cross (pa) (pb) (pc))))) ”
  &&  (PointFArray.full pts n l)))
(fun ((pts, (n, (left, right))) : Int × Int × Int × Int) (_ : Unit) =>
  (EX out : (List PointF),
  “ (pointf_permutation l out) ” &&
  “ (pointf_same_outside_range l out left right) ” &&
  “ (pointf_xy_sorted_range out left right) ”
  &&  (PointFArray.full pts n out))) F)

noncomputable def FnPtrSpec.quicksort_xy_points.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "quicksort_xy_points" ) ) (Specs.quicksort_xy_points.default (programVariables := programVariables))

noncomputable def Specs.partition_xy_points.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "PointF") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List PointF),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "PointF") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((pts, (n, (low, high))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ (((@Zlength PointF) (l)) = n) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_x) (l))) ” &&
  “ ((@Forall fp32) fp32_isFinite ((@List.map PointF fp32) (pointf_get_y) (l))) ” &&
  “ forall (pa : PointF), forall (pb : PointF), forall (pc : PointF), (((((@In PointF) pa l) ∧ ((@In PointF) pb l)) ∧ ((@In PointF) pc l)) -> (((((((fp32_isFinite (fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa)))))) ∧ (fp32_isFinite (fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))) ∧ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x (pb))) ((pointf_get_x (pa))))) ((fp32_sub ((pointf_get_y (pc))) ((pointf_get_y (pa)))))))) ∧ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y (pb))) ((pointf_get_y (pa))))) ((fp32_sub ((pointf_get_x (pc))) ((pointf_get_x (pa)))))))) ∧ (fp32_isFinite (pointf_cross (pa) (pb) (pc))))) ”
  &&  (PointFArray.full pts n l)))
(fun ((pts, (n, (low, high))) : Int × Int × Int × Int) (retval : Int) =>
  (EX out : (List PointF),
  “ (low <= retval) ” &&
  “ (retval <= high) ” &&
  “ (pointf_permutation l out) ” &&
  “ (pointf_same_outside_range l out low high) ” &&
  “ (pointf_xy_partitioned_at out low high retval) ”
  &&  (PointFArray.full pts n out))) F)

noncomputable def FnPtrSpec.partition_xy_points.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "partition_xy_points" ) ) (Specs.partition_xy_points.default (programVariables := programVariables))

noncomputable def Specs.swap_points.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_pointer (CT_struct (CTN_named "PointF") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
ALL l : (List PointF),
naive_C_Rules.HoareFun ([(CT_pointer (CT_struct (CTN_named "PointF") 0)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic CT_void))
(fun ((pts, (n, (i, j))) : Int × Int × Int × Int) =>
  (“ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (((@Zlength PointF) (l)) = n) ”
  &&  (PointFArray.full pts n l)))
(fun ((pts, (n, (i, j))) : Int × Int × Int × Int) (_ : Unit) =>
  ((PointFArray.full pts n (pointf_swap (l) (i) (j))))) F)

noncomputable def FnPtrSpec.swap_points.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "swap_points" ) ) (Specs.swap_points.default (programVariables := programVariables))

noncomputable def Specs.point_cross.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float)) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float)], (CT_basic CT_float))
(fun ((ax, (ay, (bx, (b_y, (cx, cy))))) : fp32 × fp32 × fp32 × fp32 × fp32 × fp32) =>
  (“ (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay))))) ” &&
  “ (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay))))) ” &&
  “ (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y))))) ” &&
  “ (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y))))) ” &&
  “ (fp32_isFinite (pointf_get_x ((pointf_mk (cx) (cy))))) ” &&
  “ (fp32_isFinite (pointf_get_y ((pointf_mk (cx) (cy))))) ” &&
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ” &&
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ” &&
  “ (fp32_isFinite (fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ” &&
  “ (fp32_isFinite (fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ” &&
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_x ((pointf_mk (bx) (b_y))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_y ((pointf_mk (cx) (cy))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))))) ” &&
  “ (fp32_isFinite (fp32_mul ((fp32_sub ((pointf_get_y ((pointf_mk (bx) (b_y))))) ((pointf_get_y ((pointf_mk (ax) (ay))))))) ((fp32_sub ((pointf_get_x ((pointf_mk (cx) (cy))))) ((pointf_get_x ((pointf_mk (ax) (ay))))))))) ” &&
  “ (fp32_isFinite (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy))))) ”
  &&  emp))
(fun ((ax, (ay, (bx, (b_y, (cx, cy))))) : fp32 × fp32 × fp32 × fp32 × fp32 × fp32) (retval : fp32) =>
  (“ (retval = (pointf_cross ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))) ((pointf_mk (cx) (cy))))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.point_cross.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "point_cross" ) ) (Specs.point_cross.default (programVariables := programVariables))

noncomputable def Specs.point_cmp_xy.default [programVariables : CEnv] : naive_C_Rules.Spec ([(CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float)], (CT_basic (CT_int Signed I32))) :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (fun F =>
naive_C_Rules.HoareFun ([(CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float), (CT_basic CT_float)], (CT_basic (CT_int Signed I32)))
(fun ((ax, (ay, (bx, b_y))) : fp32 × fp32 × fp32 × fp32) =>
  (“ (fp32_isFinite (pointf_get_x ((pointf_mk (ax) (ay))))) ” &&
  “ (fp32_isFinite (pointf_get_y ((pointf_mk (ax) (ay))))) ” &&
  “ (fp32_isFinite (pointf_get_x ((pointf_mk (bx) (b_y))))) ” &&
  “ (fp32_isFinite (pointf_get_y ((pointf_mk (bx) (b_y))))) ”
  &&  emp))
(fun ((ax, (ay, (bx, b_y))) : fp32 × fp32 × fp32 × fp32) (retval : Int) =>
  (“ (retval = (pointf_cmp_xy ((pointf_mk (ax) (ay))) ((pointf_mk (bx) (b_y))))) ”
  &&  emp)) F)

noncomputable def FnPtrSpec.point_cmp_xy.default [programVariables : CEnv] : Assertion :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  naive_C_Rules.func_ptr_spec ( &( "point_cmp_xy" ) ) (Specs.point_cmp_xy.default (programVariables := programVariables))

end SimpleC.EE.LLM_bench.Algorithms.convex_hull_float.convex_hull_float_c_program_spec
