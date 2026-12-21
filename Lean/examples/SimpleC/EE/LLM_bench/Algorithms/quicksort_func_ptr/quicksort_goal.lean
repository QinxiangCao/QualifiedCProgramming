import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program
import SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance quicksort_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def compare_int_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x < y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def compare_int_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x < y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def compare_int_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x > y)) (PreH2 : (x >= y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def compare_int_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : (x >= y)) ,
  ((( &( "x" ) )) # Int |-> (x))
  ** ((( &( "y" ) )) # Int |-> (y))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def compare_int_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (y : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : (x >= y)) ,
  TT && emp 
|--
  “ (int_comparison x y (0 : Int)) ”
  &&  emp
) ∨
(
forall (x : Int) (y : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : (x >= y)) ,
  TT && emp 
|--
  “ (int_comparison x y (0 : Int)) ”
  &&  emp
)

noncomputable def compare_int_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x <= y)) (PreH2 : (x >= y)) ,
  (int_comparison x y (0 : Int))

noncomputable def compare_int_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (y : Int) ,
forall (PreH1 : (x > y)) (PreH2 : (x >= y)) ,
  TT && emp 
|--
  “ (int_comparison x y 1) ”
  &&  emp
) ∨
(
forall (x : Int) (y : Int) ,
forall (PreH1 : (x > y)) (PreH2 : (x >= y)) ,
  TT && emp 
|--
  “ (int_comparison x y 1) ”
  &&  emp
)

noncomputable def compare_int_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x > y)) (PreH2 : (x >= y)) ,
  (int_comparison x y 1)

noncomputable def compare_int_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (x : Int) (y : Int) ,
forall (PreH1 : (x < y)) ,
  TT && emp 
|--
  “ (int_comparison x y (-1)) ”
  &&  emp
) ∨
(
forall (x : Int) (y : Int) ,
forall (PreH1 : (x < y)) ,
  TT && emp 
|--
  “ (int_comparison x y (-1)) ”
  &&  emp
)

noncomputable def compare_int_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (x : Int) (y : Int) ,
forall (PreH1 : (x < y)) ,
  (int_comparison x y (-1))

noncomputable def swap_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : (List Int)) (arr : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth i l (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l (0 : Int))) (l)))))
|--
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth i l (0 : Int))) (((@replace_Znth Int) (i) ((Znth j l (0 : Int))) (l)))))

noncomputable def swap_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : (List Int)) (arr : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) n l)

noncomputable def swap_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : (List Int)) (arr : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j l (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n l)

noncomputable def swap_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : (List Int)) (arr : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr i (0 : Int) n l)

noncomputable def swap_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (n : Int) (l : (List Int)) (arr : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((0 : Int) <= i)) (PreH2 : (i < n)) (PreH3 : ((0 : Int) <= j)) (PreH4 : (j < n)) ,
  (intArray.full arr n ((@replace_Znth Int) (i) ((Znth j l (0 : Int))) (l)))
|--
  “ ((0 : Int) <= i) ” &&
  “ (i < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr j (0 : Int) n ((@replace_Znth Int) (i) ((Znth j l (0 : Int))) (l)))

noncomputable def partition_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) ,
forall (PreH1 : (cmp = cmp0)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) ,
(  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full arr n l)
  ** ((( &( "pivot" ) )) # Int |-> ((Znth high l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ ((low - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (low - 1)) ”

noncomputable def partition_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) ,
forall (PreH1 : (cmp = cmp0)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) ,
(  ((( &( "i" ) )) # Int |->_)
  ** (intArray.full arr n l)
  ** ((( &( "pivot" ) )) # Int |-> ((Znth high l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH2 : (j < high)) (PreH3 : (pivot = (Znth high l (0 : Int)))) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1)) (PreH11 : (same_outside_range l l1 low high)) (PreH12 : ((Znth high l1 (0 : Int)) = pivot)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH14 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n l1)
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j)) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def partition_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n l1)
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j)) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n l1)
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j)) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1)))))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j)) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def partition_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1)))))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j)) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n l1)
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j)) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def partition_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n l1)
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j)) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n ((@replace_Znth Int) (high) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth high l1 (0 : Int))) (l1)))))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n ((@replace_Znth Int) (high) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth high l1 (0 : Int))) (l1)))))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) ,
forall (PreH1 : (cmp = cmp0)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) ,
(  (intArray.full arr n l) &&
(int_compare_spec (cmp0)))
|--
  EX l1 : (List Int),
(  “ ((Znth high l (0 : Int)) = (Znth high l (0 : Int))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= (low - 1)) ” &&
  “ ((low - 1) < low) ” &&
  “ (low <= high) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((Znth high l1 (0 : Int)) = (Znth high l (0 : Int))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((Znth high l (0 : Int)))) ((@sublist Int) (low) (((low - 1) + 1)) (l1))) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) ((Znth high l (0 : Int)))) ((@sublist Int) (((low - 1) + 1)) (low) (l1))) ”
  &&  (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
) ∨
(
forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) ,
forall (PreH1 : (cmp = cmp0)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) ,
(  TT && emp  &&
(int_compare_spec (cmp0)))
|--
(  “ ((@Forall Int) ((LT.lt (α := Int)) ((Znth high l (0 : Int)))) ((@sublist Int) (((low - 1) + 1)) (low) (l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((Znth high l (0 : Int)))) ((@sublist Int) (low) (((low - 1) + 1)) (l))) ” &&
  “ (same_outside_range l l low high) ” &&
  “ (Permutation l l) ”
  &&  emp &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
)

noncomputable def partition_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) ,
forall (PreH1 : (cmp = cmp0)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) ,
  ((@Forall Int) ((LT.lt (α := Int)) ((Znth high l (0 : Int)))) ((@sublist Int) (((low - 1) + 1)) (low) (l)))

noncomputable def partition_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) ,
forall (PreH1 : (cmp = cmp0)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((Znth high l (0 : Int)))) ((@sublist Int) (low) (((low - 1) + 1)) (l)))

noncomputable def partition_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) ,
forall (PreH1 : (cmp = cmp0)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) ,
  (same_outside_range l l low high)

noncomputable def partition_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) ,
forall (PreH1 : (cmp = cmp0)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) ,
  (Permutation l l)

noncomputable def partition_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1))))) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  EX l1_2 : (List Int),
(  “ (pivot = (Znth high l (0 : Int))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= (i + 1)) ” &&
  “ ((i + 1) < (j + 1)) ” &&
  “ ((j + 1) <= high) ” &&
  “ (Permutation l l1_2) ” &&
  “ (same_outside_range l l1_2 low high) ” &&
  “ ((Znth high l1_2 (0 : Int)) = pivot) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (((i + 1) + 1)) (l1_2))) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) (((i + 1) + 1)) ((j + 1)) (l1_2))) ”
  &&  (intArray.full arr n l1_2) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
) ∨
(
forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
(  “ ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) (((i + 1) + 1)) ((j + 1)) (((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1))))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (((i + 1) + 1)) (((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1))))))) ” &&
  “ ((Znth high ((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1)))) (0 : Int)) = pivot) ” &&
  “ (same_outside_range l ((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1)))) low high) ” &&
  “ (Permutation l ((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1))))) ”
  &&  emp &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
)

noncomputable def partition_entail_wit_2_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
  ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) (((i + 1) + 1)) ((j + 1)) (((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1)))))))

noncomputable def partition_entail_wit_2_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
  ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (((i + 1) + 1)) (((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1)))))))

noncomputable def partition_entail_wit_2_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
  ((Znth high ((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1)))) (0 : Int)) = pivot)

noncomputable def partition_entail_wit_2_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
  (same_outside_range l ((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1)))) low high)

noncomputable def partition_entail_wit_2_1_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
  (Permutation l ((@replace_Znth Int) (j) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth j l1 (0 : Int))) (l1)))))

noncomputable def partition_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n l1) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  EX l1_2 : (List Int),
(  “ (pivot = (Znth high l (0 : Int))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < (j + 1)) ” &&
  “ ((j + 1) <= high) ” &&
  “ (Permutation l l1_2) ” &&
  “ (same_outside_range l l1_2 low high) ” &&
  “ ((Znth high l1_2 (0 : Int)) = pivot) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1_2))) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) ((j + 1)) (l1_2))) ”
  &&  (intArray.full arr n l1_2) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
) ∨
(
forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
(  “ ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) ((j + 1)) (l1))) ”
  &&  emp &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
)

noncomputable def partition_entail_wit_2_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval > (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
  ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) ((j + 1)) (l1)))

noncomputable def partition_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n ((@replace_Znth Int) (high) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) ((Znth high l1 (0 : Int))) (l1))))) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
  EX l1_2 : (List Int),
(  “ (low <= (i + 1)) ” &&
  “ ((i + 1) <= high) ” &&
  “ (Permutation l l1_2) ” &&
  “ (same_outside_range l l1_2 low high) ” &&
  “ (partitioned_at l1_2 low high (i + 1)) ”
  &&  (intArray.full arr n l1_2) &&
(int_compare_spec (cmp0)))
) ∨
(
forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  TT && emp  &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
(  “ (partitioned_at ((@replace_Znth Int) (high) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) (pivot) (l1)))) low high (i + 1)) ” &&
  “ (same_outside_range l ((@replace_Znth Int) (high) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) (pivot) (l1)))) low high) ” &&
  “ (Permutation l ((@replace_Znth Int) (high) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) (pivot) (l1))))) ”
  &&  emp &&
(int_compare_spec (cmp0)))
)

noncomputable def partition_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
  (partitioned_at ((@replace_Znth Int) (high) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) (pivot) (l1)))) low high (i + 1))

noncomputable def partition_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
  (same_outside_range l ((@replace_Znth Int) (high) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) (pivot) (l1)))) low high)

noncomputable def partition_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
  (Permutation l ((@replace_Znth Int) (high) ((Znth (i + 1) l1 (0 : Int))) (((@replace_Znth Int) ((i + 1)) (pivot) (l1)))))

noncomputable def partition_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) ,
forall (PreH1 : (cmp = cmp0)) (PreH2 : ((0 : Int) <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)) ,
(  (intArray.full arr n l) &&
(int_compare_spec (cmp0)))
|--
(  “ (cmp = cmp0) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ”
  &&  (((arr + (high * sizeof(INT)))) # Int |-> ((Znth high l (0 : Int))))
  ** (intArray.missing_i arr high (0 : Int) n l) &&
(int_compare_spec (cmp0)))

noncomputable def partition_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
(  “ (j < high) ” &&
  “ (pivot = (Znth high l (0 : Int))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((Znth high l1 (0 : Int)) = pivot) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1))) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1))) ”
  &&  (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))

noncomputable def partition_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n l1) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (int_comparison x y retval) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
(  “ (j < high) ” &&
  “ (pivot = (Znth high l (0 : Int))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((Znth high l1 (0 : Int)) = pivot) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1))) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j l1 (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n l1) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (int_comparison x y retval) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))

noncomputable def partition_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n l1) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (int_comparison x y retval) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
(  “ (j < high) ” &&
  “ (pivot = (Znth high l (0 : Int))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((Znth high l1 (0 : Int)) = pivot) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1))) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1))) ”
  &&  (intArray.full arr n l1) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (int_comparison x y retval) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))

noncomputable def partition_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) (retval : Int) ,
forall (PreH1 : (retval <= (0 : Int))) (PreH2 : (int_comparison (Znth j l1 (0 : Int)) pivot retval)) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l (0 : Int)))) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((Znth high l1 (0 : Int)) = pivot)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH15 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n l1) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
(  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j < n) ” &&
  “ (retval <= (0 : Int)) ” &&
  “ (int_comparison (Znth j l1 (0 : Int)) pivot retval) ” &&
  “ (j < high) ” &&
  “ (pivot = (Znth high l (0 : Int))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((Znth high l1 (0 : Int)) = pivot) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1))) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1))) ”
  &&  (intArray.full arr n l1) &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval_2 : Int) =>
  (“ (int_comparison x y retval_2) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))

noncomputable def partition_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (cmp0 : Int) (arr : Int) (n : Int) (low : Int) (high : Int) (cmp : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l (0 : Int)))) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 low high)) (PreH11 : ((Znth high l1 (0 : Int)) = pivot)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))) (PreH13 : ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1)))) ,
(  (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))
|--
(  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < n) ” &&
  “ ((0 : Int) <= high) ” &&
  “ (high < n) ” &&
  “ (j >= high) ” &&
  “ (pivot = (Znth high l (0 : Int))) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ ((low - 1) <= i) ” &&
  “ (i < j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((Znth high l1 (0 : Int)) = pivot) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1))) ” &&
  “ ((@Forall Int) ((LT.lt (α := Int)) (pivot)) ((@sublist Int) ((i + 1)) (j) (l1))) ”
  &&  (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp0)))

noncomputable def partition_which_implies_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (cmp : Int) ,
(  TT && emp  &&
(int_compare_spec (cmp)))
|--
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (int_comparison x y retval) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)))
) ∨
(
forall (cmp : Int) ,
(  TT && emp  &&
(int_compare_spec (cmp)))
|--
(  TT && emp  &&
(naive_C_Rules.func_ptr_spec cmp (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (int_comparison x y retval) ”
  &&  emp)) F)) &&
(int_compare_spec (cmp)))
)

noncomputable def quicksort_range_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1)) (PreH5 : (same_outside_range l l1 left right)) (PreH6 : (partitioned_at l1 left right retval)) (PreH7 : (left < right)) (PreH8 : ((0 : Int) <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)) ,
(  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
  “ ((retval - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval - 1)) ”

noncomputable def quicksort_range_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1)) (PreH5 : (same_outside_range l l1 left right)) (PreH6 : (partitioned_at l1 left right retval)) (PreH7 : (left < right)) (PreH8 : ((0 : Int) <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)) ,
(  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : (left < right)) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) ,
(  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
  “ False ”

noncomputable def quicksort_range_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
(  (intArray.full arr n l1_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
  “ ((retval + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + 1)) ”

noncomputable def quicksort_range_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
(  (intArray.full arr n l1_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : (left < right)) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) ,
(  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
  “ ((retval + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + 1)) ”

noncomputable def quicksort_range_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : (left < right)) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) ,
(  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (Permutation l1_2 l1_3)) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_3 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (Permutation l1 l1_2)) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH7 : (range_nondecreasing l1_2 left (retval - 1))) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 left right)) (PreH13 : (partitioned_at l1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= n)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)) ,
(  (intArray.full arr n l1_3) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
  EX l1_4 : (List Int),
(  “ (Permutation l l1_4) ” &&
  “ (same_outside_range l l1_4 left right) ” &&
  “ (range_nondecreasing l1_4 left right) ”
  &&  (intArray.full arr n l1_4) &&
(int_compare_spec (cmp)))
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (Permutation l1_2 l1_3)) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_3 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (Permutation l1 l1_2)) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH7 : (range_nondecreasing l1_2 left (retval - 1))) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 left right)) (PreH13 : (partitioned_at l1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= n)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)) ,
(  TT && emp  &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
(  “ (range_nondecreasing l1_3 left right) ” &&
  “ (same_outside_range l l1_3 left right) ” &&
  “ (Permutation l l1_3) ”
  &&  emp &&
(int_compare_spec (cmp)))
)

noncomputable def quicksort_range_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (Permutation l1_2 l1_3)) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_3 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (Permutation l1 l1_2)) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH7 : (range_nondecreasing l1_2 left (retval - 1))) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 left right)) (PreH13 : (partitioned_at l1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= n)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)) ,
  (range_nondecreasing l1_3 left right)

noncomputable def quicksort_range_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (Permutation l1_2 l1_3)) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_3 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (Permutation l1 l1_2)) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH7 : (range_nondecreasing l1_2 left (retval - 1))) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 left right)) (PreH13 : (partitioned_at l1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= n)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)) ,
  (same_outside_range l l1_3 left right)

noncomputable def quicksort_range_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (Permutation l1_2 l1_3)) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_3 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (Permutation l1 l1_2)) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH7 : (range_nondecreasing l1_2 left (retval - 1))) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 left right)) (PreH13 : (partitioned_at l1 left right retval)) (PreH14 : (left < right)) (PreH15 : ((0 : Int) <= n)) (PreH16 : ((0 : Int) <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)) ,
  (Permutation l l1_3)

noncomputable def quicksort_range_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (Permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_2 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
(  (intArray.full arr n l1_2) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
  EX l1_3 : (List Int),
(  “ (Permutation l l1_3) ” &&
  “ (same_outside_range l l1_3 left right) ” &&
  “ (range_nondecreasing l1_3 left right) ”
  &&  (intArray.full arr n l1_3) &&
(int_compare_spec (cmp)))
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (Permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_2 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
(  TT && emp  &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
(  “ (range_nondecreasing l1_2 left right) ” &&
  “ (same_outside_range l l1_2 left right) ” &&
  “ (Permutation l l1_2) ”
  &&  emp &&
(int_compare_spec (cmp)))
)

noncomputable def quicksort_range_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (Permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_2 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (range_nondecreasing l1_2 left right)

noncomputable def quicksort_range_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (Permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_2 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (same_outside_range l l1_2 left right)

noncomputable def quicksort_range_return_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (Permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_2 (retval + 1) right)) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (Permutation l l1_2)

noncomputable def quicksort_range_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
(  (intArray.full arr n l1_2) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
  EX l1_3 : (List Int),
(  “ (Permutation l l1_3) ” &&
  “ (same_outside_range l l1_3 left right) ” &&
  “ (range_nondecreasing l1_3 left right) ”
  &&  (intArray.full arr n l1_3) &&
(int_compare_spec (cmp)))
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
(  TT && emp  &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
(  “ (range_nondecreasing l1_2 left right) ” &&
  “ (same_outside_range l l1_2 left right) ” &&
  “ (Permutation l l1_2) ”
  &&  emp &&
(int_compare_spec (cmp)))
)

noncomputable def quicksort_range_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (range_nondecreasing l1_2 left right)

noncomputable def quicksort_range_return_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (same_outside_range l l1_2 left right)

noncomputable def quicksort_range_return_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval >= right)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
  (Permutation l l1_2)

noncomputable def quicksort_range_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
(  (intArray.full arr n l) &&
(int_compare_spec (cmp)))
|--
  EX l1 : (List Int),
(  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (range_nondecreasing l1 left right) ”
  &&  (intArray.full arr n l1) &&
(int_compare_spec (cmp)))
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
(  TT && emp  &&
(int_compare_spec (cmp)))
|--
(  “ (range_nondecreasing l left right) ” &&
  “ (same_outside_range l l left right) ” &&
  “ (Permutation l l) ”
  &&  emp &&
(int_compare_spec (cmp)))
)

noncomputable def quicksort_range_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
  (range_nondecreasing l left right)

noncomputable def quicksort_range_return_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
  (same_outside_range l l left right)

noncomputable def quicksort_range_return_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (cmp : Int) ,
forall (PreH1 : (left >= right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
  (Permutation l l)

noncomputable def quicksort_range_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) ,
forall (PreH1 : (left < right)) (PreH2 : ((0 : Int) <= n)) (PreH3 : ((0 : Int) <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)) ,
(  (intArray.full arr n l) &&
(int_compare_spec (cmp)))
|--
(  “ (cmp = cmp) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))

noncomputable def quicksort_range_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1)) (PreH5 : (same_outside_range l l1 left right)) (PreH6 : (partitioned_at l1 left right retval)) (PreH7 : (left < right)) (PreH8 : ((0 : Int) <= n)) (PreH9 : ((0 : Int) <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)) ,
(  (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
(  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= (retval - 1)) ” &&
  “ ((retval - 1) < n) ” &&
  “ (retval > left) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (partitioned_at l1 left right retval) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))

noncomputable def quicksort_range_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : (left < right)) (PreH12 : ((0 : Int) <= n)) (PreH13 : ((0 : Int) <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) ,
(  (intArray.full arr n l1_2) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
(  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (retval + 1)) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (retval < right) ” &&
  “ (Permutation l1 l1_2) ” &&
  “ (same_outside_range l1 l1_2 left (retval - 1)) ” &&
  “ (range_nondecreasing l1_2 left (retval - 1)) ” &&
  “ (retval > left) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (partitioned_at l1 left right retval) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l1_2) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))

noncomputable def quicksort_range_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (left : Int) (right : Int) (cmp : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : (left < right)) (PreH9 : ((0 : Int) <= n)) (PreH10 : ((0 : Int) <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)) ,
(  (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
(  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (retval + 1)) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ” &&
  “ (retval < right) ” &&
  “ (retval <= left) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (partitioned_at l1 left right retval) ” &&
  “ (left < right) ” &&
  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= left) ” &&
  “ ((-1) <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))

noncomputable def quicksort_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (cmp : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) ,
(  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** (intArray.full arr n l) &&
(int_compare_spec (cmp)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quicksort_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (cmp : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
(  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** (intArray.full arr n l) &&
(int_compare_spec (cmp)))
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def quicksort_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (cmp : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
(  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** (intArray.full arr n l) &&
(int_compare_spec (cmp)))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quicksort_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (cmp : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
(  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** ((( &( "cmp" ) )) # Ptr |-> (cmp))
  ** (intArray.full arr n l) &&
(int_compare_spec (cmp)))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (cmp : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation l l1)) (PreH2 : (same_outside_range l l1 (0 : Int) (n - 1))) (PreH3 : (range_nondecreasing l1 (0 : Int) (n - 1))) (PreH4 : (n > (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) ,
(  (intArray.full arr n l1) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
  EX l1_2 : (List Int),
(  “ (Permutation l l1_2) ” &&
  “ (increasing l1_2) ”
  &&  (intArray.full arr n l1_2) &&
(int_compare_spec (cmp)))
) ∨
(
forall (l : (List Int)) (n : Int) (cmp : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation l l1)) (PreH2 : (same_outside_range l l1 (0 : Int) (n - 1))) (PreH3 : (range_nondecreasing l1 (0 : Int) (n - 1))) (PreH4 : (n > (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) ,
(  TT && emp  &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))
|--
(  “ (increasing l1) ”
  &&  emp &&
(int_compare_spec (cmp)))
)

noncomputable def quicksort_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (cmp : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation l l1)) (PreH2 : (same_outside_range l l1 (0 : Int) (n - 1))) (PreH3 : (range_nondecreasing l1 (0 : Int) (n - 1))) (PreH4 : (n > (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) ,
  (increasing l1)

noncomputable def quicksort_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (cmp : Int) ,
forall (PreH1 : (n <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
(  (intArray.full arr n l) &&
(int_compare_spec (cmp)))
|--
  EX l1 : (List Int),
(  “ (Permutation l l1) ” &&
  “ (increasing l1) ”
  &&  (intArray.full arr n l1) &&
(int_compare_spec (cmp)))
) ∨
(
forall (l : (List Int)) (n : Int) (cmp : Int) ,
forall (PreH1 : (n <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
(  TT && emp  &&
(int_compare_spec (cmp)))
|--
(  “ (increasing l) ” &&
  “ (Permutation l l) ”
  &&  emp &&
(int_compare_spec (cmp)))
)

noncomputable def quicksort_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (cmp : Int) ,
forall (PreH1 : (n <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
  (increasing l)

noncomputable def quicksort_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (cmp : Int) ,
forall (PreH1 : (n <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
  (Permutation l l)

noncomputable def quicksort_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (cmp : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
(  (intArray.full arr n l) &&
(int_compare_spec (cmp)))
|--
(  “ ((0 : Int) <= n) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((-1) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (n > (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ”
  &&  (intArray.full arr n l) &&
(int_compare_spec (cmp)) &&
(int_compare_spec (cmp)))

noncomputable def quicksort_int_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation l l1)) (PreH2 : (increasing l1)) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) ,
(  (intArray.full arr n l1) &&
(int_compare_spec (( &( "compare_int" ) ))) &&
(naive_C_Rules.func_ptr_spec ( &( "compare_int" ) ) (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (int_comparison x y retval) ”
  &&  emp)) F)) &&
(int_compare_spec (( &( "compare_int" ) ))))
|--
  EX l1_2 : (List Int),
  “ (Permutation l l1_2) ” &&
  “ (increasing l1_2) ”
  &&  (intArray.full arr n l1_2)

noncomputable def quicksort_int_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) ,
(  (intArray.full arr n l) &&
(naive_C_Rules.func_ptr_spec ( &( "compare_int" ) ) (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (int_comparison x y retval) ”
  &&  emp)) F)) &&
(int_compare_spec (( &( "compare_int" ) ))))
|--
(  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ”
  &&  (intArray.full arr n l) &&
(int_compare_spec (( &( "compare_int" ) ))) &&
(naive_C_Rules.func_ptr_spec ( &( "compare_int" ) ) (fun F =>
naive_C_Rules.HoareFun ([(CT_basic (CT_int Signed I32)), (CT_basic (CT_int Signed I32))], (CT_basic (CT_int Signed I32)))
(fun ((x, y) : Int × Int) =>
  (TT && emp ))
(fun ((x, y) : Int × Int) (retval : Int) =>
  (“ (int_comparison x y retval) ”
  &&  emp)) F)) &&
(int_compare_spec (( &( "compare_int" ) ))))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_compare_int_safety_wit_1 : compare_int_safety_wit_1 (programVariables := programVariables)
  proof_of_compare_int_safety_wit_2 : compare_int_safety_wit_2 (programVariables := programVariables)
  proof_of_compare_int_safety_wit_3 : compare_int_safety_wit_3 (programVariables := programVariables)
  proof_of_compare_int_safety_wit_4 : compare_int_safety_wit_4 (programVariables := programVariables)
  proof_of_swap_return_wit_1 : swap_return_wit_1 (programVariables := programVariables)
  proof_of_swap_partial_solve_wit_1 : swap_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_swap_partial_solve_wit_2 : swap_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_swap_partial_solve_wit_3 : swap_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_swap_partial_solve_wit_4 : swap_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_partition_safety_wit_1 : partition_safety_wit_1 (programVariables := programVariables)
  proof_of_partition_safety_wit_2 : partition_safety_wit_2 (programVariables := programVariables)
  proof_of_partition_safety_wit_3 : partition_safety_wit_3 (programVariables := programVariables)
  proof_of_partition_safety_wit_4 : partition_safety_wit_4 (programVariables := programVariables)
  proof_of_partition_safety_wit_5 : partition_safety_wit_5 (programVariables := programVariables)
  proof_of_partition_safety_wit_6 : partition_safety_wit_6 (programVariables := programVariables)
  proof_of_partition_safety_wit_7 : partition_safety_wit_7 (programVariables := programVariables)
  proof_of_partition_safety_wit_8 : partition_safety_wit_8 (programVariables := programVariables)
  proof_of_partition_safety_wit_9 : partition_safety_wit_9 (programVariables := programVariables)
  proof_of_partition_safety_wit_10 : partition_safety_wit_10 (programVariables := programVariables)
  proof_of_partition_safety_wit_11 : partition_safety_wit_11 (programVariables := programVariables)
  proof_of_partition_safety_wit_12 : partition_safety_wit_12 (programVariables := programVariables)
  proof_of_partition_safety_wit_13 : partition_safety_wit_13 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_1 : partition_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_2 : partition_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_3 : partition_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_4 : partition_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_5 : partition_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_6 : partition_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_1 : quicksort_range_safety_wit_1 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_2 : quicksort_range_safety_wit_2 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_3 : quicksort_range_safety_wit_3 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_4 : quicksort_range_safety_wit_4 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_5 : quicksort_range_safety_wit_5 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_6 : quicksort_range_safety_wit_6 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_7 : quicksort_range_safety_wit_7 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_1 : quicksort_range_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_2 : quicksort_range_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_3 : quicksort_range_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_4 : quicksort_range_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_quicksort_safety_wit_1 : quicksort_safety_wit_1 (programVariables := programVariables)
  proof_of_quicksort_safety_wit_2 : quicksort_safety_wit_2 (programVariables := programVariables)
  proof_of_quicksort_safety_wit_3 : quicksort_safety_wit_3 (programVariables := programVariables)
  proof_of_quicksort_safety_wit_4 : quicksort_safety_wit_4 (programVariables := programVariables)
  proof_of_quicksort_partial_solve_wit_1 : quicksort_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_quicksort_int_return_wit_1 : quicksort_int_return_wit_1 (programVariables := programVariables)
  proof_of_quicksort_int_partial_solve_wit_1 : quicksort_int_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_compare_int_return_wit_1 : compare_int_return_wit_1 (programVariables := programVariables)
  proof_of_compare_int_return_wit_2 : compare_int_return_wit_2 (programVariables := programVariables)
  proof_of_compare_int_return_wit_3 : compare_int_return_wit_3 (programVariables := programVariables)
  proof_of_partition_entail_wit_1 : partition_entail_wit_1 (programVariables := programVariables)
  proof_of_partition_entail_wit_2_1 : partition_entail_wit_2_1 (programVariables := programVariables)
  proof_of_partition_entail_wit_2_2 : partition_entail_wit_2_2 (programVariables := programVariables)
  proof_of_partition_return_wit_1 : partition_return_wit_1 (programVariables := programVariables)
  proof_of_partition_which_implies_wit_1 : partition_which_implies_wit_1 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_1 : quicksort_range_return_wit_1 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_2 : quicksort_range_return_wit_2 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_3 : quicksort_range_return_wit_3 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_4 : quicksort_range_return_wit_4 (programVariables := programVariables)
  proof_of_quicksort_return_wit_1 : quicksort_return_wit_1 (programVariables := programVariables)
  proof_of_quicksort_return_wit_2 : quicksort_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_goal
