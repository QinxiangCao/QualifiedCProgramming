import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program
import SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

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

noncomputable def partition_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (pivot = (Znth low l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (low <= i)) (PreH8 : (i <= j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH11 : (same_outside_range l l1 low high)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n l1)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) > pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def partition_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) > pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n l1)
|--
  “ False ”

noncomputable def partition_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i >= j)) (PreH2 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def partition_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n ((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n ((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth i l1 (0 : Int)) <= pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def partition_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth i l1 (0 : Int)) <= pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n l1)
|--
  “ False ”

noncomputable def partition_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i >= j)) (PreH2 : ((Znth i l1 (0 : Int)) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ False ”

noncomputable def partition_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : ((Znth i l1 (0 : Int)) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def partition_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : ((Znth i l1 (0 : Int)) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def partition_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) ,
  ((( &( "j" ) )) # Int |-> (high))
  ** ((( &( "i" ) )) # Int |-> (low))
  ** (intArray.full arr n l)
  ** ((( &( "pivot" ) )) # Int |-> ((Znth low l (0 : Int))))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
|--
  EX l1 : (List Int), EX pivot : Int, EX i : Int, EX j : Int,
  “ (pivot = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (i) (pivot) (l1))) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1))) ”
  &&  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n l1)
) ∨
(
forall (l : (List Int)) (n : Int) (low : Int) (high : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((LE.le (α := Int)) ((Znth low l (0 : Int)))) ((@sublist Int) ((high + 1)) ((high + 1)) (l))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) ((Znth low l (0 : Int)))) ((@sublist Int) (low) (low) (l))) ” &&
  “ (same_outside_range l l low high) ” &&
  “ (Permutation l ((@replace_Znth Int) (low) ((Znth low l (0 : Int))) (l))) ”
  &&  emp
)

noncomputable def partition_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) ,
  ((@Forall Int) ((LE.le (α := Int)) ((Znth low l (0 : Int)))) ((@sublist Int) ((high + 1)) ((high + 1)) (l)))

noncomputable def partition_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) ,
  ((@Forall Int) ((GE.ge (α := Int)) ((Znth low l (0 : Int)))) ((@sublist Int) (low) (low) (l)))

noncomputable def partition_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) ,
  (same_outside_range l l low high)

noncomputable def partition_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) ,
  (Permutation l ((@replace_Znth Int) (low) ((Znth low l (0 : Int))) (l)))

noncomputable def partition_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (pivot = (Znth low l (0 : Int)))) (PreH2 : (1 <= n)) (PreH3 : (n <= 50000)) (PreH4 : ((0 : Int) <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (low <= i)) (PreH8 : (i <= j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH11 : (same_outside_range l l1 low high)) (PreH12 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH13 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full arr n l1)
|--
  EX l1_2 : (List Int), EX pivot_2 : Int, EX i_2 : Int, EX j_2 : Int,
  “ (pivot_2 = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i_2) ” &&
  “ (i_2 <= j_2) ” &&
  “ (j_2 <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (i_2) (pivot_2) (l1_2))) ” &&
  “ (same_outside_range l l1_2 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot_2)) ((@sublist Int) (low) (i_2) (l1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot_2)) ((@sublist Int) ((j_2 + 1)) ((high + 1)) (l1_2))) ”
  &&  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot_2))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (intArray.full arr n l1_2)

noncomputable def partition_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l1 (0 : Int)) > pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j - 1)))
|--
  EX l1_2 : (List Int), EX pivot_2 : Int, EX i_2 : Int, EX j_2 : Int,
  “ (pivot_2 = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i_2) ” &&
  “ (i_2 <= j_2) ” &&
  “ (j_2 <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (i_2) (pivot_2) (l1_2))) ” &&
  “ (same_outside_range l l1_2 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot_2)) ((@sublist Int) (low) (i_2) (l1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot_2)) ((@sublist Int) ((j_2 + 1)) ((high + 1)) (l1_2))) ”
  &&  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot_2))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l1)) = n)) (PreH2 : ((Znth j l1 (0 : Int)) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  TT && emp 
|--
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) (((j - 1) + 1)) ((high + 1)) (l1))) ”
  &&  emp
)

noncomputable def partition_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l1)) = n)) (PreH2 : ((Znth j l1 (0 : Int)) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) (((j - 1) + 1)) ((high + 1)) (l1)))

noncomputable def partition_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n ((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  EX l1_2 : (List Int), EX pivot_2 : Int, EX i_2 : Int, EX j_2 : Int,
  “ (pivot_2 = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i_2) ” &&
  “ (i_2 <= j_2) ” &&
  “ (j_2 <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (j_2) (pivot_2) (l1_2))) ” &&
  “ (same_outside_range l l1_2 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot_2)) ((@sublist Int) (low) (i_2) (l1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot_2)) ((@sublist Int) ((j_2 + 1)) ((high + 1)) (l1_2))) ”
  &&  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot_2))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l (0 : Int)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH15 : (same_outside_range l l1 low high)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  TT && emp 
|--
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1))))) ” &&
  “ (same_outside_range l ((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)) low high) ” &&
  “ (Permutation l ((@replace_Znth Int) (j) (pivot) (((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1))))) ”
  &&  emp
)

noncomputable def partition_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l (0 : Int)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH15 : (same_outside_range l l1 low high)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)))))

noncomputable def partition_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l (0 : Int)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH15 : (same_outside_range l l1 low high)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)))))

noncomputable def partition_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l (0 : Int)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH15 : (same_outside_range l l1 low high)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (same_outside_range l ((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)) low high)

noncomputable def partition_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l (0 : Int)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH15 : (same_outside_range l l1 low high)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (Permutation l ((@replace_Znth Int) (j) (pivot) (((@replace_Znth Int) (i) ((Znth j l1 (0 : Int))) (l1)))))

noncomputable def partition_entail_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth i l1 (0 : Int)) <= pivot)) (PreH2 : (i < j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> ((i + 1)))
  ** ((( &( "j" ) )) # Int |-> (j))
|--
  EX l1_2 : (List Int), EX pivot_2 : Int, EX i_2 : Int, EX j_2 : Int,
  “ (pivot_2 = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i_2) ” &&
  “ (i_2 <= j_2) ” &&
  “ (j_2 <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (j_2) (pivot_2) (l1_2))) ” &&
  “ (same_outside_range l l1_2 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot_2)) ((@sublist Int) (low) (i_2) (l1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot_2)) ((@sublist Int) ((j_2 + 1)) ((high + 1)) (l1_2))) ”
  &&  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot_2))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l1)) = n)) (PreH2 : ((Znth i l1 (0 : Int)) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  TT && emp 
|--
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1))) ”
  &&  emp
)

noncomputable def partition_entail_wit_5_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (l1)) = n)) (PreH2 : ((Znth i l1 (0 : Int)) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) ((i + 1)) (l1)))

noncomputable def partition_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : ((Znth i l1 (0 : Int)) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n ((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> ((j - 1)))
|--
  EX l1_2 : (List Int), EX pivot_2 : Int, EX i_2 : Int, EX j_2 : Int,
  “ (pivot_2 = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i_2) ” &&
  “ (i_2 <= j_2) ” &&
  “ (j_2 <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (i_2) (pivot_2) (l1_2))) ” &&
  “ (same_outside_range l l1_2 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot_2)) ((@sublist Int) (low) (i_2) (l1_2))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot_2)) ((@sublist Int) ((j_2 + 1)) ((high + 1)) (l1_2))) ”
  &&  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "low" ) )) # Int |-> (low))
  ** ((( &( "high" ) )) # Int |-> (high))
  ** ((( &( "pivot" ) )) # Int |-> (pivot_2))
  ** ((( &( "i" ) )) # Int |-> (i_2))
  ** ((( &( "j" ) )) # Int |-> (j_2))
  ** (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth i l1 (0 : Int)) > pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l (0 : Int)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH15 : (same_outside_range l l1 low high)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  TT && emp 
|--
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) (((j - 1) + 1)) ((high + 1)) (((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1))))) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1))))) ” &&
  “ (same_outside_range l ((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)) low high) ” &&
  “ (Permutation l ((@replace_Znth Int) (i) (pivot) (((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1))))) ”
  &&  emp
)

noncomputable def partition_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth i l1 (0 : Int)) > pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l (0 : Int)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH15 : (same_outside_range l l1 low high)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) (((j - 1) + 1)) ((high + 1)) (((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)))))

noncomputable def partition_entail_wit_6_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth i l1 (0 : Int)) > pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l (0 : Int)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH15 : (same_outside_range l l1 low high)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)))))

noncomputable def partition_entail_wit_6_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth i l1 (0 : Int)) > pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l (0 : Int)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH15 : (same_outside_range l l1 low high)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (same_outside_range l ((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)) low high)

noncomputable def partition_entail_wit_6_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)))) = n)) (PreH2 : (i < j)) (PreH3 : ((Znth i l1 (0 : Int)) > pivot)) (PreH4 : (i < j)) (PreH5 : (pivot = (Znth low l (0 : Int)))) (PreH6 : (1 <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= low)) (PreH9 : (low <= high)) (PreH10 : (high < n)) (PreH11 : (low <= i)) (PreH12 : (i <= j)) (PreH13 : (j <= high)) (PreH14 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH15 : (same_outside_range l l1 low high)) (PreH16 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH17 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (Permutation l ((@replace_Znth Int) (i) (pivot) (((@replace_Znth Int) (j) ((Znth i l1 (0 : Int))) (l1)))))

noncomputable def partition_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i >= j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n ((@replace_Znth Int) (i) (pivot) (l1)))
|--
  EX l1_2 : (List Int),
  “ (low <= i) ” &&
  “ (i <= high) ” &&
  “ (Permutation l l1_2) ” &&
  “ (same_outside_range l l1_2 low high) ” &&
  “ (partitioned_at l1_2 low high i) ”
  &&  (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  TT && emp 
|--
  “ (partitioned_at ((@replace_Znth Int) (i) (pivot) (l1)) low high i) ” &&
  “ (same_outside_range l ((@replace_Znth Int) (i) (pivot) (l1)) low high) ”
  &&  emp
)

noncomputable def partition_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (partitioned_at ((@replace_Znth Int) (i) (pivot) (l1)) low high i)

noncomputable def partition_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (same_outside_range l ((@replace_Znth Int) (i) (pivot) (l1)) low high)

noncomputable def partition_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i >= j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n ((@replace_Znth Int) (i) (pivot) (l1)))
|--
  EX l1_2 : (List Int),
  “ (low <= i) ” &&
  “ (i <= high) ” &&
  “ (Permutation l l1_2) ” &&
  “ (same_outside_range l l1_2 low high) ” &&
  “ (partitioned_at l1_2 low high i) ”
  &&  (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  TT && emp 
|--
  “ (partitioned_at ((@replace_Znth Int) (i) (pivot) (l1)) low high i) ” &&
  “ (same_outside_range l ((@replace_Znth Int) (i) (pivot) (l1)) low high) ” &&
  “ (Permutation l ((@replace_Znth Int) (i) (pivot) (l1))) ”
  &&  emp
)

noncomputable def partition_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (partitioned_at ((@replace_Znth Int) (i) (pivot) (l1)) low high i)

noncomputable def partition_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (same_outside_range l ((@replace_Znth Int) (i) (pivot) (l1)) low high)

noncomputable def partition_return_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (((@Zlength Int) (((@replace_Znth Int) (i) (pivot) (l1)))) = n)) (PreH2 : (i >= j)) (PreH3 : (i >= j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))

noncomputable def partition_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) ,
forall (PreH1 : (1 <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) ,
  (intArray.full arr n l)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ”
  &&  (((arr + (low * sizeof(INT)))) # Int |-> ((Znth low l (0 : Int))))
  ** (intArray.missing_i arr low (0 : Int) n l)

noncomputable def partition_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : (pivot = (Znth low l (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : (low <= i)) (PreH9 : (i <= j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
|--
  “ (i < j) ” &&
  “ (pivot = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (i) (pivot) (l1))) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j l1 (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n l1)

noncomputable def partition_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
|--
  “ (i < j) ” &&
  “ ((Znth j l1 (0 : Int)) <= pivot) ” &&
  “ (i < j) ” &&
  “ (pivot = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (i) (pivot) (l1))) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |-> ((Znth j l1 (0 : Int))))
  ** (intArray.missing_i arr j (0 : Int) n l1)

noncomputable def partition_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : ((Znth j l1 (0 : Int)) <= pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
|--
  “ (i < j) ” &&
  “ ((Znth j l1 (0 : Int)) <= pivot) ” &&
  “ (i < j) ” &&
  “ (pivot = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (i) (pivot) (l1))) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1))) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr i (0 : Int) n l1)

noncomputable def partition_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : (pivot = (Znth low l (0 : Int)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 50000)) (PreH5 : ((0 : Int) <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : (low <= i)) (PreH9 : (i <= j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH12 : (same_outside_range l l1 low high)) (PreH13 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH14 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
|--
  “ (i < j) ” &&
  “ (pivot = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (j) (pivot) (l1))) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1))) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i l1 (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) n l1)

noncomputable def partition_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : ((Znth i l1 (0 : Int)) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
|--
  “ (i < j) ” &&
  “ ((Znth i l1 (0 : Int)) > pivot) ” &&
  “ (i < j) ” &&
  “ (pivot = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (j) (pivot) (l1))) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1))) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |-> ((Znth i l1 (0 : Int))))
  ** (intArray.missing_i arr i (0 : Int) n l1)

noncomputable def partition_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i < j)) (PreH2 : ((Znth i l1 (0 : Int)) > pivot)) (PreH3 : (i < j)) (PreH4 : (pivot = (Znth low l (0 : Int)))) (PreH5 : (1 <= n)) (PreH6 : (n <= 50000)) (PreH7 : ((0 : Int) <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (low <= i)) (PreH11 : (i <= j)) (PreH12 : (j <= high)) (PreH13 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH14 : (same_outside_range l l1 low high)) (PreH15 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH16 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
|--
  “ (i < j) ” &&
  “ ((Znth i l1 (0 : Int)) > pivot) ” &&
  “ (i < j) ” &&
  “ (pivot = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (j) (pivot) (l1))) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr j (0 : Int) n l1)

noncomputable def partition_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i >= j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (i) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
|--
  “ (i >= j) ” &&
  “ (i >= j) ” &&
  “ (pivot = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (i) (pivot) (l1))) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1))) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr i (0 : Int) n l1)

noncomputable def partition_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (low : Int) (high : Int) (l1 : (List Int)) (pivot : Int) (i : Int) (j : Int) ,
forall (PreH1 : (i >= j)) (PreH2 : (i >= j)) (PreH3 : (pivot = (Znth low l (0 : Int)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 50000)) (PreH6 : ((0 : Int) <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (low <= i)) (PreH10 : (i <= j)) (PreH11 : (j <= high)) (PreH12 : (Permutation l ((@replace_Znth Int) (j) (pivot) (l1)))) (PreH13 : (same_outside_range l l1 low high)) (PreH14 : ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1)))) (PreH15 : ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1)))) ,
  (intArray.full arr n l1)
|--
  “ (i >= j) ” &&
  “ (i >= j) ” &&
  “ (pivot = (Znth low l (0 : Int))) ” &&
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= low) ” &&
  “ (low <= high) ” &&
  “ (high < n) ” &&
  “ (low <= i) ” &&
  “ (i <= j) ” &&
  “ (j <= high) ” &&
  “ (Permutation l ((@replace_Znth Int) (j) (pivot) (l1))) ” &&
  “ (same_outside_range l l1 low high) ” &&
  “ ((@Forall Int) ((GE.ge (α := Int)) (pivot)) ((@sublist Int) (low) (i) (l1))) ” &&
  “ ((@Forall Int) ((LE.le (α := Int)) (pivot)) ((@sublist Int) ((j + 1)) ((high + 1)) (l1))) ”
  &&  (((arr + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i arr i (0 : Int) n l1)

noncomputable def quicksort_range_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (left <= retval)) (PreH2 : (retval <= right)) (PreH3 : (Permutation l l1)) (PreH4 : (same_outside_range l l1 left right)) (PreH5 : (partitioned_at l1 left right retval)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((left + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (left + 1)) ”

noncomputable def quicksort_range_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (left <= retval)) (PreH2 : (retval <= right)) (PreH3 : (Permutation l l1)) (PreH4 : (same_outside_range l l1 left right)) (PreH5 : (partitioned_at l1 left right retval)) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 50000)) (PreH8 : ((0 : Int) <= left)) (PreH9 : (left <= right)) (PreH10 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval > (left + 1))) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1)) (PreH5 : (same_outside_range l l1 left right)) (PreH6 : (partitioned_at l1 left right retval)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval - 1)) ”

noncomputable def quicksort_range_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval > (left + 1))) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1)) (PreH5 : (same_outside_range l l1 left right)) (PreH6 : (partitioned_at l1 left right retval)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval <= (left + 1))) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1)) (PreH5 : (same_outside_range l l1 left right)) (PreH6 : (partitioned_at l1 left right retval)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((right - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right - 1)) ”

noncomputable def quicksort_range_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (Permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH3 : (range_nondecreasing l1_2 left (retval - 1))) (PreH4 : (retval > (left + 1))) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (Permutation l l1)) (PreH8 : (same_outside_range l l1 left right)) (PreH9 : (partitioned_at l1 left right retval)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 50000)) (PreH12 : ((0 : Int) <= left)) (PreH13 : (left <= right)) (PreH14 : (right < n)) ,
  (intArray.full arr n l1_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((right - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (right - 1)) ”

noncomputable def quicksort_range_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (Permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH3 : (range_nondecreasing l1_2 left (retval - 1))) (PreH4 : (retval > (left + 1))) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (Permutation l l1)) (PreH8 : (same_outside_range l l1 left right)) (PreH9 : (partitioned_at l1 left right retval)) (PreH10 : ((0 : Int) <= n)) (PreH11 : (n <= 50000)) (PreH12 : ((0 : Int) <= left)) (PreH13 : (left <= right)) (PreH14 : (right < n)) ,
  (intArray.full arr n l1_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval <= (left + 1))) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1)) (PreH5 : (same_outside_range l l1 left right)) (PreH6 : (partitioned_at l1 left right retval)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval < (right - 1))) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > (left + 1))) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) ,
  (intArray.full arr n l1_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + 1)) ”

noncomputable def quicksort_range_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval < (right - 1))) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > (left + 1))) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) ,
  (intArray.full arr n l1_2)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval < (right - 1))) (PreH2 : (retval <= (left + 1))) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 50000)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= right)) (PreH12 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ ((retval + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (retval + 1)) ”

noncomputable def quicksort_range_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval < (right - 1))) (PreH2 : (retval <= (left + 1))) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 50000)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= right)) (PreH12 : (right < n)) ,
  (intArray.full arr n l1)
  ** ((( &( "p" ) )) # Int |-> (retval))
  ** ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "left" ) )) # Int |-> (left))
  ** ((( &( "right" ) )) # Int |-> (right))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_range_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (Permutation l1_2 l1_3)) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_3 (retval + 1) right)) (PreH4 : (retval < (right - 1))) (PreH5 : (Permutation l1 l1_2)) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH7 : (range_nondecreasing l1_2 left (retval - 1))) (PreH8 : (retval > (left + 1))) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1)) (PreH12 : (same_outside_range l l1 left right)) (PreH13 : (partitioned_at l1 left right retval)) (PreH14 : ((0 : Int) <= n)) (PreH15 : (n <= 50000)) (PreH16 : ((0 : Int) <= left)) (PreH17 : (left <= right)) (PreH18 : (right < n)) ,
  (intArray.full arr n l1_3)
|--
  EX l1_4 : (List Int),
  “ (Permutation l l1_4) ” &&
  “ (same_outside_range l l1_4 left right) ” &&
  “ (range_nondecreasing l1_4 left right) ”
  &&  (intArray.full arr n l1_4)
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3)) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH4 : (range_nondecreasing l1_3 (retval + 1) right)) (PreH5 : (retval < (right - 1))) (PreH6 : (Permutation l1 l1_2)) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH8 : (range_nondecreasing l1_2 left (retval - 1))) (PreH9 : (retval > (left + 1))) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1)) (PreH13 : (same_outside_range l l1 left right)) (PreH14 : (partitioned_at l1 left right retval)) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 50000)) (PreH17 : ((0 : Int) <= left)) (PreH18 : (left <= right)) (PreH19 : (right < n)) ,
  TT && emp 
|--
  “ (range_nondecreasing l1_3 left right) ” &&
  “ (same_outside_range l l1_3 left right) ” &&
  “ (Permutation l l1_3) ”
  &&  emp
)

noncomputable def quicksort_range_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3)) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH4 : (range_nondecreasing l1_3 (retval + 1) right)) (PreH5 : (retval < (right - 1))) (PreH6 : (Permutation l1 l1_2)) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH8 : (range_nondecreasing l1_2 left (retval - 1))) (PreH9 : (retval > (left + 1))) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1)) (PreH13 : (same_outside_range l l1 left right)) (PreH14 : (partitioned_at l1 left right retval)) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 50000)) (PreH17 : ((0 : Int) <= left)) (PreH18 : (left <= right)) (PreH19 : (right < n)) ,
  (range_nondecreasing l1_3 left right)

noncomputable def quicksort_range_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3)) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH4 : (range_nondecreasing l1_3 (retval + 1) right)) (PreH5 : (retval < (right - 1))) (PreH6 : (Permutation l1 l1_2)) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH8 : (range_nondecreasing l1_2 left (retval - 1))) (PreH9 : (retval > (left + 1))) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1)) (PreH13 : (same_outside_range l l1 left right)) (PreH14 : (partitioned_at l1 left right retval)) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 50000)) (PreH17 : ((0 : Int) <= left)) (PreH18 : (left <= right)) (PreH19 : (right < n)) ,
  (same_outside_range l l1_3 left right)

noncomputable def quicksort_range_return_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) (l1_3 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_3)) = n)) (PreH2 : (Permutation l1_2 l1_3)) (PreH3 : (same_outside_range l1_2 l1_3 (retval + 1) right)) (PreH4 : (range_nondecreasing l1_3 (retval + 1) right)) (PreH5 : (retval < (right - 1))) (PreH6 : (Permutation l1 l1_2)) (PreH7 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH8 : (range_nondecreasing l1_2 left (retval - 1))) (PreH9 : (retval > (left + 1))) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1)) (PreH13 : (same_outside_range l l1 left right)) (PreH14 : (partitioned_at l1 left right retval)) (PreH15 : ((0 : Int) <= n)) (PreH16 : (n <= 50000)) (PreH17 : ((0 : Int) <= left)) (PreH18 : (left <= right)) (PreH19 : (right < n)) ,
  (Permutation l l1_3)

noncomputable def quicksort_range_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (Permutation l1 l1_2)) (PreH2 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH3 : (range_nondecreasing l1_2 (retval + 1) right)) (PreH4 : (retval < (right - 1))) (PreH5 : (retval <= (left + 1))) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) ,
  (intArray.full arr n l1_2)
|--
  EX l1_3 : (List Int),
  “ (Permutation l l1_3) ” &&
  “ (same_outside_range l l1_3 left right) ” &&
  “ (range_nondecreasing l1_3 left right) ”
  &&  (intArray.full arr n l1_3)
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH4 : (range_nondecreasing l1_2 (retval + 1) right)) (PreH5 : (retval < (right - 1))) (PreH6 : (retval <= (left + 1))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 left right)) (PreH11 : (partitioned_at l1 left right retval)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 50000)) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)) ,
  TT && emp 
|--
  “ (range_nondecreasing l1_2 left right) ” &&
  “ (same_outside_range l l1_2 left right) ” &&
  “ (Permutation l l1_2) ”
  &&  emp
)

noncomputable def quicksort_range_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH4 : (range_nondecreasing l1_2 (retval + 1) right)) (PreH5 : (retval < (right - 1))) (PreH6 : (retval <= (left + 1))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 left right)) (PreH11 : (partitioned_at l1 left right retval)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 50000)) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)) ,
  (range_nondecreasing l1_2 left right)

noncomputable def quicksort_range_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH4 : (range_nondecreasing l1_2 (retval + 1) right)) (PreH5 : (retval < (right - 1))) (PreH6 : (retval <= (left + 1))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 left right)) (PreH11 : (partitioned_at l1 left right retval)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 50000)) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)) ,
  (same_outside_range l l1_2 left right)

noncomputable def quicksort_range_return_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_2)) = n)) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 (retval + 1) right)) (PreH4 : (range_nondecreasing l1_2 (retval + 1) right)) (PreH5 : (retval < (right - 1))) (PreH6 : (retval <= (left + 1))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 left right)) (PreH11 : (partitioned_at l1 left right retval)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 50000)) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)) ,
  (Permutation l l1_2)

noncomputable def quicksort_range_return_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval >= (right - 1))) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > (left + 1))) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) ,
  (intArray.full arr n l1_2)
|--
  EX l1_3 : (List Int),
  “ (Permutation l l1_3) ” &&
  “ (same_outside_range l l1_3 left right) ” &&
  “ (range_nondecreasing l1_3 left right) ”
  &&  (intArray.full arr n l1_3)
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_2)) = n)) (PreH2 : (retval >= (right - 1))) (PreH3 : (Permutation l1 l1_2)) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH5 : (range_nondecreasing l1_2 left (retval - 1))) (PreH6 : (retval > (left + 1))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 left right)) (PreH11 : (partitioned_at l1 left right retval)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 50000)) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)) ,
  TT && emp 
|--
  “ (range_nondecreasing l1_2 left right) ” &&
  “ (same_outside_range l l1_2 left right) ” &&
  “ (Permutation l l1_2) ”
  &&  emp
)

noncomputable def quicksort_range_return_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_2)) = n)) (PreH2 : (retval >= (right - 1))) (PreH3 : (Permutation l1 l1_2)) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH5 : (range_nondecreasing l1_2 left (retval - 1))) (PreH6 : (retval > (left + 1))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 left right)) (PreH11 : (partitioned_at l1 left right retval)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 50000)) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)) ,
  (range_nondecreasing l1_2 left right)

noncomputable def quicksort_range_return_wit_3_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_2)) = n)) (PreH2 : (retval >= (right - 1))) (PreH3 : (Permutation l1 l1_2)) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH5 : (range_nondecreasing l1_2 left (retval - 1))) (PreH6 : (retval > (left + 1))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 left right)) (PreH11 : (partitioned_at l1 left right retval)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 50000)) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)) ,
  (same_outside_range l l1_2 left right)

noncomputable def quicksort_range_return_wit_3_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1_2)) = n)) (PreH2 : (retval >= (right - 1))) (PreH3 : (Permutation l1 l1_2)) (PreH4 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH5 : (range_nondecreasing l1_2 left (retval - 1))) (PreH6 : (retval > (left + 1))) (PreH7 : (left <= retval)) (PreH8 : (retval <= right)) (PreH9 : (Permutation l l1)) (PreH10 : (same_outside_range l l1 left right)) (PreH11 : (partitioned_at l1 left right retval)) (PreH12 : ((0 : Int) <= n)) (PreH13 : (n <= 50000)) (PreH14 : ((0 : Int) <= left)) (PreH15 : (left <= right)) (PreH16 : (right < n)) ,
  (Permutation l l1_2)

noncomputable def quicksort_range_return_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval >= (right - 1))) (PreH2 : (retval <= (left + 1))) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 50000)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= right)) (PreH12 : (right < n)) ,
  (intArray.full arr n l1)
|--
  EX l1_2 : (List Int),
  “ (Permutation l l1_2) ” &&
  “ (same_outside_range l l1_2 left right) ” &&
  “ (range_nondecreasing l1_2 left right) ”
  &&  (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1)) = n)) (PreH2 : (retval >= (right - 1))) (PreH3 : (retval <= (left + 1))) (PreH4 : (left <= retval)) (PreH5 : (retval <= right)) (PreH6 : (Permutation l l1)) (PreH7 : (same_outside_range l l1 left right)) (PreH8 : (partitioned_at l1 left right retval)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right < n)) ,
  TT && emp 
|--
  “ (range_nondecreasing l1 left right) ”
  &&  emp
)

noncomputable def quicksort_range_return_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1)) = n)) (PreH2 : (retval >= (right - 1))) (PreH3 : (retval <= (left + 1))) (PreH4 : (left <= retval)) (PreH5 : (retval <= right)) (PreH6 : (Permutation l l1)) (PreH7 : (same_outside_range l l1 left right)) (PreH8 : (partitioned_at l1 left right retval)) (PreH9 : ((0 : Int) <= n)) (PreH10 : (n <= 50000)) (PreH11 : ((0 : Int) <= left)) (PreH12 : (left <= right)) (PreH13 : (right < n)) ,
  (range_nondecreasing l1 left right)

noncomputable def quicksort_range_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) (PreH3 : ((0 : Int) <= left)) (PreH4 : (left <= right)) (PreH5 : (right < n)) ,
  (intArray.full arr n l)
|--
  “ (1 <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l)

noncomputable def quicksort_range_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval > (left + 1))) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1)) (PreH5 : (same_outside_range l l1 left right)) (PreH6 : (partitioned_at l1 left right retval)) (PreH7 : ((0 : Int) <= n)) (PreH8 : (n <= 50000)) (PreH9 : ((0 : Int) <= left)) (PreH10 : (left <= right)) (PreH11 : (right < n)) ,
  (intArray.full arr n l1)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= (retval - 1)) ” &&
  “ ((retval - 1) < n) ” &&
  “ (retval > (left + 1)) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (partitioned_at l1 left right retval) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l1)

noncomputable def quicksort_range_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) (l1_2 : (List Int)) ,
forall (PreH1 : (retval < (right - 1))) (PreH2 : (Permutation l1 l1_2)) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1))) (PreH4 : (range_nondecreasing l1_2 left (retval - 1))) (PreH5 : (retval > (left + 1))) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1)) (PreH9 : (same_outside_range l l1 left right)) (PreH10 : (partitioned_at l1 left right retval)) (PreH11 : ((0 : Int) <= n)) (PreH12 : (n <= 50000)) (PreH13 : ((0 : Int) <= left)) (PreH14 : (left <= right)) (PreH15 : (right < n)) ,
  (intArray.full arr n l1_2)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= (retval + 1)) ” &&
  “ ((retval + 1) <= right) ” &&
  “ (right < n) ” &&
  “ (retval < (right - 1)) ” &&
  “ (Permutation l1 l1_2) ” &&
  “ (same_outside_range l1 l1_2 left (retval - 1)) ” &&
  “ (range_nondecreasing l1_2 left (retval - 1)) ” &&
  “ (retval > (left + 1)) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (partitioned_at l1 left right retval) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l1_2)

noncomputable def quicksort_range_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (arr : Int) (left : Int) (right : Int) (retval : Int) (l1 : (List Int)) ,
forall (PreH1 : (retval < (right - 1))) (PreH2 : (retval <= (left + 1))) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1)) (PreH6 : (same_outside_range l l1 left right)) (PreH7 : (partitioned_at l1 left right retval)) (PreH8 : ((0 : Int) <= n)) (PreH9 : (n <= 50000)) (PreH10 : ((0 : Int) <= left)) (PreH11 : (left <= right)) (PreH12 : (right < n)) ,
  (intArray.full arr n l1)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= (retval + 1)) ” &&
  “ ((retval + 1) <= right) ” &&
  “ (right < n) ” &&
  “ (retval < (right - 1)) ” &&
  “ (retval <= (left + 1)) ” &&
  “ (left <= retval) ” &&
  “ (retval <= right) ” &&
  “ (Permutation l l1) ” &&
  “ (same_outside_range l l1 left right) ” &&
  “ (partitioned_at l1 left right retval) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= left) ” &&
  “ (left <= right) ” &&
  “ (right < n) ”
  &&  (intArray.full arr n l1)

noncomputable def quicksort_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : ((0 : Int) <= n)) (PreH2 : (n <= 50000)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quicksort_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((n - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (n - 1)) ”

noncomputable def quicksort_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def quicksort_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
  ((( &( "arr" ) )) # Ptr |-> (arr))
  ** ((( &( "n" ) )) # Int |-> (n))
  ** (intArray.full arr n l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def quicksort_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (Permutation l l1)) (PreH2 : (same_outside_range l l1 (0 : Int) (n - 1))) (PreH3 : (range_nondecreasing l1 (0 : Int) (n - 1))) (PreH4 : (n > (0 : Int))) (PreH5 : ((0 : Int) <= n)) (PreH6 : (n <= 50000)) ,
  (intArray.full arr n l1)
|--
  EX l1_2 : (List Int),
  “ (Permutation l l1_2) ” &&
  “ (increasing l1_2) ”
  &&  (intArray.full arr n l1_2)
) ∨
(
forall (l : (List Int)) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1)) = n)) (PreH2 : (Permutation l l1)) (PreH3 : (same_outside_range l l1 (0 : Int) (n - 1))) (PreH4 : (range_nondecreasing l1 (0 : Int) (n - 1))) (PreH5 : (n > (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 50000)) ,
  TT && emp 
|--
  “ (increasing l1) ”
  &&  emp
)

noncomputable def quicksort_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) (l1 : (List Int)) ,
forall (PreH1 : (((@Zlength Int) (l1)) = n)) (PreH2 : (Permutation l l1)) (PreH3 : (same_outside_range l l1 (0 : Int) (n - 1))) (PreH4 : (range_nondecreasing l1 (0 : Int) (n - 1))) (PreH5 : (n > (0 : Int))) (PreH6 : ((0 : Int) <= n)) (PreH7 : (n <= 50000)) ,
  (increasing l1)

noncomputable def quicksort_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n <= (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
  (intArray.full arr n l)
|--
  EX l1 : (List Int),
  “ (Permutation l l1) ” &&
  “ (increasing l1) ”
  &&  (intArray.full arr n l1)
) ∨
(
forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = n)) (PreH2 : (n <= (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) ,
  TT && emp 
|--
  “ (increasing l) ” &&
  “ (Permutation l l) ”
  &&  emp
)

noncomputable def quicksort_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = n)) (PreH2 : (n <= (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) ,
  (increasing l)

noncomputable def quicksort_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (n : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = n)) (PreH2 : (n <= (0 : Int))) (PreH3 : ((0 : Int) <= n)) (PreH4 : (n <= 50000)) ,
  (Permutation l l)

noncomputable def quicksort_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (arr : Int) (n : Int) ,
forall (PreH1 : (n > (0 : Int))) (PreH2 : ((0 : Int) <= n)) (PreH3 : (n <= 50000)) ,
  (intArray.full arr n l)
|--
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (n - 1)) ” &&
  “ ((n - 1) < n) ” &&
  “ (n > (0 : Int)) ” &&
  “ ((0 : Int) <= n) ” &&
  “ (n <= 50000) ”
  &&  (intArray.full arr n l)


structure VC_Correct [programVariables : CEnv] : Type where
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
  proof_of_partition_entail_wit_2 : partition_entail_wit_2 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_1 : partition_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_2 : partition_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_3 : partition_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_4 : partition_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_5 : partition_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_6 : partition_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_7 : partition_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_8 : partition_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_partition_partial_solve_wit_9 : partition_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_1 : quicksort_range_safety_wit_1 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_2 : quicksort_range_safety_wit_2 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_3 : quicksort_range_safety_wit_3 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_4 : quicksort_range_safety_wit_4 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_5 : quicksort_range_safety_wit_5 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_6 : quicksort_range_safety_wit_6 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_7 : quicksort_range_safety_wit_7 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_8 : quicksort_range_safety_wit_8 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_9 : quicksort_range_safety_wit_9 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_10 : quicksort_range_safety_wit_10 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_11 : quicksort_range_safety_wit_11 (programVariables := programVariables)
  proof_of_quicksort_range_safety_wit_12 : quicksort_range_safety_wit_12 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_1 : quicksort_range_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_2 : quicksort_range_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_3 : quicksort_range_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_quicksort_range_partial_solve_wit_4 : quicksort_range_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_quicksort_safety_wit_1 : quicksort_safety_wit_1 (programVariables := programVariables)
  proof_of_quicksort_safety_wit_2 : quicksort_safety_wit_2 (programVariables := programVariables)
  proof_of_quicksort_safety_wit_3 : quicksort_safety_wit_3 (programVariables := programVariables)
  proof_of_quicksort_safety_wit_4 : quicksort_safety_wit_4 (programVariables := programVariables)
  proof_of_quicksort_partial_solve_wit_1 : quicksort_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_partition_entail_wit_1 : partition_entail_wit_1 (programVariables := programVariables)
  proof_of_partition_entail_wit_3 : partition_entail_wit_3 (programVariables := programVariables)
  proof_of_partition_entail_wit_4 : partition_entail_wit_4 (programVariables := programVariables)
  proof_of_partition_entail_wit_5 : partition_entail_wit_5 (programVariables := programVariables)
  proof_of_partition_entail_wit_6 : partition_entail_wit_6 (programVariables := programVariables)
  proof_of_partition_return_wit_1 : partition_return_wit_1 (programVariables := programVariables)
  proof_of_partition_return_wit_2 : partition_return_wit_2 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_1 : quicksort_range_return_wit_1 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_2 : quicksort_range_return_wit_2 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_3 : quicksort_range_return_wit_3 (programVariables := programVariables)
  proof_of_quicksort_range_return_wit_4 : quicksort_range_return_wit_4 (programVariables := programVariables)
  proof_of_quicksort_return_wit_1 : quicksort_return_wit_1 (programVariables := programVariables)
  proof_of_quicksort_return_wit_2 : quicksort_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_fill_index2.quicksort_goal
