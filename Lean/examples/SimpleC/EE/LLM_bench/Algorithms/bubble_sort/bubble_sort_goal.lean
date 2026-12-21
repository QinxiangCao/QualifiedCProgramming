import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program
import SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance bubble_sort_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def sortArray_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** (intArray.full nums numsSize l)
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) ,
forall (PreH1 : (numsSize > 1)) (PreH2 : (((@Zlength Int) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** (intArray.full nums numsSize l)
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sortArray_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l3 = (l1 ++ l2))) (PreH4 : (numsSize = ((@Zlength Int) (l)))) (PreH5 : (i = ((@Zlength Int) (l2)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : (1 <= ((@Zlength Int) (l1)))) (PreH9 : (Permutation l l3)) (PreH10 : (increasing l2)) (PreH11 : (prefix_suffix_sorted l1 l2)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  “ ((numsSize - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (numsSize - 1)) ”

noncomputable def sortArray_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l3 = (l1 ++ l2))) (PreH4 : (numsSize = ((@Zlength Int) (l)))) (PreH5 : (i = ((@Zlength Int) (l2)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : (1 <= ((@Zlength Int) (l1)))) (PreH9 : (Permutation l l3)) (PreH10 : (increasing l2)) (PreH11 : (prefix_suffix_sorted l1 l2)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < (numsSize - 1))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = (l1 ++ l2))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l2)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Int) (l1)))) (PreH10 : (Permutation l l3)) (PreH11 : (increasing l2)) (PreH12 : (prefix_suffix_sorted l1 l2)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sortArray_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH4 : (numsSize = ((@Zlength Int) (l)))) (PreH5 : (i = ((@Zlength Int) (l4)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : (i < (numsSize - 1))) (PreH9 : (j = ((@Zlength Int) (l1)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : ((j + 1) <= (numsSize - i))) (PreH12 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH13 : (Permutation l l3)) (PreH14 : (increasing l4)) (PreH15 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH16 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  “ ((numsSize - i) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (numsSize - i)) ”

noncomputable def sortArray_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH4 : (numsSize = ((@Zlength Int) (l)))) (PreH5 : (i = ((@Zlength Int) (l4)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : (i < (numsSize - 1))) (PreH9 : (j = ((@Zlength Int) (l1)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : ((j + 1) <= (numsSize - i))) (PreH12 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH13 : (Permutation l l3)) (PreH14 : (increasing l4)) (PreH15 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH16 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def sortArray_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH4 : (numsSize = ((@Zlength Int) (l)))) (PreH5 : (i = ((@Zlength Int) (l4)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : (i < (numsSize - 1))) (PreH9 : (j = ((@Zlength Int) (l1)))) (PreH10 : ((0 : Int) <= j)) (PreH11 : ((j + 1) <= (numsSize - i))) (PreH12 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH13 : (Permutation l l3)) (PreH14 : (increasing l4)) (PreH15 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH16 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) < (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize l3)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def sortArray_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) < (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize l3)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize l3)
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j l3 (0 : Int))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def sortArray_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize l3)
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j l3 (0 : Int))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize ((@replace_Znth Int) (j) ((Znth (j + 1) l3 (0 : Int))) (l3)))
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j l3 (0 : Int))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def sortArray_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize ((@replace_Znth Int) (j) ((Znth (j + 1) l3 (0 : Int))) (l3)))
  ** ((( &( "tmp" ) )) # Int |-> ((Znth j l3 (0 : Int))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) ((Znth j l3 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) l3 (0 : Int))) (l3)))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def sortArray_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) ((Znth j l3 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) l3 (0 : Int))) (l3)))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) <= (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize l3)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def sortArray_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) <= (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize l3)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) >= (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sortArray_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) >= (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) ,
forall (PreH1 : (numsSize > 1)) (PreH2 : (((@Zlength Int) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) ,
  (intArray.full nums numsSize l)
  ** ((returnSize) # Int |-> (numsSize))
|--
  EX l1 : (List Int), EX l2 : (List Int), EX l3 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l3 = (l1 ++ l2)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ ((0 : Int) = ((@Zlength Int) (l2))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < numsSize) ” &&
  “ (1 <= ((@Zlength Int) (l1))) ” &&
  “ (Permutation l l3) ” &&
  “ (increasing l2) ” &&
  “ (prefix_suffix_sorted l1 l2) ”
  &&  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
) ∨
(
forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (numsSize > 1)) (PreH2 : (((@Zlength Int) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) ,
  TT && emp 
|--
  EX l1 : (List Int), EX l2 : (List Int),
  “ (l = (l1 ++ l2)) ” &&
  “ (((@Zlength Int) (l)) = ((@Zlength Int) (l))) ” &&
  “ ((0 : Int) = ((@Zlength Int) (l2))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) < ((@Zlength Int) (l))) ” &&
  “ (1 <= ((@Zlength Int) (l1))) ” &&
  “ (Permutation l (l1 ++ l2)) ” &&
  “ (increasing l2) ” &&
  “ (prefix_suffix_sorted l1 l2) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < (numsSize - 1))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = (l1 ++ l2))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l2)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Int) (l1)))) (PreH10 : (Permutation l l3)) (PreH11 : (increasing l2)) (PreH12 : (prefix_suffix_sorted l1 l2)) ,
  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4 : (List Int), EX key : Int,
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l3_2 = ((l1_2 ++ (key :: l2_2)) ++ l4)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l4))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (i < (numsSize - 1)) ” &&
  “ ((0 : Int) = ((@Zlength Int) (l1_2))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) + 1) <= (numsSize - i)) ” &&
  “ ((numsSize - i) = ((@Zlength Int) ((l1_2 ++ (key :: l2_2))))) ” &&
  “ (Permutation l l3_2) ” &&
  “ (increasing l4) ” &&
  “ (prefix_suffix_sorted (l1_2 ++ (key :: l2_2)) l4) ” &&
  “ (prefix_suffix_sorted l1_2 (key :: (@List.nil Int))) ”
  &&  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3_2)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < (numsSize - 1))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = (l1 ++ l2))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l2)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Int) (l1)))) (PreH10 : (Permutation l l3)) (PreH11 : (increasing l2)) (PreH12 : (prefix_suffix_sorted l1 l2)) ,
  TT && emp 
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX key : Int,
  “ ((l1 ++ l2) = ((l1_2 ++ (key :: l2_2)) ++ l2)) ” &&
  “ ((0 : Int) = ((@Zlength Int) (l1_2))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (((0 : Int) + 1) <= (((@Zlength Int) (l)) - ((@Zlength Int) (l2)))) ” &&
  “ ((((@Zlength Int) (l)) - ((@Zlength Int) (l2))) = ((@Zlength Int) ((l1_2 ++ (key :: l2_2))))) ” &&
  “ (Permutation l ((l1_2 ++ (key :: l2_2)) ++ l2)) ” &&
  “ (prefix_suffix_sorted (l1_2 ++ (key :: l2_2)) l2) ” &&
  “ (prefix_suffix_sorted l1_2 (key :: (@List.nil Int))) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) ((Znth j l3 (0 : Int))) (((@replace_Znth Int) (j) ((Znth (j + 1) l3 (0 : Int))) (l3)))))
  ** ((returnSize) # Int |-> (numsSize))
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX key_2 : Int,
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l3_2 = ((l1_2 ++ (key_2 :: l2_2)) ++ l4_2)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l4_2))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (i < (numsSize - 1)) ” &&
  “ ((j + 1) = ((@Zlength Int) (l1_2))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ (((j + 1) + 1) <= (numsSize - i)) ” &&
  “ ((numsSize - i) = ((@Zlength Int) ((l1_2 ++ (key_2 :: l2_2))))) ” &&
  “ (Permutation l l3_2) ” &&
  “ (increasing l4_2) ” &&
  “ (prefix_suffix_sorted (l1_2 ++ (key_2 :: l2_2)) l4_2) ” &&
  “ (prefix_suffix_sorted l1_2 (key_2 :: (@List.nil Int))) ”
  &&  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3_2)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  TT && emp 
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX key_2 : Int,
  “ (((@replace_Znth Int) ((((@Zlength Int) (l1)) + 1)) ((Znth ((@Zlength Int) (l1)) ((l1 ++ (key :: l2)) ++ l4) (0 : Int))) (((@replace_Znth Int) (((@Zlength Int) (l1))) ((Znth (((@Zlength Int) (l1)) + 1) ((l1 ++ (key :: l2)) ++ l4) (0 : Int))) (((l1 ++ (key :: l2)) ++ l4))))) = ((l1_2 ++ (key_2 :: l2_2)) ++ l4)) ” &&
  “ ((((@Zlength Int) (l1)) + 1) = ((@Zlength Int) (l1_2))) ” &&
  “ ((0 : Int) <= (((@Zlength Int) (l1)) + 1)) ” &&
  “ (((((@Zlength Int) (l1)) + 1) + 1) <= (((@Zlength Int) (l)) - ((@Zlength Int) (l4)))) ” &&
  “ ((((@Zlength Int) (l)) - ((@Zlength Int) (l4))) = ((@Zlength Int) ((l1_2 ++ (key_2 :: l2_2))))) ” &&
  “ (Permutation l ((l1_2 ++ (key_2 :: l2_2)) ++ l4)) ” &&
  “ (prefix_suffix_sorted (l1_2 ++ (key_2 :: l2_2)) l4) ” &&
  “ (prefix_suffix_sorted l1_2 (key_2 :: (@List.nil Int))) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) <= (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX key_2 : Int,
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l3_2 = ((l1_2 ++ (key_2 :: l2_2)) ++ l4_2)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l4_2))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (i < (numsSize - 1)) ” &&
  “ ((j + 1) = ((@Zlength Int) (l1_2))) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ (((j + 1) + 1) <= (numsSize - i)) ” &&
  “ ((numsSize - i) = ((@Zlength Int) ((l1_2 ++ (key_2 :: l2_2))))) ” &&
  “ (Permutation l l3_2) ” &&
  “ (increasing l4_2) ” &&
  “ (prefix_suffix_sorted (l1_2 ++ (key_2 :: l2_2)) l4_2) ” &&
  “ (prefix_suffix_sorted l1_2 (key_2 :: (@List.nil Int))) ”
  &&  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3_2)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) <= (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  TT && emp 
|--
  “ (((@Zlength Int) (l4)) = ((@Zlength Int) (l4))) ” &&
  “ ((((@Zlength Int) (l1)) + 1) = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= (((@Zlength Int) (l1)) + 1)) ” &&
  “ (((((@Zlength Int) (l1)) + 1) + 1) <= (((@Zlength Int) (l)) - ((@Zlength Int) (l4)))) ” &&
  “ ((((@Zlength Int) (l)) - ((@Zlength Int) (l4))) = ((@Zlength Int) ((l1 ++ (key :: l2))))) ” &&
  “ (Permutation l ((l1 ++ (key :: l2)) ++ l4)) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) <= (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (((@Zlength Int) (l4)) = ((@Zlength Int) (l4)))

noncomputable def sortArray_entail_wit_3_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) <= (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((((@Zlength Int) (l1)) + 1) = ((@Zlength Int) (l1)))

noncomputable def sortArray_entail_wit_3_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) <= (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((0 : Int) <= (((@Zlength Int) (l1)) + 1))

noncomputable def sortArray_entail_wit_3_2_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) <= (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (((((@Zlength Int) (l1)) + 1) + 1) <= (((@Zlength Int) (l)) - ((@Zlength Int) (l4))))

noncomputable def sortArray_entail_wit_3_2_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) <= (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((((@Zlength Int) (l)) - ((@Zlength Int) (l4))) = ((@Zlength Int) ((l1 ++ (key :: l2)))))

noncomputable def sortArray_entail_wit_3_2_split_goal_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) <= (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (Permutation l ((l1 ++ (key :: l2)) ++ l4))

noncomputable def sortArray_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) >= (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l3_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l3_2 = (l1_2 ++ l2_2)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ ((i + 1) = ((@Zlength Int) (l2_2))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) < numsSize) ” &&
  “ (1 <= ((@Zlength Int) (l1_2))) ” &&
  “ (Permutation l l3_2) ” &&
  “ (increasing l2_2) ” &&
  “ (prefix_suffix_sorted l1_2 l2_2) ”
  &&  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3_2)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) >= (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  TT && emp 
|--
  “ ((((@Zlength Int) (l4)) + 1) = ((@Zlength Int) (l4))) ” &&
  “ ((0 : Int) <= (((@Zlength Int) (l4)) + 1)) ” &&
  “ ((((@Zlength Int) (l4)) + 1) < ((@Zlength Int) (l))) ” &&
  “ (1 <= ((@Zlength Int) ((l1 ++ (key :: l2))))) ” &&
  “ (Permutation l ((l1 ++ (key :: l2)) ++ l4)) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) >= (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((((@Zlength Int) (l4)) + 1) = ((@Zlength Int) (l4)))

noncomputable def sortArray_entail_wit_4_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) >= (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((0 : Int) <= (((@Zlength Int) (l4)) + 1))

noncomputable def sortArray_entail_wit_4_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) >= (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((((@Zlength Int) (l4)) + 1) < ((@Zlength Int) (l)))

noncomputable def sortArray_entail_wit_4_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) >= (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (1 <= ((@Zlength Int) ((l1 ++ (key :: l2)))))

noncomputable def sortArray_entail_wit_4_split_goal_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) >= (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (Permutation l ((l1 ++ (key :: l2)) ++ l4))

noncomputable def sortArray_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (numsSize - 1))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = (l1 ++ l2))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l2)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Int) (l1)))) (PreH10 : (Permutation l l3)) (PreH11 : (increasing l2)) (PreH12 : (prefix_suffix_sorted l1 l2)) ,
  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  EX l1_2 : (List Int),
  “ (Permutation l l1_2) ” &&
  “ (increasing l1_2) ”
  &&  (intArray.full nums numsSize l1_2)
  ** ((returnSize) # Int |-> (numsSize))
) ∨
(
forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (numsSize - 1))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = (l1 ++ l2))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l2)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Int) (l1)))) (PreH10 : (Permutation l l3)) (PreH11 : (increasing l2)) (PreH12 : (prefix_suffix_sorted l1 l2)) ,
  TT && emp 
|--
  “ (increasing l3) ”
  &&  emp
)

noncomputable def sortArray_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (numsSize - 1))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = (l1 ++ l2))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l2)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (1 <= ((@Zlength Int) (l1)))) (PreH10 : (Permutation l l3)) (PreH11 : (increasing l2)) (PreH12 : (prefix_suffix_sorted l1 l2)) ,
  (increasing l3)

noncomputable def sortArray_return_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) ,
forall (PreH1 : (numsSize <= 1)) (PreH2 : (((@Zlength Int) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) ,
  (intArray.full nums numsSize l)
  ** ((returnSize) # Int |-> (numsSize))
|--
  EX l1 : (List Int),
  “ (Permutation l l1) ” &&
  “ (increasing l1) ”
  &&  (intArray.full nums numsSize l1)
  ** ((returnSize) # Int |-> (numsSize))
) ∨
(
forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (numsSize <= 1)) (PreH2 : (((@Zlength Int) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) ,
  TT && emp 
|--
  “ (increasing l) ” &&
  “ (Permutation l l) ”
  &&  emp
)

noncomputable def sortArray_return_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (numsSize <= 1)) (PreH2 : (((@Zlength Int) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) ,
  (increasing l)

noncomputable def sortArray_return_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (numsSize <= 1)) (PreH2 : (((@Zlength Int) (l)) = numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) ,
  (Permutation l l)

noncomputable def sortArray_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) < (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  “ ((j + 1) < (numsSize - i)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l3 = ((l1 ++ (key :: l2)) ++ l4)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l4))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (i < (numsSize - 1)) ” &&
  “ (j = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ ((j + 1) <= (numsSize - i)) ” &&
  “ ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2))))) ” &&
  “ (Permutation l l3) ” &&
  “ (increasing l4) ” &&
  “ (prefix_suffix_sorted (l1 ++ (key :: l2)) l4) ” &&
  “ (prefix_suffix_sorted l1 (key :: (@List.nil Int))) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |-> ((Znth j l3 (0 : Int))))
  ** (intArray.missing_i nums j (0 : Int) numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))

noncomputable def sortArray_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((j + 1) < (numsSize - i))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l4)))) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : (i < (numsSize - 1))) (PreH10 : (j = ((@Zlength Int) (l1)))) (PreH11 : ((0 : Int) <= j)) (PreH12 : ((j + 1) <= (numsSize - i))) (PreH13 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH14 : (Permutation l l3)) (PreH15 : (increasing l4)) (PreH16 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH17 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((j + 1) < (numsSize - i)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l3 = ((l1 ++ (key :: l2)) ++ l4)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l4))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (i < (numsSize - 1)) ” &&
  “ (j = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ ((j + 1) <= (numsSize - i)) ” &&
  “ ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2))))) ” &&
  “ (Permutation l l3) ” &&
  “ (increasing l4) ” &&
  “ (prefix_suffix_sorted (l1 ++ (key :: l2)) l4) ” &&
  “ (prefix_suffix_sorted l1 (key :: (@List.nil Int))) ”
  &&  (((nums + ((j + 1) * sizeof(INT)))) # Int |-> ((Znth (j + 1) l3 (0 : Int))))
  ** (intArray.missing_i nums (j + 1) (0 : Int) numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))

noncomputable def sortArray_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int))) ” &&
  “ ((j + 1) < (numsSize - i)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l3 = ((l1 ++ (key :: l2)) ++ l4)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l4))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (i < (numsSize - 1)) ” &&
  “ (j = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ ((j + 1) <= (numsSize - i)) ” &&
  “ ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2))))) ” &&
  “ (Permutation l l3) ” &&
  “ (increasing l4) ” &&
  “ (prefix_suffix_sorted (l1 ++ (key :: l2)) l4) ” &&
  “ (prefix_suffix_sorted l1 (key :: (@List.nil Int))) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |-> ((Znth j l3 (0 : Int))))
  ** (intArray.missing_i nums j (0 : Int) numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))

noncomputable def sortArray_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int))) ” &&
  “ ((j + 1) < (numsSize - i)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l3 = ((l1 ++ (key :: l2)) ++ l4)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l4))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (i < (numsSize - 1)) ” &&
  “ (j = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ ((j + 1) <= (numsSize - i)) ” &&
  “ ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2))))) ” &&
  “ (Permutation l l3) ” &&
  “ (increasing l4) ” &&
  “ (prefix_suffix_sorted (l1 ++ (key :: l2)) l4) ” &&
  “ (prefix_suffix_sorted l1 (key :: (@List.nil Int))) ”
  &&  (((nums + ((j + 1) * sizeof(INT)))) # Int |-> ((Znth (j + 1) l3 (0 : Int))))
  ** (intArray.missing_i nums (j + 1) (0 : Int) numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))

noncomputable def sortArray_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int))) ” &&
  “ ((j + 1) < (numsSize - i)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l3 = ((l1 ++ (key :: l2)) ++ l4)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l4))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (i < (numsSize - 1)) ” &&
  “ (j = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ ((j + 1) <= (numsSize - i)) ” &&
  “ ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2))))) ” &&
  “ (Permutation l l3) ” &&
  “ (increasing l4) ” &&
  “ (prefix_suffix_sorted (l1 ++ (key :: l2)) l4) ” &&
  “ (prefix_suffix_sorted l1 (key :: (@List.nil Int))) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i nums j (0 : Int) numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))

noncomputable def sortArray_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int)))) (PreH2 : ((j + 1) < (numsSize - i))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l3 = ((l1 ++ (key :: l2)) ++ l4))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l4)))) (PreH8 : ((0 : Int) <= i)) (PreH9 : (i < numsSize)) (PreH10 : (i < (numsSize - 1))) (PreH11 : (j = ((@Zlength Int) (l1)))) (PreH12 : ((0 : Int) <= j)) (PreH13 : ((j + 1) <= (numsSize - i))) (PreH14 : ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2)))))) (PreH15 : (Permutation l l3)) (PreH16 : (increasing l4)) (PreH17 : (prefix_suffix_sorted (l1 ++ (key :: l2)) l4)) (PreH18 : (prefix_suffix_sorted l1 (key :: (@List.nil Int)))) ,
  (intArray.full nums numsSize ((@replace_Znth Int) (j) ((Znth (j + 1) l3 (0 : Int))) (l3)))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((Znth j l3 (0 : Int)) > (Znth (j + 1) l3 (0 : Int))) ” &&
  “ ((j + 1) < (numsSize - i)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l3 = ((l1 ++ (key :: l2)) ++ l4)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l4))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (i < (numsSize - 1)) ” &&
  “ (j = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= j) ” &&
  “ ((j + 1) <= (numsSize - i)) ” &&
  “ ((numsSize - i) = ((@Zlength Int) ((l1 ++ (key :: l2))))) ” &&
  “ (Permutation l l3) ” &&
  “ (increasing l4) ” &&
  “ (prefix_suffix_sorted (l1 ++ (key :: l2)) l4) ” &&
  “ (prefix_suffix_sorted l1 (key :: (@List.nil Int))) ”
  &&  (((nums + ((j + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i nums (j + 1) (0 : Int) numsSize ((@replace_Znth Int) (j) ((Znth (j + 1) l3 (0 : Int))) (l3)))
  ** ((returnSize) # Int |-> (numsSize))


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_sortArray_safety_wit_1 : sortArray_safety_wit_1 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_2 : sortArray_safety_wit_2 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_3 : sortArray_safety_wit_3 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_4 : sortArray_safety_wit_4 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_5 : sortArray_safety_wit_5 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_6 : sortArray_safety_wit_6 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_7 : sortArray_safety_wit_7 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_8 : sortArray_safety_wit_8 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_9 : sortArray_safety_wit_9 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_10 : sortArray_safety_wit_10 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_11 : sortArray_safety_wit_11 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_12 : sortArray_safety_wit_12 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_13 : sortArray_safety_wit_13 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_14 : sortArray_safety_wit_14 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_15 : sortArray_safety_wit_15 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_16 : sortArray_safety_wit_16 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_17 : sortArray_safety_wit_17 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_18 : sortArray_safety_wit_18 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_19 : sortArray_safety_wit_19 (programVariables := programVariables)
  proof_of_sortArray_safety_wit_20 : sortArray_safety_wit_20 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_1 : sortArray_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_2 : sortArray_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_3 : sortArray_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_4 : sortArray_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_5 : sortArray_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_6 : sortArray_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_1 : sortArray_entail_wit_1 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_2 : sortArray_entail_wit_2 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_3_1 : sortArray_entail_wit_3_1 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_3_2 : sortArray_entail_wit_3_2 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_4 : sortArray_entail_wit_4 (programVariables := programVariables)
  proof_of_sortArray_return_wit_1 : sortArray_return_wit_1 (programVariables := programVariables)
  proof_of_sortArray_return_wit_2 : sortArray_return_wit_2 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.bubble_sort.bubble_sort_goal
