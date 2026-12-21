import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program
import SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance insertion_sort_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** (intArray.full nums numsSize l)
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (l3 = (l0 ++ l2))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.full nums numsSize l3)
  ** ((( &( "key" ) )) # Int |-> ((Znth i l3 (0 : Int))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def sortArray_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (l3 = (l0 ++ l2))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.full nums numsSize l3)
  ** ((( &( "key" ) )) # Int |-> ((Znth i l3 (0 : Int))))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 50000)) (PreH3 : (l = (l1 ++ (key :: l4)))) (PreH4 : (numsSize = ((@Zlength Int) (l)))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : (1 <= i)) (PreH7 : (i < numsSize)) (PreH8 : (Permutation l1 l0)) (PreH9 : (increasing l0)) (PreH10 : (l0 = (l2 ++ l3))) (PreH11 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH12 : ((0 : Int) <= (j + 1))) (PreH13 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH14 : ((j + 1) <= i)) (PreH15 : ((j + 1) < numsSize)) (PreH16 : (strict_lowerbound key l3)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l5)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def sortArray_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) > key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize l5)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def sortArray_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) > key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize l5)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) > key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) ((Znth j l5 (0 : Int))) (l5)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def sortArray_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) > key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) ((Znth j l5 (0 : Int))) (l5)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) <= key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize l5)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def sortArray_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ (key :: l4)))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0)) (PreH10 : (increasing l0)) (PreH11 : (l0 = (l2 ++ l3))) (PreH12 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH13 : ((0 : Int) <= (j + 1))) (PreH14 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH15 : ((j + 1) <= i)) (PreH16 : ((j + 1) < numsSize)) (PreH17 : (strict_lowerbound key l3)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l5)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def sortArray_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ (key :: l4)))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0)) (PreH10 : (increasing l0)) (PreH11 : (l0 = (l2 ++ l3))) (PreH12 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH13 : ((0 : Int) <= (j + 1))) (PreH14 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH15 : ((j + 1) <= i)) (PreH16 : ((j + 1) < numsSize)) (PreH17 : (strict_lowerbound key l3)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l5)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) <= key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize l5)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "key" ) )) # Int |-> (key))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ (key :: l4)))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0)) (PreH10 : (increasing l0)) (PreH11 : (l0 = (l2 ++ l3))) (PreH12 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH13 : ((0 : Int) <= (j + 1))) (PreH14 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH15 : ((j + 1) <= i)) (PreH16 : ((j + 1) < numsSize)) (PreH17 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) (key) (l5)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sortArray_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ (key :: l4)))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0)) (PreH10 : (increasing l0)) (PreH11 : (l0 = (l2 ++ l3))) (PreH12 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH13 : ((0 : Int) <= (j + 1))) (PreH14 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH15 : ((j + 1) <= i)) (PreH16 : ((j + 1) < numsSize)) (PreH17 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) (key) (l5)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) <= key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) (key) (l5)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def sortArray_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) <= key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) (key) (l5)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "returnSize" ) )) # Ptr |-> (returnSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def sortArray_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) ,
  (intArray.full nums numsSize l)
  ** ((returnSize) # Int |-> (numsSize))
|--
  EX l1 : (List Int), EX l2 : (List Int), EX l0 : (List Int), EX l3 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (l3 = (l0 ++ l2)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (1 = ((@Zlength Int) (l1))) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= numsSize) ” &&
  “ (Permutation l1 l0) ” &&
  “ (increasing l0) ”
  &&  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
) ∨
(
forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (((@Zlength Int) (l)) = numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) ,
  TT && emp 
|--
  EX l1 : (List Int), EX l2 : (List Int), EX l0 : (List Int),
  “ (l = (l0 ++ l2)) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (((@Zlength Int) (l)) = ((@Zlength Int) (l))) ” &&
  “ (1 = ((@Zlength Int) (l1))) ” &&
  “ (1 <= 1) ” &&
  “ (Permutation l1 l0) ” &&
  “ (increasing l0) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (l3 = (l0 ++ l2))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) ,
  (intArray.full nums numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l0_2 : (List Int), EX l3_2 : (List Int), EX l4 : (List Int), EX l5 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l = (l1_2 ++ ((Znth i l3 (0 : Int)) :: l4))) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l1_2))) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ (Permutation l1_2 l0_2) ” &&
  “ (increasing l0_2) ” &&
  “ (l0_2 = (l2_2 ++ l3_2)) ” &&
  “ (l5 = ((l2_2 ++ (((@Znth Int) (((i - 1) + 1)) (l0_2) ((Znth i l3 (0 : Int)))) :: l3_2)) ++ l4)) ” &&
  “ ((0 : Int) <= ((i - 1) + 1)) ” &&
  “ (((i - 1) + 1) = ((@Zlength Int) (l2_2))) ” &&
  “ (((i - 1) + 1) <= i) ” &&
  “ (((i - 1) + 1) < numsSize) ” &&
  “ (strict_lowerbound (Znth i l3 (0 : Int)) l3_2) ”
  &&  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l5)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (l3 = (l0 ++ l2))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) ,
  TT && emp 
|--
  EX l2_2 : (List Int), EX l3_2 : (List Int), EX l4 : (List Int),
  “ ((l0 ++ l2) = ((l2_2 ++ (((@Znth Int) (((((@Zlength Int) (l1)) - 1) + 1)) ((l2_2 ++ l3_2)) ((Znth ((@Zlength Int) (l1)) (l0 ++ l2) (0 : Int)))) :: l3_2)) ++ l4)) ” &&
  “ ((l1 ++ l2) = (l1 ++ ((Znth ((@Zlength Int) (l1)) (l0 ++ l2) (0 : Int)) :: l4))) ” &&
  “ (Permutation l1 (l2_2 ++ l3_2)) ” &&
  “ (increasing (l2_2 ++ l3_2)) ” &&
  “ ((0 : Int) <= ((((@Zlength Int) (l1)) - 1) + 1)) ” &&
  “ (((((@Zlength Int) (l1)) - 1) + 1) = ((@Zlength Int) (l2_2))) ” &&
  “ (((((@Zlength Int) (l1)) - 1) + 1) <= ((@Zlength Int) (l1))) ” &&
  “ (((((@Zlength Int) (l1)) - 1) + 1) < ((@Zlength Int) (l))) ” &&
  “ (strict_lowerbound (Znth ((@Zlength Int) (l1)) (l0 ++ l2) (0 : Int)) l3_2) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) > key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) ((Znth j l5 (0 : Int))) (l5)))
  ** ((returnSize) # Int |-> (numsSize))
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l0_2 : (List Int), EX l3_2 : (List Int), EX l4_2 : (List Int), EX l5_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l = (l1_2 ++ (key :: l4_2))) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l1_2))) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ (Permutation l1_2 l0_2) ” &&
  “ (increasing l0_2) ” &&
  “ (l0_2 = (l2_2 ++ l3_2)) ” &&
  “ (l5_2 = ((l2_2 ++ (((@Znth Int) (((j - 1) + 1)) (l0_2) (key)) :: l3_2)) ++ l4_2)) ” &&
  “ ((0 : Int) <= ((j - 1) + 1)) ” &&
  “ (((j - 1) + 1) = ((@Zlength Int) (l2_2))) ” &&
  “ (((j - 1) + 1) <= i) ” &&
  “ (((j - 1) + 1) < numsSize) ” &&
  “ (strict_lowerbound key l3_2) ”
  &&  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l5_2)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) > key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  TT && emp 
|--
  EX l2_2 : (List Int), EX l3_2 : (List Int),
  “ (((@replace_Znth Int) ((j + 1)) ((Znth j ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4) (0 : Int))) (((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) = ((l2_2 ++ (((@Znth Int) (((j - 1) + 1)) ((l2_2 ++ l3_2)) (key)) :: l3_2)) ++ l4)) ” &&
  “ (((@Zlength Int) (l1)) = ((@Zlength Int) (l1))) ” &&
  “ (Permutation l1 (l2_2 ++ l3_2)) ” &&
  “ (increasing (l2_2 ++ l3_2)) ” &&
  “ ((0 : Int) <= ((j - 1) + 1)) ” &&
  “ (((j - 1) + 1) = ((@Zlength Int) (l2_2))) ” &&
  “ (((j - 1) + 1) <= ((@Zlength Int) (l1))) ” &&
  “ (((j - 1) + 1) < ((@Zlength Int) (l))) ” &&
  “ (strict_lowerbound key l3_2) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_4_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ (key :: l4)))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0)) (PreH10 : (increasing l0)) (PreH11 : (l0 = (l2 ++ l3))) (PreH12 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH13 : ((0 : Int) <= (j + 1))) (PreH14 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH15 : ((j + 1) <= i)) (PreH16 : ((j + 1) < numsSize)) (PreH17 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) (key) (l5)))
  ** ((returnSize) # Int |-> (numsSize))
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l0_2 : (List Int), EX l3_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l = (l1_2 ++ l2_2)) ” &&
  “ (l3_2 = (l0_2 ++ l2_2)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ ((i + 1) = ((@Zlength Int) (l1_2))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (Permutation l1_2 l0_2) ” &&
  “ (increasing l0_2) ”
  &&  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3_2)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ (key :: l4)))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0)) (PreH10 : (increasing l0)) (PreH11 : (l0 = (l2 ++ l3))) (PreH12 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH13 : ((0 : Int) <= (j + 1))) (PreH14 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH15 : ((j + 1) <= i)) (PreH16 : ((j + 1) < numsSize)) (PreH17 : (strict_lowerbound key l3)) ,
  TT && emp 
|--
  EX l0_2 : (List Int),
  “ (((@replace_Znth Int) ((j + 1)) (key) (((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) = (l0_2 ++ (key :: l4))) ” &&
  “ ((((@Zlength Int) (l1)) + 1) = ((@Zlength Int) (l1))) ” &&
  “ (1 <= (((@Zlength Int) (l1)) + 1)) ” &&
  “ ((((@Zlength Int) (l1)) + 1) <= ((@Zlength Int) (l))) ” &&
  “ (Permutation l1 l0_2) ” &&
  “ (increasing l0_2) ”
  &&  emp
)

noncomputable def sortArray_entail_wit_4_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) <= key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize ((@replace_Znth Int) ((j + 1)) (key) (l5)))
  ** ((returnSize) # Int |-> (numsSize))
|--
  EX l1_2 : (List Int), EX l2_2 : (List Int), EX l0_2 : (List Int), EX l3_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l = (l1_2 ++ l2_2)) ” &&
  “ (l3_2 = (l0_2 ++ l2_2)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ ((i + 1) = ((@Zlength Int) (l1_2))) ” &&
  “ (1 <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (Permutation l1_2 l0_2) ” &&
  “ (increasing l0_2) ”
  &&  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3_2)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) <= key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  TT && emp 
|--
  EX l0_2 : (List Int),
  “ (((@replace_Znth Int) ((j + 1)) (key) (((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) = (l0_2 ++ (key :: l4))) ” &&
  “ ((((@Zlength Int) (l1)) + 1) = ((@Zlength Int) (l1))) ” &&
  “ (1 <= (((@Zlength Int) (l1)) + 1)) ” &&
  “ ((((@Zlength Int) (l1)) + 1) <= ((@Zlength Int) (l))) ” &&
  “ (Permutation l1 l0_2) ” &&
  “ (increasing l0_2) ”
  &&  emp
)

noncomputable def sortArray_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (l3 = (l0 ++ l2))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) ,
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
forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (l3 = (l0 ++ l2))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) ,
  TT && emp 
|--
  “ (increasing l3) ” &&
  “ (Permutation l l3) ”
  &&  emp
)

noncomputable def sortArray_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (l3 = (l0 ++ l2))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) ,
  (increasing l3)

noncomputable def sortArray_return_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (l3 = (l0 ++ l2))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) ,
  (Permutation l l3)

noncomputable def sortArray_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (l3 = (l0 ++ l2))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i <= numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) ,
  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l3)
|--
  “ (i < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (l3 = (l0 ++ l2)) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l1))) ” &&
  “ (1 <= i) ” &&
  “ (i <= numsSize) ” &&
  “ (Permutation l1 l0) ” &&
  “ (increasing l0) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l3 (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize l3)
  ** ((returnSize) # Int |-> (numsSize))

noncomputable def sortArray_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j >= (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ (key :: l4)))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0)) (PreH10 : (increasing l0)) (PreH11 : (l0 = (l2 ++ l3))) (PreH12 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH13 : ((0 : Int) <= (j + 1))) (PreH14 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH15 : ((j + 1) <= i)) (PreH16 : ((j + 1) < numsSize)) (PreH17 : (strict_lowerbound key l3)) ,
  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l5)
|--
  “ (j >= (0 : Int)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l = (l1 ++ (key :: l4))) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l1))) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ (Permutation l1 l0) ” &&
  “ (increasing l0) ” &&
  “ (l0 = (l2 ++ l3)) ” &&
  “ (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) = ((@Zlength Int) (l2))) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((j + 1) < numsSize) ” &&
  “ (strict_lowerbound key l3) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |-> ((Znth j l5 (0 : Int))))
  ** (intArray.missing_i nums j (0 : Int) numsSize l5)
  ** ((returnSize) # Int |-> (numsSize))

noncomputable def sortArray_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) > key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize l5)
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((Znth j l5 (0 : Int)) > key) ” &&
  “ (j >= (0 : Int)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l = (l1 ++ (key :: l4))) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l1))) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ (Permutation l1 l0) ” &&
  “ (increasing l0) ” &&
  “ (l0 = (l2 ++ l3)) ” &&
  “ (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) = ((@Zlength Int) (l2))) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((j + 1) < numsSize) ” &&
  “ (strict_lowerbound key l3) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |-> ((Znth j l5 (0 : Int))))
  ** (intArray.missing_i nums j (0 : Int) numsSize l5)
  ** ((returnSize) # Int |-> (numsSize))

noncomputable def sortArray_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) > key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize l5)
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((Znth j l5 (0 : Int)) > key) ” &&
  “ (j >= (0 : Int)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l = (l1 ++ (key :: l4))) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l1))) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ (Permutation l1 l0) ” &&
  “ (increasing l0) ” &&
  “ (l0 = (l2 ++ l3)) ” &&
  “ (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) = ((@Zlength Int) (l2))) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((j + 1) < numsSize) ” &&
  “ (strict_lowerbound key l3) ”
  &&  (((nums + ((j + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i nums (j + 1) (0 : Int) numsSize l5)
  ** ((returnSize) # Int |-> (numsSize))

noncomputable def sortArray_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (l = (l1 ++ (key :: l4)))) (PreH5 : (numsSize = ((@Zlength Int) (l)))) (PreH6 : (i = ((@Zlength Int) (l1)))) (PreH7 : (1 <= i)) (PreH8 : (i < numsSize)) (PreH9 : (Permutation l1 l0)) (PreH10 : (increasing l0)) (PreH11 : (l0 = (l2 ++ l3))) (PreH12 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH13 : ((0 : Int) <= (j + 1))) (PreH14 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH15 : ((j + 1) <= i)) (PreH16 : ((j + 1) < numsSize)) (PreH17 : (strict_lowerbound key l3)) ,
  ((returnSize) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l5)
|--
  “ (j < (0 : Int)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l = (l1 ++ (key :: l4))) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l1))) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ (Permutation l1 l0) ” &&
  “ (increasing l0) ” &&
  “ (l0 = (l2 ++ l3)) ” &&
  “ (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) = ((@Zlength Int) (l2))) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((j + 1) < numsSize) ” &&
  “ (strict_lowerbound key l3) ”
  &&  (((nums + ((j + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i nums (j + 1) (0 : Int) numsSize l5)
  ** ((returnSize) # Int |-> (numsSize))

noncomputable def sortArray_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (returnSize : Int) (l1 : (List Int)) (l2 : (List Int)) (l0 : (List Int)) (l3 : (List Int)) (l4 : (List Int)) (l5 : (List Int)) (key : Int) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j l5 (0 : Int)) <= key)) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 50000)) (PreH5 : (l = (l1 ++ (key :: l4)))) (PreH6 : (numsSize = ((@Zlength Int) (l)))) (PreH7 : (i = ((@Zlength Int) (l1)))) (PreH8 : (1 <= i)) (PreH9 : (i < numsSize)) (PreH10 : (Permutation l1 l0)) (PreH11 : (increasing l0)) (PreH12 : (l0 = (l2 ++ l3))) (PreH13 : (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4))) (PreH14 : ((0 : Int) <= (j + 1))) (PreH15 : ((j + 1) = ((@Zlength Int) (l2)))) (PreH16 : ((j + 1) <= i)) (PreH17 : ((j + 1) < numsSize)) (PreH18 : (strict_lowerbound key l3)) ,
  (intArray.full nums numsSize l5)
  ** ((returnSize) # Int |-> (numsSize))
|--
  “ ((Znth j l5 (0 : Int)) <= key) ” &&
  “ (j >= (0 : Int)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ (l = (l1 ++ (key :: l4))) ” &&
  “ (numsSize = ((@Zlength Int) (l))) ” &&
  “ (i = ((@Zlength Int) (l1))) ” &&
  “ (1 <= i) ” &&
  “ (i < numsSize) ” &&
  “ (Permutation l1 l0) ” &&
  “ (increasing l0) ” &&
  “ (l0 = (l2 ++ l3)) ” &&
  “ (l5 = ((l2 ++ (((@Znth Int) ((j + 1)) (l0) (key)) :: l3)) ++ l4)) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) = ((@Zlength Int) (l2))) ” &&
  “ ((j + 1) <= i) ” &&
  “ ((j + 1) < numsSize) ” &&
  “ (strict_lowerbound key l3) ”
  &&  (((nums + ((j + 1) * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i nums (j + 1) (0 : Int) numsSize l5)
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
  proof_of_sortArray_partial_solve_wit_1 : sortArray_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_2 : sortArray_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_3 : sortArray_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_4 : sortArray_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_5 : sortArray_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_sortArray_partial_solve_wit_6 : sortArray_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_1 : sortArray_entail_wit_1 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_2 : sortArray_entail_wit_2 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_3 : sortArray_entail_wit_3 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_4_1 : sortArray_entail_wit_4_1 (programVariables := programVariables)
  proof_of_sortArray_entail_wit_4_2 : sortArray_entail_wit_4_2 (programVariables := programVariables)
  proof_of_sortArray_return_wit_1 : sortArray_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.insertion_sort.insertion_sort_goal
