import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program
import SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program
open SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance longest_increasing_subsequence_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def lengthOfLIS_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "ans" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "dp" ) ) 100000)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLIS_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "ans" ) )) # Int |-> (1))
  ** (intArray.undef_full ( &( "dp" ) ) 100000)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def lengthOfLIS_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLIS_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  ((( &( "j" ) )) # Int |->_)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) (d ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full nums numsSize l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def lengthOfLIS_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH15 : (LISInnerProgress l d i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (((Znth (j - (0 : Int)) d (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth (j - (0 : Int)) d (0 : Int)) + 1)) ”

noncomputable def lengthOfLIS_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH15 : (LISInnerProgress l d i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "candidate" ) )) # Int |->_)
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLIS_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + 1) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH16 : (LISInnerProgress l d i j)) ,
  (intArray.full ( &( "dp" ) ) (i + 1) ((@replace_Znth Int) (i) (((Znth (j - (0 : Int)) d (0 : Int)) + 1)) (d)))
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def lengthOfLIS_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + 1) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH16 : (LISInnerProgress l d i j)) ,
  (intArray.full ( &( "dp" ) ) (i + 1) ((@replace_Znth Int) (i) (((Znth (j - (0 : Int)) d (0 : Int)) + 1)) (d)))
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLIS_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + 1) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH16 : (LISInnerProgress l d i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def lengthOfLIS_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + 1) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH16 : (LISInnerProgress l d i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLIS_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH15 : (LISInnerProgress l d i j)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def lengthOfLIS_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH15 : (LISInnerProgress l d i j)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLIS_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH12 : (LISDPTablePrefix l d (i + 1))) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> ((Znth (i - (0 : Int)) d (0 : Int))))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def lengthOfLIS_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH12 : (LISDPTablePrefix l d (i + 1))) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> ((Znth (i - (0 : Int)) d (0 : Int))))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLIS_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH12 : (LISDPTablePrefix l d (i + 1))) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def lengthOfLIS_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH12 : (LISDPTablePrefix l d (i + 1))) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "ans" ) )) # Int |-> (ans))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def lengthOfLIS_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (intArray.undef_full ( &( "dp" ) ) 100000)
  ** (intArray.full nums numsSize l)
|--
  EX d : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ (1 <= 1) ” &&
  “ (1 <= numsSize) ” &&
  “ (((@Zlength Int) (d)) = (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1)))) ” &&
  “ (LISDPTablePrefix l d (0 : Int)) ” &&
  “ (LISBestSoFar l (0 : Int) 1) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (0 : Int) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (0 : Int) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  TT && emp 
|--
  “ (LISBestSoFar l (0 : Int) 1) ” &&
  “ (LISDPTablePrefix l (@List.nil Int) (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((1 <= (Znth k (@List.nil Int) (0 : Int))) ∧ ((Znth k (@List.nil Int) (0 : Int)) <= (k + 1)))) ” &&
  “ (((@Zlength Int) ((@List.nil Int))) = (0 : Int)) ”
  &&  emp
)

noncomputable def lengthOfLIS_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (LISBestSoFar l (0 : Int) 1)

noncomputable def lengthOfLIS_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (LISDPTablePrefix l (@List.nil Int) (0 : Int))

noncomputable def lengthOfLIS_entail_wit_1_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (0 : Int))) -> ((1 <= (Znth k (@List.nil Int) (0 : Int))) ∧ ((Znth k (@List.nil Int) (0 : Int)) <= (k + 1))))

noncomputable def lengthOfLIS_entail_wit_1_split_goal_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) ((-10000))) l)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (10000)) l)) ,
  (((@Zlength Int) ((@List.nil Int))) = (0 : Int))

noncomputable def lengthOfLIS_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) (d ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
  ** (intArray.full nums numsSize l)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= (k + 1)))) ” &&
  “ (LISInnerProgress l d_2 i (0 : Int)) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  TT && emp 
|--
  “ (LISInnerProgress l (d ++ (1 :: (@List.nil Int))) i (0 : Int)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k (d ++ (1 :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (d ++ (1 :: (@List.nil Int))) (0 : Int)) <= (k + 1)))) ” &&
  “ (((@Zlength Int) ((d ++ (1 :: (@List.nil Int))))) = (i + 1)) ”
  &&  emp
)

noncomputable def lengthOfLIS_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  (LISInnerProgress l (d ++ (1 :: (@List.nil Int))) i (0 : Int))

noncomputable def lengthOfLIS_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k (d ++ (1 :: (@List.nil Int))) (0 : Int))) ∧ ((Znth k (d ++ (1 :: (@List.nil Int))) (0 : Int)) <= (k + 1))))

noncomputable def lengthOfLIS_entail_wit_2_split_goal_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  (((@Zlength Int) ((d ++ (1 :: (@List.nil Int))))) = (i + 1))

noncomputable def lengthOfLIS_entail_wit_3_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + 1) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH16 : (LISInnerProgress l d i j)) ,
  (intArray.full ( &( "dp" ) ) (i + 1) ((@replace_Znth Int) (i) (((Znth (j - (0 : Int)) d (0 : Int)) + 1)) (d)))
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= (k + 1)))) ” &&
  “ (LISInnerProgress l d_2 i (j + 1)) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + 1) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH16 : (LISInnerProgress l d i j)) ,
  (intArray.full ( &( "dp" ) ) (i + 1) ((@replace_Znth Int) (i) (((Znth (j - (0 : Int)) d (0 : Int)) + 1)) (d)))
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= (k + 1)))) ” &&
  “ (LISInnerProgress l d_2 i (j + 1)) ”
  &&  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
)

noncomputable def lengthOfLIS_entail_wit_3_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + 1) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH16 : (LISInnerProgress l d i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= (k + 1)))) ” &&
  “ (LISInnerProgress l d_2 i (j + 1)) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + 1) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH16 : (LISInnerProgress l d i j)) ,
  TT && emp 
|--
  “ (LISInnerProgress l d i (j + 1)) ”
  &&  emp
)

noncomputable def lengthOfLIS_entail_wit_3_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + 1) <= (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH16 : (LISInnerProgress l d i j)) ,
  (LISInnerProgress l d i (j + 1))

noncomputable def lengthOfLIS_entail_wit_3_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH15 : (LISInnerProgress l d i j)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= (j + 1)) ” &&
  “ ((j + 1) <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= (k + 1)))) ” &&
  “ (LISInnerProgress l d_2 i (j + 1)) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH15 : (LISInnerProgress l d i j)) ,
  TT && emp 
|--
  “ (LISInnerProgress l d i (j + 1)) ”
  &&  emp
)

noncomputable def lengthOfLIS_entail_wit_3_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) >= (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH15 : (LISInnerProgress l d i j)) ,
  (LISInnerProgress l d i (j + 1))

noncomputable def lengthOfLIS_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= numsSize)) (PreH11 : (LISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH14 : (LISInnerProgress l d i j)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= (k + 1)))) ” &&
  “ (LISDPTablePrefix l d_2 (i + 1)) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= numsSize)) (PreH11 : (LISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH14 : (LISInnerProgress l d i j)) ,
  TT && emp 
|--
  “ (LISDPTablePrefix l d (i + 1)) ”
  &&  emp
)

noncomputable def lengthOfLIS_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j >= i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= numsSize)) (PreH11 : (LISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH14 : (LISInnerProgress l d i j)) ,
  (LISDPTablePrefix l d (i + 1))

noncomputable def lengthOfLIS_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH12 : (LISDPTablePrefix l d (i + 1))) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (1 <= (Znth (i - (0 : Int)) d (0 : Int))) ” &&
  “ ((Znth (i - (0 : Int)) d (0 : Int)) <= numsSize) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= (k + 1)))) ” &&
  “ (LISDPTablePrefix l d_2 (i + 1)) ” &&
  “ (LISBestSoFar l (i + 1) (Znth (i - (0 : Int)) d (0 : Int))) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH12 : (LISDPTablePrefix l d (i + 1))) ,
  TT && emp 
|--
  “ (LISBestSoFar l (i + 1) (Znth (i - (0 : Int)) d (0 : Int))) ”
  &&  emp
)

noncomputable def lengthOfLIS_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH12 : (LISDPTablePrefix l d (i + 1))) ,
  (LISBestSoFar l (i + 1) (Znth (i - (0 : Int)) d (0 : Int)))

noncomputable def lengthOfLIS_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH12 : (LISDPTablePrefix l d (i + 1))) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  EX d_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (((@Zlength Int) (d_2)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d_2 (0 : Int))) ∧ ((Znth k d_2 (0 : Int)) <= (k + 1)))) ” &&
  “ (LISDPTablePrefix l d_2 (i + 1)) ” &&
  “ (LISBestSoFar l (i + 1) ans) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d_2)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH12 : (LISDPTablePrefix l d (i + 1))) ,
  TT && emp 
|--
  “ (LISBestSoFar l (i + 1) ans) ”
  &&  emp
)

noncomputable def lengthOfLIS_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) <= ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH12 : (LISDPTablePrefix l d (i + 1))) ,
  (LISBestSoFar l (i + 1) ans)

noncomputable def lengthOfLIS_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (LISLength l ans) ”
  &&  (intArray.full nums numsSize l)
  ** (intArray.undef_full ( &( "dp" ) ) 100000)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (LISLength l ans) ”
  &&  (intArray.undef_full ( &( "dp" ) ) 100000)
)

noncomputable def lengthOfLIS_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (LISLength l ans) ”

noncomputable def lengthOfLIS_entail_wit_6_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  (intArray.undef_full ( &( "dp" ) ) 100000)

noncomputable def lengthOfLIS_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (ans : Int) ,
forall (PreH1 : (LISLength l ans)) ,
  (intArray.full nums numsSize l)
|--
  “ (LISLength l ans) ”
  &&  (intArray.full nums numsSize l)

noncomputable def lengthOfLIS_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (((@Zlength Int) (d)) = i)) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d i)) (PreH12 : (LISBestSoFar l i ans)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i d)
  ** (intArray.undef_seg ( &( "dp" ) ) i 100000)
|--
  “ (i < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (((@Zlength Int) (d)) = i) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < i)) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1)))) ” &&
  “ (LISDPTablePrefix l d i) ” &&
  “ (LISBestSoFar l i ans) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
  ** (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) i d)

noncomputable def lengthOfLIS_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= numsSize)) (PreH11 : (LISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH14 : (LISInnerProgress l d i j)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (j < i) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1)))) ” &&
  “ (LISInnerProgress l d i j) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |-> ((Znth j l (0 : Int))))
  ** (intArray.missing_i nums j (0 : Int) numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def lengthOfLIS_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (j < i)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((0 : Int) <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= ans)) (PreH10 : (ans <= numsSize)) (PreH11 : (LISBestSoFar l i ans)) (PreH12 : (((@Zlength Int) (d)) = (i + 1))) (PreH13 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH14 : (LISInnerProgress l d i j)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (j < i) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1)))) ” &&
  “ (LISInnerProgress l d i j) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def lengthOfLIS_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH15 : (LISInnerProgress l d i j)) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((Znth j l (0 : Int)) < (Znth i l (0 : Int))) ” &&
  “ (j < i) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1)))) ” &&
  “ (LISInnerProgress l d i j) ”
  &&  (((( &( "dp" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth (j - (0 : Int)) d (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) j (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def lengthOfLIS_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH2 : (j < i)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100000)) (PreH5 : (((@Zlength Int) (l)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((0 : Int) <= j)) (PreH9 : (j <= i)) (PreH10 : (1 <= ans)) (PreH11 : (ans <= numsSize)) (PreH12 : (LISBestSoFar l i ans)) (PreH13 : (((@Zlength Int) (d)) = (i + 1))) (PreH14 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH15 : (LISInnerProgress l d i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((Znth j l (0 : Int)) < (Znth i l (0 : Int))) ” &&
  “ (j < i) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1)))) ” &&
  “ (LISInnerProgress l d i j) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) d (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) i (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def lengthOfLIS_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (j : Int) (ans : Int) ,
forall (PreH1 : (((Znth (j - (0 : Int)) d (0 : Int)) + 1) > (Znth (i - (0 : Int)) d (0 : Int)))) (PreH2 : ((Znth j l (0 : Int)) < (Znth i l (0 : Int)))) (PreH3 : (j < i)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100000)) (PreH6 : (((@Zlength Int) (l)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((0 : Int) <= j)) (PreH10 : (j <= i)) (PreH11 : (1 <= ans)) (PreH12 : (ans <= numsSize)) (PreH13 : (LISBestSoFar l i ans)) (PreH14 : (((@Zlength Int) (d)) = (i + 1))) (PreH15 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH16 : (LISInnerProgress l d i j)) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (((Znth (j - (0 : Int)) d (0 : Int)) + 1) > (Znth (i - (0 : Int)) d (0 : Int))) ” &&
  “ ((Znth j l (0 : Int)) < (Znth i l (0 : Int))) ” &&
  “ (j < i) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((0 : Int) <= j) ” &&
  “ (j <= i) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1)))) ” &&
  “ (LISInnerProgress l d i j) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "dp" ) ) i (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def lengthOfLIS_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100000)) (PreH3 : (((@Zlength Int) (l)) = numsSize)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < numsSize)) (PreH6 : (1 <= ans)) (PreH7 : (ans <= numsSize)) (PreH8 : (LISBestSoFar l i ans)) (PreH9 : (((@Zlength Int) (d)) = (i + 1))) (PreH10 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH11 : (LISDPTablePrefix l d (i + 1))) ,
  (intArray.full nums numsSize l)
  ** (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1)))) ” &&
  “ (LISDPTablePrefix l d (i + 1)) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) d (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) i (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)

noncomputable def lengthOfLIS_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (d : (List Int)) (i : Int) (ans : Int) ,
forall (PreH1 : ((Znth (i - (0 : Int)) d (0 : Int)) > ans)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : (1 <= ans)) (PreH8 : (ans <= numsSize)) (PreH9 : (LISBestSoFar l i ans)) (PreH10 : (((@Zlength Int) (d)) = (i + 1))) (PreH11 : forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1))))) (PreH12 : (LISDPTablePrefix l d (i + 1))) ,
  (intArray.seg ( &( "dp" ) ) (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)
|--
  “ ((Znth (i - (0 : Int)) d (0 : Int)) > ans) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100000) ” &&
  “ (((@Zlength Int) (l)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ (1 <= ans) ” &&
  “ (ans <= numsSize) ” &&
  “ (LISBestSoFar l i ans) ” &&
  “ (((@Zlength Int) (d)) = (i + 1)) ” &&
  “ forall (k : Int), ((((0 : Int) <= k) ∧ (k < (i + 1))) -> ((1 <= (Znth k d (0 : Int))) ∧ ((Znth k d (0 : Int)) <= (k + 1)))) ” &&
  “ (LISDPTablePrefix l d (i + 1)) ”
  &&  (((( &( "dp" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth (i - (0 : Int)) d (0 : Int))))
  ** (intArray.missing_i ( &( "dp" ) ) i (0 : Int) (i + 1) d)
  ** (intArray.full nums numsSize l)
  ** (intArray.undef_seg ( &( "dp" ) ) (i + 1) 100000)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_lengthOfLIS_safety_wit_1 : lengthOfLIS_safety_wit_1 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_2 : lengthOfLIS_safety_wit_2 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_3 : lengthOfLIS_safety_wit_3 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_4 : lengthOfLIS_safety_wit_4 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_5 : lengthOfLIS_safety_wit_5 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_6 : lengthOfLIS_safety_wit_6 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_7 : lengthOfLIS_safety_wit_7 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_8 : lengthOfLIS_safety_wit_8 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_9 : lengthOfLIS_safety_wit_9 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_10 : lengthOfLIS_safety_wit_10 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_11 : lengthOfLIS_safety_wit_11 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_12 : lengthOfLIS_safety_wit_12 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_13 : lengthOfLIS_safety_wit_13 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_14 : lengthOfLIS_safety_wit_14 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_15 : lengthOfLIS_safety_wit_15 (programVariables := programVariables)
  proof_of_lengthOfLIS_safety_wit_16 : lengthOfLIS_safety_wit_16 (programVariables := programVariables)
  proof_of_lengthOfLIS_return_wit_1 : lengthOfLIS_return_wit_1 (programVariables := programVariables)
  proof_of_lengthOfLIS_partial_solve_wit_1 : lengthOfLIS_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_lengthOfLIS_partial_solve_wit_2 : lengthOfLIS_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_lengthOfLIS_partial_solve_wit_3 : lengthOfLIS_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_lengthOfLIS_partial_solve_wit_4 : lengthOfLIS_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_lengthOfLIS_partial_solve_wit_5 : lengthOfLIS_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_lengthOfLIS_partial_solve_wit_6 : lengthOfLIS_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_lengthOfLIS_partial_solve_wit_7 : lengthOfLIS_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_lengthOfLIS_partial_solve_wit_8 : lengthOfLIS_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_lengthOfLIS_entail_wit_1 : lengthOfLIS_entail_wit_1 (programVariables := programVariables)
  proof_of_lengthOfLIS_entail_wit_2 : lengthOfLIS_entail_wit_2 (programVariables := programVariables)
  proof_of_lengthOfLIS_entail_wit_3_1 : lengthOfLIS_entail_wit_3_1 (programVariables := programVariables)
  proof_of_lengthOfLIS_entail_wit_3_2 : lengthOfLIS_entail_wit_3_2 (programVariables := programVariables)
  proof_of_lengthOfLIS_entail_wit_3_3 : lengthOfLIS_entail_wit_3_3 (programVariables := programVariables)
  proof_of_lengthOfLIS_entail_wit_4 : lengthOfLIS_entail_wit_4 (programVariables := programVariables)
  proof_of_lengthOfLIS_entail_wit_5_1 : lengthOfLIS_entail_wit_5_1 (programVariables := programVariables)
  proof_of_lengthOfLIS_entail_wit_5_2 : lengthOfLIS_entail_wit_5_2 (programVariables := programVariables)
  proof_of_lengthOfLIS_entail_wit_6 : lengthOfLIS_entail_wit_6 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_goal
