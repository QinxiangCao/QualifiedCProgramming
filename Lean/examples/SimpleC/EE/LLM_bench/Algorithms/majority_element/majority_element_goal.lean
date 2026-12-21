import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program
import SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance majority_element_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def majorityElement_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) ,
forall (PreH1 : (IsMajorityElement x l)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) ,
  ((( &( "vote" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def majorityElement_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) ,
forall (PreH1 : (IsMajorityElement x l)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) ,
  ((( &( "candidate" ) )) # Int |->_)
  ** ((( &( "vote" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def majorityElement_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) ,
forall (PreH1 : (IsMajorityElement x l)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "candidate" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "vote" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def majorityElement_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (i = ((@Zlength Int) (l1)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (1 <= numsSize)) (PreH7 : (numsSize <= 50000)) (PreH8 : ((0 : Int) <= vote)) (PreH9 : (vote <= i)) (PreH10 : (IsMajorityElement x l)) (PreH11 : (MajorityOnReduced x candidate vote l2)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> (vote))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
  ** (intArray.full nums numsSize l)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def majorityElement_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (vote = (0 : Int))) (PreH2 : (i < numsSize)) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (i = ((@Zlength Int) (l1)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : ((0 : Int) <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l)) (PreH12 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> (vote))
  ** ((( &( "candidate" ) )) # Int |-> ((Znth i l (0 : Int))))
|--
  “ ((vote + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (vote + 1)) ”

noncomputable def majorityElement_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (vote = (0 : Int))) (PreH2 : (i < numsSize)) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (i = ((@Zlength Int) (l1)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : ((0 : Int) <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l)) (PreH12 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> (vote))
  ** ((( &( "candidate" ) )) # Int |-> ((Znth i l (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def majorityElement_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) ≠ candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> (vote))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
|--
  “ ((vote + (-1)) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (vote + (-1))) ”

noncomputable def majorityElement_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) = candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> (vote))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
|--
  “ ((vote + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (vote + 1)) ”

noncomputable def majorityElement_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) = candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> (vote))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def majorityElement_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) ≠ candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> (vote))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
|--
  “ (1 ≠ (INT_MIN)) ”

noncomputable def majorityElement_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) ≠ candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> (vote))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def majorityElement_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (vote = (0 : Int))) (PreH2 : (i < numsSize)) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (i = ((@Zlength Int) (l1)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : ((0 : Int) <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l)) (PreH12 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> ((vote + 1)))
  ** ((( &( "candidate" ) )) # Int |-> ((Znth i l (0 : Int))))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def majorityElement_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (vote = (0 : Int))) (PreH2 : (i < numsSize)) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (i = ((@Zlength Int) (l1)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : ((0 : Int) <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l)) (PreH12 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> ((vote + 1)))
  ** ((( &( "candidate" ) )) # Int |-> ((Znth i l (0 : Int))))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def majorityElement_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) = candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> ((vote + 1)))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def majorityElement_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) = candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> ((vote + 1)))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def majorityElement_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) ≠ candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> ((vote + (-1))))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def majorityElement_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) ≠ candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "vote" ) )) # Int |-> ((vote + (-1))))
  ** ((( &( "candidate" ) )) # Int |-> (candidate))
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def majorityElement_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) ,
forall (PreH1 : (IsMajorityElement x l)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) ,
  (intArray.full nums numsSize l)
|--
  EX x_2 : Int, EX l1 : (List Int), EX l2 : (List Int),
  “ (l = (l1 ++ l2)) ” &&
  “ ((0 : Int) = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (IsMajorityElement x_2 l) ” &&
  “ (MajorityOnReduced x_2 (0 : Int) (0 : Int) l2) ”
  &&  (intArray.full nums numsSize l)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (x : Int) ,
forall (PreH1 : (IsMajorityElement x l)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 50000)) (PreH4 : (((@Zlength Int) (l)) = numsSize)) ,
  TT && emp 
|--
  EX x_2 : Int, EX l1 : (List Int), EX l2 : (List Int),
  “ (l = (l1 ++ l2)) ” &&
  “ ((0 : Int) = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= ((@Zlength Int) (l))) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ (IsMajorityElement x_2 l) ” &&
  “ (MajorityOnReduced x_2 (0 : Int) (0 : Int) l2) ”
  &&  emp
)

noncomputable def majorityElement_entail_wit_2_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (vote = (0 : Int))) (PreH2 : (i < numsSize)) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (i = ((@Zlength Int) (l1)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : ((0 : Int) <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l)) (PreH12 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
|--
  EX x_2 : Int, EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ (l = (l1_2 ++ l2_2)) ” &&
  “ ((i + 1) = ((@Zlength Int) (l1_2))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= (vote + 1)) ” &&
  “ ((vote + 1) <= (i + 1)) ” &&
  “ (IsMajorityElement x_2 l) ” &&
  “ (MajorityOnReduced x_2 (Znth i l (0 : Int)) (vote + 1) l2_2) ”
  &&  (intArray.full nums numsSize l)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (vote = (0 : Int))) (PreH2 : (i < numsSize)) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (i = ((@Zlength Int) (l1)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : ((0 : Int) <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l)) (PreH12 : (MajorityOnReduced x candidate vote l2)) ,
  TT && emp 
|--
  EX x_2 : Int,
  “ ((((@Zlength Int) (l1)) + 1) = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= (((@Zlength Int) (l1)) + 1)) ” &&
  “ ((((@Zlength Int) (l1)) + 1) <= numsSize) ” &&
  “ ((0 : Int) <= ((0 : Int) + 1)) ” &&
  “ (((0 : Int) + 1) <= (((@Zlength Int) (l1)) + 1)) ” &&
  “ (IsMajorityElement x_2 (l1 ++ l2)) ” &&
  “ (MajorityOnReduced x_2 (Znth ((@Zlength Int) (l1)) (l1 ++ l2) (0 : Int)) ((0 : Int) + 1) l2) ”
  &&  emp
)

noncomputable def majorityElement_entail_wit_2_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) = candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
|--
  EX x_2 : Int, EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ (l = (l1_2 ++ l2_2)) ” &&
  “ ((i + 1) = ((@Zlength Int) (l1_2))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= (vote + 1)) ” &&
  “ ((vote + 1) <= (i + 1)) ” &&
  “ (IsMajorityElement x_2 l) ” &&
  “ (MajorityOnReduced x_2 candidate (vote + 1) l2_2) ”
  &&  (intArray.full nums numsSize l)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) = candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  TT && emp 
|--
  EX x_2 : Int,
  “ ((((@Zlength Int) (l1)) + 1) = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= (((@Zlength Int) (l1)) + 1)) ” &&
  “ ((((@Zlength Int) (l1)) + 1) <= numsSize) ” &&
  “ ((0 : Int) <= (vote + 1)) ” &&
  “ ((vote + 1) <= (((@Zlength Int) (l1)) + 1)) ” &&
  “ (IsMajorityElement x_2 (l1 ++ l2)) ” &&
  “ (MajorityOnReduced x_2 (Znth ((@Zlength Int) (l1)) (l1 ++ l2) (0 : Int)) (vote + 1) l2) ”
  &&  emp
)

noncomputable def majorityElement_entail_wit_2_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) ≠ candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
|--
  EX x_2 : Int, EX l1_2 : (List Int), EX l2_2 : (List Int),
  “ (l = (l1_2 ++ l2_2)) ” &&
  “ ((i + 1) = ((@Zlength Int) (l1_2))) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= (vote + (-1))) ” &&
  “ ((vote + (-1)) <= (i + 1)) ” &&
  “ (IsMajorityElement x_2 l) ” &&
  “ (MajorityOnReduced x_2 candidate (vote + (-1)) l2_2) ”
  &&  (intArray.full nums numsSize l)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : ((Znth i l (0 : Int)) ≠ candidate)) (PreH2 : (vote ≠ (0 : Int))) (PreH3 : (i < numsSize)) (PreH4 : (l = (l1 ++ l2))) (PreH5 : (i = ((@Zlength Int) (l1)))) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i <= numsSize)) (PreH8 : (1 <= numsSize)) (PreH9 : (numsSize <= 50000)) (PreH10 : ((0 : Int) <= vote)) (PreH11 : (vote <= i)) (PreH12 : (IsMajorityElement x l)) (PreH13 : (MajorityOnReduced x candidate vote l2)) ,
  TT && emp 
|--
  EX x_2 : Int,
  “ ((((@Zlength Int) (l1)) + 1) = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= (((@Zlength Int) (l1)) + 1)) ” &&
  “ ((((@Zlength Int) (l1)) + 1) <= numsSize) ” &&
  “ ((0 : Int) <= (vote + (-1))) ” &&
  “ ((vote + (-1)) <= (((@Zlength Int) (l1)) + 1)) ” &&
  “ (IsMajorityElement x_2 (l1 ++ l2)) ” &&
  “ (MajorityOnReduced x_2 candidate (vote + (-1)) l2) ”
  &&  emp
)

noncomputable def majorityElement_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (i = ((@Zlength Int) (l1)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (1 <= numsSize)) (PreH7 : (numsSize <= 50000)) (PreH8 : ((0 : Int) <= vote)) (PreH9 : (vote <= i)) (PreH10 : (IsMajorityElement x l)) (PreH11 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
|--
  “ (IsMajorityElement candidate l) ”
  &&  (intArray.full nums numsSize l)
) ∨
(
forall (l : (List Int)) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (i = ((@Zlength Int) (l1)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (1 <= numsSize)) (PreH7 : (numsSize <= 50000)) (PreH8 : ((0 : Int) <= vote)) (PreH9 : (vote <= i)) (PreH10 : (IsMajorityElement x l)) (PreH11 : (MajorityOnReduced x candidate vote l2)) ,
  TT && emp 
|--
  “ (IsMajorityElement candidate l) ”
  &&  emp
)

noncomputable def majorityElement_return_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (l = (l1 ++ l2))) (PreH3 : (i = ((@Zlength Int) (l1)))) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i <= numsSize)) (PreH6 : (1 <= numsSize)) (PreH7 : (numsSize <= 50000)) (PreH8 : ((0 : Int) <= vote)) (PreH9 : (vote <= i)) (PreH10 : (IsMajorityElement x l)) (PreH11 : (MajorityOnReduced x candidate vote l2)) ,
  (IsMajorityElement candidate l)

noncomputable def majorityElement_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (vote = (0 : Int))) (PreH2 : (i < numsSize)) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (i = ((@Zlength Int) (l1)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : ((0 : Int) <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l)) (PreH12 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
|--
  “ (vote = (0 : Int)) ” &&
  “ (i < numsSize) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (i = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= vote) ” &&
  “ (vote <= i) ” &&
  “ (IsMajorityElement x l) ” &&
  “ (MajorityOnReduced x candidate vote l2) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize l)

noncomputable def majorityElement_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (vote = (0 : Int))) (PreH2 : (i < numsSize)) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (i = ((@Zlength Int) (l1)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : ((0 : Int) <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l)) (PreH12 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
|--
  “ (vote = (0 : Int)) ” &&
  “ (i < numsSize) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (i = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= vote) ” &&
  “ (vote <= i) ” &&
  “ (IsMajorityElement x l) ” &&
  “ (MajorityOnReduced x candidate vote l2) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize l)

noncomputable def majorityElement_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (l : (List Int)) (nums : Int) (numsSize : Int) (x : Int) (l1 : (List Int)) (l2 : (List Int)) (i : Int) (vote : Int) (candidate : Int) ,
forall (PreH1 : (vote ≠ (0 : Int))) (PreH2 : (i < numsSize)) (PreH3 : (l = (l1 ++ l2))) (PreH4 : (i = ((@Zlength Int) (l1)))) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (1 <= numsSize)) (PreH8 : (numsSize <= 50000)) (PreH9 : ((0 : Int) <= vote)) (PreH10 : (vote <= i)) (PreH11 : (IsMajorityElement x l)) (PreH12 : (MajorityOnReduced x candidate vote l2)) ,
  (intArray.full nums numsSize l)
|--
  “ (vote ≠ (0 : Int)) ” &&
  “ (i < numsSize) ” &&
  “ (l = (l1 ++ l2)) ” &&
  “ (i = ((@Zlength Int) (l1))) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 50000) ” &&
  “ ((0 : Int) <= vote) ” &&
  “ (vote <= i) ” &&
  “ (IsMajorityElement x l) ” &&
  “ (MajorityOnReduced x candidate vote l2) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i l (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize l)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_majorityElement_safety_wit_1 : majorityElement_safety_wit_1 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_2 : majorityElement_safety_wit_2 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_3 : majorityElement_safety_wit_3 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_4 : majorityElement_safety_wit_4 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_5 : majorityElement_safety_wit_5 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_6 : majorityElement_safety_wit_6 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_7 : majorityElement_safety_wit_7 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_8 : majorityElement_safety_wit_8 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_9 : majorityElement_safety_wit_9 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_10 : majorityElement_safety_wit_10 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_11 : majorityElement_safety_wit_11 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_12 : majorityElement_safety_wit_12 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_13 : majorityElement_safety_wit_13 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_14 : majorityElement_safety_wit_14 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_15 : majorityElement_safety_wit_15 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_16 : majorityElement_safety_wit_16 (programVariables := programVariables)
  proof_of_majorityElement_safety_wit_17 : majorityElement_safety_wit_17 (programVariables := programVariables)
  proof_of_majorityElement_partial_solve_wit_1 : majorityElement_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_majorityElement_partial_solve_wit_2 : majorityElement_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_majorityElement_partial_solve_wit_3 : majorityElement_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_majorityElement_entail_wit_1 : majorityElement_entail_wit_1 (programVariables := programVariables)
  proof_of_majorityElement_entail_wit_2_1 : majorityElement_entail_wit_2_1 (programVariables := programVariables)
  proof_of_majorityElement_entail_wit_2_2 : majorityElement_entail_wit_2_2 (programVariables := programVariables)
  proof_of_majorityElement_entail_wit_2_3 : majorityElement_entail_wit_2_3 (programVariables := programVariables)
  proof_of_majorityElement_return_wit_1 : majorityElement_return_wit_1 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.majority_element.majority_element_goal
