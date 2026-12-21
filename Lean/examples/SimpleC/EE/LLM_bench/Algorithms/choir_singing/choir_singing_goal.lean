import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program
import SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program_spec
import SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_lib

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal

open AUXLib
open SimpleC.Common.CTypes SimpleC.CoreLang.CTypes SimpleC.SL.FloatLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program
open SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_lib
example (va : String -> addr) (vt : String -> c_object_type) :
    (SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv va vt).cenv_ptr_size = 4 := rfl

open scoped SimpleC
open scoped SimpleC.SL.SAC CoqZ

local instance choir_singing_goalSacContext : SacContext := ⟨naive_C_Rules⟩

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

noncomputable def choir_singing_safety_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Int) (heights)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (130)) heights)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (230)) heights)) ,
  ((( &( "i" ) )) # Int |->_)
  ** (intArray.undef_full ( &( "dp_right" ) ) 100)
  ** (intArray.undef_full ( &( "dp_left" ) ) 100)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize heights)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def choir_singing_safety_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.seg ( &( "dp_left" ) ) (0 : Int) i left_written)
  ** (intArray.undef_seg ( &( "dp_left" ) ) i numsSize)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.seg ( &( "dp_right" ) ) (0 : Int) i right_written)
  ** (intArray.undef_seg ( &( "dp_right" ) ) i numsSize)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  (intArray.seg ( &( "dp_left" ) ) (0 : Int) (i + 1) (left_written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.seg ( &( "dp_right" ) ) (0 : Int) i right_written)
  ** (intArray.undef_seg ( &( "dp_right" ) ) i numsSize)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  (intArray.seg ( &( "dp_right" ) ) (0 : Int) (i + 1) (right_written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp_right" ) ) (i + 1) numsSize)
  ** (intArray.seg ( &( "dp_left" ) ) (0 : Int) (i + 1) (left_written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def choir_singing_safety_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  (intArray.seg ( &( "dp_right" ) ) (0 : Int) (i + 1) (right_written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp_right" ) ) (i + 1) numsSize)
  ** (intArray.seg ( &( "dp_left" ) ) (0 : Int) (i + 1) (left_written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize heights)
  ** (intArray.seg ( &( "dp_left" ) ) (0 : Int) i left_written)
  ** (intArray.undef_seg ( &( "dp_left" ) ) i numsSize)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.seg ( &( "dp_right" ) ) (0 : Int) i right_written)
  ** (intArray.undef_seg ( &( "dp_right" ) ) i numsSize)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def choir_singing_safety_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def choir_singing_safety_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Int) (heights)) = numsSize)) (PreH4 : ((0 : Int) <= i)) (PreH5 : (i < numsSize)) (PreH6 : ((-1) <= j)) (PreH7 : (j < i)) (PreH8 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH9 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def choir_singing_safety_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j left_values (0 : Int)) + 1)) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j left_values (0 : Int)) + 1)) ”
)

noncomputable def choir_singing_safety_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def choir_singing_safety_wit_10_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((INT_MIN) <= ((Znth j left_values (0 : Int)) + 1)) ”

noncomputable def choir_singing_safety_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j left_values (0 : Int)) + 1)) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j left_values (0 : Int)) + 1)) ”
)

noncomputable def choir_singing_safety_wit_12_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def choir_singing_safety_wit_12_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((INT_MIN) <= ((Znth j left_values (0 : Int)) + 1)) ”

noncomputable def choir_singing_safety_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j left_values (0 : Int)) + 1)) (left_values)))
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def choir_singing_safety_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j left_values (0 : Int)) + 1)) (left_values)))
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def choir_singing_safety_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) <= (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((j - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j - 1)) ”

noncomputable def choir_singing_safety_wit_19 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) <= (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_20 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH10 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def choir_singing_safety_wit_21 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH10 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_22 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((numsSize - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (numsSize - 1)) ”

noncomputable def choir_singing_safety_wit_23 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  ((( &( "i" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_24 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Int) (heights)) = numsSize)) (PreH4 : ((0 : Int) <= (i + 1))) (PreH5 : ((i + 1) <= numsSize)) (PreH6 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH7 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def choir_singing_safety_wit_25 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((i + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i + 1)) ”

noncomputable def choir_singing_safety_wit_26 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  ((( &( "j" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_27 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j right_values (0 : Int)) + 1)) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j right_values (0 : Int)) + 1)) ”
)

noncomputable def choir_singing_safety_wit_27_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def choir_singing_safety_wit_27_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((INT_MIN) <= ((Znth j right_values (0 : Int)) + 1)) ”

noncomputable def choir_singing_safety_wit_28 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_29 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j right_values (0 : Int)) + 1)) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth j right_values (0 : Int)) + 1)) ”
)

noncomputable def choir_singing_safety_wit_29_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) <= INT_MAX) ”

noncomputable def choir_singing_safety_wit_29_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((INT_MIN) <= ((Znth j right_values (0 : Int)) + 1)) ”

noncomputable def choir_singing_safety_wit_30 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_31 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j right_values (0 : Int)) + 1)) (right_values)))
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def choir_singing_safety_wit_32 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j right_values (0 : Int)) + 1)) (right_values)))
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_33 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def choir_singing_safety_wit_34 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_35 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) <= (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((j + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (j + 1)) ”

noncomputable def choir_singing_safety_wit_36 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) <= (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** ((( &( "j" ) )) # Int |-> (j))
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_37 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirRightInnerProgress heights right_values i j)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((i - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (i - 1)) ”

noncomputable def choir_singing_safety_wit_38 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirRightInnerProgress heights right_values i j)) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "i" ) )) # Int |-> (i))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_39 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  ((( &( "max_choir" ) )) # Int |->_)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def choir_singing_safety_wit_40 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  ((( &( "k" ) )) # Int |->_)
  ** ((( &( "max_choir" ) )) # Int |-> ((0 : Int)))
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((0 : Int) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (0 : Int)) ”

noncomputable def choir_singing_safety_wit_41 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int)))) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int)))) ”
)

noncomputable def choir_singing_safety_wit_41_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= INT_MAX) ”

noncomputable def choir_singing_safety_wit_41_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((INT_MIN) <= ((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int)))) ”

noncomputable def choir_singing_safety_wit_42 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) ”
)

noncomputable def choir_singing_safety_wit_42_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1) <= INT_MAX) ”

noncomputable def choir_singing_safety_wit_42_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((INT_MIN) <= (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) ”

noncomputable def choir_singing_safety_wit_43 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int)))) ”
) ∨
(
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= INT_MAX) ” &&
  “ ((INT_MIN) <= ((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int)))) ”
)

noncomputable def choir_singing_safety_wit_43_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= INT_MAX) ”

noncomputable def choir_singing_safety_wit_43_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((INT_MIN) <= ((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int)))) ”

noncomputable def choir_singing_safety_wit_44 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_45 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def choir_singing_safety_wit_46 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_47 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((k + 1) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (k + 1)) ”

noncomputable def choir_singing_safety_wit_48 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "k" ) )) # Int |-> (k))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= INT_MAX) ” &&
  “ ((INT_MIN) <= 1) ”

noncomputable def choir_singing_safety_wit_49 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (max_choir : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : ((0 : Int) <= max_choir)) (PreH4 : (max_choir <= numsSize)) (PreH5 : (ChoirMinimumRemovals heights (numsSize - max_choir))) ,
  ((( &( "nums" ) )) # Ptr |-> (nums))
  ** ((( &( "numsSize" ) )) # Int |-> (numsSize))
  ** ((( &( "max_choir" ) )) # Int |-> (max_choir))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_full ( &( "dp_left" ) ) 100)
  ** (intArray.undef_full ( &( "dp_right" ) ) 100)
|--
  “ ((numsSize - max_choir) <= INT_MAX) ” &&
  “ ((INT_MIN) <= (numsSize - max_choir)) ”

noncomputable def choir_singing_entail_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) ,
forall (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Int) (heights)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (130)) heights)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (230)) heights)) ,
  (intArray.undef_full ( &( "dp_right" ) ) 100)
  ** (intArray.undef_full ( &( "dp_left" ) ) 100)
  ** (intArray.full nums numsSize heights)
|--
  EX left_written : (List Int), EX right_written : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) left_written) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_written) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.seg ( &( "dp_left" ) ) (0 : Int) (0 : Int) left_written)
  ** (intArray.undef_seg ( &( "dp_left" ) ) (0 : Int) numsSize)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.seg ( &( "dp_right" ) ) (0 : Int) (0 : Int) right_written)
  ** (intArray.undef_seg ( &( "dp_right" ) ) (0 : Int) numsSize)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) ,
forall (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Int) (heights)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (130)) heights)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (230)) heights)) ,
  (intArray.undef_full ( &( "dp_right" ) ) 100)
  ** (intArray.undef_full ( &( "dp_left" ) ) 100)
|--
  “ ((@Forall Int) ((@Eq Int) (1)) (@List.nil Int)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) (@List.nil Int)) ”
  &&  (intArray.undef_seg ( &( "dp_left" ) ) (0 : Int) numsSize)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) (0 : Int) numsSize)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
)

noncomputable def choir_singing_entail_wit_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) ,
forall (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Int) (heights)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (130)) heights)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (230)) heights)) ,
  (intArray.undef_full ( &( "dp_right" ) ) 100)
  ** (intArray.undef_full ( &( "dp_left" ) ) 100)
|--
  “ ((@Forall Int) ((@Eq Int) (1)) (@List.nil Int)) ”

noncomputable def choir_singing_entail_wit_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) ,
forall (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Int) (heights)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (130)) heights)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (230)) heights)) ,
  (intArray.undef_full ( &( "dp_right" ) ) 100)
  ** (intArray.undef_full ( &( "dp_left" ) ) 100)
|--
  “ ((@Forall Int) ((@Eq Int) (1)) (@List.nil Int)) ”

noncomputable def choir_singing_entail_wit_1_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) ,
forall (PreH1 : (2 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : (((@Zlength Int) (heights)) = numsSize)) (PreH4 : ((@Forall Int) ((LE.le (α := Int)) (130)) heights)) (PreH5 : ((@Forall Int) ((GE.ge (α := Int)) (230)) heights)) ,
  (intArray.undef_full ( &( "dp_right" ) ) 100)
  ** (intArray.undef_full ( &( "dp_left" ) ) 100)
|--
  (intArray.undef_seg ( &( "dp_left" ) ) (0 : Int) numsSize)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) (0 : Int) numsSize)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_entail_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  (intArray.seg ( &( "dp_right" ) ) (0 : Int) (i + 1) (right_written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp_right" ) ) (i + 1) numsSize)
  ** (intArray.seg ( &( "dp_left" ) ) (0 : Int) (i + 1) (left_written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_written_2 : (List Int), EX right_written_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) left_written_2) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_written_2) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.seg ( &( "dp_left" ) ) (0 : Int) (i + 1) left_written_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.seg ( &( "dp_right" ) ) (0 : Int) (i + 1) right_written_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) (i + 1) numsSize)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  TT && emp 
|--
  “ ((@Forall Int) ((@Eq Int) (1)) (right_written ++ (1 :: (@List.nil Int)))) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) (left_written ++ (1 :: (@List.nil Int)))) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  ((@Forall Int) ((@Eq Int) (1)) (right_written ++ (1 :: (@List.nil Int))))

noncomputable def choir_singing_entail_wit_2_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  ((@Forall Int) ((@Eq Int) (1)) (left_written ++ (1 :: (@List.nil Int))))

noncomputable def choir_singing_entail_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.seg ( &( "dp_left" ) ) (0 : Int) i left_written)
  ** (intArray.undef_seg ( &( "dp_left" ) ) i numsSize)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.seg ( &( "dp_right" ) ) (0 : Int) i right_written)
  ** (intArray.undef_seg ( &( "dp_right" ) ) i numsSize)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values : (List Int), EX right_values : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values (0 : Int)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  TT && emp 
|--
  “ (ChoirDPLeftPrefix heights left_written (0 : Int)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  (ChoirDPLeftPrefix heights left_written (0 : Int))

noncomputable def choir_singing_entail_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= (i - 1)) ” &&
  “ ((i - 1) < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values_2 i ((i - 1) + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values_2) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights left_values i ((i - 1) + 1)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_4_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (ChoirLeftInnerProgress heights left_values i ((i - 1) + 1))

noncomputable def choir_singing_entail_wit_5_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j left_values (0 : Int)) + 1)) (left_values)))
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= (j - 1)) ” &&
  “ ((j - 1) < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values_2 i ((j - 1) + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values_2) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights ((@replace_Znth Int) (i) (((Znth j left_values (0 : Int)) + 1)) (left_values)) i ((j - 1) + 1)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_5_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (ChoirLeftInnerProgress heights ((@replace_Znth Int) (i) (((Znth j left_values (0 : Int)) + 1)) (left_values)) i ((j - 1) + 1))

noncomputable def choir_singing_entail_wit_5_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= (j - 1)) ” &&
  “ ((j - 1) < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values_2 i ((j - 1) + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values_2) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights left_values i ((j - 1) + 1)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_5_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (ChoirLeftInnerProgress heights left_values i ((j - 1) + 1))

noncomputable def choir_singing_entail_wit_5_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) <= (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= (j - 1)) ” &&
  “ ((j - 1) < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values_2 i ((j - 1) + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values_2) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) <= (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirLeftInnerProgress heights left_values i ((j - 1) + 1)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_5_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) <= (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (ChoirLeftInnerProgress heights left_values i ((j - 1) + 1))

noncomputable def choir_singing_entail_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH10 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 (i + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values_2) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH10 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirDPLeftPrefix heights left_values (i + 1)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_6_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH10 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (ChoirDPLeftPrefix heights left_values (i + 1))

noncomputable def choir_singing_entail_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= ((numsSize - 1) + 1)) ” &&
  “ (((numsSize - 1) + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values_2 ((numsSize - 1) + 1)) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  TT && emp 
|--
  “ (ChoirDPRightSuffix heights right_values ((numsSize - 1) + 1)) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_7_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (ChoirDPRightSuffix heights right_values ((numsSize - 1) + 1))

noncomputable def choir_singing_entail_wit_7_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values i)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (ChoirDPLeftPrefix heights left_values numsSize)

noncomputable def choir_singing_entail_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= (i + 1)) ” &&
  “ ((i + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values_2 i (i + 1)) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights right_values i (i + 1)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_8_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i >= (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  (ChoirRightInnerProgress heights right_values i (i + 1))

noncomputable def choir_singing_entail_wit_9_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize ((@replace_Znth Int) (i) (((Znth j right_values (0 : Int)) + 1)) (right_values)))
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values_2 i (j + 1)) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights ((@replace_Znth Int) (i) (((Znth j right_values (0 : Int)) + 1)) (right_values)) i (j + 1)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_9_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (ChoirRightInnerProgress heights ((@replace_Znth Int) (i) (((Znth j right_values (0 : Int)) + 1)) (right_values)) i (j + 1))

noncomputable def choir_singing_entail_wit_9_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values_2 i (j + 1)) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights right_values i (j + 1)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_9_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) >= (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (ChoirRightInnerProgress heights right_values i (j + 1))

noncomputable def choir_singing_entail_wit_9_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) <= (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= (j + 1)) ” &&
  “ ((j + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values_2 i (j + 1)) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) <= (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  TT && emp 
|--
  “ (ChoirRightInnerProgress heights right_values i (j + 1)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_9_3_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) <= (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (ChoirRightInnerProgress heights right_values i (j + 1))

noncomputable def choir_singing_entail_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= ((i - 1) + 1)) ” &&
  “ (((i - 1) + 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values_2 ((i - 1) + 1)) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirRightInnerProgress heights right_values i j)) ,
  TT && emp 
|--
  “ (ChoirDPRightSuffix heights right_values ((i - 1) + 1)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_10_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirRightInnerProgress heights right_values i j)) ,
  (ChoirDPRightSuffix heights right_values ((i - 1) + 1))

noncomputable def choir_singing_entail_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ ((0 : Int) <= (0 : Int)) ” &&
  “ ((0 : Int) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values_2 (0 : Int)) ” &&
  “ (ChoirBestPrefix heights (0 : Int) (0 : Int)) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  TT && emp 
|--
  “ (ChoirBestPrefix heights (0 : Int) (0 : Int)) ” &&
  “ (ChoirDPRightSuffix heights right_values (0 : Int)) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_11_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  (ChoirBestPrefix heights (0 : Int) (0 : Int))

noncomputable def choir_singing_entail_wit_11_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) ,
forall (PreH1 : (i < (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= (i + 1))) (PreH6 : ((i + 1) <= numsSize)) (PreH7 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH8 : (ChoirDPRightSuffix heights right_values (i + 1))) ,
  (ChoirDPRightSuffix heights right_values (0 : Int))

noncomputable def choir_singing_entail_wit_12_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= numsSize) ” &&
  “ ((0 : Int) <= (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) ” &&
  “ ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1) <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values_2 (0 : Int)) ” &&
  “ (ChoirBestPrefix heights (k + 1) (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  TT && emp 
|--
  “ (ChoirBestPrefix heights (k + 1) (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1)) ” &&
  “ ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1) <= numsSize) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_12_1_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (ChoirBestPrefix heights (k + 1) (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1))

noncomputable def choir_singing_entail_wit_12_1_split_goal_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  ((((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) - 1) <= numsSize)

noncomputable def choir_singing_entail_wit_12_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  EX left_values_2 : (List Int), EX right_values_2 : (List Int),
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= (k + 1)) ” &&
  “ ((k + 1) <= numsSize) ” &&
  “ ((0 : Int) <= max_choir) ” &&
  “ (max_choir <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values_2 numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values_2 (0 : Int)) ” &&
  “ (ChoirBestPrefix heights (k + 1) max_choir) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values_2)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values_2)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  TT && emp 
|--
  “ (ChoirBestPrefix heights (k + 1) max_choir) ”
  &&  emp
)

noncomputable def choir_singing_entail_wit_12_2_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) <= max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (ChoirBestPrefix heights (k + 1) max_choir)

noncomputable def choir_singing_entail_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  (
forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ ((0 : Int) <= max_choir) ” &&
  “ (max_choir <= numsSize) ” &&
  “ (ChoirMinimumRemovals heights (numsSize - max_choir)) ”
  &&  (intArray.full nums numsSize heights)
  ** (intArray.undef_full ( &( "dp_left" ) ) 100)
  ** (intArray.undef_full ( &( "dp_right" ) ) 100)
) ∨
(
forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (ChoirMinimumRemovals heights (numsSize - max_choir)) ”
  &&  (intArray.undef_full ( &( "dp_left" ) ) 100)
  ** (intArray.undef_full ( &( "dp_right" ) ) 100)
)

noncomputable def choir_singing_entail_wit_13_split_goal_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (ChoirMinimumRemovals heights (numsSize - max_choir)) ”

noncomputable def choir_singing_entail_wit_13_split_goal_spatial [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k >= numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  (intArray.undef_full ( &( "dp_left" ) ) 100)
  ** (intArray.undef_full ( &( "dp_right" ) ) 100)

noncomputable def choir_singing_return_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (max_choir : Int) ,
forall (PreH1 : (1 <= numsSize)) (PreH2 : (numsSize <= 100)) (PreH3 : ((0 : Int) <= max_choir)) (PreH4 : (max_choir <= numsSize)) (PreH5 : (ChoirMinimumRemovals heights (numsSize - max_choir))) ,
  (intArray.full nums numsSize heights)
|--
  “ (ChoirMinimumRemovals heights (numsSize - max_choir)) ”
  &&  (intArray.full nums numsSize heights)

noncomputable def choir_singing_partial_solve_wit_1 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.seg ( &( "dp_left" ) ) (0 : Int) i left_written)
  ** (intArray.undef_seg ( &( "dp_left" ) ) i numsSize)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.seg ( &( "dp_right" ) ) (0 : Int) i right_written)
  ** (intArray.undef_seg ( &( "dp_right" ) ) i numsSize)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (i < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= numsSize) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) left_written) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_written) ”
  &&  (((( &( "dp_left" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** (intArray.full nums numsSize heights)
  ** (intArray.seg ( &( "dp_left" ) ) (0 : Int) i left_written)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.seg ( &( "dp_right" ) ) (0 : Int) i right_written)
  ** (intArray.undef_seg ( &( "dp_right" ) ) i numsSize)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_2 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_written : (List Int)) (right_written : (List Int)) (i : Int) ,
forall (PreH1 : (i < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i <= numsSize)) (PreH7 : ((@Forall Int) ((@Eq Int) (1)) left_written)) (PreH8 : ((@Forall Int) ((@Eq Int) (1)) right_written)) ,
  (intArray.seg ( &( "dp_left" ) ) (0 : Int) (i + 1) (left_written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.seg ( &( "dp_right" ) ) (0 : Int) i right_written)
  ** (intArray.undef_seg ( &( "dp_right" ) ) i numsSize)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (i < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i <= numsSize) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) left_written) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_written) ”
  &&  (((( &( "dp_right" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.undef_seg ( &( "dp_right" ) ) (i + 1) numsSize)
  ** (intArray.seg ( &( "dp_left" ) ) (0 : Int) (i + 1) (left_written ++ (1 :: (@List.nil Int))))
  ** (intArray.undef_seg ( &( "dp_left" ) ) (i + 1) numsSize)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.seg ( &( "dp_right" ) ) (0 : Int) i right_written)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_3 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH10 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (j >= (0 : Int)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= j) ” &&
  “ (j < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values i (j + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |-> ((Znth j heights (0 : Int))))
  ** (intArray.missing_i nums j (0 : Int) numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_4 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j >= (0 : Int))) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((-1) <= j)) (PreH8 : (j < i)) (PreH9 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH10 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (j >= (0 : Int)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= j) ” &&
  “ (j < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values i (j + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i heights (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_5 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int))) ” &&
  “ (j >= (0 : Int)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= j) ” &&
  “ (j < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values i (j + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values) ”
  &&  (((( &( "dp_left" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j left_values (0 : Int))))
  ** (intArray.missing_i ( &( "dp_left" ) ) j (0 : Int) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_6 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j >= (0 : Int))) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((-1) <= j)) (PreH9 : (j < i)) (PreH10 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH11 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int))) ” &&
  “ (j >= (0 : Int)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= j) ” &&
  “ (j < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values i (j + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values) ”
  &&  (((( &( "dp_left" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i left_values (0 : Int))))
  ** (intArray.missing_i ( &( "dp_left" ) ) i (0 : Int) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_7 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int))) ” &&
  “ ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int))) ” &&
  “ (j >= (0 : Int)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= j) ” &&
  “ (j < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values i (j + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values) ”
  &&  (((( &( "dp_left" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j left_values (0 : Int))))
  ** (intArray.missing_i ( &( "dp_left" ) ) j (0 : Int) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_8 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j >= (0 : Int))) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((-1) <= j)) (PreH10 : (j < i)) (PreH11 : (ChoirLeftInnerProgress heights left_values i (j + 1))) (PreH12 : ((@Forall Int) ((@Eq Int) (1)) right_values)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j left_values (0 : Int)) + 1) > (Znth i left_values (0 : Int))) ” &&
  “ ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int))) ” &&
  “ (j >= (0 : Int)) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((-1) <= j) ” &&
  “ (j < i) ” &&
  “ (ChoirLeftInnerProgress heights left_values i (j + 1)) ” &&
  “ ((@Forall Int) ((@Eq Int) (1)) right_values) ”
  &&  (((( &( "dp_left" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "dp_left" ) ) i (0 : Int) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_9 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values i j) ”
  &&  (((nums + (j * sizeof(INT)))) # Int |-> ((Znth j heights (0 : Int))))
  ** (intArray.missing_i nums j (0 : Int) numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_10 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (j < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= i)) (PreH6 : (i < numsSize)) (PreH7 : ((i + 1) <= j)) (PreH8 : (j <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values i j) ”
  &&  (((nums + (i * sizeof(INT)))) # Int |-> ((Znth i heights (0 : Int))))
  ** (intArray.missing_i nums i (0 : Int) numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_11 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int))) ” &&
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values i j) ”
  &&  (((( &( "dp_right" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j right_values (0 : Int))))
  ** (intArray.missing_i ( &( "dp_right" ) ) j (0 : Int) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_12 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH2 : (j < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= i)) (PreH7 : (i < numsSize)) (PreH8 : ((i + 1) <= j)) (PreH9 : (j <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int))) ” &&
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values i j) ”
  &&  (((( &( "dp_right" ) ) + (i * sizeof(INT)))) # Int |-> ((Znth i right_values (0 : Int))))
  ** (intArray.missing_i ( &( "dp_right" ) ) i (0 : Int) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_13 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int))) ” &&
  “ ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int))) ” &&
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values i j) ”
  &&  (((( &( "dp_right" ) ) + (j * sizeof(INT)))) # Int |-> ((Znth j right_values (0 : Int))))
  ** (intArray.missing_i ( &( "dp_right" ) ) j (0 : Int) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_14 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (i : Int) (j : Int) ,
forall (PreH1 : (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int)))) (PreH2 : ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int)))) (PreH3 : (j < numsSize)) (PreH4 : (1 <= numsSize)) (PreH5 : (numsSize <= 100)) (PreH6 : (((@Zlength Int) (heights)) = numsSize)) (PreH7 : ((0 : Int) <= i)) (PreH8 : (i < numsSize)) (PreH9 : ((i + 1) <= j)) (PreH10 : (j <= numsSize)) (PreH11 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH12 : (ChoirRightInnerProgress heights right_values i j)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth j right_values (0 : Int)) + 1) > (Znth i right_values (0 : Int))) ” &&
  “ ((Znth j heights (0 : Int)) < (Znth i heights (0 : Int))) ” &&
  “ (j < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= i) ” &&
  “ (i < numsSize) ” &&
  “ ((i + 1) <= j) ” &&
  “ (j <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ” &&
  “ (ChoirRightInnerProgress heights right_values i j) ”
  &&  (((( &( "dp_right" ) ) + (i * sizeof(INT)))) # Int |->_)
  ** (intArray.missing_i ( &( "dp_right" ) ) i (0 : Int) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_15 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full nums numsSize heights)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (k < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= numsSize) ” &&
  “ ((0 : Int) <= max_choir) ” &&
  “ (max_choir <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values (0 : Int)) ” &&
  “ (ChoirBestPrefix heights k max_choir) ”
  &&  (((( &( "dp_left" ) ) + (k * sizeof(INT)))) # Int |-> ((Znth k left_values (0 : Int))))
  ** (intArray.missing_i ( &( "dp_left" ) ) k (0 : Int) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_16 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (k < numsSize)) (PreH2 : (1 <= numsSize)) (PreH3 : (numsSize <= 100)) (PreH4 : (((@Zlength Int) (heights)) = numsSize)) (PreH5 : ((0 : Int) <= k)) (PreH6 : (k <= numsSize)) (PreH7 : ((0 : Int) <= max_choir)) (PreH8 : (max_choir <= numsSize)) (PreH9 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH10 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH11 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (k < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= numsSize) ” &&
  “ ((0 : Int) <= max_choir) ” &&
  “ (max_choir <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values (0 : Int)) ” &&
  “ (ChoirBestPrefix heights k max_choir) ”
  &&  (((( &( "dp_right" ) ) + (k * sizeof(INT)))) # Int |-> ((Znth k right_values (0 : Int))))
  ** (intArray.missing_i ( &( "dp_right" ) ) k (0 : Int) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_17 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir) ” &&
  “ (k < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= numsSize) ” &&
  “ ((0 : Int) <= max_choir) ” &&
  “ (max_choir <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values (0 : Int)) ” &&
  “ (ChoirBestPrefix heights k max_choir) ”
  &&  (((( &( "dp_left" ) ) + (k * sizeof(INT)))) # Int |-> ((Znth k left_values (0 : Int))))
  ** (intArray.missing_i ( &( "dp_left" ) ) k (0 : Int) numsSize left_values)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)

noncomputable def choir_singing_partial_solve_wit_18 [programVariables : CEnv] : Prop :=
  letI : CEnv := SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_c_program.ProgramCEnv programVariables.variable_address programVariables.variable_type;
  forall (heights : (List Int)) (nums : Int) (numsSize : Int) (left_values : (List Int)) (right_values : (List Int)) (k : Int) (max_choir : Int) ,
forall (PreH1 : (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir)) (PreH2 : (k < numsSize)) (PreH3 : (1 <= numsSize)) (PreH4 : (numsSize <= 100)) (PreH5 : (((@Zlength Int) (heights)) = numsSize)) (PreH6 : ((0 : Int) <= k)) (PreH7 : (k <= numsSize)) (PreH8 : ((0 : Int) <= max_choir)) (PreH9 : (max_choir <= numsSize)) (PreH10 : (ChoirDPLeftPrefix heights left_values numsSize)) (PreH11 : (ChoirDPRightSuffix heights right_values (0 : Int))) (PreH12 : (ChoirBestPrefix heights k max_choir)) ,
  (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full ( &( "dp_right" ) ) numsSize right_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)
|--
  “ (((Znth k left_values (0 : Int)) + (Znth k right_values (0 : Int))) > max_choir) ” &&
  “ (k < numsSize) ” &&
  “ (1 <= numsSize) ” &&
  “ (numsSize <= 100) ” &&
  “ (((@Zlength Int) (heights)) = numsSize) ” &&
  “ ((0 : Int) <= k) ” &&
  “ (k <= numsSize) ” &&
  “ ((0 : Int) <= max_choir) ” &&
  “ (max_choir <= numsSize) ” &&
  “ (ChoirDPLeftPrefix heights left_values numsSize) ” &&
  “ (ChoirDPRightSuffix heights right_values (0 : Int)) ” &&
  “ (ChoirBestPrefix heights k max_choir) ”
  &&  (((( &( "dp_right" ) ) + (k * sizeof(INT)))) # Int |-> ((Znth k right_values (0 : Int))))
  ** (intArray.missing_i ( &( "dp_right" ) ) k (0 : Int) numsSize right_values)
  ** (intArray.full ( &( "dp_left" ) ) numsSize left_values)
  ** (intArray.full nums numsSize heights)
  ** (intArray.undef_seg ( &( "dp_left" ) ) numsSize 100)
  ** (intArray.undef_seg ( &( "dp_right" ) ) numsSize 100)


structure VC_Correct [programVariables : CEnv] : Type where
  proof_of_choir_singing_safety_wit_1 : choir_singing_safety_wit_1 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_2 : choir_singing_safety_wit_2 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_3 : choir_singing_safety_wit_3 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_4 : choir_singing_safety_wit_4 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_5 : choir_singing_safety_wit_5 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_6 : choir_singing_safety_wit_6 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_7 : choir_singing_safety_wit_7 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_8 : choir_singing_safety_wit_8 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_9 : choir_singing_safety_wit_9 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_11 : choir_singing_safety_wit_11 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_13 : choir_singing_safety_wit_13 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_14 : choir_singing_safety_wit_14 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_15 : choir_singing_safety_wit_15 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_16 : choir_singing_safety_wit_16 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_17 : choir_singing_safety_wit_17 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_18 : choir_singing_safety_wit_18 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_19 : choir_singing_safety_wit_19 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_20 : choir_singing_safety_wit_20 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_21 : choir_singing_safety_wit_21 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_22 : choir_singing_safety_wit_22 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_23 : choir_singing_safety_wit_23 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_24 : choir_singing_safety_wit_24 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_25 : choir_singing_safety_wit_25 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_26 : choir_singing_safety_wit_26 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_28 : choir_singing_safety_wit_28 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_30 : choir_singing_safety_wit_30 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_31 : choir_singing_safety_wit_31 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_32 : choir_singing_safety_wit_32 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_33 : choir_singing_safety_wit_33 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_34 : choir_singing_safety_wit_34 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_35 : choir_singing_safety_wit_35 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_36 : choir_singing_safety_wit_36 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_37 : choir_singing_safety_wit_37 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_38 : choir_singing_safety_wit_38 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_39 : choir_singing_safety_wit_39 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_40 : choir_singing_safety_wit_40 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_44 : choir_singing_safety_wit_44 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_45 : choir_singing_safety_wit_45 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_46 : choir_singing_safety_wit_46 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_47 : choir_singing_safety_wit_47 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_48 : choir_singing_safety_wit_48 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_49 : choir_singing_safety_wit_49 (programVariables := programVariables)
  proof_of_choir_singing_return_wit_1 : choir_singing_return_wit_1 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_1 : choir_singing_partial_solve_wit_1 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_2 : choir_singing_partial_solve_wit_2 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_3 : choir_singing_partial_solve_wit_3 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_4 : choir_singing_partial_solve_wit_4 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_5 : choir_singing_partial_solve_wit_5 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_6 : choir_singing_partial_solve_wit_6 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_7 : choir_singing_partial_solve_wit_7 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_8 : choir_singing_partial_solve_wit_8 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_9 : choir_singing_partial_solve_wit_9 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_10 : choir_singing_partial_solve_wit_10 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_11 : choir_singing_partial_solve_wit_11 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_12 : choir_singing_partial_solve_wit_12 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_13 : choir_singing_partial_solve_wit_13 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_14 : choir_singing_partial_solve_wit_14 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_15 : choir_singing_partial_solve_wit_15 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_16 : choir_singing_partial_solve_wit_16 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_17 : choir_singing_partial_solve_wit_17 (programVariables := programVariables)
  proof_of_choir_singing_partial_solve_wit_18 : choir_singing_partial_solve_wit_18 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_10 : choir_singing_safety_wit_10 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_12 : choir_singing_safety_wit_12 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_27 : choir_singing_safety_wit_27 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_29 : choir_singing_safety_wit_29 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_41 : choir_singing_safety_wit_41 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_42 : choir_singing_safety_wit_42 (programVariables := programVariables)
  proof_of_choir_singing_safety_wit_43 : choir_singing_safety_wit_43 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_1 : choir_singing_entail_wit_1 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_2 : choir_singing_entail_wit_2 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_3 : choir_singing_entail_wit_3 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_4 : choir_singing_entail_wit_4 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_5_1 : choir_singing_entail_wit_5_1 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_5_2 : choir_singing_entail_wit_5_2 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_5_3 : choir_singing_entail_wit_5_3 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_6 : choir_singing_entail_wit_6 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_7 : choir_singing_entail_wit_7 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_8 : choir_singing_entail_wit_8 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_9_1 : choir_singing_entail_wit_9_1 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_9_2 : choir_singing_entail_wit_9_2 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_9_3 : choir_singing_entail_wit_9_3 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_10 : choir_singing_entail_wit_10 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_11 : choir_singing_entail_wit_11 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_12_1 : choir_singing_entail_wit_12_1 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_12_2 : choir_singing_entail_wit_12_2 (programVariables := programVariables)
  proof_of_choir_singing_entail_wit_13 : choir_singing_entail_wit_13 (programVariables := programVariables)

end SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_goal
